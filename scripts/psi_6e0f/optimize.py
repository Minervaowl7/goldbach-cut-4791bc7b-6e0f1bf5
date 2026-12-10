"""优化 Minervaowl7 的 ψ 证明中的秩估计和低区间编译依赖。"""

import argparse
import re
import shutil
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
MODULE = Path("Conjectures/Cuts/Task6e0f1bf5168b5b9e6f14218d")
IMPORT = "import " + MODULE.as_posix().replace("/", ".")
HASHES = {
    "BaseCommon": "5b76d17dba6e83c29089de3ae97ddfbee4ca4ce7333bdf5e32dcd0160efcb3be",
    "BaseCD1": "68017896555732d899ed60984871defa5c8c34eeee0a1742d0c163a4295c8b1c",
    "BaseCD3": "22ec2d11fc9e3bb126bcf23a579563ced90a819f3a3ba005686e5d8bebb19e34",
    "BaseCDPipe": "b5cc473f8c8acd8e85d00037cbc05ead432c66ed49a3d343c3981e55436d376a",
    "BaseRank1": "d2c82bc063f677fbd819fad4bcdae07aeeb25b6dbba21297cd5be0b202d44ae1",
    "BaseRank2": "82d6a00353e78efc3025bf21a56d0433eab1caa8584d99021e027220d181af14",
    "Root01": "d7b6e58397701fbbcb54d8f661045172b3eb9a3ffba5e2287102e23bbfc97ea4",
    "Root10": "6937b79f956fb91869ecd050b700f21f1729b8e9270b306c67c9a55363035346",
    "Orb11": "277ca3d64515b7eec6dbd4a611ba184fa952cbd369be37f1e3888c764126487b",
    "Orb12": "e21c89c0f31132ff3dc6d6796cb76432848bab3b420adfc4c0abee6a92eb0018",
}
BOUND = re.compile(
    r"^private def psV_(\d+) : List ℕ := \[([\d, ]+)\]\n"
    r".*?^theorem bounds_\1 : CRTBase.Bounds \1 (\d+) (\d+) (\d+) :=\n"
    r".*?^    \(by decide \+kernel\)\n", re.MULTILINE | re.DOTALL
)


def read_module(root, name):
    text = (root / MODULE / f"{name}.lean").read_text(encoding="utf-8")
    if sha256(text.encode()).hexdigest() != HASHES[name]:
        raise ValueError(f"{name} 与 opt_v3 固定版本不一致")
    return text


def fragment(name):
    return (HERE / f"{name}.lean.inc").read_text(encoding="utf-8").rstrip() + "\n\n"


def rank_step(text):
    return text[:text.index("def stepFast")] + fragment("RankStep") + text[text.index("def rank_9"):]


def count_prefix(primes, end):
    # 只生成候选边界值，Lean 会逐段证实这些值并检查首尾衔接。
    return sum(
        (-1) ** size * (end // prod(subset))
        for size in range(len(primes) + 1)
        for subset in combinations(primes, size)
    )


def wheel_bound(match, segment_size):
    value, factors, phi, low, high = match.groups()
    v = int(value)
    primes = list(map(int, factors.split(", ")))
    if prod(primes) != v or prod(p - 1 for p in primes) != int(phi):
        raise ValueError(f"模数 {v} 的分解或欧拉函数值异常")

    # 选整除周期的块长，让固定素数的位图在所有块之间共享。
    fixed = max(
        (list(subset) for size in range(1, len(primes))
         for subset in combinations(primes, size) if prod(subset) <= 131072),
        key=prod,
    )
    varying = [p for p in primes if p not in fixed]
    length = prod(fixed)
    width = (v * length + int(low) + int(high)).bit_length() + 1
    plan = f"plan{v}"
    lines = [
        f"private def {plan} : WheelPlan :=",
        f"  ⟨{width}, {length}, {v}, {phi}, {low}, {high}, {fixed}, {varying}⟩",
    ]
    blocks = v // length
    batch = max(1, segment_size // length)
    count = 0
    pieces = []
    for first in range(0, blocks, batch):
        n = min(batch, blocks - first)
        start = first * length
        after = count_prefix(primes, start + n * length)
        name = f"seg{v}_{first}"
        lines.extend([
            "set_option maxRecDepth 100000 in",
            "set_option maxHeartbeats 0 in",
            f"private def {name} : PLift (Segment {plan} {n} {start} {count} {after}) :=",
            "  ⟨⟨by decide +kernel⟩⟩",
        ])
        pieces.append(f"{name}.down")
        count = after
    if count != int(phi):
        raise ValueError("前缀计数终点错误")

    # 先拼相邻两段，控制内核检查的表达式深度。
    while len(pieces) > 1:
        pieces = [
            f"(joinSegments {pieces[i]} {pieces[i + 1]})" if i + 1 < len(pieces) else pieces[i]
            for i in range(0, len(pieces), 2)
        ]
    lines.extend([
        "set_option maxRecDepth 100000 in",
        "set_option maxHeartbeats 0 in",
        f"theorem bounds_{v} : CRTBase.Bounds {v} {phi} {low} {high} :=",
        f"  bounds_of_wheelChunks (w := {width}) (chunkLen := {length})",
        f"    (psFixed := {fixed}) (psVar := {varying})",
        "    (by decide) (by decide) (by decide) (by decide)",
        "    (by decide) (by decide) (by decide)",
        f"    (finishWheel {plan} (by decide) {pieces[0]})",
    ])
    return "\n".join(lines) + "\n"


def rank_bounds(text, segment_size):
    body, changes = BOUND.subn(lambda m: wheel_bound(m, segment_size), text)
    if changes != 15:
        raise ValueError(f"预期 15 个周期，实际匹配 {changes} 个")
    start = body.index("private def plan")
    return body[:start] + fragment("WheelSegments") + body[start:]


def delay_weights(source):
    # 只有权重和节点引理依赖 BaseB2。让直方图和根投影先行编译。
    cd1 = read_module(source, "BaseCD1")
    cd3 = read_module(source, "BaseCD3")
    pipe = read_module(source, "BaseCDPipe")
    weights = cd3[cd3.index("noncomputable def tierOf"):cd3.index("def tierLenK")]
    nodes = cd3[cd3.index("theorem tier_node_eq"):cd3.index("theorem packed_and_pref")]
    insert = pipe.index("def lowSums4With")
    return {
        "BaseCD1": cd1.replace(f"{IMPORT}.BaseB2", f"{IMPORT}.BaseB1"),
        "BaseCD3": cd3.replace(weights, "").replace(nodes, ""),
        "BaseCDPipe": f"{IMPORT}.BaseB2\n" + pipe[:insert] + weights + nodes + pipe[insert:],
    }


def compact_root(text):
    # 保留原始投影分块的缓存，只延迟四组展开行，最终打包时再规约。
    full = "by refine ⟨?v, ?c⟩; case c => reduce; rfl"
    lines = []
    for line in text.splitlines():
        if "_exp : CacheVal (expandRowsL " in line:
            line = line.replace(full, "⟨_, rfl⟩")
        elif " : Cache (trimAndPackRowsL " in line:
            line = line.replace("case c => reduce; rfl", "case c => conv => rhs; whnf")
        lines.append(line)
    return "\n".join(lines) + "\n"


def split_orbit(text, orbit):
    # q = 55 的两组轨道使用相同的奇偶坐标。每组五行拆为三行和两行，
    # 仍由原构造器检查覆盖性、非零坐标及每块的误差界。
    tag = f"2_55_{orbit}"
    prefix = text[:text.index("def blk_")]
    suffix = text[text.index("noncomputable def envOrb_"):text.index("      rcases hblk")]
    names = []
    proofs = []
    for index, rows in enumerate(((0, 2, 4), (6, 8), (1, 3, 5), (7, 9))):
        coords = list(range(rows[0] % 2, 8, 2))
        values = ", ".join(f"rowsL20.getD {i} []" for i in rows)
        block = f"blk_{tag}_{index}"
        names.append(block)
        check = f"checkBlockMod 2 8 (wbsModValOf 2) tw_{tag} {block}.1 {block}.2 th_{tag} = true"
        prefix += f"def {block} : List ℕ × List (List ℤ) := ({coords}, [{values}])\n"
        prefix += "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
        prefix += f"private def proof_{index} : PLift ({check}) := ⟨by decide +kernel⟩\n"
        proofs.append(f"      · exact proof_{index}.down")
    prefix += f"def blks_{tag} : List (List ℕ × List (List ℤ)) := [{', '.join(names)}]\n"
    suffix += "      rcases hblk with rfl | rfl | rfl | rfl\n"
    return prefix + suffix + "\n".join(proofs) + ")\nend Task4791Bundle\n"


def write_bundle(source, output, replacements):
    """只复制本题模块及原许可，完整生成后一次性发布到新目录。"""
    if output.exists():
        raise FileExistsError(f"输出目录已存在，请指定新目录：{output}")
    modules = sorted((source / MODULE).glob("*.lean"))
    entry = MODULE.with_suffix(".lean")
    if len(modules) != 127 or not (source / entry).is_file():
        raise ValueError("需要 opt_v3 的入口及 127 个辅助模块")
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=output.parent) as tmp:
        bundle = Path(tmp) / "lean"
        (bundle / MODULE).mkdir(parents=True)
        shutil.copyfile(source / entry, bundle / entry)
        shutil.copyfile(HERE / "LICENSE-Minervaowl7", bundle / "LICENSE")
        for path in modules:
            dest = bundle / MODULE / path.name
            if path.stem in replacements:
                dest.write_text(replacements[path.stem], encoding="utf-8", newline="\n")
            else:
                shutil.copyfile(path, dest)
        bundle.rename(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="原始 ψ 证明的 lean 目录")
    parser.add_argument("output", type=Path, help="新建的完整 ψ 证明输出目录")
    parser.add_argument("--segment-size", type=int, default=3_000_000)
    args = parser.parse_args()
    if args.segment_size < 131072:
        parser.error("分段长度至少为 131072")
    # BaseCD1 自行导入 BaseRank2，公共计算链可与秩估计并行编译。
    common = read_module(args.source, "BaseCommon")
    files = {
        "BaseCommon": common.replace(f"{IMPORT}.BaseRank2\n", ""),
        **delay_weights(args.source),
        "BaseRank1": rank_step(read_module(args.source, "BaseRank1")),
        "BaseRank2": rank_bounds(read_module(args.source, "BaseRank2"), args.segment_size),
        "Root01": compact_root(read_module(args.source, "Root01")),
        "Root10": compact_root(read_module(args.source, "Root10")),
        "Orb11": split_orbit(read_module(args.source, "Orb11"), 0),
        "Orb12": split_orbit(read_module(args.source, "Orb12"), 1),
    }
    # 直传只收 Lean 文件，注释也受字符限制。许可副本使用排版引号。
    license_text = (HERE / "LICENSE-Minervaowl7").read_text(encoding="utf-8")
    license_text = re.sub(r'"([^"]+)"', r'“\1”', license_text)
    files["Orb12"] += (
        "\n/- 原证明来自 Minervaowl7 的 opt_v3，以下保留原许可。\n"
        "https://github.com/Minervaowl7/goldbach-cut-4791bc7b-6e0f1bf5/tree/4f2397d05c03b4a3ce87887df571e4bc9df92e8a\n"
        f"{license_text}\n-/\n"
    )
    for name, text in files.items():
        if len(text.encode()) > 131072:
            parser.error(f"{name} 超过 128 KiB")
    write_bundle(args.source, args.output, files)


if __name__ == "__main__":
    main()
