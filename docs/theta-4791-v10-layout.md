# θ 4791：把 `opt_v3` 拆到 CI 能通过（v10 排布与优化经验）

**Summary (English).** Starting from this repository's `opt_v3` θ bundle, we changed only the file layout and the split of cached declarations; no mathematics was changed. With that, the bundle passed Goldbach CI v4: `job_a3c4fb0ed3239ff70df8d882` was accepted on 2026-12-11 and merged as [goldbach-proofs#9953](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9953) (commit `0c86382`). The maximum per-module compile peak fell from 79.1 GiB (our v8) to 33.9 GiB. That moved the Leck replay from 1 lane to 4 lanes, and replay took 4,633 s. The scripts are in [`scripts/theta_4791_v10/`](../scripts/theta_4791_v10/).

作者：grass2333（与 Claude Code 协作）。所有 Lean 文件的数学内容都来自 Minervaowl7 的 `opt_v3`（MIT），入口文件 `Task4791bc7b846a11d507c88136.lean` 和 `Orb12.lean` 带有完整的 MIT 版权声明，另有 72 个文件带一行来源注释。

## 1. 结果

| 指标 | v8（我们的中间版） | v10（通过） |
| --- | --- | --- |
| 单模块最大编译峰值 | 79.1 GiB（Mod03） | **33.9 GiB**（Orb02）；Mod03 降到 15.5 GiB |
| 编译（4j/1t） | 8,552 s，途中 OOM 降级 | 8,533 s，没有 OOM |
| Leck 复核 | `-j1`，11,405 s 后遇平台缓存故障（`query_error`） | **`-j4`，4,633 s**，复核峰值 83.3 GiB，`backoffs=0` |
| olean 总量 | 36.6 GiB | 36.7 GiB（最大是 Orb04，953.8 MiB，未改动） |
| 公理 | — | `propext`、`Classical.choice`、`Quot.sound` |

通过的完整 128 个文件在主仓库 `lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136/`（commit `0c86382`）。

## 2. 版本历程与教训

| 版本 | 改动 | 结果 |
| --- | --- | --- |
| v1–v5 | `transform_bundle.py`：把重的缓存声明拆成多步。`NOCR=1` 不复制行缓存；用 olean 预算把每个文件控制在 900 MiB 以内 | 本地 Orb19 峰值从 16.8 降到 15.2 GiB，olean 不增加 |
| v7 | `slice_towers.py`：塔层的 interp-only 切片（每片重算 eval） | **OOM 被拒**：Orb03 从 30 涨到 128 GiB。切成 3 片以上会爆；只保留带完整 eval 检查点的切法（Orb01 从 50.6 降到 34.8 GiB） |
| v8 | 只保留安全的拆分；Mod01–04 按剩余类分组 | Mod03 反而从 74.2 涨到 79.1 GiB。**按类分组无效**：Mod 的峰值跟该文件汇总的轨道行数（`sumD`，每行约 0.45–0.65 GiB）走，每个分组都会重新加载全部条目 |
| v9 | `make_v9.py`：Mod03 按条目拆到 Mod03、Mod05–09 | 解决了 Mod03 |
| **v10** | `make_v10.py`：见第 3 节 | **accepted** |

## 3. v10 做了什么（`make_v10.py`）

1. **腾出文件名额**：把轻量的 Root 合并进 Div（例如 Root02、Root03 并入 Div02），把 Div07 并入 Div05，把 BaseCDBands0 并入 BaseCDBands123。共腾出约 15 个位置。
2. **把重的 Orb 按轨道拆开**：Orb23、27、28、31、32、37–41 各把一半轨道移到新文件 Orb49–58，两半可以并行编译。
3. **把单轨道的重 Orb 按塔层拆开**：Orb01、02、07、08、15 在 `cA4` 处断开，塔前缀放进新文件 Orb59–63，原文件只保留其余层。
4. **把 Mod04 的 69 个类分到 Mod04、Mod12、Mod13 三个文件**（原 Mod11–13 合并成一个 Mod11）。
5. **自动检查**：没有循环依赖；每个文件不超过 131,072 B；每个合并文件的预估 olean 低于 900 MiB；有命名冲突的 private 名字自动加后缀。

峰值预估（`est_v10.py`）和实测的偏差在 ±10% 以内。例如 BaseCDPrim 预估 26.1、实测 26.4 GiB；Orb36 预估 27.9、实测 26.3 GiB。

## 4. CI v4 的实测规律

- **内存释放**：Linux 上同一个文件内的内存不会归还，文件峰值约等于这个文件累计的工作量。只有拆到不同文件才能降峰值。编译峰值来自 elaboration 的 `reduce`，不来自内核（加 `-Ddebug.skipKernelTC=true` 后峰值几乎不变）。
- **复核并发和编译峰值的关系**（统计了约 5,500 个公开 job）：

  | 编译峰值 | Leck 复核 |
  | --- | --- |
  | ≤ 29 GiB | `-j4`（rung 1/3） |
  | 30–34 GiB | `-j2` 或 `-j4`（两种都出现过） |
  | 40–44 GiB | `-j2`（rung 1/2） |
  | ≥ 56 GiB | `-j1`（rung 1/1） |

- **复核用时**：`-j4` 时，约为各模块编译墙钟时间总和的 0.15–0.5 倍。本包是 4,633 / 31,474 ≈ 0.15；1e6f86 约 0.27；wanyank 的 6e0f 约 0.35。
- **资源**：GRH worker 每个任务 16 核、64 GiB 内存加 64 GiB zram。编译时限 10,800 s，复核 18,000 s。单个 olean 不超过 1 GiB（超过会被 `SIGXFSZ` 杀掉）。
- **还能提升**：如果把单文件峰值压到约 14 GiB 以下，就能用 `8j/2t` 编译，同样的 Base 模块在 8j/2t 下明显比 4j/1t 快。

## 5. 对后来者的建议

- 动手前先用旧 CI 日志估出新排布的峰值（`est_v10.py`），再用 `sim_sched.py` 模拟调度；本地用占位编译检查依赖。不要在 CI 上试错，重交会取消自己正在跑的 job。
- 排布优化的收益一般是 2–3 倍。要压到个位数 GiB，必须改算法，例如把 Kronecker 塔换成按模数的网格检查，但要警惕单个网格文件过重（有竞争者的 GridPack21 用满了 128 GiB 内存池）。
