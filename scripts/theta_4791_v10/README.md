# θ 4791 layout scripts (opt_v3 → v10)

These are the scripts used to turn this repository's `Task4791bc7b846a11d507c88136` (`opt_v3`) into the bundle accepted by CI. Background and measurements: [`docs/theta-4791-v10-layout.md`](../../docs/theta-4791-v10-layout.md).

- **The scripts change only layout.** They move and split declarations, merge files, and rename imports. They never change a statement or the mathematics.
- **The accepted 128-file result is in the main repository.** It is under [`lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136/`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/0c8638200999e60fd0daa867c01335fdf1445a0c/lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136) at commit `0c86382`. Use it as the reference output.
- **Python 3, standard library only.** Run with `python -I`.

| Script | Step |
| --- | --- |
| `transform_bundle.py` | v1–v5: split heavy cached declarations. `real NOCR=1 BUDGET=<json>` keeps the row cache out and caps per-file olean growth; `stub` emits sorry stubs for a fast local dependency check. |
| `slice_towers.py` | Split tower levels of `Orb01`–`Orb20` into evaluation and interpolation slices. Use `IO=0 OLMAX=930`: interp-only slicing with more than 2 slices blew up memory on CI, so v8 keeps only full-evaluation checkpoints. |
| `split_mod.py`, `patch_api.py` | v6: add `directModRawOKL` (class-list form) to `BaseCDModAPI` and split `Mod01`–`Mod04` into class groups. Class groups did **not** lower the Mod peaks; v9 replaces this for Mod03. |
| `make_v9.py` | v8 → v9: spread Mod03's residue-class checks by items over Mod03 and Mod05–Mod09. |
| `make_v10.py` | v9 → v10: free file slots by merging light Root/Div/Base files, split heavy Orbs by orbit (new Orb49–58) and at tower level `cA4` (new Orb59–63), and spread Mod04 over Mod04/12/13. It checks import cycles, the 131,072-byte file limit and an olean estimate below 900 MiB. `--dry` prints the plan only. |
| `layout_info.py` | Dump per-file imports, names and CI wall/peak/olean to JSON. |
| `est_v10.py` | Estimate per-module wall and peak for a new layout from an earlier CI log. |
| `sim_sched.py` | Simulate the CI schedule (makespan at N lanes, critical path) from those estimates. |

```sh
# examples; <dir> is .../lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136
python -I make_v9.py  <v8 dir> <v9 dir>
python -I make_v10.py <v9 dir> <v10 dir> <v8_ci_log.txt> --dry
python -I make_v10.py <v9 dir> <v10 dir> <v8_ci_log.txt>
python -I est_v10.py  <v8_ci_log.txt> <v10 dir> est_v10.json
python -I sim_sched.py <v8_ci_log.txt> <v10 dir> 4 est_v10.json
```

Note on reproducing v8: our v8 was assembled from several runs, not one command:

- `BaseCDPrim` from the v4 run (`transform_bundle.py`);
- `Orb21`–`Orb48` from the `NOCR=1` run;
- `Mod01`–`Mod04` from `split_mod.py`;
- `Orb01`–`Orb20` from `slice_towers.py IO=0 OLMAX=930`.

The CI logs that `est_v10.py` reads are the public Goldbach CI v4 job logs (`https://ci.goldbach.tech/monitor/api/public/v1/jobs/<job_id>/log`).

Scripts by grass2333, MIT License, same as this repository.
