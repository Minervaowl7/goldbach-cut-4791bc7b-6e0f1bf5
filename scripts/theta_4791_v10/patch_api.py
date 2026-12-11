"""v6: add the class-list form directModRawOKL, directModRawOKL_append and directModRawOK_of_L
to BaseCDModAPI.lean of a 4791 bundle (rewritten in place). Usage: python -I patch_api.py <BaseCDModAPI.lean>
"""
import sys, re
path = sys.argv[1]
src = open(path, encoding="utf-8").read()
start = src.index("def directModRawOK (tk nCells q : ℕ)")
end_ = src.index("theorem lowBand_of_direct")
body = src[start:end_]
old_cop = "    let cop := (List.range q).filter (fun a => decide (a.Coprime q))\n"
assert body.count(old_cop) == 1
L = body.replace("def directModRawOK (tk nCells q : ℕ) (tw : TierWords tk) (pr : PrimResult) (bias : ℕ × ℕ × ℕ × ℕ)\n    (rawItems : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool))) : Bool :=",
                 "def directModRawOKL (tk nCells q : ℕ) (tw : TierWords tk) (pr : PrimResult) (bias : ℕ × ℕ × ℕ × ℕ)\n    (rawItems : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool))) (cls : List ℕ) : Bool :=")
assert L != body
L = L.replace(old_cop, "    let cop := cls\n")
lemmas = """theorem directModRawOK_eq_L (tk nCells q : ℕ) (tw : TierWords tk) (pr : PrimResult) (bias : ℕ × ℕ × ℕ × ℕ)
    (rawItems : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool))) :
    directModRawOK tk nCells q tw pr bias rawItems =
      directModRawOKL tk nCells q tw pr bias rawItems ((List.range q).filter (fun a => decide (a.Coprime q))) := rfl
theorem directModRawOKL_append {tk nCells q : ℕ} {tw : TierWords tk} {pr : PrimResult} {bias : ℕ × ℕ × ℕ × ℕ}
    {rawItems : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool))} {c1 c2 : List ℕ}
    (h1 : directModRawOKL tk nCells q tw pr bias rawItems c1 = true)
    (h2 : directModRawOKL tk nCells q tw pr bias rawItems c2 = true) :
    directModRawOKL tk nCells q tw pr bias rawItems (c1 ++ c2) = true := by
  unfold directModRawOKL at h1 h2 ⊢
  simp only [load_eq, loadPair_eq, loadDirectItems_eq] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢
  · rw [List.all_append, h1, h2]; rfl
theorem directModRawOK_of_L {tk nCells q : ℕ} {tw : TierWords tk} {pr : PrimResult} {bias : ℕ × ℕ × ℕ × ℕ}
    {rawItems : List (List (ℕ × ℕ × ℕ × ℕ) × (ℕ → List ℤ × Bool))} {cls : List ℕ}
    (h : directModRawOKL tk nCells q tw pr bias rawItems cls = true)
    (hcls : (List.range q).filter (fun a => decide (a.Coprime q)) = cls) :
    directModRawOK tk nCells q tw pr bias rawItems = true := by
  rw [directModRawOK_eq_L, hcls]; exact h
"""
src = src[:end_] + L + lemmas + src[end_:]
open(path, "w", encoding="utf-8", newline="\n").write(src)
print("ok", len(src.encode()))
