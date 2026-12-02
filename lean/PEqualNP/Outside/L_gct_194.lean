import PEqualNP.Defs

set_option maxRecDepth 4000

namespace PEqualNP.Outside.L_gct_194

private def mkInj (a0 a1 a2 a3 : Fin 5) (h : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3) : Fin 4 ↪ Fin 5 :=
  ⟨![a0, a1, a2, a3], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

private def grp0 : List (Fin 4 ↪ Fin 5) := [
  mkInj 1 2 3 4 (by decide),
  mkInj 1 2 4 3 (by decide),
  mkInj 1 3 2 4 (by decide),
  mkInj 1 3 4 2 (by decide),
  mkInj 1 4 2 3 (by decide),
  mkInj 1 4 3 2 (by decide),
  mkInj 2 1 3 4 (by decide),
  mkInj 2 1 4 3 (by decide),
  mkInj 2 3 1 4 (by decide),
  mkInj 2 3 4 1 (by decide),
  mkInj 2 4 1 3 (by decide),
  mkInj 2 4 3 1 (by decide),
  mkInj 3 1 2 4 (by decide),
  mkInj 3 1 4 2 (by decide),
  mkInj 3 2 1 4 (by decide),
  mkInj 3 2 4 1 (by decide),
  mkInj 3 4 1 2 (by decide),
  mkInj 3 4 2 1 (by decide),
  mkInj 4 1 2 3 (by decide),
  mkInj 4 1 3 2 (by decide),
  mkInj 4 2 1 3 (by decide),
  mkInj 4 2 3 1 (by decide),
  mkInj 4 3 1 2 (by decide),
  mkInj 4 3 2 1 (by decide)
]

private def grp1 : List (Fin 4 ↪ Fin 5) := [
  mkInj 0 2 3 4 (by decide),
  mkInj 0 2 4 3 (by decide),
  mkInj 0 3 2 4 (by decide),
  mkInj 0 3 4 2 (by decide),
  mkInj 0 4 2 3 (by decide),
  mkInj 0 4 3 2 (by decide),
  mkInj 2 0 3 4 (by decide),
  mkInj 2 0 4 3 (by decide),
  mkInj 2 3 0 4 (by decide),
  mkInj 2 3 4 0 (by decide),
  mkInj 2 4 0 3 (by decide),
  mkInj 2 4 3 0 (by decide),
  mkInj 3 0 2 4 (by decide),
  mkInj 3 0 4 2 (by decide),
  mkInj 3 2 0 4 (by decide),
  mkInj 3 2 4 0 (by decide),
  mkInj 3 4 0 2 (by decide),
  mkInj 3 4 2 0 (by decide),
  mkInj 4 0 2 3 (by decide),
  mkInj 4 0 3 2 (by decide),
  mkInj 4 2 0 3 (by decide),
  mkInj 4 2 3 0 (by decide),
  mkInj 4 3 0 2 (by decide),
  mkInj 4 3 2 0 (by decide)
]

private def grp2 : List (Fin 4 ↪ Fin 5) := [
  mkInj 0 1 3 4 (by decide),
  mkInj 0 1 4 3 (by decide),
  mkInj 0 3 1 4 (by decide),
  mkInj 0 3 4 1 (by decide),
  mkInj 0 4 1 3 (by decide),
  mkInj 0 4 3 1 (by decide),
  mkInj 1 0 3 4 (by decide),
  mkInj 1 0 4 3 (by decide),
  mkInj 1 3 0 4 (by decide),
  mkInj 1 3 4 0 (by decide),
  mkInj 1 4 0 3 (by decide),
  mkInj 1 4 3 0 (by decide),
  mkInj 3 0 1 4 (by decide),
  mkInj 3 0 4 1 (by decide),
  mkInj 3 1 0 4 (by decide),
  mkInj 3 1 4 0 (by decide),
  mkInj 3 4 0 1 (by decide),
  mkInj 3 4 1 0 (by decide),
  mkInj 4 0 1 3 (by decide),
  mkInj 4 0 3 1 (by decide),
  mkInj 4 1 0 3 (by decide),
  mkInj 4 1 3 0 (by decide),
  mkInj 4 3 0 1 (by decide),
  mkInj 4 3 1 0 (by decide)
]

private def grp3 : List (Fin 4 ↪ Fin 5) := [
  mkInj 0 1 2 4 (by decide),
  mkInj 0 1 4 2 (by decide),
  mkInj 0 2 1 4 (by decide),
  mkInj 0 2 4 1 (by decide),
  mkInj 0 4 1 2 (by decide),
  mkInj 0 4 2 1 (by decide),
  mkInj 1 0 2 4 (by decide),
  mkInj 1 0 4 2 (by decide),
  mkInj 1 2 0 4 (by decide),
  mkInj 1 2 4 0 (by decide),
  mkInj 1 4 0 2 (by decide),
  mkInj 1 4 2 0 (by decide),
  mkInj 2 0 1 4 (by decide),
  mkInj 2 0 4 1 (by decide),
  mkInj 2 1 0 4 (by decide),
  mkInj 2 1 4 0 (by decide),
  mkInj 2 4 0 1 (by decide),
  mkInj 2 4 1 0 (by decide),
  mkInj 4 0 1 2 (by decide),
  mkInj 4 0 2 1 (by decide),
  mkInj 4 1 0 2 (by decide),
  mkInj 4 1 2 0 (by decide),
  mkInj 4 2 0 1 (by decide),
  mkInj 4 2 1 0 (by decide)
]

private def grp4 : List (Fin 4 ↪ Fin 5) := [
  mkInj 0 1 2 3 (by decide),
  mkInj 0 1 3 2 (by decide),
  mkInj 0 2 1 3 (by decide),
  mkInj 0 2 3 1 (by decide),
  mkInj 0 3 1 2 (by decide),
  mkInj 0 3 2 1 (by decide),
  mkInj 1 0 2 3 (by decide),
  mkInj 1 0 3 2 (by decide),
  mkInj 1 2 0 3 (by decide),
  mkInj 1 2 3 0 (by decide),
  mkInj 1 3 0 2 (by decide),
  mkInj 1 3 2 0 (by decide),
  mkInj 2 0 1 3 (by decide),
  mkInj 2 0 3 1 (by decide),
  mkInj 2 1 0 3 (by decide),
  mkInj 2 1 3 0 (by decide),
  mkInj 2 3 0 1 (by decide),
  mkInj 2 3 1 0 (by decide),
  mkInj 3 0 1 2 (by decide),
  mkInj 3 0 2 1 (by decide),
  mkInj 3 1 0 2 (by decide),
  mkInj 3 1 2 0 (by decide),
  mkInj 3 2 0 1 (by decide),
  mkInj 3 2 1 0 (by decide)
]

private def allInj : List (Fin 4 ↪ Fin 5) := grp0 ++ grp1 ++ grp2 ++ grp3 ++ grp4

private lemma allInj_nodup : allInj.Nodup := by decide

private lemma mem_allInj (f : Fin 4 ↪ Fin 5) : f ∈ allInj := by
  have hne : f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧ f 2 ≠ f 3 :=
    ⟨f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
     f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide)⟩
  have hf : f = mkInj (f 0) (f 1) (f 2) (f 3) hne := by
    ext i; fin_cases i <;> rfl
  rw [hf]
  have hall : ∀ (a0 a1 a2 a3 : Fin 5)
      (h : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3),
      mkInj a0 a1 a2 a3 h ∈ allInj := by decide
  exact hall (f 0) (f 1) (f 2) (f 3) hne

private def entry (c d : ℂ) (j : Fin 4) (r : Fin 5) : ℂ :=
  1 + (if r.val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0) else c * (if j.val = r.val then (1 : ℂ) else if j.val = (r.val + 1) % 4 then Complex.I else if j.val = (r.val + 2) % 4 then -Complex.I else -1))

private def term (c d : ℂ) (f : Fin 4 ↪ Fin 5) : ℂ :=
  ∏ j : Fin 4, entry c d j (f j)

private lemma term_mkInj (c d : ℂ) (a0 a1 a2 a3 : Fin 5) (h) :
    term c d (mkInj a0 a1 a2 a3 h) = entry c d 0 a0 * entry c d 1 a1 * entry c d 2 a2 * entry c d 3 a3 := by
  simp only [term, Fin.prod_univ_four]; rfl

private lemma sum_grp0 (c d : ℂ) : (grp0.map (term c d)).sum = 24 - 2 * c * Complex.I * d + 2 * c * d + 4 * c ^ 2 * d - 2 * c ^ 3 * Complex.I * d - 2 * c ^ 3 * d := by
  simp only [grp0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term_mkInj, entry]
  norm_num
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  ring

private lemma sum_grp1 (c d : ℂ) : (grp1.map (term c d)).sum = 24 - 4 * c * d + 4 * c ^ 3 * Complex.I * d := by
  simp only [grp1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term_mkInj, entry]
  norm_num
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  ring

private lemma sum_grp2 (c d : ℂ) : (grp2.map (term c d)).sum = 24 - 2 * c * Complex.I * d + 2 * c * d - 4 * c ^ 2 * d - 2 * c ^ 3 * Complex.I * d - 2 * c ^ 3 * d := by
  simp only [grp2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term_mkInj, entry]
  norm_num
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  ring

private lemma sum_grp3 (c d : ℂ) : (grp3.map (term c d)).sum = 24 + 4 * c * Complex.I * d + 4 * c ^ 3 * d := by
  simp only [grp3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term_mkInj, entry]
  norm_num
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  ring

private lemma sum_grp4 (c d : ℂ) : (grp4.map (term c d)).sum = 24 := by
  simp only [grp4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term_mkInj, entry]
  norm_num
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  ring

theorem _root_.PEqualNP.Outside.L_gct_194 :
∀ c d : ℂ, (∑ f : Fin 4 ↪ Fin 5, ∏ j : Fin 4, (1 + (if (f j).val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0) else c * (if j.val = (f j).val then (1 : ℂ) else if j.val = ((f j).val + 1) % 4 then Complex.I else if j.val = ((f j).val + 2) % 4 then -Complex.I else -1)))) = 120 := by
  intro c d
  have huniv : (Finset.univ : Finset (Fin 4 ↪ Fin 5)) = allInj.toFinset := by
    ext f; simp only [Finset.mem_univ, List.mem_toFinset, true_iff]; exact mem_allInj f
  change (∑ f : Fin 4 ↪ Fin 5, term c d f) = 120
  rw [huniv, List.sum_toFinset _ allInj_nodup]
  simp only [allInj, List.map_append, List.sum_append, sum_grp0, sum_grp1, sum_grp2, sum_grp3, sum_grp4]
  ring

end PEqualNP.Outside.L_gct_194
