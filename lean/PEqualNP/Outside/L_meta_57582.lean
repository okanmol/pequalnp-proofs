import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57582

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [15] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 13] }
  ],
  output := 17 }

end PEqualNP.Outside.L_meta_57582

theorem PEqualNP.Outside.L_meta_57582 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549167 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57582.witness, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_57582.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
