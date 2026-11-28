import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57859

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 17] }
  ],
  output := 18 }

end PEqualNP.Outside.L_meta_57859

theorem PEqualNP.Outside.L_meta_57859 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147640 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57859.witness, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_57859.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
