import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99053

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 12] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [15] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [17, 13] }
  ],
  output := 15 }

end PEqualNP.Outside.L_meta_99053

theorem PEqualNP.Outside.L_meta_99053 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (96031190513663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446648008159299584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99053.witness, ?_, by decide, ?_, 15, 18, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99053.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99053.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
