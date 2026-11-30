import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99093

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [12] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 16] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 6] }
  ],
  output := 17 }

end PEqualNP.Outside.L_meta_99093

theorem PEqualNP.Outside.L_meta_99093 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (361718705484543807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18085025368225005760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99093.witness, ?_, by decide, ?_, 17, 14, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99093.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99093.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
