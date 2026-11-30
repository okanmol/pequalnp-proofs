import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99063

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [14, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [17] }
  ],
  output := 18 }

end PEqualNP.Outside.L_meta_99063

theorem PEqualNP.Outside.L_meta_99063 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (18824842645791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446724973664988320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99063.witness, ?_, by decide, ?_, 18, 16, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99063.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99063.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
