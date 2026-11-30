import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99091

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 15] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [17] }
  ],
  output := 18 }

end PEqualNP.Outside.L_meta_99091

theorem PEqualNP.Outside.L_meta_99091 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (217038231767823359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17053140164408822784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99091.witness, ?_, by decide, ?_, 18, 15, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99091.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99091.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
