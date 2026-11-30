import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99085

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 12] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [16, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [16] }
  ],
  output := 18 }

end PEqualNP.Outside.L_meta_99085

theorem PEqualNP.Outside.L_meta_99085 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1229782939392628735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16909574044383879168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99085.witness, ?_, by decide, ?_, 18, 17, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99085.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99085.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
