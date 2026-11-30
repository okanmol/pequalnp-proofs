import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99017

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [12] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 12] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 15] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [12] }
  ],
  output := 13 }

end PEqualNP.Outside.L_meta_99017

theorem PEqualNP.Outside.L_meta_99017 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (18825701438271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446723048984857792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99017.witness, ?_, by decide, ?_, 13, 16, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99017.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99017.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
