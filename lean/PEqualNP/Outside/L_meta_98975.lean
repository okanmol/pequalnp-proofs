import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98975

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [16] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [17, 15] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 14] }
  ],
  output := 17 }

end PEqualNP.Outside.L_meta_98975

theorem PEqualNP.Outside.L_meta_98975 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (4575446111954665471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18350196683501534376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98975.witness, ?_, by decide, ?_, 17, 19, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98975.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_98975.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
