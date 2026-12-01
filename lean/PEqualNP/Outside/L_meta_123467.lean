import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123467

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  { gates := [
      ⟨GateOp.or, [9, 1]⟩,
      ⟨GateOp.or, [1, 0]⟩,
      ⟨GateOp.and, [11, 9]⟩,
      ⟨GateOp.or, [5, 10]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.and, [13, 14]⟩
    ]
    output := 15 }

theorem _root_.PEqualNP.Outside.L_meta_123467 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400737 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_123467
