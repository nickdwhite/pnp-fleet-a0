import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75364 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33545711 (5 * i.val + j.val)) C := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [17, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [18] }], output := 19 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide, by decide +kernel⟩
