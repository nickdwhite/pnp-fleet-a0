import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_120008 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193507 (5 * i.val + j.val)) C := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [14, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 5] }], output := 19 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide, by decide +kernel⟩
