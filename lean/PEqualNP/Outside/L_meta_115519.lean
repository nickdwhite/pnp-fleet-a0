import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115519

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and,[3,0]⟩, ⟨.or,[7,1]⟩, ⟨.or,[2,8]⟩, ⟨.or,[5,3]⟩, ⟨.and,[4,5]⟩, ⟨.and,[9,11]⟩, ⟨.or,[12,6]⟩, ⟨.or,[4,10]⟩, ⟨.and,[13,14]⟩],15⟩

end PEqualNP.Outside.L_meta_115519

open PEqualNP.Outside.L_meta_115519 in
theorem PEqualNP.Outside.L_meta_115519 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759381685141887778816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
