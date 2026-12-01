import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5130

theorem hullPointDiffers {n k : ℕ} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (c : (Fin n → Bool) → ZMod k)
    (hc0 : (∑ p ∈ R, c p) = 1)
    (hci : ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) = (if x i then (1 : ZMod k) else 0))
    (hxR : x ∉ R)
    (inst : (y : Fin n → Bool) → Decidable (∃ c : (Fin n → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) = (if y i then (1 : ZMod k) else 0))) :
    ¬ (R = @Finset.filter (Fin n → Bool) (fun y => ∃ c : (Fin n → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) = (if y i then (1 : ZMod k) else 0)) inst Finset.univ) := by
  intro h
  apply hxR
  have hm : x ∈ @Finset.filter (Fin n → Bool) (fun y => ∃ c : (Fin n → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) = (if y i then (1 : ZMod k) else 0)) inst Finset.univ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hc0, hci⟩⟩
  rw [← h] at hm
  exact hm

end PEqualNP.Outside.L_lib_5130

open PEqualNP.Outside.L_lib_5130 in
set_option maxRecDepth 8000 in
theorem PEqualNP.Outside.L_lib_5130 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  dsimp only at h
  exact hullPointDiffers (Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))) (fun i : Fin 7 => ([true, false, false, false, false, false, false] : List Bool).getD i.val false) (fun p : Fin 7 → Bool => ([1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List (ZMod 2)).getD (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0) 0) (by decide) (fun i => by decide +revert) (by decide) _ h
