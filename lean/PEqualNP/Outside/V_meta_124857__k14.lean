import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124857__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def buildN : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => buildN k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, buildN k nu (insert z av)) ∨
      (0 < nu ∧ ∃ a ∈ av, ∃ z ∈ uop a, buildN k (nu - 1) (insert z av))
def reachAvN : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, _, av0, av => av ⊆ av0
  | u + 1, un, av0, av => reachAvN u un av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAvN u un (insert z av0) av) ∨
      (0 < un ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAvN u (un - 1) (insert z av0) av)
def stepOkN (isU : Bool) (A : Finset α) (z : α) : Prop :=
  match isU with
  | false => ∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b
  | true => ∃ a, A = {a} ∧ z ∈ uop a
def liveStepN (isU : Bool) (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOkN bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTraceN : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s',
      (liveStepN bop uop false s z s' ∧ liveTraceN nu zs s') ∨
      (0 < nu ∧ liveStepN bop uop true s z s' ∧ liveTraceN (nu - 1) zs s')
variable {bop uop goal}
theorem buildN_mono_nu {k nu1 nu2 : ℕ} {av : Finset α} (h : buildN bop uop goal k nu1 av) (hle : nu1 ≤ nu2) :
    buildN bop uop goal k nu2 av := by
  induction k generalizing nu1 nu2 av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, ih tail (by omega)⟩)
theorem buildN_mono {k n nu1 nu2 : ℕ} {av : Finset α} (h : buildN bop uop goal k nu1 av)
    (hle : k ≤ n) (hnu : nu1 ≤ nu2) : buildN bop uop goal n nu2 av := by
  have h1 : buildN bop uop goal k nu2 av := buildN_mono_nu h hnu
  induction hle with
  | refl => exact h1
  | step _ ih => exact Or.inl ih
theorem buildN_subset {k nu : ℕ} {av1 av2 : Finset α} (h : buildN bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    buildN bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨hpos, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAvN_mono_un {u un1 un2 : ℕ} {av0 av : Finset α}
    (h : reachAvN bop uop u un1 av0 av) (hle : un1 ≤ un2) : reachAvN bop uop u un2 av0 av := by
  induction u generalizing un1 un2 av0 with
  | zero => exact h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, ih tail (by omega)⟩)
theorem reachAvN_subset_right {u un : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAvN bop uop u un av0 av1) (hsub : av2 ⊆ av1) : reachAvN bop uop u un av0 av2 := by
  induction u generalizing un av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hpos, a, ha, z, hz, ih tail⟩)
theorem reachAvN_buildN {u un m mn : ℕ} {av0 av : Finset α}
    (hr : reachAvN bop uop u un av0 av) (hb : buildN bop uop goal m mn av) :
    buildN bop uop goal (u + m) (un + mn) av0 := by
  induction u generalizing un av0 with
  | zero => simpa using buildN_mono_nu (buildN_subset hb hr) (Nat.le_add_left mn un)
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · have hsub : un - 1 + mn = un + mn - 1 := by omega
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, hsub ▸ ih tail⟩)
theorem reachAvN_snoc_noop {u un : ℕ} {av0 av : Finset α} (h : reachAvN bop uop u un av0 av) :
    reachAvN bop uop (u + 1) un av0 av := Or.inl h
theorem reachAvN_snoc_bop {u un : ℕ} {av0 av : Finset α} (h : reachAvN bop uop u un av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAvN bop uop (u + 1) un av0 (insert z av) := by
  induction u generalizing un av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hpos, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hpos, x, hx, w, hw, ih tail⟩)
theorem reachAvN_snoc_uop {u un : ℕ} {av0 av : Finset α} (h : reachAvN bop uop u un av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAvN bop uop (u + 1) (un + 1) av0 (insert z av) := by
  induction u generalizing un av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hpos, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · have heq : (un - 1) + 1 = un := by omega
      exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un, x, hx, w, hw, by simpa [heq] using ih tail⟩)
theorem liveStepN_reachAvN {u un : ℕ} {av0 s s' : Finset α} {z : α} {isU : Bool}
    (hr : reachAvN bop uop u un av0 s) (hs : liveStepN bop uop isU s z s') :
    reachAvN bop uop (u + 1) (un + isU.toNat) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU with
  | false =>
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAvN_subset_right (reachAvN_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  | true =>
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAvN_subset_right (reachAvN_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem liveTraceN_mono_nu {nu1 nu2 : ℕ} {zs : List α} {s : Finset α}
    (h : liveTraceN bop uop goal nu1 zs s) (hle : nu1 ≤ nu2) :
    liveTraceN bop uop goal nu2 zs s := by
  induction zs generalizing nu1 nu2 s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨hst, htl⟩ | ⟨hpos, hst, htl⟩⟩
    · exact ⟨s', Or.inl ⟨hst, ih htl hle⟩⟩
    · exact ⟨s', Or.inr ⟨by omega, hst, ih htl (by omega)⟩⟩
theorem compress_traceN {k nu : ℕ} {av : Finset α} (h : buildN bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTraceN bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          Or.inl ⟨⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTraceN_mono_nu htr (by omega)⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          Or.inr ⟨hpos, ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTraceN_to_buildN {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) :
    buildN bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, hok, _, hseq, rfl⟩, htl⟩ | ⟨hpos, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩⟩
    · have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, buildN_subset hb hsub⟩)
    · have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      rcases hok with ⟨a, rfl, hz⟩
      exact Or.inr (Or.inr ⟨hpos, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, buildN_subset hb hsub⟩)
theorem liveTraceN_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, _⟩, hout, rfl, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, _⟩, hout, rfl, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a, b} : Finset α) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a} : Finset α) rest
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTraceN_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, hz⟩, _, rfl, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, hz⟩, _, rfl, rfl⟩, htl⟩⟩
    · obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem liveTraceN_zero_mono (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, hz⟩, _, rfl, rfl⟩, htl⟩ | ⟨hpos, _, _⟩⟩
    · obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · exact absurd hpos (Nat.not_lt_zero 0)
theorem liveTraceN_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, hz⟩, hout, rfl, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, _⟩, hout, rfl, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a, b} : Finset α) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a} : Finset α) rest
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def liveStepPorN (isU : Bool) (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOkN bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePorN : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s',
      (liveStepPorN bop uop false ls s z s' ∧ livePorN nu z zs s') ∨
      (0 < nu ∧ liveStepPorN bop uop true ls s z s' ∧ livePorN (nu - 1) z zs s')
variable {bop uop goal}
theorem livePorN_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePorN bop uop goal nu ls zs s) :
    liveTraceN bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩ | ⟨hpos, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩⟩
    · exact ⟨s', Or.inl ⟨⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩⟩
    · exact ⟨s', Or.inr ⟨hpos, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩⟩
theorem livePorN_tight_zero {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : livePorN bop uop goal nu ls zs s) (hc : s.card = zs.length + 1) :
    livePorN bop uop goal 0 ls zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, hok, hpc, hout, hs, rfl⟩, htl⟩ | ⟨_, ⟨A, rest, hok, _, hout, hs, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have ht := liveTraceN_card (livePorN_to_trace htl); rw [Finset.card_insert_of_notMem hzr] at ht
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; rw [hs] at hc; simp only [List.length_cons] at hc; omega
      exact ⟨insert z rest, Or.inl ⟨⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, hpc, hout, hs, rfl⟩, ih htl hcard'⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have ht := liveTraceN_card (livePorN_to_trace htl); rw [Finset.card_insert_of_notMem hzr] at ht
      rcases hok with ⟨a, rfl, _⟩
      have hu := Finset.card_union_le ({a} : Finset ℕ) rest
      rw [hs] at hc; simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
lemma swap_or_shortenN {isU1 isU2 : Bool} {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStepN bop uop isU1 s0 z1 s1) (h2 : liveStepN bop uop isU2 s1 z2 s2)
    (hnot : ¬ liveStepPorN bop uop isU2 z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStepN bop uop isU1 s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStepN bop uop isU2 s0 z2 sm ∧ liveStepN bop uop isU1 sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]
def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False
lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReachN (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : ℕ → List ℕ → Finset ℕ → Finset ℕ → Prop
  | un, [], s0, s => un = 0 ∧ s = s0
  | un, z :: zs, s0, s => ∃ sm,
      (liveStepN bop uop false s0 z sm ∧ traceReachN bop uop un zs sm s) ∨
      (0 < un ∧ liveStepN bop uop true s0 z sm ∧ traceReachN bop uop (un - 1) zs sm s)
lemma traceReachN_append {u1 u2 : ℕ} {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReachN bop uop u1 p s0 s1) (h2 : traceReachN bop uop u2 q s1 s2) :
    traceReachN bop uop (u1 + u2) (p ++ q) s0 s2 := by
  induction p generalizing u1 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | cons z p ih =>
    rcases h1 with ⟨sm, ⟨hs, htr⟩ | ⟨hpos, hs, htr⟩⟩
    · exact ⟨sm, Or.inl ⟨hs, ih htr⟩⟩
    · have heq : (u1 - 1) + u2 = (u1 + u2) - 1 := by omega
      exact ⟨sm, Or.inr ⟨by omega, hs, heq ▸ ih htr⟩⟩
lemma traceReachN_snoc {un : ℕ} {isU : Bool} {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReachN bop uop un p s0 s1) (h2 : liveStepN bop uop isU s1 z s2) :
    traceReachN bop uop (un + isU.toNat) (p ++ [z]) s0 s2 := by
  apply traceReachN_append h1
  cases isU with
  | false => exact ⟨s2, Or.inl ⟨h2, rfl, rfl⟩⟩
  | true => exact ⟨s2, Or.inr ⟨Nat.zero_lt_one, h2, rfl, rfl⟩⟩
lemma traceReachN_to_liveTraceN {u1 u2 : ℕ} {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReachN bop uop u1 p s0 s1) (h2 : liveTraceN bop uop goal u2 q s1) :
    liveTraceN bop uop goal (u1 + u2) (p ++ q) s0 := by
  induction p generalizing u1 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | cons z p ih =>
    rcases h1 with ⟨sm, ⟨hs, htr⟩ | ⟨hpos, hs, htr⟩⟩
    · exact ⟨sm, Or.inl ⟨hs, ih htr⟩⟩
    · have heq : (u1 - 1) + u2 = (u1 + u2) - 1 := by omega
      exact ⟨sm, Or.inr ⟨by omega, hs, heq ▸ ih htr⟩⟩
lemma traceReachN_reachAvN {un : ℕ} {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReachN bop uop un p s0 s) :
    reachAvN bop uop p.length un av0 s := by
  have go : ∀ (p : List ℕ) (u un0 un1 : ℕ) (s1 s2 : Finset ℕ),
      reachAvN bop uop u un0 av0 s1 → traceReachN bop uop un1 p s1 s2 →
      reachAvN bop uop (u + p.length) (un0 + un1) av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u un0 un1 s1 s2 hr htr
      rcases htr with ⟨rfl, rfl⟩; simpa using hr
    | cons z p ih =>
      intro u un0 un1 s1 s2 hr htr
      rcases htr with ⟨sm, ⟨hst, htl⟩ | ⟨hpos, hst, htl⟩⟩
      · have hr' := liveStepN_reachAvN hr hst
        have res := ih (u + 1) un0 un1 sm s2 (by simpa using hr') htl
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
      · have hr' := liveStepN_reachAvN hr hst
        have res := ih (u + 1) (un0 + 1) (un1 - 1) sm s2 (by simpa using hr') htl
        have heq : (un0 + 1) + (un1 - 1) = un0 + un1 := by omega
        rw [heq] at res
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 0 un s0 s hsub h
lemma traceReachN_split_snoc : ∀ (L : List ℕ) (un : ℕ) (z1 : ℕ) (s_cur s : Finset ℕ),
    traceReachN bop uop un (L ++ [z1]) s_cur s →
    ∃ (isU1 : Bool) (u_prev : ℕ) (s_prev : Finset ℕ),
      u_prev + isU1.toNat = un ∧ traceReachN bop uop u_prev L s_cur s_prev ∧ liveStepN bop uop isU1 s_prev z1 s := by
  intro L; induction L with
  | nil =>
    intro un z1 s_cur s hr
    simp only [List.nil_append] at hr
    rcases hr with ⟨sm, ⟨hs1, rfl, rfl⟩ | ⟨hpos, hs1, h0, rfl⟩⟩
    · exact ⟨false, 0, s_cur, rfl, ⟨rfl, rfl⟩, hs1⟩
    · exact ⟨true, 0, s_cur, by simp only [Bool.toNat_true]; omega, ⟨rfl, rfl⟩, hs1⟩
  | cons u us ihp =>
    intro un z1 s_cur s hr
    rcases hr with ⟨sm, ⟨hsu, htr_u⟩ | ⟨hpos, hsu, htr_u⟩⟩
    · obtain ⟨isU1, u_prev, s_prev, hu_eq, htr_p, hst1⟩ := ihp un z1 sm s htr_u
      exact ⟨isU1, u_prev, s_prev, hu_eq, ⟨sm, Or.inl ⟨hsu, htr_p⟩⟩, hst1⟩
    · obtain ⟨isU1, u_prev, s_prev, hu_eq, htr_p, hst1⟩ := ihp (un - 1) z1 sm s htr_u
      exact ⟨isU1, u_prev + 1, s_prev, by omega, ⟨sm, Or.inr ⟨Nat.zero_lt_succ _, hsu, by simpa using htr_p⟩⟩, hst1⟩
lemma suffix_por_of_minN {nu_tot t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTraceN bop uop goal nu_tot zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTraceN bop uop goal nu_tot ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (un_pfx nu_sfx : ℕ) (s : Finset ℕ),
      un_pfx + nu_sfx ≤ nu_tot →
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReachN bop uop un_pfx pfx s0 s →
      liveTraceN bop uop goal nu_sfx sfx s →
      livePorN bop uop goal nu_sfx (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx un_pfx nu_sfx s _ _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
    have mk_step : ∀ (isU2 : Bool) (nu_tl : ℕ) (s_next : Finset ℕ),
        isU2.toNat + nu_tl ≤ nu_sfx →
        liveStepN bop uop isU2 s z2 s_next →
        liveTraceN bop uop goal nu_tl sfx s_next →
        liveStepPorN bop uop isU2 (pfx.getLastD 0) s z2 s_next ∧
        livePorN bop uop goal nu_tl z2 sfx s_next := by
      intro isU2 nu_tl s_next hnu2 hst2 htr_tl
      have hpor2 : liveStepPorN bop uop isU2 (pfx.getLastD 0) s z2 s_next := by
        cases hpeq : pfx.reverse with
        | nil =>
          have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
          subst hp
          rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
          exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
        | cons z1 prev_rev =>
          have hp : pfx = prev_rev.reverse ++ [z1] := by
            have := congrArg List.reverse hpeq; simpa using this
          have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
          rw [hlast]
          by_contra hnot
          obtain ⟨isU1, u_prev, s_prev, hu_eq, hr_prev, hst1⟩ :=
            traceReachN_split_snoc prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
          rcases swap_or_shortenN hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
          · have hr_av : reachAvN bop uop prev_rev.reverse.length u_prev av0 s' :=
              reachAvN_subset_right (traceReachN_reachAvN hs0 hr_prev) hs'sub
            have htr_short : liveTraceN bop uop goal (isU1.toNat + nu_tl) (z1 :: sfx) s' := by
              cases isU1 with
              | false => exact ⟨s_next, Or.inl ⟨hst_short, by simpa using htr_tl⟩⟩
              | true => exact ⟨s_next, Or.inr ⟨by simp only [Bool.toNat_true]; omega, hst_short, by simpa using htr_tl⟩⟩
            have hb_tl : buildN bop uop goal (1 + sfx.length) (isU1.toNat + nu_tl) s' := by
              simpa [Nat.add_comm] using liveTraceN_to_buildN htr_short
            have hb_all : buildN bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu_tot av0 :=
              buildN_mono_nu (reachAvN_buildN hr_av hb_tl) (by omega)
            obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_traceN hb_all
            have hlt_t : zs'.length < t := by
              rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
            exact hmin_len zs' hlt_t s_w hs_w htr_w
          · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
            have htr_tail : liveTraceN bop uop goal (isU2.toNat + (isU1.toNat + nu_tl)) (z2 :: z1 :: sfx) s_prev := by
              have h1 : liveTraceN bop uop goal (isU1.toNat + nu_tl) (z1 :: sfx) sm := by
                cases isU1 with
                | false => exact ⟨s_next, Or.inl ⟨hst_b, by simpa using htr_tl⟩⟩
                | true => exact ⟨s_next, Or.inr ⟨by simp only [Bool.toNat_true]; omega, hst_b, by simpa using htr_tl⟩⟩
              cases isU2 with
              | false => exact ⟨sm, Or.inl ⟨hst_a, by simpa using h1⟩⟩
              | true => exact ⟨sm, Or.inr ⟨by simp only [Bool.toNat_true]; omega, hst_a, by simpa using h1⟩⟩
            have htr_ys : liveTraceN bop uop goal nu_tot ys s0 :=
              liveTraceN_mono_nu (traceReachN_to_liveTraceN hr_prev htr_tail) (by omega)
            have hlen_ys : ys.length = t := by
              rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
            have hlex : listLex ys full_zs := by
              have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
              rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
            exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
      have hreach' : traceReachN bop uop (un_pfx + isU2.toNat) (pfx ++ [z2]) s0 s_next := traceReachN_snoc hreach hst2
      have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
      have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
      have htl_por := ih (pfx ++ [z2]) (un_pfx + isU2.toNat) nu_tl s_next (by omega) heq' hlen hreach' htr_tl
      rw [hlast'] at htl_por
      exact ⟨hpor2, htl_por⟩
    rcases htr with ⟨s_next, ⟨hst2, htr_tl⟩ | ⟨hpos, hst2, htr_tl⟩⟩
    · obtain ⟨hp2, htlp⟩ := mk_step false nu_sfx s_next (by simp) hst2 htr_tl
      exact ⟨s_next, Or.inl ⟨hp2, htlp⟩⟩
    · obtain ⟨hp2, htlp⟩ := mk_step true (nu_sfx - 1) s_next (by simp; omega) hst2 htr_tl
      exact ⟨s_next, Or.inr ⟨hpos, hp2, htlp⟩⟩
theorem exists_min_porN {k nu : ℕ} {av0 : Finset ℕ} (h : buildN bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePorN bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_traceN h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTraceN bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTraceN bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTraceN bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTraceN bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_minN hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor
end Por
section Lists
theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl
theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h
theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp
lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L
def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega
lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp
theorem liveTraceN_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (nu : ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTraceN (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        buildN (bopM M') (uopM M') (target &&& M') m nu av := by
  intro zs; induction zs with
  | nil =>
    intro nu s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro nu s av htr hinv
    rcases htr with ⟨s', ⟨⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ |
                       ⟨hpos, ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih nu (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih nu (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih nu (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, buildN_mono_nu hb' (by omega)⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (nu - 1) (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, buildN_mono_nu hb' (by omega)⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (nu - 1) (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨hpos, a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq
structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl
theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]
def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws
def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp
def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]
def reach1W (nb : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) nb))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (nb : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) nb))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nbw =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nbw) target)
                         (Nat.beq (Nat.lor a.tt nbw) target))))))
               nb)))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT
def mkSufL (d : Bool) : List W → List ℕ
  | [] => []
  | _ :: tl =>
    let rest := mkSufL d tl
    match tl, rest with
    | [], _ => [0]
    | w2 :: _, s2 :: _ => Nat.lor (wsep d w2) s2 :: rest
    | _, [] => [0]
def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut sufPost : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  st (Nat.xor zlo zhi) fun zs1 =>
  st (Nat.land zlo zs1) fun zs0 =>
  st (Nat.lor (Nat.lor pmCut sufPost) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (revK mid post fun m => revK pre m fun r =>
          callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
        (Nat.beq baseZ m60))
      (Nat.ble (Nat.sub sz 1) maxNext))
    (st (Nat.sub pz0 a.c) fun pza =>
     st (Nat.sub pz0 b.c) fun pzb =>
     st (Nat.sub pza b.c) fun pzab =>
     (fun (ok0 okA okB okAB : Bool) =>
       Bool.rec (motive := fun _ => Bool) false
         (revK mid post fun m => revK pre m fun r =>
          (fun (nw : W) =>
           orB (Bool.rec (motive := fun _ => Bool) false (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (nw :: r)) ok0)
           (orB (Bool.rec (motive := fun _ => Bool) false (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (nw :: a :: r)) okA)
           (orB (Bool.rec (motive := fun _ => Bool) false (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (nw :: b :: r)) okB)
                (Bool.rec (motive := fun _ => Bool) false (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (nw :: a :: b :: r)) okAB))))
           ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩)
         (orB ok0 (orB okA (orB okB okAB))))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq baseZ m60) (Nat.ble (Nat.sub sz 1) maxNext))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.lor baseZ sa) m60) (Nat.beq (Nat.land pza guard) guard))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.lor baseZ sb) m60) (Nat.beq (Nat.land pzb guard) guard))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land pzab guard) guard) (Nat.ble (Nat.succ sz) maxNext)))
    (Nat.ble sz maxNext)
def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut sufPost : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
     st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
     st (Nat.lor x y) fun zc =>
     st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
       Bool.rec (motive := fun _ => Bool) false
         (bOneG m60 guard d maxNext sz next a b sa sb pmCut sufPost pre mid post isOr tt x y zc pz0)
         (Nat.beq (Nat.land pz0 guard) guard))
    (isFreshW cell tt ws)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut sufPost : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut sufPost pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)
def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem : List W) (sufs : List ℕ) (mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → List W → ℕ → Bool) (fun _ _ _ => false)
    (fun b post ih sufs mid pmCut =>
      List.rec (motive := fun _ => Bool) false
        (fun sufPost sufsTl _ =>
          st (wsep d b) fun sb =>
            Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) (ih sufsTl (b :: mid) (Nat.lor pmCut sb)) true
                (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut sufPost pre mid post true))
              true
              (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut sufPost pre mid post false))
        sufs)
    rem sufs mid pmCut
def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem : List W) (sufs : List ℕ) (pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → List W → ℕ → Bool) (fun _ _ _ => false)
    (fun a rest ih sufs pre preCut =>
      List.rec (motive := fun _ => Bool) false
        (fun _ sufsTl _ =>
          st (wsep d a) fun sa =>
            Bool.rec (motive := fun _ => Bool) (ih sufsTl (a :: pre) (Nat.lor preCut sa)) true
              (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest sufsTl [] preCut))
        sufs)
    rem sufs pre preCut
def uOneG1 (m60 guard : ℕ) (maxNext sz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (a : W) (preCut0 sufPost0 : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  st (Nat.xor m60 a.lo) fun zlo =>
  st (Nat.xor m60 a.hi) fun zhi =>
  st (Nat.land a.hi a.s1) fun zs0 =>
  st (Nat.lor (Nat.lor preCut0 sufPost0) zs0) fun baseZ0 =>
  st (Nat.sub pz0 a.c) fun pza =>
  (fun (ok0 okA : Bool) =>
    Bool.rec (motive := fun _ => Bool) false
      (revK pre post fun r =>
       (fun (nw : W) =>
         orB (Bool.rec (motive := fun _ => Bool) false (next0 tt pz0 (nw :: r)) ok0)
             (Bool.rec (motive := fun _ => Bool) false (next0 tt pza (nw :: a :: r)) okA))
         ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩)
      (orB ok0 okA))
    (Bool.rec (motive := fun _ => Bool) false (Nat.beq baseZ0 m60) (Nat.ble sz maxNext))
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.lor baseZ0 a.s0) m60) (Nat.beq (Nat.land pza guard) guard))
      (Nat.ble (Nat.succ sz) maxNext))
def uOneL1 (cell m60 guard : ℕ) (maxNext sz pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 sufPost0 : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub pz a.c) fun pz0 =>
      Bool.rec (motive := fun _ => Bool) false
        (uOneG1 m60 guard maxNext sz next0 a preCut0 sufPost0 pre post tt pz0)
        (Nat.beq (Nat.land pz0 guard) guard))
    (isFreshW cell tt ws)
def uOne1 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 sufPost0 : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL1 cell m60 guard maxNext sz pz next0 ws a preCut0 sufPost0 pre post tt)
      (porOk1 ls a.tt tt)
def uAux1 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem : List W) (sufs : List ℕ) (pre : List W) (preCut0 : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → List W → ℕ → Bool) (fun _ _ _ => false)
    (fun a post ih sufs pre preCut0 =>
      List.rec (motive := fun _ => Bool) false
        (fun sufPost0 sufsTl _ =>
          Bool.rec (motive := fun _ => Bool) (ih sufsTl (a :: pre) (Nat.lor preCut0 a.s0)) true
            (uOne1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 sufPost0 pre post))
        sufs)
    rem sufs pre preCut0
def step1F (cell target m60 guard : ℕ) (nk : ℕ) (next0 next1 : ℕ → ℕ → List W → Bool) (nb : Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (bOuter cell m60 guard false maxNext sz ls pz next0 ws ws (mkSufL false ws) [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Bool.rec (motive := fun _ => Bool)
            (orB (bOuter cell m60 guard true maxNext sz ls pz next1 ws ws (mkSufL true ws) [] 0)
                 (uAux1 cell m60 guard maxNext sz ls pz next0 ws ws (mkSufL false ws) [] 0))
            (Bool.rec (motive := fun _ => Bool) false
              (bOuter cell m60 guard false maxNext sz ls pz next0 ws ws (mkSufL false ws) [] 0)
              (Nat.beq (ncuts false ws) m60))
            (Nat.beq sz (Nat.succ maxNext)))
          nb)
def nopt1F (cell target ngoal m60 guard : ℕ) : ℕ → Bool → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
        (fun nb _ _ ws => reach1W nb target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
            (fun nb _ _ ws => reach2W nb cell target ngoal ws)
            (fun k2 _ => step1F cell target m60 guard (Nat.succ (Nat.succ k2)) (ih false) (ih true))
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp
def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsU1One (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut0 : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ0 := Nat.lor (Nat.lor preCut0 (ncuts false post)) zs0
  (if Nat.ble sz maxNext && Nat.beq baseZ0 m60 then [⟨tt, pz0, nw :: r⟩] else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ0 a.s0) m60
   then [⟨tt, pza, nw :: a :: r⟩] else [])
def kidsU1 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut0 =>
    kidsU1One cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post ++
    kidsU1 cell m60 guard maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut0 a.s0)
lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem mkSufL_spec (d : Bool) : ∀ ws : List W,
    mkSufL d ws = match ws with | [] => [] | _ :: tl => ncuts d tl :: mkSufL d tl := by
  intro ws; induction ws with
  | nil => rfl
  | cons _ tl ih =>
    cases tl with
    | nil => rfl
    | cons w2 tl2 =>
      conv_lhs => unfold mkSufL
      simp only [ih]; rfl
lemma bool_guard4 (c0 c1 c2 c3 r0 r1 r2 r3 : Bool) :
    ((c0 || (c1 || (c2 || c3))) && ((c0 && r0) || ((c1 && r1) || ((c2 && r2) || (c3 && r3))))) =
    ((c0 && r0) || ((c1 && r1) || ((c2 && r2) || (c3 && r3)))) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp
lemma bool_guard2 (c0 c1 r0 r1 : Bool) :
    ((c0 || c1) && ((c0 && r0) || (c1 && r1))) = ((c0 && r0) || (c1 && r1)) := by
  cases c0 <;> cases c1 <;> simp
lemma ble_succ_of_false {a b : ℕ} (h : Nat.ble a b = false) : Nat.ble (Nat.succ a) b = false := by
  cases h2 : Nat.ble (Nat.succ a) b
  · rfl
  · exfalso
    have h1 := Nat.ble_eq.mp h2
    have h0 : a ≤ b := by omega
    rw [Nat.ble_eq.mpr h0] at h
    exact Bool.noConfusion h
theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (ncuts d post) pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.land a.tt b.tt) ws
      · cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard <;> simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
        · simp
        · cases hle : Nat.ble sz maxNext
          · have hle2 := ble_succ_of_false hle
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hle2, List.any_append, List.any_nil, Bool.or_assoc, if_bool_any, hd, Bool.false_and, Bool.or_false, Bool.and_assoc]
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc, if_bool_any, hd, Bool.true_and]
            rw [bool_guard4]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.lor a.tt b.tt) ws
      · cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard <;> simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
        · simp
        · cases hle : Nat.ble sz maxNext
          · have hle2 := ble_succ_of_false hle
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hle2, List.any_append, List.any_nil, Bool.or_assoc, if_bool_any, hd, Bool.false_and, Bool.or_false, Bool.and_assoc]
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc, if_bool_any, hd, Bool.true_and]
            rw [bool_guard4]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem (mkSufL d rem) mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    rw [mkSufL_spec d (b :: post)]
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (mkSufL d post) (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (ncuts d post) pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (ncuts d post) pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem (mkSufL d rem) pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    rw [mkSufL_spec d (a :: rest)]
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (mkSufL d rest) (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest (mkSufL d rest) [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne1_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut0 : ℕ) (pre post : List W) :
    uOne1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 (ncuts false post) pre post =
      (kidsU1One cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any
        (fun s => next0 s.ls s.pz s.ws) := by
  unfold uOne1 uOneL1 uOneG1 kidsU1One
  simp only [st_eq, brec, revK_eq, orB_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases isFreshW cell (Nat.xor cell a.tt) ws
    · cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard <;> simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, List.any_cons, List.any_nil, Bool.or_false]
        rw [bool_guard2]; simp only [Bool.and_assoc]
theorem uAux1_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut0,
      uAux1 cell m60 guard maxNext sz ls pz next0 ws rem (mkSufL false rem) pre preCut0 =
        (kidsU1 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s => next0 s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut0
    rw [mkSufL_spec false (a :: post)]
    change Bool.rec (motive := fun _ => Bool)
      (uAux1 cell m60 guard maxNext sz ls pz next0 ws post (mkSufL false post) (a :: pre) (Nat.lor preCut0 a.s0)) true
      (uOne1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 (ncuts false post) pre post) = _
    rw [brec, ih, uOne1_eq]
    simp only [kidsU1, List.any_append]
    cases (kidsU1One cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any (fun s => next0 s.ls s.pz s.ws) <;> simp
theorem step1F_eq (cell target m60 guard : ℕ) (nk : ℕ) (next0 next1 : ℕ → ℕ → List W → Bool) (nb : Bool) (st0 : St) :
    step1F cell target m60 guard nk next0 next1 nb st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws ||
        if !nb || Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk)) then
          if Nat.beq (ncuts false st0.ws) m60 then
            (kidsBOuter cell m60 guard false (Nat.succ nk) (lenW st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s => next0 s.ls s.pz s.ws)
          else false
        else
          (kidsBOuter cell m60 guard true (Nat.succ nk) (lenW st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s => next1 s.ls s.pz s.ws) ||
          (kidsU1 cell m60 guard (Nat.succ nk) (lenW st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s => next0 s.ls s.pz s.ws)) := by
  unfold step1F
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux1_eq]
  congr 1
  cases nb
  · simp
  · cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
    · simp
    · cases Nat.beq (ncuts false st0.ws) m60 <;> simp
def kids1St (cell m60 guard nk : ℕ) (p : Bool × St) : List (Bool × St) :=
  let sz := lenW p.2.ws
  let maxNext := Nat.succ nk
  if !p.1 || Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false p.2.ws) m60 then
      (kidsBOuter cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s => (false, s))
    else []
  else
    (kidsBOuter cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s => (true, s)) ++
    (kidsU1 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s => (false, s))
theorem nopt1F_step_expandP (cell target ngoal m60 guard k2 : ℕ) (ps : List (Bool × St))
    (hgoal : ps.all (fun p => !isGoalW target p.2.ws) = true)
    (hkids : (ps.flatMap (kids1St cell m60 guard (Nat.succ (Nat.succ k2)))).all
      (fun q => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws) = true) :
    ps.all (fun p => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws) = true := by
  rw [List.all_eq_true] at hgoal hkids ⊢
  intro p hp
  have hg := hgoal p hp
  simp only [Bool.not_eq_true'] at hg ⊢
  change step1F cell target m60 guard (Nat.succ (Nat.succ k2))
    (nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) false)
    (nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) true)
    p.1 p.2.ls p.2.pz p.2.ws = false
  rw [step1F_eq, hg, Bool.false_or]
  have hall : ∀ q ∈ kids1St cell m60 guard (Nat.succ (Nat.succ k2)) p,
      nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws = false := by
    intro q hq
    have h1 := hkids q (List.mem_flatMap.mpr ⟨p, hp, hq⟩)
    simpa [Bool.not_eq_true'] using h1
  unfold kids1St at hall
  by_cases hc : (!p.1 || Nat.beq (lenW p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))) = true
  · simp only [hc, ↓reduceIte] at hall ⊢
    by_cases hm : Nat.beq (ncuts false p.2.ws) m60 = true
    · simp only [hm, ↓reduceIte] at hall ⊢
      rw [Bool.eq_false_iff]; intro hany
      obtain ⟨s, hs, htrue⟩ := List.any_eq_true.mp hany
      exact absurd (hall (false, s) (List.mem_map.mpr ⟨s, hs, rfl⟩)) (by rw [htrue]; decide)
    · simp [hm]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hall ⊢
    rw [Bool.or_eq_false_iff]
    constructor
    · rw [Bool.eq_false_iff]; intro hany
      obtain ⟨s, hs, htrue⟩ := List.any_eq_true.mp hany
      exact absurd (hall (true, s) (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))) (by rw [htrue]; decide)
    · rw [Bool.eq_false_iff]; intro hany
      obtain ⟨s, hs, htrue⟩ := List.any_eq_true.mp hany
      exact absurd (hall (false, s) (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))) (by rw [htrue]; decide)
theorem nopt1F_step_expand (cell target ngoal m60 guard k2 : ℕ) (rs : List St)
    (hgoal : rs.all (fun s => !isGoalW target s.ws) = true)
    (hkids : (rs.flatMap (fun s => kids1St cell m60 guard (Nat.succ (Nat.succ k2)) (true, s))).all
      (fun q => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws) = true) :
    rs.all (fun s => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws) = true := by
  have h1 := nopt1F_step_expandP cell target ngoal m60 guard k2 (rs.map (fun s => (true, s)))
    (by simpa [List.all_map, Function.comp] using hgoal)
    (by simpa [List.flatMap_map, Function.comp] using hkids)
  simpa [List.all_map, Function.comp] using h1
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)
end FastEval
section Soundness
def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b
lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_liveN {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTraceN_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_liveN0 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTraceN_zero_mono (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_liveN {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k nu : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTraceN_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTraceN_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTraceN_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (nu : ℕ) (s : Finset ℕ), liveTraceN (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro nu s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro nu s htr hc
    rcases htr with ⟨s', ⟨⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htcard := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTraceN_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih nu (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htcard := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTraceN_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_liveN {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k nu : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTraceN_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_liveN hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTraceN_slack1_split hp zs nu (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma reach1W_complete {M target : ℕ} {nb : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTraceN (bopM M) (uopM M) target nb.toNat zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W nb target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ |
                       ⟨hpos, ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩⟩
    · change insert z rest = {target} at htl
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hr0 : rest = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr0
      have hzg : z = target := Finset.singleton_injective (by simpa using htl)
      subst hzg
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · cases nb with
      | false => simp at hpos
      | true =>
        change insert z rest = {target} at htl
        have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
        have hr0 : rest = ∅ := by
          have hc := congrArg Finset.card htl
          rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
          exact Finset.card_eq_zero.mp (by omega)
        subst hr0
        have hzg : z = target := Finset.singleton_injective (by simpa using htl)
        subst hzg
        have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
        obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
        simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
        have hae : a = M ^^^ z := by
          have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
        simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M target : ℕ} {nb : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTraceN (bopM M) (uopM M) target nb.toNat zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W nb M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTraceN_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      have hex2 : ∃ isU1 isU2 s1 s2,
          isU1.toNat + isU2.toNat ≤ nb.toNat ∧
          liveStepN (bopM M) (uopM M) isU1 (ws.map W.tt).toFinset z1 s1 ∧
          liveStepN (bopM M) (uopM M) isU2 s1 z2 s2 ∧ s2 = {target} := by
        rcases h with ⟨s1, ⟨hs1, ⟨s2, ⟨hs2, htl⟩ | ⟨hp2, hs2, htl⟩⟩⟩ | ⟨hp1, hs1, ⟨s2, ⟨hs2, htl⟩ | ⟨hp2, hs2, htl⟩⟩⟩⟩
        · exact ⟨false, false, s1, s2, by simp, hs1, hs2, htl⟩
        · exact ⟨false, true, s1, s2, by simp; omega, hs1, hs2, htl⟩
        · exact ⟨true, false, s1, s2, by simp; omega, hs1, hs2, htl⟩
        · exact ⟨true, true, s1, s2, by cases nb <;> simp at hp1 hp2, hs1, hs2, htl⟩
      obtain ⟨isU1, isU2, s1, s2, hnu12, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩ := hex2
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        cases isU1
        · rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases isU1 with
        | false =>
          exfalso; rcases hok1 with ⟨a, b, hab, rfl, _⟩
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        | true =>
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := (Finset.mem_singleton.mp (hxfs ▸ Finset.mem_union_left _ (by simp))).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := fun u hu => by
            have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases isU2 with
          | false =>
            exfalso; rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          | true =>
            cases nb <;> simp at hnu12
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases isU1 with
        | false =>
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          cases isU2 with
          | false =>
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          | true =>
            cases nb with
            | false => simp at hnu12
            | true =>
              rcases hok2 with ⟨u, rfl, hz2⟩
              have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
              have hz2_eq : z1 = M ^^^ target := by
                have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
                rw [← hu_eq] at h1
                have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
              simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
              rcases hz1_op with he | he
              · right; right; right; right; left; exact he.symm.trans hz2_eq
              · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        | true =>
          cases nb with
          | false => simp at hnu12
          | true =>
            cases isU2 with
            | true => simp at hnu12
            | false =>
              rcases hok1 with ⟨a, rfl, hz1⟩
              rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
              have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
              have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
              have hz1_uv : z1 = u ∨ z1 = v := by
                have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
                simpa using this
              have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
                rcases hz1_uv with rfl | rfl
                · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                  exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
                · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                  exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
              obtain ⟨w, hw, hpair⟩ := hother
              simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
              have htz : target = z1 &&& w ∨ target = z1 ||| w := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hz2.1
                · rcases hz2.1 with h | h
                  · left; rw [h, Nat.and_comm]
                  · right; rw [h, Nat.or_comm]
              simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
              rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
              · exfalso
                have hza := hcomp_and_or x.tt (hsub x (by simp))
                rcases htz with h | h
                · exact ht0 (h.trans (hz1_eq ▸ hza.1))
                · exact ht1 (h.trans (hz1_eq ▸ hza.2))
              · rcases htz with h | h
                · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
                · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · rcases htz with h | h
                · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
                · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
              · exfalso
                have hza := hcomp_and_or y.tt (hsub y (by simp))
                rcases htz with h | h
                · exact ht0 (h.trans (hz1_eq ▸ hza.1))
                · exact ht1 (h.trans (hz1_eq ▸ hza.2))
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        cases isU1 with
        | true =>
          exfalso; rcases hok1 with ⟨a, rfl, _⟩
          have hrcard : rest1.card ≤ 1 := by
            cases isU2
            · rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
        | false =>
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases isU2 with
          | true =>
            exfalso; rcases hok2 with ⟨u, rfl, _⟩
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
          | false =>
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def LaneInvN (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k nu pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u un : ℕ, ∃ av : Finset ℕ,
      un + nu ≤ 1 ∧
      reachAvN (bopM M_l) (uopM M_l) u un (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInvN_mono_nu {avM_fn : ℕ → Finset ℕ} {lanes : List (ℕ × ℕ)} {k nu1 nu2 pz : ℕ} {ws : List W}
    (h : LaneInvN avM_fn lanes k nu2 pz ws) (hle : nu1 ≤ nu2) :
    LaneInvN avM_fn lanes k nu1 pz ws := by
  refine ⟨h.1, fun l hl => ?_⟩
  obtain ⟨h62, u, un, av, hun, hr, hav, heq⟩ := h.2 l hl
  exact ⟨h62, u, un, av, by omega, hr, hav, heq⟩
lemma laneInvN_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1))
    {k nu pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvN avM_fn lanes k nu pz ws)
    (htr : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, un, av, hun, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTraceN_proj_submat hsub_l ht0_l ht1_l zs nu (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAvN_buildN hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (buildN_mono hb_all (by omega) hun)
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsU1_app {cell m60 guard : ℕ} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsU1One cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (ncuts false l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU1 cell m60 guard maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU1, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU1, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut y.s0) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, wsep, lor_eq, Nat.or_assoc] using hc
lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq
lemma laneInvN_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k nu pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInvN avM_fn lanes (k + 1) nu pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInvN avM_fn lanes k nu pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' un' : ℕ, ∃ av' : Finset ℕ,
        un' + nu ≤ 1 ∧
        reachAvN (bopM M_l) (uopM M_l) u' un' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, un, av, hun, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, un, av, hun, reachAvN_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, un, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hun, reachAvN_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, un, av, hun, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', un', av', hun', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInvN_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInvN avM_fn lanes (k + 1) 1 pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInvN avM_fn lanes k 0 pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' un' : ℕ, ∃ av' : Finset ℕ,
        un' + 0 ≤ 1 ∧
        reachAvN (bopM M_l) (uopM M_l) u' un' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, un, av, hun, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, un, av, by omega, reachAvN_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, un + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAvN_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, un, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', un', av', hun', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL1 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1))
    {k ls pz : ℕ} {nb : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvN avM_fn lanes (k + 3) nb.toNat pz ws)
    (hpor : livePorN (bopM M) (uopM M) target nb.toNat ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ (c : St) (nb' : Bool),
      (if !nb || Nat.beq ws.length (k + 4) then
         ncuts false ws = 2 ^ pairs.length - 1 ∧ nb' = false ∧
         c ∈ kidsBOuter M (2 ^ pairs.length - 1) (packedGuard lanes.length) false (k + 3) ws.length ls pz ws ws [] 0
       else
         (nb' = true ∧ c ∈ kidsBOuter M (2 ^ pairs.length - 1) (packedGuard lanes.length) true (k + 3) ws.length ls pz ws ws [] 0) ∨
         (nb' = false ∧ c ∈ kidsU1 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 3) ws.length ls pz ws ws [] 0)) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInvN avM_fn lanes (k + 2) nb'.toNat c.pz c.ws ∧
        livePorN (bopM M) (uopM M) target nb'.toNat c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePorN_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInvN_guard hL_ok hnd hwf hinv htr hle)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have hmem_chk : ∀ (nu_c : ℕ) (rest : Finset ℕ) (htl_tr : liveTraceN (bopM M) (uopM M) target nu_c zs' (insert z rest))
        (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_liveN hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_liveN hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hpor with ⟨s', ⟨⟨A, rest, ⟨a_tt, b_tt, hab_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩ |
                       ⟨hpos, ⟨A, rest, ⟨a_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩⟩
    · have htl_tr := livePorN_to_trace htl_por
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htr_card := liveTraceN_card htl_tr
      rw [Finset.card_insert_of_notMem hzr] at htr_card
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {nu_out : ℕ} {a b : W} {l0 l1 post : List W},
          nu_out ≤ nb.toNat →
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          livePorN (bopM M) (uopM M) target nu_out z zs' (insert z rest) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInvN avM_fn lanes (k + 2) nu_out c.pz c.ws ∧
              livePorN (bopM M) (uopM M) target nu_out c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
        have htl_tr_out := livePorN_to_trace htl_por_out
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInvN_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (laneInvN_mono_nu hinv hnu_le) hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInvN avM_fn lanes (k + 2) nu_out cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInvN_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk nu_out rest htl_tr_out false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk nu_out rest htl_tr_out (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk nu_out rest htl_tr_out (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk nu_out rest htl_tr_out (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por_out⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      by_cases hmono : (!nb || Nat.beq ws.length (k + 4)) = true
      · have hcut_ws : ncuts false ws = m60 := by
          rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
          · cases nb with
            | false => exact ncuts0_of_liveN0 hp hwf htr
            | true => simp at hnb0
          · exact ncuts0_of_liveN hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        have htl_por0 : livePorN (bopM M) (uopM M) target 0 z zs' (insert z rest) := by
          rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
          · cases nb with
            | false => simpa using htl_por
            | true => simp at hnb0
          · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : (insert z rest).card = zs'.length + 1 := by
              rw [Finset.card_insert_of_notMem hzr]; omega
            exact livePorN_tight_zero htl_por hclen
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun cws _ hwfc hfc =>
          ncuts0_of_liveN0 hp hwfc (hfc ▸ livePorN_to_trace htl_por0)
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go (d := false) (nu_out := 0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
          exact ⟨c, false, by simp [hmono, hcut_ws, hc, m60, gd], rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go (d := false) (nu_out := 0) (Nat.zero_le _) hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
          exact ⟨c, false, by simp [hmono, hcut_ws, hc, m60, gd], rest_ex⟩
      · have hnb1 : nb = true := by
          cases nb with
          | false => simp at hmono
          | true => rfl
        subst hnb1
        have hne_len : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · exfalso; exact hmono (by simp [hb])
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go (d := true) (nu_out := 1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc => ncuts1_of_liveN hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, true, by simp [hne_len, hc, m60, gd], rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go (d := true) (nu_out := 1) (le_refl _) hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc => ncuts1_of_liveN hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, true, by simp [hne_len, hc, m60, gd], rest_ex⟩
    · cases nb with
      | false => simp at hpos
      | true =>
        have htl_por0 : livePorN (bopM M) (uopM M) target 0 z zs' (insert z rest) := by simpa using htl_por
        have htl_tr0 := livePorN_to_trace htl_por0
        have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
        have htr_card := liveTraceN_card htl_tr0
        rw [Finset.card_insert_of_notMem hzr] at htr_card
        have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
        obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
        have hz_props := Finset.mem_filter.mp hz
        have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
        have hws_le : ws.length ≤ k + 3 := by
          rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
          have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
          · exact Or.inr (Or.inr hlt))
        obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
        let r := l0 ++ post
        have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
        have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
        have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a ha_in
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
        have hwf_nw : WWF M pairs lanes nw := by
          subst hzeq
          exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            rcases he.mp (Or.inr hv) with h1 | hr
            · exact absurd h1 hne
            · exact ⟨hr, hne⟩
          · rintro ⟨hv, hne⟩
            rcases he.mpr (Or.inr hv) with h1 | hr
            · exact absurd h1 hne
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        have hli := laneInvN_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
        have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
        let cws := if keepA then nw :: a :: r else nw :: r
        let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
        have hnd_c : (cws.map W.tt).Nodup := by
          cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
          · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
          · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
        have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
          cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
          · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
          · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
        have hfc : (cws.map W.tt).toFinset = insert z rest := by
          cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
            constructor
            · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
            · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
            constructor
            · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
            · rintro (rfl | hv); exact Or.inl rfl
              by_cases h1 : v = a.tt
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr ⟨hv, h1⟩)
        have hlen_c : cws.length ≤ k + 3 := by
          rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
        have hcpz_gd : cpz &&& gd = gd := laneInvN_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
        have hpz0_gd : (pz - a.c) &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
          cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
          · exact h32c
          · have hac_bl := WWF_c_bitLane hwf_a
            have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
              (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
            rw [hsa.2 l hl] at h32c; omega
        have hcut0 : ncuts false cws = m60 := ncuts0_of_liveN0 hp hwfc (hfc ▸ htl_tr0)
        have hbase_cut : Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post) = ncuts false r := by
          simp [r, ncuts_append]
        have hun : ⟨z, cpz, cws⟩ ∈ kidsU1One M m60 gd (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts false l0)) r post := by
          unfold kidsU1One
          have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
          have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
          have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
            simp [nw, hzeq]
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post)) (Nat.land a.hi a.s1) =
              wsep false nw ||| ncuts false r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
          rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
          cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
          · left
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
            have hcut_b : Nat.beq (wsep false nw ||| ncuts false r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut0
            simp [hle_b, hcut_b]
          · right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep false nw ||| ncuts false r) a.s0) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut0, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              change ((wsep false nw).testBit i || (ncuts false r).testBit i || (wsep false a).testBit i) =
                     ((wsep false nw).testBit i || ((wsep false a).testBit i || (ncuts false r).testBit i))
              cases (wsep false nw).testBit i <;> cases (ncuts false r).testBit i <;> cases (wsep false a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte, List.mem_singleton]; rfl
        have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU1 M m60 gd (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsU1 M m60 gd (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
            apply mem_kidsU1_app l0 [] 0 post ⟨z, cpz, cws⟩
            simpa [r] using hun
          rwa [← hws] at htmp
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        exact ⟨⟨z, cpz, cws⟩, false, by simp [hne_cap, hmem_un, m60, gd], zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por0⟩
theorem nopt1F_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1)) :
    ∀ (k : ℕ) (nb : Bool) (ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInvN avM_fn lanes k nb.toNat pz ws →
      livePorN (bopM M) (uopM M) target nb.toNat ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nb ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nb ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [nopt1F, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nb ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePorN_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nb ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePorN_to_trace hpor) hle
      | succ k =>
        intro nb ls pz zs ws hnd hwf hinv hpor hle
        change step1F M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) false)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) true)
          nb ls pz ws = true
        have hst := step1F_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) false)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) true)
          nb ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right
          obtain ⟨c, nb', hmem, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL1 hp hL_ok hnd hwf hinv hpor hle hg
          simp only [lenW_eq]
          by_cases hmono : (!nb || Nat.beq ws.length (k + 4)) = true
          · simp only [hmono, ↓reduceIte] at hmem ⊢
            obtain ⟨hcut_ws, rfl, hcb⟩ := hmem
            have hcb_eq : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true := Nat.beq_eq.mpr hcut_ws
            simp only [hcb_eq, ↓reduceIte, List.any_eq_true]
            exact ⟨c, hcb, ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
          · simp only [hmono, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true] at hmem ⊢
            rcases hmem with ⟨rfl, hcb⟩ | ⟨rfl, hcu⟩
            · left; exact ⟨c, hcb, ih true c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · right; exact ⟨c, hcu, ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 8300241409
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k : ℕ) : Prop := ¬ buildN (bopM M) (uopM M) (TARGET_FULL &&& M) k 1 (avM M)
def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false
def notCountL (gs : List Gate) : ℕ :=
  (gs.filter fun g => isNotOp g.op).length
lemma notCountL_eq_notCount (C : Circuit) : notCountL C.gates = PEqualNP.NotBracket.notCount C := by
  unfold notCountL PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro g _
  cases g.op <;> rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildNM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      buildN (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (notCountL gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    have hnc_le : notCountL gs ≤ notCountL (g :: gs) := by
      unfold notCountL; rw [List.filter_cons]; split_ifs <;> simp
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (buildN_mono_nu (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho) hnc_le)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        buildN_mono_nu (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have hnc_succ : notCountL (g :: gs) = notCountL gs + 1 := by
        unfold notCountL; rw [List.filter_cons, if_pos (by simp [isNotOp, hnot])]; simp
      have hsub : notCountL (g :: gs) - 1 = notCountL gs := by omega
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz,
        hsub.symm ▸ ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (8300241409 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)
def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)
theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]
theorem permGateWord_buildN (xs : List (Nat × Nat)) (m g : Nat) (k nu : Nat) (s : Finset Nat) :
    buildN (bopM m) (uopM m) g k nu s →
    buildN (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k nu (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing nu s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨hpos,a,ha,z,hz,next⟩)
    · exact Or.inl (ih nu s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih nu _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨hpos, f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih (nu - 1) _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ buildN (bopM M) (uopM M) (TARGET_FULL &&& M) k 1 (avMA M A)
def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def inpA (am : ℕ) : List ℕ := maskList INP_ALL am
theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h
theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h
theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (buildN_subset hb (avMA_mono h))
theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h
theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)
def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePorN (bopM M) (uopM M) (TARGET_FULL &&& M) 1 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_porN hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem
def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePorN (bopM M) (uopM M) target 1 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorN_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInvN_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_liveN hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_liveN hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_liveN hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_liveN hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := nopt1F_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K true 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !nopt1F M target ngoal m60 guard K true 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]
theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots
theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_buildN xs M (TARGET_FULL &&& M) k 1 (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'
theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots
def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots
theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots
theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem subRefuteFrom_mono_k {M k1 k2 : ℕ} {A : List ℕ} (hle : k1 ≤ k2)
    (h : SubRefuteFrom M A k2) : SubRefuteFrom M A k1 :=
  fun hb => h (buildN_mono hb hle (le_refl 1))
theorem rootFree_req_mono {M K : ℕ} {A req req' : List ℕ}
    (hsub : req'.all (fun r => req.contains r) = true) (h : RootFree M A K req') : RootFree M A K req :=
  fun zs S hle hS hreq hpor =>
    h zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (buildN_subset (buildN_mono (liveTraceN_to_buildN (livePorN_to_trace hpor)) hle (le_refl 1)) hS)
theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K → ¬ livePorN (bopM M) (uopM M) target 1 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePorN (bopM M) (uopM M) target 1 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorN_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInvN_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_liveN hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_liveN hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_liveN hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_liveN hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  exact hRoots l hl_root zs hzs_le hpor'
theorem prove_exactRootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hSingle : okRoot m60 guard binit K inpw = true →
      !nopt1F M target ngoal m60 guard K true 0 (Nat.sub binit (sumC inpw)) inpw = true) :
    RootFree M A K A := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_eq : l = inpw := by
    apply List.filter_eq_self.mpr
    intro w hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw)
    have hru := hreq u hu_in
    rw [hu_eq] at hru
    exact decide_eq_true hru
  have hwf_l : ∀ w ∈ inpw, WWF M pairs lanes w := fun w hw => checkW_WWF (hwf_inpw w hw)
  have hl_fs : (inpw.map W.tt).toFinset = S := by
    rw [← hl_eq]
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePorN (bopM M) (uopM M) target 1 0 zs (inpw.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorN_to_trace hpor'
  have hcard_l : inpw.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hnd_inpw, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC inpw) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC inpw) inpw := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC inpw) &&& guard = guard := by
    rw [hguard]
    exact laneInvN_guard (avM_fn := fun M' => avMA M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
  have hne : inpw.isEmpty = false := by
    cases hl : inpw
    · exfalso
      have h1 := ncuts1_of_liveN hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K inpw = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq inpw.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_liveN hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_liveN hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_liveN hpairs hnd_inpw hwf_l htr' hzs_le h
      · rfl
  have h1 := nopt1F_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K true 0
    (binit - sumC inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := hSingle hok
  change !nopt1F M target ngoal m60 guard K true 0 (binit - sumC inpw) inpw = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_exactRootKillS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hKill : !okRoot m60 guard binit K (mkInpwA M target lanes A) = true) :
    RootFree M A K A :=
  prove_exactRootFree (checkNodeA_mk hchk) hL (fun h => by rw [h] at hKill; exact Bool.noConfusion hKill)
theorem prove_exactRootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoot : ([⟨0, Nat.sub binit (sumC (mkInpwA M target lanes A)), mkInpwA M target lanes A⟩] : List St).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K A :=
  prove_exactRootFree (checkNodeA_mk hchk) hL (fun _ => by simpa using hRoot)
theorem fullRootImpossible {K m : ℕ}
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (h : RootFree CELL_FULL (inpA m) K (inpA m)) (zs : List ℕ) (hk : zs.length ≤ K) :
    ¬ livePorN (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL 1 0 zs (inpA m).toFinset := by
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& CELL_FULL = x ∧ x ≠ 0 ∧ x ≠ CELL_FULL := by
    have hp := List.all_eq_true.mp hprop x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true, land_eq, and_assoc] using hp
  have ht : TARGET_FULL &&& CELL_FULL = TARGET_FULL := hTARGET_proper.2.2
  rw [← ht]
  apply h zs (inpA m).toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hp := valid hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hp.1⟩), hp.2⟩
  · intro x hx
    rw [(valid hx).1]
    exact List.mem_toFinset.mpr hx
theorem fullRefute {K m60 ngoal : ℕ} {masks : List ℕ}
    (hchk : checkNodeS CELL_FULL TARGET_FULL ngoal m60 0 0 K [] = true)
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (hcov : ((mkInpwA CELL_FULL TARGET_FULL [] INP_ALL).sublists.filter
      (fun l => reqIn CELL_FULL [] l && okRoot m60 0 0 K l)).all
      (fun l => masks.any (fun m => l.map W.tt == inpA m)) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) :
    SubRefute CELL_FULL K := by
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) hchk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp hcov l hl
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible hprop (every m hm) zs hz hp
theorem srM {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true) (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k := subRefuteFrom_mono h h'
theorem srF (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k := subRefuteFrom_of_full am h
theorem srK {M k1 k2 : ℕ} {A : List ℕ} (hle : k1 ≤ k2) (h : SubRefuteFrom M A k2) : SubRefuteFrom M A k1 := subRefuteFrom_mono_k hle h
theorem srA {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h
theorem sOfA {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h
theorem trA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M') (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A') (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := transportA xs hM hT hA h
theorem rSp (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true) (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := rootFree_split w hA h1 h2
theorem rRm {M K : ℕ} {A req req' : List ℕ} (hsub : req'.all (fun r => req.contains r) = true) (h : RootFree M A K req') : RootFree M A K req := rootFree_req_mono hsub h
theorem rSub {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) : RootFree M A K req := rootFree_of_subRefuteFrom req h
theorem sRF {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) : SubRefuteFrom M A K := subRefuteFrom_of_rootFree h
theorem bL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b ▸ h).1
theorem bR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b ▸ h).2
theorem bLL {a b c : Bool} (h : ((a && b) && c) = true) : a = true := bL (bL h)
theorem bLR {a b c : Bool} (h : ((a && b) && c) = true) : b = true := bR (bL h)
theorem bRL {a b c : Bool} (h : (a && (b && c)) = true) : b = true := bL (bR h)
theorem bRR {a b c : Bool} (h : (a && (b && c)) = true) : c = true := bR (bR h)
def avList (M : ℕ) (A : List ℕ) : List ℕ :=
  (A.map (fun a => Nat.land a M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
lemma mem_avList_iff_mem_avMA {M : ℕ} {A : List ℕ} {x : ℕ} :
    x ∈ avList M A ↔ x ∈ avMA M A := by
  simp only [avList, avMA, List.mem_filter, List.mem_map, Finset.mem_filter, List.mem_toFinset,
    Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1⟩
    exact ⟨⟨a, ha, rfl⟩, fun h => by simp [h] at h0, fun h => by simp [h] at h1⟩
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1⟩
    exact ⟨⟨a, ha, rfl⟩, Bool.eq_false_iff.mpr (fun h => h0 (Nat.beq_eq.mp h)), Bool.eq_false_iff.mpr (fun h => h1 (Nat.beq_eq.mp h))⟩
def checkTransportA (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  (avList M A).all (fun x => (avList M' A').contains (permGateWord xs x))
theorem trAF {xs : List (ℕ × ℕ)} {M M' k : ℕ} {A A' : List ℕ}
    (hchk : checkTransportA xs M M' A A' = true)
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold checkTransportA at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hM, hT⟩, h12⟩ := hchk
  intro hb
  have hb' := permGateWord_buildN xs M (TARGET_FULL &&& M) k 1 (avMA M A) hb
  rw [hM, hT] at hb'
  apply h
  apply buildN_subset hb'
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact mem_avList_iff_mem_avMA.mp (h12 x (mem_avList_iff_mem_avMA.mpr hx))
lemma maskList_nodup : ∀ (xs : List ℕ) (m : ℕ), xs.Nodup → (maskList xs m).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, m, hnd => by
    rw [List.nodup_cons] at hnd
    unfold maskList
    split_ifs
    · rw [List.nodup_cons]
      exact ⟨fun hmem => hnd.1 (maskList_sub xs (m / 2) x hmem), maskList_nodup xs (m / 2) hnd.2⟩
    · exact maskList_nodup xs (m / 2) hnd.2
def checkSingleKill (M_sub K_sub K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land M_sub CELL_FULL) M_sub &&
  !Nat.beq (Nat.land TARGET_FULL M_sub) 0 &&
  !Nat.beq (Nat.land TARGET_FULL M_sub) M_sub &&
  Nat.ble K ((A.filter (fun u => isFlatOn M_sub u)).length + K_sub)
theorem prove_exactRootSingleKill {M_sub K_sub K m : ℕ}
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (hnd : INP_ALL.Nodup)
    (hKill : checkSingleKill M_sub K_sub K (inpA m) = true)
    (hL : SubRefuteFrom M_sub (inpA m) K_sub) :
    RootFree CELL_FULL (inpA m) K (inpA m) := by
  unfold checkSingleKill at hKill
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq] at hKill
  obtain ⟨⟨⟨hM_sub, ht0_b⟩, ht1_b⟩, hlen_ge⟩ := hKill
  have ht0 : TARGET_FULL &&& M_sub ≠ 0 := fun h => by simp [h] at ht0_b
  have ht1 : TARGET_FULL &&& M_sub ≠ M_sub := fun h => by simp [h] at ht1_b
  have ht : TARGET_FULL &&& CELL_FULL = TARGET_FULL := hTARGET_proper.2.2
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& CELL_FULL = x ∧ x ≠ 0 ∧ x ≠ CELL_FULL := by
    have hp := List.all_eq_true.mp hprop x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true, land_eq, and_assoc] using hp
  intro zs S hzs_le hS_sub hreq hpor
  rw [ht] at hpor
  have hS_eq : S = (inpA m).toFinset := by
    ext x
    constructor
    · intro hx
      have hav := hS_sub hx
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
      rcases hav with ⟨⟨u, hu, rfl⟩, _, _⟩
      rw [(valid hu).1]; exact List.mem_toFinset.mpr hu
    · intro hx
      have hu := List.mem_toFinset.mp hx
      have hr := hreq x hu
      rwa [(valid hu).1] at hr
  subst hS_eq
  have htr := livePorN_to_trace hpor
  have hav_fs : ∀ t ∈ (inpA m).toFinset, inAvailM M_sub (avMA M_sub (inpA m)) (t &&& M_sub) := by
    intro t ht_in
    have hu := List.mem_toFinset.mp ht_in
    by_cases h0 : t &&& M_sub = 0
    · exact Or.inl h0
    · by_cases h1 : t &&& M_sub = M_sub
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc_le, hbm⟩ := liveTraceN_proj_submat hM_sub ht0 ht1 zs 1 (inpA m).toFinset (avMA M_sub (inpA m)) htr hav_fs
  have hnd_m : (inpA m).Nodup := maskList_nodup INP_ALL m hnd
  have hflt_eq : ((inpA m).toFinset.filter (fun w => isFlatOn M_sub w = true)) =
      ((inpA m).filter (fun w => isFlatOn M_sub w)).toFinset := by
    ext x; simp
  have hflt_card : ((inpA m).toFinset.filter (fun w => isFlatOn M_sub w = true)).card =
      ((inpA m).filter (fun w => isFlatOn M_sub w)).length := by
    rw [hflt_eq, List.toFinset_card_of_nodup (hnd_m.filter _)]
  have hmc_le_k : mc ≤ K_sub := by omega
  exact hL (buildN_mono hbm hmc_le_k (le_refl 1))
def genRootsGo (m60 guard K : ℕ) (req : List ℕ) (M : ℕ) :
    List W → List ℕ → ℕ → ℕ → ℕ → List W → List St
  | [], _, len, pz, cut1, acc =>
      Bool.rec (motive := fun _ => List St) []
        (let l := acc.reverse
         Bool.rec (motive := fun _ => List St) [] [⟨0, pz, l⟩]
           (Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) true (disjPair m60 l) (Nat.beq len K))
             (Nat.beq (ncuts false l) m60)
             (Nat.beq len (K + 1))))
        (!acc.isEmpty && Nat.beq cut1 m60)
  | w :: ws, sufs, len, pz, cut1, acc =>
      List.rec (motive := fun _ => List St) []
        (fun suf sufsTl _ =>
          let om :=
            Bool.rec (motive := fun _ => List St)
              (Bool.rec (motive := fun _ => List St) []
                (genRootsGo m60 guard K req M ws sufsTl len pz cut1 acc)
                (Nat.beq (Nat.lor cut1 suf) m60))
              []
              (req.any (fun r => Nat.beq (Nat.land r M) w.tt))
          let incl :=
            Bool.rec (motive := fun _ => List St) []
              (stT (Nat.sub pz w.c) fun pz' =>
                Bool.rec (motive := fun _ => List St) []
                  (stT (Nat.lor cut1 w.s1) fun cut1' =>
                    Bool.rec (motive := fun _ => List St) []
                      (genRootsGo m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w :: acc))
                      (Nat.beq (Nat.lor cut1' suf) m60))
                  (Nat.beq (Nat.land pz' guard) guard))
              (Nat.ble (Nat.succ len) (K + 1))
          om ++ incl)
        sufs
def genRoots (m60 guard binit K : ℕ) (req : List ℕ) (M : ℕ) (inpw : List W) : List St :=
  genRootsGo m60 guard K req M inpw (mkSufL true inpw) 0 binit 0 []
lemma sumC_append (l1 l2 : List W) : sumC (l1 ++ l2) = sumC l1 + sumC l2 := by
  induction l1 with
  | nil => simp [sumC]
  | cons w ws ih => change w.c + sumC (ws ++ l2) = (w.c + sumC ws) + sumC l2; omega
lemma sumC_reverse (l : List W) : sumC l.reverse = sumC l := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    rw [List.reverse_cons, sumC_append, ih]
    change sumC ws + (w.c + 0) = w.c + sumC ws; omega
lemma testBit_m60 (n r : ℕ) : (2 ^ n - 1).testBit r = decide (r < n) := by
  have h1 := Nat.testBit_two_pow_sub_one n r
  exact h1
lemma WWF_s1_lt {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) (hr : pairs.length ≤ r) : w.s1.testBit r = false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  have hn : ¬ r < pairs.length := by omega
  simp [hn]
lemma ncuts_testBit_false_ge {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {d : Bool}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (r : ℕ) (hr : pairs.length ≤ r) :
    (ncuts d ws).testBit r = false := by
  rw [testBit_ncuts]
  simp only [List.any_eq_false]
  intro w hw
  have h1 := WWF_s1_lt (hwf w hw) r hr
  cases d
  · change ¬ (w.s0.testBit r = true)
    rw [(hwf w hw).hs0, Nat.testBit_land, h1, Bool.and_false]; decide
  · change ¬ (w.s1.testBit r = true)
    rw [h1]; decide
lemma ncuts_true_of_false {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (h : ncuts false ws = 2 ^ pairs.length - 1) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < pairs.length
  · have hm : (2 ^ pairs.length - 1).testBit r = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using hr
    rw [hm]
    have hf := congrArg (fun x => x.testBit r) h
    rw [hm, testBit_ncuts, List.any_eq_true] at hf
    obtain ⟨w, hw, hws0⟩ := hf
    rw [testBit_ncuts, List.any_eq_true]
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true at hws0
    rw [(hwf w hw).hs0, Nat.testBit_land, Bool.and_eq_true] at hws0
    exact hws0.2
  · have hge : pairs.length ≤ r := by omega
    rw [ncuts_testBit_false_ge hwf r hge, Nat.testBit_two_pow_sub_one]
    simp [hr]
lemma lor_ncuts_sublist_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {l1 l2 ws : List W} (hsub : l2.Sublist ws)
    (hwf1 : ∀ w ∈ l1, WWF M pairs lanes w) (hwfw : ∀ w ∈ ws, WWF M pairs lanes w)
    (hfull : ncuts true (l1 ++ l2) = 2 ^ pairs.length - 1) :
    Nat.lor (ncuts true l1) (ncuts true ws) = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  change ((ncuts true l1) ||| (ncuts true ws)).testBit r = _
  rw [Nat.testBit_lor]
  by_cases hr : r < pairs.length
  · have hm : (2 ^ pairs.length - 1).testBit r = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using hr
    rw [hm]
    have hf := congrArg (fun x => x.testBit r) hfull
    rw [hm, ncuts_append, Nat.testBit_lor, Bool.or_eq_true] at hf
    rcases hf with h1 | h2
    · rw [h1, Bool.true_or]
    · rw [testBit_ncuts, List.any_eq_true] at h2
      obtain ⟨w, hw, hwr⟩ := h2
      have hws : (ncuts true ws).testBit r = true := by
        rw [testBit_ncuts, List.any_eq_true]
        exact ⟨w, hsub.subset hw, hwr⟩
      rw [hws, Bool.or_true]
  · have hge : pairs.length ≤ r := by omega
    rw [ncuts_testBit_false_ge hwf1 r hge, ncuts_testBit_false_ge hwfw r hge, Nat.testBit_two_pow_sub_one]
    simp [hr]
lemma guard_prefix_mono {M K : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hK15 : K ≤ 15) (hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K)
    {p q : List W} (hwf_p : ∀ w ∈ p, WWF M pairs lanes w) (hwf_q : ∀ w ∈ q, WWF M pairs lanes w)
    (hlen : (p ++ q).length ≤ K + 1)
    (hg : (packedBInit K lanes - sumC (p ++ q)) &&& packedGuard lanes.length = packedGuard lanes.length) :
    (packedBInit K lanes - sumC p) &&& packedGuard lanes.length = packedGuard lanes.length := by
  have hbi := packedBInit_props K lanes (by omega)
    (fun r hr => ⟨(hL_bnd r hr).1, by have := (hL_bnd r hr).2; omega⟩)
  have hwf_pq : ∀ w ∈ p ++ q, WWF M pairs lanes w := fun w hw => by
    rcases List.mem_append.mp hw with hp | hq
    · exact hwf_p w hp
    · exact hwf_q w hq
  have hsc_pq := sumC_props hwf_pq (by omega)
  have hsc_p := sumC_props hwf_p (by simp at hlen; omega)
  have hsub_pq := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC (p ++ q)) hbi.1 hsc_pq.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc_pq.2 idx hidx).1]; have := (hsc_pq.2 idx hidx).2; omega)
  have hsub_p := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC p) hbi.1 hsc_p.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc_p.2 idx hidx).1]; have := (hsc_p.2 idx hidx).2; simp at hlen; omega)
  rw [laneVal_guard_iff lanes.length _ hsub_pq.1] at hg
  rw [laneVal_guard_iff lanes.length _ hsub_p.1]
  intro idx hidx
  have h1 := hg idx hidx
  rw [hsub_pq.2 idx hidx, (hsc_pq.2 idx hidx).1] at h1
  rw [hsub_p.2 idx hidx, (hsc_p.2 idx hidx).1]
  have hle_sl : sumLaneC p idx ≤ sumLaneC (p ++ q) idx := by
    clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg hwf_pq hwf_p hwf_q hlen
    induction p with
    | nil => simp [sumLaneC]
    | cons w ws ih => simp only [List.cons_append, sumLaneC]; exact Nat.add_le_add_left ih _
  omega
lemma mem_genRootsGo_of_okRoot {M K : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {req : List ℕ}
    (hK15 : K ≤ 15) (hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K) :
    ∀ (ws acc l2 : List W),
      l2.Sublist ws →
      ((acc.reverse ++ ws).map W.tt).Nodup →
      (∀ w ∈ acc.reverse ++ ws, WWF M pairs lanes w) →
      reqIn M req (acc.reverse ++ l2) = true →
      okRoot (2 ^ pairs.length - 1) (packedGuard lanes.length) (packedBInit K lanes) K (acc.reverse ++ l2) = true →
      (⟨0, packedBInit K lanes - sumC (acc.reverse ++ l2), acc.reverse ++ l2⟩ : St) ∈
        genRootsGo (2 ^ pairs.length - 1) (packedGuard lanes.length) K req M ws (mkSufL true ws)
          acc.length (packedBInit K lanes - sumC acc.reverse) (ncuts true acc.reverse) acc := by
  intro ws; induction ws with
  | nil =>
    intro acc l2 hsub _ hwf _ hok
    cases hsub
    simp only [List.append_nil] at hwf hok ⊢
    unfold okRoot at hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq, land_eq] at hok
    obtain ⟨⟨⟨⟨hne, hlen⟩, hgd⟩, hnc⟩, hdj⟩ := hok
    have hacc_ne : (!acc.isEmpty) = true := by
      cases acc with
      | nil => simp at hne
      | cons _ _ => rfl
    have hcut1 : ncuts true acc.reverse = 2 ^ pairs.length - 1 := by
      cases hlen_eq : acc.length.beq (K + 1)
      · simp [hlen_eq] at hnc; exact hnc
      · simp [hlen_eq] at hnc; exact ncuts_true_of_false hwf hnc
    unfold genRootsGo
    have hcond1 : (!acc.isEmpty && Nat.beq (ncuts true acc.reverse) (2 ^ pairs.length - 1)) = true := by
      simp [hacc_ne, hcut1]
    have hcond2 : Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true (disjPair (2 ^ pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
        (Nat.beq (ncuts false acc.reverse) (2 ^ pairs.length - 1))
        (Nat.beq acc.length (K + 1)) = true := by
      cases h1 : acc.length.beq (K + 1)
      · simp only [brec, Bool.false_eq_true, ↓reduceIte]
        cases h2 : acc.length.beq K
        · rfl
        · simp only [brec, ↓reduceIte]
          have hKeq : acc.length = K := Nat.beq_eq.mp h2
          simp [hKeq] at hdj; exact hdj
      · simp only [brec, ↓reduceIte]; simp [h1] at hnc; exact Nat.beq_eq.mpr hnc
    rw [hcond1]
    change (⟨0, packedBInit K lanes - sumC acc.reverse, acc.reverse⟩ : St) ∈
      Bool.rec (motive := fun _ => List St) [] [⟨0, packedBInit K lanes - sumC acc.reverse, acc.reverse⟩]
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true (disjPair (2 ^ pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
          (Nat.beq (ncuts false acc.reverse) (2 ^ pairs.length - 1))
          (Nat.beq acc.length (K + 1)))
    rw [hcond2]
    exact List.mem_singleton_self _
  | cons w ws ih =>
    intro acc l2 hsub hnd hwf hreq hok
    have hwf_acc : ∀ x ∈ acc.reverse, WWF M pairs lanes x := fun x hx => hwf x (List.mem_append_left _ hx)
    have hwf_w : WWF M pairs lanes w := hwf w (List.mem_append_right _ (List.mem_cons_self))
    have hwf_ws : ∀ x ∈ ws, WWF M pairs lanes x := fun x hx => hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hwf_l : ∀ x ∈ acc.reverse ++ l2, WWF M pairs lanes x := fun x hx => by
      rcases List.mem_append.mp hx with ha | hl
      · exact hwf_acc x ha
      · exact hwf x (List.mem_append_right _ (hsub.subset hl))
    have hok_u := hok
    unfold okRoot at hok_u
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq, land_eq] at hok_u
    have hcut_full : ncuts true (acc.reverse ++ l2) = 2 ^ pairs.length - 1 := by
      have hnc := hok_u.1.2
      cases hlen_eq : (acc.length + l2.length).beq (K + 1)
      · simp [hlen_eq] at hnc; exact hnc
      · simp [hlen_eq] at hnc; exact ncuts_true_of_false hwf_l hnc
    rw [mkSufL_spec true (w :: ws)]
    unfold genRootsGo
    simp only [List.mem_append]
    cases hsub with
    | cons _ hsub' =>
      left
      have hnot_req : req.any (fun r => Nat.beq (Nat.land r M) w.tt) = false := by
        cases hr_any : req.any (fun r => Nat.beq (Nat.land r M) w.tt)
        · rfl
        · exfalso
          obtain ⟨r, hr_in, hr_eq⟩ := List.any_eq_true.mp hr_any
          have hreq_all := List.all_eq_true.mp hreq r hr_in
          rw [List.contains_iff_mem] at hreq_all
          have hwt_eq : Nat.land r M = w.tt := Nat.beq_eq.mp hr_eq
          rw [hwt_eq] at hreq_all
          rw [List.map_append, List.nodup_append] at hnd
          obtain ⟨hnd1, hnd2, hdisj⟩ := hnd
          rw [List.map_cons, List.nodup_cons] at hnd2
          rw [List.map_append, List.mem_append] at hreq_all
          rcases hreq_all with h_in_acc | h_in_l2
          · exact hdisj w.tt h_in_acc w.tt (List.mem_cons_self) rfl
          · exact hnd2.1 ((List.Sublist.map W.tt hsub').subset h_in_l2)
      have hsuf_ok : Nat.lor (ncuts true acc.reverse) (ncuts true ws) = 2 ^ pairs.length - 1 :=
        lor_ncuts_sublist_eq_m60 hsub' hwf_acc hwf_ws hcut_full
      simp only [hnot_req, hsuf_ok, Nat.beq_refl, brec, Bool.false_eq_true, ↓reduceIte]
      have hnd' : ((acc.reverse ++ ws).map W.tt).Nodup := by
        have hsub_all : (acc.reverse ++ ws).Sublist (acc.reverse ++ (w :: ws)) :=
          List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
        exact hnd.sublist (hsub_all.map W.tt)
      have hwf' : ∀ x ∈ acc.reverse ++ ws, WWF M pairs lanes x := fun x hx => by
        rcases List.mem_append.mp hx with ha | hw2
        · exact hwf_acc x ha
        · exact hwf_ws x hw2
      exact ih acc l2 hsub' hnd' hwf' hreq hok
    | cons_cons _ hsub' =>
      rename_i l2'
      right
      have hlen_succ : Nat.ble (Nat.succ acc.length) (K + 1) = true := by
        apply Nat.ble_eq.mpr
        have hl := hok_u.1.1.1.2
        simp only [List.length_append, List.length_reverse, List.length_cons] at hl
        omega
      have happ : (w :: acc).reverse ++ l2' = acc.reverse ++ (w :: l2') := by simp
      have hsum_w : sumC (w :: acc).reverse = sumC acc.reverse + w.c := by
        rw [List.reverse_cons, sumC_append]; change sumC acc.reverse + (w.c + 0) = _; omega
      have hpz_eq : Nat.sub (packedBInit K lanes - sumC acc.reverse) w.c =
          packedBInit K lanes - sumC (w :: acc).reverse := by
        rw [hsum_w]; exact Nat.sub_sub _ _ _
      have hwf_wacc : ∀ x ∈ (w :: acc).reverse, WWF M pairs lanes x := fun x hx => by
        rw [List.reverse_cons, List.mem_append, List.mem_singleton] at hx
        rcases hx with ha | rfl
        · exact hwf_acc x ha
        · exact hwf_w
      have hwf_l2' : ∀ x ∈ l2', WWF M pairs lanes x := fun x hx => hwf_ws x (hsub'.subset hx)
      have hgd_pref : (packedBInit K lanes - sumC (w :: acc).reverse) &&& packedGuard lanes.length =
          packedGuard lanes.length := by
        apply guard_prefix_mono hK15 hL_bnd hwf_wacc hwf_l2'
        · rw [happ]; exact hok_u.1.1.1.2
        · rw [happ]; exact hok_u.1.1.2
      have hcut1_eq : Nat.lor (ncuts true acc.reverse) w.s1 = ncuts true (w :: acc).reverse := by
        rw [List.reverse_cons, ncuts_append]
        change (ncuts true acc.reverse) ||| w.s1 = (ncuts true acc.reverse) ||| (w.s1 ||| 0)
        simp
      have hsuf_ok : Nat.lor (ncuts true (w :: acc).reverse) (ncuts true ws) = 2 ^ pairs.length - 1 := by
        apply lor_ncuts_sublist_eq_m60 hsub' hwf_wacc hwf_ws
        rw [happ]; exact hcut_full
      simp only [hlen_succ, brec, ↓reduceIte, stT_eq, hpz_eq, land_eq, hgd_pref, Nat.beq_refl, hcut1_eq, hsuf_ok]
      have hnd' : (((w :: acc).reverse ++ ws).map W.tt).Nodup := by
        simpa [List.reverse_cons, List.append_assoc] using hnd
      have hwf' : ∀ x ∈ (w :: acc).reverse ++ ws, WWF M pairs lanes x := by
        simpa [List.reverse_cons, List.append_assoc] using hwf
      have hres := ih (w :: acc) l2' hsub' hnd' hwf' (by rw [happ]; exact hreq) (by rw [happ]; exact hok)
      simpa [happ] using hres
theorem prove_rootFreeG {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K req M inpw).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  have hchk0 := hchk
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := fun p hp => ⟨(hL_chk p hp).1.2, (hL_chk p hp).2⟩
  have hwf_all : ∀ w ∈ inpw, WWF M pairs lanes w := fun w hw => checkW_WWF (hwf_inpw w hw)
  apply coverByRoots hchk0 hL
  intro l hl zs hzs_le hpor'
  obtain ⟨hl_sub_mem, hl_cond⟩ := List.mem_filter.mp hl
  have hl_sub : l.Sublist inpw := List.mem_sublists.mp hl_sub_mem
  obtain ⟨hreq_l, hok_l⟩ := Bool.and_eq_true _ _ ▸ hl_cond
  have hmem_gen : (⟨0, binit - sumC l, l⟩ : St) ∈ genRoots m60 guard binit K req M inpw := by
    unfold genRoots
    rw [hm60, hguard, hbinit]
    have h1 := mem_genRootsGo_of_okRoot hK15 hL_bnd inpw [] l hl_sub
      (by simpa using hnd_inpw) (by simpa using hwf_all)
      (by simpa using hreq_l) (by simpa [hm60, hguard, hbinit] using hok_l)
    simpa [sumC, ncuts] using h1
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw => hwf_all w (hl_sub.subset hw)
  have hl_nd : (l.map W.tt).Nodup := hnd_inpw.sublist (hl_sub.map W.tt)
  have htr' := livePorN_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w (hl_sub.subset hw))
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have h1 := nopt1F_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K true 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, binit - sumC l, l⟩ hmem_gen
  change !nopt1F M target ngoal m60 guard K true 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_rootFreeGS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K req M (mkInpwA M target lanes A)).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFreeG (checkNodeA_mk hchk) hL hRoots
theorem prove_submatAGS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K [] M (mkInpwA M target lanes A)).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  subRefuteFrom_of_rootFree (prove_rootFreeGS hchk hL hRoots)
theorem prove_submatGS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K [] M (mkInpwA M target lanes INP_ALL)).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  subRefute_of_all (prove_submatAGS hchk (fun p hp => subRefuteFrom_all (hL p hp)) hRoots)
theorem fullRefuteG {K m60 ngoal : ℕ} {masks : List ℕ}
    (hchk : checkNodeS CELL_FULL TARGET_FULL ngoal m60 0 0 K [] = true)
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (hcov : (genRoots m60 0 0 K [] CELL_FULL (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL)).all
      (fun s => masks.any (fun m => s.ws.map W.tt == inpA m)) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) :
    SubRefute CELL_FULL K := by
  have hchkA := checkNodeA_mk (A := INP_ALL) hchk
  have hchk0 := hchkA
  unfold checkNodeA at hchkA
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchkA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, _⟩,
    hnd_inpw⟩, hwf_inpw⟩, _⟩, _⟩ := hchkA
  let pairs := mkPairs CELL_FULL TARGET_FULL (List.range NM)
  have hwf_all : ∀ w ∈ mkInpwA CELL_FULL TARGET_FULL [] INP_ALL, WWF CELL_FULL pairs [] w :=
    fun w hw => checkW_WWF (hwf_inpw w hw)
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  apply coverByRoots hchk0 ball_nil
  intro l hl zs hz hp
  obtain ⟨hl_sub_mem, hl_cond⟩ := List.mem_filter.mp hl
  have hl_sub : l.Sublist (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL) := List.mem_sublists.mp hl_sub_mem
  obtain ⟨hreq_l, hok_l⟩ := Bool.and_eq_true _ _ ▸ hl_cond
  have hmem_gen : (⟨0, 0 - sumC l, l⟩ : St) ∈
      genRoots m60 0 0 K [] CELL_FULL (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL) := by
    unfold genRoots
    have h1 := mem_genRootsGo_of_okRoot (lanes := []) hK15 (fun _ h => by cases h)
      (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL) [] l hl_sub
      (by simpa using hnd_inpw) (by simpa using hwf_all)
      (by simpa using hreq_l) (by simpa [hm60, packedGuard, packedBInit] using hok_l)
    rw [hm60]
    simpa [sumC, ncuts, packedGuard, packedBInit] using h1
  have h := List.all_eq_true.mp hcov ⟨0, 0 - sumC l, l⟩ hmem_gen
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible hprop (every m hm) zs hz hp
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true := by decide +kernel
lemma fullInputNodup : INP_ALL.Nodup := by decide +kernel

abbrev M0 : ℕ := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev Lnil : List (ℕ × ℕ) := []
abbrev RF (m : ℕ) := RootFree 68719476735 (inpA m) 13 (inpA m)
abbrev SR (M am k : ℕ) := SubRefuteFrom M (inpA am) k
abbrev SFA (M k : ℕ) := SubRefuteFrom M INP_ALL k
abbrev bN := @ball_nil
abbrev aF := @all_first
abbrev aN := @all_next
abbrev pA := @prove_submatAGS
abbrev pG := @prove_rootFreeGS
abbrev mI := mkInpwA
abbrev cS := checkNodeS
abbrev gR := genRoots
abbrev cT := checkTransportA
abbrev cTA (xs : List (ℕ × ℕ)) (M M' a b : ℕ) := checkTransportA xs M M' (inpA a) (inpA b)
abbrev cK := checkSingleKill
abbrev sI (a b : ℕ) := (inpA a).all (fun x => (inpA b).contains x)
abbrev sIA (a : ℕ) := (inpA a).all (fun x => INP_ALL.contains x)
abbrev pSK {Ms Ks m : ℕ} (hk : cK Ms Ks 13 (inpA m) = true) (hL : SR Ms m Ks) : RF m := prove_exactRootSingleKill fullInputProper fullInputNodup hk hL
abbrev okA (M t ng m6 g bi k : ℕ) (l : List (ℕ × ℕ)) (A : List ℕ) : Bool := cS M t ng m6 g bi k l && (gR m6 g bi k [] M (mI M t l A)).all (fun s => !nopt1F M t ng m6 g k true s.ls s.pz s.ws)
lemma pAO {M k : ℕ} {A : List ℕ} (t ng m6 g bi : ℕ) (l : List (ℕ × ℕ)) (h : okA M t ng m6 g bi k l A = true) (hL : ∀ p ∈ l, SubRefuteFrom p.1 A (p.2 - 1)) : SubRefuteFrom M A k := by have h' := Bool.and_eq_true _ _ ▸ h; exact pA h'.1 hL h'.2
lemma pAO2 {M t ng m6 g bi k : ℕ} {l : List (ℕ × ℕ)} {A : List ℕ} (h : okA M t ng m6 g bi k l A = true) (hL : ∀ p ∈ l, SubRefuteFrom p.1 A (p.2 - 1)) : SubRefuteFrom M A k := pAO t ng m6 g bi l h hL
abbrev okG (M t ng m6 g bi k : ℕ) (l : List (ℕ × ℕ)) (A req : List ℕ) : Bool := cS M t ng m6 g bi k l && (gR m6 g bi k req M (mI M t l A)).all (fun s => !nopt1F M t ng m6 g k true s.ls s.pz s.ws)
lemma pGO {M k : ℕ} {A req : List ℕ} (t ng m6 g bi : ℕ) (l : List (ℕ × ℕ)) (h : okG M t ng m6 g bi k l A req = true) (hL : ∀ p ∈ l, SubRefuteFrom p.1 A (p.2 - 1)) : RootFree M A k req := by have h' := Bool.and_eq_true _ _ ▸ h; exact pG h'.1 hL h'.2
lemma pGO2 {M t ng m6 g bi k : ℕ} {l : List (ℕ × ℕ)} {A req : List ℕ} (h : okG M t ng m6 g bi k l A req = true) (hL : ∀ p ∈ l, SubRefuteFrom p.1 A (p.2 - 1)) : RootFree M A k req := pGO t ng m6 g bi l h hL
abbrev Ls5 := [(26843649600,7),(27263078400,7),(44023585344,7),(44711283264,7),(53435633664,7)]
abbrev Ls12 := [(37581107235,6),(37590138915,6),(37590282240,5),(9318435,4)]
abbrev Ls16 := [(39728599077,7),(39738298368,7),(37590282275,7),(40812306432,6),(37581107235,6),(37590138915,6),(39738146853,6),(9850917,6)]
abbrev Ls19 := [(55848419328,7),(39738298368,7),(52626395136,6)]
abbrev Ls22 := [(9850917,6),(13045809,6),(13844532,5)]
abbrev Ls28 := [(41886314535,10),(56922427392,9),(14110773,8),(55848419328,7),(37590138915,7),(39738146853,7),(39738298368,7),(52626194481,6),(40812306432,6),(13844532,6),(5058579,6)]
abbrev Ls29 := [(59070443575,12)]
abbrev Ls163 := [(30072225792,7)]
abbrev Ls43 := [(39738298368,6),(55848419328,6),(22554169344,6),(52626395136,6)]
abbrev Ls45 := [(56922210357,8),(56922427392,8),(39738146853,7),(5591061,6),(13844532,6),(39738298368,6),(9850917,6),(13045809,6)]
abbrev Ls50 := [(13958644557,7),(170601,6),(44023585344,6),(47244823296,6)]
abbrev Ls59 := [(687868521,6),(44711283264,6),(44711280681,4)]
abbrev Ls479 := [(15032443776,6),(15032442894,5),(58254,4)]
abbrev Ls483 := [(11811205835,8),(13958697805,7),(15032443790,7),(15032443776,6),(13958644557,6),(13958696973,6)]
abbrev Ls64 := [(47244823296,6)]
abbrev Ls197 := [(55616679936,7),(38168309795,7),(53435633713,7),(55616471091,7),(20401172499,6),(37581107235,6),(318844947,6),(822284337,6),(53435633664,6),(54525952050,4)]
abbrev Ls75 := [(48318569325,9),(49073359725,9),(49073544000,9),(13958644557,7),(40349206885,7),(14176748352,6),(170601,6),(218104653,6),(687868521,6),(44711283264,6),(47244823296,6)]
abbrev Ls76 := [(49073544045,11)]
abbrev Ls80 := [(22554169344,7),(30072225792,6),(26850201600,6)]
abbrev Ls86 := [(31146233856,9),(5591061,8),(31146115101,8),(7454748,6),(30072225792,6),(6656025,6),(26850201600,6)]
abbrev Ls105 := [(22548664341,7),(22554169344,7),(5591061,6)]
abbrev Ls108 := [(22554169365,9),(13958696973,7),(30072225792,7),(3461133,6),(6656025,6),(26850201600,6)]
abbrev Ls111 := [(22548664341,7),(22554169344,7),(5591061,6)]
abbrev Ls122 := [(5591061,6)]
abbrev Ls123 := [(22554169365,9),(31138633565,9),(31146235712,9),(5592405,7),(31146116928,7),(104025,6),(26843649600,6),(30064887552,6)]
abbrev Ls202 := [(20719939584,6),(23991508992,5)]
abbrev Ls134 := [(47256357632,8),(13962052416,7),(13962104832,7),(44034165312,6)]
abbrev Ls136 := [(7456512,6)]
abbrev Ls140 := [(47256357632,8),(15978240,8),(30072225792,7),(47256177408,6),(30072112896,6)]
abbrev Ls142 := [(44034165312,6)]
abbrev Ls144 := [(48330365760,10),(64440487680,10),(31146233856,9),(15978240,8),(13962052416,7),(61218229824,7),(7456512,6),(30072112896,6)]
abbrev Ls145 := [(65514495808,12)]
abbrev Ls151 := [(11811160779,7),(11995710144,7),(44711283305,7),(45801802368,6),(11995709451,6),(184550091,6),(687868521,6),(44711283264,6)]
abbrev Ls155 := [(11811160779,7),(13958644557,7),(218104653,6),(15032386446,5),(15267267456,5)]
abbrev Ls160 := [(16357786575,9),(11811160779,7),(13958644557,7),(11811205824,6),(11995710144,6),(14176748352,6),(15032443776,6),(45771,6),(184550091,6),(218104653,6),(15032386446,5)]
abbrev Ls161 := [(16357848015,11)]
abbrev Ls172 := [(30072225792,7),(7456512,6),(30072112896,6)]
abbrev Ls176 := [(47256177408,6),(47256354816,6),(11717376,5)]
abbrev Ls179 := [(30072227584,9),(47256357632,9),(30072225792,7),(55848419328,7),(7456512,6),(47256354816,6),(13847808,6),(30072112896,6)]
abbrev Ls180 := [(64440487680,11)]
abbrev Ls185 := [(40349356032,6),(38168309760,5)]
abbrev Ls186 := [(40349356069,8),(7633661959,7),(42530402304,7),(38168309795,7),(37581107235,6),(38168166435,6),(117469191,6)]
abbrev Ls210 := [(58888249344,7),(56707203124,7),(369188886,5),(40802344998,5)]
abbrev Ls212 := [(42530402343,9),(55616679987,9),(385970199,8),(25082032128,8),(55616679936,8),(58888249398,8),(42530402304,7),(58888249344,7),(20719861779,6),(20401172499,6),(38168166435,6),(318844947,6)]
abbrev Ls213 := [(59978772535,11)]
abbrev Ls229 := [(11998593024,5),(14180155392,5),(15036056448,5),(15267267456,5)]
abbrev Ls230 := [(15267267456,5)]
abbrev Ls232 := [(13962052429,8),(14176748365,8),(11998593035,7),(16361718720,7),(15270937486,6),(119275527,4)]
abbrev Ls234 := [(15267324800,7),(11814044352,6),(13962104832,6),(14176800768,6),(16361718720,7),(11998593024,5),(14180155392,5)]
abbrev Ls235 := [(117469191,6),(184550091,6),(218104653,6),(218157069,6)]
abbrev Ls236 := [(11811205835,8),(11814044363,8),(11995710155,8),(13962104845,8),(14176748365,8),(16361718735,9),(16361780160,9),(251720655,8),(7633661959,7),(15267324800,7),(11998593035,7)]
abbrev Ls242 := [(16361780175,11),(46892321515,9),(49073359725,9),(49073544000,9),(39738298405,8)]
abbrev Ls244 := [(30534534912,5)]
abbrev Ls246 := [(15267267456,5),(47994374912,5)]
abbrev Ls247 := [(30541874972,6),(50175937408,6)]
abbrev Ls248 := [(47983020800,7),(15267324800,7)]
abbrev Ls252 := [(56707203124,7),(65447116800,7)]
abbrev Ls254 := [(65447116860,8),(40802344998,5),(374956032,5)]
abbrev Ls261 := [(58888252800,8)]
abbrev Ls265 := [(40349206885,7)]
abbrev Ls266 := [(40358903845,7),(59978550775,8)]
abbrev Ls267 := [(13045809,6)]
abbrev Ls272 := [(596377635,4)]
abbrev Ls274 := [(13581555,7),(460064475,7),(855850227,7),(971247225,7),(596379875,5),(869007411,5)]
abbrev Ls278 := [(25082032128,8),(54774411264,8),(374956032,5),(38177341440,5)]
abbrev Ls280 := [(20719939584,6),(20401173696,5)]
abbrev Ls282 := [(55616679936,8),(20719940800,7),(20401173696,5),(37581109440,5),(38168168640,5)]
abbrev Ls283 := [(59993190400,10),(55616683200,9)]
abbrev Ls290 := [(14176800781,8),(31625170944,8),(30534647836,7),(31625052189,7),(419532825,6),(22548664341,6)]
abbrev Ls296 := [(14180155405,7),(31146115101,7),(31625052189,7)]
abbrev Ls297 := [(469876764,5),(477216768,5)]
abbrev Ls299 := [(31625170973,9),(31146233856,8),(31632654365,8),(14180155405,7),(14176800768,6),(218157069,6),(419532825,6),(477216796,6),(357912597,6)]
abbrev Ls308 := [(31625170944,8),(25082032128,7),(29444124672,7),(16357847040,7),(32715694080,7)]
abbrev Ls321 := [(218157069,6),(318844947,6),(469876764,5)]
abbrev Ls325 := [(20401172499,6),(318844947,6)]
abbrev Ls326 := [(117469191,6),(318844947,6)]
abbrev Ls444 := [(57811619893,10),(42530402343,9),(59978772480,9),(54774411315,9),(58888249398,8),(922972215,8),(55629840435,8),(20719939603,7),(385970199,7),(7633661959,7),(25082032128,7)]
abbrev Ls328 := [(117469191,6)]
abbrev Ls330 := [(369188886,5),(369190272,5)]
abbrev Ls331 := [(385970199,8),(117469639,7),(318846163,7),(369190294,6),(369190272,5)]
abbrev Ls338 := [(5058579,6),(184550091,6),(323747859,5),(443025050,5),(323825664,4)]
abbrev Ls339 := [(369190294,6),(369188886,5),(369190272,5)]
abbrev Ls340 := [(369190272,5),(374956032,5)]
abbrev Ls341 := [(385971671,9),(6123543,8),(460175067,9),(503441310,8),(117469191,6),(184550091,6),(528349120,8)]
abbrev Ls350 := [(44034162729,4),(44034330624,4)]
abbrev Ls351 := [(41886314535,9),(13962104845,8),(37590282275,7),(48330362880,7),(48318566445,7),(37581107235,6),(37590138915,6),(39738146853,6),(9850917,6),(47256354816,5),(44034330665,5)]
abbrev Ls353 := [(49073544000,9),(42530404800,8),(15267324800,7),(16357847040,7),(11811205824,6),(11995710144,6),(38168168640,5),(40802347392,5),(15267267456,5),(38168309760,5)]
abbrev Ls354 := [(11814044352,6),(11995710144,6),(11998593024,5)]
abbrev Ls355 := [(11814044363,8),(11995710155,8),(11998593035,7),(11998593728,7),(184550091,6),(187432971,4)]
abbrev Ls356 := [(11998593739,9)]
abbrev Ls364 := [(56922427445,10),(59070443520,9),(37590138915,7),(14643255,8),(24702185472,7),(41886314496,7),(5857302,6),(1863687,6),(5058579,6)]
abbrev Ls369 := [(31146233856,9),(5591061,8),(13962051597,8),(26850201600,7)]
abbrev Ls378 := [(47256357632,7),(47983020800,7),(47983017984,5),(47994374912,5)]
abbrev Ls379 := [(30072112896,5)]
abbrev Ls381 := [(64440241920,6),(65431146240,6),(30534534912,5),(47994374912,5)]
abbrev Ls382 := [(47994555136,8),(55848419328,6),(56707203072,6),(30064887552,6),(65446874880,7),(30534534912,5),(477216768,5)]
abbrev Ls385 := [(31625172800,9),(49073544000,9),(31146233856,8),(56922427392,8),(65447120640,9),(62159822400,8),(49073359680,7),(49073541120,7),(31625054016,7),(14176800768,6)]
abbrev Ls390 := [(25082032128,7),(22900985856,6),(369190272,5),(20401173696,5),(117469632,4),(20719862976,4)]
abbrev Ls395 := [(59978772480,9),(58888252800,8),(42530404800,8),(25082033600,8),(55616683200,8),(56707206400,7),(40349358400,7),(369190272,5),(23622411648,5),(37581109440,5),(38168168640,5)]
abbrev Ls399 := [(29444015808,7),(11811205824,6),(11814044352,6),(26850201600,6),(20719940800,6),(28353496704,5),(11998593024,5)]
abbrev Ls400 := [(47983020800,7),(15267324800,7)]
abbrev Ls401 := [(66537905984,11),(59978776000,10),(59070443520,9),(16361780160,9),(29451204288,9),(50164067200,8)]
abbrev Ls403 := [(922972215,8)]
abbrev Ls404 := [(16361718720,7),(65446874880,7)]
abbrev Ls406 := [(40358903845,7)]
abbrev Ls407 := [(57797509173,7),(51266715695,8)]
abbrev Ls409 := [(104025,6),(3461133,6),(6656025,6),(218104653,6),(419532825,6),(494143325,7),(357912597,6),(477216768,5)]
abbrev Ls410 := [(369190272,5)]
abbrev Ls411 := [(503441280,6),(374956032,5),(477216768,5)]
abbrev Ls412 := [(494262109,9),(5058579,6),(117469191,6),(184550091,6),(511305600,7)]
abbrev Ls420 := [(55629840435,8),(11998593035,7),(29444015808,7),(44711283264,6)]
abbrev Ls427 := [(55629840435,8),(20401173715,7),(38168168675,7),(53435633664,6)]
abbrev Ls429 := [(16361718735,9),(40358903845,7),(10750569,6)]
abbrev Ls430 := [(65447120640,9),(30534647836,7),(56707203124,7)]
abbrev Ls431 := [(16361718735,9),(31632654365,8),(31625054016,7)]
abbrev Ls437 := [(29451204288,9),(44711283264,6),(52626395136,6),(63265312384,7)]
abbrev Ls438 := [(31632773149,10),(31625172800,9)]
abbrev Ls451 := [(48330365760,9),(11811205835,8),(11814044363,8),(39738298405,8)]
abbrev Ls458 := [(28991141595,9),(46182173419,9),(54774411315,9)]
abbrev Ls462 := [(56922427445,9),(31146235712,9),(48330365760,9),(13962104845,8)]
abbrev Ls477 := [(59070447040,10),(54774411315,9),(39738298405,8)]
abbrev Ls480 := [(57996435456,7),(15032443790,7),(55848419380,7),(30072225792,6),(30064887552,6),(47244823296,6)]
abbrev Ls484 := [(16106189775,9),(28991141595,9)]
abbrev LM3943 := [(51266911215,12),(67628437438,8),(50176125870,9),(67628687422,9),(58902408630,9),(59992968695,9),(1005567739,9),(59993193920,11),(33814343711,11),(528349151,11),(50478379055,10),(51254590400,10),(29451093723,10)]
abbrev LM4071 := [(51266911215,12),(68719476672,12),(50176125870,9),(67628687422,9),(58902408630,9),(937393655,9),(59992968695,9),(68719218624,9),(68719214655,9),(1005567739,9),(528349151,10),(1039654781,10),(64356093691,10),(66537656189,10),(55630052595,10),(51266718703,10),(65447120700,10),(33814218719,10),(64356335296,10),(31632775005,11),(59993190455,11),(51254590400,10),(51254587439,10)]
abbrev LM4095 := [(50478382063,11),(63366479611,11),(64340868859,11),(65514495869,11),(66521915261,11),(59070447095,11),(59993190455,11),(33814343711,11),(66537905984,11),(528349151,10),(66588503998,10),(67612438462,10),(64356093691,10),(33286125535,10),(51254590400,10),(59978776000,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb0 : (((((sI 1606 4063 && cTA [(27,28),(26,27),(25,28),(24,27),(23,24),(22,28),(21,27),(20,24),(19,28),(18,27),(17,24),(14,28),(13,27),(11,24),(10,28),(9,27),(8,24),(7,24),(6,24)] 27263078400 26843649600 4063 1606) && (cTA [(34,35),(16,17),(10,11)] 44023585344 26843649600 4063 1606 && cTA [(34,35),(28,29),(27,29),(26,27),(25,29),(24,27),(23,24),(22,29),(21,27),(20,24),(19,29),(18,27),(17,24),(16,29),(15,27),(14,24),(13,24),(12,24),(10,11)] 44711283264 26843649600 4063 1606)) && ((cTA [(33,35),(28,29),(27,28),(26,29),(25,28),(24,29),(23,24),(22,28),(21,29),(20,24),(19,28),(18,29),(17,24),(15,17),(14,28),(13,29),(11,24),(10,28),(9,29),(8,24),(7,24),(6,24)] 53435633664 26843649600 4063 1606 && cTA [(34,35),(33,35),(32,33),(17,30),(16,30),(15,30),(14,15),(10,32),(9,32),(8,10),(7,9),(6,14),(5,8),(4,7),(3,6),(2,4),(1,3),(0,1)] 39728599077 26843649600 2047 1606) && (sIA 2277 && cT [(22,23),(21,23),(20,23),(18,19),(17,23),(16,18),(15,19),(14,18),(13,19),(12,18)] 37590138915 37581107235 INP_ALL (inpA 2277)))) && (((cT [(31,32),(22,23),(21,23),(20,23),(19,20),(18,20),(17,23),(16,18),(15,20),(14,18),(13,20),(12,18),(1,2)] 39738146853 37581107235 INP_ALL (inpA 2277) && sIA 2047) && (sIA 2381 && cT [(33,35),(32,34),(31,35),(29,34),(28,35),(27,30),(26,34),(25,35),(24,30),(22,34),(21,22),(20,35),(19,30),(17,23),(16,35),(15,34),(14,22),(13,30),(12,18),(11,35),(10,34),(9,30),(8,35),(7,34),(6,30),(5,35),(4,34),(3,30),(2,34),(1,30),(0,30)] 52626395136 9850917 INP_ALL (inpA 2381))) && ((sIA 2023 && sI 2023 2047) && (cT [(21,22),(20,22),(17,23),(16,22),(15,22),(14,22),(12,18),(3,4),(2,4)] 13045809 9850917 INP_ALL (inpA 2381) && sI 364 2047)))) && ((((cTA [(31,32),(30,31),(23,31),(20,31),(19,20),(18,35),(17,23),(16,17),(15,16),(14,35),(13,15),(12,14),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3),(0,2)] 37590138915 39738298368 4087 364 && cTA [(32,35),(30,35),(23,32),(20,32),(18,23),(17,23),(16,17),(15,16),(14,35),(13,15),(12,14),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3),(0,1)] 39738146853 39738298368 4087 364) && (cT [(22,23),(19,20),(17,19),(16,17),(14,22),(13,14),(12,18),(4,5),(2,4),(1,2)] 5058579 9850917 INP_ALL (inpA 2381) && sI 2023 4087)) && ((sI 493 2047 && cTA [(28,29),(27,29),(25,26),(24,26),(23,29),(22,25),(21,24),(20,26),(19,25),(18,24)] 42530402343 41886314535 2047 493) && (cTA [(34,35),(33,34),(32,34),(31,32),(30,32),(22,23),(21,22),(20,21),(19,22),(18,22),(17,32),(16,17),(15,34),(14,33),(13,34),(12,34)] 30072225792 39738298368 3839 364 && sI 1581 3839))) && (((cTA [(33,35),(30,32),(29,32),(28,32),(27,32),(26,32),(25,32),(24,32),(23,30),(21,32),(19,30),(18,34),(17,30),(16,34),(15,30),(14,18),(13,14),(12,13),(11,12),(10,11),(9,10),(8,9),(7,8),(6,7),(5,6),(3,34),(2,22),(1,3),(0,1)] 56922210357 30072225820 4087 1581 && cT [(32,35),(31,35),(23,30),(22,30),(21,30),(20,35),(19,30),(18,32),(17,30),(16,35),(15,17),(13,32),(12,35),(11,12),(10,17),(9,14),(8,12),(7,17),(6,14),(5,12),(4,17),(3,14),(2,17),(1,14),(0,17)] 39738298368 37581107235 INP_ALL (inpA 2277)) && (cT [(34,35),(33,35),(31,35),(30,32),(23,35),(22,34),(21,35),(20,32),(19,34),(18,35),(17,34),(16,34),(15,32),(14,35),(13,17),(12,14),(11,34),(10,32),(9,35),(8,34),(7,32),(6,35),(5,34),(4,32),(3,35),(2,32),(1,35),(0,32)] 55848419328 37581107235 INP_ALL (inpA 2277) && cT [(33,34),(31,34),(30,34),(29,32),(28,30),(27,34),(26,32),(25,30),(24,34),(23,32),(22,30),(21,22),(20,30),(19,34),(18,34),(17,20),(16,18),(15,22),(14,18),(13,16),(12,22),(11,14),(10,12),(9,16),(8,14),(7,12),(6,16),(5,14),(4,12),(3,16),(2,12),(1,16),(0,16)] 22554169344 9850917 INP_ALL (inpA 2381))) && ((sIA 4087 && cTA [(32,34),(30,32),(16,32),(15,30),(14,16),(13,15),(12,33),(11,14),(10,11),(9,10),(8,13),(7,12),(6,7),(5,11),(4,10),(3,7),(2,5),(1,4),(0,1)] 13958644557 26843649600 4093 1606) && (cT [(22,23),(21,22),(19,21),(18,20),(17,18),(16,20),(15,19),(14,16),(13,18),(12,14),(11,16),(10,14),(9,13),(8,10),(7,8),(6,7),(3,5),(2,5)] 170601 9850917 INP_ALL (inpA 2381) && cT [(34,35),(33,35),(32,33),(31,35),(29,33),(28,35),(27,30),(26,33),(25,35),(24,30),(23,33),(22,35),(21,30),(20,35),(19,30),(18,30),(17,35),(15,33),(14,33),(12,30),(11,33),(10,33),(9,35),(8,33),(7,35),(6,30),(5,33),(4,35),(3,30),(2,35),(1,30),(0,30)] 44023585344 9850917 INP_ALL (inpA 2381)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb1 : (((((cT [(34,35),(33,35),(32,33),(31,32),(30,35),(29,33),(28,32),(27,35),(26,33),(25,32),(24,35),(23,33),(22,32),(21,35),(20,32),(19,35),(18,35),(17,32),(15,33),(14,35),(13,33),(12,33),(11,35),(10,35),(9,32),(8,33),(7,35),(6,32),(5,33),(4,35),(3,32),(2,35),(1,32),(0,32)] 47244823296 9850917 INP_ALL (inpA 2381) && sIA 4093) && (sIA 3436 && cT [(33,35),(32,34),(31,34),(30,32),(29,32),(28,29),(27,28),(26,27),(25,26),(24,25),(23,31),(22,23),(21,24),(20,21),(19,23),(18,20),(17,30),(16,20),(15,22),(13,21),(12,14),(11,20),(10,19),(9,18),(8,17),(7,16),(6,14),(5,11),(4,10),(3,8),(2,5),(1,4),(0,2)] 11811205835 56922427392 INP_ALL (inpA 3436))) && ((cT [(28,29),(27,29),(26,27),(25,29),(23,27),(22,29),(21,24),(20,29),(19,24),(18,24),(16,17),(15,16),(13,15),(12,13),(11,14),(10,13),(9,12),(8,10),(7,8),(6,7),(3,5),(2,5)] 687868521 9850917 INP_ALL (inpA 2381) && cT [(34,35),(32,35),(31,33),(29,33),(28,35),(27,33),(26,29),(25,30),(23,27),(22,35),(21,33),(20,29),(19,30),(18,24),(17,35),(16,33),(15,30),(14,33),(13,30),(12,30),(11,33),(10,33),(9,35),(8,33),(7,35),(6,30),(5,33),(4,35),(3,30),(2,35),(1,30),(0,30)] 44711283264 9850917 INP_ALL (inpA 2381)) && (sIA 2675 && cT [(34,35),(32,34),(30,33),(29,32),(28,29),(27,30),(26,28),(25,27),(24,33),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,13),(10,11),(8,10),(5,8),(4,5),(3,6),(2,4),(0,9)] 13958697805 44711283305 INP_ALL (inpA 2675)))) && (((cT [(34,35),(33,34),(30,32),(17,32),(16,17),(15,16),(14,33),(13,31),(12,33),(7,9),(6,7),(5,8),(4,9),(3,7),(2,9),(1,7),(0,9)] 15032443776 37581107235 INP_ALL (inpA 2277) && sIA 3341) && (cT [(32,33),(31,33),(30,32),(29,31),(28,33),(27,32),(26,31),(25,33),(24,32),(23,31),(22,33),(21,32),(20,32),(16,17),(15,17),(13,16),(4,5),(3,5),(1,4)] 15032442894 13844532 INP_ALL (inpA 3341) && sIA 2403)) && ((cT [(34,35),(33,34),(32,33),(31,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(10,11),(9,10),(8,9),(7,8),(6,8),(5,8),(4,5),(3,4),(2,7),(1,9),(0,9)] 58254 39728449893 INP_ALL (inpA 2403) && cT [(32,33),(31,32),(30,33),(29,30),(28,32),(27,33),(26,30),(25,32),(24,33),(23,30),(22,32),(21,33),(20,32),(19,33),(18,33),(16,17),(15,16),(13,15),(12,13),(11,14),(10,13),(9,12),(8,11),(7,10),(6,7),(5,6),(4,5),(3,4),(2,8),(0,9)] 13958644557 9850917 INP_ALL (inpA 2381)) && (cT [(32,33),(31,32),(30,33),(29,30),(28,32),(27,33),(26,30),(25,32),(24,33),(23,30),(22,32),(21,33),(20,32),(19,33),(18,33),(16,17),(15,16),(5,12),(4,5),(3,4),(2,14),(0,15)] 13958696973 9850917 INP_ALL (inpA 2381) && sIA 999)))) && ((((cT [(34,35),(31,35),(29,32),(28,32),(27,30),(26,35),(25,32),(24,33),(23,30),(22,35),(21,32),(20,33),(19,30),(18,35),(17,32),(16,33),(15,30),(14,35),(13,32),(12,33),(10,11),(7,11),(5,8),(4,8),(3,6),(2,11),(1,8),(0,9)] 49073359725 16106189775 INP_ALL (inpA 999) && sIA 2870) && (cT [(33,34),(32,34),(31,32),(30,34),(28,31),(27,34),(26,31),(25,29),(24,35),(23,29),(22,35),(21,29),(20,35),(19,29),(18,35),(17,29),(16,28),(15,17),(14,35),(13,34),(12,16),(11,28),(10,34),(9,16),(8,34)] 55616679936 47983020800 INP_ALL (inpA 2870) && sIA 2285)) && ((cT [(28,29),(27,29),(26,29),(24,25),(23,29),(22,24),(21,25),(20,24),(19,25),(18,24)] 38168309795 37590282275 INP_ALL (inpA 2285) && cT [(34,35),(33,35),(28,29),(27,29),(24,29),(17,24),(16,28),(15,24),(14,28),(13,24),(12,29),(11,28),(10,24),(9,29),(8,24),(7,24),(6,24),(4,5),(3,5)] 53435633713 44711283305 INP_ALL (inpA 2675)) && (sIA 935 && cT [(34,35),(33,34),(32,35),(31,35),(30,35),(28,31),(27,35),(26,29),(24,34),(23,31),(22,35),(21,29),(20,25),(19,34),(18,31),(17,35),(16,29),(15,25),(14,34),(13,31),(12,35),(11,29),(10,35),(9,29),(8,35),(7,35),(6,7),(5,6),(4,28),(3,28),(2,4),(1,34),(0,2)] 55616471091 15032443790 INP_ALL (inpA 935)))) && (((cT [(34,35),(16,17),(4,5)] 20401172499 37581107235 INP_ALL (inpA 2277) && cT [(27,28),(26,28),(23,28),(22,25),(21,24),(20,25),(19,24),(18,24),(17,25),(16,17),(14,28),(13,14),(12,24),(4,5),(2,4),(1,2)] 318844947 9850917 INP_ALL (inpA 2381)) && (cT [(28,29),(27,28),(26,29),(25,28),(23,29),(22,28),(21,24),(20,28),(19,24),(18,24),(17,29),(16,28),(15,28),(14,28),(12,24),(3,4),(2,4)] 822284337 9850917 INP_ALL (inpA 2381) && cT [(33,35),(32,34),(31,35),(28,34),(27,28),(26,35),(25,30),(23,29),(22,34),(21,28),(20,35),(19,30),(18,24),(17,29),(16,35),(15,34),(14,28),(13,30),(12,24),(11,35),(10,34),(9,30),(8,35),(7,34),(6,30),(5,35),(4,34),(3,30),(2,34),(1,30),(0,30)] 53435633664 9850917 INP_ALL (inpA 2381))) && ((cT [(33,34),(32,34),(31,34),(30,34),(29,31),(28,35),(27,31),(26,35),(25,34),(24,31),(23,35),(22,34),(21,31),(20,35),(19,34),(18,31),(17,35),(16,34),(15,31),(14,35),(13,34),(12,31),(11,35),(10,34),(9,31),(8,34),(7,31),(6,31),(5,34),(4,35),(3,35),(2,35),(1,31),(0,31)] 54525952050 39728449893 INP_ALL (inpA 2403) && sIA 3317) && (cT [(33,34),(32,33),(31,33),(30,32),(29,33),(28,35),(27,28),(26,29),(25,29),(24,35),(17,33),(16,33),(15,16),(14,27),(13,27),(12,33),(11,24),(10,24),(9,12),(8,30),(7,24),(6,30),(5,12),(4,6),(3,24),(2,30),(1,24),(0,30)] 49073544000 55616679987 INP_ALL (inpA 3317) && cT [(34,35),(33,35),(31,35),(30,31),(29,32),(28,32),(27,32),(26,35),(25,32),(24,30),(23,35),(22,32),(21,30),(20,35),(19,32),(18,30),(17,35),(16,32),(15,30),(14,35),(13,32),(10,11),(9,11),(8,11),(7,11),(6,7),(5,6),(4,6),(3,6),(2,11),(1,8),(0,1)] 40349206885 15032443790 INP_ALL (inpA 935)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb2 : (((((cT [(34,35),(33,34),(32,33),(31,33),(30,33),(27,33),(26,30),(25,33),(24,32),(23,30),(22,33),(21,32),(20,30),(19,33),(18,32),(17,30),(16,33),(15,32),(14,33),(13,32),(12,33),(7,9),(6,8),(5,6),(4,9),(3,8),(2,9),(1,8),(0,9)] 14176748352 37581107235 INP_ALL (inpA 2277) && cT [(26,27),(25,26),(23,27),(22,26),(21,24),(20,26),(19,24),(18,24),(16,17),(15,16),(13,15),(12,13),(11,14),(10,13),(9,12),(8,11),(7,10),(6,7),(4,5),(3,4)] 218104653 9850917 INP_ALL (inpA 2381)) && (cTA [(33,34),(32,33),(22,32),(21,32),(20,30),(19,32),(18,30),(17,18),(16,20),(15,32),(14,18),(13,30),(12,14),(11,12),(10,18),(9,30),(8,12),(7,12),(6,12)] 22554169344 26843649600 3071 1606 && cT [(34,35),(32,34),(31,33),(30,34),(22,32),(21,33),(20,34),(19,32),(18,33),(17,34),(16,34),(15,32),(14,33),(13,15),(12,14),(11,34),(10,32),(9,33),(8,34),(7,32),(6,33),(5,34),(4,32),(3,33),(2,32),(1,33),(0,32)] 30072225792 37581107235 INP_ALL (inpA 2277))) && ((cT [(32,34),(31,33),(29,34),(28,33),(27,30),(26,34),(25,33),(24,30),(23,34),(21,22),(20,33),(19,30),(17,21),(16,33),(15,34),(14,22),(13,30),(12,18),(11,33),(10,34),(9,30),(8,33),(7,34),(6,30),(5,33),(4,34),(3,30),(2,34),(1,30),(0,30)] 26850201600 9850917 INP_ALL (inpA 2381) && sIA 3047) && (sI 3047 3071 && cTA [(29,30),(28,30),(27,30),(26,30),(25,30),(24,30),(23,30),(21,32),(19,30),(17,30),(16,18),(15,30),(14,18),(13,14),(12,13),(11,12),(10,11),(9,10),(8,9),(7,8),(6,7),(5,6),(3,34),(2,22),(1,5),(0,1)] 31146115101 30072225820 4087 1581))) && (((sI 3333 4087 && cTA [(21,23),(15,17),(3,5)] 7454748 13844532 4087 3333) && (cT [(22,23),(20,21),(17,21),(16,17),(15,22),(14,22),(12,18),(4,5),(3,4),(2,4)] 6656025 9850917 INP_ALL (inpA 2381) && sI 3047 4087)) && ((sI 3429 4087 && cTA [(33,35),(26,28),(25,26),(24,26),(23,27),(22,28),(21,24),(20,26),(19,24),(18,24),(15,17),(3,5)] 31625170973 56922427445 4079 3429) && (cTA [(33,35),(21,23),(15,17),(3,5)] 31146233885 56922427445 4087 3429 && cTA [(33,34),(32,33),(30,32),(16,32),(15,30),(14,15),(12,34),(8,10),(7,9),(6,7),(5,8),(4,7),(3,6),(2,5),(1,3),(0,1)] 22548664341 26843649600 4091 1606)))) && ((((cTA [(32,33),(22,32),(21,32),(20,22),(19,32),(18,20),(17,22),(16,30),(15,32),(14,18),(13,20),(12,34),(11,22),(10,18),(9,20),(8,22),(7,22),(6,22)] 22554169344 26843649600 4091 1606 && sI 1349 4087) && (cTA [(16,20),(14,22),(12,18),(2,4)] 5591061 5591061 4091 1349 && cTA [(32,34),(16,32),(15,30),(14,16),(12,33),(8,10),(7,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] 13958696973 26843649600 4091 1606)) && ((cTA [(34,35),(32,33),(31,32),(30,32),(23,34),(22,23),(21,33),(20,21),(19,33),(18,33),(16,17),(15,34),(14,22),(13,34),(12,34)] 30072225792 39738298368 4091 364 && cT [(22,23),(21,22),(16,17),(15,16),(4,5),(3,4)] 3461133 9850917 INP_ALL (inpA 2381)) && (sIA 4091 && cTA [(33,34),(32,33),(16,30),(15,30),(14,15),(9,32),(8,10),(7,9),(6,14),(5,8),(4,7),(3,6),(2,5),(1,3),(0,1)] 22548664341 26843649600 3071 1606))) && (((cTA [(16,20),(4,18),(2,12)] 5591061 5591061 3071 1349 && sI 2917 4093) && (cTA [(34,35),(16,17),(12,33),(10,11),(9,16),(6,34),(5,8),(4,5),(3,14),(0,32)] 31138633565 48318569325 3071 2917 && cT [(31,34),(30,32),(22,34),(21,22),(19,34),(17,22),(15,32),(13,20),(12,14),(11,34),(9,30),(8,12),(7,18),(6,12),(5,22),(4,16),(3,34),(2,10),(1,22),(0,16)] 31146235712 16106189775 INP_ALL (inpA 999))) && ((cT [(32,34),(31,32),(30,34),(29,34),(28,34),(27,34),(26,34),(25,34),(24,34),(23,34),(22,32),(21,22),(20,32),(19,34),(18,20),(17,18),(16,22),(15,32),(14,34),(13,20),(12,18),(11,22),(10,22),(9,30),(8,34),(7,18),(6,34),(5,10),(4,22),(3,34),(2,10),(1,22)] 31146116928 15032443790 INP_ALL (inpA 935) && cT [(22,23),(21,22),(19,21),(17,18),(16,20),(15,19),(13,18),(12,17),(11,17),(10,14),(9,13),(8,11),(7,8),(6,7),(4,5),(3,4),(2,4)] 104025 9850917 INP_ALL (inpA 2381)) && (cT [(33,34),(32,33),(31,34),(29,33),(28,34),(27,30),(26,33),(25,34),(24,30),(23,33),(22,34),(21,30),(20,34),(19,30),(18,30),(17,34),(16,17),(15,33),(14,33),(12,30),(10,33),(9,34),(8,33),(7,34),(6,30),(5,33),(4,34),(3,30),(2,34),(1,30),(0,30)] 26843649600 9850917 INP_ALL (inpA 2381) && cT [(33,34),(32,33),(31,32),(30,34),(29,33),(28,32),(27,34),(26,33),(25,32),(24,34),(23,33),(22,32),(21,34),(20,32),(19,34),(18,34),(17,32),(16,17),(15,33),(14,34),(13,33),(12,33),(10,34),(9,32),(8,33),(7,34),(6,32),(5,33),(4,34),(3,32),(2,34),(1,32),(0,32)] 30064887552 9850917 INP_ALL (inpA 2381)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb3 : (((((sIA 3071 && sI 365 3071) && (cTA [(33,34),(32,33),(31,33),(29,32),(28,31),(27,30),(26,29),(23,24),(22,24),(20,26),(19,20),(18,28),(17,19),(16,26),(15,18),(14,24),(13,17),(12,24),(11,13),(10,11),(9,10),(8,9),(7,8),(6,7),(5,6),(4,14),(3,5),(2,14),(0,26)] 486658077 22554169365 4094 365 && sI 2850 4087)) && ((cTA [(34,35),(33,34),(32,33),(31,33),(30,32),(28,30),(27,30),(26,30),(25,30),(24,31),(23,25),(22,30),(21,31),(20,30),(16,24),(15,24),(14,24),(13,30),(12,30),(11,24),(10,12),(9,30),(8,12)] 20719939584 47256177408 3967 2850 && sIA 2284) && (cT [(34,35),(31,34),(30,32),(28,31),(27,31),(26,32),(25,34),(24,31),(23,32),(22,34),(21,31),(20,34),(19,31),(18,34),(17,26),(16,17),(14,28),(13,25),(12,28)] 23991508992 37590282240 INP_ALL (inpA 2284) && sIA 3967))) && (((sI 1396 3967 && cTA [(34,35),(33,35),(32,35),(31,32),(30,35),(29,30),(28,35),(27,29),(26,32),(25,28),(24,32),(23,28),(22,27),(21,26),(20,25),(19,24),(18,22),(17,19),(16,32),(15,18),(13,20),(12,13),(11,16),(10,13),(9,12),(8,10)] 47256357632 25082032128 4087 1396) && (cTA [(34,35),(33,34),(22,23),(21,22),(16,17),(15,16),(13,15),(12,13),(11,14),(10,13),(9,12),(8,11),(7,10),(6,7)] 13962052416 39738298368 3583 364 && cTA [(34,35),(33,34),(22,23),(21,22),(16,17),(15,16)] 13962104832 39738298368 3583 364)) && ((cT [(34,35),(32,35),(31,33),(29,35),(28,33),(27,30),(26,35),(25,33),(24,30),(23,33),(22,35),(21,33),(20,23),(19,30),(17,35),(16,33),(15,30),(14,33),(13,30),(12,30),(11,33),(10,33),(9,35),(8,33),(7,35),(6,30),(5,33),(4,35),(3,30),(2,35),(1,30),(0,30)] 44034165312 9850917 INP_ALL (inpA 2381) && sIA 3559) && (sI 3559 3583 && sI 3559 4087)))) && ((((cTA [(34,35),(33,34),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,24),(22,26),(20,24),(19,25),(18,24),(17,23),(16,19),(15,18),(14,17),(11,14),(10,11),(9,20),(8,14)] 7456512 47256177408 3583 2850 && sI 1316 2023) && (cTA [(33,35),(21,23),(15,17)] 30072225792 55848419328 3559 1316 && cTA [(32,34),(31,32),(30,33),(29,34),(28,32),(27,33),(26,34),(25,32),(24,33),(23,34),(22,33),(21,34),(20,34),(19,32),(18,22),(17,20),(16,32),(15,22),(14,22),(10,34),(9,10),(8,22),(7,34),(6,10),(5,22),(4,34),(3,10),(2,10)] 30072112896 13844532 3583 3333)) && ((sI 1380 2023 && cTA [(33,35),(21,23),(15,17)] 31146233856 56922427392 3559 1380) && (sIA 3583 && sI 2346 3583))) && (((cTA [(34,35),(33,34),(32,34),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,24),(22,26),(20,24),(19,25),(18,24),(17,23),(16,19),(15,18),(14,17),(11,14),(10,11),(9,20),(8,14)] 7456512 47256177408 4087 2346 && cTA [(32,34),(31,32),(30,31),(15,30),(14,16),(13,15),(11,14),(9,31),(8,13),(7,12),(6,7),(5,11),(4,10),(3,8),(2,5),(1,4),(0,2)] 11811160779 26843649600 3583 1606) && (cTA [(34,35),(33,34),(31,32),(26,27),(23,27),(22,25),(21,24),(20,25),(19,24),(18,24),(16,17),(15,16),(14,15),(13,15),(12,14),(11,14),(10,13),(9,12),(8,11),(7,10),(6,8)] 11995710144 39738298368 3583 364 && cTA [(31,32),(28,29),(26,29),(24,27),(23,29),(22,25),(21,27),(20,25),(7,8)] 45801802368 47256177408 3583 2346)) && ((cT [(34,35),(33,34),(26,27),(24,25),(23,27),(22,24),(21,25),(20,27),(19,24),(18,25),(17,27),(16,24),(15,25),(14,24),(13,25),(12,24),(4,5),(3,4)] 11995709451 37581107235 INP_ALL (inpA 2277) && cT [(26,27),(23,27),(22,25),(21,24),(20,25),(19,24),(18,24),(16,17),(15,16),(14,15),(13,15),(12,14),(11,14),(10,13),(9,12),(8,11),(7,10),(6,8),(4,5),(3,4),(1,2)] 184550091 9850917 INP_ALL (inpA 2381)) && (cTA [(33,34),(32,34),(31,32),(30,31),(16,31),(15,30),(14,16),(13,15),(12,33),(11,14),(9,11),(8,13),(7,12),(6,8),(5,11),(4,10),(3,8),(2,5),(1,4),(0,2)] 11811160779 26843649600 4093 1606 && cT [(34,35),(33,34),(31,32),(30,31),(27,32),(26,32),(25,31),(24,26),(23,32),(22,31),(21,26),(20,31),(19,26),(18,31),(17,31),(16,17),(15,16),(14,15),(13,25),(12,13),(11,14),(10,13),(9,12),(8,11),(7,10)] 15267267456 37590282240 INP_ALL (inpA 2284)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb4 : (((((cT [(34,35),(33,34),(17,30),(16,17),(15,16),(13,31),(12,33),(8,9),(7,9),(6,7),(5,6),(4,9),(3,7),(2,9),(1,7),(0,9)] 11811205824 37581107235 INP_ALL (inpA 2277) && cT [(34,35),(33,34),(31,33),(27,30),(26,30),(25,33),(24,31),(23,30),(22,33),(21,31),(20,30),(19,33),(18,31),(17,30),(16,33),(15,31),(14,33),(13,31),(12,33),(8,9),(7,9),(6,7),(5,6),(4,9),(3,7),(2,9),(1,7),(0,9)] 11995710144 37581107235 INP_ALL (inpA 2277)) && (cT [(22,23),(21,22),(19,21),(18,20),(17,20),(16,20),(15,19),(14,16),(13,18),(12,17),(11,17),(10,16),(9,14),(8,11),(7,10),(6,8),(4,5),(3,4),(1,2)] 45771 9850917 INP_ALL (inpA 2381) && cTA [(33,35),(23,32),(21,23),(17,30),(15,17),(14,18),(5,34),(3,5),(2,22),(0,16)] 31146233885 56922427445 3839 3429)) && ((cTA [(31,34),(30,33),(29,32),(28,34),(27,33),(26,32),(25,34),(24,33),(23,32),(20,32),(19,34),(18,33),(17,21),(16,34),(15,33),(14,33),(9,34),(8,22),(7,10),(6,34),(5,22),(4,10),(3,34),(2,34)] 30072112896 13844532 3839 3333 && sI 3815 3839) && (sI 3815 4087 && cTA [(20,21),(11,35),(9,32),(8,33)] 47256177408 47256177408 3839 2346))) && (((cTA [(33,34),(31,34),(30,34),(21,22),(20,23),(19,22),(18,22),(17,32),(16,34),(15,34),(14,35),(13,34),(12,34)] 55848419328 39738298368 3839 364 && cTA [(9,11),(8,11),(7,10),(6,8),(5,11),(4,10),(3,8),(2,8)] 13847808 13844532 4087 3333) && (cT [(33,34),(32,33),(31,33),(29,31),(26,32),(25,32),(24,26),(23,32),(22,26),(20,26),(19,20),(18,24),(17,30),(16,18),(15,19),(14,24),(13,18),(11,16),(10,15),(9,13),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3),(0,1)] 40349356069 56922427392 INP_ALL (inpA 3436) && cT [(34,35),(33,34),(32,33),(31,34),(30,33),(29,32),(28,29),(27,31),(26,30),(25,28),(24,27),(17,26),(16,17),(15,25),(14,24),(13,16),(12,15),(11,14),(10,11),(9,13),(8,12),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,3)] 7633661959 47983020800 INP_ALL (inpA 2870))) && ((cT [(32,35),(31,35),(29,30),(28,30),(27,30),(26,35),(25,30),(24,32),(23,35),(22,30),(21,32),(20,35),(19,30),(18,32),(17,30),(16,35),(15,17),(13,32),(12,35),(11,12),(10,17),(9,14),(8,12),(7,17),(6,14),(5,12),(4,17),(3,14),(2,17),(1,14),(0,17)] 40349356032 37581107235 INP_ALL (inpA 2277) && cT [(28,29),(27,29),(26,29),(24,25),(23,29),(22,24),(21,25),(20,24),(19,25),(18,24)] 38168309760 37590282240 INP_ALL (inpA 2284)) && (cT [(28,29),(27,29),(26,29),(24,25),(23,29),(22,24),(21,25),(20,29),(19,24),(18,25),(17,29),(16,24),(15,25),(14,24),(13,25),(12,24)] 38168166435 37581107235 INP_ALL (inpA 2277) && cT [(25,26),(23,25),(22,26),(21,24),(20,26),(19,24),(18,24),(16,17),(15,16),(13,15),(4,5),(3,4),(1,3)] 117469191 9850917 INP_ALL (inpA 2381))))) && ((((sI 1357 2047 && cTA [(27,28),(26,28),(25,26),(24,26),(23,25),(22,28),(21,24),(20,26),(19,24),(18,24),(15,17),(13,15),(3,5),(1,3)] 385970199 14110773 3967 1357) && (cTA [(33,35),(32,35),(27,29),(26,29),(24,28),(17,35),(16,30),(15,35),(14,35),(13,31),(12,34)] 55616679936 25082032128 3967 1396 && sIA 2548)) && ((cT [(33,34),(30,34),(27,28),(26,29),(24,28),(17,32),(16,34),(15,34),(14,35),(13,31),(12,34)] 58888249344 42530402304 INP_ALL (inpA 2548) && cT [(33,35),(32,35),(31,34),(29,32),(28,29),(27,32),(25,29),(24,32),(23,26),(22,29),(21,32),(20,26),(19,29),(18,32),(17,34),(16,35),(15,26),(14,28),(13,29),(12,32),(11,34),(10,35),(9,32),(8,34),(7,35),(4,5),(3,4),(2,4),(1,5)] 56707203124 15032443790 INP_ALL (inpA 935)) && (cT [(27,28),(26,28),(25,28),(24,26),(23,25),(22,28),(21,26),(20,26),(15,17),(13,15),(3,5),(1,3)] 369188886 13844532 INP_ALL (inpA 3341) && cT [(34,35),(33,35),(32,35),(31,35),(30,32),(29,31),(28,35),(27,32),(26,31),(25,35),(24,32),(23,31),(22,35),(21,32),(20,32),(16,17),(15,16),(13,15),(4,5),(3,4),(1,3)] 40802344998 13844532 INP_ALL (inpA 3341)))) && (((cTA [(33,34),(32,34),(31,34),(30,34),(29,31),(28,34),(27,30),(26,28),(25,28),(23,31),(22,34),(21,30),(20,25),(19,28),(18,24),(17,30),(16,28),(15,24),(14,24),(5,34),(3,5),(2,28),(1,3),(0,2)] 20719861779 13844532 3967 3333 && cT [(33,35),(31,34),(29,32),(28,29),(27,28),(26,27),(25,26),(24,25),(23,31),(22,30),(21,24),(20,23),(19,23),(18,20),(17,30),(16,17),(15,22),(14,18),(13,20),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,10),(3,8),(2,5),(1,4),(0,2)] 11814044363 56922427392 INP_ALL (inpA 3436)) && (cT [(33,35),(31,34),(30,31),(29,32),(28,29),(27,28),(25,31),(24,30),(23,31),(22,30),(20,25),(19,20),(17,30),(16,17),(15,19),(14,24),(13,18),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,10),(3,8),(2,5),(1,4),(0,2)] 11995710155 56922427392 INP_ALL (inpA 3436) && cT [(33,35),(32,34),(31,34),(29,31),(28,29),(27,28),(26,27),(25,26),(24,25),(23,32),(22,30),(21,24),(19,23),(17,30),(15,22),(14,18),(13,19),(11,17),(10,16),(9,13),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] 13962104845 56922427392 INP_ALL (inpA 3436))) && ((cT [(33,35),(32,34),(31,34),(30,32),(29,31),(28,29),(27,28),(26,32),(25,32),(24,30),(23,32),(22,30),(20,26),(19,20),(18,24),(17,30),(15,19),(14,24),(13,18),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,10),(3,7),(2,5),(1,4),(0,1)] 14176748365 56922427392 INP_ALL (inpA 3436) && cT [(33,35),(32,34),(31,34),(29,31),(28,29),(27,28),(26,27),(25,26),(24,25),(23,32),(22,30),(21,24),(19,23),(17,30),(15,22),(14,18),(13,19),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,10),(3,7),(2,5),(1,4),(0,1)] 13962052429 56922427392 INP_ALL (inpA 3436)) && (cT [(34,35),(33,34),(26,27),(24,25),(23,27),(22,24),(21,24),(20,25),(19,25),(18,24),(17,21),(16,18),(15,19),(14,18),(13,19),(12,18),(4,5),(3,4)] 11998593035 37590282275 INP_ALL (inpA 2285) && cT [(34,35),(33,34),(26,27),(24,25),(23,27),(22,24),(21,24),(20,25),(19,25),(18,24),(17,21),(16,18),(15,19),(14,18),(13,19),(12,18)] 11998593024 37590282240 INP_ALL (inpA 2284)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb5 : (((((cT [(34,35),(33,34),(31,32),(26,27),(25,26),(24,26),(23,27),(22,24),(21,24),(19,26),(18,24),(17,21),(16,18),(15,20),(14,18),(13,20),(12,18)] 14180155392 37590282240 INP_ALL (inpA 2284) && cT [(34,35),(33,34),(31,32),(30,31),(23,32),(22,23),(21,22),(20,31),(19,20),(18,31),(17,31),(16,17),(15,16),(14,15),(13,19),(12,13),(11,14),(10,13),(9,12),(8,11),(7,10)] 15036056448 37590282240 INP_ALL (inpA 2284)) && (sIA 2253 && cT [(23,26),(22,25),(21,24),(20,25),(19,25),(18,24),(17,20),(16,18),(15,19),(14,18),(13,19),(12,18),(4,5),(3,4),(2,3)] 119275527 9318435 INP_ALL (inpA 2253))) && ((cT [(34,35),(33,34),(30,32),(29,31),(28,30),(27,29),(24,28),(23,28),(22,24),(21,23),(20,22),(19,21),(18,20),(17,32),(16,19),(15,18),(13,26),(12,17),(11,17),(10,16),(9,12),(8,11),(7,10)] 15267324800 42530402304 INP_ALL (inpA 2548) && cT [(34,35),(33,34),(31,33),(21,30),(20,30),(19,33),(18,31),(17,30),(16,33),(15,31),(14,33),(13,31),(12,33),(8,9),(7,9),(6,7),(5,6),(4,9),(3,7),(2,9),(1,7),(0,9)] 11814044352 37581107235 INP_ALL (inpA 2277)) && (cT [(34,35),(33,34),(32,33),(31,33),(30,33),(21,33),(20,30),(19,33),(18,32),(17,30),(16,33),(13,32),(12,33),(11,12),(10,15),(9,14),(8,12),(7,15),(6,14),(5,12),(4,15),(3,14),(2,15),(1,14),(0,15)] 13962104832 37581107235 INP_ALL (inpA 2277) && cT [(34,35),(33,34),(32,33),(31,33),(30,33),(27,33),(26,30),(25,33),(24,32),(23,30),(22,33),(21,32),(20,30),(19,33),(18,32),(17,30),(16,33),(13,32),(12,33),(11,12),(10,15),(9,14),(8,12),(7,15),(6,14),(5,12),(4,15),(3,14),(2,15),(1,14),(0,15)] 14176800768 37581107235 INP_ALL (inpA 2277)))) && (((cT [(26,27),(25,26),(23,27),(22,26),(21,24),(20,26),(19,24),(18,24),(16,17),(15,16),(4,5),(3,4)] 218157069 9850917 INP_ALL (inpA 2381) && cT [(34,35),(32,35),(29,35),(28,35),(27,30),(26,35),(25,31),(24,33),(23,30),(22,35),(21,31),(20,33),(19,30),(18,35),(17,31),(16,33),(15,30),(14,35),(13,31),(12,33),(10,11),(8,11),(5,11),(4,11),(3,6),(2,11),(1,7),(0,9)] 46892321515 16106189775 INP_ALL (inpA 999)) && (cT [(33,34),(31,33),(29,31),(28,29),(27,28),(26,27),(25,26),(24,25),(23,32),(22,24),(21,24),(19,22),(17,30),(16,19),(15,21),(14,18),(13,19),(11,16),(10,15),(9,13),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3),(0,1)] 39738298405 56922427392 INP_ALL (inpA 3436) && cT [(32,34),(31,32),(30,33),(29,34),(28,33),(27,34),(26,34),(25,32),(24,28),(23,27),(22,33),(21,26),(20,34),(19,32),(18,28),(17,26),(16,32),(15,28),(14,28),(10,34),(9,10),(8,28),(7,34),(6,10),(5,28),(4,34),(3,10),(2,10)] 30534534912 13844532 INP_ALL (inpA 3341))) && ((sIA 1018 && cT [(34,35),(33,34),(31,33),(30,35),(27,29),(26,29),(25,27),(24,28),(21,23),(20,23),(19,21),(18,22),(17,32),(16,35),(15,33),(14,34),(13,32),(12,35),(11,33),(10,34),(9,32),(8,35),(7,33),(6,34)] 65447116800 16361718720 INP_ALL (inpA 1018)) && (cT [(34,35),(33,34),(32,33),(30,31),(29,32),(28,31),(27,30),(26,29),(25,27),(23,26),(22,23),(20,28),(19,25),(18,28),(17,20),(16,17),(14,22),(13,19),(12,22)] 374956032 37590282240 INP_ALL (inpA 2284) && sIA 3509)))) && ((((cT [(9,11),(8,10),(6,8),(5,11),(4,10),(3,7),(2,8),(1,7)] 58888252800 58888249398 INP_ALL (inpA 3509) && cT [(31,32),(28,29),(27,29),(26,29),(25,26),(24,26),(23,29),(22,23),(21,24),(19,26),(18,24),(17,23),(16,18),(15,20),(14,18),(13,20),(12,18),(1,2)] 40358903845 37590282275 INP_ALL (inpA 2285)) && (sIA 3279 && cT [(26,28),(25,27),(24,28),(23,25),(20,24),(17,27),(16,28),(15,21),(14,24),(13,21),(12,24),(11,28),(9,11),(7,22),(5,24),(4,6),(3,5),(1,18)] 460064475 13581555 INP_ALL (inpA 3279))) && ((cT [(27,29),(26,28),(23,29),(22,28),(21,25),(20,24),(19,25),(18,24)] 855850227 13581555 INP_ALL (inpA 3279) && cT [(27,28),(26,29),(25,27),(24,28),(23,29),(22,28),(20,24),(19,23),(18,24),(17,27),(16,22),(15,21),(14,18),(13,21),(12,18),(11,28),(9,22),(8,22),(7,22),(5,24),(4,6),(3,18),(2,18),(1,18)] 971247225 13581555 INP_ALL (inpA 3279)) && (cT [(28,29),(27,29),(26,29),(24,25),(23,29),(22,23),(21,24),(20,25),(19,25),(18,24),(17,23),(16,18),(15,19),(14,18),(13,19),(12,18)] 596377635 9318435 INP_ALL (inpA 2253) && sIA 2267))) && (((cT [(27,28),(26,28),(23,25),(21,28),(20,22),(17,28),(16,22),(15,28),(14,22),(13,28),(12,22),(11,28),(10,22),(9,22),(8,22),(7,22),(5,24),(4,6),(1,18)] 869007411 596379875 INP_ALL (inpA 2267) && cTA [(33,35),(32,35),(27,28),(26,27),(24,26),(23,27),(22,26),(21,25),(20,24),(19,21),(18,20),(17,35),(16,30),(15,35),(14,35),(13,31),(12,34)] 54774411264 25082032128 3967 1396) && (cT [(28,29),(27,29),(26,29),(24,25),(23,29),(22,23),(21,24),(20,25),(19,25),(18,24),(17,23),(16,18),(15,19),(14,18),(13,19),(12,18)] 38177341440 37590282240 INP_ALL (inpA 2284) && cT [(33,34),(32,34),(31,34),(29,31),(28,34),(27,30),(26,31),(25,34),(24,30),(23,31),(22,34),(21,30),(20,30),(15,17),(13,15),(12,14),(9,10),(8,10),(7,10),(5,7),(4,10),(3,6),(2,6)] 20401173696 13844532 INP_ALL (inpA 3341))) && ((cT [(34,35),(33,35),(32,35),(31,35),(29,31),(28,35),(27,30),(26,31),(25,35),(24,30),(23,31),(22,35),(21,30),(20,30),(16,17),(15,16),(13,15),(12,14),(10,11),(9,11),(8,11),(7,11),(5,7),(4,11),(3,6),(2,6)] 37581109440 13844532 INP_ALL (inpA 3341) && cT [(34,35),(33,35),(32,35),(29,31),(28,35),(27,29),(26,30),(25,29),(23,31),(22,35),(21,25),(20,30),(19,29),(18,24),(17,25),(16,29),(15,24),(14,24),(10,11),(9,11),(8,11),(7,11),(5,7),(4,11),(3,6),(2,6)] 38168168640 13844532 INP_ALL (inpA 3341)) && (cT [(33,35),(32,34),(31,34),(30,32),(29,31),(28,29),(27,28),(26,32),(25,32),(24,30),(23,32),(22,30),(20,26),(19,20),(18,24),(17,30),(15,19),(14,24),(13,18),(11,17),(10,16),(9,13),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] 14176800781 56922427392 INP_ALL (inpA 3436) && cT [(33,35),(26,28),(25,26),(24,26),(23,27),(22,28),(21,24),(20,26),(19,24),(18,24),(15,17)] 31625170944 56922427392 INP_ALL (inpA 3436)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb6 : (((((cT [(32,33),(31,34),(28,32),(27,32),(26,34),(25,27),(24,32),(23,34),(22,27),(21,32),(20,34),(19,27),(18,32),(17,34),(16,33),(15,26),(14,28),(13,27),(12,32),(11,34),(10,33),(9,32),(8,34),(7,33),(3,4),(2,4),(1,3)] 30534647836 15032443790 INP_ALL (inpA 935) && cT [(32,34),(31,32),(30,32),(29,32),(28,32),(27,28),(26,27),(25,26),(24,33),(23,32),(22,28),(21,27),(20,26),(19,33),(18,32),(17,28),(16,27),(15,26),(14,33),(13,32),(12,28),(11,27),(10,28),(9,27),(8,28),(7,33),(6,7),(5,6),(4,5),(3,28),(2,4),(1,34),(0,1)] 31625052189 15032443790 INP_ALL (inpA 935)) && (cT [(26,28),(25,27),(23,28),(22,27),(21,24),(20,27),(19,24),(18,24),(17,27),(16,17),(15,28),(14,28),(12,24),(4,5),(3,4),(2,4)] 419532825 9850917 INP_ALL (inpA 2381) && cT [(33,34),(32,34),(31,32),(30,34),(29,30),(28,32),(27,34),(26,30),(25,32),(24,34),(23,30),(22,32),(21,34),(20,32),(19,34),(18,34),(16,17),(5,12),(4,5),(2,14),(0,16)] 22548664341 9850917 INP_ALL (inpA 2381))) && ((cT [(33,35),(21,23),(15,17)] 31146233856 56922427392 INP_ALL (inpA 3436) && cT [(34,35),(33,34),(31,32),(26,27),(25,26),(24,26),(23,27),(22,24),(21,24),(19,26),(18,24),(17,21),(16,18),(15,20),(14,18),(13,20),(12,18),(4,5),(3,4),(1,2)] 14180155405 37590282275 INP_ALL (inpA 2285)) && (cT [(33,34),(32,34),(31,33),(30,33),(29,33),(28,33),(27,33),(26,33),(25,33),(24,33),(23,33),(19,33),(18,32),(17,22),(16,21),(15,20),(14,33),(13,32),(12,22),(11,21),(10,22),(9,21),(8,22),(7,33),(6,7),(5,6),(4,5),(3,22),(2,4),(1,34),(0,1)] 31146115101 15032443790 INP_ALL (inpA 935) && cT [(26,27),(25,28),(24,26),(23,27),(22,28),(21,26),(20,26),(15,17),(3,5)] 469876764 13844532 INP_ALL (inpA 3341)))) && (((cT [(34,35),(33,34),(32,33),(30,31),(29,32),(28,31),(27,30),(26,29),(23,26),(22,23),(21,27),(20,28),(19,27),(18,28),(17,20),(16,17),(15,21),(14,22),(13,21),(12,22)] 477216768 37590282240 INP_ALL (inpA 2284) && sIA 1917) && (cT [(33,35),(27,29),(21,23),(15,17),(3,5)] 57811619893 31632773149 INP_ALL (inpA 1917) && cT [(34,35),(33,34),(31,33),(29,30),(28,31),(27,31),(26,30),(25,26),(24,32),(23,26),(22,32),(21,26),(20,32),(19,26),(18,32),(17,26),(16,24),(15,32),(13,30),(12,30),(11,24),(10,12),(9,30),(8,12)] 25082032128 47983020800 INP_ALL (inpA 2870))) && ((cT [(34,35),(33,34),(32,34),(31,32),(30,34),(29,34),(28,31),(27,34),(26,31),(25,27),(24,33),(23,27),(22,33),(21,27),(20,33),(19,27),(18,33),(17,27),(16,28),(14,33),(13,34),(12,16),(11,28),(10,34),(9,16),(8,34)] 29444124672 47983020800 INP_ALL (inpA 2870) && cT [(34,35),(33,34),(28,29),(27,28),(16,17),(15,16)] 16357847040 42530402304 INP_ALL (inpA 2548)) && (cT [(34,35),(33,34),(32,34),(30,32),(28,29),(27,28),(26,27),(24,28),(17,32),(16,17),(15,34),(14,33),(13,31),(12,34)] 32715694080 42530402304 INP_ALL (inpA 2548) && sIA 2036)))) && ((((cT [(33,35),(27,29),(15,17)] 59978772480 33806217216 INP_ALL (inpA 2036) && cT [(27,29),(26,28),(23,27),(22,26),(21,25),(20,24),(19,21),(18,20)] 54774411315 55616679987 INP_ALL (inpA 3317)) && (sIA 2005 && cT [(27,29),(15,17),(3,5)] 922972215 520220703 INP_ALL (inpA 2005))) && ((sIA 1913 && cT [(33,35),(31,32),(27,29),(25,26),(21,23),(19,20),(3,5),(1,2)] 55629840435 31632654365 INP_ALL (inpA 1913)) && (sIA 3581 && cT [(33,35),(27,29),(21,23),(15,17),(3,5)] 33814343711 59993190455 INP_ALL (inpA 3581)))) && (((sI 343 3967 && cTA [(27,28),(26,28),(16,28),(15,28),(14,28),(13,25),(12,24),(9,10),(8,10),(3,4),(2,4)] 318846163 117469639 3967 343) && (cT [(27,28),(26,28),(25,28),(24,26),(23,25),(22,28),(21,26),(20,26),(15,17),(13,15),(9,10),(8,10),(7,10),(6,8),(5,7),(4,10),(3,8),(2,8)] 369190272 13844532 INP_ALL (inpA 3341) && cTA [(21,23),(19,21),(15,17),(13,15),(3,5),(1,3)] 6123543 14110773 3967 1357)) && ((sIA 2549 && cT [(28,29),(27,28),(25,26),(24,25),(23,27),(22,26),(21,25),(20,24),(19,22),(18,21)] 41886314535 42530402343 INP_ALL (inpA 2549)) && (cT [(31,33),(30,32),(29,30),(28,30),(27,30),(26,30),(25,30),(24,30),(23,30),(22,23),(21,33),(20,21),(19,23),(18,35),(17,30),(16,33),(15,30),(14,18),(13,21),(12,33),(11,12),(10,30),(9,18),(8,12),(7,30),(6,18),(5,12),(4,30),(3,18),(2,30),(1,18),(0,30)] 48330362880 37590282275 INP_ALL (inpA 2285) && cT [(33,35),(31,32),(29,32),(27,30),(26,27),(25,26),(24,32),(23,25),(22,24),(21,23),(20,22),(19,21),(18,20),(17,19),(16,18),(15,16),(13,14),(12,32),(11,14),(10,32),(9,32),(6,14),(5,33),(4,6),(3,33),(2,4),(0,15)] 48318566445 44711283305 INP_ALL (inpA 2675)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb7 : (((((cT [(33,35),(31,35),(30,32),(21,23),(20,35),(19,23),(18,35),(17,21),(15,21),(14,33),(13,21),(12,33)] 47256354816 37590282240 INP_ALL (inpA 2284) && sIA 2673) && (cT [(28,29),(26,28),(25,27),(24,25),(23,26),(22,25),(21,24),(20,22),(19,20),(18,19)] 44034162729 44711280681 INP_ALL (inpA 2673) && cT [(34,35),(32,35),(31,33),(30,33),(29,35),(28,30),(27,33),(26,35),(25,30),(24,33),(22,35),(21,33),(20,30),(19,21),(16,35),(15,30),(14,33),(13,15),(11,35),(10,30),(9,33),(8,35),(7,30),(6,33),(5,35),(4,30),(3,33),(2,30),(1,33),(0,30)] 44034330624 9318435 INP_ALL (inpA 2253))) && ((cT [(33,34),(30,33),(27,28),(26,29),(24,27),(17,32),(16,30),(15,16),(14,35),(13,31),(12,15),(10,11),(9,11),(8,11),(6,11),(5,8),(4,6),(3,7),(2,11),(1,7)] 42530404800 58888249398 INP_ALL (inpA 3509) && cT [(34,35),(33,35),(32,35),(31,35),(30,32),(29,31),(28,35),(27,32),(26,31),(25,35),(24,32),(23,31),(22,35),(21,32),(20,32),(16,17),(15,16),(13,15),(10,11),(9,11),(8,11),(7,11),(6,8),(5,7),(4,11),(3,8),(2,8)] 40802347392 13844532 INP_ALL (inpA 3341)) && (cT [(26,27),(24,25),(23,27),(22,24),(21,24),(20,25),(19,25),(18,24),(17,21),(16,18),(15,19),(14,18),(13,19),(12,18),(4,5),(3,4)] 187432971 9318435 INP_ALL (inpA 2253) && cT [(33,35),(27,28),(25,26),(24,26),(23,28),(22,27),(21,26),(20,25),(19,24),(18,21),(15,17)] 59070443520 33806217216 INP_ALL (inpA 2036)))) && (((cT [(27,28),(25,26),(24,26),(23,28),(22,27),(21,26),(20,25),(19,24),(18,21),(15,17),(3,5)] 14643255 520220703 INP_ALL (inpA 2005) && cT [(34,35),(33,34),(31,33),(30,31),(29,31),(27,31),(26,30),(25,27),(24,26),(23,25),(22,24),(21,23),(20,21),(19,20),(18,32),(17,20),(16,18),(15,32),(13,30),(12,30),(11,18),(10,12),(9,30),(8,12)] 24702185472 47983020800 INP_ALL (inpA 2870)) && (cT [(28,29),(27,28),(25,26),(24,25),(23,27),(22,26),(21,25),(20,24),(19,22),(18,21)] 41886314496 42530402304 INP_ALL (inpA 2548) && cTA [(21,23),(19,21),(15,17),(13,15),(3,5),(1,3)] 5857302 13844532 4087 3333)) && ((cT [(22,23),(21,22),(19,21),(16,17),(15,16),(13,15),(4,5),(3,4),(1,3)] 1863687 9850917 INP_ALL (inpA 2381) && sI 868 3047) && (cTA [(20,21),(18,22),(16,30),(15,32),(14,33),(12,34)] 31146233856 31146233856 4007 868 && sI 325 3047)))) && ((((cTA [(18,22),(4,12),(2,14),(0,16)] 5591061 5591061 4007 325 && cTA [(22,34),(21,22),(20,34),(19,22),(18,21),(17,34),(16,21),(14,22),(13,16),(12,33),(11,34),(10,22),(9,16),(8,34),(7,34),(6,34)] 26850201600 26843649600 4031 1606) && (sI 4007 4031 && sI 1385 4091)) && ((cTA [(33,34),(32,33),(31,33),(29,32),(28,31),(27,30),(26,29),(23,24),(22,24),(20,26),(19,20),(18,28),(17,19),(16,26),(15,18),(14,24),(13,17),(12,24),(11,13),(10,11),(9,10),(8,9),(7,8),(6,7),(5,6),(4,14),(3,5),(2,14),(0,26)] 486658077 22554169365 4031 1385 && cT [(31,34),(30,32),(27,34),(25,28),(24,26),(23,34),(22,24),(21,28),(20,26),(19,34),(18,24),(17,28),(15,32),(13,26),(12,14),(11,34),(9,30),(8,12),(7,24),(6,12),(5,28),(4,16),(3,34),(2,10),(1,28),(0,16)] 31625172800 16106189775 INP_ALL (inpA 999)) && (cT [(28,29),(26,28),(25,28),(24,27),(23,26),(22,25),(21,24),(20,22)] 47256357632 47983020800 INP_ALL (inpA 2870) && cT [(33,35),(31,35),(30,32),(29,35),(28,35),(27,29),(26,27),(25,35),(24,29),(23,27),(22,35),(21,29),(20,35),(19,29),(18,35),(17,27),(15,27),(14,33),(13,27),(12,33)] 47983017984 37590282240 INP_ALL (inpA 2284)))) && (((cT [(34,35),(33,35),(31,35),(30,32),(29,35),(28,34),(27,35),(26,32),(25,34),(24,35),(23,32),(22,34),(21,35),(20,32),(19,34),(18,35),(17,34),(16,34),(15,32),(14,35),(13,17),(12,14),(11,34),(10,32),(9,35),(8,34),(7,32),(6,35),(5,34),(4,32),(3,35),(2,32),(1,35),(0,32)] 56707203072 37581107235 INP_ALL (inpA 2277) && cT [(32,34),(31,32),(30,33),(29,34),(28,32),(27,33),(26,34),(25,32),(24,33),(23,34),(22,33),(21,34),(20,34),(19,32),(18,22),(17,20),(16,32),(15,22),(14,22),(10,34),(9,10),(8,22),(7,34),(6,10),(5,22),(4,34),(3,10),(2,10)] 30072112896 13844532 INP_ALL (inpA 3341)) && (sIA 3882 && cT [(27,29),(26,28),(25,27),(24,26),(23,29),(22,28),(21,27),(20,26)] 65431146240 64440241920 INP_ALL (inpA 3882))) && ((sIA 983 && cT [(32,35),(31,34),(30,33),(28,29),(26,30),(25,35),(23,34),(22,33),(21,28),(20,29),(19,34),(18,33),(17,35),(16,30),(15,27),(14,28),(13,29),(12,24),(11,33),(10,34),(8,10),(7,11),(5,35),(4,30),(3,33),(2,34),(1,35),(0,30)] 62159822400 251720655 INP_ALL (inpA 983)) && (sIA 1269 && cT [(34,35),(33,35),(32,33),(31,35),(30,32),(28,33),(26,35),(25,29),(24,35),(23,27),(22,24),(21,27),(20,24),(19,27),(18,24),(17,27),(16,24),(15,27),(14,27),(13,27),(12,33),(11,12),(9,24),(8,30),(7,24),(6,24),(5,30),(4,6),(3,24),(2,30),(1,24),(0,30)] 49073359680 20719939603 INP_ALL (inpA 1269)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb8 : (((((cT [(31,33),(30,32),(29,35),(28,30),(27,35),(26,33),(25,27),(24,29),(23,30),(22,35),(21,33),(20,27),(19,29),(18,35),(17,30),(16,33),(15,30),(14,24),(13,27),(12,33),(11,12),(10,30),(9,24),(8,12),(7,30),(6,24),(5,12),(4,30),(3,24),(2,30),(1,24),(0,30)] 49073541120 37590282275 INP_ALL (inpA 2285) && cT [(31,34),(30,32),(29,32),(27,34),(26,28),(25,32),(24,34),(23,26),(22,24),(21,28),(20,32),(19,34),(18,26),(17,24),(16,28),(15,32),(14,34),(13,26),(12,24),(11,28),(10,28),(9,30),(8,34),(7,24),(6,34),(5,10),(4,28),(3,34),(2,10),(1,28)] 31625054016 15032443790 INP_ALL (inpA 935)) && (cT [(33,34),(31,34),(30,34),(29,32),(28,30),(27,28),(26,30),(25,34),(24,34),(23,32),(22,26),(21,28),(20,30),(19,24),(18,34),(17,26),(16,24),(15,28),(14,24),(13,16),(12,28),(11,14),(10,12),(9,16),(8,14),(7,12),(6,16),(5,14),(4,12),(3,16),(2,12),(1,16),(0,16)] 22900985856 9850917 INP_ALL (inpA 2381) && cT [(34,35),(33,34),(31,33),(30,31),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(13,14),(12,14),(11,13),(10,12),(9,14),(7,13),(6,7),(5,12),(4,14),(3,13),(2,14),(1,13),(0,13)] 117469632 39728449893 INP_ALL (inpA 2403))) && ((cT [(34,35),(31,32),(30,31),(27,28),(26,28),(24,25),(23,28),(22,24),(21,25),(20,28),(19,24),(18,25),(17,28),(16,24),(15,25),(14,28),(13,24),(12,25),(11,28),(10,28),(9,24),(8,25),(7,25),(6,7),(5,28),(4,24),(3,25),(2,24),(1,25),(0,25)] 20719862976 39728449893 INP_ALL (inpA 2403) && sIA 1526) && (cT [(33,35),(32,35),(27,29),(26,29),(24,28),(17,35),(16,30),(15,35),(14,35),(13,31),(12,34),(9,11),(8,11),(6,10)] 55616683200 25082033600 INP_ALL (inpA 1526) && cT [(34,35),(33,34),(32,35),(31,32),(29,34),(28,29),(27,34),(25,29),(24,34),(23,26),(22,29),(21,34),(20,26),(19,29),(18,34),(17,32),(16,35),(15,26),(14,28),(13,29),(12,34),(10,11),(9,32),(8,34),(7,35),(6,8),(5,10),(4,11),(3,8),(2,10),(1,11)] 56707206400 15032443790 INP_ALL (inpA 935)))) && (((cT [(34,35),(33,35),(31,32),(30,31),(28,29),(27,29),(25,29),(24,26),(23,24),(22,29),(21,26),(20,24),(19,29),(18,26),(17,24),(16,17),(15,29),(14,24),(13,26),(12,14),(10,12),(9,17),(8,12),(7,14),(6,11),(5,6),(4,8),(3,11),(2,6),(1,8)] 40349358400 15032443790 INP_ALL (inpA 935) && cT [(33,34),(32,34),(31,34),(30,32),(29,31),(28,34),(27,32),(26,31),(25,34),(24,32),(23,31),(22,34),(21,32),(20,32),(15,17),(13,15),(9,10),(8,10),(7,10),(6,8),(5,7),(4,10),(3,8),(2,8)] 23622411648 13844532 INP_ALL (inpA 3341)) && (cT [(32,34),(31,34),(30,31),(29,31),(28,31),(27,34),(26,28),(25,31),(23,25),(22,34),(21,28),(20,31),(19,24),(18,25),(17,34),(16,28),(15,31),(14,24),(13,25),(12,34),(11,28),(10,28),(9,30),(8,34),(7,24),(6,34),(5,10),(4,28),(3,34),(2,10),(1,28)] 29444015808 15032443790 INP_ALL (inpA 935) && cT [(33,34),(32,35),(31,35),(30,33),(29,32),(28,29),(24,30),(23,25),(22,30),(21,31),(20,21),(19,21),(18,20),(17,19),(16,18),(15,17),(14,15),(13,14),(12,24),(11,24),(10,12),(9,30),(8,12),(7,9),(6,8)] 20719940800 64440241920 INP_ALL (inpA 3882))) && ((cT [(33,34),(32,33),(31,33),(30,34),(29,31),(28,33),(27,31),(26,28),(25,31),(24,34),(23,27),(22,33),(21,25),(20,28),(19,31),(18,34),(17,25),(16,31),(15,34),(14,34),(10,28),(9,10),(8,28),(7,34),(6,10),(5,28),(4,34),(3,10),(2,10)] 28353496704 13844532 INP_ALL (inpA 3341) && cT [(34,35),(33,34),(32,34),(31,35),(30,35),(28,32),(27,35),(26,29),(25,26),(24,28),(23,32),(22,35),(21,29),(20,26),(19,28),(18,32),(17,35),(16,29),(15,26),(14,28),(13,32),(12,35),(11,29),(10,35),(9,29),(8,35),(7,35),(6,7),(5,6),(4,28),(3,28),(2,4),(1,34),(0,1)] 57797509173 15032443790 INP_ALL (inpA 935)) && (cT [(27,28),(26,28),(25,27),(24,28),(23,26),(20,24),(19,20),(17,27),(16,28),(15,21),(14,24),(13,21),(12,24),(11,28),(9,11),(8,22),(7,22),(5,24),(4,6),(3,5),(2,18),(1,18)] 494143325 13581555 INP_ALL (inpA 3279) && sIA 2015)))) && ((((cT [(25,29),(19,23),(13,17),(7,11),(1,5)] 1039654781 528349151 INP_ALL (inpA 2015) && sIA 3835) && (cT [(31,32),(25,26),(19,20),(7,8),(1,2)] 66537656189 64356093691 INP_ALL (inpA 3835) && cT [(33,34),(30,32),(16,30),(15,30),(14,34),(13,31),(12,14),(9,10),(6,8),(4,6),(3,6),(2,10),(1,7),(0,2)] 20401173715 15032443790 INP_ALL (inpA 935))) && ((cT [(34,35),(33,35),(32,35),(30,32),(29,35),(28,35),(27,35),(26,35),(25,31),(24,30),(23,35),(22,31),(21,30),(20,35),(19,31),(18,30),(17,35),(16,31),(15,30),(14,35),(13,31),(10,11),(9,11),(6,8),(5,6),(4,6),(3,6),(2,11),(1,7),(0,2)] 38168168675 15032443790 INP_ALL (inpA 935) && cT [(21,23),(20,23),(16,17),(15,16),(13,15),(12,13),(11,14),(10,13),(9,12),(8,10),(7,8),(6,7),(3,5),(2,5)] 10750569 9850917 INP_ALL (inpA 2381)) && (sIA 3898 && cT [(31,32),(25,26),(19,20),(7,8)] 63265312384 65446874880 INP_ALL (inpA 3898)))) && (((sIA 3053 && cT [(28,29),(26,27),(25,26),(24,25),(23,29),(22,24),(21,27),(20,26),(19,25),(18,24)] 51254587439 50478379055 INP_ALL (inpA 3053)) && (cT [(34,35),(33,34),(32,35),(31,35),(30,32),(29,33),(27,29),(26,28),(25,27),(24,35),(23,27),(22,26),(21,25),(20,24),(19,22),(18,19),(17,33),(16,33),(15,16),(14,21),(13,21),(12,33),(11,18),(10,18),(9,12),(8,30),(7,18),(6,30),(5,12),(4,6),(3,18),(2,30),(1,18),(0,30)] 48330365760 55616679987 INP_ALL (inpA 3317) && cT [(32,34),(16,34),(15,30),(14,34),(13,31),(12,33),(8,10),(4,10),(3,6),(2,10),(1,7),(0,9)] 28991141595 16106189775 INP_ALL (inpA 999))) && ((cT [(34,35),(33,35),(32,33),(30,31),(23,33),(22,33),(21,31),(20,33),(19,30),(18,35),(17,31),(16,33),(15,30),(14,35),(13,31),(12,33),(10,11),(8,11),(5,11),(4,11),(3,6),(2,11),(1,7),(0,9)] 46182173419 16106189775 INP_ALL (inpA 999) && sIA 3823) && (cT [(28,29),(27,28),(26,27),(24,25),(23,29),(22,28),(21,27),(20,24),(19,25),(18,24)] 64340868859 63366479611 INP_ALL (inpA 3823) && sIA 1909))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb9 : (((((cT [(33,35),(26,28),(25,28),(24,25),(23,27),(22,26),(21,25),(20,24),(19,21),(18,19),(15,17),(3,5)] 56922427445 31625170973 INP_ALL (inpA 1909) && sIA 3951) && (cT [(28,29),(27,28),(26,27),(25,26),(23,29),(22,28),(21,27),(20,26),(19,24),(18,24)] 66521915261 65514495869 INP_ALL (inpA 3951) && sIA 3574)) && ((cT [(28,29),(27,29),(25,26),(24,26),(23,28),(22,27),(21,26),(20,25),(19,24),(18,21)] 59070447040 59978776000 INP_ALL (inpA 3574) && cT [(33,34),(30,34),(28,29),(27,28),(26,27),(24,26),(23,27),(22,26),(21,25),(20,24),(19,21),(17,32),(16,34),(15,34),(14,35),(13,31),(12,34)] 57996435456 42530402304 INP_ALL (inpA 2548)) && (cT [(33,35),(32,35),(31,34),(23,32),(22,23),(21,32),(19,23),(18,32),(17,34),(16,35),(15,20),(14,22),(13,23),(12,32),(11,34),(10,35),(9,32),(8,34),(7,35),(4,5),(3,4),(2,4),(1,5)] 55848419380 15032443790 INP_ALL (inpA 935) && sIA 4015))) && (((cT [(28,29),(27,28),(26,27),(25,26),(24,25),(23,29),(22,28),(21,27),(20,26),(19,25)] 67612438462 66588503998 INP_ALL (inpA 4015) && sI 2015 4063) && (cK 62159822400 9 13 (inpA 2015) && cK 59070447095 12 13 (inpA 2023))) && ((sI 2031 2047 && cK 42530402343 9 13 (inpA 2031)) && (sI 2039 4087 && cK 56922427445 9 13 (inpA 2039))))) && ((((sI 2043 2047 && cK 42530402343 9 13 (inpA 2043)) && (sI 2045 4093 && cK 49085340525 11 13 (inpA 2045))) && ((sI 2046 2047 && cK 42530402343 9 13 (inpA 2046)) && (cK 42530402343 9 13 (inpA 2047) && sI 3039 4063))) && (((cK 62159822400 9 13 (inpA 3039) && cK 31146233885 10 13 (inpA 3047)) && (sI 3055 4079 && cK 31625170973 9 13 (inpA 3055))) && ((sI 3063 4087 && cK 31146233885 9 13 (inpA 3063)) && (sI 3067 4091 && cK 31146233885 9 13 (inpA 3067)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb10 : (((((sI 3069 3071 && cK 31146235741 10 13 (inpA 3069)) && (sI 3070 4094 && cK 486658077 8 13 (inpA 3070))) && ((cK 22554169365 8 13 (inpA 3071) && sI 3551 4063) && (cK 62159822400 9 13 (inpA 3551) && cK 67662512064 12 13 (inpA 3559)))) && (((sI 3567 3583 && cK 46892321515 9 13 (inpA 3567)) && (sI 3575 4087 && cK 31146233885 9 13 (inpA 3575))) && ((sI 3579 4091 && cK 31146233885 9 13 (inpA 3579)) && (sI 3581 4093 && cK 16361780175 11 13 (inpA 3581))))) && ((((sI 3582 4094 && cK 486658077 8 13 (inpA 3582)) && (cK 46892321515 9 13 (inpA 3583) && sI 3807 3839)) && ((cK 31146233885 9 13 (inpA 3807) && cK 65514495808 11 13 (inpA 3815)) && (sI 3823 4079 && cK 31625170973 9 13 (inpA 3823)))) && (((sI 3831 4087 && cK 31146233885 9 13 (inpA 3831)) && (sI 3835 4091 && cK 22554169365 8 13 (inpA 3835))) && ((sI 3837 4093 && cK 16361780175 11 13 (inpA 3837)) && (sI 3838 4094 && cK 486658077 8 13 (inpA 3838)))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb11 : (((((cK 31146233885 9 13 (inpA 3839) && sI 3935 3967) && (cK 68702957631 11 13 (inpA 3935) && sI 3943 3967)) && ((sIA 3943 && sI 3951 3967) && (cK 68702957631 11 13 (inpA 3951) && sI 3959 4087))) && (((cK 59070443575 10 13 (inpA 3959) && sI 3963 3967) && (cK 68702957631 11 13 (inpA 3963) && sI 3965 4093)) && ((cK 16361780175 11 13 (inpA 3965) && sI 3966 3967) && (cK 68702957631 11 13 (inpA 3966) && cK 68702957631 11 13 (inpA 3967))))) && ((((sI 3999 4063 && cK 62159822400 9 13 (inpA 3999)) && (cK 31146233885 10 13 (inpA 4007) && sI 4015 4031)) && ((cK 486658077 8 13 (inpA 4015) && sI 4023 4087) && (cK 31146233885 9 13 (inpA 4023) && sI 4027 4031))) && (((cK 486658077 8 13 (inpA 4027) && sI 4029 4093) && (cK 16361780175 11 13 (inpA 4029) && sI 4030 4031)) && ((cK 486658077 8 13 (inpA 4030) && cK 486658077 8 13 (inpA 4031)) && (cK 62159822400 9 13 (inpA 4063) && sIA 4071))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb12 : ((cK 31625170973 9 13 (inpA 4079) && cK 31146233885 9 13 (inpA 4087)) && (cK 22554169365 8 13 (inpA 4091) && (cK 16361780175 11 13 (inpA 4093) && cK 486658077 8 13 (inpA 4094)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc0 : ((((cS 68719476735 8300241409 60419235326 M0 0 0 13 Lnil && cS 59070443575 7526359041 51544084534 0xfffffffffffffffffffffffff 0x20820820820820820 0x259659649249238a1 11 Ls28) && (cS 49073544045 6107070977 42966473068 0x7ffffffffffffffffffffffff 0x20820820820820820 0x249249249238e1861 10 Ls75 && cS 31146233885 5371953153 25774280732 0x7fffffffffffffff 0x20820820820 0x249249228a1 10 Ls86)) && ((cS 31146235741 5371953665 25774282076 0xffffffffffffffffffffffff 0x820820820820 0x9249238e1861 10 Ls123 && cS 65514495808 5380473344 60134022464 0x7ffffffffffffffffffffffff 0x820820820820 0x9659248e2861 11 Ls144) && (cS 16357848015 7751115265 8606732750 0xfffffffffffffffffffffffff 0x20820820820820820 0x259249249249238e1 10 Ls160 && cS 64440487680 4306731520 60133756160 0xffffffffffffffff 0x820820820820 0x9249248e3861 10 Ls179))) && (((cS 59978772535 8153931777 51824840758 0xfffffffffffffffffffffffff 0x820820820820820820 0x9249248e38a28a2861 10 Ls212 && cS 16361780175 7754785281 8606994894 0x7fffffffffffffffffffffffffffffffffff 0x20820820820820820 0x238e38a18628a28a2 10 Ls236) && (cS 51266911215 8300175873 42966735342 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 0x238a28a0 11 Ls242 && cS 528349151 238658049 289691102 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 0x229248a18a1 10 Ls341)) && ((cS 66537905984 6118670848 60419235136 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x9238e38a18a2861 10 Ls385 && cS 68719476672 8300241408 60419235264 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820 0x8e28a2860 11 Ls401) && (cS 68719476735 8300241409 60419235326 M0 0x20820820820820820820 0x238e38a28a4924924961 13 LM3943 && cS 68719476735 8300241409 60419235326 M0 0x20820820820820820820820820820820820 0x238e28a38e38e38e38e3924924924924861 13 LM4071)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc1 : cS 68719476735 8300241409 60419235326 M0 0x820820820820820820820820 0x8e38e38e38e28a28a28a28a2 13 LM4095 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mo0 : (((okA 26843649600 1073840640 25769808960 0xfffff 0 0 6 Lnil (inpA 4063) && okA 62159822400 1745060352 60414762048 0x7fffffffffffffff 0x20820820 0x228a28a2 9 Ls5 (inpA 4063)) && (okA 39738298368 5378277376 34360020992 0xfffff 0 0 6 Lnil (inpA 2047) && (okA 37581107235 3221364737 34359742498 0xfffff 0 0 5 Lnil INP_ALL && okA 37590282240 3230277632 34360004608 0x3ffff 0 0 4 Lnil INP_ALL))) && ((okA 9318435 9052161 266274 0xfffff 0 0 3 Lnil INP_ALL && okA 37590282275 3230277633 34360004642 0x7ffffffff 0x820820 0x8a1820 6 Ls12 INP_ALL) && (okA 40812306432 6452551680 34359754752 16383 0 0 5 Lnil (inpA 2047) && (okA 9850917 9568257 282660 0xfffff 0 0 5 Lnil INP_ALL && okA 55848419328 4304601088 51543818240 0xfffff 0 0 6 Lnil (inpA 2023))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mo1 : ((okA 56922427392 5378342912 51544084480 0xfffffffff 0x20820 0x22861 8 Ls19 (inpA 2023) && (okA 13844532 9633792 4210740 0xfffff 0 0 4 Lnil INP_ALL && okA 14110773 9633793 4476980 0x7ffffffff 0x20820 0x22861 7 Ls22 (inpA 2047))) && ((okA 52626194481 1082130433 51544064048 0x3ffff 0 0 5 Lnil (inpA 2023) && okA 13844532 9633792 4210740 0xfffff 0 0 5 Lnil (inpA 4087)) && (okA 59070447095 7526359041 51544088054 0x3fffffffffffffffffffffffffffffffffffff 32 32 12 Ls29 (inpA 2023) && okA 30072225820 4298211328 25774014492 0x7ffffffff 32 32 7 Ls163 (inpA 3839)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mo2 : ((okA 56922427392 5378342912 51544084480 0xfffffffff 0x820820 0x861861 7 Ls43 INP_ALL && (okA 5591061 1114113 4476948 0x3ffff 0 0 5 Lnil (inpA 4087) && okA 48318569325 5368873473 42949695852 0xfffffffffffffff 0x820820 0x8a28a1 8 Ls50 (inpA 4093))) && ((okA 44711280681 1744830465 42966450216 0xfffff 0 0 3 Lnil INP_ALL && okA 44711283305 1744830977 42966452328 0x7ffffffff 0x20820 0x22820 6 Ls59 INP_ALL) && (okA 39728449893 5368709121 34359740772 0x3ffff 0 0 3 Lnil INP_ALL && okA 15032443790 6442492416 8589951374 0x7ffffffff 0x20820 0x22860 6 Ls479 INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mo3 : (okA 16106189775 7516234241 8589955534 0x7fffffffffffffff 0x820820820 0x8a28a1860 8 Ls483 INP_ALL && (okA 47983020800 5033329152 42949691648 0x7ffffffff 32 32 6 Ls64 INP_ALL && okA 49085340525 6118605313 42966735212 0xffffffffffffffffffffffffffffffffffff 32 32 11 Ls76 (inpA 4093))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mo4 : ((okA 31146233856 5371953152 25774280704 0xfffffffff 0x20820 0x228a1 8 Ls80 (inpA 3047) && okA 5591061 1114113 4476948 0x3ffff 0 0 7 Lnil (inpA 3047)) && (okA 31146233885 5371953153 25774280732 0x7fffffffffffffff 0x820820820 0x8e38e28a0 9 Ls108 (inpA 4091) && (okA 5592405 1114113 4478292 0x7ffffff 32 32 6 Ls122 (inpA 3071) && okA 47256177408 4306502144 42949675264 0xfffff 0 0 5 Lnil (inpA 4087)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mo5 : ((((okA 48330365760 5380407808 42949957952 0xffffffffffffffff 0x820820 0x8e28a1 9 Ls134 (inpA 3559) && okA 47256177408 4306502144 42949675264 0xfffff 0 0 5 Lnil (inpA 3583)) && (okA 61218229824 1084228096 60134001728 0xffffffff 32 32 6 Ls142 (inpA 3583) && okA 67662512064 7528489472 60134022592 0xffffffffffffffffffffffffffffffffffff 32 32 12 Ls145 (inpA 3559))) && ((okA 15032386446 6442451456 8589934990 0x3ffff 0 0 4 Lnil (inpA 4093) && okA 16357786575 7751074305 8606712270 0xffffffffffffffff 0x20820820 0x238e2861 8 Ls155 (inpA 4093)) && (okA 16361780175 7754785281 8606994894 0x7fffffffffffffffffffffffffffffffffff 32 32 11 Ls161 (inpA 4093) && okA 47256354816 4306665472 42949689344 0x3ffff 0 0 5 Lnil (inpA 3839)))) && (((okA 11717376 11698688 18688 0x3ffff 0 0 4 Lnil (inpA 3815) && okA 65514495808 5380473344 60134022464 0x7ffffffffffffffffffffffff 32 32 11 Ls180 (inpA 3815)) && (okA 42530402304 8153866240 34376536064 0xffffffff 2080 2144 6 Ls185 INP_ALL && okA 42530402343 8153866241 34376536102 0x7fffffffffffffff 0x20820820820 0x228a2861860 8 Ls186 INP_ALL)) && ((okA 58888249398 7080189952 51808059446 0xffffffffffffffff 0x820820 0x8a2820 7 Ls210 INP_ALL && okA 68702957631 8288182273 60414775358 0xffffffffffffffffffffffffffffffffffff 32 32 11 Ls213 (inpA 3967)) && (okA 16361718720 7754744320 8606974400 0xfffffffffffffff 0x820820 0x861861 6 Ls229 INP_ALL && okA 15270937486 6681002496 8589934990 0x3fffffffffffff 32 32 5 Ls230 INP_ALL)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mo6 : ((((okA 16361718735 7754744321 8606974414 0x7ffffffffffffffffffffffff 0x820820820 0x922861820 8 Ls232 INP_ALL && okA 251720655 234922497 16798158 0x7fffffffffffffff 0x820820 0x861861 7 Ls235 INP_ALL) && (okA 30541874972 4499440128 26042434844 0x3fffffffffffff 32 32 5 Ls244 INP_ALL && okA 47994374912 5044699648 42949675264 0xffffffff 0 0 4 Lnil INP_ALL)) && ((okA 50175937408 7226262016 42949675392 0x7fffffffffffff 2080 2080 5 Ls246 INP_ALL && okA 67628437438 7226262016 60402175422 0x3ffffffffffffffffffffffffffffffffffffff 2080 2145 7 Ls247 INP_ALL) && (okA 50176125870 7226434048 42949691822 0xfffffffffffffffffffffffffffffffffff 2080 2145 8 Ls248 INP_ALL && okA 65447116860 5044928512 60402188348 0xfffffffffffffffffffffffff 2080 2080 7 Ls252 INP_ALL))) && (((okA 67628687422 7226499072 60402188350 0x3ffffffffffffffffffffffffffffffffffffff 0x20820 0x238e0 8 Ls254 INP_ALL && okA 58902408630 7090151424 51812257206 0x7fffffffffffffffffffffffffffffffffff 32 32 8 Ls261 INP_ALL) && (okA 59978550775 8153726977 51824823798 0x7ffffffffffffffffffffff 32 32 7 Ls265 INP_ALL && okA 59992968695 8163688449 51829280246 0x3fffffffffffffffffffffffffffffffffffff 2080 2081 8 Ls266 INP_ALL)) && ((okA 13581555 9117697 4463858 0xfffffffffffffff 32 32 6 Ls267 INP_ALL && okA 596379875 579338241 17041634 0x7ffffffff 32 32 4 Ls272 INP_ALL) && (okA 1005567739 715891201 289676538 0xfffffffffffffffffffffffffffffffffffffff 0x820820820 0x8e3861861 8 Ls274 INP_ALL && okA 20719940800 3254853632 17465087168 0x7ffffffff 2080 2144 6 Ls280 (inpA 3967))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mo7 : ((okA 55616683200 3791855616 51824827584 0x7fffffffffffffff 0x20820820 0x238e3860 8 Ls282 (inpA 3967) && (okA 59993193920 8163893248 51829300672 0xfffffffffffffffffffffffffffffffffffffff 2080 2144 10 Ls283 (inpA 3967) && okA 31625170973 5570134017 26055036956 0x7fffffffffffffff 0x820820820 0x8a2861820 8 Ls290 INP_ALL)) && ((okA 31632654365 5573181441 26059472924 0x7fffffffffffffff 0x20820 0x20820 7 Ls296 INP_ALL && okA 477216796 204570624 272646172 0xfffffffff 2080 2080 5 Ls297 INP_ALL) && (okA 357912597 68222977 289689620 0xffffffff 0 0 5 Lnil INP_ALL && okA 33806217216 7751180288 26055036928 0x3fffffffffffff 0x20820820 0x21861860 8 Ls308 INP_ALL))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mo8 : (((okA 520220703 234987521 285233182 0xffffffffffffff 0x20820 0x22861 7 Ls321 INP_ALL && (okA 20719939603 3254853633 17465085970 0xfffffffff 2080 2080 6 Ls325 INP_ALL && okA 385970199 100737025 285233174 0x7ffffffff 2080 2080 6 Ls326 INP_ALL)) && ((okA 117469639 100671489 16798150 0xffffffff 32 32 6 Ls328 (inpA 3967) && okA 369190294 100737024 268453270 0xffffffff 2080 2080 5 Ls330 (inpA 3967)) && (okA 385971671 100737025 285234646 0x7fffffffffffff 0x20820820 0x238a1860 8 Ls331 (inpA 3967) && okA 323747859 34078721 289669138 0x3ffff 0 0 4 Lnil (inpA 3967)))) && (((okA 443025050 170394112 272630938 0x7ffffffff 0 0 4 Lnil (inpA 3967) && okA 323825664 34152448 289673216 0xfffff 0 0 3 Lnil (inpA 3967)) && (okA 460175067 170500609 289674458 0x7ffffffffffffffffffffffff 0x20820820 0x248e38a2 8 Ls338 (inpA 3967) && okA 528349120 238658048 289691072 0xfffffffffffffffffffffffff 2080 2210 7 Ls340 (inpA 3967))) && ((okA 44034330665 1084391425 42949939240 0xfffffffff 2080 2080 4 Ls350 INP_ALL && okA 11998593728 3391619584 8606974144 0x7ffffffff 0x20820 0x21820 6 Ls354 (inpA 3967)) && (okA 11998593739 3391619585 8606974154 0xffffffffffffff 0x820820820 0x922861820 8 Ls355 (inpA 3967) && okA 29451093723 3391619585 26059474138 0xffffffffffffffffffffffff 32 32 9 Ls356 (inpA 3967))))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mo9 : ((((okA 13962051597 5371854849 8590196748 0xfffff 0 0 7 Lnil (inpA 4007) && okA 31146233885 5371953153 25774280732 0x7fffffffffffffff 0x820820 0x8e28a1 10 Ls369 (inpA 4007)) && (okA 64440241920 4306502144 60133739776 0x7ffffffff 32 32 5 Ls379 INP_ALL && okA 65446874880 5044699648 60402175232 0xffffffffffffffff 0x820820 0x861820 6 Ls381 INP_ALL)) && ((okA 65447120640 5044929024 60402191616 0x7ffffffffffffffffffffffff 0x20820820820 0x238e18a28a0 8 Ls382 INP_ALL && okA 25082033600 7616929792 17465103808 0x7fffffffffffffff 0x820820820 0x8e38a2860 7 Ls390 INP_ALL) && (okA 50164067200 7214375424 42949691776 0xfffffffffffffff 2080 2080 7 Ls400 INP_ALL && okA 937393655 647700481 289693174 0x3fffffffffffffffffffffffffffffffffffff 32 32 8 Ls403 INP_ALL))) && (((okA 68719218624 8300003840 60419214784 0xffffffffffffffffffffffffffffffffffff 2080 2145 8 Ls404 INP_ALL && okA 51266715695 8300003329 42966712366 0xffffffffffffffffffffffff 32 32 7 Ls406 INP_ALL) && (okA 68719214655 8300003329 60419211326 0xffffffffffffffffffffffffffffffffffff 2080 2081 8 Ls407 INP_ALL && okA 494262109 204571137 289690972 0xffffffffffffffffffffffff 0x820820820820 0x8e28628a28a2 8 Ls409 INP_ALL)) && ((okA 503441280 234988032 268453248 0x7ffffffff 32 32 5 Ls410 INP_ALL && okA 511305600 238658048 272647552 0xfffffffffffffff 0x20820 0x21860 6 Ls411 INP_ALL) && (okA 528349151 238658049 289691102 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 0x228e38e0 9 Ls412 INP_ALL && okA 64356093691 3936879105 60419214586 0x3fffffffffffffffffffffffffffffffffffff 0x820820 0x8e28a1 9 Ls420 INP_ALL)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mo10 : (((okA 55630052595 3800768513 51829284082 0xfffffffffffffffffffffffffffffffffff 0x820820 0x8e28a1 9 Ls427 INP_ALL && (okA 51266718703 8300003841 42966714862 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x238a0 9 Ls429 INP_ALL && okA 65447120700 5044929024 60402191676 0x7fffffffffffffffffffffffffffffffffff 0x20820 0x228a0 9 Ls430 INP_ALL)) && (okA 33814218719 7754744321 26059474398 0x3ffffffffffffffffffffffffffffffffffffff 0x20820 0x22860 9 Ls431 INP_ALL && (okA 64356335296 3937116672 60419218624 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x8a38e0 9 Ls437 INP_ALL && okA 31632775005 5573280257 26059494748 0xfffffffffffffffffffffffffffffffffff 2080 2144 10 Ls438 INP_ALL))) && ((okA 50478382063 7528423937 42949958126 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x8a28a1 10 Ls451 INP_ALL && (okA 63366479611 3232473601 60134006010 0x3ffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10 Ls458 INP_ALL && okA 65514495869 5380473345 60134022524 0x3fffffffffffffffffffffffffffffffffffff 0x820820 0x8a1861 10 Ls462 INP_ALL)) && (okA 59070447095 7526359041 51544088054 0x3fffffffffffffffffffffffffffffffffffff 0x20820 0x22860 10 Ls477 INP_ALL && (okA 66588503998 6454747648 60133756350 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820 0x8e38e28a2 9 Ls480 INP_ALL && okA 33286125535 7516299777 25769825758 0xffffffffffffffffffffffff 2080 2080 9 Ls484 INP_ALL)))) = true := by decide +kernel
lemma s0 : SR 26843649600 4063 6 := pAO2 (bL (bLL mo0)) bN
lemma s1 : SR 27263078400 4063 6 := trAF (bR (bLL (bLL mb0))) (srM (bL (bLL (bLL mb0))) s0)
lemma s2 : SR 44023585344 4063 6 := trAF (bL (bLR (bLL mb0))) (srM (bL (bLL (bLL mb0))) s0)
lemma s3 : SR 44711283264 4063 6 := trAF (bR (bLR (bLL mb0))) (srM (bL (bLL (bLL mb0))) s0)
lemma s4 : SR 53435633664 4063 6 := trAF (bL (bRL (bLL mb0))) (srM (bL (bLL (bLL mb0))) s0)
lemma s5 : SR 62159822400 4063 9 := pAO2 (bR (bLL mo0)) (bc s0 (bc s1 (bc s2 (bc s3 (bc s4 bN)))))
lemma s6 : SR 39728599077 2047 6 := trAF (bR (bRL (bLL mb0))) (srM (bL (bLL (bLL mb0))) s0)
lemma s7 : SR 39738298368 2047 6 := pAO2 (bL (bLR mo0)) bN
lemma s8 : SFA 37581107235 5 := pAO2 (bRL (bLR mo0)) bN
lemma s9 : SFA 37590138915 5 := trAF (bR (bRR (bLL mb0))) (srM (bL (bRR (bLL mb0))) s8)
lemma s10 : SFA 37590282240 4 := pAO2 (bRR (bLR mo0)) bN
lemma s11 : SFA 9318435 3 := pAO2 (bL (bRL mo0)) bN
lemma s12 : SFA 37590282275 6 := pAO2 (bR (bRL mo0)) (bc s8 (bc s9 (bc s10 (bc s11 bN))))
lemma s13 : SR 40812306432 2047 5 := pAO2 (bL (bRR mo0)) bN
lemma s14 : SFA 39738146853 5 := trAF (bL (bLL (bLR mb0))) (srM (bL (bRR (bLL mb0))) s8)
lemma s15 : SFA 9850917 5 := pAO2 (bRL (bRR mo0)) bN
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s16 : SR 41886314535 2047 9 := pAO 7526293505 34360021030 0x7fffffffffffffff 0x820820820820 0x8e38e38e28a2 Ls16 (by decide +kernel) (bc s6 (bc s7 (bc (srM (bR (bLL (bLR mb0))) s12) (bc s13 (bc (srM (bR (bLL (bLR mb0))) s8) (bc (srM (bR (bLL (bLR mb0))) s9) (bc (srM (bR (bLL (bLR mb0))) s14) (bc (srM (bR (bLL (bLR mb0))) s15) bN))))))))
lemma s17 : SR 55848419328 2023 6 := pAO2 (bRR (bRR mo0)) bN
lemma s18 : SFA 52626395136 5 := trAF (bR (bLR (bLR mb0))) (srM (bL (bLR (bLR mb0))) s15)
lemma s19 : SR 56922427392 2023 8 := pAO2 (bLL mo1) (bc s17 (bc (srM (bR (bRL (bLR mb0))) s7) (bc (srM (bL (bRL (bLR mb0))) s18) bN)))
lemma s20 : SFA 13045809 5 := trAF (bL (bRR (bLR mb0))) (srM (bL (bLR (bLR mb0))) s15)
lemma s21 : SFA 13844532 4 := pAO2 (bL (bLR mo1)) bN
lemma s22 : SR 14110773 2047 7 := pAO2 (bR (bLR mo1)) (bc (srM (bR (bLL (bLR mb0))) s15) (bc (srM (bR (bLL (bLR mb0))) s20) (bc (srM (bR (bLL (bLR mb0))) s21) bN)))
lemma s23 : SR 37590138915 4087 6 := trAF (bL (bLL (bRL mb0))) (srM (bR (bRR (bLR mb0))) s7)
lemma s24 : SR 39738146853 4087 6 := trAF (bR (bLL (bRL mb0))) (srM (bR (bRR (bLR mb0))) s7)
lemma s25 : SR 52626194481 2023 5 := pAO2 (bL (bRL mo1)) bN
lemma s26 : SR 13844532 4087 5 := pAO2 (bR (bRL mo1)) bN
lemma s27 : SFA 5058579 5 := trAF (bL (bLR (bRL mb0))) (srM (bL (bLR (bLR mb0))) s15)
abbrev Is28 := mI 59070443575 7526359041 Ls28 (inpA 2023)
abbrev fs28 (k : ℕ) (s : St) := !nopt1F 59070443575 7526359041 51544084534 0xfffffffffffffffffffffffff 0x20820820820820820 k true s.ls s.pz s.ws
abbrev fps28 (k : ℕ) (p : Bool × St) := !nopt1F 59070443575 7526359041 51544084534 0xfffffffffffffffffffffffff 0x20820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs28 : List St := gR 0xfffffffffffffffffffffffff 0x20820820820820820 0x259659649249238a1 11 [] 59070443575 Is28
abbrev Ks28 (k : ℕ) := kids1St 59070443575 0xfffffffffffffffffffffffff 0x20820820820820820 k
abbrev ESs28 := nopt1F_step_expand 59070443575 7526359041 51544084534 0xfffffffffffffffffffffffff 0x20820820820820820
abbrev EPs28 := nopt1F_step_expandP 59070443575 7526359041 51544084534 0xfffffffffffffffffffffffff 0x20820820820820820
abbrev Hx1 := rs28
abbrev Cx1 := Hx1.flatMap (fun s => Ks28 10 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_0 : (Cx1.take 6).all (fps28 10) = true := by decide +kernel
abbrev Hx2 := ((Cx1.drop 6).take 1)
abbrev Cx2 := Hx2.flatMap (Ks28 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx2 : Cx2.all (fps28 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex2 : Hx2.all (fps28 10) = true := EPs28 7 Hx2 (by decide +kernel) hx2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_2 : ((Cx1.drop 7).take 1).all (fps28 10) = true := by decide +kernel
abbrev Hx3 := ((Cx1.drop 8).take 1)
abbrev Cx3 := Hx3.flatMap (Ks28 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx3 : Cx3.all (fps28 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex3 : Hx3.all (fps28 10) = true := EPs28 7 Hx3 (by decide +kernel) hx3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_4 : ((Cx1.drop 9).take 8).all (fps28 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_5 : ((Cx1.drop 17).take 4).all (fps28 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_6 : (Cx1.drop 21).all (fps28 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx1 : Cx1.all (fps28 10) = true := aF Cx1 (fps28 10) 6 jx1c_0 (aN Cx1 (fps28 10) 6 1 ex2 (aN Cx1 (fps28 10) 7 1 jx1c_2 (aN Cx1 (fps28 10) 8 1 ex3 (aN Cx1 (fps28 10) 9 8 jx1c_4 (aN Cx1 (fps28 10) 17 4 jx1c_5 jx1c_6)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex1 : Hx1.all (fs28 11) = true := ESs28 8 Hx1 (by decide +kernel) hx1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os28 : rs28.all (fs28 11) = true := ex1
lemma s28 : SR 59070443575 2023 11 := pA (bLR (bLL mc0)) (bc (srM (bR (bRL (bLR mb0))) s16) (bc s19 (bc (srM (bR (bRL (bLR mb0))) s22) (bc s17 (bc (srM (bR (bLR (bRL mb0))) s23) (bc (srM (bR (bLR (bRL mb0))) s24) (bc (srM (bR (bRL (bLR mb0))) s7) (bc s25 (bc (srM (bR (bRL (bLR mb0))) s13) (bc (srM (bR (bLR (bRL mb0))) s26) (bc (srM (bL (bRL (bLR mb0))) s27) bN))))))))))) os28
lemma s29 : SR 59070447095 2023 12 := pAO2 (bL (bRR mo1)) (bc s28 bN)
lemma s38 : SR 42530402343 2047 9 := trAF (bR (bRL (bRL mb0))) (srM (bL (bRL (bRL mb0))) s16)
lemma s162 : SR 30072225792 3839 6 := trAF (bL (bRR (bRL mb0))) (srM (bR (bRR (bLR mb0))) s7)
lemma s163 : SR 30072225820 3839 7 := pAO2 (bR (bRR mo1)) (bc s162 bN)
lemma s39 : SR 56922210357 4087 7 := trAF (bL (bLL (bRR mb0))) (srM (bR (bRR (bRL mb0))) s163)
lemma s40 : SFA 39738298368 5 := trAF (bR (bLL (bRR mb0))) (srM (bL (bRR (bLL mb0))) s8)
lemma s41 : SFA 55848419328 5 := trAF (bL (bLR (bRR mb0))) (srM (bL (bRR (bLL mb0))) s8)
lemma s42 : SFA 22554169344 5 := trAF (bR (bLR (bRR mb0))) (srM (bL (bLR (bLR mb0))) s15)
lemma s43 : SFA 56922427392 7 := pAO2 (bLL mo2) (bc s40 (bc s41 (bc s42 (bc s18 bN))))
lemma s44 : SR 5591061 4087 5 := pAO2 (bL (bLR mo2)) bN
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s45 : SR 56922427445 4087 9 := pAO 5378342913 51544084532 0x7fffffffffffffff 0x820820820820 0x8e38e38e2861 Ls45 (by decide +kernel) (bc s39 (bc (srM (bL (bRL (bRR mb0))) s43) (bc s24 (bc s44 (bc s26 (bc (srM (bL (bRL (bRR mb0))) s40) (bc (srM (bL (bRL (bRR mb0))) s15) (bc (srM (bL (bRL (bRR mb0))) s20) bN))))))))
lemma s46 : SR 13958644557 4093 6 := trAF (bR (bRL (bRR mb0))) (srM (bL (bLL (bLL mb0))) s0)
lemma s47 : SFA 170601 5 := trAF (bL (bRR (bRR mb0))) (srM (bL (bLR (bLR mb0))) s15)
lemma s48 : SFA 44023585344 5 := trAF (bR (bRR (bRR mb0))) (srM (bL (bLR (bLR mb0))) s15)
lemma s49 : SFA 47244823296 5 := trAF (bL (bLL (bLL mb1))) (srM (bL (bLR (bLR mb0))) s15)
lemma s50 : SR 48318569325 4093 8 := pAO2 (bR (bLR mo2)) (bc s46 (bc (srM (bR (bLL (bLL mb1))) s47) (bc (srM (bR (bLL (bLL mb1))) s48) (bc (srM (bR (bLL (bLL mb1))) s49) bN))))
lemma s216 : SFA 11811205835 7 := trAF (bR (bLR (bLL mb1))) (srM (bL (bLR (bLL mb1))) s43)
lemma s56 : SFA 687868521 5 := trAF (bL (bRL (bLL mb1))) (srM (bL (bLR (bLR mb0))) s15)
lemma s57 : SFA 44711283264 5 := trAF (bR (bRL (bLL mb1))) (srM (bL (bLR (bLR mb0))) s15)
lemma s58 : SFA 44711280681 3 := pAO2 (bL (bRL mo2)) bN
lemma s59 : SFA 44711283305 6 := pAO2 (bR (bRL mo2)) (bc s56 (bc s57 (bc s58 bN)))
lemma s482 : SFA 13958697805 6 := trAF (bR (bRR (bLL mb1))) (srM (bL (bRR (bLL mb1))) s59)
lemma s158 : SFA 15032443776 5 := trAF (bL (bLL (bLR mb1))) (srM (bL (bRR (bLL mb0))) s8)
lemma s319 : SFA 15032442894 4 := trAF (bL (bLR (bLR mb1))) (srM (bR (bLL (bLR mb1))) s21)
lemma s61 : SFA 39728449893 3 := pAO2 (bL (bRR mo2)) bN
lemma s478 : SFA 58254 3 := trAF (bL (bRL (bLR mb1))) (srM (bR (bLR (bLR mb1))) s61)
lemma s479 : SFA 15032443790 6 := pAO2 (bR (bRR mo2)) (bc s158 (bc s319 (bc s478 bN)))
lemma s54 : SFA 13958644557 5 := trAF (bR (bRL (bLR mb1))) (srM (bL (bLR (bLR mb0))) s15)
lemma s165 : SFA 13958696973 5 := trAF (bL (bRR (bLR mb1))) (srM (bL (bLR (bLR mb0))) s15)
lemma s483 : SFA 16106189775 8 := pAO2 (bL mo3) (bc s216 (bc s482 (bc s479 (bc s158 (bc s54 (bc s165 bN))))))
lemma s63 : SFA 49073359725 8 := trAF (bL (bLL (bRL mb1))) (srM (bR (bRR (bLR mb1))) s483)
lemma s64 : SFA 47983020800 6 := pAO2 (bRL mo3) (bc s49 bN)
lemma s188 : SFA 55616679936 6 := trAF (bL (bLR (bRL mb1))) (srM (bR (bLL (bRL mb1))) s64)
lemma s34 : SFA 38168309795 6 := trAF (bL (bRL (bRL mb1))) (srM (bR (bLR (bRL mb1))) s12)
lemma s191 : SFA 53435633713 6 := trAF (bR (bRL (bRL mb1))) (srM (bL (bRR (bLL mb1))) s59)
lemma s194 : SFA 55616471091 6 := trAF (bR (bRR (bRL mb1))) (srM (bL (bRR (bRL mb1))) s479)
lemma s195 : SFA 20401172499 5 := trAF (bL (bLL (bRR mb1))) (srM (bL (bRR (bLL mb0))) s8)
lemma s196 : SFA 318844947 5 := trAF (bR (bLL (bRR mb1))) (srM (bL (bLR (bLR mb0))) s15)
lemma s189 : SFA 822284337 5 := trAF (bL (bLR (bRR mb1))) (srM (bL (bLR (bLR mb0))) s15)
lemma s187 : SFA 53435633664 5 := trAF (bR (bLR (bRR mb1))) (srM (bL (bLR (bLR mb0))) s15)
lemma s193 : SFA 54525952050 3 := trAF (bL (bRL (bRR mb1))) (srM (bR (bLR (bLR mb1))) s61)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s197 : SFA 55616679987 8 := pAO 3791855617 51824824370 0xffffffffffffffff 0x820820820820820 0x9228a28a2861861 Ls197 (by decide +kernel) (bc s188 (bc s34 (bc s191 (bc s194 (bc s195 (bc s8 (bc s196 (bc s189 (bc s187 (bc s193 bN))))))))))
lemma s74 : SFA 49073544000 8 := trAF (bL (bRR (bRR mb1))) (srM (bR (bRL (bRR mb1))) s197)
lemma s62 : SFA 40349206885 6 := trAF (bR (bRR (bRR mb1))) (srM (bL (bRR (bRL mb1))) s479)
lemma s52 : SFA 14176748352 5 := trAF (bL (bLL (bLL mb2))) (srM (bL (bRR (bLL mb0))) s8)
lemma s53 : SFA 218104653 5 := trAF (bR (bLL (bLL mb2))) (srM (bL (bLR (bLR mb0))) s15)
abbrev Is75 := mI 49073544045 6107070977 Ls75 (inpA 4093)
abbrev fs75 (k : ℕ) (s : St) := !nopt1F 49073544045 6107070977 42966473068 0x7ffffffffffffffffffffffff 0x20820820820820820 k true s.ls s.pz s.ws
abbrev fps75 (k : ℕ) (p : Bool × St) := !nopt1F 49073544045 6107070977 42966473068 0x7ffffffffffffffffffffffff 0x20820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs75 : List St := gR 0x7ffffffffffffffffffffffff 0x20820820820820820 0x249249249238e1861 10 [] 49073544045 Is75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js75_0 : (rs75.take 3).all (fs75 10) = true := by decide +kernel
abbrev Ks75 (k : ℕ) := kids1St 49073544045 0x7ffffffffffffffffffffffff 0x20820820820820820 k
abbrev ESs75 := nopt1F_step_expand 49073544045 6107070977 42966473068 0x7ffffffffffffffffffffffff 0x20820820820820820
abbrev EPs75 := nopt1F_step_expandP 49073544045 6107070977 42966473068 0x7ffffffffffffffffffffffff 0x20820820820820820
abbrev Hx4 := ((rs75.drop 3).take 1)
abbrev Cx4 := Hx4.flatMap (fun s => Ks75 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx4 : Cx4.all (fps75 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex4 : Hx4.all (fs75 10) = true := ESs75 7 Hx4 (by decide +kernel) hx4
abbrev Hx5 := (rs75.drop 4)
abbrev Cx5 := Hx5.flatMap (fun s => Ks75 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx5 : Cx5.all (fps75 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex5 : Hx5.all (fs75 10) = true := ESs75 7 Hx5 (by decide +kernel) hx5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os75 : rs75.all (fs75 10) = true := aF rs75 (fs75 10) 3 js75_0 (aN rs75 (fs75 10) 3 1 ex4 ex5)
lemma s75 : SR 49073544045 4093 10 := pA (bRL (bLL mc0)) (bc s50 (bc (srM (bR (bLL (bLL mb1))) s63) (bc (srM (bR (bLL (bLL mb1))) s74) (bc s46 (bc (srM (bR (bLL (bLL mb1))) s62) (bc (srM (bR (bLL (bLL mb1))) s52) (bc (srM (bR (bLL (bLL mb1))) s47) (bc (srM (bR (bLL (bLL mb1))) s53) (bc (srM (bR (bLL (bLL mb1))) s56) (bc (srM (bR (bLL (bLL mb1))) s57) (bc (srM (bR (bLL (bLL mb1))) s49) bN))))))))))) os75
lemma s76 : SR 49085340525 4093 11 := pAO2 (bRR mo3) (bc s75 bN)
lemma s77 : SR 22554169344 3071 6 := trAF (bL (bLR (bLL mb2))) (srM (bL (bLL (bLL mb0))) s0)
lemma s78 : SFA 30072225792 5 := trAF (bR (bLR (bLL mb2))) (srM (bL (bRR (bLL mb0))) s8)
lemma s79 : SFA 26850201600 5 := trAF (bL (bRL (bLL mb2))) (srM (bL (bLR (bLR mb0))) s15)
lemma s80 : SR 31146233856 3047 8 := pAO2 (bLL mo4) (bc (srM (bL (bRR (bLL mb2))) s77) (bc (srM (bR (bRL (bLL mb2))) s78) (bc (srM (bR (bRL (bLL mb2))) s79) bN)))
lemma s81 : SR 5591061 3047 7 := pAO2 (bLR mo4) bN
lemma s83 : SR 31146115101 4087 7 := trAF (bR (bRR (bLL mb2))) (srM (bR (bRR (bRL mb0))) s163)
lemma s84 : SR 7454748 4087 5 := trAF (bR (bLL (bLR mb2))) (srM (bL (bLL (bLR mb2))) s26)
lemma s85 : SFA 6656025 5 := trAF (bL (bLR (bLR mb2))) (srM (bL (bLR (bLR mb0))) s15)
abbrev Is86 := mI 31146233885 5371953153 Ls86 (inpA 3047)
abbrev fs86 (k : ℕ) (s : St) := !nopt1F 31146233885 5371953153 25774280732 0x7fffffffffffffff 0x20820820820 k true s.ls s.pz s.ws
abbrev fps86 (k : ℕ) (p : Bool × St) := !nopt1F 31146233885 5371953153 25774280732 0x7fffffffffffffff 0x20820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs86 : List St := gR 0x7fffffffffffffff 0x20820820820 0x249249228a1 10 [] 31146233885 Is86
abbrev Ks86 (k : ℕ) := kids1St 31146233885 0x7fffffffffffffff 0x20820820820 k
abbrev ESs86 := nopt1F_step_expand 31146233885 5371953153 25774280732 0x7fffffffffffffff 0x20820820820
abbrev EPs86 := nopt1F_step_expandP 31146233885 5371953153 25774280732 0x7fffffffffffffff 0x20820820820
abbrev Hx6 := rs86
abbrev Cx6 := Hx6.flatMap (fun s => Ks86 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx6 : Cx6.all (fps86 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex6 : Hx6.all (fs86 10) = true := ESs86 7 Hx6 (by decide +kernel) hx6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os86 : rs86.all (fs86 10) = true := ex6
lemma s86 : SR 31146233885 3047 10 := pA (bRR (bLL mc0)) (bc s80 (bc s81 (bc (srM (bR (bLR (bLR mb2))) s83) (bc (srM (bR (bLR (bLR mb2))) s84) (bc (srM (bR (bRL (bLL mb2))) s78) (bc (srM (bR (bRL (bLL mb2))) s85) (bc (srM (bR (bRL (bLL mb2))) s79) bN))))))) os86
lemma s97 : SR 31625170973 4079 9 := trAF (bR (bRL (bLR mb2))) (srM (bL (bRL (bLR mb2))) s45)
lemma s101 : SR 31146233885 4087 9 := trAF (bL (bRR (bLR mb2))) (srM (bL (bRL (bLR mb2))) s45)
lemma s102 : SR 22548664341 4091 6 := trAF (bR (bRR (bLR mb2))) (srM (bL (bLL (bLL mb0))) s0)
lemma s103 : SR 22554169344 4091 6 := trAF (bL (bLL (bRL mb2))) (srM (bL (bLL (bLL mb0))) s0)
lemma s104 : SR 5591061 4091 5 := trAF (bL (bLR (bRL mb2))) (srM (bR (bLL (bRL mb2))) s44)
lemma s105 : SR 22554169365 4091 8 := pAO 5369823233 17184346132 0x7ffffffff 0x20820 0x22861 Ls105 (by decide +kernel) (bc s102 (bc s103 (bc s104 bN)))
lemma s106 : SR 13958696973 4091 6 := trAF (bR (bLR (bRL mb2))) (srM (bL (bLL (bLL mb0))) s0)
lemma s107 : SR 30072225792 4091 6 := trAF (bL (bRL (bRL mb2))) (srM (bR (bRR (bLR mb0))) s7)
lemma s100 : SFA 3461133 5 := trAF (bR (bRL (bRL mb2))) (srM (bL (bLR (bLR mb0))) s15)
lemma s108 : SR 31146233885 4091 9 := pAO2 (bRL mo4) (bc s105 (bc s106 (bc s107 (bc (srM (bL (bRR (bRL mb2))) s100) (bc (srM (bL (bRR (bRL mb2))) s85) (bc (srM (bL (bRR (bRL mb2))) s79) bN))))))
lemma s109 : SR 22548664341 3071 6 := trAF (bR (bRR (bRL mb2))) (srM (bL (bLL (bLL mb0))) s0)
lemma s110 : SR 5591061 3071 5 := trAF (bL (bLL (bRR mb2))) (srM (bR (bLL (bRL mb2))) s44)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s111 : SR 22554169365 3071 8 := pAO 5369823233 17184346132 0x7ffffffff 0x20820 0x22861 Ls111 (by decide +kernel) (bc s109 (bc s77 (bc s110 bN)))
lemma s115 : SR 31138633565 3071 8 := trAF (bL (bLR (bRR mb2))) (srM (bR (bLL (bRR mb2))) s50)
lemma s121 : SFA 31146235712 8 := trAF (bR (bLR (bRR mb2))) (srM (bR (bRR (bLR mb1))) s483)
lemma s122 : SR 5592405 3071 6 := pAO2 (bL (bRR mo4)) (bc s110 bN)
lemma s120 : SFA 31146116928 6 := trAF (bL (bRL (bRR mb2))) (srM (bL (bRR (bRL mb1))) s479)
lemma s112 : SFA 104025 5 := trAF (bR (bRL (bRR mb2))) (srM (bL (bLR (bLR mb0))) s15)
lemma s113 : SFA 26843649600 5 := trAF (bL (bRR (bRR mb2))) (srM (bL (bLR (bLR mb0))) s15)
lemma s114 : SFA 30064887552 5 := trAF (bR (bRR (bRR mb2))) (srM (bL (bLR (bLR mb0))) s15)
abbrev Is123 := mI 31146235741 5371953665 Ls123 (inpA 3071)
abbrev fs123 (k : ℕ) (s : St) := !nopt1F 31146235741 5371953665 25774282076 0xffffffffffffffffffffffff 0x820820820820 k true s.ls s.pz s.ws
abbrev fps123 (k : ℕ) (p : Bool × St) := !nopt1F 31146235741 5371953665 25774282076 0xffffffffffffffffffffffff 0x820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs123 : List St := gR 0xffffffffffffffffffffffff 0x820820820820 0x9249238e1861 10 [] 31146235741 Is123
abbrev Ks123 (k : ℕ) := kids1St 31146235741 0xffffffffffffffffffffffff 0x820820820820 k
abbrev ESs123 := nopt1F_step_expand 31146235741 5371953665 25774282076 0xffffffffffffffffffffffff 0x820820820820
abbrev EPs123 := nopt1F_step_expandP 31146235741 5371953665 25774282076 0xffffffffffffffffffffffff 0x820820820820
abbrev Hx7 := rs123
abbrev Cx7 := Hx7.flatMap (fun s => Ks123 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx7 : Cx7.all (fps123 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex7 : Hx7.all (fs123 10) = true := ESs123 7 Hx7 (by decide +kernel) hx7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os123 : rs123.all (fs123 10) = true := ex7
lemma s123 : SR 31146235741 3071 10 := pA (bLL (bLR mc0)) (bc s111 (bc s115 (bc (srM (bL (bLL (bLL mb3))) s121) (bc s122 (bc (srM (bL (bLL (bLL mb3))) s120) (bc (srM (bL (bLL (bLL mb3))) s112) (bc (srM (bL (bLL (bLL mb3))) s113) (bc (srM (bL (bLL (bLL mb3))) s114) bN)))))))) os123
lemma s127 : SR 486658077 4094 8 := trAF (bL (bLR (bLL mb3))) (srM (bR (bLL (bLL mb3))) s111)
lemma s128 : SR 47256177408 4087 5 := pAO2 (bR (bRR mo4)) bN
lemma s200 : SR 20719939584 3967 5 := trAF (bL (bRL (bLL mb3))) (srM (bR (bLR (bLL mb3))) s128)
lemma s201 : SFA 23991508992 4 := trAF (bL (bRR (bLL mb3))) (srM (bR (bRL (bLL mb3))) s10)
lemma s202 : SR 25082032128 3967 7 := pAO 7616929792 17465102336 0x7ffffffff 2080 2209 Ls202 (by decide +kernel) (bc s200 (bc (srM (bR (bRR (bLL mb3))) s201) bN))
lemma s130 : SR 47256357632 4087 7 := trAF (bR (bLL (bLR mb3))) (srM (bL (bLL (bLR mb3))) s202)
lemma s131 : SR 13962052416 3583 6 := trAF (bL (bLR (bLR mb3))) (srM (bR (bRR (bLR mb0))) s7)
lemma s132 : SR 13962104832 3583 6 := trAF (bR (bLR (bLR mb3))) (srM (bR (bRR (bLR mb0))) s7)
lemma s133 : SFA 44034165312 5 := trAF (bL (bRL (bLR mb3))) (srM (bL (bLR (bLR mb0))) s15)
lemma s134 : SR 48330365760 3559 9 := pAO2 (bLL (bLL mo5)) (bc (srM (bR (bRR (bLR mb3))) s130) (bc (srM (bL (bRR (bLR mb3))) s131) (bc (srM (bL (bRR (bLR mb3))) s132) (bc (srM (bR (bRL (bLR mb3))) s133) bN))))
lemma s135 : SR 7456512 3583 5 := trAF (bL (bLL (bRL mb3))) (srM (bR (bLR (bLL mb3))) s128)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s136 : SR 15978240 3583 7 := pAO 11764224 4214016 0x7ffffffff 32 33 Ls136 (by decide +kernel) (bc s135 bN)
lemma s137 : SR 30072225792 3559 6 := trAF (bL (bLR (bRL mb3))) (srM (bR (bLL (bRL mb3))) s17)
lemma s138 : SR 47256177408 3583 5 := pAO2 (bLR (bLL mo5)) bN
lemma s139 : SR 30072112896 3583 5 := trAF (bR (bLR (bRL mb3))) (srM (bL (bLL (bLR mb2))) s26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s140 : SR 64440487680 3559 9 := pAO 4306731520 60133756160 0xffffffffffffffff 0x20820820 0x238e2861 Ls140 (by decide +kernel) (bc (srM (bR (bRR (bLR mb3))) s130) (bc (srM (bL (bRR (bLR mb3))) s136) (bc s137 (bc (srM (bL (bRR (bLR mb3))) s138) (bc (srM (bL (bRR (bLR mb3))) s139) bN)))))
lemma s141 : SR 31146233856 3559 8 := trAF (bR (bRL (bRL mb3))) (srM (bL (bRL (bRL mb3))) s19)
lemma s142 : SR 61218229824 3583 6 := pAO2 (bRL (bLL mo5)) (bc (srM (bL (bRR (bRL mb3))) s133) bN)
lemma s143 : SR 7456512 4087 5 := trAF (bL (bLL (bRR mb3))) (srM (bR (bRR (bRL mb3))) s138)
abbrev Is144 := mI 65514495808 5380473344 Ls144 (inpA 3559)
abbrev fs144 (k : ℕ) (s : St) := !nopt1F 65514495808 5380473344 60134022464 0x7ffffffffffffffffffffffff 0x820820820820 k true s.ls s.pz s.ws
abbrev fps144 (k : ℕ) (p : Bool × St) := !nopt1F 65514495808 5380473344 60134022464 0x7ffffffffffffffffffffffff 0x820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs144 : List St := gR 0x7ffffffffffffffffffffffff 0x820820820820 0x9659248e2861 11 [] 65514495808 Is144
abbrev Ks144 (k : ℕ) := kids1St 65514495808 0x7ffffffffffffffffffffffff 0x820820820820 k
abbrev ESs144 := nopt1F_step_expand 65514495808 5380473344 60134022464 0x7ffffffffffffffffffffffff 0x820820820820
abbrev EPs144 := nopt1F_step_expandP 65514495808 5380473344 60134022464 0x7ffffffffffffffffffffffff 0x820820820820
abbrev Hx8 := rs144
abbrev Cx8 := Hx8.flatMap (fun s => Ks144 10 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx8c_0 : (Cx8.take 7).all (fps144 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx8c_1 : ((Cx8.drop 7).take 7).all (fps144 10) = true := by decide +kernel
abbrev Hx9 := ((Cx8.drop 14).take 1)
abbrev Cx9 := Hx9.flatMap (Ks144 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx9c_0 : (Cx9.take 21).all (fps144 9) = true := by decide +kernel
lemma jx9c_1 : (Cx9.drop 21).all (fps144 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx9 : Cx9.all (fps144 9) = true := aF Cx9 (fps144 9) 21 jx9c_0 jx9c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex9 : Hx9.all (fps144 10) = true := EPs144 7 Hx9 (by decide +kernel) hx9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx8c_3 : (Cx8.drop 15).all (fps144 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx8 : Cx8.all (fps144 10) = true := aF Cx8 (fps144 10) 7 jx8c_0 (aN Cx8 (fps144 10) 7 7 jx8c_1 (aN Cx8 (fps144 10) 14 1 ex9 jx8c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex8 : Hx8.all (fs144 11) = true := ESs144 8 Hx8 (by decide +kernel) hx8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os144 : rs144.all (fs144 11) = true := ex8
lemma s144 : SR 65514495808 3559 11 := pA (bLR (bLR mc0)) (bc s134 (bc s140 (bc s141 (bc (srM (bL (bRR (bLR mb3))) s136) (bc (srM (bL (bRR (bLR mb3))) s131) (bc (srM (bL (bRR (bLR mb3))) s142) (bc (srM (bR (bRR (bLR mb3))) s143) (bc (srM (bL (bRR (bLR mb3))) s139) bN)))))))) os144
lemma s145 : SR 67662512064 3559 12 := pAO2 (bRR (bLL mo5)) (bc s144 bN)
lemma s146 : SR 11811160779 3583 6 := trAF (bR (bLL (bRR mb3))) (srM (bL (bLL (bLL mb0))) s0)
lemma s147 : SR 11995710144 3583 6 := trAF (bL (bLR (bRR mb3))) (srM (bR (bRR (bLR mb0))) s7)
lemma s148 : SR 45801802368 3583 5 := trAF (bR (bLR (bRR mb3))) (srM (bR (bRR (bRL mb3))) s138)
lemma s149 : SFA 11995709451 5 := trAF (bL (bRL (bRR mb3))) (srM (bL (bRR (bLL mb0))) s8)
lemma s150 : SFA 184550091 5 := trAF (bR (bRL (bRR mb3))) (srM (bL (bLR (bLR mb0))) s15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s151 : SR 46892321515 3583 9 := pAO 3925869057 42966452458 0x7fffffffffffffff 0x820820820820 0x8e38e38e28a2 Ls151 (by decide +kernel) (bc s146 (bc s147 (bc (srM (bL (bRR (bRL mb3))) s59) (bc s148 (bc (srM (bL (bRR (bRL mb3))) s149) (bc (srM (bL (bRR (bRL mb3))) s150) (bc (srM (bL (bRR (bRL mb3))) s56) (bc (srM (bL (bRR (bRL mb3))) s57) bN))))))))
lemma s152 : SR 11811160779 4093 6 := trAF (bL (bRR (bRR mb3))) (srM (bL (bLL (bLL mb0))) s0)
lemma s153 : SR 15032386446 4093 4 := pAO2 (bLL (bLR mo5)) bN
lemma s154 : SFA 15267267456 4 := trAF (bR (bRR (bRR mb3))) (srM (bR (bRL (bLL mb3))) s10)
lemma s155 : SR 16357786575 4093 8 := pAO2 (bLR (bLR mo5)) (bc s152 (bc s46 (bc (srM (bR (bLL (bLL mb1))) s53) (bc s153 (bc (srM (bR (bLL (bLL mb1))) s154) bN)))))
lemma s156 : SFA 11811205824 5 := trAF (bL (bLL (bLL mb4))) (srM (bL (bRR (bLL mb0))) s8)
lemma s157 : SFA 11995710144 5 := trAF (bR (bLL (bLL mb4))) (srM (bL (bRR (bLL mb0))) s8)
lemma s159 : SFA 45771 5 := trAF (bL (bLR (bLL mb4))) (srM (bL (bLR (bLR mb0))) s15)
abbrev Is160 := mI 16357848015 7751115265 Ls160 (inpA 4093)
abbrev fs160 (k : ℕ) (s : St) := !nopt1F 16357848015 7751115265 8606732750 0xfffffffffffffffffffffffff 0x20820820820820820 k true s.ls s.pz s.ws
abbrev fps160 (k : ℕ) (p : Bool × St) := !nopt1F 16357848015 7751115265 8606732750 0xfffffffffffffffffffffffff 0x20820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs160 : List St := gR 0xfffffffffffffffffffffffff 0x20820820820820820 0x259249249249238e1 10 [] 16357848015 Is160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js160_0 : (rs160.take 1).all (fs160 10) = true := by decide +kernel
abbrev Ks160 (k : ℕ) := kids1St 16357848015 0xfffffffffffffffffffffffff 0x20820820820820820 k
abbrev ESs160 := nopt1F_step_expand 16357848015 7751115265 8606732750 0xfffffffffffffffffffffffff 0x20820820820820820
abbrev EPs160 := nopt1F_step_expandP 16357848015 7751115265 8606732750 0xfffffffffffffffffffffffff 0x20820820820820820
abbrev Hx10 := ((rs160.drop 1).take 1)
abbrev Cx10 := Hx10.flatMap (fun s => Ks160 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx10 : Cx10.all (fps160 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex10 : Hx10.all (fs160 10) = true := ESs160 7 Hx10 (by decide +kernel) hx10
abbrev Hx11 := ((rs160.drop 2).take 1)
abbrev Cx11 := Hx11.flatMap (fun s => Ks160 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx11c_0 : (Cx11.take 17).all (fps160 9) = true := by decide +kernel
lemma jx11c_1 : (Cx11.drop 17).all (fps160 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx11 : Cx11.all (fps160 9) = true := aF Cx11 (fps160 9) 17 jx11c_0 jx11c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex11 : Hx11.all (fs160 10) = true := ESs160 7 Hx11 (by decide +kernel) hx11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js160_3 : (rs160.drop 3).all (fs160 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os160 : rs160.all (fs160 10) = true := aF rs160 (fs160 10) 1 js160_0 (aN rs160 (fs160 10) 1 1 ex10 (aN rs160 (fs160 10) 2 1 ex11 js160_3))
lemma s160 : SR 16357848015 4093 10 := pA (bRL (bLR mc0)) (bc s155 (bc s152 (bc s46 (bc (srM (bR (bLL (bLL mb1))) s156) (bc (srM (bR (bLL (bLL mb1))) s157) (bc (srM (bR (bLL (bLL mb1))) s52) (bc (srM (bR (bLL (bLL mb1))) s158) (bc (srM (bR (bLL (bLL mb1))) s159) (bc (srM (bR (bLL (bLL mb1))) s150) (bc (srM (bR (bLL (bLL mb1))) s53) (bc s153 bN))))))))))) os160
lemma s161 : SR 16361780175 4093 11 := pAO2 (bRL (bLR mo5)) (bc s160 bN)
lemma s170 : SR 31146233885 3839 9 := trAF (bR (bLR (bLL mb4))) (srM (bL (bRL (bLR mb2))) s45)
lemma s171 : SR 30072112896 3839 5 := trAF (bL (bRL (bLL mb4))) (srM (bL (bLL (bLR mb2))) s26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s172 : SR 30072227584 3815 8 := pAO 4298211840 25774015744 0xfffffffff 0x20820 0x228a1 Ls172 (by decide +kernel) (bc (srM (bR (bRL (bLL mb4))) s162) (bc (srM (bL (bRR (bLL mb4))) s143) (bc (srM (bR (bRL (bLL mb4))) s171) bN)))
lemma s173 : SR 47256177408 3839 5 := trAF (bR (bRR (bLL mb4))) (srM (bR (bRR (bRL mb3))) s138)
lemma s174 : SR 47256354816 3839 5 := pAO2 (bRR (bLR mo5)) bN
lemma s175 : SR 11717376 3815 4 := pAO2 (bLL (bRL mo5)) bN
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s176 : SR 47256357632 3815 8 := pAO 4306665984 42949691648 0x7ffffffff 0x20820 0x238a2 Ls176 (by decide +kernel) (bc (srM (bR (bRL (bLL mb4))) s173) (bc (srM (bR (bRL (bLL mb4))) s174) (bc s175 bN)))
lemma s177 : SR 55848419328 3839 6 := trAF (bL (bLL (bLR mb4))) (srM (bR (bRR (bLR mb0))) s7)
lemma s178 : SR 13847808 4087 5 := trAF (bR (bLL (bLR mb4))) (srM (bL (bLL (bLR mb2))) s26)
abbrev Is179 := mI 64440487680 4306731520 Ls179 (inpA 3815)
abbrev fs179 (k : ℕ) (s : St) := !nopt1F 64440487680 4306731520 60133756160 0xffffffffffffffff 0x820820820820 k true s.ls s.pz s.ws
abbrev fps179 (k : ℕ) (p : Bool × St) := !nopt1F 64440487680 4306731520 60133756160 0xffffffffffffffff 0x820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs179 : List St := gR 0xffffffffffffffff 0x820820820820 0x9249248e3861 10 [] 64440487680 Is179
abbrev Ks179 (k : ℕ) := kids1St 64440487680 0xffffffffffffffff 0x820820820820 k
abbrev ESs179 := nopt1F_step_expand 64440487680 4306731520 60133756160 0xffffffffffffffff 0x820820820820
abbrev EPs179 := nopt1F_step_expandP 64440487680 4306731520 60133756160 0xffffffffffffffff 0x820820820820
abbrev Hx12 := rs179
abbrev Cx12 := Hx12.flatMap (fun s => Ks179 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx12c_0 : (Cx12.take 16).all (fps179 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx12c_1 : (Cx12.drop 16).all (fps179 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx12 : Cx12.all (fps179 9) = true := aF Cx12 (fps179 9) 16 jx12c_0 jx12c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex12 : Hx12.all (fs179 10) = true := ESs179 7 Hx12 (by decide +kernel) hx12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os179 : rs179.all (fs179 10) = true := ex12
lemma s179 : SR 64440487680 3815 10 := pA (bRR (bLR mc0)) (bc s172 (bc s176 (bc (srM (bR (bRL (bLL mb4))) s162) (bc (srM (bR (bRL (bLL mb4))) s177) (bc (srM (bL (bRR (bLL mb4))) s143) (bc (srM (bR (bRL (bLL mb4))) s174) (bc (srM (bL (bRR (bLL mb4))) s178) (bc (srM (bR (bRL (bLL mb4))) s171) bN)))))))) os179
lemma s180 : SR 65514495808 3815 11 := pAO2 (bLR (bRL mo5)) (bc s179 bN)
lemma s182 : SFA 40349356069 7 := trAF (bL (bLR (bLR mb4))) (srM (bL (bLR (bLL mb1))) s43)
lemma s184 : SFA 7633661959 6 := trAF (bR (bLR (bLR mb4))) (srM (bR (bLL (bRL mb1))) s64)
lemma s66 : SFA 40349356032 5 := trAF (bL (bRL (bLR mb4))) (srM (bL (bRR (bLL mb0))) s8)
lemma s32 : SFA 38168309760 4 := trAF (bR (bRL (bLR mb4))) (srM (bR (bRL (bLL mb3))) s10)
lemma s185 : SFA 42530402304 6 := pAO2 (bRL (bRL mo5)) (bc s66 (bc s32 bN))
lemma s31 : SFA 38168166435 5 := trAF (bL (bRR (bLR mb4))) (srM (bL (bRR (bLL mb0))) s8)
lemma s183 : SFA 117469191 5 := trAF (bR (bRR (bLR mb4))) (srM (bL (bLR (bLR mb0))) s15)
lemma s186 : SFA 42530402343 8 := pAO2 (bRR (bRL mo5)) (bc s182 (bc s184 (bc s185 (bc s34 (bc s8 (bc s31 (bc s183 bN)))))))
lemma s199 : SR 385970199 3967 7 := trAF (bR (bLL (bRL mb4))) (srM (bL (bLL (bRL mb4))) s22)
lemma s203 : SR 55616679936 3967 7 := trAF (bL (bLR (bRL mb4))) (srM (bL (bLL (bLR mb3))) s202)
lemma s205 : SFA 58888249344 6 := trAF (bL (bRL (bRL mb4))) (srM (bR (bLR (bRL mb4))) s185)
lemma s208 : SFA 56707203124 6 := trAF (bR (bRL (bRL mb4))) (srM (bL (bRR (bRL mb1))) s479)
lemma s198 : SFA 369188886 4 := trAF (bL (bRR (bRL mb4))) (srM (bR (bLL (bLR mb1))) s21)
lemma s209 : SFA 40802344998 4 := trAF (bR (bRR (bRL mb4))) (srM (bR (bLL (bLR mb1))) s21)
lemma s210 : SFA 58888249398 7 := pAO2 (bLL (bRR mo5)) (bc s205 (bc s208 (bc s198 (bc s209 bN))))
lemma s211 : SR 20719861779 3967 5 := trAF (bL (bLL (bRR mb4))) (srM (bL (bLL (bLR mb2))) s26)
abbrev Is212 := mI 59978772535 8153931777 Ls212 (inpA 3967)
abbrev fs212 (k : ℕ) (s : St) := !nopt1F 59978772535 8153931777 51824840758 0xfffffffffffffffffffffffff 0x820820820820820820 k true s.ls s.pz s.ws
abbrev fps212 (k : ℕ) (p : Bool × St) := !nopt1F 59978772535 8153931777 51824840758 0xfffffffffffffffffffffffff 0x820820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs212 : List St := gR 0xfffffffffffffffffffffffff 0x820820820820820820 0x9249248e38a28a2861 10 [] 59978772535 Is212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js212_0 : (rs212.take 3).all (fs212 10) = true := by decide +kernel
abbrev Ks212 (k : ℕ) := kids1St 59978772535 0xfffffffffffffffffffffffff 0x820820820820820820 k
abbrev ESs212 := nopt1F_step_expand 59978772535 8153931777 51824840758 0xfffffffffffffffffffffffff 0x820820820820820820
abbrev EPs212 := nopt1F_step_expandP 59978772535 8153931777 51824840758 0xfffffffffffffffffffffffff 0x820820820820820820
abbrev Hx13 := ((rs212.drop 3).take 1)
abbrev Cx13 := Hx13.flatMap (fun s => Ks212 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx13 : Cx13.all (fps212 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex13 : Hx13.all (fs212 10) = true := ESs212 7 Hx13 (by decide +kernel) hx13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js212_2 : (rs212.drop 4).all (fs212 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os212 : rs212.all (fs212 10) = true := aF rs212 (fs212 10) 3 js212_0 (aN rs212 (fs212 10) 3 1 ex13 js212_2)
lemma s212 : SR 59978772535 3967 10 := pA (bLL (bRL mc0)) (bc (srM (bR (bRR (bLL mb3))) s186) (bc (srM (bR (bRR (bLL mb3))) s197) (bc s199 (bc s202 (bc s203 (bc (srM (bR (bRR (bLL mb3))) s210) (bc (srM (bR (bRR (bLL mb3))) s185) (bc (srM (bR (bRR (bLL mb3))) s205) (bc s211 (bc (srM (bR (bRR (bLL mb3))) s195) (bc (srM (bR (bRR (bLL mb3))) s31) (bc (srM (bR (bRR (bLL mb3))) s196) bN)))))))))))) os212
lemma s213 : SR 68702957631 3967 11 := pAO2 (bLR (bRR mo5)) (bc s212 bN)
lemma s220 : SFA 11814044363 7 := trAF (bR (bLL (bRR mb4))) (srM (bL (bLR (bLL mb1))) s43)
lemma s221 : SFA 11995710155 7 := trAF (bL (bLR (bRR mb4))) (srM (bL (bLR (bLL mb1))) s43)
lemma s166 : SFA 13962104845 7 := trAF (bR (bLR (bRR mb4))) (srM (bL (bLR (bLL mb1))) s43)
lemma s55 : SFA 14176748365 7 := trAF (bL (bRL (bRR mb4))) (srM (bL (bLR (bLL mb1))) s43)
lemma s223 : SFA 13962052429 7 := trAF (bR (bRL (bRR mb4))) (srM (bL (bLR (bLL mb1))) s43)
lemma s226 : SFA 11998593035 6 := trAF (bL (bRR (bRR mb4))) (srM (bR (bLR (bRL mb1))) s12)
lemma s224 : SFA 11998593024 4 := trAF (bR (bRR (bRR mb4))) (srM (bR (bRL (bLL mb3))) s10)
lemma s227 : SFA 14180155392 4 := trAF (bL (bLL (bLL mb5))) (srM (bR (bRL (bLL mb3))) s10)
lemma s228 : SFA 15036056448 4 := trAF (bR (bLL (bLL mb5))) (srM (bR (bRL (bLL mb3))) s10)
lemma s229 : SFA 16361718720 6 := pAO2 (bRL (bRR mo5)) (bc s224 (bc s227 (bc s228 (bc s154 bN))))
lemma s230 : SFA 15270937486 5 := pAO2 (bRR (bRR mo5)) (bc s154 bN)
lemma s231 : SFA 119275527 3 := trAF (bR (bLR (bLL mb5))) (srM (bL (bLR (bLL mb5))) s11)
lemma s232 : SFA 16361718735 8 := pAO2 (bLL (bLL mo6)) (bc s223 (bc s55 (bc s226 (bc s229 (bc s230 (bc s231 bN))))))
lemma s233 : SFA 15267324800 6 := trAF (bL (bRL (bLL mb5))) (srM (bR (bLR (bRL mb4))) s185)
lemma s218 : SFA 11814044352 5 := trAF (bR (bRL (bLL mb5))) (srM (bL (bRR (bLL mb0))) s8)
lemma s98 : SFA 13962104832 5 := trAF (bL (bRR (bLL mb5))) (srM (bL (bRR (bLL mb0))) s8)
lemma s65 : SFA 14176800768 5 := trAF (bR (bRR (bLL mb5))) (srM (bL (bRR (bLL mb0))) s8)
lemma s234 : SFA 16361780160 8 := pAO 7754785280 8606994880 0xffffffffffffffffffffffff 0x20820820820 0x238e18a28a1 Ls234 (by decide +kernel) (bc s233 (bc s218 (bc s98 (bc s65 (bc s229 (bc s224 (bc s227 bN)))))))
lemma s95 : SFA 218157069 5 := trAF (bL (bLL (bLR mb5))) (srM (bL (bLR (bLR mb0))) s15)
lemma s235 : SFA 251720655 7 := pAO2 (bLR (bLL mo6)) (bc s183 (bc s150 (bc s53 (bc s95 bN))))
abbrev Is236 := mI 16361780175 7754785281 Ls236 INP_ALL
abbrev fs236 (k : ℕ) (s : St) := !nopt1F 16361780175 7754785281 8606994894 0x7fffffffffffffffffffffffffffffffffff 0x20820820820820820 k true s.ls s.pz s.ws
abbrev fps236 (k : ℕ) (p : Bool × St) := !nopt1F 16361780175 7754785281 8606994894 0x7fffffffffffffffffffffffffffffffffff 0x20820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs236 : List St := gR 0x7fffffffffffffffffffffffffffffffffff 0x20820820820820820 0x238e38a18628a28a2 10 [] 16361780175 Is236
lemma js236_0 : (rs236.take 1).all (fs236 10) = true := by decide +kernel
abbrev Ks236 (k : ℕ) := kids1St 16361780175 0x7fffffffffffffffffffffffffffffffffff 0x20820820820820820 k
abbrev ESs236 := nopt1F_step_expand 16361780175 7754785281 8606994894 0x7fffffffffffffffffffffffffffffffffff 0x20820820820820820
abbrev EPs236 := nopt1F_step_expandP 16361780175 7754785281 8606994894 0x7fffffffffffffffffffffffffffffffffff 0x20820820820820820
abbrev Hx14 := ((rs236.drop 1).take 1)
abbrev Cx14 := Hx14.flatMap (fun s => Ks236 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx14 : Cx14.all (fps236 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex14 : Hx14.all (fs236 10) = true := ESs236 7 Hx14 (by decide +kernel) hx14
abbrev Hx15 := ((rs236.drop 2).take 1)
abbrev Cx15 := Hx15.flatMap (fun s => Ks236 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx15 : Cx15.all (fps236 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex15 : Hx15.all (fs236 10) = true := ESs236 7 Hx15 (by decide +kernel) hx15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js236_3 : (rs236.drop 3).all (fs236 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os236 : rs236.all (fs236 10) = true := aF rs236 (fs236 10) 1 js236_0 (aN rs236 (fs236 10) 1 1 ex14 (aN rs236 (fs236 10) 2 1 ex15 js236_3))
lemma s236 : SFA 16361780175 10 := pA (bLR (bRL mc0)) (bc s216 (bc s220 (bc s221 (bc s166 (bc s55 (bc s232 (bc s234 (bc s235 (bc s184 (bc s233 (bc s226 bN))))))))))) os236
lemma s240 : SFA 46892321515 8 := trAF (bR (bLL (bLR mb5))) (srM (bR (bRR (bLR mb1))) s483)
lemma s241 : SFA 39738298405 7 := trAF (bL (bLR (bLR mb5))) (srM (bL (bLR (bLL mb1))) s43)
abbrev Is242 := mI 51266911215 8300175873 Ls242 INP_ALL
abbrev fs242 (k : ℕ) (s : St) := !nopt1F 51266911215 8300175873 42966735342 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 k true s.ls s.pz s.ws
abbrev fps242 (k : ℕ) (p : Bool × St) := !nopt1F 51266911215 8300175873 42966735342 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs242 : List St := gR 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 0x238a28a0 11 [] 51266911215 Is242
abbrev Ks242 (k : ℕ) := kids1St 51266911215 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820 k
abbrev ESs242 := nopt1F_step_expand 51266911215 8300175873 42966735342 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820
abbrev EPs242 := nopt1F_step_expandP 51266911215 8300175873 42966735342 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20820820
abbrev Hx16 := rs242
abbrev Cx16 := Hx16.flatMap (fun s => Ks242 10 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx16 : Cx16.all (fps242 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex16 : Hx16.all (fs242 11) = true := ESs242 8 Hx16 (by decide +kernel) hx16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os242 : rs242.all (fs242 11) = true := ex16
lemma s242 : SFA 51266911215 11 := pA (bRL (bRL mc0)) (bc s236 (bc s240 (bc s63 (bc s74 (bc s241 bN))))) os242
lemma s243 : SFA 30534534912 4 := trAF (bR (bLR (bLR mb5))) (srM (bR (bLL (bLR mb1))) s21)
lemma s244 : SFA 30541874972 5 := pAO2 (bRL (bLL mo6)) (bc s243 bN)
lemma s245 : SFA 47994374912 4 := pAO2 (bRR (bLL mo6)) bN
lemma s246 : SFA 50175937408 5 := pAO2 (bLL (bLR mo6)) (bc s154 (bc s245 bN))
lemma s247 : SFA 67628437438 7 := pAO2 (bLR (bLR mo6)) (bc s244 (bc s246 bN))
lemma s248 : SFA 50176125870 8 := pAO2 (bRL (bLR mo6)) (bc s64 (bc s233 bN))
lemma s251 : SFA 65447116800 6 := trAF (bR (bRL (bLR mb5))) (srM (bL (bRL (bLR mb5))) s229)
lemma s252 : SFA 65447116860 7 := pAO2 (bRR (bLR mo6)) (bc s208 (bc s251 bN))
lemma s253 : SFA 374956032 4 := trAF (bL (bRR (bLR mb5))) (srM (bR (bRL (bLL mb3))) s10)
lemma s254 : SFA 67628687422 8 := pAO2 (bLL (bRL mo6)) (bc s252 (bc s209 (bc s253 bN)))
lemma s260 : SFA 58888252800 7 := trAF (bL (bLL (bRL mb5))) (srM (bR (bRR (bLR mb5))) s210)
lemma s261 : SFA 58902408630 8 := pAO2 (bLR (bRL mo6)) (bc s260 bN)
lemma s264 : SFA 40358903845 6 := trAF (bR (bLL (bRL mb5))) (srM (bR (bLR (bRL mb1))) s12)
lemma s265 : SFA 59978550775 7 := pAO2 (bRL (bRL mo6)) (bc s62 bN)
lemma s266 : SFA 59992968695 8 := pAO2 (bRR (bRL mo6)) (bc s264 (bc s265 bN))
lemma s267 : SFA 13581555 6 := pAO2 (bLL (bRR mo6)) (bc s20 bN)
lemma s268 : SFA 460064475 6 := trAF (bR (bLR (bRL mb5))) (srM (bL (bLR (bRL mb5))) s267)
lemma s269 : SFA 855850227 6 := trAF (bL (bRL (bRL mb5))) (srM (bL (bLR (bRL mb5))) s267)
lemma s270 : SFA 971247225 6 := trAF (bR (bRL (bRL mb5))) (srM (bL (bLR (bRL mb5))) s267)
lemma s271 : SFA 596377635 3 := trAF (bL (bRR (bRL mb5))) (srM (bL (bLR (bLL mb5))) s11)
lemma s272 : SFA 596379875 4 := pAO2 (bLR (bRR mo6)) (bc s271 bN)
lemma s273 : SFA 869007411 4 := trAF (bL (bLL (bRR mb5))) (srM (bR (bRR (bRL mb5))) s272)
lemma s274 : SFA 1005567739 8 := pAO2 (bRL (bRR mo6)) (bc s267 (bc s268 (bc s269 (bc s270 (bc s272 (bc s273 bN))))))
lemma s276 : SR 54774411264 3967 7 := trAF (bR (bLL (bRR mb5))) (srM (bL (bLL (bLR mb3))) s202)
lemma s277 : SFA 38177341440 4 := trAF (bL (bLR (bRR mb5))) (srM (bR (bRL (bLL mb3))) s10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s278 : SR 59993190400 3967 9 := pAO 8163893248 51829297152 0xffffffffffffffffffffffff 0x820820 0x924861 Ls278 (by decide +kernel) (bc s202 (bc s276 (bc (srM (bR (bRR (bLL mb3))) s253) (bc (srM (bR (bRR (bLL mb3))) s277) bN))))
lemma s279 : SFA 20401173696 4 := trAF (bR (bLR (bRR mb5))) (srM (bR (bLL (bLR mb1))) s21)
lemma s280 : SR 20719940800 3967 6 := pAO2 (bRR (bRR mo6)) (bc s200 (bc (srM (bR (bRR (bLL mb3))) s279) bN))
lemma s281 : SFA 37581109440 4 := trAF (bL (bRL (bRR mb5))) (srM (bR (bLL (bLR mb1))) s21)
lemma s237 : SFA 38168168640 4 := trAF (bR (bRL (bRR mb5))) (srM (bR (bLL (bLR mb1))) s21)
lemma s282 : SR 55616683200 3967 8 := pAO2 (bLL mo7) (bc s203 (bc s280 (bc (srM (bR (bRR (bLL mb3))) s279) (bc (srM (bR (bRR (bLL mb3))) s281) (bc (srM (bR (bRR (bLL mb3))) s237) bN)))))
lemma s283 : SR 59993193920 3967 10 := pAO2 (bL (bLR mo7)) (bc s278 (bc s282 bN))
lemma s284 : SFA 14176800781 7 := trAF (bL (bRR (bRR mb5))) (srM (bL (bLR (bLL mb1))) s43)
lemma s92 : SFA 31625170944 7 := trAF (bR (bRR (bRR mb5))) (srM (bL (bLR (bLL mb1))) s43)
lemma s287 : SFA 30534647836 6 := trAF (bL (bLL (bLL mb6))) (srM (bL (bRR (bRL mb1))) s479)
lemma s289 : SFA 31625052189 6 := trAF (bR (bLL (bLL mb6))) (srM (bL (bRR (bRL mb1))) s479)
lemma s96 : SFA 419532825 5 := trAF (bL (bLR (bLL mb6))) (srM (bL (bLR (bLR mb0))) s15)
lemma s169 : SFA 22548664341 5 := trAF (bR (bLR (bLL mb6))) (srM (bL (bLR (bLR mb0))) s15)
lemma s290 : SFA 31625170973 8 := pAO2 (bR (bLR mo7)) (bc s284 (bc s92 (bc s287 (bc s289 (bc s96 (bc s169 bN))))))
lemma s99 : SFA 31146233856 7 := trAF (bL (bRL (bLL mb6))) (srM (bL (bLR (bLL mb1))) s43)
lemma s292 : SFA 14180155405 6 := trAF (bR (bRL (bLL mb6))) (srM (bR (bLR (bRL mb1))) s12)
lemma s295 : SFA 31146115101 6 := trAF (bL (bRR (bLL mb6))) (srM (bL (bRR (bRL mb1))) s479)
lemma s296 : SFA 31632654365 7 := pAO2 (bL (bRL mo7)) (bc s292 (bc s295 (bc s289 bN)))
lemma s285 : SFA 469876764 4 := trAF (bR (bRR (bLL mb6))) (srM (bR (bLL (bLR mb1))) s21)
lemma s249 : SFA 477216768 4 := trAF (bL (bLL (bLR mb6))) (srM (bR (bRL (bLL mb3))) s10)
lemma s297 : SFA 477216796 5 := pAO2 (bR (bRL mo7)) (bc s285 (bc s249 bN))
lemma s298 : SFA 357912597 5 := pAO2 (bL (bRR mo7)) bN
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s299 : SFA 31632773149 9 := pAO 5573279745 26059493404 0x7ffffffffffffffffffffffff 0x20820820820820 0x238e38e38a1860 Ls299 (by decide +kernel) (bc s290 (bc s99 (bc s296 (bc s292 (bc s65 (bc s95 (bc s96 (bc s297 (bc s298 bN)))))))))
lemma s441 : SFA 57811619893 9 := trAF (bL (bLR (bLR mb6))) (srM (bR (bLL (bLR mb6))) s299)
lemma s305 : SFA 25082032128 6 := trAF (bR (bLR (bLR mb6))) (srM (bR (bLL (bRL mb1))) s64)
lemma s306 : SFA 29444124672 6 := trAF (bL (bRL (bLR mb6))) (srM (bR (bLL (bRL mb1))) s64)
lemma s301 : SFA 16357847040 6 := trAF (bR (bRL (bLR mb6))) (srM (bR (bLR (bRL mb4))) s185)
lemma s307 : SFA 32715694080 6 := trAF (bL (bRR (bLR mb6))) (srM (bR (bLR (bRL mb4))) s185)
lemma s308 : SFA 33806217216 8 := pAO2 (bR (bRR mo7)) (bc s92 (bc s305 (bc s306 (bc s301 (bc s307 bN)))))
lemma s387 : SFA 59978772480 8 := trAF (bL (bLL (bRL mb6))) (srM (bR (bRR (bLR mb6))) s308)
lemma s443 : SFA 54774411315 8 := trAF (bR (bLL (bRL mb6))) (srM (bR (bRL (bRR mb1))) s197)
lemma s321 : SFA 520220703 7 := pAO2 (bL (bLL mo8)) (bc s95 (bc s196 (bc s285 bN)))
lemma s402 : SFA 922972215 7 := trAF (bR (bLR (bRL mb6))) (srM (bL (bLR (bRL mb6))) s321)
lemma s419 : SFA 55629840435 7 := trAF (bR (bRL (bRL mb6))) (srM (bL (bRL (bRL mb6))) s296)
lemma s325 : SFA 20719939603 6 := pAO2 (bRL (bLL mo8)) (bc s195 (bc s196 bN))
lemma s326 : SFA 385970199 6 := pAO2 (bRR (bLL mo8)) (bc s183 (bc s196 bN))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s444 : SFA 59993190455 10 := pAO 8163893249 51829297206 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x238e38e28a2861860 Ls444 (by decide +kernel) (bc s441 (bc s186 (bc s387 (bc s443 (bc s210 (bc s402 (bc s419 (bc s325 (bc s326 (bc s184 (bc s305 bN)))))))))))
lemma s327 : SFA 33814343711 10 := trAF (bR (bRR (bRL mb6))) (srM (bL (bRR (bRL mb6))) s444)
lemma s328 : SR 117469639 3967 6 := pAO2 (bLL (bLR mo8)) (bc (srM (bR (bRR (bLL mb3))) s183) bN)
lemma s329 : SR 318846163 3967 6 := trAF (bR (bLL (bRR mb6))) (srM (bL (bLL (bRR mb6))) s328)
lemma s258 : SFA 369190272 4 := trAF (bL (bLR (bRR mb6))) (srM (bR (bLL (bLR mb1))) s21)
lemma s330 : SR 369190294 3967 5 := pAO2 (bLR (bLR mo8)) (bc (srM (bR (bRR (bLL mb3))) s198) (bc (srM (bR (bRR (bLL mb3))) s258) bN))
lemma s331 : SR 385971671 3967 8 := pAO2 (bRL (bLR mo8)) (bc s199 (bc s328 (bc s329 (bc s330 (bc (srM (bR (bRR (bLL mb3))) s258) bN)))))
lemma s334 : SR 6123543 3967 7 := trAF (bR (bLR (bRR mb6))) (srM (bL (bLL (bRL mb4))) s22)
lemma s335 : SR 323747859 3967 4 := pAO2 (bRR (bLR mo8)) bN
lemma s336 : SR 443025050 3967 4 := pAO2 (bLL (bRL mo8)) bN
lemma s337 : SR 323825664 3967 3 := pAO2 (bLR (bRL mo8)) bN
lemma s338 : SR 460175067 3967 8 := pAO2 (bRL (bRL mo8)) (bc (srM (bR (bRR (bLL mb3))) s27) (bc (srM (bR (bRR (bLL mb3))) s150) (bc s335 (bc s336 (bc s337 bN)))))
lemma s339 : SR 503441310 3967 7 := pAO 234988032 268453278 0x7fffffffffffffff 0x20820 0x228a1 Ls339 (by decide +kernel) (bc s330 (bc (srM (bR (bRR (bLL mb3))) s198) (bc (srM (bR (bRR (bLL mb3))) s258) bN)))
lemma s340 : SR 528349120 3967 7 := pAO2 (bRR (bRL mo8)) (bc (srM (bR (bRR (bLL mb3))) s258) (bc (srM (bR (bRR (bLL mb3))) s253) bN))
abbrev Is341 := mI 528349151 238658049 Ls341 (inpA 3967)
abbrev fs341 (k : ℕ) (s : St) := !nopt1F 528349151 238658049 289691102 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 k true s.ls s.pz s.ws
abbrev fps341 (k : ℕ) (p : Bool × St) := !nopt1F 528349151 238658049 289691102 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs341 : List St := gR 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 0x229248a18a1 10 [] 528349151 Is341
abbrev Ks341 (k : ℕ) := kids1St 528349151 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 k
abbrev ESs341 := nopt1F_step_expand 528349151 238658049 289691102 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820
abbrev EPs341 := nopt1F_step_expandP 528349151 238658049 289691102 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820
abbrev Hx17 := rs341
abbrev Cx17 := Hx17.flatMap (fun s => Ks341 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx17c_0 : (Cx17.take 13).all (fps341 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx17c_1 : (Cx17.drop 13).all (fps341 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx17 : Cx17.all (fps341 9) = true := aF Cx17 (fps341 9) 13 jx17c_0 jx17c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex17 : Hx17.all (fs341 10) = true := ESs341 7 Hx17 (by decide +kernel) hx17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os341 : rs341.all (fs341 10) = true := ex17
lemma s341 : SR 528349151 3967 10 := pA (bRR (bRL mc0)) (bc s331 (bc s334 (bc s338 (bc s339 (bc (srM (bR (bRR (bLL mb3))) s183) (bc (srM (bR (bRR (bLL mb3))) s150) (bc s340 bN))))))) os341
lemma s344 : SFA 41886314535 8 := trAF (bR (bRL (bRR mb6))) (srM (bL (bRL (bRR mb6))) s186)
lemma s346 : SFA 48330362880 6 := trAF (bL (bRR (bRR mb6))) (srM (bR (bLR (bRL mb1))) s12)
lemma s348 : SFA 48318566445 6 := trAF (bR (bRR (bRR mb6))) (srM (bL (bRR (bLL mb1))) s59)
lemma s129 : SFA 47256354816 4 := trAF (bL (bLL (bLL mb7))) (srM (bR (bRL (bLL mb3))) s10)
lemma s349 : SFA 44034162729 3 := trAF (bL (bLR (bLL mb7))) (srM (bR (bLL (bLL mb7))) s58)
lemma s345 : SFA 44034330624 3 := trAF (bR (bLR (bLL mb7))) (srM (bL (bLR (bLL mb5))) s11)
lemma s350 : SFA 44034330665 4 := pAO2 (bLL (bRR mo8)) (bc s349 (bc s345 bN))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s351 : SFA 50478379055 9 := pAO 7528423425 42949955630 0x7ffffffffffffffffffffffff 0x20820820820820820 0x249238e38e28a2860 Ls351 (by decide +kernel) (bc s344 (bc s166 (bc s12 (bc s346 (bc s348 (bc s8 (bc s9 (bc s14 (bc s15 (bc s129 (bc s350 bN)))))))))))
lemma s352 : SFA 42530404800 7 := trAF (bL (bRL (bLL mb7))) (srM (bR (bRR (bLR mb5))) s210)
lemma s259 : SFA 40802347392 4 := trAF (bR (bRL (bLL mb7))) (srM (bR (bLL (bLR mb1))) s21)
lemma s353 : SFA 51254590400 9 := pAO 8288117248 42966473152 0x7ffffffffffffffffffffffff 0x820820820820820 0x9249248e38a2860 Ls353 (by decide +kernel) (bc s74 (bc s352 (bc s233 (bc s301 (bc s156 (bc s157 (bc s237 (bc s259 (bc s154 (bc s32 bN))))))))))
lemma s354 : SR 11998593728 3967 6 := pAO2 (bLR (bRR mo8)) (bc (srM (bR (bRR (bLL mb3))) s218) (bc (srM (bR (bRR (bLL mb3))) s157) (bc (srM (bR (bRR (bLL mb3))) s224) bN)))
lemma s225 : SFA 187432971 3 := trAF (bL (bRR (bLL mb7))) (srM (bL (bLR (bLL mb5))) s11)
lemma s355 : SR 11998593739 3967 8 := pAO2 (bRL (bRR mo8)) (bc (srM (bR (bRR (bLL mb3))) s220) (bc (srM (bR (bRR (bLL mb3))) s221) (bc (srM (bR (bRR (bLL mb3))) s226) (bc s354 (bc (srM (bR (bRR (bLL mb3))) s150) (bc (srM (bR (bRR (bLL mb3))) s225) bN))))))
lemma s356 : SR 29451093723 3967 9 := pAO2 (bRR (bRR mo8)) (bc s355 bN)
lemma s361 : SFA 59070443520 8 := trAF (bR (bRR (bLL mb7))) (srM (bR (bRR (bLR mb6))) s308)
lemma s362 : SFA 14643255 7 := trAF (bL (bLL (bLR mb7))) (srM (bL (bLR (bRL mb6))) s321)
lemma s357 : SFA 24702185472 6 := trAF (bR (bLL (bLR mb7))) (srM (bR (bLL (bRL mb1))) s64)
lemma s343 : SFA 41886314496 6 := trAF (bL (bLR (bLR mb7))) (srM (bR (bLR (bRL mb4))) s185)
lemma s363 : SR 5857302 4087 5 := trAF (bR (bLR (bLR mb7))) (srM (bL (bLL (bLR mb2))) s26)
lemma s332 : SFA 1863687 5 := trAF (bL (bRL (bLR mb7))) (srM (bL (bLR (bLR mb0))) s15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s364 : SR 59070443575 4087 10 := pAO 7526359041 51544084534 0xfffffffffffffffffffffffff 0x20820820820820 0x249248e38a3860 Ls364 (by decide +kernel) (bc s45 (bc (srM (bL (bRL (bRR mb0))) s361) (bc s23 (bc (srM (bL (bRL (bRR mb0))) s362) (bc (srM (bL (bRL (bRR mb0))) s357) (bc (srM (bL (bRL (bRR mb0))) s343) (bc s363 (bc (srM (bL (bRL (bRR mb0))) s332) (bc (srM (bL (bRL (bRR mb0))) s27) bN)))))))))
lemma s366 : SR 31146233856 4007 8 := trAF (bL (bRR (bLR mb7))) (srM (bR (bRL (bLR mb7))) s80)
lemma s367 : SR 5591061 4007 7 := trAF (bL (bLL (bRL mb7))) (srM (bR (bRR (bLR mb7))) s81)
lemma s368 : SR 13962051597 4007 7 := pAO2 (bLL (bLL mo9)) bN
lemma s365 : SR 26850201600 4031 6 := trAF (bR (bLL (bRL mb7))) (srM (bL (bLL (bLL mb0))) s0)
lemma s369 : SR 31146233885 4007 10 := pAO2 (bLR (bLL mo9)) (bc s366 (bc s367 (bc s368 (bc (srM (bL (bLR (bRL mb7))) s365) bN))))
lemma s373 : SR 486658077 4031 8 := trAF (bL (bRL (bRL mb7))) (srM (bR (bLR (bRL mb7))) s105)
lemma s376 : SFA 31625172800 8 := trAF (bR (bRL (bRL mb7))) (srM (bR (bRR (bLR mb1))) s483)
lemma s377 : SFA 47256357632 6 := trAF (bL (bRR (bRL mb7))) (srM (bR (bLL (bRL mb1))) s64)
lemma s67 : SFA 47983017984 4 := trAF (bR (bRR (bRL mb7))) (srM (bR (bRL (bLL mb3))) s10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s378 : SFA 47994555136 7 := pAO 5044863488 42949691648 0x3ffffffffffff 0x820820 0x8a2820 Ls378 (by decide +kernel) (bc s377 (bc s64 (bc s67 (bc s245 bN))))
lemma s204 : SFA 56707203072 5 := trAF (bL (bLL (bRR mb7))) (srM (bL (bRR (bLL mb0))) s8)
lemma s118 : SFA 30072112896 4 := trAF (bR (bLL (bRR mb7))) (srM (bR (bLL (bLR mb1))) s21)
lemma s379 : SFA 64440241920 5 := pAO2 (bRL (bLL mo9)) (bc s118 bN)
lemma s380 : SFA 65431146240 5 := trAF (bR (bLR (bRR mb7))) (srM (bL (bLR (bRR mb7))) s379)
lemma s381 : SFA 65446874880 6 := pAO2 (bRR (bLL mo9)) (bc s379 (bc s380 (bc s243 (bc s245 bN))))
lemma s382 : SFA 65447120640 8 := pAO2 (bLL (bLR mo9)) (bc s378 (bc s41 (bc s204 (bc s114 (bc s381 (bc s243 (bc s249 bN)))))))
lemma s383 : SFA 62159822400 7 := trAF (bR (bRL (bRR mb7))) (srM (bL (bRL (bRR mb7))) s235)
lemma s384 : SFA 49073359680 6 := trAF (bR (bRR (bRR mb7))) (srM (bL (bRR (bRR mb7))) s325)
lemma s69 : SFA 49073541120 6 := trAF (bL (bLL (bLL mb8))) (srM (bR (bLR (bRL mb1))) s12)
lemma s375 : SFA 31625054016 6 := trAF (bR (bLL (bLL mb8))) (srM (bL (bRR (bRL mb1))) s479)
abbrev Is385 := mI 66537905984 6118670848 Ls385 INP_ALL
abbrev fs385 (k : ℕ) (s : St) := !nopt1F 66537905984 6118670848 60419235136 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 k true s.ls s.pz s.ws
abbrev fps385 (k : ℕ) (p : Bool × St) := !nopt1F 66537905984 6118670848 60419235136 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs385 : List St := gR 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x9238e38a18a2861 10 [] 66537905984 Is385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js385_0 : (rs385.take 3).all (fs385 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js385_1 : ((rs385.drop 3).take 1).all (fs385 10) = true := by decide +kernel
abbrev Ks385 (k : ℕ) := kids1St 66537905984 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820 k
abbrev ESs385 := nopt1F_step_expand 66537905984 6118670848 60419235136 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820
abbrev EPs385 := nopt1F_step_expandP 66537905984 6118670848 60419235136 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820
abbrev Hx18 := ((rs385.drop 4).take 1)
abbrev Cx18 := Hx18.flatMap (fun s => Ks385 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx18 : Cx18.all (fps385 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex18 : Hx18.all (fs385 10) = true := ESs385 7 Hx18 (by decide +kernel) hx18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js385_3 : (rs385.drop 5).all (fs385 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os385 : rs385.all (fs385 10) = true := aF rs385 (fs385 10) 3 js385_0 (aN rs385 (fs385 10) 3 1 js385_1 (aN rs385 (fs385 10) 4 1 ex18 js385_3))
lemma s385 : SFA 66537905984 10 := pA (bLL (bRR mc0)) (bc s376 (bc s74 (bc s99 (bc s43 (bc s382 (bc s383 (bc s384 (bc s69 (bc s375 (bc s65 bN)))))))))) os385
lemma s90 : SFA 22900985856 5 := trAF (bL (bLR (bLL mb8))) (srM (bL (bLR (bLR mb0))) s15)
lemma s388 : SFA 117469632 3 := trAF (bR (bLR (bLL mb8))) (srM (bR (bLR (bLR mb1))) s61)
lemma s389 : SFA 20719862976 3 := trAF (bL (bRL (bLL mb8))) (srM (bR (bLR (bLR mb1))) s61)
lemma s390 : SFA 25082033600 7 := pAO2 (bLR (bLR mo9)) (bc s305 (bc s90 (bc s258 (bc s279 (bc s388 (bc s389 bN))))))
lemma s393 : SFA 55616683200 7 := trAF (bL (bRR (bLL mb8))) (srM (bR (bRL (bLL mb8))) s390)
lemma s257 : SFA 56707206400 6 := trAF (bR (bRR (bLL mb8))) (srM (bL (bRR (bRL mb1))) s479)
lemma s73 : SFA 40349358400 6 := trAF (bL (bLL (bLR mb8))) (srM (bL (bRR (bRL mb1))) s479)
lemma s394 : SFA 23622411648 4 := trAF (bR (bLL (bLR mb8))) (srM (bR (bLL (bLR mb1))) s21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s395 : SFA 59978776000 9 := pAO 8153931776 51824844224 0x7ffffffffffffffffffffffff 0x20820820820820820 0x249249228a1861860 Ls395 (by decide +kernel) (bc s387 (bc s260 (bc s352 (bc s390 (bc s393 (bc s257 (bc s73 (bc s258 (bc s394 (bc s281 (bc s237 bN)))))))))))
lemma s397 : SFA 29444015808 6 := trAF (bL (bLR (bLR mb8))) (srM (bL (bRR (bRL mb1))) s479)
lemma s398 : SFA 20719940800 5 := trAF (bR (bLR (bLR mb8))) (srM (bL (bLR (bRR mb7))) s379)
lemma s396 : SFA 28353496704 4 := trAF (bL (bRL (bLR mb8))) (srM (bR (bLL (bLR mb1))) s21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s399 : SFA 29451204288 8 := pAO 3391726080 26059478208 0xfffffffffffffffffffffffff 0x20820820820 0x238e28a28a1 Ls399 (by decide +kernel) (bc s397 (bc s156 (bc s218 (bc s79 (bc s398 (bc s396 (bc s224 bN)))))))
lemma s400 : SFA 50164067200 7 := pAO2 (bRL (bLR mo9)) (bc s64 (bc s233 bN))
abbrev Is401 := mI 68719476672 8300241408 Ls401 INP_ALL
abbrev fs401 (k : ℕ) (s : St) := !nopt1F 68719476672 8300241408 60419235264 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820 k true s.ls s.pz s.ws
abbrev fps401 (k : ℕ) (p : Bool × St) := !nopt1F 68719476672 8300241408 60419235264 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs401 : List St := gR 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820 0x8e28a2860 11 [] 68719476672 Is401
abbrev Ks401 (k : ℕ) := kids1St 68719476672 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820 k
abbrev ESs401 := nopt1F_step_expand 68719476672 8300241408 60419235264 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820
abbrev EPs401 := nopt1F_step_expandP 68719476672 8300241408 60419235264 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820
abbrev Hx19 := rs401
abbrev Cx19 := Hx19.flatMap (fun s => Ks401 10 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx19c_0 : (Cx19.take 4).all (fps401 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx19c_1 : ((Cx19.drop 4).take 6).all (fps401 10) = true := by decide +kernel
abbrev Hx20 := ((Cx19.drop 10).take 1)
abbrev Cx20 := Hx20.flatMap (Ks401 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx20 : Cx20.all (fps401 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex20 : Hx20.all (fps401 10) = true := EPs401 7 Hx20 (by decide +kernel) hx20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx19c_3 : ((Cx19.drop 11).take 9).all (fps401 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx19c_4 : (Cx19.drop 20).all (fps401 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx19 : Cx19.all (fps401 10) = true := aF Cx19 (fps401 10) 4 jx19c_0 (aN Cx19 (fps401 10) 4 6 jx19c_1 (aN Cx19 (fps401 10) 10 1 ex20 (aN Cx19 (fps401 10) 11 9 jx19c_3 jx19c_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex19 : Hx19.all (fs401 11) = true := ESs401 8 Hx19 (by decide +kernel) hx19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os401 : rs401.all (fs401 11) = true := ex19
lemma s401 : SFA 68719476672 11 := pA (bLR (bRR mc0)) (bc s385 (bc s395 (bc s361 (bc s234 (bc s399 (bc s400 bN)))))) os401
lemma s403 : SFA 937393655 8 := pAO2 (bRR (bLR mo9)) (bc s402 bN)
lemma s404 : SFA 68719218624 8 := pAO2 (bLL (bRL mo9)) (bc s229 (bc s381 bN))
lemma s405 : SFA 57797509173 6 := trAF (bR (bRL (bLR mb8))) (srM (bL (bRR (bRL mb1))) s479)
lemma s406 : SFA 51266715695 7 := pAO2 (bLR (bRL mo9)) (bc s264 bN)
lemma s407 : SFA 68719214655 8 := pAO2 (bRL (bRL mo9)) (bc s405 (bc s406 bN))
lemma s408 : SFA 494143325 6 := trAF (bL (bRR (bLR mb8))) (srM (bL (bLR (bRL mb5))) s267)
lemma s409 : SFA 494262109 8 := pAO2 (bRR (bRL mo9)) (bc s112 (bc s100 (bc s85 (bc s53 (bc s96 (bc s408 (bc s298 (bc s249 bN))))))))
lemma s410 : SFA 503441280 5 := pAO2 (bLL (bRR mo9)) (bc s258 bN)
lemma s411 : SFA 511305600 6 := pAO2 (bLR (bRR mo9)) (bc s410 (bc s253 (bc s249 bN)))
lemma s412 : SFA 528349151 9 := pAO2 (bRL (bRR mo9)) (bc s409 (bc s27 (bc s183 (bc s150 (bc s411 bN)))))
lemma s415 : SFA 1039654781 9 := trAF (bL (bLL (bRL mb8))) (srM (bR (bRR (bLR mb8))) s412)
lemma s420 : SFA 64356093691 9 := pAO2 (bRR (bRR mo9)) (bc s419 (bc s226 (bc s397 (bc s57 bN))))
lemma s424 : SFA 66537656189 9 := trAF (bL (bLR (bRL mb8))) (srM (bR (bLL (bRL mb8))) s420)
lemma s426 : SFA 20401173715 6 := trAF (bR (bLR (bRL mb8))) (srM (bL (bRR (bRL mb1))) s479)
lemma s239 : SFA 38168168675 6 := trAF (bL (bRL (bRL mb8))) (srM (bL (bRR (bRL mb1))) s479)
lemma s427 : SFA 55630052595 9 := pAO2 (bL (bLL mo10)) (bc s419 (bc s426 (bc s239 (bc s187 bN))))
lemma s428 : SFA 10750569 5 := trAF (bR (bRL (bRL mb8))) (srM (bL (bLR (bLR mb0))) s15)
lemma s429 : SFA 51266718703 9 := pAO2 (bRL (bLL mo10)) (bc s232 (bc s264 (bc s428 bN)))
lemma s430 : SFA 65447120700 9 := pAO2 (bRR (bLL mo10)) (bc s382 (bc s287 (bc s208 bN)))
lemma s431 : SFA 33814218719 9 := pAO2 (bL (bLR mo10)) (bc s232 (bc s296 (bc s375 bN)))
lemma s436 : SFA 63265312384 6 := trAF (bR (bRR (bRL mb8))) (srM (bL (bRR (bRL mb8))) s381)
lemma s437 : SFA 64356335296 9 := pAO2 (bRL (bLR mo10)) (bc s399 (bc s57 (bc s18 (bc s436 bN))))
lemma s438 : SFA 31632775005 10 := pAO2 (bRR (bLR mo10)) (bc s299 (bc s376 bN))
lemma s446 : SFA 51254587439 9 := trAF (bR (bLL (bRR mb8))) (srM (bL (bLL (bRR mb8))) s351)
lemma s450 : SFA 48330365760 8 := trAF (bL (bLR (bRR mb8))) (srM (bR (bRL (bRR mb1))) s197)
lemma s451 : SFA 50478382063 10 := pAO2 (bL (bRL mo10)) (bc s450 (bc s216 (bc s220 (bc s241 bN))))
lemma s453 : SFA 28991141595 8 := trAF (bR (bLR (bRR mb8))) (srM (bR (bRR (bLR mb1))) s483)
lemma s457 : SFA 46182173419 8 := trAF (bL (bRL (bRR mb8))) (srM (bR (bRR (bLR mb1))) s483)
lemma s458 : SFA 63366479611 10 := pAO2 (bRL (bRL mo10)) (bc s453 (bc s457 (bc s443 bN)))
lemma s459 : SFA 64340868859 10 := trAF (bL (bRR (bRR mb8))) (srM (bR (bRL (bRR mb8))) s458)
lemma s461 : SFA 56922427445 8 := trAF (bL (bLL (bLL mb9))) (srM (bR (bRR (bRR mb8))) s290)
lemma s462 : SFA 65514495869 10 := pAO2 (bRR (bRL mo10)) (bc s461 (bc s121 (bc s450 (bc s166 bN))))
lemma s463 : SFA 66521915261 10 := trAF (bL (bLR (bLL mb9))) (srM (bR (bLL (bLL mb9))) s462)
lemma s476 : SFA 59070447040 9 := trAF (bL (bRL (bLL mb9))) (srM (bR (bLR (bLL mb9))) s395)
lemma s477 : SFA 59070447095 10 := pAO2 (bL (bRR mo10)) (bc s476 (bc s443 (bc s241 bN)))
lemma s360 : SFA 57996435456 6 := trAF (bR (bRL (bLL mb9))) (srM (bR (bLR (bRL mb4))) s185)
lemma s460 : SFA 55848419380 6 := trAF (bL (bRR (bLL mb9))) (srM (bL (bRR (bRL mb1))) s479)
lemma s480 : SFA 66588503998 9 := pAO2 (bRL (bRR mo10)) (bc s360 (bc s479 (bc s460 (bc s78 (bc s114 (bc s49 bN))))))
lemma s481 : SFA 67612438462 9 := trAF (bL (bLL (bLR mb9))) (srM (bR (bRR (bLL mb9))) s480)
lemma s484 : SFA 33286125535 9 := pAO2 (bRR (bRR mo10)) (bc s483 (bc s453 bN))
lemma tM2015 : RF 2015 := pSK (bL (bLR (bLR mb9))) (srM (bR (bLL (bLR mb9))) s5)
lemma tM2023 : RF 2023 := pSK (bR (bLR (bLR mb9))) s29
lemma tM2031 : RF 2031 := pSK (bR (bRL (bLR mb9))) (srM (bL (bRL (bLR mb9))) s38)
lemma tM2039 : RF 2039 := pSK (bR (bRR (bLR mb9))) (srM (bL (bRR (bLR mb9))) s45)
lemma tM2043 : RF 2043 := pSK (bR (bLL (bRL mb9))) (srM (bL (bLL (bRL mb9))) s38)
lemma tM2045 : RF 2045 := pSK (bR (bLR (bRL mb9))) (srM (bL (bLR (bRL mb9))) s76)
lemma tM2046 : RF 2046 := pSK (bR (bRL (bRL mb9))) (srM (bL (bRL (bRL mb9))) s38)
lemma tM2047 : RF 2047 := pSK (bL (bRR (bRL mb9))) s38
lemma tM3039 : RF 3039 := pSK (bL (bLL (bRR mb9))) (srM (bR (bRR (bRL mb9))) s5)
lemma tM3047 : RF 3047 := pSK (bR (bLL (bRR mb9))) s86
lemma tM3055 : RF 3055 := pSK (bR (bLR (bRR mb9))) (srM (bL (bLR (bRR mb9))) s97)
lemma tM3063 : RF 3063 := pSK (bR (bRL (bRR mb9))) (srM (bL (bRL (bRR mb9))) s101)
lemma tM3067 : RF 3067 := pSK (bR (bRR (bRR mb9))) (srM (bL (bRR (bRR mb9))) s108)
lemma tM3069 : RF 3069 := pSK (bR (bLL (bLL mb10))) (srM (bL (bLL (bLL mb10))) s123)
lemma tM3070 : RF 3070 := pSK (bR (bLR (bLL mb10))) (srM (bL (bLR (bLL mb10))) s127)
lemma tM3071 : RF 3071 := pSK (bL (bRL (bLL mb10))) s111
lemma tM3551 : RF 3551 := pSK (bL (bRR (bLL mb10))) (srM (bR (bRL (bLL mb10))) s5)
lemma tM3559 : RF 3559 := pSK (bR (bRR (bLL mb10))) s145
lemma tM3567 : RF 3567 := pSK (bR (bLL (bLR mb10))) (srM (bL (bLL (bLR mb10))) s151)
lemma tM3575 : RF 3575 := pSK (bR (bLR (bLR mb10))) (srM (bL (bLR (bLR mb10))) s101)
lemma tM3579 : RF 3579 := pSK (bR (bRL (bLR mb10))) (srM (bL (bRL (bLR mb10))) s108)
lemma tM3581 : RF 3581 := pSK (bR (bRR (bLR mb10))) (srM (bL (bRR (bLR mb10))) s161)
lemma tM3582 : RF 3582 := pSK (bR (bLL (bRL mb10))) (srM (bL (bLL (bRL mb10))) s127)
lemma tM3583 : RF 3583 := pSK (bL (bLR (bRL mb10))) s151
lemma tM3807 : RF 3807 := pSK (bL (bRL (bRL mb10))) (srM (bR (bLR (bRL mb10))) s170)
lemma tM3815 : RF 3815 := pSK (bR (bRL (bRL mb10))) s180
lemma tM3823 : RF 3823 := pSK (bR (bRR (bRL mb10))) (srM (bL (bRR (bRL mb10))) s97)
lemma tM3831 : RF 3831 := pSK (bR (bLL (bRR mb10))) (srM (bL (bLL (bRR mb10))) s101)
lemma tM3835 : RF 3835 := pSK (bR (bLR (bRR mb10))) (srM (bL (bLR (bRR mb10))) s105)
lemma tM3837 : RF 3837 := pSK (bR (bRL (bRR mb10))) (srM (bL (bRL (bRR mb10))) s161)
lemma tM3838 : RF 3838 := pSK (bR (bRR (bRR mb10))) (srM (bL (bRR (bRR mb10))) s127)
lemma tM3839 : RF 3839 := pSK (bL (bLL (bLL mb11))) s170
lemma tM3935 : RF 3935 := pSK (bL (bLR (bLL mb11))) (srM (bR (bLL (bLL mb11))) s213)
abbrev IM3943 := mI 68719476735 8300241409 LM3943 (inpA 3943)
abbrev fM3943 (k : ℕ) (s : St) := !nopt1F 68719476735 8300241409 60419235326 M0 0x20820820820820820820 k true s.ls s.pz s.ws
abbrev fpM3943 (k : ℕ) (p : Bool × St) := !nopt1F 68719476735 8300241409 60419235326 M0 0x20820820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rM3943 : List St := gR M0 0x20820820820820820820 0x238e38a28a4924924961 13 (inpA 3943) 68719476735 IM3943
abbrev KM3943 (k : ℕ) := kids1St 68719476735 M0 0x20820820820820820820 k
abbrev ESM3943 := nopt1F_step_expand 68719476735 8300241409 60419235326 M0 0x20820820820820820820
abbrev EPM3943 := nopt1F_step_expandP 68719476735 8300241409 60419235326 M0 0x20820820820820820820
abbrev Hx21 := rM3943
abbrev Cx21 := Hx21.flatMap (fun s => KM3943 12 (true, s))
abbrev Hx22 := ((Cx21.drop 0).take 1)
abbrev Cx22 := Hx22.flatMap (KM3943 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx22c_0 : (Cx22.take 4).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx22c_1 : (Cx22.drop 4).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx22 : Cx22.all (fpM3943 11) = true := aF Cx22 (fpM3943 11) 4 jx22c_0 jx22c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex22 : Hx22.all (fpM3943 12) = true := EPM3943 9 Hx22 (by decide +kernel) hx22
lemma jx21c_1 : ((Cx21.drop 1).take 1).all (fpM3943 12) = true := by decide +kernel
abbrev Hx23 := ((Cx21.drop 2).take 1)
abbrev Cx23 := Hx23.flatMap (KM3943 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx23c_0 : (Cx23.take 6).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx23c_1 : ((Cx23.drop 6).take 5).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx23c_2 : ((Cx23.drop 11).take 4).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx23c_3 : (Cx23.drop 15).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx23 : Cx23.all (fpM3943 11) = true := aF Cx23 (fpM3943 11) 6 jx23c_0 (aN Cx23 (fpM3943 11) 6 5 jx23c_1 (aN Cx23 (fpM3943 11) 11 4 jx23c_2 jx23c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex23 : Hx23.all (fpM3943 12) = true := EPM3943 9 Hx23 (by decide +kernel) hx23
abbrev Hx24 := ((Cx21.drop 3).take 1)
abbrev Cx24 := Hx24.flatMap (KM3943 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx24c_0 : (Cx24.take 5).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx24c_1 : (Cx24.drop 5).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx24 : Cx24.all (fpM3943 11) = true := aF Cx24 (fpM3943 11) 5 jx24c_0 jx24c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex24 : Hx24.all (fpM3943 12) = true := EPM3943 9 Hx24 (by decide +kernel) hx24
abbrev Hx25 := ((Cx21.drop 4).take 1)
abbrev Cx25 := Hx25.flatMap (KM3943 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx25c_0 : (Cx25.take 6).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx25c_1 : ((Cx25.drop 6).take 4).all (fpM3943 11) = true := by decide +kernel
lemma jx25c_2 : ((Cx25.drop 10).take 1).all (fpM3943 11) = true := by decide +kernel
abbrev Hx26 := ((Cx25.drop 11).take 1)
abbrev Cx26 := Hx26.flatMap (KM3943 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx26 : Cx26.all (fpM3943 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex26 : Hx26.all (fpM3943 11) = true := EPM3943 8 Hx26 (by decide +kernel) hx26
lemma jx25c_4 : (Cx25.drop 12).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx25 : Cx25.all (fpM3943 11) = true := aF Cx25 (fpM3943 11) 6 jx25c_0 (aN Cx25 (fpM3943 11) 6 4 jx25c_1 (aN Cx25 (fpM3943 11) 10 1 jx25c_2 (aN Cx25 (fpM3943 11) 11 1 ex26 jx25c_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex25 : Hx25.all (fpM3943 12) = true := EPM3943 9 Hx25 (by decide +kernel) hx25
abbrev Hx27 := ((Cx21.drop 5).take 1)
abbrev Cx27 := Hx27.flatMap (KM3943 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx27c_0 : (Cx27.take 3).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx27c_1 : ((Cx27.drop 3).take 3).all (fpM3943 11) = true := by decide +kernel
abbrev Hx28 := ((Cx27.drop 6).take 1)
abbrev Cx28 := Hx28.flatMap (KM3943 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx28c_0 : (Cx28.take 4).all (fpM3943 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx28c_1 : ((Cx28.drop 4).take 4).all (fpM3943 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx28c_2 : (Cx28.drop 8).all (fpM3943 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx28 : Cx28.all (fpM3943 10) = true := aF Cx28 (fpM3943 10) 4 jx28c_0 (aN Cx28 (fpM3943 10) 4 4 jx28c_1 jx28c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex28 : Hx28.all (fpM3943 11) = true := EPM3943 8 Hx28 (by decide +kernel) hx28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx27c_3 : (Cx27.drop 7).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx27 : Cx27.all (fpM3943 11) = true := aF Cx27 (fpM3943 11) 3 jx27c_0 (aN Cx27 (fpM3943 11) 3 3 jx27c_1 (aN Cx27 (fpM3943 11) 6 1 ex28 jx27c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex27 : Hx27.all (fpM3943 12) = true := EPM3943 9 Hx27 (by decide +kernel) hx27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx21c_6 : ((Cx21.drop 6).take 2).all (fpM3943 12) = true := by decide +kernel
abbrev Hx29 := ((Cx21.drop 8).take 1)
abbrev Cx29 := Hx29.flatMap (KM3943 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx29c_0 : (Cx29.take 10).all (fpM3943 11) = true := by decide +kernel
lemma jx29c_1 : ((Cx29.drop 10).take 1).all (fpM3943 11) = true := by decide +kernel
abbrev Hx30 := ((Cx29.drop 11).take 1)
abbrev Cx30 := Hx30.flatMap (KM3943 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx30c_0 : (Cx30.take 16).all (fpM3943 10) = true := by decide +kernel
lemma jx30c_1 : (Cx30.drop 16).all (fpM3943 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx30 : Cx30.all (fpM3943 10) = true := aF Cx30 (fpM3943 10) 16 jx30c_0 jx30c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex30 : Hx30.all (fpM3943 11) = true := EPM3943 8 Hx30 (by decide +kernel) hx30
lemma jx29c_3 : (Cx29.drop 12).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx29 : Cx29.all (fpM3943 11) = true := aF Cx29 (fpM3943 11) 10 jx29c_0 (aN Cx29 (fpM3943 11) 10 1 jx29c_1 (aN Cx29 (fpM3943 11) 11 1 ex30 jx29c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex29 : Hx29.all (fpM3943 12) = true := EPM3943 9 Hx29 (by decide +kernel) hx29
abbrev Hx31 := ((Cx21.drop 9).take 1)
abbrev Cx31 := Hx31.flatMap (KM3943 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx31c_0 : (Cx31.take 8).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx31c_1 : (Cx31.drop 8).all (fpM3943 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx31 : Cx31.all (fpM3943 11) = true := aF Cx31 (fpM3943 11) 8 jx31c_0 jx31c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex31 : Hx31.all (fpM3943 12) = true := EPM3943 9 Hx31 (by decide +kernel) hx31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx21c_9 : (Cx21.drop 10).all (fpM3943 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx21 : Cx21.all (fpM3943 12) = true := aF Cx21 (fpM3943 12) 1 ex22 (aN Cx21 (fpM3943 12) 1 1 jx21c_1 (aN Cx21 (fpM3943 12) 2 1 ex23 (aN Cx21 (fpM3943 12) 3 1 ex24 (aN Cx21 (fpM3943 12) 4 1 ex25 (aN Cx21 (fpM3943 12) 5 1 ex27 (aN Cx21 (fpM3943 12) 6 2 jx21c_6 (aN Cx21 (fpM3943 12) 8 1 ex29 (aN Cx21 (fpM3943 12) 9 1 ex31 jx21c_9))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex21 : Hx21.all (fM3943 13) = true := ESM3943 10 Hx21 (by decide +kernel) hx21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3943 : rM3943.all (fM3943 13) = true := ex21
lemma tM3943 : RF 3943 := pG (bRL (bRR mc0)) (bc (srM (bL (bRL (bLL mb11))) s242) (bc (srM (bL (bRL (bLL mb11))) s247) (bc (srM (bL (bRL (bLL mb11))) s248) (bc (srM (bL (bRL (bLL mb11))) s254) (bc (srM (bL (bRL (bLL mb11))) s261) (bc (srM (bL (bRL (bLL mb11))) s266) (bc (srM (bL (bRL (bLL mb11))) s274) (bc (srM (bR (bLR (bLL mb11))) s283) (bc (srM (bL (bRL (bLL mb11))) s327) (bc (srM (bR (bLR (bLL mb11))) s341) (bc (srM (bL (bRL (bLL mb11))) s351) (bc (srM (bL (bRL (bLL mb11))) s353) (bc (srM (bR (bLR (bLL mb11))) s356) bN))))))))))))) oM3943
lemma tM3951 : RF 3951 := pSK (bL (bRR (bLL mb11))) (srM (bR (bRL (bLL mb11))) s213)
lemma tM3959 : RF 3959 := pSK (bL (bLL (bLR mb11))) (srM (bR (bRR (bLL mb11))) s364)
lemma tM3963 : RF 3963 := pSK (bL (bLR (bLR mb11))) (srM (bR (bLL (bLR mb11))) s213)
lemma tM3965 : RF 3965 := pSK (bL (bRL (bLR mb11))) (srM (bR (bLR (bLR mb11))) s161)
lemma tM3966 : RF 3966 := pSK (bL (bRR (bLR mb11))) (srM (bR (bRL (bLR mb11))) s213)
lemma tM3967 : RF 3967 := pSK (bR (bRR (bLR mb11))) s213
lemma tM3999 : RF 3999 := pSK (bR (bLL (bRL mb11))) (srM (bL (bLL (bRL mb11))) s5)
lemma tM4007 : RF 4007 := pSK (bL (bLR (bRL mb11))) s369
lemma tM4015 : RF 4015 := pSK (bL (bRL (bRL mb11))) (srM (bR (bLR (bRL mb11))) s373)
lemma tM4023 : RF 4023 := pSK (bL (bRR (bRL mb11))) (srM (bR (bRL (bRL mb11))) s101)
lemma tM4027 : RF 4027 := pSK (bL (bLL (bRR mb11))) (srM (bR (bRR (bRL mb11))) s373)
lemma tM4029 : RF 4029 := pSK (bL (bLR (bRR mb11))) (srM (bR (bLL (bRR mb11))) s161)
lemma tM4030 : RF 4030 := pSK (bL (bRL (bRR mb11))) (srM (bR (bLR (bRR mb11))) s373)
lemma tM4031 : RF 4031 := pSK (bR (bRL (bRR mb11))) s373
lemma tM4063 : RF 4063 := pSK (bL (bRR (bRR mb11))) s5
abbrev IM4071 := mI 68719476735 8300241409 LM4071 (inpA 4071)
abbrev fM4071 (k : ℕ) (s : St) := !nopt1F 68719476735 8300241409 60419235326 M0 0x20820820820820820820820820820820820 k true s.ls s.pz s.ws
abbrev fpM4071 (k : ℕ) (p : Bool × St) := !nopt1F 68719476735 8300241409 60419235326 M0 0x20820820820820820820820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rM4071 : List St := gR M0 0x20820820820820820820820820820820820 0x238e28a38e38e38e38e3924924924924861 13 (inpA 4071) 68719476735 IM4071
abbrev KM4071 (k : ℕ) := kids1St 68719476735 M0 0x20820820820820820820820820820820820 k
abbrev ESM4071 := nopt1F_step_expand 68719476735 8300241409 60419235326 M0 0x20820820820820820820820820820820820
abbrev EPM4071 := nopt1F_step_expandP 68719476735 8300241409 60419235326 M0 0x20820820820820820820820820820820820
abbrev Hx32 := rM4071
abbrev Cx32 := Hx32.flatMap (fun s => KM4071 12 (true, s))
abbrev Hx33 := ((Cx32.drop 0).take 1)
abbrev Cx33 := Hx33.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx33c_0 : (Cx33.take 25).all (fpM4071 11) = true := by decide +kernel
lemma jx33c_1 : (Cx33.drop 25).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx33 : Cx33.all (fpM4071 11) = true := aF Cx33 (fpM4071 11) 25 jx33c_0 jx33c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex33 : Hx33.all (fpM4071 12) = true := EPM4071 9 Hx33 (by decide +kernel) hx33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_1 : ((Cx32.drop 1).take 1).all (fpM4071 12) = true := by decide +kernel
abbrev Hx34 := ((Cx32.drop 2).take 1)
abbrev Cx34 := Hx34.flatMap (KM4071 11)
abbrev Hx35 := ((Cx34.drop 0).take 1)
abbrev Cx35 := Hx35.flatMap (KM4071 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx35 : Cx35.all (fpM4071 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex35 : Hx35.all (fpM4071 11) = true := EPM4071 8 Hx35 (by decide +kernel) hx35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx34c_1 : ((Cx34.drop 1).take 7).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx34c_2 : ((Cx34.drop 8).take 3).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx34c_3 : (Cx34.drop 11).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx34 : Cx34.all (fpM4071 11) = true := aF Cx34 (fpM4071 11) 1 ex35 (aN Cx34 (fpM4071 11) 1 7 jx34c_1 (aN Cx34 (fpM4071 11) 8 3 jx34c_2 jx34c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex34 : Hx34.all (fpM4071 12) = true := EPM4071 9 Hx34 (by decide +kernel) hx34
abbrev Hx36 := ((Cx32.drop 3).take 1)
abbrev Cx36 := Hx36.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx36c_0 : (Cx36.take 20).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx36c_1 : (Cx36.drop 20).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx36 : Cx36.all (fpM4071 11) = true := aF Cx36 (fpM4071 11) 20 jx36c_0 jx36c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex36 : Hx36.all (fpM4071 12) = true := EPM4071 9 Hx36 (by decide +kernel) hx36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_4 : ((Cx32.drop 4).take 1).all (fpM4071 12) = true := by decide +kernel
abbrev Hx37 := ((Cx32.drop 5).take 1)
abbrev Cx37 := Hx37.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx37c_0 : (Cx37.take 11).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx37c_1 : ((Cx37.drop 11).take 9).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx37c_2 : (Cx37.drop 20).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx37 : Cx37.all (fpM4071 11) = true := aF Cx37 (fpM4071 11) 11 jx37c_0 (aN Cx37 (fpM4071 11) 11 9 jx37c_1 jx37c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex37 : Hx37.all (fpM4071 12) = true := EPM4071 9 Hx37 (by decide +kernel) hx37
abbrev Hx38 := ((Cx32.drop 6).take 1)
abbrev Cx38 := Hx38.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx38c_0 : (Cx38.take 12).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx38c_1 : ((Cx38.drop 12).take 6).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx38c_2 : ((Cx38.drop 18).take 21).all (fpM4071 11) = true := by decide +kernel
lemma jx38c_3 : (Cx38.drop 39).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx38 : Cx38.all (fpM4071 11) = true := aF Cx38 (fpM4071 11) 12 jx38c_0 (aN Cx38 (fpM4071 11) 12 6 jx38c_1 (aN Cx38 (fpM4071 11) 18 21 jx38c_2 jx38c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex38 : Hx38.all (fpM4071 12) = true := EPM4071 9 Hx38 (by decide +kernel) hx38
abbrev Hx39 := ((Cx32.drop 7).take 1)
abbrev Cx39 := Hx39.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx39c_0 : (Cx39.take 4).all (fpM4071 11) = true := by decide +kernel
abbrev Hx40 := ((Cx39.drop 4).take 1)
abbrev Cx40 := Hx40.flatMap (KM4071 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx40 : Cx40.all (fpM4071 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex40 : Hx40.all (fpM4071 11) = true := EPM4071 8 Hx40 (by decide +kernel) hx40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx39c_2 : (Cx39.drop 5).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx39 : Cx39.all (fpM4071 11) = true := aF Cx39 (fpM4071 11) 4 jx39c_0 (aN Cx39 (fpM4071 11) 4 1 ex40 jx39c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex39 : Hx39.all (fpM4071 12) = true := EPM4071 9 Hx39 (by decide +kernel) hx39
abbrev Hx41 := ((Cx32.drop 8).take 1)
abbrev Cx41 := Hx41.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx41c_0 : (Cx41.take 7).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx41c_1 : ((Cx41.drop 7).take 6).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx41c_2 : (Cx41.drop 13).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx41 : Cx41.all (fpM4071 11) = true := aF Cx41 (fpM4071 11) 7 jx41c_0 (aN Cx41 (fpM4071 11) 7 6 jx41c_1 jx41c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex41 : Hx41.all (fpM4071 12) = true := EPM4071 9 Hx41 (by decide +kernel) hx41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_9 : ((Cx32.drop 9).take 3).all (fpM4071 12) = true := by decide +kernel
abbrev Hx42 := ((Cx32.drop 12).take 1)
abbrev Cx42 := Hx42.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx42c_0 : (Cx42.take 7).all (fpM4071 11) = true := by decide +kernel
abbrev Hx43 := ((Cx42.drop 7).take 1)
abbrev Cx43 := Hx43.flatMap (KM4071 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx43 : Cx43.all (fpM4071 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex43 : Hx43.all (fpM4071 11) = true := EPM4071 8 Hx43 (by decide +kernel) hx43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx42c_2 : (Cx42.drop 8).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx42 : Cx42.all (fpM4071 11) = true := aF Cx42 (fpM4071 11) 7 jx42c_0 (aN Cx42 (fpM4071 11) 7 1 ex43 jx42c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex42 : Hx42.all (fpM4071 12) = true := EPM4071 9 Hx42 (by decide +kernel) hx42
abbrev Hx44 := ((Cx32.drop 13).take 1)
abbrev Cx44 := Hx44.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx44 : Cx44.all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex44 : Hx44.all (fpM4071 12) = true := EPM4071 9 Hx44 (by decide +kernel) hx44
abbrev Hx45 := ((Cx32.drop 14).take 1)
abbrev Cx45 := Hx45.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx45c_0 : (Cx45.take 17).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx45c_1 : (Cx45.drop 17).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx45 : Cx45.all (fpM4071 11) = true := aF Cx45 (fpM4071 11) 17 jx45c_0 jx45c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex45 : Hx45.all (fpM4071 12) = true := EPM4071 9 Hx45 (by decide +kernel) hx45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_13 : ((Cx32.drop 15).take 1).all (fpM4071 12) = true := by decide +kernel
abbrev Hx46 := ((Cx32.drop 16).take 1)
abbrev Cx46 := Hx46.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx46c_0 : (Cx46.take 21).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx46c_1 : (Cx46.drop 21).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx46 : Cx46.all (fpM4071 11) = true := aF Cx46 (fpM4071 11) 21 jx46c_0 jx46c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex46 : Hx46.all (fpM4071 12) = true := EPM4071 9 Hx46 (by decide +kernel) hx46
abbrev Hx47 := ((Cx32.drop 17).take 1)
abbrev Cx47 := Hx47.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx47c_0 : (Cx47.take 20).all (fpM4071 11) = true := by decide +kernel
lemma jx47c_1 : (Cx47.drop 20).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx47 : Cx47.all (fpM4071 11) = true := aF Cx47 (fpM4071 11) 20 jx47c_0 jx47c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex47 : Hx47.all (fpM4071 12) = true := EPM4071 9 Hx47 (by decide +kernel) hx47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_16 : ((Cx32.drop 18).take 1).all (fpM4071 12) = true := by decide +kernel
abbrev Hx48 := ((Cx32.drop 19).take 1)
abbrev Cx48 := Hx48.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx48c_0 : (Cx48.take 7).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx48c_1 : ((Cx48.drop 7).take 6).all (fpM4071 11) = true := by decide +kernel
abbrev Hx49 := ((Cx48.drop 13).take 1)
abbrev Cx49 := Hx49.flatMap (KM4071 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx49c_0 : (Cx49.take 26).all (fpM4071 10) = true := by decide +kernel
lemma jx49c_1 : (Cx49.drop 26).all (fpM4071 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx49 : Cx49.all (fpM4071 10) = true := aF Cx49 (fpM4071 10) 26 jx49c_0 jx49c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex49 : Hx49.all (fpM4071 11) = true := EPM4071 8 Hx49 (by decide +kernel) hx49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx48c_3 : (Cx48.drop 14).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx48 : Cx48.all (fpM4071 11) = true := aF Cx48 (fpM4071 11) 7 jx48c_0 (aN Cx48 (fpM4071 11) 7 6 jx48c_1 (aN Cx48 (fpM4071 11) 13 1 ex49 jx48c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex48 : Hx48.all (fpM4071 12) = true := EPM4071 9 Hx48 (by decide +kernel) hx48
abbrev Hx50 := ((Cx32.drop 20).take 1)
abbrev Cx50 := Hx50.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx50 : Cx50.all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex50 : Hx50.all (fpM4071 12) = true := EPM4071 9 Hx50 (by decide +kernel) hx50
lemma jx32c_19 : ((Cx32.drop 21).take 1).all (fpM4071 12) = true := by decide +kernel
abbrev Hx51 := ((Cx32.drop 22).take 1)
abbrev Cx51 := Hx51.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx51 : Cx51.all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex51 : Hx51.all (fpM4071 12) = true := EPM4071 9 Hx51 (by decide +kernel) hx51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_21 : ((Cx32.drop 23).take 10).all (fpM4071 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_22 : ((Cx32.drop 33).take 3).all (fpM4071 12) = true := by decide +kernel
abbrev Hx52 := ((Cx32.drop 36).take 1)
abbrev Cx52 := Hx52.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx52c_0 : (Cx52.take 11).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx52c_1 : (Cx52.drop 11).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx52 : Cx52.all (fpM4071 11) = true := aF Cx52 (fpM4071 11) 11 jx52c_0 jx52c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex52 : Hx52.all (fpM4071 12) = true := EPM4071 9 Hx52 (by decide +kernel) hx52
abbrev Hx53 := ((Cx32.drop 37).take 1)
abbrev Cx53 := Hx53.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx53c_0 : (Cx53.take 12).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx53c_1 : (Cx53.drop 12).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx53 : Cx53.all (fpM4071 11) = true := aF Cx53 (fpM4071 11) 12 jx53c_0 jx53c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex53 : Hx53.all (fpM4071 12) = true := EPM4071 9 Hx53 (by decide +kernel) hx53
abbrev Hx54 := ((Cx32.drop 38).take 1)
abbrev Cx54 := Hx54.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx54c_0 : (Cx54.take 15).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx54c_1 : (Cx54.drop 15).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx54 : Cx54.all (fpM4071 11) = true := aF Cx54 (fpM4071 11) 15 jx54c_0 jx54c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex54 : Hx54.all (fpM4071 12) = true := EPM4071 9 Hx54 (by decide +kernel) hx54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_26 : ((Cx32.drop 39).take 1).all (fpM4071 12) = true := by decide +kernel
abbrev Hx55 := ((Cx32.drop 40).take 1)
abbrev Cx55 := Hx55.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx55c_0 : (Cx55.take 19).all (fpM4071 11) = true := by decide +kernel
lemma jx55c_1 : (Cx55.drop 19).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx55 : Cx55.all (fpM4071 11) = true := aF Cx55 (fpM4071 11) 19 jx55c_0 jx55c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex55 : Hx55.all (fpM4071 12) = true := EPM4071 9 Hx55 (by decide +kernel) hx55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_28 : ((Cx32.drop 41).take 2).all (fpM4071 12) = true := by decide +kernel
abbrev Hx56 := ((Cx32.drop 43).take 1)
abbrev Cx56 := Hx56.flatMap (KM4071 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx56c_0 : (Cx56.take 19).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx56c_1 : (Cx56.drop 19).all (fpM4071 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx56 : Cx56.all (fpM4071 11) = true := aF Cx56 (fpM4071 11) 19 jx56c_0 jx56c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex56 : Hx56.all (fpM4071 12) = true := EPM4071 9 Hx56 (by decide +kernel) hx56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_30 : (Cx32.drop 44).all (fpM4071 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx32 : Cx32.all (fpM4071 12) = true := aF Cx32 (fpM4071 12) 1 ex33 (aN Cx32 (fpM4071 12) 1 1 jx32c_1 (aN Cx32 (fpM4071 12) 2 1 ex34 (aN Cx32 (fpM4071 12) 3 1 ex36 (aN Cx32 (fpM4071 12) 4 1 jx32c_4 (aN Cx32 (fpM4071 12) 5 1 ex37 (aN Cx32 (fpM4071 12) 6 1 ex38 (aN Cx32 (fpM4071 12) 7 1 ex39 (aN Cx32 (fpM4071 12) 8 1 ex41 (aN Cx32 (fpM4071 12) 9 3 jx32c_9 (aN Cx32 (fpM4071 12) 12 1 ex42 (aN Cx32 (fpM4071 12) 13 1 ex44 (aN Cx32 (fpM4071 12) 14 1 ex45 (aN Cx32 (fpM4071 12) 15 1 jx32c_13 (aN Cx32 (fpM4071 12) 16 1 ex46 (aN Cx32 (fpM4071 12) 17 1 ex47 (aN Cx32 (fpM4071 12) 18 1 jx32c_16 (aN Cx32 (fpM4071 12) 19 1 ex48 (aN Cx32 (fpM4071 12) 20 1 ex50 (aN Cx32 (fpM4071 12) 21 1 jx32c_19 (aN Cx32 (fpM4071 12) 22 1 ex51 (aN Cx32 (fpM4071 12) 23 10 jx32c_21 (aN Cx32 (fpM4071 12) 33 3 jx32c_22 (aN Cx32 (fpM4071 12) 36 1 ex52 (aN Cx32 (fpM4071 12) 37 1 ex53 (aN Cx32 (fpM4071 12) 38 1 ex54 (aN Cx32 (fpM4071 12) 39 1 jx32c_26 (aN Cx32 (fpM4071 12) 40 1 ex55 (aN Cx32 (fpM4071 12) 41 2 jx32c_28 (aN Cx32 (fpM4071 12) 43 1 ex56 jx32c_30)))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex32 : Hx32.all (fM4071 13) = true := ESM4071 10 Hx32 (by decide +kernel) hx32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4071 : rM4071.all (fM4071 13) = true := ex32
lemma tM4071 : RF 4071 := pG (bRR (bRR mc0)) (bc (srM (bR (bRR (bRR mb11))) s242) (bc (srM (bR (bRR (bRR mb11))) s401) (bc (srM (bR (bRR (bRR mb11))) s248) (bc (srM (bR (bRR (bRR mb11))) s254) (bc (srM (bR (bRR (bRR mb11))) s261) (bc (srM (bR (bRR (bRR mb11))) s403) (bc (srM (bR (bRR (bRR mb11))) s266) (bc (srM (bR (bRR (bRR mb11))) s404) (bc (srM (bR (bRR (bRR mb11))) s407) (bc (srM (bR (bRR (bRR mb11))) s274) (bc (srM (bR (bRR (bRR mb11))) s412) (bc (srM (bR (bRR (bRR mb11))) s415) (bc (srM (bR (bRR (bRR mb11))) s420) (bc (srM (bR (bRR (bRR mb11))) s424) (bc (srM (bR (bRR (bRR mb11))) s427) (bc (srM (bR (bRR (bRR mb11))) s429) (bc (srM (bR (bRR (bRR mb11))) s430) (bc (srM (bR (bRR (bRR mb11))) s431) (bc (srM (bR (bRR (bRR mb11))) s437) (bc (srM (bR (bRR (bRR mb11))) s438) (bc (srM (bR (bRR (bRR mb11))) s444) (bc (srM (bR (bRR (bRR mb11))) s353) (bc (srM (bR (bRR (bRR mb11))) s446) bN))))))))))))))))))))))) oM4071
lemma tM4079 : RF 4079 := pSK (bLL mb12) s97
lemma tM4087 : RF 4087 := pSK (bLR mb12) s101
lemma tM4091 : RF 4091 := pSK (bRL mb12) s105
lemma tM4093 : RF 4093 := pSK (bL (bRR mb12)) s161
lemma tM4094 : RF 4094 := pSK (bR (bRR mb12)) s127
abbrev IM4095 := mI 68719476735 8300241409 LM4095 (inpA 4095)
abbrev fM4095 (k : ℕ) (s : St) := !nopt1F 68719476735 8300241409 60419235326 M0 0x820820820820820820820820 k true s.ls s.pz s.ws
abbrev fpM4095 (k : ℕ) (p : Bool × St) := !nopt1F 68719476735 8300241409 60419235326 M0 0x820820820820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rM4095 : List St := gR M0 0x820820820820820820820820 0x8e38e38e38e28a28a28a28a2 13 (inpA 4095) 68719476735 IM4095
abbrev KM4095 (k : ℕ) := kids1St 68719476735 M0 0x820820820820820820820820 k
abbrev ESM4095 := nopt1F_step_expand 68719476735 8300241409 60419235326 M0 0x820820820820820820820820
abbrev EPM4095 := nopt1F_step_expandP 68719476735 8300241409 60419235326 M0 0x820820820820820820820820
abbrev Hx57 := rM4095
abbrev Cx57 := Hx57.flatMap (fun s => KM4095 12 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_0 : (Cx57.take 4).all (fpM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_1 : ((Cx57.drop 4).take 4).all (fpM4095 12) = true := by decide +kernel
abbrev Hx58 := ((Cx57.drop 8).take 1)
abbrev Cx58 := Hx58.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx58c_0 : (Cx58.take 17).all (fpM4095 11) = true := by decide +kernel
abbrev Hx59 := ((Cx58.drop 17).take 1)
abbrev Cx59 := Hx59.flatMap (KM4095 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx59 : Cx59.all (fpM4095 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex59 : Hx59.all (fpM4095 11) = true := EPM4095 8 Hx59 (by decide +kernel) hx59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx58c_2 : (Cx58.drop 18).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx58 : Cx58.all (fpM4095 11) = true := aF Cx58 (fpM4095 11) 17 jx58c_0 (aN Cx58 (fpM4095 11) 17 1 ex59 jx58c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex58 : Hx58.all (fpM4095 12) = true := EPM4095 9 Hx58 (by decide +kernel) hx58
abbrev Hx60 := ((Cx57.drop 9).take 1)
abbrev Cx60 := Hx60.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx60 : Cx60.all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex60 : Hx60.all (fpM4095 12) = true := EPM4095 9 Hx60 (by decide +kernel) hx60
abbrev Hx61 := ((Cx57.drop 10).take 1)
abbrev Cx61 := Hx61.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx61c_0 : (Cx61.take 16).all (fpM4095 11) = true := by decide +kernel
lemma jx61c_1 : (Cx61.drop 16).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx61 : Cx61.all (fpM4095 11) = true := aF Cx61 (fpM4095 11) 16 jx61c_0 jx61c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex61 : Hx61.all (fpM4095 12) = true := EPM4095 9 Hx61 (by decide +kernel) hx61
abbrev Hx62 := ((Cx57.drop 11).take 1)
abbrev Cx62 := Hx62.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx62 : Cx62.all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex62 : Hx62.all (fpM4095 12) = true := EPM4095 9 Hx62 (by decide +kernel) hx62
abbrev Hx63 := ((Cx57.drop 12).take 1)
abbrev Cx63 := Hx63.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx63 : Cx63.all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex63 : Hx63.all (fpM4095 12) = true := EPM4095 9 Hx63 (by decide +kernel) hx63
lemma jx57c_7 : ((Cx57.drop 13).take 5).all (fpM4095 12) = true := by decide +kernel
abbrev Hx64 := ((Cx57.drop 18).take 1)
abbrev Cx64 := Hx64.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx64c_0 : (Cx64.take 7).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx64c_1 : (Cx64.drop 7).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx64 : Cx64.all (fpM4095 11) = true := aF Cx64 (fpM4095 11) 7 jx64c_0 jx64c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex64 : Hx64.all (fpM4095 12) = true := EPM4095 9 Hx64 (by decide +kernel) hx64
abbrev Hx65 := ((Cx57.drop 19).take 1)
abbrev Cx65 := Hx65.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx65 : Cx65.all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex65 : Hx65.all (fpM4095 12) = true := EPM4095 9 Hx65 (by decide +kernel) hx65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_10 : ((Cx57.drop 20).take 4).all (fpM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_11 : ((Cx57.drop 24).take 8).all (fpM4095 12) = true := by decide +kernel
abbrev Hx66 := ((Cx57.drop 32).take 1)
abbrev Cx66 := Hx66.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx66c_0 : (Cx66.take 7).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx66c_1 : ((Cx66.drop 7).take 8).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx66c_2 : ((Cx66.drop 15).take 1).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx66c_3 : ((Cx66.drop 16).take 1).all (fpM4095 11) = true := by decide +kernel
abbrev Hx67 := ((Cx66.drop 17).take 1)
abbrev Cx67 := Hx67.flatMap (KM4095 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx67 : Cx67.all (fpM4095 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex67 : Hx67.all (fpM4095 11) = true := EPM4095 8 Hx67 (by decide +kernel) hx67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx66c_5 : ((Cx66.drop 18).take 5).all (fpM4095 11) = true := by decide +kernel
abbrev Hx68 := ((Cx66.drop 23).take 1)
abbrev Cx68 := Hx68.flatMap (KM4095 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx68c_0 : (Cx68.take 10).all (fpM4095 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx68c_1 : (Cx68.drop 10).all (fpM4095 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx68 : Cx68.all (fpM4095 10) = true := aF Cx68 (fpM4095 10) 10 jx68c_0 jx68c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex68 : Hx68.all (fpM4095 11) = true := EPM4095 8 Hx68 (by decide +kernel) hx68
abbrev Hx69 := ((Cx66.drop 24).take 1)
abbrev Cx69 := Hx69.flatMap (KM4095 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx69 : Cx69.all (fpM4095 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex69 : Hx69.all (fpM4095 11) = true := EPM4095 8 Hx69 (by decide +kernel) hx69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx66c_8 : ((Cx66.drop 25).take 21).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx66c_9 : (Cx66.drop 46).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx66 : Cx66.all (fpM4095 11) = true := aF Cx66 (fpM4095 11) 7 jx66c_0 (aN Cx66 (fpM4095 11) 7 8 jx66c_1 (aN Cx66 (fpM4095 11) 15 1 jx66c_2 (aN Cx66 (fpM4095 11) 16 1 jx66c_3 (aN Cx66 (fpM4095 11) 17 1 ex67 (aN Cx66 (fpM4095 11) 18 5 jx66c_5 (aN Cx66 (fpM4095 11) 23 1 ex68 (aN Cx66 (fpM4095 11) 24 1 ex69 (aN Cx66 (fpM4095 11) 25 21 jx66c_8 jx66c_9))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex66 : Hx66.all (fpM4095 12) = true := EPM4095 9 Hx66 (by decide +kernel) hx66
abbrev Hx70 := ((Cx57.drop 33).take 1)
abbrev Cx70 := Hx70.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx70c_0 : (Cx70.take 7).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx70c_1 : (Cx70.drop 7).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx70 : Cx70.all (fpM4095 11) = true := aF Cx70 (fpM4095 11) 7 jx70c_0 jx70c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex70 : Hx70.all (fpM4095 12) = true := EPM4095 9 Hx70 (by decide +kernel) hx70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_14 : ((Cx57.drop 34).take 6).all (fpM4095 12) = true := by decide +kernel
abbrev Hx71 := ((Cx57.drop 40).take 1)
abbrev Cx71 := Hx71.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx71c_0 : (Cx71.take 7).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx71c_1 : (Cx71.drop 7).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx71 : Cx71.all (fpM4095 11) = true := aF Cx71 (fpM4095 11) 7 jx71c_0 jx71c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex71 : Hx71.all (fpM4095 12) = true := EPM4095 9 Hx71 (by decide +kernel) hx71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_16 : ((Cx57.drop 41).take 16).all (fpM4095 12) = true := by decide +kernel
lemma jx57c_17 : (Cx57.drop 57).all (fpM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx57 : Cx57.all (fpM4095 12) = true := aF Cx57 (fpM4095 12) 4 jx57c_0 (aN Cx57 (fpM4095 12) 4 4 jx57c_1 (aN Cx57 (fpM4095 12) 8 1 ex58 (aN Cx57 (fpM4095 12) 9 1 ex60 (aN Cx57 (fpM4095 12) 10 1 ex61 (aN Cx57 (fpM4095 12) 11 1 ex62 (aN Cx57 (fpM4095 12) 12 1 ex63 (aN Cx57 (fpM4095 12) 13 5 jx57c_7 (aN Cx57 (fpM4095 12) 18 1 ex64 (aN Cx57 (fpM4095 12) 19 1 ex65 (aN Cx57 (fpM4095 12) 20 4 jx57c_10 (aN Cx57 (fpM4095 12) 24 8 jx57c_11 (aN Cx57 (fpM4095 12) 32 1 ex66 (aN Cx57 (fpM4095 12) 33 1 ex70 (aN Cx57 (fpM4095 12) 34 6 jx57c_14 (aN Cx57 (fpM4095 12) 40 1 ex71 (aN Cx57 (fpM4095 12) 41 16 jx57c_16 jx57c_17))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex57 : Hx57.all (fM4095 13) = true := ESM4095 10 Hx57 (by decide +kernel) hx57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4095 : rM4095.all (fM4095 13) = true := ex57
lemma tM4095 : RF 4095 := pG mc1 (bc s451 (bc s458 (bc s459 (bc s462 (bc s463 (bc s477 (bc s444 (bc s327 (bc s385 (bc s412 (bc s480 (bc s481 (bc s420 (bc s484 (bc s353 (bc s395 bN)))))))))))))))) oM4095
abbrev allMasks : List ℕ := [2015,2023,2031,2039,2043,2045,2046,2047,3039,3047,3055,3063,3067,3069,3070,3071,3551,3559,3567,3575,3579,3581,3582,3583,3807,3815,3823,3831,3835,3837,3838,3839,3935,3943,3951,3959,3963,3965,3966,3967,3999,4007,4015,4023,4027,4029,4030,4031,4063,4071,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : (gR M0 0 0 13 [] 68719476735 (mI 68719476735 8300241409 Lnil INP_ALL)).all (fun s => allMasks.any (fun m => s.ws.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 68719476735 13 := fullRefuteG (bLL (bLL mc0)) fullInputProper rootsCovered (bc (P := RF) tM2015 (bc (P := RF) tM2023 (bc (P := RF) tM2031 (bc (P := RF) tM2039 (bc (P := RF) tM2043 (bc (P := RF) tM2045 (bc (P := RF) tM2046 (bc (P := RF) tM2047 (bc (P := RF) tM3039 (bc (P := RF) tM3047 (bc (P := RF) tM3055 (bc (P := RF) tM3063 (bc (P := RF) tM3067 (bc (P := RF) tM3069 (bc (P := RF) tM3070 (bc (P := RF) tM3071 (bc (P := RF) tM3551 (bc (P := RF) tM3559 (bc (P := RF) tM3567 (bc (P := RF) tM3575 (bc (P := RF) tM3579 (bc (P := RF) tM3581 (bc (P := RF) tM3582 (bc (P := RF) tM3583 (bc (P := RF) tM3807 (bc (P := RF) tM3815 (bc (P := RF) tM3823 (bc (P := RF) tM3831 (bc (P := RF) tM3835 (bc (P := RF) tM3837 (bc (P := RF) tM3838 (bc (P := RF) tM3839 (bc (P := RF) tM3935 (bc (P := RF) tM3943 (bc (P := RF) tM3951 (bc (P := RF) tM3959 (bc (P := RF) tM3963 (bc (P := RF) tM3965 (bc (P := RF) tM3966 (bc (P := RF) tM3967 (bc (P := RF) tM3999 (bc (P := RF) tM4007 (bc (P := RF) tM4015 (bc (P := RF) tM4023 (bc (P := RF) tM4027 (bc (P := RF) tM4029 (bc (P := RF) tM4030 (bc (P := RF) tM4031 (bc (P := RF) tM4063 (bc (P := RF) tM4071 (bc (P := RF) tM4079 (bc (P := RF) tM4087 (bc (P := RF) tM4091 (bc (P := RF) tM4093 (bc (P := RF) tM4094 (bc (P := RF) tM4095 bN))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g)
    (hN : PEqualNP.NotBracket.notCount C ≤ 1) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (8300241409 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := buildN_mono (nu2 := 1) (to_buildNM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs (by rw [notCountL_eq_notCount]; exact hN)
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP
end PEqualNP.Outside.V_meta_124857__k14_aux

namespace PEqualNP.Outside.V_meta_124857__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit := ⟨[⟨GateOp.or, [10, 1]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.and, [6, 13]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [15, 12]⟩,
    ⟨GateOp.or, [15, 11]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [19, 18]⟩,
    ⟨GateOp.or, [12, 20]⟩,
    ⟨GateOp.or, [16, 21]⟩,
    ⟨GateOp.not, [22]⟩,
    ⟨GateOp.or, [23, 17]⟩,
    ⟨GateOp.or, [14, 24]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide
end PEqualNP.Outside.V_meta_124857__k14.Wit

open PEqualNP.Outside.V_meta_124857__k14.Wit in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124857__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8300241409 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8300241409 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨wit, legal, earlier, oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hn hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124857__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) hn (by omega) hr
