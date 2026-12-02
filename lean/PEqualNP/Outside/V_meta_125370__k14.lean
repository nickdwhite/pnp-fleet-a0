import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125370__k14_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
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
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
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
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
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

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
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

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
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
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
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
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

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

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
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

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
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

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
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
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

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

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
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

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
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
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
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
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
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
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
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
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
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
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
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
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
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
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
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
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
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
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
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
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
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

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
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

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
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
    LaneInv avM_fn lanes k pz' cws ∧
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
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
      refine ⟨u, av, hr_av, ?_, ?_⟩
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
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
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
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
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
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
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
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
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
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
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
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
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
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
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
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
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
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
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
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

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
def TARGET_FULL : ℕ := 8647333406

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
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

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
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
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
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
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (8647333406 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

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
  fun hb => h' (build_subset hb (avMA_mono h))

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
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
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
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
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
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K))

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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K → ¬ livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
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
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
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
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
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

theorem boolAndL {a b : Bool} (h : (a && b) = true) : a = true := ((Bool.and_eq_true _ _).mp h).1
theorem boolAndR {a b : Bool} (h : (a && b) = true) : b = true := ((Bool.and_eq_true _ _).mp h).2
theorem boolAnd40 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : a = true := boolAndL (boolAndL h)
theorem boolAnd41 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : b = true := boolAndR (boolAndL h)
theorem boolAnd42 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : c = true := boolAndL (boolAndR h)
theorem boolAnd43 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : d = true := boolAndR (boolAndR h)

def avList (M : ℕ) (A : List ℕ) : List ℕ :=
  (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)

def checkTransportA (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  let L1 := (avList M A).map (permGateWord xs)
  let L2 := avList M' A'
  L1.all (fun x => L2.contains x) && L2.all (fun x => L1.contains x)

theorem mem_avList_iff_mem_avMA {M : ℕ} {A : List ℕ} {x : ℕ} :
    x ∈ avList M A ↔ x ∈ avMA M A := by
  simp only [avList, avMA, List.mem_filter, List.mem_map, Finset.mem_filter, List.mem_toFinset,
    Bool.and_eq_true, Bool.not_eq_true', land_eq]
  have hne : ∀ a b : ℕ, a.beq b = false ↔ a ≠ b := fun a b => by
    constructor
    · intro h he; subst he; simp at h
    · intro h; cases hb : a.beq b
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) h
  simp only [hne]

theorem transportAFast (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hchk : checkTransportA xs M M' A A' = true)
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold checkTransportA at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hM, hT⟩, h12, h21⟩ := hchk
  apply transportA xs hM hT ?_ h
  ext y
  simp only [Finset.mem_image, ← mem_avList_iff_mem_avMA]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h12 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (h21 y hy)
    exact ⟨x, hx, rfl⟩

theorem sublist_eq_of_map_sub {l inpw : List W}
    (hsub : l.Sublist inpw) (hnd : (inpw.map W.tt).Nodup)
    (hcov : ∀ x ∈ inpw, x.tt ∈ l.map W.tt) : l = inpw := by
  have hle : inpw.length ≤ l.length := by
    have hcard : (inpw.map W.tt).toFinset.card ≤ (l.map W.tt).toFinset.card :=
      Finset.card_le_card (fun y hy => List.mem_toFinset.mpr (by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        exact hcov x hx))
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
    exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
  exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)

theorem prove_rootFreeExact {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hOne : (let inpw := mkInpwA M target lanes A
             if okRoot m60 guard binit K inpw then
               !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC inpw)) inpw
             else true) = true) :
    RootFree M A K A := by
  have hchkA := checkNodeA_mk (A := A) hchk
  apply prove_rootFree hchkA hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_filter, List.mem_sublists, Bool.and_eq_true] at hl
  obtain ⟨hsub, hreq, hok⟩ := hl
  have hnd : ((mkInpwA M target lanes A).map W.tt).Nodup := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
    exact hchkA.1.1.1.2
  have hsubA : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ A.map (fun x => Nat.land x M) := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchkA
    exact hchkA.2
  have hreq' : ∀ r ∈ A, Nat.land r M ∈ l.map W.tt := by
    simp only [reqIn, List.all_eq_true, List.contains_iff_mem] at hreq
    exact hreq
  have hcov : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ l.map W.tt := fun w hw => by
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (hsubA w hw)
    exact heq ▸ hreq' r hr
  have hleq : l = mkInpwA M target lanes A := sublist_eq_of_map_sub hsub hnd hcov
  subst hleq
  simpa [hok] using hOne

theorem noptF_step1 (cell target ngoal m60 guard k : ℕ) (st0 : St)
    (h1 : !isGoalW target st0.ws = true)
    (h2 : (kidsL cell m60 guard (k + 2) st0).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    !noptF cell target ngoal m60 guard (k + 3) st0.ls st0.pz st0.ws = true := by
  have h := expand_refute cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
  simpa using h

theorem prove_rootFreeExactStep1 {M target ngoal m60 guard binit k : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit (k + 3) lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (h1 : !isGoalW target (mkInpwA M target lanes A) = true)
    (h2 : (kidsL M m60 guard (k + 2) ⟨0, Nat.sub binit (sumC (mkInpwA M target lanes A)), mkInpwA M target lanes A⟩).all
      (fun s => !noptF M target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    RootFree M A (k + 3) A := by
  apply prove_rootFreeExact hchk hL
  dsimp only
  split_ifs
  · exact noptF_step1 M target ngoal m60 guard k _ h1 h2
  · rfl

abbrev M0 : ℕ := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev mkR (m60 g b K : ℕ) (I : List W) : List St := (I.sublists.filter (okRoot m60 g b K)).map (fun l => ⟨0, Nat.sub b (sumC l), l⟩)
abbrev okE (g b : ℕ) (w : List W) : Bool := if okRoot M0 g b 13 w then !noptF 68719476735 8647333406 60072143329 M0 g 13 0 (Nat.sub b (sumC w)) w else true
abbrev RF (m : ℕ) : Prop := RootFree 68719476735 (inpA m) 13 (inpA m)
abbrev SR (M a k : ℕ) : Prop := SubRefuteFrom M (inpA a) k
abbrev tF := @transportAFast
abbrev mS := @subRefuteFrom_mono
abbrev pS := @prove_submatAS
abbrev pE := @prove_rootFreeExact
abbrev mI := mkInpwA
abbrev cS := checkNodeS
abbrev Lnil : List (ℕ × ℕ) := []
abbrev Is0 := mI 45801799722 8623489034 Lnil INP_ALL
abbrev fs0 (k : ℕ) (s : St) := !noptF 45801799722 8623489034 37178310688 0xfffff 0 k s.ls s.pz s.ws
abbrev rs0 := mkR 0xfffff 0 0 4 Is0
lemma cs0 : cS 45801799722 8623489034 37178310688 0xfffff 0 0 4 Lnil = true := by decide +kernel
lemma os0 : rs0.all (fs0 4) = true := by decide +kernel
lemma s0 : SubRefuteFrom 45801799722 INP_ALL 4 := pS cs0 ball_nil os0
abbrev Is1 := mI 41439723558 33554438 Lnil INP_ALL
abbrev fs1 (k : ℕ) (s : St) := !noptF 41439723558 33554438 41406169120 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs1 := mkR 0x3ffff 0 0 3 Is1
lemma cs1 : cS 41439723558 33554438 41406169120 0x3ffff 0 0 3 Lnil = true := by decide +kernel
lemma os1 : rs1.all (fs1 3) = true := by decide +kernel
lemma s1 : SubRefuteFrom 41439723558 INP_ALL 3 := pS cs1 ball_nil os1
lemma s1_a2481 : SR 41439723558 2481 3 := mS (by decide +kernel) s1
lemma s2 : SubRefuteFrom 47982837804 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(31,33),(29,35),(27,33),(26,32),(25,33),(1,3)] (by decide +kernel) s1_a2481
abbrev Ls3 := [(45801799722,5),(41439723558,4),(47982837804,4)]
abbrev Is3 := mI 50163875886 8623489038 Ls3 (inpA 2047)
abbrev fs3 (k : ℕ) (s : St) := !noptF 50163875886 8623489038 41540386848 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs3 := mkR 0x7ffffffff 0x20820 0x228a1 6 Is3
lemma cs3 : cS 50163875886 8623489038 41540386848 0x7ffffffff 0x20820 0x228a1 6 Ls3 = true := by decide +kernel
lemma os3 : rs3.all (fs3 6) = true := by decide +kernel
lemma s2_a2047 : SR 47982837804 2047 3 := mS (by decide +kernel) s2
lemma s1_a2047 : SR 41439723558 2047 3 := mS (by decide +kernel) s1
lemma s0_a2047 : SR 45801799722 2047 4 := mS (by decide +kernel) s0
lemma s3 : SR 50163875886 2047 6 := pS cs3 (bc s0_a2047 (bc s1_a2047 (bc s2_a2047 ball_nil))) os3
lemma s3_a945 : SR 50163875886 945 6 := mS (by decide +kernel) s3
lemma s6 : SR 63250104378 2047 6 := tF (M' := 50163875886) (A' := (inpA 945)) [(32,34),(26,28),(2,4)] (by decide +kernel) s3_a945
lemma s10 : SR 63265308672 2047 6 := tF (M' := 50163875886) (A' := (inpA 945)) [(32,34),(26,28),(21,23),(20,21),(19,21),(18,22),(17,23),(16,19),(15,21),(14,22),(13,23),(12,19),(11,21),(10,22),(9,23),(8,19),(7,21),(6,22),(5,23),(4,19),(3,21),(2,22),(1,19)] (by decide +kernel) s3_a945
lemma s11 : SubRefuteFrom 55848206388 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(33,34),(31,34),(28,29),(27,28),(26,27),(24,27),(23,26),(22,25),(21,24),(20,21),(3,4),(1,4)] (by decide +kernel) s1_a2481
abbrev Ls12 := [(55848206388,4)]
abbrev Is12 := mI 57996214326 4718614 Ls12 (inpA 4063)
abbrev fs12 (k : ℕ) (s : St) := !noptF 57996214326 4718614 57991495712 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs12 := mkR 0x7ffffffff 0x20 0x20 4 Is12
lemma cs12 : cS 57996214326 4718614 57991495712 0x7ffffffff 0x20 0x20 4 Ls12 = true := by decide +kernel
lemma os12 : rs12.all (fs12 4) = true := by decide +kernel
lemma s11_a4063 : SR 55848206388 4063 3 := mS (by decide +kernel) s11
lemma s12 : SR 57996214326 4063 4 := pS cs12 (bc s11_a4063 ball_nil) os12
lemma s13 : SubRefuteFrom 23997186048 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(34,35),(32,34),(28,29),(26,28),(21,22),(19,22),(18,19),(17,20),(16,22),(15,19),(14,20),(13,22),(12,19),(11,20),(10,22),(9,19),(8,20),(7,22),(6,19),(5,20),(4,22),(3,19),(2,22),(1,19)] (by decide +kernel) s1_a2481
lemma s14 : SubRefuteFrom 40812150822 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(28,29),(27,28),(26,27),(25,27),(24,27),(23,26),(22,25),(21,24),(20,22),(19,21)] (by decide +kernel) s1_a2481
lemma s4 : SubRefuteFrom 54525952050 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(33,34),(32,34),(27,28),(26,28),(3,4),(2,4)] (by decide +kernel) s1_a2481
lemma s8 : SubRefuteFrom 54539059200 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(33,34),(32,34),(27,28),(26,28),(22,23),(21,22),(20,23),(19,22),(18,19),(17,23),(16,22),(15,19),(14,23),(13,22),(12,19),(11,23),(10,22),(9,19),(8,23),(7,22),(6,19),(5,23),(4,22),(3,19),(2,22),(1,19)] (by decide +kernel) s1_a2481
abbrev Ls15 := [(57996214326,5),(23997186048,4),(40812150822,4),(54525952050,4),(54539059200,4),(55848206388,4)]
abbrev Is15 := mI 58902183990 38273046 Ls15 (inpA 4063)
abbrev fs15 (k : ℕ) (s : St) := !noptF 58902183990 38273046 58863910944 0xfffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs15 := mkR 0xfffffffffffffff 0x820820820 0x8a28a28a1 6 Is15
lemma cs15 : cS 58902183990 38273046 58863910944 0xfffffffffffffff 0x820820820 0x8a28a28a1 6 Ls15 = true := by decide +kernel
lemma os15 : rs15.all (fs15 6) = true := by decide +kernel
lemma s8_a4063 : SR 54539059200 4063 3 := mS (by decide +kernel) s8
lemma s4_a4063 : SR 54525952050 4063 3 := mS (by decide +kernel) s4
lemma s14_a4063 : SR 40812150822 4063 3 := mS (by decide +kernel) s14
lemma s13_a4063 : SR 23997186048 4063 3 := mS (by decide +kernel) s13
lemma s15 : SR 58902183990 4063 6 := pS cs15 (bc s12 (bc s13_a4063 (bc s14_a4063 (bc s4_a4063 (bc s8_a4063 (bc s11_a4063 ball_nil)))))) os15
lemma s15_a3481 : SR 58902183990 3481 6 := mS (by decide +kernel) s15
lemma s19 : SR 65446871100 2047 6 := tF (M' := 58902183990) (A' := (inpA 3481)) [(32,35),(31,33),(29,32),(28,34),(27,33),(26,32),(25,33),(23,28),(20,34),(19,21),(5,27),(4,21),(2,33),(1,3)] (by decide +kernel) s15_a3481
abbrev Ls20 := [(55848206388,4)]
abbrev Is20 := mI 64440238140 8596226076 Ls20 INP_ALL
abbrev fs20 (k : ℕ) (s : St) := !noptF 64440238140 8596226076 55844012064 0xfffffffff 0x20 k s.ls s.pz s.ws
abbrev rs20 := mkR 0xfffffffff 0x20 0x20 4 Is20
lemma cs20 : cS 64440238140 8596226076 55844012064 0xfffffffff 0x20 0x20 4 Ls20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os20 : rs20.all (fs20 4) = true := by decide +kernel
lemma s20 : SubRefuteFrom 64440238140 INP_ALL 4 := pS cs20 (bc s11 ball_nil) os20
abbrev Ls21 := [(50163875886,7),(63250104378,7),(63265308672,7),(58902183990,7),(65446871100,7),(64440238140,5),(40812150822,4)]
abbrev Is21 := mI 67628433470 8630304798 Ls21 (inpA 2015)
abbrev fs21 (k : ℕ) (s : St) := !noptF 67628433470 8630304798 58998128672 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs21 := mkR 0x7ffffffffffffffffffffffff 0x20820820820 0x259228a28a2 9 Is21
lemma cs21 : cS 67628433470 8630304798 58998128672 0x7ffffffffffffffffffffffff 0x20820820820 0x259228a28a2 9 Ls21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os21 : rs21.all (fs21 9) = true := by decide +kernel
lemma s14_a2015 : SR 40812150822 2015 3 := mS (by decide +kernel) s14
lemma s20_a2015 : SR 64440238140 2015 4 := mS (by decide +kernel) s20
lemma s19_a2015 : SR 65446871100 2015 6 := mS (by decide +kernel) s19
lemma s15_a2015 : SR 58902183990 2015 6 := mS (by decide +kernel) s15
lemma s10_a2015 : SR 63265308672 2015 6 := mS (by decide +kernel) s10
lemma s6_a2015 : SR 63250104378 2015 6 := mS (by decide +kernel) s6
lemma s3_a2015 : SR 50163875886 2015 6 := mS (by decide +kernel) s3
lemma s21 : SR 67628433470 2015 9 := pS cs21 (bc s3_a2015 (bc s6_a2015 (bc s10_a2015 (bc s15_a2015 (bc s19_a2015 (bc s20_a2015 (bc s14_a2015 ball_nil))))))) os21
abbrev Is22 := mI 10117158 671750 Lnil INP_ALL
abbrev fs22 (k : ℕ) (s : St) := !noptF 10117158 671750 9445408 0xfffff 0 k s.ls s.pz s.ws
abbrev rs22 := mkR 0xfffff 0 0 5 Is22
lemma cs22 : cS 10117158 671750 9445408 0xfffff 0 0 5 Lnil = true := by decide +kernel
lemma os22 : rs22.all (fs22 5) = true := by decide +kernel
lemma s22 : SubRefuteFrom 10117158 INP_ALL 5 := pS cs22 ball_nil os22
abbrev Is23 := mI 13312050 4915218 Lnil INP_ALL
abbrev fs23 (k : ℕ) (s : St) := !noptF 13312050 4915218 8396832 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs23 := mkR 0x3ffff 0 0 4 Is23
lemma cs23 : cS 13312050 4915218 8396832 0x3ffff 0 0 4 Lnil = true := by decide +kernel
lemma os23 : rs23.all (fs23 4) = true := by decide +kernel
lemma s23 : SubRefuteFrom 13312050 INP_ALL 4 := pS cs23 ball_nil os23
abbrev Ls24 := [(10117158,6),(13312050,5)]
abbrev Is24 := mI 14377014 4931606 Ls24 INP_ALL
abbrev fs24 (k : ℕ) (s : St) := !noptF 14377014 4931606 9445408 0xffffffff 0x820 k s.ls s.pz s.ws
abbrev rs24 := mkR 0xffffffff 0x820 0x860 6 Is24
lemma cs24 : cS 14377014 4931606 9445408 0xffffffff 0x820 0x860 6 Ls24 = true := by decide +kernel
lemma os24 : rs24.all (fs24 6) = true := by decide +kernel
lemma s24 : SubRefuteFrom 14377014 INP_ALL 6 := pS cs24 (bc s22 (bc s23 ball_nil)) os24
lemma s22_a2445 : SR 10117158 2445 5 := mS (by decide +kernel) s22
lemma s125 : SubRefuteFrom 11998593024 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(32,33),(30,33),(29,30),(28,31),(27,31),(26,33),(25,27),(24,33),(23,30),(22,25),(21,27),(20,31),(19,33),(18,21),(17,24),(16,18),(15,19),(14,25),(13,27),(12,21),(11,18),(10,19),(9,21),(8,18),(7,19),(6,21),(5,18),(4,19),(3,21),(2,19),(1,21)] (by decide +kernel) s22_a2445
lemma s0_a2737 : SR 45801799722 2737 4 := mS (by decide +kernel) s0
lemma s7 : SubRefuteFrom 45812809728 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(22,23),(20,23),(18,21),(17,23),(16,19),(15,21),(14,23),(13,19),(12,21),(11,23),(10,19),(9,21),(8,23),(7,19),(6,21),(5,23),(4,19),(3,21),(2,19),(1,19)] (by decide +kernel) s0_a2737
lemma s129 : SubRefuteFrom 38177341440 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(30,32),(25,26),(24,26),(23,29),(22,29),(21,29),(20,29),(19,24),(18,25),(17,29),(16,24),(15,25),(14,29),(13,24),(12,25),(11,29),(10,24),(9,25),(8,29),(7,24),(6,25),(5,29),(4,24),(3,25),(2,24),(1,25)] (by decide +kernel) s1_a2481
abbrev Ls130 := [(11998593024,6),(45812809728,5),(38177341440,4)]
abbrev Is130 := mI 46903590912 8642887680 Ls130 INP_ALL
abbrev fs130 (k : ℕ) (s : St) := !noptF 46903590912 8642887680 38260703232 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs130 := mkR 0x7ffffffff 0x20820 0x22860 6 Is130
lemma cs130 : cS 46903590912 8642887680 38260703232 0x7ffffffff 0x20820 0x22860 6 Ls130 = true := by decide +kernel
lemma os130 : rs130.all (fs130 6) = true := by decide +kernel
lemma s130 : SubRefuteFrom 46903590912 INP_ALL 6 := pS cs130 (bc s125 (bc s7 (bc s129 ball_nil))) os130
lemma s130_a2808 : SR 46903590912 2808 6 := mS (by decide +kernel) s130
lemma s26 : SubRefuteFrom 40812306470 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(32,33),(31,32),(30,32),(29,31),(28,30),(27,28),(26,29),(25,27),(23,32),(22,28),(21,22),(20,27),(19,24),(18,20),(17,26),(16,25),(15,24),(14,22),(13,21),(12,18),(11,16),(10,15),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3)] (by decide +kernel) s130_a2808
lemma s27 : SubRefuteFrom 23628177408 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(33,34),(32,33),(29,31),(28,29),(26,28),(25,27),(24,27),(23,26),(22,25),(21,24),(20,23),(19,21),(15,16),(14,34),(13,22),(12,16),(11,34),(10,22),(9,16),(8,34),(7,22),(6,16),(5,34),(4,22),(3,16),(2,22),(1,22)] (by decide +kernel) s0_a2737
lemma s28 : SubRefuteFrom 53687296050 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(33,34),(31,34),(29,31),(28,29),(26,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,15),(13,14),(5,34),(4,16),(3,16),(1,4)] (by decide +kernel) s0_a2737
abbrev Ls29 := [(14377014,7),(40812306470,7),(23628177408,5),(53687296050,5)]
abbrev Is29 := mI 57996435510 4931606 Ls29 INP_ALL
abbrev fs29 (k : ℕ) (s : St) := !noptF 57996435510 4931606 57991503904 0xffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs29 := mkR 0xffffffffffffffff 0x820820 0x8a2820 7 Is29
lemma cs29 : cS 57996435510 4931606 57991503904 0xffffffffffffffff 0x820820 0x8a2820 7 Ls29 = true := by decide +kernel
lemma os29 : rs29.all (fs29 7) = true := by decide +kernel
lemma s29 : SubRefuteFrom 57996435510 INP_ALL 7 := pS cs29 (bc s24 (bc s26 (bc s27 (bc s28 ball_nil)))) os29
lemma s31 : SubRefuteFrom 23997276160 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(33,34),(32,33),(30,31),(29,31),(28,30),(27,28),(26,29),(25,27),(24,25),(23,34),(22,27),(20,24),(19,22),(18,28),(17,23),(16,21),(15,18),(14,17),(13,15)] (by decide +kernel) s130_a2808
lemma s33 : SubRefuteFrom 41439879206 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(32,33),(30,31),(29,31),(28,30),(27,28),(26,28),(25,26),(24,25),(23,32),(22,27),(21,24),(20,24),(19,21),(18,26),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,16),(10,15),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3)] (by decide +kernel) s130_a2808
lemma s35 : SubRefuteFrom 54526156850 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(33,34),(30,31),(29,31),(28,30),(27,28),(26,27),(25,28),(24,25),(23,34),(22,26),(21,22),(20,24),(19,20),(18,28),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,15),(10,14),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,3),(1,2)] (by decide +kernel) s130_a2808
lemma s38 : SubRefuteFrom 54539264000 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(33,34),(31,34),(30,31),(29,31),(28,30),(27,28),(26,27),(25,26),(24,25),(23,34),(22,26),(21,24),(20,24),(19,22),(18,28),(17,21),(16,20),(15,18),(14,15),(13,14)] (by decide +kernel) s130_a2808
lemma s37 : SubRefuteFrom 53700403200 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(33,34),(29,31),(28,29),(26,28),(25,27),(24,27),(23,26),(22,25),(21,24),(20,21),(19,20),(17,34),(16,34),(15,16),(14,34),(13,22),(12,16),(11,34),(10,22),(9,16),(8,34),(7,22),(6,16),(5,34),(4,22),(3,16),(2,22),(1,22)] (by decide +kernel) s0_a2737
lemma s20_a3881 : SR 64440238140 3881 4 := mS (by decide +kernel) s20
lemma s39 : SubRefuteFrom 55848419380 INP_ALL 4 := tF (M' := 64440238140) (A' := (inpA 3881)) [(31,33),(30,31),(29,30),(28,29),(27,28),(26,27),(25,26),(24,25),(23,32),(19,24),(18,21),(17,19),(16,18),(14,16),(13,16),(12,16),(11,16),(10,16),(9,16),(8,16),(7,16),(6,16),(5,34),(3,16),(2,22)] (by decide +kernel) s20_a3881
abbrev Ls40 := [(57996435510,8),(23997276160,7),(40812306470,7),(41439879206,7),(54526156850,7),(54539264000,7),(58902183990,7),(23628177408,5),(53700403200,5),(55848419380,5)]
abbrev Is40 := mI 58902405174 38486038 Ls40 (inpA 4063)
abbrev fs40 (k : ℕ) (s : St) := !noptF 58902405174 38486038 58863919136 0x7ffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs40 := mkR 0x7ffffffffffffffffffffffff 0x820820820820820 0x9249228a28a28a1 9 Is40
lemma cs40 : cS 58902405174 38486038 58863919136 0x7ffffffffffffffffffffffff 0x820820820820820 0x9249228a28a28a1 9 Ls40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os40 : rs40.all (fs40 9) = true := by decide +kernel
lemma s39_a4063 : SR 55848419380 4063 4 := mS (by decide +kernel) s39
lemma s37_a4063 : SR 53700403200 4063 4 := mS (by decide +kernel) s37
lemma s27_a4063 : SR 23628177408 4063 4 := mS (by decide +kernel) s27
lemma s38_a4063 : SR 54539264000 4063 6 := mS (by decide +kernel) s38
lemma s35_a4063 : SR 54526156850 4063 6 := mS (by decide +kernel) s35
lemma s33_a4063 : SR 41439879206 4063 6 := mS (by decide +kernel) s33
lemma s26_a4063 : SR 40812306470 4063 6 := mS (by decide +kernel) s26
lemma s31_a4063 : SR 23997276160 4063 6 := mS (by decide +kernel) s31
lemma s29_a4063 : SR 57996435510 4063 7 := mS (by decide +kernel) s29
lemma s40 : SR 58902405174 4063 9 := pS cs40 (bc s29_a4063 (bc s31_a4063 (bc s26_a4063 (bc s33_a4063 (bc s35_a4063 (bc s38_a4063 (bc s15 (bc s27_a4063 (bc s37_a4063 (bc s39_a4063 ball_nil)))))))))) os40
lemma s365 : SubRefuteFrom 16361717760 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(32,34),(28,29),(26,28),(22,23),(20,22)] (by decide +kernel) s130_a2808
lemma s460 : SR 7635468295 4063 6 := tF (M' := 50163875886) (A' := (inpA 945)) [(34,35),(32,34),(30,34),(29,30),(28,33),(27,29),(26,31),(25,29),(24,29),(23,28),(22,27),(21,23),(20,22),(19,21),(18,31),(17,31),(16,31),(15,31),(14,31),(13,31),(12,31),(11,31),(10,31),(9,31),(8,31),(7,31),(6,31),(5,31),(3,25),(2,19),(1,25),(0,3)] (by decide +kernel) s3_a945
lemma s154 : SubRefuteFrom 11995709451 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(32,33),(31,33),(30,31),(29,30),(28,33),(27,33),(26,31),(25,33),(24,27),(23,30),(22,24),(21,25),(20,31),(19,33),(18,27),(17,24),(16,25),(15,27),(14,25),(13,27),(4,5),(3,4),(2,3),(1,3),(0,2)] (by decide +kernel) s22_a2445
abbrev Is42 := mI 45801971712 8623652864 Lnil INP_ALL
abbrev fs42 (k : ℕ) (s : St) := !noptF 45801971712 8623652864 37178318848 0xfffff 0 k s.ls s.pz s.ws
abbrev rs42 := mkR 0xfffff 0 0 5 Is42
lemma cs42 : cS 45801971712 8623652864 37178318848 0xfffff 0 0 5 Lnil = true := by decide +kernel
lemma os42 : rs42.all (fs42 5) = true := by decide +kernel
lemma s42 : SubRefuteFrom 45801971712 INP_ALL 5 := pS cs42 ball_nil os42
lemma s42_a2740 : SR 45801971712 2740 5 := mS (by decide +kernel) s42
lemma s188 : SubRefuteFrom 14176747533 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(32,34),(30,31),(28,29),(26,28),(24,25),(16,17),(14,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] (by decide +kernel) s42_a2740
lemma s299 : SubRefuteFrom 7633633287 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(32,34),(31,33),(30,33),(29,30),(28,29),(26,28),(25,27),(24,27),(5,31),(4,5),(3,25),(2,4),(1,25),(0,3)] (by decide +kernel) s0_a2737
lemma s383 : SubRefuteFrom 7518027783 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(34,35),(33,34),(30,33),(28,29),(27,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(4,5),(3,4),(0,3)] (by decide +kernel) s1_a2481
abbrev Ls461 := [(16361717760,7),(7635468295,7),(11995709451,6),(14176747533,6),(7633633287,5),(7518027783,4)]
abbrev Is461 := mI 16361717775 8642887694 Ls461 (inpA 4063)
abbrev fs461 (k : ℕ) (s : St) := !noptF 16361717775 8642887694 7718830081 0xffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs461 := mkR 0xffffffffffffffff 0x820820820 0x9238a2861 8 Is461
lemma cs461 : cS 16361717775 8642887694 7718830081 0xffffffffffffffff 0x820820820 0x9238a2861 8 Ls461 = true := by decide +kernel
lemma os461 : rs461.all (fs461 8) = true := by decide +kernel
lemma s383_a4063 : SR 7518027783 4063 3 := mS (by decide +kernel) s383
lemma s299_a4063 : SR 7633633287 4063 4 := mS (by decide +kernel) s299
lemma s188_a4063 : SR 14176747533 4063 5 := mS (by decide +kernel) s188
lemma s154_a4063 : SR 11995709451 4063 5 := mS (by decide +kernel) s154
lemma s365_a4063 : SR 16361717760 4063 6 := mS (by decide +kernel) s365
lemma s461 : SR 16361717775 4063 8 := pS cs461 (bc s365_a4063 (bc s460 (bc s154_a4063 (bc s188_a4063 (bc s299_a4063 (bc s383_a4063 ball_nil)))))) os461
lemma s461_a985 : SR 16361717775 985 8 := mS (by decide +kernel) s461
lemma s43 : SR 50164064302 2047 8 := tF (M' := 16361717775) (A' := (inpA 985)) [(34,35),(33,35),(32,35),(31,32),(30,33),(29,33),(28,33),(27,32),(26,31),(25,33),(24,25),(21,26),(20,32),(19,33),(18,26),(17,21),(16,20),(15,19),(14,18),(13,16),(5,27),(4,27),(3,15),(2,33),(1,3),(0,27)] (by decide +kernel) s461_a985
lemma s44 : SR 63250341946 2047 8 := tF (M' := 16361717775) (A' := (inpA 985)) [(33,34),(32,35),(31,33),(30,31),(29,31),(27,28),(26,31),(25,27),(24,25),(21,34),(20,34),(19,27),(18,28),(17,21),(16,20),(15,19),(14,18),(13,14),(5,33),(4,27),(3,15),(2,33),(1,3),(0,27)] (by decide +kernel) s461_a985
lemma s46 : SR 63265546240 2047 8 := tF (M' := 16361717775) (A' := (inpA 985)) [(32,35),(31,34),(30,31),(29,31),(26,31),(25,28),(24,25),(23,34),(22,28),(21,27),(20,34),(19,22),(18,28),(17,33),(16,27),(14,33),(13,21),(12,27),(11,15),(10,33),(9,21),(8,27),(7,15),(6,33),(5,21),(4,27),(3,15),(2,33),(1,21),(0,27)] (by decide +kernel) s461_a985
lemma s24_a3469 : SR 14377014 3469 6 := mS (by decide +kernel) s24
lemma s48 : SubRefuteFrom 12247086 INP_ALL 6 := tF (M' := 14377014) (A' := (inpA 3469)) [(21,22),(15,16),(3,4)] (by decide +kernel) s24_a3469
lemma s25 : SubRefuteFrom 40802344998 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(32,33),(31,32),(29,31),(28,29),(26,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,16),(13,15),(5,32),(3,14),(2,3),(1,2)] (by decide +kernel) s0_a2737
abbrev Ls49 := [(40802344998,5)]
abbrev Is49 := mI 49392312366 8590114830 Ls49 INP_ALL
abbrev fs49 (k : ℕ) (s : St) := !noptF 49392312366 8590114830 40802197536 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs49 := mkR 0x7ffffffff 0x20 0x20 5 Is49
lemma cs49 : cS 49392312366 8590114830 40802197536 0x7ffffffff 0x20 0x20 5 Ls49 = true := by decide +kernel
lemma os49 : rs49.all (fs49 5) = true := by decide +kernel
lemma s49 : SubRefuteFrom 49392312366 INP_ALL 5 := pS cs49 (bc s25 ball_nil) os49
abbrev Ls50 := [(12247086,7),(40812306470,7),(49392312366,6)]
abbrev Is50 := mI 49404370990 8592736270 Ls50 INP_ALL
abbrev fs50 (k : ℕ) (s : St) := !noptF 49404370990 8592736270 40811634720 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs50 := mkR 0x7fffffffffffffff 0x20820 0x21820 7 Is50
lemma cs50 : cS 49404370990 8592736270 40811634720 0x7fffffffffffffff 0x20820 0x21820 7 Ls50 = true := by decide +kernel
lemma os50 : rs50.all (fs50 7) = true := by decide +kernel
lemma s50 : SubRefuteFrom 49404370990 INP_ALL 7 := pS cs50 (bc s48 (bc s26 (bc s49 ball_nil))) os50
abbrev Ls51 := [(67628433470,10),(58902405174,10),(50164064302,9),(63250341946,9),(63265546240,9),(57996435510,8),(49404370990,8)]
abbrev Is51 := mI 67628687422 8630550558 Ls51 (inpA 2015)
abbrev fs51 (k : ℕ) (s : St) := !noptF 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs51 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820 0x238e28a2861 11 Is51
lemma cs51 : cS 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820 0x238e28a2861 11 Ls51 = true := by decide +kernel
abbrev Hx1 : List St := (rs51.drop 0)
abbrev Cx1 : List St := (Hx1.flatMap (kidsL 67628687422 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820 10))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_0 : (Cx1.take 4).all (fs51 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_1 : ((Cx1.drop 4).take 8).all (fs51 10) = true := by decide +kernel
lemma jx1c_2 : (Cx1.drop 12).all (fs51 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx1 : Cx1.all (fs51 10) = true := all_first Cx1 (fs51 10) 4 jx1c_0 (all_next Cx1 (fs51 10) 4 8 jx1c_1 jx1c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx1 : Hx1.all (fun s => !isGoalW 8630550558 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex1 : Hx1.all (fs51 11) = true := expand_refute 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820 8 Hx1 gx1 hx1
lemma os51 : rs51.all (fs51 11) = true := ex1
lemma s50_a2015 : SR 49404370990 2015 7 := mS (by decide +kernel) s50
lemma s29_a2015 : SR 57996435510 2015 7 := mS (by decide +kernel) s29
lemma s46_a2015 : SR 63265546240 2015 8 := mS (by decide +kernel) s46
lemma s44_a2015 : SR 63250341946 2015 8 := mS (by decide +kernel) s44
lemma s43_a2015 : SR 50164064302 2015 8 := mS (by decide +kernel) s43
lemma s40_a2015 : SR 58902405174 2015 9 := mS (by decide +kernel) s40
lemma s51 : SR 67628687422 2015 11 := pS cs51 (bc s21 (bc s40_a2015 (bc s43_a2015 (bc s44_a2015 (bc s46_a2015 (bc s29_a2015 (bc s50_a2015 ball_nil))))))) os51
abbrev Ls52 := [(67628687422,12)]
abbrev Is52 := mI 67628691390 8630552094 Ls52 (inpA 2015)
abbrev fs52 (k : ℕ) (s : St) := !noptF 67628691390 8630552094 58998139296 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs52 := mkR 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 12 Is52
lemma cs52 : cS 67628691390 8630552094 58998139296 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 12 Ls52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os52 : rs52.all (fs52 12) = true := by decide +kernel
lemma s52 : SR 67628691390 2015 12 := pS cs52 (bc s51 ball_nil) os52
abbrev Is53 := mI 184595136 50369024 Lnil (inpA 4079)
abbrev fs53 (k : ℕ) (s : St) := !noptF 184595136 50369024 134226112 0xfffff 0 k s.ls s.pz s.ws
abbrev rs53 := mkR 0xfffff 0 0 6 Is53
lemma cs53 : cS 184595136 50369024 134226112 0xfffff 0 0 6 Lnil = true := by decide +kernel
lemma os53 : rs53.all (fs53 6) = true := by decide +kernel
lemma s53 : SR 184595136 4079 6 := pS cs53 ball_nil os53
lemma s53_a710 : SR 184595136 710 6 := mS (by decide +kernel) s53
lemma s54 : SR 187433664 4079 6 := tF (M' := 184595136) (A' := (inpA 710)) [(24,25),(20,21),(19,21),(18,21),(17,19),(16,18),(15,21),(14,19),(13,18),(12,19),(6,7)] (by decide +kernel) s53_a710
abbrev Is55 := mI 187478016 52989952 Lnil INP_ALL
abbrev fs55 (k : ℕ) (s : St) := !noptF 187478016 52989952 134488064 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs55 := mkR 0x3ffff 0 0 5 Is55
lemma cs55 : cS 187478016 52989952 134488064 0x3ffff 0 0 5 Lnil = true := by decide +kernel
lemma os55 : rs55.all (fs55 5) = true := by decide +kernel
lemma s55 : SubRefuteFrom 187478016 INP_ALL 5 := pS cs55 ball_nil os55
abbrev Ls56 := [(184595136,7),(187433664,7),(187478016,6)]
abbrev Is56 := mI 187478720 52990464 Ls56 (inpA 4079)
abbrev fs56 (k : ℕ) (s : St) := !noptF 187478720 52990464 134488256 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs56 := mkR 0x7ffffffff 0x20820 0x22861 8 Is56
lemma cs56 : cS 187478720 52990464 134488256 0x7ffffffff 0x20820 0x22861 8 Ls56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os56 : rs56.all (fs56 8) = true := by decide +kernel
lemma s55_a4079 : SR 187478016 4079 5 := mS (by decide +kernel) s55
lemma s56 : SR 187478720 4079 8 := pS cs56 (bc s53 (bc s54 (bc s55_a4079 ball_nil))) os56
abbrev Ls57 := [(187433664,7)]
abbrev Is57 := mI 732695232 52953600 Ls57 (inpA 4079)
abbrev fs57 (k : ℕ) (s : St) := !noptF 732695232 52953600 679741632 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs57 := mkR 0x7ffffffff 0x20 0x20 7 Is57
lemma cs57 : cS 732695232 52953600 679741632 0x7ffffffff 0x20 0x20 7 Ls57 = true := by decide +kernel
lemma os57 : rs57.all (fs57 7) = true := by decide +kernel
lemma s57 : SR 732695232 4079 7 := pS cs57 (bc s54 ball_nil) os57
abbrev Is58 := mI 704817792 33718784 Lnil (inpA 4079)
abbrev fs58 (k : ℕ) (s : St) := !noptF 704817792 33718784 671099008 0xfffff 0 k s.ls s.pz s.ws
abbrev rs58 := mkR 0xfffff 0 0 6 Is58
lemma cs58 : cS 704817792 33718784 671099008 0xfffff 0 0 6 Lnil = true := by decide +kernel
lemma os58 : rs58.all (fs58 6) = true := by decide +kernel
lemma s58 : SR 704817792 4079 6 := pS cs58 ball_nil os58
lemma s59 : SubRefuteFrom 596520960 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(28,29),(27,29),(26,29),(24,25),(22,29),(21,24),(20,25),(18,25),(16,29),(15,24),(14,25),(12,25),(11,29),(10,24),(9,25),(8,29),(7,24),(6,25),(5,29),(4,24),(3,25),(2,24),(1,25)] (by decide +kernel) s22_a2445
lemma s45 : SubRefuteFrom 715825152 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(28,29),(26,29),(25,27),(24,25),(23,29),(22,23),(20,27),(19,25),(18,19),(16,23),(15,21),(14,15),(12,19),(11,23),(10,21),(9,19),(8,23),(7,21),(6,19),(5,23),(4,21),(3,19),(2,21),(1,19)] (by decide +kernel) s22_a2445
abbrev Ls60 := [(187478720,9),(732695232,8),(704817792,7),(596520960,6),(715825152,6)]
abbrev Is60 := mI 732871360 53121536 Ls60 (inpA 4079)
abbrev fs60 (k : ℕ) (s : St) := !noptF 732871360 53121536 679749824 0xffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs60 := mkR 0xffffffffffffffff 0x20820820 0x238e2860 9 Is60
lemma cs60 : cS 732871360 53121536 679749824 0xffffffffffffffff 0x20820820 0x238e2860 9 Ls60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os60 : rs60.all (fs60 9) = true := by decide +kernel
lemma s45_a4079 : SR 715825152 4079 5 := mS (by decide +kernel) s45
lemma s59_a4079 : SR 596520960 4079 5 := mS (by decide +kernel) s59
lemma s60 : SR 732871360 4079 9 := pS cs60 (bc s56 (bc s57 (bc s58 (bc s59_a4079 (bc s45_a4079 ball_nil))))) os60
abbrev Is61 := mI 45108338688 8592719872 Lnil (inpA 4087)
abbrev fs61 (k : ℕ) (s : St) := !noptF 45108338688 8592719872 36515618816 0xfffff 0 k s.ls s.pz s.ws
abbrev rs61 := mkR 0xfffff 0 0 5 Is61
lemma cs61 : cS 45108338688 8592719872 36515618816 0xfffff 0 0 5 Lnil = true := by decide +kernel
lemma os61 : rs61.all (fs61 5) = true := by decide +kernel
lemma s61 : SR 45108338688 4087 5 := pS cs61 ball_nil os61
abbrev Is62 := mI 53700403200 4915200 Lnil (inpA 4087)
abbrev fs62 (k : ℕ) (s : St) := !noptF 53700403200 4915200 53695488000 0xfffff 0 k s.ls s.pz s.ws
abbrev rs62 := mkR 0xfffff 0 0 5 Is62
lemma cs62 : cS 53700403200 4915200 53695488000 0xfffff 0 0 5 Lnil = true := by decide +kernel
lemma os62 : rs62.all (fs62 5) = true := by decide +kernel
lemma s62 : SR 53700403200 4087 5 := pS cs62 ball_nil os62
lemma s36 : SubRefuteFrom 852172800 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(28,29),(27,28),(26,29),(25,28),(24,25),(23,29),(21,23),(20,28),(19,25),(18,19),(16,23),(15,22),(14,16),(12,19),(11,23),(10,22),(9,19),(8,23),(7,22),(6,19),(5,23),(4,22),(3,19),(2,22),(1,19)] (by decide +kernel) s22_a2445
abbrev Is63 := mI 54539059200 38273024 Lnil (inpA 2039)
abbrev fs63 (k : ℕ) (s : St) := !noptF 54539059200 38273024 54500786176 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs63 := mkR 0x3ffff 0 0 4 Is63
lemma cs63 : cS 54539059200 38273024 54500786176 0x3ffff 0 0 4 Lnil = true := by decide +kernel
lemma os63 : rs63.all (fs63 4) = true := by decide +kernel
lemma s63 : SR 54539059200 2039 4 := pS cs63 ball_nil os63
lemma s63_a1200 : SR 54539059200 1200 4 := mS (by decide +kernel) s63
lemma s64 : SR 61083746304 2039 4 := tF (M' := 54539059200) (A' := (inpA 1200)) [(32,33),(31,33),(29,35),(28,34),(27,33),(26,33),(25,33),(20,21),(19,21)] (by decide +kernel) s63_a1200
abbrev Ls65 := [(63265308672,7),(45108338688,6),(53700403200,6),(715825152,6),(852172800,6),(54539059200,5),(61083746304,5),(45812809728,5)]
abbrev Is65 := mI 63265546240 8630534144 Ls65 (inpA 2039)
abbrev fs65 (k : ℕ) (s : St) := !noptF 63265546240 8630534144 54635012096 0xffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs65 := mkR 0xffffffffffffffff 0x820820820820 0x9249238e38e2 9 Is65
lemma cs65 : cS 63265546240 8630534144 54635012096 0xffffffffffffffff 0x820820820820 0x9249238e38e2 9 Ls65 = true := by decide +kernel
abbrev Hx2 : List St := (rs65.drop 0)
abbrev Cx2 : List St := (Hx2.flatMap (kidsL 63265546240 0xffffffffffffffff 0x820820820820 8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx2c_0 : (Cx2.take 27).all (fs65 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx2c_1 : (Cx2.drop 27).all (fs65 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx2 : Cx2.all (fs65 8) = true := all_first Cx2 (fs65 8) 27 jx2c_0 jx2c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx2 : Hx2.all (fun s => !isGoalW 8630534144 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex2 : Hx2.all (fs65 9) = true := expand_refute 63265546240 8630534144 54635012096 0xffffffffffffffff 0x820820820820 6 Hx2 gx2 hx2
lemma os65 : rs65.all (fs65 9) = true := ex2
lemma s7_a2039 : SR 45812809728 2039 4 := mS (by decide +kernel) s7
lemma s36_a2039 : SR 852172800 2039 5 := mS (by decide +kernel) s36
lemma s45_a2039 : SR 715825152 2039 5 := mS (by decide +kernel) s45
lemma s62_a2039 : SR 53700403200 2039 5 := mS (by decide +kernel) s62
lemma s61_a2039 : SR 45108338688 2039 5 := mS (by decide +kernel) s61
lemma s10_a2039 : SR 63265308672 2039 6 := mS (by decide +kernel) s10
lemma s65 : SR 63265546240 2039 9 := pS cs65 (bc s10_a2039 (bc s61_a2039 (bc s62_a2039 (bc s45_a2039 (bc s36_a2039 (bc s63 (bc s64 (bc s7_a2039 ball_nil)))))))) os65
abbrev Ls66 := [(63265546240,10)]
abbrev Is66 := mI 63265549952 8630535680 Ls66 (inpA 2039)
abbrev fs66 (k : ℕ) (s : St) := !noptF 63265549952 8630535680 54635014272 0xfffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs66 := mkR 0xfffffffffffffffffffffffff 0x20 0x20 10 Is66
lemma cs66 : cS 63265549952 8630535680 54635014272 0xfffffffffffffffffffffffff 0x20 0x20 10 Ls66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os66 : rs66.all (fs66 10) = true := by decide +kernel
lemma s66 : SR 63265549952 2039 10 := pS cs66 (bc s65 ball_nil) os66
lemma s320 : SR 11995754496 3583 6 := tF (M' := 184595136) (A' := (inpA 710)) [(32,33),(30,33),(29,30),(28,31),(26,33),(25,33),(23,30),(22,31),(21,25),(20,30),(19,31),(18,25),(17,30),(16,31),(15,24),(14,25),(13,30),(11,13),(10,31),(9,25),(8,13),(7,31),(6,13)] (by decide +kernel) s53_a710
lemma s321 : SR 11998593024 3583 6 := tF (M' := 184595136) (A' := (inpA 710)) [(32,33),(31,33),(30,33),(29,31),(28,30),(26,33),(25,33),(24,25),(23,31),(22,30),(21,25),(20,24),(19,31),(18,19),(17,18),(16,30),(15,25),(14,24),(13,31),(12,19),(11,18),(10,30),(9,24),(8,18),(7,30),(6,18)] (by decide +kernel) s53_a710
abbrev Ls322 := [(11995754496,7),(11998593024,7),(187478016,6)]
abbrev Is322 := mI 11998638080 8642924544 Ls322 (inpA 3583)
abbrev fs322 (k : ℕ) (s : St) := !noptF 11998638080 8642924544 3355713536 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs322 := mkR 0x7ffffffff 0x20820 0x22861 8 Is322
lemma cs322 : cS 11998638080 8642924544 3355713536 0x7ffffffff 0x20820 0x22861 8 Ls322 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os322 : rs322.all (fs322 8) = true := by decide +kernel
lemma s55_a3583 : SR 187478016 3583 5 := mS (by decide +kernel) s55
lemma s322 : SR 11998638080 3583 8 := pS cs322 (bc s320 (bc s321 (bc s55_a3583 ball_nil))) os322
lemma s322_a252 : SR 11998638080 252 8 := mS (by decide +kernel) s322
lemma s70 : SR 721596459 4091 8 := tF (M' := 11998638080) (A' := (inpA 252)) [(32,33),(30,32),(29,32),(28,31),(26,30),(25,28),(24,25),(23,28),(22,26),(21,24),(20,23),(18,27),(17,22),(16,21),(15,24),(14,20),(13,18),(12,24),(11,19),(10,18),(9,16),(8,14),(7,11),(6,10),(5,9),(4,8),(3,7),(2,6),(1,4),(0,2)] (by decide +kernel) s322_a252
lemma s78 : SR 906194358 2047 8 := tF (M' := 16361717775) (A' := (inpA 985)) [(31,32),(30,33),(29,33),(28,32),(27,30),(26,31),(25,28),(24,25),(23,31),(22,30),(21,22),(19,26),(18,26),(17,27),(16,24),(15,23),(14,22),(13,21),(12,20),(11,19),(10,18),(9,15),(8,12),(7,9),(5,16),(4,28),(3,16),(2,10),(1,4),(0,28)] (by decide +kernel) s461_a985
abbrev Ls79 := [(906194358,9)]
abbrev Is79 := mI 1056698302 40617502 Ls79 (inpA 2045)
abbrev fs79 (k : ℕ) (s : St) := !noptF 1056698302 40617502 1016080800 0x3ffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs79 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x20 0x21 10 Is79
lemma cs79 : cS 1056698302 40617502 1016080800 0x3ffffffffffffffffffffffffffffffffffffff 0x20 0x21 10 Ls79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os79 : rs79.all (fs79 10) = true := by decide +kernel
lemma s78_a2045 : SR 906194358 2045 8 := mS (by decide +kernel) s78
lemma s79 : SR 1056698302 2045 10 := pS cs79 (bc s78_a2045 ball_nil) os79
lemma s80 : SubRefuteFrom 318846144 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(27,28),(26,28),(24,28),(23,24),(22,25),(21,28),(20,25),(19,28),(17,25),(16,17),(14,24),(13,28),(12,14),(10,13),(9,13),(8,13),(7,12),(6,16),(5,13),(4,12),(3,16),(2,12),(1,16)] (by decide +kernel) s22_a2445
lemma s81 : SubRefuteFrom 323749056 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(27,28),(26,28),(24,28),(23,24),(22,24),(21,25),(20,28),(19,28),(18,28),(17,24),(16,25),(15,28),(14,25),(13,28),(10,18),(9,18),(8,18),(7,19),(6,22),(5,18),(4,19),(3,22),(2,19),(1,22)] (by decide +kernel) s22_a2445
abbrev Ls82 := [(318846144,6),(323749056,6)]
abbrev Is82 := mI 323826880 55120896 Ls82 (inpA 4093)
abbrev fs82 (k : ℕ) (s : St) := !noptF 323826880 55120896 268705984 0x7ffffffff 0x820 k s.ls s.pz s.ws
abbrev rs82 := mkR 0x7ffffffff 0x820 0x861 7 Is82
lemma cs82 : cS 323826880 55120896 268705984 0x7ffffffff 0x820 0x861 7 Ls82 = true := by decide +kernel
lemma os82 : rs82.all (fs82 7) = true := by decide +kernel
lemma s81_a4093 : SR 323749056 4093 5 := mS (by decide +kernel) s81
lemma s80_a4093 : SR 318846144 4093 5 := mS (by decide +kernel) s80
lemma s82 : SR 323826880 4093 7 := pS cs82 (bc s80_a4093 (bc s81_a4093 ball_nil)) os82
lemma s82_a1244 : SR 323826880 1244 7 := mS (by decide +kernel) s82
lemma s457 : SR 11998638080 4063 7 := tF (M' := 323826880) (A' := (inpA 1244)) [(32,33),(31,33),(30,31),(29,30),(28,33),(27,33),(26,31),(23,30),(22,33),(21,33),(20,31),(17,30),(16,33),(15,33),(14,31),(11,30),(10,33),(9,31),(8,30),(7,31),(6,30)] (by decide +kernel) s82_a1244
lemma s132 : SubRefuteFrom 38177484800 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(32,33),(29,31),(28,32),(27,28),(26,28),(23,30),(22,27),(20,26),(19,24),(17,22),(16,21),(15,20),(14,16),(13,15),(12,14)] (by decide +kernel) s130_a2808
abbrev Ls458 := [(11998638080,8),(46903590912,7),(38177484800,7),(45801971712,6)]
abbrev Is458 := mI 46903767040 8643055616 Ls458 (inpA 4063)
abbrev fs458 (k : ℕ) (s : St) := !noptF 46903767040 8643055616 38260711424 0xffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs458 := mkR 0xffffffffffffffff 0x820820 0x8a1860 8 Is458
lemma cs458 : cS 46903767040 8643055616 38260711424 0xffffffffffffffff 0x820820 0x8a1860 8 Ls458 = true := by decide +kernel
lemma os458 : rs458.all (fs458 8) = true := by decide +kernel
lemma s42_a4063 : SR 45801971712 4063 5 := mS (by decide +kernel) s42
lemma s132_a4063 : SR 38177484800 4063 6 := mS (by decide +kernel) s132
lemma s130_a4063 : SR 46903590912 4063 6 := mS (by decide +kernel) s130
lemma s458 : SR 46903767040 4063 8 := pS cs458 (bc s457 (bc s130_a4063 (bc s132_a4063 (bc s42_a4063 ball_nil)))) os458
lemma s458_a2780 : SR 46903767040 2780 8 := mS (by decide +kernel) s458
lemma s88 : SR 869219520 4093 8 := tF (M' := 46903767040) (A' := (inpA 2780)) [(34,35),(33,34),(32,34),(31,33),(30,32),(28,33),(27,28),(26,32),(22,31),(21,22),(20,30),(16,27),(15,16),(14,26),(11,21),(10,20),(9,15),(8,14),(7,9),(6,8)] (by decide +kernel) s458_a2780
lemma s91 : SR 187478720 4093 7 := tF (M' := 323826880) (A' := (inpA 1244)) [(27,28),(21,22),(15,16),(9,10)] (by decide +kernel) s82_a1244
lemma s89 : SubRefuteFrom 184595136 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(26,27),(24,27),(23,24),(22,25),(21,27),(20,25),(19,27),(17,25),(16,17),(15,16),(14,24),(13,27),(12,14),(9,13),(8,13),(7,12),(6,15),(5,13),(4,12),(3,15),(2,12),(1,15)] (by decide +kernel) s22_a2445
lemma s23_a3213 : SR 13312050 3213 4 := mS (by decide +kernel) s23
lemma s92 : SubRefuteFrom 419534400 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(26,28),(25,27),(24,27),(23,28),(22,24),(21,27),(20,27),(19,27),(17,24),(16,17),(15,17),(13,15),(12,13),(10,27),(9,15),(8,27),(7,15),(6,9),(5,27),(4,15),(3,9),(2,9),(1,9)] (by decide +kernel) s23_a3213
abbrev Is93 := mI 436315776 33654272 Lnil INP_ALL
abbrev fs93 (k : ℕ) (s : St) := !noptF 436315776 33654272 402661504 0xfffff 0 k s.ls s.pz s.ws
abbrev rs93 := mkR 0xfffff 0 0 3 Is93
lemma cs93 : cS 436315776 33654272 402661504 0xfffff 0 0 3 Lnil = true := by decide +kernel
lemma os93 : rs93.all (fs93 3) = true := by decide +kernel
lemma s93 : SubRefuteFrom 436315776 INP_ALL 3 := pS cs93 ball_nil os93
abbrev Ls94 := [(184595136,6),(318846144,6),(419534400,5),(436315776,4)]
abbrev Is94 := mI 453097152 50435584 Ls94 INP_ALL
abbrev fs94 (k : ℕ) (s : St) := !noptF 453097152 50435584 402661568 0x7ffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs94 := mkR 0x7ffffffff 0x820820 0x8a1820 6 Is94
lemma cs94 : cS 453097152 50435584 402661568 0x7ffffffff 0x820820 0x8a1820 6 Ls94 = true := by decide +kernel
lemma os94 : rs94.all (fs94 6) = true := by decide +kernel
lemma s94 : SubRefuteFrom 453097152 INP_ALL 6 := pS cs94 (bc s89 (bc s80 (bc s92 (bc s93 ball_nil)))) os94
lemma s94_a1750 : SR 453097152 1750 6 := mS (by decide +kernel) s94
lemma s97 : SubRefuteFrom 460064448 INP_ALL 6 := tF (M' := 453097152) (A' := (inpA 1750)) [(24,25),(20,22),(19,21),(18,19),(17,18),(16,22),(15,21),(14,19),(13,18),(12,19),(6,7)] (by decide +kernel) s94_a1750
lemma s95 : SubRefuteFrom 443025024 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(26,28),(25,27),(24,25),(23,28),(21,25),(20,27),(19,27),(18,21),(17,25),(16,19),(15,21),(14,21),(13,21),(10,27),(8,27),(7,21),(6,9),(5,27),(4,21),(3,9),(2,9),(1,9)] (by decide +kernel) s23_a3213
lemma s93_a1686 : SR 436315776 1686 3 := mS (by decide +kernel) s93
lemma s96 : SubRefuteFrom 425985600 INP_ALL 3 := tF (M' := 436315776) (A' := (inpA 1686)) [(24,25),(21,22),(20,21),(19,22),(18,21),(17,18),(16,22),(15,21),(14,18),(13,18),(6,7)] (by decide +kernel) s93_a1686
abbrev Ls98 := [(187478720,8),(323826880,8),(453097152,7),(460064448,7),(419534400,5),(443025024,5),(425985600,4),(436315776,4)]
abbrev Is98 := mI 460175040 57251328 Ls98 (inpA 4093)
abbrev fs98 (k : ℕ) (s : St) := !noptF 460175040 57251328 402923712 0xfffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs98 := mkR 0xfffffffffffffff 0x820820820820 0x9248e3861820 8 Is98
lemma cs98 : cS 460175040 57251328 402923712 0xfffffffffffffff 0x820820820820 0x9248e3861820 8 Ls98 = true := by decide +kernel
lemma os98 : rs98.all (fs98 8) = true := by decide +kernel
lemma s93_a4093 : SR 436315776 4093 3 := mS (by decide +kernel) s93
lemma s96_a4093 : SR 425985600 4093 3 := mS (by decide +kernel) s96
lemma s95_a4093 : SR 443025024 4093 4 := mS (by decide +kernel) s95
lemma s92_a4093 : SR 419534400 4093 4 := mS (by decide +kernel) s92
lemma s97_a4093 : SR 460064448 4093 6 := mS (by decide +kernel) s97
lemma s94_a4093 : SR 453097152 4093 6 := mS (by decide +kernel) s94
lemma s98 : SR 460175040 4093 8 := pS cs98 (bc s91 (bc s82 (bc s94_a4093 (bc s97_a4093 (bc s92_a4093 (bc s95_a4093 (bc s96_a4093 (bc s93_a4093 ball_nil)))))))) os98
abbrev Ls99 := [(869219520,9),(460175040,9)]
abbrev Is99 := mI 1005567739 57382426 Ls99 (inpA 4093)
abbrev fs99 (k : ℕ) (s : St) := !noptF 1005567739 57382426 948185313 0x3ffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs99 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x820 0x861 10 Is99
lemma cs99 : cS 1005567739 57382426 948185313 0x3ffffffffffffffffffffffffffffffffffffff 0x820 0x861 10 Ls99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os99 : rs99.all (fs99 10) = true := by decide +kernel
lemma s99 : SR 1005567739 4093 10 := pS cs99 (bc s88 (bc s98 ball_nil)) os99
abbrev Ls100 := [(63250341946,9),(906194358,9)]
abbrev Is100 := mI 67612438462 8623736350 Ls100 (inpA 2047)
abbrev fs100 (k : ℕ) (s : St) := !noptF 67612438462 8623736350 58988702112 0xfffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs100 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x861 10 Is100
lemma cs100 : cS 67612438462 8623736350 58988702112 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x861 10 Ls100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os100 : rs100.all (fs100 10) = true := by decide +kernel
lemma s100 : SR 67612438462 2047 10 := pS cs100 (bc s44 (bc s78 ball_nil)) os100
lemma s109 : SR 391906775 4093 8 := tF (M' := 16361717775) (A' := (inpA 985)) [(30,33),(29,33),(28,32),(27,28),(23,31),(22,30),(21,22),(17,29),(16,27),(15,23),(14,21),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,11),(6,9),(3,4)] (by decide +kernel) s461_a985
lemma s111 : SubRefuteFrom 855641331 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(33,34),(32,34),(30,31),(28,33),(27,28),(26,32),(23,30),(22,31),(21,30),(20,30),(19,27),(18,26),(17,27),(16,26),(15,23),(14,22),(13,21),(12,20),(11,19),(10,18),(9,17),(8,16),(7,15),(6,14),(5,13),(4,12),(3,9),(2,8),(1,3),(0,2)] (by decide +kernel) s130_a2808
lemma s85 : SubRefuteFrom 869010624 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(33,34),(32,34),(31,33),(30,32),(28,33),(27,28),(26,32),(22,31),(21,22),(20,30),(17,27),(16,26),(15,21),(14,20),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,9),(6,8)] (by decide +kernel) s130_a2808
lemma s106 : SR 119275975 4093 6 := tF (M' := 50163875886) (A' := (inpA 945)) [(34,35),(32,33),(30,34),(29,30),(28,33),(27,32),(26,31),(25,32),(24,32),(23,31),(22,30),(21,29),(20,28),(19,27),(18,23),(17,22),(16,21),(15,17),(14,16),(13,15),(12,14),(11,13),(10,12),(9,11),(8,10),(7,9),(6,7),(5,7),(3,25),(2,19),(1,25),(0,3)] (by decide +kernel) s3_a945
lemma s112 : SubRefuteFrom 9963942 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(34,35),(33,34),(32,33),(31,33),(30,33),(28,32),(27,31),(24,30),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,22),(16,21),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,10),(7,9)] (by decide +kernel) s1_a2481
abbrev Ls113 := [(391906775,9),(855641331,7),(869010624,7),(119275975,7),(9963942,4)]
abbrev Is113 := mI 937168375 55051286 Ls113 (inpA 4093)
abbrev fs113 (k : ℕ) (s : St) := !noptF 937168375 55051286 882117089 0xffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs113 := mkR 0xffffffffffffffffffffffff 0x20820820 0x258a28a0 9 Is113
lemma cs113 : cS 937168375 55051286 882117089 0xffffffffffffffffffffffff 0x20820820 0x258a28a0 9 Ls113 = true := by decide +kernel
abbrev Hx3 : List St := (rs113.drop 0)
abbrev Cx3 : List St := (Hx3.flatMap (kidsL 937168375 0xffffffffffffffffffffffff 0x20820820 8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx3 : Cx3.all (fs113 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx3 : Hx3.all (fun s => !isGoalW 55051286 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex3 : Hx3.all (fs113 9) = true := expand_refute 937168375 55051286 882117089 0xffffffffffffffffffffffff 0x20820820 6 Hx3 gx3 hx3
lemma os113 : rs113.all (fs113 9) = true := ex3
lemma s112_a4093 : SR 9963942 4093 3 := mS (by decide +kernel) s112
lemma s85_a4093 : SR 869010624 4093 6 := mS (by decide +kernel) s85
lemma s111_a4093 : SR 855641331 4093 6 := mS (by decide +kernel) s111
lemma s113 : SR 937168375 4093 9 := pS cs113 (bc s109 (bc s111_a4093 (bc s85_a4093 (bc s106 (bc s112_a4093 ball_nil))))) os113
abbrev Ls114 := [(937168375,10)]
abbrev Is114 := mI 59992968695 55051286 Ls114 (inpA 4093)
abbrev fs114 (k : ℕ) (s : St) := !noptF 59992968695 55051286 59937917409 0xffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs114 := mkR 0xffffffffffffffffffffffffffffffffff 0x20 0x20 10 Is114
lemma cs114 : cS 59992968695 55051286 59937917409 0xffffffffffffffffffffffffffffffffff 0x20 0x20 10 Ls114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os114 : rs114.all (fs114 10) = true := by decide +kernel
lemma s114 : SR 59992968695 4093 10 := pS cs114 (bc s113 ball_nil) os114
lemma s115 : SubRefuteFrom 27269529600 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(30,31),(28,29),(24,25),(20,22),(19,21),(18,21),(17,22),(16,18),(15,21),(14,18),(13,18)] (by decide +kernel) s42_a2740
abbrev Ls116 := [(27269529600,6)]
abbrev Is116 := mI 27269632000 8613105664 Ls116 INP_ALL
abbrev fs116 (k : ℕ) (s : St) := !noptF 27269632000 8613105664 18656526336 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs116 := mkR 0x7ffffffff 0x20 0x20 6 Is116
lemma cs116 : cS 27269632000 8613105664 18656526336 0x7ffffffff 0x20 0x20 6 Ls116 = true := by decide +kernel
lemma os116 : rs116.all (fs116 6) = true := by decide +kernel
lemma s116 : SubRefuteFrom 27269632000 INP_ALL 6 := pS cs116 (bc s115 ball_nil) os116
lemma s116_a1660 : SR 27269632000 1660 6 := mS (by decide +kernel) s116
lemma s118 : SubRefuteFrom 28360417280 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(30,31),(24,25),(18,19),(16,22),(15,21),(13,19),(12,19)] (by decide +kernel) s116_a1660
lemma s55_a732 : SR 187478016 732 5 := mS (by decide +kernel) s55
lemma s119 : SubRefuteFrom 323825664 INP_ALL 5 := tF (M' := 187478016) (A' := (inpA 732)) [(27,28),(21,22),(15,16)] (by decide +kernel) s55_a732
lemma s120 : SubRefuteFrom 20406153216 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(32,33),(31,34),(30,32),(29,30),(28,29),(27,28),(26,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,21),(18,20),(16,34),(15,34),(14,34),(13,16),(12,22),(11,34),(10,16),(9,22),(8,34),(7,16),(6,22),(5,34),(4,16),(3,22),(2,16),(1,16)] (by decide +kernel) s0_a2737
lemma s121 : SubRefuteFrom 20719939584 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(32,33),(30,32),(29,31),(28,29),(26,27),(24,26),(16,30),(15,30),(14,30),(13,24),(11,30),(10,24),(9,12),(8,30),(7,24),(6,12),(5,30),(4,24),(3,12),(2,24),(1,24)] (by decide +kernel) s0_a2737
lemma s122 : SubRefuteFrom 20724842496 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(32,33),(31,32),(30,32),(29,30),(28,29),(26,27),(25,26),(24,26),(22,31),(21,31),(20,31),(19,25),(18,19),(17,31),(16,25),(15,19),(14,31),(13,25),(12,19),(11,31),(10,25),(9,19),(8,31),(7,25),(6,19),(5,31),(4,25),(3,19),(2,25),(1,25)] (by decide +kernel) s0_a2737
abbrev Ls123 := [(323825664,6),(20406153216,5),(20719939584,5),(20724842496,5)]
abbrev Is123 := mI 20724920320 55119872 Ls123 INP_ALL
abbrev fs123 (k : ℕ) (s : St) := !noptF 20724920320 55119872 20669800448 0xfffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs123 := mkR 0xfffffffff 0x820820 0x861860 6 Is123
lemma cs123 : cS 20724920320 55119872 20669800448 0xfffffffff 0x820820 0x861860 6 Ls123 = true := by decide +kernel
lemma os123 : rs123.all (fs123 6) = true := by decide +kernel
lemma s123 : SubRefuteFrom 20724920320 INP_ALL 6 := pS cs123 (bc s119 (bc s120 (bc s121 (bc s122 ball_nil)))) os123
lemma s124 : SubRefuteFrom 11995754496 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(32,33),(31,33),(29,31),(28,33),(26,30),(25,33),(23,31),(22,25),(21,27),(20,30),(19,33),(18,24),(17,25),(16,27),(14,24),(13,27),(12,15),(11,13),(10,12),(9,15),(8,13),(7,12),(6,15),(5,13),(4,12),(3,15),(2,12),(1,15)] (by decide +kernel) s22_a2445
lemma s117 : SubRefuteFrom 28353601536 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(28,29),(16,17)] (by decide +kernel) s42_a2740
lemma s126 : SubRefuteFrom 426086400 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(26,28),(25,27),(23,28),(22,24),(21,24),(20,27),(19,22),(17,24),(16,21),(15,27),(14,15),(13,18),(12,21),(11,27),(10,15),(9,21),(8,27),(7,15),(6,21),(5,27),(4,15),(3,21),(2,21),(1,21)] (by decide +kernel) s23_a3213
lemma s127 : SubRefuteFrom 443129856 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(26,28),(24,27),(23,28),(21,25),(20,21),(18,27),(17,25),(16,19),(15,27),(14,21),(12,15),(11,27),(10,21),(9,15),(8,27),(7,21),(6,15),(5,27),(4,21),(3,15),(2,15),(1,15)] (by decide +kernel) s23_a3213
abbrev Ls128 := [(27269632000,7),(28360417280,7),(20724920320,7),(11995754496,6),(11998593024,6),(187478016,6),(323825664,6),(27269529600,6),(28353601536,6),(20406153216,5),(426086400,5),(443129856,5)]
abbrev Is128 := mI 29451202560 8647184384 Ls128 INP_ALL
abbrev fs128 (k : ℕ) (s : St) := !noptF 29451202560 8647184384 20804018176 0x7fffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev rs128 := mkR 0x7fffffffffffffff 0x820820820820820820 0x8e38e28a28a28a1861 8 Is128
lemma cs128 : cS 29451202560 8647184384 20804018176 0x7fffffffffffffff 0x820820820820820820 0x8e38e28a28a28a1861 8 Ls128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os128 : rs128.all (fs128 8) = true := by decide +kernel
lemma s128 : SubRefuteFrom 29451202560 INP_ALL 8 := pS cs128 (bc s116 (bc s118 (bc s123 (bc s124 (bc s125 (bc s55 (bc s119 (bc s115 (bc s117 (bc s120 (bc s126 (bc s127 ball_nil)))))))))))) os128
lemma s128_a1788 : SR 29451202560 1788 8 := mS (by decide +kernel) s128
lemma s361 : SubRefuteFrom 16357847055 INP_ALL 8 := tF (M' := 29451202560) (A' := (inpA 1788)) [(32,34),(30,31),(26,28),(24,25),(20,22),(19,21),(17,21),(16,18),(15,19),(14,20),(13,16),(12,17),(11,19),(10,18),(9,17),(8,16),(7,11),(6,10),(5,9),(4,8),(3,7),(2,6),(1,5),(0,4)] (by decide +kernel) s128_a1788
lemma s159 : SubRefuteFrom 46892318763 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(22,23),(21,22),(20,22),(19,20),(17,21),(16,20),(15,19),(14,18),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,11),(6,10),(5,9),(4,8),(3,7),(2,6),(1,4),(0,2)] (by decide +kernel) s130_a2808
lemma s161 : SubRefuteFrom 38168309795 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(32,33),(30,32),(29,31),(28,32),(27,28),(26,28),(24,26),(23,30),(22,27),(20,26),(19,24),(18,21),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,16),(10,15),(9,14),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3),(0,2)] (by decide +kernel) s130_a2808
lemma s41 : SubRefuteFrom 704815146 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(28,29),(26,29),(25,27),(24,25),(23,29),(22,27),(21,25),(20,27),(19,25),(14,15),(2,3)] (by decide +kernel) s22_a2445
abbrev Ls492 := [(16357847055,9),(46892318763,7),(38168309795,7),(704815146,6),(14176747533,6),(45801971712,6)]
abbrev Is492 := mI 51254587439 8640450574 Ls492 INP_ALL
abbrev fs492 (k : ℕ) (s : St) := !noptF 51254587439 8640450574 42614136865 0xfffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs492 := mkR 0xfffffffffffffffffffffffff 0x820820820 0x8e38e28a0 9 Is492
lemma cs492 : cS 51254587439 8640450574 42614136865 0xfffffffffffffffffffffffff 0x820820820 0x8e38e28a0 9 Ls492 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os492 : rs492.all (fs492 9) = true := by decide +kernel
lemma s492 : SubRefuteFrom 51254587439 INP_ALL 9 := pS cs492 (bc s361 (bc s159 (bc s161 (bc s41 (bc s188 (bc s42 ball_nil)))))) os492
lemma s492_a3061 : SR 51254587439 3061 9 := mS (by decide +kernel) s492
lemma s133 : SubRefuteFrom 64356331520 INP_ALL 9 := tF (M' := 51254587439) (A' := (inpA 3061)) [(32,34),(26,28),(20,23),(19,21),(18,21),(16,22),(14,16),(11,19),(10,23),(9,18),(8,21),(7,22),(6,19),(5,23),(4,18),(3,21),(2,22),(1,19),(0,18)] (by decide +kernel) s492_a3061
lemma s135 : SubRefuteFrom 28360312448 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(30,31),(24,25),(21,22),(19,22),(18,22),(16,22),(15,21),(14,16),(13,15),(12,19),(11,14),(10,13),(9,12),(8,11),(7,8)] (by decide +kernel) s116_a1660
lemma s136 : SubRefuteFrom 27262977600 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(30,31),(28,29),(24,25),(16,17),(14,16),(13,14),(12,15),(11,14),(10,13),(9,12),(8,11),(7,8),(6,7)] (by decide +kernel) s42_a2740
lemma s134 : SubRefuteFrom 28353496704 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(28,29),(16,17),(14,16),(13,14),(12,15),(11,14),(10,13),(9,12),(8,11),(7,8)] (by decide +kernel) s42_a2740
abbrev Is137 := mI 11995710144 8640266752 Lnil INP_ALL
abbrev fs137 (k : ℕ) (s : St) := !noptF 11995710144 8640266752 3355443392 0xfffff 0 k s.ls s.pz s.ws
abbrev rs137 := mkR 0xfffff 0 0 3 Is137
lemma cs137 : cS 11995710144 8640266752 3355443392 0xfffff 0 0 3 Lnil = true := by decide +kernel
lemma os137 : rs137.all (fs137 3) = true := by decide +kernel
lemma s137 : SubRefuteFrom 11995710144 INP_ALL 3 := pS cs137 ball_nil os137
abbrev Ls138 := [(27262977600,6),(28353496704,6),(11995710144,4)]
abbrev Is138 := mI 29444015808 8640267776 Ls138 INP_ALL
abbrev fs138 (k : ℕ) (s : St) := !noptF 29444015808 8640267776 20803748032 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs138 := mkR 0x7ffffffff 0x20820 0x22820 6 Is138
lemma cs138 : cS 29444015808 8640267776 20803748032 0x7ffffffff 0x20820 0x22820 6 Ls138 = true := by decide +kernel
lemma os138 : rs138.all (fs138 6) = true := by decide +kernel
lemma s138 : SubRefuteFrom 29444015808 INP_ALL 6 := pS cs138 (bc s136 (bc s134 (bc s137 ball_nil))) os138
lemma s140 : SubRefuteFrom 20724843712 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(32,33),(31,34),(30,31),(29,34),(28,32),(27,28),(26,29),(25,27),(24,25),(23,31),(22,27),(21,25),(20,26),(18,20),(17,23),(16,21),(15,20),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,9),(6,8)] (by decide +kernel) s130_a2808
lemma s90 : SubRefuteFrom 187433664 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(26,27),(25,27),(24,27),(23,25),(22,24),(21,25),(20,27),(19,27),(18,27),(17,24),(16,25),(15,27),(14,25),(13,27),(9,18),(8,18),(7,19),(6,21),(5,18),(4,19),(3,21),(2,19),(1,21)] (by decide +kernel) s22_a2445
lemma s139 : SubRefuteFrom 20406076608 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(34,35),(32,34),(31,34),(30,32),(28,29),(27,28),(26,27),(25,26),(24,27),(23,26),(22,25),(21,24),(20,23),(19,21),(18,20),(10,18),(9,18),(8,18),(7,19),(6,22),(5,18),(4,19),(3,22),(2,19),(1,22)] (by decide +kernel) s1_a2481
abbrev Ls141 := [(28360312448,7),(460064448,7),(29444015808,7),(20724843712,7),(187433664,6),(11998593024,6),(27262977600,6),(27269529600,6),(28353496704,6),(443025024,5),(425985600,4),(11995710144,4),(20406076608,4)]
abbrev Is141 := mI 29451093696 8647083520 Ls141 INP_ALL
abbrev fs141 (k : ℕ) (s : St) := !noptF 29451093696 8647083520 20804010176 0xffffffffffffffff 0x20820820820820820820 k s.ls s.pz s.ws
abbrev rs141 := mkR 0xffffffffffffffff 0x20820820820820820820 0x249248e28a28a2861861 8 Is141
lemma cs141 : cS 29451093696 8647083520 20804010176 0xffffffffffffffff 0x20820820820820820820 0x249248e28a28a2861861 8 Ls141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os141 : rs141.all (fs141 8) = true := by decide +kernel
lemma s141 : SubRefuteFrom 29451093696 INP_ALL 8 := pS cs141 (bc s135 (bc s97 (bc s138 (bc s140 (bc s90 (bc s125 (bc s136 (bc s115 (bc s134 (bc s95 (bc s96 (bc s137 (bc s139 ball_nil))))))))))))) os141
lemma s77 : SubRefuteFrom 839068800 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(32,34),(31,33),(30,33),(28,32),(27,28),(26,31),(24,30),(23,27),(22,26),(21,24),(20,23),(19,22),(18,21),(16,20),(15,16),(14,19),(12,18),(11,15),(10,14),(9,12),(8,9),(7,8)] (by decide +kernel) s42_a2740
abbrev Ls142 := [(839068800,6),(28353496704,6),(45801971712,6)]
abbrev Is142 := mI 63250345600 8623719936 Ls142 INP_ALL
abbrev fs142 (k : ℕ) (s : St) := !noptF 63250345600 8623719936 54626625664 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs142 := mkR 0x7fffffffffffffff 0x20820 0x21861 7 Is142
lemma cs142 : cS 63250345600 8623719936 54626625664 0x7fffffffffffffff 0x20820 0x21861 7 Ls142 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os142 : rs142.all (fs142 7) = true := by decide +kernel
lemma s142 : SubRefuteFrom 63250345600 INP_ALL 7 := pS cs142 (bc s77 (bc s134 (bc s42 ball_nil))) os142
lemma s143 : SubRefuteFrom 704817792 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(32,34),(30,33),(28,32),(26,31),(24,30),(23,28),(22,26),(21,24),(20,23),(19,22),(18,21),(16,20),(14,19),(12,18),(11,16),(10,14),(9,12),(8,10),(7,8)] (by decide +kernel) s42_a2740
abbrev Ls144 := [(184595136,6),(704817792,6)]
abbrev Is144 := mI 721599168 50500096 Ls144 INP_ALL
abbrev fs144 (k : ℕ) (s : St) := !noptF 721599168 50500096 671099072 0xfffffffff 0x820 k s.ls s.pz s.ws
abbrev rs144 := mkR 0xfffffffff 0x820 0x820 6 Is144
lemma cs144 : cS 721599168 50500096 671099072 0xfffffffff 0x820 0x820 6 Ls144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os144 : rs144.all (fs144 6) = true := by decide +kernel
lemma s144 : SubRefuteFrom 721599168 INP_ALL 6 := pS cs144 (bc s89 (bc s143 ball_nil)) os144
lemma s144_a2774 : SR 721599168 2774 6 := mS (by decide +kernel) s144
lemma s145 : SubRefuteFrom 852176000 INP_ALL 6 := tF (M' := 721599168) (A' := (inpA 2774)) [(27,28),(23,24),(22,23),(21,23),(20,23),(19,22),(18,23),(17,23),(16,22),(15,16),(14,17),(13,28),(12,22),(10,23),(9,17),(8,23),(7,29),(6,23)] (by decide +kernel) s144_a2774
abbrev Ls146 := [(64356331520,10),(29451093696,9),(63250345600,8),(721599168,7),(852176000,7)]
abbrev Is146 := mI 64356335296 8647316992 Ls146 INP_ALL
abbrev fs146 (k : ℕ) (s : St) := !noptF 64356335296 8647316992 55709018304 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs146 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e2860 10 Is146
lemma cs146 : cS 64356335296 8647316992 55709018304 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e2860 10 Ls146 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os146 : rs146.all (fs146 10) = true := by decide +kernel
lemma s146 : SubRefuteFrom 64356335296 INP_ALL 10 := pS cs146 (bc s133 (bc s141 (bc s142 (bc s144 (bc s145 ball_nil))))) os146
lemma s146_a3838 : SR 64356335296 3838 10 := mS (by decide +kernel) s146
lemma s171 : SubRefuteFrom 64340868859 INP_ALL 10 := tF (M' := 64356335296) (A' := (inpA 3838)) [(21,22),(20,23),(19,21),(18,22),(14,22),(8,21),(5,20),(4,19),(3,18),(2,14),(1,8),(0,2)] (by decide +kernel) s146_a3838
lemma s50_a2989 : SR 49404370990 2989 7 := mS (by decide +kernel) s50
lemma s174 : SubRefuteFrom 12250030 INP_ALL 7 := tF (M' := 49404370990) (A' := (inpA 2989)) [(34,35),(31,34),(30,34),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(22,27),(18,26),(16,25),(12,24),(11,22),(10,18),(9,16),(8,12),(7,10)] (by decide +kernel) s50_a2989
lemma s176 : SubRefuteFrom 14380470 INP_ALL 7 := tF (M' := 49404370990) (A' := (inpA 2989)) [(34,35),(33,34),(31,33),(30,34),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(22,27),(21,22),(18,26),(16,25),(15,16),(12,24),(11,21),(10,18),(9,15),(8,12),(7,9),(3,4)] (by decide +kernel) s50_a2989
abbrev Ls177 := [(57996435510,8),(12250030,8),(14380470,8),(49404370990,8)]
abbrev Is177 := mI 66588503998 8596997662 Ls177 INP_ALL
abbrev fs177 (k : ℕ) (s : St) := !noptF 66588503998 8596997662 57991506336 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs177 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 0x861861 9 Is177
lemma cs177 : cS 66588503998 8596997662 57991506336 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 0x861861 9 Ls177 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os177 : rs177.all (fs177 9) = true := by decide +kernel
lemma s177 : SubRefuteFrom 66588503998 INP_ALL 9 := pS cs177 (bc s29 (bc s174 (bc s176 (bc s50 ball_nil)))) os177
lemma s113_a3545 : SR 937168375 3545 9 := mS (by decide +kernel) s113
lemma s187 : SR 800852975 4093 9 := tF (M' := 937168375) (A' := (inpA 3545)) [(27,28),(21,22),(9,10),(3,4)] (by decide +kernel) s113_a3545
lemma s181 : SubRefuteFrom 218104653 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(32,34),(31,33),(30,33),(29,31),(28,32),(26,31),(25,30),(24,30),(23,29),(22,28),(21,25),(20,23),(19,22),(18,21),(16,20),(15,16),(14,19),(13,16),(12,18),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,10),(3,7),(2,5),(1,4),(0,1)] (by decide +kernel) s42_a2740
lemma s108 : SubRefuteFrom 352322901 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(32,34),(31,33),(30,33),(29,31),(28,32),(27,28),(26,31),(25,30),(24,30),(23,29),(22,27),(21,25),(20,23),(19,22),(18,21),(16,20),(14,19),(12,18),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,9),(3,7),(2,5),(1,3),(0,1)] (by decide +kernel) s42_a2740
lemma s147 : SubRefuteFrom 27262976025 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(30,31),(28,29),(24,25),(16,17),(14,16),(13,14),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,2),(0,1)] (by decide +kernel) s42_a2740
abbrev Ls189 := [(27262977600,6)]
abbrev Is189 := mI 62159588985 8606713368 Ls189 INP_ALL
abbrev fs189 (k : ℕ) (s : St) := !noptF 62159588985 8606713368 53552875617 0xfffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs189 := mkR 0xfffffffffffffff 0x20 0x20 6 Is189
lemma cs189 : cS 62159588985 8606713368 53552875617 0xfffffffffffffff 0x20 0x20 6 Ls189 = true := by decide +kernel
lemma os189 : rs189.all (fs189 6) = true := by decide +kernel
lemma s189 : SubRefuteFrom 62159588985 INP_ALL 6 := pS cs189 (bc s136 ball_nil) os189
lemma s75 : SubRefuteFrom 872418612 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(34,35),(33,34),(32,33),(31,32),(30,33),(29,31),(28,32),(27,31),(26,30),(24,30),(23,27),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,9),(3,4),(1,4)] (by decide +kernel) s1_a2481
lemma s190 : SubRefuteFrom 55834578228 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(33,34),(31,34),(28,29),(27,28),(26,27),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,9),(3,4),(1,4)] (by decide +kernel) s1_a2481
lemma s5 : SubRefuteFrom 61069066296 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(32,34),(31,33),(29,35),(28,34),(27,33),(26,34),(25,33),(2,4),(1,3)] (by decide +kernel) s1_a2481
lemma s191 : SubRefuteFrom 61069069824 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(32,34),(31,33),(29,35),(28,34),(27,33),(26,34),(25,33),(8,11),(7,10),(6,9),(5,11),(4,10),(3,9),(2,10),(1,9)] (by decide +kernel) s1_a2481
abbrev Ls192 := [(218104653,6),(352322901,6),(14176747533,6),(27262976025,6),(27262977600,6),(62159588985,7),(872418612,4),(55834578228,4),(61069066296,4),(61069069824,4)]
abbrev Is192 := mI 66521665405 8606713372 Ls192 INP_ALL
abbrev fs192 (k : ℕ) (s : St) := !noptF 66521665405 8606713372 57914952033 0x7ffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs192 := mkR 0x7ffffffffffffffffffffff 0x820820820820820 0x9249248628a28a2 8 Is192
lemma cs192 : cS 66521665405 8606713372 57914952033 0x7ffffffffffffffffffffff 0x820820820820820 0x9249248628a28a2 8 Ls192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os192 : rs192.all (fs192 8) = true := by decide +kernel
lemma s192 : SubRefuteFrom 66521665405 INP_ALL 8 := pS cs192 (bc s181 (bc s108 (bc s188 (bc s147 (bc s136 (bc s189 (bc s75 (bc s190 (bc s5 (bc s191 ball_nil)))))))))) os192
lemma s193 : SubRefuteFrom 352408917 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(32,34),(31,33),(30,31),(29,32),(28,31),(27,28),(26,31),(25,30),(23,29),(22,27),(21,22),(20,27),(19,25),(18,22),(17,23),(16,22),(15,16),(14,22),(13,21),(11,20),(10,19),(9,18),(8,17),(7,15),(6,13),(5,11),(4,9),(3,7),(2,5),(1,3),(0,1)] (by decide +kernel) s116_a1660
lemma s194 : SubRefuteFrom 14176800781 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(32,34),(26,28),(20,22),(19,21),(18,19),(17,20),(16,19),(14,19),(13,18),(11,17),(10,16),(9,13),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] (by decide +kernel) s116_a1660
lemma s163 : SubRefuteFrom 27263080000 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(21,22),(20,22),(19,21),(18,20),(17,20),(14,19),(13,18),(11,17),(10,14),(9,13),(8,11),(7,8),(6,7)] (by decide +kernel) s116_a1660
abbrev Ls195 := [(66521665405,9),(352408917,7),(14176800781,7),(27263080000,7)]
abbrev Is195 := mI 66521915261 8606963228 Ls195 INP_ALL
abbrev fs195 (k : ℕ) (s : St) := !noptF 66521915261 8606963228 57914952033 0xfffffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs195 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x8a28a0 9 Is195
lemma cs195 : cS 66521915261 8606963228 57914952033 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x8a28a0 9 Ls195 = true := by decide +kernel
lemma os195 : rs195.all (fs195 9) = true := by decide +kernel
lemma s195 : SubRefuteFrom 66521915261 INP_ALL 9 := pS cs195 (bc s192 (bc s193 (bc s194 (bc s163 ball_nil)))) os195
lemma s61_a2724 : SR 45108338688 2724 5 := mS (by decide +kernel) s61
lemma s247 : SR 208050 4094 5 := tF (M' := 45108338688) (A' := (inpA 2724)) [(34,35),(32,34),(31,32),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,24),(22,26),(21,23),(20,25),(19,21),(18,24),(16,23),(15,16),(14,22),(12,21),(11,20),(10,19),(9,18),(8,15),(7,14),(6,12),(5,9),(4,8),(3,6),(2,3),(1,2)] (by decide +kernel) s61_a2724
lemma s62_a3236 : SR 53700403200 3236 5 := mS (by decide +kernel) s62
lemma s248 : SR 40802344998 4094 5 := tF (M' := 53700403200) (A' := (inpA 3236)) [(33,34),(32,33),(21,23),(20,22),(19,21),(18,21),(16,19),(15,20),(14,19),(12,18),(11,16),(10,15),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4),(1,3)] (by decide +kernel) s62_a3236
lemma s249 : SR 53687296050 4094 5 := tF (M' := 53700403200) (A' := (inpA 3236)) [(22,23),(21,23),(20,22),(19,21),(18,21),(15,20),(14,19),(12,18),(11,15),(10,14),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,3),(1,2)] (by decide +kernel) s62_a3236
abbrev Is200 := mI 23622321558 1046 Lnil (inpA 4094)
abbrev fs200 (k : ℕ) (s : St) := !noptF 23622321558 1046 23622320512 0xfffff 0 k s.ls s.pz s.ws
abbrev rs200 := mkR 0xfffff 0 0 3 Is200
lemma cs200 : cS 23622321558 1046 23622320512 0xfffff 0 0 3 Lnil = true := by decide +kernel
lemma os200 : rs200.all (fs200 3) = true := by decide +kernel
lemma s200 : SR 23622321558 4094 3 := pS cs200 ball_nil os200
abbrev Ls201 := [(23622321558,4)]
abbrev Is201 := mI 23628088726 4719638 Ls201 (inpA 4094)
abbrev fs201 (k : ℕ) (s : St) := !noptF 23628088726 4719638 23623369088 0xfffffffff 0x20 k s.ls s.pz s.ws
abbrev rs201 := mkR 0xfffffffff 0x20 0x21 5 Is201
lemma cs201 : cS 23628088726 4719638 23623369088 0xfffffffff 0x20 0x21 5 Ls201 = true := by decide +kernel
lemma os201 : rs201.all (fs201 5) = true := by decide +kernel
lemma s201 : SR 23628088726 4094 5 := pS cs201 (bc s200 ball_nil) os201
abbrev Ls202 := [(23628088726,6)]
abbrev Is202 := mI 24702092759 4719638 Ls202 (inpA 4094)
abbrev fs202 (k : ℕ) (s : St) := !noptF 24702092759 4719638 24697373121 0xfffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs202 := mkR 0xfffffffffffffff 0x20 0x20 6 Is202
lemma cs202 : cS 24702092759 4719638 24697373121 0xfffffffffffffff 0x20 0x20 6 Ls202 = true := by decide +kernel
lemma os202 : rs202.all (fs202 6) = true := by decide +kernel
lemma s202 : SR 24702092759 4094 6 := pS cs202 (bc s201 ball_nil) os202
lemma s202_a1514 : SR 24702092759 1514 6 := mS (by decide +kernel) s202
lemma s244 : SR 57996217782 4094 6 := tF (M' := 24702092759) (A' := (inpA 1514)) [(33,35),(30,35),(21,23),(18,23),(9,11),(6,11),(3,5),(0,5)] (by decide +kernel) s202_a1514
abbrev Is203 := mI 5858710 4801558 Lnil (inpA 4094)
abbrev fs203 (k : ℕ) (s : St) := !noptF 5858710 4801558 1057152 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs203 := mkR 0xffffffff 0 0 5 Is203
lemma cs203 : cS 5858710 4801558 1057152 0xffffffff 0 0 5 Lnil = true := by decide +kernel
lemma os203 : rs203.all (fs203 5) = true := by decide +kernel
lemma s203 : SR 5858710 4094 5 := pS cs203 ball_nil os203
abbrev Ls250 := [(208050,6),(40802344998,6),(53687296050,6),(10117158,6),(57996217782,7),(5858710,6),(23628088726,6)]
abbrev Is250 := mI 57996438966 4932630 Ls250 (inpA 4094)
abbrev fs250 (k : ℕ) (s : St) := !noptF 57996438966 4932630 57991506336 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs250 := mkR 0x7ffffffffffffffffffffffff 0x20820820820 0x238e28e38e3 9 Is250
lemma cs250 : cS 57996438966 4932630 57991506336 0x7ffffffffffffffffffffffff 0x20820820820 0x238e28e38e3 9 Ls250 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os250 : rs250.all (fs250 9) = true := by decide +kernel
lemma s22_a4094 : SR 10117158 4094 5 := mS (by decide +kernel) s22
lemma s250 : SR 57996438966 4094 9 := pS cs250 (bc s247 (bc s248 (bc s249 (bc s22_a4094 (bc s244 (bc s203 (bc s201 ball_nil))))))) os250
lemma s250_a3502 : SR 57996438966 3502 9 := mS (by decide +kernel) s250
lemma s204 : SR 24702186967 4094 9 := tF (M' := 57996438966) (A' := (inpA 3502)) [(33,35),(30,33),(21,23),(18,21),(15,17),(12,15),(9,11),(6,9),(3,5),(0,3)] (by decide +kernel) s250_a3502
abbrev Is205 := mI 369100182 33555478 Lnil (inpA 4094)
abbrev fs205 (k : ℕ) (s : St) := !noptF 369100182 33555478 335544704 0xfffff 0 k s.ls s.pz s.ws
abbrev rs205 := mkR 0xfffff 0 0 4 Is205
lemma cs205 : cS 369100182 33555478 335544704 0xfffff 0 0 4 Lnil = true := by decide +kernel
lemma os205 : rs205.all (fs205 4) = true := by decide +kernel
lemma s205 : SR 369100182 4094 4 := pS cs205 ball_nil os205
abbrev Ls206 := [(369100182,5)]
abbrev Is206 := mI 374867350 38274070 Ls206 (inpA 4094)
abbrev fs206 (k : ℕ) (s : St) := !noptF 374867350 38274070 336593280 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs206 := mkR 0x7ffffffff 0x20 0x21 6 Is206
lemma cs206 : cS 374867350 38274070 336593280 0x7ffffffff 0x20 0x21 6 Ls206 = true := by decide +kernel
lemma os206 : rs206.all (fs206 6) = true := by decide +kernel
lemma s206 : SR 374867350 4094 6 := pS cs206 (bc s205 ball_nil) os206
lemma s207 : SR 119275527 4094 5 := tF (M' := 45108338688) (A' := (inpA 2724)) [(34,35),(32,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,25),(22,23),(21,26),(20,22),(19,24),(18,21),(17,24),(16,17),(15,25),(14,16),(13,26),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,3)] (by decide +kernel) s61_a2724
lemma s208 : SR 117440967 4094 5 := tF (M' := 53700403200) (A' := (inpA 3236)) [(33,35),(32,34),(31,33),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,25),(22,25),(21,23),(20,22),(19,24),(18,21),(17,24),(16,25),(15,20),(14,19),(13,26),(12,18),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,10),(3,9),(2,5),(1,4),(0,3)] (by decide +kernel) s62_a3236
lemma s107 : SubRefuteFrom 318768339 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(27,28),(26,28),(25,28),(24,28),(23,25),(22,24),(21,28),(20,24),(19,28),(17,24),(16,17),(15,16),(14,25),(13,28),(12,15),(11,14),(10,13),(9,12),(8,11),(7,9),(6,8),(4,5),(2,4),(1,4),(0,2)] (by decide +kernel) s22_a2445
lemma s209 : SubRefuteFrom 357826581 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(33,34),(32,34),(31,33),(30,33),(29,31),(28,32),(27,28),(26,31),(25,30),(24,30),(23,29),(22,27),(21,25),(20,23),(19,21),(18,19),(16,17),(14,16),(13,15),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,3),(0,1)] (by decide +kernel) s42_a2740
abbrev Ls210 := [(374867350,7),(119275527,6),(117440967,6),(318768339,6),(352322901,6),(357826581,6),(369100182,5)]
abbrev Is210 := mI 391906775 55051286 Ls210 (inpA 4094)
abbrev fs210 (k : ℕ) (s : St) := !noptF 391906775 55051286 336855489 0xffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs210 := mkR 0xffffffffffffffff 0x20820820820 0x238a28a28a1 8 Is210
lemma cs210 : cS 391906775 55051286 336855489 0xffffffffffffffff 0x20820820820 0x238a28a28a1 8 Ls210 = true := by decide +kernel
lemma os210 : rs210.all (fs210 8) = true := by decide +kernel
lemma s209_a4094 : SR 357826581 4094 5 := mS (by decide +kernel) s209
lemma s108_a4094 : SR 352322901 4094 5 := mS (by decide +kernel) s108
lemma s107_a4094 : SR 318768339 4094 5 := mS (by decide +kernel) s107
lemma s210 : SR 391906775 4094 8 := pS cs210 (bc s206 (bc s207 (bc s208 (bc s107_a4094 (bc s108_a4094 (bc s209_a4094 (bc s205 ball_nil))))))) os210
lemma s211 : SubRefuteFrom 357912597 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(33,34),(32,34),(31,33),(29,32),(28,31),(27,28),(26,31),(25,30),(23,29),(22,23),(20,27),(19,25),(18,19),(17,23),(16,21),(15,16),(14,21),(13,19),(11,17),(10,15),(9,13),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,3),(0,1)] (by decide +kernel) s116_a1660
lemma s212 : SubRefuteFrom 391905303 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(32,34),(31,33),(30,31),(29,32),(27,29),(26,31),(25,30),(23,29),(21,25),(20,27),(19,23),(18,28),(17,21),(16,19),(15,16),(14,17),(13,16),(12,25),(11,15),(10,14),(9,13),(8,12),(7,11),(6,10),(5,9),(4,8),(3,7),(2,6),(1,5),(0,3)] (by decide +kernel) s116_a1660
lemma s214 : SubRefuteFrom 6123543 INP_ALL 6 := tF (M' := 14377014) (A' := (inpA 3469)) [(21,23),(18,21),(15,17),(12,15),(3,5),(0,3)] (by decide +kernel) s24_a3469
lemma s216 : SubRefuteFrom 374956054 INP_ALL 6 := tF (M' := 14377014) (A' := (inpA 3469)) [(27,28),(24,28),(23,26),(21,25),(18,28),(17,25),(15,28),(14,19),(12,28),(11,28),(10,28),(9,28),(8,28),(7,28),(6,28),(5,28),(2,22),(1,16)] (by decide +kernel) s24_a3469
lemma s199 : SubRefuteFrom 1863687 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(22,23),(21,22),(18,21),(16,17),(15,16),(12,15),(4,5),(3,4),(0,3)] (by decide +kernel) s22_a2445
lemma s217 : SubRefuteFrom 119304192 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(24,26),(23,24),(22,25),(21,26),(20,24),(18,24),(17,25),(16,26),(15,24),(14,25),(12,25),(11,26),(10,24),(9,25),(8,26),(7,24),(6,25),(5,26),(4,24),(3,25),(2,24),(1,25)] (by decide +kernel) s22_a2445
lemma s30 : SubRefuteFrom 374956032 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(27,28),(25,28),(24,25),(23,26),(22,28),(21,22),(20,28),(19,25),(18,19),(17,20),(16,20),(15,22),(14,16),(12,19),(11,20),(10,22),(9,19),(8,20),(7,22),(6,19),(5,20),(4,22),(3,19),(2,22),(1,19)] (by decide +kernel) s22_a2445
lemma s218 : SubRefuteFrom 117469191 INP_ALL 5 := tF (M' := 187478016) (A' := (inpA 732)) [(26,27),(24,25),(20,21),(18,20),(17,20),(16,19),(15,17),(14,18),(13,15),(12,16),(11,17),(10,16),(9,15),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,3)] (by decide +kernel) s55_a732
lemma s150 : SubRefuteFrom 318844947 INP_ALL 5 := tF (M' := 187478016) (A' := (inpA 732)) [(27,28),(24,25),(20,21),(19,20),(18,20),(17,20),(16,19),(14,18),(13,17),(12,14),(11,17),(10,15),(9,14),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,3),(0,2)] (by decide +kernel) s55_a732
lemma s213 : SubRefuteFrom 5058579 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(21,23),(20,21),(18,20),(15,17),(14,15),(12,14),(3,5),(2,3),(0,2)] (by decide +kernel) s23_a3213
lemma s219 : SubRefuteFrom 323747859 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(27,28),(26,28),(24,25),(23,28),(21,24),(20,25),(19,22),(18,28),(17,24),(16,25),(15,28),(14,28),(13,28),(3,5),(2,3),(1,4),(0,2)] (by decide +kernel) s23_a3213
lemma s220 : SubRefuteFrom 352407573 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(27,28),(26,28),(25,26),(23,28),(22,26),(21,24),(20,24),(19,24),(17,24),(16,26),(15,17),(14,15),(13,26),(12,13),(5,26),(4,14),(3,5),(2,3),(1,2),(0,1)] (by decide +kernel) s23_a3213
lemma s215 : SubRefuteFrom 369188886 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(27,28),(26,28),(25,26),(24,25),(23,28),(22,26),(21,25),(20,25),(19,25),(17,25),(16,17),(15,17),(14,15),(5,26),(4,5),(3,5),(2,3),(1,14)] (by decide +kernel) s23_a3213
abbrev Ls221 := [(357912597,7),(391905303,7),(6123543,7),(374956054,7),(1863687,6),(119304192,6),(374956032,6),(117469191,6),(318844947,6),(323825664,6),(5058579,5),(323747859,5),(352407573,5),(369188886,5)]
abbrev Is221 := mI 391999511 55136278 Ls221 INP_ALL
abbrev fs221 (k : ℕ) (s : St) := !noptF 391999511 55136278 336863233 0xfffffffffffffff 0x820820820820820820820 k s.ls s.pz s.ws
abbrev rs221 := mkR 0xfffffffffffffff 0x820820820820820820820 0x8e38e38a28a28a2861861 8 Is221
lemma cs221 : cS 391999511 55136278 336863233 0xfffffffffffffff 0x820820820820820820820 0x8e38e38a28a28a2861861 8 Ls221 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os221 : rs221.all (fs221 8) = true := by decide +kernel
lemma s221 : SubRefuteFrom 391999511 INP_ALL 8 := pS cs221 (bc s211 (bc s212 (bc s214 (bc s216 (bc s199 (bc s217 (bc s30 (bc s218 (bc s150 (bc s119 (bc s213 (bc s219 (bc s220 (bc s215 ball_nil)))))))))))))) os221
lemma s223 : SubRefuteFrom 369190294 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(32,34),(31,33),(30,31),(29,32),(28,31),(27,28),(26,31),(25,30),(24,25),(23,29),(21,27),(20,27),(19,24),(18,21),(17,23),(16,20),(15,18),(14,22),(13,21),(11,20),(10,19),(9,18),(8,17),(7,15),(6,12),(5,11),(4,9),(3,6),(2,5),(1,3)] (by decide +kernel) s116_a1660
lemma s200_a1442 : SR 23622321558 1442 3 := mS (by decide +kernel) s200
lemma s224 : SR 23991418902 4094 3 := tF (M' := 23622321558) (A' := (inpA 1442)) [(32,34),(31,32),(27,28),(26,28),(24,26),(23,28),(22,25),(21,26),(20,28),(19,25),(18,26),(17,28),(16,25),(15,26),(14,28),(13,25),(12,26),(11,28),(10,25),(9,26),(8,28),(7,26),(2,4),(1,2)] (by decide +kernel) s200_a1442
abbrev Ls225 := [(369100182,5),(23622321558,4),(23991418902,4)]
abbrev Is225 := mI 23991420310 33555478 Ls225 (inpA 4094)
abbrev fs225 (k : ℕ) (s : St) := !noptF 23991420310 33555478 23957864832 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs225 := mkR 0x7ffffffff 0x20820 0x228a1 6 Is225
lemma cs225 : cS 23991420310 33555478 23957864832 0x7ffffffff 0x20820 0x228a1 6 Ls225 = true := by decide +kernel
lemma os225 : rs225.all (fs225 6) = true := by decide +kernel
lemma s225 : SR 23991420310 4094 6 := pS cs225 (bc s205 (bc s200 (bc s224 ball_nil))) os225
lemma s201_a1450 : SR 23628088726 1450 5 := mS (by decide +kernel) s201
lemma s226 : SR 23622411670 4094 5 := tF (M' := 23628088726) (A' := (inpA 1450)) [(31,32),(21,22),(20,21),(19,20),(18,21),(17,20),(16,19),(15,18),(14,17),(13,15),(7,8),(1,2)] (by decide +kernel) s201_a1450
abbrev Ls227 := [(369190294,7),(23991420310,7),(23622411670,6),(369188886,5)]
abbrev Is227 := mI 23991510422 33637398 Ls227 (inpA 4094)
abbrev fs227 (k : ℕ) (s : St) := !noptF 23991510422 33637398 23957873024 0xffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs227 := mkR 0xffffffffffffff 0x820820 0x8e2861 8 Is227
lemma cs227 : cS 23991510422 33637398 23957873024 0xffffffffffffff 0x820820 0x8e2861 8 Ls227 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os227 : rs227.all (fs227 8) = true := by decide +kernel
lemma s215_a4094 : SR 369188886 4094 4 := mS (by decide +kernel) s215
lemma s223_a4094 : SR 369190294 4094 6 := mS (by decide +kernel) s223
lemma s227 : SR 23991510422 4094 8 := pS cs227 (bc s223_a4094 (bc s225 (bc s226 (bc s215_a4094 ball_nil)))) os227
abbrev Ls228 := [(369190294,7),(374867350,7),(374956054,7),(5858710,6)]
abbrev Is228 := mI 374957462 38355990 Ls228 (inpA 4094)
abbrev fs228 (k : ℕ) (s : St) := !noptF 374957462 38355990 336601472 0x3fffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs228 := mkR 0x3fffffffffffff 0x820820 0x8a1861 8 Is228
lemma cs228 : cS 374957462 38355990 336601472 0x3fffffffffffff 0x820820 0x8a1861 8 Ls228 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os228 : rs228.all (fs228 8) = true := by decide +kernel
lemma s216_a4094 : SR 374956054 4094 6 := mS (by decide +kernel) s216
lemma s228 : SR 374957462 4094 8 := pS cs228 (bc s223_a4094 (bc s206 (bc s216_a4094 (bc s203 ball_nil)))) os228
lemma s232 : SubRefuteFrom 385971671 INP_ALL 8 := tF (M' := 29451202560) (A' := (inpA 1788)) [(33,34),(32,34),(30,33),(29,33),(28,32),(27,28),(26,32),(24,25),(23,31),(22,27),(20,30),(19,29),(18,23),(17,29),(16,21),(14,27),(13,23),(12,17),(11,23),(10,22),(9,21),(8,20),(7,19),(6,18),(5,17),(4,15),(3,11),(2,9),(1,5),(0,3)] (by decide +kernel) s128_a1788
abbrev Ls233 := [(352322901,6)]
abbrev Is233 := mI 22900987221 16864276 Ls233 (inpA 4094)
abbrev fs233 (k : ℕ) (s : St) := !noptF 22900987221 16864276 22884122945 0xffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs233 := mkR 0xffffffffffffff 0x20 0x21 7 Is233
lemma cs233 : cS 22900987221 16864276 22884122945 0xffffffffffffff 0x20 0x21 7 Ls233 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os233 : rs233.all (fs233 7) = true := by decide +kernel
lemma s233 : SR 22900987221 4094 7 := pS cs233 (bc s108_a4094 ball_nil) os233
lemma s165 : SubRefuteFrom 20719940800 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(32,33),(31,34),(30,34),(29,34),(28,32),(27,28),(26,29),(25,27),(23,30),(22,27),(21,24),(20,26),(19,23),(18,23),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,17),(10,15),(9,14),(8,11),(7,9),(6,8)] (by decide +kernel) s130_a2808
abbrev Ls234 := [(20719940800,7),(318844947,6)]
abbrev Is234 := mI 20719940819 50402322 Ls234 INP_ALL
abbrev fs234 (k : ℕ) (s : St) := !noptF 20719940819 50402322 20669538497 0xffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs234 := mkR 0xffffffffffffff 0x820 0x860 7 Is234
lemma cs234 : cS 20719940819 50402322 20669538497 0xffffffffffffff 0x820 0x860 7 Ls234 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os234 : rs234.all (fs234 7) = true := by decide +kernel
lemma s234 : SubRefuteFrom 20719940819 INP_ALL 7 := pS cs234 (bc s165 (bc s150 ball_nil)) os234
abbrev Ls235 := [(374956054,7),(23997276160,7)]
abbrev Is235 := mI 23997276182 38354966 Ls235 INP_ALL
abbrev fs235 (k : ℕ) (s : St) := !noptF 23997276182 38354966 23958921216 0xffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs235 := mkR 0xffffffffffffff 0x820 0x820 7 Is235
lemma cs235 : cS 23997276182 38354966 23958921216 0xffffffffffffff 0x820 0x820 7 Ls235 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os235 : rs235.all (fs235 7) = true := by decide +kernel
lemma s235 : SubRefuteFrom 23997276182 INP_ALL 7 := pS cs235 (bc s216 (bc s31 ball_nil)) os235
lemma s236 : SR 7633633287 4094 5 := tF (M' := 53700403200) (A' := (inpA 3236)) [(33,35),(32,34),(31,32),(30,33),(25,26),(24,25),(23,24),(22,26),(21,25),(20,25),(19,25),(17,24),(16,25),(15,17),(14,16),(13,26),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,3)] (by decide +kernel) s62_a3236
abbrev Ls237 := [(7633633287,6)]
abbrev Is237 := mI 7633633735 50331654 Ls237 (inpA 4094)
abbrev fs237 (k : ℕ) (s : St) := !noptF 7633633735 50331654 7583302081 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs237 := mkR 0xffffffff 0x20 0x20 6 Is237
lemma cs237 : cS 7633633735 50331654 7583302081 0xffffffff 0x20 0x20 6 Ls237 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os237 : rs237.all (fs237 6) = true := by decide +kernel
lemma s237 : SR 7633633735 4094 6 := pS cs237 (bc s236 ball_nil) os237
abbrev Ls238 := [(7633633287,6)]
abbrev Is238 := mI 7635468295 50855942 Ls238 (inpA 4094)
abbrev fs238 (k : ℕ) (s : St) := !noptF 7635468295 50855942 7584612353 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs238 := mkR 0x7ffffffff 0x20 0x20 6 Is238
lemma cs238 : cS 7635468295 50855942 7584612353 0x7ffffffff 0x20 0x20 6 Ls238 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os238 : rs238.all (fs238 6) = true := by decide +kernel
lemma s238 : SR 7635468295 4094 6 := pS cs238 (bc s236 ball_nil) os238
abbrev Ls239 := [(24702186967,10),(391906775,9),(391999511,9),(23991510422,9),(374957462,9),(385971671,9),(22900987221,8),(20719940819,8),(23997276182,8),(7633633735,7),(7635468295,7)]
abbrev Is239 := mI 25088062935 55137302 Ls239 (inpA 4094)
abbrev fs239 (k : ℕ) (s : St) := !noptF 25088062935 55137302 25032925633 0x7fffffffffffffffffffffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev rs239 := mkR 0x7fffffffffffffffffffffffffffffffffff 0x20820820820820820 0x249238e38a28a28a1 11 Is239
lemma cs239 : cS 25088062935 55137302 25032925633 0x7fffffffffffffffffffffffffffffffffff 0x20820820820820820 0x249238e38a28a28a1 11 Ls239 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js239_0 : (rs239.take 2).all (fs239 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js239_1 : ((rs239.drop 2).take 2).all (fs239 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js239_2 : (rs239.drop 4).all (fs239 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os239 : rs239.all (fs239 11) = true := all_first rs239 (fs239 11) 2 js239_0 (all_next rs239 (fs239 11) 2 2 js239_1 js239_2)
lemma s235_a4094 : SR 23997276182 4094 7 := mS (by decide +kernel) s235
lemma s234_a4094 : SR 20719940819 4094 7 := mS (by decide +kernel) s234
lemma s232_a4094 : SR 385971671 4094 8 := mS (by decide +kernel) s232
lemma s221_a4094 : SR 391999511 4094 8 := mS (by decide +kernel) s221
lemma s239 : SR 25088062935 4094 11 := pS cs239 (bc s204 (bc s210 (bc s221_a4094 (bc s227 (bc s228 (bc s232_a4094 (bc s233 (bc s234_a4094 (bc s235_a4094 (bc s237 (bc s238 ball_nil))))))))))) os239
lemma s240 : SR 23997186070 4094 5 := tF (M' := 23628088726) (A' := (inpA 1450)) [(31,34),(27,28),(24,28),(23,26),(21,25),(19,22),(18,28),(17,26),(16,25),(15,28),(14,26),(13,25),(12,28),(11,26),(10,25),(9,28),(8,26),(7,28),(1,4)] (by decide +kernel) s201_a1450
abbrev Ls241 := [(374867350,7),(23991420310,7),(23628088726,6),(23997186070,6),(23622321558,4),(23991418902,4)]
abbrev Is241 := mI 23997187478 38274070 Ls241 (inpA 4094)
abbrev fs241 (k : ℕ) (s : St) := !noptF 23997187478 38274070 23958913408 0xffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs241 := mkR 0xffffffffffffff 0x820820820 0x9248a2861 8 Is241
lemma cs241 : cS 23997187478 38274070 23958913408 0xffffffffffffff 0x820820820 0x9248a2861 8 Ls241 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os241 : rs241.all (fs241 8) = true := by decide +kernel
lemma s241 : SR 23997187478 4094 8 := pS cs241 (bc s206 (bc s225 (bc s201 (bc s240 (bc s200 (bc s224 ball_nil)))))) os241
lemma s74 : SubRefuteFrom 838864050 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(33,34),(32,34),(31,32),(30,33),(29,30),(28,32),(27,30),(26,31),(25,26),(24,30),(23,27),(22,26),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,9),(7,8),(3,4),(1,4)] (by decide +kernel) s0_a2737
abbrev Ls242 := [(374867350,7),(838864050,5)]
abbrev Is242 := mI 920128950 38274070 Ls242 (inpA 4094)
abbrev fs242 (k : ℕ) (s : St) := !noptF 920128950 38274070 881854880 0x7fffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs242 := mkR 0x7fffffffffffffff 0x820 0x8a0 7 Is242
lemma cs242 : cS 920128950 38274070 881854880 0x7fffffffffffffff 0x820 0x8a0 7 Ls242 = true := by decide +kernel
lemma os242 : rs242.all (fs242 7) = true := by decide +kernel
lemma s74_a4094 : SR 838864050 4094 4 := mS (by decide +kernel) s74
lemma s242 : SR 920128950 4094 7 := pS cs242 (bc s206 (bc s74_a4094 ball_nil)) os242
abbrev Ls243 := [(23991420310,7),(838864050,5)]
abbrev Is243 := mI 58888031670 33555478 Ls243 (inpA 4094)
abbrev fs243 (k : ℕ) (s : St) := !noptF 58888031670 33555478 58854476192 0x7fffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs243 := mkR 0x7fffffffffffff 0x820 0x8a0 7 Is243
lemma cs243 : cS 58888031670 33555478 58854476192 0x7fffffffffffff 0x820 0x8a0 7 Ls243 = true := by decide +kernel
lemma os243 : rs243.all (fs243 7) = true := by decide +kernel
lemma s243 : SR 58888031670 4094 7 := pS cs243 (bc s225 (bc s74_a4094 ball_nil)) os243
lemma s245 : SR 58902183990 4094 6 := tF (M' := 24702092759) (A' := (inpA 1514)) [(33,35),(31,34),(30,35),(27,29),(26,28),(25,29),(24,26),(23,28),(21,25),(19,22),(18,23),(17,29),(16,26),(15,28),(14,25),(13,29),(12,26),(11,28),(10,25),(9,29),(8,26),(7,28),(6,29),(3,5),(1,4),(0,5)] (by decide +kernel) s202_a1514
abbrev Ls246 := [(23997187478,9),(920128950,8),(58888031670,8),(57996217782,7),(58902183990,7),(838864050,5)]
abbrev Is246 := mI 58902187446 38274070 Ls246 (inpA 4094)
abbrev fs246 (k : ℕ) (s : St) := !noptF 58902187446 38274070 58863913376 0x7ffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs246 := mkR 0x7ffffffffffffffffffffff 0x820820820 0x9228a1860 9 Is246
lemma cs246 : cS 58902187446 38274070 58863913376 0x7ffffffffffffffffffffff 0x820820820 0x9228a1860 9 Ls246 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os246 : rs246.all (fs246 9) = true := by decide +kernel
lemma s246 : SR 58902187446 4094 9 := pS cs246 (bc s241 (bc s242 (bc s243 (bc s244 (bc s245 (bc s74_a4094 ball_nil)))))) os246
lemma s251 : SR 158118 4094 5 := tF (M' := 53700403200) (A' := (inpA 3236)) [(34,35),(33,35),(32,34),(31,32),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,24),(21,26),(20,25),(19,21),(18,24),(16,22),(15,23),(14,22),(12,21),(11,20),(10,19),(9,18),(8,16),(7,15),(6,12),(5,10),(4,9),(3,6),(2,4),(1,3)] (by decide +kernel) s62_a3236
lemma s32 : SubRefuteFrom 637689894 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(28,29),(27,29),(26,29),(25,26),(24,25),(23,29),(22,26),(21,25),(20,26),(19,25)] (by decide +kernel) s22_a2445
lemma s34 : SubRefuteFrom 839065650 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(28,29),(27,28),(26,29),(25,28),(24,25),(23,29),(22,28),(21,25),(20,28),(19,25),(15,16),(14,16),(3,4),(2,4)] (by decide +kernel) s22_a2445
abbrev Ls252 := [(369190294,7),(208050,6),(158118,6),(637689894,6),(839065650,6),(369100182,5),(838864050,5),(369188886,5)]
abbrev Is252 := mI 906194358 33768470 Ls252 (inpA 4094)
abbrev fs252 (k : ℕ) (s : St) := !noptF 906194358 33768470 872425888 0xffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs252 := mkR 0xffffffffffffffff 0x820820820820 0x8e38e28a28a1 8 Is252
lemma cs252 : cS 906194358 33768470 872425888 0xffffffffffffffff 0x820820820820 0x8e38e28a28a1 8 Ls252 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os252 : rs252.all (fs252 8) = true := by decide +kernel
lemma s34_a4094 : SR 839065650 4094 5 := mS (by decide +kernel) s34
lemma s32_a4094 : SR 637689894 4094 5 := mS (by decide +kernel) s32
lemma s252 : SR 906194358 4094 8 := pS cs252 (bc s223_a4094 (bc s247 (bc s251 (bc s32_a4094 (bc s34_a4094 (bc s205 (bc s74_a4094 (bc s215_a4094 ball_nil)))))))) os252
abbrev Ls253 := [(637689894,6),(839065650,6),(369188886,5)]
abbrev Is253 := mI 906190902 33767446 Ls253 (inpA 4094)
abbrev fs253 (k : ℕ) (s : St) := !noptF 906190902 33767446 872423456 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs253 := mkR 0x7ffffffff 0x20820 0x21820 6 Is253
lemma cs253 : cS 906190902 33767446 872423456 0x7ffffffff 0x20820 0x21820 6 Ls253 = true := by decide +kernel
lemma os253 : rs253.all (fs253 6) = true := by decide +kernel
lemma s253 : SR 906190902 4094 6 := pS cs253 (bc s32_a4094 (bc s34_a4094 (bc s215_a4094 ball_nil))) os253
abbrev Ls254 := [(14377014,7),(374956054,7),(906190902,7),(637689894,6),(839065650,6),(369188886,5)]
abbrev Is254 := mI 920346678 38486038 Ls254 (inpA 4094)
abbrev fs254 (k : ℕ) (s : St) := !noptF 920346678 38486038 881860640 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs254 := mkR 0x7fffffffffffffff 0x820820820 0x8e28a1861 8 Is254
lemma cs254 : cS 920346678 38486038 881860640 0x7fffffffffffffff 0x820820820 0x8e28a1861 8 Ls254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os254 : rs254.all (fs254 8) = true := by decide +kernel
lemma s24_a4094 : SR 14377014 4094 6 := mS (by decide +kernel) s24
lemma s254 : SR 920346678 4094 8 := pS cs254 (bc s24_a4094 (bc s216_a4094 (bc s253 (bc s32_a4094 (bc s34_a4094 (bc s215_a4094 ball_nil)))))) os254
abbrev Ls255 := [(352322901,6)]
abbrev Is255 := mI 889195893 16778260 Ls255 (inpA 4094)
abbrev fs255 (k : ℕ) (s : St) := !noptF 889195893 16778260 872417633 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs255 := mkR 0xffffffff 0x20 0x20 6 Is255
lemma cs255 : cS 889195893 16778260 872417633 0xffffffff 0x20 0x20 6 Ls255 = true := by decide +kernel
lemma os255 : rs255.all (fs255 6) = true := by decide +kernel
lemma s255 : SR 889195893 4094 6 := pS cs255 (bc s108_a4094 ball_nil) os255
abbrev Ls256 := [(889195893,7)]
abbrev Is256 := mI 57797729653 16995348 Ls256 (inpA 4094)
abbrev fs256 (k : ℕ) (s : St) := !noptF 57797729653 16995348 57780734305 0xffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs256 := mkR 0xffffffffffffffffffffffff 0x20 0x21 8 Is256
lemma cs256 : cS 57797729653 16995348 57780734305 0xffffffffffffffffffffffff 0x20 0x21 8 Ls256 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os256 : rs256.all (fs256 8) = true := by decide +kernel
lemma s256 : SR 57797729653 4094 8 := pS cs256 (bc s255 ball_nil) os256
abbrev Ls257 := [(7633633287,6)]
abbrev Is257 := mI 42530242599 50331654 Ls257 (inpA 4094)
abbrev fs257 (k : ℕ) (s : St) := !noptF 42530242599 50331654 42479910945 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs257 := mkR 0xffffffff 0x20 0x20 6 Is257
lemma cs257 : cS 42530242599 50331654 42479910945 0xffffffff 0x20 0x20 6 Ls257 = true := by decide +kernel
lemma os257 : rs257.all (fs257 6) = true := by decide +kernel
lemma s257 : SR 42530242599 4094 6 := pS cs257 (bc s236 ball_nil) os257
abbrev Ls258 := [(42530242599,7)]
abbrev Is258 := mI 42540468711 50855942 Ls258 (inpA 4094)
abbrev fs258 (k : ℕ) (s : St) := !noptF 42540468711 50855942 42489612769 0x7ffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs258 := mkR 0x7ffffffffffffffffff 0x20 0x21 8 Is258
lemma cs258 : cS 42540468711 50855942 42489612769 0x7ffffffffffffffffff 0x20 0x21 8 Ls258 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os258 : rs258.all (fs258 8) = true := by decide +kernel
lemma s258 : SR 42540468711 4094 8 := pS cs258 (bc s257 ball_nil) os258
abbrev Ls259 := [(637689894,6)]
abbrev Is259 := mI 41449843110 34226182 Ls259 (inpA 4094)
abbrev fs259 (k : ℕ) (s : St) := !noptF 41449843110 34226182 41415616928 0xffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs259 := mkR 0xffffffffffffffffff 0x20 0x22 8 Is259
lemma cs259 : cS 41449843110 34226182 41415616928 0xffffffffffffffffff 0x20 0x22 8 Ls259 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os259 : rs259.all (fs259 8) = true := by decide +kernel
lemma s259 : SR 41449843110 4094 8 := pS cs259 (bc s32_a4094 ball_nil) os259
abbrev Ls260 := [(25088062935,12),(58902187446,10),(57996438966,10),(906194358,9),(920346678,9),(57797729653,9),(42540468711,9),(41449843110,9)]
abbrev Is260 := mI 59993193975 55268374 Ls260 (inpA 4094)
abbrev fs260 (k : ℕ) (s : St) := !noptF 59993193975 55268374 59937925601 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs260 := mkR 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e38e28a0 12 Is260
lemma cs260 : cS 59993193975 55268374 59937925601 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e38e28a0 12 Ls260 = true := by decide +kernel
abbrev Hx4 : List St := (rs260.drop 0)
abbrev Cx4 : List St := (Hx4.flatMap (kidsL 59993193975 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx4c_0 : (Cx4.take 7).all (fs260 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx4c_1 : (Cx4.drop 7).all (fs260 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx4 : Cx4.all (fs260 11) = true := all_first Cx4 (fs260 11) 7 jx4c_0 jx4c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx4 : Hx4.all (fun s => !isGoalW 55268374 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex4 : Hx4.all (fs260 12) = true := expand_refute 59993193975 55268374 59937925601 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 9 Hx4 gx4 hx4
lemma os260 : rs260.all (fs260 12) = true := ex4
lemma s260 : SR 59993193975 4094 12 := pS cs260 (bc s239 (bc s246 (bc s250 (bc s252 (bc s254 (bc s256 (bc s258 (bc s259 ball_nil)))))))) os260
abbrev Ls261 := [(63250341946,9),(63265546240,9)]
abbrev Is261 := mI 67628687422 8630550558 Ls261 (inpA 2047)
abbrev fs261 (k : ℕ) (s : St) := !noptF 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs261 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x861 10 Is261
lemma cs261 : cS 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x861 10 Ls261 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os261 : rs261.all (fs261 10) = true := by decide +kernel
lemma s261 : SR 67628687422 2047 10 := pS cs261 (bc s44 (bc s46 ball_nil)) os261
lemma s221_a1501 : SR 391999511 1501 8 := mS (by decide +kernel) s221
lemma s272 : SubRefuteFrom 255651855 INP_ALL 8 := tF (M' := 391999511) (A' := (inpA 1501)) [(27,28),(21,22),(15,16),(3,4)] (by decide +kernel) s221_a1501
lemma s267 : SubRefuteFrom 238608384 INP_ALL 5 := tF (M' := 10117158) (A' := (inpA 2445)) [(25,27),(24,25),(23,26),(22,27),(21,27),(20,27),(19,25),(18,19),(17,21),(16,20),(15,21),(14,15),(12,19),(11,20),(10,21),(9,19),(8,20),(7,21),(6,19),(5,20),(4,21),(3,19),(2,21),(1,19)] (by decide +kernel) s22_a2445
abbrev Ls273 := [(238608384,6),(596520960,6)]
abbrev Is273 := mI 801042432 53137408 Ls273 INP_ALL
abbrev fs273 (k : ℕ) (s : St) := !noptF 801042432 53137408 747905024 0xffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs273 := mkR 0xffffffffffffff 0x820 0x861 7 Is273
lemma cs273 : cS 801042432 53137408 747905024 0xffffffffffffff 0x820 0x861 7 Ls273 = true := by decide +kernel
lemma os273 : rs273.all (fs273 7) = true := by decide +kernel
lemma s273 : SubRefuteFrom 801042432 INP_ALL 7 := pS cs273 (bc s267 (bc s59 ball_nil)) os273
lemma s263 : SubRefuteFrom 221564941 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(33,34),(32,34),(31,33),(30,32),(29,32),(28,31),(26,31),(25,30),(23,29),(22,23),(21,25),(20,28),(19,25),(18,22),(17,23),(16,22),(14,22),(13,19),(11,17),(10,16),(9,13),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] (by decide +kernel) s116_a1660
abbrev Ls274 := [(255651855,9),(801042432,8),(221564941,7),(10117158,6),(637689894,6),(704815146,6),(715825152,6)]
abbrev Is274 := mI 801042479 53137422 Ls274 INP_ALL
abbrev fs274 (k : ℕ) (s : St) := !noptF 801042479 53137422 747905057 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs274 := mkR 0x7ffffffffffffffffffffffff 0x20820820820 0x238e38e2860 9 Is274
lemma cs274 : cS 801042479 53137422 747905057 0x7ffffffffffffffffffffffff 0x20820820820 0x238e38e2860 9 Ls274 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os274 : rs274.all (fs274 9) = true := by decide +kernel
lemma s274 : SubRefuteFrom 801042479 INP_ALL 9 := pS cs274 (bc s272 (bc s273 (bc s263 (bc s22 (bc s32 (bc s41 (bc s45 ball_nil))))))) os274
lemma s280 : SubRefuteFrom 788724719 INP_ALL 9 := tF (M' := 51254587439) (A' := (inpA 3061)) [(34,35),(33,34),(32,33),(31,32),(28,34),(23,33),(22,32),(21,31),(20,30),(19,28),(18,23),(16,22),(11,21),(10,20),(9,19),(8,18),(7,16),(6,10)] (by decide +kernel) s492_a3061
abbrev Ls281 := [(801042479,10),(788724719,10)]
abbrev Is281 := mI 801045487 53137934 Ls281 INP_ALL
abbrev fs281 (k : ℕ) (s : St) := !noptF 801045487 53137934 747907553 0xfffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs281 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x820 10 Is281
lemma cs281 : cS 801045487 53137934 747907553 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x820 10 Ls281 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os281 : rs281.all (fs281 10) = true := by decide +kernel
lemma s281 : SubRefuteFrom 801045487 INP_ALL 10 := pS cs281 (bc s274 (bc s280 ball_nil)) os281
lemma s47 : SubRefuteFrom 11182122 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(21,22),(15,16),(3,4)] (by decide +kernel) s23_a3213
lemma s12_a3465 : SR 57996214326 3465 4 := mS (by decide +kernel) s12
lemma s282 : SR 54539059250 2047 4 := tF (M' := 57996214326) (A' := (inpA 3465)) [(30,32),(29,30),(27,28),(26,28),(24,28),(23,34),(21,25),(20,28),(18,25),(17,25),(16,25),(15,25),(14,25),(13,25),(12,25),(11,25),(10,25),(9,25),(8,25),(7,25),(6,25),(5,31),(4,19),(3,25),(2,25)] (by decide +kernel) s12_a3465
lemma s16 : SR 61083746360 2047 4 := tF (M' := 57996214326) (A' := (inpA 3465)) [(34,35),(33,35),(32,35),(31,34),(30,31),(29,30),(28,33),(27,34),(26,33),(25,34),(24,33),(23,28),(21,33),(20,34),(19,21),(18,33),(17,33),(16,33),(15,33),(14,33),(13,33),(12,33),(11,33),(10,33),(9,33),(8,33),(7,33),(6,33),(5,27),(4,21),(2,33),(1,3)] (by decide +kernel) s12_a3465
abbrev Ls283 := [(63250341946,9),(63265546240,9),(63265308672,7),(45812809728,5),(11182122,5),(13312050,5),(54539059250,5),(61083746360,5)]
abbrev Is283 := mI 63265546298 8630534170 Ls283 (inpA 2047)
abbrev fs283 (k : ℕ) (s : St) := !noptF 63265546298 8630534170 54635012128 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs283 := mkR 0x7ffffffffffffffffffffffff 0x820820820820 0x924924922820 9 Is283
lemma cs283 : cS 63265546298 8630534170 54635012128 0x7ffffffffffffffffffffffff 0x820820820820 0x924924922820 9 Ls283 = true := by decide +kernel
abbrev Hx5 : List St := (rs283.drop 0)
abbrev Cx5 : List St := (Hx5.flatMap (kidsL 63265546298 0x7ffffffffffffffffffffffff 0x820820820820 8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx5c_0 : (Cx5.take 37).all (fs283 8) = true := by decide +kernel
lemma jx5c_1 : (Cx5.drop 37).all (fs283 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx5 : Cx5.all (fs283 8) = true := all_first Cx5 (fs283 8) 37 jx5c_0 jx5c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx5 : Hx5.all (fun s => !isGoalW 8630534170 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex5 : Hx5.all (fs283 9) = true := expand_refute 63265546298 8630534170 54635012128 0x7ffffffffffffffffffffffff 0x820820820820 6 Hx5 gx5 hx5
lemma os283 : rs283.all (fs283 9) = true := ex5
lemma s23_a2047 : SR 13312050 2047 4 := mS (by decide +kernel) s23
lemma s47_a2047 : SR 11182122 2047 4 := mS (by decide +kernel) s47
lemma s7_a2047 : SR 45812809728 2047 4 := mS (by decide +kernel) s7
lemma s283 : SR 63265546298 2047 9 := pS cs283 (bc s44 (bc s46 (bc s10 (bc s7_a2047 (bc s47_a2047 (bc s23_a2047 (bc s282 (bc s16 ball_nil)))))))) os283
abbrev Ls284 := [(63265546298,10)]
abbrev Is284 := mI 64356331579 8647315482 Ls284 (inpA 2047)
abbrev fs284 (k : ℕ) (s : St) := !noptF 64356331579 8647315482 55709016097 0xfffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs284 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x20 0x20 10 Is284
lemma cs284 : cS 64356331579 8647315482 55709016097 0xfffffffffffffffffffffffffffffffffffffff 0x20 0x20 10 Ls284 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os284 : rs284.all (fs284 10) = true := by decide +kernel
lemma s284 : SR 64356331579 2047 10 := pS cs284 (bc s283 ball_nil) os284
lemma s167 : SubRefuteFrom 28353496730 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(30,31),(24,25),(21,22),(20,22),(19,21),(17,20),(16,19),(15,17),(14,19),(13,18),(12,17),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,8),(3,6),(2,5),(1,2)] (by decide +kernel) s116_a1660
lemma s168 : SubRefuteFrom 53687094450 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(33,34),(32,34),(31,34),(28,29),(27,28),(26,27),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,9),(7,8),(3,4),(2,4),(1,4)] (by decide +kernel) s1_a2481
abbrev Ls169 := [(28353496730,7),(28353496704,6),(838864050,5),(45801799722,5),(53687094450,4),(61069066296,4)]
abbrev Is169 := mI 63250108090 8623490586 Ls169 INP_ALL
abbrev fs169 (k : ℕ) (s : St) := !noptF 63250108090 8623490586 54626617504 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs169 := mkR 0x7fffffffffffffff 0x820820820 0x8e38a2860 7 Is169
lemma cs169 : cS 63250108090 8623490586 54626617504 0x7fffffffffffffff 0x820820820 0x8e38a2860 7 Ls169 = true := by decide +kernel
lemma os169 : rs169.all (fs169 7) = true := by decide +kernel
lemma s169 : SubRefuteFrom 63250108090 INP_ALL 7 := pS cs169 (bc s167 (bc s134 (bc s74 (bc s0 (bc s168 (bc s5 ball_nil)))))) os169
lemma s286 : SR 771754926 2047 6 := tF (M' := 50163875886) (A' := (inpA 945)) [(34,35),(31,34),(30,34),(29,31),(28,33),(27,30),(26,32),(25,28),(24,32),(23,31),(22,30),(21,28),(20,24),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,10),(1,3)] (by decide +kernel) s3_a945
lemma s76 : SR 905973174 2047 6 := tF (M' := 50163875886) (A' := (inpA 945)) [(34,35),(33,34),(31,33),(30,34),(29,31),(28,33),(26,32),(25,30),(24,32),(23,31),(22,30),(21,27),(20,24),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,9),(3,4),(1,4)] (by decide +kernel) s3_a945
lemma s288 : SR 65431146300 2047 6 := tF (M' := 58902183990) (A' := (inpA 3481)) [(32,35),(31,33),(29,32),(28,34),(27,33),(26,32),(25,33),(23,28),(21,23),(20,34),(19,21),(18,22),(17,21),(16,20),(15,19),(14,18),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(5,27),(4,9),(2,33),(1,3)] (by decide +kernel) s15_a3481
lemma s287 : SR 61069069880 2047 4 := tF (M' := 57996214326) (A' := (inpA 3465)) [(34,35),(33,35),(32,35),(31,34),(30,31),(29,30),(28,34),(27,28),(26,34),(25,28),(24,34),(23,28),(22,34),(20,34),(19,33),(18,20),(17,19),(16,18),(15,17),(14,16),(13,15),(12,14),(11,13),(10,12),(9,33),(8,33),(7,33),(6,33),(5,27),(4,9),(2,33),(1,3)] (by decide +kernel) s12_a3465
abbrev Ls289 := [(63250108090,8),(50163875886,7),(771754926,7),(905973174,7),(63250104378,7),(28353496704,6),(65431146300,7),(838864050,5),(61069069880,5),(872418612,4),(47982837804,4),(53687094450,4),(55834578228,4)]
abbrev Is289 := mI 67612184510 8623490590 Ls289 (inpA 2047)
abbrev fs289 (k : ℕ) (s : St) := !noptF 67612184510 8623490590 58988693920 0xffffffffffffffffffffffff 0x20820820820820820820 k s.ls s.pz s.ws
abbrev rs289 := mkR 0xffffffffffffffffffffffff 0x20820820820820820820 0x259659649228e28a28a1 9 Is289
lemma cs289 : cS 67612184510 8623490590 58988693920 0xffffffffffffffffffffffff 0x20820820820820820820 0x259659649228e28a28a1 9 Ls289 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js289_0 : (rs289.take 4).all (fs289 9) = true := by decide +kernel
abbrev Hx6 : List St := (rs289.drop 4)
abbrev Cx6 : List St := (Hx6.flatMap (kidsL 67612184510 0xffffffffffffffffffffffff 0x20820820820820820820 8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx6c_0 : (Cx6.take 19).all (fs289 8) = true := by decide +kernel
lemma jx6c_1 : (Cx6.drop 19).all (fs289 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx6 : Cx6.all (fs289 8) = true := all_first Cx6 (fs289 8) 19 jx6c_0 jx6c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx6 : Hx6.all (fun s => !isGoalW 8623490590 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex6 : Hx6.all (fs289 9) = true := expand_refute 67612184510 8623490590 58988693920 0xffffffffffffffffffffffff 0x20820820820820820820 6 Hx6 gx6 hx6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os289 : rs289.all (fs289 9) = true := all_first rs289 (fs289 9) 4 js289_0 ex6
lemma s190_a2047 : SR 55834578228 2047 3 := mS (by decide +kernel) s190
lemma s168_a2047 : SR 53687094450 2047 3 := mS (by decide +kernel) s168
lemma s75_a2047 : SR 872418612 2047 3 := mS (by decide +kernel) s75
lemma s74_a2047 : SR 838864050 2047 4 := mS (by decide +kernel) s74
lemma s134_a2047 : SR 28353496704 2047 5 := mS (by decide +kernel) s134
lemma s169_a2047 : SR 63250108090 2047 7 := mS (by decide +kernel) s169
lemma s289 : SR 67612184510 2047 9 := pS cs289 (bc s169_a2047 (bc s3 (bc s286 (bc s76 (bc s6 (bc s134_a2047 (bc s288 (bc s74_a2047 (bc s287 (bc s75_a2047 (bc s2_a2047 (bc s168_a2047 (bc s190_a2047 ball_nil))))))))))))) os289
lemma s169_a3763 : SR 63250108090 3763 7 := mS (by decide +kernel) s169
lemma s291 : SubRefuteFrom 63265312384 INP_ALL 7 := tF (M' := 63250108090) (A' := (inpA 3763)) [(22,23),(21,23),(20,22),(19,21),(18,19),(17,23),(16,22),(15,21),(14,19),(13,23),(12,22),(8,21),(6,19),(5,23),(4,22),(3,21),(2,19),(1,19)] (by decide +kernel) s169_a3763
lemma s185 : SubRefuteFrom 715655808 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(32,34),(31,33),(30,33),(29,32),(28,32),(27,30),(26,31),(25,26),(24,30),(23,28),(22,26),(21,24),(20,22),(19,20),(11,23),(10,23),(9,19),(8,23),(7,21),(6,19),(5,23),(4,21),(3,19),(2,21),(1,21)] (by decide +kernel) s0_a2737
lemma s83 : SubRefuteFrom 851971200 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(33,34),(32,34),(31,32),(30,33),(29,30),(28,32),(27,31),(26,31),(25,27),(24,30),(23,27),(22,26),(21,24),(20,21),(19,20),(11,19),(10,23),(9,19),(8,23),(7,22),(6,19),(5,23),(4,22),(3,19),(2,22),(1,22)] (by decide +kernel) s0_a2737
lemma s292 : SR 53700201650 2047 4 := tF (M' := 57996214326) (A' := (inpA 3465)) [(31,34),(30,32),(29,30),(28,29),(27,28),(26,27),(25,26),(24,25),(23,31),(21,24),(20,21),(19,22),(18,21),(17,20),(16,18),(15,17),(14,16),(13,15),(12,14),(11,13),(10,12),(7,10),(6,10),(5,34),(4,22),(3,10),(2,10),(1,4)] (by decide +kernel) s12_a3465
abbrev Ls293 := [(63265312384,8),(63250104378,7),(715655808,5),(851971200,5),(45812809728,5),(53700201650,5),(54539059250,5),(61083746360,5)]
abbrev Is293 := mI 63265312442 8630306330 Ls293 (inpA 2047)
abbrev fs293 (k : ℕ) (s : St) := !noptF 63265312442 8630306330 54635006112 0xfffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs293 := mkR 0xfffffffffffffffffffffffff 0x820820820820 0x8e38e38e3860 8 Is293
lemma cs293 : cS 63265312442 8630306330 54635006112 0xfffffffffffffffffffffffff 0x820820820820 0x8e38e38e3860 8 Ls293 = true := by decide +kernel
lemma os293 : rs293.all (fs293 8) = true := by decide +kernel
lemma s83_a2047 : SR 851971200 2047 4 := mS (by decide +kernel) s83
lemma s185_a2047 : SR 715655808 2047 4 := mS (by decide +kernel) s185
lemma s291_a2047 : SR 63265312384 2047 7 := mS (by decide +kernel) s291
lemma s293 : SR 63265312442 2047 8 := pS cs293 (bc s291_a2047 (bc s6 (bc s185_a2047 (bc s83_a2047 (bc s7_a2047 (bc s292 (bc s282 (bc s16 ball_nil)))))))) os293
lemma s294 : SR 57996217782 2047 6 := tF (M' := 58902183990) (A' := (inpA 3481)) [(31,34),(29,32),(27,29),(26,28),(25,26),(24,28),(23,31),(21,27),(20,25),(19,22),(18,26),(17,25),(16,24),(15,21),(14,18),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,9),(5,34),(4,22),(2,10),(1,4)] (by decide +kernel) s15_a3481
lemma s295 : SR 58902183990 2047 6 := tF (M' := 58902183990) (A' := (inpA 3481)) [(29,32),(23,34),(20,28),(5,31),(4,19),(2,25)] (by decide +kernel) s15_a3481
abbrev Ls296 := [(67612184510,10),(63265312442,9),(50163875886,7),(63265308672,7),(57996217782,7),(58902183990,7),(65446871100,7),(715655808,5),(851971200,5)]
abbrev Is296 := mI 67628437438 8630306334 Ls296 (inpA 2047)
abbrev fs296 (k : ℕ) (s : St) := !noptF 67628437438 8630306334 58998131104 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs296 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x259638e38e3860 10 Is296
lemma cs296 : cS 67628437438 8630306334 58998131104 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x259638e38e3860 10 Ls296 = true := by decide +kernel
abbrev Hx7 : List St := (rs296.drop 0)
abbrev Cx7 : List St := (Hx7.flatMap (kidsL 67628437438 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx7 : Cx7.all (fs296 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx7 : Hx7.all (fun s => !isGoalW 8630306334 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex7 : Hx7.all (fs296 10) = true := expand_refute 67628437438 8630306334 58998131104 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820 7 Hx7 gx7 hx7
lemma os296 : rs296.all (fs296 10) = true := ex7
lemma s296 : SR 67628437438 2047 10 := pS cs296 (bc s289 (bc s293 (bc s3 (bc s10 (bc s294 (bc s295 (bc s19 (bc s185_a2047 (bc s83_a2047 ball_nil))))))))) os296
lemma s297 : SubRefuteFrom 922975735 INP_ALL 9 := tF (M' := 51254587439) (A' := (inpA 3061)) [(34,35),(33,34),(32,33),(31,32),(30,34),(28,34),(27,28),(23,33),(22,32),(21,31),(20,30),(19,27),(18,23),(16,22),(15,16),(11,21),(10,20),(9,19),(8,18),(7,15),(6,9),(3,4)] (by decide +kernel) s492_a3061
lemma s123_a1276 : SR 20724920320 1276 6 := mS (by decide +kernel) s123
lemma s301 : SubRefuteFrom 7633661959 INP_ALL 6 := tF (M' := 20724920320) (A' := (inpA 1276)) [(33,34),(32,33),(30,31),(27,28),(26,27),(24,25),(21,22),(20,21),(19,20),(18,19),(17,20),(16,17),(15,19),(14,18),(13,15),(12,16),(11,17),(10,16),(9,15),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,3)] (by decide +kernel) s123_a1276
lemma s153 : SubRefuteFrom 20719939603 INP_ALL 6 := tF (M' := 20724920320) (A' := (inpA 1276)) [(30,31),(24,25),(21,22),(20,21),(19,20),(18,20),(17,20),(16,19),(15,19),(14,18),(13,17),(12,14),(11,17),(10,15),(9,14),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,3),(0,2)] (by decide +kernel) s123_a1276
lemma s303 : SubRefuteFrom 20719862995 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(32,33),(30,34),(29,34),(28,32),(27,28),(26,29),(24,27),(23,31),(22,27),(21,25),(20,26),(19,20),(18,19),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,9),(3,8),(2,5),(1,3),(0,2)] (by decide +kernel) s130_a2808
lemma s222 : SubRefuteFrom 369190272 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(32,34),(31,33),(30,33),(29,31),(28,32),(27,28),(26,31),(24,30),(23,29),(22,27),(21,24),(20,23),(19,22),(18,21),(17,19),(16,20),(15,16),(14,19),(12,18),(11,17),(10,15),(9,12),(8,11),(7,9)] (by decide +kernel) s42_a2740
lemma s298 : SubRefuteFrom 7516221447 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(32,34),(31,32),(30,33),(29,30),(28,29),(27,32),(26,28),(25,27),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(5,32),(4,5),(3,4),(2,4),(1,14),(0,3)] (by decide +kernel) s0_a2737
lemma s151 : SubRefuteFrom 20401172499 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(32,33),(31,34),(30,32),(29,30),(28,29),(27,34),(26,28),(25,26),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,15),(12,14),(5,34),(4,5),(3,4),(2,3),(1,16),(0,2)] (by decide +kernel) s0_a2737
abbrev Ls304 := [(385971671,9),(7633661959,7),(20719939603,7),(20719862995,7),(20719940800,7),(352322901,6),(369190272,6),(7516221447,5),(20401172499,5)]
abbrev Is304 := mI 25082033623 50418710 Ls304 INP_ALL
abbrev fs304 (k : ℕ) (s : St) := !noptF 25082033623 50418710 25031614913 0x7ffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs304 := mkR 0x7ffffffffffffffffffffffff 0x20820820820820 0x249238e28a28a0 9 Is304
lemma cs304 : cS 25082033623 50418710 25031614913 0x7ffffffffffffffffffffffff 0x20820820820820 0x249238e28a28a0 9 Ls304 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os304 : rs304.all (fs304 9) = true := by decide +kernel
lemma s304 : SubRefuteFrom 25082033623 INP_ALL 9 := pS cs304 (bc s232 (bc s301 (bc s153 (bc s303 (bc s165 (bc s108 (bc s222 (bc s298 (bc s151 ball_nil))))))))) os304
abbrev Ls305 := [(922975735,10),(25082033623,10),(352408917,7),(54526156850,7),(20719862995,7),(38168309795,7)]
abbrev Is305 := mI 59978776055 50549782 Ls305 INP_ALL
abbrev fs305 (k : ℕ) (s : St) := !noptF 59978776055 50549782 59928226273 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs305 := mkR 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 0x8e38e3820 10 Is305
lemma cs305 : cS 59978776055 50549782 59928226273 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 0x8e38e3820 10 Ls305 = true := by decide +kernel
abbrev Hx8 : List St := (rs305.drop 0)
abbrev Cx8 : List St := (Hx8.flatMap (kidsL 59978776055 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx8c_0 : (Cx8.take 17).all (fs305 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx8c_1 : (Cx8.drop 17).all (fs305 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx8 : Cx8.all (fs305 9) = true := all_first Cx8 (fs305 9) 17 jx8c_0 jx8c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx8 : Hx8.all (fun s => !isGoalW 50549782 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex8 : Hx8.all (fs305 10) = true := expand_refute 59978776055 50549782 59928226273 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 7 Hx8 gx8 hx8
lemma os305 : rs305.all (fs305 10) = true := ex8
lemma s305 : SubRefuteFrom 59978776055 INP_ALL 10 := pS cs305 (bc s297 (bc s304 (bc s193 (bc s35 (bc s303 (bc s161 ball_nil)))))) os305
lemma s195_a3959 : SR 66521915261 3959 9 := mS (by decide +kernel) s195
lemma s308 : SubRefuteFrom 66537902141 INP_ALL 9 := tF (M' := 66521915261) (A' := (inpA 3959)) [(21,23),(20,22),(19,21),(18,20),(13,18),(11,23),(10,22),(9,21),(8,20),(7,18),(6,18)] (by decide +kernel) s195_a3959
abbrev Ls309 := [(906194358,9)]
abbrev Is309 := mI 1040445374 33801758 Ls309 (inpA 2047)
abbrev fs309 (k : ℕ) (s : St) := !noptF 1040445374 33801758 1006643616 0x7ffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs309 := mkR 0x7ffffffffffffffffffffffff 0x20 0x20 9 Is309
lemma cs309 : cS 1040445374 33801758 1006643616 0x7ffffffffffffffffffffffff 0x20 0x20 9 Ls309 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os309 : rs309.all (fs309 9) = true := by decide +kernel
lemma s309 : SR 1040445374 2047 9 := pS cs309 (bc s78 ball_nil) os309
lemma s311 : SR 855850227 2047 8 := tF (M' := 46903767040) (A' := (inpA 2780)) [(34,35),(33,34),(32,34),(31,32),(30,33),(29,32),(28,33),(27,28),(26,32),(24,26),(23,30),(22,31),(21,26),(20,30),(19,24),(18,20),(17,22),(16,27),(15,16),(14,26),(13,28),(12,14),(11,23),(10,22),(9,21),(8,20),(7,19),(6,18),(5,15),(4,14),(3,9),(2,8),(1,3),(0,2)] (by decide +kernel) s458_a2780
abbrev Ls312 := [(855850227,9)]
abbrev Is312 := mI 990101243 50566682 Ls312 (inpA 2047)
abbrev fs312 (k : ℕ) (s : St) := !noptF 990101243 50566682 939534561 0x7ffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs312 := mkR 0x7ffffffffffffffffffffffff 0x20 0x20 9 Is312
lemma cs312 : cS 990101243 50566682 939534561 0x7ffffffffffffffffffffffff 0x20 0x20 9 Ls312 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os312 : rs312.all (fs312 9) = true := by decide +kernel
lemma s312 : SR 990101243 2047 9 := pS cs312 (bc s311 ball_nil) os312
lemma s384 : SubRefuteFrom 25087967255 INP_ALL 7 := tF (M' := 63250108090) (A' := (inpA 3763)) [(32,35),(31,33),(30,33),(29,30),(28,34),(26,29),(25,27),(24,27),(22,34),(21,34),(20,28),(19,34),(18,22),(17,19),(16,28),(15,34),(14,22),(13,19),(12,28),(11,34),(10,22),(9,19),(8,28),(7,28),(5,31),(4,19),(3,25),(2,5),(1,25),(0,3)] (by decide +kernel) s169_a3763
abbrev Ls462 := [(16361717775,9),(25087967255,8),(27262976025,6),(27269529600,6)]
abbrev Is462 := mI 33814216735 8647082014 Ls462 (inpA 4063)
abbrev fs462 (k : ℕ) (s : St) := !noptF 33814216735 8647082014 25167134721 0xfffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs462 := mkR 0xfffffffffffffffffffffffff 0x820820 0x8e3860 9 Is462
lemma cs462 : cS 33814216735 8647082014 25167134721 0xfffffffffffffffffffffffff 0x820820 0x8e3860 9 Ls462 = true := by decide +kernel
lemma os462 : rs462.all (fs462 9) = true := by decide +kernel
lemma s115_a4063 : SR 27269529600 4063 5 := mS (by decide +kernel) s115
lemma s147_a4063 : SR 27262976025 4063 5 := mS (by decide +kernel) s147
lemma s384_a4063 : SR 25087967255 4063 7 := mS (by decide +kernel) s384
lemma s462 : SR 33814216735 4063 9 := pS cs462 (bc s461 (bc s384_a4063 (bc s147_a4063 (bc s115_a4063 ball_nil)))) os462
lemma s462_a2009 : SR 33814216735 2009 9 := mS (by decide +kernel) s462
lemma s313 : SR 63265549952 2047 9 := tF (M' := 33814216735) (A' := (inpA 2009)) [(32,35),(29,30),(28,33),(27,28),(26,31),(25,27),(24,25),(23,26),(22,27),(21,34),(20,34),(19,22),(18,28),(17,24),(16,20),(15,18),(13,15),(12,15),(11,21),(10,27),(8,15),(7,33),(6,21),(5,27),(4,9),(3,15),(2,33),(1,21),(0,27)] (by decide +kernel) s462_a2009
lemma s316 : SR 323826880 3071 8 := tF (M' := 11998638080) (A' := (inpA 252)) [(32,33),(31,32),(30,32),(29,32),(28,31),(27,28),(26,30),(23,29),(22,27),(21,22),(20,26),(17,23),(16,21),(15,16),(14,20),(11,17),(10,15),(9,14),(8,11),(7,9),(6,8)] (by decide +kernel) s322_a252
lemma s57_a2762 : SR 732695232 2762 7 := mS (by decide +kernel) s57
lemma s317 : SR 20719940800 3071 7 := tF (M' := 732695232) (A' := (inpA 2762)) [(33,34),(32,34),(30,31),(29,34),(28,30),(27,28),(26,31),(25,31),(24,25),(23,30),(22,24),(21,24),(19,31),(18,19),(17,19),(16,18),(15,17),(14,15),(13,14),(12,31),(11,31),(10,25),(9,25),(7,13),(6,7)] (by decide +kernel) s57_a2762
lemma s318 : SR 20724843712 3071 7 := tF (M' := 732695232) (A' := (inpA 2762)) [(33,34),(32,34),(29,34),(28,31),(27,28),(26,30),(25,30),(23,31),(22,30),(21,25),(20,30),(17,30),(16,30),(15,30),(14,30),(13,30),(12,30),(11,30),(10,24),(9,24),(7,18)] (by decide +kernel) s57_a2762
abbrev Ls319 := [(323826880,9),(20719940800,8),(20724843712,8),(20724920320,7),(20406153216,5)]
abbrev Is319 := mI 20724921536 55120896 Ls319 (inpA 3071)
abbrev fs319 (k : ℕ) (s : St) := !noptF 20724921536 55120896 20669800640 0xffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs319 := mkR 0xffffffffffffff 0x20820820 0x248a1860 9 Is319
lemma cs319 : cS 20724921536 55120896 20669800640 0xffffffffffffff 0x20820820 0x248a1860 9 Ls319 = true := by decide +kernel
abbrev Hx9 : List St := (rs319.drop 0)
abbrev Cx9 : List St := (Hx9.flatMap (kidsL 20724921536 0xffffffffffffff 0x20820820 8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx9 : Cx9.all (fs319 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx9 : Hx9.all (fun s => !isGoalW 55120896 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex9 : Hx9.all (fs319 9) = true := expand_refute 20724921536 55120896 20669800640 0xffffffffffffff 0x20820820 6 Hx9 gx9 hx9
lemma os319 : rs319.all (fs319 9) = true := ex9
lemma s120_a3071 : SR 20406153216 3071 4 := mS (by decide +kernel) s120
lemma s123_a3071 : SR 20724920320 3071 6 := mS (by decide +kernel) s123
lemma s319 : SR 20724921536 3071 9 := pS cs319 (bc s316 (bc s317 (bc s318 (bc s123_a3071 (bc s120_a3071 ball_nil))))) os319
lemma s325 : SR 187478720 3583 8 := tF (M' := 11998638080) (A' := (inpA 252)) [(32,33),(30,32),(29,32),(28,31),(26,30),(23,29),(22,28),(20,26),(17,23),(16,22),(14,20),(11,17),(10,16),(9,14),(8,11),(7,10),(6,8)] (by decide +kernel) s322_a252
lemma s327 : SR 11995754507 3583 8 := tF (M' := 11998638080) (A' := (inpA 252)) [(30,31),(24,25),(20,21),(18,20),(17,20),(16,19),(15,18),(14,18),(13,17),(12,16),(11,17),(10,16),(9,14),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,2)] (by decide +kernel) s322_a252
abbrev Is328 := mI 7633661959 50352134 Lnil (inpA 3807)
abbrev fs328 (k : ℕ) (s : St) := !noptF 7633661959 50352134 7583309825 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs328 := mkR 0xfffffffff 0 0 7 Is328
lemma cs328 : cS 7633661959 50352134 7583309825 0xfffffffff 0 0 7 Lnil = true := by decide +kernel
lemma os328 : rs328.all (fs328 7) = true := by decide +kernel
lemma s328 : SR 7633661959 3807 7 := pS cs328 ball_nil os328
lemma s329 : SubRefuteFrom 15267323904 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(32,34),(28,29),(26,28),(16,17),(14,16)] (by decide +kernel) s42_a2740
abbrev Ls330 := [(7633661959,8),(14176747533,6),(15267323904,6)]
abbrev Is330 := mI 16357847055 8640319502 Ls330 (inpA 3807)
abbrev fs330 (k : ℕ) (s : St) := !noptF 16357847055 8640319502 7717527553 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs330 := mkR 0x7fffffffffffffff 0x20820 0x238e1 9 Is330
lemma cs330 : cS 16357847055 8640319502 7717527553 0x7fffffffffffffff 0x20820 0x238e1 9 Ls330 = true := by decide +kernel
abbrev Hx10 : List St := (rs330.drop 0)
abbrev Cx10 : List St := (Hx10.flatMap (kidsL 16357847055 0x7fffffffffffffff 0x20820 8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx10 : Cx10.all (fs330 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx10 : Hx10.all (fun s => !isGoalW 8640319502 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex10 : Hx10.all (fs330 9) = true := expand_refute 16357847055 8640319502 7717527553 0x7fffffffffffffff 0x20820 6 Hx10 gx10 hx10
lemma os330 : rs330.all (fs330 9) = true := ex10
lemma s329_a3807 : SR 15267323904 3807 5 := mS (by decide +kernel) s329
lemma s188_a3807 : SR 14176747533 3807 5 := mS (by decide +kernel) s188
lemma s330 : SR 16357847055 3807 9 := pS cs330 (bc s328 (bc s188_a3807 (bc s329_a3807 ball_nil))) os330
lemma s60_a2766 : SR 732871360 2766 9 := mS (by decide +kernel) s60
lemma s333 : SR 255652800 4079 9 := tF (M' := 732871360) (A' := (inpA 2766)) [(28,29),(26,28),(22,23),(20,22),(16,17),(14,16),(10,11),(8,10)] (by decide +kernel) s60_a2766
lemma s65_a1716 : SR 63265546240 1716 9 := mS (by decide +kernel) s65
lemma s341 : SR 32723558400 3831 9 := tF (M' := 63265546240) (A' := (inpA 1716)) [(32,35),(26,29),(20,23),(14,17)] (by decide +kernel) s65_a1716
abbrev Ls342 := [(32723558400,10)]
abbrev Is342 := mI 67628691390 8630552094 Ls342 (inpA 3831)
abbrev fs342 (k : ℕ) (s : St) := !noptF 67628691390 8630552094 58998139296 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs342 := mkR 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x22 12 Is342
lemma cs342 : cS 67628691390 8630552094 58998139296 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x22 12 Ls342 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os342 : rs342.all (fs342 12) = true := by decide +kernel
lemma s342 : SR 67628691390 3831 12 := pS cs342 (bc s341 ball_nil) os342
lemma s56_a718 : SR 187478720 718 8 := mS (by decide +kernel) s56
lemma s345 : SR 119304199 4091 8 := tF (M' := 187478720) (A' := (inpA 718)) [(26,27),(25,26),(24,26),(21,25),(20,21),(19,24),(18,26),(15,18),(14,15),(13,20),(12,19),(9,19),(8,9),(7,18),(6,20),(5,8),(4,7),(3,6),(2,5),(1,4),(0,3)] (by decide +kernel) s56_a718
lemma s330_a725 : SR 16357847055 725 9 := mS (by decide +kernel) s330
lemma s347 : SR 385971671 3837 9 := tF (M' := 16357847055) (A' := (inpA 725)) [(30,33),(29,33),(28,32),(27,28),(23,31),(22,30),(21,29),(20,27),(19,23),(18,22),(17,21),(16,20),(15,16),(11,19),(10,18),(9,17),(8,15),(7,11),(6,9),(3,4)] (by decide +kernel) s330_a725
lemma s356 : SubRefuteFrom 15267323918 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(32,34),(30,31),(26,28),(24,25),(21,22),(20,22),(19,21),(17,20),(16,17),(15,16),(14,19),(13,18),(12,16),(11,17),(10,16),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4)] (by decide +kernel) s116_a1660
abbrev Ls348 := [(838864050,5)]
abbrev Is348 := mI 905973174 33555478 Ls348 INP_ALL
abbrev fs348 (k : ℕ) (s : St) := !noptF 905973174 33555478 872417696 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs348 := mkR 0x7ffffffff 0x20 0x20 5 Is348
lemma cs348 : cS 905973174 33555478 872417696 0x7ffffffff 0x20 0x20 5 Ls348 = true := by decide +kernel
lemma os348 : rs348.all (fs348 5) = true := by decide +kernel
lemma s348 : SubRefuteFrom 905973174 INP_ALL 5 := pS cs348 (bc s74 ball_nil) os348
lemma s348_a3475 : SR 905973174 3475 5 := mS (by decide +kernel) s348
lemma s357 : SubRefuteFrom 50163875886 INP_ALL 5 := tF (M' := 905973174) (A' := (inpA 3475)) [(34,35),(33,35),(31,35),(30,33),(29,35),(28,31),(26,32),(25,33),(24,26),(23,29),(22,25),(21,27),(20,26),(19,29),(18,25),(17,27),(16,26),(15,29),(14,25),(13,27),(12,26),(11,29),(10,25),(9,27),(8,26),(7,27),(3,4),(1,3)] (by decide +kernel) s348_a3475
lemma s268 : SubRefuteFrom 234938382 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(26,27),(25,26),(24,25),(23,27),(22,26),(21,25),(20,25),(19,25),(17,25),(15,17),(14,16),(5,26),(3,5),(2,4),(1,14)] (by decide +kernel) s23_a3213
abbrev Ls358 := [(15267323918,7),(41439879206,7),(637689894,6),(15267323904,6),(50163875886,6),(40802344998,5),(234938382,5)]
abbrev Is358 := mI 50164064302 8623669262 Ls358 (inpA 3839)
abbrev fs358 (k : ℕ) (s : St) := !noptF 50164064302 8623669262 41540395040 0xffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs358 := mkR 0xffffffffffffffff 0x20820820820 0x238e28a2861 8 Is358
lemma cs358 : cS 50164064302 8623669262 41540395040 0xffffffffffffffff 0x20820820820 0x238e28a2861 8 Ls358 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os358 : rs358.all (fs358 8) = true := by decide +kernel
lemma s268_a3839 : SR 234938382 3839 4 := mS (by decide +kernel) s268
lemma s25_a3839 : SR 40802344998 3839 4 := mS (by decide +kernel) s25
lemma s357_a3839 : SR 50163875886 3839 5 := mS (by decide +kernel) s357
lemma s329_a3839 : SR 15267323904 3839 5 := mS (by decide +kernel) s329
lemma s32_a3839 : SR 637689894 3839 5 := mS (by decide +kernel) s32
lemma s33_a3839 : SR 41439879206 3839 6 := mS (by decide +kernel) s33
lemma s356_a3839 : SR 15267323918 3839 6 := mS (by decide +kernel) s356
lemma s358 : SR 50164064302 3839 8 := pS cs358 (bc s356_a3839 (bc s33_a3839 (bc s32_a3839 (bc s329_a3839 (bc s357_a3839 (bc s25_a3839 (bc s268_a3839 ball_nil))))))) os358
lemma s358_a2741 : SR 50164064302 2741 8 := mS (by decide +kernel) s358
lemma s349 : SR 906194358 3839 8 := tF (M' := 50164064302) (A' := (inpA 2741)) [(34,35),(33,34),(31,33),(30,34),(28,33),(27,28),(24,32),(23,31),(22,30),(21,27),(20,24),(19,23),(18,22),(16,21),(15,16),(12,20),(11,19),(10,18),(9,15),(8,12),(7,9),(3,4)] (by decide +kernel) s358_a2741
abbrev Is350 := mI 5857302 4800534 Lnil (inpA 3839)
abbrev fs350 (k : ℕ) (s : St) := !noptF 5857302 4800534 1056768 0x3fff 0 k s.ls s.pz s.ws
abbrev rs350 := mkR 0x3fff 0 0 5 Is350
lemma cs350 : cS 5857302 4800534 1056768 0x3fff 0 0 5 Lnil = true := by decide +kernel
lemma os350 : rs350.all (fs350 5) = true := by decide +kernel
lemma s350 : SR 5857302 3839 5 := pS cs350 ball_nil os350
lemma s101 : SubRefuteFrom 374867328 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(32,34),(31,32),(30,33),(28,32),(26,31),(25,30),(24,30),(23,29),(22,27),(21,24),(20,23),(19,21),(10,19),(9,19),(8,20),(7,22),(6,19),(5,20),(4,22),(3,19),(2,22),(1,22)] (by decide +kernel) s0_a2737
lemma s137_a754 : SR 11995710144 754 3 := mS (by decide +kernel) s137
lemma s351 : SubRefuteFrom 647651328 INP_ALL 3 := tF (M' := 11995710144) (A' := (inpA 754)) [(32,33),(31,32),(29,32),(28,31),(27,28),(26,30),(25,27),(24,27),(23,28),(22,27),(21,24),(20,22),(19,21),(17,19),(16,19),(15,19),(14,20),(13,23),(12,19),(11,20),(10,23),(9,19),(8,20),(7,23),(6,20)] (by decide +kernel) s137_a754
abbrev Ls352 := [(647651328,4)]
abbrev Is352 := mI 647653760 34226176 Ls352 INP_ALL
abbrev fs352 (k : ℕ) (s : St) := !noptF 647653760 34226176 613427584 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs352 := mkR 0xffffffff 0x20 0x20 4 Is352
lemma cs352 : cS 647653760 34226176 613427584 0xffffffff 0x20 0x20 4 Ls352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os352 : rs352.all (fs352 4) = true := by decide +kernel
lemma s352 : SubRefuteFrom 647653760 INP_ALL 4 := pS cs352 (bc s351 ball_nil) os352
abbrev Ls353 := [(906194358,9),(5857302,6),(10117158,6),(374956032,6),(374867328,5),(647653760,5)]
abbrev Is353 := mI 920350134 38487062 Ls353 (inpA 3839)
abbrev fs353 (k : ℕ) (s : St) := !noptF 920350134 38487062 881863072 0xfffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs353 := mkR 0xfffffffffffffffffffffffff 0x820820820 0x9248e38e0 9 Is353
lemma cs353 : cS 920350134 38487062 881863072 0xfffffffffffffffffffffffff 0x820820820 0x9248e38e0 9 Ls353 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os353 : rs353.all (fs353 9) = true := by decide +kernel
lemma s352_a3839 : SR 647653760 3839 4 := mS (by decide +kernel) s352
lemma s101_a3839 : SR 374867328 3839 4 := mS (by decide +kernel) s101
lemma s30_a3839 : SR 374956032 3839 5 := mS (by decide +kernel) s30
lemma s22_a3839 : SR 10117158 3839 5 := mS (by decide +kernel) s22
lemma s353 : SR 920350134 3839 9 := pS cs353 (bc s349 (bc s350 (bc s22_a3839 (bc s30_a3839 (bc s101_a3839 (bc s352_a3839 ball_nil)))))) os353
abbrev Ls354 := [(920350134,10)]
abbrev Is354 := mI 1056698302 40617502 Ls354 (inpA 3839)
abbrev fs354 (k : ℕ) (s : St) := !noptF 1056698302 40617502 1016080800 0x3ffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs354 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x20 0x20 10 Is354
lemma cs354 : cS 1056698302 40617502 1016080800 0x3ffffffffffffffffffffffffffffffffffffff 0x20 0x20 10 Ls354 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os354 : rs354.all (fs354 10) = true := by decide +kernel
lemma s354 : SR 1056698302 3839 10 := pS cs354 (bc s353 ball_nil) os354
lemma s355 : SR 32723558400 3839 8 := tF (M' := 16361717775) (A' := (inpA 985)) [(31,34),(30,31),(26,31),(25,28),(24,25),(22,28),(21,27),(20,34),(19,22),(18,28),(16,27),(14,33),(13,21),(12,27),(11,15),(10,33),(9,21),(8,27),(7,15),(6,33),(5,21),(4,27),(3,15),(2,33),(1,21),(0,27)] (by decide +kernel) s461_a985
abbrev Ls359 := [(32723558400,9),(50164064302,9)]
abbrev Is359 := mI 67628687422 8630550558 Ls359 (inpA 3839)
abbrev fs359 (k : ℕ) (s : St) := !noptF 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs359 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x861 10 Is359
lemma cs359 : cS 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x861 10 Ls359 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os359 : rs359.all (fs359 10) = true := by decide +kernel
lemma s359 : SR 67628687422 3839 10 := pS cs359 (bc s355 (bc s358 ball_nil)) os359
abbrev Ls360 := [(50164064302,9),(906194358,9)]
abbrev Is360 := mI 67612438462 8623736350 Ls360 (inpA 3839)
abbrev fs360 (k : ℕ) (s : St) := !noptF 67612438462 8623736350 58988702112 0xfffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs360 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x861 10 Is360
lemma cs360 : cS 67612438462 8623736350 58988702112 0xfffffffffffffffffffffffffffffffffffffff 0x820 0x861 10 Ls360 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os360 : rs360.all (fs360 10) = true := by decide +kernel
lemma s360 : SR 67612438462 3839 10 := pS cs360 (bc s358 (bc s349 ball_nil)) os360
abbrev Ls362 := [(391999511,9),(16357847055,9),(29451202560,9)]
abbrev Is362 := mI 33814343711 8647200798 Ls362 INP_ALL
abbrev fs362 (k : ℕ) (s : St) := !noptF 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs362 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10 Is362
lemma cs362 : cS 33814343711 8647200798 25167142913 0x3ffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10 Ls362 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os362 : rs362.all (fs362 10) = true := by decide +kernel
lemma s362 : SubRefuteFrom 33814343711 INP_ALL 10 := pS cs362 (bc s221 (bc s361 (bc s128 ball_nil))) os362
lemma s141_a1786 : SR 29451093696 1786 8 := mS (by decide +kernel) s141
lemma s166 : SubRefuteFrom 29444126400 INP_ALL 8 := tF (M' := 29451093696) (A' := (inpA 1786)) [(30,31),(24,25),(20,22),(19,21),(18,21),(17,21),(16,20),(15,19),(14,18),(13,17),(12,14),(6,7)] (by decide +kernel) s141_a1786
abbrev Ls363 := [(16357847055,9),(385971671,9),(29444126400,9)]
abbrev Is363 := mI 33806219231 8640386590 Ls363 INP_ALL
abbrev fs363 (k : ℕ) (s : St) := !noptF 33806219231 8640386590 25165832641 0xfffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs363 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10 Is363
lemma cs363 : cS 33806219231 8640386590 25165832641 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10 Ls363 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os363 : rs363.all (fs363 10) = true := by decide +kernel
lemma s363 : SubRefuteFrom 33806219231 INP_ALL 10 := pS cs363 (bc s361 (bc s232 (bc s166 ball_nil))) os363
lemma s371 : SubRefuteFrom 33814345664 INP_ALL 10 := tF (M' := 64356335296) (A' := (inpA 3838)) [(32,35),(26,29),(20,23),(14,17),(8,11)] (by decide +kernel) s146_a3838
lemma s375 : SubRefuteFrom 29444015835 INP_ALL 8 := tF (M' := 29451093696) (A' := (inpA 1786)) [(20,22),(19,21),(17,21),(16,20),(15,19),(14,18),(13,17),(12,16),(11,15),(8,14),(5,13),(4,12),(3,11),(2,8),(1,5),(0,2)] (by decide +kernel) s141_a1786
lemma s377 : SubRefuteFrom 32723437440 INP_ALL 7 := tF (M' := 63250108090) (A' := (inpA 3763)) [(32,35),(26,29),(21,22),(20,22),(19,21),(18,19),(17,20),(16,22),(15,21),(14,19),(13,20),(12,22),(11,21),(8,21),(6,19),(5,20),(4,22),(3,21),(2,19),(1,19)] (by decide +kernel) s169_a3763
lemma s49_a2981 : SR 49392312366 2981 5 := mS (by decide +kernel) s49
lemma s378 : SubRefuteFrom 374867350 INP_ALL 5 := tF (M' := 49392312366) (A' := (inpA 2981)) [(34,35),(33,34),(32,33),(31,34),(30,34),(29,33),(28,32),(27,31),(26,30),(25,29),(24,27),(23,24),(22,23),(20,25),(19,22),(18,25),(17,22),(16,25),(15,25),(14,22),(13,28),(12,14),(11,13),(10,12),(9,11),(8,9),(6,7),(5,7),(4,25),(3,25),(2,19),(1,25)] (by decide +kernel) s49_a2981
lemma s379 : SubRefuteFrom 15270936590 INP_ALL 5 := tF (M' := 49392312366) (A' := (inpA 2981)) [(34,35),(32,34),(31,33),(30,34),(29,30),(28,29),(27,28),(26,33),(25,27),(24,33),(23,27),(22,33),(21,31),(20,25),(19,21),(18,27),(17,33),(16,31),(15,25),(14,21),(13,27),(12,31),(11,31),(10,31),(9,31),(8,31),(7,31),(6,31),(5,31),(3,25),(2,19),(1,25)] (by decide +kernel) s49_a2981
abbrev Ls380 := [(32723437440,8),(28353496730,7),(374867350,6),(15270936590,6)]
abbrev Is380 := mI 32723437470 8630306334 Ls380 INP_ALL
abbrev fs380 (k : ℕ) (s : St) := !noptF 32723437470 8630306334 24093131136 0x7ffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs380 := mkR 0x7ffffffffffffffffffffffff 0x820820 0x8a2860 8 Is380
lemma cs380 : cS 32723437470 8630306334 24093131136 0x7ffffffffffffffffffffffff 0x820820 0x8a2860 8 Ls380 = true := by decide +kernel
lemma os380 : rs380.all (fs380 8) = true := by decide +kernel
lemma s380 : SubRefuteFrom 32723437470 INP_ALL 8 := pS cs380 (bc s377 (bc s167 (bc s378 (bc s379 ball_nil)))) os380
lemma s142_a3766 : SR 63250345600 3766 7 := mS (by decide +kernel) s142
lemma s381 : SubRefuteFrom 31625054045 INP_ALL 7 := tF (M' := 63250345600) (A' := (inpA 3766)) [(32,35),(30,31),(26,29),(24,25),(14,17),(12,16),(11,15),(8,15),(7,14),(6,14),(5,13),(4,12),(3,11),(2,7),(1,5),(0,1)] (by decide +kernel) s142_a3766
lemma s382 : SubRefuteFrom 31632654365 INP_ALL 7 := tF (M' := 63250345600) (A' := (inpA 3766)) [(32,35),(30,31),(26,29),(24,25),(21,22),(19,21),(18,21),(17,22),(16,20),(15,18),(14,21),(13,21),(11,20),(10,22),(9,21),(8,11),(7,18),(6,10),(5,9),(4,8),(3,7),(2,6),(1,5),(0,1)] (by decide +kernel) s142_a3766
lemma s264 : SubRefuteFrom 255590415 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(33,34),(32,34),(31,33),(30,31),(29,32),(28,30),(27,30),(26,31),(25,30),(23,29),(22,23),(21,23),(20,28),(19,23),(18,27),(17,22),(16,19),(15,16),(14,17),(13,16),(12,25),(11,15),(10,14),(9,13),(8,12),(7,11),(6,10),(5,9),(4,8),(3,7),(2,6),(1,5),(0,4)] (by decide +kernel) s116_a1660
lemma s179 : SubRefuteFrom 255591360 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(33,34),(32,34),(30,31),(29,32),(28,33),(26,32),(23,30),(22,31),(20,30),(17,29),(16,28),(15,23),(14,22),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,11),(6,10)] (by decide +kernel) s130_a2808
lemma s103 : SubRefuteFrom 391906752 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(33,34),(32,34),(31,32),(30,32),(29,32),(28,33),(27,28),(26,32),(23,30),(22,31),(21,22),(20,30),(17,29),(16,27),(15,23),(14,21),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,11),(6,9)] (by decide +kernel) s130_a2808
abbrev Ls385 := [(29444015835,9),(29451093696,9),(32723437470,9),(31625054045,8),(31632654365,8),(25087967255,8),(255590415,7),(28353496730,7),(16361717760,7),(255591360,7),(391906752,7)]
abbrev Is385 := mI 33814218719 8647083550 Ls385 INP_ALL
abbrev fs385 (k : ℕ) (s : St) := !noptF 33814218719 8647083550 25167135169 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev rs385 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x238e38e38a28a1861 10 Is385
lemma cs385 : cS 33814218719 8647083550 25167135169 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820 0x238e38e38a28a1861 10 Ls385 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os385 : rs385.all (fs385 10) = true := by decide +kernel
lemma s385 : SubRefuteFrom 33814218719 INP_ALL 10 := pS cs385 (bc s375 (bc s141 (bc s380 (bc s381 (bc s382 (bc s384 (bc s264 (bc s167 (bc s365 (bc s179 (bc s103 ball_nil))))))))))) os385
lemma s278 : SubRefuteFrom 251720655 INP_ALL 8 := tF (M' := 29451202560) (A' := (inpA 1788)) [(33,34),(32,34),(31,32),(30,33),(29,33),(28,32),(26,32),(24,25),(23,31),(22,28),(21,23),(20,30),(19,29),(18,22),(17,29),(16,22),(15,23),(14,28),(13,16),(12,17),(11,23),(10,22),(9,21),(8,20),(7,19),(6,18),(5,17),(4,16),(3,11),(2,10),(1,5),(0,4)] (by decide +kernel) s128_a1788
lemma s374 : SubRefuteFrom 452986587 INP_ALL 6 := tF (M' := 453097152) (A' := (inpA 1750)) [(24,25),(14,16),(13,14),(12,13),(11,15),(8,14),(6,7),(5,13),(4,12),(3,11),(2,8),(1,5),(0,2)] (by decide +kernel) s94_a1750
lemma s386 : SubRefuteFrom 62415 INP_ALL 5 := tF (M' := 49392312366) (A' := (inpA 2981)) [(34,35),(32,33),(30,34),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(23,27),(22,26),(21,25),(20,24),(19,23),(18,22),(17,20),(16,21),(12,20),(11,19),(10,18),(9,17),(8,16),(7,11),(6,10),(4,5),(0,4)] (by decide +kernel) s49_a2981
lemma s387 : SubRefuteFrom 95703 INP_ALL 5 := tF (M' := 49392312366) (A' := (inpA 2981)) [(34,35),(33,34),(32,33),(30,34),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(23,27),(22,26),(21,25),(20,24),(19,23),(18,22),(17,20),(16,21),(15,16),(12,20),(11,19),(10,18),(9,17),(8,15),(7,11),(6,9),(4,5),(3,4),(0,3)] (by decide +kernel) s49_a2981
abbrev Is388 := mI 112347 103962 Lnil INP_ALL
abbrev fs388 (k : ℕ) (s : St) := !noptF 112347 103962 8385 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs388 := mkR 0xffffffff 0 0 4 Is388
lemma cs388 : cS 112347 103962 8385 0xffffffff 0 0 4 Lnil = true := by decide +kernel
lemma os388 : rs388.all (fs388 4) = true := by decide +kernel
lemma s388 : SubRefuteFrom 112347 INP_ALL 4 := pS cs388 ball_nil os388
abbrev Ls389 := [(62415,6),(95703,6),(112347,5)]
abbrev Is389 := mI 128991 120350 Ls389 INP_ALL
abbrev fs389 (k : ℕ) (s : St) := !noptF 128991 120350 8641 0x3ffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs389 := mkR 0x3ffffffffffff 0x20820 0x21820 6 Is389
lemma cs389 : cS 128991 120350 8641 0x3ffffffffffff 0x20820 0x21820 6 Ls389 = true := by decide +kernel
lemma os389 : rs389.all (fs389 6) = true := by decide +kernel
lemma s389 : SubRefuteFrom 128991 INP_ALL 6 := pS cs389 (bc s386 (bc s387 (bc s388 ball_nil))) os389
lemma s155 : SubRefuteFrom 419532825 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(26,28),(25,27),(23,28),(22,27),(21,24),(20,24),(19,24),(17,24),(16,27),(15,17),(13,27),(12,13),(5,27),(4,15),(3,5),(1,3),(0,1)] (by decide +kernel) s23_a3213
abbrev Ls390 := [(251720655,9),(385971671,9),(369190294,7),(452986587,7),(453097152,7),(352322901,6),(369190272,6),(128991,7),(369188886,5),(419532825,5)]
abbrev Is390 := mI 520222687 50451998 Ls390 INP_ALL
abbrev fs390 (k : ℕ) (s : St) := !noptF 520222687 50451998 469770689 0xffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs390 := mkR 0xffffffffffffffffffffffff 0x820820820820820 0x9248a38e28a2820 9 Is390
lemma cs390 : cS 520222687 50451998 469770689 0xffffffffffffffffffffffff 0x820820820820820 0x9248a38e28a2820 9 Ls390 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os390 : rs390.all (fs390 9) = true := by decide +kernel
lemma s390 : SubRefuteFrom 520222687 INP_ALL 9 := pS cs390 (bc s278 (bc s232 (bc s223 (bc s374 (bc s94 (bc s108 (bc s222 (bc s389 (bc s215 (bc s155 ball_nil)))))))))) os390
lemma s392 : SubRefuteFrom 3994575 INP_ALL 7 := tF (M' := 49404370990) (A' := (inpA 2989)) [(34,35),(32,33),(31,34),(30,34),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(23,26),(22,27),(18,26),(17,24),(16,25),(12,24),(11,23),(10,22),(9,17),(8,16),(7,11),(6,10),(4,5),(0,4)] (by decide +kernel) s50_a2989
lemma s393 : SubRefuteFrom 6125015 INP_ALL 7 := tF (M' := 49404370990) (A' := (inpA 2989)) [(34,35),(33,34),(32,33),(31,34),(30,34),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(23,26),(22,27),(21,22),(18,26),(17,24),(16,25),(15,16),(12,24),(11,23),(10,21),(9,17),(8,15),(7,11),(6,9),(4,5),(3,4),(0,3)] (by decide +kernel) s50_a2989
lemma s388_a1735 : SR 112347 1735 4 := mS (by decide +kernel) s388
lemma s394 : SubRefuteFrom 7190208 INP_ALL 4 := tF (M' := 112347) (A' := (inpA 1735)) [(20,22),(19,21),(17,19),(16,22),(15,21),(14,16),(13,18),(12,19),(11,15),(8,13),(6,7),(5,12),(4,16),(3,15),(2,13),(1,12),(0,13)] (by decide +kernel) s388_a1735
abbrev Ls395 := [(5058579,5),(7190208,5)]
abbrev Is395 := mI 7190235 6919706 Ls395 INP_ALL
abbrev fs395 (k : ℕ) (s : St) := !noptF 7190235 6919706 270529 0x7fffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs395 := mkR 0x7fffffffffffff 0x820 0x820 5 Is395
lemma cs395 : cS 7190235 6919706 270529 0x7fffffffffffff 0x820 0x820 5 Ls395 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os395 : rs395.all (fs395 5) = true := by decide +kernel
lemma s395 : SubRefuteFrom 7190235 INP_ALL 5 := pS cs395 (bc s213 (bc s394 ball_nil)) os395
lemma s396 : SubRefuteFrom 7989120 INP_ALL 4 := tF (M' := 112347) (A' := (inpA 1735)) [(21,22),(20,21),(19,21),(18,20),(17,22),(16,22),(15,21),(14,16),(13,20),(12,19),(11,15),(8,13),(7,8),(6,7),(5,14),(4,16),(3,15),(2,13),(1,14),(0,13)] (by decide +kernel) s388_a1735
abbrev Ls397 := [(7989120,5)]
abbrev Is397 := mI 7989150 6931998 Ls397 INP_ALL
abbrev fs397 (k : ℕ) (s : St) := !noptF 7989150 6931998 1057152 0xffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs397 := mkR 0xffffffffffff 0x20 0x20 5 Is397
lemma cs397 : cS 7989150 6931998 1057152 0xffffffffffff 0x20 0x20 5 Ls397 = true := by decide +kernel
lemma os397 : rs397.all (fs397 5) = true := by decide +kernel
lemma s397 : SubRefuteFrom 7989150 INP_ALL 5 := pS cs397 (bc s396 ball_nil) os397
lemma s105 : SubRefuteFrom 1835463 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(34,35),(33,34),(32,33),(31,32),(30,33),(29,30),(28,32),(27,31),(24,30),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,23),(16,22),(15,21),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(4,5),(3,4),(0,3)] (by decide +kernel) s1_a2481
abbrev Ls398 := [(1835463,4)]
abbrev Is398 := mI 8128479 6817310 Ls398 INP_ALL
abbrev fs398 (k : ℕ) (s : St) := !noptF 8128479 6817310 1311169 0x3fffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs398 := mkR 0x3fffffffffffff 0x20 0x21 5 Is398
lemma cs398 : cS 8128479 6817310 1311169 0x3fffffffffffff 0x20 0x21 5 Ls398 = true := by decide +kernel
lemma os398 : rs398.all (fs398 5) = true := by decide +kernel
lemma s398 : SubRefuteFrom 8128479 INP_ALL 5 := pS cs398 (bc s105 ball_nil) os398
abbrev Ls399 := [(3994575,8),(6125015,8),(6123543,7),(128991,7),(7190235,6),(7989150,6),(8128479,6),(112347,5),(7190208,5),(7989120,5)]
abbrev Is399 := mI 8255455 6936094 Ls399 INP_ALL
abbrev fs399 (k : ℕ) (s : St) := !noptF 8255455 6936094 1319361 0x7ffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs399 := mkR 0x7ffffffffffffffffffffff 0x820820820820820 0x8e38e28a2861820 8 Is399
lemma cs399 : cS 8255455 6936094 1319361 0x7ffffffffffffffffffffff 0x820820820820820 0x8e38e28a2861820 8 Ls399 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os399 : rs399.all (fs399 8) = true := by decide +kernel
lemma s399 : SubRefuteFrom 8255455 INP_ALL 8 := pS cs399 (bc s392 (bc s393 (bc s214 (bc s389 (bc s395 (bc s397 (bc s398 (bc s388 (bc s394 (bc s396 ball_nil)))))))))) os399
abbrev Ls400 := [(453097152,7),(460064448,7)]
abbrev Is400 := mI 460175040 57251328 Ls400 INP_ALL
abbrev fs400 (k : ℕ) (s : St) := !noptF 460175040 57251328 402923712 0xfffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs400 := mkR 0xfffffffffffffff 0x820 0x820 7 Is400
lemma cs400 : cS 460175040 57251328 402923712 0xfffffffffffffff 0x820 0x820 7 Ls400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os400 : rs400.all (fs400 7) = true := by decide +kernel
lemma s400 : SubRefuteFrom 460175040 INP_ALL 7 := pS cs400 (bc s94 (bc s97 ball_nil)) os400
abbrev Ls401 := [(460064448,7),(391906752,7)]
abbrev Is401 := mI 528222144 57148928 Ls401 INP_ALL
abbrev fs401 (k : ℕ) (s : St) := !noptF 528222144 57148928 471073216 0xffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs401 := mkR 0xffffffffffffff 0x820 0x820 7 Is401
lemma cs401 : cS 528222144 57148928 471073216 0xffffffffffffff 0x820 0x820 7 Ls401 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os401 : rs401.all (fs401 7) = true := by decide +kernel
lemma s401 : SubRefuteFrom 528222144 INP_ALL 7 := pS cs401 (bc s97 (bc s103 ball_nil)) os401
lemma s370 : SubRefuteFrom 374957440 INP_ALL 6 := tF (M' := 721599168) (A' := (inpA 2774)) [(28,29),(27,28),(26,27),(23,24),(22,23),(20,22),(19,20),(18,22),(17,20),(16,22),(15,16),(14,20),(13,28),(12,22),(11,20),(10,14),(9,14),(8,20),(7,26),(6,20)] (by decide +kernel) s144_a2774
abbrev Ls402 := [(520222687,10),(255651855,9),(391999511,9),(8255455,9),(460175040,8),(528222144,8),(374957440,7),(221564941,7)]
abbrev Is402 := mI 528349151 57267742 Ls402 INP_ALL
abbrev fs402 (k : ℕ) (s : St) := !noptF 528349151 57267742 471081409 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs402 := mkR 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38a2861860 10 Is402
lemma cs402 : cS 528349151 57267742 471081409 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38a2861860 10 Ls402 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os402 : rs402.all (fs402 10) = true := by decide +kernel
lemma s402 : SubRefuteFrom 528349151 INP_ALL 10 := pS cs402 (bc s390 (bc s272 (bc s221 (bc s399 (bc s400 (bc s401 (bc s370 (bc s263 ball_nil)))))))) os402
lemma s262 : SubRefuteFrom 221511693 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(32,34),(31,32),(30,33),(29,31),(28,32),(26,31),(25,30),(24,30),(23,29),(22,28),(21,25),(20,23),(19,22),(18,19),(16,17),(14,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] (by decide +kernel) s42_a2740
lemma s189_a3699 : SR 62159588985 3699 6 := mS (by decide +kernel) s189
lemma s403 : SubRefuteFrom 31632656192 INP_ALL 6 := tF (M' := 62159588985) (A' := (inpA 3699)) [(32,35),(26,29),(20,22),(19,20),(17,21),(16,22),(15,20),(14,18),(13,21),(12,22),(11,20),(10,22),(9,21),(8,9),(7,18),(6,18),(5,8),(4,10),(3,9),(2,6),(1,6),(0,6)] (by decide +kernel) s189_a3699
lemma s404 : SR 30541874944 3839 4 := tF (M' := 57996214326) (A' := (inpA 3465)) [(33,35),(30,31),(29,30),(28,29),(27,28),(26,33),(25,28),(24,33),(23,28),(21,27),(20,34),(19,33),(18,27),(17,27),(16,27),(15,27),(14,27),(13,27),(12,27),(11,27),(10,33),(9,27),(8,21),(7,9),(6,33),(5,27),(4,21),(3,9),(2,33),(1,9)] (by decide +kernel) s12_a3465
abbrev Ls405 := [(221511693,6),(352322901,6),(14176747533,6),(31632656192,7),(30541874944,5)]
abbrev Is405 := mI 31632656221 8613004828 Ls405 (inpA 3839)
abbrev fs405 (k : ℕ) (s : St) := !noptF 31632656221 8613004828 23019651393 0x7ffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs405 := mkR 0x7ffffffffffffffffffffffff 0x20820820 0x238628a2 8 Is405
lemma cs405 : cS 31632656221 8613004828 23019651393 0x7ffffffffffffffffffffffff 0x20820820 0x238628a2 8 Ls405 = true := by decide +kernel
lemma os405 : rs405.all (fs405 8) = true := by decide +kernel
lemma s403_a3839 : SR 31632656192 3839 6 := mS (by decide +kernel) s403
lemma s188_a3839 : SR 14176747533 3839 5 := mS (by decide +kernel) s188
lemma s108_a3839 : SR 352322901 3839 5 := mS (by decide +kernel) s108
lemma s262_a3839 : SR 221511693 3839 5 := mS (by decide +kernel) s262
lemma s405 : SR 31632656221 3839 8 := pS cs405 (bc s262_a3839 (bc s108_a3839 (bc s188_a3839 (bc s403_a3839 (bc s404 ball_nil))))) os405
abbrev Ls406 := [(31632656221,9),(14176800781,7)]
abbrev Is406 := mI 31632775005 8613123612 Ls406 (inpA 3839)
abbrev fs406 (k : ℕ) (s : St) := !noptF 31632775005 8613123612 23019651393 0x7fffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs406 := mkR 0x7fffffffffffffffffffffffffffffffffff 0x820 0x8a0 9 Is406
lemma cs406 : cS 31632775005 8613123612 23019651393 0x7fffffffffffffffffffffffffffffffffff 0x820 0x8a0 9 Ls406 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os406 : rs406.all (fs406 9) = true := by decide +kernel
lemma s194_a3839 : SR 14176800781 3839 6 := mS (by decide +kernel) s194
lemma s406 : SR 31632775005 3839 9 := pS cs406 (bc s405 (bc s194_a3839 ball_nil)) os406
lemma s172 : SubRefuteFrom 10119590 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(32,34),(31,32),(30,33),(29,30),(28,33),(27,30),(26,32),(25,30),(24,30),(23,28),(22,31),(21,26),(20,30),(19,20),(18,20),(17,29),(16,28),(15,27),(14,26),(13,25),(12,24),(11,22),(10,21),(9,18),(8,16),(7,15),(6,12),(5,10),(4,9),(3,6),(2,4),(1,3)] (by decide +kernel) s130_a2808
abbrev Ls407 := [(10119590,7),(40812306470,7)]
abbrev Is407 := mI 59070447095 4936726 Ls407 (inpA 3839)
abbrev fs407 (k : ℕ) (s : St) := !noptF 59070447095 4936726 59065510369 0x3fffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs407 := mkR 0x3fffffffffffffffffffffffffffffffffffff 0x820 0x8a2 9 Is407
lemma cs407 : cS 59070447095 4936726 59065510369 0x3fffffffffffffffffffffffffffffffffffff 0x820 0x8a2 9 Ls407 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os407 : rs407.all (fs407 9) = true := by decide +kernel
lemma s26_a3839 : SR 40812306470 3839 6 := mS (by decide +kernel) s26
lemma s172_a3839 : SR 10119590 3839 6 := mS (by decide +kernel) s172
lemma s407 : SR 59070447095 3839 9 := pS cs407 (bc s172_a3839 (bc s26_a3839 ball_nil)) os407
abbrev Ls408 := [(32723437470,9),(63250108090,8),(63265312384,8)]
abbrev Is408 := mI 67628437438 8630306334 Ls408 INP_ALL
abbrev fs408 (k : ℕ) (s : St) := !noptF 67628437438 8630306334 58998131104 0x3ffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs408 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x20820 0x21860 9 Is408
lemma cs408 : cS 67628437438 8630306334 58998131104 0x3ffffffffffffffffffffffffffffffffffffff 0x20820 0x21860 9 Ls408 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os408 : rs408.all (fs408 9) = true := by decide +kernel
lemma s408 : SubRefuteFrom 67628437438 INP_ALL 9 := pS cs408 (bc s380 (bc s169 (bc s291 ball_nil))) os408
lemma s414 : SR 16361779200 3967 9 := tF (M' := 732871360) (A' := (inpA 2766)) [(32,33),(31,32),(30,32),(29,31),(28,33),(23,30),(22,32),(20,26),(19,24),(17,33),(16,20),(14,20),(13,27),(12,21),(11,32),(10,26),(9,14),(8,20),(7,26),(6,20)] (by decide +kernel) s60_a2766
lemma s411 : SR 255651840 3967 8 := tF (M' := 187478720) (A' := (inpA 718)) [(24,25),(23,26),(22,26),(21,24),(19,21),(18,27),(17,26),(16,20),(15,24),(13,18),(12,24),(11,26),(10,20),(9,14),(8,26),(7,20),(6,26)] (by decide +kernel) s56_a718
lemma s417 : SR 255652800 3967 9 := tF (M' := 732871360) (A' := (inpA 2766)) [(28,29),(26,28),(22,23),(20,22),(19,24),(16,17),(14,16),(13,27),(12,21),(10,11),(9,14),(8,10),(7,26),(6,20)] (by decide +kernel) s60_a2766
lemma s58_a2694 : SR 704817792 2694 6 := mS (by decide +kernel) s58
lemma s418 : SR 218104653 4031 6 := tF (M' := 704817792) (A' := (inpA 2694)) [(28,29),(26,28),(24,25),(17,27),(16,17),(15,26),(14,16),(13,27),(12,15),(11,13),(10,14),(9,11),(8,13),(7,26),(6,12),(5,11),(4,10),(3,7),(2,5),(1,4),(0,1)] (by decide +kernel) s58_a2694
lemma s419 : SR 352322901 4031 6 := tF (M' := 704817792) (A' := (inpA 2694)) [(28,29),(26,27),(24,25),(16,17),(15,28),(14,16),(13,28),(12,15),(11,13),(10,14),(9,11),(8,13),(7,26),(6,12),(5,11),(4,9),(3,7),(2,5),(1,3),(0,1)] (by decide +kernel) s58_a2694
lemma s420 : SR 14176747533 4031 6 := tF (M' := 704817792) (A' := (inpA 2694)) [(31,33),(30,32),(29,30),(28,33),(26,27),(25,32),(24,32),(23,33),(22,27),(21,32),(20,33),(19,27),(18,32),(17,33),(16,27),(15,32),(14,27),(13,27),(11,32),(10,11),(9,10),(8,10),(7,26),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] (by decide +kernel) s58_a2694
lemma s421 : SR 27262976025 4031 6 := tF (M' := 704817792) (A' := (inpA 2694)) [(33,34),(32,33),(31,34),(30,33),(29,30),(28,33),(27,34),(26,27),(25,28),(24,28),(23,33),(22,27),(21,28),(20,33),(19,27),(18,28),(17,33),(16,27),(15,28),(14,27),(13,27),(11,34),(10,11),(9,28),(8,10),(7,28),(6,9),(5,8),(4,7),(3,6),(2,5),(1,2),(0,1)] (by decide +kernel) s58_a2694
lemma s422 : SR 27262977600 4031 6 := tF (M' := 704817792) (A' := (inpA 2694)) [(32,34),(31,33),(30,34),(29,30),(28,33),(27,28),(26,27),(25,34),(24,34),(23,33),(22,27),(21,34),(20,33),(19,27),(18,34),(17,33),(16,27),(15,34),(14,27),(13,27),(11,34),(10,11),(9,10),(7,28),(6,7)] (by decide +kernel) s58_a2694
abbrev Is423 := mI 419432025 16778776 Lnil (inpA 4031)
abbrev fs423 (k : ℕ) (s : St) := !noptF 419432025 16778776 402653249 0xfffff 0 k s.ls s.pz s.ws
abbrev rs423 := mkR 0xfffff 0 0 4 Is423
lemma cs423 : cS 419432025 16778776 402653249 0xfffff 0 0 4 Lnil = true := by decide +kernel
lemma os423 : rs423.all (fs423 4) = true := by decide +kernel
lemma s423 : SR 419432025 4031 4 := pS cs423 ball_nil os423
abbrev Ls424 := [(218104653,7),(352322901,7),(14176747533,7),(27262976025,7),(27262977600,7),(419432025,5)]
abbrev Is424 := mI 31625054045 8606713372 Ls424 (inpA 4031)
abbrev fs424 (k : ℕ) (s : St) := !noptF 31625054045 8606713372 23018340673 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs424 := mkR 0x7fffffffffffffff 0x820820820 0x9228a28a2 9 Is424
lemma cs424 : cS 31625054045 8606713372 23018340673 0x7fffffffffffffff 0x820820820 0x9228a28a2 9 Ls424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os424 : rs424.all (fs424 9) = true := by decide +kernel
lemma s424 : SR 31625054045 4031 9 := pS cs424 (bc s418 (bc s419 (bc s420 (bc s421 (bc s422 (bc s423 ball_nil)))))) os424
lemma s424_a1843 : SR 31625054045 1843 9 := mS (by decide +kernel) s424
lemma s429 : SR 31632654365 4031 9 := tF (M' := 31625054045) (A' := (inpA 1843)) [(19,22),(18,22),(17,21),(16,20),(15,18),(14,22),(13,21),(12,20),(11,18),(10,22),(9,21),(8,20),(7,18),(6,18)] (by decide +kernel) s424_a1843
lemma s29_a3501 : SR 57996435510 3501 7 := mS (by decide +kernel) s29
lemma s431 : SubRefuteFrom 24702185495 INP_ALL 7 := tF (M' := 57996435510) (A' := (inpA 3501)) [(33,35),(30,33),(21,23),(18,21),(15,17),(12,15),(3,5),(0,3)] (by decide +kernel) s29_a3501
lemma s430 : SubRefuteFrom 7518056455 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(33,34),(32,34),(30,33),(29,31),(28,33),(27,28),(26,29),(24,26),(23,32),(22,28),(21,23),(20,27),(19,26),(18,20),(17,26),(16,25),(15,24),(14,23),(13,22),(12,21),(11,17),(10,16),(9,15),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,3)] (by decide +kernel) s130_a2808
lemma s432 : SR 20401173715 4063 6 := tF (M' := 50163875886) (A' := (inpA 945)) [(34,35),(33,34),(32,33),(31,32),(30,33),(29,30),(28,32),(27,29),(26,34),(25,27),(24,29),(23,28),(22,27),(21,26),(20,25),(19,24),(18,23),(17,22),(16,21),(15,20),(14,19),(13,18),(12,17),(11,15),(10,14),(9,11),(8,9),(7,8),(6,34),(5,34),(3,4),(2,10),(1,16),(0,2)] (by decide +kernel) s3_a945
lemma s433 : SR 20406154432 4063 6 := tF (M' := 50163875886) (A' := (inpA 945)) [(34,35),(31,34),(30,33),(29,30),(28,32),(27,28),(26,34),(25,34),(24,29),(23,28),(22,27),(21,26),(20,25),(19,24),(18,23),(17,21),(16,20),(15,17),(14,15),(13,14),(12,34),(11,34),(10,16),(9,34),(8,16),(7,22),(6,10),(5,34),(4,16),(3,22),(2,10),(1,16)] (by decide +kernel) s3_a945
lemma s435 : SR 23628178816 4063 6 := tF (M' := 50163875886) (A' := (inpA 945)) [(34,35),(32,34),(30,33),(29,31),(28,30),(27,34),(26,28),(25,29),(24,29),(23,28),(22,27),(21,26),(20,25),(19,24),(18,23),(17,21),(16,18),(15,17),(14,15),(13,34),(12,34),(11,34),(9,34),(8,22),(7,16),(6,10),(5,34),(4,22),(3,16),(2,10),(1,22)] (by decide +kernel) s3_a945
lemma s438 : SR 24702092759 4063 6 := tF (M' := 58902183990) (A' := (inpA 3481)) [(33,35),(31,34),(30,33),(27,29),(26,28),(25,27),(24,28),(23,26),(21,27),(19,22),(18,26),(17,25),(16,24),(15,23),(14,21),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,11),(6,9),(3,5),(1,4),(0,3)] (by decide +kernel) s15_a3481
lemma s436 : SubRefuteFrom 22554083349 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(34,35),(31,34),(30,31),(28,29),(27,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,21),(18,19),(4,5),(1,4),(0,1)] (by decide +kernel) s1_a2481
abbrev Ls439 := [(22554083349,4)]
abbrev Is439 := mI 22554084693 4195348 Ls439 (inpA 4063)
abbrev fs439 (k : ℕ) (s : St) := !noptF 22554084693 4195348 22549889345 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs439 := mkR 0xffffffff 0x20 0x20 4 Is439
lemma cs439 : cS 22554084693 4195348 22549889345 0xffffffff 0x20 0x20 4 Ls439 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os439 : rs439.all (fs439 4) = true := by decide +kernel
lemma s436_a4063 : SR 22554083349 4063 3 := mS (by decide +kernel) s436
lemma s439 : SR 22554084693 4063 4 := pS cs439 (bc s436_a4063 ball_nil) os439
lemma s440 : SubRefuteFrom 22554169365 INP_ALL 4 := tF (M' := 64440238140) (A' := (inpA 3881)) [(34,35),(33,34),(31,35),(30,33),(29,31),(28,29),(27,28),(26,27),(25,26),(24,25),(23,32),(19,24),(18,23),(17,21),(16,19),(15,17),(14,15),(12,34),(11,34),(10,34),(9,34),(8,34),(7,34),(6,34),(5,34),(3,16),(2,22),(1,3),(0,1)] (by decide +kernel) s20_a3881
lemma s441 : SubRefuteFrom 23622411670 INP_ALL 4 := tF (M' := 64440238140) (A' := (inpA 3881)) [(32,34),(31,35),(30,33),(29,30),(28,29),(27,28),(26,27),(25,26),(24,25),(23,32),(22,24),(21,22),(19,24),(18,23),(17,22),(16,21),(15,20),(14,19),(13,18),(12,17),(11,15),(10,12),(9,11),(8,9),(7,34),(6,34),(5,34),(4,16),(3,4),(2,10),(1,3)] (by decide +kernel) s20_a3881
lemma s437 : SR 24702091287 4063 4 := tF (M' := 57996214326) (A' := (inpA 3465)) [(33,35),(30,33),(21,23),(18,21),(3,5),(0,3)] (by decide +kernel) s12_a3465
abbrev Ls442 := [(24702185495,8),(7518056455,7),(20401173715,7),(20406154432,7),(23628178816,7),(24702092759,7),(7516221447,5),(20406153216,5),(23628177408,5),(22554084693,5),(22554169365,5),(23622411670,5),(24702091287,5)]
abbrev Is442 := mI 24702186967 4805654 Ls442 (inpA 4063)
abbrev fs442 (k : ℕ) (s : St) := !noptF 24702186967 4805654 24697381313 0x7ffffffffffffffffffffffff 0x20820820820820820820 k s.ls s.pz s.ws
abbrev rs442 := mkR 0x7ffffffffffffffffffffffff 0x20820820820820820820 0x249249249248a28a28a1 9 Is442
lemma cs442 : cS 24702186967 4805654 24697381313 0x7ffffffffffffffffffffffff 0x20820820820820820820 0x249249249248a28a28a1 9 Ls442 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os442 : rs442.all (fs442 9) = true := by decide +kernel
lemma s441_a4063 : SR 23622411670 4063 4 := mS (by decide +kernel) s441
lemma s440_a4063 : SR 22554169365 4063 4 := mS (by decide +kernel) s440
lemma s120_a4063 : SR 20406153216 4063 4 := mS (by decide +kernel) s120
lemma s298_a4063 : SR 7516221447 4063 4 := mS (by decide +kernel) s298
lemma s430_a4063 : SR 7518056455 4063 6 := mS (by decide +kernel) s430
lemma s431_a4063 : SR 24702185495 4063 7 := mS (by decide +kernel) s431
lemma s442 : SR 24702186967 4063 9 := pS cs442 (bc s431_a4063 (bc s430_a4063 (bc s432 (bc s433 (bc s435 (bc s438 (bc s298_a4063 (bc s120_a4063 (bc s27_a4063 (bc s439 (bc s440_a4063 (bc s441_a4063 (bc s437 ball_nil))))))))))))) os442
lemma s443 : SubRefuteFrom 28991139867 INP_ALL 5 := tF (M' := 49392312366) (A' := (inpA 2981)) [(34,35),(32,34),(30,32),(16,17),(14,16),(12,14),(4,5),(2,4),(0,2)] (by decide +kernel) s49_a2981
abbrev Ls444 := [(20401173715,7),(28991139867,6)]
abbrev Is444 := mI 28991141595 8590038554 Ls444 (inpA 4063)
abbrev fs444 (k : ℕ) (s : St) := !noptF 28991141595 8590038554 20401103041 0x7fffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs444 := mkR 0x7fffffffffffffff 0x820 0x860 7 Is444
lemma cs444 : cS 28991141595 8590038554 20401103041 0x7fffffffffffffff 0x820 0x860 7 Ls444 = true := by decide +kernel
lemma os444 : rs444.all (fs444 7) = true := by decide +kernel
lemma s443_a4063 : SR 28991139867 4063 5 := mS (by decide +kernel) s443
lemma s444 : SR 28991141595 4063 7 := pS cs444 (bc s432 (bc s443_a4063 ball_nil)) os444
lemma s444_a1735 : SR 28991141595 1735 7 := mS (by decide +kernel) s444
lemma s446 : SR 32220243840 4063 7 := tF (M' := 28991141595) (A' := (inpA 1735)) [(31,32),(30,31),(21,22),(20,21),(19,21),(18,20),(17,22),(16,22),(15,21),(14,16),(13,20),(12,19),(11,15),(8,13),(7,8),(6,7),(5,14),(4,16),(3,15),(2,13),(1,14),(0,13)] (by decide +kernel) s444_a1735
lemma s448 : SubRefuteFrom 16110120975 INP_ALL 7 := tF (M' := 49404370990) (A' := (inpA 2989)) [(34,35),(30,34),(22,23),(18,22),(16,17),(12,16),(4,5),(0,4)] (by decide +kernel) s50_a2989
abbrev Ls449 := [(24702092759,7)]
abbrev Is449 := mI 33294125023 8596751902 Ls449 (inpA 4063)
abbrev fs449 (k : ℕ) (s : St) := !noptF 33294125023 8596751902 24697373121 0xfffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs449 := mkR 0xfffffffffffffffffffffffff 0x20 0x20 7 Is449
lemma cs449 : cS 33294125023 8596751902 24697373121 0xfffffffffffffffffffffffff 0x20 0x20 7 Ls449 = true := by decide +kernel
lemma os449 : rs449.all (fs449 7) = true := by decide +kernel
lemma s449 : SR 33294125023 4063 7 := pS cs449 (bc s438 ball_nil) os449
abbrev Ls450 := [(24702186967,10),(28991141595,8),(32220243840,8),(16110120975,8),(33294125023,8)]
abbrev Is450 := mI 33294251999 8596870686 Ls450 (inpA 4063)
abbrev fs450 (k : ℕ) (s : St) := !noptF 33294251999 8596870686 24697381313 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs450 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 0x228a28a0 10 Is450
lemma cs450 : cS 33294251999 8596870686 24697381313 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 0x228a28a0 10 Ls450 = true := by decide +kernel
lemma os450 : rs450.all (fs450 10) = true := by decide +kernel
lemma s448_a4063 : SR 16110120975 4063 7 := mS (by decide +kernel) s448
lemma s450 : SR 33294251999 4063 10 := pS cs450 (bc s442 (bc s444 (bc s446 (bc s448_a4063 (bc s449 ball_nil))))) os450
abbrev Ls451 := [(58902183990,7),(57996214326,5),(40812150822,4)]
abbrev Is451 := mI 67628433470 8630304798 Ls451 (inpA 4063)
abbrev fs451 (k : ℕ) (s : St) := !noptF 67628433470 8630304798 58998128672 0x7ffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs451 := mkR 0x7ffffffffffffffffffffffff 0x20820 0x248e1 8 Is451
lemma cs451 : cS 67628433470 8630304798 58998128672 0x7ffffffffffffffffffffffff 0x20820 0x248e1 8 Ls451 = true := by decide +kernel
lemma os451 : rs451.all (fs451 8) = true := by decide +kernel
lemma s451 : SR 67628433470 4063 8 := pS cs451 (bc s15 (bc s12 (bc s14_a4063 ball_nil))) os451
lemma s149 : SubRefuteFrom 28353601562 INP_ALL 6 := tF (M' := 27269632000) (A' := (inpA 1660)) [(30,31),(24,25),(21,22),(20,22),(19,21),(17,20),(16,19),(15,17),(14,19),(13,18),(12,17),(11,17),(10,14),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,2)] (by decide +kernel) s116_a1660
abbrev Ls452 := [(58902405174,10),(67628433470,9),(49404370990,8),(28353601562,7),(28360417280,7)]
abbrev Is452 := mI 67628687422 8630550558 Ls452 (inpA 4063)
abbrev fs452 (k : ℕ) (s : St) := !noptF 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs452 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e2860 10 Is452
lemma cs452 : cS 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e2860 10 Ls452 = true := by decide +kernel
lemma os452 : rs452.all (fs452 10) = true := by decide +kernel
lemma s118_a4063 : SR 28360417280 4063 6 := mS (by decide +kernel) s118
lemma s149_a4063 : SR 28353601562 4063 6 := mS (by decide +kernel) s149
lemma s50_a4063 : SR 49404370990 4063 7 := mS (by decide +kernel) s50
lemma s452 : SR 67628687422 4063 10 := pS cs452 (bc s40 (bc s451 (bc s50_a4063 (bc s149_a4063 (bc s118_a4063 ball_nil))))) os452
lemma s366 : SubRefuteFrom 7635496960 INP_ALL 6 := tF (M' := 46903590912) (A' := (inpA 2808)) [(34,35),(32,34),(30,33),(29,31),(28,33),(27,28),(26,29),(23,30),(22,28),(20,27),(19,24),(17,23),(16,22),(15,21),(14,17),(13,16),(12,15)] (by decide +kernel) s130_a2808
abbrev Ls453 := [(391999511,9),(24702185495,8),(25087967255,8),(7633661959,7),(20719939603,7),(7518056455,7),(23997276160,7),(7635496960,7),(357826581,6),(20406153216,5)]
abbrev Is453 := mI 25088061463 55136278 Ls453 INP_ALL
abbrev fs453 (k : ℕ) (s : St) := !noptF 25088061463 55136278 25032925185 0xfffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev rs453 := mkR 0xfffffffffffffffffffffffff 0x820820820820820 0x9238a28a28a1860 9 Is453
lemma cs453 : cS 25088061463 55136278 25032925185 0xfffffffffffffffffffffffff 0x820820820820820 0x9238a28a28a1860 9 Ls453 = true := by decide +kernel
lemma os453 : rs453.all (fs453 9) = true := by decide +kernel
lemma s453 : SubRefuteFrom 25088061463 INP_ALL 9 := pS cs453 (bc s221 (bc s431 (bc s384 (bc s301 (bc s153 (bc s430 (bc s31 (bc s366 (bc s209 (bc s120 ball_nil)))))))))) os453
lemma s274_a3037 : SR 801042479 3037 9 := mS (by decide +kernel) s274
lemma s455 : SubRefuteFrom 937390135 INP_ALL 9 := tF (M' := 801042479) (A' := (inpA 3037)) [(27,28),(21,22),(15,16),(3,4)] (by decide +kernel) s274_a3037
abbrev Ls456 := [(25088061463,10),(937390135,10),(25087967255,8),(357912597,7),(40812306470,7),(54526156850,7),(54539264000,7)]
abbrev Is456 := mI 59993190455 55267350 Ls456 INP_ALL
abbrev fs456 (k : ℕ) (s : St) := !noptF 59993190455 55267350 59937923105 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs456 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 0x238e38e2820 10 Is456
lemma cs456 : cS 59993190455 55267350 59937923105 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 0x238e38e2820 10 Ls456 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os456 : rs456.all (fs456 10) = true := by decide +kernel
lemma s456 : SubRefuteFrom 59993190455 INP_ALL 10 := pS cs456 (bc s453 (bc s455 (bc s384 (bc s211 (bc s26 (bc s35 (bc s38 ball_nil))))))) os456
abbrev Ls459 := [(46903767040,9)]
abbrev Is459 := mI 46903767083 8643055626 Ls459 (inpA 4063)
abbrev fs459 (k : ℕ) (s : St) := !noptF 46903767083 8643055626 38260711457 0xfffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs459 := mkR 0xfffffffffffffffffffffffff 0x20 0x20 9 Is459
lemma cs459 : cS 46903767083 8643055626 38260711457 0xfffffffffffffffffffffffff 0x20 0x20 9 Ls459 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os459 : rs459.all (fs459 9) = true := by decide +kernel
lemma s459 : SR 46903767083 4063 9 := pS cs459 (bc s458 ball_nil) os459
abbrev Ls463 := [(32220243840,8),(32723437440,8),(23997276160,7),(15267323904,6),(28353601536,6)]
abbrev Is463 := mI 32723560320 8630420992 Ls463 (inpA 4063)
abbrev fs463 (k : ℕ) (s : St) := !noptF 32723560320 8630420992 24093139328 0xfffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs463 := mkR 0xfffffffffffffffffffffffff 0x20820820 0x238e2861 9 Is463
lemma cs463 : cS 32723560320 8630420992 24093139328 0xfffffffffffffffffffffffff 0x20820820 0x238e2861 9 Ls463 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os463 : rs463.all (fs463 9) = true := by decide +kernel
lemma s117_a4063 : SR 28353601536 4063 5 := mS (by decide +kernel) s117
lemma s329_a4063 : SR 15267323904 4063 5 := mS (by decide +kernel) s329
lemma s377_a4063 : SR 32723437440 4063 7 := mS (by decide +kernel) s377
lemma s463 : SR 32723560320 4063 9 := pS cs463 (bc s446 (bc s377_a4063 (bc s31_a4063 (bc s329_a4063 (bc s117_a4063 ball_nil))))) os463
lemma s463_a1950 : SR 32723560320 1950 9 := mS (by decide +kernel) s463
lemma s468 : SR 63250345658 4063 9 := tF (M' := 32723560320) (A' := (inpA 1950)) [(32,35),(26,29),(21,22),(20,21),(19,22),(18,22),(17,21),(14,17),(12,20),(11,19),(8,11),(6,18),(5,14),(4,12),(3,8),(2,6),(1,2)] (by decide +kernel) s463_a1950
lemma s252_a3478 : SR 906194358 3478 8 := mS (by decide +kernel) s252
lemma s470 : SR 32723558400 4087 8 := tF (M' := 906194358) (A' := (inpA 3478)) [(33,34),(31,32),(30,33),(29,34),(28,34),(27,34),(26,28),(24,31),(23,32),(22,33),(21,31),(20,34),(19,31),(18,22),(17,20),(16,20),(15,20),(14,16),(12,21),(11,32),(10,33),(9,19),(8,34),(7,31),(6,22),(5,20),(4,21),(3,19),(2,22),(1,19)] (by decide +kernel) s252_a3478
abbrev Ls471 := [(32723558400,9)]
abbrev Is471 := mI 32723558430 8630419486 Ls471 (inpA 4087)
abbrev fs471 (k : ℕ) (s : St) := !noptF 32723558430 8630419486 24093138944 0xffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs471 := mkR 0xffffffffffffffffffffffff 0x20 0x20 9 Is471
lemma cs471 : cS 32723558430 8630419486 24093138944 0xffffffffffffffffffffffff 0x20 0x20 9 Ls471 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os471 : rs471.all (fs471 9) = true := by decide +kernel
lemma s471 : SR 32723558430 4087 9 := pS cs471 (bc s470 ball_nil) os471
abbrev Ls472 := [(32723558400,9)]
abbrev Is472 := mI 32723560320 8630420992 Ls472 (inpA 4087)
abbrev fs472 (k : ℕ) (s : St) := !noptF 32723560320 8630420992 24093139328 0xfffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs472 := mkR 0xfffffffffffffffffffffffff 0x20 0x20 9 Is472
lemma cs472 : cS 32723560320 8630420992 24093139328 0xfffffffffffffffffffffffff 0x20 0x20 9 Ls472 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os472 : rs472.all (fs472 9) = true := by decide +kernel
lemma s472 : SR 32723560320 4087 9 := pS cs472 (bc s470 ball_nil) os472
lemma s472_a1974 : SR 32723560320 1974 9 := mS (by decide +kernel) s472
lemma s474 : SR 63265549952 4087 9 := tF (M' := 32723560320) (A' := (inpA 1974)) [(32,35),(26,29),(20,23),(14,17),(8,11)] (by decide +kernel) s472_a1974
lemma s476 : SR 391906775 4087 8 := tF (M' := 50164064302) (A' := (inpA 2741)) [(34,35),(31,33),(30,34),(29,33),(28,33),(27,32),(26,29),(25,32),(24,32),(23,31),(22,30),(21,29),(20,27),(19,23),(18,21),(17,22),(16,17),(14,22),(13,28),(12,16),(11,15),(10,14),(9,13),(8,12),(7,11),(6,9),(5,7),(4,5),(3,25),(2,19),(1,25),(0,3)] (by decide +kernel) s358_a2741
abbrev Ls477 := [(391906775,9)]
abbrev Is477 := mI 25087968727 55051286 Ls477 (inpA 4087)
abbrev fs477 (k : ℕ) (s : St) := !noptF 25087968727 55051286 25032917441 0xffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs477 := mkR 0xffffffffffffffffffffffff 0x20 0x20 9 Is477
lemma cs477 : cS 25087968727 55051286 25032917441 0xffffffffffffffffffffffff 0x20 0x20 9 Ls477 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os477 : rs477.all (fs477 9) = true := by decide +kernel
lemma s477 : SR 25087968727 4087 9 := pS cs477 (bc s476 ball_nil) os477
lemma s479 : SR 16361717775 4087 8 := tF (M' := 50164064302) (A' := (inpA 2741)) [(34,35),(33,34),(32,33),(31,33),(30,34),(29,30),(28,29),(27,31),(26,33),(25,28),(24,28),(21,33),(20,27),(19,25),(18,21),(17,33),(16,27),(15,25),(14,21),(13,27),(5,31),(4,5),(3,25),(2,19),(1,25),(0,4)] (by decide +kernel) s358_a2741
abbrev Ls480 := [(16361717775,9)]
abbrev Is480 := mI 16361718735 8642888206 Ls480 (inpA 4087)
abbrev fs480 (k : ℕ) (s : St) := !noptF 16361718735 8642888206 7718830529 0x7ffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs480 := mkR 0x7ffffffffffffffffffffffff 0x20 0x20 9 Is480
lemma cs480 : cS 16361718735 8642888206 7718830529 0x7ffffffffffffffffffffffff 0x20 0x20 9 Ls480 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os480 : rs480.all (fs480 9) = true := by decide +kernel
lemma s480 : SR 16361718735 4087 9 := pS cs480 (bc s479 ball_nil) os480
abbrev Ls481 := [(255651855,9),(16357847055,9)]
abbrev Is481 := mI 16361779215 8642940942 Ls481 INP_ALL
abbrev fs481 (k : ℕ) (s : St) := !noptF 16361779215 8642940942 7718838273 0x7ffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs481 := mkR 0x7ffffffffffffffffffffffff 0x820 0x820 9 Is481
lemma cs481 : cS 16361779215 8642940942 7718838273 0x7ffffffffffffffffffffffff 0x820 0x820 9 Ls481 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os481 : rs481.all (fs481 9) = true := by decide +kernel
lemma s481 : SubRefuteFrom 16361779215 INP_ALL 9 := pS cs481 (bc s272 (bc s361 ball_nil)) os481
lemma s481_a1021 : SR 16361779215 1021 9 := mS (by decide +kernel) s481
lemma s482 : SubRefuteFrom 392000983 INP_ALL 9 := tF (M' := 16361779215) (A' := (inpA 1021)) [(30,33),(29,33),(28,32),(27,28),(23,31),(22,30),(21,22),(17,29),(16,27),(15,16),(11,23),(10,21),(9,17),(8,15),(7,11),(6,9),(3,4)] (by decide +kernel) s481_a1021
lemma s177_a4015 : SR 66588503998 4015 9 := mS (by decide +kernel) s177
lemma s483 : SubRefuteFrom 33294251999 INP_ALL 9 := tF (M' := 66588503998) (A' := (inpA 4015)) [(30,35),(18,23),(12,17),(6,11),(0,5)] (by decide +kernel) s177_a4015
lemma s281_a3039 : SR 801045487 3039 10 := mS (by decide +kernel) s281
lemma s484 : SubRefuteFrom 937393655 INP_ALL 10 := tF (M' := 801045487) (A' := (inpA 3039)) [(27,28),(21,22),(15,16),(9,10),(3,4)] (by decide +kernel) s281_a3039
lemma s389_a1991 : SR 128991 1991 6 := mS (by decide +kernel) s389
lemma s486 : SubRefuteFrom 257982 INP_ALL 6 := tF (M' := 128991) (A' := (inpA 1991)) [(12,17),(6,11),(0,5)] (by decide +kernel) s389_a1991
lemma s372 : SubRefuteFrom 436209306 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(26,28),(25,27),(24,25),(23,28),(22,27),(21,25),(20,25),(19,25),(17,25),(16,17),(15,17),(14,16),(13,14),(12,15),(11,14),(10,13),(9,12),(8,11),(7,8),(5,27),(4,5),(3,5),(1,9)] (by decide +kernel) s23_a3213
lemma s485 : SubRefuteFrom 241338 INP_ALL 4 := tF (M' := 112347) (A' := (inpA 1735)) [(14,17),(12,17),(8,11),(6,11),(2,5),(0,5)] (by decide +kernel) s388_a1735
abbrev Ls487 := [(637689894,6),(704815146,6),(839065650,6),(369190272,6),(704817792,6),(257982,7),(436209306,5),(241338,5)]
abbrev Is487 := mI 1040445374 33801758 Ls487 INP_ALL
abbrev fs487 (k : ℕ) (s : St) := !noptF 1040445374 33801758 1006643616 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs487 := mkR 0x7ffffffffffffffffffffffff 0x820820820820 0x8e38628a28a2 8 Is487
lemma cs487 : cS 1040445374 33801758 1006643616 0x7ffffffffffffffffffffffff 0x820820820820 0x8e38628a28a2 8 Ls487 = true := by decide +kernel
lemma os487 : rs487.all (fs487 8) = true := by decide +kernel
lemma s487 : SubRefuteFrom 1040445374 INP_ALL 8 := pS cs487 (bc s32 (bc s41 (bc s34 (bc s222 (bc s143 (bc s486 (bc s372 (bc s485 ball_nil)))))))) os487
lemma s255_a3410 : SR 889195893 3410 6 := mS (by decide +kernel) s255
lemma s488 : SR 32715573120 4093 6 := tF (M' := 889195893) (A' := (inpA 3410)) [(33,34),(32,33),(31,32),(30,31),(29,34),(28,34),(27,34),(26,28),(25,33),(24,25),(23,32),(22,31),(21,34),(20,33),(19,32),(18,31),(17,34),(16,33),(15,32),(14,31),(13,34),(12,33),(11,32),(10,33),(9,10),(8,34),(7,10),(6,31),(5,8),(4,9),(3,7),(2,10),(1,7),(0,7)] (by decide +kernel) s255_a3410
lemma s489 : SR 63250108032 4093 6 := tF (M' := 889195893) (A' := (inpA 3410)) [(33,35),(32,33),(31,34),(30,31),(28,35),(27,35),(26,28),(25,33),(24,25),(23,34),(22,31),(21,35),(20,33),(19,34),(18,31),(17,35),(16,33),(15,34),(14,31),(13,35),(12,33),(11,35),(10,33),(9,10),(8,34),(7,10),(6,31),(5,11),(4,9),(3,7),(2,10),(1,7),(0,7)] (by decide +kernel) s255_a3410
lemma s276 : SubRefuteFrom 234939264 INP_ALL 5 := tF (M' := 45801971712) (A' := (inpA 2740)) [(34,35),(32,34),(30,33),(29,31),(28,32),(26,31),(24,30),(23,29),(22,28),(21,24),(20,23),(19,22),(18,21),(17,19),(16,20),(14,19),(12,18),(11,17),(10,16),(9,12),(8,11),(7,10)] (by decide +kernel) s42_a2740
abbrev Ls490 := [(1040445374,9),(32715573120,7),(63250108032,7),(234939264,6),(369190272,6),(704817792,6),(839068800,6)]
abbrev Is490 := mI 67612438462 8623736350 Ls490 (inpA 4093)
abbrev fs490 (k : ℕ) (s : St) := !noptF 67612438462 8623736350 58988702112 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs490 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820 0x249249238e1 10 Is490
lemma cs490 : cS 67612438462 8623736350 58988702112 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820 0x249249238e1 10 Ls490 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js490_0 : (rs490.take 4).all (fs490 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js490_1 : (rs490.drop 4).all (fs490 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os490 : rs490.all (fs490 10) = true := all_first rs490 (fs490 10) 4 js490_0 js490_1
lemma s77_a4093 : SR 839068800 4093 5 := mS (by decide +kernel) s77
lemma s143_a4093 : SR 704817792 4093 5 := mS (by decide +kernel) s143
lemma s222_a4093 : SR 369190272 4093 5 := mS (by decide +kernel) s222
lemma s276_a4093 : SR 234939264 4093 5 := mS (by decide +kernel) s276
lemma s487_a4093 : SR 1040445374 4093 8 := mS (by decide +kernel) s487
lemma s490 : SR 67612438462 4093 10 := pS cs490 (bc s487_a4093 (bc s488 (bc s489 (bc s276_a4093 (bc s222_a4093 (bc s143_a4093 (bc s77_a4093 ball_nil))))))) os490
abbrev Ls491 := [(869219520,9)]
abbrev Is491 := mI 55630052544 55251968 Ls491 (inpA 4093)
abbrev fs491 (k : ℕ) (s : St) := !noptF 55630052544 55251968 55574800576 0xffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs491 := mkR 0xffffffffffffffffffffffff 0x20 0x20 9 Is491
lemma cs491 : cS 55630052544 55251968 55574800576 0xffffffffffffffffffffffff 0x20 0x20 9 Ls491 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os491 : rs491.all (fs491 9) = true := by decide +kernel
lemma s491 : SR 55630052544 4093 9 := pS cs491 (bc s88 ball_nil) os491
lemma s493 : SubRefuteFrom 51266908207 INP_ALL 10 := tF (M' := 801045487) (A' := (inpA 3039)) [(34,35),(33,35),(32,35),(31,35),(28,33),(22,32),(16,31),(11,35),(10,30),(9,33),(8,32),(7,31),(6,30)] (by decide +kernel) s281_a3039
lemma s269 : SubRefuteFrom 238608398 INP_ALL 6 := tF (M' := 14377014) (A' := (inpA 3469)) [(24,27),(23,26),(22,25),(21,25),(18,27),(17,25),(16,27),(15,27),(14,19),(12,27),(11,27),(10,27),(9,27),(8,27),(7,27),(6,27),(5,27),(3,4),(2,21),(1,15)] (by decide +kernel) s24_a3469
abbrev Ls494 := [(238608398,7),(374956054,7),(369190272,6),(15267323904,6),(28353496704,6)]
abbrev Is494 := mI 32723560350 8630421022 Ls494 INP_ALL
abbrev fs494 (k : ℕ) (s : St) := !noptF 32723560350 8630421022 24093139328 0xfffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs494 := mkR 0xfffffffffffffffffffffffffffffffffff 0x20820820 0x238e38a2 9 Is494
lemma cs494 : cS 32723560350 8630421022 24093139328 0xfffffffffffffffffffffffffffffffffff 0x20820820 0x238e38a2 9 Ls494 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os494 : rs494.all (fs494 9) = true := by decide +kernel
lemma s494 : SubRefuteFrom 32723560350 INP_ALL 9 := pS cs494 (bc s269 (bc s216 (bc s222 (bc s329 (bc s134 ball_nil))))) os494
abbrev Ls495 := [(637689894,6),(704815146,6),(839065650,6),(369190272,6),(839068800,6),(15267323904,6),(28353496704,6),(45801971712,6)]
abbrev Is495 := mI 67612438462 8623736350 Ls495 INP_ALL
abbrev fs495 (k : ℕ) (s : St) := !noptF 67612438462 8623736350 58988702112 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs495 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e38e38e3 9 Is495
lemma cs495 : cS 67612438462 8623736350 58988702112 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e38e38e3 9 Ls495 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os495 : rs495.all (fs495 9) = true := by decide +kernel
lemma s495 : SubRefuteFrom 67612438462 INP_ALL 9 := pS cs495 (bc s32 (bc s41 (bc s34 (bc s222 (bc s77 (bc s329 (bc s134 (bc s42 ball_nil)))))))) os495
abbrev Ls496 := [(28360417280,7),(41439879206,7),(374956032,6),(704815146,6),(715825152,6),(839065650,6)]
abbrev Is496 := mI 67628687422 8630550558 Ls496 INP_ALL
abbrev fs496 (k : ℕ) (s : St) := !noptF 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs496 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x820820820 0x8e38e38a2 9 Is496
lemma cs496 : cS 67628687422 8630550558 58998136864 0xfffffffffffffffffffffffffffffffffffffff 0x820820820 0x8e38e38a2 9 Ls496 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os496 : rs496.all (fs496 9) = true := by decide +kernel
lemma s496 : SubRefuteFrom 67628687422 INP_ALL 9 := pS cs496 (bc s118 (bc s33 (bc s30 (bc s41 (bc s45 (bc s34 ball_nil)))))) os496
lemma s497 : SubRefuteFrom 63265308672 INP_ALL 5 := tF (M' := 905973174) (A' := (inpA 3475)) [(33,34),(32,35),(31,35),(30,33),(29,35),(28,31),(26,34),(25,33),(24,28),(23,27),(21,23),(20,29),(19,29),(18,25),(17,21),(16,28),(15,27),(14,22),(13,23),(12,19),(11,29),(10,25),(9,21),(8,28),(7,27),(6,22),(5,23),(4,19),(3,21),(2,22),(1,21)] (by decide +kernel) s348_a3475
lemma s334 : SubRefuteFrom 15270936576 INP_ALL 4 := tF (M' := 45801799722) (A' := (inpA 2737)) [(34,35),(32,34),(28,29),(26,28),(18,21),(17,20),(16,19),(15,21),(14,20),(13,19),(12,21),(11,20),(10,19),(9,21),(8,20),(7,19),(6,21),(5,20),(4,19),(3,21),(2,19),(1,19)] (by decide +kernel) s0_a2737
lemma s9 : SubRefuteFrom 61083746304 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(32,34),(31,33),(29,35),(28,34),(27,33),(26,34),(25,33),(20,23),(19,22),(18,21),(17,23),(16,22),(15,21),(14,23),(13,22),(12,21),(11,23),(10,22),(9,21),(8,23),(7,22),(6,21),(5,23),(4,22),(3,21),(2,22),(1,21)] (by decide +kernel) s1_a2481
abbrev Ls498 := [(63265308672,6),(15270936576,5),(54539059200,4),(61083746304,4)]
abbrev Is498 := mI 67628433408 8630304768 Ls498 INP_ALL
abbrev fs498 (k : ℕ) (s : St) := !noptF 67628433408 8630304768 58998128640 0x3ffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs498 := mkR 0x3ffffffffffff 0x820820 0x8a2860 6 Is498
lemma cs498 : cS 67628433408 8630304768 58998128640 0x3ffffffffffff 0x820820 0x8a2860 6 Ls498 = true := by decide +kernel
lemma os498 : rs498.all (fs498 6) = true := by decide +kernel
lemma s498 : SubRefuteFrom 67628433408 INP_ALL 6 := pS cs498 (bc s497 (bc s334 (bc s8 (bc s9 ball_nil)))) os498
lemma s335 : SubRefuteFrom 30541873152 INP_ALL 3 := tF (M' := 41439723558) (A' := (inpA 2481)) [(34,35),(31,33),(29,32),(28,29),(27,33),(26,34),(25,33),(19,22),(18,21),(17,20),(16,22),(15,21),(14,20),(13,22),(12,21),(11,20),(10,22),(9,21),(8,20),(7,22),(6,21),(5,20),(4,22),(3,21),(2,22),(1,21)] (by decide +kernel) s1_a2481
abbrev Ls499 := [(54539264000,7),(374956032,6),(715825152,6),(15267323904,6),(67628433408,7),(45812809728,5),(30541873152,4)]
abbrev Is499 := mI 67628687360 8630550528 Ls499 INP_ALL
abbrev fs499 (k : ℕ) (s : St) := !noptF 67628687360 8630550528 58998136832 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs499 := mkR 0x7ffffffffffffffffffffffff 0x20820820820 0x248e18a28a1 8 Is499
lemma cs499 : cS 67628687360 8630550528 58998136832 0x7ffffffffffffffffffffffff 0x20820820820 0x248e18a28a1 8 Ls499 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os499 : rs499.all (fs499 8) = true := by decide +kernel
lemma s499 : SubRefuteFrom 67628687360 INP_ALL 8 := pS cs499 (bc s38 (bc s30 (bc s45 (bc s329 (bc s498 (bc s7 (bc s335 ball_nil))))))) os499
abbrev Ls500 := [(67628687360,9),(63265312384,8),(369190272,6),(704817792,6)]
abbrev Is500 := mI 67628691328 8630552064 Ls500 INP_ALL
abbrev fs500 (k : ℕ) (s : St) := !noptF 67628691328 8630552064 58998139264 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs500 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 0x8e3860 9 Is500
lemma cs500 : cS 67628691328 8630552064 58998139264 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 0x8e3860 9 Ls500 = true := by decide +kernel
lemma os500 : rs500.all (fs500 9) = true := by decide +kernel
lemma s500 : SubRefuteFrom 67628691328 INP_ALL 9 := pS cs500 (bc s499 (bc s291 (bc s222 (bc s143 ball_nil)))) os500
lemma s156 : SubRefuteFrom 436314138 INP_ALL 4 := tF (M' := 13312050) (A' := (inpA 3213)) [(26,28),(25,27),(24,25),(23,28),(22,27),(21,25),(20,25),(19,25),(17,25),(16,17),(15,17),(5,27),(4,5),(3,5),(1,15)] (by decide +kernel) s23_a3213
abbrev Ls501 := [(11182122,5),(13312050,5),(436314138,5),(443129856,5)]
abbrev Is501 := mI 988520506 40599578 Ls501 INP_ALL
abbrev fs501 (k : ℕ) (s : St) := !noptF 988520506 40599578 947920928 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs501 := mkR 0xfffffffffffffff 0x820820 0x861861 6 Is501
lemma cs501 : cS 988520506 40599578 947920928 0xfffffffffffffff 0x820820 0x861861 6 Ls501 = true := by decide +kernel
lemma os501 : rs501.all (fs501 6) = true := by decide +kernel
lemma s501 : SubRefuteFrom 988520506 INP_ALL 6 := pS cs501 (bc s47 (bc s23 (bc s156 (bc s127 ball_nil)))) os501
abbrev Ls502 := [(14377014,7),(637689894,6),(704815146,6),(715825152,6),(852172800,6),(988520506,7),(13312050,5),(436314138,5),(443129856,5)]
abbrev Is502 := mI 1056694334 40615966 Ls502 INP_ALL
abbrev fs502 (k : ℕ) (s : St) := !noptF 1056694334 40615966 1016078368 0xffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs502 := mkR 0xffffffffffffffffffffffff 0x20820820820820 0x238e38628a28a1 8 Is502
lemma cs502 : cS 1056694334 40615966 1016078368 0xffffffffffffffffffffffff 0x20820820820820 0x238e38628a28a1 8 Ls502 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os502 : rs502.all (fs502 8) = true := by decide +kernel
lemma s502 : SubRefuteFrom 1056694334 INP_ALL 8 := pS cs502 (bc s24 (bc s32 (bc s41 (bc s45 (bc s36 (bc s501 (bc s23 (bc s156 (bc s127 ball_nil))))))))) os502
lemma s399_a1999 : SR 8255455 1999 8 := mS (by decide +kernel) s399
lemma s506 : SubRefuteFrom 16510910 INP_ALL 8 := tF (M' := 8255455) (A' := (inpA 1999)) [(18,23),(12,17),(6,11),(0,5)] (by decide +kernel) s399_a1999
abbrev Ls507 := [(1056694334,9),(16510910,9)]
abbrev Is507 := mI 1056698302 40617502 Ls507 INP_ALL
abbrev fs507 (k : ℕ) (s : St) := !noptF 1056698302 40617502 1016080800 0x3ffffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs507 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x820 0x820 9 Is507
lemma cs507 : cS 1056698302 40617502 1016080800 0x3ffffffffffffffffffffffffffffffffffffff 0x820 0x820 9 Ls507 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os507 : rs507.all (fs507 9) = true := by decide +kernel
lemma s507 : SubRefuteFrom 1056698302 INP_ALL 9 := pS cs507 (bc s502 (bc s506 ball_nil)) os507
lemma s162 : SubRefuteFrom 64340865083 INP_ALL 9 := tF (M' := 51254587439) (A' := (inpA 3061)) [(32,34),(26,28),(14,16),(2,4)] (by decide +kernel) s492_a3061
abbrev LM2015 := [(67628691390,13)]
lemma cM2015 : cS 68719476735 8647333406 60072143329 M0 0x20 0x20 13 LM2015 = true := by decide +kernel
abbrev IM2015 := mI 68719476735 8647333406 LM2015 (inpA 2015)
lemma oM2015 : okE 0x20 0x20 IM2015 = true := by decide +kernel
lemma tM2015 : RF 2015 := pE cM2015 (bc s52 ball_nil) oM2015
abbrev LM2031 := [(732871360,10)]
lemma cM2031 : cS 68719476735 8647333406 60072143329 M0 0x20 0x23 13 LM2031 = true := by decide +kernel
abbrev IM2031 := mI 68719476735 8647333406 LM2031 (inpA 2031)
lemma s60_a2031 : SR 732871360 2031 9 := mS (by decide +kernel) s60
lemma oM2031 : okE 0x20 0x23 IM2031 = true := by decide +kernel
lemma tM2031 : RF 2031 := pE cM2031 (bc s60_a2031 ball_nil) oM2031
abbrev LM2039 := [(63265549952,11)]
lemma cM2039 : cS 68719476735 8647333406 60072143329 M0 0x20 0x22 13 LM2039 = true := by decide +kernel
abbrev IM2039 := mI 68719476735 8647333406 LM2039 (inpA 2039)
lemma oM2039 : okE 0x20 0x22 IM2039 = true := by decide +kernel
lemma tM2039 : RF 2039 := pE cM2039 (bc s66 ball_nil) oM2039
abbrev LM2043 := [(721596459,9)]
lemma cM2043 : cS 68719476735 8647333406 60072143329 M0 0x20 0x24 13 LM2043 = true := by decide +kernel
abbrev IM2043 := mI 68719476735 8647333406 LM2043 (inpA 2043)
lemma s70_a2043 : SR 721596459 2043 8 := mS (by decide +kernel) s70
lemma oM2043 : okE 0x20 0x24 IM2043 = true := by decide +kernel
lemma tM2043 : RF 2043 := pE cM2043 (bc s70_a2043 ball_nil) oM2043
abbrev LM2045 := [(1056698302,11),(1005567739,11),(67612438462,11),(59992968695,11),(64356335296,11),(64340868859,11),(66588503998,10),(800852975,10),(66521915261,10)]
lemma cM2045 : cS 68719476735 8647333406 60072143329 M0 0x20820820820820 0x238e38a28a28a2 13 LM2045 = true := by decide +kernel
abbrev IM2045 := mI 68719476735 8647333406 LM2045 (inpA 2045)
lemma s195_a2045 : SR 66521915261 2045 9 := mS (by decide +kernel) s195
lemma s187_a2045 : SR 800852975 2045 9 := mS (by decide +kernel) s187
lemma s177_a2045 : SR 66588503998 2045 9 := mS (by decide +kernel) s177
lemma s171_a2045 : SR 64340868859 2045 10 := mS (by decide +kernel) s171
lemma s146_a2045 : SR 64356335296 2045 10 := mS (by decide +kernel) s146
lemma s114_a2045 : SR 59992968695 2045 10 := mS (by decide +kernel) s114
lemma s100_a2045 : SR 67612438462 2045 10 := mS (by decide +kernel) s100
lemma s99_a2045 : SR 1005567739 2045 10 := mS (by decide +kernel) s99
abbrev fM2045 (k : ℕ) (s : St) := !noptF 68719476735 8647333406 60072143329 M0 0x20820820820820 k s.ls s.pz s.ws
abbrev KM2045 : List St := kidsL 68719476735 M0 0x20820820820820 12 ⟨0, Nat.sub 0x238e38a28a28a2 (sumC IM2045), IM2045⟩
abbrev Hx11 : List St := ((KM2045.drop 0).take 1)
abbrev Cx11 : List St := (Hx11.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx11 : Cx11.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx11 : Hx11.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex11 : Hx11.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx11 gx11 hx11
abbrev Hx12 : List St := ((KM2045.drop 1).take 1)
abbrev Cx12 : List St := (Hx12.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx12 : Cx12.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx12 : Hx12.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex12 : Hx12.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx12 gx12 hx12
abbrev Hx13 : List St := ((KM2045.drop 2).take 1)
abbrev Cx13 : List St := (Hx13.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx13 : Cx13.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx13 : Hx13.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex13 : Hx13.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx13 gx13 hx13
abbrev Hx14 : List St := ((KM2045.drop 3).take 1)
abbrev Cx14 : List St := (Hx14.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx14 : Cx14.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx14 : Hx14.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex14 : Hx14.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx14 gx14 hx14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2045_4 : ((KM2045.drop 4).take 1).all (fM2045 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2045_5 : ((KM2045.drop 5).take 1).all (fM2045 12) = true := by decide +kernel
abbrev Hx15 : List St := ((KM2045.drop 6).take 1)
abbrev Cx15 : List St := (Hx15.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx15 : Cx15.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx15 : Hx15.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex15 : Hx15.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx15 gx15 hx15
abbrev Hx16 : List St := ((KM2045.drop 7).take 1)
abbrev Cx16 : List St := (Hx16.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx16 : Cx16.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx16 : Hx16.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex16 : Hx16.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx16 gx16 hx16
abbrev Hx17 : List St := ((KM2045.drop 8).take 1)
abbrev Cx17 : List St := (Hx17.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx17 : Cx17.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx17 : Hx17.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex17 : Hx17.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx17 gx17 hx17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2045_9 : ((KM2045.drop 9).take 1).all (fM2045 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2045_10 : ((KM2045.drop 10).take 1).all (fM2045 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2045_11 : ((KM2045.drop 11).take 1).all (fM2045 12) = true := by decide +kernel
abbrev Hx18 : List St := ((KM2045.drop 12).take 1)
abbrev Cx18 : List St := (Hx18.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx18 : Cx18.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx18 : Hx18.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex18 : Hx18.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx18 gx18 hx18
abbrev Hx19 : List St := ((KM2045.drop 13).take 1)
abbrev Cx19 : List St := (Hx19.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx19 : Cx19.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx19 : Hx19.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex19 : Hx19.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx19 gx19 hx19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2045_14 : ((KM2045.drop 14).take 2).all (fM2045 12) = true := by decide +kernel
abbrev Hx20 : List St := ((KM2045.drop 16).take 1)
abbrev Cx20 : List St := (Hx20.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx20 : Cx20.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx20 : Hx20.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex20 : Hx20.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx20 gx20 hx20
abbrev Hx21 : List St := ((KM2045.drop 17).take 1)
abbrev Cx21 : List St := (Hx21.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx21 : Cx21.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx21 : Hx21.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex21 : Hx21.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx21 gx21 hx21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2045_17 : ((KM2045.drop 18).take 1).all (fM2045 12) = true := by decide +kernel
abbrev Hx22 : List St := ((KM2045.drop 19).take 1)
abbrev Cx22 : List St := (Hx22.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx22 : Cx22.all (fM2045 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx22 : Hx22.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex22 : Hx22.all (fM2045 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx22 gx22 hx22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2045_19 : ((KM2045.drop 20).take 2).all (fM2045 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2045_20 : (KM2045.drop 22).all (fM2045 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2045 : KM2045.all (fM2045 12) = true := all_first KM2045 (fM2045 12) 1 ex11 (all_next KM2045 (fM2045 12) 1 1 ex12 (all_next KM2045 (fM2045 12) 2 1 ex13 (all_next KM2045 (fM2045 12) 3 1 ex14 (all_next KM2045 (fM2045 12) 4 1 jM2045_4 (all_next KM2045 (fM2045 12) 5 1 jM2045_5 (all_next KM2045 (fM2045 12) 6 1 ex15 (all_next KM2045 (fM2045 12) 7 1 ex16 (all_next KM2045 (fM2045 12) 8 1 ex17 (all_next KM2045 (fM2045 12) 9 1 jM2045_9 (all_next KM2045 (fM2045 12) 10 1 jM2045_10 (all_next KM2045 (fM2045 12) 11 1 jM2045_11 (all_next KM2045 (fM2045 12) 12 1 ex18 (all_next KM2045 (fM2045 12) 13 1 ex19 (all_next KM2045 (fM2045 12) 14 2 jM2045_14 (all_next KM2045 (fM2045 12) 16 1 ex20 (all_next KM2045 (fM2045 12) 17 1 ex21 (all_next KM2045 (fM2045 12) 18 1 jM2045_17 (all_next KM2045 (fM2045 12) 19 1 ex22 (all_next KM2045 (fM2045 12) 20 2 jM2045_19 jM2045_20)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM2045 : !isGoalW 8647333406 IM2045 = true := by decide +kernel
lemma tM2045 : RF 2045 := prove_rootFreeExactStep1 (k := 10) cM2045 (bc s79 (bc s99_a2045 (bc s100_a2045 (bc s114_a2045 (bc s146_a2045 (bc s171_a2045 (bc s177_a2045 (bc s187_a2045 (bc s195_a2045 ball_nil))))))))) gM2045 oM2045
abbrev LM2046 := [(59993193975,13)]
lemma cM2046 : cS 68719476735 8647333406 60072143329 M0 0x20 0x20 13 LM2046 = true := by decide +kernel
abbrev IM2046 := mI 68719476735 8647333406 LM2046 (inpA 2046)
lemma s260_a2046 : SR 59993193975 2046 12 := mS (by decide +kernel) s260
lemma oM2046 : okE 0x20 0x20 IM2046 = true := by decide +kernel
lemma tM2046 : RF 2046 := pE cM2046 (bc s260_a2046 ball_nil) oM2046
abbrev LM2047 := [(67628687422,11),(801045487,11),(64356331579,11),(67628437438,11),(59978776055,11),(66588503998,10),(66521915261,10),(66537902141,10),(1040445374,10),(990101243,10),(63265549952,10)]
lemma cM2047 : cS 68719476735 8647333406 60072143329 M0 0x20820820820820820 0x238e38e38e28a28a2 13 LM2047 = true := by decide +kernel
abbrev IM2047 := mI 68719476735 8647333406 LM2047 (inpA 2047)
lemma s308_a2047 : SR 66537902141 2047 9 := mS (by decide +kernel) s308
lemma s195_a2047 : SR 66521915261 2047 9 := mS (by decide +kernel) s195
lemma s177_a2047 : SR 66588503998 2047 9 := mS (by decide +kernel) s177
lemma s305_a2047 : SR 59978776055 2047 10 := mS (by decide +kernel) s305
lemma s281_a2047 : SR 801045487 2047 10 := mS (by decide +kernel) s281
abbrev fM2047 (k : ℕ) (s : St) := !noptF 68719476735 8647333406 60072143329 M0 0x20820820820820820 k s.ls s.pz s.ws
abbrev KM2047 : List St := kidsL 68719476735 M0 0x20820820820820820 12 ⟨0, Nat.sub 0x238e38e38e28a28a2 (sumC IM2047), IM2047⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_0 : (KM2047.take 2).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_1 : ((KM2047.drop 2).take 2).all (fM2047 12) = true := by decide +kernel
abbrev Hx23 : List St := ((KM2047.drop 4).take 1)
abbrev Cx23 : List St := (Hx23.flatMap (kidsL 68719476735 M0 0x20820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx23 : Cx23.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx23 : Hx23.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex23 : Hx23.all (fM2047 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820820 9 Hx23 gx23 hx23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_3 : ((KM2047.drop 5).take 2).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_4 : ((KM2047.drop 7).take 3).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_5 : ((KM2047.drop 10).take 3).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_6 : ((KM2047.drop 13).take 2).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_7 : ((KM2047.drop 15).take 1).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_8 : ((KM2047.drop 16).take 7).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_9 : ((KM2047.drop 23).take 5).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_10 : ((KM2047.drop 28).take 1).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_11 : ((KM2047.drop 29).take 4).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_12 : (KM2047.drop 33).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2047 : KM2047.all (fM2047 12) = true := all_first KM2047 (fM2047 12) 2 jM2047_0 (all_next KM2047 (fM2047 12) 2 2 jM2047_1 (all_next KM2047 (fM2047 12) 4 1 ex23 (all_next KM2047 (fM2047 12) 5 2 jM2047_3 (all_next KM2047 (fM2047 12) 7 3 jM2047_4 (all_next KM2047 (fM2047 12) 10 3 jM2047_5 (all_next KM2047 (fM2047 12) 13 2 jM2047_6 (all_next KM2047 (fM2047 12) 15 1 jM2047_7 (all_next KM2047 (fM2047 12) 16 7 jM2047_8 (all_next KM2047 (fM2047 12) 23 5 jM2047_9 (all_next KM2047 (fM2047 12) 28 1 jM2047_10 (all_next KM2047 (fM2047 12) 29 4 jM2047_11 jM2047_12)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM2047 : !isGoalW 8647333406 IM2047 = true := by decide +kernel
lemma tM2047 : RF 2047 := prove_rootFreeExactStep1 (k := 10) cM2047 (bc s261 (bc s281_a2047 (bc s284 (bc s296 (bc s305_a2047 (bc s177_a2047 (bc s195_a2047 (bc s308_a2047 (bc s309 (bc s312 (bc s313 ball_nil))))))))))) gM2047 oM2047
abbrev LM3039 := [(20724921536,10)]
lemma cM3039 : cS 68719476735 8647333406 60072143329 M0 0x20 0x23 13 LM3039 = true := by decide +kernel
abbrev IM3039 := mI 68719476735 8647333406 LM3039 (inpA 3039)
lemma s319_a3039 : SR 20724921536 3039 9 := mS (by decide +kernel) s319
lemma oM3039 : okE 0x20 0x23 IM3039 = true := by decide +kernel
lemma tM3039 : RF 3039 := pE cM3039 (bc s319_a3039 ball_nil) oM3039
abbrev LM3055 := [(323826880,9)]
lemma cM3055 : cS 68719476735 8647333406 60072143329 M0 0x20 0x24 13 LM3055 = true := by decide +kernel
abbrev IM3055 := mI 68719476735 8647333406 LM3055 (inpA 3055)
lemma s316_a3055 : SR 323826880 3055 8 := mS (by decide +kernel) s316
lemma oM3055 : okE 0x20 0x24 IM3055 = true := by decide +kernel
lemma tM3055 : RF 3055 := pE cM3055 (bc s316_a3055 ball_nil) oM3055
abbrev IM3063 := mI 68719476735 8647333406 LM3055 (inpA 3063)
lemma s316_a3063 : SR 323826880 3063 8 := mS (by decide +kernel) s316
lemma oM3063 : okE 0x20 0x24 IM3063 = true := by decide +kernel
lemma tM3063 : RF 3063 := pE cM3055 (bc s316_a3063 ball_nil) oM3063
abbrev IM3067 := mI 68719476735 8647333406 LM3055 (inpA 3067)
lemma s316_a3067 : SR 323826880 3067 8 := mS (by decide +kernel) s316
lemma oM3067 : okE 0x20 0x24 IM3067 = true := by decide +kernel
lemma tM3067 : RF 3067 := pE cM3055 (bc s316_a3067 ball_nil) oM3067
abbrev IM3069 := mI 68719476735 8647333406 LM3055 (inpA 3069)
lemma s316_a3069 : SR 323826880 3069 8 := mS (by decide +kernel) s316
lemma oM3069 : okE 0x20 0x24 IM3069 = true := by decide +kernel
lemma tM3069 : RF 3069 := pE cM3055 (bc s316_a3069 ball_nil) oM3069
abbrev LM3070 := [(25088062935,12)]
lemma cM3070 : cS 68719476735 8647333406 60072143329 M0 0x20 0x21 13 LM3070 = true := by decide +kernel
abbrev IM3070 := mI 68719476735 8647333406 LM3070 (inpA 3070)
lemma s239_a3070 : SR 25088062935 3070 11 := mS (by decide +kernel) s239
lemma oM3070 : okE 0x20 0x21 IM3070 = true := by decide +kernel
lemma tM3070 : RF 3070 := pE cM3070 (bc s239_a3070 ball_nil) oM3070
abbrev IM3071 := mI 68719476735 8647333406 LM3055 (inpA 3071)
lemma oM3071 : okE 0x20 0x24 IM3071 = true := by decide +kernel
lemma tM3071 : RF 3071 := pE cM3055 (bc s316 ball_nil) oM3071
abbrev LM3551 := [(11998638080,9)]
lemma cM3551 : cS 68719476735 8647333406 60072143329 M0 0x20 0x24 13 LM3551 = true := by decide +kernel
abbrev IM3551 := mI 68719476735 8647333406 LM3551 (inpA 3551)
lemma s322_a3551 : SR 11998638080 3551 8 := mS (by decide +kernel) s322
lemma oM3551 : okE 0x20 0x24 IM3551 = true := by decide +kernel
lemma tM3551 : RF 3551 := pE cM3551 (bc s322_a3551 ball_nil) oM3551
abbrev LM3567 := [(187478720,9)]
lemma cM3567 : cS 68719476735 8647333406 60072143329 M0 0x20 0x24 13 LM3567 = true := by decide +kernel
abbrev IM3567 := mI 68719476735 8647333406 LM3567 (inpA 3567)
lemma s56_a3567 : SR 187478720 3567 8 := mS (by decide +kernel) s56
lemma oM3567 : okE 0x20 0x24 IM3567 = true := by decide +kernel
lemma tM3567 : RF 3567 := pE cM3567 (bc s56_a3567 ball_nil) oM3567
abbrev IM3575 := mI 68719476735 8647333406 LM3551 (inpA 3575)
lemma s322_a3575 : SR 11998638080 3575 8 := mS (by decide +kernel) s322
lemma oM3575 : okE 0x20 0x24 IM3575 = true := by decide +kernel
lemma tM3575 : RF 3575 := pE cM3551 (bc s322_a3575 ball_nil) oM3575
abbrev IM3579 := mI 68719476735 8647333406 LM3551 (inpA 3579)
lemma s322_a3579 : SR 11998638080 3579 8 := mS (by decide +kernel) s322
lemma oM3579 : okE 0x20 0x24 IM3579 = true := by decide +kernel
lemma tM3579 : RF 3579 := pE cM3551 (bc s322_a3579 ball_nil) oM3579
abbrev IM3581 := mI 68719476735 8647333406 LM3567 (inpA 3581)
lemma s325_a3581 : SR 187478720 3581 8 := mS (by decide +kernel) s325
lemma oM3581 : okE 0x20 0x24 IM3581 = true := by decide +kernel
lemma tM3581 : RF 3581 := pE cM3567 (bc s325_a3581 ball_nil) oM3581
abbrev LM3582 := [(11995754507,9)]
lemma cM3582 : cS 68719476735 8647333406 60072143329 M0 0x20 0x24 13 LM3582 = true := by decide +kernel
abbrev IM3582 := mI 68719476735 8647333406 LM3582 (inpA 3582)
lemma s327_a3582 : SR 11995754507 3582 8 := mS (by decide +kernel) s327
lemma oM3582 : okE 0x20 0x24 IM3582 = true := by decide +kernel
lemma tM3582 : RF 3582 := pE cM3582 (bc s327_a3582 ball_nil) oM3582
abbrev IM3583 := mI 68719476735 8647333406 LM3551 (inpA 3583)
lemma oM3583 : okE 0x20 0x24 IM3583 = true := by decide +kernel
lemma tM3583 : RF 3583 := pE cM3551 (bc s322 ball_nil) oM3583
abbrev LM3807 := [(16357847055,10)]
lemma cM3807 : cS 68719476735 8647333406 60072143329 M0 0x20 0x23 13 LM3807 = true := by decide +kernel
abbrev IM3807 := mI 68719476735 8647333406 LM3807 (inpA 3807)
lemma oM3807 : okE 0x20 0x23 IM3807 = true := by decide +kernel
lemma tM3807 : RF 3807 := pE cM3807 (bc s330 ball_nil) oM3807
abbrev LM3823 := [(255652800,10)]
lemma cM3823 : cS 68719476735 8647333406 60072143329 M0 0x20 0x23 13 LM3823 = true := by decide +kernel
abbrev IM3823 := mI 68719476735 8647333406 LM3823 (inpA 3823)
lemma s333_a3823 : SR 255652800 3823 9 := mS (by decide +kernel) s333
lemma oM3823 : okE 0x20 0x23 IM3823 = true := by decide +kernel
lemma tM3823 : RF 3823 := pE cM3823 (bc s333_a3823 ball_nil) oM3823
abbrev IM3831 := mI 68719476735 8647333406 LM2015 (inpA 3831)
lemma oM3831 : okE 0x20 0x20 IM3831 = true := by decide +kernel
lemma tM3831 : RF 3831 := pE cM2015 (bc s342 ball_nil) oM3831
abbrev LM3835 := [(119304199,9)]
lemma cM3835 : cS 68719476735 8647333406 60072143329 M0 0x20 0x24 13 LM3835 = true := by decide +kernel
abbrev IM3835 := mI 68719476735 8647333406 LM3835 (inpA 3835)
lemma s345_a3835 : SR 119304199 3835 8 := mS (by decide +kernel) s345
lemma oM3835 : okE 0x20 0x24 IM3835 = true := by decide +kernel
lemma tM3835 : RF 3835 := pE cM3835 (bc s345_a3835 ball_nil) oM3835
abbrev LM3837 := [(385971671,10)]
lemma cM3837 : cS 68719476735 8647333406 60072143329 M0 0x20 0x23 13 LM3837 = true := by decide +kernel
abbrev IM3837 := mI 68719476735 8647333406 LM3837 (inpA 3837)
lemma oM3837 : okE 0x20 0x23 IM3837 = true := by decide +kernel
lemma tM3837 : RF 3837 := pE cM3837 (bc s347 ball_nil) oM3837
abbrev IM3838 := mI 68719476735 8647333406 LM3070 (inpA 3838)
lemma s239_a3838 : SR 25088062935 3838 11 := mS (by decide +kernel) s239
lemma oM3838 : okE 0x20 0x21 IM3838 = true := by decide +kernel
lemma tM3838 : RF 3838 := pE cM3070 (bc s239_a3838 ball_nil) oM3838
abbrev LM3839 := [(1056698302,11),(67628687422,11),(67612438462,11),(801045487,11),(33814343711,11),(33806219231,11),(33814345664,11),(33814218719,11),(528349151,11),(59978776055,11),(31632775005,10),(59070447095,10),(67628437438,10)]
lemma cM3839 : cS 68719476735 8647333406 60072143329 M0 0x20820820820820820820 0x238e38a28a28a28a28a2 13 LM3839 = true := by decide +kernel
abbrev IM3839 := mI 68719476735 8647333406 LM3839 (inpA 3839)
lemma s408_a3839 : SR 67628437438 3839 9 := mS (by decide +kernel) s408
lemma s305_a3839 : SR 59978776055 3839 10 := mS (by decide +kernel) s305
lemma s402_a3839 : SR 528349151 3839 10 := mS (by decide +kernel) s402
lemma s385_a3839 : SR 33814218719 3839 10 := mS (by decide +kernel) s385
lemma s371_a3839 : SR 33814345664 3839 10 := mS (by decide +kernel) s371
lemma s363_a3839 : SR 33806219231 3839 10 := mS (by decide +kernel) s363
lemma s362_a3839 : SR 33814343711 3839 10 := mS (by decide +kernel) s362
lemma s281_a3839 : SR 801045487 3839 10 := mS (by decide +kernel) s281
abbrev fM3839 (k : ℕ) (s : St) := !noptF 68719476735 8647333406 60072143329 M0 0x20820820820820820820 k s.ls s.pz s.ws
abbrev KM3839 : List St := kidsL 68719476735 M0 0x20820820820820820820 12 ⟨0, Nat.sub 0x238e38a28a28a28a28a2 (sumC IM3839), IM3839⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM3839_0 : (KM3839.take 3).all (fM3839 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM3839_1 : ((KM3839.drop 3).take 3).all (fM3839 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM3839_2 : ((KM3839.drop 6).take 2).all (fM3839 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM3839_3 : ((KM3839.drop 8).take 5).all (fM3839 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM3839_4 : ((KM3839.drop 13).take 4).all (fM3839 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM3839_5 : ((KM3839.drop 17).take 10).all (fM3839 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM3839_6 : (KM3839.drop 27).all (fM3839 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM3839 : KM3839.all (fM3839 12) = true := all_first KM3839 (fM3839 12) 3 jM3839_0 (all_next KM3839 (fM3839 12) 3 3 jM3839_1 (all_next KM3839 (fM3839 12) 6 2 jM3839_2 (all_next KM3839 (fM3839 12) 8 5 jM3839_3 (all_next KM3839 (fM3839 12) 13 4 jM3839_4 (all_next KM3839 (fM3839 12) 17 10 jM3839_5 jM3839_6)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM3839 : !isGoalW 8647333406 IM3839 = true := by decide +kernel
lemma tM3839 : RF 3839 := prove_rootFreeExactStep1 (k := 10) cM3839 (bc s354 (bc s359 (bc s360 (bc s281_a3839 (bc s362_a3839 (bc s363_a3839 (bc s371_a3839 (bc s385_a3839 (bc s402_a3839 (bc s305_a3839 (bc s406 (bc s407 (bc s408_a3839 ball_nil))))))))))))) gM3839 oM3839
abbrev LM3935 := [(16361779200,10)]
lemma cM3935 : cS 68719476735 8647333406 60072143329 M0 0x20 0x23 13 LM3935 = true := by decide +kernel
abbrev IM3935 := mI 68719476735 8647333406 LM3935 (inpA 3935)
lemma s414_a3935 : SR 16361779200 3935 9 := mS (by decide +kernel) s414
lemma oM3935 : okE 0x20 0x23 IM3935 = true := by decide +kernel
lemma tM3935 : RF 3935 := pE cM3935 (bc s414_a3935 ball_nil) oM3935
abbrev LM3951 := [(255651840,9)]
lemma cM3951 : cS 68719476735 8647333406 60072143329 M0 0x20 0x24 13 LM3951 = true := by decide +kernel
abbrev IM3951 := mI 68719476735 8647333406 LM3951 (inpA 3951)
lemma s411_a3951 : SR 255651840 3951 8 := mS (by decide +kernel) s411
lemma oM3951 : okE 0x20 0x24 IM3951 = true := by decide +kernel
lemma tM3951 : RF 3951 := pE cM3951 (bc s411_a3951 ball_nil) oM3951
abbrev IM3959 := mI 68719476735 8647333406 LM3951 (inpA 3959)
lemma s411_a3959 : SR 255651840 3959 8 := mS (by decide +kernel) s411
lemma oM3959 : okE 0x20 0x24 IM3959 = true := by decide +kernel
lemma tM3959 : RF 3959 := pE cM3951 (bc s411_a3959 ball_nil) oM3959
abbrev IM3963 := mI 68719476735 8647333406 LM3951 (inpA 3963)
lemma s411_a3963 : SR 255651840 3963 8 := mS (by decide +kernel) s411
lemma oM3963 : okE 0x20 0x24 IM3963 = true := by decide +kernel
lemma tM3963 : RF 3963 := pE cM3951 (bc s411_a3963 ball_nil) oM3963
abbrev IM3965 := mI 68719476735 8647333406 LM3823 (inpA 3965)
lemma s417_a3965 : SR 255652800 3965 9 := mS (by decide +kernel) s417
lemma oM3965 : okE 0x20 0x23 IM3965 = true := by decide +kernel
lemma tM3965 : RF 3965 := pE cM3823 (bc s417_a3965 ball_nil) oM3965
abbrev IM3966 := mI 68719476735 8647333406 LM3070 (inpA 3966)
lemma s239_a3966 : SR 25088062935 3966 11 := mS (by decide +kernel) s239
lemma oM3966 : okE 0x20 0x21 IM3966 = true := by decide +kernel
lemma tM3966 : RF 3966 := pE cM3070 (bc s239_a3966 ball_nil) oM3966
abbrev IM3967 := mI 68719476735 8647333406 LM3951 (inpA 3967)
lemma oM3967 : okE 0x20 0x24 IM3967 = true := by decide +kernel
lemma tM3967 : RF 3967 := pE cM3951 (bc s411 ball_nil) oM3967
abbrev LM3999 := [(31625054045,10)]
lemma cM3999 : cS 68719476735 8647333406 60072143329 M0 0x20 0x23 13 LM3999 = true := by decide +kernel
abbrev IM3999 := mI 68719476735 8647333406 LM3999 (inpA 3999)
lemma s424_a3999 : SR 31625054045 3999 9 := mS (by decide +kernel) s424
lemma oM3999 : okE 0x20 0x23 IM3999 = true := by decide +kernel
lemma tM3999 : RF 3999 := pE cM3999 (bc s424_a3999 ball_nil) oM3999
abbrev IM4015 := mI 68719476735 8647333406 LM3999 (inpA 4015)
lemma s424_a4015 : SR 31625054045 4015 9 := mS (by decide +kernel) s424
lemma oM4015 : okE 0x20 0x23 IM4015 = true := by decide +kernel
lemma tM4015 : RF 4015 := pE cM3999 (bc s424_a4015 ball_nil) oM4015
abbrev LM4023 := [(31632654365,10)]
lemma cM4023 : cS 68719476735 8647333406 60072143329 M0 0x20 0x23 13 LM4023 = true := by decide +kernel
abbrev IM4023 := mI 68719476735 8647333406 LM4023 (inpA 4023)
lemma s429_a4023 : SR 31632654365 4023 9 := mS (by decide +kernel) s429
lemma oM4023 : okE 0x20 0x23 IM4023 = true := by decide +kernel
lemma tM4023 : RF 4023 := pE cM4023 (bc s429_a4023 ball_nil) oM4023
abbrev IM4027 := mI 68719476735 8647333406 LM3835 (inpA 4027)
lemma s345_a4027 : SR 119304199 4027 8 := mS (by decide +kernel) s345
lemma oM4027 : okE 0x20 0x24 IM4027 = true := by decide +kernel
lemma tM4027 : RF 4027 := pE cM3835 (bc s345_a4027 ball_nil) oM4027
abbrev IM4029 := mI 68719476735 8647333406 LM3999 (inpA 4029)
lemma s424_a4029 : SR 31625054045 4029 9 := mS (by decide +kernel) s424
lemma oM4029 : okE 0x20 0x23 IM4029 = true := by decide +kernel
lemma tM4029 : RF 4029 := pE cM3999 (bc s424_a4029 ball_nil) oM4029
abbrev IM4030 := mI 68719476735 8647333406 LM3999 (inpA 4030)
lemma s424_a4030 : SR 31625054045 4030 9 := mS (by decide +kernel) s424
lemma oM4030 : okE 0x20 0x23 IM4030 = true := by decide +kernel
lemma tM4030 : RF 4030 := pE cM3999 (bc s424_a4030 ball_nil) oM4030
abbrev IM4031 := mI 68719476735 8647333406 LM3999 (inpA 4031)
lemma oM4031 : okE 0x20 0x23 IM4031 = true := by decide +kernel
lemma tM4031 : RF 4031 := pE cM3999 (bc s424 ball_nil) oM4031
abbrev LM4063 := [(33294251999,11),(67628687422,11),(33806219231,11),(59993190455,11),(59978776055,11),(46903767083,10),(33814216735,10),(32723560320,10),(63250345658,10)]
lemma cM4063 : cS 68719476735 8647333406 60072143329 M0 0x20820820820820 0x238e38e28a28a2 13 LM4063 = true := by decide +kernel
abbrev IM4063 := mI 68719476735 8647333406 LM4063 (inpA 4063)
lemma s305_a4063 : SR 59978776055 4063 10 := mS (by decide +kernel) s305
lemma s456_a4063 : SR 59993190455 4063 10 := mS (by decide +kernel) s456
lemma s363_a4063 : SR 33806219231 4063 10 := mS (by decide +kernel) s363
abbrev fM4063 (k : ℕ) (s : St) := !noptF 68719476735 8647333406 60072143329 M0 0x20820820820820 k s.ls s.pz s.ws
abbrev KM4063 : List St := kidsL 68719476735 M0 0x20820820820820 12 ⟨0, Nat.sub 0x238e38e28a28a2 (sumC IM4063), IM4063⟩
abbrev Hx24 : List St := ((KM4063.drop 0).take 1)
abbrev Cx24 : List St := (Hx24.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx24 : Cx24.all (fM4063 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx24 : Hx24.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex24 : Hx24.all (fM4063 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx24 gx24 hx24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4063_1 : ((KM4063.drop 1).take 8).all (fM4063 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4063_2 : ((KM4063.drop 9).take 3).all (fM4063 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4063_3 : ((KM4063.drop 12).take 4).all (fM4063 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4063_4 : (KM4063.drop 16).all (fM4063 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4063 : KM4063.all (fM4063 12) = true := all_first KM4063 (fM4063 12) 1 ex24 (all_next KM4063 (fM4063 12) 1 8 jM4063_1 (all_next KM4063 (fM4063 12) 9 3 jM4063_2 (all_next KM4063 (fM4063 12) 12 4 jM4063_3 jM4063_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM4063 : !isGoalW 8647333406 IM4063 = true := by decide +kernel
lemma tM4063 : RF 4063 := prove_rootFreeExactStep1 (k := 10) cM4063 (bc s450 (bc s452 (bc s363_a4063 (bc s456_a4063 (bc s305_a4063 (bc s459 (bc s462 (bc s463 (bc s468 ball_nil))))))))) gM4063 oM4063
abbrev IM4079 := mI 68719476735 8647333406 LM3567 (inpA 4079)
lemma oM4079 : okE 0x20 0x24 IM4079 = true := by decide +kernel
lemma tM4079 : RF 4079 := pE cM3567 (bc s56 ball_nil) oM4079
abbrev LM4087 := [(59993190455,11),(32723558430,10),(32723560320,10),(63265549952,10),(25087968727,10),(16361718735,10),(16361779215,10),(392000983,10),(33294251999,10)]
lemma cM4087 : cS 68719476735 8647333406 60072143329 M0 0x20820820820820 0x238e38e38e38e2 13 LM4087 = true := by decide +kernel
abbrev IM4087 := mI 68719476735 8647333406 LM4087 (inpA 4087)
lemma s483_a4087 : SR 33294251999 4087 9 := mS (by decide +kernel) s483
lemma s482_a4087 : SR 392000983 4087 9 := mS (by decide +kernel) s482
lemma s481_a4087 : SR 16361779215 4087 9 := mS (by decide +kernel) s481
lemma s456_a4087 : SR 59993190455 4087 10 := mS (by decide +kernel) s456
abbrev fM4087 (k : ℕ) (s : St) := !noptF 68719476735 8647333406 60072143329 M0 0x20820820820820 k s.ls s.pz s.ws
abbrev KM4087 : List St := kidsL 68719476735 M0 0x20820820820820 12 ⟨0, Nat.sub 0x238e38e38e38e2 (sumC IM4087), IM4087⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4087_0 : (KM4087.take 2).all (fM4087 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4087_1 : ((KM4087.drop 2).take 2).all (fM4087 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4087_2 : ((KM4087.drop 4).take 3).all (fM4087 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4087_3 : ((KM4087.drop 7).take 2).all (fM4087 12) = true := by decide +kernel
abbrev Hx25 : List St := ((KM4087.drop 9).take 1)
abbrev Cx25 : List St := (Hx25.flatMap (kidsL 68719476735 M0 0x20820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx25 : Cx25.all (fM4087 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx25 : Hx25.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex25 : Hx25.all (fM4087 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x20820820820820 9 Hx25 gx25 hx25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4087_5 : ((KM4087.drop 10).take 4).all (fM4087 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4087_6 : ((KM4087.drop 14).take 4).all (fM4087 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4087_7 : ((KM4087.drop 18).take 4).all (fM4087 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4087_8 : ((KM4087.drop 22).take 9).all (fM4087 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4087_9 : (KM4087.drop 31).all (fM4087 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4087 : KM4087.all (fM4087 12) = true := all_first KM4087 (fM4087 12) 2 jM4087_0 (all_next KM4087 (fM4087 12) 2 2 jM4087_1 (all_next KM4087 (fM4087 12) 4 3 jM4087_2 (all_next KM4087 (fM4087 12) 7 2 jM4087_3 (all_next KM4087 (fM4087 12) 9 1 ex25 (all_next KM4087 (fM4087 12) 10 4 jM4087_5 (all_next KM4087 (fM4087 12) 14 4 jM4087_6 (all_next KM4087 (fM4087 12) 18 4 jM4087_7 (all_next KM4087 (fM4087 12) 22 9 jM4087_8 jM4087_9))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM4087 : !isGoalW 8647333406 IM4087 = true := by decide +kernel
lemma tM4087 : RF 4087 := prove_rootFreeExactStep1 (k := 10) cM4087 (bc s456_a4087 (bc s471 (bc s472 (bc s474 (bc s477 (bc s480 (bc s481_a4087 (bc s482_a4087 (bc s483_a4087 ball_nil))))))))) gM4087 oM4087
abbrev IM4091 := mI 68719476735 8647333406 LM3835 (inpA 4091)
lemma oM4091 : okE 0x20 0x24 IM4091 = true := by decide +kernel
lemma tM4091 : RF 4091 := pE cM3835 (bc s345 ball_nil) oM4091
abbrev LM4093 := [(1005567739,11),(59992968695,11),(937393655,11),(33806219231,11),(33814345664,11),(64340868859,11),(67612438462,11),(528349151,11),(59978776055,11),(33294251999,10),(66588503998,10),(66521915261,10),(788724719,10),(55630052544,10)]
lemma cM4093 : cS 68719476735 8647333406 60072143329 M0 0x820820820820820820820 0x8e38e38e28a28a28a28a2 13 LM4093 = true := by decide +kernel
abbrev IM4093 := mI 68719476735 8647333406 LM4093 (inpA 4093)
lemma s280_a4093 : SR 788724719 4093 9 := mS (by decide +kernel) s280
lemma s195_a4093 : SR 66521915261 4093 9 := mS (by decide +kernel) s195
lemma s177_a4093 : SR 66588503998 4093 9 := mS (by decide +kernel) s177
lemma s483_a4093 : SR 33294251999 4093 9 := mS (by decide +kernel) s483
lemma s305_a4093 : SR 59978776055 4093 10 := mS (by decide +kernel) s305
lemma s402_a4093 : SR 528349151 4093 10 := mS (by decide +kernel) s402
lemma s171_a4093 : SR 64340868859 4093 10 := mS (by decide +kernel) s171
lemma s371_a4093 : SR 33814345664 4093 10 := mS (by decide +kernel) s371
lemma s363_a4093 : SR 33806219231 4093 10 := mS (by decide +kernel) s363
lemma s484_a4093 : SR 937393655 4093 10 := mS (by decide +kernel) s484
abbrev fM4093 (k : ℕ) (s : St) := !noptF 68719476735 8647333406 60072143329 M0 0x820820820820820820820 k s.ls s.pz s.ws
abbrev KM4093 : List St := kidsL 68719476735 M0 0x820820820820820820820 12 ⟨0, Nat.sub 0x8e38e38e28a28a28a28a2 (sumC IM4093), IM4093⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4093_0 : (KM4093.take 1).all (fM4093 12) = true := by decide +kernel
abbrev Hx26 : List St := ((KM4093.drop 1).take 1)
abbrev Cx26 : List St := (Hx26.flatMap (kidsL 68719476735 M0 0x820820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx26 : Cx26.all (fM4093 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx26 : Hx26.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex26 : Hx26.all (fM4093 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x820820820820820820820 9 Hx26 gx26 hx26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4093_2 : ((KM4093.drop 2).take 4).all (fM4093 12) = true := by decide +kernel
abbrev Hx27 : List St := ((KM4093.drop 6).take 1)
abbrev Cx27 : List St := (Hx27.flatMap (kidsL 68719476735 M0 0x820820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx27 : Cx27.all (fM4093 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx27 : Hx27.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex27 : Hx27.all (fM4093 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x820820820820820820820 9 Hx27 gx27 hx27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4093_4 : ((KM4093.drop 7).take 3).all (fM4093 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4093_5 : ((KM4093.drop 10).take 1).all (fM4093 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4093_6 : ((KM4093.drop 11).take 1).all (fM4093 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4093_7 : ((KM4093.drop 12).take 2).all (fM4093 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4093_8 : ((KM4093.drop 14).take 7).all (fM4093 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4093_9 : ((KM4093.drop 21).take 5).all (fM4093 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4093_10 : (KM4093.drop 26).all (fM4093 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4093 : KM4093.all (fM4093 12) = true := all_first KM4093 (fM4093 12) 1 jM4093_0 (all_next KM4093 (fM4093 12) 1 1 ex26 (all_next KM4093 (fM4093 12) 2 4 jM4093_2 (all_next KM4093 (fM4093 12) 6 1 ex27 (all_next KM4093 (fM4093 12) 7 3 jM4093_4 (all_next KM4093 (fM4093 12) 10 1 jM4093_5 (all_next KM4093 (fM4093 12) 11 1 jM4093_6 (all_next KM4093 (fM4093 12) 12 2 jM4093_7 (all_next KM4093 (fM4093 12) 14 7 jM4093_8 (all_next KM4093 (fM4093 12) 21 5 jM4093_9 jM4093_10)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM4093 : !isGoalW 8647333406 IM4093 = true := by decide +kernel
lemma tM4093 : RF 4093 := prove_rootFreeExactStep1 (k := 10) cM4093 (bc s99 (bc s114 (bc s484_a4093 (bc s363_a4093 (bc s371_a4093 (bc s171_a4093 (bc s490 (bc s402_a4093 (bc s305_a4093 (bc s483_a4093 (bc s177_a4093 (bc s195_a4093 (bc s280_a4093 (bc s491 ball_nil)))))))))))))) gM4093 oM4093
abbrev IM4094 := mI 68719476735 8647333406 LM3070 (inpA 4094)
lemma oM4094 : okE 0x20 0x21 IM4094 = true := by decide +kernel
lemma tM4094 : RF 4094 := pE cM3070 (bc s239 ball_nil) oM4094
abbrev LM4095 := [(51266908207,11),(937393655,11),(33814343711,11),(33806219231,11),(33814345664,11),(64356335296,11),(59993190455,11),(33814218719,11),(528349151,11),(59978776055,11),(32723560350,10),(67612438462,10),(67628687422,10),(33294251999,10),(66588503998,10),(66537902141,10),(67628691328,10),(1056698302,10),(64340865083,10),(788724719,10)]
lemma cM4095 : cS 68719476735 8647333406 60072143329 M0 0x820820820820820820820820820820 0x8e38e38e38e38e38a28a28a28a28a2 13 LM4095 = true := by decide +kernel
abbrev IM4095 := mI 68719476735 8647333406 LM4095 (inpA 4095)
abbrev fM4095 (k : ℕ) (s : St) := !noptF 68719476735 8647333406 60072143329 M0 0x820820820820820820820820820820 k s.ls s.pz s.ws
abbrev KM4095 : List St := kidsL 68719476735 M0 0x820820820820820820820820820820 12 ⟨0, Nat.sub 0x8e38e38e38e38e38a28a28a28a28a2 (sumC IM4095), IM4095⟩
abbrev Hx28 : List St := ((KM4095.drop 0).take 1)
abbrev Cx28 : List St := (Hx28.flatMap (kidsL 68719476735 M0 0x820820820820820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx28 : Cx28.all (fM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx28 : Hx28.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex28 : Hx28.all (fM4095 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x820820820820820820820820820820 9 Hx28 gx28 hx28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_1 : ((KM4095.drop 1).take 3).all (fM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_2 : ((KM4095.drop 4).take 4).all (fM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_3 : ((KM4095.drop 8).take 1).all (fM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_4 : ((KM4095.drop 9).take 1).all (fM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_5 : ((KM4095.drop 10).take 1).all (fM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_6 : ((KM4095.drop 11).take 7).all (fM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_7 : ((KM4095.drop 18).take 1).all (fM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_8 : ((KM4095.drop 19).take 5).all (fM4095 12) = true := by decide +kernel
abbrev Hx29 : List St := ((KM4095.drop 24).take 1)
abbrev Cx29 : List St := (Hx29.flatMap (kidsL 68719476735 M0 0x820820820820820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx29 : Cx29.all (fM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx29 : Hx29.all (fun s => !isGoalW 8647333406 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex29 : Hx29.all (fM4095 12) = true := expand_refute 68719476735 8647333406 60072143329 M0 0x820820820820820820820820820820 9 Hx29 gx29 hx29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_10 : ((KM4095.drop 25).take 6).all (fM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_11 : ((KM4095.drop 31).take 12).all (fM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_12 : ((KM4095.drop 43).take 14).all (fM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM4095_13 : (KM4095.drop 57).all (fM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4095 : KM4095.all (fM4095 12) = true := all_first KM4095 (fM4095 12) 1 ex28 (all_next KM4095 (fM4095 12) 1 3 jM4095_1 (all_next KM4095 (fM4095 12) 4 4 jM4095_2 (all_next KM4095 (fM4095 12) 8 1 jM4095_3 (all_next KM4095 (fM4095 12) 9 1 jM4095_4 (all_next KM4095 (fM4095 12) 10 1 jM4095_5 (all_next KM4095 (fM4095 12) 11 7 jM4095_6 (all_next KM4095 (fM4095 12) 18 1 jM4095_7 (all_next KM4095 (fM4095 12) 19 5 jM4095_8 (all_next KM4095 (fM4095 12) 24 1 ex29 (all_next KM4095 (fM4095 12) 25 6 jM4095_10 (all_next KM4095 (fM4095 12) 31 12 jM4095_11 (all_next KM4095 (fM4095 12) 43 14 jM4095_12 jM4095_13))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM4095 : !isGoalW 8647333406 IM4095 = true := by decide +kernel
lemma tM4095 : RF 4095 := prove_rootFreeExactStep1 (k := 10) cM4095 (bc s493 (bc s484 (bc s362 (bc s363 (bc s371 (bc s146 (bc s456 (bc s385 (bc s402 (bc s305 (bc s494 (bc s495 (bc s496 (bc s483 (bc s177 (bc s308 (bc s500 (bc s507 (bc s162 (bc s280 ball_nil)))))))))))))))))))) gM4095 oM4095
abbrev allMasks : List ℕ := [2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev allRootW : List W := mkInpwA 68719476735 8647333406 [] INP_ALL
abbrev validRoots : List (List W) := allRootW.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot M0 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x 68719476735 == x) && (x != 0) && (x != 68719476735)) = true := by decide +kernel
theorem fullRootImpossible {m : ℕ} (h : RF m) (zs : List ℕ)
    (hk : zs.length ≤ 13) :
    ¬livePor (bopM 68719476735) (uopM 68719476735) 8647333406 0 zs (inpA m).toFinset := by
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& 68719476735 = x ∧ x ≠ 0 ∧ x ≠ 68719476735 := by
    have hp := List.all_eq_true.mp fullInputProper x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true,land_eq,and_assoc] using hp
  apply h zs (inpA m).toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hp := valid hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hp.1⟩), hp.2⟩
  · intro x hx
    rw [(valid hx).1]
    exact List.mem_toFinset.mpr hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullRefute
    (every : ∀ m ∈ allMasks, RF m) : SubRefute 68719476735 13 := by
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  have chk : checkNodeS 68719476735 8647333406 60072143329 M0 0 0 13 [] = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 68719476735 13 := fullRefute (bc (P := RF) tM2015 (bc (P := RF) tM2031 (bc (P := RF) tM2039 (bc (P := RF) tM2043 (bc (P := RF) tM2045 (bc (P := RF) tM2046 (bc (P := RF) tM2047 (bc (P := RF) tM3039 (bc (P := RF) tM3055 (bc (P := RF) tM3063 (bc (P := RF) tM3067 (bc (P := RF) tM3069 (bc (P := RF) tM3070 (bc (P := RF) tM3071 (bc (P := RF) tM3551 (bc (P := RF) tM3567 (bc (P := RF) tM3575 (bc (P := RF) tM3579 (bc (P := RF) tM3581 (bc (P := RF) tM3582 (bc (P := RF) tM3583 (bc (P := RF) tM3807 (bc (P := RF) tM3823 (bc (P := RF) tM3831 (bc (P := RF) tM3835 (bc (P := RF) tM3837 (bc (P := RF) tM3838 (bc (P := RF) tM3839 (bc (P := RF) tM3935 (bc (P := RF) tM3951 (bc (P := RF) tM3959 (bc (P := RF) tM3963 (bc (P := RF) tM3965 (bc (P := RF) tM3966 (bc (P := RF) tM3967 (bc (P := RF) tM3999 (bc (P := RF) tM4015 (bc (P := RF) tM4023 (bc (P := RF) tM4027 (bc (P := RF) tM4029 (bc (P := RF) tM4030 (bc (P := RF) tM4031 (bc (P := RF) tM4063 (bc (P := RF) tM4079 (bc (P := RF) tM4087 (bc (P := RF) tM4091 (bc (P := RF) tM4093 (bc (P := RF) tM4094 (bc (P := RF) tM4095 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (8647333406 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP
end PEqualNP.Outside.V_meta_125370__k14_aux

namespace PEqualNP.Outside.V_meta_125370__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit := ⟨[⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [2, 16]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [13, 10]⟩,
    ⟨GateOp.or, [19, 17]⟩,
    ⟨GateOp.or, [6, 18]⟩,
    ⟨GateOp.or, [0, 14]⟩,
    ⟨GateOp.and, [21, 20]⟩,
    ⟨GateOp.and, [22, 12]⟩,
    ⟨GateOp.or, [23, 24]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end PEqualNP.Outside.V_meta_125370__k14.Wit

open PEqualNP.Outside.V_meta_125370__k14.Wit in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125370__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8647333406 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8647333406 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125370__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
