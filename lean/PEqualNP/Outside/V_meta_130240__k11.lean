import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130240__k11

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def target (x : Fin 6 → Bool) : Bool := (17361650321865399679 : ℕ).testBit (tableIndex x)

def wit : Circuit := ⟨[⟨.and,[0,1]⟩, ⟨.not,[6]⟩, ⟨.or,[1,3]⟩, ⟨.or,[2,7]⟩, ⟨.or,[0,5]⟩, ⟨.and,[8,9]⟩, ⟨.or,[11,4]⟩, ⟨.and,[2,5]⟩, ⟨.and,[10,12]⟩, ⟨.not,[14]⟩, ⟨.or,[13,15]⟩],16⟩

theorem upper : HasCircuitSize 6 target 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem gateBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Nat}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Nat} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m

def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Nat}
    {src dst : Nat} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List (Nat × List Nat × Nat × Nat)}
    {source destination : (Nat × List Nat × Nat × Nat)} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Nat) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map witnessWord).toFinset.card - 1) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  omega

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : Lower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuild live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := buildableWords built starts
  have lower := known ys built' out
  omega

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Nat} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem readWordMasked {mask : Nat} {ws : List Nat}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def projectDAGStock (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {min : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : Lower oldMask old oldGoal min)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    Lower mask stock goal min := by
  simp only [dagShiftCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩ := ok
  obtain ⟨andG,orG,xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  apply lowerMap (dagShift mask move) zero masks (fun w => by rw [xorG,masks]) andG orG (suppliesOfCheck supply)
  rwa [goals]

def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsEvalWord {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) 
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let y : Fin n → Bool := fun k => j.testBit k.val
  have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hfg : goal.getLsbD j = f y :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn y)).getD C.output false = f y at hevj
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega

def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0xf0f0f8fb55555d7f
def s0Mask : Nat := 0xff000000ff00
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 2, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 8, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := (0x150bc522f140bc1e2f068bc122f150b8522e140b81e2e068b8122e150b4522d140b41e2d068b4122d150b0522c140b01e2c068b0122c150ac522b140ac1e2b068ac122b15038520e140381e0e06838120e15030520c140301e0c06830120c1502c520b1402c1e0b0682c120b15028520a140281e0a06828120a150205208140201e08068201208, 60)
def s0Witnesses := unpackWitnesses s0StockWords []
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c4c189831306260c48388871106201c3c387830e0e1a1c34186070b0e160c2c185830b06160c245848309060e2c1838286fe3dfa1be87799ef115e20bb877686ed05da0bb037586e345c22b7c56f82d935b01b5c36b82d705a26b3c5668acb15941b2436482c80d846b0436006c005800b0016002bf0d7e0af455e82bd05781af015d86ba0d740ae055c02b32d660acc15906ab3d560aa835486a23d440a8814d9e9b05341a6814d029a05321a6034b86960d2c0a5814a869505281a4c34982920d221a40347868e0d1c0a20d4402851d0629f4d3e827c0cf809d8d3b027604ec09c4b38826e1cd639a45330e5f3cbc196c72c8a5904a669407270a4e049c0938126864d049a0934126064c0498092c32506490c90191c3238247048078f471e063a147218e031b86360c6a18d031a02330c6418c8119022c345618ac115822a0c5408a811486280c4e18983130226044a188c51182220c4218841108221043e287830e0a1c0438086850a1a130c2038385041a070c00780010001fe13f827ec2fd81f343e607c82f521e813cc27904f109e013c0077c2ef05de03ba17702ea21d30ba417404e709cd0b981714ee281c5037e66fc0de89bb136a66d02da01b4035e56bc0d781a9335206a02d309a41348067cacf819d132e661a2b85962729d44ea89259157a10d3e5e734cd96994f2d2c4fd491710301c6032b055808340b680bd801b0001 0x1cd01c730061cb318574c61ca028724c91c8624571891c5628700ca1c7018718031c2010679891c592c7118811331d6acc69bd31470c0652c0087080416b624704c915b00c7024b1bf620610c69bc3146f8069a5012660021a49346e8c91bd6286f0ca1b90186eccc1a36286bc0a1ba92c6e5899a26204a8c511301e68c0755900e66c021b83306dcc61b60345640619592c561895296206d0c9515314450021b56306ccc91b492c4a1881b3326644c515701a63c021b26306c5891b003455c091af628644061ae0286b64c1a931c6b64b1ac6206acc799c31458c035270086a80c11101844cca160318588031a932868c061a9630590071110186a24b1a4620684c952631444c0219901c6a24b194620494c519b01e69c075a600e44c021a5010644091a492c651881a0319490c51a301a688065130086864b1a06205ecca97131e500c517201e67c0219e3286798c19d0106440615e3186718c19901c66c0719a010664c711301c444c61463186564b123620648ca98d31a454c5112008660c719002865c0718f3286580319592c4898818c31a450c519400d4480219301c64a4b191620640c998f314638065210086364b18c620460c518b01e458021553186280a18901c61e4c181630550c618233054c0317c328620c716f01c61e4b186620614c797a3146100795600d4f80215200c6018c15131860c0c18263053c0318192c6018817f31e5f8c511100d4f40217d6305f0cc17b0185e98c1790305e00717831c5d58c1773305bc0a17601c5d18917592c5d18817231e5ccc516e02a4440353c0085c9891710245b0031700245bd8c16e0185a4ca16b0285a0ca16c31c5b40416c31c5ad8c16a01c5a64b16862044cc79673145200353b00859806165630590c711601c590c912f01858d8c16231c5800715e01c51806161630580cc15f02844cca15e3245518d15d0185624b13a620534ca9453145700651100852c0715233456cc715a01c528ca15900c5624b15162a4e58814431455c035110085598c15592c55188153326548c65513145240494300851c0a1480105418c14f3345380a14d92c5318814b32a528c514902a5200654700d4e0021460185164b14462050cca9203145080792f00e504035110084e9891323284e589131328500c91300284600613f0104f98c13d3304f0c913b31c4b8071160104ea4b1396204e0c79203144dc0a92e0124b4045110084dc0313601c4d64c1303284d00d13301c4b8031173184ca4b1316204c0c792f3144b80391100d4b40212992c4998a92362046cc75153144400212c31c4ac071246284a80612992c4898811a31d450c51280194400212763049a4b125620490c511901d44c0212392c48988112314484079200124400211f01c47a4c1193284740d11c01c46e4b11a620464c7918314458021173184580711592c4518811331e448c511100d440021019353fa4c4e992c3798d4d86313258a8a762025ccd48c331148c642c31443c0a90e0264340790c01a42c0490a00e3d24b4e892c3458acc862a2f189cb36212998808232b1dcc9c6a31f184c6c51319100c542b3144240ad0802741c07d0601b41404d0400f40c0241700840b0e10192c3f5898fc6253cd880d0335400cc4c331e294c50810353fc0c48b0251400342a0083fb0e0fd9363f24d4f292c3ed880c232a2ecc94fa31e3e4c74f831c2d8c64a431424c0d4760253dc078f601d3d40706f01913c034290083d30e0f39363ca4c8c162a3358a4c06282e9894a36201f8ca475325138c64283143c40d8f00323bc078ee01a3b4064ec0183ac048ea00e3a64b4e892c3698acd76272c9884a2620248cac8a3271a4c7c6031b134c643f31509cc50e702b39809ce501f39006ce301938804ce100f3800241700837f0e0de92c3418d4dd6323718c4db630369880d6326354c94cc31e2c4c50680353640c45f00d098020d8c3835e4b0d66363558d4cb62a2c1880d432a2d8c98d3314178064d2011158034250083470e0d093633e4c8ce92c335880cc33632ccc8b931a2e0c64af3141980a4ca02518c0445d00d090020c992d3224b0c762b31989cc5621311880c332b308c9cc1315300c508e02b22409cbf01f2f806cbd0191e804c7400f0f8024230082f30e0bb9322ea4b0b962a2e18a4ae6202dccd8b63322d4c505c0192d00445400d088020b3c382ca4b0b16362c18c8af62a2b98986231d16cc64213142b40d8ac0322ac0a8aa0262a4048a800e29e4b4a692c2958aca462728d884a2620234cac883271e4c7c7331b0f4c54203142840aca002727c07c9e01e27406c9c01326c03c9a00e264024170082630e09792c2058d4966322558c49463024d894926201a0cd491332240cc48f330238c788d31421c098860251e00785a00e1300344b00c0f00208cc3822e4d48a92c2258a88862021ccd886335128c643b3142140a86f0262100785601a20c02082c382064d8809321fe4b07e620198ca47d3261f0c947b3241e8c78793141e00d87201a1c40644900d0e802077c381da4c87592c1d18a8736201c8ca871329120c64393141c00d86f0321b80786d01d1b00705401a1ac0206ac381a64b06863619d8c86662a1958986462018cca8623141640385800d0e002061c381824b05f6361798c85d62a1718985b620168cd85931e160c743731415c0d8560321540a85402614c0205292d1464b05062b13d89c4e6211358804c32b12cca84a327124c7c4831b0d8c543531411c0ac4602711407c4401e10c06c4200910402040c380fe4b03e62a0f58803c3360eccc83a32a0e4c983831e0dcc68363190d4c60340360cc0c83202a0c40983001e0bc0742e01c0b40682c92d0ae4b02a62b0a589c2862109d8802632b094c9c2431f08cc782231b084c542031407c0ac1e02707407c1c01b06c04c1a01106403c1800905c0201692d0564b01462b04d89c126210458801032b03cc9c0e31f034c780c31b02cc540a3140240ac0802701c07c0601b01404c0400f00c034020090040200000f 15 5 12 9 1 6
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 9 21 0x721e0310e31886014424c9210c49060187e0063f24b1f2c40f90197c8083e0c91ef258f66207b00d3d98a1e6650f3330794963b5899da660ec3187601a3ad8c1d1258e43267231838d891c6068e2628708143824b1b8c40dc31e6e01836d8c19b258c501d6280731404187258c101a6080cb064b17cc40be0085f3182e00416ec60b201c578082b4c7158638a501c528062924b14601aa301c50c9627d8813e64c9f3144f80ca7e4b136c409b01e4d814264071326389692c4ab10254c792a03c9503049b1824a4b120c409031e4818a2418c11e6608f01847b182380c11c638863304100e2024b0f8c407c3143e3121ec090f60487a6303c80c1e4040e8638736303880e1c24b0dac406d3143680c1b18c0d2648646303018e17d8c0b0660580282b992158060a60325231c2800e1400309f2584e00d273181364b098c404c3262618c930c5098c60483342401411e4b08ac404532a2298a1140a88a0324500d2280c10e4b084c404232a2100f108034846483f0101f3180f4cc07a6483b31c1d4960d98806c63c3600c1a80e0d24c0660683201c194960bd8805e63c2f314178070bc0205e6382a01c1500c0a64b0500322863013c96091880486282492c10b10084078420242101c0fc980780d03a0381d92c0db1006cc78366281b3180c80e0664b030c401831e0c18a060034300101802a0b81305c0782e034170120b80705c0ac2c04e1601f0b00d85804c2c01e160090b61c0564b02a662150310ae1c0524d82926a146200a18f050c74286381401e0a00e850070298701393609c9904c0d8260641301e0980d04c06426030130120980704e4b4252581202b0901384807c24036120190900984803c2401212c3808c960458c822c621163008b100440c4238701092c0831b0418d42065410314080088430e01f26c0f93207c9603d8801e66c0f3320781283e4b41d2580e62b073138398841cc400e32b07193838c541c6280e01f0700d8380641d8700d93206c960358a81ac520d33606999034c501a0220dc38064960318d818c640c62a063130300d8180640c02a060130300481801c0c92d05c9602d8ac16c4e0b62105b1002c0ac1604e0b01f0580f02c06c160260b00f0580702c024178700a92c053190298c414c600a62505310028cc8146620a3300518f028c50158700993504c960258a812c40093360499a8240a81203c0900804e1c0224d8112640892c04310020c981064a083240418f020c501006c08c3803c9901e4b00ec54076200399501cca40e06c070320380f01c0740e0380700803e1c01a4b00cc6c06632033150198980cc400632a0318a01b0e00b2580563602b190158a80ac4c056200299b014c780a63a05036028190140a80a04c0500802c968124b008c560462702310811880086560432a02193810c7c086360402b0201381007c0803c0401b02004810020098700392c01b1500d8800666c033320199500cc980663c0331a0198c80cc600606c030320181500c0980603c0301d0180e00c0680725a0292c0131580989c04c420262001195808c9c0463e0231e0118d808c54046280202b0101380807c04036020130100880803c0401202008014968064b002c560162700b1080588002656013270098f804c7802636013150098a0040ac0204e0101f0080d80404c0201e0100d008048040200201e00 i
def s0Tags := dagTraceTags s0Mask 60 (dagTagBases s0StockWords 0xfffffffc0000000ffffff03ffc0000fff000fff03ffc0fc0fc0fc003f000 0xe38e38e38e38e381861861861861869249249249249245d75d75d75d75d7 60) 7 s0Data
def s0States := dagTrace s0Mask s0StockWords 7 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 64 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 462 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 7 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 462 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 462 s0States s0Moves s0Links 0) s0StockWords 7 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block16 : treeBlock 16 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block32 : treeBlock 32 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block48 : treeBlock 48 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block64 : treeBlock 64 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block80 : treeBlock 80 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block96 : treeBlock 96 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block112 : treeBlock 112 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block128 : treeBlock 128 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block144 : treeBlock 144 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block160 : treeBlock 160 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block176 : treeBlock 176 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block192 : treeBlock 192 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block208 : treeBlock 208 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block224 : treeBlock 224 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block240 : treeBlock 240 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block256 : treeBlock 256 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block272 : treeBlock 272 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block288 : treeBlock 288 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block304 : treeBlock 304 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block320 : treeBlock 320 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block336 : treeBlock 336 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block352 : treeBlock 352 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block368 : treeBlock 368 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block384 : treeBlock 384 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block400 : treeBlock 400 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block416 : treeBlock 416 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block432 : treeBlock 432 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block448 : treeBlock 448 14 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 462 s0Check = true := (@treeBlock_merge 0 224 238 _ (@treeBlock_merge 0 112 112 _ (@treeBlock_merge 0 48 64 _ (@treeBlock_merge 0 16 32 _ s0Block0 (@treeBlock_merge 16 16 16 _ s0Block16 s0Block32)) (@treeBlock_merge 48 32 32 _ (@treeBlock_merge 48 16 16 _ s0Block48 s0Block64) (@treeBlock_merge 80 16 16 _ s0Block80 s0Block96))) (@treeBlock_merge 112 48 64 _ (@treeBlock_merge 112 16 32 _ s0Block112 (@treeBlock_merge 128 16 16 _ s0Block128 s0Block144)) (@treeBlock_merge 160 32 32 _ (@treeBlock_merge 160 16 16 _ s0Block160 s0Block176) (@treeBlock_merge 192 16 16 _ s0Block192 s0Block208)))) (@treeBlock_merge 224 112 126 _ (@treeBlock_merge 224 48 64 _ (@treeBlock_merge 224 16 32 _ s0Block224 (@treeBlock_merge 240 16 16 _ s0Block240 s0Block256)) (@treeBlock_merge 272 32 32 _ (@treeBlock_merge 272 16 16 _ s0Block272 s0Block288) (@treeBlock_merge 304 16 16 _ s0Block304 s0Block320))) (@treeBlock_merge 336 64 62 _ (@treeBlock_merge 336 32 32 _ (@treeBlock_merge 336 16 16 _ s0Block336 s0Block352) (@treeBlock_merge 368 16 16 _ s0Block368 s0Block384)) (@treeBlock_merge 400 32 30 _ (@treeBlock_merge 400 16 16 _ s0Block400 s0Block416) (@treeBlock_merge 432 16 14 _ s0Block432 s0Block448)))))
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 8 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp [s0Cuts]
def s1Mask : Nat := 0xffff0000ffff
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 2, 3, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 10, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : (Nat × Nat) := (0x150905224140904424078901a24048900e241508c52231408c44230788c1a230488c0e23150845221140844421078841a21048840e21150805220140804420078801a20048800e2015038520e14038440e078381a0e048380e0e15030520c14030440c078301a0c048300e0c1502c520b1402c440b0782c1a0b0482c0e0b15028520a14028440a078281a0a048280e0a150205208140204408078201a08048200e08150185206140184406078181a06048180e06150145205140144405078141a05048140e05150105204140104404078101a04048100e041500c52031400c44030780c1a030480c0e03150085202140084402078081a02048080e02150045201140044401078041a01048040e01150005200140004400078001a00048000e00, 128)
def s1Witnesses := unpackWitnesses s1StockWords []
def s1Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b160562c0ac58158b02b140d6280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac50158a02b14056280ac48358806b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac40158802b10056200ac30558602b0c056180ac30158602b0c056180ac30158602b0c056180ac18758302b040d6080ac10158202b04056080ac10157f0eafe055f81abf0157e02afc055f80abf0157e02afc055f80abf0157b0eaf6055ec0abd8157b02af6055ec0abd8157b02af6055ec0abd8157a06af4055e80abd0157906af2055e01abc0157802af0055e00abc0157802af0055dc1abb0357506aea055d01aba0157402ae8055d00aba0157402ae8055cc1ab98157302ae6055c81ab80557002adc155b02ab5835690aad00d5982ab00d56002abc155780aae0555812aaa1d5501aa88754b1aa940d5202aa38354702a8c0d50c3aa10354106a800d5000a9e095390ea682d4d00a998353302a640d4c02a970552d06a56154a81a950152906a4c1d4980a920551d1ea3a054701a8e0151b06a360545c4a8a8551112a22054401a880151002a1e0d4342a850750a02a14054280a838750702a0e0541c0a838150702a0e0541c0a838150702a0e054142a8203503069fe253f81a7e834f9129f2053dc2a7b814f7029ee053dc0a7b814f7029ec0d3d80a7b014f6029ec053d80a7b014f6029e61d3cc0a79814f3029e6053cc0a79814f3029e6053c81a79014f1069e2053c40a78814f1029dc1d3b80a75874e7129ca153805a70014de0a9b61d36c0a6d814db029b40d35c3a6b034d6029a4253480a68834d1029a2053440a67074ce0299a0d3340a66814cd029941d3280a65014ca02994053241a64814c902992053201a62094c402988053100a62014c402984153080a61014c00a97e0d2f03a5e014ba0a96c252d02a578b4af0295a152a83a54834a80694e0d29c0a53034a602944252880a50834a102942052840a4e8949d0293a052740a4e0349c02938052700a4e0149c029360d26c0a4d0349a029320d2601a4c014970692e0524c4a480748b169160521c4a43814860690a0d2140a428148406904152041a4081480068fe0d1f81a3f0147e028fc051e84a3d014780a8ee0d1d81a3b01475068ea051d40a3a81475028ea051d40a3a03474028e60d1cc0a3981473028e6051cc0a3981472068e4051c80a3901472028e20d1c40a3881471028e00d1c00a378346f028de051b81a368346c068d8051b00a358346a068d20d1a40a3481465128c80d1900a3201463068c6051881a3083460068c00517c1a2f0345d068ba051740a2e0345c028b80516c1a2d8145b028b6051681a2c83459028ae1515c0a2b81456068ac051580a2a83454068a8051500a2a01454028a8051500a2983452068a4051480a2901452028a20d1440a2881451028a00d13c1a278144a16894051280a250144906892051201a240144802890051200a23054460288c051180a23014460288c051180a23014460288a0d1101a210544202880150f82a1f0143e0287c050f80a1f0143e0287a0d0f40a1e0343c02878050f00a1d8343b02876050ec0a1d0343a028720d0d05a1a0143402868050d00a1a0143402868050d00a1a01433068640d0bc3a178142f02856250ac0a158142a06854050a41a14034270684e0509c0a118942302846050803a1001420028400507c1a0f8141f0283c0d0741a0e0341c028360d0681a0c834190282c1d0541a0a0341306826050481a0901412028220d0440a080340f0681c0d0380a06834081680e0d01c0a03034060280a0d0140a02814050280a050101a020140402808050100a020140402808050100a0183403028040d0080a00833ff0a7fe04ff819ff013fe027fc04ff809fe833fd027f224fe409fc033f8027f004fe009fc013f8027f004fdc19fb033f5067e80cfd009fa013f4027e414fc809f68b3ec067d804fb009f5833ea067d404fa419f4813e8067d004f9829f2833e20e7c404f8029ef833de067bc04f7419ee813db0a7b604f6819ed013d9067b204f6409ec813d9027b00cf5829ea833d5027a224f4409e8033cf0679c0cf3809e7013ce0279c04f3809e7013ce0279c04f3809e7013ce0279814f3009e6013cc0279804f3009e6013cb067940cf2419e4813c51278a04f1409e2813c50278a04f1409e2813c5027880cf1009e2013c40278804f1009e1833c20678404f0809e1013c2027820cf0019e0013c00278004efc19de853bd0277a04ee839dc833b8067662cec819d8053ab1675604eac09d4853a90275204e9839d2833a40674804e9009d1053a20274404e7c39cf0339d0673a04e7409ce0339c0273024e5c19cb033960272a0ce5019ca013940272804e4829c90138c1a7160ce2c09c4853880670a1ce1409c185383027040ce0809c0833810270204e0409c081380066fc14df029be01378126f004de009bb83377026ec0cdd809bb01376026ec04dd809bb01376026ea0cdd409ba81374066e60cdc819b90136e126dc04db809b70136e026da0cdb409b68136d026da04dac29b5813680e6ca1cd9019b1833610a6b634d6429ac03357066a42cd4419a881351026a204d4409a8813510269e14d3429a5853480e69004d0869a10133c1a67804ce8299c0532f2665e04cb42996033290e64e14c942992813230a64214c80198b933140e62414c441988813100662004c4009860930a0a60c24c180982833050260224c00197f832ff025fc0cbf0297c872f70a5ec0cbd8097a052f4025e804bd00979052f00a5da1cbac2975032e80a5cc14b8c3970852db1a5b214b5c296a852cf1a59a14b340965852ca0658e1cb181961872c30258214afc295e852bc0656454ac41958032af065542caa41953852a40e54804a900951832a20654404a7c394f8129d0a53a04a68394d01299065300ca50494a012920a52014a3439460328b065140ca241944812851250614a04294081281025000c9fc193e8527d024f80c9e4393c032760a4e4249c419380326d0e4d41c99c3932852630a4c01c978292c0d2560a4aa0c94059280124d0e496149242923072401a47a1c8ec291d8123b02476048ec091d0323906472048e4091c032370646e048dc091b032350646a048d4091a812330a466048cc09190323106462048c4091881231024600c8b829170122e0245c048b809168322d02456148a8191501229064520489c2913032260244a0c890191201224024480488c1911812220644404884191003220024400487c190f0321e0243c04878090f0121d0643a04874090e0321b064340c864190c812180643004860090b832160642c04854190a812140642804850090a012140242804850090a0121402428048500909052100a41e0c8246904032080240824810090183203024021480019000120002400048000900012000240004800090001200024000480009000120002400047f438fe031fb063f6047ec08fd031fa023f20c7e018fb831f7023ee047dc08fb031f40a3e4147c418f8811f1023e2047c408f8811f0063e0047c008f7051ed063da047b408f6811ec063d8047b008f5051e9063d2047a408f4811e9023d00c79438f1071e2023ba2c77408ee811dd023b61476c08ed811da063b01476008eb831d7023ae0475c08eb811d7023ae0475c08eb811d7023ac0c75808ea051d20a3a40474028e8011d0023a00473c18e6071cb063940c72808e5011ca023920c72408e4811c8063900472008e3831c70238e0471c08e3811c70238c0c71808e2831c50238a0471408e2811c5023880c71008e2011c4023880470c18e1811c3023840c6f458de811bd0237a046f408de031bc02378046f008de011bc023760c6ec08dd031b906372046e408dc811b5123641c6c808d9011b1063600c6c008d8011af0635e046bc08d7811af0235e046bc08d7811ae0635a0c6b408d6811ad0235a046b408d6811ad0235a046b408d6811ad0235a046b018d5831aa06350146a008d4011a60a34c0469418d2811a30a3421468018cd0d199063320465448c985192063240464808c901192023240464808c901191063220464408c881191023220464018c80118f0631a1463408c68118d0231a0463408c60318c023141462808c50118a023140462808c50118a023140462808c50118a023140462808c3871870230e0461c08c3811870230e0461c08c303186023081460c18c103182023040460808c101182023040460808c083180063000460008bf0517c0a2f8045ec18bd0317a022f4045dc38bb03175062e80c5d008b983172062e20c5c408b881170062de0c5bc08b78116f022de045bc08b78116d0a2da045b408b68116c062d8045b008b58316a062d4045a808b501169062d00c5a008b383166062c61c56898ac83159022b00c55c18ab031540a2a41454808a883151022a20454408a8811500629e0c53c08a78114f0229e0453c08a70314e0229c0453808a68314c062941452418a3851411a282044fc289f0313d0627a044e4489c81139022700c4dc189b811370226e044dc089b03135062680c4cc1899811330225c2c4b028960112c022560c4a03894011270624e0449c0893811270224e0449c0893811270224e0449c0893031260224c04498089283125022480c490089201123062440c488089101121062400c47c188f0311e0223c04468488c051180223004460088c011160a22c04458088b011140a2280444c1889811110a21e1443c08878110f022181c42c18858110b022160442c08858110a0621404428088483109022120442408840310802210044200884011070620e044181883011060220c044180883011030e202143ec687c850f8061e8243c82877870ed0a1da043a83873870e7021ce0439c0873810e7021ce0439c0873810e7021ce043942872810e30a1c60438c0871810e3021c2143840870030e0021be0c37c086f810de061b814370086d830db021b60436c086c850d9021b204364086c810d9021b204364086c810d9021b00c360086c010d60a1aa0c354086a810d5021aa04354086a810d5021a6143481869010d2021a4043480869010d2021a4043480869010d20219e1c33c0867030ce0219c043380866830cd021941c3280865010ca02194043280864830c9021900c3200862090c306182143001860010bf061781c2f0085e010bc02178042f0085e010bc02178042e8285c050b60a16c042d8085a050b01215c142b80856830aa0e154042a41853070a60214c042980853010a50614a042901851830a302146042881851010a202144042880851010a202144042880851010a2021420c2840850810a102142042801850010a00213e0c27c084f8109e0613c04278084e0509c021380426c184d8109b0213214264084c81099021300c258284b01095061241c24418480308c121160c22428418d0830210604204284081081021020420408408108102102042001840010800210004200084001080020fe0c1f8183f0107d060f2241e0183c01078020f0041e0083c01078020ee0c1dc083b81077020ec0c1d8083b01075060e80c1d0083983073020e6041cc083903071060e00c1c008378306e060da0c1b408368106d020d80c1ac1835810690a0d00c1a0083383067020ce041942832810630a0c60418428300305f060ba14170182e0105b060b60416c082d810580e0ae0c15c082b81057020ae04154282a81055020aa04154082a03054020a80414c182981052060a40413848268304d020980c13008258304a0609014118282205043060860410c08210303e1207a0c0f4081e030390e06c1c0d8081b010350606a040d018198303302066040c818190103202064040c808190103202064040c8081901032020620c0c018168701e3e0361c038d80508ffb3dff01bfacd7f406fdb35fb01bf24f7de1afb12df486be64b7c716f8135efe13dc0f7b686f6035ebe0bd7817a79ef4c0de9413cecf79b0af234de4213c60978792f081dde2bbbb4476f9cecb51d6ea3ad037570cea039d18a39e1473a86e6d21cbe7397037279ae4a15c6e9b8d037139ae240dc2a7b848370318e030dbe87b7b866ee24dd811b90836e8e6d520d9f2db246b620a6bd9ad6b41aba7356446a422d4411a6a7b4d0169886d2729a26a33fd467d88cf80d9e433394d67088cdf099a07b33436601acc0019762b2dc465616cab0594643274664e02c8c419141321c363b22c730d8c48b180262d0cc4e3189a0b118762186c304d85c13079060d08c180982a1b01ce60188bf6357ec02fd415f984be5397be32f50b5ea00bcf157807aef435d81abaf0575622eac05d20eb9e197361ae2525c384b7e256f61ada915b482b5b396b40ad4495a0a0b3c1566842cac958da0b161560c82c08457a1caf0115c27ab7445679caca155767aad855539ea983d500c29ec553522a66114b46295455231ea421146872894f50a22a08313ec9279cf4eb229c8393747268984c9209872d2f2725b0d4b28e95055294324d55490a89066d2022a3e87475208d651184a22f0645b8a8a74113a5222934428a880150e08217d1426268451d0802a0e084188e82825028a204434021a80400ffa39fe053f90c7e72cfcc09f8843ef087db0cfac29f28c3e3867bd28f6651ec423d11e7a008f3e09e44e3c78478d08efc79de063b69676a0ceba69d6833a4a274708e7079cd043980872d0ce4069c74338c0a71704e2c09c1cf3810a70200dfa29bc4c3758c6db40db409b506364966c804d8629ad0f358866a434d4021a78234e0469810d2629a1cc3410a67e10cfc019dc73380e66d0ccb88996823279664e04c80718fc131e8462e3cc5421880a30e0861714c2621824a303065fa30bf2097a8f2f4825e120bc009748e2e8045c238b7a296f402dc885b900b6a216a0d2d10c5a200b3a2967012ca1058734b06215f072bb0c56934ace1158c42aa9c55500a965151c42a18853340a6019484f28e8851c04a302146002890c50b1ca0c293c94278044e6289c811354f26a024cb24990192d532569049f389323124092441047a388ea291bc62348c465108b849134f2238c4325485e19088d20f864123481e19008d1ff863f3307e018f84f1ef063cf3c79818efcd1dd883ab4074c28e5901c9863853870418dd4d1b39c3574069858ced11969c31d4062068c14b17c982ee2c5bc80b3511601a2b52c54e70a64e146982822c4bd20931211640206983c52074120d74418e802db085360093cc1144c1d94033200564008c800daf812e2013c801548002a00001 0x2bdc0315eec60af793054131425b8ca1572c40a1731444b00429ee4f15ed87895f93c48b31e24ec06156b258a6b62057a98a24e8c915e80208cf0405798182428c615e4078af293c5788142bc00a15c6c50ada32856c98e24240715c46388c201c57781e2bb80f15c8018ae73185751922b98c6159b870ab892c540312a8d188115a628aed01e5763182bac0615d4660ae531856661c2add881158628a0900845e19e2ba4cc15d06309e134057399e2b98cc15ca630acbc3857231aaad98814666289e103543f0042b60c715ae638a0901c56a8082b500415c6060a2b02457100629ee4c15c206094501c56fc962a6d899594c408aa31454d3122b800c1480038adfc38564b1022a4c515bc04aadd01d56e1922b6c041184638adb01c4b398c25a00315b0638ad631c43f00e2b540415a6020ada0304530122b640314fc648a7f00c56c61c2b5d8815ac628ad503656a00d2b4c03959001095f9304a20082b4a4b13d2c4cac762051898a27a189119c038ad2c3856331028c0c515a203aad03245678082424c7159e038ace03051580c229803159a678acc32456598c2b2a4d158ec68ac831c56180c2b2b0e1592c408a431456180d2b20c71576018ac7c3856331028a8c51576034a816284b6194233c101178678ac533056218c2b0d8a1174630ac163c55e3122318061584c7896663055f31228a18811906289660254390042b098f157ac48ac1c38513b102b00c7957e62887100855f31e2af58c157987087031446380423400413b8680abb32855d0202ae98c11a3870aba63251318a2204021572648ab833055b9922ad8c6156ac60ab463c559b182ac98912ec680a830244b2b1e2ac58c1560c489770185578202a0c041506078aaf03049bb122aae4f154d260aae02455649e2aa24c1449258aad62047c98a2a8c039559278aa7930555e1c288e4b1554c54aa962047c18a2aa24f154f260aa6c3847bb102a94c51548020977010551b1e25dc0f1545870a2162047b18a274c0c9230c78a69c38541b1028dcc51144010aa10285360142a0c0f1504c50aa003049eb122a7a4b1536c54a6562045098a2a658a153e060a9701854f61c2991881140628a9d02554e00caa6f0e1534c40a9931444f8042a60071230c78a7e33c540b142a5c061230c78a9763c53d0082a58cf152d870a6362044f18a29b002152ac78a9403c48c31e2a564f152927893a32454880e2a4c07152403890932854880e24200a1520020a900285469982a3c0f151c078a6ac38546c9628e188113a628a8c930545998245989122ac4894401c5450142a28041512048a883305360142a098d150e0608d36244691922a1804150a660a8404054181e2a058a1230c48a8293c53c99e2a0b0e1464c40a7931a54098a22700214f2c78a8163c469b1e2348cf14f6c68a8003053c98e29fc0714f2638a7e01c53f98e29f8071288020a7d01c53e00e29ee4f1212638a7bc3853d31029e4c794b462889b00853b18e29d4c714f0060a2b01853b80629db0e14eac40a7431452f80429c0cf14e6048a72024538c9e29c30e14cd258a2562044c98a29bccf14dc6608ba3184a200e29b40c14d8050a6b62453519e29a40d14a2060a5a624528018290007149e060a6893053381829358f14cc660a4c0304a180829964f147c050a65c385323102260c514aa04aa3e01e53181e264c0714c5278a6193c53049829698a14b4c78a5f31c50480e297a4c14bb878a5dc3852e496296d88112e010a5b93c52d31e29480c14b0638a5731c52c99824d00614b1870a5762052b012a4d003516601093b01852ac9e29500a14a6050a5231c526e1c22558814a2c78a5062852799429380a149b87089462052649e292c071494038a4902852400e291c0a148c050a42c3c522c9e29100f1486050a42c38520c9628fd881126010a4031c51fc9828f8cf1212038a3d01051e31e28ed8c1286020a3cc3851dc9628e8c510d6010a3993c51c19828dc0a146cc78a3503450b19828c58a145a650a3403051980c28c803145e02095c624518e1c28c1881344634a2a31450a812a8bc04145d260a14030516e1c28b1895456c40a2931444800428a98a1452650a2863c513b1822f806144c080a25330447c9628498c5449278a239305111922884101440c60a1fc3c50fe1c287a4b143ac4088e31450480e28764f1436650a1a32850e31824fc061437870a1a62050c992a860c5142204a99800e50b98c284b0e1119258a1633c50ab142850ca1426050a12c38445c962844ca1420050a0cc3c507c9e2838cf141a650a0902850661c282e4b1414c4088a31450549828258f1410038a0793c503498264cc7140f870a0692c502b1023d0c5127e020a0493c49f81e27fe4f11a6c789cc33c4ff49e27c98f11a4678a030284f231e280c1014020388fbc384f2318a5dd88135062898b031459004236410140403893000c50081423eb0e13b6c4093f31449800722c40214000509ff0284ff00e27c64f1396c789f093c4e531e27bd8f139e67892f00c4fee1c276a4b13f0c6a9a762049718d23c8c513fb8709d992c4d331024b4c691e26289fc01e4fd98e27e80713f2c6092c00c4fc61c27de4b13ecc4c9d86204da98f26bcc5125601c93100d47800427d18f13926789f533c4fac9e27cd8f11a467896d0284b780e27d24f13e66788fd0284f900e27c70f138ec789c833c4f8e1c27c24b13dcc409ef3294d298a26340c93da03c92a00e47780427ba4f138cc7897703c4f6c9e27140f12dc65093d6244f649626918813d26548ee3144f399427740313d98709a362047698a27ac0353d40209e9c384f4310279cc513440108d363c4f301e279a4f13ca63896f01c4f2c9e244d8f12ce6789e40344f18142710cf13c40789e100c4b619427740313bc0789dc00c4f049e234d8f13be6789de93c467820233f0f13bac789dc6304ed81425780413b58789be93c4ea19e270d8f13aa0789dac384ecc9627618a5342c4092931a47598a275e4f13acc789d593c4e131e2748d012ec0809d4c384d03102624cc51d46289d303547e80425db0f13a40789d063c4e719e27458f13a32788d363c4e699e27424f139ec6892801848f806273a4f139ac789cc02847e00e272f0f138f2789c863c4e5e1c272a4b1388c629c36204e098a26300c931006296b01e49400723a40213932789c893c4b500e271f0e138cc409c03144e280f23a00213898789c393c4e101e27064f1380c7893f03c48519226fc0c137d2589bb62047398a244cc712d40389bec384dd3102398c5137a0209bc0304dde1c26e98811ca6289b9025483b1e2348cf1370c789b603c4dc49e241d8f136e67890763c4dbb1e26da4f124e0309b493c4da99a26cc09124c0188d362446919226d30f124a0189b393c4d919a24f4ca136002090a31c4d8c9e24f58f12146789440104d831e2510cf135ec689243184d501826a40413580609ab0304d749e26b58f11a46789233184d5018250c0413592789ab63c4d501e26a64f12860789a802848a008269f0f134927899b33c4d2b1e26740f134f8709a692c4d0b102390c5132a04a9940114d2c9e26700f12d26389a4c384d1b102688c791c66289970254d0c9e2668cf134007899f93c4cf31e26764f1338c789963304ca818264c07133787099a62047118a26640953300228fc0084cbc9e2658cf132a07899493c4c999e264804130e0388bc01045e19e25940712cac789080284a280e2614ca132266098f31c4c8318263c0c131c02098d63c4c619e26364f131927898b0344c500826218f1312078988c3c461014261cc712106509086244c300e26180a128a6389453244c281826100a130803898303c4c101e26040f11ab27893b01847e81426000712ff87897b63c4be19e25ff0e12fd2589796204be994a5ccc511c201097c93c4bde1c25e18812f46288e00084b719a2424c711840389186244bcc9e25e18f12ee07896c3284bb02024618912146489086244a21922428c71230c7890a33c48419425100412ea0609749304b9c9e25c80f12d26509719304b849e2428cf11a6c4896e93c4b7b1e25b4cf12d607896f93c4ae99e25a80f12dd8708ab6204ae98d25b0c512d201096d93c4aeb1e25b18f12d727896a63c4b4b1e257ccd12d063896701c4b418e25740712ce63895d01c4b331e25958f12c8c6093762449e81425140712c666095c3284b131825140712c20209600104afc9e23080712bf87095e6204ae18a25740791ae01095c63c4ad1942564ca12b602095ac384acb102560c511be0109570304ab00c229803127ac7894531c4a299e25540912a804893d6244a29922510c912a6c789526304a8c9e25424c128ec7894f02847e00e253b0f129727894c63c4a761c25364b1292c40941314491007237802129927894bc384a53102500c511ba01094993c4a401e251f0f128d27893d62849eb1e2514c712880389430104a102022dc07128327894063c49f81e24f18f127d27893d63c46918c24f30f127602093b00c49c98e24e807127463093901848500e24200a120ec4890932846101422e804117403093804049b80e24dcc9126c08091632848a9942494d0122605093501049a00e24cc071264c6093163449800e24bb0f1254c7892833c49799424bb0e125b25892962049399924b0ca925665292631e49218a241402125527892993c49449e249e4f124d27892563049249e248c0f121005092293c490808248004123f27891e02848ec9e24598f122e67890931c46100e24770e1238c4091b31e48918a24680791b801091563c48c81e24618f122ec78916c3848ab102450c511ac01091363c48931e2440cd122202090e32848680e24430e121ec4090e31448681b236c02121806090b02448519e24218a12126508c202848431e241c0a120ec7890603048099e2400cc120b27890401848180c240a4f120387090092c479b102248c511ff2788fe93047e81423f00711f60688fa02846c820235d89119c0388d593c47602023e58f11f0c608f762447b0202358c6116e0388f503047a31823cccc11e58788ee93c473b1e23bd8f11d26788f2c38478c9623ad8811e06528e431445b00723be4f11d06788ca02847761c23b58811c66288ca01e46481423b00711d72788e663c47501e23a64f11d0c788e7c384733102394c511c92788e363c47101e236410116e0388e193c47019e221c1010da0388d593c46b994235d8f11be63887e010442c9e237a4f11bac788d631c46e31e2358cf11b66508d964046d18e23670f11b12788d763c46b19e23540a11ab2788d493c469b1e2348cf11a20608cb04046849623358811986288cb02a467820232410119c0388cd93c46649e232d8c11946788c9330460194232004118a6808bf3284621a0231c0411820388bd01046361c23158811886288bd01e46180e23080411820808c0c3845fb1022f8c5117a0808bc33c45d99822e8c61172c788b893c45b98e22dcc9116d2788b504045a19822cc0611640508b101c45819222bc0d115c050887040455314229cca114a0388ad03045600c22ac03115002089b62445561c22a588113e6348a431445400822164f110c0788a7c38441318a29988114a66a8a331444880422918a114665088f92c45101422864f11386388a1c38450310227cc7913062889e03c44e8182270ca1138c7886d01c44d994226d8f113402089903044a99e2250cc1130c7889793c44b00822570e1129258893930449198223e4b111866289131c44800e223f0e111664a88e93c44680e22330e111725888a930444b18221d90111063887e01c443e1e2218ca110a05088593c44201821f80a110725888062043f98a22080a910208088093c43fc9e21f98f10ea65087d01043d1a021d0ca10f268087c01043c02021d80710f787087a62043c98a21e00790ee03887604043ae1c21d18810e662887233c43899821c0c610dec7886e93c43698e21b4c910d808086b33043562420d25310ce04848c93e41349e9f724b106cc8482663d3c2b101c14ca50d264a6d03192fd18a13b80f493c05286802522200c890c02104f89086733443302620ce50503b27c78e92c2fcb1015fcd04484628412042419820a194078d9c0348640122210071f500210c729075f64c4311922174060f352583c763e399b1e9c158a90c2c4c6796203b09a11ccccf4b806283e501d43000d217c0650bc03039300d1208041cd25210ba65085c04c3ccc961d79904e2ec7c70362a2e7b100900c5068408475e04142d8151b380990b402439000e3380042165920afc69885600c41249e9e624b0bf0c4029733e27619e9278ca90b064c3e531e42b98d0b78c50b020844ec03d0e800413b59210ac63885504c4194a09e5e4b0beec4057d34125519f1270ca87246341df31414402115f41050a805444202642980f0e4006859e0107c0c383f04961c098d50a4c626cd6252fa310126ccd50a266244132511e98a214009909e04a84100e3efe1c17ce4b0478c4085033642799aa108c7909c0546cb02642680f10fc068f90010794c3838149b21324c8c9325868a6201f1994a12cc9909464a8493241c798c88ecc510900348470193c9e1c1c024d8d1325823a620424195211cca508c06c6cb03242280f0e30068cac010792c382f9496126d8d9088c643e362a421b130a3d88060862884203242000720fc034f238705f192c24cb1b0e39898606c4084133642018f20fcc7507c06c43f03241e8150e3009853a0107c704041b0141f77d1104727c81f93d3cac9617b98809d467a2373143ea02120f0104f7605483b02941d00f20e406907002483700e41149e1f2412106c0507ddf443edc961bf9905060c7a5ed62024a9a0a0a8cf446c62883303e41a81ea0d00a506604c83200e41899e20c5931061e8882193e3ed4961d29908ddcc546866203a61a10f1ccf8de06543ba32641798a0e2c06505c02238a00d11a80420b652105869082b03c4159a613040f1055e8882093e3ecc9617b1880aa868448032a1f018f0c00c50aae08429703e24101509dc09905203c38a01a414004208b131006c507ec32840e8181eec0a0fa78707de92c364318a0318a900cc52802628352b1297a98808786627f932a3f79949facca080864a23331441301b209c0c504c0548250294120091ffcc70fd0038823f4441161c206988104267a80a31e2f498a20800f4fee03c23200840ffa21f5e4b1032c4080931e2f418a11fc104fec03c403019118804201d8a0fe86507bf04840f01e20740c103803081b00c3ef7a2206a50903328279692c363b12979d880a9c68243b32511818a1f700f903007a81703140b0181f2409902a04a81401e40980d2048065022030810012407807203803501a0186c49303631921ff0c60fe403880cf44405c962029909012c828086263e9310201cc50a9a08243a0193f98091fe8044fe20207e500d117804201bd1068528472093e402c960c9d8a4ea0c4c6b0625357b121f45880dbe68473133e36f18f1b28c68d8a6326843141ef814a0100947bc02238900d117004200f0e50058706df63737cb19a005885000c407ff33736f18f9d58c6ce9e6347d63153e818a15480dc9d20667fe01f3fe80d91f804c87c01e2fe0091168041ff18a0fe00507fb0102b562610de4c0ff463854c04c21c8121f90060ff3e8854c9413fc4961fdd908fecc827f56263e7b101fd0c50d860327f30123f90089fc4040fe001a5e60083f7fa20a2250897f27c7ee92c1323149565898820c4a40f6243e73100f7cca4fda64a5e531422902113a00f88a203c43d01a21c00c8f7404871001c2fd0083f661c9faf0e08a4c6e48a6333f53109fa5880fd066e45131f2b018d9560c68faa62a7cd3143a481b9cc00ccfce03e7e601b3768099b2403cd060125e40083f2b141f90ca0fc60387dbc4c3e9e241f20d30f806907850343c70181f88040fc20186eb93536149897824b08f8c6a436631114b101ee4ca8f6864c7ac31e3d018d1f800d4fbe0627de0113ee8069f5e4f0fb80907c70403cafa21f6f0e0dd4c827da63d2efb1011ecd04fb267a4e733111418a1ef80f8fb007a7ca0353df0191f5f130facc507d53283df8241f500a0fa7e8879692c3e93151f458a4fa0c506a46252ef3101524d04f9e6547ce3293e69941008c9444e6287c60423e181e9f180a8f980527b301a3cf8071f2e520f952807c203c3e4fa21f230e0f8cc7c48c63d3e3b1a9f198c8e8e6827c533d2ee98a1520104f8807a5460351130041f0f120f846987c10343e07a21efa508f7f27a6c16252ee3101398cf486a64a2253142090151ef80a4f7a03c72e01a3de0091390038f760107ba930373b1a1ed8060f73e887476423dc31f0ee9898d7ec4a66a6203761951afcc94b3c6283dc01d3db80c8890020d812607b63283da81a1ed3d10f6727c7456423733149a79898b58c4038631911198a1ec8108e5c07c32702a3730149ec404870801c6620083d83241ebd8f0f5cc607ad62423c19a1e8c030f59e885db6202a41a11eaccf8f5467a7a933c3d41989e9ccc04ee64c4333251ee18f1e98c68f4a6327a431816398a11f40a886604a1b800821a3181e8cc70f440987a10343d07a21e7e4f8bb4c4054534223b9948fc4c9839462879e0423ce8209e701009c807c26402a23b8149e6c0787080342be0083a1ca09cb64f4baf258543641271b1e8881880f1a68278a33d3cd0151e64098f3003c79701a3cb0091e54038cff25a5d692c1ed3158e0d89c5f2c4221f6203c21959e04c9cef663e77231b3ca0159e4c09cf2403e79101b3c80099e3c03cf1de8878dc383a13209e318f4baac405403413c599e94f0cd443c6287890323c40189e2bd10ba92584e263d10eb101e24d08f106827803263b898d1e1c0a8e5604c78601e27000d1e14020f09e887429423c1c9f184e4b0cfcc403d93293c11928870c50efe03477e0193c0fa21cfa508cfb25838262510db101e00cf8efe65477e3293be8211cac0f8ef803c38001a30e8041defd10ba72585406423bd31f1de58f4ef0c787776313bb3180f658a8eeac4c7746253b9b1209b98805f062877000e3b78069dcbd10ba525853b64217bb101dc4cf8ee063c76f31d3b70211db4104ed80804e003e3b58150e000984f601075c9483288201da80a0ec2038687f443a24961ca58f8e48c7a6e162a2fab100860c50ce00847690413b40151d9c0a4ecc05076502632080f1d90074ec602476200e3aa4a41ca18f0cae09076101c343fa21bfa504eb727c75893d3a9c9e1d0e4b0dc0c546786201ea1a09ce0cf442e62875e03e3b001e9d7c074ebc03475d63c3aeca61b64ca0dbe63875cf443ade1c1d69880e4e6647233313ac98f19dcc50e7608273a03d10b0041d63d10e972846c493e3a44961d31908918c7c75762036c1951b88ca4d6a64a75631e37218e9b74c7077463267631423a81490c4094eaa03a43001910a8041d530e4ea78706b16373623199d49884ea2c4072a3333a818f9d3cc78d6a63667a31533a98a145c0dc9be06674e01f3a680d8ec404c6fe01e2f400910a0041b97d30e99e9074b63c3a51a41b12520dbe63874901c3754a61d22520daec5074704c3a30241d14060e89e88743c383933191c898c4ce8c403ce34139b99e884cc50e8408274103e3a001e9cfc0f0e7c03273d94839e3241ced8f0e7207873a94839c9a61ce3d10e6f25872563e36b31519cd880a286843ae31e17998a146410852e07c73602a2180130ec00784aa0347350083944a61c5c090c8203872dc38337c961c858d8d4ac646886201be9929c2cc7466c6322113143998151cd0094e6603c73201d398b141c78cd0e406506bc3243980141c758d0d48c6072f01c39700c1cb7d10e4d2847229413374961c598806f864a70a31d19a98c8840c50e5803a72b0193954a41ca7d10e5187072763e3933101c70c78e2a62872503d1078041c93d10e4727c72292c338b101c50c5041c01071a324390fa2104a508e4127c71f92c38f31f1c75880e386843273293559929af4c64cda62847402938d81291cc0746f601a20d00838d31a1c64040c8e09071803c38b8121a23d10e2d25871564238a32097d98806f463220c31433c81f1c4c0f4e240627110303880151c3c098cae03470e0193868091c300386eec483790183838061c2fd10e15258288642259b1f11d18a8e12c4c70862012318e9468c6868063233f31833618a13780f88e405437e00e1bc0068bc4020e0e63870603437f6261bef120dc0c987050343820181c0c060def8706eb92c35db131ae1894cd2c403c633536a1988dd8c644146287020353808189c00064df92786fff4437f61c1ba9880cd06283c504137e81e8824020df98986db34c36f1941befd10df52586ef6413783149231894dd2c406dc3423719a09be4ca8dc86526dd3281e39929adcc64cce62850f04137c01493740946ea01a20800830d8141bb0070defe8867b92c36d3211ae9898d6cc4a5d86201ba18c881cc50dec0846f503e3310151bd00a4c1a03c6f301d3790091bc4038dcb2986f0948377c9e1bb8d20dbc6386ed01c35cb12187c0c0dd80386ebf443754a11ba64f8cf72586d76423333100f08ca4da664a37331910318a1b98098dd004a6e701d37300d1b96530dc92906e393c3713241b87d10dc18706df63e36f31e9b758f0db8c646db63136d3101b64cf8db067a6d731436b01e8814020daa0486d533419700c1b53d10da72586656202861a111a0ca875663c2ef31436902113740f88d40542770261d680f0954068da20106c8c483593261a95920da00686cf01c36700c1b0b0e0d7726c6b8935330c961a75880d2263a31f31910198a1b340d4d9803a6cb0193653141ab4d30d606506bc3243648141b23d10d8f2586c662a362b149981880d5c6846b43413621951ad4ca4d5e65069c3142848209b0c0a863c01a20200835cc9a1a78090c1a0386c2f4432fc961ab1908d48c7c67c62034818e8c74c644026286c103e35f8151b00094d7e03c6be01d35aca41af58d0d546986ab31c35e18c1aefd10d752586b96203549a11a6cc5063801a20000835c7a21ade4f8d6d25866362034d18a07fc020d6b2906b493c35399e1acfd10d65870412641358b1f1ac18f4d5ec786ae632356b189ab18806846826ab33d3551989aa4c78cbc62850704135401e93700c43fc0106a764c3530081a97d10d4925865d62035198a1a88048d420226a001018c80687f4020d3e07861203034f0121a77d10d3927c67c92c34db151a698a4bb2c401fc31434c8211a600f8d2e0626960303350131a54094c3e0346940193498091a48038d1a018691f44348496141d908d1ec7c26462a1fbb131a3988048c63a32631932e18a141410885c04c37200e1768041a34c70cf129866f94832b1a61924d20c706785c00282e78121a30040d1601867fc38334c9b19864c8750c523706250fd3101900cf4c6e67862433630a1991824c78c0063468a0293448129a20044d0e01a66864c343324188c130d0a0906360303303181a118a0cbac4868332831a81e18780d0d0405061002433349a197e4c0c6867861d33430999816780a0b5804868101034000619ffd10ce928466e93e1d3b148dbd8943f2c4065234232419f18fccc4c6666060831e2ff98d19f80a4cfa04a67c01133d80699ea520ce2c7867904832882018c80c0bebe88678c3833432099dd8f8cecc7a67563c33a3100e98d04ce667a1f831432281f19c80f4cb006a64503231f0129870078ce329864704831881e19c0070cdfe8866e92c336b151975898becc4066c31d19a18c87dcc50ca008464d03d31e8189940078cd603a5fe00e331b1218c00f0cd406061b028334fa219a2508ccf27c5d892c3333100e90ca4cca64a1f631432782118f00c4c1e04c66402531300e983c068bfa01c66393431781e18480c0cc4038661f4433049f197e4b0cbcc8465d63e2ecb101970c746366321f531431d81898680a8c3004a61a01e32d80e996b120cb2c9065864032601e18e80c0cafe88656c3832ac9f19524f0c46c8265363d3293101940cf878e67a651335328199193cc78a0208264e03d0fa0041936520c9869863933c3258141928070c93e8864892c322b21191d8f46dc6321f3314323015184009868403c64501d322009190c044c840204d800e3208041903d10c7f87063e94231ec9f18f24d8c772643a26291b6b1287c9880c7468463933e31299b185ccc8c1463c60331a31c61c98df0e0c6d26e63593331a49698ce4b0c64c6e63163331831598bd89c9fe66e4da33323319590b4c9c75463e37131b17598a87c4c50c5c06e62d03331601598ac09cc5402662900f31461e189d8c0c4cc5062503c30b0121893d10c4728462293e310c9898824c0c3f25861e63e30eb101870d08c3464c3ba32530d98e9868c688ca0526190251b600687c0020c3126061733c30b19a18540a0c29e8861392c307b1518498943de62861104230801f0c9c078c1e03a60e0122158071834020c18c7860b6241d019418280f0c04018609f443044961404d08c0e67c6063313029981194ca8c0864c25531a1b518c8ad4c509fc0843a901e1b500c868c0206d6c4860333c30118e18040a0c01e885ff92c2ff31f17f58a873e63a31631a0d898a17f01089b007c5fb02a215813091807873e03a2ab0082f6ca097aa4f4baf2584fc64126bb1e87b1880b9c6825c833d2df99897e80a8bf204c5f801e2fb80d17d8048bea01c5e092d2eb496118d8ac854c4e2e86210f5b1016f8cc4b626565a63272ce98f9658c6cbe80565f30272f900f97c406cbe00265ef00f2f77a217b70e0bd2c645e86312efb101188d04bd867a4d63310f518a16c0104bd607a5bd0252f57a217a6508bd12825de92c2f3b1013d8d0485264a5e631e2f298e9790c708026321e93142de01896ac0a4bc603c5e201d2f080e1680064bc1e885df9422ef49f117d8a4850c4a1e86202dd99896a8ca4b4a64a5dd0422ee01f176c078bb40345d90122ec007175f0e4bad8704f563726ab198b9d8843cec405ca3372e399996e8c94b3863e59531b2ea81b97500ccba603e5d201b2e8809974003cb9fe885cec382e6c9f17324f0b60c825cb63d2e531013d0d04b9267a1e63142e301917140c4b7204a5a801e2e47a2171e4b03cac405c63422e29a096e0cc4b286345c402a2d0013170c078b8403a5c101c26900d1700020b7f8725bec382dec9b96f24ccb7725a5ba92c27831b93518cc8bcc564276271733108791880b7266e5b83332d39959690c9cb2e63e59331b2db81b96d80ccb6a0565b40272d980f96c806cb63e885b09422d7c9f16ba4c4b5b2605ac92c2d5b1f16a98808ba6525a93250f198a16a0108b4e0625a301a2d100c9648038b4de885a592c0f13101690cc4b466545a23292d082116800f8b3e03c42501a2cf0041677d10b392584f46422cdb1f16698c4b32c6045d62a2cc31309358809de6842e53142cb8189644038b2001a596f442cac960b91880b2867c5933312c91951644c78b2063a58f04226901f16380a884a04c2560082be62415a6520a66c902960402c68141630070b02020301f442a8c9e95124b09fac404ce33e26399e9154ca86cc63423e314167821162c104b140545890292c4014161c098b0c03c58501d2c200e160c06850c0245820112bc624157e520a48c904cd33c14f0241604040603e8857bc3e2bbe1e1256504ad127c56393d2af49e150e4b07a8c8253263e29431e948d8f09f8c4045432a1b298d0b74c50afa07c58003d2bf81315f8044afa01c57cf442bde1c15ea4b0adcc8256763e2b631e95998f0aa0c6254262029c9a094c4cf8a6c67a53033c2bc99493ecc509980644c603122980f0d900385b8010578c392bbe1c15da4b4aeb2585566372a9b1995d18acae6c4e54b6212a0b101460cdca2666657232b2b899495c0c9ca2263e50b31b28218a93e8c509a206645b01f21200d8e7804c6d001e36300e1708048b6c020adf29056e93c2b5b1e15b4d20a5e67856cc482b5ca6153e4f0ad4c7852d3482260141148070ad3e88568c382b3c9f159a4f0a9ec6256562029b9a094b8cf8a6a67a52c33c27c98a132c0c898a06256401e1b10070b68020ac7e8855594221bc9f152a4b0aaec8448c63e2b13101438ca4a1464a56131d28318c93e0c5089605445702920b01295800788b203a45001c13b80c8b64020abf87255ec38208b1b90dd8ccabac4255c62028b19b9448cccab663e55a31b28198a93dcc509a006655901f2ac00f105806c73a02636700f1700048b600208b5e98557f482ab49e15558f0a446785540482a9e2410de520a4269055231c22900e1547d10aa187c47f9412a7c9f15264b0a9cc4052b33e2849929534c789ec62844a02a211812953007880003236100e16b804152f1208f729854a9482a4c9e148192089265054804c2a38241518100a8a018544f442a1e1c150a4f8a832783ce64129531f149d8f4a3ec784f56202651991310cc46c06342d63142a002094fc0f8a7c07a53d03c29e01a94ec034a7529053993c29c32414dd8f0a68678536c4829aca414d19306be03034a00c299fa214cb0e0a6327c53093c297b2094b98f8a5ac7a52c63c295b1894a9880a526284c903226181891200786be01c2d50082947a2149e4b0a2ac8437763e286b151421898a04c405193421e399f1498ca8a0c64c5253141cc80e8d3006473602225500d16a00414930e4a47870522637290b199481884a3ec403413371bb9999478c7ca3a63651c31528d98a133c0cc8ac03e42201b28d0098d3003c5be0122d30081ce7a61467d20a3127851764828b31e1454cf0a28090513c482894a40ddd9206bc03033300c288e240f16530a2129050f93c2873241434d20a1804835d00c285e24142a520a132785086482839a61418d20a0a020504c48281ca40e99930a04c9035c31828082614001209fe0604fe01027efa213f30e09f727c4fa93c23132093e58f89f0c7a4f763c27b31893d58809906644c233122318f0b48c509e80824f303e27901e93c40f09e004a4ef011266b2612a806050c0204e3c3826bc960b3988098066c40433225a9950cd8c986046284ee03627600f13b40649d80244eb0112757a2139e4b09acc4044534116698a100c0989520104e962827419412f40d097e050420024273e2612f0cd08046604e604827280813900309c7e884d592c2653211311904598c404b432a19a99312a0c509c407a4e1011270006937e5209bc6384af02825980e0d680609640684dd03025d01412b80709b8c984db01c18c80c12b4ca06686484da03c26c80813600309afe884d694126ac961321908984c822cb62025c9951004c9894e6284d403126980893480349a38904d0948267b24133bd1099b8704cc93e265b1f132988099267c4c831425c00f0ccc03894c0104c7f4426361f111650498b27c4c492c261b1f13098805a0628400026252804130713096e0484c0f442094a112fe4f897d2584bd63e25e31012c8ca497664a4ba31d25c98a12e01084c805240902521080c8b2802096e6684b602825600c12d7d10969258342642259b1f12c98a8962c4c4b062025799f12b8ca895a62824601d19d00c8d6c0345920104ac32825581a0a2c120954030302f44254ca092a24b094ec404a63422529a088fcc505bc07c4a403d251815128809894203c4a001a14f007127c03492b89848ec4822a1a612780d093a06049c00c244e1c11f24b078cc6a470631231b10107cc9883464a2c631424d81a92680c493201a498c48247c9e125cd2092de88495c3824a49f124e4f08fec6247b6201e29a09248cf892267a49033c23118a11140c458a01048fc4c22702611440a091de8848d92c240b2092098a4918c4a47a62024599491b0c948c262844f04222c02092280a88b205245002814b812906406458801027602823e8081227d105eb2584606202269a11078c9883064a221314244021121c0f857c05448602924280f12100684c402448301122d4a6120a52090327848004823fe2611f8c7089409845101c20e99209f40c08fa02047cf4423dca111ea4f85eb2583c2629237b12917d8808926842c331423b81311e40948f002247700e1e2ca611da5208eac9046e63023a19a11b0cc08e665047201023899211c58d08e1e8846f92c23731f11a58a88cec4046d34223619f11a8ca877464c46b3142238210e5407472e02225500d1610040e624d08d52604693242340181070060748c6846763023301e11940d08c8060463f442314a111864f88c125845f6202231a1106cc6882e6322c131422f01891740a48b804a45bc4822d4a611665208b127845764822b1a41157d108a987045393e22931f11458f48a0c7844f632227318913588089867c44b33d2251989124c5089007c447019223004111713087989041334c2021a411100d088602044200c21b61c10aa4b083ec6c41a63515eb100fecca863e64c3f031422081a910004487e01a40303c21f31410f4ca081a09841002821001210f3d1087725843a62a214b10108cd0487265443832915e18a103810882a08243702a20b014903c0a063c0343ef00820eb1a0fc40604c4020436f442144960aed88081868440233e1fd1950c74c985ec62843503e21980f10d0064866024432011218ca40fe41308600903f501c21780e0c6406083865031c01821718e0fd00a07ee0383580181f99940c6cc9085a07842c01021580610abd1085327c42892c20db15105d8a4574c4040a34220099f0fb8c5084e062426011212806909312082d29042393c21132410000f084266840804c204808108003083fe8841e92c20eb101070c748366284070421f6804106bd1083327c41892c20bb100e50c7857e6283ec00820b4a410564f080c078414f44209e1c1049904822c7c41063d207b1e10398c881ac6240c6201fc9a0902ccf481462828804120481e90200c480e03c2b90082031a610140a0809e8840394120149610058808006822b83141ff80f0ff80747fa03831901a1fe0040fc80607f7e883fa92c1fcb210fe18f864ec543f76261fb3100fd4d087e864c3f331412300e8c880646b201a2b70081f919409b00c07e20303f0f441f7c9f0bda4b07dcc403ed32a1f61948888c507d60843ea03e1638130fa40947d003c3e701a13e8070f980347a92983cc9481f28140f900907b58703c69361e04990ee64b0750c4035731a1a918c8ad0c507c60523e20251e2b260f85920796c783e00481dfb180f7d8a0778c483de3281ee8140f0a4d077d2603dc0281ed8120f6bd1079d2843ca93e1dc4960e9d8806ac63435131915998a0f640a47b004a3d7c481eb4a40f358f07abe883d4c381e9c9f0f4a4f078ac823d163e1e831e8f3d8f079cc403a63141aa8070ac802079b2983ccf441e5ca08f2a4b0792c543bc6261e43100ebcd0476063a3c73191d298a0e6810473603a2970191a80068ac4020782c483c6f441e2ca10f124f87872583c26201d218a0d3c0345600103c19341e07a20efe4f877d2583bd6421de31f0eed8807586523ad31d1dd18c8e8cc5072c05239701d13b80c8abc0204a80383a90101dcfa20ee24b05c4c4035431a1a718c87b4c5076e0843b603e1da8150ed009855603c3b301d1220090ec804476329039c64c1d83240ebd8f075c0903986341d6b180eb18907560603533181d501e09640907520203a8f441d3c960e9990874ac7c3a462a1d1b130b8988055c6283a20311cf80d0e8406474002239f00e1cf6240e76520738c9839b6481cd31e0e64d20730c683976301cb3120e54cc07280483943341beca40d959306906983363481c98140e4806072202039000c1c1e1c0dda4d86e125835762a1a93148aa988065a66c31f33218a98a0e3c0a471c03238d0111c60068e2d92065809838a0481948140e258a06c26983883281a20260c780c070e0503190241b9c9a0ca0cd063a6603860241c28080e10030707e8837c93e1b7c960d819086acc54351629154b100d0cd0866a67c3143141c10128e0404470001a37f9481aa9a60df8c7067a09834001c1ad00c0df7d106f925837b62a1bd3100d78d086f263c37831d15418a0cf810869608237701e1a600e8cfc070626010376f441bac9f0dd24b06e6c4035d3421a79948a9cc5067808431c01a1890040dc8c7064a06832601c1ac00c0d4d8a06e20783160181220080dc3d106df25835c6421533100cecd0866867c32432a18d9930b8cc506dc07c36d0311b60150da80786d603236a0121b48088da31206cf29034c6481b37a20d970e06c927c36393c1b131f0d858c46c0c403553411af99f0d78cc86ba63c35c3141998190c8c07862201035b32819c8260ce80406b401834f6341ac9940c840d064402035800c1abfa20d5a4b06aac843546201a998a0c400206a5e8835192c1a831f0d3d8a869cc402ac3141878040d36520698c9034b63c1a51a60ce00f0693e88348c381963208d1d8f868cc7a34563c1a23188d0d88068468234133e1a019e8cfccf067c66433d33119e18f0cecc5051008233a03d19c8188a9402067069833703419b7a20cd64b0668c4033334215218a0cc80a866205233002818c8130cbc02065cc68320024196fa20cb250865727c32a92c194b210ca188064e65232632519298c8c90c506460842640291910128c8406454601032033418ffa20c7a4f863b25831c62a18db100a88c5063408431903e18c0040c5c0f049604831601818afa20c524b0626c7c31262a171b100c44d0862063c30f31d0f718a0c3810861a07c30c0311858180c280a861204c2b501a18400c896403860e01a2dd64c1673240a74d3051e6901d001c0ef80c0c1804060a0182f9c381744960b198d857ac642b462a1553130a08cd84de66425f32a1279930c100746060323020111808068b14d306006902cd33c1408260bfc1205360802fe62816b9a60af0cc05fa6502b832414702409f00d05f8050268024161b1a0aed8c04f666826e3300dc00e07280605f60202fa00c17cfa20b9e4b05acc842cc63e159b150aa589853468428d33e12f1950938c985f003a2f701917b0088bd40345e92902b234c1799a409741305e40902a832417898e0a90c604b00502f001c12480c0ac0cd05de6602a731812d81a0bb80c04ae0382ed31c15118c0bb007048e0302ae6281533120958ca049a6482eb03c0d180e06c40605d40202e900c1747a20b9e4b05a4c842cb63e160b150ae989853068428c33e13c99509b4c985cc0622e501d17200c8b8c0445c401a2e1c481704a40b7d9205a06782de04814b02008fbd105bb8702dc93e16dc9e0b159045b4c7c2d963d16c31e0b5d8c45acc402b234116a99f0b50cf45a66782d231414381f0b440f453e06a28703213c00f09300385a0c9828b0481678080b3bd1059b2822cc92c165b100b28ca857064c2c931e15218d08fcc5052a08429203d14a8090b2004457e6482c703013b0140b1bd1058b2842c493e110c960b0d8805606522c232516098a0a501084c604c2c002514180e898c06857ec6826c03015f0080af7d1057927c2bb92c15d3100ae4d0857067c2b731e15118d0888c504ea05427402513a8090ad80445586302b502412a00e0ad3d105672582b2642158b1f0ac18a855ec4c1ed62015718a091406855a0322600111228070ab18a04960482ab0101557a20aa64b0550c7c2a762a1533100a94d0854867c2a332a15119307b8c5052608425301e12900c894c0485420222a034814f9a00a440f053de8829dc38140b208a718f4536c6a29a62012e9a08a64cf453062829503e14b81e8a580d452a06429401e1498070a4992052269829001c147fa20a3a4f451b25828c6201439a10a2ccf451405426802614480f09240685100242870111430040a171205086602833281398120a0bd1050328428093e13fc9e89fa4f04fb25827c63e13db10096cca44f464a27931413c02109d40984ee04a27601d13a80d09d18c04e666827204c13881409c00704dfe8826e92c136b10098cca84d864a26b04213502089a41004d007c26701e13300e899407048e03426401213180889880204c264826031c12880c097fd104bd25825d64212e31f096d8a84b4c4c25962012c19f095cca84ac62825301a12a80c89500444a601c252624128994094007049fe8824e92c126b100930d0848a63c24b31912502109240f84900542470261230090914044488010236941119c9e88824b042ec8221163d0f63100778d043b067a24302a121013090407848003423f01211f00708a64b443f25820a62b101b1387e98843d6c401cf32b0e219386dcc7c35a63623d02b11e01388ec07c47403623901311c00788dfd1046d870232632118b1888a188041268223533d0f518a073810446807a1dc035119fa208ca50846328222792c1183100808c9445e63c22e31d11698e07f4c643d26281d703d0e481488b007845603a22a01c0de00c88a7d1045128422793e10331488058943d0c401c83290e1992889810844a07c22401e11180d088804844201c220c3910fe1c084d8dc420c661f96210f3b10076ccdc3ac6661b631f0d618d88780dc43a06621c01f10d80d886804c43201e218f4410be1c082590442cc7c21563d10a31e084d88041e66420e33110298f07e0c5036a08221203d108fa208424b041ec8420e6410fbb100834ca83fa64c20c3140d800e882c04434c01a20af44104ca108224f840f2582066201029a10800c683fe6321f63140d9814881009435e022203f4410149f08064b0400c541ff6290fab1007f8d083fa67c1fc3140fd80886900343f5e881f992c0fc32107dd8f83ecc541f56260d718e86acc643e80841f303e0f901887c40c03e00541ef0260f700907b40383d98721ebc380f531b87a58cc3d0c421e76200ec99b8754ccc38c63e1c231b0f301b87940cc3c804a1e301f0f100d878404c3c001e1dff440ef61c07399043bac7a1dc6350edb1006d4d043b467a1d93140ea019074c0c438a03c1aa00e0ec7a2075e4f43ad2581d56200ea1a1074cd043a40541bc0260e880f06980683a00101cff440e74a107364f839927a1cb93c0e549607258f8390c401b33290e39928718c5038a0841c101a0e000c8713d103872581c26200e09950700ca437e0841be0410de82006f00f837603c1ba01d0dc80e06900683700101b7f440db49606d5908368c7c1b362a0d931306c588036067c1af32a0d718a06a403835001a1adf440d649606ad8803546841a931e0d418e869c10834c07c1a502a0d2013068c02031d28618d9410c349f86164f42eb25a16392c0acb218561904296c7e14a63d09d31584a189c226c420f76200741a1839cd0419e67e0ce33d05b995827cc9c10863e06a31b02518a8098c503440561a102a0d0013867c09833c03e19d01e0ce00d866c0683340261990120cc007865c0382e925a16292c09cb15849d89c224c420f662005b1958278c9c10663e06931b02498a8094c5032c0561950270ca00f864c06c32402619100f0c87a2863fd1031d87218dc380c2319860d8c8304c621736210b93100630d0c26e68218b33f0c519e8548cdc29266613231f09318d8444c541ea62818904305a02086200fc30e07a0df03706681983300c415e03e09d01b04100981a003c0900120240080c37a28617d103092861839420c14a085c64b42e12581816210c03100544d0c29067e13132b0929938490c942fe63e17e31e0be98e85f0c702f663611931908818a83d0c501bc0860dd04106581f82b80ac13804e09b0250bd00f85e40782f003a17701c0bb00d822806410202606700f023804808c0202ebe8a174f440b9ca185ca5082e327e17093e0a8321851d8fc260c5612f629091b13848989421ec420f362006e1a18328cfc15a6560ac32904d1938264c9410063e06631b02318a8088c502de08616e0420b681f85b00f82d603e16a01e0b480d85a00682ce0261660120b280785900382c7872162c380a7b1b85198cc21cc420f262006d99b8324ccc0fe63e06531b02298a8084c502c206e1600330af80f857806c2ba02615c00f0adfa2856bd102b3872158c380abb2184dd9042acc7e15563e0aa31e854d8f02a4c6e1516330a8310853d88028a6661443320a199884b8c7c25a63c12131b08698a8430c5029c08607d0410a681f85300f41aa06e0c803305580f826006c0e802606400f0220048080020297e8a14af440a4ca185224fc28f25a14692c0a2b218511908286c8212c62b090313842d884214c4014232b0a09950500c9c23264c13f31509f18a035010c18e07e0aa02b04b81381cc07c0c603606201909e80984f004427601e05100d021804807c020275e8a139f4409c4a184de50826d27e13593e09a49684ce4b0264c8613163f09831084bd88025c68612d34209619f847cc6c23c63411d31908498a8420c501a60860c603f09581581e40a425404e12902505300f825806c0e402606100f030006810802403c010128f45093fa2049a50c24b27e12493e091c96848a4b0242c8612063f08fb1584798a823ac521076210833100470d0c23668411a33f08c99f0460c5422e6280d204306281f82940ac12a04e07101f02f80d845804c22a02211400f026806810402403a010113f450897a2044650c22127e10f92d087496043590c218c8410b63f08531f04258ac210c541076270833130344d0c18867e0a432b04a19381c0c7c0de63a05e31b02e98c8100c54038628105043082021040c0fc20407c10103108001803fc0ac1fc0540fd02707e01303ec04c1f40240f900f07c00703df0e41ed8700f563707a31983cd8841e4c400d0337061999828cc7c12663603f31500d98a03c40dc1e00660ef02507700f83b406c1d80260eb00f0757a283a7d101d18720e7c3807349f03964f01c8c860b4641071b1f83898f81c2c7a0e063c06fb1b83798cc1bac620dc62106db100368d0c0fa6820d933f06c19f035ccf41ac6780d533706a199834cc7c1a46360d131506818a03080cc1820640c003105100f828407812403606e01302e007816c03807c01203d008067fa2833bd1019b2860cc941065c9f832a4b41932580c8643063b1f83198ac18ac4e0c4621061b100308d0c1826840c03410501958244c9c0da63e05a31b01e18a80ecc5017e0560be02a05e813822809817803e0bb01e05d00d81440681720120b800805bfa282dbd1016b2860b4942059c9f82ca4f816325a0b092c057b2182b98fc15ac420ac6200559a182a8cfc152656079329054193829cc9414c63e0a531b05218a828cc501440860a104205001f824006c11e03408e019036009816403c07401203900804ffa2827bd1013b28609c93f04dc9f026a4b413325809864304bb1f82598ac12ac4e094621049b100248d0c12267e09032b0479950238ca40d663e05831b01c18a80dcc5011a08608c04204581f82280f811203e08801e04380d813406810c0120850080427a2820fd1010528608193f04049681fe4b00fcc8607d64203e31f81ed8f80f4c5607962a03c31381dd8980ecc4207562003a1a181cccfc0e465607132703818a81bcc500dc08606d03f03601581ac09c0ae01e05600e02a80680d802406a01006af45034fa201a250c0cf27e06692d032c96019190c0c6c7e06263e030b1581818a80bec4e05e62102eb100170d0c0b668405a33f02c9958160c9c0ae63e05631e02a98e80d0c5406662805404302982101480fc0a207c05002b027815013809c09a04c04c009025804012bd14093e88048943023c9f811a4b408b258044643021b1f81098ac082c4e04062101fb1000f8d0c07a68403c33f01d99f00e8cac07265403832701b99300d8c7c06a63c03431b01998d00c810c06208403003f01781f00b80ac05a05402c02701581300a807c05203c02801b01380d009b0e404b870024637011b198089884042c4002033700f9998078c7c03a63601c31500d98a00680dc03206601801f00b80d805804c02a01e014c39009e1c00498dc022c66010621007b100038cdc01a66600c31f00598d8028c54012628008037003819801807c00a036004013001807800802400201000001f 19 6 12 12 1 7
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 12 24 0x930926c3c85631484a01083a03083093c82c02882402882003c81b03c81a01e81763081501881533081333081131881133c80f33080f31880f63580e03080800c808030806030802c3880102580101d8013247ff01c7fc0307f500c7f5c387f26207f23147f20367f201a7f200e7f2c387ea01d7ea3247e801c7e40307e333c7df3247df3187dfc387d16207d131c7d0c387ce6207ce3307bd3187bd6287b463c7a9c387a831e7a83147a863c7a66307a6c387a53287a063279d32479b33079732479731879763079563c79163079162479163078762478703077e02477c62077993c778c3877762a77762077793c775930775c3877431477401077363c771c3876d028763030758030753c38752025752019752c3875062075031475001c74e63c746c3874093c73c93c73a01c72a01c72501c71f02871a03c71603c71592c71293071133070e0107070247063307030306fb0106f63306f30406f203c6ebc386de63c6d80306c831c6c401c6c401c6bb01c6b7c386b06206b031e6b00306a400c6a4c386a16206a13146a102469c02469b93c69ac3869733c69433069403068d02868c62468b33c68903468893068303068233067dc3867662067603c67593c67193c66c93066331c65e93065cc3865592c65593c65363c64c330645c3864362064302564393c63f02863e02863c31c63a63c637628636328636028636c3863493c63301c63201c63002862e01c62e02862c02862a93c62403c624028623c3862192c62131c61f93061e33c61d010611c3860692c60631460693c5fd3305f70285f663c5f10345f00305e80185e800c5e8c385e56205e50105e49305e3c385e26255e26205e26285df3285df63c5dc6305dc0405db3305da93c5d49305d43245d40405d36305d2c385cd92c5cd93c5cb6305c4c385c26205c23255c23145c23185c133c5be6285bd3285bd0285bdc385bb3285b90285b793c5b133c5b13285b0c385ae92c5ae9305ab63c5a901c5a1c3859a92c59a62059a93c59004058a01c58802858602858402857d01c57dc3857601e57631c57401c574630573c3857292c57262657293c56e93c56c33c56c01c56ac3856792c56732956793c56693c565c3855d00d55d01055bc3855962055931455993c55593c55303455202855203c54f00c54f93c54933c54993c54863c546630546028545c3854292c54262954293c54163c54193c540c3853e03553e03c53d93c53993c53863453793c53563c535028534c3853192c53193c53093c52fc3852d62052d01e52dc3c52c93c52b03c52b93c52a63c52a030526c3852001051e03051dc3851c62051c02551c93c51863c51693c515334512c3c51093c50d33450c93c50863c50663450593c50263c50293c50063c50003c50093c4ff0284fec384fb92c4fb93c4fac384f86204f831e4f893c4f603c4f693c4f563c4f593c4f463c4f4c384f26204f20254f20114f293c4f133c4f103c4f193c4f033c4f00104eb3304da6304d40304d40104cf93c4cc93c4ca0344c80104c803c4c5c3c4c431c4be0284b70304ae01c4ac03c4aa03c4a703c4a601c497c3849492c49432949493c493c3849131449193c47c63c47c03c47c04047a03046c93046693c46303c46393045e93c45b93c453c3845193c44d63c44a93c44963c44963c44731c43a31c43863c43463c43363043333042d63042701041f010419c3841062041001e41063c40b010402c383fe6203fe3143fe0303fd0183fd0243ee0243ed63c3dd6303dd93c3da9303da0283d6c383d392c3d393c3d2c383d06203d093c3cf03c3cfc3c3ce93c3c631c3bd01c3bd0103b70403b593c3a763c3a703c3a793c39d63c39dc3c39b00c39231838e01838e04038532438204038101037201c36f01c36e63036a63436901c367328365c3836492c36432a36432936493c36393c36193c36093c35f93c35e63035e93c35d03c35d93c35601035501034f93c34b02834ac3834662034631e34601e34603c34463c34363c342c3834062034031434063c33d63c33c010336c3833162033131433103633103033002433033c32d32832c63c32a63c31b03031993c31201831101831093c30fc3830c92c30c93c30b93030b02830601c30603430202830263c2f96302f96242f90402f80302eb6302e63302e4c382dc92c2dc3292dc93c2dbc382d96202d901c2d893c2d703c2d793c2d663c2d6c382d46202d43142d493c2d363c2d303c2d393c2c633c2c631c2b993c2b363c2b363c2a63282a531c29dc3c29c93c29163c29133c29193c28b93c28963c28933c28903028392c27f04027e01c27d93c27c93c27a63027933c27933027901027001026ec3826a62026a31426a01c269010269040267c3826662026631426604026433c26333026331826363c25e93c25c32425893c24d04024833024501824202823f01c23f32423c03423902823903023101823100c231c3822e62022e01022dc3822b62022b33522b628228328228028219c3821562021531e21503c21403020d63c20663c1ff0101fe0301fd63c1f993c1f50101f4c381f292c1f29301f13301ef31c1ea01c1eac381e893c1e701c1e6c381e592c1e59301e46301e231c1dec3c1dd3281d893c1d30301d092c1cc02a1cc0401cb93c1c993c1c763c1c60101c50101c3c381be6201be3141be01e1be01c1bd0401bbc381ba6201ba3141ba33c1b93301b93181b963c1b693c1b43241b00401a53301a4c481a33251a20251a23341a104c1a101e1a00121a094819f32419f62619e01a19e01919e01819e32819d04c19d02a19c01219c64819b32619a31a19a31c19904c19902a19801e19863119733119733619633519602a19601e19693219532619532519532419532a19432919403619401e19463219362619303219333619231e19231d19203619202a19204119002919001e19001a19001219000e19002818f03d18e02918e02618e00e18e64c18cf4418b31418b01118b94818a34818a34c189f4418801e18800818803118602a186029186012186f44184c3818433d18403d184f4418303c18203018201818200c18294218194118103d18103118103018102518101e18101a18101918101818101218100e18100d18100c181f4417f92c17f64217f64117f62617f31417ff4417e92c17e02517ec3917dc3817d62117d62017d33717d01f17d01b17d62817c01017c31c17bf4417a92c17a64217a64117a62617a31417a01217a01117a01017a00d17af4417992c179325179c39178c3817862117862017833717801f17801b17862817732817701c17701017600c17603517503117501117500d175048174c3817363d17333d17303d173c4c172628172328172028172f4417162a17162917162817132a171329171328171029171948170940170f4416fc3816f63516f63216f33d16f03d16fc4816e34c16e03416ef4416d93d16d02916d01e16d01216d00816d93016cf4416b63e16b01916b32816a03416af4416993e16904216901216964816863c168630168624168f4416733e16733d16733c16733116733016731a16731916731816731c16604c166034166f4416593e16504216504116504016501e16502a16402616401e16401a16401216400e16402b16302716301f16301b16301316300f163f44162c3816263d16233d162f4416134216134116102a16101e161008161f4416093e160325160f4415f33e15f32a15f32915f04215f01e15ff4415e63e15e63d15e63c15e63115e63015e62615e62515e62415ef4415d33e15d31e15d31d15d04215d04115d04015d02a15d02815c04115b02a15b02915b02815b02615b01d15b01215b00e15b01c15a03d15901d15901a15994c157f44156c3815662015631e156f4415562015531e15501d155c39154c3815462115462015431f15431e15401f15401b154f4815363c15334815301c15294815104c151048151018151f44150c3815004115003e15003d15003c15001915094814f64814f63c14f94814e34c14ef4414d92c14d02a14d00814d02514b01e14b01d14b62814902814901c148018148f4414701d147019147948146f44145c3814563e14562014503d145f4414493e14492c144f4414293e14292c14263e14262014234214202514263414101014103c14002414092c13f64213f64113f03d13f03113f03013f02a13f02613f01913f01213f00e13ff4413d92c13d62613d62013d31c13c03413c03413b03013b01813b03513a03113a01913af44138c3813803d138c4c137f4413692c13632a136029136f4413404213403e13402913401d13401213400e13494813393c13334813301c13201c131f4413094213093e13002513001d13001a13094c12f94812f93c12f64812ff4412ec3812e63e12e63d12e63c12e63212e63112e62012e33e12e33d12e31412e03d12e33412bf4412a92c12a04212a00812a03412901c12901812903512801d128019128628126028126f4412592c12562a12562912532a12502a125f4412303e12302512301e12301d123634121318121f4411f92c11f62011ff4411e93e11e92c11e94811d93c11df4411cc3811c63e11c63d11c63c11c63211c63111c62011c33d11c33111c31e11c03d11c64c11b01011bf4411a92c11a31411a01211a01111a01011a03c119024119f4411893e11862a11862911804211803e11803111803011802511801911801211800e118f4411692c11663e11662011631c11501011400c11402911302511301111300d11364811204811262811132811102811101011000c110f4410f02910f02510f01110f00d10f94810e04810ec3810d63e10d63d10d63c10d62010d33d10d03d10d94c10c01c10cf4410b92c10b62a10b31d10b01d10b03010af4410994210993e10962010932510902510993410801c108f4410793e10792c10764210763e10731d10701d107c48106648106640106f44105c3810593e10593c10563d10562010533510533210531e10503d10594810434c10402810401c104f4410392c10363d10302a10301d103012103011103010103008103f44102c3810294210293e10293610293210234210233e102c39101c3810193710193310192d10192c10163710163310162b10162710103710103310102b10102710101310100f101c3c10063010062810003c100f440ff9420ff93e0ff9310ff9300ff92c0ff63e0ff6200ff3420ff31d0ff31a0ff0250ff9300fe33c0fe3340fe0280fef440fd92c0fd6250fd0420fd03e0fd01d0fd0120fd0080fd63c0fc6240fc03c0fcf440fb92c0fb33e0fb3310fb3300fb3260fb33c0fa31c0fa0280faf440f992c0f963e0f962a0f90420f902a0f902a0f80260f801e0f801a0f80120f800e0f802b0f70270f701f0f701b0f70130f700f0f7f440f6c380f633d0f603d0f6f440f59420f59410f56200f531e0f531d0f531c0f501e0f501d0f501c0f5f440f49420f493e0f40420f403e0f401e0f401a0f40120f400e0f4c390f3c380f30370f30330f301f0f301b0f30130f300f0f3f440f2c380f293e0f293c0f263d0f26200f233d0f2f440f192c0f13420f13410f102a0f101e0f101d0f101c0f10080f1c390f0c380f09370f09330f092d0f092c0f03370f03330f00370f00330f002b0f00270f001f0f001b0f0f440ef9420ef93e0ef9310ef9300ef92c0ef63e0ef6200ef3250ef0420ef0310eff440ee92c0ee3310ee32a0ee3290ee0420ee03e0ee01e0ee0080eef440ed92c0ed63e0ed6310ed6300ed6260ed0310edf440ec92c0ec33e0ec3310ec32a0ec31e0ec31d0ec0420ec02a0ec0280eb01c0eb0410ea02a0ea0290ea0280ea0260ea01e0ea01d0ea01c0ea01a0ea0110ea0100e903d0e80260e80110e800e0e8f440e7c380e792c0e73290e7c390e6c380e692d0e692c0e662b0e66270e632b0e63290e63270e69480e593c0e53480e5c480e494c0e463c0e4f440e3c380e393e0e393c0e36200e301e0e3f440e26200e231d0e201e0e2c390e1c380e16210e16200e131f0e131b0e101f0e101e0e1f480e093c0e063c0e00480e0c480df31c0dff440dec3e0de93e0de6200de31e0de01e0dec480dd9480dd93c0dd04c0dd0480dd0400dd00c0ddf440dcc380dc93e0dc93c0dc0410dc03e0dc03d0dc03c0dc0350dc00d0dc9480db93c0db6480db63c0dbc480da9480da64c0daf440d9c380d993e0d993c0d96410d963e0d963d0d963c0d96310d96200d93140d9f440d892c0d832a0d83140d8c390d7c380d76370d76330d76210d76200d731f0d731b0d73150d73140d70130d7f480d693c0d66480d663c0d633c0d60480d6c480d59480d5c480d49480d493c0d46480d43480d40240d4c480d39480d393c0d36480d334c0d33480d30100d3c480d29480d26480d204c0d20480d20300d20100d2f440d1c380d193e0d193c0d163e0d163d0d163c0d16310d16200d10410d103e0d103d0d103c0d10250d10110d10360cf0190cf0120cf0110cff440cd6280cc3280ccc4c0cb0480cb0100cb00c0cbf440ca03d0ca0110ca00d0ca9480c931c0c80300c764c0c601c0c603c0c50100c500c0c5f440c49410c492c0c40310c40110c400d0c4c480c39480c36480c3f440c2c380c293e0c263e0c26200c233e0c23140c2f440c1c3e0c193e0c192c0c163e0c16200c1c4c0c0f440bf93e0bf92c0bf63e0bf6200bf3250bf31d0bf3140bf0420bf3340be0280bef440bc92c0bc63e0bc62a0bc6260bc6200bc33e0bc32a0bc3140bc3280bb0340bb0180ba9410b992c0b96200b93420b93410b903d0b902a0b90260b901e0b901a0b900d0b90340b80300b800c0b80350b70310b700d0b7c480b63480b6f440b5c380b593e0b593c0b533e0b533d0b533c0b5c4c0b4f440b392c0b36250b33290b302a0b3f440b10420b103e0b10290b101e0b101a0b10110b19480b093c0b00480b0c4c0af31c0af0100aef440ad9420ad93e0ad0250ad0110ad00e0ad9480ac6480ac3340ab3280ab0100ab6340a9f440a892c0a863e0a83420a833e0a83140a89300a73240a70300a76300a503c0a50340a50300a5f440a49420a493e0a492c0a46200a40310a40290a40250a4c480a394c0a39480a393c0a36480a33480a3f440a2c380a293e0a263e0a263d0a263c0a26320a26310a26200a233e0a233d0a23310a23140a203e0a20190a20080a2c4c0a10340a00100a000c0a003509f01109f00d09f62809d32809df4409c92c09c62a09c32a09c32909c02a09cf4409a03e09a01909a01209a01109a94809904809901c09831c09603c09501009500c095f4409493e09492c09403109401109400d094c4809393c09364809333409200c092f4409092c09062009031d090314090f4408f93e08f92c08f62008f94808e93c08ef4408dc3808d64108d63e08d63d08d63c08d63208d63108d62008d33d08d31408d03d08d03108d01e08d34c08c02808cf4408b94108b92c08b62008b34108b01e08b01d08b01c08b00808bf4408992c08964208963e089626089620089342089326089314089328088018087f4408693e08662008632a08632908604208603e08602508601e08601a08600d086028085024085029084025084648083048083628082328082028082028081024081f44080029080025080c4807f94807ff4407ec3807e93e07e93c07e63e07e63d07e63c07e62007e94c07df4407c94107c92c07c62a07c62007c31907cf4407a94207a93e07a92c07a62007a934079f4407893e07892c07864207863e078620078319078f4407692c07604207603e07602a07602607601d07601107694807564807563c07504807563007362407303007303c071010071f4407092c07064207063e07062a07062607003107001907001107000e070c4806f94806f64c06f64806f63c06f34806f63406d63006d62406d33006d33406c02806b01806b01006b00c06b02906a01906a01106a00d06a64806904806962806832806802806802406701006700c067f4406602506601106600d06694806531c064f4406392c06362a06362006331e06331d06301e063f4406193e06192c06162006131c06003c05ff4405e92c05e03e05e03105e02a05e01905e01205e01105ec4805d94805df4405cc3805c93e05c93c05c63e05c63105c62005c33e05c33205c31e05c31405c32805b00c05b32805900c059f4405792c057642057620057314057f4405692c05663e05662a05662005694805564805563c05534c055f44054c3805463e05463d05463c05463105462005434105433e05433d05433c05433205433105431e05431405403d05403105434c053034053f4405292c05262005234205202a052029052028052008052634051f4405094205093e05092c05064205062005032905032505031905031405004205002505001905033404ff4404e93e04e92c04e62a04e62004e04204e03e04e00804e03c04d01804df4404c92c04c63e04c62a04c34204c31e04c31d04c04204c03e04c03104c03004c02a04c02604c01904c00d04c01004b00c04b01d04a01904a01104a00d04a34804904804962804832804802804801004700c047f4404601d04601904601104600d04694804534804504804531c04401c04433004303004331c04201c04203c04101004100c041f4404092c04003104001d04001904001104000d040c4803f94803f64803f04803fc3803e93e03e93c03e63e03e63d03e63c03e63103e62003e33e03e33d03e33c03e31403e03d03e64c03d01003df4403c94103c92c03c62003c32a03c31e03c01103c03003bf4403a94203a93e03a62003a32503a31403a02503a634039010039f4403893e03892c03862003834203833e03831e038011038024037f4403692c03664203663e03662a036626036314036019036628035010035f4403492c03463e03462a03462003434203433e03432a034326034011034348033340033f44032c3803263d03263503262003233d03231403203d03203503203203201e03200e03264803134c03101c031f4403093d03092c03062003033d03002a03001e030012030011030008030c4802f33002f32802ff4402e94202e93e02e93d02e93c02e92c02e63e02e62002e32502e31402e04202e02502e01d02e01a02e63002d33402d04c02d02802d01c02df4402c92c02c62002c32502c04202c04102c04002c03e02c01e02c01d02c01c02c01202c01102c00802c32402b31c02bf4402a92c02a64202a63e02a62a02a62602a62002a33e02a32a02a31402a01902a01102a00e02a62402932802901c029f4402892c02862002834202831902804202803e02802a02802602801202801102800802802a02702602701e02701a02701202700e02702b02602702601f02601b02601302600f026f44025c3802533d02503d025f4402494202494102462002431e02431d02431c02401e02401d02401c024f4402394202393e02304202303e02301e02301a02301202300e023c39022c3802203702203302201f02201b02201302200f022f44021c3802163e02163d02163c02162002103d021f4402092c02064202064102032a020314020011020f4401f94201f93e01f92c01f62001f34201f02501ff4401e93e01e92c01e62a01e62901e34201e33e01e31401e01101ef4401d92c01d64201d63e01d62a01d62601d04201d03e01d03101d03001d02a01d02601d01201d00e01dc3901cc3801c63701c63301c62101c62001c03701c03301c02501c01f01c01b01c01301c00f01cf4401bc3801b63d01b63501b62001b33d01b31401bf4401a93d01a92c01a62001a34201a34101a02a01a01e01a00801af4401994201993e01993d01993c01992c01963e019620019325019314019042019f4401892c01862001832a01832901804201804101804001803e01801e01801d01801c018008018f4401792c01764201763e01762a01762601762001733e01732a017314017f4401692c01662001634201631e01631d01604201603e01602a01602601600801602b01502a01502701502601501f01501e01501b01501a01501301501201500f01500e01502b01402701401f01401b01401301400f014f45013f44013c39013c3801334301333f01333d01304301303f01303d013f45012f4401294301294201294101262101262001231f01231e01231d01231c01231b01201f01201e01201d01201c01201b012f45011f4401194301194201193f01193e01104301104201103f01103e01101f01101e01101b01101a01101301101201100f01100e011c39010c3801003701003301001f01001b01001301000f010f4500ff4400fc3900fc3800f64300f63f00f63e00f63d00f63c00f63700f63300f62100f62000f04300f03f00f03d00ff4500ef4400e94300e93f00e92d00e92c00e64300e64200e64100e32b00e32a00e32700e31500e31400e01300e01100e00f00ef4500df4400d94300d94200d93f00d93e00d92d00d92c00d64300d63f00d62100d62000d34300d34200d33f00d02b00d02700d02500df4500cf4400c94300c93f00c93e00c92d00c92c00c64300c63f00c62b00c62a00c62900c34300c34200c33f00c33e00c31500c31400c01300c01100c00f00cf4500bf4400b94300b93f00b92d00b92c00b64300b64200b63f00b63e00b62b00b62a00b62700b62600b04300b04200b03f00b03e00b03100b03000b02b00b02a00b02700b02600b01300b01200b00f00b00e00bc3900ac3800a63700a63300a62100a62000a03700a03300a02500a01f00a01b00a01300a00f00af45009f44009c39009c3800993e00993c00964300963f00963e00963d00963c00963700963300963100962100962000934300933f00933e00933d00933c00933700933300931f00931b009315009314009f45008f4400894300894100893f00892d00892c00864300863f00862b00862700862100862000834300834200834100802b00802a00802700801f00801e00801b008009008008008f45007f4400794300794200793f00793e00792d00792c00764300763f00762100762000734300733f00732b00732700732500731f00731b00731500731400704300704200703f007f45006f4400694300693f00693e00692d00692c00664300663f00662b00662700662100662000634300633f00632b00632a00632900604300604200603f00603e00601f00601e00601b006009006008006f45005f4400594300593f00592d00592c00564300564200563f00563e00562b00562a00562700562600562100562000534300533f00532b00532700531500531400504300503f00502b005027005f45004f4400494300493f00492d00492c00464300463f00463e00462b00462a00462700462100462000434300434200433f00432b00432700431f00431e00431d00404300404200403f00403e00402b00402a004027004026004009004008004f45003f4400394300393f00392d00392c00364300363f00362b00362700362100362000334300334200333f00333e00332b00332a00332700332600331f00331e00331b00331a00304300304200303f00303e00302b00302a00302700302600301f00301e00301b00301a003c39002c3800263700263300262100262000233700233300231f00231b00231500231400203700203300201f00201b00201300200f002c39001c3800163700163300162100162000133700133300131f00131b00131500131400103700103300101f00101b00101300100f00100900100800101f000 i
def s1Tags := dagTraceTags s1Mask 128 (dagTagBases s1StockWords 0xffffffff00000000000000000000000000000000ffffffffff00000000000000ff000000ffff000000ffffff0000000000ff0000ff00ffff00ff0000ffff000000ffff000000ff000000ff00ff00ff00 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d999999999999999999999999999999994f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f 128) 9 s1Data
def s1States := dagTrace s1Mask s1StockWords 9 s1Data
def s1MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s1Moves := dagMoves s1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Autos : DagMovesOK s1Mask s1Goal 64 s1Moves := dagMovesOfCheck (by decide +kernel)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 2808 s1States s1Moves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1StockWords 9 token
  !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 2808 s1States s1Moves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 32 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 2808 s1States s1Moves s1Links 0) s1StockWords 9 = true := s1RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block16 : treeBlock 16 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block32 : treeBlock 32 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block48 : treeBlock 48 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block64 : treeBlock 64 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block80 : treeBlock 80 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block96 : treeBlock 96 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block112 : treeBlock 112 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block128 : treeBlock 128 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block144 : treeBlock 144 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block160 : treeBlock 160 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block176 : treeBlock 176 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block192 : treeBlock 192 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block208 : treeBlock 208 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block224 : treeBlock 224 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block240 : treeBlock 240 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block256 : treeBlock 256 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block272 : treeBlock 272 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block288 : treeBlock 288 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block304 : treeBlock 304 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block320 : treeBlock 320 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block336 : treeBlock 336 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block352 : treeBlock 352 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block368 : treeBlock 368 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block384 : treeBlock 384 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block400 : treeBlock 400 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block416 : treeBlock 416 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block432 : treeBlock 432 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block448 : treeBlock 448 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block464 : treeBlock 464 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block480 : treeBlock 480 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block496 : treeBlock 496 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block512 : treeBlock 512 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block528 : treeBlock 528 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block544 : treeBlock 544 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block560 : treeBlock 560 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block576 : treeBlock 576 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block592 : treeBlock 592 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block608 : treeBlock 608 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block624 : treeBlock 624 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block640 : treeBlock 640 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block656 : treeBlock 656 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block672 : treeBlock 672 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block688 : treeBlock 688 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block704 : treeBlock 704 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block720 : treeBlock 720 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block736 : treeBlock 736 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block752 : treeBlock 752 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block768 : treeBlock 768 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block784 : treeBlock 784 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block800 : treeBlock 800 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block816 : treeBlock 816 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block832 : treeBlock 832 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block848 : treeBlock 848 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block864 : treeBlock 864 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block880 : treeBlock 880 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block896 : treeBlock 896 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block912 : treeBlock 912 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block928 : treeBlock 928 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block944 : treeBlock 944 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block960 : treeBlock 960 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block976 : treeBlock 976 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block992 : treeBlock 992 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1008 : treeBlock 1008 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1024 : treeBlock 1024 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1040 : treeBlock 1040 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1056 : treeBlock 1056 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1072 : treeBlock 1072 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1088 : treeBlock 1088 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1104 : treeBlock 1104 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1120 : treeBlock 1120 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1136 : treeBlock 1136 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1152 : treeBlock 1152 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1168 : treeBlock 1168 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1184 : treeBlock 1184 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1200 : treeBlock 1200 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1216 : treeBlock 1216 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1232 : treeBlock 1232 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1248 : treeBlock 1248 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1264 : treeBlock 1264 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1280 : treeBlock 1280 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1296 : treeBlock 1296 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1312 : treeBlock 1312 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1328 : treeBlock 1328 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1344 : treeBlock 1344 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1360 : treeBlock 1360 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1376 : treeBlock 1376 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1392 : treeBlock 1392 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1408 : treeBlock 1408 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1424 : treeBlock 1424 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1440 : treeBlock 1440 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1456 : treeBlock 1456 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1472 : treeBlock 1472 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1488 : treeBlock 1488 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1504 : treeBlock 1504 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1520 : treeBlock 1520 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1536 : treeBlock 1536 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1552 : treeBlock 1552 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1568 : treeBlock 1568 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1584 : treeBlock 1584 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1600 : treeBlock 1600 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1616 : treeBlock 1616 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1632 : treeBlock 1632 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1648 : treeBlock 1648 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1664 : treeBlock 1664 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1680 : treeBlock 1680 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1696 : treeBlock 1696 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1712 : treeBlock 1712 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1728 : treeBlock 1728 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1744 : treeBlock 1744 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1760 : treeBlock 1760 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1776 : treeBlock 1776 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1792 : treeBlock 1792 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1808 : treeBlock 1808 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1824 : treeBlock 1824 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1840 : treeBlock 1840 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1856 : treeBlock 1856 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1872 : treeBlock 1872 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1888 : treeBlock 1888 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1904 : treeBlock 1904 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1920 : treeBlock 1920 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1936 : treeBlock 1936 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1952 : treeBlock 1952 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1968 : treeBlock 1968 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block1984 : treeBlock 1984 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2000 : treeBlock 2000 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2016 : treeBlock 2016 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2032 : treeBlock 2032 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2048 : treeBlock 2048 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2064 : treeBlock 2064 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2080 : treeBlock 2080 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2096 : treeBlock 2096 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2112 : treeBlock 2112 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2128 : treeBlock 2128 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2144 : treeBlock 2144 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2160 : treeBlock 2160 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2176 : treeBlock 2176 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2192 : treeBlock 2192 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2208 : treeBlock 2208 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2224 : treeBlock 2224 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2240 : treeBlock 2240 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2256 : treeBlock 2256 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2272 : treeBlock 2272 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2288 : treeBlock 2288 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2304 : treeBlock 2304 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2320 : treeBlock 2320 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2336 : treeBlock 2336 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2352 : treeBlock 2352 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2368 : treeBlock 2368 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2384 : treeBlock 2384 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2400 : treeBlock 2400 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2416 : treeBlock 2416 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2432 : treeBlock 2432 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2448 : treeBlock 2448 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2464 : treeBlock 2464 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2480 : treeBlock 2480 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2496 : treeBlock 2496 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2512 : treeBlock 2512 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2528 : treeBlock 2528 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2544 : treeBlock 2544 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2560 : treeBlock 2560 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2576 : treeBlock 2576 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2592 : treeBlock 2592 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2608 : treeBlock 2608 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2624 : treeBlock 2624 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2640 : treeBlock 2640 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2656 : treeBlock 2656 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2672 : treeBlock 2672 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2688 : treeBlock 2688 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2704 : treeBlock 2704 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2720 : treeBlock 2720 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2736 : treeBlock 2736 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2752 : treeBlock 2752 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2768 : treeBlock 2768 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2784 : treeBlock 2784 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block2800 : treeBlock 2800 8 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 2808 s1Check = true := (@treeBlock_merge 0 1408 1400 _ (@treeBlock_merge 0 704 704 _ (@treeBlock_merge 0 352 352 _ (@treeBlock_merge 0 176 176 _ (@treeBlock_merge 0 80 96 _ (@treeBlock_merge 0 32 48 _ (@treeBlock_merge 0 16 16 _ s1Block0 s1Block16) (@treeBlock_merge 32 16 32 _ s1Block32 (@treeBlock_merge 48 16 16 _ s1Block48 s1Block64))) (@treeBlock_merge 80 48 48 _ (@treeBlock_merge 80 16 32 _ s1Block80 (@treeBlock_merge 96 16 16 _ s1Block96 s1Block112)) (@treeBlock_merge 128 16 32 _ s1Block128 (@treeBlock_merge 144 16 16 _ s1Block144 s1Block160)))) (@treeBlock_merge 176 80 96 _ (@treeBlock_merge 176 32 48 _ (@treeBlock_merge 176 16 16 _ s1Block176 s1Block192) (@treeBlock_merge 208 16 32 _ s1Block208 (@treeBlock_merge 224 16 16 _ s1Block224 s1Block240))) (@treeBlock_merge 256 48 48 _ (@treeBlock_merge 256 16 32 _ s1Block256 (@treeBlock_merge 272 16 16 _ s1Block272 s1Block288)) (@treeBlock_merge 304 16 32 _ s1Block304 (@treeBlock_merge 320 16 16 _ s1Block320 s1Block336))))) (@treeBlock_merge 352 176 176 _ (@treeBlock_merge 352 80 96 _ (@treeBlock_merge 352 32 48 _ (@treeBlock_merge 352 16 16 _ s1Block352 s1Block368) (@treeBlock_merge 384 16 32 _ s1Block384 (@treeBlock_merge 400 16 16 _ s1Block400 s1Block416))) (@treeBlock_merge 432 48 48 _ (@treeBlock_merge 432 16 32 _ s1Block432 (@treeBlock_merge 448 16 16 _ s1Block448 s1Block464)) (@treeBlock_merge 480 16 32 _ s1Block480 (@treeBlock_merge 496 16 16 _ s1Block496 s1Block512)))) (@treeBlock_merge 528 80 96 _ (@treeBlock_merge 528 32 48 _ (@treeBlock_merge 528 16 16 _ s1Block528 s1Block544) (@treeBlock_merge 560 16 32 _ s1Block560 (@treeBlock_merge 576 16 16 _ s1Block576 s1Block592))) (@treeBlock_merge 608 48 48 _ (@treeBlock_merge 608 16 32 _ s1Block608 (@treeBlock_merge 624 16 16 _ s1Block624 s1Block640)) (@treeBlock_merge 656 16 32 _ s1Block656 (@treeBlock_merge 672 16 16 _ s1Block672 s1Block688)))))) (@treeBlock_merge 704 352 352 _ (@treeBlock_merge 704 176 176 _ (@treeBlock_merge 704 80 96 _ (@treeBlock_merge 704 32 48 _ (@treeBlock_merge 704 16 16 _ s1Block704 s1Block720) (@treeBlock_merge 736 16 32 _ s1Block736 (@treeBlock_merge 752 16 16 _ s1Block752 s1Block768))) (@treeBlock_merge 784 48 48 _ (@treeBlock_merge 784 16 32 _ s1Block784 (@treeBlock_merge 800 16 16 _ s1Block800 s1Block816)) (@treeBlock_merge 832 16 32 _ s1Block832 (@treeBlock_merge 848 16 16 _ s1Block848 s1Block864)))) (@treeBlock_merge 880 80 96 _ (@treeBlock_merge 880 32 48 _ (@treeBlock_merge 880 16 16 _ s1Block880 s1Block896) (@treeBlock_merge 912 16 32 _ s1Block912 (@treeBlock_merge 928 16 16 _ s1Block928 s1Block944))) (@treeBlock_merge 960 48 48 _ (@treeBlock_merge 960 16 32 _ s1Block960 (@treeBlock_merge 976 16 16 _ s1Block976 s1Block992)) (@treeBlock_merge 1008 16 32 _ s1Block1008 (@treeBlock_merge 1024 16 16 _ s1Block1024 s1Block1040))))) (@treeBlock_merge 1056 176 176 _ (@treeBlock_merge 1056 80 96 _ (@treeBlock_merge 1056 32 48 _ (@treeBlock_merge 1056 16 16 _ s1Block1056 s1Block1072) (@treeBlock_merge 1088 16 32 _ s1Block1088 (@treeBlock_merge 1104 16 16 _ s1Block1104 s1Block1120))) (@treeBlock_merge 1136 48 48 _ (@treeBlock_merge 1136 16 32 _ s1Block1136 (@treeBlock_merge 1152 16 16 _ s1Block1152 s1Block1168)) (@treeBlock_merge 1184 16 32 _ s1Block1184 (@treeBlock_merge 1200 16 16 _ s1Block1200 s1Block1216)))) (@treeBlock_merge 1232 80 96 _ (@treeBlock_merge 1232 32 48 _ (@treeBlock_merge 1232 16 16 _ s1Block1232 s1Block1248) (@treeBlock_merge 1264 16 32 _ s1Block1264 (@treeBlock_merge 1280 16 16 _ s1Block1280 s1Block1296))) (@treeBlock_merge 1312 48 48 _ (@treeBlock_merge 1312 16 32 _ s1Block1312 (@treeBlock_merge 1328 16 16 _ s1Block1328 s1Block1344)) (@treeBlock_merge 1360 16 32 _ s1Block1360 (@treeBlock_merge 1376 16 16 _ s1Block1376 s1Block1392))))))) (@treeBlock_merge 1408 704 696 _ (@treeBlock_merge 1408 352 352 _ (@treeBlock_merge 1408 176 176 _ (@treeBlock_merge 1408 80 96 _ (@treeBlock_merge 1408 32 48 _ (@treeBlock_merge 1408 16 16 _ s1Block1408 s1Block1424) (@treeBlock_merge 1440 16 32 _ s1Block1440 (@treeBlock_merge 1456 16 16 _ s1Block1456 s1Block1472))) (@treeBlock_merge 1488 48 48 _ (@treeBlock_merge 1488 16 32 _ s1Block1488 (@treeBlock_merge 1504 16 16 _ s1Block1504 s1Block1520)) (@treeBlock_merge 1536 16 32 _ s1Block1536 (@treeBlock_merge 1552 16 16 _ s1Block1552 s1Block1568)))) (@treeBlock_merge 1584 80 96 _ (@treeBlock_merge 1584 32 48 _ (@treeBlock_merge 1584 16 16 _ s1Block1584 s1Block1600) (@treeBlock_merge 1616 16 32 _ s1Block1616 (@treeBlock_merge 1632 16 16 _ s1Block1632 s1Block1648))) (@treeBlock_merge 1664 48 48 _ (@treeBlock_merge 1664 16 32 _ s1Block1664 (@treeBlock_merge 1680 16 16 _ s1Block1680 s1Block1696)) (@treeBlock_merge 1712 16 32 _ s1Block1712 (@treeBlock_merge 1728 16 16 _ s1Block1728 s1Block1744))))) (@treeBlock_merge 1760 176 176 _ (@treeBlock_merge 1760 80 96 _ (@treeBlock_merge 1760 32 48 _ (@treeBlock_merge 1760 16 16 _ s1Block1760 s1Block1776) (@treeBlock_merge 1792 16 32 _ s1Block1792 (@treeBlock_merge 1808 16 16 _ s1Block1808 s1Block1824))) (@treeBlock_merge 1840 48 48 _ (@treeBlock_merge 1840 16 32 _ s1Block1840 (@treeBlock_merge 1856 16 16 _ s1Block1856 s1Block1872)) (@treeBlock_merge 1888 16 32 _ s1Block1888 (@treeBlock_merge 1904 16 16 _ s1Block1904 s1Block1920)))) (@treeBlock_merge 1936 80 96 _ (@treeBlock_merge 1936 32 48 _ (@treeBlock_merge 1936 16 16 _ s1Block1936 s1Block1952) (@treeBlock_merge 1968 16 32 _ s1Block1968 (@treeBlock_merge 1984 16 16 _ s1Block1984 s1Block2000))) (@treeBlock_merge 2016 48 48 _ (@treeBlock_merge 2016 16 32 _ s1Block2016 (@treeBlock_merge 2032 16 16 _ s1Block2032 s1Block2048)) (@treeBlock_merge 2064 16 32 _ s1Block2064 (@treeBlock_merge 2080 16 16 _ s1Block2080 s1Block2096)))))) (@treeBlock_merge 2112 352 344 _ (@treeBlock_merge 2112 176 176 _ (@treeBlock_merge 2112 80 96 _ (@treeBlock_merge 2112 32 48 _ (@treeBlock_merge 2112 16 16 _ s1Block2112 s1Block2128) (@treeBlock_merge 2144 16 32 _ s1Block2144 (@treeBlock_merge 2160 16 16 _ s1Block2160 s1Block2176))) (@treeBlock_merge 2192 48 48 _ (@treeBlock_merge 2192 16 32 _ s1Block2192 (@treeBlock_merge 2208 16 16 _ s1Block2208 s1Block2224)) (@treeBlock_merge 2240 16 32 _ s1Block2240 (@treeBlock_merge 2256 16 16 _ s1Block2256 s1Block2272)))) (@treeBlock_merge 2288 80 96 _ (@treeBlock_merge 2288 32 48 _ (@treeBlock_merge 2288 16 16 _ s1Block2288 s1Block2304) (@treeBlock_merge 2320 16 32 _ s1Block2320 (@treeBlock_merge 2336 16 16 _ s1Block2336 s1Block2352))) (@treeBlock_merge 2368 48 48 _ (@treeBlock_merge 2368 16 32 _ s1Block2368 (@treeBlock_merge 2384 16 16 _ s1Block2384 s1Block2400)) (@treeBlock_merge 2416 16 32 _ s1Block2416 (@treeBlock_merge 2432 16 16 _ s1Block2432 s1Block2448))))) (@treeBlock_merge 2464 176 168 _ (@treeBlock_merge 2464 80 96 _ (@treeBlock_merge 2464 32 48 _ (@treeBlock_merge 2464 16 16 _ s1Block2464 s1Block2480) (@treeBlock_merge 2496 16 32 _ s1Block2496 (@treeBlock_merge 2512 16 16 _ s1Block2512 s1Block2528))) (@treeBlock_merge 2544 48 48 _ (@treeBlock_merge 2544 16 32 _ s1Block2544 (@treeBlock_merge 2560 16 16 _ s1Block2560 s1Block2576)) (@treeBlock_merge 2592 16 32 _ s1Block2592 (@treeBlock_merge 2608 16 16 _ s1Block2608 s1Block2624)))) (@treeBlock_merge 2640 80 88 _ (@treeBlock_merge 2640 32 48 _ (@treeBlock_merge 2640 16 16 _ s1Block2640 s1Block2656) (@treeBlock_merge 2672 16 32 _ s1Block2672 (@treeBlock_merge 2688 16 16 _ s1Block2688 s1Block2704))) (@treeBlock_merge 2720 48 40 _ (@treeBlock_merge 2720 16 32 _ s1Block2720 (@treeBlock_merge 2736 16 16 _ s1Block2736 s1Block2752)) (@treeBlock_merge 2768 16 24 _ s1Block2768 (@treeBlock_merge 2784 16 8 _ s1Block2784 s1Block2800))))))))
theorem s1Known : Known s1Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 10 := by
  apply lowerDag _ _ _ _ s1Autos _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · simp only [s1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s2Mask : Nat := 0xffffffffffffffff
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 2, 3, 4, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 11, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : (Nat × Nat) := (0x15030520c14030440c0f8303a0c0d830320c0b8302a0c09830220c078301a0c048300e0c1d82c740b1c82c700b1982c640b1882c600b1502c520b1402c440b0f82c3a0b0d82c320b0b82c2a0b0982c220b0782c1a0b0482c0e0b1d828740a1c828700a19828640a18828600a15028520a14028440a0f8283a0a0d828320a0b8282a0a09828220a078281a0a048280e0a1d82074081c82070081982064081882060081502052081402044080f8203a080d82032080b8202a08098202208078201a08048200e081d81874061c81870061981864061881860061501852061401844060f8183a060d81832060b8182a06098182206078181a06048180e061d81474051c81470051981464051881460051501452051401444050f8143a050d81432050b8142a05098142205078141a05048140e051d81074041c81070041981064041881060041501052041401044040f8103a040d81032040b8102a04098102204078101a04048100e041d80c74031c80c70031980c64031880c60031500c52031400c44030f80c3a030d80c32030b80c2a030980c22030780c1a030480c0e031d80874021c80870021980864021880860021500852021400844020f8083a020d80832020b8082a02098082202078081a02048080e021d80474011c80470011980464011880460011500452011400444010f8043a010d80432010b8042a01098042201078041a01048040e011d80074001c80070001980064001880060001500052001400044000f8003a000d80032000b8002a00098002200078001a00048000e00, 256)
def s2Witnesses := unpackWitnesses s2StockWords []
def s2Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s2Tags := dagTraceTags s2Mask 256 (dagTagBases s2StockWords 0xffffffffffffffffffffff000000000000000000000000000000000000000000ffff000000000000000000ffffffffffffffffff0000000000000000000000000000ffffffffffff000000ffffff000000000000ffffffffffff0000000000000000ffffff000000000000000000ffffff000000ffffff000000ffffff000000 0xf000fff000fff000fff000fff000fff000fff000fff000fff000fff000fff0000ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0ef0e0ccd000ccd000ccd000ccd000ccd000ccd000ccd000ccd000ccd000ccd000ccd9aa9cc9aa9cc9aa9cc9aa9cc9aa9cc9aa9cc9aa9cc9aa9cc9aa9cc9aa9cc9aa94fffaa4fffaa4fffaa4fffaa4fffaa4fffaa4fffaa4fffaa4fffaa4fffaa4fff 256) 10 s2Data
def s2States := dagTrace s2Mask s2StockWords 10 s2Data
def s2MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s2Moves := dagMoves s2MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Autos : DagMovesOK s2Mask s2Goal 64 s2Moves := dagMovesOfCheck (by decide +kernel)
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 0 s2States s2Moves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool :=
  let s := rootState s2StockWords 10 token
  !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s ||
  dagRef 0 s2States s2Moves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 64 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 0 s2States s2Moves s2Links 0) s2StockWords 10 = true := s2RootBlock0
theorem s2Blocks : treeBlock 0 0 s2Check = true := rfl
theorem s2Known : Known s2Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 11 := by
  apply lowerDag _ _ _ _ s2Autos _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · simp only [s2Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
end PEqualNP.Outside.V_meta_130240__k11

open PEqualNP.Outside.V_meta_130240__k11 in
theorem PEqualNP.Outside.V_meta_130240__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361650321865399679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361650321865399679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  refine ⟨upper, ?_⟩
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xf0f0f8fb55555d7f
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s2Stock
  exact hcsLower (n := 6) raw goal 11 _ (by decide +kernel) (by decide +kernel) root t h
