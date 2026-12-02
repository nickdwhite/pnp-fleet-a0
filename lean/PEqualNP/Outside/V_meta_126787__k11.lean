import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126787__k11

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def target (x : Fin 6 → Bool) : Bool := (93827829625972 : ℕ).testBit (tableIndex x)

def wit : Circuit := ⟨[⟨.and,[4,5]⟩, ⟨.or,[5,1]⟩, ⟨.or,[7,2]⟩, ⟨.and,[0,4]⟩, ⟨.and,[7,0]⟩, ⟨.not,[6]⟩, ⟨.not,[10]⟩, ⟨.and,[12,8]⟩, ⟨.and,[3,9]⟩, ⟨.or,[14,13]⟩, ⟨.and,[15,11]⟩],16⟩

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
def sGoal : Nat := 0x5555fe747474
def s0Mask : Nat := 0xff00ff00
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 2, 4]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 6, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := (0x301f0787c161f0487c101f0c0781e1e05878121e04078301d07874161d04874101d0c0701e1c05870121c04070301b0786c161b0486c101b0c0681e1a05868121a0406830190786416190486410190c0381e0e05838120e04038300d07834160d04834100d0c0301e0c05830120c04030300a07828160a04828100a, 55)
def s0Witnesses := unpackWitnesses s0StockWords []
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xe38e38e38381 0x692c5620431d331420251008000f 6 3 12 3 1 4
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 13 0x496588263b314812c02201e i
def s0Tags := dagTraceTags s0Mask 55 (dagTagBases s0StockWords 0xffffffffe00001ffffe0003fff83ff003ff07c00ffc1f07c1f07c00 0x84210842108420842108421084218c6318c6318c639ce739ce739ce 55) 5 s0Data
def s0States := dagTrace s0Mask s0StockWords 5 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 64 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 7 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 5 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 7 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 7 s0States s0Moves s0Links 0) s0StockWords 5 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 7 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 7 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 6 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp [s0Cuts]
def s1Mask : Nat := 0x3300330033003300
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 2, 4, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 7, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : (Nat × Nat) := (0x7a2c1e0b0722c1c0b05a2c148b0302c048b0102c1e8a078281c8a07028168a052280c0a01228040a07a1d1e074721d1c0745a1d14874301d04874101d1e870781c1c870701c16870521c0c070121c040707a191e06472191c0645a191486430190486410191e834780d1c834700d16834520d0c034120d040347a0c1e030720c1c0305a0c14830300c04830100c, 63)
def s1Witnesses := unpackWitnesses s1StockWords []
def s1Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xf41e83d07a0f41e83d07a0f41e83d07a0f41e83d07a0f41e07b0f60ec1d83b0760ec1c8b42e61c45882c2d80a09402804e19c111610be2782e09c03616c0b141a801 0x2e0105c038998d1680c2892c46c4068c51600c9600856060a8c71480e2892c4ac5489880c98a160084f25899881298a18008480208e4b1131017314420545802103181f0283c03874060e9941c01c360506a4b0cb101832a2e62858020ac969492c26c564989c8b10906201e65638ca869938c31f1663628c54498a0802b0e04e1807c280d840130601e0802408040000f 11 5 12 6 1 6
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0xe74062c0335030a18e4c0727259192c7b103cc51e020c92c5310280a94c609028400e20ca0c03860282496098804654231410040a4b43258162b0b13858842c40132b099504c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def s1Tags := dagTraceTags s1Mask 63 (dagTagBases s1StockWords 0xffffc0000000000000007ffffff00003fe00ffffc01ffff80001ff007fffe00 0xfc7e3f1f8fc7e3f1e4f2793c9e4f27932190c86432190c856ab55aad56ab55a 63) 6 s1Data
def s1States := dagTrace s1Mask s1StockWords 6 s1Data
def s1MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s1Moves := dagMoves s1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Autos : DagMovesOK s1Mask s1Goal 64 s1Moves := dagMovesOfCheck (by decide +kernel)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 47 s1States s1Moves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1StockWords 6 token
  !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 47 s1States s1Moves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 16 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 47 s1States s1Moves s1Links 0) s1StockWords 6 = true := s1RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block16 : treeBlock 16 16 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block32 : treeBlock 32 15 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 47 s1Check = true := (@treeBlock_merge 0 16 31 _ s1Block0 (@treeBlock_merge 16 16 15 _ s1Block16 s1Block32))
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 7 := by
  apply lowerDag _ _ _ _ s1Autos _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · simp [s1Cuts]
def s2Mask : Nat := 0xf000f000f000f00
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 4, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 8, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : (Nat × Nat) := (0x1d8a8742a1c8a8702a158a8522a0c0a8162a048a8102a1d8a074281c8a07028158a052280c0a01628048a010281d86c741b1c86c701b1586c521b0c06c161b0486c101b1d868741a1c868701a15868521a0c068161a04868101a1d86474191c86470191586452190c06416190486410191d828740a1c828700a15828520a0c028160a04828100a, 60)
def s2Witnesses := unpackWitnesses s2StockWords []
def s2Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x19a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a033406680cd019a03330e641cc819887300e527ca039387260e4c0c9819303212e401c7c38e8b1d063a0c7418d8b1916301c6018a8f1316260c34d858b0725fe8bfc17f82fc1df61be837d02f90df20bd877a0aee35da1bb037602eb0dd60ba077402e805ce1b9457282e505c81b8c36da2da0da48b443678acf059c1b1cf628abf357c1af815f02be057c0af815f02bd0d781af015d86b915720ae415b8ab60d6a1ad035986b20d640ac435806af0d5e0ab45531ea6054c0a9435206a405461a8835086a00d400a7c34f069c152c6a5814a0a94051c6a38144968905101a2014402832d060a0c1408a7f14fc19f053a22730ce229c0338026e14d829a85340a670cca2990332026404c61970f2e025b0caa694c5290652049c49343258a4a0c90291c323824514881904720063e147a18f031e023a147218e411c82323c6218c411882300c5e18bc1160e2c045428a811486280c4e18945118a1d3438186470b8a1134201824f048209040e28182ff21fc13f617ec0f9a1f303e607cc0f981f20be407c80f885f00be007c00f785ed13d627a44f389e513c6278c0f105e10bc017610ec01d70bac174c6e981d303a417442e51dc8138467080df8dbf037266e40d999b3036606c82d901ac335616a82d409a8035006a00d195a11336661e8b8d963729d54f6293d917820743dd87534db7998f2dac51cc92890311c6030c04da082c0b680bd801b0001 0x764c91b56346dd8d1d10346da4b1c06204bcc511402a6dc0a5d8012674021d7318758071d56306fe4b12e620650c51d401e64c021d36247480a1d163465006174028740071cd628728ca1c801c6bd8d1cf018738031b393472c041cd92c4518a9cc620718c515f01d4b4021ae03472c0416e62457cca171018578041ca92c725881c832a620c69c53146c40a9c701e65c021ad6347198a1c53286b0ca1c401c70c0d15d31c7080d1c101c6aa4d1c00246564b15c6294ad881163146fc095150086a58a1be0286f40d15b6286f00d1bb0286dc061a631c6e80716501c66c0a19892c6c1895ab6204a8c519d02a6e40a5b8012450021940306624b1aa620560ca5293146dc099b60256d4069140086d00c1b33246c8041b10106c24b1ad6206bcc51560295c0065ae0124a0021ad6246b00a1ab92c6a98815532949cc51a901d450021a83306500611231c69c0c1a5334698ca1a66306958916401c688c71a131c67c0419e010450cd1a401068c0311231c51c041a292c685881a031467c0a99e01e51c0499c00866c0a19d01c670c719b3284500719a9305500711201c64ccd19900c6564b124620640c79163146600351300865cc719601c6564b123620648ca98f31e454c51130086524b193620648c5183029488021919306424b18f62060cca9173144640218e0286340618b9305618d186334630c717201c62e4b18a620614ca98931e610c518801e53c04541008558cd15563461c0c18632453a4d1853246118c183034600cd17a3285e4ca1820105f80717d3286040417c01c5ec0718092c5fd8817e32a5f4c517c02a534045400085ec0a17a92c5e58811432a5e0c51120114fc021770245d80614c31c5d18a1733345d4ca17202852cc71746305280414931c5cd8914803458c041726305200d16c3285c18d1713285b80a16b3285c18916a0345bc041680105b98c16a3345b40716c92c5ad8816a32a5a4c516801e4480453e00859c06166630594c716431c5880a16301c538cd165330590c914701055004163324588c61586345840615c92c54d8814c32a4f4c51600194480214a01c558cd15f31c578071493285740315c92c5558a9526204f0c515b00d4480215a6305664b15862055cc9956319554c51480124ec0214602851c0415401054e4b152620514c79213145440a9300125400451200853d8c14e3345340a14c92c52d8814a32a524c514802a51c0654600d51402130010450cd14402845c0613d6284d4c913c6284d0c913b33450c0c11901c508031416304eccd1403284fcc713e31c4c4031170184f64b13c6204ecca9213144d80793100e4cc035120084e8cc13901c4e24c1373244d80413131c4600713592c4d1881333144c80a9120124c4045300084a58d12f0184ae4b124620470c65163144b8065110084a0cd12d31c4b00712b92c49d8a92362046cc65153144440212a92c4a58812831949cc5126025450021250104924b12362044cc512202a48403911008480cc11f01c47a4c11d3244724b11b62045cc511a02a4640211831c45c0611692c4558811432a44cc5112011444020ff9353f24c4e992c3618d8df63535d8d0cd6312a188098335238cc45d31d0b0c511002a43c0990e01e4340690c01942c0610a012424038f292d3a24b0c662b2fd89cb462129d8808132b1dcc9c6a31f170c744b31b100c542b3144200ad0702741807d0501b4100650301340803d0100905c02100c383fe4b0fb6263e9894f1620314cd4fe331350ca8a63142000d4fd0311f40745b0110a8020fcc383ee4d8fa9353c24b0f962034ccd8dd335348cd0f831e3dcc74f631c2e4c64a53142500d4760253d4078f401d3cc0706f019168044290083cb0e0f19363c24c8d16363098a4be6252918807c3291d4c945931d0a0c50ef0363b80c8ed01e3b0068eb0123a8038e992d3a24b0dc62b3418a8cc6272cd884a362024ccac8d3271a4c7c5831d128c6c3f31509cc50e702b39809ce501f39006ce301338803ce100905c020e0c3837e4b0c56353798c4dd625371880cb326328c94c131e2f4c68b23141a00d4db03118c0444900d098020da92d3664b0d862135d880d632b354c9cd431f34cc6cd2319344c54d031433c0ac5602933809c9001f23006c7b0131d003c3e009094020cdc383324b0cb6363298d4b1620324ca8b9326320c506201d31c0444400d090020c6c383164d8c493230e4b0c2620304cd8bc31a2ecc64b03141980a4c0025184044230082ff0e0be92c2f58d8bc62a2ed8a4af6202e8cd8b93322e0c506001d2dc048b60112d40404200d088020b4c382ce4b0b26362c58c8b062a2bd8985f31d120c64213142b80d8ad0322b00a8ab0262a8048a900e2a24b4a792c2998aca5627291884a362023ccac8b3271e4c7c7331b0f4c54203142880aca102a28009c9f01f27806c9d0132700489b00f268024170082670e09892c2018d4976322598c49563025189493620248cd868335158cd091331240ca88f314228098890251e0078500110f00208ec382364b08c63622d8808a336224cd44f31d0ecc508802a21c0a4860281bc0988501e2100748301c110068820082070e0809361fe4c87e92c1f58d87c6201eccd8663291e8c94793141e00d87201a1c40645e0121380444d0100e802077c381da4c87592c1d18d8736201c8ca871329130c74393141c00d86f0321b80786d01d1b00704201a1ac0206ac381a64b06863619d8c86662a1958986462018ccd862332184ca86032617cc505e02a11c0384600d0e00205d92d1724b05b62b16989c596211618805732b158ca855327150c7c5331b148c54513141400ac4f02713807c4d01e13006c370090d80204bc3812a4b0496361218804731e118c74353141140d84403210c0a84202610402040c380fe4b03e6360f58803c3360eccc83a32a0e4c983831e0dcc743631c0d4c68340360cc0c83202a0c40983001e0bc0682e0190b40602c92d0ae4b02a62b0a589c2862109d8802632b094ca82432708cc7c2231b084c542031407c0ac1e02707407c1c01b06c04c1a00f0640341800905c0201692d0564b01462b04d89c126210458801032b03cca80e327034c7c0c31b02cc540a3140240ac0802701c07c0601b01404c0401100c03c020090040200000f 15 5 12 9 1 6
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 9 21 0xc92220250c3188580e4298c21203d056248201440d8d204038fe0187d0063ea4b1eec40f70107b4963d1881e8654f401e7a3143c4ca1e2038ef0347681a3ac071d6048ea0257481439c0d1ca068e30287180e37c0a5b4024da0266c012b60069b0060d73246b008358041a9258d33146980934d891a4050d292c68b10344075a2660d00306331830989184020ba00c5cc962d98816c628b602a5b00f2d807164638b032857c982b40315201aa831c5300e29a4b149258a26205118a28a4c1412589d6204e814268061346389792c4b310258c792c03c960304a19224cc9122c60900344800823804119258876204399521cc510e0548702842c9621188108628840244180c20cca100c607e6243e3181e4ca0eec48750103a3181c4070e12586d620369951b4c50da03c6d018363181a4cc0c8648623242f98c17c060bc0325d31c2d80e16c030b52585900d2cb181624b0aec40573262b98c95cc50ae0205392c293101480a8a4022526302899a1440a0a12584e62027195138c509c0544e019270069380209c050450301f8060f98c07a6503c31c1e18e0ea4b06ec403732a1b9980d40706926033324198080ce4b05cc402e314170150b80445c0102e0181680c8b0c70540382a92c144960998804c6322631413012898040472582162010815084038426602001c0fc98078c903d2581a6200d01506802034638190180cc9606188030654183140c00886002030054170260b80f05c0682e032170180b80905c0382e056160270b00f85806c2c032160130b0078580242d8701592c0a9988540c42b870149360a49a8518802863c1431d0a18e0500782803a1401c0a61c04e4d827264130360981904c07826034130120980704e4b4252581202b0901384807c240361201309007848024258701192c08b1884589422c401103108c968424b020c421062008195840c9c2063e1031b0818c840c54206281002b080138430e01f2580f63607b1a83cca81e6280f01107e1c03a4d81d2640e92c07310038cd81c04a0ec3806c960358d81ac540d6290699b034cc81a6280d012068088340401b8700c92c0631b0318c818c540c6260601b0300c8180540c026060090300381925a0b92c05b1582d89c16c420b6200581582c0a81604e0b01f0580d82c04c160240b00f0580482f0e0152580a632053188298c014c4a0a6200519b028cc4146540a3140561c0264b012c6c096200499b024cd41205409029048140240781203a0901c048040270e01126c08932044960218d810c400833604192820c501006c08c3803c9901e4b00ec6c076200399501cca40e06c070320380f01c0740e0380700803e1c01a4b00cc6c06632033150198980cc400633603199018ca80c64c063140301501a4b40b2580562b02b138158840ac400532b02995014c9c0a63e0531b0298a814c500a056050270280f8140780a03605c38024960118d808c400431e0218e8100d8080640402a02013010020098700392c01b1b00d8800666c033320199500cc980663c0331d0198e00cc680606c030320181500c0980603c0301a0180c80c0600725a0292c0131580989c04c420262001195808ca80464e0231f0118d808c54046280202b0101380807c0403602013010078080340401202008014968064b002c560162700b10805880026560132a00993804c7c02636013150098a0040ac0204e0101f0080d80404c020220100f008048040200201e00 i
def s2Tags := dagTraceTags s2Mask 60 (dagTagBases s2StockWords 0xfffff000000000000000fffffffc00ffc00fffff003ff00000ffc00ffc00 0xfc3f0fc3f0fc3f0f23c8f23c8f23c8c9324c9324c9324adab6adab6adab6 60) 7 s2Data
def s2States := dagTrace s2Mask s2StockWords 7 s2Data
def s2MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s2Moves := dagMoves s2MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Autos : DagMovesOK s2Mask s2Goal 64 s2Moves := dagMovesOfCheck (by decide +kernel)
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 474 s2States s2Moves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool :=
  let s := rootState s2StockWords 7 token
  !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s ||
  dagRef 474 s2States s2Moves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 16 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 474 s2States s2Moves s2Links 0) s2StockWords 7 = true := s2RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block16 : treeBlock 16 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block32 : treeBlock 32 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block48 : treeBlock 48 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block64 : treeBlock 64 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block80 : treeBlock 80 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block96 : treeBlock 96 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block112 : treeBlock 112 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block128 : treeBlock 128 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block144 : treeBlock 144 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block160 : treeBlock 160 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block176 : treeBlock 176 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block192 : treeBlock 192 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block208 : treeBlock 208 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block224 : treeBlock 224 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block240 : treeBlock 240 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block256 : treeBlock 256 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block272 : treeBlock 272 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block288 : treeBlock 288 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block304 : treeBlock 304 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block320 : treeBlock 320 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block336 : treeBlock 336 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block352 : treeBlock 352 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block368 : treeBlock 368 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block384 : treeBlock 384 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block400 : treeBlock 400 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block416 : treeBlock 416 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block432 : treeBlock 432 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block448 : treeBlock 448 16 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block464 : treeBlock 464 10 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 474 s2Check = true := (@treeBlock_merge 0 240 234 _ (@treeBlock_merge 0 112 128 _ (@treeBlock_merge 0 48 64 _ (@treeBlock_merge 0 16 32 _ s2Block0 (@treeBlock_merge 16 16 16 _ s2Block16 s2Block32)) (@treeBlock_merge 48 32 32 _ (@treeBlock_merge 48 16 16 _ s2Block48 s2Block64) (@treeBlock_merge 80 16 16 _ s2Block80 s2Block96))) (@treeBlock_merge 112 64 64 _ (@treeBlock_merge 112 32 32 _ (@treeBlock_merge 112 16 16 _ s2Block112 s2Block128) (@treeBlock_merge 144 16 16 _ s2Block144 s2Block160)) (@treeBlock_merge 176 32 32 _ (@treeBlock_merge 176 16 16 _ s2Block176 s2Block192) (@treeBlock_merge 208 16 16 _ s2Block208 s2Block224)))) (@treeBlock_merge 240 112 122 _ (@treeBlock_merge 240 48 64 _ (@treeBlock_merge 240 16 32 _ s2Block240 (@treeBlock_merge 256 16 16 _ s2Block256 s2Block272)) (@treeBlock_merge 288 32 32 _ (@treeBlock_merge 288 16 16 _ s2Block288 s2Block304) (@treeBlock_merge 320 16 16 _ s2Block320 s2Block336))) (@treeBlock_merge 352 64 58 _ (@treeBlock_merge 352 32 32 _ (@treeBlock_merge 352 16 16 _ s2Block352 s2Block368) (@treeBlock_merge 384 16 16 _ s2Block384 s2Block400)) (@treeBlock_merge 416 32 26 _ (@treeBlock_merge 416 16 16 _ s2Block416 s2Block432) (@treeBlock_merge 448 16 10 _ s2Block448 s2Block464)))))
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 8 := by
  apply lowerDag _ _ _ _ s2Autos _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · simp [s2Cuts]
def s3Mask : Nat := 0xff00ff00ff00ff00
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 2, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 10, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s1Fact, s0Fact]
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : (Nat × Nat) := (0x178705a1c15870521c0c0701e1c05870121c040707e1b1f06c7a1b1e06c761b1d06c721b1c06c5e1b1686c561b1486c301b0786c161b0486c101b1f8687c1a1e868781a1d868741a1c868701a178685a1a15868521a0c0681e1a05868121a040687e191f0647a191e06476191d06472191c0645e191686456191486430190786416190486410191f8387c0e1e838780e1d838740e1c838700e178385a0e15838520e0c0381e0e05838120e040387e0d1f0347a0d1e034760d1d034720d1c0345e0d16834560d14834300d07834160d04834100d1f8307c0c1e830780c1d830740c1c830700c178305a0c15830520c0c0301e0c05830120c040307e0a1f0287a0a1e028760a1d028720a1c0285e0a16828560a14828300a07828160a04828100a, 128)
def s3Witnesses := unpackWitnesses s3StockWords []
def s3Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x55740aae8155d02aba055740aae8155d02aba055740aae8155d02aba055740aae8155d02aba055740aae8155d02aba055740aae8155d02aba055740aae8155d02aba055740aae8155d02aba055740aae8155d02aba055740aae8155d02aba055740aae8155d02aba055740aae8155d02aba055740aae8155d02aba055701aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155c02ab8055700aae0155b06ab60556c0aad8155b02ab60556c0aad8155b02ab60556c0aad8155a06ab20d5601aab8355702aae0555c0aab0355602aaa0d5540aaa8155502aa80d5500aaa0155402aa8055500aaa0155402aa60d54c0aa98155206aa4055441aa88155102aa2055440aa88155006a9e0d53c0aa78154f02a9e0553c0aa78154f02a9e0553c0aa78154f02a9e055381aa70154e02a9c055380aa70154e02a9a0d5301aa58354b02a96055107aa20154306a86055081aa08354102a82055040aa00354002a7e0d4fc0a9f8153e06a7c054f80a9f0153e02a7c054f80a9f0153e02a7c054f80a9f0153e02a7c054f80a9f0153e02a7c054f80a9f0153d06a7a054f01a9e0153b06a76054e81a9c8353806a6e0d4dc0a9b8153702a6e054dc0a9b8153606a6c054d80a9a8353406a660d4c81a988353102a600d4c00a980153002a60054c00a980153002a60054c00a980153002a60054c00a980153002a60054c00a980153002a60054c00a980152f06a5e054bc0a978152f02a5e054bc0a978152f02a5e054bc0a978152f02a5e054bc0a978152f02a5e054bc0a978152f02a5e054bc0a978152f02a5e054b81a970152e02a5c054b80a970152e02a5c054b80a968352d02a580d4b00a958352b02a56054ac0a958152b02a56054ac0a940752802a50054a00a940152802a50054a00a940152706a4e0549c0a938152702a4e054981a930152506a4a054901a918352302a460547c4a8f0351d06a3a054740a8e8151c06a360d46c0a8d0351a02a34054680a8d0151a02a34054641a8c8151902a263544c0a898151302a260544c0a898151302a26054481a890151202a24054480a890151202a220d4440a888151102a22054440a888151102a22054440a888151102a200d4400a880151002a20054400a880151002a1e0d4381a870150d06a1a054340a868150d02a1a054340a868150d02a1a054340a868150d02a1a054340a868150d02a1a054340a868150d02a1a054340a868150d02a1a054340a868150d02a1a054301a860150c02a18054300a860150c02a18054300a860150c02a18054300a860150c02a18054300a860150c02a18054300a860150c02a18054300a860150b06a160542c0a858150b02a160542c0a850350906a100d4200a840150802a10054200a840150802a10054200a840150802a10054200a840150706a0c0d4180a830150602a0c054180a830150602a0c054180a830150602a0c054102a820150402a060d4081a808350102a02054001a800150002a00054000a800150002a00054000a800150002a00054000a8001500029fe0d3fc0a7f034fe029fc053f80a7e834fd029fa053f40a7e814fd029fa053f40a7e814fd029f80d3f00a7e014fc029f8053f00a7e014fc029f8053ec1a7d814fb029f6053ec0a7d814fb029f6053ec0a7d814fb029f6053ec0a7d814fb029f6053ec0a7d814fb029f6053ec0a7d814fb029f6053e81a7c834f60e9ea0d3d01a79834f3029e6053cc0a79814f10a9e2053c40a78814f1029e2053c40a78814f1029e2053c40a78814f1029e2053c40a78814f1029e2053c40a78814f1029e2053c40a78814f1029e2053c40a78814f1029e2053c40a78814f1029e2053c40a78034f0029e0053c00a78014f0029de0d3bc0a77814ee069dc053b80a77014ee029dc053b80a77014ee029dc053b80a77014ee029dc053b80a77014ee029da0d3b40a76814ed029da053b01a75834eb029d6053ac0a75814ea069d4053a80a75014ea029d4053a80a75014ea029d4053a80a75014ea029d4053a80a75014ea029d4053a80a75014ea029d4053a80a75014e9069d2053a40a74814e9029d2053a01a74014e7069ce0539c0a73814e7029ce053981a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e6029cc053980a73014e5069ca053901a72014e4029c8053900a72014e4029c8053900a72014e3069c60538c0a71814e3029c60538c0a71814e3029c60538c0a71814e2069c4053841a70814e1029c2053801a70014e0029c0053800a70014e0029c0053800a70014e0029c0053800a70014e0029c0053800a70014e0029c0053800a70014e0029c0053800a70014e0029c0053800a70014e0029c0053800a70014e0029be0d37c0a6f814df029bc0d3780a6f014de029bc053780a6f014de029bc053741a6e814dc069b60d3642a6b854ce26998153282a60934c1029800d3000a5e094bc029760d2ec0a5d034ba02970152dc1a5a854af1a95c0d2b02a55834a90a94a252901a52014a402948052900a52014a20a944052880a51014a2029420d2744a4d854980e92e0d24c4a490349202924052480a490149106922052440a480349002920052382a470148d0691a052340a468148a0e9120d2240a4481489029100d2200a44014870690e052181a4283481128fe151ec4a3d0347a028f4051e80a3c05478028ee0d1dc0a3b814750a8ea051d40a3a03473068e6051c42a3881470068e0051b04a360146a0a8d20d1a40a3403467068ca1518c2a31814610a8c00d17c1a2f03456228aa0d1501a249744902892051201a23054460288c051180a220544402888051100a2183443028860510c0a218143f128781d0f00a1e0143b06876050ec0a1d8143a068720d0e01a1b0543602868150d00a1a014320a8620d0bc2a178142c0e844550841a100341f0683e0507c0a0f8141f0283e0507c0a0f8141f0283e050781a0f0141e0283a0d0701a0c874180682e0d0542a098541206820150286a04054060a80a0cff879fe833fc067f414fe419fc813f70a7ec0cfd809fa833f30a7e604fc429f8033f0027dc14fb809f6833ec067d60cfac09f5813ea067d404fa419f4813e60e7ca0cf9019f1053e1067be14f7429ee813db0a7b214f5059e9833d2067a20cf4409e7853cf0279c0cf3809e6833cc0678a3cf0839e0833be0e77a0cee839d7973ad0a7541cea419d3853a60674814e6c99cc853980671a5ce3019c60138b0671214e1c29c1893810a6fe14df429be0337a0a6ee1cddc09bb03371166e204dbc29b70336e026d22cda409b385366066c424d7c39af8135c0e6b60cd5469aa03353066a40cd2499a4813431a6744cce4199b853360665854cac1995033231e63e24c60798b053160262c04c4c3989813100e62004c3c19870330c0a6160cc1c4983033060260814c0c198085301025f82cbc4b978032ef065dc0cbb02975832ea065d014b943971852e2065b054b5c196a852d5025a614b4c09660f2cb0659214b201963832c50a58614b08195f872b72256c0cad4195a032b20a56404ac80958832b00655e0cab81957012ad0655614aac0955812aa065520caa01953052a5065480ca8c1951812a10a5400ca78294f0129c0a53804a68294d01299065300ca60094c01297065281ca4439470728b0e50c2ca10293e8f27c064f4149e029390d272024e20c9c409368926d024da049b019360126b064d2149a0193401264124be2c974292c0b257064ac0c948492883251024a00c94009280124d0e4941c9241923852470248e0491c0923812460648a0c9044920812400647c148dc79190b2310645c1c8b41916032290e4500c8a00913832270244c0c898091301225064480c890091183222064401487c190f0321d0643a0486c290c8521806430048408908012100241e0c83429068120b0a412148201903832070240c0c80c38ff891fe063f4247e418fa891f4063da3c7b018f5831ea063d4047a418f4811e21e3b44476418eb851d7023a23473448e2911c1123820470018df051b42a364146c028d2971a1123324465c28c69518b0a3160461078c2011810e302045e878bc0516f262de045b818b40d1660a2bc4457808ae831522e2a40454808a68b14c062960c52818a5011490628e1451c08a3811470228e0451c08a3811470228e0451818a3011460228c0451808a205143062860450038a0011400227e0c4fc089e0713a0a26e1c4dc089b811350a26a044d4089a811330a262144c408980313002260044c008970512c0a258044ac18958112b022501c49c1893811260624c0449808930111f1e23e04478188f0111e0223c04478088e8311d022380c470088e0111c0223414468088c0510f2621a1442c2881131000a1f4343d84877110e42a1c414364986c810d31a1a2143440868810ce0e19a0c3340866030cb061940c3280865010ca021863c30c0861030c106182042fc285c0f0b70616e042dc085b810b40e164142c41858030b00215c1429c7853030a40a1441427c384f0309c0a1360c26c084c0708f2611c0c23418468108c061160c2242843850860610a0c21408420307e1a0fa0c1f0183e0107c020f21c1d83839870700e0d8241b0083505069060d2041a4083481069020d2041a40833850650a0ca041940831070600a0b824168282c05058020a8241500829830530209e2413818270104b0e0921411c282303046020842410418200303b16076040e0381b050350605e340b818160502a0a0501409c1813810270204e0409c0813810260604c040980813010260204c0409028120102306046040842810810210204204084080f8501f0203e0407c080f8101f0203c0c070280e0101c0203804070080d8301b020340c068080d010190603204064080c030150e02a0404c2809810100e0200404008078300f0201e0403818068300d02016140203804010080200e0c01c0803810070200e04018180301005060080c00828010100202004040080801010020200404008080101002020040400808010100202000140000800010000200004000080001000020000400007ff04ffc09ff413fe027fb04ff409fe803fb867f604fea09fd403fa807f404fe609fca0bf8c27f102fe105fbe13f7817ed08fd905fac1bf5027e904fd009f923bf1c27e188fc109f782bedc57db02fb409f621bebc27d684fab09f4e23e9817d300fa601f4a0be8c27d102fa105f3e13e7427cd84f9909f2c1be5027c904f9009f1c13e3027c582f8b01f140be2807c500f8a01f1403e2807c404f8705f0e03e1427c184f8109ef633de817bc04f7609eea0bdcc27b884f6e0ded813da827b500f6809ece0bd9c07b302f6409ec60bd8037af82f5e05eba0bd6c27ad80f5a05eb403d6027ab82f540de9843d2c17a388f4509e7a43cf0179992f3205e6403ca8879308f1b2de340bc68078a0cf1305e201bc40078392f0701e0e03c1c078284f0309e0213bf4477e80ef521de80bbc0477410ee609dca0bb88377082ee005dbc13b78076e82edc05db803b64376c02ed801da043b3437638cec605d8423b00275c8eeb121d5a23a8ca75102e9829d2e0ba44674802e8d0dd1a03a10974104e8105d000b9f8273f00e7c09cf60b9e4273c02e7705cec0b9d4173a80e7501cea039d4073a80e7405ce8039c4373880e7005ce0039bc173780e6f01cde039bc073780e6f01cde039b8173700e6e01cda0b9b4073680e6c05cd60b9ac073388e5f21cbc0b974172e80e5d01cba03974072e80e5d01cba03974072e80e5a0dcae1b954272906e4e11c9813910872182e4109c8203904072080e4005c8003900072000e4001c7e0b8f8171f00e3d05c7a038f0171e00e3c01c70238dc171b02e3601c6a0b8d0171a00e3305c640b8c4171802e2821c4e0b89c071380e2701c4e0389c071380e2701c4e0389c071302e2505c480b890071182e2109c3e1387c070b90e1701c2c0b854170a80e1501c280b850070a00e1305c2213844070880e1101c1e1383c070780e0f01c1e0383c070780e0f01c1e0383c070780e0f01c1c0b838070700e0d05c1613828170500e0a01c1013820070304e0601c0a0b80c270102e0105bfc1b7f806fe82dfc05bf60b7e816fc04df609bec037d416fa80df501bea037d406fa80df501be80b7d006f886de825bce0b79816f282de405bc60b78c06f180de301bc60378c06f006ddd0dbb61376c06ec06dd411ba41373c36e780dcf01b9e0373c06e780dcf01b9e0373c06e702dce01b9c0373806e700dce01b9c0373026e504dc809b8c1370c36e084dc005b7a1b6ec26d990db109b5e136a076d400da801b50036a006d382da701b4a1369406d202da401b480369006d200da401b480368c16d180da301b460368c06d180da301b440b68026d000da001b400368006cf04d9e01b3c0367416ce02d9c01b360b66426cc80d9709b2e0365c06cb80d9701b2e0365c06cb80d9701b2e0365816cb00d9601b2c0365416ca80d9501b2a0365406ca80d9405b260b64816c882d9005b200363c16c390d8605b0c0361416c202d8401b060b60816c100d8201b040360806bf08d7c09af21b5e406bb06d7601aec035c846b882d7101ae2035c406b784d6c0dad60b5a426b480d6901ad2035a406b288d620dac40358026b000d6001ab62b56c06ad80d5a05ab20b55c26aa84d5405aa41354806a900d5105aa00b53046a408d4609a881351006a008d3e09a722b4c8769786d2e05a5a0b4b0169504d2905a500b49c169302d2601a461b478568e82d1911a300b44c568980d0e15a1a0b434068584d0b01a0a333f4867a90cf5019e80b3c8267804cf0019dc133b8067604ce90d9d2033a4067402ce8019d0033a0067382ce7019ca1338c267102ce2019c403378466e04cd90d9b203364066c80cd8059b003360066b82cd5099aa03350166a00cd4019a803350066a00cd3059a60334c066980cd3019a40b348066882cd00599e0b338166682ccd019980b310866182cb6359565b288964e0cc93259240b210e63c96c77098ec0b1c8462fa6c59198947b100a6199ac243d8325b04c660398c05097f262fcc65f398be40d7ae6af4c45e902bca2178e1aee4e5db06ba64173852e44b5c19cb7a256e63ad9cc5ac9cb4b396709aca4f58d9cb084d5fa5abad256ba8ac9395708aaa8e55404a9d2d52262a3445438ca783d4e8229ac953094a533948e628f4a51c88a341544c7285cf5041e9fa393d48275d34e6949bf393589a67104c230972492c48254514a60a944212821a4d0d4978a92d0924652488148e0c91a0922052408e478248ee091d22a368f4669a8bc4515882280c4472487a510d67a16d0429908463506c820990408aa7f864fb6e9f30f3df9a7b720f5c49e9493cf0e79428f1259de8f3bb8676740eb469d6413aa8874834e66a9c85238e0a71618e1071becd37c846f414dd061b8c5369a06c82cd8821aec935a8c6ab28d4a31a7c634a1668a28cf6799c4a3321a65c20c9e6993813229263c24c74118a123128661738c26218403300205ed4cbcc3975512ea805d20cb84816e0a2da865a738b481967862c81c58d0cb0a415e0d2b98a56244a9e9951892992852f0ca3a91448b287085071ca0a113d8f275184e31c99ca9324525c224a06093a19240d2409e46a5c8cc211551228884492088a210fc621c0e42f2484469080220a184101081e0902072018a3f3407e408fa0a1eb243c64078a08f0831e0823b53076610eb461d09839b1872838e3081bf1c36c486c840d5101a70c33b4c66250cb831901c31b1462448c3c317fa02fa145d090b9c116e942db085a058b304164862b94056c18aa0e1530429c2852450a1cb13d9826f304c270948f11f28230384408085c9100ac1f62c3d46078880ea1c1c83037e486b910d09a188642ea98559f0a2a212f5822ad040d2075320d35c18c682adb04da007d780bb001119012be01444002980001 0xa3100c51a98e29158d143e668a43334524994292c091494050a4901852099a29018d1490050a4801c512814291ccc148c660a45330522018291a4b148ac40a4432652098ca900c5143e052a4300852100e29040c1480660a3602851d81828f809147a048a3f01051219228f8cc147a668a3d32451180c28f00c1464c50a3131c51898e28c0c7145ec50a2333451dc9a28e8ca1472668a3763451b31428ed88143a628a3a00851d81228e8071470668a3901c51b19428e24b146ec40a3631450e00428d40c146ac60a3401051001228cc061464660a3292c517b10288cca945c628a3101151800428bccc1446060a2e33051680828800c1458030a2b03451498e28a8091454668a2a32451481828a58c1450650a2001051418e28a009144e638a270245100122898c7144c048a25334512b122890c91448c68a2462451101a288c041446048a2333451119a2884071440020a2131c5110122888cd1440638a2103051098e28800c143c638a1f02450f99a28780c1438050a1d03050eb1a2870ca143a030a1c02849899424c18d125e638823028411014286ccd143065083d03450c80e286f0e141525887363650d310267ccd925c63a89c3144128151ce402125cc5092d32841e01a28640a1431870a0992c4f331b1d30cd942e63aa163144120152500038e70010a15034504496226d880dda628a1401e509b1824ad8a1254c50a1202850831a281e4b0dd8628a1192c5083102318c7540c628a0e019375804283d8c141cc68a0d01c40319821f64c0dfe050a0592c49498ea268c51418052a0b63050519a2824ca132c668a0892c494314a265880dd4628928934493b14281e4b140cc546e931450080628164b124c63a89831450081326518d1408038a0404050199a1d38ca140467899064050099a20800d131e6686e792c4c64a027f00413fa050a0092c491b14a255880dcc62892393449131a27fd8a53fcc406e53144fe81aa084061314c689fc33c41080826258d10420789fb03448f9a027e80d13f20389f80404f1c962700cd8ed40226e40084fb82027d80a13ea0689f403c43982027c98a13d86509f16284f599427b8c713d00389f300c4f680822f4d013e58709f192c45eb1aa7c18a93dec409ee3354f298a1b8c0213da0208046244f661c27ae4b13d4c4a9e96204f419aa79cca93ac6349e43144ef81aa59c0a91280109e701c43982027980713cac509e43284b1994258a4d91272586e16204f181524624d51252586e06204b031427880d123e0389e103c49d98e278007117a6389df01c4ef01a27740a13b52789d993c4ee01e21cd9013b663881d01c4ed61c27664b0fb4c6a9d86204ea19aa57cca93ae63c8913144eb00f1cdc0210e78789d503c4ea31823e8c711f2c508f86284e9c9e27099011ea6389d303c47a1942704d011e60209d19344e599a274803139c6389cd01c4e8e1c27424d939f2589c862049c18f1b7802139c6389cc01c4e698e2730070ebd2609cbc384e549627258d8ec4c4c9c76204df99b24dc0793920508f26284e449a271ccd11e2c508f06284e301423bcc711dd268918c40476c9a23b24d138a0688eb6284e201a27000713860789c203c4e080e270007137e0389be64046f18e26f40f137cc6075331c4dec9e2374c711b86388db9344de19a236a4d13766688d831c3dc018209d8a104c0389bcc384ddc9626e98d9372c4073500846b3142618d013700689856404db81a26d810136a08098394044ee1c26ba4c931925898163640d1949b6cc5132c01097d64049c81a26d004136467897b6344d899e24e80f12f26689786403a602026cc0713658709b192c4d6b192671895332c4097e3364bb99a2598ca8f1a06a9b00114d780426ad8a134a6509aa6284d219426b80c135a0789a731c4d080e26b00313366609a60104d5e1c26aa4b12cac549a96254d4310269ccd533664a99831436c8042668cc134c0207576244d2e1c26924b1346c4a9a26204d099aa680ca933464a95831a4cb98a25d80d92c80549960344d000e1d3010133e0389746404cf01426570e10006626d73144ce814a5cccd133807899b3284cd01426570f132468098c0304b931a2664cf1330c509973284c881a26580a132b87097163636b18a26500a532001c9706404c980e258cca13258709916324b799b205c074daa0109909304c781a25b650112d87096193636a3102634cd512d87096c936369b1025ae50131666898e0284b031426370e131925896a63636918a262c0c931402498a0344c481a26200a130925897c6354bab12a5b98812a66626d1314470815261c0a51be05098392c4ba312a5b5880da062898601e4c280726130e130725897b6294b63102548c94d9e62898203247b018260406930007897a6344bf80825f80f12fb87097c92c4bdb1025e8c992e66329723144bc81925e00c52ee0606ce0084bb00822f25012eb87097492c4b9b14a5c58812a204a7ff01936680425c98d12e2c489700304b781425bb0e12db25896c6204a81929b30c512d604a96a01d4b499e253c0912d187096262036598a25a30e12c2c406ca3144b380825980f12ca6809640104b1814258b0e12c32586c93144b000ea57ccf0ea806895e0284ae49e256e4f0eb00789579303a63202574c7102805081501c4ae61c256e4b0f24c6a9576254ad3102554cd92a865495931e4a70192560078e6601074cc3c4abc9e25580f12aa66094d0244aa198252cca12a528094a3284a8b201ff8cc12920389509404a41942534cd12a787095292c4a8b12a54188129e66c86432a3fe98d1cc8c5129803c9450084a382025398f129a66894c3403fd812252f0e12952589496254a4310251cca928c6287310084a2b2024e99011aac508d393446898e23418a12880208cf6284a119e2338c7119ac509430283a900e250b0e127d25893c6363fd99b2330c7128203a94001149f804232cc7118c6688ca93449c99a2324c71190c508c731c46319a23140411892688c362849f19e22f990127a07893b32845e19a24f00f1176c808b964049db1e22f99012740608c632845e19a1fec0f1176c8093903449c18e24dc071172c808bc6343a818e22ae4d126c66874f32845549a24d4cd0e9c6508a964049a0201d34071152c8074c04049900e21de4f1268c8074c34045398e1ee00f0eecc5077501c49b61c24d64b1268c6c93362049919b204c0a8e5c0108a562847c32024c40712392808f7640492c9623d98d11a8c546c531448e01aa42c021260050924c3846949b1b118811fe0108cf64049781e24b80a125a0388c734049649624a188118c63c6c3008495c96249d88120862892a0253610041fae4c0ff004892992c42d31324998812066288c501e4624a0230d9012512688f1640493b1a2498cd11de6688c263448c62023b650124a060901c3836031024900c51d6c68923034491014248407123804891362846019a2304ca12400508a302848481a247c07120b87091992c45fb151afcc5121606c91e03548e80ea4170e12312588be62a35f18a24700c92360788ba32845e98e24680711786808b962848ce1c24624b0d7a62891763c474b202458cd122a07891401c489c9e22880a116ec80910328487994243407121803889e6404891a022d58d12220188b403448861c243e4b121cc4090d3364861952428c511d006c8b802a48481a239d9012160508b363448519424258d11cc6688b232848400e241c0711c92808ff34048300624070e116326c6bb620482806a2c19011c6c8090462848199424080a115d268901c3847149b1ae98811fc66c8e063448061c23fe4b11fcc408e132a46f99422b4c78d720108fd02845631423f00a11f60508f293147749623a98c51cac406b831447d01523e403919f26a8ed92c472310236ccc4d6e6288f802647b80d23d80611ea0788f431c47980e23cb0e118f26a8f192c47198a1fd8094d6c0108c3940478c9823c00f11de0688eec38476c9623a58951c4c408da33135a98a23b00c51d60528eac38474c96239d880d680108e8010473b1823980d11cb8708e492c45831aa38d8951c4c408d933135998a23840a91c00528df02846f31e23740c11ba6808dc01c46de1c236a4b11b2c408543363fa9932284c78e5a6288d802a41380ea35c0691ac0108cfc4045f32023540c11a80308cac3846249622dd895162c408ab33135918a234c0c51a40328cb93046881e23430e119f2588c7625461b1022f0ca91606288ce032466818a3300c0d620108cbc40463194232b0e1176c6c8b6625457b101ac0c5119206c8c800e463e202318c7118a0388c4c38461c9b22e58d915cc408aa32535798a23080691832788c063c45fe1c22fa4b117ac648bc62a45db1022e8cc91726288a901935700422e004116f8708b692c459b1022d4c511680246ad008459b1222c80a11638708b0936457c9622b988115064a6ac31445681b22b0074ea00388abc3845549622a58d9150c408473324081951cb0c5114e06c77601d45300d2294021144c5089f33445019420380d101e0508a401c451b1e22898c11420788a063044fb12227990112f2586ab31444e98c225b0e0d54c4089d33244e194226e4b1132c406a93143f54981fd0c9113525884c62644c31022664d1130c68892c4044b80c1a9e4b112c032895034449c961a998811252586a562044a18e224f0e11252586a4620448b1e21de4f0e7587082192c43a31b21b0cd90c463a8513143778042184ca0e7606882103c44849a22358d111c63888a01c44861c21ce4d911f25887962043599b2180ca50a062880d01e3958042238c7111203886063442f98e22370e0e9926c88c92c3b1b1321e18810e466c88b32a40600f1ca802111463888901c44461c22164d9104c6c85e629427b101ca4c5110726888063443e19a21d8031111870870936434b1b21758a509cc4072831444380ca21803510b8707ee936442496220d8810d066c85c32943f18f2134c510f603c72700842e31a216cc711058707ed936440c9622018810de66c87f32a43f18f21e8078e4c01087d92c43e31021ecc790f403c85a01142600421cd900e9868087993443c31a21d80310ef27887693c3f880821d4cf10eb87086e936433b1b21658a5096c4072531439d80421c64f10e805087364043918e21c70e0fdcc6a87062042b99aa1bcc79094628724008437018215d9010aa63886d03c436c9e2150c710d527886c0283a632021acc710d58707ed635434b102198cd90d063c865032391804219c0c10cc648864030432b182190d010c6c6875133442998e2148c710c406886101c42f61e21818a10a466885f32842f61c21764b10aec6c85c62a42b3102154cd90b665485a02a39100421640f10b127885763042b49e21558c10a807885393c42931e21440d109f878850628427e1c213a4b1094c6c84d62a4261951c84c5109607884a630424b14a119880e4001084762842219a1ee004106a6688323284248082100cd106265084801042399820c00d108605083301c41c31a211807108a02084331c42201820c0cd108665084162941f3101c7cc5107e638842030420c96210188107e65471e00841f4961c74c5107a05083c01c41d49620d58a5070c4071c31441d98e20ea4b106ec4071b31441c80f20ccc7107125883762038d18a20d64d1064c6883031c3dc01820d98a106b2588346204199951c6402105ec5083331c41949620c588106065482f31438c00420b18a5050c4071731441518e20b80c105a65082c92c415b1020a8ca905262882700d38b00420a58a1051258715314413b1420980a103f28081b64040d3201cec0d103cc68818334409194209407104802082301c41100820840f104127881733440f81820740a103c06881d63c40e31a2044c70e8e06881b03040d0122058d0103265081502840c01a205c0d102cc6081563c40a19e2040c7102603873c01040900e203c071023278810030407b18203989101a63880c01c4058142028070fc6c6880901c40401a201c0a0fc406879d01c3a881a1f84070fc003879c0104034961fe0c74fe86287e801d3d48089dc8020fbec8079b6343ef31a1e698a0f326508050103ed9a01e60ca10080507d93403cb99420118f100603875e0343e98141fd98a0feac507d20283d900e1ee0041004050800c3c3e89942004040f266807d03283ab8141f3c070f220807ce01c40061c1ffd8d8ffc6647143143d401a9f9c074ee00107903403e69941ffd890ffa6607cc0403fe01a1f2c100f1c0687fe9303feb201fe8100f920387fb0103abb1e1f30d00ff86687fb03c3fd0181fe4070f6e6687b13283fb3201fe0cd0fd60687b63343d81941ed4100f5e0387ae3283fb8081fda4c0fea6787ad0403d980e1d40070f90c687f46343f519a1f1d8d0f8c6807c30283c000e1f080a0efe0387c10283a900e1f00ca0efc6387bf3283be98e1fcc040f7c03877c0103de9941decc70f7808077a0103bc8201ee8040f560387aa0103dc98e1fc8040f8805078101c3d43201f6e500f26c807ee6403f69a01f898a0ea26507f192c3f83151fbcca8fd663a7ea3143810041e44d00fb32807906403f73181fb0cd0f1c6687ed6303f619a1d33100f966687eb93c3dab201eb4d00fd52787c66403e10141d48070f786807790403f4c9e1e9c070fcc0506fb01c3d31941f9d900fd06687c40343d29941e90070f466507e79303d10201e80040f892787a23403f300e1f6e500fa0c807e50243efe1c1f5e4b0f6ec527c86203e019b1c4cc50fc804a7e30193df0141f898a0f9c6807e13283f00141ef4cd0ee80187dfc383ecc9b1f5a4b0f9ac6c7b66293e3b101c48c50fbc01a7dd93c3ee61c1f6e4b0fb4c647d96203da99a9f2cca8f8c6287bc01e3888041f60c70faf8707d692c3e531b1f15880f766547103143ea81b1f50078fa72787b56403d998e1f480f0fa38707d092c3e7b191f39894f9ac407cc3363e59951f28c50f920647ba01e3878041d40c70f918707c792c3e331b1f15880f7265470e3143e249e1f0c0d0f840507c101c3e061c1efe4b0f7cc6c7bd6203de19b1eecc50f7406c7ab0113dc8041ede4d0f62c687b69343d831a1ed5900f5e68075e93c3dab201eb4c70f700787b7c383db4961ed58d8f68c407b33363a81951eac0a8e1a0107ac6283d7b201d30d00f666387b203c3d8e1c1ec24b0f5ec6c7ae6203d699b1eb0c50f5405470c0083d598e1ea8070f4c6687a86403d499a1e040d0f4a6687a40403d44981e88070f426507a001c3c0c9e1e91900e986807a70283d361c1e964b0f48c6c7a36203d119b1e84c50f4005470b0083cc4a01e4d900f3e03079bc383c5b149e15880efc66c70a3143cf00c9df00a0f3ac507913403a89941e700a0ef666877300c3cde1c1e5e4d8f20c6c78a6293c23101c24c50f3401a799c383cc4961e5d880f1266a78e32a3c198a1de8078e1001079693c3c4b201e1cc70f2a078794c383c9c961e498c8f22c4a7906203c799b1e38ca8f1a06477901e3838041e30ca0f1787078a92c3c4b1b1e21880f0e66c75032a3c318a1de00a8eec01a7060083c33141e170e0f092587836363bb9951c14c50f0406c78193c3c001a1dfc0a0ea403877ec383bec961df18d8ef6c4077a3363bc81b1cf8064ef00227770083bb3141dd40a0ee801877300c3ba1941dccc70ee0c807723343b881e1dc24c0ede07876e0243a50061db40c0ed80607586403b5b141d48c70e9006875e9303af9921da8070ed2c787680343b361e1d9d8a0ea26507460343a38141d9b0e0ecb2587606363b23151d5ccd8ec665476202a3820041d840f0ec0c6075d9343a7b141d10d00ebcc687563403af81a1d724d0e9cc5075b6403a698e1d080a0ebd27875b6403a61a01d040a0eb26387400343aee1c1d724b0eb6c6c75a6203aa99b1d24ca8e8a05470300839f99a1d64ca0e7c0687543343ac00c1d58cc0ea606075763c3ab4981d30d00eaa63873d0283aa01a1d4d900e9ec7875233c3a73181d34c90ea327875031c3a7e1c1d3a4b0e9ac6c74c3363a598e9d28c50e780547000083a498e1d118c0e86c6074833c3a118c1d1e4f0e8cc7874531c39e0081d130e0e872587426363a099b1d00c74e7e62873d03639f0091cf4060e7806073b03439d0201ce4ca0e7063870293037f8141cdd8f0e6c03872d62839a9941cd00a0e286606fe0343991981cc00d0e66c7873264039898e1cc0cd0e5e03872c6283971941c00c70dee6506f632837a80e1bd0ca0e5a6786f30403961981bc80d0de2038729c3c395b141ca8ca0dfa068729c383944961c918d8e4ec547233363931951c88c74e426286fd02a39281e1c918c0e46c6072293c390c9e1c718d0e2ec5072001c38f19a1c64ca0e3063871d63438d3141c7e4b0e3c63a71d31438e4961c6d880e3263a71a31438cb141c60ca0e2f25871631d38a98a1bc0040e26c6870a62838a3201c08cd0e24c687096283889a01c20c70e2926070734038798e1c34ca0e1863870e62838149e1c45900e0e68070b31c37d0081c4f0e0e252587116363883101c3ccd8e1a63a70e31437d0151c358a0e1865070b32837c8081c2b0e0e1325870863638399b1c18c74e0a6286f902a38249e1c0d8a0e006387003303799a01c0a4f0e0265070031c37f1a01bfc0a0dfcc606f233437eb1e1bf00a0df60386fa01c37c8081be0070df06506f763437b31a1bd4d00de66386f231c37ab201bdf0e0ded2586f563637a3101bcccd8de46546f002a37880d1bc0070db6c806ef034373e1c1bb8100ddb2586ea6203619949aa4c50d86c686c231c3764961ba5880dd66546e86203608089aa0020dd52686d6640374b1a1ba0cd0daa6686e0c40369ca01b024d4d4f2586e702536931a1b980d0dca0506e192c365b1b1a99880dc803c6e092c35f31a9a95880dc66386e201c370e1c1b824b0d7ac6a6c962a3523101b7c070d70c506be94035bb141b798a0dba0506b631c35eca01ad58a0db80506d064035561c1b5e4c4da92586ca63635561c1b4e4b0d9ec6c6db02636719a1b680f0db26386d801c36be1c1b5a4b0d9a66c69b02936b4981b540d0da98706d392c36631b1b258a8da40526d1c383684961b3d880d9c6526cd31936618a1b200a4d978706ca92c36498a1b20cd0d8e0386b262835898e1b180f0d60c506af6283571a01ab8d00d7d2806b76403628121b030e0d772586b263634c18e9b10094d626806c362835b1a01b08ca0d820506af63436061c1af64d8d752586b563634b98e9aff0e0d7d2586bd62035718f1a58044d686806ad33435e00e1aef0e0d752586b36363563151a54c74d7206c6b8c3835bc961ac58d4d6cc4a6b562035a1929accc50d2806a6b2c38358c9b1ac24b0d5ec406ae33635698c9ab0c50d2605269231c352ca01aac030d4f8706aa00d354b141aa0ca0d4f8706a493635361c1a964b0d48c4069a02834a1a01a8ccd0d3c6506a002834f80e1a84ca0d472586a262035018e9a84c50d40c5069f32834f4961a74c74d3862869b34034db181a4ccd0d2202069a93c34c80e1a64ca0d30c6869763434b1a01a50c70d2663869664034c61c1a5e4b0d2cc6c69562034a19b1a4cca8d2205469201a34880e1a13104c7b8705db6412d032014218a48e0c403c33350d598a1a10104d2003c68f0121b30071970020c85870505629237b101118d0478466c1503142230209a380d86cc06468d01e1098041997d10a0926a46d92c1e032086a5880d1805468b01e1b200d1950020cc9872640c381dfb1b8d958cc4a6c421a862031ffa214064d48d92583be6421293101a281086c807c68902a0f2004194c100cc7e88678c3d320e1c1846508b1ec845006292353100ec8cd434c62865c0423440209a1c078d0c02468500e331fa2198b0e0a70c824ff629234b100ef0d04cfe67a3b13350d298a1a100f8d080644fd31c3418241a080f0d046983ae3343408141a00070cffe88661c383074a116319089f8c524686202151a10ecccd875a66a2503142160210f780d439606467e02933e81419f0078cf603a67a01c33c80419e3d10cc187052d34127d98e919cc5034601067792d33b496197d884cb6c4067532b27c99494b0c7c8cc62867402b3398138eb007c6c60362b20131270048688020ce587065a92c338b1b13e58d0a386544f831c15881a99c00c45600221a1008337c9699ba4b0a38c565d262732f3109965880cda65466c02b3358138eac07c6c403624d0090d000419ab0e037526a42e932190c988c824c0cb12582b133527b98e9194c506e80543610261b00128d7c09055e02424c008334c9699a24b06e8c56435627216b131975884caec4066702b29580f93d80448c8010662f4c306626161a530ca869863d03c33300614a65049eb26a46392c1d4b208d798f433ac4064d32a32518f1918c68cca07a66402533180699830f0ca6080641f4433161c18264d8a50c8258363627a314918988075068266133d0ce18a19540d4c92024660f4c32fc9a1609930cbcc6865d33432e01a196e4d0b96c8258164032d31a99658d09e6c5246162032c19a995ccd03366286560353228071957100afac8065103c32a61c194e4d4c0cc6c5ca3412bf19b1720cd4af86684f231d23018a10a0104ca407a3a70290cd0041944d30ca008064f034327014149d900c9be886059422e5321171cd08a5466c2ae01d32600c8664020c96c783a5340324006192bd10c938846049422bdb2113bd8a48bec404283420e59990d70cc455c63c2093141d501b0d700c425601035d63c32418e191c100c8de88645c3e301ca115e99089dcc5245e6202131a10e90cd45866642ac31e09f18a191010837406c3a403532180f07f0020c018805c59412bbca013b64d48bb2584246410cb31018f0d04c8403464100e27649a91724b0556c562486210cab1018d4cacc6663e63131b32001298fc06cc7c01e63df4431e61c17f64d8b88c825746362e131a95cd8d09d6c5245b6202119a098eccf432862863a03131900913aa4d48b525819362031d1a098c0c68c7206863802a31b81418d8078c6be885fcc422e24a117059085546526343250c918a18cfd10bf7884572942273c9a91664b0846c842aa62a0e1310091cc50c6408462f00e31700698c7d10bf588457194227349a91624b083ec842a862a12331018c0cf8c5e63c62e31d31682118b00a83a201061f94130e49e980a4b0bf0c8256063622bb1017c0d04bd067a18f31431581518a8098c5203c62801231380718424dcc1b25a60192c2dcb1b957d8d8a4cc5645662020f19b8e8ccac6b464e2a731f12198a8638c50c4c05662502731200f988c078c4402662100f30f49b986e4ccc1925a60092c2fbb1b93798d4a4ac564556202f799b979cccc74465635932715318f8908c5431a628620f4430fe1c187a4b0c34c64619631305b101490d04bea66a55c32a22a18a0e84104c3a07a5eb0350c60041873d10c3787061a94230cca0983e4d8c152586186202fa1a0956ccd8c2e63c61631d30a98e114cc506b004a61401e30980e98480706aa03218b008308fa218430e0c1ec646096202911a0936ccd48a462839f04130701e8e7007431401060df4430661c182e508c1527c60993626d32095618d8a40c524516201cd9948d5cc9431262860804230381f18180d8c0a03c604012301807180b0e4c0387060092c2f9b1b93658d4b6cc5655762a22831017a8cdcbcc66641932b15298f8904c543106285ff0372ff01997f40acbf803e5fb0132fd00797e7d10bf18705f792c29232097d98f4beac6a5f46312f9b10147cc785480825f203d2f481a97940c430e0105f1f442f861c17be4b0742c825ee63e2f6b1e97b18f0bd6c6a5ea6201521a097a4cd4aac65444f3142f2019178c0c473403c2400082f47a2179f0e0bcd2585e56412aab1b1139880bc86845e334120c19b08fcc50bc40543550262f080f1780020b7f2984aa6282e6e1e971b0e0b7128451e636254b140a04c743086285df0362ef0191774048bb801c538c412eb61e97170e0b7d2844de94028eb1b12a18a05406825b033d14018e860cc50bb60645d993c2deb20129cc70bb40905d9c4c2de32617618a0a306684a631c2eb814175bd10b9d8845ccc382eac9616dd908ba8c545d362828b99b1748ca86a80625d102a2e8014973c0a06a204a1820082e749e136d900a366984a531c2e6fa214b7104b978705bb64228b19b1290c706a606227f0110c080414a3130b998905cbc3c26d4a614558d0946c505ca04c2e48241720100b8e0385c6f442e2e1c16ea5089b32805b69362513140a70d04b5e67a27e31d0c018a1710104b8607a5c20352e080e9703d10b7f8705be92c2deb1a96f18c4b76c4a5ba62028a18f16d00d4b6606227d0110bf80416e7d10b718705226352dbb1896d9880a2663c29b0352d701889f00442fc0105b59482da3201270c70b640785b394c24db1416c8d304ec6385b10282d87a216bf0e0b5d28449a62820a1a10d48cc84ea63a23c3142d681b0d440c8b580525ab0281e280e96a8020b4387059e9412ccc9e962e4c4af325856e6422b6b2015798d8aa668254933d0be18a16a40a8b5004c5a70122d300711af0e0b1d26e58a9312c3c9695e24b0abac6c4133371cc1958d40c9c47462a17b3142d2815969009cb460265a200f2d0e1c91af0e0b3b26e5989332c349695de4b0ad8c6c5523372a41998e5ccac69e64e2393150bd18a1680098b3fe8859ec382cec96165d8c8b2cc625896252c2b1015a4cd8ad066855a32a1cb02096700f8b3607a59a03c2a701a85e4020b33e88598c382cbca1165a504b1b26c5889312c249616218c4b2ac405673422ac99b1650c78b2663834e0252c900f1644074b200383460190bc004163fd10a3788258ec382c6b19160d880acc66c3940412c601e8e440742ee01058bc392c561c16264dcb1126658292d2c0c961594cd8a9a06e5470331c80158d3409c69804a2380090bb004161fd10b0d8705859422c249f160e4d8b052625819302b232115618d871e65234b3250ba98a1600108afe07c57e0362be81a95f00d0af602457a00e2bce1c95e30e0aef2585636362abb151530cdca8c66640e32b11b98a85d0c50aec06e5750332ba01595cc0a4ae402657100f2b861c95bf0e0add25a56d92c2b631015accdcad466656932b2b4194959cc9cacc63e5653192b218a958cc50ac406e5610332a5815951409ca8804a40d01f1c70098d2803c46c0121730082b061c957f0e0abd25a55d92c2ae19b956ccccab46565593272ac18a955cc50aac06e5550332a5015950c09c71a02634900f11a80485c8020aa9e88553c382a94960e59904aa2c7c55063d2a7b1e15398d4a9ac4a54c6202a599b1528ca8a840645410311c600f08d0020a93e88548c382a3c98951a4b0a8ac845446402a1b1b1508d08a8268240c3361a419308ccc50a8005434602629f80e94f8070a7a010538f4c292ca61475930932c5053c03c2997a214a70e0930c5029834128819e89d0c742de62853b03d29a61e125cc70a74090539f4429c61c14b64c4a5125852263628d99b1258c7052e08253703e29b01e94d40f04e602216e00829a7a614cd8d0a3469851c33424a98e12518a0a54038532f44290ca11465908926c5027231d0b698a14c4108a6003a52f0122970071248c70a5be9852c62828b1a61470ca092263852b02824831414a8070a53e88528c422904a1145590891ec5029533528799889c4c742d862852701d2937a214970e0a4928452393e29149b14864b0a40c4051f3422469a0144ccd852805250e02513800885ac020a3de8851dc3828dca114724f4a3726c51a93128cc9614618f8a2ec7a51663128ab101450d0891a68051333613782089e40a4a1a04a16a00824398e14480c090cc5051234013498e14440a04dc038510f44287e1c143a508a1ac844856281f999f0e2ccd84d063a230314286021142c0a4a140502c601d13680e14240209ff8824edc382724a0937a50096f2584a864024cb1b1020d042d06285080322838131418090a0a01c4f5c3927661c134a4dc9992664c292d25b49612618d871466e34533324219591ecc9c45c62a167314282019940c09ca0404a50100f2807a213ff0e09f72624f492c268b2093f98f49b6c6c4b562027e9a11258d0094a66c49232a1c482093f00f470e05216600827de2093cf0e09f4c524f962825a3101290d0092266c4f83281a201893dc0a49ec05016500827afa213d31089e787c4da942267c9a932e4c49672584a364224831b123d8d070c66a3433310b218a13c81089e20544f002627780913b80389db8724ecc3827149b93664d89ad2664c192d25949612898d880866e3f233324199591e8c9c45a62a16331427581b93a80cc9d20564e8027273809939803c9cbe884e4c38268ca0938e4f49c52584d56312673151329898980c4048e32a20182093840f490003a4790190b100413830e49bf8704de92c26eb1b93718cc9b6c564da62126cb101234c789b006e4d70332008158e1407c68403622c0090b0804135b0e09ab2824bf92c26a31b1284d0091866c4d301d0b0004134bd109a38844d0c38267c961339908992c4c4c862525f3101280d0870806a4cd03123f80e857c020999e884cbc382654a113264d899126a4bd92c263b21131988093e68448b33624519a131407898803a4c301c19e80c8578020985e884c1c382604a112fe4f897d26c4bd93224f32112258d88fc6524783250ae98a12f010897606c4ba03225c80912e003896f8724b6c3825ac9b92d24cc96725a4b292c24eb1b12218a880066e3f13331c11958d04c9c45662a15c31425881b92c00d895e0664ae02b25681392b004c95601e4aac39254e1c12a24b094ec6e49663525331992958ac948c4a4a36212513101284c9494063e49f31b24f18a9274c5093806e49b03324d0188ffc0ac70203e34001b23e80991dc03c45401215b00824ce1c92630e092f26e49693624ac9992524b4927258492637248b19924188491ec4048e33724699b1230ccc91663648a31924498a9220c507fc06e3f0033243815921809c90a04a38001f19f80d91f004c8ec01e2290090ad0041213d109078704039421c249b120a4c890325848064223fb1b11f98808fa68447c3361bf81b11d40688e803222800823dfa211eb0e08f328447892c23bb2111d98d88ea65447432911398a11cc1088e406c33d03223880411a71048bb8704559401fe320855d8808e006446f01a237006118f0e48b987037e63719e31988918842acc4046d03323600d91ac0348d5e88469c38233c98918a4b08a4c6c37d34123419e8decca42aa628467c41230e1c11998a06766624653292321940550c508c7e88462c42230e1f11465086f4c6a33a6310a9b1011801088be03c45e01a22ee1c91730e08a126c3f86371f7319888d8842a4c4045b03722d019916407c8b0036457c3922b61c11564b08a8c6e45363322931591458848a0c4044f3372271998fdccac6f263e33931b11118a8544c508858901dd04022681a0947d1084b87041d94220932110258a47fac403ed33d1bb19b06a8c5042608444c04122581b11280d489206844803222380f0947d10779882441c3e21e61e90d30f08498702a06412043148ff18806ea66c22031422301f111803888b278445c4c222314110cca06e2068442f44220e1c11024b0838c6c43f62a20b1a09044cd887c65440731d1fd98a0fb00c487a05421f00821e7a210af10885387042c94221dc96106d908874c544396282081a11028cd487065443732921b1941018c747f46283700361bb81a8c980c486a0541cb02510f00410d30e064526e43392d21949610698d8862c5441533720799b10c0cac85e65440531d1fc98a10b80ac85a054326027133809888402443a010378f4c2167a410ae4f085409036f0281d462610a71206dc66842804c213824109803084be88424c3820cc9b0a7190481cc6c4046291fc3100faccc443862842304121101f10840f484007841f00d20f7a210770e073ec6a41c63220db1890698c0832c4040134114d99a8fdcc5083007c36d01e10d804105e52082d27841593c200b2609ecd007fe638414048209fa209ef108825870394635208b1910418c481ec6040e6202069a110300f86d803c21a00814be26102f12081529026f34c1ff18e1027d10811870389941203c9f101a4f480b27840492c201b2090098f4802c6c4006201ff99b0ff8ca87d406236b02a10c8040ff7d107f987037d9411fdc9f0fea4f47f32783f892c1fbb1b0fa4cc46d46542183141f39a00f74cd07986503f60101f949a8fba4b07d6c822126201ee19a0f50ca87966503f50111fa0080fc18a07e66783d30401f301a0f5c0a079c0383f2c381f8c960fc18d87d46822113141f281b0f800d07de0543d00281e680e0fbb0e07d2c822106201f219b0f7ccd07aa6503edf441f661f0faf0e07d4c523e962010b98a0fa30e07cf2583d33351f31948f94c747c86281ba03518b8188da40a467004a20f0081f1c968f8a4b07c26563e031d1ef98a0da40ac7bc04e26601310b00488380207bb25a3dc92c1edb158f6989c7b2c423d86201eb9958f58c7c7a063a3d53141b40158cdc09c4ca0262150091068040f530e07a6c6c3d26321e8b148f418a079ec403ce3361e699409900444180103cc92d1e5c960f28cac79264e3c831d1e398a8f18c506ce0563360271320098f1403c42801220b0081de7a60ec713074529839764c1ba9a60f100f07860603c200c1dc7a20ea70e0530c8238a6291bf3100cd4cc865a66226231e10418a0f040f47800623bf0191df0068eef0f077be883bcc381d44960e7d8d852e6823943361c498e8df4c5040e0103bbf4c1d84a60da64d073cc983ba6341c99a60ee4cd06e60983740340e501a0ea8040771e883afc4212261c0e76508724c843886291be3100dc8d0866866432c33113098f065cc5076e0841fc0361db01a8ed40783700243b40111bc6260ecc1206660483b2f441d8e1c0da64f47612623af92c1ce31b0e44cd870e63a37b3141d701f0eb40f46de06c2600121030040eb18a07206983ab3281ba0140cc8cc03a60783aa0101d4fa20ea310848987039b9421c7b210a558d470cc5237a6201b71a1097cc7840a6283a70421d20190e980c474a0223a400e1d1fa20e8b0e07432843a093e1cfc9b0e7a4c473b25839c6361cdb100e14d0471a66c2943291bc98a0e681086da06c33101a19580c8978048408010297c4c1cce240e159304f266838131c12e8260960040731e88397c381cb4a10e564f872926c3939311c94960e458d8720c6238f6201c71a10e34cd871808436c03619800d0ca806440601038031c1c581e095c040715e88389c421c461c0e1e50870d2583856421c231a8e0d8c4704c403813421c01950dac10865e04c3290251bf80f08080206fde8837dc421be61c0dee5086f52583796421b51a10cb8c9865064a2013141bc6260dde52064e048376f441bae1c0dd24f46e726237292c1b8b1f0dc18f46dec6c36e6201b699b09741046d806c36b0111b50040da40d06d005036701c1ace260d3e53064669830533416b9940d980306bde8834593519e4960cd590865ac821fb62018819a8c10cd05dc6542e432916b1940b08c506ca04a36400d19999a0c0c0a05aa0383639341a6b260d898d06c266831f04c19081a0c080a05a80383536411a63200d118a4676c403603351af99a07e8c5064a08232603519001a0c3c0a45c603a2c10081993200c04cd05a66502c30180dc0080d7bd106af88434b9421a1c9a8cea4b03f2c4031e34218719a8c00cd05da6542e23291691940914c506b803c35d0191ae0090d6c0446b5e88359c381ac49f0d5e4b0684c8234963619cb100cc4ca86566521f83141ab0210c341045fc08035503e18e01b0bb00785c203a2d101c1600040d531206a787834294c1a03140d48d205d609835104817d0140b9c0706a1e8834fc381a749f0d364c469926034b92c1a53210d258d869067c33032a19519487dcc5068e0842e00411678200d180f863406c30b01d17c80e0afc02067ec502f802813700e0d17d1068987c343c381a14a10d064b0680c8433f63619799b0ca4cd43ec62831904219f0150bc40a45d205033d02617800e8b9807057c01033cf4419de1f0ceb0e067328432e63619431a87d588063068430a32917b1940af4c5064d89032733417a8140b2807067068033733419b1940c581305e80682c902818b8080bcc0a0590038335f4419a61c0cce5086652583316421981a10cbcc7465c62831504218480e8bc80705ca0242dd0111638080af002065be8832cc38195ca10ca9908652c523286201939a107fcc5062808430802916e00e8aec02064d890325c3c186ca60b8193062607830702816d80e0c93d1064787032293e190c9e8c824f063f26231e92c18eb210bf9900638c6c31b3421759a08b3cd0063466c31931d18c18a0c5c0f462c06231502a18a01487d002062669830633416d1940c480d0622050310f44187e1f0c3b0e061b28430c92c185b210bc58a4614c4030933618419a87ccc5060e08430603e17780f0b640745b00382c5008182e1c8c130e060726e302933180c968c024b05fec6e2fe63617eb198bf18845f6c402fa33717c99b0be0cac5ee63e2e931d17b18a0bd40dc5e80662f302b179015095804c3fc0121f2008178c9a0bc18d05de0682eef44176e1c0bb25085d6c842ea629174b140ba18805ce68426e3361731940b940d84aa0221f10081727a20b8f0f85c58702e19421703210b7d8a45bcc402dd33616e19a87c0c505b60842da03e16c8148b600a05880102d7c3916b61c0b564dc5a92662d392d1694960b458d85a066e2cf33616719989b8cac51264e2cd31d16618a8b2cc5059406e2c90331640158b1c0a84aa0262c600f0fe80487bc02058a6682c43280de81e0b0c060585e882c1c3e122e1c0b0250857ec842be62915eb100af0cd857666a19831415d02108240c85720622b801e15b80c874c03856c01a2a6c4c1504a60a0193056a0482abf4414c4a10a464f85112582746421311a107b4c5056804a29764c159b2409ccd304c00682b293414831e0ac58d04fe6982b033415781a0a5650051f27827164012f9a00ab80a055a0482ac00c155fa20a9710853928428792c13f32107b0c505540522a90251540068a9fd1054d8702a592c1523210a8d8f8536c6c29462a1473130a198804f866c27032a12f01507ac02054589029a63c150fa20a830e052f28229f93e14f49e8a764f053925829b63613d99b09bcca84ba0541ea00814d4a60a658d04f469826431c149b180a63d1052f884296c3814ac960a519084f26841e9008149ca00a498d04d668025531c12d8200a47d1052187c28fc381474a10a35908518c5228b62814531009e0d084d866c28931e13698e09700d84c606a25a0340f400406b0070511e88287c381434a109dd9084d4c6c2593361428210a100d850606428201d140fa20a030e04e728227f93113f49609f59084f8c6c27b34213219e89eccd84f466227932a13c19309dcc504ec07c27503d12c015079c0204e9e88273c4213961c09c64b04e0c8426f3421371990954cc44da66026c32613599289a8c504d206426803112b81507980204cf89026604013281a09900704c6c60262f44130e1c09825084bf25825e64212e9a10970c984b664a25a32412c98a09601084ae05425603412a80e090b13047329822064c0f21a605400604a8018248f4411749a88924b0410c841fb63e0f6b150754d0838867c1b532a12981289480644a201a20734c1281a40818cd03a809824f0480e1818093a4d0470c9824d6340fd19e0930cd03a408024b034102b2007e58f03a26801c233c09580e04f806049402024900c1247a2090710846f28422d935111c960871908424c7c1ec62a0f11a106d0ca848e03a2460191228088910034487e88242c38120c9608b190446ac6c2226201201a108fccf843666c20432a0fc19307acc7847c08423d03e0f081b07400a838204c1b301e1164a608a98a03d469823c3480f398e06c81304760901af01c11d7a208e70e047126223792c11b32108d58d846868423333e10d19b080cca83ee64c23204211881f07800d839e0541c0026114b1407a4d004606781e631c0d882008bc0f045de8822dc381164a108ae4b0454c8422963610c9a10844cf840466c1f6332114195089cc983be0841ce0360df81908980a844a04c1b701d0d700e0893d1044787022294210c32108418f8402c6c1f56320ef1a10734cd837c664221c4810b99e0774100355e88220c38103ca0887e4f843d27a21d93c10e496086d8d83d468221a33610c98e8860c503ca06a1cc02a10bb260858d0042a668214328109808084b0e0422c5221062010799b0838cd041a65020c31e10598e08280443fe66020903c0e501a0823d1040f884197c381034a108164b0408c842033420f499a8808c744026281dc0420dc81908000c43ac0521b90260d680907fd9003fc6681fd3280de81e07f00403f7e881fac3e0fce1c07e25083eec841f66290fab1007d0d083e66521f23280f898f07c0c743de6381983140e481b071c0c43920241ee0110d600e07b7d103d98701eb9420f532107a58d83d0c641e73420f319b07200d836c0221e53400ed81e07930e03a92821e393d0f149607858d83646821e03360ef98e8778c503ba06a1dc02a0ed9a607680d03b20501d801c0eb99e0758cd038c0601d5f440ea621074f0e03a527c1d192c0e8321073cd0836266a1ce31d0e698a07301083920641cb0310e501487240983900241c763c0e31a00714070389e881c3c420e161c0706508380c841bf6290df31006e4cd837a6621bc0420dd80f06e80483720221b80080dbb1a06d8c7036be881b4c380d9ca106c9908362c6c1b06320d79a106b8ca035a06c1ac0110d2e20865b0e031b2801836410bd32005a18a42aec4014f3410d581906a803833b872195c380b7b1b859d8a42acc4014033709b19984a8c7c3520661a80190d3807869bd1034b8701a39310ce49606298d82dc6821773360b318e8554c5027e0821a403d09a812868f1043378701a26280c09a085d8d003426521a03280b298e8550c5027a06a19f0290cf0140677d1033988419bc3e0c4ca105d59082d8c6a1646290a9b1004f0cd426866219a0420cc80f066004832e01c196c390cae1c06224d8300c6e1746360b1b14854988029a66e14833309498f86500dc32606619201f0c8809864003c31f87218ec380c6c9606318dc316c6618a62b0c4b10862188030e66e1613350bf19585c8ca82d663e1513140c301b86140cc29805613b01f09980d84a004c309e88183c380b74a0860a4f430326218092c0bfb2105859002fcc6c16a32a0ad98e049c1042fa07a1240110be61c85ef0e02f52581796370bc31985dd8ac2ecc4a1756210ba31005cccd82e46541710370b8019852c0ac27403e13201b0b7fa205bb1082db87016c92c0b5b2105a8d082b46381260350b481885a30e42cf8701669370b2c9985924b42c72581626370b0b1b05818cc2bec5615e6270aeb1085718802b666c15a32a0a501b851c0cc2720561310270ac80f856006c246022157c390ab61c05564dc2a926615392d0a949605458d829266e14633309c19584c0c9c2a1e8814fc3809fca0853a4f429b25814c6360939a0852ccd829463a1493140a281884dc0a82918701476290a33100514d0428806c1430280a100f0504070281e8813fc4209f61c04f64f827925813b64209d1a10498cd427263a13831409b82104bc09825c04a12201209b7a204d710826987013394209932104c58a4260c4012f33609719a84b410825803c12b0080957a204a70e025128412764209331b04958c824868412332809101b046b10421f872100c3807bca003b19041bac800d263706131482c588015068208d33703b9998168c7c08662a024314090819048003821d8720ffc38068b1b83058a4160c4008c33703b1998164c7c08462a02331408f819847806423a01e11cf4508dfa2046b0e022b26210d92d08649603d18d82326860cf34107419b8368cd81966560c031d05798a046010c11408211703f08b01e82880dc10c05608502903a813816004c08201202200808ae20842f0e42158701146280739a08364d0019466e11332908919402fcc7415c62808403703a01981cc0c422205211002802b809810002404201010ff450877a2043710c21988410bc3f08561f03ce5081ccc860d8642064b1b83218d417cc520ad6200509a18260cfc10666e08233503919981c4cc40ac63e03f31501018a042410c21008410703f08300f841407820802610301208100784040382018720ffc3807949b03958dc1aec6c0bd6290563100280cdc12e66605531f01f18a807cc501fc06e0fd03307e00f83ec04c1f401e0f9c3907c61c03de4b01ecc6e0f563307a31583cd8841e4c400f133705d99a838ccac1aa6540c731f05598a03c00dc1de06609f02b04080f81c006c0a802603d00900f00403bbd141dbe880ecc38075ca1833e5041d527e0e993d07449b839e4c41cd25a0e592c07232102ed9001c6c6c0c632a05a98e038810c0a40820e103f07001e82740dc10005606f02702500880f002403a0100dfc3906f61c03764b01b8c6e0db63306d31583658941b0c420d762006b19b0354ca81a806e0d303304e01581fc07c0dc03603b00900e004034bd141a3e880d0c43067e21033b0fc19b8720ccc38065ca1832a4fc19325a0c892c063b210318d0816863809b04304b01f83140dc09e06a0c403306181881f40ac0da04e04901101d004806c0201858720c1c3806049b82fe4cc17d25a0bd92c05e31b82ed8d8174c660b962b05c31382dd88416cc400b533605a19502680dc12a06607c02b03601382cc07c16403603900900d00402c70e41618700af93705749982b64b41592580ab63604c99b8250ccc0f665606b32701c18a8064c50155e8a0a9f4405461c029e50c1152820a693f052c9f02924f41472780a2937050c9682824b013ec6c09e3430291a08274cdc13866c09b32b04d18e8264c5012606207a02b03c81501a809c09002603700901b00402630e412f87009663704ab148251880126682078337034999811cc7c06a62a03431404901b02440d012005008f01e04700e0237d14119e8808bc4304562102270fc111872087c380434a1821650810927e08392d041496020590810068607f34203f19b813ccd40fa65607c31d03d98a01e810c0f208407803f034013819c0980cc04a04601302280900cc024064010077f4503b7a201d710c0e987e073c3e03961c81c70e00e128406f64303732101b58dc0d8c5206b6200351a181a4cfc0d066e06733603319a8110c7c06262a03031403282181901080c607e062029030814018007c0be03c05e01d02e80e01700240b601005af4502cfa2016310c0af87e056c3902ae1c01525080a6c86052642028b1f81418dc09ec6c04e633026b190131884096c4004a34202499b012010c08e07e04603702281b01100cc05e01202e008021fa2810bd10083886040c3f01fe1c80fb0e007b28403c64301db2100e98dc072c5203862001b9a180d8d0806a67e03433e01999b80c8cd806266603033201798f80b8c7805a08602c04201581f80a80dc05206c028033013819009807c04a03c024c39011e1c008a4dc04326602092d00fc9600798d803a66e01c33600d9958068c7403262801803700b81980580ac02a04e014013009e1c804b0e002326e010933007c96803a4b001ac6c00c33700599b0028cac01263a00831400381b80180cc00a056004027001809800802400201000001f 19 6 12 12 1 7
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 12 24 0x249ab0289a90189a501c99233098492c97862097832697800897801c97603097433097301095433095032494e0309460248ee01c8e801c8e492c8e06208e03148e06308de0108da0188d792c8cd0118cd0088cd3308c43308b10108a90188a603488832486563085502484402484002482b6248186247fe3347fc3347ca31c7b30307ae33478e0307880186b80286b4c3867e62067e02867cc3867b31d67b31467b03467901e67763067502867192c66e62066e63066d63466c01c66c02966963066833466232866292c65c92c65a62a65a92c65804064f33464c33c64a33464692c63a62963862063803563833c63303462b03462801c62804062604062202862203462103c61f00c619c3861692c61662a616620616335616010615c3861392c61362561362061333561301c61001c60f62860b32860b02a6020345fa03c5f801c5f701c5f50345f20285f203c5f031c5eec385ed92c5ed6205ed31e5ed01e5ed03c5eb6305ea03c5da00c5d6c385d49365d492c5d431c5d331c5d201c5d2c385d092c5d00285cf9345cd3345cd0285ca0345c40345c103c5bf03c5be01c5bd01c5ba01c5b86305b593c5b3c385ac92c5ac6365ac6205ac0345a90345a70405a50405a30105a001c59cc3859b92c59b01159b00859b03059903c59800c596c3859492c594625594620594335594010593c3859192c59162559162059133559101c58e01c58d02858c02958b03c58a32858902858933c586628585328585028583c3858202958201c580c3857d63257d93057b03457b028576c3857492c57403257403457303457202857102957001e56e00e56ec3856d92c56d03256d01a56d03c56c01056b03c56ac3856992c569620569326569032569031569030569010568c3856692c566629566634565624565030565028565c3856492c56462056402556401d56433c563c3855e01055c03c55b34055a01055a028559c3855892c55801d55833c55702855531c551c3855092c55062055031e55001e55093c54e03c54d33054c33054bc3854592c54562554562054533654563c543334543340541c3853f92c53f62553f62053f32a53f31453f64053e01053a028537c3853601d53601153600853633c52903c52503c52363c52003051e03451a31c51801c518c3850b92c50b63650b62050b33650b01c50902850503c4fe0284fd01c4fd92c4fa92c4f90254f992c4f79344f46344f43344f40304ee0314ed0344eb0284eb01c4e60284e401c4e10354e001d4e00324df03c4de01c4ddc384da92c4da63c4d93344d503c4d201c4d193c4cf3404c800c4c7c384c492c4c46204c43364c432a4c40284c03284be6344bd01c4bb01c4b900c4b800d4b76284b53284b50284b5c384b3c384b192c4b16204b10284b00284ae0284ac02a4aa00e4aa0264a901a4a90184a903c4a831c4a701c4a7c384a59304a403c4a40344a4c384a392c4a30314a30294a3c384a292c4a20104a063049f03449fc3849e92c49e62549e62049e02a49e02949e02849e63c49d34049c01c49cc3849b92c49b62049b02a49b01a49b00849b03049a01849a03149901949903c498c3849792c497032497031497030497c40496c3849403649400e494c4049231c49201c492c3849093649001a49093c48f63c48fc3848e92c48e63248e62a48e62048e33248e31448e01048cc3848b92c48b31448b01248b62448a02848ac3848993648992c48962048903648901d489c3848692c48663648662048603648601a48600848601c48263c48163048003c47e63047d62447d64047433246c32846992c46792c46593446263446201845e01945d03445b31c454c3845192c45163c450c3843a92c43a31c439c3843792c43732a43731c43601c436c3843301943300d433c3843292c432620432c3843092c43062043032a43031e43092c42e62042e31e42e01e42e93442a63442a93c42993c427c3842102841e64041c31c41cc3841b62041b31e41b03041a93c41502841331c411c3841062041031e41003040f32440e63040d34040d63440c03440a01c40a628407328407c3840692c40662a40632a40602a40603c40593c40463040293c40163040003c40093c3ff63c3ff0343fe6283fbc383fa92c3fa62a3fa32a3fa03c3f96303f80103f30103f23303f101c3ef0103ee0303e73283e60303e292c3e16203e132a3e192c3e00283df01c3df31c3db92c3d901e3d992c3d66203d66283d392c3d16203d131c3cf92c3ce6203ce32a3ce3143ce0303cb3283ca92c3c96203c932a3c96283c892c3c76283c60283c601c3b40103b401c3af0103af03c3a993c3a80303a303439e63c39b63439a03039802439832839603439303439063038f63c38d33c38d01c38c01c38993c38203038163038062438031c37101c37102836701c36701c36603436502836592c36001035b63c35701c356028352010351c3834d62434b93034964034933434803c34803034801c34733434501034293034133c34163433c01033501032d92c32162a32132a32163031e63031c33431c93c31a93c31993c31533431093030c01c307024306025305019305628303328303028303c3830100d30193c300c382ff92c2ff6322ff6202ff31c2fec382fc92c2fc0362fc01e2fc93c2fb03c2fbc382fa92c2fa6322fa6252fa6202fa3362fa32a2fa3142fa0322fac382f792c2f76362f76202f793c2f60342f50282f501c2f5c382f392c2f36362f36202f33362f33142f30362f30082f303c2ecc382ea92c2ea6362ea6202ea31c2e803c2e8c382e792c2e76362e76202e73362e73142e731c2e601c2e63342e49302e10282dbc382d992c2d96362d96202d93362d93142d902a2d90182d80192d76282d50282d5c382d300d2d3c382d292c2d26202d293c2d103c2d1c382d092c2d06322d06252d06202d03362d032a2d00322d03282cfc382ce92c2ce6362ce6202ce3362ce6282cdc382cc92c2cc6362cc0362cc93c2cb0342ca0282cac382c892c2c86362c86202c83362c80362c80112c80082c86282c70282c73282c431c2c43342c203c2c19302c003c2c00242bf0302bd0302bc6282b401c2a863c2a50342a262829fc3829e92c29e62a29e32a29e02a29e03c29d63029c03429193c28ec3828c92c28c63628c62028c32828a01828163c27c93027931c27903427864027733c27493c27031c26fc3826e92c26e63626e33626e31d26e31426e31c26d33c26193c25e63c25e31c25dc3825b92c25b63625b33625b31d25b31425b01225b01825903025803425504025232825131c25163c24101c23e32823d02823c63c23564023431c23433423301c23232823133c22b33022a62821f32821fc3821e92c21e62a21e32a21e03c21d63021c63021b93c21a93c21901c21392c20f31d20f31420f92c20e62020e31420e62820d32820d92c20c31d20c31420c9301f8c381f392c1f36361f36201f33361f33141f36281f23281f23281f1c381f092c1f06361f03361f031d1f03141f093c1eb6281e993c1d93281d831c1d80281d36301d063c1cd0281cc01c1cc01c1ca0101ca3281bcc381af92c1af6361af6201af3361af32a1af01a1af01c1ae0341ab0401a892c1a392c1a132a1a193419c63419c33419c02519603419402819401e18f31c18c01c18cc3818992c18901c18662818302818302817e02617b03c17a31c17901c179c38177930176034176c3817592c175029175c3817492c174620174329174319174314174c3817392c17331417333417201c17103c16f024169025168628166328166028166c38164c3816292c16262016201c15fc3815d92c15d03615dc3815c92c15c62515c62015c32515c31415cc3815b93615b92c15b62015b33615b31915b31415b00c15800d157628155328155c38153c3815292c15262015292c14462014431414462814332814392c14231d14231414263013b93c13832812dc3812492c12463612462012433612432a12401a12401c12301e12201212203612101e12102a12001e12004211e02a11e04111c01e11c01211c00e11c03211b04811a34c11802811801c118f4411702911702811701e11701d11701c117008117f4411692d11592c11532b11502b115027115c3811463611403111492d11392c11332a11302b113027113c3811292d11192c11102b11100c11003d10f02510f00d10fc3810d33d10df4c10c93410c63410c33410c03410c93410b63510b63410b33510b33410b03510bc4010ac3810993510903d10934c108040108034108028108f4410601910663c105f44104c4210431c103040103f44102c3e10204210201e10201a10100e10102510001b10000f100f440ffc380ff33d0ff3410fe0340fe02a0fe0280fe01e0fef440fd3250fdf440fc0420fcf440fb33e0fb31e0fb31d0fb0420fb02a0fb02a0fa0260fa01e0fa0120fa00e0fa02b0f90270f901f0f901e0f90130f900f0f9f440f7c380f792c0f703d0f7f440f6c380f69420f69410f66200f631e0f631d0f631c0f601e0f601d0f601c0f6f440f5c380f56320f503d0f5f440f4c380f49420f493e0f49360f40420f403e0f40360f401e0f40120f400e0f4c390f3c380f392c0f30370f30330f302b0f301f0f30130f300f0f3f440f2c380f292c0f263d0f26350f26310f26200f203d0f2f440f1c380f192c0f163e0f163d0f163c0f16350f16200f13350f1f440f0c380f092c0f06410f03420f03410f002a0f001e0f00080f00360ee0320ee0120ee00e0ee0320ed0480ecc4c0eb6280eb0280ebf440ea92c0ea62a0ea6280ea32a0ea02a0ea0290ea0280ea93c0e9f440e8c480e7c3c0e704c0e70480e70400e701c0e7f440e6c380e60410e603d0e60350e601d0e6f440e5c380e592c0e56350e56310e56250e56200e5f440e4c380e46310e46200e49480e36400e394c0e234c0e20280e2f440e1c380e19420e10360e10290e10280e10080e102a0e00260e00120e000e0e002b0df0270df0130df00f0dfc390de0260def440ddc380dd92c0dd03e0dd03d0dd03c0ddf440dcc380dc9420dc9410dc6200dc31e0dc31c0dc01e0dc01d0dc01c0dcf440dbc380db6320db03d0dbc390dac380da9370da9330daf440d9c380d99420d993e0d99360d99310d99300d90420d903e0d90360d90350d90340d90120d900e0d9c390d8c380d892c0d80370d80330d802b0d80290d80130d800f0d8c390d7c380d792d0d792c0d76200d73370d73330d732b0d73290d73270d731f0d73190d73150d73140d70370d70330d7c390d6c380d692d0d692c0d63370d63330d632b0d63270d63150d63140d60370d60330d6f440d5c380d592c0d563e0d563d0d563c0d56350d56250d56200d53360d532a0d5f440d4c380d49310d492c0d46420d46400d46360d43420d43410d402a0d401d0d401c0d40080d403c0d303d0d20480d1f440d0c380d003e0d003d0d003c0d0f4c0cf6340cff440cd0420cd01d0cd0120cd00e0cdf4c0cb6280cb0280cb01c0caf440c9c420c901d0c9f440c8c380c89420c893e0c89360c892c0c86200c83420c8f440c7c380c793d0c79360c79310c792c0c763e0c763d0c76310c76200c73420c73360c73400c50280c5f440c4c380c49420c46420c40420c40290c40280c40080c40320c30260c30240c300e0c30330c20270c20250c200f0c2f440c1c380c163d0c13420c103d0c1c410c06290c06280c03280c00290c00280c0f440bfc420bfc3e0bf0420bf02a0bf0260bf0120bf00e0bfc390bec380be0370be0330be02b0be0270be0130be00f0bef440bdc380bd93d0bd92c0bd03d0bdc390bcc380bc92c0bc6370bc6330bc62b0bc6210bc6200bc0370bc0330bcc380bb9410bb6360bb01d0bbf440bac420bac380ba92c0ba6420ba0310baf440b9c380b99420b99360b99350b96420b96200b901e0b901d0b901c0b9f440b8c380b89420b893e0b89360b89320b80420b80360b80320b80120b800e0b8c390b7c380b79370b79330b792d0b792c0b70370b70360b70330b702b0b70270b70130b700f0b7c390b6c380b692c0b66370b66330b662b0b66250b66210b66200b63250b631f0b631b0b63150b63140b60370b60330b60310b6c390b5c380b59370b59360b59330b592d0b592c0b56370b56330b56210b56200b53370b53360b53330b531b0b53190b53150b53140b502b0b50270b50250b5f440b4c380b49320b492c0b46420b46360b46200b43420b43360b4f440b3c380b39420b392c0b36420b36360b332a0b33290b30420b30360b30080b30320b201a0b200c0b20330b101b0b100d0b1f440b0c380b033d0b0c410af6280af3290af3280aff440aec420aec3e0ae0420ae01e0ae01a0aec390adc380ad0370ad0330ad01f0ad01b0adc390acc380ac92c0ac6370ac6330ac62b0ac6210ac6200ac3370ac3330ac0340ab0410aa0360aa0350aa0340aa0320aa01e0aa00e0a9c4c0a76280a73280a7f440a6c380a692c0a662a0a632a0a602a0a6f440a592c0a562a0a56280a532a0a53290a53280a502a0a5c380a492d0a492c0a462a0a432b0a432a0a402b0a402a0a4f480a393c0a30480a3c480a204c0a20480a200c0a2f440a1c380a10410a103e0a103d0a103c0a100d0a1f440a0c380a06320a06310a06300a06200a003e0a094809f93c09f93c09e04809ef4409dc3809d63209d63109d63009d62009d34209d03e09dc4809c94809cf4409bc3809b93e09b93d09b93c09b92c09b64109b63d09b63609b62009b33609b32a09bf4409ac3809a93e09a93d09a93c09a92c09a63609a01009901109801009833c097c3809692c09663609602a096c38095f44094c3e094c38094629094620094c3809392c09332909331d09331409392d09292c09232b09231d09231409202709292d09192c09162b09162709162109162009132b09131f091314091c3809063609063209062909062809062009033609032809092d08f92c08f32b08f32708f31d08f31508f31408f00f08f03c08e03008e00c08e03d08d03108d01908d00d08df4408bc3808bf4c08a63408a33408af4408804208803508801e088011088048087f44086c3808693108692c08603e08603d086628085328085010084f44083c4208304208303108301108300e083f44082c3808294208293e08293608293108292c082636082620082042082c48081f44080c3808094208093e08093608093108092c08063608063108062008034208033608004208003c07ef4407dc4207dc3807d94207d92c07d64207d63507d63107d62007d34207d32a07d01e07df4407cc4207cc3807c94207c92c07c64207cc4c07b94807bf4407ac3807a93d07a93107a92c07a63e07a63d07a63607a62007a33607a03607a01107a00807a03407902807901c07900c07802507700d077934075634075334075335074334074f44072019072012072011072f44071c3807193e07192c07104207103e071c48070c3c070348070048070f4406fc3806f93e06f93106f93006f92c06f64206f63606f33e06f04206f03e06ff4406dc3e06dc3806d94206d92c06d64206d63606d02a06d02606df4406cc3e06cc3806c94206c34006a33406a32806af44068c3806894206892c06864206834206831d068314068f44067c38067942067642067629067620067342067c48066c3c066f44065c3806593e06593d06593c06593106592c06564206563606534206533606531d06531406503d06503106502a06502906534c064034064028064f44063c3e063c3806394206392c06364206362006333606333506304206303e063c39062c3806293706293306292d06292c06263706263606263306262106262006233706233606232b06231f06231406203706203306202b06202a062934061634061034061f44060c38060942060642060629060628060620060342060328060036060f4405fc3e05fc3805f94205f64205f62905f62005f33605f33505f04205f03e05f02905f02805fc3905ec3805e93705e93305e92d05e92c05e63605e33705e33605e33305e31d05e31505e31405e03705e03305e02b05e02a05e00f05e33405d32805d01805df4405cc3e05c94205c64205c62905c62005c33605c33505c04205c03105c01e05c01905c00d05c02405b02505a64805993405863405833405803405802805702405700c057f4405602905602505600d056f44055c3805592c05564205563e055c48054f44053c3805393e05393d05393c05392c05363605394c052634052f44050c42050c3805092c05064205094004f63404ff4404ec3e04ec3804e94204e64204e62904e62804e62004e31e04ef4404cc3804c94204c04204c03604c03204c01d04cf4404bc3804b93104b92c04b64204b63604b33604b33104b32a04b32604b31404b03e04b03d04bf4404ac4204ac3804a92c04a64204a34204a33204a33004a32604a32504a31404a03204a03104ac4804904004803404801c048630047f44046c3804694204692c04664204634204632604632504632404631404604204602a04603404501c04500c04402504301904300d04334804204804293404163404133404103404101004000c040f4403f01d03f01903f01103f00d03ff4403ec3803e92c03e34203e33e03e04203e03e03e34803d04803df4403cc3803c93103c92c03c64203c63603c34203c33e03c04203c03e03c33c03b03c03bf4403ac3803a94203a92c03a64203a63603a32a03a32603a02a03a02603af44039c38039942039c48038c3803793e03793d03793c03792c03763603733603731d03731403764c036340036334036328036010036c3803562903562003533603533403532803531e03531c03501103503c034f44033c4203394203392c03364203334203331d033314033031033640032334032328032010032f44031c3e031c3803194203164203162903162003134203132903132803131e03131d03131c031011031f4402fc3802f94202f64202f63602f63202f34202f33602f34002ec3802d93d02d92c02d63602d33602d31d02d31402d03502d02a02d34c02c03402c02802c01c02c33c02b33402bf4402ac4202ac3802a93e02a92c02a64202a34202a31d02a31402a04202a03102a02902a02602a01202a63c02934002901c029f44028c42028c3802894202864202862902862002833102804202801e02801202801102800802863402731c027f44026c3802694202664202663602663202634202632802603602601102603202500e02503302401902400f024f44023c3802303d023c41022628022329022328022029022028022f44021c42021c3e02104202101e02101202100e021c39020c3802003702003302001f02001302000f020c3901fc3801f92c01f63701f63301f62b01f62101f62001f33701f03701f03301ff4401ec3801e93d01e93101e92c01e64201e63601e03d01ec3901dc3801d92c01d63701d63301d62b01d62501d62101d62001d33601d32a01d03701d03301df4401cc4201cc3801c92c01c64201c34201c03101cc3901bc3801b93701b93301b92d01b92c01b63701b63601b63301b62b01b62701b62101b62001b33601b32a01b01f01b01b01bc3901ac3801a93701a93301a92d01a92c01a63601af44019c3801993d01992c01963601933601931d019314019c3801862901862001834101803601802801801e01801c018f44017c42017c3801793e01792c01764201734201731d017314017042017f44016c42016c3801694201664201662901662001633601633501604201601e016008016f44015c3801594201564201563601563201534201532801503601503201400e01403301301901300f013f45012f44012c3801234301204301203f01203d012c41011628011329011328011029011028011f45010f44010c43010c42010c3f010c3e01004301004201003f01001f01001e01001301001201000f01000e010c3900fc3800f03700f03300f01f00f01300f00f00fc3900ec3800e92c00e63700e63300e62b00e62100e62000e33700e03700e03300ef4500df4400dc3800d94300d93f00d93d00d93700d93100d92d00d92c00d64200d63600d04300d03f00d03d00dc3900cc3800c92c00c63700c63300c62b00c62500c62100c62000c33600c32a00c03700c03300cf4500bf4400bc4300bc4200bc3f00bc3900bc3800b94300b93f00b92d00b92c00b64200b34200b03700b03300b03100bc3900ac3800a93700a93300a92d00a92c00a63700a63600a63300a62b00a62700a62100a62000a33600a32a00a01f00a01b00ac39009c3800993700993300992d00992c009636009f45008f44008c3800894300893f00893e00893d00893c00893700892d00892c00863600834300833700833600832b00831d008314008c39007c3800763700762900762000734100703600703400702800701e00701c007f45006f44006c43006c42006c3f006c39006c3800694300694200693f00692d00692c00664200634300634200633700632b00631d00631400604300604200603f006f45005f44005c43005c3f005c3e005c39005c3800594200564300564200563700562900562000534300533f00533700533600533500504300504200503f00502900502800501f00501e00501d00501c005009005008005f45004f44004c43004c3f004c39004c3800494200464300464200463f00463700463600463300463200462100462000434200433600404300403f004037004036004033004f45003f44003c43003c3f003c39003c3800394200364300364200363700362900362000334300334200333f00333e00333700333600333300333200331f00331e00304300304200303f00303700303600303300303200301f00301e003c39002c3800293700293300292d00292c00263600233700233600232b00231d00231400203700203300202b002027002013002c39001c3800193700193300192d00192c00163600133700133600132b00131d00131400103700103300102b00102700101300100900100800101f000 i
def s3Tags := dagTraceTags s3Mask 128 (dagTagBases s3StockWords 0xfffffffffffffff00000000000000000ff8000000000000ffffffffffffe0000007fffffffe0000ffff800000001ffff007fffc0001ffff00007fffc00000000 0xf07ff83ffc1ffe0fff07ff83ffc1ffe0087f843fc21fe10ff087f843fc21fe10c478623c311e188f0c478623c311e188a6665333299994ccca6665333299994cf7557baabdd55eeaaf7557baabdd55ee 128) 9 s3Data
def s3States := dagTrace s3Mask s3StockWords 9 s3Data
def s3MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s3Moves := dagMoves s3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Autos : DagMovesOK s3Mask s3Goal 64 s3Moves := dagMovesOfCheck (by decide +kernel)
def s3Check := dagCheckNode s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) 2636 s3States s3Moves s3Links s3Sample s3Tags
def s3RootAt (token : Nat) : Bool :=
  let s := rootState s3StockWords 9 token
  !dagAllowedRoot s3Witnesses s.2.1 || dagLocal s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s ||
  dagRef 2636 s3States s3Moves s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock0 : treeBlock 0 32 s3RootAt = true := by decide +kernel
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 2636 s3States s3Moves s3Links 0) s3StockWords 9 = true := s3RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block16 : treeBlock 16 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block32 : treeBlock 32 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block48 : treeBlock 48 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block64 : treeBlock 64 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block80 : treeBlock 80 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block96 : treeBlock 96 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block112 : treeBlock 112 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block128 : treeBlock 128 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block144 : treeBlock 144 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block160 : treeBlock 160 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block176 : treeBlock 176 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block192 : treeBlock 192 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block208 : treeBlock 208 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block224 : treeBlock 224 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block240 : treeBlock 240 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block256 : treeBlock 256 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block272 : treeBlock 272 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block288 : treeBlock 288 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block304 : treeBlock 304 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block320 : treeBlock 320 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block336 : treeBlock 336 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block352 : treeBlock 352 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block368 : treeBlock 368 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block384 : treeBlock 384 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block400 : treeBlock 400 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block416 : treeBlock 416 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block432 : treeBlock 432 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block448 : treeBlock 448 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block464 : treeBlock 464 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block480 : treeBlock 480 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block496 : treeBlock 496 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block512 : treeBlock 512 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block528 : treeBlock 528 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block544 : treeBlock 544 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block560 : treeBlock 560 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block576 : treeBlock 576 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block592 : treeBlock 592 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block608 : treeBlock 608 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block624 : treeBlock 624 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block640 : treeBlock 640 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block656 : treeBlock 656 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block672 : treeBlock 672 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block688 : treeBlock 688 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block704 : treeBlock 704 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block720 : treeBlock 720 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block736 : treeBlock 736 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block752 : treeBlock 752 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block768 : treeBlock 768 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block784 : treeBlock 784 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block800 : treeBlock 800 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block816 : treeBlock 816 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block832 : treeBlock 832 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block848 : treeBlock 848 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block864 : treeBlock 864 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block880 : treeBlock 880 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block896 : treeBlock 896 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block912 : treeBlock 912 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block928 : treeBlock 928 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block944 : treeBlock 944 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block960 : treeBlock 960 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block976 : treeBlock 976 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block992 : treeBlock 992 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1008 : treeBlock 1008 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1024 : treeBlock 1024 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1040 : treeBlock 1040 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1056 : treeBlock 1056 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1072 : treeBlock 1072 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1088 : treeBlock 1088 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1104 : treeBlock 1104 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1120 : treeBlock 1120 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1136 : treeBlock 1136 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1152 : treeBlock 1152 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1168 : treeBlock 1168 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1184 : treeBlock 1184 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1200 : treeBlock 1200 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1216 : treeBlock 1216 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1232 : treeBlock 1232 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1248 : treeBlock 1248 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1264 : treeBlock 1264 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1280 : treeBlock 1280 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1296 : treeBlock 1296 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1312 : treeBlock 1312 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1328 : treeBlock 1328 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1344 : treeBlock 1344 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1360 : treeBlock 1360 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1376 : treeBlock 1376 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1392 : treeBlock 1392 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1408 : treeBlock 1408 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1424 : treeBlock 1424 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1440 : treeBlock 1440 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1456 : treeBlock 1456 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1472 : treeBlock 1472 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1488 : treeBlock 1488 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1504 : treeBlock 1504 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1520 : treeBlock 1520 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1536 : treeBlock 1536 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1552 : treeBlock 1552 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1568 : treeBlock 1568 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1584 : treeBlock 1584 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1600 : treeBlock 1600 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1616 : treeBlock 1616 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1632 : treeBlock 1632 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1648 : treeBlock 1648 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1664 : treeBlock 1664 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1680 : treeBlock 1680 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1696 : treeBlock 1696 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1712 : treeBlock 1712 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1728 : treeBlock 1728 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1744 : treeBlock 1744 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1760 : treeBlock 1760 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1776 : treeBlock 1776 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1792 : treeBlock 1792 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1808 : treeBlock 1808 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1824 : treeBlock 1824 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1840 : treeBlock 1840 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1856 : treeBlock 1856 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1872 : treeBlock 1872 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1888 : treeBlock 1888 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1904 : treeBlock 1904 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1920 : treeBlock 1920 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1936 : treeBlock 1936 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1952 : treeBlock 1952 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1968 : treeBlock 1968 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block1984 : treeBlock 1984 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2000 : treeBlock 2000 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2016 : treeBlock 2016 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2032 : treeBlock 2032 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2048 : treeBlock 2048 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2064 : treeBlock 2064 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2080 : treeBlock 2080 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2096 : treeBlock 2096 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2112 : treeBlock 2112 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2128 : treeBlock 2128 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2144 : treeBlock 2144 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2160 : treeBlock 2160 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2176 : treeBlock 2176 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2192 : treeBlock 2192 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2208 : treeBlock 2208 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2224 : treeBlock 2224 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2240 : treeBlock 2240 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2256 : treeBlock 2256 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2272 : treeBlock 2272 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2288 : treeBlock 2288 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2304 : treeBlock 2304 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2320 : treeBlock 2320 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2336 : treeBlock 2336 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2352 : treeBlock 2352 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2368 : treeBlock 2368 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2384 : treeBlock 2384 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2400 : treeBlock 2400 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2416 : treeBlock 2416 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2432 : treeBlock 2432 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2448 : treeBlock 2448 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2464 : treeBlock 2464 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2480 : treeBlock 2480 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2496 : treeBlock 2496 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2512 : treeBlock 2512 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2528 : treeBlock 2528 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2544 : treeBlock 2544 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2560 : treeBlock 2560 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2576 : treeBlock 2576 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2592 : treeBlock 2592 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2608 : treeBlock 2608 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block2624 : treeBlock 2624 12 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 2636 s3Check = true := (@treeBlock_merge 0 1312 1324 _ (@treeBlock_merge 0 656 656 _ (@treeBlock_merge 0 320 336 _ (@treeBlock_merge 0 160 160 _ (@treeBlock_merge 0 80 80 _ (@treeBlock_merge 0 32 48 _ (@treeBlock_merge 0 16 16 _ s3Block0 s3Block16) (@treeBlock_merge 32 16 32 _ s3Block32 (@treeBlock_merge 48 16 16 _ s3Block48 s3Block64))) (@treeBlock_merge 80 32 48 _ (@treeBlock_merge 80 16 16 _ s3Block80 s3Block96) (@treeBlock_merge 112 16 32 _ s3Block112 (@treeBlock_merge 128 16 16 _ s3Block128 s3Block144)))) (@treeBlock_merge 160 80 80 _ (@treeBlock_merge 160 32 48 _ (@treeBlock_merge 160 16 16 _ s3Block160 s3Block176) (@treeBlock_merge 192 16 32 _ s3Block192 (@treeBlock_merge 208 16 16 _ s3Block208 s3Block224))) (@treeBlock_merge 240 32 48 _ (@treeBlock_merge 240 16 16 _ s3Block240 s3Block256) (@treeBlock_merge 272 16 32 _ s3Block272 (@treeBlock_merge 288 16 16 _ s3Block288 s3Block304))))) (@treeBlock_merge 320 160 176 _ (@treeBlock_merge 320 80 80 _ (@treeBlock_merge 320 32 48 _ (@treeBlock_merge 320 16 16 _ s3Block320 s3Block336) (@treeBlock_merge 352 16 32 _ s3Block352 (@treeBlock_merge 368 16 16 _ s3Block368 s3Block384))) (@treeBlock_merge 400 32 48 _ (@treeBlock_merge 400 16 16 _ s3Block400 s3Block416) (@treeBlock_merge 432 16 32 _ s3Block432 (@treeBlock_merge 448 16 16 _ s3Block448 s3Block464)))) (@treeBlock_merge 480 80 96 _ (@treeBlock_merge 480 32 48 _ (@treeBlock_merge 480 16 16 _ s3Block480 s3Block496) (@treeBlock_merge 512 16 32 _ s3Block512 (@treeBlock_merge 528 16 16 _ s3Block528 s3Block544))) (@treeBlock_merge 560 48 48 _ (@treeBlock_merge 560 16 32 _ s3Block560 (@treeBlock_merge 576 16 16 _ s3Block576 s3Block592)) (@treeBlock_merge 608 16 32 _ s3Block608 (@treeBlock_merge 624 16 16 _ s3Block624 s3Block640)))))) (@treeBlock_merge 656 320 336 _ (@treeBlock_merge 656 160 160 _ (@treeBlock_merge 656 80 80 _ (@treeBlock_merge 656 32 48 _ (@treeBlock_merge 656 16 16 _ s3Block656 s3Block672) (@treeBlock_merge 688 16 32 _ s3Block688 (@treeBlock_merge 704 16 16 _ s3Block704 s3Block720))) (@treeBlock_merge 736 32 48 _ (@treeBlock_merge 736 16 16 _ s3Block736 s3Block752) (@treeBlock_merge 768 16 32 _ s3Block768 (@treeBlock_merge 784 16 16 _ s3Block784 s3Block800)))) (@treeBlock_merge 816 80 80 _ (@treeBlock_merge 816 32 48 _ (@treeBlock_merge 816 16 16 _ s3Block816 s3Block832) (@treeBlock_merge 848 16 32 _ s3Block848 (@treeBlock_merge 864 16 16 _ s3Block864 s3Block880))) (@treeBlock_merge 896 32 48 _ (@treeBlock_merge 896 16 16 _ s3Block896 s3Block912) (@treeBlock_merge 928 16 32 _ s3Block928 (@treeBlock_merge 944 16 16 _ s3Block944 s3Block960))))) (@treeBlock_merge 976 160 176 _ (@treeBlock_merge 976 80 80 _ (@treeBlock_merge 976 32 48 _ (@treeBlock_merge 976 16 16 _ s3Block976 s3Block992) (@treeBlock_merge 1008 16 32 _ s3Block1008 (@treeBlock_merge 1024 16 16 _ s3Block1024 s3Block1040))) (@treeBlock_merge 1056 32 48 _ (@treeBlock_merge 1056 16 16 _ s3Block1056 s3Block1072) (@treeBlock_merge 1088 16 32 _ s3Block1088 (@treeBlock_merge 1104 16 16 _ s3Block1104 s3Block1120)))) (@treeBlock_merge 1136 80 96 _ (@treeBlock_merge 1136 32 48 _ (@treeBlock_merge 1136 16 16 _ s3Block1136 s3Block1152) (@treeBlock_merge 1168 16 32 _ s3Block1168 (@treeBlock_merge 1184 16 16 _ s3Block1184 s3Block1200))) (@treeBlock_merge 1216 48 48 _ (@treeBlock_merge 1216 16 32 _ s3Block1216 (@treeBlock_merge 1232 16 16 _ s3Block1232 s3Block1248)) (@treeBlock_merge 1264 16 32 _ s3Block1264 (@treeBlock_merge 1280 16 16 _ s3Block1280 s3Block1296))))))) (@treeBlock_merge 1312 656 668 _ (@treeBlock_merge 1312 320 336 _ (@treeBlock_merge 1312 160 160 _ (@treeBlock_merge 1312 80 80 _ (@treeBlock_merge 1312 32 48 _ (@treeBlock_merge 1312 16 16 _ s3Block1312 s3Block1328) (@treeBlock_merge 1344 16 32 _ s3Block1344 (@treeBlock_merge 1360 16 16 _ s3Block1360 s3Block1376))) (@treeBlock_merge 1392 32 48 _ (@treeBlock_merge 1392 16 16 _ s3Block1392 s3Block1408) (@treeBlock_merge 1424 16 32 _ s3Block1424 (@treeBlock_merge 1440 16 16 _ s3Block1440 s3Block1456)))) (@treeBlock_merge 1472 80 80 _ (@treeBlock_merge 1472 32 48 _ (@treeBlock_merge 1472 16 16 _ s3Block1472 s3Block1488) (@treeBlock_merge 1504 16 32 _ s3Block1504 (@treeBlock_merge 1520 16 16 _ s3Block1520 s3Block1536))) (@treeBlock_merge 1552 32 48 _ (@treeBlock_merge 1552 16 16 _ s3Block1552 s3Block1568) (@treeBlock_merge 1584 16 32 _ s3Block1584 (@treeBlock_merge 1600 16 16 _ s3Block1600 s3Block1616))))) (@treeBlock_merge 1632 160 176 _ (@treeBlock_merge 1632 80 80 _ (@treeBlock_merge 1632 32 48 _ (@treeBlock_merge 1632 16 16 _ s3Block1632 s3Block1648) (@treeBlock_merge 1664 16 32 _ s3Block1664 (@treeBlock_merge 1680 16 16 _ s3Block1680 s3Block1696))) (@treeBlock_merge 1712 32 48 _ (@treeBlock_merge 1712 16 16 _ s3Block1712 s3Block1728) (@treeBlock_merge 1744 16 32 _ s3Block1744 (@treeBlock_merge 1760 16 16 _ s3Block1760 s3Block1776)))) (@treeBlock_merge 1792 80 96 _ (@treeBlock_merge 1792 32 48 _ (@treeBlock_merge 1792 16 16 _ s3Block1792 s3Block1808) (@treeBlock_merge 1824 16 32 _ s3Block1824 (@treeBlock_merge 1840 16 16 _ s3Block1840 s3Block1856))) (@treeBlock_merge 1872 48 48 _ (@treeBlock_merge 1872 16 32 _ s3Block1872 (@treeBlock_merge 1888 16 16 _ s3Block1888 s3Block1904)) (@treeBlock_merge 1920 16 32 _ s3Block1920 (@treeBlock_merge 1936 16 16 _ s3Block1936 s3Block1952)))))) (@treeBlock_merge 1968 336 332 _ (@treeBlock_merge 1968 160 176 _ (@treeBlock_merge 1968 80 80 _ (@treeBlock_merge 1968 32 48 _ (@treeBlock_merge 1968 16 16 _ s3Block1968 s3Block1984) (@treeBlock_merge 2000 16 32 _ s3Block2000 (@treeBlock_merge 2016 16 16 _ s3Block2016 s3Block2032))) (@treeBlock_merge 2048 32 48 _ (@treeBlock_merge 2048 16 16 _ s3Block2048 s3Block2064) (@treeBlock_merge 2080 16 32 _ s3Block2080 (@treeBlock_merge 2096 16 16 _ s3Block2096 s3Block2112)))) (@treeBlock_merge 2128 80 96 _ (@treeBlock_merge 2128 32 48 _ (@treeBlock_merge 2128 16 16 _ s3Block2128 s3Block2144) (@treeBlock_merge 2160 16 32 _ s3Block2160 (@treeBlock_merge 2176 16 16 _ s3Block2176 s3Block2192))) (@treeBlock_merge 2208 48 48 _ (@treeBlock_merge 2208 16 32 _ s3Block2208 (@treeBlock_merge 2224 16 16 _ s3Block2224 s3Block2240)) (@treeBlock_merge 2256 16 32 _ s3Block2256 (@treeBlock_merge 2272 16 16 _ s3Block2272 s3Block2288))))) (@treeBlock_merge 2304 160 172 _ (@treeBlock_merge 2304 80 80 _ (@treeBlock_merge 2304 32 48 _ (@treeBlock_merge 2304 16 16 _ s3Block2304 s3Block2320) (@treeBlock_merge 2336 16 32 _ s3Block2336 (@treeBlock_merge 2352 16 16 _ s3Block2352 s3Block2368))) (@treeBlock_merge 2384 32 48 _ (@treeBlock_merge 2384 16 16 _ s3Block2384 s3Block2400) (@treeBlock_merge 2416 16 32 _ s3Block2416 (@treeBlock_merge 2432 16 16 _ s3Block2432 s3Block2448)))) (@treeBlock_merge 2464 80 92 _ (@treeBlock_merge 2464 32 48 _ (@treeBlock_merge 2464 16 16 _ s3Block2464 s3Block2480) (@treeBlock_merge 2496 16 32 _ s3Block2496 (@treeBlock_merge 2512 16 16 _ s3Block2512 s3Block2528))) (@treeBlock_merge 2544 48 44 _ (@treeBlock_merge 2544 16 32 _ s3Block2544 (@treeBlock_merge 2560 16 16 _ s3Block2560 s3Block2576)) (@treeBlock_merge 2592 16 28 _ s3Block2592 (@treeBlock_merge 2608 16 12 _ s3Block2608 s3Block2624))))))))
theorem s3Known : Known s3Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s1Stock) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 10 := by
  apply lowerDag _ _ _ _ s3Autos _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · simp only [s3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s4Mask : Nat := 0xffffffffffffffff
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 3, 4, 5]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 11, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s4Sample : (Nat × Nat) := (0x1e034760d1d034720d1c0346e0d1b0346a0d1a034660d19034620d180345e0d16834560d148344e0d12834460d10834300d0b834260d08834200d07834160d04834100d03834060d00834000d1f8307c0c1e830780c1d830740c1c830700c1b8306c0c1a830680c19830640c18830600c178305a0c15830520c138304a0c11830420c0c0302e0c09830220c080301e0c05830120c040300e0c01830020c000307e0a1f0287a0a1e028760a1d028720a1c0286e0a1b0286a0a1a028660a19028620a180285e0a16828560a148284e0a12828460a10828300a0b828260a08828200a07828160a04828100a03828060a00828000a1f8187c061e81878061d81874061c81870061b8186c061a8186806198186406188186006178185a06158185206138184a061181842060c0182e06098182206080181e06058181206040180e06018180206000187e051f0147a051e01476051d01472051c0146e051b0146a051a0146605190146205180145e05168145605148144e051281446051081430050b81426050881420050781416050481410050381406050081400051f8107c041e81078041d81074041c81070041b8106c041a8106804198106404188106004178105a04158105204138104a041181042040c0102e04098102204080101e04058101204040100e04018100204000107e021f0087a021e00876021d00872021c0086e021b0086a021a0086602190086202180085e02168085602148084e021280846021080830020b8082602088082002078081602048081002038080602008080002, 256)
def s4Witnesses := unpackWitnesses s4StockWords []
def s4Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s4Tags := dagTraceTags s4Mask 256 (dagTagBases s4StockWords 0xfffffffffffffffffffffffffff0000000000000000000000000000000000000fffffffffffffffffe000000000fffffffffffffffffffffffffffe000000000000000000000000001ffffffffffffffffff8000000000000000001fffffffffffffffffc0000000000000000000000000007ffffffffc000000000000000000 0xfffff8003fffffc001fffffe000ffffff0007fffff8003fffffc001fffffe000fff807c03fffc03e01fffe01f00ffff00f807fff807c03fffc03e01fffe01f00f807843c3fc03c21e1fe01e10f0ff00f08787f807843c3fc03c21e1fe01e10f0878662223c3c331111e1e198888f0f0cc4447878662223c3c331111e1e1988886665533333332a9999999954cccccccaa66666665533333332a9999999954ccc5557fbbbaaaabfdddd5555feeeeaaaaff77755557fbbbaaaabfdddd5555feeee 256) 10 s4Data
def s4States := dagTrace s4Mask s4StockWords 10 s4Data
def s4MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s4Moves := dagMoves s4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Autos : DagMovesOK s4Mask s4Goal 64 s4Moves := dagMovesOfCheck (by decide +kernel)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 0 s4States s4Moves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4StockWords 10 token
  !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 0 s4States s4Moves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 64 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 0 s4States s4Moves s4Links 0) s4StockWords 10 = true := s4RootBlock0
theorem s4Blocks : treeBlock 0 0 s4Check = true := rfl
theorem s4Known : Known s4Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 11 := by
  apply lowerDag _ _ _ _ s4Autos _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · simp only [s4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
end PEqualNP.Outside.V_meta_126787__k11

open PEqualNP.Outside.V_meta_126787__k11 in
theorem PEqualNP.Outside.V_meta_126787__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93827829625972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93827829625972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  refine ⟨upper, ?_⟩
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0x5555fe747474
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s4Stock
  exact hcsLower (n := 6) raw goal 11 _ (by decide +kernel) (by decide +kernel) root t h
