import Canon.Topology.ThreeManifold.HeegaardFloer.PointedDiagram
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

namespace PointedHeegaardDiagram.Sanity

open Relation

namespace Plumbing

/-- One growth step of a finite set along a relation. -/
def grow {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (s : Finset α) : Finset α :=
  s ∪ Finset.univ.filter (fun b => ∃ c ∈ s, r c b)

/-- The points reached from `a` in at most `n` steps of `r`. -/
def reach {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (a : α) (n : ℕ) : Finset α :=
  (grow r)^[n] {a}

theorem reach_succ {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (a : α) (n : ℕ) : reach r a (n + 1) = grow r (reach r a n) :=
  Function.iterate_succ_apply' (f := grow r) n {a}

theorem mem_reach_self {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] (a : α) (n : ℕ) : a ∈ reach r a n := by
  induction n with
  | zero => exact Finset.mem_singleton_self a
  | succ n ih => rw [reach_succ]; exact Finset.mem_union_left _ ih

theorem reflTransGen_of_mem_reach {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] {a b : α} {n : ℕ} (h : b ∈ reach r a n) : ReflTransGen r a b := by
  induction n generalizing b with
  | zero =>
    have h' : b ∈ ({a} : Finset α) := h
    rw [Finset.mem_singleton] at h'
    subst h'
    exact .refl
  | succ n ih =>
    rw [reach_succ, grow, Finset.mem_union, Finset.mem_filter] at h
    rcases h with h | ⟨_, c, hc, hcb⟩
    · exact ih h
    · exact (ih hc).tail hcb

theorem mem_reach_of_reflTransGen {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] {a b : α} {n : ℕ} (hc : reach r a (n + 1) ⊆ reach r a n)
    (h : ReflTransGen r a b) : b ∈ reach r a n := by
  induction h with
  | refl => exact mem_reach_self r a n
  | tail _ hbc ih =>
    apply hc
    rw [reach_succ, grow]
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, _, ih, hbc⟩)

/-- The symmetric closure of a relation. -/
abbrev symmClosure {α : Type} (r : α → α → Prop) : α → α → Prop := fun x y => r x y ∨ r y x

instance {α : Type} (r : α → α → Prop) [DecidableRel r] : DecidableRel (symmClosure r) :=
  fun _ _ => instDecidableOr

theorem reflTransGen_symmClosure_symm {α : Type} (r : α → α → Prop) {a b : α}
    (h : ReflTransGen (symmClosure r) a b) : ReflTransGen (symmClosure r) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ReflTransGen.head (Or.symm hbc) ih

theorem eqvGen_iff_reflTransGen {α : Type} (r : α → α → Prop) {a b : α} :
    EqvGen r a b ↔ ReflTransGen (symmClosure r) a b := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact .single (Or.inl h)
    | refl x => exact .refl
    | symm x y _ ih => exact reflTransGen_symmClosure_symm r ih
    | trans x y z _ _ h1 h2 => exact h1.trans h2
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hbc ih =>
      rcases hbc with h | h
      · exact .trans _ _ _ ih (.rel _ _ h)
      · exact .trans _ _ _ ih (.symm _ _ (.rel _ _ h))

theorem eqvGen_of_imp {α : Type} {r s : α → α → Prop} (h : ∀ x y, r x y → EqvGen s x y)
    {a b : α} (hab : EqvGen r a b) : EqvGen s a b := by
  induction hab with
  | rel x y hxy => exact h x y hxy
  | refl x => exact .refl x
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ h1 h2 => exact .trans _ _ _ h1 h2

theorem eqvGen_iff_mem_reach {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] {a b : α} {n : ℕ}
    (hc : reach (symmClosure r) a (n + 1) ⊆ reach (symmClosure r) a n) :
    EqvGen r a b ↔ b ∈ reach (symmClosure r) a n := by
  rw [eqvGen_iff_reflTransGen]
  exact ⟨mem_reach_of_reflTransGen _ hc, reflTransGen_of_mem_reach _⟩

theorem forall_eqvGen {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] (n : ℕ) (h : ∀ a b, b ∈ reach (symmClosure r) a n) :
    ∀ a b, EqvGen r a b :=
  fun a b => (eqvGen_iff_reflTransGen r).2 (reflTransGen_of_mem_reach _ (h a b))

theorem forall_reflTransGen {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] (Q : α → α → Prop) (n : ℕ) (h : ∀ a b, Q a b → b ∈ reach r a n) :
    ∀ a b, Q a b → ReflTransGen r a b :=
  fun a b hq => reflTransGen_of_mem_reach _ (h a b hq)

theorem forall_existsUnique {α β : Type} [Fintype α] (P : β → α → Prop)
    [∀ b a, Decidable (P b a)] (h : ∀ b, (Finset.univ.filter (P b)).card = 1) :
    ∀ b, ∃! a, P b a := by
  intro b
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h b)
  refine ⟨a, ?_, fun y hy => ?_⟩
  · have : a ∈ Finset.univ.filter (P b) := ha ▸ Finset.mem_singleton_self a
    exact (Finset.mem_filter.1 this).2
  · have : y ∈ Finset.univ.filter (P b) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
    rw [ha] at this
    exact Finset.mem_singleton.1 this

theorem forall_existsUnique_eqvGen {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] {k : ℕ} (bp : Fin k → α) (n : ℕ)
    (hc : ∀ a, reach (symmClosure r) a (n + 1) ⊆ reach (symmClosure r) a n)
    (h : ∀ a, (Finset.univ.filter (fun i => bp i ∈ reach (symmClosure r) a n)).card = 1) :
    ∀ a, ∃! i, EqvGen r a (bp i) := by
  intro a
  simp only [eqvGen_iff_mem_reach r (hc a)]
  exact forall_existsUnique (fun a i => bp i ∈ reach (symmClosure r) a n) h a

/-- The classes of `r` are counted by the distinct closures, once these are closed. -/
theorem natCard_quot {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] (n : ℕ)
    (hc : ∀ a, reach (symmClosure r) a (n + 1) ⊆ reach (symmClosure r) a n) :
    Nat.card (Quot r) = (Finset.univ.image (fun a => reach (symmClosure r) a n)).card := by
  have key : ∀ a b, EqvGen r a b → reach (symmClosure r) a n = reach (symmClosure r) b n := by
    intro a b hab
    ext x
    rw [← eqvGen_iff_mem_reach r (hc a), ← eqvGen_iff_mem_reach r (hc b)]
    exact ⟨fun h => .trans _ _ _ (.symm _ _ hab) h, fun h => .trans _ _ _ hab h⟩
  let F : Quot r → (Finset.univ.image (fun a => reach (symmClosure r) a n)) :=
    Quot.lift (fun a => ⟨reach (symmClosure r) a n, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      (fun a b h => Subtype.ext (key a b (.rel _ _ h)))
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      induction x using Quot.ind with | mk a => ?_
      induction y using Quot.ind with | mk b => ?_
      apply Quot.eqvGen_sound
      have h : reach (symmClosure r) a n = reach (symmClosure r) b n := congrArg Subtype.val hxy
      rw [eqvGen_iff_mem_reach r (hc a), h]
      exact mem_reach_self _ b n
    · rintro ⟨s, hs⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨Quot.mk r a, rfl⟩
  rw [Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem natCard_quot_of_forall_not {α : Type} (r : α → α → Prop) (h : ∀ a b, ¬ r a b) :
    Nat.card (Quot r) = Nat.card α :=
  Nat.card_congr
    { toFun := Quot.lift id fun a b hab => (h a b hab).elim
      invFun := Quot.mk r
      left_inv := fun x => by induction x using Quot.ind; rfl
      right_inv := fun _ => rfl }

/-- The region on the left of a dart (an arc with a direction, `true` = along it). -/
abbrev dartRegion {A B R : Type} (aL aR : A → R) (bL bR : B → R) (d : (A ⊕ B) × Bool) : R :=
  d.1.elim (fun a => cond d.2 (aL a) (aR a)) (fun b => cond d.2 (bL b) (bR b))

/-- The darts whose left region is `X`. -/
abbrev Dart {A B R : Type} (aL aR : A → R) (bL bR : B → R) (X : R) : Type :=
  {d : (A ⊕ B) × Bool // dartRegion aL aR bL bR d = X}

/-- The directed ends of a dart. -/
abbrev dartEnds {P A B : Type} (aE : A → Option (P × P)) (bE : B → Option (P × P))
    (d : (A ⊕ B) × Bool) : Option (P × P) :=
  (d.1.elim aE bE).map (fun e => cond d.2 e e.swap)

/-- The turn of the field `euler_eq`: `d` arrives at `p`, `d'` of the other family leaves `p`
in the direction the sign fixes. -/
abbrev turnRaw {P A B : Type} (aE : A → Option (P × P)) (bE : B → Option (P × P))
    (pos : P → Bool) (d d' : (A ⊕ B) × Bool) : Prop :=
  d.1.isLeft ≠ d'.1.isLeft ∧ ∃ p q q', dartEnds aE bE d = some (q, p) ∧
    dartEnds aE bE d' = some (p, q') ∧ d'.2 = (pos p == (d.1.isLeft == d.2))

/-- The turn relation on the darts of region `X`. -/
abbrev turn {P A B R : Type} (aE : A → Option (P × P)) (bE : B → Option (P × P))
    (pos : P → Bool) (aL aR : A → R) (bL bR : B → R) (X : R)
    (d d' : Dart aL aR bL bR X) : Prop :=
  turnRaw aE bE pos d.1 d'.1

/-- One step along the arcs of a circle: the head of `x` is the tail of `y`. -/
abbrev arcStep {P A : Type} (E : A → Option (P × P)) : A → A → Prop :=
  fun x y => ∃ p q r, E x = some (p, q) ∧ E y = some (q, r)

/-- The field `euler_eq` from a decidable count of the boundary cycles. -/
theorem euler_intro {P A B R : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] {g : ℕ}
    {aE : A → Option (P × P)} {bE : B → Option (P × P)} {pos : P → Bool}
    {aL aR : A → R} {bL bR : B → R} (n : ℕ)
    (hc : ∀ X (d : Dart aL aR bL bR X), reach (symmClosure (turn aE bE pos aL aR bL bR X)) d
      (n + 1) ⊆ reach (symmClosure (turn aE bE pos aL aR bL bR X)) d n)
    (h : (2 - 2 * (g : ℤ)) = (∑ X : R, (2 - ((Finset.univ.image (fun d =>
      reach (symmClosure (turn aE bE pos aL aR bL bR X)) d n)).card : ℤ))) -
      ((Fintype.card {a // (aE a).isSome} : ℤ) + Fintype.card {b // (bE b).isSome}) +
      Fintype.card P) :
    (2 - 2 * (g : ℤ)) = (∑ X : R, (2 - (Nat.card (Quot (turn aE bE pos aL aR bL bR X)) : ℤ))) -
      ((Nat.card {a // (aE a).isSome} : ℤ) + Nat.card {b // (bE b).isSome}) + Nat.card P := by
  have e : ∀ X, Nat.card (Quot (turn aE bE pos aL aR bL bR X)) =
      (Finset.univ.image (fun d => reach (symmClosure (turn aE bE pos aL aR bL bR X)) d n)).card :=
    fun X => natCard_quot _ n (hc X)
  simp only [e, Nat.card_eq_fintype_card]
  exact h

theorem map_swap_eq_some {P : Type} {o : Option (P × P)} {p q : P} :
    o.map Prod.swap = some (p, q) ↔ o = some (q, p) := by
  cases o with
  | none => simp
  | some e =>
    obtain ⟨x, y⟩ := e
    show some (y, x) = some (p, q) ↔ some (x, y) = some (q, p)
    simp only [Option.some.injEq, Prod.mk.injEq]
    exact and_comm

/-- Two points `p`, `q` (test data D3–D5). -/
inductive Pt | p | q
  deriving DecidableEq

instance : Fintype Pt :=
  ⟨{Pt.p, Pt.q}, fun x => by cases x <;> decide⟩

/-- Two arcs of one circle (D3–D5): `one` runs from `p` to `q`, `two` from `q` to `p`. -/
inductive Arc2 | one | two
  deriving DecidableEq

instance : Fintype Arc2 :=
  ⟨{Arc2.one, Arc2.two}, fun x => by cases x <;> decide⟩

/-- The ends of the arcs of D3–D5. -/
def twoArcEnds : Arc2 → Option (Pt × Pt)
  | .one => some (.p, .q)
  | .two => some (.q, .p)

/-- The regions `U`, `V` of D3. -/
inductive LensRegion | U | V
  deriving DecidableEq

instance : Fintype LensRegion :=
  ⟨{LensRegion.U, LensRegion.V}, fun x => by cases x <;> decide⟩

/-- The regions `A`, `B`, `B'` of D4. -/
inductive ABRegion | A | B | B'
  deriving DecidableEq

instance : Fintype ABRegion :=
  ⟨{ABRegion.A, ABRegion.B, ABRegion.B'}, fun x => by cases x <;> decide⟩

/-- The regions of D6. -/
inductive TwoRegion | R1 | R2
  deriving DecidableEq

instance : Fintype TwoRegion :=
  ⟨{TwoRegion.R1, TwoRegion.R2}, fun x => by cases x <;> decide⟩

/-- The regions of R2 (a third region `R3` touched by no arc). -/
inductive ThreeRegion | R1 | R2 | R3
  deriving DecidableEq

instance : Fintype ThreeRegion :=
  ⟨{ThreeRegion.R1, ThreeRegion.R2, ThreeRegion.R3}, fun x => by cases x <;> decide⟩

/-- Point-free ends. -/
def noEnds : Unit → Option (Empty × Empty) := fun _ => none

/-- R2: the sides of D6's arcs, with a third region left over. -/
def r2AL : Unit → ThreeRegion := fun _ => .R1
/-- R2 data. -/
def r2AR : Unit → ThreeRegion := fun _ => .R2

/-- R2 data: Euler's count holds (2 = 0 + 0 + 2 − 0 + 0). -/
theorem torusSphere_euler :
    (2 - 2 * ((0 : ℕ) : ℤ)) = (∑ X : ThreeRegion, (2 - (Nat.card (Quot (turn noEnds noEnds
      (Empty.elim : Empty → Bool) r2AL r2AR r2AR r2AL X)) : ℤ))) -
      ((Nat.card {a // (noEnds a).isSome} : ℤ) + Nat.card {b // (noEnds b).isSome}) +
      Nat.card Empty :=
  euler_intro 3 (by decide +kernel) (by decide +kernel)

/-- R2 data: no arc joins `R3` to another region, and `R3 ≠ R1`. -/
theorem torusSphere_split :
    (∀ x y, ((∃ a, r2AL a = x ∧ r2AR a = y) ∨ (∃ b, r2AR b = x ∧ r2AL b = y)) →
      (x = ThreeRegion.R3 ↔ y = ThreeRegion.R3)) ∧ ThreeRegion.R3 ≠ ThreeRegion.R1 := by
  decide

/-- R3: two disjoint copies of D2; the ends of arc `x` are `(x, x)`. -/
def twoToriEnds : Bool → Option (Bool × Bool) := fun x => some (x, x)

/-- R3 data: Euler's count holds (0 = 1 + 1 − 4 + 2). -/
theorem twoTori_euler :
    (2 - 2 * ((1 : ℕ) : ℤ)) = (∑ X : Bool, (2 - (Nat.card (Quot (turn twoToriEnds twoToriEnds
      (fun _ => true) id id id id X)) : ℤ))) -
      ((Nat.card {a // (twoToriEnds a).isSome} : ℤ) + Nat.card {b // (twoToriEnds b).isSome}) +
      Nat.card Bool :=
  euler_intro 3 (by decide +kernel) (by decide +kernel)

end Plumbing

open Plumbing

/-- The degenerate case: the sphere, no circles, one region, one basepoint. -/
@[reducible] def sphere : PointedHeegaardDiagram where
  g := 0
  k := 1
  one_le_k := le_rfl
  Point := Empty
  alphaOf := Empty.elim
  betaOf := Empty.elim
  AlphaArc := Empty
  BetaArc := Empty
  alphaCircle := Empty.elim
  betaCircle := Empty.elim
  alphaEnds := Empty.elim
  betaEnds := Empty.elim
  Region := Unit
  alphaLeft := Empty.elim
  alphaRight := Empty.elim
  betaLeft := Empty.elim
  betaRight := Empty.elim
  positive := Empty.elim
  corner := Empty.elim
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 1 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 1 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 1 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun _ => ()
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 1 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 1 (by decide +kernel) (by decide +kernel)

/-- I2 (D2): the genus-one diagram of S³, one point, one boundary cycle of four darts. -/
@[reducible] def genusOneSphere : PointedHeegaardDiagram where
  g := 1
  k := 1
  one_le_k := le_rfl
  Point := Unit
  alphaOf := fun _ => ⟨0, by decide⟩
  betaOf := fun _ => ⟨0, by decide⟩
  AlphaArc := Unit
  BetaArc := Unit
  alphaCircle := fun _ => ⟨0, by decide⟩
  betaCircle := fun _ => ⟨0, by decide⟩
  alphaEnds := fun _ => some ((), ())
  betaEnds := fun _ => some ((), ())
  Region := Unit
  alphaLeft := fun _ => ()
  alphaRight := fun _ => ()
  betaLeft := fun _ => ()
  betaRight := fun _ => ()
  positive := fun _ => true
  corner := fun _ _ _ => ()
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 3 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun _ => ()
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

/-- I3 (D3): the lens space L(2,1), two positive points, regions `U`, `V`, each one boundary
cycle of four darts; the sign, corner, cycle and Euler clauses all bite here. -/
@[reducible] def lensSpace : PointedHeegaardDiagram where
  g := 1
  k := 1
  one_le_k := le_rfl
  Point := Pt
  alphaOf := fun _ => ⟨0, by decide⟩
  betaOf := fun _ => ⟨0, by decide⟩
  AlphaArc := Arc2
  BetaArc := Arc2
  alphaCircle := fun _ => ⟨0, by decide⟩
  betaCircle := fun _ => ⟨0, by decide⟩
  alphaEnds := twoArcEnds
  betaEnds := twoArcEnds
  Region := LensRegion
  alphaLeft := fun | .one => .U | .two => .V
  alphaRight := fun | .one => .V | .two => .U
  betaLeft := fun | .one => .V | .two => .U
  betaRight := fun | .one => .U | .two => .V
  positive := fun _ => true
  corner := fun
    | .p, s, t => if s == t then .V else .U
    | .q, s, t => if s == t then .U else .V
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 3 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun _ => .U
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

/-- I4 (D4): the two-point diagram of S¹ × S², signs `+` at `p` and `−` at `q`; bigons `B`,
`B'` and an annulus `A` with two boundary cycles. -/
@[reducible] def twoPointS1S2 : PointedHeegaardDiagram where
  g := 1
  k := 1
  one_le_k := le_rfl
  Point := Pt
  alphaOf := fun _ => ⟨0, by decide⟩
  betaOf := fun _ => ⟨0, by decide⟩
  AlphaArc := Arc2
  BetaArc := Arc2
  alphaCircle := fun _ => ⟨0, by decide⟩
  betaCircle := fun _ => ⟨0, by decide⟩
  alphaEnds := twoArcEnds
  betaEnds := twoArcEnds
  Region := ABRegion
  alphaLeft := fun | .one => .B | .two => .A
  alphaRight := fun | .one => .A | .two => .B'
  betaLeft := fun | .one => .A | .two => .B'
  betaRight := fun | .one => .B | .two => .A
  positive := fun | .p => true | .q => false
  corner := fun
    | _, true, true => .A
    | _, true, false => .B
    | _, false, true => .B'
    | _, false, false => .A
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 3 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun _ => .A
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

/-- I5 (D5): genus zero with two basepoints; regions are (side of α, side of β); four bigons. -/
@[reducible] def genusZeroTwoPoints : PointedHeegaardDiagram where
  g := 0
  k := 2
  one_le_k := by decide
  Point := Pt
  alphaOf := fun _ => ⟨0, by decide⟩
  betaOf := fun _ => ⟨0, by decide⟩
  AlphaArc := Arc2
  BetaArc := Arc2
  alphaCircle := fun _ => ⟨0, by decide⟩
  betaCircle := fun _ => ⟨0, by decide⟩
  alphaEnds := twoArcEnds
  betaEnds := twoArcEnds
  Region := Bool × Bool
  alphaLeft := fun | .one => (true, true) | .two => (true, false)
  alphaRight := fun | .one => (false, true) | .two => (false, false)
  betaLeft := fun | .one => (false, true) | .two => (true, true)
  betaRight := fun | .one => (false, false) | .two => (true, false)
  positive := fun | .p => false | .q => true
  corner := fun _ s t => (s, t)
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 3 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun i => if i = 0 then (true, true) else (false, false)
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

/-- I6 (D6): the zero-point diagram of S¹ × S², both circles point-free; each region has two
point-free boundary cycles. -/
@[reducible] def zeroPointS1S2 : PointedHeegaardDiagram where
  g := 1
  k := 1
  one_le_k := le_rfl
  Point := Empty
  alphaOf := Empty.elim
  betaOf := Empty.elim
  AlphaArc := Unit
  BetaArc := Unit
  alphaCircle := fun _ => ⟨0, by decide⟩
  betaCircle := fun _ => ⟨0, by decide⟩
  alphaEnds := fun _ => none
  betaEnds := fun _ => none
  Region := TwoRegion
  alphaLeft := fun _ => .R1
  alphaRight := fun _ => .R2
  betaLeft := fun _ => .R2
  betaRight := fun _ => .R1
  positive := Empty.elim
  corner := Empty.elim
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 3 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun _ => .R1
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

/-- L3: the boundary cycles of a region `X`: classes of its darts under the turn. -/
def boundaryCycles (D : PointedHeegaardDiagram) (X : D.Region) : Type :=
  Quot (turn D.alphaEnds D.betaEnds D.positive D.alphaLeft D.alphaRight D.betaLeft D.betaRight X)

/-- L3: the field `euler_eq` read through the derived boundary cycles. -/
theorem euler_eq' (D : PointedHeegaardDiagram) :
    (2 - 2 * (D.g : ℤ)) = (∑ X : D.Region, (2 - (Nat.card (boundaryCycles D X) : ℤ))) -
      ((Nat.card {a // (D.alphaEnds a).isSome} : ℤ) + Nat.card {b // (D.betaEnds b).isSome}) +
      Nat.card D.Point :=
  D.euler_eq

/-- L3: the signed incidence of a 2-chain on an α arc, φ(left) − φ(right). -/
def alphaIncidence (D : PointedHeegaardDiagram) (φ : D.Region → ℤ) (a : D.AlphaArc) : ℤ :=
  φ (D.alphaLeft a) - φ (D.alphaRight a)

/-- L3: the signed incidence of a 2-chain on a β arc. -/
def betaIncidence (D : PointedHeegaardDiagram) (φ : D.Region → ℤ) (b : D.BetaArc) : ℤ :=
  φ (D.betaLeft b) - φ (D.betaRight b)

/-- The point chain ∂(∂(φ)|_α): each α arc with ends adds its incidence times (head − tail). -/
def alphaPointChain (D : PointedHeegaardDiagram) [DecidableEq D.Point] (φ : D.Region → ℤ)
    (x : D.Point) : ℤ :=
  ∑ a, (D.alphaEnds a).elim 0 (fun e =>
    alphaIncidence D φ a * ((if e.2 = x then 1 else 0) - (if e.1 = x then 1 else 0)))

/-- R1: both circles point-free on a torus with one region: four isolated darts,
χ = −2, and 0 = −2 − 0 + 0 fails. -/
theorem r1_refused (D : PointedHeegaardDiagram) (hg : D.g = 1) (hP : IsEmpty D.Point)
    (hA : Subsingleton D.AlphaArc) (hB : Subsingleton D.BetaArc)
    (hR : Subsingleton D.Region) : False := by
  have hk := D.one_le_k
  obtain ⟨a, -⟩ := D.alphaCircle_surjective ⟨0, by omega⟩
  obtain ⟨b, -⟩ := D.betaCircle_surjective ⟨0, by omega⟩
  have : Nonempty D.AlphaArc := ⟨a⟩
  have : Nonempty D.BetaArc := ⟨b⟩
  have hnone : ∀ {T : Type} (E : T → Option (D.Point × D.Point)) (t : T),
      (E t).isSome = false := by
    intro T E t
    cases h : E t with
    | none => rfl
    | some e => exact (hP.false e.1).elim
  have hcA : Nat.card {a // (D.alphaEnds a).isSome} = 0 := by
    have : IsEmpty {a // (D.alphaEnds a).isSome} :=
      ⟨fun x => Bool.false_ne_true ((hnone D.alphaEnds x.1).symm.trans x.2)⟩
    exact Nat.card_of_isEmpty
  have hcB : Nat.card {b // (D.betaEnds b).isSome} = 0 := by
    have : IsEmpty {b // (D.betaEnds b).isSome} :=
      ⟨fun x => Bool.false_ne_true ((hnone D.betaEnds x.1).symm.trans x.2)⟩
    exact Nat.card_of_isEmpty
  have hX : ∀ X, Nat.card (boundaryCycles D X) = 4 := by
    intro X
    have hq : ∀ d d', ¬ turn D.alphaEnds D.betaEnds D.positive D.alphaLeft D.alphaRight
        D.betaLeft D.betaRight X d d' := fun d d' h => by
      obtain ⟨-, p, -⟩ := h
      exact hP.false p
    have hD : Nat.card (Dart D.alphaLeft D.alphaRight D.betaLeft D.betaRight X) = 4 := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun d => dartRegion D.alphaLeft
          D.alphaRight D.betaLeft D.betaRight d = X) fun d => Subsingleton.elim _ X),
        Nat.card_prod, Nat.card_sum, Nat.card_unique (α := D.AlphaArc),
        Nat.card_unique (α := D.BetaArc), Nat.card_eq_fintype_card (α := Bool)]
      decide
    rw [boundaryCycles, natCard_quot_of_forall_not _ hq, hD]
  have hE := euler_eq' D
  rw [Fintype.sum_subsingleton _ (D.alphaLeft a)] at hE
  simp only [hX, hcA, hcB, Nat.card_of_isEmpty, hg] at hE
  omega

/-- R2, R3: a region joined to no other region by any arc, beside a second region, is refused
by `connected`. -/
theorem disconnected_refused (D : PointedHeegaardDiagram) (r r' : D.Region)
    (h : ∀ x y, ((∃ a, D.alphaLeft a = x ∧ D.alphaRight a = y) ∨
      (∃ b, D.betaLeft b = x ∧ D.betaRight b = y)) → (x = r ↔ y = r))
    (hne : r ≠ r') : False := by
  have key : ∀ x y, EqvGen (fun x y => (∃ a, D.alphaLeft a = x ∧ D.alphaRight a = y) ∨
      (∃ b, D.betaLeft b = x ∧ D.betaRight b = y)) x y → (x = r ↔ y = r) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact h x y hxy
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h1 h2 => exact h1.trans h2
  exact hne ((key r r' (D.connected r r')).1 rfl).symm

/-- R2 (torus ⊔ sphere): no diagram has D6's arcs with a third region `R3` touched by no arc
(Euler's count holds there: `torusSphere_euler`). -/
theorem torusSphere_refused (D : PointedHeegaardDiagram) (e : D.Region ≃ ThreeRegion)
    (hαL : ∀ a, e (D.alphaLeft a) = .R1) (hαR : ∀ a, e (D.alphaRight a) = .R2)
    (hβL : ∀ b, e (D.betaLeft b) = .R2) (hβR : ∀ b, e (D.betaRight b) = .R1) : False := by
  refine disconnected_refused D (e.symm .R3) (e.symm .R1) ?_ (e.symm.injective.ne (by decide))
  rintro x y (⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩)
  · simp [Equiv.eq_symm_apply, hαL, hαR]
  · simp [Equiv.eq_symm_apply, hβL, hβR]

/-- R3 (two disjoint copies of D2) is refused: if every α arc and every β arc has the same
region on its left and on its right, the diagram cannot have two distinct regions, since the
regions would then not be connected to each other (`disconnected_refused`). Euler's count still
holds for two distinct regions there: `twoTori_euler`. -/
theorem twoTori_refused (D : PointedHeegaardDiagram)
    (hα : ∀ a, D.alphaLeft a = D.alphaRight a) (hβ : ∀ b, D.betaLeft b = D.betaRight b)
    (r r' : D.Region) (hne : r ≠ r') : False := by
  refine disconnected_refused D r r' ?_ hne
  rintro x y (⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩)
  · rw [hα]
  · rw [hβ]

/-- R4: genus 5 with no α arc: `alphaCircle_surjective` fails. -/
theorem r4_refused (D : PointedHeegaardDiagram) (hg : D.g = 5) (hA : IsEmpty D.AlphaArc) :
    False := by
  have hk := D.one_le_k
  obtain ⟨a, -⟩ := D.alphaCircle_surjective ⟨0, by omega⟩
  exact hA.false a

/-- R5: a loop arc `p → p` beside a second arc on its α circle (R5's data: loops `p1 → p1`,
`p2 → p2` on circle 0): `alpha_oneCycle` fails. -/
theorem r5_refused (D : PointedHeegaardDiagram) (a a' : D.AlphaArc) (p : D.Point)
    (h : D.alphaEnds a = some (p, p))
    (hc : D.alphaCircle a = D.alphaCircle a') (hne : a ≠ a') : False := by
  have key : ∀ y, ReflTransGen (arcStep D.alphaEnds) a y → y = a := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      obtain ⟨p0, q0, r0, h1, h2⟩ := hbc
      rw [h] at h1
      have hq : q0 = p := (Prod.mk.inj (Option.some.inj h1)).2.symm
      rw [hq] at h2
      exact (D.alpha_tail p).unique ⟨r0, h2⟩ ⟨p, h⟩
  exact hne (key a' (D.alpha_oneCycle a a' hc)).symm

/-- R6: two basepoints in one class across β arcs: `existsUnique_alpha` fails. -/
theorem r6_refused (D : PointedHeegaardDiagram) (i j : Fin D.k) (hij : i ≠ j)
    (h : EqvGen (fun x y => ∃ b, D.betaLeft b = x ∧ D.betaRight b = y)
      (D.basepoint i) (D.basepoint j)) : False :=
  hij ((D.existsUnique_alpha (D.basepoint i)).unique (.refl _) h)

/-- R6 data: D5 with basepoints `(true, true)`, `(true, false)`; `b2` joins them. -/
def r6Basepoint : Fin 2 → Bool × Bool := fun i => if i = 0 then (true, true) else (true, false)

/-- R6 data meets `r6_refused`: its two basepoints are joined across the β arc `two`. -/
theorem r6_data : EqvGen (fun x y => ∃ b, genusZeroTwoPoints.betaLeft b = x ∧
    genusZeroTwoPoints.betaRight b = y) (r6Basepoint 0) (r6Basepoint 1) :=
  .rel _ _ ⟨Arc2.two, rfl, rfl⟩

/-- R6 data: the two basepoints lie one in each class of regions joined across α arcs, so that
the clause on Σ ∖ β alone does not refuse them. -/
theorem r6_passes_alphaJoined : ∀ r, ∃! i, EqvGen (fun x y => ∃ a,
    genusZeroTwoPoints.alphaLeft a = x ∧ genusZeroTwoPoints.alphaRight a = y) r (r6Basepoint i) :=
  forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

/-- R7: no diagram has `k = 0`. -/
theorem r7_refused (D : PointedHeegaardDiagram) (hk : D.k = 0) : False := by
  have := D.one_le_k
  omega

/-- L1: distinct basepoints lie in distinct regions. -/
theorem basepoint_injective (D : PointedHeegaardDiagram) : Function.Injective D.basepoint := by
  intro i j h
  exact (D.existsUnique_alpha (D.basepoint i)).unique (.refl _) (by rw [h]; exact .refl _)

/-- L2 (pdf p. 2): Σ ∖ α has `k` components, classes of regions joined
across β arcs. -/
theorem natCard_betaClasses (D : PointedHeegaardDiagram) :
    Nat.card (Quot (fun x y : D.Region => ∃ b, D.betaLeft b = x ∧ D.betaRight b = y)) = D.k := by
  have hbij : Function.Bijective (fun i : Fin D.k => Quot.mk
      (fun x y : D.Region => ∃ b, D.betaLeft b = x ∧ D.betaRight b = y) (D.basepoint i)) := by
    constructor
    · intro i j h
      exact (D.existsUnique_alpha (D.basepoint i)).unique (.refl _) (Quot.eqvGen_exact h)
    · intro x
      induction x using Quot.ind with | mk r => ?_
      obtain ⟨i, hi, -⟩ := D.existsUnique_alpha r
      exact ⟨i, (Quot.eqvGen_sound hi).symm⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- L2 (pdf p. 2): Σ ∖ β has `k` components. -/
theorem natCard_alphaClasses (D : PointedHeegaardDiagram) :
    Nat.card (Quot (fun x y : D.Region => ∃ a, D.alphaLeft a = x ∧ D.alphaRight a = y)) =
      D.k := by
  have hbij : Function.Bijective (fun i : Fin D.k => Quot.mk
      (fun x y : D.Region => ∃ a, D.alphaLeft a = x ∧ D.alphaRight a = y) (D.basepoint i)) := by
    constructor
    · intro i j h
      exact (D.existsUnique_beta (D.basepoint i)).unique (.refl _) (Quot.eqvGen_exact h)
    · intro x
      induction x using Quot.ind with | mk r => ?_
      obtain ⟨i, hi, -⟩ := D.existsUnique_beta r
      exact ⟨i, (Quot.eqvGen_sound hi).symm⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- L4: the ends of the α arcs after reversing the α circle `i`. -/
def revEnds (D : PointedHeegaardDiagram) (i : Fin (D.g + D.k - 1)) (a : D.AlphaArc) :
    Option (D.Point × D.Point) :=
  if D.alphaCircle a = i then (D.alphaEnds a).map Prod.swap else D.alphaEnds a

/-- L4: the left side after reversing the α circle `i`. -/
def revLeft (D : PointedHeegaardDiagram) (i : Fin (D.g + D.k - 1)) (a : D.AlphaArc) :
    D.Region :=
  if D.alphaCircle a = i then D.alphaRight a else D.alphaLeft a

/-- L4: the right side after reversing the α circle `i`. -/
def revRight (D : PointedHeegaardDiagram) (i : Fin (D.g + D.k - 1)) (a : D.AlphaArc) :
    D.Region :=
  if D.alphaCircle a = i then D.alphaLeft a else D.alphaRight a

/-- L4: the sign after reversing the α circle `i`. -/
def revPositive (D : PointedHeegaardDiagram) (i : Fin (D.g + D.k - 1)) (p : D.Point) : Bool :=
  if D.alphaOf p = i then !D.positive p else D.positive p

/-- L4: the corners after reversing the α circle `i`. -/
def revCorner (D : PointedHeegaardDiagram) (i : Fin (D.g + D.k - 1)) (p : D.Point)
    (s t : Bool) : D.Region :=
  if D.alphaOf p = i then D.corner p (!s) t else D.corner p s t

section Reverse

variable (D : PointedHeegaardDiagram) (i : Fin (D.g + D.k - 1))

theorem revEnds_pos {a : D.AlphaArc} (hc : D.alphaCircle a = i) :
    revEnds D i a = (D.alphaEnds a).map Prod.swap := if_pos hc
theorem revEnds_neg {a : D.AlphaArc} (hc : ¬ D.alphaCircle a = i) :
    revEnds D i a = D.alphaEnds a := if_neg hc
theorem revLeft_pos {a : D.AlphaArc} (hc : D.alphaCircle a = i) :
    revLeft D i a = D.alphaRight a := if_pos hc
theorem revLeft_neg {a : D.AlphaArc} (hc : ¬ D.alphaCircle a = i) :
    revLeft D i a = D.alphaLeft a := if_neg hc
theorem revRight_pos {a : D.AlphaArc} (hc : D.alphaCircle a = i) :
    revRight D i a = D.alphaLeft a := if_pos hc
theorem revRight_neg {a : D.AlphaArc} (hc : ¬ D.alphaCircle a = i) :
    revRight D i a = D.alphaRight a := if_neg hc

theorem revEnds_eq_some {a : D.AlphaArc} {p q : D.Point} (h : revEnds D i a = some (p, q)) :
    (D.alphaCircle a = i ∧ D.alphaEnds a = some (q, p)) ∨
      (D.alphaCircle a ≠ i ∧ D.alphaEnds a = some (p, q)) := by
  by_cases hc : D.alphaCircle a = i
  · rw [revEnds_pos D i hc, map_swap_eq_some] at h
    exact Or.inl ⟨hc, h⟩
  · rw [revEnds_neg D i hc] at h
    exact Or.inr ⟨hc, h⟩

theorem revEnds_isSome (a : D.AlphaArc) : (revEnds D i a).isSome = (D.alphaEnds a).isSome := by
  unfold revEnds
  split_ifs <;> cases D.alphaEnds a <;> rfl

theorem revCorner_revPositive (p : D.Point) (t : Bool) :
    revCorner D i p (revPositive D i p) t = D.corner p (D.positive p) t := by
  unfold revCorner revPositive
  split_ifs <;> simp

theorem revCorner_not_revPositive (p : D.Point) (t : Bool) :
    revCorner D i p (!revPositive D i p) t = D.corner p (!D.positive p) t := by
  unfold revCorner revPositive
  split_ifs <;> simp

theorem alphaOf_of_dartEnds {a : D.AlphaArc} {s : Bool} {x y : D.Point}
    (h : (D.alphaEnds a).map (fun e => cond s e e.swap) = some (x, y)) :
    D.alphaOf x = D.alphaCircle a ∧ D.alphaOf y = D.alphaCircle a := by
  cases s
  · have h' : (D.alphaEnds a).map Prod.swap = some (x, y) := h
    rw [map_swap_eq_some] at h'
    exact (D.alphaEnds_circle a y x h').symm
  · have h' : D.alphaEnds a = some (x, y) := by
      rw [← h]
      cases D.alphaEnds a <;> rfl
    exact D.alphaEnds_circle a x y h'

/-- L4: a dart after reversing the α circle `i`: its direction flips on that circle. -/
def flipDart : (D.AlphaArc ⊕ D.BetaArc) × Bool → (D.AlphaArc ⊕ D.BetaArc) × Bool
  | (Sum.inl a, s) => (Sum.inl a, if D.alphaCircle a = i then !s else s)
  | (Sum.inr b, s) => (Sum.inr b, s)

theorem flipDart_fst (d : (D.AlphaArc ⊕ D.BetaArc) × Bool) : (flipDart D i d).1 = d.1 := by
  rcases d with ⟨a | b, s⟩ <;> rfl

theorem flipDart_flipDart (d : (D.AlphaArc ⊕ D.BetaArc) × Bool) :
    flipDart D i (flipDart D i d) = d := by
  rcases d with ⟨a | b, s⟩
  · by_cases hc : D.alphaCircle a = i <;> simp [flipDart, hc]
  · rfl

theorem dartRegion_flipDart (d : (D.AlphaArc ⊕ D.BetaArc) × Bool) :
    dartRegion (revLeft D i) (revRight D i) D.betaLeft D.betaRight (flipDart D i d) =
      dartRegion D.alphaLeft D.alphaRight D.betaLeft D.betaRight d := by
  rcases d with ⟨a | b, s⟩
  · by_cases hc : D.alphaCircle a = i <;> cases s <;> simp [flipDart, revLeft, revRight, hc, dartRegion]
  · rfl

theorem dartEnds_flipDart (d : (D.AlphaArc ⊕ D.BetaArc) × Bool) :
    dartEnds (revEnds D i) D.betaEnds (flipDart D i d) = dartEnds D.alphaEnds D.betaEnds d := by
  rcases d with ⟨a | b, s⟩
  · by_cases hc : D.alphaCircle a = i <;> cases s <;> cases h : D.alphaEnds a <;>
      simp [flipDart, revEnds, hc, h, dartEnds]
  · rfl

theorem turnRaw_flipDart (d d' : (D.AlphaArc ⊕ D.BetaArc) × Bool) :
    turnRaw (revEnds D i) D.betaEnds (revPositive D i) (flipDart D i d) (flipDart D i d') ↔
      turnRaw D.alphaEnds D.betaEnds D.positive d d' := by
  unfold turnRaw
  rw [dartEnds_flipDart, dartEnds_flipDart, flipDart_fst, flipDart_fst]
  refine and_congr_right fun hne => exists_congr fun p => exists_congr fun q =>
    exists_congr fun q' => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rcases d with ⟨a | b, s⟩ <;> rcases d' with ⟨a' | b', s'⟩
  · exact (hne rfl).elim
  · have hp : D.alphaOf p = D.alphaCircle a := (alphaOf_of_dartEnds D h1).2
    by_cases hc : D.alphaCircle a = i
    · simp only [flipDart, revPositive, if_pos hc, if_pos (hp.trans hc)]
      cases s <;> cases s' <;> cases D.positive p <;> simp
    · simp only [flipDart, revPositive, if_neg hc,
        if_neg (fun e : D.alphaOf p = i => hc (hp.symm.trans e))]
  · have hp : D.alphaOf p = D.alphaCircle a' := (alphaOf_of_dartEnds D h2).1
    by_cases hc : D.alphaCircle a' = i
    · simp only [flipDart, revPositive, if_pos hc, if_pos (hp.trans hc)]
      cases s <;> cases s' <;> cases D.positive p <;> simp
    · simp only [flipDart, revPositive, if_neg hc,
        if_neg (fun e : D.alphaOf p = i => hc (hp.symm.trans e))]
  · exact (hne rfl).elim

/-- L4: the darts of a region before and after the reversal correspond. -/
def dartEquiv (X : D.Region) : Dart D.alphaLeft D.alphaRight D.betaLeft D.betaRight X ≃
    Dart (revLeft D i) (revRight D i) D.betaLeft D.betaRight X where
  toFun d := ⟨flipDart D i d.1, (dartRegion_flipDart D i d.1).trans d.2⟩
  invFun d := ⟨flipDart D i d.1, (dartRegion_flipDart D i (flipDart D i d.1)).symm.trans
    ((congrArg (dartRegion (revLeft D i) (revRight D i) D.betaLeft D.betaRight)
      (flipDart_flipDart D i d.1)).trans d.2)⟩
  left_inv d := Subtype.ext (flipDart_flipDart D i d.1)
  right_inv d := Subtype.ext (flipDart_flipDart D i d.1)

/-- L4: the boundary cycles of a region before and after the reversal correspond. -/
def cyclesEquiv (X : D.Region) : boundaryCycles D X ≃ Quot (turn (revEnds D i) D.betaEnds
    (revPositive D i) (revLeft D i) (revRight D i) D.betaLeft D.betaRight X) :=
  Quot.congr (dartEquiv D i X) (fun d d' => (turnRaw_flipDart D i d.1 d'.1).symm)

theorem revSides_eqvGen_iff (x y : D.Region) :
    EqvGen (fun x y => ∃ a, revLeft D i a = x ∧ revRight D i a = y) x y ↔
      EqvGen (fun x y => ∃ a, D.alphaLeft a = x ∧ D.alphaRight a = y) x y := by
  constructor
  · refine eqvGen_of_imp (fun x y hxy => ?_)
    obtain ⟨a, rfl, rfl⟩ := hxy
    by_cases hc : D.alphaCircle a = i
    · rw [revLeft_pos D i hc, revRight_pos D i hc]
      exact .symm _ _ (.rel _ _ ⟨a, rfl, rfl⟩)
    · rw [revLeft_neg D i hc, revRight_neg D i hc]
      exact .rel _ _ ⟨a, rfl, rfl⟩
  · refine eqvGen_of_imp (fun x y hxy => ?_)
    obtain ⟨a, rfl, rfl⟩ := hxy
    by_cases hc : D.alphaCircle a = i
    · exact .symm _ _ (.rel _ _ ⟨a, revLeft_pos D i hc, revRight_pos D i hc⟩)
    · exact .rel _ _ ⟨a, revLeft_neg D i hc, revRight_neg D i hc⟩

end Reverse

/-- L4: reversing the α circle `i` (swap the ends and the sides of its arcs, negate the sign at
its points, `corner p s t` becomes `corner p (!s) t` there) gives a diagram again. -/
def reverseAlpha (D : PointedHeegaardDiagram) (i : Fin (D.g + D.k - 1)) :
    PointedHeegaardDiagram where
  g := D.g
  k := D.k
  one_le_k := D.one_le_k
  Point := D.Point
  alphaOf := D.alphaOf
  betaOf := D.betaOf
  AlphaArc := D.AlphaArc
  BetaArc := D.BetaArc
  alphaCircle := D.alphaCircle
  betaCircle := D.betaCircle
  alphaEnds := revEnds D i
  betaEnds := D.betaEnds
  Region := D.Region
  alphaLeft := revLeft D i
  alphaRight := revRight D i
  betaLeft := D.betaLeft
  betaRight := D.betaRight
  positive := revPositive D i
  corner := revCorner D i
  alphaEnds_circle a p q h := by
    rcases revEnds_eq_some D i h with ⟨_, h⟩ | ⟨_, h⟩
    · exact (D.alphaEnds_circle a q p h).symm
    · exact D.alphaEnds_circle a p q h
  betaEnds_circle := D.betaEnds_circle
  alpha_tail p := by
    by_cases hp : D.alphaOf p = i
    · obtain ⟨a, ⟨q, ha⟩, hu⟩ := D.alpha_head p
      have hc : D.alphaCircle a = i := (D.alphaEnds_circle a q p ha).2.symm.trans hp
      refine ⟨a, ⟨q, by rw [revEnds_pos D i hc, map_swap_eq_some]; exact ha⟩, fun a' ha' => ?_⟩
      obtain ⟨q', h'⟩ := ha'
      rcases revEnds_eq_some D i h' with ⟨_, h'⟩ | ⟨hc', h'⟩
      · exact hu a' ⟨q', h'⟩
      · exact absurd ((D.alphaEnds_circle a' p q' h').1.symm.trans hp) hc'
    · obtain ⟨a, ⟨q, ha⟩, hu⟩ := D.alpha_tail p
      have hc : D.alphaCircle a ≠ i := fun e => hp ((D.alphaEnds_circle a p q ha).1.trans e)
      refine ⟨a, ⟨q, by rw [revEnds_neg D i hc]; exact ha⟩, fun a' ha' => ?_⟩
      obtain ⟨q', h'⟩ := ha'
      rcases revEnds_eq_some D i h' with ⟨hc', h'⟩ | ⟨_, h'⟩
      · exact absurd ((D.alphaEnds_circle a' q' p h').2.trans hc') hp
      · exact hu a' ⟨q', h'⟩
  alpha_head q := by
    by_cases hq : D.alphaOf q = i
    · obtain ⟨a, ⟨p, ha⟩, hu⟩ := D.alpha_tail q
      have hc : D.alphaCircle a = i := (D.alphaEnds_circle a q p ha).1.symm.trans hq
      refine ⟨a, ⟨p, by rw [revEnds_pos D i hc, map_swap_eq_some]; exact ha⟩, fun a' ha' => ?_⟩
      obtain ⟨p', h'⟩ := ha'
      rcases revEnds_eq_some D i h' with ⟨_, h'⟩ | ⟨hc', h'⟩
      · exact hu a' ⟨p', h'⟩
      · exact absurd ((D.alphaEnds_circle a' p' q h').2.symm.trans hq) hc'
    · obtain ⟨a, ⟨p, ha⟩, hu⟩ := D.alpha_head q
      have hc : D.alphaCircle a ≠ i := fun e => hq ((D.alphaEnds_circle a p q ha).2.trans e)
      refine ⟨a, ⟨p, by rw [revEnds_neg D i hc]; exact ha⟩, fun a' ha' => ?_⟩
      obtain ⟨p', h'⟩ := ha'
      rcases revEnds_eq_some D i h' with ⟨hc', h'⟩ | ⟨_, h'⟩
      · exact absurd ((D.alphaEnds_circle a' q p' h').1.trans hc') hq
      · exact hu a' ⟨p', h'⟩
  beta_tail := D.beta_tail
  beta_head := D.beta_head
  alphaCircle_surjective := D.alphaCircle_surjective
  betaCircle_surjective := D.betaCircle_surjective
  alpha_pointFree a a' h hc := by
    refine D.alpha_pointFree a a' ?_ hc
    by_cases hca : D.alphaCircle a = i
    · rw [revEnds_pos D i hca] at h
      cases he : D.alphaEnds a with
      | none => rfl
      | some e => rw [he] at h; simp at h
    · rwa [revEnds_neg D i hca] at h
  beta_pointFree := D.beta_pointFree
  alpha_oneCycle a a' hc := by
    by_cases ha : D.alphaCircle a = i
    · have key : ∀ x, ReflTransGen (arcStep D.alphaEnds) a' x → D.alphaCircle x = i →
          ReflTransGen (arcStep (revEnds D i)) x a' := by
        intro x hx
        induction hx with
        | refl => exact fun _ => .refl
        | @tail b c _ hbc ih =>
          intro hcI
          obtain ⟨p, q, r, h1, h2⟩ := hbc
          have hb : D.alphaCircle b = i := (D.alphaEnds_circle b p q h1).2.symm.trans
            ((D.alphaEnds_circle c q r h2).1.trans hcI)
          exact ReflTransGen.head ⟨r, q, p,
            by rw [revEnds_pos D i hcI, map_swap_eq_some]; exact h2,
            by rw [revEnds_pos D i hb, map_swap_eq_some]; exact h1⟩ (ih hb)
      exact key a (D.alpha_oneCycle a' a hc.symm) ha
    · have key : ∀ x, ReflTransGen (arcStep D.alphaEnds) a x → D.alphaCircle x ≠ i →
          ReflTransGen (arcStep (revEnds D i)) a x := by
        intro x hx
        induction hx with
        | refl => exact fun _ => .refl
        | @tail b c _ hbc ih =>
          intro hcI
          obtain ⟨p, q, r, h1, h2⟩ := hbc
          have hb : D.alphaCircle b ≠ i := fun e => hcI
            (((D.alphaEnds_circle c q r h2).1.symm.trans (D.alphaEnds_circle b p q h1).2).trans e)
          exact (ih hb).tail ⟨p, q, r, by rw [revEnds_neg D i hb]; exact h1,
            by rw [revEnds_neg D i hcI]; exact h2⟩
      exact key a' (D.alpha_oneCycle a a' hc) (fun e => ha (hc.trans e))
  beta_oneCycle := D.beta_oneCycle
  alpha_corner a p q h := by
    rcases revEnds_eq_some D i h with ⟨hc, h⟩ | ⟨hc, h⟩
    · have hq : D.alphaOf q = i := (D.alphaEnds_circle a q p h).1.trans hc
      have hp : D.alphaOf p = i := (D.alphaEnds_circle a q p h).2.trans hc
      obtain ⟨h1, h2, h3, h4⟩ := D.alpha_corner a q p h
      simp only [revLeft_pos D i hc, revRight_pos D i hc, revCorner, revPositive, if_pos hp,
        if_pos hq, Bool.not_not, Bool.not_true, Bool.not_false]
      exact ⟨h4, h3, h2, h1⟩
    · have hp : D.alphaOf p ≠ i := fun e => hc ((D.alphaEnds_circle a p q h).1.symm.trans e)
      have hq : D.alphaOf q ≠ i := fun e => hc ((D.alphaEnds_circle a p q h).2.symm.trans e)
      simp only [revLeft_neg D i hc, revRight_neg D i hc, revCorner, revPositive, if_neg hp,
        if_neg hq]
      exact D.alpha_corner a p q h
  beta_corner b p q h := by
    simp only [revCorner_revPositive, revCorner_not_revPositive]
    exact D.beta_corner b p q h
  connected r r' := by
    refine eqvGen_of_imp (fun x y hxy => ?_) (D.connected r r')
    rcases hxy with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
    · by_cases hc : D.alphaCircle a = i
      · exact .symm _ _ (.rel _ _ (Or.inl ⟨a, revLeft_pos D i hc, revRight_pos D i hc⟩))
      · exact .rel _ _ (Or.inl ⟨a, revLeft_neg D i hc, revRight_neg D i hc⟩)
    · exact .rel _ _ (Or.inr ⟨b, rfl, rfl⟩)
  euler_eq := by
    have hS : Nat.card {a // (revEnds D i a).isSome} = Nat.card {a // (D.alphaEnds a).isSome} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun a => by rw [revEnds_isSome])
    have hQ : ∀ X, Nat.card (Quot (turn (revEnds D i) D.betaEnds (revPositive D i) (revLeft D i)
        (revRight D i) D.betaLeft D.betaRight X)) = Nat.card (boundaryCycles D X) :=
      fun X => (Nat.card_congr (cyclesEquiv D i X)).symm
    show (2 - 2 * (D.g : ℤ)) = (∑ X : D.Region, (2 - (Nat.card (Quot (turn (revEnds D i)
      D.betaEnds (revPositive D i) (revLeft D i) (revRight D i) D.betaLeft D.betaRight X)) : ℤ))) -
      ((Nat.card {a // (revEnds D i a).isSome} : ℤ) + Nat.card {b // (D.betaEnds b).isSome}) +
      Nat.card D.Point
    simp only [hQ, hS]
    exact euler_eq' D
  basepoint := D.basepoint
  existsUnique_alpha := D.existsUnique_alpha
  existsUnique_beta r := by
    obtain ⟨j, hj, hu⟩ := D.existsUnique_beta r
    exact ⟨j, (revSides_eqvGen_iff D i _ _).2 hj,
      fun y hy => hu y ((revSides_eqvGen_iff D i _ _).1 hy)⟩

/-- L4: the reversal leaves the point chain of the α-boundary of every 2-chain unchanged. -/
theorem alphaPointChain_reverseAlpha (D : PointedHeegaardDiagram) [DecidableEq D.Point]
    (i : Fin (D.g + D.k - 1)) (φ : D.Region → ℤ) (x : D.Point) :
    @alphaPointChain (reverseAlpha D i) ‹DecidableEq D.Point› φ x = alphaPointChain D φ x := by
  unfold alphaPointChain
  refine Finset.sum_congr rfl fun a _ => ?_
  show (revEnds D i a).elim 0 (fun e => (φ (revLeft D i a) - φ (revRight D i a)) *
      ((if e.2 = x then 1 else 0) - (if e.1 = x then 1 else 0))) =
    (D.alphaEnds a).elim 0 (fun e => (φ (D.alphaLeft a) - φ (D.alphaRight a)) *
      ((if e.2 = x then 1 else 0) - (if e.1 = x then 1 else 0)))
  by_cases hc : D.alphaCircle a = i
  · rw [revEnds_pos D i hc, revLeft_pos D i hc, revRight_pos D i hc]
    cases D.alphaEnds a with
    | none => rfl
    | some e =>
      show (φ (D.alphaRight a) - φ (D.alphaLeft a)) *
          ((if e.1 = x then 1 else 0) - (if e.2 = x then 1 else 0)) =
        (φ (D.alphaLeft a) - φ (D.alphaRight a)) *
          ((if e.2 = x then 1 else 0) - (if e.1 = x then 1 else 0))
      ring
  · rw [revEnds_neg D i hc, revLeft_neg D i hc, revRight_neg D i hc]

/-- The 2-chain `B` of D4 (coefficient 1 on the region `B`). -/
def chainB : ABRegion → ℤ := fun X => if X = .B then 1 else 0

/-- L5: the α-boundary of `B` is `a1` (coefficient 1 on `one`, 0 on `two`) and its point chain
is `q − p`, so `B ∈ π₂(p, q)` read as ∂(∂(φ)|_α) = y − x with x = p, y = q. -/
theorem twoPointS1S2_bigon :
    alphaIncidence twoPointS1S2 chainB Arc2.one = 1 ∧
      alphaIncidence twoPointS1S2 chainB Arc2.two = 0 ∧
      alphaPointChain twoPointS1S2 chainB Pt.q = 1 ∧
      alphaPointChain twoPointS1S2 chainB Pt.p = -1 := by
  decide +kernel

/-- L6: the boundary walk goes on. A dart with the region `X` on its left that arrives at a
point `p` turns there, as in `euler_eq`, into a dart of the other family that leaves `p` and
again has `X` on its left: the signs and the corners of the fields agree with the turn, whose
classes are therefore closed walks along the boundary of `X`. -/
theorem exists_turn (D : PointedHeegaardDiagram) (X : D.Region)
    (d : Dart D.alphaLeft D.alphaRight D.betaLeft D.betaRight X) (p q : D.Point)
    (h : dartEnds D.alphaEnds D.betaEnds d.1 = some (q, p)) :
    ∃ d' : Dart D.alphaLeft D.alphaRight D.betaLeft D.betaRight X,
      turn D.alphaEnds D.betaEnds D.positive D.alphaLeft D.alphaRight D.betaLeft D.betaRight X
        d d' := by
  obtain ⟨⟨c, dir⟩, hX⟩ := d
  obtain ⟨a', ⟨qa, ha'⟩, -⟩ := D.alpha_tail p
  obtain ⟨a'', ⟨ra, ha''⟩, -⟩ := D.alpha_head p
  obtain ⟨b', ⟨qb, hb'⟩, -⟩ := D.beta_tail p
  obtain ⟨b'', ⟨rb, hb''⟩, -⟩ := D.beta_head p
  have ca' := D.alpha_corner a' p qa ha'
  have ca'' := D.alpha_corner a'' ra p ha''
  have cb' := D.beta_corner b' p qb hb'
  have cb'' := D.beta_corner b'' rb p hb''
  rcases c with a | b <;> cases dir <;> cases hp : D.positive p <;>
    simp only [dartEnds, dartRegion, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false,
      Option.map_id', map_swap_eq_some] at h hX
  · have ha := (D.alpha_corner a p q h).2.1
    exact ⟨⟨(Sum.inr b', true), by simp [dartRegion, cb'.1, ← hX, ha, hp]⟩,
      by simp, p, q, qb, by simp [dartEnds, h], by simp [dartEnds, hb'], by simp [hp]⟩
  · have ha := (D.alpha_corner a p q h).2.1
    exact ⟨⟨(Sum.inr b'', false), by simp [dartRegion, cb''.2.2.2, ← hX, ha, hp]⟩,
      by simp, p, q, rb, by simp [dartEnds, h], by simp [dartEnds, hb''], by simp [hp]⟩
  · have ha := (D.alpha_corner a q p h).2.2.1
    exact ⟨⟨(Sum.inr b'', false), by simp [dartRegion, cb''.2.2.2, ← hX, ha, hp]⟩,
      by simp, p, q, rb, by simp [dartEnds, h], by simp [dartEnds, hb''], by simp [hp]⟩
  · have ha := (D.alpha_corner a q p h).2.2.1
    exact ⟨⟨(Sum.inr b', true), by simp [dartRegion, cb'.1, ← hX, ha, hp]⟩,
      by simp, p, q, qb, by simp [dartEnds, h], by simp [dartEnds, hb'], by simp [hp]⟩
  · have hb := (D.beta_corner b p q h).2.1
    exact ⟨⟨(Sum.inl a'', false), by simp [dartRegion, ca''.2.2.2, ← hX, hb, hp]⟩,
      by simp, p, q, ra, by simp [dartEnds, h], by simp [dartEnds, ha''], by simp [hp]⟩
  · have hb := (D.beta_corner b p q h).2.1
    exact ⟨⟨(Sum.inl a', true), by simp [dartRegion, ca'.1, ← hX, hb, hp]⟩,
      by simp, p, q, qa, by simp [dartEnds, h], by simp [dartEnds, ha'], by simp [hp]⟩
  · have hb := (D.beta_corner b q p h).2.2.1
    exact ⟨⟨(Sum.inl a', true), by simp [dartRegion, ca'.1, ← hX, hb, hp]⟩,
      by simp, p, q, qa, by simp [dartEnds, h], by simp [dartEnds, ha'], by simp [hp]⟩
  · have hb := (D.beta_corner b q p h).2.2.1
    exact ⟨⟨(Sum.inl a'', false), by simp [dartRegion, ca''.2.2.2, ← hX, hb, hp]⟩,
      by simp, p, q, ra, by simp [dartEnds, h], by simp [dartEnds, ha''], by simp [hp]⟩

/-- L7: the turn of `euler_eq` is single-valued and keeps the region on the left: a dart that
follows another in the turn has the same region on its left. -/
theorem dartRegion_eq_of_turnRaw (D : PointedHeegaardDiagram)
    {d d' : (D.AlphaArc ⊕ D.BetaArc) × Bool}
    (h : turnRaw D.alphaEnds D.betaEnds D.positive d d') :
    dartRegion D.alphaLeft D.alphaRight D.betaLeft D.betaRight d' =
      dartRegion D.alphaLeft D.alphaRight D.betaLeft D.betaRight d := by
  obtain ⟨hne, p, q, q', h1, h2, h3⟩ := h
  obtain ⟨⟨e, he⟩, hne', p', q₂, q₂', g1, g2, g3⟩ := exists_turn D _ ⟨d, rfl⟩ p q h1
  have hp : p' = p := by
    have := g1.symm.trans h1
    exact (Prod.mk.inj (Option.some.inj this)).2
  subst hp
  have hdir : e.2 = d'.2 := g3.trans h3.symm
  suffices hed : e = d' by rw [← hed]; exact he
  obtain ⟨c, s⟩ := d
  obtain ⟨c', s'⟩ := d'
  obtain ⟨c'', s''⟩ := e
  simp only at hdir
  subst hdir
  rcases c with a | b <;> rcases c' with a' | b' <;> rcases c'' with a'' | b'' <;>
    simp only [Sum.isLeft_inl, Sum.isLeft_inr, ne_eq, not_true_eq_false, Bool.true_eq_false,
      Bool.false_eq_true, not_false_eq_true] at hne hne'
  · cases s'' <;>
      simp only [dartEnds, Sum.elim_inr, cond_true, cond_false, Option.map_id',
        map_swap_eq_some] at h2 g2
    · rw [(D.beta_head p').unique ⟨_, g2⟩ ⟨_, h2⟩]
    · rw [(D.beta_tail p').unique ⟨_, g2⟩ ⟨_, h2⟩]
  · cases s'' <;>
      simp only [dartEnds, Sum.elim_inl, cond_true, cond_false, Option.map_id',
        map_swap_eq_some] at h2 g2
    · rw [(D.alpha_head p').unique ⟨_, g2⟩ ⟨_, h2⟩]
    · rw [(D.alpha_tail p').unique ⟨_, g2⟩ ⟨_, h2⟩]

/-- The faces of the graph α ∪ β: the classes of all its darts with ends under the turn, and
one face for each side of a point-free arc. -/
def faces (D : PointedHeegaardDiagram) : Type :=
  Quot (turnRaw D.alphaEnds D.betaEnds D.positive)

/-- L7: every face lies in one region, the one on the left of its darts, and the boundary
cycles of the regions are the faces: the cycles of all regions together are as many as the
faces. -/
theorem sum_natCard_boundaryCycles (D : PointedHeegaardDiagram) :
    ∑ X : D.Region, Nat.card (boundaryCycles D X) = Nat.card (faces D) := by
  have : ∀ X, Finite (boundaryCycles D X) := fun X =>
    Finite.of_surjective (Quot.mk _) (fun q => Quot.exists_rep q)
  rw [← Nat.card_sigma]
  let f : (Σ X : D.Region, boundaryCycles D X) → faces D := fun x =>
    Quot.lift (fun d : Dart D.alphaLeft D.alphaRight D.betaLeft D.betaRight x.1 =>
      (Quot.mk _ d.1 : faces D)) (fun _ _ h => Quot.sound h) x.2
  have key : ∀ x y, EqvGen (turnRaw D.alphaEnds D.betaEnds D.positive) x y →
      ∀ X (hx : dartRegion D.alphaLeft D.alphaRight D.betaLeft D.betaRight x = X),
        ∃ hy : dartRegion D.alphaLeft D.alphaRight D.betaLeft D.betaRight y = X,
          (Quot.mk _ ⟨x, hx⟩ : boundaryCycles D X) = Quot.mk _ ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      intro X hx
      exact ⟨(dartRegion_eq_of_turnRaw D h).trans hx, Quot.sound h⟩
    | refl x => exact fun X hx => ⟨hx, rfl⟩
    | symm x y _ ih =>
      intro X hy
      obtain ⟨hy', -⟩ := ih _ rfl
      obtain ⟨hy'', e⟩ := ih X (hy'.symm.trans hy)
      exact ⟨hy'.symm.trans hy, e.symm⟩
    | trans x y z _ _ ih1 ih2 =>
      intro X hx
      obtain ⟨hy, e1⟩ := ih1 X hx
      obtain ⟨hz, e2⟩ := ih2 X hy
      exact ⟨hz, e1.trans e2⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨X, c⟩ ⟨X', c'⟩ h
    induction c using Quot.ind with | mk d => ?_
    induction c' using Quot.ind with | mk d' => ?_
    obtain ⟨hy, e⟩ := key d.1 d'.1 (Quot.eqvGen_exact h) X d.2
    obtain rfl : X = X' := hy.symm.trans d'.2
    exact congrArg (Sigma.mk X) e
  · intro c
    induction c using Quot.ind with | mk d => ?_
    exact ⟨⟨_, Quot.mk _ ⟨d, rfl⟩⟩, rfl⟩

/-- L8: Euler's formula through the faces. With `F` regions, `C` faces, `E` arcs with ends and
`V` points, `2 − 2g = 2F − C − E + V`: the surface made of a sphere with holes for each region
has Euler characteristic `V − E + C − 2(C − F)`. -/
theorem euler_faces (D : PointedHeegaardDiagram) :
    (2 - 2 * (D.g : ℤ)) = 2 * (Nat.card D.Region : ℤ) - Nat.card (faces D) -
      ((Nat.card {a // (D.alphaEnds a).isSome} : ℤ) + Nat.card {b // (D.betaEnds b).isSome}) +
      Nat.card D.Point := by
  have h1 : ∑ X : D.Region, (2 - (Nat.card (boundaryCycles D X) : ℤ)) =
      2 * (Nat.card D.Region : ℤ) - (Nat.card (faces D) : ℤ) := by
    have h2 : (Nat.card (faces D) : ℤ) =
        ∑ X : D.Region, (Nat.card (boundaryCycles D X) : ℤ) := by
      rw [← sum_natCard_boundaryCycles D]
      exact map_sum (Nat.castAddMonoidHom ℤ) _ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      h2, nsmul_eq_mul, mul_comm]
  rw [euler_eq' D, h1]


/-- The faces are counted after any renaming of the points and of the arcs. -/
theorem natCard_quot_turnRaw_congr {P A B P' A' B' : Type} (eP : P ≃ P') (eA : A ≃ A')
    (eB : B ≃ B') {aE : A → Option (P × P)} {bE : B → Option (P × P)} {pos : P → Bool}
    {aE' : A' → Option (P' × P')} {bE' : B' → Option (P' × P')} {pos' : P' → Bool}
    (hα : ∀ a, (aE a).map (Prod.map eP eP) = aE' (eA a))
    (hβ : ∀ b, (bE b).map (Prod.map eP eP) = bE' (eB b)) (hpos : ∀ p, pos p = pos' (eP p)) :
    Nat.card (Quot (turnRaw aE bE pos)) = Nat.card (Quot (turnRaw aE' bE' pos')) := by
  let e : (A ⊕ B) × Bool ≃ (A' ⊕ B') × Bool :=
    (Equiv.sumCongr eA eB).prodCongr (Equiv.refl Bool)
  have hends : ∀ d, dartEnds aE' bE' (e d) = (dartEnds aE bE d).map (Prod.map eP eP) := by
    rintro ⟨a | b, s⟩
    · show (aE' (eA a)).map _ = ((aE a).map _).map _
      rw [← hα a]
      cases aE a <;> cases s <;> rfl
    · show (bE' (eB b)).map _ = ((bE b).map _).map _
      rw [← hβ b]
      cases bE b <;> cases s <;> rfl
  have hleft : ∀ d, (e d).1.isLeft = d.1.isLeft := by
    rintro ⟨a | b, s⟩ <;> rfl
  have hdir : ∀ d, (e d).2 = d.2 := fun _ => rfl
  refine Nat.card_congr (Quot.congr e fun d d' => ?_)
  constructor
  · rintro ⟨hne, p, q, q', h1, h2, h3⟩
    refine ⟨by rw [hleft, hleft]; exact hne, eP p, eP q, eP q', ?_, ?_, ?_⟩
    · rw [hends, h1]; rfl
    · rw [hends, h2]; rfl
    · rw [hdir, hdir, hleft, ← hpos, h3]
  · rintro ⟨hne, p, q, q', h1, h2, h3⟩
    rw [hends] at h1 h2
    rw [hleft, hleft] at hne
    rw [hdir, hdir, hleft] at h3
    obtain ⟨⟨x, y⟩, hxy, h1'⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨⟨y', z⟩, hyz, h2'⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
    obtain ⟨hy, rfl⟩ := Prod.mk.inj h2'
    obtain rfl : y' = y := eP.injective hy
    exact ⟨hne, y', x, z, hxy, hyz, by rw [h3, hpos]⟩

/-- R8 data: two points `true`, `false` on one circle of each family, the arc `x` running from
`x` to `!x`, with the point `true` positive and the point `false` negative, have four faces
(bigons). -/
theorem r8_faces : Nat.card (Quot (turnRaw (fun x : Bool => some (x, !x))
    (fun x : Bool => some (x, !x)) (fun p : Bool => p))) = 4 := by
  rw [natCard_quot _ 4 (by decide +kernel)]
  decide +kernel

/-- R8: the crossing signs are seen. On a torus, one α and one β circle that meet in two points
of the same sign bound two squares (D3, the lens space L(2,1)); if the signs are opposite they
bound two bigons and an annulus (D4, `r8_three_regions`), and the data with two regions are
refused: the four faces in two regions would give a surface of genus two, and
`0 = 2·2 − 4 − 4 + 2` fails. -/
theorem r8_refused (D : PointedHeegaardDiagram) (hg : D.g = 1) (eP : D.Point ≃ Bool)
    (eA : D.AlphaArc ≃ Bool) (eB : D.BetaArc ≃ Bool)
    (hα : ∀ a, (D.alphaEnds a).map (Prod.map eP eP) = some (eA a, !eA a))
    (hβ : ∀ b, (D.betaEnds b).map (Prod.map eP eP) = some (eB b, !eB b))
    (hpos : ∀ p, D.positive p = eP p) (hR : Nat.card D.Region = 2) : False := by
  have h := euler_faces D
  have hC : Nat.card (faces D) = 4 :=
    (natCard_quot_turnRaw_congr eP eA eB hα hβ hpos).trans r8_faces
  have hA : Nat.card {a // (D.alphaEnds a).isSome} = 2 := by
    rw [Nat.card_congr ((Equiv.subtypeUnivEquiv fun a => ?_).trans eA), Nat.card_eq_fintype_card,
      Fintype.card_bool]
    have := hα a
    cases h' : D.alphaEnds a with
    | none => rw [h'] at this; exact absurd this (by simp)
    | some _ => rfl
  have hB : Nat.card {b // (D.betaEnds b).isSome} = 2 := by
    rw [Nat.card_congr ((Equiv.subtypeUnivEquiv fun b => ?_).trans eB), Nat.card_eq_fintype_card,
      Fintype.card_bool]
    have := hβ b
    cases h' : D.betaEnds b with
    | none => rw [h'] at this; exact absurd this (by simp)
    | some _ => rfl
  have hP : Nat.card D.Point = 2 := by
    rw [Nat.card_congr eP, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [hg, hC, hA, hB, hP, hR] at h
  norm_num at h

/-- The points `p`, `q` of D3–D5 as `true`, `false`. -/
def ptEquivBool : Pt ≃ Bool where
  toFun | .p => true | .q => false
  invFun b := if b then .p else .q
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- The arcs `one`, `two` of D3–D5 as `true`, `false`. -/
def arcEquivBool : Arc2 ≃ Bool where
  toFun | .one => true | .two => false
  invFun b := if b then .one else .two
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- R8 data: the diagram D4 of S¹ × S² has the points, arcs and signs of `r8_refused`, with
three regions. -/
theorem r8_three_regions : twoPointS1S2.g = 1 ∧
    (∀ a, (twoPointS1S2.alphaEnds a).map (Prod.map ptEquivBool ptEquivBool) =
      some (arcEquivBool a, !arcEquivBool a)) ∧
    (∀ b, (twoPointS1S2.betaEnds b).map (Prod.map ptEquivBool ptEquivBool) =
      some (arcEquivBool b, !arcEquivBool b)) ∧
    (∀ x, twoPointS1S2.positive x = ptEquivBool x) ∧ Nat.card twoPointS1S2.Region = 3 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro a; cases a <;> rfl
  · intro b; cases b <;> rfl
  · intro x; cases x <;> rfl
  · rw [Nat.card_eq_fintype_card]; rfl

end PointedHeegaardDiagram.Sanity
