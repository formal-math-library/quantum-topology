import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Complex
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie
import Mathlib.Algebra.Homology.Homotopy

/-!
# The chain maps of Reidemeister moves on disoriented complexes

Every entry of these maps is a surface with regions of genus zero whose seams are vertical away
from the move. For the first move the map is given outright. For the second it is fixed by the
component of the oriented resolution, which has coefficient one, and being a chain map. For the
third the complexes of both sides are retracted, by a correction on the layer where the highest
(or lowest) crossing makes a bigon, onto one complex; the map is fixed there by being a chain map
and by one component on the other layer: coefficient one if that layer is oriented, else minus one.

## Main definitions

* `ReidemeisterMove.IsDisorientedMoveMap`, `ReidemeisterMove.IsDisorientedInverseMoveMap`.
-/

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology Sum

variable {D D' : LinkDiagram}

/-- The height of a state. -/
abbrev stateHeight (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) : ℤ :=
  (B.card : ℤ) - D.numNegative

variable {R : Type} [CommRing R] {ω : Rˣ} {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}

/-- The entry of a chain map between two states, zero if their heights differ.

-/
noncomputable def mapEntry (φ : disorientedComplex D h ⟶ disorientedComplex D' h')
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    StateHom R ω B B' :=
  if hr : stateHeight D' B' = stateHeight D B then φ.f (stateHeight D B) ⟨B, rfl⟩ ⟨B', hr⟩ else 0

/-- The seams are vertical over the crossings in `K`, carried along `e`. -/
def IsVerticalOn {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (e : Fin D.numCrossings → Fin D'.numCrossings) (K : Set (Fin D.numCrossings))
    (mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B') : Prop :=
  ∀ m : StateMark D B, m.1.1 ∈ K →
    ∃ m' : StateMark D' B', mate (inl m) = inr m' ∧ m'.1.1 = e m.1.1 ∧ m'.2 = m.2

/-- The new seams of a second move join the marks of the two new crossings, each sink to the
other's source. -/
def IsBigonCap {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (a b : Fin D'.numCrossings)
    (mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B') : Prop :=
  ∀ m m' : StateMark D' B', m.1.1 = a → m'.1.1 = b → m'.2 = !m.2 → mate (inr m) = inr m'

/-- A point joined to its image. -/
def alongMap (φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram) :
    EndPoint D D' → EndPoint D D' → Prop :=
  fun p q => ∃ x, p = inl x ∧ q = inr (φ x)

section moves

variable (R ω)

/-- The entry at two states of the map of a first move: into the oriented resolution of the kink,
which cuts off the loop, the old surface beside a disc on the loop for a negative kink and with
the loop split off from the strand for a positive one; zero into other states. At `ω ^ 2 = -1`
neck cutting makes this one surface equal to the two terms of the source's map. -/
def IsKinkEntry (M : ReidemeisterOneData D D') (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) (x : StateHom R ω B B') : Prop :=
  if B' = (if D'.isPositive M.crossing = true then B.image M.old
      else insert M.crossing (B.image M.old)) then
    ∃ mate, ∃ hm : IsSeamPairing (S := disorientedSmoothing D B)
        (T := disorientedSmoothing D' B') mate,
      IsVerticalOn M.old Set.univ mate ∧
        x = stateHom R ω hm fun p q => alongMap (mapPoint M.old (kinkPoint M.crossing M.s)) p q ∨
          (D'.isPositive M.crossing = true ∧ p = inr (.inl (M.crossing, M.s)) ∧
            q = inr (.inl (D'.opposite (M.crossing, M.s))))
  else x = 0

/-- The slots of the sides of a bigon or triangle. -/
def IsSideSlot (L : List (Fin D.numCrossings × Fin 4)) (x : Fin D.numCrossings × Fin 4) : Prop :=
  x ∈ L ∨ D.edge x ∈ L

/-- The point is at no side of the bigon or triangle. -/
def IsOuterPoint (L : List (Fin D.numCrossings × Fin 4)) :
    MarkedPoint D.toUnorientedDiagram → Prop
  | .inl x => ¬IsSideSlot L x
  | .inr _ => True

/-- Two slots joined by an edge, or by an arc of a new crossing when the two strands of the bigon
pass through. -/
def BigonStep (M : ReidemeisterTwoData D D') (x y : Fin D'.numCrossings × Fin 4) : Prop :=
  y = D'.edge x ∨
    (x.1 = M.crossingA ∨ x.1 = M.crossingB) ∧ y = D'.smoothPartner {M.crossingB} x

/-- The points joined by the surfaces of a second move: a slot with its copy and with the outer
slots of the bigon on the strand that leaves the copy, and a free circle with the outer points of
the circle that it becomes. -/
def bigonJoin (M : ReidemeisterTwoData D D') : EndPoint D D' → EndPoint D D' → Prop
  | .inl (.inl x), .inr q => q = .inl (M.old x.1, x.2) ∨ ∃ y, q = .inl y ∧
      (y.1 = M.crossingA ∨ y.1 = M.crossingB) ∧
      IsOuterPoint [(M.crossingA, M.s), (M.crossingA, M.s + 3)] q ∧
      Relation.EqvGen (BigonStep M) (M.old x.1, x.2) y
  | .inl (.inr k), .inr q => IsOuterPoint [(M.crossingA, M.s), (M.crossingA, M.s + 3)] q ∧
      markedCircle q {M.crossingB} = markedCircle (M.freeCircle k) {M.crossingB}
  | _, _ => False

/-- The entry at two states of the map of a second move: into the two states without equal
smoothings of the new crossings, the surface with the old seams vertical; with coefficient one if
both new crossings are resolved in the oriented way there, and otherwise a unit and the new seams
joining each crossing to the other; zero into other states. -/
def IsBigonEntry (M : ReidemeisterTwoData D D') (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) (x : StateHom R ω B B') : Prop :=
  if B' = insert M.crossingB (B.image M.old) ∨ B' = insert M.crossingA (B.image M.old) then
    ∃ u : R, IsUnit u ∧ ∃ mate, ∃ hm : IsSeamPairing (S := disorientedSmoothing D B)
        (T := disorientedSmoothing D' B') mate,
      IsVerticalOn M.old Set.univ mate ∧ IsBigonCap M.crossingA M.crossingB mate ∧
        (¬IsDisorientedAt D' B' M.crossingA → u = 1) ∧
        x = u • stateHom R ω hm (bigonJoin M)
  else x = 0

/-- Two slots at the given corners that lie on one local strand: joined by the arcs there, by an
edge whose start is linked to nothing in the other diagram, as is a side of a triangle, or by such
a link. -/
def LocalStep (K : Set (Fin D.numCrossings)) (K' : Set (Fin D'.numCrossings))
    (join : EndPoint D D' → EndPoint D D' → Prop) (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) :
    (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4) →
      (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4) → Prop
  | .inl x, .inl y => x.1 ∈ K ∧
      (y = D.smoothPartner B x ∨ (∀ q, ¬join (inl (inl x)) q) ∧ y = D.edge x)
  | .inr x, .inr y => x.1 ∈ K' ∧
      (y = D'.smoothPartner B' x ∨ (∀ p, ¬join p (inr (inl x))) ∧ y = D'.edge x)
  | .inl x, .inr y => x.1 ∈ K ∧ join (inl (inl x)) (inr (inl y))
  | .inr _, .inl _ => False

/-- A surface between two states with minimal seams at a move: vertical, in both diagrams, away
from the corners `K`; at the corners each seam stays on one local strand, and without its seams the
surface joins the given points, with genus zero and Euler characteristic zero, as do an identity
cylinder and a saddle with a disc attached.



-/
def IsMinimalSeamSurface (e : Fin D.numCrossings → Fin D'.numCrossings) (K : Set (Fin D.numCrossings))
    (join : EndPoint D D' → EndPoint D D' → Prop) (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings))
    (f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')) : Prop :=
  ∃ mate, ∃ hm : IsSeamPairing (S := disorientedSmoothing D B)
      (T := disorientedSmoothing D' B') mate,
    IsVerticalOn e Kᶜ mate ∧
      (∀ n : StateMark D' B', n.1.1 ∉ e '' K → ∃ m, mate (inr n) = inl m) ∧
      (∀ m, Sum.elim (fun n => n.1.1 ∈ K) (fun n => n.1.1 ∈ e '' K) m →
        Relation.EqvGen (LocalStep K (e '' K) join B B')
          (Sum.map (fun n => markSlot D B n true) (fun n => markSlot D' B' n true) m)
          (Sum.map (fun n => markSlot D B n true) (fun n => markSlot D' B' n true) (mate m))) ∧
      f = stateSurface hm join ∧ f.eulerChar = 0

/-- A triangle to be slid: that of a third move, in either of its two configurations. -/
def Triangle (D D' : LinkDiagram) : Type :=
  ReidemeisterThreeData D D' ⊕ ReidemeisterThreeData D.mirror D'.mirror

namespace Triangle

/-- The triangle of a third move in the first configuration. -/
def ofThree (M : ReidemeisterThreeData D D') : Triangle D D' :=
  .inl M

/-- The triangle of a third move in the second configuration, seen from its mirror image. -/
def ofMirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror) : Triangle D D' :=
  .inr M

variable (T : Triangle D D')

/-- The first corner on the sliding strand. -/
def a : Fin D.numCrossings :=
  match T with
  | .inl M => M.crossingA
  | .inr M => M.crossingA

/-- The second corner on the sliding strand. -/
def b : Fin D.numCrossings :=
  match T with
  | .inl M => M.crossingB
  | .inr M => M.crossingB

/-- The corner off the sliding strand. -/
def c : Fin D.numCrossings :=
  match T with
  | .inl M => M.crossingC
  | .inr M => M.crossingC

/-- The numbering after the slide, by position. -/
def position : Fin D.numCrossings ≃ Fin D'.numCrossings :=
  match T with
  | .inl M => finCongr M.numCrossings_eq
  | .inr M => finCongr M.numCrossings_eq

/-- The point that a point becomes in the third move, the triangle sliding across to the other side
of a strand.



-/
def slide : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram :=
  match T with
  | .inl M => M.slidPoint
  | .inr M => fun p => mirrorPoint D' (M.slidPoint
      (Sum.map (D.rotateSlots fun c => if D.isPositive c then 3 else 1).symm id p))

/-- The sides, by slots where they start. -/
def sides : List (Fin D.numCrossings × Fin 4) :=
  match T with
  | .inl M => (ReidemeisterMove.three M).oldSides
  | .inr M => (ReidemeisterMove.mirrorThree M).oldSides

/-- Whether the layer in which the slide is an isotopy has the `1`-smoothing at `c`: so in the
first configuration, and in the second not. -/
def isotopyAt : Bool :=
  match T with
  | .inl _ => true
  | .inr _ => false

/-- The corners. -/
def corners : Set (Fin D.numCrossings) :=
  {T.a, T.b, T.c}

/-- The state has `c` smoothed so that the slide is an isotopy. -/
def InIsotopyLayer (B : Finset (Fin D.numCrossings)) : Prop :=
  decide (T.c ∈ B) = T.isotopyAt

/-- The state lies off that layer and has the bigon without a small circle. -/
def IsStraight (B : Finset (Fin D.numCrossings)) : Prop :=
  decide (T.c ∈ B) = !T.isotopyAt ∧ decide (T.a ∈ B) = T.isotopyAt ∧
    decide (T.b ∈ B) = !T.isotopyAt

/-- A state of the complex onto which both sides retract. -/
def InSummand (B : Finset (Fin D.numCrossings)) : Prop :=
  T.InIsotopyLayer B ∨ T.IsStraight B

/-- The state with both smoothings on the sliding strand changed. -/
def toggle (B : Finset (Fin D.numCrossings)) : Finset (Fin D.numCrossings) :=
  symmDiff B {T.a, T.b}

/-- An outer point joined to itself. -/
def keepOuter : EndPoint D D → EndPoint D D → Prop :=
  fun p q => ∃ x, IsOuterPoint T.sides x ∧ p = inl x ∧ q = inr x

/-- An outer point joined to where it slides. -/
def slideOuter : EndPoint D D' → EndPoint D D' → Prop :=
  fun p q => ∃ x, IsOuterPoint T.sides x ∧ p = inl x ∧ q = inr (T.slide x)

open scoped Classical in
/-- An entry of the inclusion of the retract: a cylinder, or from a straight state one correction. -/
def IsRetractEntry (B A : Finset (Fin D.numCrossings))
    (c : R) (f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D A)) :
    Prop :=
  if A = B then c = 1 ∧
    f = stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B A) (samePoint D)
  else if T.IsStraight B ∧ A = T.toggle B then
    IsUnit c ∧ IsMinimalSeamSurface id T.corners T.keepOuter B A f
  else False

/-- In the isotopy layer, the state at which the map of the move is normalised: both other
corners oriented if the layer is oriented, and both smoothed opposite to `c` if not. -/
def IsNormalState (B : Finset (Fin D.numCrossings)) : Prop :=
  T.InIsotopyLayer B ∧
    if D.isPositive T.c = T.isotopyAt then
      decide (T.a ∈ B) = !T.isotopyAt ∧ decide (T.b ∈ B) = !T.isotopyAt
    else ¬IsDisorientedAt D B T.a ∧ ¬IsDisorientedAt D B T.b

/-- The strands of a disoriented isotopy layer point round the triangle. -/
def IsCyclic : Prop :=
  D.isPositive T.c = T.isotopyAt ∧ D.isPositive T.a = T.isotopyAt

/-- Where the seams of the normalised component run outside a cyclic triangle: by position if the
isotopy layer is oriented; else from `a` to `c` and from `c` to the position of `b`. -/
def seamPosition : Fin D.numCrossings ≃ Fin D'.numCrossings :=
  if D.isPositive T.c = T.isotopyAt then
    ((Equiv.swap T.a T.c).trans (Equiv.swap T.a T.b)).trans T.position
  else T.position

/-- The seams of a cyclic triangle: caps between `b` and `c` before the slide and between the
positions of `a` and `c` after it, each sink to the other's source; vertical away from it. -/
def cyclicMate (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B' :=
  Sum.elim
    (fun m => if m.1.1 = T.a ∨ m.1.1 = T.b ∨ m.1.1 = T.c then
        if h : IsDisorientedAt D B (Equiv.swap T.b T.c m.1.1) then inl (⟨_, h⟩, !m.2)
        else inl (m.1, !m.2)
      else crossingMate T.position B B' (inl m))
    fun m => if m.1.1 = T.position T.a ∨ m.1.1 = T.position T.b ∨ m.1.1 = T.position T.c then
        if h : IsDisorientedAt D' B' (Equiv.swap (T.position T.a) (T.position T.c) m.1.1) then
          inr (⟨_, h⟩, !m.2)
        else inr (m.1, !m.2)
      else crossingMate T.position B B' (inr m)

open scoped Classical in
/-- The pairing behind the seams of a third move at a normal state: caps between two corners at a
cyclic triangle, otherwise vertical away from the triangle and along the strands in it. -/
noncomputable def normalMate (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) :
    StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B' :=
  if T.IsCyclic then T.cyclicMate B B' else crossingMate T.seamPosition B B'

/-- The seams of the normalised component pair entries with exits. -/
theorem isSeamPairing_normalMate (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) :
    IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B')
      (T.normalMate B B') := by
  rw [normalMate]
  split_ifs
  swap
  · exact isSeamPairing_crossingMate T.seamPosition B B'
  obtain ⟨-, entry⟩ := isSeamPairing_crossingMate T.position B B'
  have hl : ∀ m : StateMark D B, T.cyclicMate B B' (inl m) =
      if m.1.1 = T.a ∨ m.1.1 = T.b ∨ m.1.1 = T.c then
        if h : IsDisorientedAt D B (Equiv.swap T.b T.c m.1.1) then inl (⟨_, h⟩, !m.2)
        else inl (m.1, !m.2)
      else crossingMate T.position B B' (inl m) := fun _ => rfl
  have hr : ∀ m : StateMark D' B', T.cyclicMate B B' (inr m) =
      if m.1.1 = T.position T.a ∨ m.1.1 = T.position T.b ∨ m.1.1 = T.position T.c then
        if h : IsDisorientedAt D' B' (Equiv.swap (T.position T.a) (T.position T.c) m.1.1) then
          inr (⟨_, h⟩, !m.2)
        else inr (m.1, !m.2)
      else crossingMate T.position B B' (inr m) := fun _ => rfl
  have inv : ∀ x, T.cyclicMate B B' (T.cyclicMate B B' x) = x := by
    rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩)
    · by_cases hK : c = T.a ∨ c = T.b ∨ c = T.c
      · have hK' : Equiv.swap T.b T.c c = T.a ∨ Equiv.swap T.b T.c c = T.b ∨
            Equiv.swap T.b T.c c = T.c := by
          rw [Equiv.swap_apply_def]; split_ifs <;> tauto
        by_cases h : IsDisorientedAt D B (Equiv.swap T.b T.c c) <;>
          simp [hl, hK, hK', h, hc]
      · by_cases h : IsDisorientedAt D' B' (T.position c) <;>
          simp [hl, hr, crossingMate, hK, h, hc]
    · by_cases hK : c = T.position T.a ∨ c = T.position T.b ∨ c = T.position T.c
      · have hK' : Equiv.swap (T.position T.a) (T.position T.c) c = T.position T.a ∨
            Equiv.swap (T.position T.a) (T.position T.c) c = T.position T.b ∨
            Equiv.swap (T.position T.a) (T.position T.c) c = T.position T.c := by
          rw [Equiv.swap_apply_def]; split_ifs <;> tauto
        by_cases h : IsDisorientedAt D' B' (Equiv.swap (T.position T.a) (T.position T.c) c) <;>
          simp [hr, hK, hK', h, hc]
      · have hK' : ¬(T.position.symm c = T.a ∨ T.position.symm c = T.b ∨
            T.position.symm c = T.c) := by simpa [Equiv.symm_apply_eq] using hK
        by_cases h : IsDisorientedAt D B (T.position.symm c) <;>
          simp [hl, hr, crossingMate, hK, hK', h, hc]
  refine ⟨inv, ?_⟩
  rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩)
  · show isEntry (disorientedSmoothing D B) (disorientedSmoothing D' B')
      (T.cyclicMate B B' (inl _)) = _
    by_cases hK : c = T.a ∨ c = T.b ∨ c = T.c
    · by_cases h : IsDisorientedAt D B (Equiv.swap T.b T.c c) <;>
        simp [hl, hK, h, isEntry, disorientedSmoothing]
    · rw [hl, if_neg hK]
      exact entry (inl (⟨c, hc⟩, t))
  · show isEntry (disorientedSmoothing D B) (disorientedSmoothing D' B')
      (T.cyclicMate B B' (inr _)) = _
    by_cases hK : c = T.position T.a ∨ c = T.position T.b ∨ c = T.position T.c
    · by_cases h : IsDisorientedAt D' B' (Equiv.swap (T.position T.a) (T.position T.c) c) <;>
        simp [hr, hK, h, isEntry, disorientedSmoothing]
    · rw [hr, if_neg hK]
      exact entry (inr (⟨c, hc⟩, t))

/-- The surface of the component of a third move at a normal state, where the coefficient is set:
without its seams the slide, with the minimal seams, that is caps between two corners at a cyclic
triangle, otherwise vertical away from the triangle and along the strands in it.



-/
noncomputable def normalSurface {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (_hB : T.IsNormalState B)
    (_hB' : B' = B.image T.position) :
    DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B') :=
  stateSurface (T.isSeamPairing_normalMate B B') T.slideOuter

open scoped Classical in
/-- An entry of the inclusion of the retract after the slide: coefficient `±1` at the normal
state, a unit elsewhere. -/
def IsSlideEntry (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))
    (c : R) (f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')) :
    Prop :=
  if T.InIsotopyLayer B ∧ B' = B.image T.position then
    (∀ (hB : T.IsNormalState B) (hB' : B' = B.image T.position),
      c = (if D.isPositive T.c = T.isotopyAt then -1 else 1) ∧ f = T.normalSurface hB hB') ∧
    (¬T.IsNormalState B →
      IsUnit c ∧ IsMinimalSeamSurface T.position T.corners T.slideOuter B B' f)
  else if T.IsStraight B ∧
      (B' = B.image T.position ∨ B' = (T.toggle B).image T.position) then
    IsUnit c ∧ IsMinimalSeamSurface T.position T.corners T.slideOuter B B' f
  else False

/-- The morphism is an allowed multiple of a surface, or zero if none is allowed. -/
def IsEntryOf {X Y : UndottedDisorientedCob R ω}
    (allowed : R → DisorientedSurface X.smoothing Y.smoothing → Prop) (x : X ⟶ Y) : Prop :=
  (∃ c f, allowed c f ∧ ∃ hf, x = c • UndottedDisorientedCob.ofSurface f hf) ∨
    ((∀ c f, ¬allowed c f) ∧ x = 0)

/-- An allowed multiple of a reversed surface, or zero if none is allowed. -/
def IsReverseEntryOf {X Y : UndottedDisorientedCob R ω}
    (allowed : R → DisorientedSurface X.smoothing Y.smoothing → Prop) (x : Y ⟶ X) : Prop :=
  (∃ c f, allowed c f ∧ ∃ hf, x = c • UndottedDisorientedCob.ofSurface f.reverse hf) ∨
    ((∀ c f, ¬allowed c f) ∧ x = 0)

open scoped Classical in
/-- A chain map carries the inclusion of the common retract into the complex before the slide to
that into the complex after it, for a triangle of the first configuration. -/
def CarriesInclusions (M : ReidemeisterThreeData D D')
    (φ : disorientedComplex D h ⟶ disorientedComplex D' h') : Prop :=
  let T := ofThree M
  ∃ (g : ∀ B A, StateHom (D := D) (D' := D) R ω B A) (g' : ∀ B B', StateHom (D := D) R ω B B'),
    (∀ B A, T.InSummand B → IsEntryOf R ω (T.IsRetractEntry R B A) (g B A)) ∧
    (∀ B B', T.InSummand B → IsEntryOf R ω (T.IsSlideEntry R B B') (g' B B')) ∧
    (∀ B C, T.InSummand B → ∑ A, g B A ≫ edgeMap ω D A C =
      ∑ B₁ ∈ Finset.univ.filter T.InSummand, (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g B₁ C) ∧
    ∀ B B', T.InSummand B → ∑ A, g B A ≫ mapEntry φ A B' = g' B B'

open scoped Classical in
/-- A chain map carries the projection of the complex after the slide onto the common retract to
that of the complex before it, for a triangle of the second configuration. -/
def CarriesProjections (M : ReidemeisterThreeData D.mirror D'.mirror)
    (φ : disorientedComplex D h ⟶ disorientedComplex D' h') : Prop :=
  let T := ofMirrorThree M
  ∃ (g : ∀ A J, StateHom (D := D) (D' := D) R ω A J)
    (g' : ∀ B' J, StateHom (D := D') (D' := D) R ω B' J),
    (∀ A J, T.InSummand J → IsReverseEntryOf R ω (T.IsRetractEntry R J A) (g A J)) ∧
    (∀ B' J, T.InSummand J → IsReverseEntryOf R ω (T.IsSlideEntry R J B') (g' B' J)) ∧
    (∀ A J, T.InSummand J → ∑ C, edgeMap ω D A C ≫ g C J =
      ∑ J₁ ∈ Finset.univ.filter T.InSummand, g A J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J) ∧
    (∀ B' J, T.InSummand J → ∑ C, edgeMap ω D' B' C ≫ g' C J =
      ∑ J₁ ∈ Finset.univ.filter T.InSummand, g' B' J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J) ∧
    ∀ B J, T.InSummand J → ∑ A, mapEntry φ B A ≫ g' A J = g B J

/-- A chain map of a third move, up to homotopy: simplifying one side to the complex to which
both sides simplify, followed by unsimplifying to the other. So a homotopic map carries the
inclusion of that complex on the one side to that on the other, if the layer in which the slide is
an isotopy is last, and one projection to the other if it is first, as for `hml`.



-/
def IsThirdMoveMap (T : Triangle D D') (φ : disorientedComplex D h ⟶ disorientedComplex D' h') :
    Prop :=
  (ω : R) ^ 2 = -1 ∧ ∃ φ₀ : disorientedComplex D h ⟶ disorientedComplex D' h',
    Nonempty (Homotopy φ φ₀) ∧
      match T with
      | .inl M => CarriesInclusions R ω M φ₀
      | .inr M => CarriesProjections R ω M φ₀

end Triangle

end moves

end Canon.ClarkMorrisonWalker

namespace Canon.LinkHomology.ReidemeisterMove

open ClarkMorrisonWalker CategoryTheory

variable {D D' : LinkDiagram} {R : Type} [CommRing R] {ω : Rˣ}
  {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}

/-- A chain map of disoriented complexes associated to a Reidemeister move by Clark, Morrison and
Walker.



-/
def IsDisorientedMoveMap (m : ReidemeisterMove D D')
    (φ : disorientedComplex D h ⟶ disorientedComplex D' h') : Prop :=
  match m with
  | .one M => (ω : R) ^ 2 = -1 ∧ ∀ B B', IsKinkEntry R ω M B B' (mapEntry φ B B')
  | .two M => (ω : R) ^ 2 = -1 ∧ ∀ B B', IsBigonEntry R ω M B B' (mapEntry φ B B')
  | .three M => Triangle.IsThirdMoveMap R ω (Triangle.ofThree M) φ
  | .mirrorThree M => Triangle.IsThirdMoveMap R ω (Triangle.ofMirrorThree M) φ

/-- A chain map associated to the inverse of a Reidemeister move: a homotopy inverse of a map of
the move.



-/
def IsDisorientedInverseMoveMap (m : ReidemeisterMove D D')
    (ψ : disorientedComplex D' h' ⟶ disorientedComplex D h) : Prop :=
  ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h', m.IsDisorientedMoveMap φ ∧
    Nonempty (Homotopy (φ ≫ ψ) (𝟙 _)) ∧ Nonempty (Homotopy (ψ ≫ φ) (𝟙 _))

end Canon.LinkHomology.ReidemeisterMove
