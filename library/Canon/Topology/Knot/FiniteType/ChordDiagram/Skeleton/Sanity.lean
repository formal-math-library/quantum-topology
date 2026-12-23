import Canon.Lemmas.ComplementaryLemmas.TwoInvolutions
import Canon.Topology.Knot.FiniteType.ChordDiagram.Skeleton
import Canon.Topology.Knot.FiniteType.ChordDiagram.Skeleton.Widening.FurtherChecks
import Canon.Topology.Knot.FiniteType.ChordDiagram.Skeleton.Widening.FurtherChecks4
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Tests for Jacobi diagrams with support a set of points

A diagram `D : JacobiDiagram (.twist 0) (Fin m)` has support the points `0, …, m - 1` when it
has exactly one leg at each of them (`JacobiDiagram.IsOnPoints`).  The tests give the strut on two
points and the tripod on three points as examples, a diagram with two legs at one point and the
empty diagram on one point as non-examples, and prove that such a diagram has exactly `m` legs
and that the condition says that each point carries exactly one leg.

# Tests for Jacobi diagrams with support a skeleton

`UniTrivalentGraph.IsOnSkeleton` and `UniTrivalentGraph.SkeletonClass`: a chord and a tripod on an
arc and the theta graph are examples; a chord ending at an end of the arc and an edge with free
ends are not.  Univalent vertices sit at distinct interior points.  Two diagrams are the same
exactly when a bijection of half-edges and an orientation-preserving homeomorphism of the
skeleton relate them: the name of the ends of a chord and the position of its ends do not
matter, while the component carrying the chord and the cyclic order at a trivalent vertex do.
On a circle component a chord may be rotated by any angle and the two parallel pairs of chords
with ends at the quarter points are one diagram, while parallel and crossed chords are two.

# Tests for chord diagrams with support a skeleton

`UniTrivalentGraph.IsChordDiagram`: a chord inside an arc is a chord diagram; the theta graph and
the tripod on an arc (trivalent vertices), a chord ending at an end of an arc and an edge with
free ends are not.  A chord diagram is a graph each of whose half-edges ends at a point of the
skeleton off the ends of the arcs; these points are pairwise different, and a chord diagram of
degree `k` has `2 k` half-edges, that is `k` chords.

# Tests for oriented arcs of a skeleton

`TangleSkeleton.IsOrientedArc`: a whole interval component and its first half are oriented arcs,
the component run backwards is not; on a circle the counterclockwise arc between two angles less
than a full turn apart is one, the whole circle and a clockwise arc are not.  An oriented arc is
continuous and injective, and on an interval component it ends after the point where it starts.

# Tests for the AS, IHX and STU relators

`UniTrivalentGraph.skeletonRelations`: the tripod on an arc minus two nested chords plus two
crossed chords is an STU relator; a diagram plus its image under the AS move, and a diagram plus
its two images under the IHX move, are relators.  The coefficients of a relator add up to `1`,
`2` or `3` and all three values occur, so a difference of two diagrams is never a relator; every
relator is homogeneous in the degree.  Modulo the relators the tripod is the nested chords minus
the crossed chords, and the AS move changes the sign.  IHX on a concrete diagram: for two
trivalent vertices joined by an edge and four univalent vertices on four intervals, the diagrams
with the cyclic orders `(e,1,2),(e,3,4)`, `(e,2,3),(e,1,4)` and `(e,3,1),(e,2,4)` sum to a
relator, as the Jacobi identity `[[1,2],3] + [[2,3],1] + [[3,1],2] = 0` demands; they are three
different diagrams.

# Tests for the skeleton of a Jacobi diagram

`UniTrivalentGraph.SkeletonHalfEdge` and `UniTrivalentGraph.SkeletonEdge`: all wheels have the same
skeleton, a circle; a trivalent graph is its own skeleton, and that of a tripod is empty.  An edge of
a skeleton has two ends or none.
-/

namespace ChordDiagramSkeletonSanity

open JacobiDiagram (HalfEdge)

/-- Whether a half-edge is a leg. -/
def isLeg {m : ℕ} : HalfEdge (.twist 0) (Fin m) → Bool
  | .leg _ _ => true
  | _ => false

/-- Whether a half-edge is a leg at the point `i`. -/
def isLegAt {m : ℕ} (i : Fin m) : HalfEdge (.twist 0) (Fin m) → Bool
  | .leg j _ => j = i
  | _ => false

/-- The empty diagram on `m` points. -/
def emptyDiagram (m : ℕ) : JacobiDiagram (.twist 0) (Fin m) :=
  ⟨∅, id, fun _ => rfl, fun _ => by simp, fun _ _ _ h => by simp at h⟩

/-- The strut on two points: one edge from a leg at the point `0` to a leg at the point `1`. -/
def strut : JacobiDiagram (.twist 0) (Fin 2) where
  ends := {.leg 0 0, .leg 1 0}
  pair e := if e = .leg 0 0 then .leg 1 0 else if e = .leg 1 0 then .leg 0 0 else e
  pair_pair e := by split_ifs <;> simp_all
  pair_eq_self e := by split_ifs <;> simp_all
  inner_mem v k k' h := by simp at h

/-- One edge with both of its legs at the single point `0`. -/
def loopStrut : JacobiDiagram (.twist 0) (Fin 1) where
  ends := {.leg 0 0, .leg 0 1}
  pair e := if e = .leg 0 0 then .leg 0 1 else if e = .leg 0 1 then .leg 0 0 else e
  pair_pair e := by split_ifs <;> simp_all
  pair_eq_self e := by split_ifs <;> simp_all
  inner_mem v k k' h := by simp at h

/-- The pairing of the tripod: the slot `k` of the vertex `0` is joined to the leg at the point
`k`. -/
def tripodPair : HalfEdge (.twist 0) (Fin 3) → HalfEdge (.twist 0) (Fin 3)
  | .inner 0 k => .leg k 0
  | .leg y 0 => .inner 0 y
  | e => e

/-- The tripod on three points: one trivalent vertex whose three edges end in legs at the points
`0`, `1` and `2`. -/
def tripod : JacobiDiagram (.twist 0) (Fin 3) where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .leg 0 0, .leg 1 0, .leg 2 0}
  pair := tripodPair
  pair_pair := by rintro (⟨_ | v, k⟩ | ⟨y, _ | n⟩ | ⟨j, t⟩) <;> rfl
  pair_eq_self := by
    rintro (⟨_ | v, k⟩ | ⟨y, _ | n⟩ | ⟨j, t⟩) <;> (try fin_cases k) <;> (try fin_cases y) <;>
      simp [tripodPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The strut has support the two points. -/
theorem strut_isOnPoints : strut.IsOnPoints := by
  intro i
  refine ⟨0, ?_, fun n hn => ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> simpa [strut] using hn

/-- The tripod has support the three points. -/
theorem tripod_isOnPoints : tripod.IsOnPoints := by
  intro i
  refine ⟨0, ?_, fun n hn => ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> simpa [tripod] using hn

/-- A diagram with two legs at one point does not have that point as its support. -/
theorem not_isOnPoints_loopStrut : ¬ loopStrut.IsOnPoints := by
  intro h
  obtain ⟨n, -, hu⟩ := h 0
  have h0 := hu 0 (by decide)
  have h1 := hu 1 (by decide)
  omega

/-- The empty diagram does not have support one point: the point carries no leg. -/
theorem not_isOnPoints_emptyDiagram_one : ¬ (emptyDiagram 1).IsOnPoints := by
  intro h
  obtain ⟨n, hn, -⟩ := h 0
  simp [emptyDiagram] at hn

/-- The empty diagram has support the empty set of points. -/
theorem isOnPoints_emptyDiagram_zero : (emptyDiagram 0).IsOnPoints :=
  fun i => i.elim0

/-- A diagram with support `m` points has exactly `m` legs. -/
theorem card_legs_of_isOnPoints {m : ℕ} {D : JacobiDiagram (.twist 0) (Fin m)}
    (h : D.IsOnPoints) : (D.ends.filter fun e => isLeg e).card = m := by
  choose n hn hu using h
  have key : D.ends.filter (fun e => isLeg e) =
      Finset.univ.image fun i => HalfEdge.leg i (n i) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hl⟩
      cases e with
      | leg i k => exact ⟨i, by rw [hu i k he]⟩
      | inner v k => simp [isLeg] at hl
      | foot j t => simp [isLeg] at hl
    · rintro ⟨i, rfl⟩
      exact ⟨hn i, rfl⟩
  rw [key, Finset.card_image_of_injective _ (fun i j hij => by injection hij), Finset.card_univ,
    Fintype.card_fin]

/-- A diagram has support the points `0, …, m - 1` exactly when each point carries one leg. -/
theorem isOnPoints_iff_card_eq_one {m : ℕ} (D : JacobiDiagram (.twist 0) (Fin m)) :
    D.IsOnPoints ↔ ∀ i, (D.ends.filter fun e => isLegAt i e).card = 1 := by
  have key : ∀ i (e : HalfEdge (.twist 0) (Fin m)),
      e ∈ D.ends.filter (fun e => isLegAt i e) ↔ ∃ n, e = .leg i n ∧ .leg i n ∈ D.ends := by
    intro i e
    rw [Finset.mem_filter]
    cases e with
    | leg j k =>
      constructor
      · rintro ⟨he, hl⟩
        obtain rfl : j = i := by simpa [isLegAt] using hl
        exact ⟨k, rfl, he⟩
      · rintro ⟨n, hn, he⟩
        injection hn with h1 h2
        subst h1 h2
        exact ⟨he, by simp [isLegAt]⟩
    | inner v k => simp [isLegAt]
    | foot j t => simp [isLegAt]
  refine forall_congr' fun i => ?_
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨n, hn, hu⟩
    refine ⟨.leg i n, Finset.ext fun e => ?_⟩
    rw [key, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl, hk⟩
      rw [hu k hk]
    · rintro rfl
      exact ⟨n, rfl, hn⟩
  · rintro ⟨a, ha⟩
    have ha' : a ∈ D.ends.filter (fun e => isLegAt i e) := by
      rw [ha]
      exact Finset.mem_singleton_self a
    obtain ⟨n, rfl, hn⟩ := (key i a).1 ha'
    refine ⟨n, hn, fun k hk => ?_⟩
    have hk' : HalfEdge.leg i k ∈ D.ends.filter (fun e => isLegAt i e) :=
      (key i _).2 ⟨k, rfl, hk⟩
    rw [ha, Finset.mem_singleton] at hk'
    injection hk'

/-! ### Jacobi diagrams with support a skeleton (`IsOnSkeleton`, `SkeletonClass`) -/

noncomputable section

open UniTrivalentGraph

section Skeleton

open unitInterval

variable {X : TangleSkeleton}

/-- The point `q` of the unit interval, for a rational `q` between `0` and `1`. -/
def pt (q : ℚ) (h : 0 ≤ q ∧ q ≤ 1) : I :=
  ⟨q, by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- One chord on the arc `j` of `X`: an edge whose two univalent vertices sit at the points `a`
and `b` of that arc. -/
def chord (X : TangleSkeleton) (j : Fin X.arcs) (a b : I) (hab : a ≠ b) :
    UniTrivalentGraph X.Point where
  HalfEdge := Bool
  pair := not
  pair_pair := Bool.not_not
  pair_ne h := by cases h <;> decide
  rot := id
  rot_rot_rot _ := rfl
  foot h := some (.inr (j, cond h b a))
  rot_eq_of_foot _ _ _ := rfl
  foot_injective h h' x hh hh' := by
    have e := (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ (hh.trans hh'.symm)))).2
    cases h <;> cases h'
    · rfl
    · exact absurd e hab
    · exact absurd e.symm hab
    · rfl

/-- One edge with no vertex on the skeleton: its two univalent vertices are free. -/
def freeStrut (α : Type) : UniTrivalentGraph α where
  HalfEdge := Bool
  pair := not
  pair_pair := Bool.not_not
  pair_ne h := by cases h <;> decide
  rot := id
  rot_rot_rot _ := rfl
  foot _ := none
  rot_eq_of_foot _ _ h := by cases h
  foot_injective _ _ _ h := by cases h

/-- The theta graph: two trivalent vertices joined by three edges, no univalent vertex. -/
def theta (α : Type) : UniTrivalentGraph α where
  HalfEdge := Fin 3 × Bool
  pair h := (h.1, !h.2)
  pair_pair h := by simp
  pair_ne h := by simp [Prod.ext_iff]
  rot h := (h.1 + 1, h.2)
  rot_rot_rot h := by
    obtain ⟨k, b⟩ := h
    fin_cases k <;> rfl
  foot _ := none
  rot_eq_of_foot _ _ h := by cases h
  foot_injective _ _ _ h := by cases h

/-- The tripod on the arc `j` of `X`: one trivalent vertex whose three edges end in univalent
vertices at the points `p 0`, `p 1`, `p 2` of that arc; the cyclic order at the trivalent vertex
is `0 → r → 2r`. The half-edge `(k, true)` is at the trivalent vertex, `(k, false)` at `p k`. -/
def tripodOn (X : TangleSkeleton) (j : Fin X.arcs) (p : Fin 3 → I) (hp : Function.Injective p)
    (r : Fin 3) : UniTrivalentGraph X.Point where
  HalfEdge := Fin 3 × Bool
  pair h := (h.1, !h.2)
  pair_pair h := by simp
  pair_ne h := by simp [Prod.ext_iff]
  rot h := (if h.2 then h.1 + r else h.1, h.2)
  rot_rot_rot h := by
    obtain ⟨k, b⟩ := h
    fin_cases k <;> fin_cases r <;> cases b <;> rfl
  foot h := if h.2 then none else some (.inr (j, p h.1))
  rot_eq_of_foot h a ha := by
    obtain ⟨k, b⟩ := h
    cases b
    · rfl
    · simp at ha
  foot_injective h h' a ha ha' := by
    obtain ⟨k, b⟩ := h
    obtain ⟨k', b'⟩ := h'
    cases b <;> cases b' <;> simp at ha ha'
    rw [← ha'] at ha
    have := hp (Prod.ext_iff.1 (Sum.inr_injective ha)).2
    rw [this]

/-- The three points `1/4 < 1/2 < 3/4`. -/
def threePoints : Fin 3 → I :=
  ![pt (1 / 4) (by norm_num), pt (1 / 2) (by norm_num), pt (3 / 4) (by norm_num)]

theorem threePoints_strictMono : StrictMono threePoints := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide)
    | (apply Subtype.mk_lt_mk.2; norm_num [threePoints, pt])

/-- A chord with both ends inside an arc is a Jacobi diagram with support `X`. -/
theorem chord_isOnSkeleton (X : TangleSkeleton) (j : Fin X.arcs) (a b : I) (hab : a ≠ b)
    (ha : a ≠ 0 ∧ a ≠ 1) (hb : b ≠ 0 ∧ b ≠ 1) : (chord X j a b hab).IsOnSkeleton X := by
  refine ⟨fun h _ => Option.some_ne_none _, fun h j' => ?_⟩
  have key : ∀ u : I, u ≠ 0 ∧ u ≠ 1 →
      some (Sum.inr (j, u) : X.Point) ≠ some (.inr (j', 0)) ∧
        some (Sum.inr (j, u) : X.Point) ≠ some (.inr (j', 1)) := fun u hu =>
    ⟨fun e => hu.1 (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ e))).2,
      fun e => hu.2 (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ e))).2⟩
  cases h
  · exact key a ha
  · exact key b hb

/-- A chord with an end at the last point of an arc is not a Jacobi diagram with support `X`
in the library's convention: univalent vertices stay off the ends of the arcs. -/
theorem not_isOnSkeleton_chord_one (X : TangleSkeleton) (j : Fin X.arcs) (a : I) (ha : a ≠ 1) :
    ¬ (chord X j a 1 ha).IsOnSkeleton X :=
  fun h => (h.2 true j).2 rfl

/-- A chord with an end at the first point of an arc is not a Jacobi diagram with support `X`
either. -/
theorem not_isOnSkeleton_chord_zero (X : TangleSkeleton) (j : Fin X.arcs) (b : I) (hb : 0 ≠ b) :
    ¬ (chord X j 0 b hb).IsOnSkeleton X :=
  fun h => (h.2 false j).1 rfl

/-- An edge whose univalent vertices are not on `X` is not a Jacobi diagram with support `X`. -/
theorem not_isOnSkeleton_freeStrut (X : TangleSkeleton) :
    ¬ (freeStrut X.Point).IsOnSkeleton X :=
  fun h => h.1 true rfl rfl

/-- A graph without univalent vertices, such as the theta graph, is a Jacobi diagram with
support any `X`: components without univalent vertices are allowed. -/
theorem theta_isOnSkeleton (X : TangleSkeleton) : (theta X.Point).IsOnSkeleton X :=
  ⟨fun h hh => absurd (add_eq_left.1 (congrArg Prod.fst hh) : (1 : Fin 3) = 0) (by decide),
    fun h j => ⟨nofun, nofun⟩⟩

/-- In a Jacobi diagram with support `X` two different univalent vertices sit at different
points of `X`. -/
theorem foot_ne_foot_of_isOnSkeleton {D : UniTrivalentGraph X.Point} (hD : D.IsOnSkeleton X)
    {h h' : D.HalfEdge} (hh : D.rot h = h) (hne : h ≠ h') :
    D.foot h ≠ D.foot h' := by
  intro heq
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hD.1 h hh)
  exact hne (D.foot_injective h h' a ha (heq ▸ ha))

/-- In a Jacobi diagram with support `X` a univalent vertex on an arc sits at an interior point
of that arc. -/
theorem foot_mem_Ioo_of_isOnSkeleton {D : UniTrivalentGraph X.Point} (hD : D.IsOnSkeleton X)
    {h : D.HalfEdge} {j : Fin X.arcs} {s : I} (hs : D.foot h = some (.inr (j, s))) :
    (s : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne s.2.1 fun h0 => (hD.2 h j).1 ?_,
    lt_of_le_of_ne s.2.2 fun h1 => (hD.2 h j).2 ?_⟩
  · rw [hs, show s = 0 from Subtype.ext h0.symm]
  · rw [hs, show s = 1 from Subtype.ext h1]

/-- A chord has degree `1`. -/
theorem chord_degree (X : TangleSkeleton) (j : Fin X.arcs) (a b : I) (hab : a ≠ b) :
    (chord X j a b hab).degree = 1 := by
  show ((Finset.univ.filter fun h : Bool => id h = h).card +
    (Finset.univ.filter fun h : Bool => id h ≠ h).card / 3) / 2 = 1
  decide

/-- The chord on the arc `j` with ends at `a` and `b`, as a Jacobi diagram of degree `1` with
support `X`. -/
def chordGen (X : TangleSkeleton) (j : Fin X.arcs) (a b : I) (hab : a ≠ b)
    (ha : a ≠ 0 ∧ a ≠ 1) (hb : b ≠ 0 ∧ b ≠ 1) : SkeletonGenerator X 1 :=
  ⟨chord X j a b hab, chord_isOnSkeleton X j a b hab ha hb, chord_degree X j a b hab⟩

/-- Two Jacobi diagrams with support `X` are the same exactly when a bijection of half-edges
keeping edges and cyclic orders, and an orientation-preserving homeomorphism of `X` keeping each
component, carry one to the other. -/
theorem skeletonClass_mk_eq_iff {k : ℕ} (D D' : SkeletonGenerator X k) :
    SkeletonClass.mk D = SkeletonClass.mk D' ↔
      ∃ (e : D.1.HalfEdge ≃ D'.1.HalfEdge) (φ : X.Reparam),
        ∀ h, D'.1.pair (e h) = e (D.1.pair h) ∧ D'.1.rot (e h) = e (D.1.rot h) ∧
          D'.1.foot (e h) = (D.1.foot h).map φ.toFun :=
  SkeletonClass.mk_eq_iff D D'

/-- The diagram does not remember which end of the chord was named first. -/
theorem chordClass_swap (X : TangleSkeleton) (j : Fin X.arcs) (a b : I) (hab : a ≠ b)
    (ha : a ≠ 0 ∧ a ≠ 1) (hb : b ≠ 0 ∧ b ≠ 1) :
    SkeletonClass.mk (chordGen X j a b hab ha hb) =
      SkeletonClass.mk (chordGen X j b a hab.symm hb ha) := by
  refine Quot.sound ⟨Function.Involutive.toPerm not Bool.not_not, SkeletonReparam.refl X, fun h => ⟨rfl, rfl, ?_⟩⟩
  show some (Sum.inr (j, cond (!h) a b)) = Option.map _ (some (Sum.inr (j, cond h b a)))
  rw [Option.map_some, SkeletonReparam.refl_toFun]
  cases h <;> rfl

/-- The homeomorphism `t ↦ (t + t³) / 2` of every arc. -/
def cubicReparam (X : TangleSkeleton) : X.Reparam where
  circ _ := id
  arc _ t := (t + t ^ 3) / 2
  circ_continuous _ := continuous_id
  circ_strictMono _ := strictMono_id
  circ_add _ _ := rfl
  arc_continuous _ := by fun_prop
  arc_strictMono _ :=
    (strictMono_id.add (Odd.strictMono_pow (by decide : Odd 3))).div_const two_pos
  arc_zero _ := by norm_num
  arc_one _ := by norm_num

/-- Moving the ends of a chord along the arc by an orientation-preserving homeomorphism gives
the same diagram: the chords with ends `1/4, 1/2` and `17/128, 5/16` agree. -/
theorem chordClass_move (X : TangleSkeleton) (j : Fin X.arcs) :
    SkeletonClass.mk (chordGen X j (pt (1 / 4) (by norm_num)) (pt (1 / 2) (by norm_num))
        (by norm_num [pt, Subtype.ext_iff]) (by norm_num [pt, Subtype.ext_iff])
        (by norm_num [pt, Subtype.ext_iff])) =
      SkeletonClass.mk (chordGen X j (pt (17 / 128) (by norm_num)) (pt (5 / 16) (by norm_num))
        (by norm_num [pt, Subtype.ext_iff]) (by norm_num [pt, Subtype.ext_iff])
        (by norm_num [pt, Subtype.ext_iff])) := by
  refine Quot.sound ⟨Equiv.refl _, cubicReparam X, fun h => ⟨rfl, rfl, ?_⟩⟩
  have key : ∀ (a b : ℚ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1), ((a : ℝ) + a ^ 3) / 2 = b →
      (cubicReparam X).toFun (.inr (j, pt a ha)) = .inr (j, pt b hb) := by
    intro a b ha hb hab
    show Sum.inr (j, Set.projIcc 0 1 zero_le_one (((a : ℝ) + a ^ 3) / 2)) = _
    rw [hab]
    exact congrArg (fun s => Sum.inr (j, s)) (Set.projIcc_of_mem _ (pt b hb).2)
  cases h
  · exact congrArg some
      (key (1 / 4) (17 / 128) (by norm_num) (by norm_num) (by norm_num)).symm
  · exact congrArg some
      (key (1 / 2) (5 / 16) (by norm_num) (by norm_num) (by norm_num)).symm

/-- Chords on two different components of `X` are different diagrams: the homeomorphism maps
each component to itself. -/
theorem chordClass_ne_of_arc_ne (X : TangleSkeleton) {j j' : Fin X.arcs} (hj : j ≠ j') (a b : I)
    (hab : a ≠ b) (ha : a ≠ 0 ∧ a ≠ 1) (hb : b ≠ 0 ∧ b ≠ 1) :
    SkeletonClass.mk (chordGen X j a b hab ha hb) ≠
      SkeletonClass.mk (chordGen X j' a b hab ha hb) := by
  intro h
  obtain ⟨e, φ, H⟩ := (SkeletonClass.mk_eq_iff _ _).1 h
  have h1 : some (Sum.inr (j', cond (e false) b a) : X.Point) =
      some (φ.toFun (.inr (j, a))) := (H false).2.2
  exact hj (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ h1))).1.symm

theorem tripodOn_isOnSkeleton (X : TangleSkeleton) (j : Fin X.arcs) (r : Fin 3) (hr : r ≠ 0) :
    (tripodOn X j threePoints threePoints_strictMono.injective r).IsOnSkeleton X := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, b⟩ hh
    cases b
    · exact Option.some_ne_none _
    · exact absurd (add_eq_left.1 (congrArg Prod.fst hh)) hr
  · rintro ⟨k, b⟩ j'
    cases b
    · have key : ∀ u : I, u ≠ 0 ∧ u ≠ 1 →
          some (Sum.inr (j, u) : X.Point) ≠ some (.inr (j', 0)) ∧
            some (Sum.inr (j, u) : X.Point) ≠ some (.inr (j', 1)) := fun u hu =>
        ⟨fun e => hu.1 (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ e))).2,
          fun e => hu.2 (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ e))).2⟩
      refine key _ ?_
      fin_cases k <;> norm_num [threePoints, pt, Subtype.ext_iff]
    · exact ⟨nofun, nofun⟩

theorem tripodOn_degree (X : TangleSkeleton) (j : Fin X.arcs) (r : Fin 3) (hr : r ≠ 0) :
    (tripodOn X j threePoints threePoints_strictMono.injective r).degree = 2 := by
  show ((Finset.univ.filter fun h : Fin 3 × Bool => (if h.2 then h.1 + r else h.1, h.2) = h).card +
    (Finset.univ.filter fun h : Fin 3 × Bool =>
      (if h.2 then h.1 + r else h.1, h.2) ≠ h).card / 3) / 2 = 2
  fin_cases r
  · exact absurd rfl hr
  · decide
  · decide

/-- The tripod with univalent vertices at `1/4`, `1/2`, `3/4` of the arc `j` and cyclic order
`0 → r → 2r` at its trivalent vertex, as a Jacobi diagram of degree `2` with support `X`. -/
def tripodGen (X : TangleSkeleton) (j : Fin X.arcs) (r : Fin 3) (hr : r ≠ 0) :
    SkeletonGenerator X 2 :=
  ⟨tripodOn X j threePoints threePoints_strictMono.injective r, tripodOn_isOnSkeleton X j r hr,
    tripodOn_degree X j r hr⟩

/-- The cyclic order at a trivalent vertex is part of the diagram: the two tripods with the same
univalent vertices and opposite cyclic orders are different diagrams. -/
theorem tripodClass_ne (X : TangleSkeleton) (j : Fin X.arcs) :
    SkeletonClass.mk (tripodGen X j 1 (by decide)) ≠
      SkeletonClass.mk (tripodGen X j 2 (by decide)) := by
  intro h
  obtain ⟨e, φ, H⟩ := (SkeletonClass.mk_eq_iff _ _).1 h
  have hfoot : ∀ k : Fin 3, (e (k, false)).2 = false ∧ threePoints (e (k, false)).1 =
      Set.projIcc 0 1 zero_le_one (φ.arc j (threePoints k)) := by
    intro k
    have h1 : (if (e (k, false)).2 then none else
        some (Sum.inr (j, threePoints (e (k, false)).1) : X.Point)) =
        some (φ.toFun (.inr (j, threePoints k))) := (H (k, false)).2.2
    split_ifs at h1 with hb
    · simp only [Bool.not_eq_true] at hb
      exact ⟨hb, (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ h1))).2⟩
  have hmono : StrictMono fun k : Fin 3 => (e (k, false)).1 := by
    intro a b hab
    refine threePoints_strictMono.lt_iff_lt.1 ?_
    rw [(hfoot a).2, (hfoot b).2, Set.projIcc_of_mem _ (SkeletonReparam.arc_mem φ j _),
      Set.projIcc_of_mem _ (SkeletonReparam.arc_mem φ j _)]
    exact Subtype.mk_lt_mk.2 (φ.arc_strictMono j (threePoints_strictMono hab))
  have hid : ∀ k : Fin 3, (e (k, false)).1 = k := by
    have h01 := Fin.lt_def.1 (hmono (show (0 : Fin 3) < 1 by decide))
    have h12 := Fin.lt_def.1 (hmono (show (1 : Fin 3) < 2 by decide))
    have h2 := (e (2, false)).1.isLt
    intro k
    fin_cases k <;> exact Fin.ext (by
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *; omega)
  have he : ∀ k : Fin 3, e (k, true) = (k, true) := by
    intro k
    have h1 : ((e (k, false)).1, !(e (k, false)).2) = e (k, true) := (H (k, false)).1
    rw [← h1, hid k, (hfoot k).1]
    rfl
  have h2 : ((if (e (0, true)).2 then (e (0, true)).1 + 2 else (e (0, true)).1), (e (0, true)).2) =
      e ((0 : Fin 3) + 1, true) := (H (0, true)).2.1
  rw [he 0, he] at h2
  exact absurd h2 (by decide)

end Skeleton

end

section ChordDiagram

open unitInterval

variable {X : TangleSkeleton}

/-- A chord with both ends inside an arc is a chord diagram with support `X`. -/
theorem chord_isChordDiagram (X : TangleSkeleton) (j : Fin X.arcs) (a b : I) (hab : a ≠ b)
    (ha : a ≠ 0 ∧ a ≠ 1) (hb : b ≠ 0 ∧ b ≠ 1) : (chord X j a b hab).IsChordDiagram X :=
  ⟨chord_isOnSkeleton X j a b hab ha hb, fun _ => rfl⟩

/-- The theta graph is a Jacobi diagram with support `X`, but it is not a chord diagram: it has
trivalent vertices. -/
theorem not_isChordDiagram_theta (X : TangleSkeleton) : ¬ (theta X.Point).IsChordDiagram X :=
  fun h => absurd (add_eq_left.1 (congrArg Prod.fst (h.2 (0, true))) : (1 : Fin 3) = 0)
    (by decide)

/-- The tripod on an arc is a Jacobi diagram with support `X`, but it is not a chord diagram. -/
theorem not_isChordDiagram_tripodOn (X : TangleSkeleton) (j : Fin X.arcs) (r : Fin 3)
    (hr : r ≠ 0) :
    ¬ (tripodOn X j threePoints threePoints_strictMono.injective r).IsChordDiagram X :=
  fun h => hr (by
    have h0 : (0 : Fin 3) + r = 0 := congrArg Prod.fst (h.2 (0, true))
    simpa using h0)

/-- A chord with a vertex at an end of an arc is not a chord diagram: no vertex of a chord lies
on the boundary of `X`. -/
theorem not_isChordDiagram_chord_zero (X : TangleSkeleton) (j : Fin X.arcs) (b : I)
    (hb : 0 ≠ b) : ¬ (chord X j 0 b hb).IsChordDiagram X :=
  fun h => not_isOnSkeleton_chord_zero X j b hb h.1

/-- An edge whose ends are not on `X` is not a chord diagram: the vertices of a chord are points
of `X`. -/
theorem not_isChordDiagram_freeStrut (X : TangleSkeleton) :
    ¬ (freeStrut X.Point).IsChordDiagram X :=
  fun h => not_isOnSkeleton_freeStrut X h.1

/-- A chord diagram with support `X` is a graph each of whose half-edges ends at a point of `X`
that is not an end of an arc: its edges are chords `{p, q}` between such points. -/
theorem isChordDiagram_iff_forall_foot (D : UniTrivalentGraph X.Point) :
    D.IsChordDiagram X ↔
      ∀ h, ∃ p, D.foot h = some p ∧ ∀ j, p ≠ .inr (j, 0) ∧ p ≠ .inr (j, 1) := by
  constructor
  · rintro ⟨hS, hrot⟩ h
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (hS.1 h (hrot h))
    exact ⟨p, hp, fun j => ⟨fun e => (hS.2 h j).1 (hp.trans (congrArg some e)),
      fun e => (hS.2 h j).2 (hp.trans (congrArg some e))⟩⟩
  · intro H
    refine ⟨⟨fun h _ => ?_, fun h j => ?_⟩, fun h => ?_⟩
    · obtain ⟨p, hp, -⟩ := H h
      rw [hp]
      exact Option.some_ne_none _
    · obtain ⟨p, hp, hj⟩ := H h
      rw [hp]
      exact ⟨fun e => (hj j).1 (Option.some_injective _ e),
        fun e => (hj j).2 (Option.some_injective _ e)⟩
    · obtain ⟨p, hp, -⟩ := H h
      exact D.rot_eq_of_foot h p hp

/-- In a chord diagram all the vertices of the chords are different points of `X`: the chords
are pairwise disjoint, and the two vertices of a chord are different. -/
theorem foot_injective_of_isChordDiagram {D : UniTrivalentGraph X.Point}
    (hD : D.IsChordDiagram X) : Function.Injective D.foot := by
  intro h h' e
  by_contra hne
  exact foot_ne_foot_of_isOnSkeleton hD.1 (hD.2 h) hne e

/-- A chord diagram of degree `k` has `k` chords: it has `2 k` half-edges, one at each vertex of
each chord. -/
theorem card_halfEdge_of_isChordDiagram {D : UniTrivalentGraph X.Point}
    (hD : D.IsChordDiagram X) : Fintype.card D.HalfEdge = 2 * D.degree := by
  have h1 : (Finset.univ.filter fun h => D.rot h = h) = Finset.univ :=
    Finset.filter_true_of_mem fun h _ => hD.2 h
  have h2 : (Finset.univ.filter fun h => D.rot h ≠ h) = ∅ :=
    Finset.filter_false_of_mem fun h _ => not_not.2 (hD.2 h)
  have hdeg : D.degree = Fintype.card D.HalfEdge / 2 := by
    simp only [UniTrivalentGraph.degree, h1, h2, Finset.card_empty, Nat.zero_div, add_zero,
      Finset.card_univ]
  let f : Function.End D.HalfEdge := D.pair
  have hpow : f ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    exact funext D.pair_pair
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hpow
  have hfix : Fintype.card (Function.fixedPoints f) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun x => D.pair_ne x.1 x.2⟩
  rw [hfix] at hmod
  have heven : Fintype.card D.HalfEdge % 2 = 0 := hmod
  omega

end ChordDiagram

noncomputable section

/-! ### Oriented arcs of a skeleton (`TangleSkeleton.IsOrientedArc`) -/

section OrientedArc

open unitInterval Real

variable {X : TangleSkeleton}

/-- An oriented arc passes through no point twice: on a circle it is a proper arc, so it neither
closes up nor runs around more than once. -/
theorem isOrientedArc_injective {f : I → X.Point} (hf : X.IsOrientedArc f) :
    Function.Injective f := by
  rcases hf with ⟨i, θ, -, hmono, hlt, hf⟩ | ⟨j, s, -, hmono, hf⟩
  · intro a b hab
    rw [hf a, hf b] at hab
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 (Sum.inl_injective hab)).2
    have ha0 := hmono.monotone (unitInterval.nonneg' (t := a))
    have ha1 := hmono.monotone (unitInterval.le_one' (t := a))
    have hb0 := hmono.monotone (unitInterval.nonneg' (t := b))
    have hb1 := hmono.monotone (unitInterval.le_one' (t := b))
    have hπ := Real.pi_pos
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt h
        nlinarith
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    exact hmono.injective hm
  · intro a b hab
    rw [hf a, hf b] at hab
    exact hmono.injective (Prod.ext_iff.1 (Sum.inr_injective hab)).2

/-- An oriented arc is a continuous path in the skeleton. -/
theorem isOrientedArc_continuous {f : I → X.Point} (hf : X.IsOrientedArc f) : Continuous f := by
  rcases hf with ⟨i, θ, hθ, -, -, hf⟩ | ⟨j, s, hs, -, hf⟩
  · rw [funext hf]
    exact continuous_inl.comp (continuous_const.prodMk (Circle.exp.continuous.comp hθ))
  · rw [funext hf]
    exact continuous_inr.comp (continuous_const.prodMk hs)

/-- An oriented arc that starts on an interval component stays on it and runs forward: it ends
at a later point of the same component. -/
theorem isOrientedArc_arc_lt {f : I → X.Point} (hf : X.IsOrientedArc f) {j j' : Fin X.arcs}
    {a b : I} (h0 : f 0 = .inr (j, a)) (h1 : f 1 = .inr (j', b)) : j = j' ∧ a < b := by
  rcases hf with ⟨i, θ, -, -, -, hf⟩ | ⟨j₀, s, -, hmono, hf⟩
  · rw [hf 0] at h0
    exact absurd h0 Sum.inl_ne_inr
  · rw [hf 0] at h0
    rw [hf 1] at h1
    have e0 := Prod.ext_iff.1 (Sum.inr_injective h0)
    have e1 := Prod.ext_iff.1 (Sum.inr_injective h1)
    refine ⟨e0.1.symm.trans e1.1, ?_⟩
    have h01 : s 0 < s 1 := hmono (show (0 : I) < 1 from Subtype.mk_lt_mk.2 zero_lt_one)
    have e0' : s 0 = a := e0.2
    have e1' : s 1 = b := e1.2
    rw [← e0', ← e1']
    exact h01

/-- A whole interval component, run from its first point to its last, is an oriented arc. -/
theorem isOrientedArc_component (X : TangleSkeleton) (j : Fin X.arcs) :
    X.IsOrientedArc fun t => .inr (j, t) :=
  Or.inr ⟨j, id, continuous_id, strictMono_id, fun _ => rfl⟩

/-- The first half of an interval component, from its first point to its middle, is an oriented
arc. -/
theorem isOrientedArc_firstHalf (X : TangleSkeleton) (j : Fin X.arcs) :
    X.IsOrientedArc fun t : I =>
      .inr (j, ⟨t / 2, div_nonneg t.2.1 zero_le_two, by linarith [t.2.2]⟩) :=
  Or.inr ⟨j, fun t => ⟨t / 2, div_nonneg t.2.1 zero_le_two, by linarith [t.2.2]⟩,
    Continuous.subtype_mk (by fun_prop) _,
    fun a b hab => Subtype.mk_lt_mk.2 (div_lt_div_of_pos_right (Subtype.mk_lt_mk.1 hab) two_pos),
    fun _ => rfl⟩

/-- An interval component run backwards, from its last point to its first, is not an oriented
arc. -/
theorem not_isOrientedArc_reversed (X : TangleSkeleton) (j : Fin X.arcs) :
    ¬ X.IsOrientedArc fun t => .inr (j, σ t) := fun h =>
  absurd (isOrientedArc_arc_lt h (j := j) (j' := j) (a := 1) (b := 0)
    (by simp only [unitInterval.symm_zero]) (by simp only [unitInterval.symm_one])).2
    (not_lt.2 (show (0 : I) ≤ 1 from Subtype.mk_le_mk.2 zero_le_one))

/-- On a circle component, the arc from the angle `a` to the angle `b`, counterclockwise, is an
oriented arc when `a < b < a + 2π`. -/
theorem isOrientedArc_circle (X : TangleSkeleton) (i : Fin X.circles) {a b : ℝ} (hab : a < b)
    (hb : b < a + 2 * π) :
    X.IsOrientedArc fun t : I => .inl (i, Circle.exp (a + t * (b - a))) :=
  Or.inl ⟨i, fun t => a + t * (b - a), by fun_prop,
    fun s t hst => by
      have : (s : ℝ) < t := hst
      have hba : 0 < b - a := sub_pos.2 hab
      show a + s * (b - a) < a + t * (b - a)
      nlinarith,
    by
      show a + ((1 : I) : ℝ) * (b - a) < a + ((0 : I) : ℝ) * (b - a) + 2 * π
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero, one_mul, zero_mul, add_zero]
      linarith,
    fun _ => rfl⟩

/-- A whole circle component, run once around, is not an oriented arc: an oriented arc on a
circle is a proper arc. -/
theorem not_isOrientedArc_fullCircle (X : TangleSkeleton) (i : Fin X.circles) :
    ¬ X.IsOrientedArc fun t : I => .inl (i, Circle.exp (2 * π * t)) := fun h => by
  have h01 := isOrientedArc_injective h (a₁ := 0) (a₂ := 1) (by
    show (Sum.inl (i, Circle.exp (2 * π * ((0 : I) : ℝ))) : X.Point) =
      Sum.inl (i, Circle.exp (2 * π * ((1 : I) : ℝ)))
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, Circle.exp_zero,
      Circle.exp_two_pi])
  exact zero_ne_one (congrArg Subtype.val h01)

/-- On a circle component the orientation is the counterclockwise one: the arc from the angle `0`
to the angle `-1`, run clockwise, is not an oriented arc. -/
theorem not_isOrientedArc_clockwise (X : TangleSkeleton) (i : Fin X.circles) :
    ¬ X.IsOrientedArc fun t : I => .inl (i, Circle.exp (-(t : ℝ))) := by
  rintro (⟨i', θ, -, hmono, hlt, hf⟩ | ⟨j, s, -, -, hf⟩)
  · have key : ∀ t : I, ∃ m : ℤ, θ t = -(t : ℝ) + m * (2 * π) := fun t =>
      Circle.exp_eq_exp.1 (Prod.ext_iff.1 (Sum.inl_injective (hf t))).2.symm
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨m₀, h0⟩ := key 0
    obtain ⟨m, hh⟩ := key half
    obtain ⟨m₁, h1⟩ := key 1
    have l1 : θ 0 < θ half := hmono (Subtype.mk_lt_mk.2 (by norm_num))
    have l2 : θ half < θ 1 := hmono (Subtype.mk_lt_mk.2 (by norm_num))
    rw [h0, hh] at l1
    rw [hh, h1] at l2
    rw [h0, h1] at hlt
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, neg_zero, zero_add] at l1 l2 hlt
    have hπ := Real.pi_pos
    have hπ2 := Real.two_le_pi
    have e1 : m₀ + 1 ≤ m := by
      by_contra hc
      have : (m : ℝ) ≤ m₀ := by exact_mod_cast Int.lt_add_one_iff.1 (not_le.1 hc)
      have hh' : ((half : I) : ℝ) = 1 / 2 := rfl
      rw [hh'] at l1
      nlinarith
    have e2 : m + 1 ≤ m₁ := by
      by_contra hc
      have : (m₁ : ℝ) ≤ m := by exact_mod_cast Int.lt_add_one_iff.1 (not_le.1 hc)
      have hh' : ((half : I) : ℝ) = 1 / 2 := rfl
      rw [hh'] at l2
      nlinarith
    have e3 : (m₀ : ℝ) + 2 ≤ m₁ := by exact_mod_cast (by omega : m₀ + 2 ≤ m₁)
    nlinarith
  · exact absurd (hf 0) Sum.inl_ne_inr

end OrientedArc

open UniTrivalentGraph

/-! ### The AS, IHX and STU relators (`UniTrivalentGraph.skeletonRelations`) -/

section Relations

open unitInterval

variable {X : TangleSkeleton}

/-- The point `n / 8` of the unit interval. -/
def eighth (n : ℕ) (h : n ≤ 8) : I :=
  ⟨n / 8, by positivity, by
    rw [div_le_one (by norm_num)]
    exact_mod_cast h⟩

/-- Two chords on the arc `j` of `X`: the chord `k` joins the points `c (k, false) / 8` and
`c (k, true) / 8` of that arc. -/
def twoChords (X : TangleSkeleton) (j : Fin X.arcs) (c : Fin 2 × Bool → ℕ) (hc : ∀ h, c h ≤ 8)
    (hinj : Function.Injective c) : UniTrivalentGraph X.Point where
  HalfEdge := Fin 2 × Bool
  pair h := (h.1, !h.2)
  pair_pair h := by simp
  pair_ne h := by simp [Prod.ext_iff]
  rot := id
  rot_rot_rot _ := rfl
  foot h := some (.inr (j, eighth (c h) (hc h)))
  rot_eq_of_foot _ _ _ := rfl
  foot_injective h h' a ha ha' := by
    have e := congrArg Subtype.val
      (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ (ha.trans ha'.symm)))).2
    have e' : (c h : ℝ) / 8 = (c h' : ℝ) / 8 := e
    exact hinj (by exact_mod_cast (div_left_inj' (by norm_num : (8 : ℝ) ≠ 0)).1 e')

/-- Two chords with all four ends inside the arc make a Jacobi diagram of degree `2` with
support `X`. -/
def twoChordsGen (X : TangleSkeleton) (j : Fin X.arcs) (c : Fin 2 × Bool → ℕ)
    (hc : ∀ h, 0 < c h ∧ c h < 8) (hinj : Function.Injective c) : SkeletonGenerator X 2 :=
  ⟨twoChords X j c (fun h => (hc h).2.le) hinj, by
    refine ⟨fun h _ => Option.some_ne_none _, fun h j' => ?_⟩
    have h0 : eighth (c h) (hc h).2.le ≠ 0 := fun e => by
      have e' : (c h : ℝ) / 8 = 0 := congrArg Subtype.val e
      have : (c h : ℝ) = 0 := by linarith
      exact (hc h).1.ne' (by exact_mod_cast this)
    have h1 : eighth (c h) (hc h).2.le ≠ 1 := fun e => by
      have e' : (c h : ℝ) / 8 = 1 := congrArg Subtype.val e
      have : (c h : ℝ) = 8 := by linarith
      exact (hc h).2.ne (by exact_mod_cast this)
    exact ⟨fun e => h0 (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ e))).2,
      fun e => h1 (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ e))).2⟩, by
    show ((Finset.univ.filter fun h : Fin 2 × Bool => id h = h).card +
      (Finset.univ.filter fun h : Fin 2 × Bool => id h ≠ h).card / 3) / 2 = 2
    decide⟩

/-- The ends of two nested chords: `3/8 — 1/2` inside `1/4 — 3/4`. -/
def nestedEnds : Fin 2 × Bool → ℕ
  | (0, true) => 3
  | (0, false) => 4
  | (1, true) => 2
  | (1, false) => 6

/-- The ends of two crossed chords: `1/4 — 1/2` and `3/8 — 3/4`. -/
def crossedEnds : Fin 2 × Bool → ℕ
  | (0, true) => 2
  | (0, false) => 4
  | (1, true) => 3
  | (1, false) => 6

/-- The two nested chords `3/8 — 1/2` and `1/4 — 3/4` on the arc `j`. -/
def nestedGen (X : TangleSkeleton) (j : Fin X.arcs) : SkeletonGenerator X 2 :=
  twoChordsGen X j nestedEnds (by decide) (by decide)

/-- The two crossed chords `1/4 — 1/2` and `3/8 — 3/4` on the arc `j`. -/
def crossedGen (X : TangleSkeleton) (j : Fin X.arcs) : SkeletonGenerator X 2 :=
  twoChordsGen X j crossedEnds (by decide) (by decide)

/-- The arc of the component `j` from `1/4` to `3/8`. -/
def shortArc (X : TangleSkeleton) (j : Fin X.arcs) (t : I) : X.Point :=
  .inr (j, ⟨1 / 4 + t / 8, by linarith [t.2.1], by linarith [t.2.2]⟩)

theorem shortArc_isOrientedArc (X : TangleSkeleton) (j : Fin X.arcs) :
    X.IsOrientedArc (shortArc X j) :=
  Or.inr ⟨j, fun t => ⟨1 / 4 + t / 8, by linarith [t.2.1], by linarith [t.2.2]⟩,
    Continuous.subtype_mk (by fun_prop) _,
    fun a b hab => Subtype.mk_lt_mk.2 (by
      have : (a : ℝ) < b := hab
      linarith),
    fun _ => rfl⟩

/-- STU at the first leg of the tripod on an arc: the tripod with univalent vertices at
`1/4 < 1/2 < 3/4` and cyclic order `0 → 1 → 2` resolves, along the arc from `1/4` to `3/8`, into
the two nested chords and the two crossed chords. -/
theorem isSkeletonSTU_tripod (X : TangleSkeleton) (j : Fin X.arcs) :
    IsSkeletonSTU (tripodGen X j 1 (by decide)).1 (nestedGen X j).1 (crossedGen X j).1 := by
  have hpt : ∀ (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1) (n : ℕ) (hn : n ≤ 8), (q : ℝ) = n / 8 →
      (Sum.inr (j, pt q hq) : X.Point) = .inr (j, eighth n hn) := fun q hq n hn e =>
    congrArg (fun s => Sum.inr (j, s)) (Subtype.ext e)
  have h0 : shortArc X j 0 = .inr (j, eighth 2 (by norm_num)) :=
    congrArg (fun s => Sum.inr (j, s)) (Subtype.ext (by
      show (1 : ℝ) / 4 + ((0 : I) : ℝ) / 8 = ((2 : ℕ) : ℝ) / 8
      norm_num))
  have h1 : shortArc X j 1 = .inr (j, eighth 3 (by norm_num)) :=
    congrArg (fun s => Sum.inr (j, s)) (Subtype.ext (by
      show (1 : ℝ) / 4 + ((1 : I) : ℝ) / 8 = ((3 : ℕ) : ℝ) / 8
      norm_num))
  have hres : ∀ (c : Fin 2 × Bool → ℕ) (hc : ∀ h, 0 < c h ∧ c h < 8)
      (hinj : Function.Injective c) (a b : ℕ) (ha : a ≤ 8) (hb : b ≤ 8), c (0, true) = b →
      c (1, true) = a → c (0, false) = 4 → c (1, false) = 6 →
      (tripodOn X j threePoints threePoints_strictMono.injective 1).IsSTUResolution
        (twoChords X j c (fun h => (hc h).2.le) hinj) (0, false)
        (.inr (j, eighth a ha)) (.inr (j, eighth b hb)) := by
    intro c hc hinj a b ha hb e1 e2 e3 e4
    refine ⟨fun h : Fin 2 × Bool => ((h.1.succ, h.2) : Fin 3 × Bool), ?_, ?_, ?_⟩
    · show Function.Injective fun h : Fin 2 × Bool => ((h.1.succ, h.2) : Fin 3 × Bool)
      decide
    · show ∀ h : Fin 3 × Bool, (∃ t : Fin 2 × Bool, ((t.1.succ, t.2) : Fin 3 × Bool) = h) ↔
        h ≠ (0, false) ∧ h ≠ ((0, !false) : Fin 3 × Bool)
      decide
    · rintro ⟨k, s⟩
      refine ⟨rfl, ?_⟩
      fin_cases k <;> cases s
      · show if ((1 : Fin 3), false) = ((1 : Fin 3), true) then _
          else if ((1 : Fin 3), false) = ((2 : Fin 3), true) then _ else _
        rw [if_neg (by decide), if_neg (by decide)]
        refine ⟨rfl, ?_⟩
        show some (Sum.inr (j, eighth (c (0, false)) _)) = some (Sum.inr (j, threePoints 1))
        exact congrArg some ((hpt (1 / 2) (by norm_num) _ _ (by rw [e3]; norm_num)).symm)
      · show if ((1 : Fin 3), true) = ((1 : Fin 3), true) then _ else _
        rw [if_pos rfl]
        refine ⟨rfl, ?_⟩
        show some (Sum.inr (j, eighth (c (0, true)) _)) = some (Sum.inr (j, eighth b hb))
        simp only [e1]
      · show if ((2 : Fin 3), false) = ((1 : Fin 3), true) then _
          else if ((2 : Fin 3), false) = ((2 : Fin 3), true) then _ else _
        rw [if_neg (by decide), if_neg (by decide)]
        refine ⟨rfl, ?_⟩
        show some (Sum.inr (j, eighth (c (1, false)) _)) = some (Sum.inr (j, threePoints 2))
        exact congrArg some ((hpt (3 / 4) (by norm_num) _ _ (by rw [e4]; norm_num)).symm)
      · show if ((2 : Fin 3), true) = ((1 : Fin 3), true) then _
          else if ((2 : Fin 3), true) = ((2 : Fin 3), true) then _ else _
        rw [if_neg (by decide), if_pos rfl]
        refine ⟨rfl, ?_⟩
        show some (Sum.inr (j, eighth (c (1, true)) _)) = some (Sum.inr (j, eighth a ha))
        simp only [e2]
  refine ⟨(0, false), shortArc X j, shortArc_isOrientedArc X j, ?_,
    (by decide : ((1 : Fin 3), true) ≠ ((0 : Fin 3), true)), ?_, ?_, ?_⟩
  · show some (Sum.inr (j, threePoints 0)) = some (shortArc X j 0)
    rw [h0]
    exact congrArg some (hpt (1 / 4) (by norm_num) 2 (by norm_num) (by norm_num))
  · rintro ⟨k, s⟩ p hp ⟨t, rfl⟩
    cases s
    · have e : (threePoints k : ℝ) = 1 / 4 + t / 8 := congrArg Subtype.val
        (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ hp))).2
      have ht := t.2.2
      fin_cases k
      · rfl
      · exfalso
        have : ((1 / 2 : ℚ) : ℝ) = 1 / 4 + t / 8 := e
        norm_num at this
        linarith
      · exfalso
        have : ((3 / 4 : ℚ) : ℝ) = 1 / 4 + t / 8 := e
        norm_num at this
        linarith
    · exact absurd hp (by simp [tripodGen, tripodOn])
  · rw [h0, h1]
    exact hres nestedEnds (by decide) (by decide) 2 3 _ _ rfl rfl rfl rfl
  · rw [h0, h1]
    exact hres crossedEnds (by decide) (by decide) 3 2 _ _ rfl rfl rfl rfl

/-- The ends of the two chords `5/8 — 1/2` and `1/4 — 3/4`: the tripod at `1/4`, `1/2`, `3/4`
pulled apart at its first leg as far as `5/8`, past its second leg. -/
def farNestedEnds : Fin 2 × Bool → ℕ
  | (0, true) => 5
  | (0, false) => 4
  | (1, true) => 2
  | (1, false) => 6

/-- The ends of the two chords `1/4 — 1/2` and `5/8 — 3/4`, the other resolution as far as
`5/8`. -/
def farCrossedEnds : Fin 2 × Bool → ℕ
  | (0, true) => 2
  | (0, false) => 4
  | (1, true) => 5
  | (1, false) => 6

/-- STU is local on the skeleton: the first leg of the tripod at `1/4 < 1/2 < 3/4` may not be
resolved along the arc from `1/4` to `5/8`, on which another leg ends. -/
theorem not_isSkeletonSTU_past_foot (X : TangleSkeleton) (j : Fin X.arcs) :
    ¬ IsSkeletonSTU (tripodGen X j 1 (by decide)).1
      (twoChordsGen X j farNestedEnds (by decide) (by decide)).1
      (twoChordsGen X j farCrossedEnds (by decide) (by decide)).1 := by
  rintro ⟨⟨k, s⟩, f, hf, hfoot, -, hloc, ⟨e, -, -, he⟩, -⟩
  cases s
  swap
  · exact absurd hfoot (by simp [tripodGen, tripodOn])
  have hf0 : f 0 = .inr (j, threePoints k) := (Option.some_injective _ hfoot).symm
  have hval : ∀ {a b : I}, (Sum.inr (j, a) : X.Point) = .inr (j, b) → (a : ℝ) = b := fun e' =>
    congrArg Subtype.val (Prod.ext_iff.1 (Sum.inr_injective e')).2
  have hthree : ∀ i, (threePoints i : ℝ) = (i.1 + 1 : ℝ) / 4 := by
    intro i
    fin_cases i <;> norm_num [threePoints, pt]
  -- the half-edge at `5/8` of the resolution sits at the far end of the arc
  have he₁ : e ((0, true) : Fin 2 × Bool) = (k + 1, true) ∧
      f 1 = .inr (j, eighth 5 (by norm_num)) := by
    have h := (he ((0, true) : Fin 2 × Bool)).2
    split_ifs at h with c₁ c₂
    · exact ⟨c₁, (Option.some_injective _ h.2).symm⟩
    · have h' : (eighth 5 (by norm_num) : ℝ) = threePoints k := by
        refine hval ((Option.some_injective _ h.2).trans ?_)
        exact hf0
      rw [hthree] at h'
      fin_cases k <;> norm_num [eighth] at h'
    · have h2 := h.2
      rcases hx : e ((0, true) : Fin 2 × Bool) with ⟨i, _ | _⟩
      · rw [hx] at h2
        have h' : (eighth 5 (by norm_num) : ℝ) = threePoints i :=
          hval (Option.some_injective _ h2)
        rw [hthree] at h'
        fin_cases i <;> norm_num [eighth] at h'
      · rw [hx] at h2
        exact absurd h2 (by simp [twoChordsGen, twoChords, tripodGen, tripodOn])
  -- its partner at `1/2` is the next leg of the tripod, so the arc starts at `1/4`
  have he₂ : e ((0, false) : Fin 2 × Bool) = (k + 1, false) := by
    have h := (he ((0, true) : Fin 2 × Bool)).1
    rw [he₁.1] at h
    exact h.symm
  have hk : k = 0 := by
    have h := (he ((0, false) : Fin 2 × Bool)).2
    rw [he₂] at h
    split_ifs at h with c₁ c₂
    · exact absurd c₁ (by simp [tripodGen, tripodOn])
    · exact absurd c₂ (by simp [tripodGen, tripodOn])
    · have h' : (eighth 4 (by norm_num) : ℝ) = threePoints (k + 1) :=
        hval (Option.some_injective _ h.2)
      rw [hthree] at h'
      fin_cases k
      · rfl
      · norm_num [eighth, Fin.val_add] at h'
      · norm_num [eighth, Fin.val_add] at h'
  subst hk
  rcases hf with ⟨i, θ, -, -, -, hf⟩ | ⟨j₀, g, hg, -, hf⟩
  · exact Sum.inl_ne_inr ((hf 0).symm.trans hf0)
  · have hg0 := (hf 0).symm.trans hf0
    have hj : j₀ = j := (Prod.ext_iff.1 (Sum.inr_injective hg0)).1
    subst hj
    have a0 : (g 0 : ℝ) = 1 / 4 := by rw [hval hg0, hthree]; norm_num
    have a1 : (g 1 : ℝ) = 5 / 8 := by
      rw [hval ((hf 1).symm.trans he₁.2)]; norm_num [eighth]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1)
      (continuous_subtype_val.comp hg).continuousOn
      (show (1 / 2 : ℝ) ∈ Set.Icc (g 0 : ℝ) (g 1) by rw [a0, a1]; norm_num)
    have := hloc ((1, false) : Fin 3 × Bool) (f t) (by
      show some (Sum.inr (j₀, threePoints 1)) = some (f t)
      rw [hf t]
      refine congrArg some (congrArg (fun s => Sum.inr (j₀, s)) (Subtype.ext ?_))
      rw [hthree]
      exact Eq.trans (by norm_num) ht.symm) ⟨t, rfl⟩
    exact absurd (congrArg Prod.fst this) (by decide : (1 : Fin 3) ≠ 0)

/-- STU as a relator, on an example: the tripod on an arc, minus the two nested chords, plus the
two crossed chords. -/
theorem stu_tripod_mem_skeletonRelations (R : Type*) [CommRing R] (X : TangleSkeleton)
    (j : Fin X.arcs) :
    (Finsupp.single ⟨2, SkeletonClass.mk (tripodGen X j 1 (by decide))⟩ 1 -
      Finsupp.single ⟨2, SkeletonClass.mk (nestedGen X j)⟩ 1 +
      Finsupp.single ⟨2, SkeletonClass.mk (crossedGen X j)⟩ 1 :
        (Σ k, SkeletonClass X k) →₀ R) ∈ skeletonRelations R X :=
  Or.inr ⟨2, _, _, _, isSkeletonSTU_tripod X j, rfl⟩

/-- AS as a relator: a diagram plus the same diagram with the cyclic order reversed at the
trivalent vertex of the half-edge `h`. -/
theorem asMove_mem_skeletonRelations (R : Type*) [CommRing R] {k : ℕ} (D : SkeletonGenerator X k)
    (h : D.1.HalfEdge) (hh : D.1.rot h ≠ h) :
    (Finsupp.single ⟨k, SkeletonClass.mk D⟩ 1 +
      Finsupp.single ⟨k, SkeletonClass.mk ⟨D.1.asMove h, D.2⟩⟩ 1 :
        (Σ k, SkeletonClass X k) →₀ R) ∈ skeletonRelations R X :=
  Or.inl ⟨![⟨k, D⟩, ⟨k, ⟨D.1.asMove h, D.2⟩⟩, ⟨k, D⟩], Or.inl ⟨h, hh, rfl, rfl⟩⟩

/-- IHX as a relator: at an edge `u — pair u` joining two different trivalent vertices, the sum
of a diagram and of its two images under the cyclic move of three legs. -/
theorem ihxMove_mem_skeletonRelations (R : Type*) [CommRing R] {k : ℕ}
    (D : SkeletonGenerator X k) (u : D.1.HalfEdge) (h1 : D.1.rot u ≠ u)
    (h2 : D.1.rot (D.1.pair u) ≠ D.1.pair u) (h3 : D.1.pair u ≠ D.1.rot u)
    (h4 : D.1.pair u ≠ D.1.rot (D.1.rot u)) :
    (Finsupp.single ⟨k, SkeletonClass.mk D⟩ 1 +
      Finsupp.single ⟨k, SkeletonClass.mk ⟨D.1.ihxMove u, D.2⟩⟩ 1 +
      Finsupp.single ⟨k, SkeletonClass.mk ⟨(D.1.ihxMove u).ihxMove u, D.2⟩⟩ 1 :
        (Σ k, SkeletonClass X k) →₀ R) ∈ skeletonRelations R X :=
  Or.inl ⟨![⟨k, D⟩, ⟨k, ⟨D.1.ihxMove u, D.2⟩⟩, ⟨k, ⟨(D.1.ihxMove u).ihxMove u, D.2⟩⟩],
    Or.inr ⟨u, h1, h2, h3, h4, rfl, rfl, rfl⟩⟩

/-- The coefficients of a relator add up to `1` (STU, `S - T + U`), to `2` (AS, `D + D'`) or to
`3` (IHX, `I + H + X`). -/
theorem coeffSum_of_mem_skeletonRelations {x : (Σ k, SkeletonClass X k) →₀ ℤ}
    (hx : x ∈ skeletonRelations ℤ X) :
    Finsupp.linearCombination ℤ (fun _ : Σ k, SkeletonClass X k => (1 : ℤ)) x ∈
      ({1, 2, 3} : Set ℤ) := by
  rcases hx with ⟨D, ⟨h, -, -, rfl⟩ | ⟨u, -, -, -, -, -, -, rfl⟩⟩ | ⟨k, S, T, U, -, rfl⟩ <;>
    simp [Finsupp.linearCombination_single]

/-- The theta graph has degree `1`: two vertices. -/
theorem theta_degree (α : Type) : (theta α).degree = 1 := by
  show ((Finset.univ.filter fun h : Fin 3 × Bool => (h.1 + 1, h.2) = h).card +
    (Finset.univ.filter fun h : Fin 3 × Bool => (h.1 + 1, h.2) ≠ h).card / 3) / 2 = 1
  decide

/-- The theta graph as a Jacobi diagram of degree `1` with support `X`. -/
def thetaGen (X : TangleSkeleton) : SkeletonGenerator X 1 :=
  ⟨theta X.Point, theta_isOnSkeleton X, theta_degree _⟩

/-- The sums of the coefficients of the relators are exactly `1`, `2` and `3`: the three kinds of
relators `S - T + U`, `D + D'` and `I + H + X` all occur on a skeleton with an arc, with these
signs. -/
theorem coeffSum_image_skeletonRelations (X : TangleSkeleton) (j : Fin X.arcs) :
    Finsupp.linearCombination ℤ (fun _ : Σ k, SkeletonClass X k => (1 : ℤ)) ''
      skeletonRelations ℤ X = {1, 2, 3} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact coeffSum_of_mem_skeletonRelations hx
  · rintro y (rfl | rfl | rfl)
    · exact ⟨_, stu_tripod_mem_skeletonRelations ℤ X j, by
        simp [Finsupp.linearCombination_single]⟩
    · exact ⟨_, asMove_mem_skeletonRelations ℤ (thetaGen X) ((0 : Fin 3), true)
        (by decide : ((1 : Fin 3), true) ≠ ((0 : Fin 3), true)), by
        simp [Finsupp.linearCombination_single]⟩
    · exact ⟨_, ihxMove_mem_skeletonRelations ℤ (thetaGen X) ((0 : Fin 3), true)
        (by decide : ((1 : Fin 3), true) ≠ ((0 : Fin 3), true))
        (by decide : ((1 : Fin 3), false) ≠ ((0 : Fin 3), false))
        (by decide : ((0 : Fin 3), false) ≠ ((1 : Fin 3), true))
        (by decide : ((0 : Fin 3), false) ≠ ((2 : Fin 3), true)), by
        simp [Finsupp.linearCombination_single]⟩

/-- A difference of two diagrams is never a relator over `ℤ`: AS identifies a diagram with minus
its twist, not with its twist. -/
theorem single_sub_single_notMem_skeletonRelations (X : TangleSkeleton)
    (c c' : Σ k, SkeletonClass X k) :
    Finsupp.single c (1 : ℤ) - Finsupp.single c' 1 ∉ skeletonRelations ℤ X := fun h => by
  have := coeffSum_of_mem_skeletonRelations h
  simp [Finsupp.linearCombination_single] at this

/-- Modulo the relators the tripod on an arc is the two nested chords minus the two crossed
chords. -/
theorem mkQ_tripod_eq (R : Type*) [CommRing R] (X : TangleSkeleton) (j : Fin X.arcs) :
    (Submodule.span R (skeletonRelations R X)).mkQ
        (Finsupp.single ⟨2, SkeletonClass.mk (tripodGen X j 1 (by decide))⟩ 1) =
      (Submodule.span R (skeletonRelations R X)).mkQ
          (Finsupp.single ⟨2, SkeletonClass.mk (nestedGen X j)⟩ 1) -
        (Submodule.span R (skeletonRelations R X)).mkQ
          (Finsupp.single ⟨2, SkeletonClass.mk (crossedGen X j)⟩ 1) := by
  have h := (Submodule.Quotient.mk_eq_zero (Submodule.span R (skeletonRelations R X))).2
    (Submodule.subset_span (stu_tripod_mem_skeletonRelations R X j))
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub] at h
  simp only [Submodule.mkQ_apply]
  rw [← sub_eq_zero, ← h]
  abel

/-- Modulo the relators, reversing the cyclic order at a trivalent vertex changes the sign. -/
theorem mkQ_asMove_eq_neg (R : Type*) [CommRing R] {k : ℕ} (D : SkeletonGenerator X k)
    (h : D.1.HalfEdge) (hh : D.1.rot h ≠ h) :
    (Submodule.span R (skeletonRelations R X)).mkQ
        (Finsupp.single ⟨k, SkeletonClass.mk ⟨D.1.asMove h, D.2⟩⟩ 1) =
      -(Submodule.span R (skeletonRelations R X)).mkQ
        (Finsupp.single ⟨k, SkeletonClass.mk D⟩ 1) := by
  have e := (Submodule.Quotient.mk_eq_zero (Submodule.span R (skeletonRelations R X))).2
    (Submodule.subset_span (asMove_mem_skeletonRelations R D h hh))
  rw [Submodule.Quotient.mk_add] at e
  simp only [Submodule.mkQ_apply]
  exact eq_neg_of_add_eq_zero_right e

/-- Every relator is homogeneous: the diagrams in it have one and the same degree. -/
theorem degree_eq_of_mem_skeletonRelations (R : Type*) [CommRing R]
    {x : (Σ k, SkeletonClass X k) →₀ R} (hx : x ∈ skeletonRelations R X) :
    ∃ k, ∀ c ∈ x.support, c.1 = k := by
  classical
  have hs : ∀ (a c : Σ k, SkeletonClass X k) (r : R), c ∈ (Finsupp.single a r).support → c = a :=
    fun a c r hc => Finset.mem_singleton.1 (Finsupp.support_single_subset hc)
  rcases hx with ⟨D, ⟨h, -, hD, rfl⟩ | ⟨u, -, -, -, -, hD₁, hD₂, rfl⟩⟩ | ⟨k, S, T, U, -, rfl⟩
  · have e1 : (D 1).1 = (D 0).1 := by
      have hD' : (D 1).2.1 = (D 0).2.1.asMove h := hD
      rw [← (D 1).2.2.2, ← (D 0).2.2.2, hD']
      rfl
    refine ⟨(D 0).1, fun c hc => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
    · rw [hs _ _ _ hc]
    · rw [hs _ _ _ hc]
      exact e1
  · have e1 : (D 1).1 = (D 0).1 := by
      have hD' : (D 1).2.1 = (D 0).2.1.ihxMove u := hD₁
      rw [← (D 1).2.2.2, ← (D 0).2.2.2, hD']
      rfl
    have e2 : (D 2).1 = (D 0).1 := by
      have hD' : (D 2).2.1 = ((D 0).2.1.ihxMove u).ihxMove u := hD₂
      rw [← (D 2).2.2.2, ← (D 0).2.2.2, hD']
      rfl
    refine ⟨(D 0).1, fun c hc => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
    · rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
      · rw [hs _ _ _ hc]
      · rw [hs _ _ _ hc]
        exact e1
    · rw [hs _ _ _ hc]
      exact e2
  · refine ⟨k, fun c hc => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
    · rcases Finset.mem_union.1 (Finsupp.support_sub hc) with hc | hc
      · rw [hs _ _ _ hc]
      · rw [hs _ _ _ hc]
    · rw [hs _ _ _ hc]

end Relations

/-! ### IHX on a diagram with two trivalent vertices -/

section IHX

variable {X : TangleSkeleton}

/-- The cyclic order of the graph with two trivalent vertices joined by an edge: `(0, false)` and
`(0, true)` are the ends of that edge, the edges `1, 2` leave the first vertex and `3, 4` the
second, and the cyclic orders are `(e, 1, 2)` and `(e, 3, 4)`. -/
def treeRot : Fin 5 × Bool → Fin 5 × Bool
  | (0, false) => (1, true)
  | (1, true) => (2, true)
  | (2, true) => (0, false)
  | (0, true) => (3, true)
  | (3, true) => (4, true)
  | (4, true) => (0, true)
  | h => h

/-- The slot of a univalent half-edge: the free end of the edge `k + 1` has the slot `k`. -/
def treeSlot : Fin 5 × Bool → Option (Fin 4)
  | (1, false) => some 0
  | (2, false) => some 1
  | (3, false) => some 2
  | (4, false) => some 3
  | _ => none

/-- The tree with two trivalent vertices whose free end in the slot `k` sits in the middle of the
interval `a (p k)`. -/
def treeOn (X : TangleSkeleton) (a : Fin 4 ↪ Fin X.arcs) (p : Equiv.Perm (Fin 4)) :
    UniTrivalentGraph X.Point where
  HalfEdge := Fin 5 × Bool
  pair h := (h.1, !h.2)
  pair_pair h := by simp
  pair_ne h := by simp [Prod.ext_iff]
  rot := treeRot
  rot_rot_rot := by decide
  foot h := (treeSlot h).map fun k => .inr (a (p k), pt (1 / 2) (by norm_num))
  rot_eq_of_foot h x hx := by
    obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 hx
    exact (by decide : ∀ (h : Fin 5 × Bool) (k : Fin 4), treeSlot h = some k → treeRot h = h)
      h k hk
  foot_injective h h' x hx hx' := by
    obtain ⟨k, hk, hke⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨k', hk', hke'⟩ := Option.map_eq_some_iff.1 hx'
    have e := p.injective (a.injective (Prod.ext_iff.1
      (Sum.inr_injective (hke.trans hke'.symm))).1)
    subst e
    exact (by decide : ∀ (h h' : Fin 5 × Bool) (k : Fin 4),
      treeSlot h = some k → treeSlot h' = some k → h = h') h h' k hk hk'

/-- The tree is a Jacobi diagram of degree `3` with support `X`. -/
def treeGen (X : TangleSkeleton) (a : Fin 4 ↪ Fin X.arcs) (p : Equiv.Perm (Fin 4)) :
    SkeletonGenerator X 3 :=
  ⟨treeOn X a p, by
    refine ⟨fun h hh => ?_, fun h j => ?_⟩
    · have key : ∀ h : Fin 5 × Bool, treeRot h = h → treeSlot h ≠ none := by decide
      intro e
      exact key h hh (Option.map_eq_none_iff.1 e)
    · constructor <;> intro e <;> obtain ⟨k, -, hk⟩ := Option.map_eq_some_iff.1 e <;>
        simp [pt, Subtype.ext_iff] at hk, by
    show ((Finset.univ.filter fun h : Fin 5 × Bool => treeRot h = h).card +
      (Finset.univ.filter fun h : Fin 5 × Bool => treeRot h ≠ h).card / 3) / 2 = 3
    decide⟩

/-- The three arrangements `1234`, `3124` and `2314` of the four intervals. -/
def ihxArrangement : Fin 3 → Equiv.Perm (Fin 4)
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 1 2 * Equiv.swap 0 1
  | 2 => (Equiv.swap 1 2 * Equiv.swap 0 1) * (Equiv.swap 1 2 * Equiv.swap 0 1)

/-- A Jacobi diagram with support `X` after the IHX move at `u`. -/
def movedGen {k : ℕ} (D : SkeletonGenerator X k) (u : D.1.HalfEdge) : SkeletonGenerator X k :=
  ⟨D.1.ihxMove u, D.2⟩

/-- The IHX permutation at the middle edge of the tree. -/
def treeTwist : Equiv.Perm (Fin 5 × Bool) :=
  Equiv.swap (treeRot (0, false)) (treeRot (treeRot (0, false))) *
    Equiv.swap (treeRot (treeRot (0, false))) (treeRot (0, true))

/-- The same permutation after one IHX move, at the partner that the move gives. -/
def treeTwist' : Equiv.Perm (Fin 5 × Bool) :=
  Equiv.swap (treeRot (0, false)) (treeRot (treeRot (0, false))) *
    Equiv.swap (treeRot (treeRot (0, false)))
      (treeRot (treeTwist ((treeTwist.symm (0, false)).1, !(treeTwist.symm (0, false)).2)))

/-- The cyclic renaming of the three first free ends. -/
def endShift : Equiv.Perm (Fin 5 × Bool) :=
  Equiv.swap (2, false) (3, false) * Equiv.swap (1, false) (2, false)

theorem endShift_facts : ∀ h : Fin 5 × Bool,
    treeTwist ((treeTwist.symm (endShift h)).1, !(treeTwist.symm (endShift h)).2) =
        endShift (h.1, !h.2) ∧
      treeRot (endShift h) = endShift (treeRot h) ∧
      treeSlot (endShift h) = (treeSlot h).map (ihxArrangement 1) := by
  decide

theorem endShift_sq_facts : ∀ h : Fin 5 × Bool,
    treeTwist' (treeTwist
        ((treeTwist.symm (treeTwist'.symm ((endShift * endShift) h))).1,
          !(treeTwist.symm (treeTwist'.symm ((endShift * endShift) h))).2)) =
        (endShift * endShift) (h.1, !h.2) ∧
      treeRot ((endShift * endShift) h) = (endShift * endShift) (treeRot h) ∧
      treeSlot ((endShift * endShift) h) = (treeSlot h).map (ihxArrangement 2) := by
  decide

/-- The tree with the three first free ends moved cyclically is the tree after the IHX move at
its middle edge. -/
theorem mk_treeGen_arrangement (a : Fin 4 ↪ Fin X.arcs) :
    (SkeletonClass.mk (treeGen X a (ihxArrangement 1)) =
      SkeletonClass.mk (movedGen (treeGen X a (Equiv.refl _)) ((0 : Fin 5), false))) ∧
      SkeletonClass.mk (treeGen X a (ihxArrangement 2)) =
        SkeletonClass.mk (movedGen (movedGen (treeGen X a (Equiv.refl _)) ((0 : Fin 5), false))
          ((0 : Fin 5), false)) := by
  have hid : (SkeletonReparam.refl X).toFun = id := funext SkeletonReparam.refl_toFun
  constructor
  · refine Quot.sound ⟨endShift, SkeletonReparam.refl X,
      fun h => ⟨(endShift_facts h).1, (endShift_facts h).2.1, ?_⟩⟩
    show (treeSlot (endShift h)).map _ = Option.map _ ((treeSlot h).map _)
    rw [hid, Option.map_id, id_eq, (endShift_facts h).2.2, Option.map_map]
    rfl
  · refine Quot.sound ⟨endShift * endShift, SkeletonReparam.refl X,
      fun h => ⟨(endShift_sq_facts h).1, (endShift_sq_facts h).2.1, ?_⟩⟩
    show (treeSlot ((endShift * endShift) h)).map _ = Option.map _ ((treeSlot h).map _)
    rw [hid, Option.map_id, id_eq, (endShift_sq_facts h).2.2, Option.map_map]
    rfl

/-- The intervals of the free ends in the slots `0` and `1` share a vertex, and so do those of
the slots `2` and `3`; this is kept by every isomorphism of diagrams, so the three arrangements
are three different diagrams. -/
theorem mk_treeGen_injective (a : Fin 4 ↪ Fin X.arcs) :
    Function.Injective fun i : Fin 3 => SkeletonClass.mk (treeGen X a (ihxArrangement i)) := by
  intro i i' h
  obtain ⟨e, φ, H⟩ := (SkeletonClass.mk_eq_iff _ _).1 h
  let p := ihxArrangement i
  let q := ihxArrangement i'
  have hslot : ∀ h : Fin 5 × Bool, (treeSlot (e h)).map q = (treeSlot h).map p := by
    intro h
    have h3 : (treeSlot (e h)).map (fun k => (Sum.inr (a (q k), pt (1 / 2) (by norm_num)) :
        X.Point)) = Option.map φ.toFun ((treeSlot h).map fun k =>
          Sum.inr (a (p k), pt (1 / 2) (by norm_num))) := (H h).2.2
    generalize hk : treeSlot h = o at h3 ⊢
    generalize hk' : treeSlot (e h) = o' at h3 ⊢
    rcases o with _ | k <;> rcases o' with _ | k' <;> simp at h3 ⊢
    have h4 : a (q k') = a (p k) :=
      (Prod.ext_iff.1 (Sum.inr_injective h3)).1
    exact a.injective h4
  -- the slot `0` shares its vertex with the slot `1`
  have key : ∃ x y : Fin 5 × Bool, (treeSlot x).map q = some (p 0) ∧
      (treeSlot y).map q = some (p 1) ∧ treeRot (x.1, !x.2) = (y.1, !y.2) := by
    refine ⟨e ((1 : Fin 5), false), e ((2 : Fin 5), false), hslot _, hslot _, ?_⟩
    have hp1 : ((e ((1 : Fin 5), false)).1, !(e ((1 : Fin 5), false)).2) =
        e ((1 : Fin 5), true) := (H ((1 : Fin 5), false)).1
    have hp2 : ((e ((2 : Fin 5), false)).1, !(e ((2 : Fin 5), false)).2) =
        e ((2 : Fin 5), true) := (H ((2 : Fin 5), false)).1
    rw [hp1, hp2]
    exact (H ((1 : Fin 5), true)).2.1
  simp only [p, q] at key
  revert key
  fin_cases i <;> fin_cases i' <;> decide

/-- **IHX is the Jacobi identity.**  The trees with the cyclic orders `(e,1,2),(e,3,4)`,
`(e,2,3),(e,1,4)` and `(e,3,1),(e,2,4)` on four intervals are three different diagrams whose sum
is a relator. -/
theorem ihx_tree_mem_skeletonRelations (X : TangleSkeleton) (a : Fin 4 ↪ Fin X.arcs) :
    (Function.Injective fun i : Fin 3 => SkeletonClass.mk (treeGen X a (ihxArrangement i))) ∧
      (∑ i : Fin 3, Finsupp.single ⟨3, SkeletonClass.mk (treeGen X a (ihxArrangement i))⟩ 1 :
        (Σ k, SkeletonClass X k) →₀ ℤ) ∈ skeletonRelations ℤ X := by
  refine ⟨mk_treeGen_injective a, ?_⟩
  rw [Fin.sum_univ_three, (mk_treeGen_arrangement a).1, (mk_treeGen_arrangement a).2]
  exact ihxMove_mem_skeletonRelations ℤ (treeGen X a (Equiv.refl _)) ((0 : Fin 5), false)
    (by decide : treeRot ((0 : Fin 5), false) ≠ ((0 : Fin 5), false))
    (by decide : treeRot ((0 : Fin 5), true) ≠ ((0 : Fin 5), true))
    (by decide : ((0 : Fin 5), true) ≠ treeRot ((0 : Fin 5), false))
    (by decide : ((0 : Fin 5), true) ≠ treeRot (treeRot ((0 : Fin 5), false)))

/-- IHX has three different terms: on four intervals some three different diagrams sum to a
relator. -/
theorem exists_ihx_relator_injective (X : TangleSkeleton) (a : Fin 4 ↪ Fin X.arcs) :
    ∃ c : Fin 3 → Σ k, SkeletonClass X k, Function.Injective c ∧
      ∑ i, Finsupp.single (c i) (1 : ℤ) ∈ skeletonRelations ℤ X :=
  ⟨fun i => ⟨3, SkeletonClass.mk (treeGen X a (ihxArrangement i))⟩,
    fun _ _ h => mk_treeGen_injective a (eq_of_heq (Sigma.mk.inj_iff.1 h).2),
    (ihx_tree_mem_skeletonRelations X a).2⟩

end IHX

end

/-! ### Diagrams on circle components (`SkeletonClass`) -/

noncomputable section

open UniTrivalentGraph Real

variable {X : TangleSkeleton}

/-- One chord on the circle `i` of `X`, with univalent vertices at the angles `a` and `b`. -/
def circleChord (X : TangleSkeleton) (i : Fin X.circles) (a b : ℝ)
    (hab : Circle.exp a ≠ Circle.exp b) : UniTrivalentGraph X.Point where
  HalfEdge := Bool
  pair := not
  pair_pair := Bool.not_not
  pair_ne h := by cases h <;> decide
  rot := id
  rot_rot_rot _ := rfl
  foot h := some (.inl (i, Circle.exp (cond h b a)))
  rot_eq_of_foot _ _ _ := rfl
  foot_injective h h' x hh hh' := by
    have e := (Prod.ext_iff.1 (Sum.inl_injective (Option.some_injective _ (hh.trans hh'.symm)))).2
    cases h <;> cases h'
    · rfl
    · exact absurd e hab
    · exact absurd e.symm hab
    · rfl

/-- A chord on a circle, as a Jacobi diagram of degree `1` with support `X`. -/
def circleChordGen (X : TangleSkeleton) (i : Fin X.circles) (a b : ℝ)
    (hab : Circle.exp a ≠ Circle.exp b) : SkeletonGenerator X 1 :=
  ⟨circleChord X i a b hab, ⟨fun _ _ => Option.some_ne_none _, fun _ _ =>
    ⟨fun e => Sum.inl_ne_inr (Option.some_injective _ e),
      fun e => Sum.inl_ne_inr (Option.some_injective _ e)⟩⟩, by
    show ((Finset.univ.filter fun h : Bool => id h = h).card +
      (Finset.univ.filter fun h : Bool => id h ≠ h).card / 3) / 2 = 1
    decide⟩

/-- The rotation of every circle component by the angle `s`; the arcs stay as they are. -/
def rotation (X : TangleSkeleton) (s : ℝ) : X.Reparam where
  circ _ t := t + s
  arc _ := id
  circ_continuous _ := continuous_add_const s
  circ_strictMono _ := strictMono_id.add_const s
  circ_add _ t := add_right_comm t (2 * π) s
  arc_continuous _ := continuous_id
  arc_strictMono _ := strictMono_id
  arc_zero _ := rfl
  arc_one _ := rfl

theorem rotation_toFun (X : TangleSkeleton) (s : ℝ) (i : Fin X.circles) (t : ℝ) :
    (rotation X s).toFun (.inl (i, Circle.exp t)) = .inl (i, Circle.exp (t + s)) :=
  congrArg (fun z => Sum.inl (i, z)) (SkeletonReparam.exp_arg_exp ((rotation X s).circ_add i) t)

/-- A circle component has no base point: rotating the two ends of a chord on it by any angle
gives the same diagram. -/
theorem circleChordClass_rotate (X : TangleSkeleton) (i : Fin X.circles) (a b s : ℝ)
    (hab : Circle.exp a ≠ Circle.exp b) (hab' : Circle.exp (a + s) ≠ Circle.exp (b + s)) :
    SkeletonClass.mk (circleChordGen X i a b hab) =
      SkeletonClass.mk (circleChordGen X i (a + s) (b + s) hab') := by
  refine Quot.sound ⟨Equiv.refl _, rotation X s, fun h => ⟨rfl, rfl, ?_⟩⟩
  cases h
  · exact (congrArg some (rotation_toFun X s i a)).symm
  · exact (congrArg some (rotation_toFun X s i b)).symm

/-- The four angles `0, π/2, π, 3π/2` are four different points of the circle. -/
theorem exp_quarter_injective :
    Function.Injective fun k : Fin 4 => Circle.exp ((k : ℕ) * (π / 2)) := by
  intro a b h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h' : ((a : ℕ) : ℝ) = (b : ℕ) + 4 * m :=
    mul_right_cancel₀ (b := π / 2) (by positivity) (by linear_combination hm)
  have h'' : ((a : ℕ) : ℤ) = (b : ℕ) + 4 * m := by exact_mod_cast h'
  exact Fin.ext (by omega)

/-- Two chords on the circle `i` with ends at the angles `0, π/2, π, 3π/2`, matched by `p`. -/
def fourEnds (X : TangleSkeleton) (i : Fin X.circles) (p : Fin 4 → Fin 4)
    (hp : ∀ k, p (p k) = k ∧ p k ≠ k) : SkeletonGenerator X 2 :=
  ⟨{  HalfEdge := Fin 4
      pair := p
      pair_pair := fun k => (hp k).1
      pair_ne := fun k => (hp k).2
      rot := id
      rot_rot_rot := fun _ => rfl
      foot := fun k => some (.inl (i, Circle.exp ((k : ℕ) * (π / 2))))
      rot_eq_of_foot := fun _ _ _ => rfl
      foot_injective := fun k k' x hk hk' => exp_quarter_injective
        (Prod.ext_iff.1 (Sum.inl_injective (Option.some_injective _ (hk.trans hk'.symm)))).2 },
    ⟨fun _ _ => Option.some_ne_none _, fun _ _ =>
      ⟨fun e => Sum.inl_ne_inr (Option.some_injective _ e),
        fun e => Sum.inl_ne_inr (Option.some_injective _ e)⟩⟩, by
    show ((Finset.univ.filter fun h : Fin 4 => id h = h).card +
      (Finset.univ.filter fun h : Fin 4 => id h ≠ h).card / 3) / 2 = 2
    decide⟩

/-- On a circle the parallel chords `(12)(34)` and `(23)(41)` are the same diagram. They differ
by a quarter turn, which no homeomorphism with a fixed base point achieves. -/
theorem fourEnds_parallel_eq (X : TangleSkeleton) (i : Fin X.circles) :
    SkeletonClass.mk (fourEnds X i ![1, 0, 3, 2] (by decide)) =
      SkeletonClass.mk (fourEnds X i ![3, 2, 1, 0] (by decide)) := by
  refine Quot.sound ⟨show Fin 4 ≃ Fin 4 from Equiv.addRight 1, rotation X (π / 2),
    fun (k : Fin 4) => ⟨?_, rfl, ?_⟩⟩
  · exact (by decide : ∀ k : Fin 4,
      (![3, 2, 1, 0] : Fin 4 → Fin 4) (k + 1) = ![1, 0, 3, 2] k + 1) k
  · show some (Sum.inl (i, Circle.exp (((k + 1 : Fin 4) : ℕ) * (π / 2)))) =
      some ((rotation X (π / 2)).toFun (.inl (i, Circle.exp ((k : ℕ) * (π / 2)))))
    rw [rotation_toFun]
    obtain ⟨q, hq⟩ : ∃ q : ℕ, ((k + 1 : Fin 4) : ℕ) + 4 * q = (k : ℕ) + 1 :=
      ⟨((k : ℕ) + 1) / 4, by rw [Fin.val_add, Fin.val_one]; omega⟩
    refine congrArg (fun z => some (Sum.inl (i, z)))
      (Circle.exp_eq_exp.2 ⟨-(q : ℤ), ?_⟩)
    have hq' : (((k + 1 : Fin 4) : ℕ) : ℝ) + 4 * (q : ℝ) = ((k : ℕ) : ℝ) + 1 := by
      exact_mod_cast hq
    push_cast
    linear_combination (π / 2) * hq'

/-- On a circle two parallel chords and two crossed chords are different diagrams: an
orientation-preserving homeomorphism of the circle keeps the cyclic order of the four ends. -/
theorem fourEnds_crossed_ne_parallel (X : TangleSkeleton) (i : Fin X.circles) :
    SkeletonClass.mk (fourEnds X i ![2, 3, 0, 1] (by decide)) ≠
      SkeletonClass.mk (fourEnds X i ![1, 0, 3, 2] (by decide)) := by
  intro h
  obtain ⟨e₀, φ, H⟩ := (SkeletonClass.mk_eq_iff _ _).1 h
  let e : Fin 4 → Fin 4 := fun k => e₀ k
  have hk : ∀ k : Fin 4, ∃ m : ℤ,
      φ.circ i ((k : ℕ) * (π / 2)) = (e k : ℕ) * (π / 2) + m * (2 * π) := fun k => by
    refine Circle.exp_eq_exp.1 ?_
    rw [← SkeletonReparam.exp_arg_exp (φ.circ_add i)]
    exact (Prod.ext_iff.1 (Sum.inl_injective (Option.some_injective _ (H k).2.2))).2.symm
  choose m hm using hk
  have hlt : ∀ a b : Fin 4, a < b → ((e a : ℕ) : ℤ) + 4 * m a <
      (e b : ℕ) + 4 * m b := fun a b hab => by
    have hab' : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
    have h1 := φ.circ_strictMono i (mul_lt_mul_of_pos_right hab' (half_pos pi_pos))
    rw [hm, hm] at h1
    have h2 : ((e a : ℕ) : ℝ) + 4 * m a < (e b : ℕ) + 4 * m b := by
      nlinarith [pi_pos]
    exact_mod_cast h2
  have hlast : ((e 3 : ℕ) : ℤ) + 4 * m 3 <
      (e 0 : ℕ) + 4 * m 0 + 4 := by
    have h1 : φ.circ i (((3 : Fin 4) : ℕ) * (π / 2)) <
        φ.circ i (((0 : Fin 4) : ℕ) * (π / 2) + 2 * π) :=
      φ.circ_strictMono i (by norm_num; nlinarith [pi_pos])
    rw [φ.circ_add, hm, hm] at h1
    have h2 : ((e 3 : ℕ) : ℝ) + 4 * m 3 <
        (e 0 : ℕ) + 4 * m 0 + 4 := by
      nlinarith [pi_pos]
    exact_mod_cast h2
  have h01 := hlt 0 1 (by decide)
  have h12 := hlt 1 2 (by decide)
  have h23 := hlt 2 3 (by decide)
  have hp : (![1, 0, 3, 2] : Fin 4 → Fin 4) (e 0) = e 2 := (H (0 : Fin 4)).1
  have key : ∀ a : Fin 4,
      (((![1, 0, 3, 2] : Fin 4 → Fin 4) a : ℕ) + 4 - a) % 4 ≠ 2 := by decide
  have h02 := key (e 0)
  rw [hp] at h02
  have := (e 0).isLt
  have := (e 2).isLt
  omega

end

/-! ### The skeleton of a Jacobi diagram -/

noncomputable section Shaving

open UniTrivalentGraph

variable {α : Type*} {D : UniTrivalentGraph α}

/-- With a half-edge the other half of its edge is left. -/
theorem isShaved_pair {h : D.HalfEdge} (hh : D.IsShaved h) : D.IsShaved (D.pair h) := by
  obtain ⟨S, hS, H⟩ := hh
  exact ⟨S, (H h hS).1, H⟩

/-- With a half-edge another one at the same vertex is left. -/
theorem exists_isShaved_ne {h : D.HalfEdge} (hh : D.IsShaved h) :
    ∃ y, D.IsShaved y ∧ y ≠ h ∧ (y = D.rot h ∨ y = D.rot (D.rot h)) := by
  obtain ⟨S, hS, H⟩ := hh
  obtain ⟨y, hy, h1⟩ := (H h hS).2
  exact ⟨y, ⟨S, hy, H⟩, h1⟩

/-- No half-edge at a univalent vertex is left. -/
theorem rot_ne_of_isShaved {h : D.HalfEdge} (hh : D.IsShaved h) : D.rot h ≠ h := fun h1 => by
  obtain ⟨y, -, h2, rfl | rfl⟩ := exists_isShaved_ne hh
  · exact h2 h1
  · exact h2 (by rw [h1, h1])

/-- An edge of the skeleton that has an end has exactly two: the skeleton is a trivalent graph, together
with circles. -/
theorem existsUnique_skeletonEdge_eq (h : D.SkeletonHalfEdge) :
    ∃! h', h' ≠ h ∧ D.skeletonEdge h = D.skeletonEdge h' := by
  classical
  let T := {h : D.HalfEdge // D.IsShaved h}
  let p : T → T := fun x => ⟨D.pair x.1, isShaved_pair x.2⟩
  -- at a vertex that has lost an edge, `a` changes to the other half-edge that is left
  let a : T → T := fun x =>
    if h1 : D.IsShaved (D.rot x.1) then if D.IsShaved (D.rot (D.rot x.1)) then x else ⟨_, h1⟩
    else if h2 : D.IsShaved (D.rot (D.rot x.1)) then ⟨_, h2⟩ else x
  have ha0 : ∀ x : T, D.IsShaved (D.rot x.1) → D.IsShaved (D.rot (D.rot x.1)) → a x = x :=
    fun x h1 h2 => by simp only [a, h1, h2, dite_true, ite_true]
  have ha1 : ∀ x : T, ∀ h1 : D.IsShaved (D.rot x.1), ¬ D.IsShaved (D.rot (D.rot x.1)) →
      a x = ⟨_, h1⟩ := fun x h1 h2 => by simp only [a, h1, h2, dite_true, ite_false]
  have ha2 : ∀ x : T, ¬ D.IsShaved (D.rot x.1) → ∀ h2 : D.IsShaved (D.rot (D.rot x.1)),
      a x = ⟨_, h2⟩ := fun x h1 h2 => by simp only [a, h1, h2, dite_true, dite_false]
  have hcases : ∀ x : T, D.IsShaved (D.rot x.1) ∨ D.IsShaved (D.rot (D.rot x.1)) := fun x => by
    obtain ⟨y, hy, -, rfl | rfl⟩ := exists_isShaved_ne x.2
    exacts [.inl hy, .inr hy]
  have ha : Function.Involutive a := fun x => by
    by_cases h1 : D.IsShaved (D.rot x.1) <;> by_cases h2 : D.IsShaved (D.rot (D.rot x.1))
    · rw [ha0 x h1 h2, ha0 x h1 h2]
    · rw [ha1 x h1 h2, ha2 _ h2 (by rw [D.rot_rot_rot]; exact x.2)]
      exact Subtype.ext (D.rot_rot_rot x.1)
    · rw [ha2 x h1 h2, ha1 _ (by rw [D.rot_rot_rot]; exact x.2) (by rw [D.rot_rot_rot]; exact h1)]
      exact Subtype.ext (D.rot_rot_rot x.1)
    · exact ((hcases x).elim h1 h2).elim
  have hfix : ∀ x : T, a x = x → D.IsShaved (D.rot x.1) ∧ D.IsShaved (D.rot (D.rot x.1)) :=
    fun x hx => by
    by_contra hn
    by_cases h1 : D.IsShaved (D.rot x.1)
    · rw [ha1 x h1 fun h2 => hn ⟨h1, h2⟩] at hx
      exact rot_ne_of_isShaved x.2 (congrArg Subtype.val hx)
    · rw [ha2 x h1 ((hcases x).resolve_left h1)] at hx
      have h3 := congrArg D.rot (congrArg Subtype.val hx)
      rw [D.rot_rot_rot] at h3
      exact rot_ne_of_isShaved x.2 h3.symm
  have hedge : ∀ x y : T, (Quot.mk _ x : D.SkeletonEdge) = Quot.mk _ y ↔
      Relation.EqvGen (fun u v => v = p u ∨ v = a u) x y := fun x y => by
    rw [Quot.eq]
    constructor
    · refine fun h => Relation.EqvGen.mono (p := fun u v => v = p u ∨ v = a u)
        (fun u v huv => ?_) _ _ h
      rcases huv with h1 | ⟨h1, h2⟩
      · exact .inl (Subtype.ext h1)
      · rw [h1] at h2
        exact .inr ((Subtype.ext h1).trans (ha1 u (h1 ▸ v.2) h2).symm)
    · intro h
      induction h with
      | rel u v h =>
        rcases h with rfl | rfl
        · exact .rel _ _ (.inl rfl)
        · by_cases h1 : D.IsShaved (D.rot u.1) <;> by_cases h2 : D.IsShaved (D.rot (D.rot u.1))
          · rw [ha0 u h1 h2]
            exact .refl _
          · rw [ha1 u h1 h2]
            exact .rel _ _ (.inr ⟨rfl, h2⟩)
          · rw [ha2 u h1 h2]
            exact .symm _ _ (.rel _ _ (.inr ⟨(D.rot_rot_rot u.1).symm, h1⟩))
          · exact ((hcases u).elim h1 h2).elim
      | refl u => exact .refl u
      | symm u v _ ih => exact .symm _ _ ih
      | trans u v w _ _ h1 h2 => exact .trans _ _ _ h1 h2
  obtain ⟨y, ⟨hy1, hy2, hy3⟩, hu⟩ := ComplementaryLemmas.existsUnique_ne_of_involutive (p := p) (a := a)
    (fun x => Subtype.ext (D.pair_pair x.1)) ha (fun x hx => D.pair_ne x.1 (congrArg Subtype.val hx))
    (x := ⟨h.1, h.2.1⟩) (ha0 _ h.2.2.1 h.2.2.2)
  refine ⟨⟨y.1, y.2, hfix y hy2⟩, ⟨fun h1 => hy1 (Subtype.ext ?_), (hedge _ _).2 hy3⟩,
    fun z ⟨hz1, hz2⟩ => Subtype.ext (congrArg (fun q : T => q.1) (hu ⟨z.1, z.2.1⟩
      ⟨fun h1 => hz1 (Subtype.ext (congrArg (fun q : T => q.1) h1)), ha0 _ z.2.2.1 z.2.2.2,
        (hedge _ _).1 hz2⟩))⟩
  exact congrArg (fun q : D.SkeletonHalfEdge => q.1) h1

/-- Nothing is left of a graph each of whose edges has a univalent end, such as a tripod. -/
theorem isEmpty_skeletonEdge (h : ∀ h, D.rot h = h ∨ D.rot (D.pair h) = D.pair h) :
    IsEmpty D.SkeletonEdge :=
  ⟨Quot.ind fun x => (h x.1).elim (rot_ne_of_isShaved x.2)
    (rot_ne_of_isShaved (isShaved_pair x.2))⟩

/-- A trivalent graph is its own skeleton: all half-edges are left, and two of them belong to one edge
of the skeleton exactly when they do in the graph. -/
theorem skeletonEdge_eq_iff (h : ∀ h, D.rot h ≠ h) :
    ∃ e : D.HalfEdge ≃ D.SkeletonHalfEdge, (∀ x, e (D.rot x) = D.skeletonNext (e x)) ∧
      ∀ x y, D.skeletonEdge (e x) = D.skeletonEdge (e y) ↔ y = x ∨ y = D.pair x := by
  have hs : ∀ x, D.IsShaved x := fun x => ⟨Set.univ, trivial, fun y _ =>
    ⟨trivial, D.rot y, trivial, h y, .inl rfl⟩⟩
  refine ⟨⟨fun x => ⟨x, hs _, hs _, hs _⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
    fun x y => ⟨fun hxy => ?_, ?_⟩⟩
  · let f : D.SkeletonEdge → Prop := Quot.lift (fun z => z.1 = x ∨ z.1 = D.pair x) (by
      rintro u v (huv | ⟨-, huv⟩)
      · refine propext ?_
        rw [huv]
        constructor
        · rintro (h1 | h1)
          · exact .inr (by rw [h1])
          · exact .inl (by rw [h1, D.pair_pair])
        · rintro (h1 | h1)
          · exact .inr (by rw [← h1, D.pair_pair])
          · exact .inl (by rw [← D.pair_pair u.1, h1, D.pair_pair])
      · exact (huv (hs _)).elim)
    exact (congrArg f hxy).mp (.inl rfl)
  · rintro (rfl | rfl)
    · rfl
    · exact Quot.sound (.inl rfl)

/-- The wheel with `n` spokes: at the rim vertex `v` the half-edges `(v, 0)` to the next vertex, `(v, 1)`
to the one before and `(v, 2)` to the leg `(v, 3)`. -/
def wheel (n : ℕ) [NeZero n] : UniTrivalentGraph Empty where
  HalfEdge := Fin n × Fin 4
  pair h := if h.2 = 0 then (h.1 + 1, 1) else if h.2 = 1 then (h.1 - 1, 0)
    else if h.2 = 2 then (h.1, 3) else (h.1, 2)
  pair_pair := by rintro ⟨v, k⟩; fin_cases k <;> simp
  pair_ne := by rintro ⟨v, k⟩; fin_cases k <;> simp
  rot h := if h.2 = 0 then (h.1, 1) else if h.2 = 1 then (h.1, 2) else if h.2 = 2 then (h.1, 0) else h
  rot_rot_rot := by rintro ⟨v, k⟩; fin_cases k <;> simp
  foot _ := none
  rot_eq_of_foot := by simp
  foot_injective := by simp

open scoped Fin.NatCast in
/-- All wheels have the same skeleton, a circle: it has one edge and no half-edges. -/
theorem skeleton_wheel (n : ℕ) [NeZero n] :
    IsEmpty (wheel n).SkeletonHalfEdge ∧ Nonempty (Unique (wheel n).SkeletonEdge) := by
  have h3 : ∀ v, ¬ (wheel n).IsShaved (v, 3) := fun v h => rot_ne_of_isShaved h rfl
  have h2 : ∀ v, ¬ (wheel n).IsShaved (v, 2) := fun v h => h3 v (isShaved_pair h)
  have h01 : ∀ v, (wheel n).IsShaved (v, 0) ∧ (wheel n).IsShaved (v, 1) := fun v => by
    have hS : ∀ x ∈ {h : Fin n × Fin 4 | h.2 = 0 ∨ h.2 = 1}, (wheel n).pair x ∈
        {h : Fin n × Fin 4 | h.2 = 0 ∨ h.2 = 1} ∧ ∃ y ∈ {h : Fin n × Fin 4 | h.2 = 0 ∨ h.2 = 1},
          y ≠ x ∧ (y = (wheel n).rot x ∨ y = (wheel n).rot ((wheel n).rot x)) := by
      rintro ⟨w, k⟩ (rfl | rfl)
      · exact ⟨.inr rfl, (w, 1), .inr rfl, by simp, .inl rfl⟩
      · exact ⟨.inl rfl, (w, 0), .inl rfl, by simp, .inr rfl⟩
    exact ⟨⟨_, .inl rfl, hS⟩, ⟨_, .inr rfl, hS⟩⟩
  refine ⟨⟨?_⟩, ⟨⟨⟨Quot.mk _ ⟨_, (h01 0).1⟩⟩, ?_⟩⟩⟩
  · rintro ⟨⟨v, k⟩, hk, hk', hk''⟩
    fin_cases k
    exacts [h2 v hk'', h2 v hk', h2 v hk, h3 v hk]
  · have hr : ∀ v, (Quot.mk _ ⟨_, (h01 v).1⟩ : (wheel n).SkeletonEdge) = Quot.mk _ ⟨_, (h01 v).2⟩ :=
      fun v => Quot.sound (.inr ⟨rfl, h2 v⟩)
    have hn : ∀ k : ℕ, (Quot.mk _ ⟨_, (h01 k).1⟩ : (wheel n).SkeletonEdge) =
        Quot.mk _ ⟨_, (h01 0).1⟩ := fun k => by
      induction k with
      | zero => simp only [Nat.cast_zero]
      | succ k ih =>
        rw [← ih, hr]
        exact (Quot.sound (.inl (by simp [wheel]))).symm
    have hv : ∀ v, (Quot.mk _ ⟨_, (h01 v).1⟩ : (wheel n).SkeletonEdge) = Quot.mk _ ⟨_, (h01 0).1⟩ :=
      fun v => by simpa only [Fin.cast_val_eq_self] using hn v
    refine Quot.ind ?_
    rintro ⟨⟨v, k⟩, hk⟩
    fin_cases k
    exacts [hv v, (hr v).symm.trans (hv v), (h2 v hk).elim, (h3 v hk).elim]

end Shaving

end ChordDiagramSkeletonSanity
