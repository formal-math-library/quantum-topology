/-
Tests of the 2–3 and 0–2 moves and of what they do to peripheral curves.
-/
import Canon.ThreeDIndex.Moves
import Canon.Lemmas.ThreeDIndex.MoveModels
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Edges
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.InducedClass
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Turning
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Edges
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Identifies
import Canon.Lemmas.TuraevViro.GluingExamples

/-!
# Tests: the moves

* Both moves are made on the figure-eight triangulation, with three and four tetrahedra as results;
  no three tetrahedra of which one is glued only to itself come from a 2–3 move.
* A 2–3 move adds one tetrahedron and one edge, a 0–2 move two tetrahedra and two edges, so gluings
  next to the two examples do not come from moves.
* Both moves take ideal triangulations to ideal triangulations.
* A 2–3 move keeps orientations on the outer sides; a 0–2 move merges no two ends of edges.
* Induced curves of a meridian and a longitude; a circle around the new vertex is not induced,
  nor is one of the two curves by the other.
* Every multicurve induces exactly one, whose turning numbers satisfy the relations of the proof
  of the invariance and are unchanged outside the bipyramid; multicurves of one class induce
  multicurves of one class.
* Which curves avoid a move, among them a meridian that misses the two tetrahedra and not a circle
  that misses one of them; an avoiding curve is a curve of both triangulations, the induced one.
* A 0–2 move matches the classes one to one, additively; a meridian is identified with itself.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra.MovesSanity

open IdealExamples IndexExamples
open FigureEightCusp (ofValues)

/-! ### The exchange and the 2–3 move -/

/-- The two old tetrahedra. -/
abbrev threeOld : Fin 2 → figureEight.Tet :=
  ![false, true]

/-- The three new tetrahedra. -/
abbrev threeNew : Fin 3 → figureEightThree.Tet :=
  fun k => k

/-- No other tetrahedra are left. -/
abbrev threeKeep : {t : figureEight.Tet // t ∉ Set.range threeOld} ≃
    {t : figureEightThree.Tet // t ∉ Set.range threeNew} :=
    { toFun := fun t => absurd (show t.1 ∈ Set.range ![false, true] from
        match t.1 with | false => ⟨0, rfl⟩ | true => ⟨1, rfl⟩) t.2
      invFun := fun t => absurd ⟨t.1, rfl⟩ t.2
      left_inv := fun t => absurd (show t.1 ∈ Set.range ![false, true] from
        match t.1 with | false => ⟨0, rfl⟩ | true => ⟨1, rfl⟩) t.2
      right_inv := fun t => absurd ⟨t.1, rfl⟩ t.2 }

/-- The orders of the vertices of the old tetrahedra among those of the bipyramid. -/
abbrev threeOldOrder : Fin 2 → Perm (Fin 4) :=
  ![1, ofValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)]

/-- The orders of the vertices of the new tetrahedra among those of the bipyramid. -/
abbrev threeNewOrder : Fin 3 → Perm (Fin 4) :=
  ![1, swap 0 1, 1]

/-- The names of the vertices of the old tetrahedra. -/
abbrev threeOldLabel (j : Fin 2) (a : Fin 4) : Fin 5 :=
  (missedOld j).succAbove (threeOldOrder j a)

/-- The names of the vertices of the new tetrahedra. -/
abbrev threeNewLabel (k : Fin 3) (a : Fin 4) : Fin 5 :=
  (missedNew k).succAbove (threeNewOrder k a)

/-- The six outer sides of the bipyramid, each with its side and map afterwards. -/
theorem sideCorr_threeExchange : ∀ (x : Bool × Fin 4) (x' : Fin 3 × Fin 4) (φ : Perm (Fin 4)),
    SidesCorrespond threeOld threeNew threeKeep threeOldOrder threeNewOrder x x' φ →
      ∃ j k, x.1 = threeOld j ∧ threeOldLabel j x.2 = missedNew k ∧
        x'.1 = k ∧ threeNewLabel k x'.2 = missedOld j ∧ φ x.2 = x'.2 ∧
          ∀ v, v ≠ x.2 → threeNewLabel k (φ v) = threeOldLabel j v := by
  intro x x' φ h
  obtain ⟨h, -⟩ | h := h
  · cases hx : x.1
    · exact absurd ⟨0, hx.symm⟩ h
    · exact absurd ⟨1, hx.symm⟩ h
  · exact h

/-- The side and the map of vertices after the exchange at an outer side. -/
@[reducible] def afterExchange (x : Bool × Fin 4) : (Fin 3 × Fin 4) × Perm (Fin 4) :=
  if x.1 then ![((0, 0), 1), ((0, 0), ofValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)),
      ((2, 0), ofValues ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)),
      ((1, 1), ofValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide))] x.2
  else ![((0, 0), 1), ((0, 3), ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
      ((1, 3), ofValues ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)),
      ((2, 3), 1)] x.2

/-- The outer sides are the sides opposite to equatorial vertices, each carried to one side. -/
theorem afterExchange_eq {x : Bool × Fin 4} {x' : Fin 3 × Fin 4} {φ : Perm (Fin 4)}
    (h : SidesCorrespond threeOld threeNew threeKeep threeOldOrder threeNewOrder x x' φ) : x.2 ≠ 0 ∧ (x', φ) = afterExchange x := by
  obtain ⟨j, k, hj, hl, hk, hl', ha, hv⟩ := sideCorr_threeExchange x x' φ h
  obtain ⟨t, a⟩ := x
  obtain ⟨t', b⟩ := x'
  subst hk
  have key : ∀ (t : Bool) (a : Fin 4) (j : Fin 2) (k : Fin 3) (b : Fin 4) (φ : Perm (Fin 4)),
      t = threeOld j → threeOldLabel j a = missedNew k →
      threeNewLabel k b = missedOld j → φ a = b →
      (∀ v, v ≠ a → threeNewLabel k (φ v) = threeOldLabel j v) →
      a ≠ 0 ∧ ((k, b), φ) = afterExchange (t, a) := by
    decide +kernel
  exact key t a j t' b φ hj hl hl' ha hv

/-- The 2–3 move on the figure-eight triangulation. -/
abbrev threeMove : TwoThreeMove figureEight figureEightThree where
  oldTet := threeOld
  oldTet_injective := by decide
  newTet := threeNew
  newTet_injective := fun _ _ h => h
  keep := threeKeep
  oldOrder := threeOldOrder
  sign_oldOrder := by decide
  newOrder := threeNewOrder
  sign_newOrder := by decide
  glue_old := by decide +kernel
  glue_new := by decide +kernel
  glue_outer := by
    have key : ∀ x : Bool × Fin 4, x.2 ≠ 0 →
        figureEightThree.neighbourSide (afterExchange x).1.1 (afterExchange x).1.2 =
            (afterExchange (figureEight.neighbourSide x.1 x.2)).1 ∧
          figureEightThree.gluingPerm (afterExchange x).1.1 (afterExchange x).1.2 =
            (afterExchange (figureEight.neighbourSide x.1 x.2)).2 *
              figureEight.gluingPerm x.1 x.2 * (afterExchange x).2⁻¹ := by
      decide +kernel
    intro x x' φ hx y' ψ hy
    obtain ⟨hx0, hx'⟩ := afterExchange_eq hx
    obtain ⟨-, hy'⟩ := afterExchange_eq hy
    have h := key x hx0
    rw [← hx', ← hy'] at h
    exact h
  ideal_keep _ _ := Iff.rfl
  ideal_bipyramid _ _ _ _ _ := Iff.rfl

/-- The exchange puts in one tetrahedron more than it takes out. -/
theorem card_tet_exchange {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (e : TwoThreeMove T T') :
    Fintype.card T'.Tet = Fintype.card T.Tet + 1 := by
  classical
  have h := Fintype.card_congr
    ((Equiv.ofInjective _ e.oldTet_injective).sumCongr (Equiv.refl _) |>.trans
      (Equiv.sumCompl fun t => t ∈ Set.range e.oldTet))
  have h' := Fintype.card_congr
    ((Equiv.ofInjective _ e.newTet_injective).sumCongr e.keep |>.trans
      (Equiv.sumCompl fun t => t ∈ Set.range e.newTet))
  simp only [Fintype.card_sum, Fintype.card_fin] at h h'
  omega

/-- No move from the two tetrahedra of the figure-eight knot to two. -/
theorem isEmpty_twoThreeMove_figureEight : IsEmpty (TwoThreeMove figureEight figureEight) :=
  ⟨fun m => absurd (card_tet_exchange m) (by decide)⟩

/-- A side of `T₄` or `T₀` and the side with the same vertices of a new tetrahedron are oriented in
the same way. -/
theorem sign_outer {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (e : TwoThreeMove T T') (j : Fin 2)
    (k : Fin 3) (a a' : Fin 4) (φ : Perm (Fin 4)) (h : e.oldLabel j a = missedNew k)
    (h' : e.newLabel k a' = missedOld j) (ha : φ a = a')
    (hv : ∀ v, v ≠ a → e.newLabel k (φ v) = e.oldLabel j v) : Perm.sign φ = 1 := by
  have key : ∀ (j : Fin 2) (k : Fin 3) (p p' : Perm (Fin 4)), Perm.sign p = 1 →
      Perm.sign p' = (if k = 1 then -1 else 1) → ∀ φ : Perm (Fin 4), ∀ a,
      (missedOld j).succAbove (p a) = missedNew k →
      (missedNew k).succAbove (p' (φ a)) = missedOld j →
      (∀ v, v ≠ a → (missedNew k).succAbove (p' (φ v)) = (missedOld j).succAbove (p v)) →
      Perm.sign φ = 1 := by
    intro j k p p' hp hp' φ a h h' hv
    have e : ∀ v, (missedNew k).succAbove ((p' * φ * p⁻¹ : Perm (Fin 4)) v) =
        if (missedOld j).succAbove v = missedNew k then missedOld j
          else (missedOld j).succAbove v := by
      intro v
      obtain ⟨u, rfl⟩ := p.surjective v
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
      split_ifs with hu
      · have : u = a := p.injective (Fin.succAbove_right_injective (hu.trans h.symm))
        rw [this]
        exact h'
      · exact hv u fun e => hu (e ▸ h)
    have hs : ∀ (j : Fin 2) (k : Fin 3) (q : Perm (Fin 4)),
        (∀ v, (missedNew k).succAbove (q v) =
          if (missedOld j).succAbove v = missedNew k then missedOld j
            else (missedOld j).succAbove v) →
        Perm.sign q = (if k = 1 then -1 else 1) := by
      decide +kernel
    have := hs j k _ e
    rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, hp, hp', mul_one] at this
    exact mul_left_cancel (this.trans (mul_one _).symm)
  exact key j k _ _ (e.sign_oldOrder j) (e.sign_newOrder k) φ a h (ha ▸ h') hv

/-- A 2–3 move is made on the figure-eight triangulation. -/
theorem nonempty_twoThreeMove : Nonempty (TwoThreeMove figureEight figureEightThree) :=
  ⟨threeMove⟩

/-- A tetrahedron glued only to itself is none of the three. -/
theorem isEmpty_twoThreeMove_unbalanced : IsEmpty (TwoThreeMove figureEight unbalanced) := by
  refine ⟨fun m => ?_⟩
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.1 m.newTet_injective) (0 : Fin 3)
  obtain ⟨l, hl⟩ : ∃ l, k ≠ l := exists_ne k |>.imp fun _ h => h.symm
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (missedNew_injective.ne hl.symm)
  obtain ⟨a, rfl⟩ := (m.newOrder k).surjective a
  have h := (m.glue_new k l hl a ha).1
  rw [hk] at h
  have h0 : ∀ b, (unbalanced.neighbourSide 0 b).1 = (0 : Fin 3) := by decide +kernel
  rw [h0] at h
  exact hl (m.newTet_injective (hk.trans h))

/-- A 2–3 move between gluings keeps ideal triangulations ideal. -/
theorem ideal_of_twoThreeMove {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')
    (h : ∀ t a, T.ideal t a) (t : T'.Tet) (a : Fin 4) : T'.ideal t a := by
  by_cases ht : t ∈ Set.range m.newTet
  · obtain ⟨k, rfl⟩ := ht
    obtain ⟨j, hj⟩ : ∃ j, m.newLabel k a ≠ missedOld j :=
      (show ∀ v : Fin 5, ∃ j, v ≠ missedOld j by decide) _
    exact (m.ideal_bipyramid j _ k a (m.oldLabel_oldVertex hj).symm).2 (h _ _)
  · obtain ⟨s, hs⟩ := m.keep.surjective ⟨t, ht⟩
    obtain rfl : (m.keep s).1 = t := congrArg Subtype.val hs
    exact (m.ideal_keep s a).2 (h _ _)

/-- A 2–3 move adds one edge. -/
theorem card_edge_twoThreeMove {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T') :
    Fintype.card T'.Edge = Fintype.card T.Edge + 1 := by
  classical
  obtain ⟨E, -⟩ := m.exists_edgeEquiv
  rw [← Fintype.card_congr E, Fintype.card_option]

/-- Three tetrahedra glued otherwise do not come from a 2–3 move. -/
theorem isEmpty_twoThreeMove_models :
    IsEmpty (TwoThreeMove figureEight misgluedThree) ∧
      IsEmpty (TwoThreeMove figureEight twistedThree) ∧
        IsEmpty (TwoThreeMove figureEight slippedThree) := by
  refine ⟨⟨fun m => ?_⟩, ⟨fun m => ?_⟩, ⟨fun m => ?_⟩⟩ <;>
  · have h := card_edge_twoThreeMove m
    rw [card_edges_figureEight] at h
    first
    | rw [Fintype.card_congr misgluedThreeEdgeEquiv] at h; exact absurd h (by decide)
    | rw [Fintype.card_congr twistedThreeEdgeEquiv] at h; exact absurd h (by decide)
    | rw [Fintype.card_congr slippedThreeEdgeEquiv] at h; exact absurd h (by decide)

/-! ### Induced curves -/

/-- Being induced, for the move on the figure-eight triangulation. -/
theorem isInduced_iff (γ : figureEight.NormalMulticurve) (γ' : figureEightThree.NormalMulticurve) :
    threeMove.IsInduced γ γ' ↔
    (∀ (j : Fin 2) (k : Fin 3) (a b : Fin 4) (φ π : Perm (Fin 4)),
      threeOldLabel j a = missedNew k → threeNewLabel k b = missedOld j →
      φ a = b → (∀ v, v ≠ a → threeNewLabel k (φ v) = threeOldLabel j v) →
      Perm.sign π = 1 → π 1 = a →
        sideCrossings γ'.arcs k (φ * π) = sideCrossings γ.arcs (threeOld j) π) ∧
    (∀ j k a c a' c', IsPole (threeOldLabel j a) → ¬IsPole (threeOldLabel j c) →
      threeNewLabel k a' = threeOldLabel j a →
      threeNewLabel k c' = threeOldLabel j c →
        γ'.arcs k a' c' = γ.arcs (threeOld j) a c) ∧
    (∀ (k : Fin 3) a' c', a' ≠ c' → IsPole (threeNewLabel k a') →
      IsPole (threeNewLabel k c') → γ'.arcs k a' c' = []) ∧
    ∀ (k : Fin 3) a c b d a' c', a' ≠ c' → ¬IsPole (threeNewLabel k a') →
      ¬IsPole (threeNewLabel k c') →
      threeOldLabel 0 a = threeNewLabel k a' →
      threeOldLabel 0 c = threeNewLabel k c' →
      threeOldLabel 1 b = threeNewLabel k a' →
      threeOldLabel 1 d = threeNewLabel k c' →
        γ'.arcs k a' c' = (γ.arcs false a c).take
          (min (γ.arcs false a c).length (γ.arcs true b d).length) := by
  constructor
  · rintro ⟨-, h₁, h₂, h₃, h₄⟩
    exact ⟨fun j k a b φ π h h' hb hv hπ hπ1 =>
      h₁ (threeOld j, a) (k, b) φ (Or.inr ⟨j, k, rfl, h, rfl, h', hb, hv⟩) π hπ hπ1,
      h₂, h₃, h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨fun t => ?_, fun x x' φ hx π hπ hπ1 => ?_, h₂, h₃, h₄⟩
    · cases ht : t.1
      · exact absurd ⟨0, ht.symm⟩ t.2
      · exact absurd ⟨1, ht.symm⟩ t.2
    · obtain ⟨j, k, e, h, e', h', hb, hv⟩ := sideCorr_threeExchange x x' φ hx
      obtain ⟨t, a⟩ := x
      obtain ⟨t', b⟩ := x'
      subst e e'
      exact h₁ j t' a b φ π h h' hb hv hπ hπ1

instance decidableIsPole (v : Fin 5) : Decidable (IsPole v) :=
  inferInstanceAs (Decidable (v = 0 ∨ v = 4))

/-- The meridian and the longitude after the move. -/
theorem isInduced_examples :
    threeMove.IsInduced meridian meridianThree ∧ threeMove.IsInduced longitude longitudeThree := by
  refine ⟨(isInduced_iff _ _).2 ?_, (isInduced_iff _ _).2 ?_⟩ <;>
  · unfold sideCrossings
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A circle around the new vertex at a pole is not induced. -/
theorem not_isInduced_circle : ¬threeMove.IsInduced meridian meridianThreeCircle := by
  intro h
  exact absurd (((isInduced_iff _ _).1 h).2.2.1) (by decide +kernel)

/-- The longitude after the move is not induced by the meridian, nor the meridian by the
longitude. -/
theorem not_isInduced_swapped :
    ¬threeMove.IsInduced meridian longitudeThree ∧ ¬threeMove.IsInduced longitude meridianThree :=
  ⟨fun h => absurd ((isInduced_iff _ _).1 h).2.1 (by decide +kernel),
    fun h => absurd ((isInduced_iff _ _).1 h).2.1 (by decide +kernel)⟩

/-- Every multicurve induces exactly one. -/
theorem existsUnique_isInduced {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (e : TwoThreeMove T T')
    (γ : T.NormalMulticurve) (h : ∀ f, Perm.sign (T'.perm f) = -1) :
    ∃! γ', e.IsInduced γ γ' :=
  ⟨e.induced γ h, e.isInduced_induced γ h, fun _ hγ => hγ.eq (e.isInduced_induced γ h)⟩

/-- The turning numbers of the induced multicurve satisfy the linear relations that the proof of
the invariance takes from the pictures, and outside the bipyramid they are those of the given
one. -/
theorem turningNumber_isInduced {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (e : TwoThreeMove T T')
    {γ : T.NormalMulticurve} {γ' : T'.NormalMulticurve} (h : e.IsInduced γ γ') :
    ThreeDIndex.Moves.BipyramidRelation
        (fun i c => γ.turningNumber (e.oldTet i.rev) (e.oldCoord i c))
        (fun k c => γ'.turningNumber (e.newTet k) (e.newCoord k c)) ∧
      ∀ t, γ'.turningNumber (e.keep t).1 = γ.turningNumber t.1 :=
  ⟨e.bipyramidRelation_turningNumber γ h, e.turningNumber_keep γ h⟩

/-- Multicurves of one peripheral class induce multicurves of one class. -/
theorem homologyClass_isInduced {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (e : TwoThreeMove T T')
    {γ₁ γ₂ : T.NormalMulticurve} {γ₁' γ₂' : T'.NormalMulticurve}
    (h₁ : e.IsInduced γ₁ γ₁') (h₂ : e.IsInduced γ₂ γ₂')
    (hx : γ₁.homologyClass = γ₂.homologyClass) : γ₁'.homologyClass = γ₂'.homologyClass :=
  h₁.homologyClass_eq h₂ hx

/-- A multicurve that avoids the move is a multicurve of both triangulations, and as such it is
the induced one. -/
theorem existsUnique_of_avoids {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (e : TwoThreeMove T T')
    {γ : T.NormalMulticurve} (ha : e.Avoids γ) (h : ∀ f, Perm.sign (T'.perm f) = -1) :
    ∃! γ' : T'.NormalMulticurve, (∀ t a c, γ'.arcs (e.keep t).1 a c = γ.arcs t.1 a c) ∧
      (∀ k a c, γ'.arcs (e.newTet k) a c = []) ∧ e.IsInduced γ γ' := by
  have hnew : ∀ k a c, (e.induced γ h).arcs (e.newTet k) a c = [] := fun k a c => by
    show e.inducedArcs γ (e.newTet k) a c = []
    rcases eq_or_ne a c with rfl | hac
    · exact e.inducedArcs_self γ _ a
    have hold : ∀ j v w, e.oldArcs γ j v w = [] := fun j v w => ha j _ _
    rw [e.inducedArcs_newTet γ k hac, TwoThreeMove.newArcs]
    simp [hold, opposed]
  exact ⟨e.induced γ h,
    ⟨fun t a c => congrFun (congrFun (e.inducedArcs_keep γ t) a) c, hnew,
      e.isInduced_induced γ h⟩,
    fun _ hγ => hγ.2.2.eq (e.isInduced_induced γ h)⟩

/-- The empty multicurve avoids the move; a meridian and a circle that misses both polar triangles
do not. -/
theorem avoids_examples :
    threeMove.Avoids emptyCurve ∧ ¬threeMove.Avoids meridian ∧
      ¬threeMove.Avoids (vertexCircle 2) := by
  refine ⟨fun _ _ _ => rfl, fun h => ?_, fun h => ?_⟩
  · exact absurd (h 0 0 1) (by decide +kernel)
  · exact absurd h (by unfold TwoThreeMove.Avoids; decide +kernel)

/-! ### A move away from a curve -/

/-- The gluing maps of `figureEightFive`. -/
@[reducible] def figureEightFivePerm : Fin 10 → Perm (Fin 4) :=
  ![ofValues ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
    ofValues ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide),
    ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide),
    ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide),
    ofValues ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide),
    ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide),
    ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)]

/-- The sides of the faces of `figureEightFive`. -/
@[reducible] def figureEightFiveSide : Fin 10 × Bool ≃ Fin 5 × Fin 4 where
  toFun p := if p.2 then
      ![(4, 3), (3, 3), (1, 1), (1, 3), (4, 0), (3, 1), (2, 0), (3, 0), (4, 1), (4, 2)] p.1
    else ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (2, 3), (2, 1), (2, 2), (3, 2)] p.1
  invFun q := (![![(0, false), (1, false), (2, false), (3, false)],
    ![(4, false), (2, true), (5, false), (3, true)],
    ![(6, true), (7, false), (8, false), (6, false)],
    ![(7, true), (5, true), (9, false), (1, true)],
    ![(4, true), (8, true), (9, true), (0, true)]] : Fin 5 → Fin 4 → Fin 10 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- `figureEightFour` after the 2–3 move on its two last tetrahedra. -/
abbrev figureEightFive :
    GluedTetrahedra (GluedSpace figureEightFiveSide figureEightFivePerm fun _ _ => True) where
  Tet := Fin 5
  Face := Fin 10
  side := figureEightFiveSide
  perm := figureEightFivePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The first two tetrahedra are kept. -/
abbrev fiveKeep :
    {t : Fin 4 // t ∉ Set.range ![2, 3]} ≃ {t : Fin 5 // t ∉ Set.range ![2, 3, 4]} where
  toFun t := ⟨t.1.castSucc, by
    have key : ∀ t : Fin 4, (∀ i : Fin 2, (![2, 3] : Fin 2 → Fin 4) i ≠ t) →
        ∀ k : Fin 3, (![2, 3, 4] : Fin 3 → Fin 5) k ≠ t.castSucc := by decide
    rintro ⟨k, hk⟩
    exact key t.1 (fun i hi => t.2 ⟨i, hi⟩) k hk⟩
  invFun t := ⟨if t.1 = 0 then 0 else 1, by
    rintro ⟨i, hi⟩
    have key : ∀ (i : Fin 2) (t : Fin 5),
        (![2, 3] : Fin 2 → Fin 4) i ≠ if t = 0 then 0 else 1 := by decide
    exact key i t.1 hi⟩
  left_inv t := Subtype.ext <| by
    have key : ∀ t : Fin 4, (∀ i : Fin 2, (![2, 3] : Fin 2 → Fin 4) i ≠ t) →
        (if t.castSucc = 0 then 0 else 1) = t := by decide
    exact key t.1 fun i hi => t.2 ⟨i, hi⟩
  right_inv t := Subtype.ext <| by
    have key : ∀ t : Fin 5, (∀ k : Fin 3, (![2, 3, 4] : Fin 3 → Fin 5) k ≠ t) →
        (if t = 0 then (0 : Fin 4) else 1).castSucc = t := by decide
    exact key t.1 fun k hk => t.2 ⟨k, hk⟩

/-- The side and the map of vertices after the move at a side away from the triangle inside. -/
@[reducible] def afterFive (x : Fin 4 × Fin 4) : (Fin 5 × Fin 4) × Perm (Fin 4) :=
  if x.1 = 2 then ![((0, 0), 1), ((2, 3), ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
      ((3, 3), ofValues ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)),
      ((4, 3), 1)] x.2
  else if x.1 = 3 then ![((2, 0), ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
      ((0, 0), 1),
      ((3, 1), ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
      ((4, 0), ofValues ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide))] x.2
  else ((x.1.castSucc, x.2), 1)

/-- The orders of the vertices of the two tetrahedra. -/
abbrev fiveOldOrder : Fin 2 → Perm (Fin 4) :=
  ![1, ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)]

/-- A side with a corresponding one is away from the inner triangle and determines it. -/
theorem afterFive_eq {x : Fin 4 × Fin 4} {x' : Fin 5 × Fin 4} {φ : Perm (Fin 4)}
    (h : SidesCorrespond (T := figureEightFour) (T' := figureEightFive) ![2, 3] ![2, 3, 4]
      fiveKeep fiveOldOrder threeNewOrder x x' φ) :
    x ≠ (2, 0) ∧ x ≠ (3, 1) ∧ (x', φ) = afterFive x := by
  obtain ⟨ht, rfl, rfl⟩ | ⟨j, k, hj, hl, hk, hl', ha, hv⟩ := h
  · have key : ∀ (t a : Fin 4), (∀ i : Fin 2, (![2, 3] : Fin 2 → Fin 4) i ≠ t) →
        ((t, a) ≠ (2, 0) ∧ (t, a) ≠ (3, 1) ∧
          ((t.castSucc, a), (1 : Perm (Fin 4))) = afterFive (t, a)) := by
      decide +kernel
    exact key x.1 x.2 fun i hi => ht ⟨i, hi⟩
  · obtain ⟨t, a⟩ := x
    obtain ⟨t', b⟩ := x'
    subst hj hk
    have key : ∀ (j : Fin 2) (k : Fin 3) (a b : Fin 4) (φ : Perm (Fin 4)),
        (missedOld j).succAbove (fiveOldOrder j a) = missedNew k →
        (missedNew k).succAbove (threeNewOrder k b) = missedOld j → φ a = b →
        (∀ v, v ≠ a → (missedNew k).succAbove (threeNewOrder k (φ v)) =
          (missedOld j).succAbove (fiveOldOrder j v)) →
        (((![2, 3] : Fin 2 → Fin 4) j, a) ≠ (2, 0) ∧ ((![2, 3] : Fin 2 → Fin 4) j, a) ≠ (3, 1) ∧
          (((![2, 3, 4] : Fin 3 → Fin 5) k, b), φ) = afterFive ((![2, 3] : Fin 2 → Fin 4) j, a)) := by
      decide +kernel
    exact key j k a b φ hl hl' ha hv

/-- A 2–3 move on the two tetrahedra that a 0–2 move has put in. -/
abbrev fiveMove : TwoThreeMove figureEightFour figureEightFive where
  oldTet := ![2, 3]
  oldTet_injective := by decide
  newTet := ![2, 3, 4]
  newTet_injective := by decide
  keep := fiveKeep
  oldOrder := fiveOldOrder
  sign_oldOrder := by decide
  newOrder := threeNewOrder
  sign_newOrder := by decide
  ideal_keep _ _ := Iff.rfl
  ideal_bipyramid _ _ _ _ _ := Iff.rfl
  glue_old := by decide +kernel
  glue_new := by decide +kernel
  glue_outer := by
    have key : ∀ x : Fin 4 × Fin 4, x ≠ (2, 0) → x ≠ (3, 1) →
        figureEightFive.neighbourSide (afterFive x).1.1 (afterFive x).1.2 =
            (afterFive (figureEightFour.neighbourSide x.1 x.2)).1 ∧
          figureEightFive.gluingPerm (afterFive x).1.1 (afterFive x).1.2 =
            (afterFive (figureEightFour.neighbourSide x.1 x.2)).2 *
              figureEightFour.gluingPerm x.1 x.2 * (afterFive x).2⁻¹ := by
      decide +kernel
    intro x x' φ hx y' ψ hy
    obtain ⟨hx2, hx3, hx'⟩ := afterFive_eq hx
    obtain ⟨-, -, hy'⟩ := afterFive_eq hy
    have h := key x hx2 hx3
    rw [← hx', ← hy'] at h
    exact h

/-- A meridian that misses the two tetrahedra of the move avoids it, and it has arcs. -/
theorem avoids_meridianFour :
    fiveMove.Avoids meridianFour ∧ meridianFour.arcs (0 : Fin 4) 0 1 = [true] := by
  unfold TwoThreeMove.Avoids
  decide +kernel

/-- The circle around an end of an edge that meets the second tetrahedron of the move and not the
first. -/
abbrev circleFour : figureEightFour.NormalMulticurve where
  arcs t a c := if a ≠ c ∧ fourVertexNumber (t, a, c) = 4 then [true] else []
  arcs_self := by decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- Both tetrahedra are to be avoided: that circle, with no arc in the first, does not avoid the
move. -/
theorem not_avoids_circleFour :
    (∀ a c, circleFour.arcs (fiveMove.oldTet 0) a c = []) ∧ ¬fiveMove.Avoids circleFour := by
  unfold TwoThreeMove.Avoids
  decide +kernel

/-! ### The 0–2 move -/

/-- The 0–2 move on two faces of the figure-eight triangulation with a common edge. -/
abbrev fourMove : ZeroTwoMove figureEight figureEightFour where
  pillow := ![2, 3]
  pillow_injective := by decide
  keep :=
    { toFun := fun t => if t then ⟨1, by rintro ⟨i, hi⟩; revert hi i; decide⟩
        else ⟨0, by rintro ⟨i, hi⟩; revert hi i; decide⟩
      invFun := fun t => decide (t.1 = (1 : Fin 4))
      left_inv := fun t => by cases t <;> rfl
      right_inv := fun t => by
        obtain ⟨t, ht⟩ := t
        apply Subtype.ext
        match t, ht with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, ht => exact absurd ⟨0, rfl⟩ ht
        | 3, ht => exact absurd ⟨1, rfl⟩ ht }
  label := ![1, swap 0 1]
  outerSide := ![(false, 0), (false, 1)]
  outerMap := ![ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)]
  outerMap_apex := by decide
  faces_ne := by decide +kernel
  common_ends := figureEightVertexEquiv.injective (by decide +kernel)
  split := by
    have h : ∀ e : figureEightFour.Edge ≃ Fin 4,
        e (figureEightFour.edge 2 (leadingEdge 1)) ≠
          e (figureEightFour.edge 3 (leadingEdge (swap 0 1))) →
        figureEightFour.edge 2 (leadingEdge 1) ≠
          figureEightFour.edge 3 (leadingEdge (swap 0 1)) := fun e h h' => h (h' ▸ rfl)
    exact h figureEightFourEdgeEquiv (by decide +kernel)
  glue_inner := by decide +kernel
  glue_first := by decide +kernel
  glue_second := by decide +kernel
  glue_keep := by decide +kernel
  ideal_keep _ _ := Iff.rfl

/-- A 0–2 move is made on the figure-eight triangulation. -/
theorem nonempty_zeroTwoMove : Nonempty (ZeroTwoMove figureEight figureEightFour) :=
  ⟨fourMove⟩

/-- A 0–2 move adds two tetrahedra. -/
theorem card_tet_zeroTwoMove {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T') :
    Fintype.card T'.Tet = Fintype.card T.Tet + 2 := by
  classical
  have h := Fintype.card_congr
    ((Equiv.ofInjective _ m.pillow_injective).sumCongr m.keep |>.trans
      (Equiv.sumCompl fun t => t ∈ Set.range m.pillow))
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- There is no 0–2 move to three tetrahedra. -/
theorem isEmpty_zeroTwoMove_three : IsEmpty (ZeroTwoMove figureEight figureEightThree) :=
  ⟨fun m => absurd (card_tet_zeroTwoMove m) (by decide)⟩

/-- A 0–2 move keeps the ideal vertices of the old tetrahedra, also those of an ideal
triangulation. -/
theorem ideal_of_zeroTwoMove {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')
    (h : ∀ t a, T.ideal t a) (t : T.Tet) (a : Fin 4) : T'.ideal (m.keep t).1 a :=
  (m.ideal_keep t a).2 (h t a)

/-- A 0–2 move merges no two ends of edges: the halves of the common edge have their ends where it
had them. -/
theorem eq_of_vertexAt_keep_eq {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T') (t s : T.Tet)
    (a c b d : Fin 4) (hac : a ≠ c) (hbd : b ≠ d)
    (h : T'.vertexAt ⟨((m.keep t).1, a, c), hac⟩ = T'.vertexAt ⟨((m.keep s).1, b, d), hbd⟩) :
    T.vertexAt ⟨(t, a, c), hac⟩ = T.vertexAt ⟨(s, b, d), hbd⟩ := by
  obtain ⟨q, hq, -⟩ := m.exists_pullVertex
  have e := congrArg q h
  rw [hq, hq] at e
  exact Option.some.inj e

/-- A 0–2 move adds two edges: the new one and a second half of the common edge. -/
theorem card_edge_zeroTwoMove {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T') :
    Fintype.card T'.Edge = Fintype.card T.Edge + 2 := by
  classical
  obtain ⟨E, -⟩ := m.exists_edgeEquiv
  rw [← Fintype.card_congr E, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card T.Edge := Fintype.card_pos_iff.2 ⟨m.splitEdge⟩
  omega

/-- Four tetrahedra glued otherwise do not come from a 0–2 move. -/
theorem isEmpty_zeroTwoMove_models :
    IsEmpty (ZeroTwoMove figureEight unsplitFour) ∧
      IsEmpty (ZeroTwoMove figureEight slippedFour) := by
  refine ⟨⟨fun m => ?_⟩, ⟨fun m => ?_⟩⟩ <;>
  · have h := card_edge_zeroTwoMove m
    rw [card_edges_figureEight] at h
    first
    | rw [Fintype.card_congr unsplitFourEdgeEquiv] at h; exact absurd h (by decide)
    | rw [Fintype.card_congr slippedFourEdgeEquiv] at h; exact absurd h (by decide)

/-- The move carries the meridian to the meridian. -/
theorem identifies_meridian :
    fourMove.Identifies meridian.homologyClass meridianFour.homologyClass := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  unfold sideFlux NormalMulticurve.cornerTurning signedCount
  decide +kernel

/-- The correspondence is one to one and onto: every class has exactly one partner on either
side. -/
theorem existsUnique_identifies {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')
    (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal) :
    (∀ x, ∃! x', m.Identifies x x') ∧ ∀ x', ∃! x, m.Identifies x x' :=
  m.existsUnique_identifies hT hT'

/-- It is additive. -/
theorem identifies_add {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')
    {x y : T.PeripheralHomology} {x' y' : T'.PeripheralHomology} (h : m.Identifies x x')
    (h' : m.Identifies y y') : m.Identifies (x + y) (x' + y') := by
  obtain ⟨φ, φ', rfl, rfl, hφ⟩ := h
  obtain ⟨ψ, ψ', rfl, rfl, hψ⟩ := h'
  exact ⟨φ + ψ, φ' + ψ', QuotientAddGroup.mk_add _ _ _, QuotientAddGroup.mk_add _ _ _,
    fun t a b => by simp [hφ, hψ]⟩

/-- Only the zero class corresponds to zero. -/
theorem eq_zero_of_identifies {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')
    (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal) (x : T.PeripheralHomology)
    (h : m.Identifies x 0) : x = 0 :=
  ((m.existsUnique_identifies hT hT').2 0).unique h ⟨0, 0, rfl, rfl, fun _ _ _ => rfl⟩

end TuraevViro.GluedTetrahedra.MovesSanity

end
