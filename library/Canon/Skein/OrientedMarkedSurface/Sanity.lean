/-
Tests for marked surfaces with the marked points up to isotopy.
-/
import Canon.Skein.OrientedMarkedSurface
import Canon.Geometry.Manifold.PuncturedBoundary
import Canon.Skein.ConnectedMarkedSurface.Sanity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for marked surfaces with the marked points up to isotopy

* Link with `Skein.ConnectedMarkedSurface`: every marked surface comes from a chosen set of
  marked points on a compact surface, and two choices give the same marked surface exactly when they have the same
  orientation and isotopic sets.
* Invariants: isotopic marked sets have the same number of points.
* Examples: the closed disc with the one marked point `(1, 0)` is the disc with the one marked
  point `(-1, 0)`, by a rotation; with no marked point and with one marked point it is two
  different marked surfaces.
* Non-examples: the half-plane, two disjoint discs, the empty surface.
* The punctured boundary of a representative and its marked points make up the boundary.
-/

namespace OrientedMarkedSurfaceSanity

open Set
open scoped Manifold ContDiff

noncomputable section

section General

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- Every marked surface has a representative with chosen marked points. -/
theorem exists_ofRepresentative_eq (S : OrientedMarkedSurface F) :
    ∃ (B : Set F) (T : Skein.ConnectedMarkedSurface F B),
      @OrientedMarkedSurface.ofRepresentative _ _ _ _ _ _ S.compact B T = S := by
  obtain ⟨o, q, hc, hk⟩ := S
  induction q using Quotient.inductionOn with
  | h B => exact ⟨B.1, ⟨⟨o, B.2.1, B.2.2⟩, hc⟩, rfl⟩

/-- Two representatives give one marked surface exactly when they have the same orientation and
their sets of marked points are isotopic. -/
theorem ofRepresentative_eq_iff [CompactSpace F] {B B' : Set F}
    (T : Skein.ConnectedMarkedSurface F B) (T' : Skein.ConnectedMarkedSurface F B') :
    OrientedMarkedSurface.ofRepresentative T = OrientedMarkedSurface.ofRepresentative T' ↔
      T.orientation = T'.orientation ∧ Skein.AmbientIsotopic (𝓡∂ 2) B B' := by
  unfold OrientedMarkedSurface.ofRepresentative
  rw [OrientedMarkedSurface.mk.injEq, Quotient.eq]
  rfl

omit [T2Space F] [SecondCountableTopology F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Sets of boundary points that are one element of `markedPoints` have the same number of
points. -/
theorem markedPoints_ncard_eq (B B' : {B : Set F // B.Finite ∧ B ⊆ (𝓡∂ 2).boundary F})
    (h : (Quotient.mk _ B : OrientedMarkedSurface.markedPoints F) = Quotient.mk _ B') :
    B.1.ncard = B'.1.ncard := by
  obtain ⟨Φ, h1, -, -, hB⟩ := Quotient.exact h
  rw [← hB]
  refine (ncard_image_of_injective B.1 fun x y hxy => ?_).symm
  exact congrArg Prod.snd
    (Φ.injective (Prod.ext ((h1 (1, x)).trans (h1 (1, y)).symm) hxy))

/-- Isotopic sets of marked points have the same number of points. -/
theorem ncard_eq_of_eq [CompactSpace F] {B B' : Set F} (T : Skein.ConnectedMarkedSurface F B)
    (T' : Skein.ConnectedMarkedSurface F B')
    (h : OrientedMarkedSurface.ofRepresentative T = OrientedMarkedSurface.ofRepresentative T') :
    B.ncard = B'.ncard := by
  exact markedPoints_ncard_eq ⟨B, T.finite, T.subset_boundary⟩ ⟨B', T'.finite, T'.subset_boundary⟩
    (Quotient.sound ((ofRepresentative_eq_iff T T').1 h).2)

/-- The surface of a marked surface is compact and connected, and its representatives mark
finitely many points of the boundary. -/
theorem compact_connected_finite (S : OrientedMarkedSurface F) :
    CompactSpace F ∧ ConnectedSpace F ∧
      ∃ B : Set F, B.Finite ∧ B ⊆ (𝓡∂ 2).boundary F ∧
        Nonempty (Skein.ConnectedMarkedSurface F B) := by
  obtain ⟨B, T, -⟩ := exists_ofRepresentative_eq S
  exact ⟨S.compact, S.connected, B, T.finite, T.subset_boundary, ⟨T⟩⟩

/-- **Non-example.**  The empty surface is not connected and carries no structure of marked
surface. -/
theorem isEmpty_of_isEmpty_surface :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [IsEmpty M],
      IsEmpty (OrientedMarkedSurface M) := by
  intro M _ _ _ _ _ _
  exact ⟨fun S => not_isEmpty_of_nonempty M (h := S.connected.toNonempty) ‹_›⟩

end General

section Disc

/-- The rotation of the plane by the angle `θ`. -/
def turn (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]

theorem norm_turn (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖turn θ v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  congr 1
  simp only [turn, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq θ

theorem turn_neg_turn (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : turn (-θ) (turn θ v) = v := by
  ext i
  fin_cases i
  · simp only [turn, Real.cos_neg, Real.sin_neg, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination v 0 * Real.cos_sq_add_sin_sq θ
  · simp only [turn, Real.cos_neg, Real.sin_neg, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination v 1 * Real.cos_sq_add_sin_sq θ

theorem contDiff_turn (c : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => turn (c * p.1) p.2 := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => c * p.1 := by fun_prop
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  all_goals
    simp only [turn, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact ((ha.cos).mul (by fun_prop)).sub
      ((ha.sin).mul (by fun_prop))
  · exact ((ha.sin).mul (by fun_prop)).add
      ((ha.cos).mul (by fun_prop))

/-- The rotation of the closed disc by the angle `c t` at the time `t`. -/
def discTurn (c : ℝ) (p : ℝ × Manifold.ClosedBall 2) : ℝ × Manifold.ClosedBall 2 :=
  (p.1, Manifold.ClosedBall.mk (turn (c * p.1) p.2.val)
    ((norm_turn _ _).trans_le (Manifold.ClosedBall.norm_val_le p.2)))

theorem contMDiff_discTurn (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ (discTurn c) :=
  contMDiff_fst.prodMk (Manifold.ClosedBall.contMDiff_mk
    ((contDiff_turn c).comp_contMDiff
      (contMDiff_fst.prodMk_space (Manifold.ClosedBall.contMDiff_val.comp contMDiff_snd)))
    fun p => (norm_turn _ _).trans_le (Manifold.ClosedBall.norm_val_le p.2))

theorem discTurn_neg_discTurn (c : ℝ) (p : ℝ × Manifold.ClosedBall 2) :
    discTurn (-c) (discTurn c p) = p := by
  refine Prod.ext rfl (Manifold.ClosedBall.ext ?_)
  simp only [discTurn, Manifold.ClosedBall.val_mk, neg_mul]
  exact turn_neg_turn _ _

/-- The rotations form an isotopy of the disc. -/
def discRotation (c : ℝ) : (ℝ × Manifold.ClosedBall 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2),
    𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × Manifold.ClosedBall 2) where
  toFun := discTurn c
  invFun := discTurn (-c)
  left_inv := discTurn_neg_discTurn c
  right_inv p := by simpa using discTurn_neg_discTurn (-c) p
  contMDiff_toFun := contMDiff_discTurn c
  contMDiff_invFun := contMDiff_discTurn (-c)

theorem coe_discRotation (c : ℝ) : ⇑(discRotation c) = discTurn c := rfl

theorem norm_pm (s : ℝ) (hs : |s| = 1) : ‖(!₂[s, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [hs]

/-- The boundary point `(s, 0)` of the disc, for `s = ±1`. -/
def side (s : ℝ) (hs : |s| = 1) : Manifold.ClosedBall 2 :=
  Manifold.ClosedBall.mk !₂[s, 0] (norm_pm s hs).le

/-- Turning by a half turn carries `(1, 0)` to `(-1, 0)`. -/
theorem ambientIsotopic_sides :
    Skein.AmbientIsotopic (𝓡∂ 2) {side 1 abs_one} {side (-1) (by simp)} := by
  refine ⟨discRotation Real.pi, fun p => rfl, fun x => ?_,
    ⟨univ, isCompact_univ, fun t x hx => absurd (mem_univ x) hx⟩, ?_⟩
  · refine Prod.ext rfl (Manifold.ClosedBall.ext ?_)
    ext i
    fin_cases i <;> simp [coe_discRotation, discTurn, turn]
  · rw [image_singleton, singleton_eq_singleton_iff]
    refine Manifold.ClosedBall.ext ?_
    ext i
    fin_cases i <;> simp [coe_discRotation, discTurn, turn, side]

/-- Each of the two boundary points `(±1, 0)` alone marks the disc, for either orientation. -/
def markedDisc (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) (s : ℝ) (hs : |s| = 1) :
    Skein.ConnectedMarkedSurface (Manifold.ClosedBall 2) {side s hs} where
  orientation := o
  finite := finite_singleton _
  subset_boundary := by
    rw [singleton_subset_iff, Manifold.ClosedBall.boundary_eq]
    exact norm_pm s hs
  connected := inferInstance

/-- **Example.**  The disc marked at `(1, 0)` and the disc marked at `(-1, 0)` are one marked
surface, though the marked points differ. -/
theorem markedDisc_eq (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) :
    OrientedMarkedSurface.ofRepresentative (markedDisc o 1 abs_one) =
        OrientedMarkedSurface.ofRepresentative (markedDisc o (-1) (by simp)) ∧
      side 1 abs_one ≠ side (-1) (by simp) := by
  refine ⟨(ofRepresentative_eq_iff _ _).2 ⟨rfl, ambientIsotopic_sides⟩, fun h => ?_⟩
  have h0 := congrArg (fun x : Manifold.ClosedBall 2 => x.val 0) h
  simp [side] at h0
  norm_num at h0

/-- The disc has a marked surface structure with one marked point. -/
theorem nonempty_disc : Nonempty (OrientedMarkedSurface (Manifold.ClosedBall 2)) :=
  ⟨.ofRepresentative (markedDisc (Manifold.ClosedBall.orientation 2) 1 abs_one)⟩

/-- **Non-example.**  The disc without marked points and the disc with one marked point are
different marked surfaces. -/
theorem disc_empty_ne_one (T : Skein.ConnectedMarkedSurface (Manifold.ClosedBall 2) ∅) :
    OrientedMarkedSurface.ofRepresentative T ≠
      OrientedMarkedSurface.ofRepresentative (markedDisc T.orientation 1 abs_one) := fun h => by
  simpa using ncard_eq_of_eq T _ h

/-- **Non-example.**  Two disjoint discs carry no structure of marked surface. -/
theorem isEmpty_sum_disc :
    IsEmpty (OrientedMarkedSurface (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2)) :=
  ⟨fun S => Skein.MarkedSurfaceSanity.nonempty_sum_disc.2.2 S.connected⟩

end Disc

section HalfPlane

attribute [local instance] Skein.MarkedSurfaceSanity.t2Space_halfPlane
  Skein.MarkedSurfaceSanity.secondCountableTopology_halfPlane

/-- **Non-example.**  The closed half-plane, connected and orientable, is not compact and carries
no structure of marked surface. -/
theorem isEmpty_halfPlane : IsEmpty (OrientedMarkedSurface (EuclideanHalfSpace 2)) :=
  ⟨fun S => Skein.MarkedSurfaceSanity.connectedSpace_halfPlane_and_not_compactSpace.2 S.compact⟩

end HalfPlane

section PuncturedBoundary

/-- The punctured boundaries of two representatives: each with its marked points is the whole
boundary. -/
theorem puncturedBoundary_union {F : Type*} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (S : OrientedMarkedSurface F) :
    ∃ (B : Set F) (T : Skein.ConnectedMarkedSurface F B),
      @OrientedMarkedSurface.ofRepresentative _ _ _ _ _ _ S.compact B T = S ∧
        (𝓡∂ 2).puncturedBoundary F T.finite.toFinset ∪ B = (𝓡∂ 2).boundary F := by
  obtain ⟨B, T, h⟩ := exists_ofRepresentative_eq S
  refine ⟨B, T, h, ?_⟩
  simp only [ModelWithCorners.puncturedBoundary, Set.Finite.coe_toFinset]
  exact Set.sdiff_union_of_subset T.subset_boundary

end PuncturedBoundary

end

end OrientedMarkedSurfaceSanity
