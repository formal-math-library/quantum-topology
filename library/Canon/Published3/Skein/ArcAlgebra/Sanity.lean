import Canon.Lemmas.Cluster.Reordering
import Canon.Lemmas.Links3.Skein.RoundLoop
import Canon.Published3.Skein.ArcAlgebra
import Canon.Skein.Muller.LocalizedSkein.Sanity
import Canon.Skein.Muller.SurfaceClusterAlgebra.Sanity

/-!
# Tests for `Published3.arcAlgebra`

* Properties: the class of every simple arc belongs to the arc algebra, the class of a boundary arc
  is a unit of it, and it is the least subalgebra with these two properties.  Without marked points
  on the boundary there are no arcs and it consists of the scalars.
* Example: in the disc with three marked points the three sides are units of the arc algebra.
* Link: the image of the arc algebra of this disc in a skew field of fractions of the skein algebra
  contains the quantum cluster algebra of the disc.
* Example: in the half-plane with three marked points on its boundary line, the arc between
  neighbouring points is a unit of the arc algebra, and the arc past the third point belongs to it.
* Non-example: in the open half-plane without a point and without marked points, a loop around the
  hole does not belong to the arc algebra.
-/

namespace Published3.ArcAlgebraSanity

open Set Skein Skein.MullerSkein
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {P : Set S} (R : Type*) [CommRing R] (q : Rˣ)
  {T : MarkedTangle I P} {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}

/-- Property. The class of a simple arc belongs to the arc algebra. -/
theorem mk_mem_arcAlgebra (hT : IsQuantumBracelet.IsBandOver T γ η r) (h0 : γ 0 ∈ I.boundary S) :
    toLocalizedSkeinAlgebra o P R q (mk o P R q T) ∈ arcAlgebra o P R q :=
  Algebra.subset_adjoin ⟨T, γ, η, r, hT, h0, Or.inl rfl⟩

/-- Property. The class of a boundary arc is a unit of the arc algebra. -/
theorem isUnit_arcAlgebra (hT : IsQuantumBracelet.IsBandOver T γ η r) (h0 : γ 0 ∈ I.boundary S)
    (hb : IsBoundaryCurve I P γ) :
    IsUnit (⟨_, mk_mem_arcAlgebra o R q hT h0⟩ : arcAlgebra o P R q) := by
  obtain ⟨u, hu⟩ := MullerLocalizedSkeinSanity.isUnit_boundaryCurveClass o P R q
    ⟨T, γ, η, r, hT, hb, rfl⟩
  have h : ((u⁻¹ : (localizedSkeinAlgebra o P R q)ˣ) : localizedSkeinAlgebra o P R q) ∈
      arcAlgebra o P R q :=
    Algebra.subset_adjoin ⟨T, γ, η, r, hT, h0, Or.inr ⟨hb, by rw [← hu, Units.inv_mul]⟩⟩
  refine ⟨⟨⟨_, mk_mem_arcAlgebra o R q hT h0⟩, ⟨_, h⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change toLocalizedSkeinAlgebra o P R q (mk o P R q T) * _ = 1
    rw [← hu, Units.mul_inv]
  · change _ * toLocalizedSkeinAlgebra o P R q (mk o P R q T) = 1
    rw [← hu, Units.inv_mul]

/-- Property. The arc algebra is the least subalgebra which contains the classes of the simple arcs
and in which those of the boundary arcs are units. -/
theorem arcAlgebra_le (B : Subalgebra R (localizedSkeinAlgebra o P R q))
    (h : ∀ (T : MarkedTangle I P) γ η r, IsQuantumBracelet.IsBandOver T γ η r →
      γ 0 ∈ I.boundary S → ∃ hx : toLocalizedSkeinAlgebra o P R q (mk o P R q T) ∈ B,
        IsBoundaryCurve I P γ → IsUnit (⟨_, hx⟩ : B)) : arcAlgebra o P R q ≤ B := by
  refine Algebra.adjoin_le ?_
  rintro x ⟨T, γ, η, r, hT, h0, rfl | ⟨hb, hx⟩⟩
  · exact (h T γ η r hT h0).1
  · obtain ⟨hm, hu⟩ := h T γ η r hT h0
    obtain ⟨u, hu⟩ := hu hb
    have h1 : toLocalizedSkeinAlgebra o P R q (mk o P R q T) * ((u⁻¹ : Bˣ) : B) = 1 := by
      have := congrArg Subtype.val u.mul_inv
      rwa [hu] at this
    have h2 : x = ((u⁻¹ : Bˣ) : B) := by
      rw [← mul_one x, ← h1, ← mul_assoc, hx, one_mul]
    rw [h2]
    exact Subtype.property _

/-- Value. When no point of the boundary is marked, the arc algebra consists of the scalars. -/
theorem arcAlgebra_eq_bot (h : P ∩ I.boundary S = ∅) : arcAlgebra o P R q = ⊥ := by
  rw [arcAlgebra, ← Algebra.adjoin_empty]
  congr 1
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨T, γ, η, r, ⟨-, -, -, hb | hb⟩, h0, -⟩
  · have hi : I.IsInteriorPoint (γ 0) :=
      isInteriorPoint_prod_real_iff.1 (hb.1.1.2.2.2.2 0 0 0 (by norm_num))
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi h0
  · exact eq_empty_iff_forall_notMem.1 h _ ⟨(hb.2.1 0 0 (Or.inl rfl) 0 (by norm_num)).1, h0⟩

end General

section Disc

open Manifold Surface.MarkedDisc

/-- Example. In the disc with three marked points the three sides are units of the arc algebra. -/
theorem exists_side_arcAlgebra {R : Type*} [CommRing R] (q : Rˣ) (k : Fin 3) :
    ∃ h : toLocalizedSkeinAlgebra (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
        (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
          (Skein.MarkedDisc.arcTangleOpens k)) ∈
          arcAlgebra (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q,
      IsUnit (⟨_, h⟩ :
        arcAlgebra (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q) :=
  ⟨_, isUnit_arcAlgebra _ R q (η := fun t => 3 * t) (r := 1)
    ⟨one_pos, fun _ ht _ ht' e => Or.inl (Skein.MarkedDisc.injOn_arc k ht ht' e),
      arcTangle_bands (Skein.MarkedDisc.isTangleParam_arc k) () (),
      Or.inr (Skein.MarkedDisc.isTangleParam_arc k)⟩
    ((Skein.MarkedDisc.arc_mem_boundary_iff k (by norm_num)).2 (Or.inl rfl))
    (compl_opens ▸ MullerLocalizedSkeinSanity.isBoundaryCurve_arc k)⟩

/-- Link. In a skew field of fractions of the skein algebra of the disc with three marked points,
the quantum cluster algebra of the disc lies in the image of the arc algebra. -/
theorem le_map_arcAlgebra {R : Type*} [CommRing R] {K : Type*} [DivisionRing K] [Algebra R K]
    (v : Rˣ)
    (ψ : localizedSkeinAlgebra (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R (v ^ 2)
      →ₐ[R] K) {A B : Subalgebra R K}
    (h : IsQuantumClusterAlgebra (ClosedBall.orientation 2) v triangulation
      (ψ.comp (toLocalizedSkeinAlgebra (ClosedBall.orientation 2) _ R (v ^ 2))) A B) :
    A ≤ (arcAlgebra (ClosedBall.orientation 2) _ R (v ^ 2)).map ψ := by
  obtain ⟨-, Sd, ⟨-, -, -, hM⟩, rfl, -⟩ :=
    (SurfaceClusterAlgebraSanity.isQuantumClusterAlgebra_disc_iff v _).1 h
  refine (Submodule.span_le (p := Subalgebra.toSubmodule (Subalgebra.map ψ _))).2 ?_
  rintro _ ⟨α, rfl⟩
  refine Sd.M_mem_of_single_mem _ (fun k _ => ?_) fun k _ => ?_
  · obtain ⟨hk, -⟩ := exists_side_arcAlgebra (v ^ 2) k
    rw [hM k]
    exact ⟨_, hk, rfl⟩
  · obtain ⟨hk, u, hu⟩ := exists_side_arcAlgebra (v ^ 2) k
    rw [hM k]
    refine ⟨_, (u⁻¹).1.2, ?_⟩
    refine eq_inv_of_mul_eq_one_left ?_
    have := congrArg (fun x => ψ (Subtype.val x)) u.inv_mul
    rw [hu] at this
    simpa using this

end Disc

section HalfPlane

open HalfPlaneBand HalfPlaneCrossing EndOrder TwoArcsClass

/-- Example. In the half-plane with the marked points `(0, -10)`, `(0, -8)` and `(0, 9)` the arc
between the last two is a unit of the arc algebra. -/
theorem isUnit_nearArc (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ h : toLocalizedSkeinAlgebra Skein.halfPlaneOrientation threeMarks R q
        (mk Skein.halfPlaneOrientation threeMarks R q (nearArc pt_mem_threeMarks)) ∈
          arcAlgebra Skein.halfPlaneOrientation threeMarks R q,
      IsUnit (⟨_, h⟩ : arcAlgebra Skein.halfPlaneOrientation threeMarks R q) :=
  ⟨_, isUnit_arcAlgebra _ R q isBandOver_nearArc
    (nearParam_zero ▸ pt_mem_boundary_iff.2 le_rfl)
    MullerLocalizedSkeinSanity.isBoundaryCurve_nearParam⟩

/-- Example. The arc between the outer marked points, which is no boundary arc, belongs to the arc
algebra. -/
theorem farArc_mem_arcAlgebra (R : Type*) [CommRing R] (q : Rˣ) :
    ¬IsBoundaryCurve (𝓡∂ 2) threeMarks farParam ∧
      toLocalizedSkeinAlgebra Skein.halfPlaneOrientation threeMarks R q
        (mk Skein.halfPlaneOrientation threeMarks R q (farArc pt_mem_threeMarks)) ∈
          arcAlgebra Skein.halfPlaneOrientation threeMarks R q :=
  ⟨MullerLocalizedSkeinSanity.not_isBoundaryCurve_farParam,
    mk_mem_arcAlgebra _ R q isBandOver_farArc (farParam_zero ▸ pt_mem_boundary_iff.2 le_rfl)⟩

end HalfPlane

section Loop

open RoundLoop

/-- Non-example. In the open half-plane without a point, with no marked points, the class of a
simple loop around the hole does not belong to the arc algebra. -/
theorem exists_loop_notMem : ∃ (T : MarkedTangle (𝓡∂ 2) (∅ : Set plane)) (γ : ℝ → plane),
    γ '' Icc 0 1 = core ∧ IsQuantumBracelet.IsBandOver T γ (fun _ => 0) 1 ∧
      toLocalizedSkeinAlgebra orientation ∅ ℤ 1 (mk orientation ∅ ℤ 1 T) ∉
        arcAlgebra orientation ∅ ℤ 1 := by
  obtain ⟨T, γ, hγ, hT⟩ := exists_isBandOver
  refine ⟨T, γ, hγ, hT, fun h => ?_⟩
  have hb : (𝓡∂ 2).boundary plane = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have hinj : Function.Injective (toLocalizedSkeinAlgebra orientation (∅ : Set plane) ℤ 1) := by
    refine (MullerLocalizedSkeinSanity.bijective_hom_of_isUnit ?_).1
    rintro _ ⟨T', γ', η, r, -, ⟨⟨G, -, -, hG⟩, -⟩, -⟩
    exact absurd (hG 0 (by norm_num)) (by rw [hb]; exact notMem_empty _)
  rw [arcAlgebra_eq_bot orientation ℤ 1 (empty_inter _), Algebra.mem_bot] at h
  obtain ⟨c, hc⟩ := h
  rw [← AlgHom.commutes (toLocalizedSkeinAlgebra orientation (∅ : Set plane) ℤ 1)] at hc
  exact mk_ne_algebraMap orientation 1 hT hγ c (hinj hc.symm)

end Loop

end Published3.ArcAlgebraSanity
