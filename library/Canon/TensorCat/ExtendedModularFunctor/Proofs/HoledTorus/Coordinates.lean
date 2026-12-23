/-
Coordinates of the strip on the sphere with two ends and on the flat torus.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Surfaces
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Orientation

/-!
# The strip and its two quotients

The points of the sphere with two ends outside the holes are the images `exp (2πζ)` of the points
`ζ` of the closed strip outside the holes and their translates by multiples of the imaginary unit.
The same points are those of the flat torus outside the holes.

## Main results

* `StatementNotions.HoledTorus.mem_body_annulus_iff`, `mem_body_torus_iff`: the points outside the
  holes.
* `StatementNotions.HoledTorus.annulusDisc_right`: the circle at the right end.
* `StatementNotions.HoledTorus.preservesOrientationAt_comp_of_model`: maps of the sphere which
  preserve orientation in the coordinate.
-/

open Set Metric Topology
open scoped Manifold
open BordismB BordismPresentation.ModularFunctor
open FurtherTheory.SMoveTorus

noncomputable section

namespace StatementNotions.HoledTorus

variable {R : ℝ} {ι : Type}

/-- A point of the strip outside the holes and their translates. -/
def Holes.Avoids (H : Holes R ι) (ζ : ℂ) : Prop :=
  ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ∀ n : ℤ, ζ ≠ H.disc i z + n * Complex.I

theorem exists_expPoint_eq {w : ℂ} (hw : w ≠ 0) : ∃ ζ, expPoint ζ = w := by
  refine ⟨Complex.log w / (2 * Real.pi), ?_⟩
  rw [expPoint, mul_div_cancel₀ _ (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero),
    Complex.exp_log hw]

theorem one_le_norm_expPoint {ζ : ℂ} : 1 ≤ ‖expPoint ζ‖ ↔ 0 ≤ ζ.re := by
  rw [norm_expPoint, Real.one_le_exp_iff, mul_nonneg_iff_of_pos_left Real.two_pi_pos]

theorem norm_expPoint_le {ζ : ℂ} : ‖expPoint ζ‖ ≤ Real.exp (2 * Real.pi * R) ↔ ζ.re ≤ R := by
  rw [norm_expPoint, Real.exp_le_exp, mul_le_mul_iff_right₀ Real.two_pi_pos]

/-- A homeomorphism of the sphere preserves orientation if it does so in the coordinate at one
point. -/
theorem homeomorphPreserves_of_model {h : StereoSphere.S2 ≃ₜ StereoSphere.S2} {z : ℂ}
    (hz : Surface.PreservesOrientationAt (ClosedOrientedManifold.sphere 2).orientation
      (fun w : ℂ => h (StereoSphere.model (w : OnePoint ℂ))) z) :
    (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation h := by
  have : ConnectedSpace (ClosedOrientedManifold.sphere 2).carrier :=
    StereoSphere.model.surjective.connectedSpace StereoSphere.model.continuous
  exact homeomorphPreserves_of_preservesOrientationAt
    (StereoSphere.model.continuous.comp OnePoint.continuous_coe).continuousAt
    (StereoSphere.preservesOrientationAt_model z) hz

section Annulus

variable (H : Holes R ι)

/-- The norms of the coordinates in the disc at the right end. -/
theorem norm_mul_norm_of_right {z w : ℂ}
    (h : annulusDisc H (.inl true) z = StereoSphere.model (w : OnePoint ℂ)) :
    ‖z‖ * ‖w‖ = Real.exp (2 * Real.pi * R) := by
  have hn := congrArg norm (invert_model_eq_iff.1 h)
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_one, Real.exp_neg] at hn
  field_simp at hn
  exact hn

/-- The circle at the right end, with the parameter of the one at the left end. -/
theorem annulusDisc_right {ζ : ℂ} (hζ : ζ.re = 0) :
    annulusDisc H (.inl true) (-starRingEnd ℂ (expPoint ζ)) =
      StereoSphere.model (expPoint (ζ + R) : OnePoint ℂ) := by
  refine invert_model_eq_iff.2 ?_
  have h1 : starRingEnd ℂ (expPoint ζ) * expPoint ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_expPoint, hζ]
    simp
  have h2 : expPoint (ζ + R) = expPoint ζ * Real.exp (2 * Real.pi * R) := by
    rw [expPoint, expPoint, mul_add, Complex.exp_add]
    push_cast
    rfl
  have h3 : (Real.exp (-(2 * Real.pi * R)) : ℂ) * Real.exp (2 * Real.pi * R) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [h2]
  linear_combination (Real.exp (-(2 * Real.pi * R)) : ℂ) * Real.exp (2 * Real.pi * R) * h1 + h3

/-- **The points of the sphere outside the holes** are those of the closed strip outside the
holes. -/
theorem mem_body_annulus_iff [Finite ι] {x : StereoSphere.S2} : x ∈ (annulus H).body ↔
    ∃ ζ : ℂ, x = StereoSphere.model (expPoint ζ : OnePoint ℂ) ∧ ζ.re ∈ Icc 0 R ∧ H.Avoids ζ := by
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := StereoSphere.model.surjective x
    have hmem : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, annulusDisc H k z ≠ StereoSphere.model p :=
      fun k z hz e => hx (mem_iUnion.2 ⟨k, z, hz, e⟩)
    induction p using OnePoint.rec with
    | infty =>
      refine absurd ?_ (hmem (.inl true) 0 (mem_ball_self one_pos))
      rw [annulusDisc, mul_zero, StereoSphere.invert_model_zero]
    | coe w =>
      have h1 : 1 ≤ ‖w‖ := not_lt.1 fun h => hmem (.inl false) w (mem_ball_zero_iff.2 h) rfl
      obtain ⟨ζ, rfl⟩ := exists_expPoint_eq (norm_pos_iff.1 (one_pos.trans_le h1))
      refine ⟨ζ, rfl, ⟨one_le_norm_expPoint.1 h1, norm_expPoint_le.1 (not_lt.1 fun h => ?_)⟩,
        fun i z hz n e => hmem (.inr i) z hz ?_⟩
      · have hw : expPoint ζ ≠ 0 := Complex.exp_ne_zero _
        refine hmem (.inl true) (-Real.exp (2 * Real.pi * R) / expPoint ζ) ?_
          (invert_model_eq_iff.2 ?_)
        · rw [mem_ball_zero_iff, norm_div, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, div_lt_one (norm_pos_iff.2 hw)]
          exact h
        · rw [mul_assoc, div_mul_cancel₀ _ hw, neg_mul_neg, ← Complex.ofReal_mul, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
      · exact congrArg (fun w : ℂ => StereoSphere.model (w : OnePoint ℂ))
          (expPoint_eq_iff.2 ⟨n, e⟩).symm
  · rintro ⟨ζ, rfl, ⟨h0, h1⟩, hζ⟩ hm
    obtain ⟨k, z, hz, e⟩ := mem_iUnion.1 hm
    have hz' := mem_ball_zero_iff.1 hz
    change annulusDisc H k z = _ at e
    rcases k with (_ | _) | i
    · rw [OnePoint.coe_injective (StereoSphere.model.injective e)] at hz'
      exact hz'.not_ge (one_le_norm_expPoint.2 h0)
    · have h2 := norm_mul_norm_of_right H e
      have h3 := norm_expPoint_le.2 h1
      nlinarith [Real.exp_pos (2 * Real.pi * R), one_le_norm_expPoint.2 h0]
    · obtain ⟨n, hn⟩ :=
        expPoint_eq_iff.1 (OnePoint.coe_injective (StereoSphere.model.injective e)).symm
      exact hζ i z hz n hn

end Annulus

/-- Every point of the torus lies over a point of the closed strip. -/
theorem exists_strip_eq (q : Manifold.FlatTorus 2) :
    ∃ ζ : ℂ, q = torusPoint (ζ - 1 / 2) ∧ ζ.re ∈ Icc (0 : ℝ) 1 := by
  refine ⟨centredLift q + 1 / 2, by rw [add_sub_cancel_right, torusPoint_centredLift], ?_⟩
  have h := (centredLift_mem q).1
  have e : (centredLift q + 1 / 2 : ℂ).re = (centredLift q).re + 1 / 2 := by simp
  rw [e]
  constructor <;> linarith [h.1, h.2]

/-- Two points of the strip lie over one point of the torus when they differ by an integral point of
the plane. -/
theorem torusPoint_sub_half_eq_iff {ζ ξ : ℂ} :
    torusPoint (ζ - 1 / 2) = torusPoint (ξ - 1 / 2) ↔ ∃ m n : ℤ, ζ = ξ + m + n * Complex.I := by
  rw [torusPoint_eq_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    refine ⟨-m, -n, Complex.ext ?_ ?_⟩
    · simp at hm ⊢
      linarith
    · simp at hn ⊢
      linarith
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨-m, by simp⟩, -n, by simp⟩

/-- **The points of the torus outside the holes** are those of the closed strip outside the
holes. -/
theorem mem_body_torus_iff [Finite ι] (H : Holes 1 ι) {q : Manifold.FlatTorus 2} :
    q ∈ (torus H).body ↔
      ∃ ζ : ℂ, q = torusPoint (ζ - 1 / 2) ∧ ζ.re ∈ Icc (0 : ℝ) 1 ∧ H.Avoids ζ := by
  constructor
  · intro hq
    obtain ⟨ζ, rfl, hre⟩ := exists_strip_eq q
    refine ⟨ζ, rfl, hre, fun i z hz n e => hq (mem_iUnion.2 ⟨i, z, hz, ?_⟩)⟩
    exact torusPoint_sub_half_eq_iff.2 ⟨0, -n, by rw [e]; push_cast; ring⟩
  · rintro ⟨ζ, rfl, hre, hζ⟩ hm
    obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hm
    obtain ⟨m, n, hn⟩ := torusPoint_sub_half_eq_iff.1
      (show torusPoint (ζ - 1 / 2) = torusPoint (H.disc i z - 1 / 2) from e.symm)
    have hi := H.mem_strip i z (ball_subset_closedBall hz)
    have hr := congrArg Complex.re hn
    simp at hr
    obtain rfl : m = 0 := by
      have h1 : (m : ℝ) < 1 := by linarith [hi.1, hre.2]
      have h2 : (-1 : ℝ) < m := by linarith [hi.2, hre.1]
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    exact hζ i z hz n (by rw [hn, Int.cast_zero, add_zero])

/-- A map of the sphere which preserves orientation in the coordinate at a finite point preserves
that of maps into the sphere. -/
theorem preservesOrientationAt_comp_of_model {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) (⊤ : ℕ∞) M]
    {o : Manifold.Orientation (𝓡 2) M} {f : StereoSphere.S2 → M} {φ : ℂ → StereoSphere.S2}
    {z w : ℂ} (hw : φ z = StereoSphere.model (w : OnePoint ℂ)) (hc : ContinuousAt φ z)
    (hφ : Surface.PreservesOrientationAt (ClosedOrientedManifold.sphere 2).orientation φ z)
    (hf : Surface.PreservesOrientationAt o
      (fun v : ℂ => f (StereoSphere.model (v : OnePoint ℂ))) w) :
    Surface.PreservesOrientationAt o (f ∘ φ) z := by
  have hopen : range (fun v : ℂ => StereoSphere.model (v : OnePoint ℂ)) ∈ 𝓝 (φ z) :=
    (StereoSphere.model.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).isOpen_range.mem_nhds
      ⟨w, hw.symm⟩
  have hev : φ =ᶠ[𝓝 z] fun v => StereoSphere.model (coordinate (φ v) : OnePoint ℂ) := by
    filter_upwards [hc.preimage_mem_nhds hopen] with v ⟨a, ha⟩
    rw [← ha, coordinate_model]
  have hg : ContinuousAt (fun v => coordinate (φ v)) z := by
    refine ContinuousAt.comp (g := coordinate) ?_ hc
    rw [hw]
    change ContinuousAt ((fun x : OnePoint ℂ => x.elim 0 id) ∘ StereoSphere.model.symm) _
    refine ContinuousAt.comp ?_ StereoSphere.model.symm.continuous.continuousAt
    rw [StereoSphere.model.symm_apply_apply]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  have ho := TorusPlug.isOrientationPreservingAt_of_model hg (hφ.congr hev)
  refine ((show Surface.PreservesOrientationAt o
    (fun v : ℂ => f (StereoSphere.model (v : OnePoint ℂ))) (coordinate (φ z)) by
      rwa [hw, coordinate_model]).comp_right (g := fun v => coordinate (φ v)) ho).congr ?_
  filter_upwards [hev] with v hv
  exact congrArg f hv.symm

end StatementNotions.HoledTorus

end
