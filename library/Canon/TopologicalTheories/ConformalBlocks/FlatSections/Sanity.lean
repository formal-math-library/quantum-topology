/-
Tests of the connection operator and of the covariantly constant sections.
-/
import Canon.Bordism.ModularFunctor.Sanity
import Canon.TopologicalTheories.ConformalBlocks.FlatSections
import Canon.TopologicalTheories.ConformalBlocks.Vacua.Sanity
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.EmptySurface
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.EnergyVectors
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ForgetPoints
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.SectionImage
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Exists
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.OnePointSphere.CentralTerm
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.OnePointSphere.Fields
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.OnePointSphere.Vacuum
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.Dilation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Pointed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SphereForms.Bend
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionDifference
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Rank
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal
import Canon.Lemmas.FurtherNotions.Ghost.Line
import Canon.Lemmas.FurtherNotions.Ghost.MorphismFactor
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.TorusConnection
import Canon.Models.TopologicalTheories.ConformalBlocks.SphereDifferentials

/-!
# Tests of the covariantly constant sections

* Covariant constancy is that of the product with the power `c / 2` of the ghost vacuum of the
  preferred frame, by Leibniz' rule; this factor contributes `(c / 12) ∑ Res (S_L ℓ)`.
* At `N = 2`, `K = 1` the twist adds `1/12` for each point with a simple pole paired with the
  constant series, and nothing without a motion.
* Along the constant path on the empty surface exactly the constant forms are covariantly
  constant, and the covariantly constant sections form a line.
* On the sphere with one point the connection is zero in the stereographic coordinate and its
  multiples, and the vacuum of weight zero is covariantly constant along a dilation.
* In a bent coordinate on the sphere a motion has the central term `c / 2`: there the vacuum is
  covariantly constant because the Sugawara operator of the motion multiplies it by `-c / 2`.
* On the sphere with two doublets of `sl(2)` some horizontal family along a dilation is
  `exp (-E t)` on a tensor of energy `E > 0`.
* On the sphere with one point a covariantly constant section keeps its value on the highest
  vector along a dilation, and is determined on highest vectors by the curves without further
  points.
* Through each vacuum of each curve passes exactly one covariantly constant section.
* The covariantly constant sections form a line on the sphere with one point of weight zero or
  with two points of dual weights, and vanish on these spheres for all other weights.
* At every time of a smooth path there are a motion and preferred frames with a connection form; on
  vacua all of these give the same law, so along smooth paths one choice at each time suffices.
* Multiplication by `exp (c / 2 Λ)`, for `Λ` the exponent of the change of frame from one
  Lagrangian subgroup to another, carries the sections of the one to the sections of the other.
* The scalar by which a morphism acts is the power `c / 2` of the change of the preferred frame of
  the ghost vacua, with the anomaly of its integer.
* At a positive level only zero is a section for both circles of a torus, and at level one of
  `sl(2)` the two spaces differ.
* For any other integrable modules of the same highest weights the vacua and the covariant
  constancy correspond to those of the chosen ones.
* A covariantly constant section at coordinates multiplied by `exp (a t)` is multiplied, on
  vectors of weight `1/4`, by `exp (-(∑ a) t / 4)`.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT HahnSeries Filter FurtherNotions

namespace FarTopology.ConformalBlocks.FlatSectionsTest

theorem hN : 2 ≤ 2 := le_rfl

/-- The labelling of the empty marked surface. -/
def l₀ : MarkedSurface.empty.points → Weight 2 1 :=
  fun p => absurd p.2 (Finset.notMem_empty _)

theorem isEmpty_points : IsEmpty MarkedSurface.empty.points :=
  ⟨fun p => absurd p.2 (Finset.notMem_empty _)⟩

attribute [local instance] isEmpty_points

/-- One pole paired with the constant series adds `1/12`; so do two, twice. -/
theorem connectionOperator_pole (m : ℕ) (u : StateSpace hN l₀ m) :
    connectionOperator hN l₀ (fun _ => single (-1) 1) (fun _ => single 0 1) u =
      motionOperator hN l₀ (fun _ => single (-1) 1) u + ((m : ℂ) / 12) • u := by
  simp [connectionOperator, centralCharge]
  norm_num
  ring_nf

/-- The central charge of `sl(3)` at level `2` is `16/5`, and enters linearly. -/
theorem connectionOperator_pole_sl3 (u : StateSpace (N := 3) (K := 2) (by norm_num : 2 ≤ 3)
      (fun p : MarkedSurface.empty.points => isEmptyElim p) 1) :
    connectionOperator _ _ (fun _ => single (-1) 5) (fun _ => single 0 3) u =
      motionOperator _ _ (fun _ => single (-1) 5) u + (4 : ℂ) • u := by
  simp [connectionOperator, centralCharge]
  norm_num

/-- Without a motion nothing moves. -/
theorem connectionOperator_zero {S : MarkedSurface} {m : ℕ} (l : S.points → Weight 2 1)
    (σ : PointIndex S m → LaurentSeries ℂ) : connectionOperator hN l 0 σ = 0 := by
  have h : ∀ w : Weight 2 1, fieldOperator hN w 0 = 0 := fun w => by simp [fieldOperator]
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, connectionOperator, motionOperator, Pi.zero_apply,
    h, mul_zero, HahnSeries.coeff_zero, Finset.sum_const_zero, zero_smul, add_zero,
    LinearMap.sum_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
  classical
  exact Finset.sum_eq_zero fun i _ =>
    MultilinearMap.map_coord_zero _ i (by simp)

theorem isEmpty_carrier : IsEmpty MarkedSurface.empty.surface.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)

attribute [local instance] isEmpty_carrier

/-- Along the constant path on the empty surface, exactly the constant forms are covariantly
constant. -/
theorem isHorizontal_empty_iff (f : ℝ → ℂ) :
    IsHorizontal hN (fun _ => EmptySurface.curve MarkedSurface.empty) l₀
        (fun t => (EmptySurface.constantSection hN l₀ (f t)).1 0
          (EmptySurface.curve MarkedSurface.empty)) ↔
      ∀ t, f t = f 0 := by
  have := EmptySurface.isEmpty_pointIndex MarkedSurface.empty
  rw [isHorizontal_iff (PointedCurve.isSmoothPath_const _) MarkedSurface.empty.isIntegralLagrangian]
  constructor
  · intro h t
    have hd : ∀ τ, HasDerivAt f 0 τ := fun τ => by
      have h' := h τ (fun _ => 0) 0 0
        ⟨fun x => isEmptyElim (α := MarkedSurface.empty.surface.carrier) x, isEmptyElim⟩
        isEmptyElim (PiTensorProduct.tprod ℂ isEmptyElim)
      simpa [connectionOperator, motionOperator, EmptySurface.constantSection_apply] using h'
    exact is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) t 0
  · intro h t V ℓ σ _ _ u
    have h0 : connectionOperator hN l₀ ℓ σ = 0 := by simp [connectionOperator, motionOperator]
    simp only [h, h0, LinearMap.zero_apply, map_zero]
    exact hasDerivAt_const t _

/-- **Through each vacuum of each pointed curve passes exactly one covariantly constant
section**: evaluation at a curve identifies the sections with its vacua. -/
theorem existsUnique_flatSections_apply_eq {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface}
    {m : ℕ} (l : S.points → Weight N K) (c : PointedCurve S m)
    {v : Module.Dual ℂ (StateSpace hN l m)} (hv : v ∈ vacua hN c l) :
    ∃! Φ : flatSections hN l, Φ.1 m c = v := by
  obtain ⟨Φ, hΦ⟩ := (bijective_vacuumValue hN l c).2 ⟨v, hv⟩
  exact ⟨Φ, congrArg Subtype.val hΦ, fun Ψ hΨ =>
    (bijective_vacuumValue hN l c).1 (Subtype.ext (hΨ.trans (congrArg Subtype.val hΦ).symm))⟩

/-- A constant form is covariantly constant along a constant path on the empty surface. -/
theorem isHorizontal_empty_const (c : PointedCurve MarkedSurface.empty 0)
    (Φ : Module.Dual ℂ (StateSpace hN l₀ 0)) : IsHorizontal hN (fun _ => c) l₀ (fun _ => Φ) := by
  refine (isHorizontal_iff (PointedCurve.isSmoothPath_const c)
    MarkedSurface.empty.isIntegralLagrangian).2 fun t V ℓ σ _ _ u => ?_
  have := EmptySurface.isEmpty_pointIndex MarkedSurface.empty
  have h0 : connectionOperator hN l₀ ℓ σ = 0 := by simp [connectionOperator, motionOperator]
  simp only [h0, LinearMap.zero_apply, map_zero]
  exact hasDerivAt_const t _

/-- **The covariantly constant sections of the empty surface form a line.** -/
theorem finrank_flatSections_empty : Module.finrank ℂ (flatSections hN l₀) = 1 := by
  have := EmptySurface.isEmpty_pointIndex MarkedSurface.empty
  refine finrank_eq_one (EmptySurface.constantSection hN l₀ 1) ?_ fun Φ =>
    ⟨Φ.1 0 (EmptySurface.curve _) (PiTensorProduct.tprod ℂ isEmptyElim), ?_⟩
  · intro h
    have h1 := congrArg (fun Ψ : flatSections hN l₀ =>
      Ψ.1 0 (EmptySurface.curve _) (PiTensorProduct.tprod ℂ isEmptyElim)) h
    simp [EmptySurface.constantSection_apply] at h1
  · have e := EmptySurface.eq_constantSection hN l₀ Φ isEmptyElim
    conv_rhs => rw [e]
    refine Subtype.ext (funext fun m => funext fun c => ?_)
    obtain rfl := EmptySurface.eq_zero c
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp [EmptySurface.constantSection_apply]

/-- **Dilating the coordinates by `exp (a t)` multiplies a section, on vectors of weight `1/4`,
by `exp (-(∑ a) t / 4)`.** -/
theorem apply_dilation_quarter {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m : ℕ}
    {l : S.points → Weight N K} {Φ : FormFamily hN l} (hΦ : Φ ∈ flatSections hN l)
    (c : PointedCurve S m) (a : PointIndex S m → ℝ)
    (hσ : ∀ t, ∃ σ, IsNormalisedConnectionAt (c.dilation a t) σ)
    {u : ∀ i, slModule hN (pointWeight hN l i)}
    (hu : ∀ i, sugawaraOperator hN (pointWeight hN l i) 0 (u i) = ((1 : ℂ) / 4) • u i) (t : ℝ) :
    Φ m (c.dilation a t) (PiTensorProduct.tprod ℂ u) =
      Complex.exp (-(∑ i, (a i : ℂ)) / 4 * t) *
        Φ m (c.dilation a 0) (PiTensorProduct.tprod ℂ u) := by
  rw [apply_dilation_of_mem_flatSections hΦ c a hσ hu t, ← Finset.sum_mul]
  ring_nf

/-- **Covariant constancy is no empty condition on a smooth path**: at each time there are a
motion and the series of the connection normalised on each Lagrangian subgroup. -/
theorem exists_isMotion_isNormalisedConnectionAt {S : MarkedSurface} {m : ℕ}
    {c : ℝ → PointedCurve S m} (hc : PointedCurve.IsSmoothPath c) (t : ℝ)
    {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hL : S.surface.IsCupLagrangian L) :
    ∃ V ℓ σ, PointedCurve.IsMotion c t V ℓ ∧ IsNormalisedConnectionAt (c t) σ L := by
  obtain ⟨V, ℓ, hV⟩ := PointedCurve.exists_isMotion hc t
  choose σ hσ using fun i => exists_isProjectiveConnectionSeries (c t).complexStructure hL
    ((c t).insertion.2 i).1 ((c t).insertion.2 i).2.1 ((c t).insertion.2 i).2.2
  exact ⟨V, ℓ, σ, hV, hσ⟩

/-- **Law**: on vacua the operators of any two motions at one time agree, so asking the law for
every motion asks nothing beyond one. -/
theorem apply_connectionOperator_motion_eq {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface}
    {m : ℕ} {l : S.points → Weight N K} {c : ℝ → PointedCurve S m} {t : ℝ}
    {V W : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ k σ : PointIndex S m → LaurentSeries ℂ} (hV : PointedCurve.IsMotion c t V ℓ)
    (hW : PointedCurve.IsMotion c t W k) (hσ : IsNormalisedConnectionAt (c t) σ)
    {Φ : Module.Dual ℂ (StateSpace hN l m)} (hΦ : Φ ∈ vacua hN (c t) l)
    (u : StateSpace hN l m) :
    Φ (connectionOperator hN l ℓ σ u) = Φ (connectionOperator hN l k σ u) :=
  apply_connectionOperator_eq hV hW hσ hΦ u

/-- **Link**: along a smooth path of curves a family of their vacua is covariantly constant
exactly when at each time some motion and some family of preferred frames with its connection form
have the derivative law; so the law is never empty there. -/
theorem isHorizontal_iff_exists_motion {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface}
    {m : ℕ} {l : S.points → Weight N K} {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c) {Φ : ℝ → Module.Dual ℂ (StateSpace hN l m)}
    (hΦ : ∀ t, Φ t ∈ vacua hN (c t) l) :
    IsHorizontal hN c l Φ ↔ ∀ t, ∃ V ℓ e θ, PointedCurve.IsMotion c t V ℓ ∧
      (∀ᶠ τ in 𝓝 t, Ghost.IsPreferredFrame (c τ) S.lagrangian (e τ)) ∧
        Ghost.IsConnectionForm e t ℓ θ ∧ ∀ u, HasDerivAt (fun τ => Φ τ u)
          (Φ t (motionOperator hN l ℓ u) - centralCharge N K / 2 * θ * Φ t u) t := by
  have hL := S.isIntegralLagrangian
  refine ⟨fun h t => ?_, fun h => (isHorizontal_iff hc hL).2 fun t V ℓ σ hV hσ u => ?_⟩
  · obtain ⟨V, ℓ, hV⟩ := PointedCurve.exists_isMotion hc t
    obtain ⟨σ, hσ⟩ := exists_isNormalisedConnectionAt (c t)
    obtain ⟨e, he, hθ⟩ := Ghost.exists_isConnectionForm hc hL hV hσ
    exact ⟨V, ℓ, e, _, hV, he, hθ, h t V ℓ hV e _ he hθ⟩
  · obtain ⟨W, k, e, θ, hW, he, hθ, hd⟩ := h t
    refine hasDerivAt_of_isMotion (hΦ t) hW hσ (fun u => ?_) hV hσ u
    rw [apply_connectionOperator, ← hθ.eq hc hL hW hσ he]
    exact hd u

/-- **Link**: covariant constancy is that of the product with the power `c / 2` of the ghost vacuum
`e` of the preferred frame: the numbers `Φ (u) e (v) ^ (c / 2)` have the derivative which Leibniz'
rule gives to Sugawara's operator on `u` and that of the ghosts on `v`. -/
theorem isHorizontal_iff_power {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m : ℕ}
    {l : S.points → Weight N K} {c : ℝ → PointedCurve S m}
    {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    {Φ : ℝ → Module.Dual ℂ (StateSpace hN l m)} {a : ℂ} (ha : a = centralCharge N K / 2) :
    IsHorizontal hN c l Φ L ↔ ∀ t V ℓ, PointedCurve.IsMotion c t V ℓ → ∀ e θ,
      (∀ᶠ τ in 𝓝 t, Ghost.IsPreferredFrame (c τ) L (e τ)) → Ghost.IsConnectionForm e t ℓ θ →
        ∀ u v, e t v ∈ Complex.slitPlane → HasDerivAt (fun τ => Φ τ u * e τ v ^ a)
          (Φ t (motionOperator hN l ℓ u) * e t v ^ a +
            Φ t u * (a * e t v ^ (a - 1) * e t (-Ghost.energyMomentum ℓ v))) t := by
  have hpow : ∀ {e : ℝ → Module.Dual ℂ (Ghost.Fock (PointIndex S m))} {t : ℝ} {ℓ θ},
      Ghost.IsConnectionForm e t ℓ θ → ∀ {v}, e t v ∈ Complex.slitPlane →
        HasDerivAt (fun τ => e τ v ^ a)
          (a * e t v ^ (a - 1) * (e t (-Ghost.energyMomentum ℓ v) + θ * e t v)) t :=
    fun {e t _ _} hθ v hv => by
      refine (HasDerivAt.scomp (h := fun τ : ℝ => e τ v) t
        ((hasDerivAt_id' (e t v)).cpow_const (c := a) hv) (hθ v)).congr_deriv ?_
      simp only [smul_eq_mul]
      ring
  refine ⟨fun h t V ℓ hV e θ he hθ u v hv => ?_, fun h t V ℓ hV e θ he hθ u => ?_⟩
  · refine ((h t V ℓ hV e θ he hθ u).mul (hpow hθ hv)).congr_deriv ?_
    have hne := Complex.slitPlane_ne_zero hv
    rw [← ha, Complex.cpow_sub _ _ hne, Complex.cpow_one]
    field_simp
    ring
  · obtain ⟨v, hv⟩ := he.self_of_nhds.exists_apply_eq_one
    have hs : e t v ∈ Complex.slitPlane := hv ▸ Complex.one_mem_slitPlane
    have hp := hpow hθ hs
    have h1 : e t v ^ a = 1 := by rw [hv, Complex.one_cpow]
    have hd := (h t V ℓ hV e θ he hθ u v hs).div hp (by rw [h1]; exact one_ne_zero)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hp.continuousAt.eventually_ne (h1 ▸ one_ne_zero)] with τ hτ
      exact (mul_div_cancel_right₀ _ hτ).symm
    · simp only [hv, Complex.one_cpow, ← ha]
      ring

/-- **Link**: along a smooth path the ghost vacua contribute the number `(c / 12) ∑ Res (S_L ℓ)`,
`S_L` the projective connection normalised on `L`. -/
theorem isHorizontal_iff_residues {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m : ℕ}
    {l : S.points → Weight N K} {c : ℝ → PointedCurve S m} (hc : PointedCurve.IsSmoothPath c)
    {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hL : S.surface.IsCupLagrangian L) {Φ : ℝ → Module.Dual ℂ (StateSpace hN l m)} :
    IsHorizontal hN c l Φ L ↔ ∀ t V (ℓ σ : PointIndex S m → LaurentSeries ℂ),
      PointedCurve.IsMotion c t V ℓ → IsNormalisedConnectionAt (c t) σ L → ∀ u,
        HasDerivAt (fun τ => Φ τ u) (Φ t (motionOperator hN l ℓ u) +
          centralCharge N K / 12 * (∑ i, (σ i * ℓ i).coeff (-1)) * Φ t u) t := by
  rw [isHorizontal_iff hc hL]
  simp only [connectionOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, map_smul, smul_eq_mul]

/-- **The sections of two Lagrangian subgroups differ by the change of frame** of the abelian
vacua to the power `c / 2`. -/
theorem smul_exp_frameExponent_mem_flatSections {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface}
    {l : S.points → Weight N K}
    {A B : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : S.surface.IsCupLagrangian A) (hB : S.surface.IsCupLagrangian B) {Φ : FormFamily hN l}
    (hΦ : Φ ∈ flatSections hN l A) {Λ : ∀ m, PointedCurve S m → ℂ}
    (hΛ : ∀ m (c : PointedCurve S m),
      letI := c.complexStructure.chartedSpace; IsFrameExponent S.surface A B (Λ m c)) :
    (fun m c => Complex.exp (centralCharge N K / 2 * Λ m c) • Φ m c : FormFamily hN l) ∈
      flatSections hN l B := by
  refine ⟨fun m c => Submodule.smul_mem _ _ (hΦ.1 m c), fun m m' j c c' h u u' h₁ h₂ h₃ => ?_,
    fun m c hc => (isHorizontal_iff hc hB).2 fun t V ℓ σ' hV hσ' u => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hΦ.2.1 m m' j c c' h u u' h₁ h₂ h₃,
      IsFrameExponent.unique (hΛ m' c') (h.isFrameExponent (hΛ m c))]
  · choose σ hσ using fun i => exists_isProjectiveConnectionSeries (c t).complexStructure hA
      ((c t).insertion.2 i).1 ((c t).insertion.2 i).2.1 ((c t).insertion.2 i).2.2
    have hd := ((hasDerivAt_of_isFrameExponent (Λ := fun τ => Λ m (c τ)) hc hV hA hB
      (fun τ => hΛ m (c τ))
      (fun n a γ => exists_isSmoothFormFamilyAt_unit_periods hc t hA n a γ) hσ hσ').const_mul
        (centralCharge N K / 2)).cexp
    refine (hd.mul (hasDerivAt_of_mem_flatSections hA hΦ hc hV hσ u)).congr_deriv ?_
    simp only [LinearMap.smul_apply, smul_eq_mul, connectionOperator, LinearMap.add_apply,
      LinearMap.id_apply, map_add, map_smul, sub_mul, HahnSeries.coeff_sub,
      Finset.sum_sub_distrib]
    ring

/-- **The rule by which morphisms act is that of the ghost vacua**: the action of a morphism on the
fourth power of the ghost theory is the fourth power of the number by which the image of the
preferred frame `e` differs from the preferred frame `e'`. -/
theorem pushVacuum_pow_four {S T : MarkedSurface} {f : S.Morphism T}
    {φ : MarkedSurface.Morphism.MarkedDiffeo S T} (hφ : Quot.mk _ φ = f.isotopyClass) {m : ℕ}
    {c : PointedCurve S m} {c' : PointedCurve T m} (h : PointedCurve.IsImage φ c c')
    {e : Module.Dual ℂ (Ghost.Fock (PointIndex S m))}
    {e' : Module.Dual ℂ (Ghost.Fock (PointIndex T m))}
    (he : Ghost.IsPreferredFrame c S.lagrangian e) (he' : Ghost.IsPreferredFrame c' T.lagrangian e')
    (v : Ghost.Fock (PointIndex T m)) :
    Ghost.pushVacuum φ m e v ^ 4 = ghostFactor 4 f c' * e' v ^ 4 :=
  he.pushVacuum_pow_four hφ h he' v

section Sphere

open SphereDifferentials Polynomial

attribute [local instance] RoundSphere.fact_finrank RoundSphere.chartedSpace sphereChartedSpace

/-- The multiplication by a non-zero number, as a change of coordinate. -/
def scaling {a : ℂ} (ha : a ≠ 0) : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.mulLeft₀ a ha).toOpenPartialHomeomorph

theorem isChange_scaling {a : ℂ} (ha : a ≠ 0) : IsChange (scaling ha) :=
  ⟨Set.mem_univ _, mul_zero a, (differentiable_id.const_mul a).differentiableOn,
    (differentiable_id.const_mul a⁻¹).differentiableOn⟩

/-- In a multiple of the stereographic coordinate the normalised connection is zero. -/
theorem isNormalisedConnectionAt_sphere_iff (a : PointIndex OnePointSphere.surface 0 → ℝ) (t : ℝ)
    (σ : PointIndex OnePointSphere.surface 0 → LaurentSeries ℂ) :
    IsNormalisedConnectionAt (OnePointSphere.curve.dilation a t) σ ↔ σ = 0 := by
  have hex : ∀ (i : PointIndex OnePointSphere.surface 0) (m : ℕ),
      ∃ η : CovectorField (ClosedOrientedManifold.sphere 2).carrier,
        IsNormalisedSecondKind (ClosedOrientedManifold.sphere 2) ⊥ origin
          (coordinate (scaling (PointedCurve.dilationFactor_ne_zero (a i) t))) m η
            (HahnSeries.single (-((m : ℤ) + 2)) 1) := by
    intro i m
    have ha := PointedCurve.dilationFactor_ne_zero (a i) t
    obtain ⟨η, d, hd, -, hη⟩ := exists_isNormalisedSecondKind (isChange_scaling ha) ⊥ (m := m)
      (P := (Polynomial.C (PointedCurve.dilationFactor (a i) t)⁻¹ * X) ^ (m + 1)) (R := 0)
      fun z _ _ => by
        simp [scaling]
        ring
    have hd0 : d = 0 := LaurentSeries.IsExpansionAtZero.eq_zero_series
      (hd.of_eventuallyEq (Eventually.of_forall fun x => by simp))
    exact ⟨η, by simpa [hd0] using hη⟩
  have hco : ∀ i, (OnePointSphere.curve.dilatedInsertion a t).coord i =
      coordinate (scaling (PointedCurve.dilationFactor_ne_zero (a i) t)) := fun i =>
    OpenPartialHomeomorph.transHomeomorph_eq_trans _ _
  constructor
  · intro h
    funext i
    obtain ⟨-, η, c, hc, hneg, hs⟩ := h i
    ext n
    rcases lt_or_ge n 0 with hn | hn
    · exact (hneg n hn).trans (by simp)
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hs k]
    refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m hm => ?_)).trans (by simp)
    obtain ⟨η', hη'⟩ := hex i m
    have hcm := hc m
    rw [show ((OnePointSphere.curve.dilation a t).insertion.coord i) = _ from hco i] at hcm
    rw [series_unique (isChange_scaling (PointedCurve.dilationFactor_ne_zero (a i) t)) hcm hη',
      HahnSeries.coeff_single_of_ne, mul_zero]
    have := Finset.mem_range.1 hm
    omega
  · rintro rfl i
    choose η hη using hex i
    refine ⟨((OnePointSphere.curve.dilatedInsertion a t).2 i), η,
      fun m : ℕ => HahnSeries.single (-((m : ℤ) + 2)) (1 : ℂ), fun m => ?_, fun _ _ => rfl,
      fun k => ?_⟩
    · rw [show ((OnePointSphere.curve.dilation a t).insertion.coord i) = _ from hco i]
      exact hη m
    · refine ((mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m hm => ?_)).trans (by simp)).symm
      rw [HahnSeries.coeff_single_of_ne, mul_zero]
      have := Finset.mem_range.1 hm
      omega

/-- **Example**: on the sphere with one point of weight zero a vacuum of value one is covariantly
constant along the dilation of the coordinate. -/
theorem exists_isHorizontal_sphere {N : ℕ} (hN : 2 ≤ N) {K : ℕ} :
    ∃ Φ : Module.Dual ℂ (StateSpace hN
        (fun _ : OnePointSphere.surface.points => zeroWeight (K := K) hN) 0),
      Φ (PiTensorProduct.tprod ℂ fun i => slHighestVector hN (pointWeight hN _ i)) = 1 ∧
      IsHorizontal hN (OnePointSphere.curve.dilation fun _ => 1) _ (fun _ => Φ) := by
  classical
  obtain ⟨e, he⟩ := exists_slVacua_equiv_of_unique hN OnePointSphere.holomorphicOneForms_curve
    OnePointSphere.curve.insertion
    (pointWeight hN fun _ : OnePointSphere.surface.points => zeroWeight (K := K) hN) rfl
  have hΦ : (e.symm 1).1 ∈ vacua hN OnePointSphere.curve
      (fun _ : OnePointSphere.surface.points => zeroWeight (K := K) hN) := by
    rw [vacua_eq_slVacua]
    convert (e.symm 1).2
  refine ⟨(e.symm 1).1, ((he _).symm.trans (e.apply_symm_apply 1)), (isHorizontal_iff
    (OnePointSphere.curve.isSmoothPath_dilation _) OnePointSphere.surface.isIntegralLagrangian).2
      fun t V ℓ σ hV hσ u => ?_⟩
  obtain rfl := (isNormalisedConnectionAt_sphere_iff _ t σ).1 hσ
  have h := OnePointSphere.apply_motionOperator_eq_zero hN _ hΦ ℓ
    (fun k hk => OnePointSphere.coeff_motion_eq_zero _ hV default hk) u
  refine (hasDerivAt_const t _).congr_deriv ?_
  simp [connectionOperator, h]

/-- **Example with a central term**: on a curve on the sphere with one point of weight zero some
motion has residues of the normalised connection of sum `6`, so central term `c / 2`; a vacuum of
value one is covariantly constant along it, the Sugawara operator of the motion multiplying it by
`-c / 2`. -/
theorem exists_isHorizontal_central {N : ℕ} (hN : 2 ≤ N) {K : ℕ} :
    ∃ (c : PointedCurve OnePointSphere.surface 0)
      (Φ : Module.Dual ℂ (StateSpace hN
        (fun _ : OnePointSphere.surface.points => zeroWeight (K := K) hN) 0))
      (V : ∀ y : OnePointSphere.surface.surface.carrier, TangentSpace (𝓡 2) y)
      (ℓ σ : PointIndex OnePointSphere.surface 0 → LaurentSeries ℂ),
      Φ ∈ vacua hN c _ ∧
      Φ (PiTensorProduct.tprod ℂ fun i => slHighestVector hN (pointWeight hN _ i)) = 1 ∧
      PointedCurve.IsMotion (fun _ => c) 0 V ℓ ∧ IsNormalisedConnectionAt c σ ∧
      (∑ i, (σ i * ℓ i).coeff (-1)) = 6 ∧ IsHorizontal hN (fun _ => c) _ (fun _ => Φ) ∧
      ∀ u, Φ (motionOperator hN _ ℓ u) = -(centralCharge N K / 2) * Φ u :=
  ⟨_, OnePointSphere.exists_isHorizontal_bentCurve hN⟩

/-- On the sphere with one point of weight zero the law of a dilation needs no hypothesis: every
horizontal family keeps its value on the highest vector. -/
theorem isHorizontal_sphere_apply {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    (a : PointIndex OnePointSphere.surface 0 → ℝ)
    {Φ : ℝ → Module.Dual ℂ (StateSpace hN
      (fun _ : OnePointSphere.surface.points => zeroWeight (K := K) hN) 0)}
    (h : IsHorizontal hN (OnePointSphere.curve.dilation a) _ Φ)
    {u : ∀ i, slModule hN (pointWeight hN
      (fun _ : OnePointSphere.surface.points => zeroWeight (K := K) hN) i)}
    (hu : ∀ i, sugawaraOperator hN (pointWeight hN _ i) 0 (u i) = (0 : ℂ) • u i) (t : ℝ) :
    Φ t (PiTensorProduct.tprod ℂ u) = Φ 0 (PiTensorProduct.tprod ℂ u) := by
  rw [h.apply_dilation OnePointSphere.curve a
    (fun τ => ⟨0, (isNormalisedConnectionAt_sphere_iff a τ 0).2 rfl⟩) hu t]
  simp

/-- On the sphere with one point of weight zero a covariantly constant section keeps its value on
the highest vector when the coordinate is multiplied by `exp t`. -/
theorem flatSections_sphere_dilation {N : ℕ} (hN : 2 ≤ N) {K : ℕ}
    (Φ : FormFamily hN (fun _ : OnePointSphere.surface.points => zeroWeight (K := K) hN))
    (hΦ : Φ ∈ flatSections hN _) (t : ℝ) :
    Φ 0 (OnePointSphere.curve.dilation (fun _ => 1) t)
        (PiTensorProduct.tprod ℂ fun i => slHighestVector hN (pointWeight hN _ i)) =
      Φ 0 (OnePointSphere.curve.dilation (fun _ => 1) 0)
        (PiTensorProduct.tprod ℂ fun i => slHighestVector hN (pointWeight hN _ i)) := by
  refine isHorizontal_sphere_apply (fun _ => 1)
    (hΦ.2.2 0 _ (OnePointSphere.curve.isSmoothPath_dilation _)) (fun i => ?_) t
  rw [sugawaraOperator_zero_slHighestVector]
  have hw : pointWeight hN (fun _ : OnePointSphere.surface.points => zeroWeight (K := K) hN) i =
      zeroWeight hN := by
    rcases i with p | k <;> rfl
  rw [hw]
  simp [conformalWeight, zeroWeight]

/-- On the sphere with one point a covariantly constant section which vanishes at the curves
without further points vanishes on the highest vectors at every curve. -/
theorem flatSections_sphere_eq_zero {N : ℕ} (hN : 2 ≤ N) {K : ℕ}
    (Φ : FormFamily hN (fun _ : OnePointSphere.surface.points => zeroWeight (K := K) hN))
    (hΦ : Φ ∈ flatSections hN _) (h : ∀ c, Φ 0 c = 0) (m : ℕ)
    (c : PointedCurve OnePointSphere.surface m) :
    Φ m c (PiTensorProduct.tprod ℂ fun i => slHighestVector hN (pointWeight hN _ i)) = 0 := by
  have hc : ∀ x, ∃ i : PointIndex OnePointSphere.surface 0,
      c.point (i.map id (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin m)) ∈
        connectedComponent (α := OnePointSphere.surface.surface.carrier) x := fun x =>
    ⟨default, (@PreconnectedSpace.connectedComponent_eq_univ
      OnePointSphere.surface.surface.carrier _
      (inferInstanceAs (PreconnectedSpace OnePointSphere.curve.complexStructure.Curve)) x).symm ▸
        Set.mem_univ _⟩
  rw [hΦ.2.1 0 m _ _ c (c.isExtension_keepPoints _ hc)
    (fun i => slHighestVector hN (pointWeight hN _ i))
    (fun i => slHighestVector hN (pointWeight hN _ i)) (fun _ => rfl) (fun k => k.elim0)
    (fun _ _ => rfl), h, LinearMap.zero_apply]

/-- **The covariantly constant sections of the sphere with one point of weight zero form a
line.** -/
theorem finrank_flatSections_sphere {N : ℕ} (hN : 2 ≤ N) {K : ℕ} :
    Module.finrank ℂ
      (flatSections hN fun _ : OnePointSphere.surface.points => zeroWeight (K := K) hN) = 1 :=
  (finrank_flatSections hN _ OnePointSphere.curve).trans (VacuaTest.finrank_vacua_sphere_zero hN)

/-- **The sphere with one point of weight other than zero has no covariantly constant section
but zero.** -/
theorem flatSections_sphere_eq_bot {N : ℕ} (hN : 2 ≤ N) {K : ℕ} (w : Weight N K) (hw : w.1 ≠ 0) :
    flatSections hN (fun _ : OnePointSphere.surface.points => w) = ⊥ :=
  (flatSections_eq_bot_iff hN _ OnePointSphere.curve).2 (VacuaTest.vacua_sphere_eq_bot hN w hw)

/-- **The sphere with two points has a line of covariantly constant sections for dual weights.** -/
theorem finrank_flatSections_twoPointSphere {N : ℕ} (hN : 2 ≤ N) {K : ℕ}
    (l : TwoPointSphere.surface.points → Weight N K)
    (h : (l (TwoPointSphere.markedPole RoundSphere.pos)).1 =
      dualWeight (l (TwoPointSphere.markedPole RoundSphere.neg)).1) :
    Module.finrank ℂ (flatSections hN l) = 1 :=
  (finrank_flatSections hN l TwoPointSphere.curve).trans
    (VacuaTest.finrank_vacua_twoPointSphere hN l h)

/-- **The sphere with two points has none but zero for weights which are not dual.** -/
theorem flatSections_twoPointSphere_eq_bot {N : ℕ} (hN : 2 ≤ N) {K : ℕ}
    (l : TwoPointSphere.surface.points → Weight N K)
    (h : (l (TwoPointSphere.markedPole RoundSphere.pos)).1 ≠
      dualWeight (l (TwoPointSphere.markedPole RoundSphere.neg)).1) :
    flatSections hN l = ⊥ :=
  (flatSections_eq_bot_iff hN l TwoPointSphere.curve).2
    (VacuaTest.vacua_twoPointSphere_eq_bot hN l h)

/-- Both points of the sphere marked at its poles carry the doublet of `sl(2)`, at level one. -/
def doublet (_ : TwoPointSphere.surface.points) : Weight 2 1 :=
  ⟨fun _ => 1, (QuantumGroup.CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
    ⟨fun _ => zero_le_one, by simp⟩⟩

/-- **Example of a horizontal family that moves**: on the sphere with two doublets some horizontal
family along the dilation of both coordinates by `exp t` is `exp (-E t)` on a tensor of vectors of
energies `1/4 + d i`, for `E` the sum of the energies. -/
theorem exists_isHorizontal_doublet :
    ∃ (Φ : ℝ → Module.Dual ℂ (StateSpace hN doublet 0))
      (u : ∀ i, slModule hN (pointWeight hN doublet i))
      (d : PointIndex TwoPointSphere.surface 0 → ℕ),
      IsHorizontal hN (TwoPointSphere.curve.dilation fun _ => 1) doublet Φ ∧
      (∀ i, sugawaraOperator hN (pointWeight hN doublet i) 0 (u i) = (1 / 4 + d i : ℂ) • u i) ∧
      ∀ t : ℝ, Φ t (PiTensorProduct.tprod ℂ u) =
        Complex.exp (-(∑ i, (1 / 4 + d i : ℂ)) * t) := by
  set c := TwoPointSphere.curve.dilation fun _ => 1
  have : Nontrivial (flatSections hN doublet) := Module.nontrivial_of_finrank_pos
    (finrank_flatSections_twoPointSphere hN doublet (funext fun _ => rfl) ▸ one_pos)
  obtain ⟨Φ, hΦ⟩ := exists_ne (0 : flatSections hN doublet)
  have hv : Φ.1 0 (c 0) ≠ 0 := fun h => hΦ
    ((bijective_vacuumValue hN doublet (c 0)).1 (Subtype.ext h))
  have hw : ∀ i, conformalWeight (pointWeight hN doublet i) = 1 / 4 := fun i => by
    rcases i with p | k
    · norm_num [conformalWeight, pointWeight, doublet]
    · exact k.elim0
  obtain ⟨u, d, hu, hne⟩ : ∃ (u : ∀ i, slModule hN (pointWeight hN doublet i)) (d : _ → ℕ),
      (∀ i, sugawaraOperator hN (pointWeight hN doublet i) 0 (u i) = (1 / 4 + d i : ℂ) • u i) ∧
        Φ.1 0 (c 0) (PiTensorProduct.tprod ℂ u) ≠ 0 := by
    by_contra! h
    refine hv (ext_energyVectors fun u d hu => h u d fun i => (hu i).trans ?_)
    rw [hw]
    norm_num
  set r := Φ.1 0 (c 0) (PiTensorProduct.tprod ℂ u)
  refine ⟨fun t => (r⁻¹ • Φ).1 0 (c t), u, d,
    (r⁻¹ • Φ).2.2.2 0 c (TwoPointSphere.curve.isSmoothPath_dilation _), hu, fun t => ?_⟩
  have hr : (r⁻¹ • Φ).1 0 (c 0) (PiTensorProduct.tprod ℂ u) = 1 := inv_mul_cancel₀ hne
  rw [apply_dilation_of_mem_flatSections (r⁻¹ • Φ).2 TwoPointSphere.curve (fun _ => 1)
    (fun t => exists_isNormalisedConnectionAt _) hu t, hr]
  simp

end Sphere

section Torus

open AlgebraicTopology Manifold.FlatTorus BordismB.SphereTorus

/-- A ray at every point of the torus. -/
def torusRay (_ : Manifold.FlatTorus 2) : Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  MarkedSurface.planeRay 0

/-- The labelling of the torus without marked points. -/
def torusLabel : (markedTorusWith ∅ torusRay).points → LevelLabel hN 1 :=
  fun p => absurd p.2 (Finset.notMem_empty _)

/-- The weights on the torus without marked points. -/
def torusWeight : (markedTorusWith ∅ torusRay).points → Weight 2 1 :=
  fun p => absurd p.2 (Finset.notMem_empty _)

/-- **The twist is seen on tori**: at a positive level no section but zero is covariantly constant
for the subgroups of both circles. -/
theorem flatSections_torus_inf {N : ℕ} {hN : 2 ≤ N} {K : ℕ} (hK : 0 < K)
    (r : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (l : (markedTorusWith ∅ r).points → Weight N K) :
    flatSections hN l (Submodule.span ℤ {windingClassTwo ℤ}) ⊓ flatSections hN l = ⊥ := by
  obtain ⟨c, t, V, ℓ, σ, hc, hV, hσ, h⟩ :=
    QuantisationTheory.TorusConnection.exists_path_flatSections_eq_zero r hN hK l
  have hL : (markedTorusWith ∅ r).surface.IsCupLagrangian (Submodule.span ℤ {windingClassTwo ℤ}) :=
    isIntegralLagrangian_flatTorus_span_windingClassTwo
  exact (Submodule.eq_bot_iff _).2 fun Φ hΦ =>
    h Φ hΦ.2 fun u => hasDerivAt_of_mem_flatSections hL hΦ.1 hc hV hσ u

/-- At level one of `sl(2)` the two circles of a torus have different spaces of sections. -/
theorem flatSections_torus_ne :
    flatSections hN torusWeight (Submodule.span ℤ {windingClassTwo ℤ}) ≠
      flatSections hN torusWeight := by
  intro heq
  have hbot : flatSections hN torusWeight = ⊥ := by
    have h := flatSections_torus_inf (hN := hN) one_pos torusRay torusWeight
    exact (inf_idem _).symm.trans ((congrArg (· ⊓ _) heq.symm).trans h)
  have hl : labelWeight (MarkedSurface.Labeled.mk _ torusLabel) = torusWeight :=
    funext fun p => absurd p.2 (Finset.notMem_empty _)
  obtain ⟨V, e, -⟩ := exists_isVacuaIdentification_level hN 1
  have h := (e (MarkedSurface.Labeled.mk _ torusLabel)).finrank_eq.symm.trans
    (ModularFunctorSanity.finrank_obj_torus V torusRay torusLabel)
  have h' : Module.finrank ℂ (flatSections hN torusWeight) = Nat.card (LevelLabel hN 1) := hl ▸ h
  have : Nonempty (LevelLabel hN 1) := ⟨ModularFunctor.LabelSet.one⟩
  exact (Nat.card_pos (α := LevelLabel hN 1)).ne ((finrank_bot ℂ _).symm.trans
    ((congrArg (fun p : Submodule ℂ _ => Module.finrank ℂ p) hbot).symm.trans h'))

end Torus

section OtherModules

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {K : ℕ} {w : Weight N K} {M : Type*} [AddCommGroup M] [Module ℂ M]
  {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
  {v : M}

/-- An integrable highest weight module is smooth. -/
theorem isSmoothModule_of_highestWeight (h : IsIntegrableHighestWeight N K w ρ v) :
    AffineLaurent.IsSmoothModule ρ :=
  AffineLaurent.isSmoothModule_of_irreducible _ h.2.1 (fun f x hf => h.2.2.1 f hf x) h.2.2.2.2.2

/-- The operator of a vector field on any integrable module of a weight, by Sugawara's
construction on that module. -/
def otherOperator (hN : 2 ≤ N) (h : IsIntegrableHighestWeight N K w ρ v) (ℓ : LaurentSeries ℂ) :
    Module.End ℂ M :=
  haveI : NeZero N := ⟨by omega⟩;
  -LaurentSeries.seriesOperator
    ((AffineLaurent.currents ρ (isSmoothModule_of_highestWeight h)).exists_sugawara_apply_eq_zero
      SpecialLinear.traceForm_nondegenerate (Module.finBasis ℂ (SpecialLinear.sl (Fin N) ℂ))
      (slTraceForm_isSymm N) (h := (N : ℂ))) (single (-1) 1 * ℓ)

/-- An intertwiner carries the operator of a field on the chosen module to that on another. -/
theorem map_fieldOperator (hN : 2 ≤ N) (h : IsIntegrableHighestWeight N K w ρ v)
    (e : slModule hN w ≃ₗ[ℂ] M)
    (he : ∀ u x, e ((slRep hN w).toLieHom u x) = ρ.toLieHom u (e x)) (ℓ : LaurentSeries ℂ)
    (x : slModule hN w) :
    e (fieldOperator hN w ℓ x) = otherOperator hN h ℓ (e x) := by
  have : NeZero N := ⟨by omega⟩
  simp only [fieldOperator, otherOperator, LinearMap.neg_apply, map_neg, neg_inj]
  change e (∑ᶠ n, _ • sugawaraOperator hN w n x) = ∑ᶠ n, _
  refine ((e.toAddEquiv.toAddMonoidHom).map_finsum
    (LaurentSeries.finite_support_coeff_smul (exists_sugawaraOperator_apply_eq_zero hN w) _ x)).trans
    (finsum_congr fun n => ?_)
  refine (e.map_smul _ _).trans (congrArg _ ?_)
  exact map_sugawara _ _ _ _ _ _ e.toLinearMap (fun m y z => he _ z) n x

/-- **The choice of the modules is harmless**: for any other integrable modules of the weights
isomorphisms with the chosen ones keep the highest vectors, carry the vacua to the blocks of the
others, and carry covariant constancy to the same law with Sugawara's operators of the others. -/
theorem exists_equiv_isHorizontal_iff {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface} {m : ℕ}
    (c : ℝ → PointedCurve S m) (l : S.points → Weight N K)
    (L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1))
    [DecidableEq (PointIndex S m)]
    {M : PointIndex S m → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    {ρ : ∀ i, AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N)
      (K : ℂ) (M i)} {v : ∀ i, M i}
    (h : ∀ i, IsIntegrableHighestWeight N K (pointWeight hN l i) (ρ i) (v i)) :
    ∃ e : ∀ i, slModule hN (pointWeight hN l i) ≃ₗ[ℂ] M i,
      (∀ i, e i (slHighestVector hN _) = v i) ∧
      (∀ t (ψ : Module.Dual ℂ (⨂[ℂ] i, M i)),
        ψ ∘ₗ (PiTensorProduct.congr e).toLinearMap ∈ vacua hN (c t) l ↔
          ψ ∈ (conformalRelations (c t).insertion ρ).dualAnnihilator) ∧
      ∀ Ψ : ℝ → Module.Dual ℂ (⨂[ℂ] i, M i),
        IsHorizontal hN c l (fun t => Ψ t ∘ₗ (PiTensorProduct.congr e).toLinearMap) L ↔
          ∀ t V (ℓ : PointIndex S m → LaurentSeries ℂ), PointedCurve.IsMotion c t V ℓ → ∀ b θ,
            (∀ᶠ τ in 𝓝 t, Ghost.IsPreferredFrame (c τ) L (b τ)) → Ghost.IsConnectionForm b t ℓ θ →
              ∀ u, HasDerivAt (fun τ => Ψ τ u)
                (Ψ t (∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
                  (otherOperator hN (h i) (ℓ i))) u) - centralCharge N K / 2 * θ * Ψ t u) t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  choose e he hv using fun i => exists_equiv_slModule hN _ (h i)
  refine ⟨e, hv, fun t ψ => ?_, fun Ψ => ?_⟩
  · rw [vacua, ← map_congr_conformalRelations _ ρ e he (c t).insertion,
      Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator]
    constructor
    · rintro H _ ⟨w, hw, rfl⟩
      exact H w (by convert SetLike.mem_coe.1 hw)
    · exact fun H w hw => H _ ⟨w, SetLike.mem_coe.2 (by convert hw), rfl⟩
  · have key (ℓ : PointIndex S m → LaurentSeries ℂ) (x : StateSpace hN l m) :
        PiTensorProduct.congr e (motionOperator hN l ℓ x) =
          ∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
              (otherOperator hN (h i) (ℓ i))) (PiTensorProduct.congr e x) := by
      simp only [motionOperator, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr (by convert rfl) fun i _ => ?_
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r u =>
        simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.congr_tprod]
        congr 2
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [map_fieldOperator hN (h j) (e j) (he j)]
        · simp [Function.update, hj]
      | add a b ha hb => simp only [map_add, ha, hb]
    constructor
    · intro H t V ℓ hV b θ hb hθ u
      obtain ⟨x, rfl⟩ := (PiTensorProduct.congr e).surjective u
      have h' := H t V ℓ hV b θ hb hθ x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, key] at h'
      exact h'
    · intro H t V ℓ hV b θ hb hθ x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, key]
      exact H t V ℓ hV b θ hb hθ _

end OtherModules

end FarTopology.ConformalBlocks.FlatSectionsTest

end
