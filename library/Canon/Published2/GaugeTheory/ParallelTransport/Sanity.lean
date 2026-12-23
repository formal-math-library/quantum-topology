/-
Tests for the parallel transport of a connection.
-/
import Canon.Gauge.HolonomyRepresentation.Sanity
import Canon.Geometry.Manifold.ChernSimons.Functional
import Canon.Lemmas.Gauge.LieGaugeTransform
import Canon.Published2.GaugeTheory.ParallelTransport
import Canon.Published2.GaugeTheory.PureGauge
import Canon.Topology.PathTransport.Sanity

/-!
# Tests for parallel transport

The parallel transport of a pure gauge connection `g⁻¹ dg` from `x` to `y` is `(g x)⁻¹ * g y`; for
any connection with a parallel transport this holds in every open set on which the connection is
pure gauge.  Along loops the parallel transport gives the holonomy representation, so that a
connection on the plane with holonomy around a circle has none in this sense.  A gauge
transformation multiplies it at both ends.  It is the transport by curves in the Lie group of the
invertible elements.
-/

namespace Published2.GaugeTheory.ParallelTransportSanity

open Gauge Gauge.HolonomyRepresentationSanity Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {K : Type*} [Group K] {φ : K →* 𝔸} {τ : PathTransport M K} {A : Connection I M G}

/-- Example. The parallel transport of a pure gauge connection `A = g⁻¹ dg`, for a map `g` to the
group, is `(g x)⁻¹ * g y` along all the paths from `x` to `y`. -/
theorem exists_isParallelTransport_of_carries_trivial [CompleteSpace 𝔸] (k : M → K)
    (g : GaugeTransformation I M G) (hg : ∀ x, g x = φ (k x))
    (hA : g.Carries (Connection.trivial I M G) A) :
    ∃ τ : PathTransport M K, IsParallelTransport A φ τ ∧
      ∀ {x y : M} (γ : Path x y), τ.toFun γ = (k x)⁻¹ * k y := by
  obtain ⟨τ, hτ⟩ := PathTransport.exists_toFun_eq_inv_mul (X := M) k
  refine ⟨τ, fun {x y} γ hγ => ?_, hτ⟩
  have h := hasHolonomyAlong_pureGauge g hA hγ
  have h1 : Ring.inverse (φ (k x)) = φ (k x)⁻¹ := by
    rw [← mul_one (Ring.inverse _), ← map_one φ, ← mul_inv_cancel (k x), map_mul,
      Ring.inverse_mul_cancel_left _ _ (hg x ▸ g.isUnit' x)]
  rwa [γ.extend_zero, γ.extend_one, hg, hg, h1, ← map_mul, ← hτ γ] at h

/-- Property. Where the connection is pure gauge, `A = u⁻¹ du` on an open set, the parallel
transport along a smooth path in this set from `x` to `y` is `(u x)⁻¹ * u y`: a primitive of the
connection is a potential of the transport. -/
theorem mul_toFun_of_isPureGaugeOn (h : IsParallelTransport A φ τ) {U : Set M} {u : M → 𝔸}
    (hu : IsPureGaugeOn I G A.toFun U u) {x y : M} (γ : Path x y)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) (hU : ∀ t, γ t ∈ U) :
    u x * φ (τ.toFun γ) = u y := by
  have hmem : ∀ t, γ.extend t ∈ U := fun t => hU _
  have hx : IsUnit (u x) := hu.isUnit x (by simpa using hU 0)
  obtain ⟨-, k, -, -, huniq, hk⟩ := h γ hγ
  have h1 := huniq (fun t => Ring.inverse (u x) * u (γ.extend t)) (by
    show Ring.inverse (u x) * u (γ.extend 0) = 1
    rw [γ.extend_zero, Ring.inverse_mul_cancel _ hx]) (fun t ht => by
    have h2 : MDifferentiableAt I 𝓘(ℝ, 𝔸) u (γ.extend t) :=
      (hu.contMDiffOn.contMDiffAt (hu.isOpen.mem_nhds (hmem t))).mdifferentiableAt (by simp)
    let L : ℝ →L[ℝ] 𝔸 :=
      mvfderiv I u (γ.extend t) ∘L mfderivWithin 𝓘(ℝ, ℝ) I γ.extend (Icc 0 1) t
    have h3 : HasFDerivWithinAt (fun s => u (γ.extend s)) L (Icc 0 1) t :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (h2.hasMFDerivAt.comp_hasMFDerivWithinAt t
        ((hγ t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
    refine (h3.hasDerivWithinAt.const_mul (Ring.inverse (u x))).congr_deriv ?_
    show _ * mvfderiv I u (γ.extend t) (mfderivWithin 𝓘(ℝ, ℝ) I γ.extend (Icc 0 1) t (1 : ℝ)) =
      Ring.inverse (u x) * u (γ.extend t) * A (γ.extend t) ![_]
    rw [hu.eq_pureGauge _ (hmem t), mul_assoc]
    congr 1
    exact (Ring.mul_inverse_cancel_left _ _ (hu.isUnit _ (hmem t))).symm)
    (right_mem_Icc.2 zero_le_one)
  have h4 : Ring.inverse (u x) * u y = φ (τ.toFun γ) := by
    rw [hk, ← h1]
    show _ = Ring.inverse (u x) * u (γ.extend 1)
    rw [γ.extend_one]
  rw [← h4, Ring.mul_inverse_cancel_left _ _ hx]

/-- Property. **The holonomy representation.**  The inverses of the parallel transports along the
loops at a point are the holonomy representation of the connection. -/
theorem exists_hasHolonomy_of_isParallelTransport {n : ℕ}
    {A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    {τ : PathTransport M (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    (h : IsParallelTransport A (Matrix.specialUnitaryGroup (Fin n) ℂ).subtype τ) (x₀ : M) :
    ∃ ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin n) ℂ, A.HasHolonomy x₀ ρ ∧
      ∀ p : Path x₀ x₀, ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        (τ.toFun p)⁻¹ := by
  obtain ⟨ρ, hρ⟩ := PathTransport.exists_monoidHom_fundamentalGroup τ x₀
  refine ⟨ρ, fun γ hγ => ?_, hρ⟩
  have h1 := h γ hγ
  rwa [← inv_inv (τ.toFun γ), ← PathTransport.map_symm, ← hρ] at h1

/-- Non-example. The connection `(x / π) dy` on the plane, which is not flat, has no parallel
transport in this sense: its holonomy around the unit circle is not `1`. -/
theorem not_isParallelTransport_planeArea
    (τ : PathTransport (ℝ × ℝ) (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    ¬ IsParallelTransport FurtherTheory.planeArea
      (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype τ := fun h => by
  obtain ⟨ρ, hρ, -⟩ := exists_hasHolonomy_of_isParallelTransport h (1, 0)
  exact plane_not_hasHolonomy ρ hρ

/-- Property. A gauge transformation `g` that carries `A` to `A'` changes the parallel transport
along the paths from `x` to `y` to `(g x)⁻¹ * τ * g y`. -/
theorem exists_isParallelTransport_of_carries [CompleteSpace 𝔸] (h : IsParallelTransport A φ τ)
    {A' : Connection I M G} (k : M → K) (g : GaugeTransformation I M G) (hg : ∀ x, g x = φ (k x))
    (hA : g.Carries A A') :
    ∃ τ' : PathTransport M K, IsParallelTransport A' φ τ' ∧
      ∀ {x y : M} (γ : Path x y), τ'.toFun γ = (k x)⁻¹ * τ.toFun γ * k y := by
  refine ⟨⟨fun {x y} γ => (k x)⁻¹ * τ.toFun γ * k y, fun γ γ' => ?_, fun hγ => ?_⟩,
    fun {x y} γ hγ => ?_, fun _ => rfl⟩
  · rw [τ.map_trans]
    group
  · rw [τ.map_homotopic hγ]
  · have h1 := (h γ hγ).of_carries hA
    have h2 : Ring.inverse (φ (k x)) = φ (k x)⁻¹ := by
      rw [← mul_one (Ring.inverse _), ← map_one φ, ← mul_inv_cancel (k x), map_mul,
        Ring.inverse_mul_cancel_left _ _ (hg x ▸ g.isUnit' x)]
    rwa [γ.extend_zero, γ.extend_one, hg, hg, h2, ← map_mul, ← map_mul] at h1

/-- Property. **The link with the transport in a Lie group.**  Along a smooth curve the parallel
transport is the end of the curve of the Lie group of the invertible elements that transports for
the form of the connection. -/
theorem map_toFun_eq_of_lieGroup [CompleteSpace 𝔸] (h : IsParallelTransport A φ τ) {Γ : ℝ → M}
    (hΓ : ContMDiff 𝓘(ℝ, ℝ) I ∞ Γ) {g : ℝ → 𝔸ˣ}
    (hg : LieGroup.IsParallelTransport 𝓘(ℝ, 𝔸) I
      (fun x => (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)).symm (A x)) Γ g)
    (γ : Path (Γ 0) (Γ 1)) (hγ : ∀ t, γ t = Γ t) : φ (τ.toFun γ) = g 1 := by
  have hext : EqOn γ.extend Γ (Icc 0 1) := fun t ht => by
    rw [γ.extend_apply ht, hγ]
  obtain ⟨-, k, -, -, huniq, hk⟩ := h γ (hΓ.contMDiffOn.congr hext)
  rw [hk]
  refine (huniq (fun t => g t) (by rw [hg.apply_zero, Units.val_one]) (fun t ht => ?_)
    (right_mem_Icc.2 zero_le_one)).symm
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I Γ t := (hΓ t).mdifferentiableAt (by simp)
  have hv : (mfderivWithin 𝓘(ℝ, ℝ) I γ.extend (Icc 0 1) t (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ) I Γ t (1 : ℝ) := by
    rw [mfderivWithin_congr hext (hext ht), mfderivWithin_eq_mfderiv hu hd]
    rfl
  have hA : ∀ x y (v w : E), x = y → v = w →
      A x ![v] = (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)).symm (A y) w := by
    rintro x _ v _ rfl rfl
    exact congrArg (A x) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  have h1 := (Units.hasMFDerivAt_val (𝕜 := ℝ) (g t)).comp t (hg.hasMFDerivAt t)
  have h2 : HasFDerivAt (fun s => (g s : 𝔸)) ((1 : ℝ →L[ℝ] ℝ).smulRight
      ((g t : 𝔸) * A (γ.extend t) ![mfderivWithin 𝓘(ℝ, ℝ) I γ.extend (Icc 0 1) t (1 : ℝ)])) t := by
    refine (hasMFDerivAt_iff_hasFDerivAt.1 h1).congr_fderiv ?_
    rw [hA _ _ _ _ (hext ht) hv]
    exact congrArg ((1 : ℝ →L[ℝ] ℝ).smulRight) (Units.mfderiv_mul_left_apply (𝕜 := ℝ) (g t) 1 _)
  simpa using h2.hasDerivAt.hasDerivWithinAt

end Published2.GaugeTheory.ParallelTransportSanity
