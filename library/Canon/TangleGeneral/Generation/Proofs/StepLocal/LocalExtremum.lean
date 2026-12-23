import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Member
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Local extrema of the height are horizontal

Along a curve in a member of a family of bordisms of any dimension the derivative of the height
vanishes at a local extremum, and every tangent vector of the member is the velocity of such a
curve.  So a member does not submerse onto the height there.

## Main results

* `TangleGeneral.Generation.IsHorizontalIn.of_isLocalMinOn`.
* `TangleGeneral.Generation.HasOneExtremum.lt_of_ne`: off the extremum the height is strictly
  beyond its value.
-/

open Set Filter Canon.Bordism HigherBord
open scoped Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
  {n : ℕ} {v : P → FamilyMember (k + 1) 1 K} {ε : ℝ} {s : P}

/-- **A local extremum of the height is horizontal.** -/
theorem IsHorizontalIn.of_isLocalMinOn (hv : IsMemberFamily n v) (hε : ε ≠ 0)
    {e : Canon.Bordism.Ambient (k + 1)} (he : e ∈ (v s).part 0)
    (hmin : IsLocalMinOn (fun y ↦ ε * timeHeight y) ((v s).part 0) e) :
    IsHorizontalIn (v s) e := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  refine ⟨he, fun hsur ↦ ?_⟩
  obtain ⟨e', he', hw⟩ := hsur fun _ ↦ 1
  obtain ⟨⟨x, t⟩, hx⟩ := exists_paramIncl (p := (e, s)) (hN.eq_zero (e, s) he)
  obtain rfl : t = s := congrArg Prod.snd hx
  change e' ∈ paramTangent (F.part 0) (e, t) at he'
  rw [← hx, paramTangent_paramIncl hN.eq_zero] at he'
  obtain ⟨u, hu, rfl⟩ := he'
  have hxS : (x, t) ∈ paramIncl N ⁻¹' F.part 0 :=
    show paramIncl N (x, t) ∈ F.part 0 from hx ▸ he
  obtain ⟨Φ, L, hxΦ, -, hsnd, hs, hs', hmem⟩ := hN.isFibrewiseSubmanifold _ hxS
  rw [(span_tangentConeAt_eq_map hxS hxΦ hsnd hs hs' hmem).1] at hu
  obtain ⟨l, hl, rfl⟩ := hu
  have hΦ : Φ (x, t) = ((Φ (x, t)).1, t) := Prod.ext rfl (hsnd _ hxΦ)
  have htgt : ((Φ (x, t)).1, t) ∈ Φ.target := hΦ ▸ Φ.map_source hxΦ
  let γ : ℝ → (Fin N → ℝ) × (Fin (k + 1) → ℝ) :=
    fun r ↦ (Φ.symm ((Φ (x, t)).1 + r • l, t)).1
  have hγ0 : γ 0 = x := by
    simp only [γ, zero_smul, add_zero]
    rw [← hΦ, Φ.left_inv hxΦ]
  have hline : HasDerivAt (fun r : ℝ ↦ (Φ (x, t)).1 + r • l) l 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const l).const_add (Φ (x, t)).1
  have hγd : HasDerivAt γ (fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ (x, t)) l) 0 := by
    refine (hs'.hasFDerivAt htgt).comp_hasDerivAt_of_eq 0 hline (by simp) |>.congr_deriv ?_
    rw [← hΦ]
  -- the curve stays in the member
  have hcont : Continuous fun r : ℝ ↦ ((Φ (x, t)).1 + r • l, t) := by fun_prop
  have hγmem : ∀ᶠ r in 𝓝 (0 : ℝ), (paramIncl N (γ r, t)).1 ∈ (F.member t).part 0 := by
    filter_upwards [hcont.continuousAt.eventually
      (Φ.open_target.mem_nhds (show ((Φ (x, t)).1 + (0 : ℝ) • l, t) ∈ Φ.target by
        simpa using htgt))] with r hr
    have hback : (γ r, t) = Φ.symm ((Φ (x, t)).1 + r • l, t) :=
      Prod.ext rfl (by rw [← hsnd _ (Φ.map_target hr), Φ.right_inv hr])
    change (γ r, t) ∈ paramIncl N ⁻¹' F.part 0
    rw [hback]
    refine (hmem _ (Φ.map_target hr)).2 ?_
    rw [Φ.right_inv hr]
    exact L.add_mem ((hmem _ hxΦ).1 hxS) (L.smul_mem r hl)
  have hto : Tendsto (fun r ↦ (paramIncl N (γ r, t)).1) (𝓝 0) (𝓝[(F.member t).part 0] e) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hγmem⟩
    have h : ContinuousAt (fun r ↦ (paramIncl N (γ r, t)).1) 0 :=
      (continuous_fst.comp (continuous_paramIncl N)).continuousAt.comp
        (f := fun r ↦ (γ r, t)) (hγd.continuousAt.prodMk continuousAt_const)
    simpa [hγ0, hx] using h.tendsto
  have hlocal : IsLocalMin (fun r ↦ ε * (γ r).2 (Fin.last k)) 0 := by
    filter_upwards [hto.eventually hmin] with r hr
    have h0 : e.2 = x.2 := (congrArg (fun p ↦ p.1.2) hx).symm
    simpa [timeHeight, paramIncl, hγ0, h0] using hr
  have hd : HasDerivAt (fun r ↦ ε * (γ r).2 (Fin.last k))
      (ε * (fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ (x, t)) l).2 (Fin.last k)) 0 :=
    ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (k + 1) → ℝ))).hasFDerivAt
        ).comp_hasDerivAt (0 : ℝ) hγd).const_mul ε
  have h0 := hlocal.hasDerivAt_eq_zero hd
  have h1 : (fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ (x, t)) l).2 (Fin.last k) = 1 :=
    hw _ le_rfl
  exact hε (by simpa [h1] using h0)

/-- Off the extremum of a member with one extremum the height times the sign is strictly above
its value there. -/
theorem HasOneExtremum.lt_of_ne (hv : IsMemberFamily n v) (hε : ε ≠ 0)
    (h : HasOneExtremum ε (v s)) {z y : Canon.Bordism.Ambient (k + 1)}
    (hz : IsExtremumIn ε (v s) z) (hy : y ∈ (v s).part 0) (hyz : y ≠ z) :
    ε * timeHeight z < ε * timeHeight y :=
  lt_of_le_of_ne (h z hz y hy).2 fun heq ↦ hyz <| (h z hz y hy).1 <|
    IsHorizontalIn.of_isLocalMinOn hv hε hy <|
      eventually_nhdsWithin_of_forall fun w hw ↦ heq.ge.trans (h z hz w hw).2

end TangleGeneral.Generation
