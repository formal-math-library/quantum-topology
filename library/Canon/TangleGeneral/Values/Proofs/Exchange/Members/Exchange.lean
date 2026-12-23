import Canon.CobordismGeneral.Generation.Proofs.Exports.ExchangeModels
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Family

/-!
# The members of the exchange as tangles

The sheared function of the exchange, with signed squares in the earlier times of the plane, is a
height over the plane of the last two horizontal times.  On the strips of the exchange, with a
parameter varying in a vector space, a choice of vertices is a model of tangles in three
directions as soon as inner rows are used only at the ends `± 1` of the parameter and each cut
only over rows where it may be used.

## Main definitions

* `TangleGeneral.Values.exchangeSolid`: the strips of the exchange.
* `TangleGeneral.Values.exchangeHeight`: the function.

## Main results

* `TangleGeneral.Values.isSolidModel_exchange`: **the members of the exchange are tangles.**
-/

open CategoryTheory Set Function CobordismGeneral.Generation
open CobordismLow (MovingGrid)
open Canon.Bordism (fibreDeriv)
open CobordismGeneral.Sites.ExchangePlane (sheared time abs_sheared_le)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : E → ℝ}
  {K K' : Fin 3 → SimplexCategory}

/-- The function of the exchange with a parameter. -/
def exchangeHeight (σ : E → ℝ) (z : (Fin 2 → ℝ) × E) : ℝ :=
  sheared (σ z.2) (z.1 0) (z.1 1)

/-- **The strips of the exchange**, the cuts moving with a parameter in `[-1, 1]`. -/
def exchangeSolid (σ : E → ℝ) (hσ : ContDiff ℝ ∞ σ) (hσ₁ : ∀ p, |σ p| ≤ 1)
    (K : Fin 3 → SimplexCategory) : SolidGrid E K where
  lo r y p := (1 - σ p) / 2 * (directionStrips 0 leftCuts exchangeRows r).lo y +
    (1 + σ p) / 2 * (directionStrips 0 rightCuts exchangeRows r).lo y
  hi r y p := (1 - σ p) / 2 * (directionStrips 0 leftCuts exchangeRows r).hi y +
    (1 + σ p) / 2 * (directionStrips 0 rightCuts exchangeRows r).hi y
  contDiff_lo _ _ := by fun_prop
  contDiff_hi _ _ := by fun_prop
  lo_lt_hi r y p :=
    (stripGrid (P := E) (j := 0) (fun r ↦ (K r).len) leftCuts rightCuts exchangeRows
      ⟨σ, hσ.continuous⟩ hσ₁).lo_lt_hi r y p
  monotone_lo r p :=
    (stripGrid (P := E) (j := 0) (fun r ↦ (K r).len) leftCuts rightCuts exchangeRows
      ⟨σ, hσ.continuous⟩ hσ₁).monotone_lo r p
  monotone_hi r p :=
    (stripGrid (P := E) (j := 0) (fun r ↦ (K r).len) leftCuts rightCuts exchangeRows
      ⟨σ, hσ.continuous⟩ hσ₁).monotone_hi r p

/-- **The members of the exchange are tangles.** A choice of vertices gives a model when inner
rows are used only at the ends `± 1` of the parameter and each cut only over rows where it may be
used. -/
theorem isSolidModel_exchange (hσ : ContDiff ℝ ∞ σ) (hσ₁ : ∀ p, |σ p| ≤ 1) (θ : K' ⟶ K)
    (hrows : ∀ y, ((θ 1).toOrderHom y : ℕ) ∈ Icc 1 2 → ∀ p, σ p = 1 ∨ σ p = -1)
    (hcuts : ∀ y, ((θ 0).toOrderHom y : ℕ) ∈ Icc 1 2 → ∀ p,
      IsCutAt (j := 0) (σ p) ((θ 0).toOrderHom y) fun r ↦ (θ r).toOrderHom) :
    IsSolidModel ((exchangeSolid σ hσ hσ₁ K).reindex θ) (exchangeHeight σ) := by
  let σc : C(E, ℝ) := ⟨σ, hσ.continuous⟩
  let B : C(E, FramingSpace (0 + 2) (0 + 3)) := ContinuousMap.const _
    ⟨fun i ↦ Pi.single i.castSucc 1, (Pi.linearIndependent_single_one (Fin 3) ℝ).comp _
      (Fin.castSucc_injective _)⟩
  have h := isPlanarModel_exchangeFace (σ := σc) (hσ := hσ₁) (B := B)
    (fun r ↦ (θ r).toOrderHom) (c := 0) (Nat.zero_le _) hrows hcuts
  have hq : ContDiff ℝ ∞ (exchangeHeight σ) := by
    unfold exchangeHeight sheared time
    fun_prop
  obtain ⟨-, hwindow, -, hbound⟩ :=
    exchangeFace_bounds (σ := σc) (hσ := hσ₁) fun r ↦ (θ r).toOrderHom
  have hd : ∀ (z : Fin 2 → ℝ) (p : E) (v : Fin 2 → ℝ),
      fibreDeriv (exchangeProfile σc) (z, p) v = fderiv ℝ (exchangeHeight σ) (z, p) (v, 0) :=
    fun z p v ↦ by
      have e : HasFDerivAt (fun w ↦ exchangeHeight σ (w, p)) _ z :=
        HasFDerivAt.comp (g := exchangeHeight σ) z (hq.differentiable (by simp) (z, p)).hasFDerivAt
          (hasFDerivAt_prodMk_left z p)
      exact congrArg (· v) e.fderiv
  have hbox : ∀ p, ∀ z ∈ ((exchangeSolid σ hσ hσ₁ K).reindex θ).box p, z ∈ planeSpan (j := 0)
      ((exchangeGrid (fun r ↦ (K r).len) σc hσ₁).reindex fun r ↦ (θ r).toOrderHom) p :=
    fun p z hz ↦ Fin.forall_fin_two.2 ⟨hz 0, hz 1⟩
  exact
    { smooth := hq
      bound := fun p z hz ↦ by
        have hb := hbound p z (hbox p z hz)
        exact (abs_sheared_le (hσ₁ p) hb.1 hb.2).trans (by norm_num)
      window := fun p ↦ ⟨le_trans (by norm_num) (hwindow p).1,
        (hwindow p).2.trans (by norm_num)⟩
      first_plane := fun y p z hz hy ↦ h.first_plane y p z (hbox p z hz) hy
      second_plane := fun y p z hz hy e ↦ h.second_plane y p z (hbox p z hz) hy ((hd z p _).trans e)
      critical := fun y p z hz e ↦ h.critical y p z (hbox p z hz) (ContinuousLinearMap.coe_injective
        (LinearMap.pi_ext' fun r ↦ LinearMap.ext_ring (((hd z p _).trans (e r)).trans rfl))) }

end TangleGeneral.Values
