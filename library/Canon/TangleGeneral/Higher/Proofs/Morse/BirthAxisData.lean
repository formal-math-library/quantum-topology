import Canon.TangleGeneral.Higher.Proofs.Birth.Class
import Canon.TangleGeneral.Higher.Proofs.Birth.Form
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthClass

/-!
# The data along the axes of birth members

In a chart of labelled members by the coordinates of a birth member, whose marks read them up to
the axis and make those beyond it orthogonal to them, let the rows after finitely many matrices
pair positively with them where the height is not positive, whatever second derivative between
zero and its own it has along the axis.  Then the data along the axis are in the class of the
pairs of these matrices.

## Main results

* `TangleGeneral.Higher.Member.isPairClass_axisJet_birth`: the data in one frame.
-/

open Set Canon Canon.Bordism HigherBord CobordismLow CobordismGeneral Matrix
open CobordismGeneral.Generation (Coord axisJet rowDir)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.Member

variable {k n l : ℕ} {M : Member k n l} {p : Fin (n + 1)} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {ι : Type*}

/-- The second differential of the jet of a birth height along its axis, in a frame. -/
theorem axisJet_birthHeight_hessian {Lab : Type} {L : Lab} {s : Fin (l + 1) → ℝ}
    (hμ : ContDiff ℝ ∞ μ) {t₀ c : ℝ} {A : Coord (n + 1) →L[ℝ] Coord (n + 1)}
    {Mf : Fin (n + 1) → Coord (n + 1)} (u u' : Coord (n + 1)) :
    (axisJet (fun y ↦ birthHeight p μ (y, s)) p t₀ A Mf L c).1 u u' =
      frameMap Mf u p * frameMap Mf u' p * c +
        ∑ b, 2 * axisSign p b * frameMap Mf u b * frameMap Mf u' b := by
  have hC₁ : ContDiff ℝ ∞ fun y ↦ birthHeight p μ (y, s) :=
    (contDiff_birthHeight hμ).comp (contDiff_id.prodMk contDiff_const)
  rw [Generation.axisJet_hessian, show axisRestriction (fun y ↦ birthHeight p μ (y, s)) p =
    fun t ↦ μ (t, s) from funext fun t ↦ birthHeight_single t s]
  have h := fderiv_fderiv_birthHeight (p := p) hμ (Pi.single p t₀) (frameMap Mf u)
    (frameMap Mf u') s
  rw [fderiv_clm_apply ((hC₁.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
    (by simp) _) (differentiableAt_const _)] at h
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply, Pi.single_eq_same] at h
  rw [h]
  ring

/-- In an orthonormal frame combinations pair as their coefficients. -/
theorem weightedDot_combination {G : InnerProduct (k + (n + 1))}
    {fr : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hf : IsOrthoFrame G fr)
    (u u' : Fin (n + 1) → ℝ) :
    weightedDot G (∑ i, u i • coordVector (k := k) (fr i))
      (∑ i, u' i • coordVector (k := k) (fr i)) = u ⬝ᵥ u' := by
  rw [weightedDot_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedDot_comm, weightedDot_sum_left]
  simp [hf.weightedDot_eq]

/-- **The data of a birth member in one frame**: for a mark and vectors of the plane reading its
coordinates up to the axis, the jet along the axis is in the class of the pairs, with each second
derivative between zero and its own. -/
theorem isPairClass_axisJet_birth {s : Fin (l + 1) → ℝ} (hμ : ContDiff ℝ ∞ μ)
    {f : Coord (n + 1) → ℝ} (hF : ∀ y, f y = birthHeight p μ (y, s)) {t₀ : ℝ} {w : Mark k n}
    (E : Coord (n + 1) →L[ℝ] Canon.Bordism.Ambient (n + 1)) (A : Coord (n + 1) →L[ℝ] Coord (n + 1))
    (hdir : ∀ u, horizontal k n (fun r ↦ Real.exp (w.2.2 r / 2) * coordVector (k := k) (E u) r) =
      M.dir s u)
    (hread : ∀ b, b ≤ p → ∀ u, w.1 b ⬝ᵥ coordVector (k := k) (E u) = u b)
    (horth : ∀ u u', (∀ b, b ≤ p → u b = 0) → (∀ b, p < b → u' b = 0) →
      weightedDot w.2.1 (coordVector (k := k) (E u)) (coordVector (k := k) (E u')) = 0)
    (hthird : 0 < iteratedDeriv 3 (fun t ↦ μ (t, s)) t₀)
    {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hpair : ∀ c ∈ uIcc 0 (deriv (deriv fun t ↦ μ (t, s)) t₀), c ≤ 0 → ∀ i τ, τ ≠ 0 →
        τ p ^ 2 * c + ∑ b, 2 * axisSign p b * τ b ^ 2 ≤ 0 → ((p : ℕ) = n → τ 0 = 0) →
          0 < ∑ b : Fin ((p : ℕ) + 1),
            birthRows M (g i) LinearMap.id s τ (rowDir b) * τ (b.castLE p.isLt))
    {Mf : Fin (n + 1) → Coord (n + 1)} (hf : IsOrthoFrame w.2.1 fun i ↦ E (Mf i)) {c : ℝ}
    (hc : c ∈ uIcc 0 (deriv (deriv (axisRestriction f p)) t₀)) :
    IsPairClass g p (ofJet (axisJet f p t₀ A Mf (slopeLabels w fun i ↦ E (Mf i)) c)) := by
  -- the positions of the vectors of the plane
  let T : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (k + (n + 1)) → ℝ :=
    (LinearMap.snd ℝ (ℕ → ℝ) (Fin (k + (n + 1)) → ℝ)) ∘ₗ
      (prependTimesEquiv k (n + 1)).symm.toLinearEquiv.toLinearMap ∘ₗ E.toLinearMap
  have hT : ∀ u, coordVector (k := k) (E u) = T u :=
    fun _ ↦ rfl
  let fr := fun i ↦ E (Mf i)
  have hsum : ∀ u, ∑ i, u i • coordVector (k := k) (fr i) = T (frameMap Mf u) := fun u ↦ by
    simp [fr, hT, frameMap_apply, map_sum, map_smul]
  have hinj : Function.Injective (frameMap Mf).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun u hu ↦ eq_zero_of_coordVector (w := w) hf <| by
      rw [hsum, show frameMap Mf u = 0 from hu, map_zero]
  let L := LinearEquiv.ofBijective _ ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hL : ∀ u, L u = frameMap Mf u := fun _ ↦ rfl
  have hfun : f = fun y ↦ birthHeight p μ (y, s) := funext hF
  have hres : axisRestriction f p = fun t ↦ μ (t, s) := funext fun t ↦
    (hF _).trans (birthHeight_single t s)
  rw [hres] at hc
  set jet := axisJet f p t₀ A Mf (slopeLabels w fr) c
  have hH : ∀ u u', (ofJet jet).hessian u u' =
      L u p * L u' p * c + ∑ b, 2 * axisSign p b * L u b * L u' b := fun u u' ↦ by
    show jet.1 u u' = _
    simp only [jet, hfun, hL, axisJet_birthHeight_hessian hμ]
  have hreg : ∀ g' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ,
      (slopeData g' (ofJet jet)).IsRegular := fun g' ↦
    Generation.isRegular_ofJet (⟨slopeJet g' jet, fun u u' ↦ by
      show (ofJet jet).hessian u u' = (ofJet jet).hessian u' u
      rw [hH, hH]
      exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun b _ ↦ by ring)⟩ :
        SymmetricJet (n + 1))
  have hC : ∀ u, (ofJet jet).cubic u =
      L u p ^ 3 * iteratedDeriv 3 (fun t ↦ μ (t, s)) t₀ := fun u ↦ by
    show jet.2.1 u u u = _
    rw [Generation.axisJet_cubic, hres, hL, mul_comm]
  have hlab : ∀ b, b ≤ p → ∀ u, (ofJet jet).label.1 b ⬝ᵥ u = L u b := fun b hb u ↦ by
    rw [hL, ← hread b hb (frameMap Mf u), hT, ← hsum, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [jet, axisJet, ofJet, slopeLabels, readLabels, fr, dotProduct_smul, mul_comm]
  have hdot : ∀ u u', (∀ b, b ≤ p → L u b = 0) → (∀ b, p < b → L u' b = 0) → u ⬝ᵥ u' = 0 :=
    fun u u' hu hu' ↦ by
      rw [← horth (L u) (L u') hu hu', hT, hT, hL, hL, ← hsum, ← hsum,
        weightedDot_combination hf]
  refine ⟨?_, fun i ↦ (hasSlope_of_axis (rows := birthRows M (g i) LinearMap.id s)
    (hreg (g i)) L hH (fun _ u _ ↦ hC u) hlab hdot (fun u ↦ ?_) (fun _ ↦ hthird)
    fun hc0 ↦ hpair c hc hc0 i).2⟩
  · obtain ⟨hneg, hpos, hbirth⟩ := classes_of_axis (hreg 1) L hH (fun _ u _ ↦ hC u) hlab
    rcases lt_trichotomy c 0 with h | h | h
    · exact Or.inl ⟨_, le_rfl, hneg h⟩
    · exact Or.inr ⟨_, Nat.lt_succ_self _, hbirth h (hthird)⟩
    · exact Or.inl ⟨_, Nat.le_succ _, hpos h⟩
  · funext b
    show frameMap (rowVectors (g i) (ofJet jet).label.2) u b = _
    have hF' : ∀ j, (ofJet jet).label.2 j = horizontal k n fun r ↦
        Real.exp (w.2.2 r / 2) * coordVector (k := k) (fr j) r := fun _ ↦ rfl
    rw [frameMap_apply, Finset.sum_apply]
    induction b using Fin.lastCases with
    | last => simp [birthRows, rowVectors]
    | cast b =>
      have hN : M.dir s (L u) = ∑ j, u j • (ofJet jet).label.2 j := by
        rw [← hdir, hT, hL, ← hsum]
        funext r
        simp [hF', horizontal, Finset.sum_apply, Finset.mul_sum, mul_left_comm]
      simp [birthRows, rowVectors, hN, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply]

end TangleGeneral.Higher.Member
