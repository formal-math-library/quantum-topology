import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopy of framed links is given by one smooth family

Smooth families of framed links can be inverted and, after their parameters have been made
constant near the junction, concatenated. So the relation of being joined by one family is an
equivalence and coincides with isotopy.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a reparametrised curve. -/
lemma curveVelocity_comp {γ : ℝ → M} {h : ℝ → ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ (h t)) (hh : DifferentiableAt ℝ h t) :
    curveVelocity I (γ ∘ h) t = deriv h t • curveVelocity I γ (h t) := by
  rw [curveVelocity, mfderiv_comp t hγ hh.mdifferentiableAt]
  show mfderiv 𝓘(ℝ) I γ (h t) (mfderiv 𝓘(ℝ) 𝓘(ℝ) h t (1 : ℝ)) = _
  have : mfderiv 𝓘(ℝ) 𝓘(ℝ) h t (1 : ℝ) = deriv h t • (show TangentSpace 𝓘(ℝ) (h t) from
      (1 : ℝ)) := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := h) (x := t)).trans (mul_one _).symm
  exact (congrArg _ this).trans (ContinuousLinearMap.map_smul _ _ _)

variable [IsManifold I ∞ M]

namespace IsFramedLinkBand

/-- Renumbering the components and reparametrising each by a bijection of the line that commutes
or anticommutes with the unit translation keeps a framed link. -/
lemma reparam {m n : ℕ} {band : Fin n → ℝ → TangentBundle I M} (hb : IsFramedLinkBand band)
    {σ : Fin m → Fin n} (hσ : Function.Injective σ) {u : Fin m → ℝ → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hu' : ∀ i t, deriv (u i) t ≠ 0) {d : Fin m → ℝ}
    (hd : ∀ i, d i = 1 ∨ d i = -1) (hud : ∀ i t, u i (t + 1) = u i t + d i) :
    IsFramedLinkBand fun i t => band (σ i) (u i t) := by
  have hper : ∀ i (y : ℝ), band (σ i) (y + d i) = band (σ i) y := fun i y => by
    rcases hd i with h | h <;> rw [h]
    · exact hb.periodic (σ i) y
    · rw [← sub_eq_add_neg]; exact (hb.periodic (σ i)).sub_eq y
  have hinj : ∀ i, Function.Injective (u i) := fun i a b hab => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero h (hu i).continuous.continuousOn hab
      exact hu' i c hc
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero h (hu i).continuous.continuousOn hab.symm
      exact hu' i c hc
  have hint : ∀ i t (k : ℤ), u i (t + k) = u i t + k * d i := fun i t k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ q ih => push_cast at ih ⊢; rw [← add_assoc, hud, ih]; ring
    | pred q ih =>
      push_cast at ih ⊢
      have := hud i (t + (-(q : ℝ) - 1))
      rw [show t + (-(q : ℝ) - 1) + 1 = t + -(q : ℝ) by ring, ih] at this
      linear_combination -this
  refine ⟨fun i => (hb.smooth (σ i)).comp (contMDiff_iff_contDiff.2 (hu i)),
    fun i t => by rw [hud, hper], fun i j s t hst => ?_, fun i t => ?_⟩
  · obtain ⟨hij, k, hk⟩ := hb.injective _ _ _ _ hst
    obtain rfl := hσ hij
    refine ⟨rfl, ?_⟩
    rcases hd i with h | h
    · exact ⟨k, hinj i (by rw [hk, hint, h, mul_one])⟩
    · exact ⟨-k, hinj i (by rw [hk, hint, h]; push_cast; ring)⟩
  · have hγ : MDifferentiableAt 𝓘(ℝ) I (fun y => (band (σ i) y).proj) (u i t) :=
      (hb.contMDiff_proj (σ i)).mdifferentiableAt (by simp)
    have hv := curveVelocity_comp hγ ((hu i).differentiable (by simp) t)
    have h2 := (hb.independent (σ i) (u i t)).units_smul ![Units.mk0 _ (hu' i t), 1]
    show LinearIndependent ℝ ![curveVelocity I ((fun y => (band (σ i) y).proj) ∘ u i) t, _]
    rw [hv]
    have e : (![deriv (u i) t • curveVelocity I (fun y => (band (σ i) y).proj) (u i t),
        (band (σ i) (u i t)).2] : Fin 2 → TangentSpace I (band (σ i) (u i t)).proj) =
        ![Units.mk0 (deriv (u i) t) (hu' i t), 1] •
          ![curveVelocity I (fun y => (band (σ i) y).proj) (u i t), (band (σ i) (u i t)).2] := by
      funext j
      fin_cases j <;> simp [Units.smul_def]
    exact e ▸ h2

/-- Renumbering the components and reversing some of them keeps a framed link. -/
lemma reindex {m n : ℕ} {band : Fin n → ℝ → TangentBundle I M} (hb : IsFramedLinkBand band)
    {σ : Fin m → Fin n} (hσ : Function.Injective σ) (r : Fin m → Bool) :
    IsFramedLinkBand fun i t => band (σ i) (if r i then -t else t) := by
  refine hb.reparam hσ (d := fun i => if r i then -1 else 1) (fun i => ?_) (fun i t => ?_)
    (fun i => ?_) (fun i t => ?_) <;> cases r i <;>
    simp [deriv_neg'', contDiff_fun_id, contDiff_neg, add_comm]

end IsFramedLinkBand

namespace FramedLink

lemma IsotopyStep.refl (L : FramedLink I M) : L.IsotopyStep L :=
  ⟨Equiv.refl _, fun _ => false, fun i p => L.band i p.2,
    fun i => (L.isFramedLinkBand.smooth i).comp (contMDiff_iff_contDiff.2 contDiff_snd),
    fun _ => L.isFramedLinkBand, fun _ _ => rfl, fun _ _ => rfl⟩

lemma IsotopyStep.symm {L L' : FramedLink I M} (h : L.IsotopyStep L') : L'.IsotopyStep L := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := h
  refine ⟨e.symm, fun i => r (e.symm i),
    fun i p => Φ (e.symm i) (1 - p.1, if r (e.symm i) then -p.2 else p.2), fun i => ?_, fun s => ?_,
    fun i t => ?_, fun i t => ?_⟩
  · refine (hs _).comp (contMDiff_iff_contDiff.2 ?_)
    cases r (e.symm i) <;> simp <;> fun_prop
  · exact (hb (1 - s)).reindex e.symm.injective _
  · have := h1 (e.symm i) (if r (e.symm i) then -t else t)
    simp only [sub_zero]
    rw [this, e.apply_symm_apply]
    cases r (e.symm i) <;> simp
  · simpa using h0 _ _

lemma IsotopyStep.trans {L L' L'' : FramedLink I M} (h : L.IsotopyStep L')
    (h' : L'.IsotopyStep L'') : L.IsotopyStep L'' := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := h
  obtain ⟨e', r', Ψ, hs', hb', h0', h1'⟩ := h'
  let a : ℝ → ℝ := fun s => Real.smoothTransition (3 * s)
  let b : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 2)
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hbb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
  let F : Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun i p => Φ i (a p.1, p.2)
  let G : Fin L.numComponents → ℝ × ℝ → TangentBundle I M :=
    fun i p => Ψ (e i) (b p.1, if r i then -p.2 else p.2)
  have hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (F i) := fun i =>
    (hs i).comp (contMDiff_iff_contDiff.2 ((ha.comp contDiff_fst).prodMk contDiff_snd))
  have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (G i) := fun i => by
    refine (hs' _).comp (contMDiff_iff_contDiff.2 ?_)
    cases r i <;> simp <;> fun_prop
  have hmid : ∀ i p, 1 / 3 < p.1 → p.1 < 2 / 3 → F i p = G i p := fun i p l u => by
    simp only [F, G, a, b, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 3 * p.1),
      Real.smoothTransition.zero_of_nonpos (by linarith : 3 * p.1 - 2 ≤ 0)]
    rw [h1, h0']
  refine ⟨e.trans e', fun i => xor (r i) (r' (e i)),
    fun i p => if p.1 ≤ 1 / 2 then F i p else G i p, fun i p => ?_, fun s => ?_, fun i t => ?_,
    fun i t => ?_⟩
  · rcases lt_or_ge p.1 (2 / 3) with hp | hp
    · refine (hF i p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
      split_ifs with hq'
      · rfl
      · exact (hmid i q (by linarith) hq).symm
    · refine (hG i p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (1 / 3 : ℝ) < p.1 by linarith)] with q hq
      split_ifs with hq'
      · exact hmid i q hq (by linarith)
      · rfl
  · by_cases h2 : s ≤ 1 / 2
    · simpa only [h2, if_true] using hb (a s)
    · simpa only [h2, if_false] using (hb' (b s)).reindex e.injective r
  · simp only [F, a, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero,
      Real.smoothTransition.zero]
    exact h0 i t
  · simp only [G, b, if_neg (by norm_num : ¬(1 : ℝ) ≤ 1 / 2)]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), h1']
    rcases Bool.eq_false_or_eq_true (r i) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (r' (e i)) with hy | hy <;> simp [hx, hy]

variable (I M) in
lemma isotopyStep_equivalence : Equivalence (IsotopyStep (I := I) (M := M)) :=
  ⟨IsotopyStep.refl, IsotopyStep.symm, IsotopyStep.trans⟩

/-- Two links are isotopic iff one smooth family of framed links joins them. -/
lemma isIsotopic_iff_isotopyStep {L L' : FramedLink I M} :
    L.IsIsotopic L' ↔ L.IsotopyStep L' :=
  (isotopyStep_equivalence I M).eqvGen_iff

/-- Isotopic links have equally many components. -/
lemma IsIsotopic.numComponents_eq {L L' : FramedLink I M} (h : L.IsIsotopic L') :
    L.numComponents = L'.numComponents := by
  obtain ⟨e, -⟩ := isIsotopic_iff_isotopyStep.1 h
  simpa using Fintype.card_congr e

end FramedLink

end Canon
