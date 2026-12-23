import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Contractible

/-!
# A framed link is determined up to isotopy by its framed points

In a Hausdorff manifold two framed links with the same framed points differ by a renumbering of
the components and smooth changes of parameter, so they are isotopic. Consequently a disjoint
union of two links is unique up to isotopy.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Function

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth curve has a smooth left inverse near each point where its velocity is non-zero. -/
lemma exists_contMDiffAt_leftInverse {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {u₀ : ℝ}
    (hv : curveVelocity I γ u₀ ≠ 0) :
    ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ ψ (γ u₀) ∧ ∀ᶠ u in 𝓝 u₀, ψ (γ u) = u := by
  set κ := extChartAt I (γ u₀)
  have hκ : ContMDiffAt I 𝓘(ℝ, E) ∞ κ (γ u₀) := contMDiffAt_extChartAt
  have hc : ContDiffAt ℝ ∞ (κ ∘ γ) u₀ := contMDiffAt_iff_contDiffAt.1 (hκ.comp u₀ (hγ u₀))
  have hd : deriv (κ ∘ γ) u₀ ≠ 0 := by
    have h : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (κ ∘ γ) u₀ (1 : ℝ) =
        mfderiv I 𝓘(ℝ, E) κ (γ u₀) (curveVelocity I γ u₀) := by
      rw [curveVelocity, mfderiv_comp u₀ (hκ.mdifferentiableAt (by simp))
        ((hγ u₀).mdifferentiableAt (by simp))]
      rfl
    rw [mfderiv_eq_fderiv] at h
    change fderiv ℝ (κ ∘ γ) u₀ 1 = _ at h
    rw [fderiv_apply_one_eq_deriv] at h
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (γ u₀))
    rw [show deriv (κ ∘ γ) u₀ = e (curveVelocity I γ u₀) from h.trans (by rw [← he]; rfl)]
    exact fun h0 => hv (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hd
  set g := fun u => l (κ (γ u)) with hg
  have hg' : ContDiffAt ℝ ∞ g u₀ := l.contDiff.contDiffAt.comp u₀ hc
  have hgd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) u₀ := by
    have h1 : HasDerivAt g 1 u₀ := hl ▸ l.hasFDerivAt.comp_hasDerivAt u₀
      (hc.differentiableAt (by simp)).hasDerivAt
    refine h1.hasFDerivAt.congr_fderiv ?_
    ext; simp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨fun x => hg'.localInverse hgd hn (l (κ x)),
    (hg'.to_localInverse hgd hn).contMDiffAt.comp (γ u₀)
      (l.contDiff.contMDiff.contMDiffAt.comp _ hκ),
    (hg'.hasStrictFDerivAt' hgd hn).eventually_left_inverse⟩

/-- A smooth regular curve on the line running inside a closed curve that meets no point twice
within a period is that curve after a smooth change of parameter without critical points. -/
lemma exists_lift_of_range_subset [T2Space M] {γ γ' : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hγ' : ContMDiff 𝓘(ℝ) I ∞ γ') (hp' : Periodic γ' 1)
    (hv : ∀ t, curveVelocity I γ t ≠ 0) (hv' : ∀ t, curveVelocity I γ' t ≠ 0)
    (hinj' : ∀ s t, γ' s = γ' t → ∃ k : ℤ, t = s + k) (h : Set.range γ ⊆ Set.range γ') :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t, γ' (F t) = γ t) ∧ ∀ t, deriv F t ≠ 0 := by
  -- the curve `γ'` is an embedded circle
  have hper : Periodic (γ') 1 := hp'
  set G : AddCircle (1 : ℝ) → M := hper.lift with hG
  have hGc : Continuous G := hγ'.continuous.quotient_liftOn' _
  have hGi : Injective G := fun a b => by
    induction a using QuotientAddGroup.induction_on with
    | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      intro hab
      obtain ⟨k, hk⟩ := hinj' a b hab
      exact (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
        ⟨k, by rw [hk, zsmul_one]; ring⟩))
  have hemb := (hGc.isClosedEmbedding hGi).isEmbedding
  have hmem : ∀ t, γ t ∈ Set.range G := fun t => by
    obtain ⟨w, hw⟩ := h ⟨t, rfl⟩
    exact ⟨(w : AddCircle (1 : ℝ)), hw⟩
  choose f hf using hmem
  have hfc : Continuous f :=
    hemb.continuous_iff.2 (by rw [show G ∘ f = γ from funext hf]
                              exact hγ.continuous)
  -- lift to the line
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨f, hfc⟩ 0 a ha
  have hu : ∀ t, γ' (F t) = γ t := fun t => by
    rw [← hf t, show f t = ((F t : ℝ) : AddCircle (1 : ℝ)) from (congrFun hF t).symm]; rfl
  have hsmooth : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun t₀ => by
    obtain ⟨ψ, hψ, hleft⟩ := exists_contMDiffAt_leftInverse hγ'
      (hv' (F t₀))
    rw [hu t₀] at hψ
    refine (contMDiffAt_iff_contDiffAt.1 (hψ.comp t₀
        (hγ t₀))).congr_of_eventuallyEq
      ?_
    filter_upwards [F.continuous.continuousAt.eventually hleft] with t ht
    rw [comp_apply, ← hu t, ht]
  have hder : ∀ t, deriv F t ≠ 0 := fun t h0 => by
    refine hv t ?_
    have hv := curveVelocity_comp (I := I) (γ := γ') (h := F)
      (hγ'.mdifferentiableAt (by simp)) (hsmooth.differentiable (by simp) t)
    rw [show γ' ∘ F = γ from funext hu, h0, zero_smul] at hv
    exact hv
  exact ⟨F, hsmooth, hu, hder⟩

/-- A smooth closed curve of period one running inside another and meeting no point twice
within a period is a smooth reparametrisation of it by a bijection of degree `±1`. -/
lemma exists_reparam_of_range_subset [T2Space M] {γ γ' : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hγ' : ContMDiff 𝓘(ℝ) I ∞ γ') (hp : Periodic γ 1) (hp' : Periodic γ' 1)
    (hv : ∀ t, curveVelocity I γ t ≠ 0) (hv' : ∀ t, curveVelocity I γ' t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k)
    (hinj' : ∀ s t, γ' s = γ' t → ∃ k : ℤ, t = s + k) (h : Set.range γ ⊆ Set.range γ') :
    ∃ (u : ℝ → ℝ) (d : ℝ), (∀ t, γ' (u t) = γ t) ∧ ContDiff ℝ ∞ u ∧
      ((d = 1 ∧ ∀ t, 0 < deriv u t) ∨ (d = -1 ∧ ∀ t, deriv u t < 0)) ∧
      ∀ t, u (t + 1) = u t + d := by
  obtain ⟨F, hsmooth, hu, hder⟩ :=
    exists_lift_of_range_subset hγ hγ' hp' hv hv' hinj' h
  have hshift : ∀ t, ∃ k : ℤ, F (t + 1) = F t + k := fun t =>
    hinj' _ _ (((hu t).trans ((hp t).symm)).trans (hu (t + 1)).symm)
  choose k hk using hshift
  have hkc : Continuous k := Int.isClosedEmbedding_coe_real.continuous_iff.2 <| by
    rw [show ((↑) : ℤ → ℝ) ∘ k = fun t => F (t + 1) - F t from funext fun t => by simp [hk]]
    exact (hsmooth.continuous.comp (continuous_id.add continuous_const)).sub hsmooth.continuous
  have hk0 : ∀ t, F (t + 1) = F t + k 0 := fun t => by
    rw [hk t, PreconnectedSpace.constant (α := ℝ) inferInstance hkc]
  -- the degree is one in absolute value
  have hone : k 0 = 1 ∨ k 0 = -1 := by
    by_contra hne
    push Not at hne
    have hk00 : k 0 ≠ 0 := fun h0 => by
      obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero (show (0 : ℝ) < 0 + 1 by norm_num)
        hsmooth.continuous.continuousOn (by have := hk0 0; rw [h0] at this; simpa using this.symm)
      exact hder c hc
    obtain ⟨v, hv, hvk⟩ : ∃ v : ℤ, v ∈ ({1, -1} : Set ℤ) ∧
        (F 0 + v : ℝ) ∈ Set.uIoo (F 0) (F (0 + 1)) := by
      rcases lt_or_gt_of_ne hk00 with hneg | hpos
      · refine ⟨-1, by simp, Set.mem_uIoo_of_gt ?_ ?_⟩
        · rw [hk0]; exact_mod_cast (add_lt_add_iff_left (F 0)).2
            (show (k 0 : ℝ) < ((-1 : ℤ) : ℝ) by exact_mod_cast (by omega : k 0 < -1))
        · push_cast; linarith
      · refine ⟨1, by simp, Set.mem_uIoo_of_lt (by push_cast; linarith) ?_⟩
        rw [hk0]; exact_mod_cast (add_lt_add_iff_left (F 0)).2
          (show ((1 : ℤ) : ℝ) < (k 0 : ℝ) by exact_mod_cast (by omega : 1 < k 0))
    have hIoo : (F 0 + v : ℝ) ∈ F '' Set.Ioo 0 (0 + 1) := by
      rcases le_total (F 0) (F (0 + 1)) with h | h
      · exact intermediate_value_Ioo (by norm_num) hsmooth.continuous.continuousOn
          (by rwa [Set.uIoo_of_le h] at hvk)
      · exact intermediate_value_Ioo' (by norm_num) hsmooth.continuous.continuousOn
          (by rwa [Set.uIoo_of_ge h] at hvk)
    obtain ⟨c, hc, hcF⟩ := hIoo
    have : γ 0 = γ c := by
      rw [← hu, ← hu, hcF]
      simpa using (hp'.int_mul v (F 0)).symm
    obtain ⟨q, hq⟩ := hinj 0 c this
    rw [zero_add] at hq
    have h1 : (0 : ℤ) < q := by exact_mod_cast hq ▸ hc.1
    have h2 : (q : ℝ) < 1 := by simpa [hq] using hc.2
    exact absurd (by exact_mod_cast h2 : q < 1) (by omega)
  have hcd : Continuous (deriv F) := hsmooth.continuous_deriv (by simp)
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope F (show (0 : ℝ) < 0 + 1 by norm_num)
    hsmooth.continuous.continuousOn (hsmooth.differentiable (by simp)).differentiableOn
  rw [hk0, add_sub_cancel_left, zero_add, sub_zero, div_one] at hc
  refine ⟨F, (k 0 : ℝ), hu, hsmooth, ?_, hk0⟩
  rcases hone with h1 | h1
  · refine .inl ⟨by simp [h1], fun t => ?_⟩
    by_contra hle
    obtain ⟨z, hz⟩ := intermediate_value_univ t c hcd
      ⟨not_lt.1 hle, by rw [hc, h1]; norm_num⟩
    exact hder z hz
  · refine .inr ⟨by simp [h1], fun t => ?_⟩
    by_contra hle
    obtain ⟨z, hz⟩ := intermediate_value_univ c t hcd
      ⟨by rw [hc, h1]; norm_num, not_lt.1 hle⟩
    exact hder z hz

namespace FramedLink

variable (L : FramedLink I M)

/-- The underlying curves are smooth. -/
lemma contMDiff_curve (i : Fin L.numComponents) : ContMDiff 𝓘(ℝ) I ∞ (L.curve i) :=
  L.isFramedLinkBand.contMDiff_proj i

lemma periodic_curve (i : Fin L.numComponents) : Periodic (L.curve i) 1 := fun t =>
  congrArg (fun p => p.proj) (L.isFramedLinkBand.periodic i t)

lemma curveVelocity_ne_zero (i : Fin L.numComponents) (t : ℝ) :
    curveVelocity I (L.curve i) t ≠ 0 :=
  (L.isFramedLinkBand.independent i t).ne_zero 0

variable [T2Space M]

lemma isClosed_range_curve (i : Fin L.numComponents) : IsClosed (Set.range (L.curve i)) :=
  (Periodic.compact_of_continuous (L.periodic_curve i) one_ne_zero
    (L.contMDiff_curve i).continuous).isClosed

/-- A smooth curve of period one running inside a component of a link and meeting no point twice
within a period is a smooth reparametrisation of that component by a bijection of degree `±1`. -/
lemma exists_reparam {L' : FramedLink I M} (i : Fin L.numComponents) (j : Fin L'.numComponents)
    (h : Set.range (L.curve i) ⊆ Set.range (L'.curve j)) :
    ∃ (u : ℝ → ℝ) (d : ℝ), (∀ t, L'.curve j (u t) = L.curve i t) ∧ ContDiff ℝ ∞ u ∧
      ((d = 1 ∧ ∀ t, 0 < deriv u t) ∨ (d = -1 ∧ ∀ t, deriv u t < 0)) ∧
      ∀ t, u (t + 1) = u t + d :=
  exists_reparam_of_range_subset (L.contMDiff_curve i) (L'.contMDiff_curve j) (L.periodic_curve i)
    (L'.periodic_curve j) (L.curveVelocity_ne_zero i) (L'.curveVelocity_ne_zero j)
    (fun s t e => (L.isFramedLinkBand.injective i i s t e).2)
    (fun s t e => (L'.isFramedLinkBand.injective j j s t e).2) h

variable {L} {L' : FramedLink I M}

/-- A continuous curve in a link stays on one component. -/
lemma exists_component_of_range_subset {γ : ℝ → M} (hγ : Continuous γ)
    (h : Set.range γ ⊆ L'.image) : ∃ j, Set.range γ ⊆ Set.range (L'.curve j) := by
  have hcover : ∀ t, ∃ j, γ t ∈ Set.range (L'.curve j) := fun t =>
    let ⟨j, w, hw⟩ := mem_image.1 (h ⟨t, rfl⟩)
    ⟨j, w, hw⟩
  choose j hj using hcover
  have huniq : ∀ t l, γ t ∈ Set.range (L'.curve l) → j t = l := fun t l ⟨w, hw⟩ => by
    obtain ⟨w', hw'⟩ := hj t
    exact (L'.isFramedLinkBand.injective _ _ w' w (hw'.trans hw.symm)).1
  have hjc : Continuous j := continuous_iff_isClosed.2 fun s _ => by
    rw [show j ⁻¹' s = ⋃ l ∈ s, γ ⁻¹' Set.range (L'.curve l) from Set.ext fun t => by
      simp only [Set.mem_preimage, Set.mem_iUnion]
      exact ⟨fun ht => ⟨j t, ht, hj t⟩, fun ⟨l, hl, ht⟩ => huniq t l ht ▸ hl⟩]
    exact Set.Finite.isClosed_biUnion s.toFinite fun l _ =>
      (L'.isClosed_range_curve l).preimage hγ
  refine ⟨j 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [← PreconnectedSpace.constant (α := ℝ) inferInstance hjc (x := t)]
  exact hj t

lemma exists_component_of_image_subset (h : L.image ⊆ L'.image) (i : Fin L.numComponents) :
    ∃ j, Set.range (L.curve i) ⊆ Set.range (L'.curve j) :=
  exists_component_of_range_subset (L.contMDiff_curve i).continuous
    (Set.range_subset_iff.2 fun t => h (L.proj_band_mem_image i t))

lemma exists_component_of_support_subset (h : L.support ⊆ L'.support) (i : Fin L.numComponents) :
    ∃ j, Set.range (L.curve i) ⊆ Set.range (L'.curve j) :=
  exists_component_of_image_subset (Set.image_mono h) i

/-- Framed links with the same framed points are joined by a family of changes of parameter and
numbering, all of whose members run through those framed points. A component that runs forwards
along one of the second link is not reversed. -/
lemma exists_forwardFamily_of_support_eq (h : L.support = L'.support) :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (r : Fin L.numComponents → Bool)
      (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) ∧
      (∀ s, IsFramedLinkBand fun i t => Φ i (s, t)) ∧
      (∀ i t, Φ i (0, t) = L.band i t) ∧
      (∀ i t, Φ i (1, t) = L'.band (e i) (if r i then -t else t)) ∧
      (∀ i p, Φ i p ∈ L'.support) ∧
      ∀ i j (u : ℝ → ℝ), Continuous u → u 1 = u 0 + 1 →
        (∀ t, L'.curve j (u t) = L.curve i t) → r i = false := by
  choose σ hσ using exists_component_of_support_subset h.subset
  choose τ hτ using exists_component_of_support_subset h.symm.subset
  have hστ : ∀ i, τ (σ i) = i := fun i => by
    obtain ⟨t, ht⟩ := hτ (σ i) (hσ i ⟨0, rfl⟩)
    exact (L.isFramedLinkBand.injective _ _ t 0 ht).1
  have hτσ : ∀ j, σ (τ j) = j := fun j => by
    obtain ⟨t, ht⟩ := hσ (τ j) (hτ j ⟨0, rfl⟩)
    exact (L'.isFramedLinkBand.injective _ _ t 0 ht).1
  let e : Fin L.numComponents ≃ Fin L'.numComponents := ⟨σ, τ, hστ, hτσ⟩
  choose u d hu hsm hd hshift using fun i => L.exists_reparam i (σ i) (hσ i)
  have hband : ∀ i t, L'.band (σ i) (u i t) = L.band i t := fun i t => by
    obtain ⟨l, w, hw⟩ := Set.mem_iUnion.1 (h ▸ Set.mem_iUnion.2 ⟨i, t, rfl⟩ :
      L.band i t ∈ L'.support)
    obtain ⟨rfl, q, hq⟩ := L'.isFramedLinkBand.injective l (σ i) w (u i t)
      ((congrArg (fun p => p.proj) hw).trans (hu i t).symm)
    rw [← hw, hq]
    simpa using (L'.isFramedLinkBand.periodic (σ i)).int_mul q w
  let c : ℝ → ℝ := Real.smoothTransition
  let v : Fin L.numComponents → ℝ → ℝ → ℝ := fun i s t => (1 - c s) * u i t + c s * (d i * t)
  have hvs : ∀ i s, ContDiff ℝ ∞ (v i s) := fun i s =>
    (contDiff_const.mul (hsm i)).add (contDiff_const.mul (contDiff_const.mul contDiff_id))
  have hvd : ∀ i s t, deriv (v i s) t = (1 - c s) * deriv (u i) t + c s * d i := fun i s t => by
    refine ((((hsm i).differentiable (by simp) t).hasDerivAt.const_mul (1 - c s)).add
      (((hasDerivAt_id t).const_mul (d i)).const_mul (c s))).deriv.trans ?_
    simp
  have hvne : ∀ i s t, deriv (v i s) t ≠ 0 := fun i s t => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    rw [hvd]
    rw [show c s = Real.smoothTransition s from rfl]
    rcases hd i with ⟨hd1, hd'⟩ | ⟨hd1, hd'⟩ <;> intro h2 <;> rw [hd1] at h2 <;>
      rcases eq_or_lt_of_le h1 with h3 | h3 <;>
      first | (rw [h3] at h2; linarith) |
        nlinarith [mul_pos (sub_pos.2 h3) (abs_pos.2 (ne_of_gt (hd' t))), hd' t] |
        nlinarith [hd' t]
  refine ⟨e, fun i => decide (d i = -1),
    fun i p => L'.band (σ i) (v i p.1 p.2), fun i => ?_, fun s => ?_, fun i t => ?_, fun i t => ?_,
    fun i p => Set.mem_iUnion.2 ⟨σ i, Set.mem_range_self _⟩, fun i j w hw h1 hwi => ?_⟩
  · refine (L'.isFramedLinkBand.smooth (σ i)).comp (contMDiff_iff_contDiff.2 ?_)
    have hcs : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hcs).mul ((hsm i).comp contDiff_snd)).add
      (hcs.mul (contDiff_const.mul contDiff_snd))
  · refine L'.isFramedLinkBand.reparam e.injective (hvs · s) (hvne · s) (d := d)
      (fun i => (hd i).imp And.left And.left) fun i t => ?_
    simp only [v, hshift i t]; ring
  · simpa [v, c, Real.smoothTransition.zero] using hband i t
  · rcases hd i with ⟨hd1, -⟩ | ⟨hd1, -⟩ <;> norm_num [v, c, Real.smoothTransition.one, hd1, e]
  · refine decide_eq_false fun hd1 => ?_
    have hint : ∀ t, ∃ k : ℤ, w t = u i t + k := fun t => by
      obtain ⟨-, k, hk⟩ := L'.isFramedLinkBand.injective (σ i) j (u i t) (w t)
        ((hu i t).trans (hwi t).symm)
      exact ⟨k, hk⟩
    obtain ⟨k, hk⟩ := hint 0
    have h0 : u i 1 = u i 0 - 1 := by
      have := hshift i 0
      rw [zero_add, hd1] at this
      linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ)
      (hw.sub (hsm i).continuous).continuousOn
      (show (k : ℝ) + 1 / 2 ∈ Set.Icc (w 0 - u i 0) (w 1 - u i 1) by
        constructor <;> linarith)
    obtain ⟨l, hl⟩ := hint t
    rw [Pi.sub_apply] at ht
    have : (2 * l : ℤ) = 2 * k + 1 := by
      have : ((2 * l : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- Framed links with the same framed points are joined by a family of changes of parameter and
numbering, all of whose members run through those framed points. -/
lemma exists_family_of_support_eq (h : L.support = L'.support) :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (r : Fin L.numComponents → Bool)
      (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) ∧
      (∀ s, IsFramedLinkBand fun i t => Φ i (s, t)) ∧
      (∀ i t, Φ i (0, t) = L.band i t) ∧
      (∀ i t, Φ i (1, t) = L'.band (e i) (if r i then -t else t)) ∧
      ∀ i p, Φ i p ∈ L'.support := by
  obtain ⟨e, r, Φ, hΦ, hb, h0, h1, hmem, -⟩ := exists_forwardFamily_of_support_eq h
  exact ⟨e, r, Φ, hΦ, hb, h0, h1, hmem⟩

/-- Framed links with the same framed points are isotopic. -/
theorem isIsotopic_of_support_eq (h : L.support = L'.support) : L.IsIsotopic L' := by
  obtain ⟨e, r, Φ, hΦ, hb, h0, h1, -⟩ := exists_family_of_support_eq h
  exact isIsotopic_iff_isotopyStep.2 ⟨e, r, Φ, hΦ, hb, h0, h1⟩

/-- Two disjoint unions of the same links are isotopic. -/
theorem IsDisjointUnion.isIsotopic {L₁ L₂ : FramedLink I M} (h : L₁.IsDisjointUnion L₂ L)
    (h' : L₁.IsDisjointUnion L₂ L') : L.IsIsotopic L' :=
  isIsotopic_of_support_eq (h.2.trans h'.2.symm)

end FramedLink

end Canon

end
