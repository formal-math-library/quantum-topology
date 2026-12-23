import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxDiagram
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Union

/-!
# Places of curves in general position with a diagram

A place of a curve is good for a diagram when the curve is there off the crossings of the diagram,
transverse to it and, at an end, leaves in a direction which the diagram does not have. In a box
this says that the difference to each strand of the diagram has only simple zeros. Controlled
curves which are good at all places give a diagram in general position.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S} {c c' : Fin B.numCurves → ℝ → S.carrier}

/-- The curves `c`, shaped as those of `B`, are in general position with `A` at one place. -/
structure IsGoodAt (A B : CurveDiagram S) (c : Fin B.numCurves → ℝ → S.carrier)
    (i : Fin B.numCurves) (t : ℝ) : Prop where
  transverse : t ∈ innerDomain (B.isArc i) → ∀ j, ∀ s ∈ innerDomain (A.isArc j),
    A.curve j s = c i t → LinearIndependent ℝ
      ![curveVelocityWithin S (A.isArc j) (A.curve j) s,
        curveVelocityWithin S (B.isArc i) (c i) t]
  notMem : t ∈ innerDomain (B.isArc i) → c i t ∉ A.crossingPoints
  endDirection : B.isArc i = true → ∀ b, t = endParam b → ∀ j γ, A.isArc j = true →
    A.curve j (endParam γ) = c i t → ∀ r : ℝ, 0 < r →
      endVelocity S (c i) b ≠ r • endVelocity S (A.curve j) γ

/-- Goodness depends on the point and the velocity at the place only. -/
lemma IsGoodAt.congr {i : Fin B.numCurves} {t : ℝ} (h : IsGoodAt A B c i t)
    (e : c' i t = c i t)
    (ev : curveVelocityWithin S (B.isArc i) (c' i) t = curveVelocityWithin S (B.isArc i) (c i) t) :
    IsGoodAt A B c' i t := by
  refine ⟨fun ht j s hs he => ?_, fun ht => e ▸ h.notMem ht, fun hi b hb j γ hj he r hr => ?_⟩
  · rw [ev]
    exact h.transverse ht j s hs (he.trans e)
  · subst hb
    rw [hi] at ev
    rw [endVelocity, ev]
    exact h.endDirection hi b rfl j γ hj (he.trans e) r hr

/-- Goodness does not change under a shift by a period. -/
lemma IsGoodAt.of_add {i : Fin B.numCurves} {t : ℝ} {k : ℤ} (hc : B.IsShapedCurves c)
    (hk : IsShift (B.isArc i) k) (h : IsGoodAt A B c i (t + k)) : IsGoodAt A B c i t := by
  refine ⟨fun ht j s hs he => ?_, fun ht => ?_, fun hi b hb j γ hj he r hr => ?_⟩
  · rw [← hc.velocity_add hk]
    exact h.transverse (innerDomain_add hk ht) j s hs (he.trans (hc.apply_add hk t).symm)
  · exact hc.apply_add hk t ▸ h.notMem (innerDomain_add hk ht)
  · rw [hk hi, Int.cast_zero, add_zero] at h
    exact h.endDirection hi b hb j γ hj he r hr

/-- An inner place in a box is good when it is off the crossings and all differences to strands
vanish there with non-zero derivative only. -/
lemma Box.isGoodAt_of_mem_carrier {X : Box A B} {t : ℝ} (ht : t ∈ innerDomain (B.isArc X.curve))
    (hcar : c X.curve t ∈ X.region.carrier) (hcr : c X.curve t ∉ A.crossingPoints)
    (hne : ∀ l, X.point c t 1 = X.strand l (X.point c t 0) → X.velocity c t 1 ≠
      derivWithin (X.strand l) (Icc X.region.a X.region.b) (X.point c t 0) * X.velocity c t 0) :
    IsGoodAt A B c X.curve t := by
  refine ⟨fun _ j s hs he => ?_, fun _ => hcr, fun hi b hb => ?_⟩
  · obtain ⟨l, hl, ρ, hρ⟩ := X.exists_strand j s hs
      (he ▸ image_mono (GraphRegion.bandRegion_subset_closedBand _) hcar)
    rw [GraphRegion.carrier_eq] at hcar
    have hρ0 : ρ ≠ 0 := fun h0 => by
      rw [h0, zero_smul, ← map_zero (X.region.coords.differential (A.curve j s))] at hρ
      exact A.isTransverse.2.2.1 j s (innerDomain_subset _ hs)
        (X.region.coords.injective_differential (he ▸ hcar.1) hρ)
    rw [PlaneCoords.linearIndependent_iff hcar.1]
    rw [he] at hρ hl
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [hρ] at hab
    have h0 : a * ρ + b * X.velocity c t 0 = 0 := by
      simpa [Box.velocity, smul_smul] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hab
    have h1 : a * ρ * derivWithin (X.strand l) (Icc X.region.a X.region.b) (X.point c t 0) +
        b * X.velocity c t 1 = 0 := by
      simpa [Box.velocity, Box.point, smul_smul, mul_assoc] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hab
    have hb : b = 0 := (mul_eq_zero.1 (show b * (X.velocity c t 1 -
        derivWithin (X.strand l) (Icc X.region.a X.region.b) (X.point c t 0) *
          X.velocity c t 0) = 0 by
        linear_combination (h1 -
          derivWithin (X.strand l) (Icc X.region.a X.region.b) (X.point c t 0) * h0))).resolve_right
      (sub_ne_zero.2 (hne l hl))
    rw [hb, zero_mul, add_zero] at h0
    exact ⟨(mul_eq_zero.1 h0).resolve_right hρ0, hb⟩
  · rw [hi, hb] at ht
    cases b <;> simp [innerDomain, endParam] at ht

/-- An end in its box is good when it leaves inside the wedge and not along a strand. -/
lemma Box.IsAtEnd.isGoodAt {X : Box A B} {e : Fin B.numCurves × Bool} (hX : X.IsAtEnd e)
    (hi : B.isArc e.1 = true) (hend : c e.1 (endParam e.2) = X.region.vertex)
    (hw : 0 < X.region.coords.differential X.region.vertex (endVelocity S (c e.1) e.2) 0)
    (hslope : X.region.coords.differential X.region.vertex (endVelocity S (c e.1) e.2) 1 /
        X.region.coords.differential X.region.vertex (endVelocity S (c e.1) e.2) 0 ∈
        Ioo (derivWithin X.region.lo (Icc X.region.a X.region.b) X.region.a)
          (derivWithin X.region.hi (Icc X.region.a X.region.b) X.region.a))
    (hne : ∀ l, X.region.coords.differential X.region.vertex (endVelocity S (c e.1) e.2) 1 ≠
      derivWithin (X.strand l) (Icc X.region.a X.region.b) X.region.a *
        X.region.coords.differential X.region.vertex (endVelocity S (c e.1) e.2) 0) :
    IsGoodAt A B c e.1 (endParam e.2) := by
  refine ⟨fun ht => ?_, fun ht => ?_, fun _ b hb j γ hj he r hr hv => ?_⟩
  · rw [hi] at ht
    rcases Bool.eq_false_or_eq_true e.2 with h | h <;> simp [innerDomain, endParam, h] at ht
  · rw [hi] at ht
    rcases Bool.eq_false_or_eq_true e.2 with h | h <;> simp [innerDomain, endParam, h] at ht
  obtain rfl : b = e.2 := by revert hb; cases b <;> cases e.2 <;> simp [endParam]
  set R := X.region
  set κ := R.coords
  have hA : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (A.curve j) (paramDomain true) :=
    hj ▸ A.isTransverse.contMDiffOn j
  have hAv : A.curve j (endParam γ) = R.vertex := he.trans hend
  set w := κ.differential R.vertex (endVelocity S (A.curve j) γ)
  rw [hv, map_smul] at hw hslope hne
  simp only [PiLp.smul_apply, smul_eq_mul] at hw hslope hne
  have hw' : 0 < w 0 := pos_of_mul_pos_right hw hr.le
  rw [mul_div_mul_left _ _ hr.ne'] at hslope
  -- near its end the curve of `A` runs in one strand infinitely often
  have hcar := R.eventually_mem_carrier_of_endVelocity hX.closes hA hAv hw' hslope
  have := neBot_punctured (endParam_mem_paramDomain γ)
  have hev : ∀ᶠ t in 𝓝[Icc 0 1 \ {endParam γ}] endParam γ, ∃ l, A.curve j t ∈ R.carrier ∧
      κ (A.curve j t) 1 = X.strand l (κ (A.curve j t) 0) := by
    filter_upwards [hcar, self_mem_nhdsWithin] with t ht htd
    have hti : t ∈ innerDomain (A.isArc j) := by
      obtain ⟨⟨h0, h1⟩, hne⟩ := htd
      refine (mem_innerDomain_or_eq_endParam (show t ∈ paramDomain (A.isArc j) by
        rw [hj]; exact ⟨h0, h1⟩)).resolve_right fun ⟨_, b, hb⟩ => ?_
      refine (A.isTransverse.mem_marked_iff (by rw [hj]; exact ⟨h0, h1⟩)).not.1 ?_ ⟨hj, b, hb⟩
      obtain ⟨z, hz, hzt⟩ := ht
      rw [← hzt, ← GraphRegion.planePoint_eta z]
      exact (R.interior _ (Ioo_subset_Icc_self hz.1) _ (Ioo_subset_Icc_self hz.2)
        fun h => absurd h hz.1.1.ne').2
    obtain ⟨l, hl, -⟩ := X.exists_strand j t hti
      (image_mono (GraphRegion.bandRegion_subset_closedBand _) ht)
    exact ⟨l, ht, hl⟩
  obtain ⟨l, hl⟩ : ∃ l, ∃ᶠ t in 𝓝[Icc 0 1 \ {endParam γ}] endParam γ, A.curve j t ∈ R.carrier ∧
      κ (A.curve j t) 1 = X.strand l (κ (A.curve j t) 0) := by
    by_contra h
    obtain ⟨t, ht, l, hl⟩ := ((eventually_all.2 fun l => not_frequently.1
      fun hf => h ⟨l, hf⟩).and hev).exists
    exact ht l hl
  -- so the difference to it has a zero derivative at the end
  set E : Set ℝ := insert (endParam γ) {t ∈ Icc (0 : ℝ) 1 | A.curve j t ∈ R.carrier}
  set P := fun t => κ (A.curve j t)
  have hlo := R.mem_target _ (left_mem_Icc.2 R.lt.le) _ ⟨le_rfl, hX.closes.le⟩
  have hsrc : A.curve j (endParam γ) ∈ κ.source := hAv ▸ κ.map_target hlo
  have hP0 : P (endParam γ) = planePoint R.a (R.lo R.a) := by
    show κ (A.curve j (endParam γ)) = _
    rw [hAv]; exact κ.right_inv hlo
  have hEsub : E ⊆ paramDomain true := by
    rintro t (rfl | ht)
    · exact endParam_mem_paramDomain γ
    · exact ht.1
  have hmaps : MapsTo (fun t => P t 0) E (Icc R.a R.b) := by
    rintro t (rfl | ht)
    · show P (endParam γ) 0 ∈ _
      rw [hP0]; simpa [planePoint] using left_mem_Icc.2 R.lt.le
    · have := ht.2
      rw [GraphRegion.carrier_eq] at this
      exact Ioo_subset_Icc_self this.2.1
  have hd := (PlaneCoords.hasDerivWithinAt_comp (κ := κ) hA (endParam_mem_paramDomain γ)
    hsrc).mono hEsub
  set V := κ.differential (A.curve j (endParam γ))
    (curveVelocityWithin S true (A.curve j) (endParam γ))
  have hd0 : HasDerivWithinAt (fun t => P t 0) (V 0) E (endParam γ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt _ hd)
  have hd1 : HasDerivWithinAt (fun t => P t 1) (V 1) E (endParam γ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt _ hd)
  have hh : HasDerivWithinAt (X.strand l) (derivWithin (X.strand l) (Icc R.a R.b) R.a)
      (Icc R.a R.b) (P (endParam γ) 0) := by
    rw [hP0]
    simpa [planePoint] using
      ((X.isSection l).1.differentiableOn (by simp) _ (left_mem_Icc.2 R.lt.le)).hasDerivWithinAt
  have hg := hasDerivWithinAt_iff_tendsto_slope.1 (hd1.sub (hh.comp (endParam γ) hd0 hmaps))
  have hfreq : ∃ᶠ t in 𝓝[E \ {endParam γ}] endParam γ,
      slope ((fun t => P t 1) - X.strand l ∘ fun t => P t 0) (endParam γ) t = 0 := by
    refine frequently_nhdsWithin_iff.2 ((frequently_nhdsWithin_iff.1 hl).mono ?_)
    rintro t ⟨⟨htc, hte⟩, ht, htne⟩
    refine ⟨?_, .inr ⟨ht, htc⟩, htne⟩
    rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, Function.comp_apply, Function.comp_apply, hP0]
    have ha : X.strand l R.a = R.lo R.a := ((X.isSection l).2.2.2 hX.closes).1
    simp [P, hte, planePoint, ha]
  have := tendsto_nhds_unique_of_frequently_eq hg tendsto_const_nhds hfreq
  apply hne l
  have e1 : w = (bif γ then (-1 : ℝ) else 1) • V := by
    rw [← map_smul]
    show κ.differential R.vertex _ = κ.differential (A.curve j (endParam γ)) _
    rw [hAv]
    rfl
  rw [sub_eq_zero] at this
  rw [show κ.differential R.vertex (endVelocity S (A.curve j) γ) = _ from e1]
  simp only [PiLp.smul_apply, smul_eq_mul, this]
  ring

namespace BoxSystem.IsControlled

variable {W : BoxSystem A B} (h : W.IsControlled c)

include h

/-- Controlled curves which are good everywhere are in general position. -/
theorem isInGeneralPosition (hg : ∀ i, ∀ t ∈ paramDomain (B.isArc i), IsGoodAt A B c i t) :
    A.IsInGeneralPosition h.diagram := by
  obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8⟩ := A.isTransverse
  obtain ⟨B1, B2, B3, B4, B5, B6, B7, B8⟩ := h.isTransverseMulticurve
  have hmix : ∀ j k, ∀ s ∈ innerDomain (A.isArc j), ∀ t ∈ innerDomain (B.isArc k),
      A.curve j s = c k t → LinearIndependent ℝ ![curveVelocityWithin S (A.isArc j) (A.curve j) s,
        curveVelocityWithin S (B.isArc k) (c k) t] :=
    fun j k s hs t ht => (hg k t (innerDomain_subset _ ht)).transverse ht j s hs
  -- two strands of `A` and one of the new curves
  have hAAc : ∀ j j' k, ∀ r ∈ innerDomain (A.isArc j), ∀ s ∈ innerDomain (A.isArc j'),
      ∀ t ∈ innerDomain (B.isArc k), A.curve j r = A.curve j' s → A.curve j r = c k t →
      j = j' ∧ ∃ m : ℤ, s = r + m := fun j j' k r hr s hs t ht e e' => by
    by_contra hne
    exact (hg k t (innerDomain_subset _ ht)).notMem ht
      ⟨j, j', r, hr, s, hs, e', e.symm.trans e', hne⟩
  show IsTransverseMulticurve S (Fin.append A.isArc B.isArc) (Fin.append A.curve c)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_,
    fun i j k => ?_, fun i j hi hj a b => ?_⟩
  · induction i using Fin.addCases with
    | left l => simpa only [Fin.append_left] using A1 l
    | right l => simpa only [Fin.append_right] using B1 l
  · induction i using Fin.addCases with
    | left l => simpa only [Fin.append_left] using A2 l
    | right l => simpa only [Fin.append_right] using B2 l
  · induction i using Fin.addCases with
    | left l => simpa only [Fin.append_left] using A3 l
    | right l => simpa only [Fin.append_right] using B3 l
  · induction i using Fin.addCases with
    | left l => simpa only [Fin.append_left] using A4 l
    | right l => simpa only [Fin.append_right] using B4 l
  · induction i using Fin.addCases with
    | left l => simpa only [Fin.append_left] using A5 l
    | right l => simpa only [Fin.append_right] using B5 l
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro s hs t ht e hne
    · exact A6 _ _ s hs t ht e fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
    · exact hmix _ _ s hs t ht e
    · exact LinearIndependent.pair_symm_iff.1 (hmix _ _ t ht s hs e.symm)
    · exact B6 _ _ s hs t ht e fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction k using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro r hr s hs t ht e e'
    · exact (A7 _ _ _ r hr s hs t ht e e').imp (fun x => ⟨congrArg _ x.1, x.2⟩)
        (Or.imp (fun x => ⟨congrArg _ x.1, x.2⟩) fun x => ⟨congrArg _ x.1, x.2⟩)
    · exact .inl ((hAAc _ _ _ r hr s hs t ht e (e.trans e')).imp (congrArg _) id)
    · exact .inr (.inr ((hAAc _ _ _ r hr t ht s hs (e.trans e') e).imp (congrArg _) id))
    · exact .inr (.inl ((h.same_place hs ht e').imp (congrArg _)
        fun ⟨m, _, hm⟩ => ⟨m, hm⟩))
    · exact .inr (.inl ((hAAc _ _ _ s hs t ht r hr e' e.symm).imp (congrArg _) id))
    · exact .inr (.inr ((h.same_place hr ht (e.trans e')).imp (congrArg _)
        fun ⟨m, _, hm⟩ => ⟨m, hm⟩))
    · exact .inl ((h.same_place hr hs e).imp (congrArg _) fun ⟨m, _, hm⟩ => ⟨m, hm⟩)
    · exact (B7 _ _ _ r hr s hs t ht e e').imp (fun x => ⟨congrArg _ x.1, x.2⟩)
        (Or.imp (fun x => ⟨congrArg _ x.1, x.2⟩) fun x => ⟨congrArg _ x.1, x.2⟩)
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at hi hj ⊢ <;> intro e hne r hr
    · exact A8 _ _ hi hj a b e (fun hh => hne ⟨congrArg _ hh.1, hh.2⟩) r hr
    · intro hv
      refine (hg _ _ (hj ▸ endParam_mem_paramDomain b)).endDirection hj b rfl _ a hi e r⁻¹
        (inv_pos.2 hr) ?_
      rw [hv, inv_smul_smul₀ hr.ne']
    · exact (hg _ _ (hi ▸ endParam_mem_paramDomain a)).endDirection hi a rfl _ b hj e.symm r hr
    · exact B8 _ _ hi hj a b e (fun hh => hne ⟨congrArg _ hh.1, hh.2⟩) r hr

/-- In general position with a diagram without crossings the curves are good everywhere. -/
lemma isGoodAt_of_isInGeneralPosition (hA : A.IsCrossingless)
    (hg : A.IsInGeneralPosition h.diagram) {i : Fin B.numCurves} {t : ℝ} :
    IsGoodAt A B c i t := by
  refine ⟨fun ht j s hs e => hg.linearIndependent (j := i) hs ht e,
    fun _ hc => by rw [crossingPoints_eq_empty_iff.2 hA] at hc; exact hc,
    fun hi b hb j γ hj e r hr => ?_⟩
  subst hb
  have := hg.2.2.2.2.2.2.2 (Fin.natAdd _ i) (Fin.castAdd _ j) (by simpa [diagram] using hi)
    (by simpa using hj) b γ (by simpa [diagram] using e.symm)
    (fun hh => by
      have : A.numCurves + (i : ℕ) = j := congrArg Fin.val hh.1
      have := j.isLt
      omega) r hr
  simpa [diagram] using this

end BoxSystem.IsControlled

end Canon.MarkedSurface.CurveDiagram

end
