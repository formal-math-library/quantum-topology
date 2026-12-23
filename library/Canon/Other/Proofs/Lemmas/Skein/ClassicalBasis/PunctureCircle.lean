import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PunctureEnds
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Union

/-!
# A small circle round a puncture and moving ends

A diagram without crossings that crosses a small circle round a puncture radially is in general
position with it. When the ends at the puncture are moved along paths with outward velocity, the
union with the circle changes by an isotopy.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B C D : CurveDiagram S} {Q : PunctureChart S} {ε R : ℝ}

/-- Two diagrams without crossings are in general position when their strands are transverse at
common points away from the marked ones and their ends have no common direction. -/
lemma IsCrossingless.isInGeneralPosition (hA : A.IsCrossingless) (hB : B.IsCrossingless)
    (hli : ∀ i j, ∀ s ∈ innerDomain (A.isArc i), ∀ t ∈ innerDomain (B.isArc j),
      A.curve i s = B.curve j t →
      LinearIndependent ℝ ![curveVelocityWithin S (A.isArc i) (A.curve i) s,
        curveVelocityWithin S (B.isArc j) (B.curve j) t])
    (hend : ∀ i j, A.isArc i = true → B.isArc j = true → ∀ a b,
      A.curve i (endParam a) = B.curve j (endParam b) → ∀ r : ℝ, 0 < r →
        endVelocity S (A.curve i) a ≠ r • endVelocity S (B.curve j) b) :
    A.IsInGeneralPosition B := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8⟩ := A.isTransverse
  obtain ⟨b1, b2, b3, b4, b5, b6, -, b8⟩ := B.isTransverse
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_,
    fun i j k => ?_, fun i j => ?_⟩
  · induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    exacts [a1 _, b1 _]
  · induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    exacts [a2 _, b2 _]
  · induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    exacts [a3 _, b3 _]
  · induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    exacts [a4 _, b4 _]
  · induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    exacts [a5 _, b5 _]
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact fun s hs t ht h hne => a6 _ _ s hs t ht h fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
    · exact fun s hs t ht h _ => hli _ _ s hs t ht h
    · exact fun s hs t ht h _ => LinearIndependent.pair_symm_iff.1 (hli _ _ t ht s hs h.symm)
    · exact fun s hs t ht h hne => b6 _ _ s hs t ht h fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      induction k using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro r hr s hs t ht h h'
    · exact .inl ⟨congrArg _ (hA _ _ r hr s hs h).1, (hA _ _ r hr s hs h).2⟩
    · exact .inl ⟨congrArg _ (hA _ _ r hr s hs h).1, (hA _ _ r hr s hs h).2⟩
    · exact .inr (.inr ⟨congrArg _ (hA _ _ r hr t ht (h.trans h')).1,
        (hA _ _ r hr t ht (h.trans h')).2⟩)
    · exact .inr (.inl ⟨congrArg _ (hB _ _ s hs t ht h').1, (hB _ _ s hs t ht h').2⟩)
    · exact .inr (.inl ⟨congrArg _ (hA _ _ s hs t ht h').1, (hA _ _ s hs t ht h').2⟩)
    · exact .inr (.inr ⟨congrArg _ (hB _ _ r hr t ht (h.trans h')).1,
        (hB _ _ r hr t ht (h.trans h')).2⟩)
    · exact .inl ⟨congrArg _ (hB _ _ r hr s hs h).1, (hB _ _ r hr s hs h).2⟩
    · exact .inl ⟨congrArg _ (hB _ _ r hr s hs h).1, (hB _ _ r hr s hs h).2⟩
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact fun hi hj a b h hne => a8 _ _ hi hj a b h fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
    · exact fun hi hj a b h _ => hend _ _ hi hj a b h
    · exact fun hi hj a b h _ r hr hv => hend _ _ hj hi b a h.symm r⁻¹ (inv_pos.2 hr) (by
        rw [hv, inv_smul_smul₀ hr.ne'])
    · exact fun hi hj a b h hne => b8 _ _ hi hj a b h fun hh => hne ⟨congrArg _ hh.1, hh.2⟩

/-- A diagram whose points are those of the circle of radius `ε` round the puncture consists of
loops without crossings, with velocity tangent to the circle. -/
lemma circle_spec (himg : C.image = Q.toFun '' Metric.sphere 0 ε)
    (hε : 0 < ε) : (∀ i, C.isArc i = false) ∧ C.IsCrossingless ∧
    ∀ i t, ⟪Q.coords (C.curve i t),
      Q.coords.differential (C.curve i t) (curveVelocityWithin S (C.isArc i) (C.curve i) t)⟫_ℝ
        = 0 := by
  have hmem : ∀ i, ∀ t ∈ paramDomain (C.isArc i),
      ∃ z : EuclideanSpace ℝ (Fin 2), ‖z‖ = ε ∧ Q.toFun z = C.curve i t := fun i t ht => by
    obtain ⟨z, hz, he⟩ := himg.le (mem_image.2 ⟨i, t, ht, rfl⟩)
    exact ⟨z, by simpa using hz, he⟩
  have harc : ∀ i, C.isArc i = false := fun i => by
    by_contra hi
    rw [Bool.not_eq_false] at hi
    obtain ⟨z, hz, he⟩ := hmem i (endParam false) (hi ▸ endParam_mem_paramDomain false)
    refine Q.notMem_marked (z := z) (fun h => ?_)
      (he ▸ C.isTransverse.end_mem_marked hi false)
    rw [h, norm_zero] at hz
    exact hε.ne hz
  have hpd : ∀ i t, t ∈ paramDomain (C.isArc i) := fun i t => by simp [harc i, paramDomain]
  have hperp : ∀ i t, ⟪Q.coords (C.curve i t),
      Q.coords.differential (C.curve i t) (curveVelocityWithin S (C.isArc i) (C.curve i) t)⟫_ℝ
        = 0 := fun i t => by
    obtain ⟨z, hz, he⟩ := hmem i t (hpd i t)
    have h := PlaneCoords.hasDerivWithinAt_comp (κ := Q.coords) (C.isTransverse.contMDiffOn i)
      (hpd i t) ⟨z, he⟩
    rw [harc i] at h
    simp only [paramDomain, Bool.cond_false, hasDerivWithinAt_univ] at h
    have h2 := h.norm_sq
    have hconst : (fun x => ‖(Q.coords ∘ C.curve i) x‖ ^ 2) = fun _ => ε ^ 2 := funext fun x => by
      obtain ⟨w, hw, hwe⟩ := hmem i x (hpd i x)
      rw [Function.comp_apply, ← hwe, PunctureChart.coords_toFun, hw]
    rw [hconst] at h2
    have := h2.unique (hasDerivAt_const t (ε ^ 2))
    rw [harc i]
    simp only [Function.comp_apply] at this
    linarith
  refine ⟨harc, fun i j s hs t ht h => ?_, hperp⟩
  by_contra hne
  have hli := C.isTransverse.2.2.2.2.2.1 i j s hs t ht h hne
  obtain ⟨z, hz, he⟩ := hmem i s (hpd i s)
  rw [Q.coords.linearIndependent_iff (x := C.curve i s) ⟨z, he⟩, LinearIndependent.pair_iff] at hli
  have h1 := hperp i s
  have h2 := hperp j t
  rw [← h] at h2
  rw [← he] at h1 h2 hli
  rw [PunctureChart.coords_toFun] at h1 h2
  generalize Q.coords.differential (Q.toFun z)
    (curveVelocityWithin S (C.isArc i) (C.curve i) s) = w at h1 hli
  generalize Q.coords.differential (Q.toFun z)
    (curveVelocityWithin S (C.isArc j) (C.curve j) t) = w' at h2 hli
  simp [PiLp.inner_apply, Fin.sum_univ_two] at h1 h2
  have hd : w 0 * w' 1 - w 1 * w' 0 = 0 := by
    have hz2 : z 0 ^ 2 + z 1 ^ 2 = ε ^ 2 := by
      have : ‖z‖ ^ 2 = ε ^ 2 := by rw [hz]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs] at this
    have h3 : (z 0 ^ 2 + z 1 ^ 2) * (w 0 * w' 1 - w 1 * w' 0) = 0 := by
      linear_combination (z 0 * w' 1 - z 1 * w' 0) * h1 + (z 1 * w 0 - z 0 * w 1) * h2
    rw [hz2] at h3
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 hε.ne')
  have e1 := hli (w' 0) (-w 0) (by
    ext k; fin_cases k <;> simp <;> linarith [hd])
  have e2 := hli (w' 1) (-w 1) (by
    ext k; fin_cases k <;> simp <;> linarith [hd])
  have hw : w = 0 := by ext k; fin_cases k <;> simp <;> linarith [e1.2, e2.2]
  exact one_ne_zero (hli 1 0 (by rw [hw, smul_zero, zero_smul, add_zero])).1

/-- A diagram without crossings which crosses the circle radially is in general position with
it. -/
lemma IsCrossingless.isInGeneralPosition_circle (hA : A.IsCrossingless)
    (himg : C.image = Q.toFun '' Metric.sphere 0 ε) (hε : 0 < ε)
    (hrad : ∀ i, ∀ t ∈ innerDomain (A.isArc i), A.curve i t ∈ Q.toFun '' Metric.sphere 0 ε →
      ⟪Q.coords (A.curve i t),
        Q.coords.differential (A.curve i t) (curveVelocityWithin S (A.isArc i) (A.curve i) t)⟫_ℝ
          ≠ 0) :
    A.IsInGeneralPosition C := by
  obtain ⟨harc, hCc, hperp⟩ := circle_spec himg hε
  refine hA.isInGeneralPosition hCc (fun i j s hs t ht h => ?_)
    fun i j hi hj => absurd hj (by simp [harc j])
  have hmem : A.curve i s ∈ Q.toFun '' Metric.sphere 0 ε :=
    himg ▸ h ▸ apply_mem_image j (innerDomain_subset _ ht)
  obtain ⟨z, hzε, hz⟩ := hmem
  rw [Q.coords.linearIndependent_iff (x := A.curve i s) ⟨z, hz⟩]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 := congrArg (fun w => ⟪Q.coords (A.curve i s), w⟫_ℝ) hab
  have h0 := hperp j t
  rw [← h] at h0
  simp only [inner_add_right, inner_smul_right, inner_zero_right, h0, mul_zero, add_zero] at h1
  have ha : a = 0 := (mul_eq_zero.1 h1).resolve_right (hrad i s hs ⟨z, hzε, hz⟩)
  subst ha
  rw [zero_smul, zero_add, smul_eq_zero] at hab
  refine ⟨rfl, hab.resolve_right fun h2 => C.isTransverse.2.2.1 j t (innerDomain_subset _ ht) ?_⟩
  exact Q.coords.injective_differential (x := A.curve i s) ⟨z, hz⟩
    (h2.trans (map_zero _).symm)

variable (Q) in
/-- Both diagrams are in general position with all small circles round the puncture, and their
unions with one of these circles are isotopic. -/
def HasIsotopicCircleUnions (A B : CurveDiagram S) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ C : CurveDiagram S, C.image = Q.toFun '' Metric.sphere 0 ε →
    ∃ (h : A.IsInGeneralPosition C) (h' : B.IsInGeneralPosition C), h.union.IsIsotopic h'.union

lemma HasIsotopicCircleUnions.trans (h : A.HasIsotopicCircleUnions Q B)
    (h' : B.HasIsotopicCircleUnions Q D) : A.HasIsotopicCircleUnions Q D := by
  filter_upwards [h, h'] with ε h₁ h₂ C hC
  obtain ⟨a, b, hab⟩ := h₁ C hC
  obtain ⟨_, d, hbd⟩ := h₂ C hC
  exact ⟨a, d, hab.trans _ _ _ hbd⟩

section Move

variable {ℓ : D.EndsAt (Q.toFun 0) → ℝ}
  {z : D.EndsAt (Q.toFun 0) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- When the ends are moved along paths with outward velocity, the union with a small circle
round the puncture is moved by an isotopy. -/
theorem hasIsotopicCircleUnions_movedDiagram (P : D.HasEndPieces Q R ℓ)
    (M : D.IsEndMove Q R ℓ z) (hD : D.IsCrossingless) (hR : 0 < R)
    (hout : ∀ e s, ∀ u ∈ Ioc 0 (ℓ e), ‖z e s u‖ < R →
      0 < ⟪z e s u, derivWithin (z e s) (Icc 0 (ℓ e)) u⟫_ℝ) :
    D.HasIsotopicCircleUnions Q (movedDiagram P M hD 1) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with ε hε hεR
    C himg
  have hgp : ∀ s, (movedDiagram P M hD s).IsInGeneralPosition C := by
    intro s
    refine (isCrossingless_movedDiagram P M hD s).isInGeneralPosition_circle himg hε
      fun i t ht hx => ?_
    obtain ⟨y, hy, hyx⟩ := hx
    rcases movedCurve_cases P M i s (innerDomain_subset _ ht) with
      ⟨hold, hv, -⟩ | ⟨e, rfl, u, hu, rfl, hv, hd⟩
    · obtain ⟨e, rfl, u, hu, rfl⟩ := P.exists_piece i t (innerDomain_subset _ ht)
        ⟨y, by simpa using (mem_sphere_zero_iff_norm.1 hy).trans_lt hεR, hyx.trans hv⟩
      have := hold e rfl
      rw [orient_orient] at this
      linarith [hu.2]
    · show ⟪Q.coords (D.movedCurve Q ℓ z e.1.1.1 s (orient (!e.1.1.2) u)),
        Q.coords.differential (D.movedCurve Q ℓ z e.1.1.1 s (orient (!e.1.1.2) u))
          (curveVelocityWithin S (D.isArc e.1.1.1) (D.movedCurve Q ℓ z e.1.1.1 s)
            (orient (!e.1.1.2) u))⟫_ℝ ≠ 0
      obtain rfl := Q.injective (hyx.trans hv)
      have hn := mem_sphere_zero_iff_norm.1 hy
      have h0 : 0 < u := hu.1.lt_of_ne' fun h0 => by
        rw [h0, M.start, norm_zero] at hn
        exact hε.ne hn
      have := hout e s u ⟨h0, hu.2.le⟩ (hn.trans_lt hεR)
      rw [hd, hv, PunctureChart.coords_toFun, inner_smul_right]
      exact mul_ne_zero (by cases e.1.1.2 <;> simp [signOf]) this.ne'
  have hfam := isFamilyFrom_movedCurve P M hD
  have h0 : D.IsInGeneralPosition C := by
    refine hD.isInGeneralPosition (circle_spec himg hε).2.1 ?_ fun i j hi hj => absurd hj (by
      simp [(circle_spec himg hε).1 j])
    intro i j s hs t ht h
    have hv : curveVelocityWithin S (D.isArc i) (D.curve i) s =
        curveVelocityWithin S (D.isArc i) (D.movedCurve Q ℓ z i 0) s := by
      rw [curveVelocityWithin, curveVelocityWithin,
        mfderivWithin_congr (fun x hx => (hfam.2.2 i hx).symm)
          (hfam.2.2 i (innerDomain_subset _ hs)).symm]
      rfl
    rw [hv]
    exact (hgp 0).linearIndependent (i := i) (j := j) hs ht
      ((hfam.2.2 i (innerDomain_subset _ hs)).trans h)
  refine ⟨h0, hgp 1, .rel _ _ ⟨fun k s => Fin.addCases (fun i => D.movedCurve Q ℓ z i s)
    (fun j => C.curve j) k, ⟨fun k => ?_, fun s => ?_, fun k => ?_⟩, ?_⟩⟩
  · induction k using Fin.addCases with
    | left i =>
      simp only [IsInGeneralPosition.union, Fin.addCases_left, Fin.append_left]
      exact hfam.1 i
    | right j =>
      simp only [IsInGeneralPosition.union, Fin.addCases_right, Fin.append_right]
      exact (C.isTransverse.contMDiffOn j).comp contMDiff_snd.contMDiffOn fun _ h => h.2
  · exact hgp s
  · induction k using Fin.addCases with
    | left i =>
      simp only [IsInGeneralPosition.union, Fin.addCases_left, Fin.append_left]
      exact hfam.2.2 i
    | right j =>
      simp only [IsInGeneralPosition.union, Fin.addCases_right, Fin.append_right]
      exact eqOn_refl _ _
  · rfl

end Move

end Canon.MarkedSurface.CurveDiagram

end
