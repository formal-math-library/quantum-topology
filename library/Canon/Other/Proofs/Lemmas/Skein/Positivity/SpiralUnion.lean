import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Invariance
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DeformationValues
import Canon.Other.Proofs.Lemmas.Skein.Positivity.LoopValues
import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChains
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralInsert
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SurfaceGroups

/-!
# Unions of spirals and simple arcs

Finitely many curves, each without crossings, are moved by isotopies into general position, and
each loop is replaced by a spiral winding several times about it. The class of the union is the
product of the classes of the arcs and of the Chebyshev polynomials of the loops, every loop of
the union has the value of a power of the loop it comes from, and when the loops are not
null-homotopic no closed segment of the union is null-homotopic.

## Main results

* `Canon.MarkedSurface.CurveDiagram.IsIsotopic.hasSameLoopValue`;
* `Canon.MarkedSurface.CurveDiagram.exists_spiralUnion`.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D D' : CurveDiagram S}

/-- **An isotopy of diagrams without crossings keeps the values of the loops up to inversion.** -/
theorem IsIsotopic.hasSameLoopValue (h : D.IsIsotopic D') (hD : D.IsCrossingless) :
    D'.IsCrossingless ∧ ∃ e : Fin D.numCurves ≃ Fin D'.numCurves, ∀ i,
      D'.isArc (e i) = D.isArc i ∧
        (D.isArc i = false → HasSameLoopValue S.freePoints (D.curve i) (D'.curve (e i))) := by
  suffices key : (D.IsCrossingless ↔ D'.IsCrossingless) ∧
      (D.IsCrossingless → ∃ e : Fin D.numCurves ≃ Fin D'.numCurves, ∀ i,
        D'.isArc (e i) = D.isArc i ∧
          (D.isArc i = false → HasSameLoopValue S.freePoints (D.curve i) (D'.curve (e i))))
    from ⟨key.1.1 hD, key.2 hD⟩
  clear hD
  induction h with
  | rel X Y hXY =>
    obtain ⟨Φ, hΦ, himg⟩ := hXY
    let E : CurveDiagram S := ⟨X.numCurves, X.isArc, fun i => Φ i 1, hΦ.2.1 1⟩
    have hEimg : E.image = Y.image := himg
    have hXE : X.IsCrossingless ↔ E.IsCrossingless := (hΦ.isCrossingless_iff 1).symm
    refine ⟨hXE.trans (isCrossingless_iff_of_image_eq hEimg), fun hX => ?_⟩
    obtain ⟨e, u, hu⟩ := (hXE.1 hX).exists_reparam hEimg
    refine ⟨e, fun i => ?_⟩
    obtain ⟨hea, hus, -, -, hval, -, hper⟩ := hu i
    refine ⟨hea, fun hi => ?_⟩
    have hdom : paramDomain (X.isArc i) = univ := by rw [hi]; rfl
    have h₀ : Φ i 0 = X.curve i := funext fun t => hΦ.2.2 i (hdom ▸ mem_univ t)
    have hfree : ∀ s t, Φ i s t ∈ S.freePoints := fun s t =>
      (hΦ.2.1 s).mem_freePoints (by rw [hi]; trivial)
    have hs : ContinuousOn (fun p : ℝ × ℝ => Φ i p.1 p.2) (Icc 0 1 ×ˢ univ) :=
      (hΦ.1 i).continuousOn.mono (by rw [hdom]; exact prod_mono_left (subset_univ _))
    obtain ⟨d, hd, hud⟩ := hper hi
    have hj : Y.isArc (e i) = false := hea.trans hi
    have hc : Continuous (Y.curve (e i)) := by
      have := Y.isTransverse.continuousOn (e i)
      rw [hj] at this
      exact continuousOn_univ.1 this
    rw [← h₀]
    exact (HasSameLoopValue.of_homotopy hs (fun s _ t => hfree s t)
        fun s _ => (hΦ.2.1 s).periodic hi).trans
      (HasSameLoopValue.of_reparam (continuousOn_univ.1 (hdom ▸ hus.continuousOn)) hd hud hc
        (fun t => Y.isTransverse.mem_freePoints (by rw [hj]; trivial))
        (Y.isTransverse.periodic hj) fun t => hval t (hdom ▸ mem_univ t))
  | refl X => exact ⟨.rfl, fun _ => ⟨Equiv.refl _, fun i => ⟨rfl, fun _ => .refl _⟩⟩⟩
  | symm X Y _ ih =>
    refine ⟨ih.1.symm, fun hY => ?_⟩
    obtain ⟨e, he⟩ := ih.2 (ih.1.2 hY)
    refine ⟨e.symm, fun j => ?_⟩
    obtain ⟨hea, hv⟩ := he (e.symm j)
    rw [e.apply_symm_apply] at hea hv
    exact ⟨hea.symm, fun hj => (hv (hea ▸ hj)).symm⟩
  | trans X Y Z _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun hX => ?_⟩
    obtain ⟨e, he⟩ := ih₁.2 hX
    obtain ⟨e', he'⟩ := ih₂.2 (ih₁.1.1 hX)
    exact ⟨e.trans e', fun i => ⟨(he' (e i)).1.trans (he i).1,
      fun hi => ((he i).2 hi).trans ((he' (e i)).2 ((he i).1.trans hi))⟩⟩

/-- Curves of one kind and parametrisation give one diagram. -/
lemma single_congr {i : Fin D.numCurves} {j : Fin D'.numCurves} (ha : D.isArc i = D'.isArc j)
    (hc : D.curve i = D'.curve j) : D.single i = D'.single j := by
  simp only [single, ha, hc]

/-- A simple loop run backwards, alone, is a diagram without crossings. -/
lemma exists_reverse (D : CurveDiagram S) (i : Fin D.numCurves) (hi : D.isArc i = false)
    (hD : (D.single i).IsCrossingless) :
    ∃ R : CurveDiagram S, R.numCurves = 1 ∧ R.IsCrossingless ∧ R.image = (D.single i).image ∧
      ∀ j, R.isArc j = false ∧ R.curve j = fun t => D.curve i (-t) := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.curve i) := by
    have := D.isTransverse.contMDiffOn i
    rw [hi] at this
    exact contMDiffOn_univ.1 this
  have hn : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => -t) :=
    contMDiff_iff_contDiff.2 contDiff_neg
  have hv : ∀ t, curveVelocityWithin S false (fun t => D.curve i (-t)) t =
      -curveVelocityWithin S false (D.curve i) (-t) := by
    intro t
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) t
        (ContinuousLinearMap.toSpanSingleton ℝ (-1)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_neg t).hasFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => D.curve i (-t)) t
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.curve i) (-t)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (-1))) :=
      ((hc.mdifferentiable (by simp)) (-t)).hasMFDerivAt.comp t h2
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => D.curve i (-t)) univ t (1 : ℝ) =
      -mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.curve i) univ (-t) (1 : ℝ)
    rw [mfderivWithin_univ, mfderivWithin_univ, h3.mfderiv]
    show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.curve i) (-t) ((1 : ℝ) • (-1 : ℝ)) = _
    rw [one_smul]
    exact map_neg _ _
  have hinj : ∀ s t, D.curve i (-s) = D.curve i (-t) → ∃ m : ℤ, t = s + m := fun s t e => by
    obtain ⟨-, m, hm⟩ := hD (0 : Fin 1) (0 : Fin 1) (-s)
      (show -s ∈ innerDomain (D.isArc i) by rw [hi]; trivial) (-t)
      (show -t ∈ innerDomain (D.isArc i) by rw [hi]; trivial) e
    exact ⟨-m, by push_cast; linarith⟩
  have hT : IsTransverseMulticurve S (fun _ : Fin 1 => false) (fun _ t => D.curve i (-t)) := by
    refine ⟨fun _ _ t => ?_, fun _ => (hc.comp hn).contMDiffOn, fun _ t _ => ?_,
      fun _ h => by simp at h, fun _ t _ => D.isTransverse.2.2.2.2.1 i (-t) (by rw [hi]; trivial),
      fun a b s _ t _ e hne => absurd ⟨Subsingleton.elim a b, hinj s t e⟩ hne,
      fun a b _ r _ s _ _ _ e _ => .inl ⟨Subsingleton.elim a b, hinj r s e⟩,
      fun _ _ h => by simp at h⟩
    · show D.curve i (-(t + 1)) = D.curve i (-t)
      rw [show -(t + 1) = -t - 1 by ring]
      exact (D.isTransverse.periodic hi).sub_eq _
    · rw [hv, neg_ne_zero]
      have := D.isTransverse.2.2.1 i (-t) (by rw [hi]; trivial)
      rwa [hi] at this
  refine ⟨⟨1, fun _ => false, fun _ t => D.curve i (-t), hT⟩, rfl,
    fun a b s _ t _ e => ⟨Subsingleton.elim a b, hinj s t e⟩, ?_, fun _ => ⟨rfl, rfl⟩⟩
  show ⋃ _ : Fin 1, (fun t => D.curve i (-t)) '' paramDomain false =
    ⋃ _ : Fin 1, D.curve i '' paramDomain (D.isArc i)
  rw [hi]
  refine iUnion_congr fun _ => ?_
  show (fun t => D.curve i (-t)) '' univ = D.curve i '' univ
  rw [image_univ, image_univ]
  exact neg_surjective.range_comp (D.curve i)

/-- A curve of a diagram without crossings has, isotopic to it and in general position with a
given diagram, a copy which for a loop has the same value. -/
lemma exists_positive_copy (A G : CurveDiagram S) (a : Fin G.numCurves)
    (hG : (G.single a).IsCrossingless) :
    ∃ (B : CurveDiagram S) (e : Fin 1 ≃ Fin B.numCurves), A.IsInGeneralPosition B ∧
      (B.single (e 0)).IsCrossingless ∧ B.isArc (e 0) = G.isArc a ∧
      ClassicalSkeinAlgebra.mk (B.single (e 0)) = ClassicalSkeinAlgebra.mk (G.single a) ∧
      (G.isArc a = false → ∃ x₀ : S.freePoints, RunsIn x₀ (G.curve a) univ ∧
        RunsIn x₀ (B.curve (e 0)) univ ∧
        IsConj (segmentValue x₀ (B.curve (e 0)) 0 1) (segmentValue x₀ (G.curve a) 0 1)) := by
  obtain ⟨B', hiso, hB', hgp⟩ := exists_isotopic_isInGeneralPosition A hG
  obtain ⟨-, e, he⟩ := hiso.hasSameLoopValue hG
  obtain ⟨hea, hev⟩ := he (0 : Fin 1)
  let e' : Fin 1 ≃ Fin B'.numCurves := e
  have himg : (B'.single (e' 0)).image = B'.image :=
    (image_single _).trans (Subset.antisymm (subset_iUnion B'.component (e' 0))
      (iUnion_subset fun j => by
        obtain ⟨b, rfl⟩ := e'.surjective j
        rw [Subsingleton.elim b 0]))
  have hsingle : (B'.single (e' 0)).IsCrossingless :=
    (isCrossingless_iff_of_image_eq himg.symm).1 hB'
  have hmk : ClassicalSkeinAlgebra.mk (B'.single (e' 0)) = ClassicalSkeinAlgebra.mk (G.single a) :=
    ((ClassicalSkeinAlgebra.mk_eq_of_isIsotopic (IsIsotopic.of_image_eq himg)).trans
      (ClassicalSkeinAlgebra.mk_eq_of_isIsotopic hiso).symm)
  by_cases hi : G.isArc a = false
  swap
  · exact ⟨B', e', hgp, hsingle, hea, hmk, fun h => absurd h hi⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S.freePoints, RunsIn x₀ (G.curve a) univ :=
    G.exists_runsIn isPreconnected_univ univ_nonempty (by rw [hi]; exact subset_rfl)
  have hj : B'.isArc (e' 0) = false := hea.trans hi
  have hr : RunsIn x₀ (B'.curve (e' 0)) univ := ((hev hi) x₀).1.1 hx₀
  rcases ((hev hi) x₀).2 hx₀ with hp | hn
  · exact ⟨B', e', hgp, hsingle, hea, hmk, fun _ => ⟨x₀, hx₀, hr, hp.symm⟩⟩
  · obtain ⟨R, hR, hRc, hRimg, hRj⟩ := B'.exists_reverse (e' 0) hj hsingle
    let r : Fin 1 ≃ Fin R.numCurves := finCongr hR.symm
    have hRs : (R.single (r 0)).image = R.image :=
      (image_single _).trans (Subset.antisymm (subset_iUnion R.component (r 0))
        (iUnion_subset fun j => by
          obtain ⟨b, rfl⟩ := r.surjective j
          rw [Subsingleton.elim b 0]))
    refine ⟨R, r, hgp.of_image_eq ((hRimg.trans himg).symm),
      (isCrossingless_iff_of_image_eq hRs.symm).1 hRc, (hRj _).1.trans hi.symm,
      (ClassicalSkeinAlgebra.mk_eq_of_isIsotopic
        (IsIsotopic.of_image_eq (hRs.trans hRimg))).trans hmk, fun _ => ⟨x₀, hx₀, ?_, ?_⟩⟩
    · rw [(hRj _).2]
      simpa using hr.affine 0 (-1)
    · rw [(hRj _).2]
      have e₁ := segmentValue_affine hr 0 (-1) 0 1
      simp only [mul_zero, add_zero, mul_one, zero_add, neg_one_mul] at e₁
      rw [e₁, segmentValue_inv' hr (-1) 0]
      have e₂ := isConj_segmentValue_period hr (B'.isTransverse.periodic hj) (-1)
      rw [neg_add_cancel] at e₂
      exact (isConj_inv_of_isConj e₂.symm).trans hn.symm

/-- Isotopic copies in general position of finitely many curves without crossings, the loops with
the same values. -/
lemma exists_generalPosition_copies : ∀ {n : ℕ} (G : Fin n → CurveDiagram S)
    (a : ∀ i, Fin (G i).numCurves), (∀ i, ((G i).single (a i)).IsCrossingless) →
    ∃ (P : CurveDiagram S) (e : Fin n ≃ Fin P.numCurves), ∀ i,
      (P.single (e i)).IsCrossingless ∧ P.isArc (e i) = (G i).isArc (a i) ∧
      ClassicalSkeinAlgebra.mk (P.single (e i)) =
        ClassicalSkeinAlgebra.mk ((G i).single (a i)) ∧
      ((G i).isArc (a i) = false → ∃ x₀ : S.freePoints, RunsIn x₀ ((G i).curve (a i)) univ ∧
        RunsIn x₀ (P.curve (e i)) univ ∧
        IsConj (segmentValue x₀ (P.curve (e i)) 0 1)
          (segmentValue x₀ ((G i).curve (a i)) 0 1)) := by
  intro n
  induction n with
  | zero => exact fun G a _ => ⟨CurveDiagram.empty S, Equiv.refl _, fun i => i.elim0⟩
  | succ n ih =>
    intro G a hG
    obtain ⟨P, e, he⟩ := ih (fun i => G (Fin.castAdd 1 i)) (fun i => a (Fin.castAdd 1 i))
      fun i => hG _
    obtain ⟨B, e₁, hgp, hBc, hBa, hBmk, hBv⟩ :=
      exists_positive_copy P (G (Fin.natAdd n (0 : Fin 1))) (a _) (hG _)
    let E : Fin (n + 1) ≃ Fin (P.numCurves + B.numCurves) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr e e₁).trans finSumFinEquiv)
    have hEl : ∀ i : Fin n, E (Fin.castAdd 1 i) = Fin.castAdd _ (e i) := fun i => by simp [E]
    have hEr : E (Fin.natAdd n (0 : Fin 1)) = Fin.natAdd _ (e₁ 0) := by simp [E]
    refine ⟨hgp.union, E, fun i => ?_⟩
    induction i using Fin.addCases (m := n) (n := 1) with
    | left i =>
      erw [hEl i]
      obtain ⟨hc, ha, hm, hv⟩ := he i
      have hs : hgp.union.single (Fin.castAdd _ (e i)) = P.single (e i) :=
        single_congr (by simp [IsInGeneralPosition.union]) (by simp [IsInGeneralPosition.union])
      rw [hs, show hgp.union.curve (Fin.castAdd _ (e i)) = P.curve (e i) from Fin.append_left ..]
      exact ⟨hc, (Fin.append_left ..).trans ha, hm, hv⟩
    | right i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      erw [hEr]
      have hs : hgp.union.single (Fin.natAdd _ (e₁ 0)) = B.single (e₁ 0) :=
        single_congr (by simp [IsInGeneralPosition.union]) (by simp [IsInGeneralPosition.union])
      rw [hs, show hgp.union.curve (Fin.natAdd _ (e₁ 0)) = B.curve (e₁ 0) from Fin.append_right ..]
      exact ⟨hBc, (Fin.append_right ..).trans hBa, hBmk, hBv⟩

/-- The loops in a set are replaced one after the other by spirals about them. -/
lemma exists_spirals (P : CurveDiagram S)
    (hP : ∀ j, (P.single j).IsCrossingless) (K : Fin P.numCurves → ℕ) (hK : ∀ j, 0 < K j)
    (s : Finset (Fin P.numCurves)) :
    ∃ (c : Fin P.numCurves → ℝ → S.carrier) (hT : IsTransverseMulticurve S P.isArc c), ∀ j,
      ((j ∉ s ∨ P.isArc j = true) → c j = P.curve j) ∧
      (j ∈ s → P.isArc j = false →
        ClassicalSkeinAlgebra.mk
            ((⟨P.numCurves, P.isArc, c, hT⟩ : CurveDiagram S).single j) =
          aeval (ClassicalSkeinAlgebra.mk (P.single j)) (Chebyshev.C ℤ (K j)) ∧
        ∃ (H : ℝ → ℝ → S.carrier) (θ : ℝ), Continuous (uncurry H) ∧
          (∀ u t, H u t ∈ S.freePoints) ∧ (∀ u, Periodic (H u) 1) ∧ H 0 = c j ∧
          (H 1 = fun t => P.curve j (θ + K j * t)) ∧
          ∀ s t, c j s = c j t → (∀ u, H u s = H u t) ∧ ∃ m : ℤ, (K j : ℝ) * (t - s) = m) := by
  induction s using Finset.induction with
  | empty => exact ⟨P.curve, P.isTransverse, fun j => ⟨fun _ => rfl, fun h => by simp at h⟩⟩
  | insert i s hi ih =>
    obtain ⟨c, hT, hc⟩ := ih
    by_cases hai : P.isArc i = true
    · refine ⟨c, hT, fun j => ⟨fun hj => (hc j).1 ?_, fun hj hja => (hc j).2 ?_ hja⟩⟩
      · exact hj.imp_left fun h h' => h (Finset.mem_insert_of_mem h')
      · refine (Finset.mem_insert.1 hj).resolve_left ?_
        rintro rfl
        simp [hja] at hai
    rw [Bool.not_eq_true] at hai
    have hci : c i = P.curve i := (hc i).1 (.inl hi)
    have hinj : ∀ x y, c i x = c i y → ∃ m : ℤ, y = x + m := fun x y e => by
      rw [hci] at e
      exact (hP i (0 : Fin 1) (0 : Fin 1) x (show x ∈ innerDomain (P.isArc i) by rw [hai]; trivial)
        y (show y ∈ innerDomain (P.isArc i) by rw [hai]; trivial) e).2
    obtain ⟨H, θ, hT', hH, hHU, hHp, hH1, hHd, hHmk⟩ :=
      exists_spiral (D := ⟨P.numCurves, P.isArc, c, hT⟩) (i := i) hai hinj (hK i)
    refine ⟨Function.update c i (H 0), hT', fun j => ⟨fun hj => ?_, fun hj hja => ?_⟩⟩
    · have hji : j ≠ i := by
        rintro rfl
        rcases hj with h | h
        · exact h (Finset.mem_insert_self _ _)
        · simp [hai] at h
      rw [update_of_ne hji]
      exact (hc j).1 (hj.imp_left fun h h' => h (Finset.mem_insert_of_mem h'))
    · by_cases hji : j = i
      · subst hji
        refine ⟨?_, H, θ, hH, hHU, hHp, (by rw [update_self]), ?_, ?_⟩
        · exact hHmk.trans (by rw [single_congr (D := ⟨_, P.isArc, c, hT⟩) (D' := P)
            (i := j) (j := j) rfl hci])
        · exact funext fun t => (hH1 t).trans (congrFun hci _)
        · rw [update_self]
          exact hHd
      · obtain ⟨hm, hdata⟩ := (hc j).2 ((Finset.mem_insert.1 hj).resolve_left hji) hja
        rw [update_of_ne hji]
        refine ⟨?_, hdata⟩
        rw [← hm]
        exact congrArg ClassicalSkeinAlgebra.mk (single_congr rfl (update_of_ne hji _ _))

/-- **Unions of spirals.** For curves without crossings and degrees, one for arcs, a diagram has
as class the product of the Chebyshev polynomials of the classes of the curves; its loops have the
values of the powers of the given ones, and when these are not null-homotopic it has no null
segment. -/
theorem exists_spiralUnion {n : ℕ} (G : Fin n → CurveDiagram S)
    (a : ∀ i, Fin (G i).numCurves) (hG : ∀ i, ((G i).single (a i)).IsCrossingless)
    (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) (harc : ∀ i, (G i).isArc (a i) = true → k i = 1) :
    ∃ (U : CurveDiagram S) (e : Fin n ≃ Fin U.numCurves),
      (∀ i, U.isArc (e i) = (G i).isArc (a i)) ∧
      ClassicalSkeinAlgebra.mk U =
        ∏ i, aeval (ClassicalSkeinAlgebra.mk ((G i).single (a i))) (Chebyshev.C ℤ (k i)) ∧
      (∀ i, (G i).isArc (a i) = false → ∃ x₀ : S.freePoints,
        RunsIn x₀ ((G i).curve (a i)) univ ∧ RunsIn x₀ (U.curve (e i)) univ ∧
        IsConj (segmentValue x₀ (U.curve (e i)) 0 1)
          (segmentValue x₀ ((G i).curve (a i)) 0 1 ^ k i)) ∧
      ((∀ i, (G i).isArc (a i) = false →
          ¬IsNullSegment S.freePoints ((G i).curve (a i)) 0 1) → U.HasNoNullSegment) := by
  obtain ⟨P, e, he⟩ := exists_generalPosition_copies G a hG
  have hP : ∀ j, (P.single j).IsCrossingless := fun j => by
    simpa using (he (e.symm j)).1
  obtain ⟨c, hT, hc⟩ := exists_spirals P hP (fun j => k (e.symm j)) (fun j => hk _) Finset.univ
  -- the value of a closed segment of a spiral
  have hval : ∀ i, (G i).isArc (a i) = false → ∃ x₀ : S.freePoints,
      RunsIn x₀ ((G i).curve (a i)) univ ∧ RunsIn x₀ (c (e i)) univ ∧
      ∀ s t : ℝ, ∀ m : ℕ, c (e i) s = c (e i) t → (k i : ℝ) * (t - s) = m →
        IsConj (segmentValue x₀ (c (e i)) s t)
          (segmentValue x₀ ((G i).curve (a i)) 0 1 ^ m) := by
    intro i hi
    obtain ⟨-, hea, -, hv⟩ := he i
    obtain ⟨x₀, hx₀, hxP, hconj⟩ := hv hi
    obtain ⟨-, H, θ, hH, hHU, hHp, hH0, hH1, hHd⟩ :=
      (hc (e i)).2 (Finset.mem_univ _) (hea.trans hi)
    simp only [Equiv.symm_apply_apply] at hH1 hHd
    have hper := P.isTransverse.periodic (hea.trans hi)
    have hrun : RunsIn x₀ (c (e i)) univ := by
      have h' := (HasSameLoopValue.of_homotopy (U := S.freePoints) hH.continuousOn
        (fun u _ t => hHU u t) (fun u _ => hHp u)) x₀
      rw [← hH0]
      exact h'.1.2 (hH1 ▸ hxP.affine θ (k i))
    refine ⟨x₀, hx₀, hrun, fun s t m est hm => ?_⟩
    have h := isConj_segmentValue_of_homotopy (x₀ := x₀) (H := H) (a := s) (b := t)
      hH.continuousOn (fun u _ t _ => hHU u t) (hH0 ▸ hrun.mono (subset_univ _))
      fun u _ => (hHd s t est).1 u
    rw [hH0, hH1, segmentValue_affine hxP,
      show θ + (k i : ℝ) * t = θ + k i * s + m by rw [← hm]; ring] at h
    exact h.trans ((isConj_segmentValue_periods hxP hper _ m).symm.trans (hconj.pow m))
  refine ⟨⟨P.numCurves, P.isArc, c, hT⟩, e, fun i => (he i).2.1, ?_, fun i hi => ?_,
    fun hnull j s t hst ht1 hs ht hn => ?_⟩
  · rw [mk_eq_prod_single]
    refine (Fintype.prod_equiv e _ _ fun i => ?_).symm
    obtain ⟨-, hea, hm, -⟩ := he i
    cases hi : (G i).isArc (a i)
    · have h := ((hc (e i)).2 (Finset.mem_univ _) (hea.trans hi)).1
      simp only [Equiv.symm_apply_apply, hm] at h
      exact h.symm
    · rw [harc i hi, Nat.cast_one, Chebyshev.C_one, aeval_X, ← hm]
      exact congrArg ClassicalSkeinAlgebra.mk
        (single_congr rfl ((hc (e i)).1 (.inr (hea.trans hi))).symm)
  · obtain ⟨x₀, hx₀, hrun, hv⟩ := hval i hi
    refine ⟨x₀, hx₀, hrun, hv 0 1 (k i) ?_ (by ring)⟩
    have := (hT.periodic ((he i).2.1.trans hi)) 0
    rw [zero_add] at this
    exact this.symm
  · obtain ⟨i, rfl⟩ := e.surjective j
    cases hi : (G i).isArc (a i)
    · obtain ⟨x₀, hx₀, hrun, hv⟩ := hval i hi
      obtain ⟨-, H, θ, -, -, -, -, -, hd⟩ :=
        (hc (e i)).2 (Finset.mem_univ _) ((he i).2.1.trans hi)
      obtain ⟨-, m, hm⟩ := hd s t hn.apply_eq
      simp only [Equiv.symm_apply_apply] at hm
      have hpos : (0 : ℝ) < m := hm ▸ mul_pos (Nat.cast_pos.2 (hk i)) (sub_pos.2 hst)
      obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by exact_mod_cast hpos.le)
      have h := hv s t M hn.apply_eq (by simpa using hm)
      rw [hn.segmentValue_eq_one (hrun.mono (subset_univ _)), isConj_one_right] at h
      refine hnull i hi ((isNullSegment_iff (hx₀.mono (subset_univ _)) ?_).2 ?_)
      · have := (G i).isTransverse.periodic hi 0
        rw [zero_add] at this
        exact this.symm
      · have := isMulTorsionFree_freePoints S x₀
        exact (pow_eq_one_iff_left (by intro h0; simp [h0] at hpos)).1 h
    · have hj : P.isArc (e i) = true := (he i).2.1.trans hi
      have hcj : c (e i) = P.curve (e i) := (hc (e i)).1 (.inr hj)
      have est : P.curve (e i) s = P.curve (e i) t := hcj ▸ hn.apply_eq
      obtain ⟨-, m, hm⟩ := hP (e i) (0 : Fin 1) (0 : Fin 1) s hs t ht est
      simp only [hj] at hs ht
      have h1 : (m : ℝ) < 1 := by linarith [hs.1, ht.2]
      have h2 : (0 : ℝ) < m := by linarith
      norm_cast at h1 h2
      omega

end Canon.MarkedSurface.CurveDiagram
