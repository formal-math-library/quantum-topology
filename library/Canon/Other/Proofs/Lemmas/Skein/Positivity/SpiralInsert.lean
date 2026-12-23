import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralBandExists
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralValue

/-!
# Spirals about a simple loop of a diagram

A simple loop of a diagram may be replaced by a spiral of small amplitude in a band about it: the
curves still form a diagram, the spiral is homotopic in the free points to the loop run several
times, and its class is the Chebyshev polynomial of the class of the loop.

## Main results

* `Canon.MarkedSurface.CurveDiagram.exists_spiral`.
-/

noncomputable section

open Set Filter Function Polynomial
open scoped Manifold ContDiff Topology Real

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} (D : CurveDiagram S) (i : Fin D.numCurves)

/-- A simple loop has a phase whose half periods meet none of the other curves. -/
lemma exists_phase (hi : D.isArc i = false)
    (hinj : ∀ s t, D.curve i s = D.curve i t → ∃ m : ℤ, t = s + m) :
    ∃ φ : ℝ, ∀ (m : ℤ) j, j ≠ i → ∀ u ∈ paramDomain (D.isArc j),
      D.curve i (φ + m / 2) ≠ D.curve j u := by
  set F : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∃ j, j ≠ i ∧ ∃ u ∈ paramDomain (D.isArc j),
    D.curve i t = D.curve j u}
  have hit : ∀ t, t ∈ innerDomain (D.isArc i) := fun t => by rw [hi]; trivial
  have hF : F.Finite := by
    have hmem : ∀ t ∈ F, D.curve i t ∈ D.crossingPoints := by
      rintro t ⟨-, j, hj, u, hu, e⟩
      refine ⟨i, j, t, hit t, u, ?_, rfl, e.symm, fun h => hj h.1.symm⟩
      refine (mem_innerDomain_or_eq_endParam hu).resolve_right fun h => ?_
      exact D.isTransverse.notMem_marked (hit t) (e ▸ (D.isTransverse.mem_marked_iff hu).2 h)
    have h0 : (F ∩ Ico 0 1).Finite := by
      refine Set.Finite.of_finite_image (D.finite_crossingPoints.subset
        (image_subset_iff.2 fun t ht => hmem t ht.1)) fun s hs t ht e => ?_
      obtain ⟨m, hm⟩ := hinj s t e
      have l1 : (m : ℝ) < 1 := by linarith [hs.2.1, ht.2.2]
      have l2 : (-1 : ℝ) < m := by linarith [ht.2.1, hs.2.2]
      have : m < 1 ∧ -1 < m := ⟨by exact_mod_cast l1, by exact_mod_cast l2⟩
      rw [hm, show m = 0 by omega, Int.cast_zero, add_zero]
    refine (h0.union (finite_singleton 1)).subset fun t ht => ?_
    rcases ht.1.2.eq_or_lt with h | h
    exacts [.inr h, .inl ⟨ht, ht.1.1, h⟩]
  obtain ⟨φ, hφ, hφF⟩ := ((Ioo_infinite (show (0 : ℝ) < 1 / 2 by norm_num)).sdiff
    (hF.union (hF.preimage (f := fun t : ℝ => t + 1 / 2)
      (add_left_injective _).injOn))).nonempty
  rw [mem_union, not_or] at hφF
  refine ⟨φ, fun m j hj u hu e => ?_⟩
  have hper : ∀ (t : ℝ) (k : ℤ), D.curve i (t + k) = D.curve i t := fun t k => by
    simpa using (D.isTransverse.periodic hi).int_mul k t
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [show φ + ((2 * k : ℤ) : ℝ) / 2 = φ + k by push_cast; ring, hper] at e
    exact hφF.1 ⟨⟨hφ.1.le, by linarith [hφ.2]⟩, j, hj, u, hu, e⟩
  · rw [show φ + ((2 * k + 1 : ℤ) : ℝ) / 2 = φ + 1 / 2 + k by push_cast; ring, hper] at e
    exact hφF.2 ⟨⟨by linarith [hφ.1], by linarith [hφ.2]⟩, j, hj, u, hu, e⟩

/-- Near a crossing of the middle line of a band with another curve, the curves that nearly follow
the band cross that curve transversely, away from the integers and from a given closed set. -/
lemma eventually_crossed (hi : D.isArc i = false) {B : LoopBand S} {φ : ℝ}
    (hB : ∀ X, B.toFun (planePoint X 0) = D.curve i (φ + X / 2))
    (hφ : ∀ (m : ℤ) j, j ≠ i → ∀ u ∈ paramDomain (D.isArc j),
      D.curve i (φ + m / 2) ≠ D.curve j u)
    {E : Set S.carrier} (hE : IsClosed E) (hEi : ∀ t, D.curve i t ∉ E) {j : Fin D.numCurves}
    (hj : j ≠ i) {X₀ u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (e : D.curve i (φ + X₀ / 2) = D.curve j u₀) :
    ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝[{z | z.2.2 ∈ Icc (0 : ℝ) 1}] ((0 : ℝ × ℝ), X₀, u₀),
      B.toFun (planePoint z.2.1 z.1.1) = D.curve j z.2.2 → (∀ m : ℤ, z.2.1 ≠ m) ∧
        LinearIndependent ℝ ![B.differential (planePoint z.2.1 z.1.1) (planePoint 1 z.1.2),
          curveVelocityWithin S (D.isArc j) (D.curve j) z.2.2] ∧ D.curve j z.2.2 ∉ E := by
  obtain ⟨-, hc, -, -, hfree, hpair, -, -⟩ := D.isTransverse
  set T : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | z.2.2 ∈ Icc (0 : ℝ) 1}
  have hIcc : Icc (0 : ℝ) 1 ⊆ paramDomain (D.isArc j) := by
    cases D.isArc j <;> simp [paramDomain]
  have hT : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2) (𝓝[T] ((0 : ℝ × ℝ), X₀, u₀))
      (𝓝[paramDomain (D.isArc j)] u₀) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_snd.comp continuous_snd).tendsto' _ _ rfl).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => hIcc hz⟩
  have hcj : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => D.curve j z.2.2)
      (𝓝[T] ((0 : ℝ × ℝ), X₀, u₀)) (𝓝 (D.curve j u₀)) :=
    (((hc j).continuousOn u₀ (hIcc hu₀)).tendsto).comp hT
  set G : (ℝ × ℝ) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) := fun z => planePoint z.2.1 z.1.1
  have hG : Continuous G := (show ContDiff ℝ ∞ G from contDiff_iff_contDiffAt.2 fun _ =>
    contDiffAt_planePoint (by fun_prop) (by fun_prop)).continuous
  have hti : φ + X₀ / 2 ∈ innerDomain (D.isArc i) := by rw [hi]; trivial
  have hui : u₀ ∈ innerDomain (D.isArc j) :=
    (mem_innerDomain_or_eq_endParam (hIcc hu₀)).resolve_right fun h =>
      (hfree i _ hti).2 (e ▸ (D.isTransverse.mem_marked_iff (hIcc hu₀)).2 h)
  have hX : ∀ m : ℤ, X₀ ≠ m := fun m hm => hφ m j hj u₀ (hIcc hu₀) (hm ▸ e)
  have hEq : D.curve j u₀ ∉ E := e ▸ hEi _
  -- the velocity of the middle line
  have hv : curveVelocityWithin S (D.isArc i) (D.curve i) (φ + X₀ / 2) =
      (2 : ℝ) • B.differential (planePoint X₀ 0) (planePoint 1 0) := by
    have hpath : B.path (fun t => 2 * t - 2 * φ) (fun _ => 0) = D.curve i :=
      funext fun t => (hB _).trans (congrArg _ (by ring))
    have h := B.velocity_path (x := fun t => 2 * t - 2 * φ) (y := fun _ => (0 : ℝ)) (by fun_prop)
      contDiff_const (φ + X₀ / 2)
    rw [hpath, show deriv (fun t : ℝ => 2 * t - 2 * φ) (φ + X₀ / 2) = 2 by simp, deriv_const,
      show 2 * (φ + X₀ / 2) - 2 * φ = X₀ by ring] at h
    rw [hi, h, ← map_smul]
    exact congrArg _ (plane_ext (by simp) (by simp))
  set κ := chartCoords (D.curve j u₀)
  have hκ : D.curve j u₀ ∈ κ.source := mem_chartCoords_source _
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := κ ∘ B.toFun
  have hz0 : B.toFun (planePoint X₀ 0) = D.curve j u₀ := (hB _).trans e
  have hchain : ∀ {w}, B.toFun w ∈ κ.source → ∀ v,
      fderiv ℝ f w v = κ.differential (B.toFun w) (B.differential w v) := fun {w} hw v => by
    have h := (κ.hasMFDerivAt hw).comp w
      ((B.contMDiff w).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [← mfderiv_eq_fderiv, h.mfderiv]
    rfl
  have hf : ContDiffAt ℝ ∞ f (planePoint X₀ 0) :=
    (((κ.contMDiffOn_toFun _ (hz0 ▸ hκ)).contMDiffAt
      (κ.open_source.mem_nhds (hz0 ▸ hκ))).comp _ (B.contMDiff _)).contDiffAt
  have hli : frameDet (fderiv ℝ f (planePoint X₀ 0) (planePoint 1 0))
      (κ.differential (D.curve j u₀) (curveVelocityWithin S (D.isArc j) (D.curve j) u₀)) ≠ 0 := by
    refine frameDet_ne_zero_of_linearIndependent ?_
    rw [hchain (hz0 ▸ hκ), hz0, ← κ.linearIndependent_iff hκ]
    have := hpair i j _ hti u₀ hui e fun h => hj h.1.symm
    rw [hv] at this
    rw [LinearIndependent.pair_iff] at this ⊢
    intro a b hab
    obtain ⟨h1, h2⟩ := this (a / 2) b (by rw [smul_smul, div_mul_cancel₀ _ two_ne_zero, hab])
    exact ⟨by linarith, h2⟩
  have hcont : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => frameDet
      (fderiv ℝ f (G z) (planePoint 1 z.1.2)) (κ.differential (D.curve j z.2.2)
        (curveVelocityWithin S (D.isArc j) (D.curve j) z.2.2)))
      (𝓝[T] ((0 : ℝ × ℝ), X₀, u₀)) (𝓝 (frameDet (fderiv ℝ f (planePoint X₀ 0) (planePoint 1 0))
      (κ.differential (D.curve j u₀) (curveVelocityWithin S (D.isArc j) (D.curve j) u₀)))) := by
    have h1 : Tendsto (fun z => fderiv ℝ f (G z)) (𝓝[T] ((0 : ℝ × ℝ), X₀, u₀))
        (𝓝 (fderiv ℝ f (planePoint X₀ 0))) :=
      ((hf.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp
        (hG.tendsto' _ _ rfl)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => planePoint 1 z.1.2)
        (𝓝[T] ((0 : ℝ × ℝ), X₀, u₀)) (𝓝 (planePoint 1 0)) :=
      ((show ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (ℝ × ℝ) => planePoint 1 z.1.2 from
        contDiff_iff_contDiffAt.2 fun _ => contDiffAt_planePoint (by fun_prop) (by fun_prop)
        ).continuous.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
    have h3 := ((continuousWithinAt_differential_velocity (hc j) κ (hIcc hu₀) hκ).tendsto).comp hT
    exact ((by unfold frameDet; fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) => frameDet p.1 p.2).tendsto _).comp
        ((((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
          (F := EuclideanSpace ℝ (Fin 2))).continuous.tendsto _).comp
            (h1.prodMk_nhds h2)).prodMk_nhds h3)
  filter_upwards [hcont.eventually_ne hli, hcj.eventually (κ.open_source.mem_nhds hκ),
    hcj.eventually (hE.isOpen_compl.mem_nhds hEq),
    ((continuous_fst.comp continuous_snd).tendsto' ((0 : ℝ × ℝ), X₀, u₀) X₀ rfl).mono_left
      nhdsWithin_le_nhds |>.eventually
        (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.mem_nhds
          (show X₀ ∈ (range ((↑) : ℤ → ℝ))ᶜ from fun ⟨m, hm⟩ => hX m hm.symm))]
    with z h1 h2 h3 h4 he
  refine ⟨fun m hm => h4 ⟨m, hm.symm⟩, ?_, h3⟩
  have hw : B.toFun (G z) ∈ κ.source := he ▸ h2
  rw [hchain hw, show B.toFun (G z) = D.curve j z.2.2 from he] at h1
  exact (κ.linearIndependent_iff h2 _ _).2 (linearIndependent_of_frameDet h1)

/-- Near the middle line of a band round a loop the other curves are crossed transversely by the
curves that nearly follow the band, away from the integers and from their own crossings. -/
lemma exists_amplitude (hi : D.isArc i = false) {B : LoopBand S} {φ : ℝ}
    (hB : ∀ X, B.toFun (planePoint X 0) = D.curve i (φ + X / 2))
    (hφ : ∀ (m : ℤ) j, j ≠ i → ∀ u ∈ paramDomain (D.isArc j),
      D.curve i (φ + m / 2) ≠ D.curve j u) :
    ∃ δ > 0, ∀ X Y s : ℝ, |Y| < δ → |s| < δ → ∀ j, j ≠ i → ∀ u ∈ innerDomain (D.isArc j),
      B.toFun (planePoint X Y) = D.curve j u →
      (∀ m : ℤ, X ≠ m) ∧
      LinearIndependent ℝ ![B.differential (planePoint X Y) (planePoint 1 s),
        curveVelocityWithin S (D.isArc j) (D.curve j) u] ∧
      ∀ l, l ≠ i → ∀ u' ∈ innerDomain (D.isArc l), D.curve l u' = D.curve j u →
        l = j ∧ ∃ m : ℤ, u' = u + m := by
  obtain ⟨hper, hc, -, -, hfree, hpair, htriple, -⟩ := D.isTransverse
  set E : Set S.carrier := {x | ∃ j l, j ≠ i ∧ l ≠ i ∧ ∃ u ∈ innerDomain (D.isArc j),
    ∃ u' ∈ innerDomain (D.isArc l), D.curve j u = x ∧ D.curve l u' = x ∧
      ¬(j = l ∧ ∃ m : ℤ, u' = u + m)}
  have hE : IsClosed E := (D.finite_crossingPoints.subset (by
    rintro x ⟨j, l, -, -, u, hu, u', hu', h1, h2, h3⟩
    exact ⟨j, l, u, hu, u', hu', h1, h2, h3⟩)).isClosed
  have hEi : ∀ t, D.curve i t ∉ E := by
    rintro t ⟨j', l, hj', hl, v, hv, v', hv', h1, h2, h3⟩
    rcases htriple i j' l t (by rw [hi]; trivial) v hv v' hv' h1.symm (h1.trans h2.symm)
      with h | h | h
    exacts [hj' h.1.symm, h3 h, hl h.1.symm]
  -- the conditions at one pair of parameters
  set P : Fin D.numCurves → ℝ × ℝ → ℝ × ℝ → Prop := fun j a p =>
    j ≠ i → p.2 ∈ Icc (0 : ℝ) 1 → B.toFun (planePoint p.1 a.1) = D.curve j p.2 →
      (∀ m : ℤ, p.1 ≠ m) ∧
      LinearIndependent ℝ ![B.differential (planePoint p.1 a.1) (planePoint 1 a.2),
        curveVelocityWithin S (D.isArc j) (D.curve j) p.2] ∧ D.curve j p.2 ∉ E with hP
  have hloc : ∀ j, ∀ p : ℝ × ℝ, ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (0, p), P j z.1 z.2 := by
    intro j ⟨X₀, u₀⟩
    by_cases hj : j = i
    · exact Eventually.of_forall fun z h => absurd hj h
    by_cases hu₀ : u₀ ∈ Icc (0 : ℝ) 1
    swap
    · filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually
        (isClosed_Icc.isOpen_compl.mem_nhds hu₀)] with z hz _ h
      exact absurd h hz
    set T : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | z.2.2 ∈ Icc (0 : ℝ) 1}
    suffices h : ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝[T] ((0 : ℝ × ℝ), X₀, u₀),
      B.toFun (planePoint z.2.1 z.1.1) =
        D.curve j z.2.2 → (∀ m : ℤ, z.2.1 ≠ m) ∧
        LinearIndependent ℝ ![B.differential (planePoint z.2.1 z.1.1) (planePoint 1 z.1.2),
          curveVelocityWithin S (D.isArc j) (D.curve j) z.2.2] ∧ D.curve j z.2.2 ∉ E by
      filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz _ h1 h2 using hz h1 h2
    have hIcc : Icc (0 : ℝ) 1 ⊆ paramDomain (D.isArc j) := by
      cases D.isArc j <;> simp [paramDomain]
    have hT : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.2) (𝓝[T] ((0 : ℝ × ℝ), X₀, u₀))
        (𝓝[paramDomain (D.isArc j)] u₀) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_snd.comp continuous_snd).tendsto' _ _ rfl).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => hIcc hz⟩
    have hb : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => B.toFun (planePoint z.2.1 z.1.1))
        (𝓝[T] ((0 : ℝ × ℝ), X₀, u₀)) (𝓝 (D.curve i (φ + X₀ / 2))) := by
      rw [← hB]
      exact ((B.contMDiff.continuous.comp (show ContDiff ℝ ∞
        fun z : (ℝ × ℝ) × (ℝ × ℝ) => planePoint z.2.1 z.1.1 from contDiff_iff_contDiffAt.2 fun _ =>
          contDiffAt_planePoint (by fun_prop) (by fun_prop)).continuous).tendsto _).mono_left
            nhdsWithin_le_nhds
    have hcj : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => D.curve j z.2.2)
        (𝓝[T] ((0 : ℝ × ℝ), X₀, u₀)) (𝓝 (D.curve j u₀)) :=
      (((hc j).continuousOn u₀ (hIcc hu₀)).tendsto).comp hT
    by_cases e : D.curve i (φ + X₀ / 2) = D.curve j u₀
    swap
    · obtain ⟨O, O', hO, hO', hOm, hO'm, hd⟩ := t2_separation e
      filter_upwards [hb.eventually (hO.mem_nhds hOm), hcj.eventually (hO'.mem_nhds hO'm)]
        with z h1 h2 h
      exact absurd h (hd.ne_of_mem h1 h2)
    exact D.eventually_crossed i hi hB hφ hE hEi hj hu₀ e
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      |>.eventually_forall_of_forall_eventually
        (P := fun a p => ∀ j, P j a p) fun p _ => eventually_all.2 fun j => hloc j p)
  refine ⟨δ, hδ, fun X Y s hY hs j hj u hu he => ?_⟩
  set k : ℤ := ⌊X / 2⌋
  have hk : X - 2 * k ∈ Icc (0 : ℝ) 2 :=
    ⟨by linarith [Int.floor_le (X / 2)], by linarith [Int.lt_floor_add_one (X / 2)]⟩
  obtain ⟨n, hn, hnI, hnv, hnc⟩ : ∃ n : ℤ, (D.isArc j = true → n = 0) ∧
      u + n ∈ Icc (0 : ℝ) 1 ∧
      curveVelocityWithin S (D.isArc j) (D.curve j) (u + n) =
        curveVelocityWithin S (D.isArc j) (D.curve j) u ∧
      D.curve j (u + n) = D.curve j u := by
    rcases ha : D.isArc j with _ | _
    · refine ⟨-⌊u⌋, by simp, ⟨by push_cast; linarith [Int.floor_le u],
        by push_cast; linarith [Int.lt_floor_add_one u]⟩, ?_, ?_⟩
      · exact curveVelocityWithin_add_intCast (ha ▸ hc j) (hper j ha) u _
      · simpa using (hper j ha).int_mul (-⌊u⌋) u
    · rw [ha] at hu
      exact ⟨0, fun _ => rfl, by simpa using Ioo_subset_Icc_self hu, by simp, by simp⟩
  have hpt : B.toFun (planePoint (X - 2 * k) Y) = B.toFun (planePoint X Y) :=
    B.toFun_eq_iff.2 ⟨rfl, k, by ring⟩
  obtain ⟨h1, h2, h3⟩ := hball (y := (Y, s)) (by simp [hY, hs])
    (X - 2 * k, u + n) ⟨hk, hnI⟩ j hj hnI (hpt.trans (he.trans hnc.symm))
  rw [B.differential_eq_of_eq hpt.symm, hnv] at h2
  rw [hnc] at h3
  refine ⟨fun m hm => h1 (m - 2 * k) (by push_cast; linarith), h2, fun l hl u' hu' h => ?_⟩
  by_contra hne
  exact h3 ⟨j, l, hj, hl, u, hu, u', hu', rfl, h, fun h => hne ⟨h.1.symm, h.2⟩⟩

/-- The spiral in a band about a loop, together with the other curves, is a diagram. -/
lemma isTransverseMulticurve_update (hi : D.isArc i = false) {B : LoopBand S} {δ : ℝ}
    (P : SymmetricLoop) {q : ℝ} (hq : q ≠ 0) (hx : ∀ v, deriv P.x v = q)
    (hy : ∀ v, |P.y v| < δ) (hdy : ∀ v, |deriv P.y v / q| < δ)
    (hδ : ∀ X Y s : ℝ, |Y| < δ → |s| < δ → ∀ j, j ≠ i → ∀ u ∈ innerDomain (D.isArc j),
      B.toFun (planePoint X Y) = D.curve j u →
      (∀ m : ℤ, X ≠ m) ∧
      LinearIndependent ℝ ![B.differential (planePoint X Y) (planePoint 1 s),
        curveVelocityWithin S (D.isArc j) (D.curve j) u] ∧
      ∀ l, l ≠ i → ∀ u' ∈ innerDomain (D.isArc l), D.curve l u' = D.curve j u →
        l = j ∧ ∃ m : ℤ, u' = u + m) :
    IsTransverseMulticurve S D.isArc
      (Function.update D.curve i (B.path (fun t => P.x (2 * t)) fun t => P.y (2 * t))) := by
  obtain ⟨hper, hc, hv, hends, hfree, hpair, htriple, hdirs⟩ := D.isTransverse
  obtain ⟨pper, pc, pv, -, pfree, ppair, ptriple, -⟩ := P.isTransverseMulticurve B
  set γ := B.path (fun t => P.x (2 * t)) fun t => P.y (2 * t)
  set c := Function.update D.curve i γ
  have hci : c i = γ := Function.update_self ..
  have hcj : ∀ j, j ≠ i → c j = D.curve j := fun j hj => Function.update_of_ne hj ..
  have hvel : ∀ s, curveVelocityWithin S false γ s = (2 * q) •
      B.differential (planePoint (P.x (2 * s)) (P.y (2 * s)))
        (planePoint 1 (deriv P.y (2 * s) / q)) := fun s => by
    rw [show curveVelocityWithin S false γ s = _ from
        B.velocity_path (x := fun t => P.x (2 * t)) (y := fun t => P.y (2 * t))
          (P.contDiff_x.comp (by fun_prop)) (P.contDiff_y.comp (by fun_prop)) s,
      ← map_smul, SymmetricLoop.deriv_comp_two_mul, SymmetricLoop.deriv_comp_two_mul, hx]
    exact congrArg _ (plane_ext (by simp) (by simp; field_simp))
  have hhit := fun j (hj : j ≠ i) s u (hu : u ∈ innerDomain (D.isArc j))
      (e : γ s = D.curve j u) => hδ _ _ _ (hy (2 * s)) (hdy (2 * s)) j hj u hu e
  have hdouble : ∀ r s, γ r = γ s → (∃ m : ℤ, s = r + m) ∨ ∃ m : ℤ, P.x (2 * r) = m := by
    intro r s e
    rcases P.eq_cases B (v := 2 * r) (v' := 2 * s) e with
      ⟨k, hk⟩ | ⟨u, ⟨-, m, hm⟩, k, l, h | h⟩
    · exact .inl ⟨k, by linarith⟩
    · exact .inr ⟨m + 2 * (k * (P.last - P.first)), by
        rw [h.1, P.x_add_two_mul, hm]; push_cast; ring⟩
    · exact .inr ⟨2 * P.first - m + 2 * (k * (P.last - P.first)), by
        rw [h.1, P.x_add_two_mul, P.x_neg, hm]; push_cast; ring⟩
  refine ⟨fun j hj => ?_, fun j => ?_, fun j t ht => ?_, fun j hj b => ?_, fun j t ht => ?_,
    fun j l s hs t ht e hne => ?_, fun j l o r hr s hs t ht e e' => ?_,
    fun j l hj hl => ?_⟩
  · by_cases h : j = i
    · rw [h, hci]; exact pper 0 rfl
    · rw [hcj j h]; exact hper j hj
  · by_cases h : j = i
    · rw [h, hci, hi]; exact pc 0
    · rw [hcj j h]; exact hc j
  · by_cases h : j = i
    · rw [h, hci, hi]; exact pv 0 t trivial
    · rw [hcj j h]; exact hv j t ht
  · rw [hcj j (fun h => by rw [h, hi] at hj; simp at hj)]
    exact hends j hj b
  · by_cases h : j = i
    · rw [h, hci]; exact pfree 0 t trivial
    · rw [hcj j h]; exact hfree j t ht
  · by_cases h : j = i <;> by_cases h' : l = i
    · subst h h'
      rw [hci] at e ⊢
      rw [hi]
      exact ppair 0 0 s trivial t trivial e fun hh => hne ⟨rfl, hh.2⟩
    · subst h
      rw [hci, hcj l h'] at e ⊢
      rw [hi, hvel]
      obtain ⟨-, hli, -⟩ := hhit l h' s t ht e
      rw [LinearIndependent.pair_iff] at hli ⊢
      intro a b hab
      obtain ⟨h1, h2⟩ := hli (a * (2 * q)) b (by rwa [← smul_smul])
      exact ⟨(mul_eq_zero.1 h1).resolve_right (mul_ne_zero two_ne_zero hq), h2⟩
    · subst h'
      rw [hci, hcj j h] at e ⊢
      rw [hi, hvel]
      obtain ⟨-, hli, -⟩ := hhit j h t s hs e.symm
      rw [LinearIndependent.pair_iff] at hli ⊢
      intro a b hab
      obtain ⟨h1, h2⟩ := hli (b * (2 * q)) a (by rw [← smul_smul, add_comm]; exact hab)
      exact ⟨h2, (mul_eq_zero.1 h1).resolve_right (mul_ne_zero two_ne_zero hq)⟩
    · rw [hcj j h, hcj l h'] at e ⊢
      exact hpair j l s hs t ht e hne
  · by_cases h : j = i <;> by_cases h' : l = i <;> by_cases h'' : o = i
    · subst h h' h''
      rw [hci] at e e'
      refine (ptriple 0 0 0 r trivial s trivial t trivial e e').imp (fun hh => ⟨rfl, hh.2⟩)
        (Or.imp (fun hh => ⟨rfl, hh.2⟩) fun hh => ⟨rfl, hh.2⟩)
    · subst h h'
      rw [hci] at e e'
      rw [hcj o h''] at e'
      rcases hdouble r s e with hh | ⟨m, hm⟩
      · exact .inl ⟨rfl, hh⟩
      · exact absurd hm ((hhit o h'' r t ht (e.trans e')).1 m)
    · subst h h''
      rw [hci, hcj l h'] at e
      rw [hci, hcj l h'] at e'
      rcases hdouble r t (e.trans e') with hh | ⟨m, hm⟩
      · exact .inr (.inr ⟨rfl, hh⟩)
      · exact absurd hm ((hhit l h' r s hs e).1 m)
    · subst h
      rw [hci, hcj l h'] at e
      rw [hcj l h', hcj o h''] at e'
      obtain ⟨h1, h2⟩ := (hhit l h' r s hs e).2.2 o h'' t ht e'.symm
      exact .inr (.inl ⟨h1.symm, h2⟩)
    · subst h' h''
      rw [hci, hcj j h] at e
      rw [hci] at e'
      rcases hdouble s t e' with hh | ⟨m, hm⟩
      · exact .inr (.inl ⟨rfl, hh⟩)
      · exact absurd hm ((hhit j h s r hr e.symm).1 m)
    · subst h'
      rw [hci, hcj j h] at e
      rw [hci, hcj o h''] at e'
      obtain ⟨h1, h2⟩ := (hhit j h s r hr e.symm).2.2 o h'' t ht (e'.symm.trans e.symm)
      exact .inr (.inr ⟨h1.symm, h2⟩)
    · subst h''
      rw [hcj j h, hcj l h'] at e
      rw [hci, hcj l h'] at e'
      obtain ⟨h1, m, hm⟩ := (hhit l h' t s hs e'.symm).2.2 j h r hr e
      exact .inl ⟨h1, -m, by push_cast; linarith⟩
    · rw [hcj j h, hcj l h'] at e
      rw [hcj l h', hcj o h''] at e'
      exact htriple j l o r hr s hs t ht e e'
  · rw [hcj j (fun h => by rw [h, hi] at hj; simp at hj),
      hcj l (fun h => by rw [h, hi] at hl; simp at hl)]
    exact hdirs j l hj hl

/-- **A spiral about a simple loop of a diagram.** -/
theorem exists_spiral (hi : D.isArc i = false)
    (hinj : ∀ s t, D.curve i s = D.curve i t → ∃ m : ℤ, t = s + m) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (H : ℝ → ℝ → S.carrier) (θ : ℝ)
      (hT : IsTransverseMulticurve S D.isArc (Function.update D.curve i (H 0))),
      Continuous (uncurry H) ∧ (∀ u t, H u t ∈ S.freePoints) ∧ (∀ u, Periodic (H u) 1) ∧
      (∀ t, H 1 t = D.curve i (θ + k * t)) ∧
      (∀ s t, H 0 s = H 0 t → (∀ u, H u s = H u t) ∧ ∃ j : ℤ, (k : ℝ) * (t - s) = j) ∧
      ClassicalSkeinAlgebra.mk
          ((⟨D.numCurves, D.isArc, Function.update D.curve i (H 0), hT⟩ :
            CurveDiagram S).single i) =
        aeval (ClassicalSkeinAlgebra.mk (D.single i)) (Chebyshev.C ℤ k) := by
  obtain ⟨φ, hφ⟩ := D.exists_phase i hi hinj
  obtain ⟨B, hB⟩ := D.exists_loopBand i hi hinj φ
  obtain ⟨δ, hδ, hgood⟩ := D.exists_amplitude i hi hB hφ
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.1 hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < δ / 5 := by linarith
  set P := SymmetricLoop.spiral 0 k (δ / 5) (Int.natCast_ne_zero.2 hk0) (.inl hd.ne')
  have hx : ∀ v, deriv P.x v = (k : ℝ) := fun v => by simp [P, SymmetricLoop.spiral]
  have hy : ∀ v, |P.y v| < δ := fun v => by
    show |-(δ / 5) * Real.cos (π * v)| < δ
    rw [abs_mul, abs_neg, abs_of_pos hd]
    nlinarith [Real.abs_cos_le_one (π * v), abs_nonneg (Real.cos (π * v))]
  have hdy : ∀ v, |deriv P.y v / k| < δ := fun v => by
    show |deriv (fun v => -(δ / 5) * Real.cos (π * v)) v / k| < δ
    rw [(SymmetricLoop.hasDerivAt_spiral_y (δ / 5) v).deriv, abs_div, Nat.abs_cast, abs_mul,
      abs_of_pos (mul_pos hd Real.pi_pos), div_lt_iff₀ (by linarith)]
    nlinarith [Real.abs_sin_le_one (π * v), Real.pi_le_four, Real.pi_pos,
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (π * v)) (mul_pos hd Real.pi_pos).le]
  set H : ℝ → ℝ → S.carrier := fun u t =>
    B.toFun (planePoint (P.x (2 * t)) ((1 - u) * P.y (2 * t))) with hH
  have hH0 : H 0 = B.path (fun t => P.x (2 * t)) fun t => P.y (2 * t) := by
    funext t; simp [hH, LoopBand.path]
  have hT : IsTransverseMulticurve S D.isArc (Function.update D.curve i (H 0)) := by
    rw [hH0]
    exact D.isTransverseMulticurve_update i hi P (by linarith) hx hy hdy hgood
  refine ⟨H, φ, hT, ?_, fun u t => B.mem_freePoints _, fun u t => ?_, fun t => ?_,
    fun s t e => ?_, ?_⟩
  · exact B.contMDiff.continuous.comp
      (show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        planePoint (P.x (2 * p.2)) ((1 - p.1) * P.y (2 * p.2)) from
        contDiff_iff_contDiffAt.2 fun p => contDiffAt_planePoint
          (P.contDiff_x.comp (by fun_prop)).contDiffAt
          ((contDiff_const.sub contDiff_fst).mul
            (P.contDiff_y.comp (by fun_prop))).contDiffAt).continuous
  · refine B.toFun_eq_iff.2 ⟨?_, -k, ?_⟩
    · rw [mul_add, mul_one, P.y_periodic]
    · rw [mul_add, mul_one, P.x_add_two]; simp [P, SymmetricLoop.spiral]
  · simp [hH, P, SymmetricLoop.spiral, hB]; ring_nf
  · obtain ⟨e1, j, hj⟩ := B.toFun_eq_iff.1 e
    refine ⟨fun u => B.toFun_eq_iff.2 ⟨?_, j, hj⟩, j, ?_⟩
    · rw [show P.y (2 * s) = P.y (2 * t) by simpa using e1]
    · simp [P, SymmetricLoop.spiral] at hj; linarith
  refine (ClassicalSkeinAlgebra.mk_eq_of_isIsotopic (.of_image_eq ?_)).trans
    ((SymmetricLoop.mk_spiral B hk0 hd).trans ?_)
  · rw [image_single]
    show Function.update D.curve i (H 0) i '' paramDomain (D.isArc i) = _
    rw [Function.update_self, hH0, hi]
    exact (iUnion_const (ι := Fin 1) _).symm
  · congr 2
    refine ClassicalSkeinAlgebra.mk_eq_of_isIsotopic (.of_image_eq ?_)
    rw [image_single]
    refine Eq.trans (b := range (B.path (fun t => SymmetricLoop.core.x (2 * t))
      fun t => SymmetricLoop.core.y (2 * t))) ((iUnion_const (ι := Fin 1) _).trans image_univ) ?_
    rw [component, hi, paramDomain, Bool.cond_false, image_univ]
    ext p
    simp only [mem_range, LoopBand.path, SymmetricLoop.core, SymmetricLoop.spiral]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨φ + t, by simp [hB]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t - φ, by simp [hB]⟩

end Canon.MarkedSurface.CurveDiagram

end
