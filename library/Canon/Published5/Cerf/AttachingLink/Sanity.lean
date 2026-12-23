/-
Tests of the attaching links in a four-manifold.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Published5.AttachingLinks
import Canon.Manifold.Morse.Sanity
import Canon.Published5.Cerf.AttachingLink
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests of the attaching links in a four-manifold
-/

namespace Published5.Cerf.AttachingLinkTests

open Filter Set Metric Manifold
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The differential of a function vanishes at a local extremum. -/
theorem mfderiv_eq_zero_of_isLocalExtr {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f x) (h : IsLocalExtr f x) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x = 0 := by
  rw [hf.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  refine IsLocalExtr.fderiv_eq_zero ?_
  have hc : ContinuousAt (chartAt (EuclideanSpace ℝ (Fin 4)) x).symm
      (chartAt (EuclideanSpace ℝ (Fin 4)) x x) :=
    (chartAt _ x).continuousAt_symm (mem_chart_target _ x)
  have hx : (chartAt (EuclideanSpace ℝ (Fin 4)) x).symm (chartAt (EuclideanSpace ℝ (Fin 4)) x x) =
      x := (chartAt _ x).left_inv (mem_chart_source _ x)
  rcases h with h | h
  · have h' : IsLocalMin f ((chartAt (EuclideanSpace ℝ (Fin 4)) x).symm
      (chartAt (EuclideanSpace ℝ (Fin 4)) x x)) := by rwa [hx]
    exact Or.inl (h'.comp_continuous hc)
  · have h' : IsLocalMax f ((chartAt (EuclideanSpace ℝ (Fin 4)) x).symm
      (chartAt (EuclideanSpace ℝ (Fin 4)) x x)) := by rwa [hx]
    exact Or.inr (h'.comp_continuous hc)

variable [T2Space M] [IsManifold (𝓡 4) ∞ M] (L : AttachingLink M)

/-- The level contains no critical point. -/
theorem cut_ne_zero {x : M} (hx : IsCriticalPoint (𝓡 4) L.cut x) : L.cut x ≠ 0 := by
  intro h
  obtain ⟨-, hs⟩ := L.isRegularValue_cut x h
  obtain ⟨v, hv⟩ := hs (1 : ℝ)
  rw [hx.2] at hv
  exact zero_ne_one (α := ℝ) hv

/-- A point of the level is no local extremum of the function. -/
theorem not_isLocalExtr {x : M} (hx : L.cut x = 0) : ¬IsLocalExtr L.cut x := fun h =>
  have hd := L.contMDiff_cut.mdifferentiableAt (x := x) (by simp)
  cut_ne_zero L ⟨hd, mfderiv_eq_zero_of_isLocalExtr hd h⟩ hx

/-- There are finitely many handles below the level. -/
theorem finite_setOf_isCriticalPoint :
    {p | IsCriticalPoint (𝓡 4) L.cut p ∧ L.cut p < 0}.Finite := by
  by_contra hinf
  obtain ⟨p, hp, hacc⟩ := (Set.not_finite.1 hinf).exists_accPt_of_subset_isCompact
    L.isCompact_nonpos fun x hx => hx.2.le
  have hcrit : IsCriticalPoint (𝓡 4) L.cut p :=
    (isClosed_setOf_isCriticalPoint (L.contMDiff_cut.of_le (by simp))).closure_subset_iff.2
      (fun _ h => h.1) hacc.clusterPt.mem_closure
  rw [accPt_iff_frequently_nhdsNE] at hacc
  have h :=
    MorseSanity.IsNondegenerateCriticalPointB.eventually_not_isCriticalPoint_of_isInteriorPoint
      (𝓡 4) (L.isNondegenerate_of_neg p hcrit (lt_of_le_of_ne hp (cut_ne_zero L hcrit)))
      L.contMDiff_cut BoundarylessManifold.isInteriorPoint
  exact hacc (h.mono fun y hy hy' => hy hy'.1)

/-- If there is a point below the level, then there is a handle. -/
theorem exists_isCriticalPoint {x : M} (hx : L.cut x < 0) :
    ∃ p, IsCriticalPoint (𝓡 4) L.cut p ∧ L.cut p < 0 := by
  obtain ⟨p, hp, hmin⟩ := L.isCompact_nonpos.exists_isMinOn ⟨x, hx.le⟩
    L.contMDiff_cut.continuous.continuousOn
  have hp0 : L.cut p < 0 := lt_of_le_of_lt (hmin hx.le) hx
  have hd := L.contMDiff_cut.mdifferentiableAt (x := p) (by simp)
  refine ⟨p, ⟨hd, mfderiv_eq_zero_of_isLocalExtr hd (Or.inl (Eventually.of_forall fun y => ?_))⟩,
    hp0⟩
  rcases le_or_gt (L.cut y) 0 with h | h
  · exact hmin h
  · exact (hp0.trans h).le

/-- The level is the boundary of the part below it. -/
theorem frontier_neg : frontier {x | L.cut x < 0} = {x | L.cut x = 0} := by
  refine Subset.antisymm (frontier_lt_subset_eq L.contMDiff_cut.continuous continuous_const)
    fun x hx => ⟨?_, fun h => ?_⟩
  · by_contra h
    refine not_isLocalExtr L hx (Or.inl ?_)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    rw [show L.cut x = 0 from hx]
    exact not_lt.1 fun h' => hy (subset_closure h')
  · exact (interior_subset h).ne hx

/-- The level is the boundary of the part above it. -/
theorem frontier_pos : frontier {x | 0 < L.cut x} = {x | L.cut x = 0} := by
  refine Subset.antisymm ?_ fun x hx => ⟨?_, fun h => ?_⟩
  · intro x hx
    exact (frontier_lt_subset_eq continuous_const L.contMDiff_cut.continuous hx).symm
  · by_contra h
    refine not_isLocalExtr L hx (Or.inr ?_)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    rw [show L.cut x = 0 from hx]
    exact not_lt.1 fun h' => hy (subset_closure h')
  · exact (interior_subset h).ne' hx

/-- The solid tori are disjoint. -/
theorem disjoint_tubes {i j : Fin L.numTubes} (hij : i ≠ j) :
    Disjoint (L.tube i '' {p | ‖p.2‖ ≤ 1}) (L.tube j '' {p | ‖p.2‖ ≤ 1}) := by
  refine disjoint_left.2 ?_
  rintro - ⟨⟨s, w⟩, hw, rfl⟩ ⟨⟨t, w'⟩, hw', h⟩
  exact hij (L.isTubeFamily.injective j i t s w' w hw' hw h).1.symm

/-- The cores of the solid tori and their parallels, the curves `t ↦ L.tube i (t, w)`, form links:
they are disjoint embedded circles. -/
theorem exists_link {m : ℕ} (i : Fin m → Fin L.numTubes) (w : Fin m → ℂ) (hw : ∀ k, ‖w k‖ ≤ 1)
    (h : Function.Injective fun k => (i k, w k)) :
    ∃ K : Knot.Link (𝓡 4) M m, ∀ k t, K k t = L.tube (i k) (t, w k) := by
  refine ⟨{
    toFun k t := L.tube (i k) (t, w k)
    contMDiff' k := (L.isTubeFamily.contMDiff _).comp (contMDiff_id.prodMk contMDiff_const)
    periodic' k t := L.isTubeFamily.periodic _ t _
    mfderiv_ne_zero' k t h := ?_
    injective' k l s t h' := ?_ }, fun k t => rfl⟩
  · have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun t : ℝ => (t, w k)) t _ :=
      (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const (w k) t)
    have h1 := (((L.isTubeFamily.contMDiff (i k)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      h0).mfderiv
    have h2 := L.isTubeFamily.mfderiv_injective (i k) t (w k) (hw k)
      ((DFunLike.congr_fun (h1.symm.trans h) (1 : ℝ)).trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h2 : (1 : ℝ) = 0)
  · obtain ⟨h1, h2, h3⟩ := L.isTubeFamily.injective _ _ s t _ _ (hw k) (hw l) h'
    exact ⟨h (Prod.ext h1 h2), h3⟩

/-- The solid tori lie in the boundary of the part below the level. -/
theorem tube_mem_frontier (i : Fin L.numTubes) (p : ℝ × ℂ) :
    L.tube i p ∈ frontier {x | L.cut x < 0} := by
  rw [frontier_neg]
  exact L.isTubeFamily.apply_eq_zero i p

/-- The unit sphere of `ℝ⁴` is a regular level. -/
theorem isRegularValue_norm_sq : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ)
    (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2 - 1) 0 := by
  refine fun x hx => ?_
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
  refine ⟨h.differentiableAt.mdifferentiableAt, fun r => ⟨((show ℝ from r) / 2) • x, ?_⟩⟩
  have hx1 : ‖x‖ ^ 2 = 1 := by linarith [show ‖x‖ ^ 2 - 1 = 0 from hx]
  rw [mfderiv_eq_fderiv, h.fderiv]
  show (2 • innerSL ℝ x) (((show ℝ from r) / 2) • x) = (show ℝ from r)
  rw [map_smul]
  simp [hx1]
  exact div_mul_cancel₀ (show ℝ from r) two_ne_zero

/-- A tubular neighbourhood of a link in the three-sphere gives an attaching link in `ℝ⁴`, with the
unit ball below it. -/
theorem exists_of_tube {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube K) :
    ∃ (L : AttachingLink (EuclideanSpace ℝ (Fin 4))) (σ : Fin L.numTubes ≃ Fin n),
      (∀ x, L.cut x = ‖x‖ ^ 2 - 1) ∧ ∀ i p, L.tube i p = T (σ i) p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcrit : ∀ p, IsCriticalPoint (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2 - 1) p →
      p = 0 := fun p hp => by
    have h := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const 1).fderiv.symm.trans
      (mfderiv_eq_fderiv.symm.trans hp.2)
    have h' : (2 • innerSL ℝ p) p = (0 : ℝ) := DFunLike.congr_fun h p
    simpa using h'
  have hform : (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2 - 1) =
      fun x => -1 + ∑ i, 1 * x i ^ 2 := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq]
    ring_nf
  obtain ⟨h0, hi⟩ := MorseSanity.morseIndex_sum_mul_sq (fun _ : Fin 4 => (1 : ℝ))
    (fun _ => one_ne_zero) (-1)
  rw [← hform] at h0 hi
  refine ⟨⟨fun x => ‖x‖ ^ 2 - 1, ?_, isRegularValue_norm_sq, ?_, fun p hp _ => hcrit p hp ▸ h0,
    fun p hp _ => ?_, n, fun i p => T i p, ?_⟩, Equiv.refl _, fun x => rfl, fun i p => rfl⟩
  · exact ((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff
  · have hball : {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ^ 2 - 1 ≤ 0} = closedBall 0 1 := by
      ext x
      rw [mem_closedBall, dist_zero_right, mem_ofPred_eq, sub_nonpos, sq_le_one_iff_abs_le_one,
        abs_norm]
    exact hball ▸ isCompact_closedBall 0 1
  · rw [hcrit p hp, hi]
    norm_num
  · refine ⟨fun i => ?_, fun i t w => ?_, fun i p => ?_, fun i t w _ => ?_,
      fun i j s t w w' _ _ h => ?_⟩
    · exact (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).comp (T.contMDiff i)
    · exact congrArg Subtype.val (T.periodic i t w)
    · have h : ‖(T i p : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere _
      simp [h]
    · have h1 := (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (m := ∞)
        |>.mdifferentiableAt (x := T i (t, w)) (by simp))
      have h2 := mfderiv_comp (t, w) h1 ((T.contMDiff i).mdifferentiableAt (by simp))
      show Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4)
        ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ∘ T i) (t, w))
      rw [h2]
      exact (injective_mvfderiv_subtypeVal_sphere (n := 3) (T i (t, w))).comp
        (T.mfderiv_injective i (t, w))
    · exact T.injective (Subtype.ext h)

/-- The solid tori of an attaching link in `ℝ⁴` with the unit ball below it form a tubular
neighbourhood of a link in the three-sphere. -/
theorem exists_tube (L : AttachingLink (EuclideanSpace ℝ (Fin 4)))
    (hL : ∀ x, L.cut x = ‖x‖ ^ 2 - 1) :
    ∃ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) L.numTubes) (T : Knot.Tube K),
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ < 1 → L.tube i (t, w) = T i (t, (√(1 - ‖w‖ ^ 2))⁻¹ • w) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let φ : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have hφ (w : ℂ) : φ w ∈ ball (0 : ℂ) 1 := φ.map_source (mem_univ w)
  have hφ' (w : ℂ) : ‖φ w‖ ≤ 1 := (mem_ball_zero_iff.1 (hφ w)).le
  have hinv (w : ℂ) : φ.symm (φ w) = w := φ.left_inv (mem_univ w)
  have hφs : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, φ p.2) :=
    contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univUnitBall.comp contDiff_snd)
  have hφi (p : ℝ × ℂ) : Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => (p.1, φ p.2)) p) := by
    have h0 : DifferentiableAt ℝ φ.symm (φ p.2) :=
      (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
        (isOpen_ball.mem_nhds (hφ p.2))).differentiableAt (n := (1 : ℕ∞)) one_ne_zero
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℂ => (p.1, φ.symm p.2)) (p.1, φ p.2) :=
      differentiableAt_fst.prodMk (h0.comp (p.1, φ p.2) differentiableAt_snd)
    have h2 := h1.hasFDerivAt.comp p (hφs.differentiable (by simp) p).hasFDerivAt
    have h3 := h2.unique ((hasFDerivAt_id p).congr_of_eventuallyEq (Eventually.of_forall fun q =>
      Prod.ext rfl (hinv q.2)))
    exact Function.LeftInverse.injective (DFunLike.congr_fun h3)
  have hmem (i) (p : ℝ × ℂ) : L.tube i p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    have h := L.isTubeFamily.apply_eq_zero i p
    rw [hL, sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h
    exact mem_sphere_zero_iff_norm.2 h
  let T : Fin L.numTubes → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i p => ⟨L.tube i (p.1, φ p.2), hmem i _⟩
  have hφm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      fun p : ℝ × ℂ => (p.1, φ p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hφs.contMDiff
  have hT (i) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) :=
    ((L.isTubeFamily.contMDiff i).comp hφm).codRestrict_sphere _
  have hT' (i) (p : ℝ × ℂ) :
      Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p) := by
    have h1 := mfderiv_comp p ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
      (m := ∞)).mdifferentiableAt (x := T i p) (by simp)) ((hT i).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp p ((L.isTubeFamily.contMDiff i).mdifferentiableAt (x := (p.1, φ p.2))
      (by simp)) (hφm.mdifferentiableAt (by simp))
    refine Function.Injective.of_comp (f := mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      Subtype.val (T i p)) ?_
    have h3 : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun p : ℝ × ℂ => (p.1, φ p.2)) p) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      exact hφi p
    have h4 := (L.isTubeFamily.mfderiv_injective i p.1 (φ p.2) (hφ' _)).comp h3
    intro v v' h
    exact h4 ((DFunLike.congr_fun (h2.symm.trans h1) v).trans
      (h.trans (DFunLike.congr_fun (h2.symm.trans h1) v').symm))
  have hper (i) (t : ℝ) (w : ℂ) : T i (t + 2 * Real.pi, w) = T i (t, w) :=
    Subtype.ext (L.isTubeFamily.periodic i t _)
  have hinj (i j) (s t : ℝ) (w w' : ℂ) (h : T i (s, w) = T j (t, w')) :
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    obtain ⟨h1, h2, h3⟩ := L.isTubeFamily.injective i j s t _ _ (hφ' w) (hφ' w')
      (congrArg Subtype.val h)
    exact ⟨h1, by rw [← hinv w, h2, hinv], h3⟩
  refine ⟨{ toFun i t := T i (t, 0)
            contMDiff' i := Knot.Tube.contMDiff_comp_curve (hT i) contDiff_id contDiff_const
            periodic' i t := hper i t 0
            mfderiv_ne_zero' i t := Knot.Tube.mfderiv_comp_ne_zero (hT i) (hasDerivAt_id t)
              (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hT' i _)
            injective' i j s t h := ⟨(hinj i j s t 0 0 h).1, (hinj i j s t 0 0 h).2.2⟩ },
    ⟨T, hT, hper, hT', hinj, fun _ _ => rfl⟩, fun i t w hw => ?_⟩
  show L.tube i (t, w) = L.tube i (t, φ (φ.symm w))
  rw [φ.right_inv (mem_ball_zero_iff.2 hw)]

/-- A point is no level of an attaching link. -/
theorem cut_ne_norm_sq (L : AttachingLink (EuclideanSpace ℝ (Fin 4))) :
    L.cut ≠ fun x => ‖x‖ ^ 2 := by
  intro h
  refine not_isLocalExtr L (x := 0) (by simp [h]) (Or.inl (Eventually.of_forall fun x => ?_))
  simp [h]

/-- The outside of a ball in `ℝ⁴` is not the part below a level, since it is not compact. -/
theorem cut_ne_one_sub_norm_sq (L : AttachingLink (EuclideanSpace ℝ (Fin 4))) :
    L.cut ≠ fun x => 1 - ‖x‖ ^ 2 := by
  intro h
  obtain ⟨C, hC⟩ := L.isCompact_nonpos.isBounded.exists_norm_le
  obtain ⟨x, hx⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 4)) (show 0 ≤ max C 0 + 1 by positivity)
  have h1 := hC x (by
    show L.cut x ≤ 0
    rw [h]
    dsimp only
    rw [hx]
    nlinarith [le_max_right C 0])
  linarith [le_max_left C 0]

/-- The level of the function on `S² × S²` above the critical points of index two is not one of an
attaching link. -/
theorem cut_ne_height (v₁ v₂ : HandleModels.Sn 2) (L : AttachingLink SphereSquare) :
    L.cut ≠ fun x => SphereSquare.height v₁ v₂ x - 45 := by
  intro h
  obtain ⟨hc, hi⟩ := SphereSquare.isCriticalPoint_saddle v₁ v₂ false
  have h1 := L.index_le_one_of_neg (SphereSquare.saddle v₁ v₂ false)
    (h ▸ (isCriticalPoint_sub_const 45).2 hc) (by
      rw [h]
      dsimp only
      rw [SphereSquare.height_saddle]
      norm_num)
  rw [h, morseIndexB_sub_const, hi] at h1
  norm_num at h1

/-- The part below a level is not the whole four-sphere, which needs a handle of index four. -/
theorem cut_ne_sphereFun (v : HandleModels.S4) (L : AttachingLink HandleModels.S4) :
    L.cut ≠ fun x => HandleModels.sphereFun v 30 x - 31 := by
  intro h
  obtain ⟨-, -, hi, -⟩ := HandleModels.sphere_pseudoGradient v
  have h1 := L.index_le_one_of_neg v
    (h ▸ (isCriticalPoint_sub_const 31).2 ((SphereLink.isCriticalPoint_iff v).2 (Or.inl rfl))) (by
      rw [h]
      norm_num)
  rw [h, morseIndexB_sub_const, hi] at h1
  norm_num at h1

/-- In `S¹ × S³` there is an attaching link with a handle of index one below it. -/
theorem exists_index_one (v₁ : HandleModels.Sn 1) (v₃ : HandleModels.Sn 3) :
    ∃ (L : AttachingLink HandleModels.S1S3) (p : HandleModels.S1S3),
      (∀ x, L.cut x = HandleModels.prodFun v₁ v₃ x - 45) ∧
        IsCriticalPoint (𝓡 4) L.cut p ∧ L.cut p < 0 ∧ morseIndexB (𝓡 4) L.cut p = 1 := by
  obtain ⟨-, -, -, h1, -⟩ := HandleModels.prod_pseudoGradient v₁ v₃
  have hp := (OneHandleLink.isCriticalPoint_iff v₁ v₃ (p := (v₁, -v₃))).2 ⟨Or.inl rfl, Or.inr rfl⟩
  refine ⟨OneHandleLink.link v₁ v₃ (c := 45) (by norm_num), (v₁, -v₃), fun _ => rfl,
    (isCriticalPoint_sub_const 45).2 hp, ?_, (morseIndexB_sub_const 45).trans h1⟩
  show HandleModels.prodFun v₁ v₃ (v₁, -v₃) - 45 < 0
  norm_num [HandleModels.prodFun]

/-- The attaching link in `S² × S²` has two components. -/
theorem numTubes_sphereSquare (v₁ v₂ : HandleModels.Sn 2) :
    (SphereSquare.link v₁ v₂).numTubes = 2 := rfl

/-- The attaching link in the four-sphere has none. -/
theorem numTubes_sphere (v : HandleModels.S4) : (SphereLink.link v).numTubes = 0 := rfl

end Published5.Cerf.AttachingLinkTests
