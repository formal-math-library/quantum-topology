import Canon.Other.Proofs.Lemmas.Manifold.Graph.InteriorStrand
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Examples
import Canon.Other.Proofs.Lemmas.Manifold.StrandPlacing
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube

/-!
# A strand shown as a vertical line in a cube

About an inner point of a strand in the interior of an oriented three-manifold, with or without
boundary, the graph shows in the cube of a positive chart the diagram of one vertical strand with
its colour, running upwards.

## Main results

* `Canon.Skein.exists_showsInCube_strand`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The quarter turn about the first axis that takes the second axis to the third. -/
private def axisTurn : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z 0, -z 2, z 1]
      map_add' := fun p q => by
        ext i; fin_cases i
        · simp
        · simp [add_comm]
        · simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }

private lemma axisTurn_apply (z : E3) : axisTurn z = !₂[z 0, -z 2, z 1] := rfl

private lemma det_axisTurn :
    LinearMap.det ((axisTurn : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, axisTurn_apply]

/-- A point of space with a vector there. -/
private def pointVec (p v : E3) : TangentBundle (𝓡 3) E3 := ⟨p, v⟩

/-- The decorated points of the middle vertical line, framed to the left and directed upwards. -/
private def lineRibbon (k : κ) (S : Set ℝ) : Set (RibbonPoint κ (𝓡 3) E3) :=
  {d | ∃ y ∈ S, ∃ r : ℝ, 0 < r ∧
    d = (pointVec !₂[0, y, 0] !₂[-1, 0, 0], pointVec !₂[0, y, 0] (r • !₂[0, 1, 0]), k)}

private lemma isFramedLeft_line {k : κ} {S : Set ℝ} {d : RibbonPoint κ (𝓡 3) E3}
    (hd : d ∈ lineRibbon k S) :
    IsFramedLeft d ∧ RibbonTangle.IsEnd d (k, true) ∧ coord 0 d.direction = 0 ∧
      coord 2 d.direction = 0 ∧ d.framed.proj 0 = 0 ∧ d.framed.proj 2 = 0 ∧
      d.framed.proj 1 ∈ S := by
  obtain ⟨y, hy, r, hr, rfl⟩ := hd
  refine ⟨⟨?_, ?_⟩, ⟨rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [coord, pointVec, RibbonPoint.framed, RibbonPoint.direction, hr, hy]

private lemma isOfArcs_line (k : κ) :
    RibbonPicture.IsOfArcs
      ((lineRibbon k (Icc (-1) 1), ∅) : SpacePicture κ Coupon) := by
  refine ⟨1, fun _ t => pointVec !₂[0, 2 * t - 1, 0] !₂[-1, 0, 0], fun _ => k, fun _ => ?_,
    fun _ _ s _ t _ h => ?_, ?_⟩
  · refine ContMDiff.contMDiffOn
      ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
        (contMDiff_iff_contDiff.2 ((contDiff_euclidean.2 fun j => ?_).prodMk contDiff_const) :
          ContMDiff 𝓘(ℝ) 𝓘(ℝ, E3 × E3) ∞
            fun t : ℝ => ((!₂[0, 2 * t - 1, 0] : E3), (!₂[-1, 0, 0] : E3))))
    fin_cases j <;> simp <;> fun_prop
  · exact Bundle.TotalSpace.ext h (HEq.rfl)
  · have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (!₂[0, 2 * u - 1, 0] : E3)) !₂[0, 2, 0] t :=
      fun t => by
        have h : DifferentiableAt ℝ (fun u : ℝ => (!₂[0, 2 * u - 1, 0] : E3)) t :=
          differentiableAt_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
        refine h.hasDerivAt.congr_deriv ?_
        rw [RibbonGraphExamples.deriv_vec (hasDerivAt_const t (0 : ℝ))
          (((hasDerivAt_id' t).const_mul 2).sub_const 1) (hasDerivAt_const t (0 : ℝ))]
        simp
    have hv : ∀ t ∈ Icc (0 : ℝ) 1,
        (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u : ℝ => (!₂[0, 2 * u - 1, 0] : E3)) (Icc (0 : ℝ) 1) t
          (1 : ℝ) : E3) = !₂[0, 2, 0] := fun t ht => by
      rw [mfderivWithin_eq_fderivWithin]
      exact (fderivWithin_derivWithin (𝕜 := ℝ) (f := fun u : ℝ => (!₂[0, 2 * u - 1, 0] : E3))).trans
        ((hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))
    ext d
    simp only [mem_iUnion, exists_const]
    constructor
    · rintro ⟨y, hy, r, hr, rfl⟩
      refine ⟨(y + 1) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, r / 2, by linarith, ?_⟩
      have hy' : (2 : ℝ) * ((y + 1) / 2) - 1 = y := by ring
      have hyp : (!₂[0, 2 * ((y + 1) / 2) - 1, 0] : E3) = !₂[0, y, 0] := by rw [hy']
      refine Prod.ext (Bundle.TotalSpace.ext hyp.symm HEq.rfl)
        (Prod.ext (Bundle.TotalSpace.ext hyp.symm (heq_of_eq ?_)) rfl)
      show r • (!₂[0, 1, 0] : E3) = (r / 2) • (mfderivWithin 𝓘(ℝ) (𝓡 3) _ _ _ (1 : ℝ) : E3)
      refine Eq.trans ?_ (congrArg ((r / 2) • ·)
        (hv _ ⟨by linarith [hy.1], by linarith [hy.2]⟩).symm)
      rw [show (!₂[0, 2, 0] : E3) = (2 : ℝ) • !₂[0, 1, 0] by ext i; fin_cases i <;> simp]
      exact ((smul_smul (r / 2) (2 : ℝ) _).trans (by rw [div_mul_cancel₀ r two_ne_zero])).symm
    · rintro ⟨t, ht, r, hr, rfl⟩
      refine ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, r * 2, by linarith, ?_⟩
      refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
      refine (congrArg (r • ·) (hv t ht)).trans ?_
      show r • (!₂[0, 2, 0] : E3) = (r * 2) • (!₂[0, 1, 0] : E3)
      ext i; fin_cases i <;> simp

/-- The picture of the middle vertical line shows the vertical strand between any heights. -/
private lemma isVertical_line (k : κ) (a b : ℝ) :
    IsVertical ((lineRibbon k (Icc a b), ∅) : SpacePicture κ Coupon) [(k, true)] a b := by
  refine ⟨rfl, fun _ y => !₂[0, y, 0], ⟨fun i => ?_, fun i y _ => by simp, ?_, fun d hd => ?_⟩,
    fun i j hij => absurd (Fin.lt_def.1 hij) (by have := i.2; have := j.2; simp at *)⟩
  · exact Continuous.continuousOn (by fun_prop)
  · ext z
    simp only [RibbonPicture.ribbonSet, mem_image, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨y, hy, r, hr, rfl⟩, rfl⟩
      exact ⟨⟨0, by simp⟩, y, hy, rfl⟩
    · rintro ⟨_, y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, 1, one_pos, rfl⟩, rfl⟩
  · obtain ⟨hf, he, -⟩ := isFramedLeft_line hd
    refine ⟨hf, fun i y _ _ => ?_⟩
    rw [show i = ⟨0, by simp⟩ from Fin.ext (by have := i.2; simp at *)]
    exact he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- **A strand in a cube.** About an inner point of a strand in the interior the graph shows in
the cube of a positive chart one vertical strand of the colour of the strand. -/
theorem exists_showsInCube_strand (L : E ≃L[ℝ] E3) (o : ManifoldOrientation I F)
    (T : EmbeddedRibbonGraph κ Coupon I F) {e : T.Strand} {t₀ : ℝ}
    (ht : t₀ ∈ interior (T.domain e)) (hint : T.curve e t₀ ∈ I.interior F) :
    ∃ (φ : E3 → F) (P : SpacePicture κ Coupon), IsPositiveEmbedding o φ ∧
      T.curve e t₀ ∈ range φ ∧
      ShowsInCube φ T (SlicedTangle.id [(T.strandColour e, true)]) 1 (fun _ => 0) (fun _ => 0) P :=
          by
  have : IsManifold I 1 F := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨X, _, _, _, _, o₀, ι, hι, he, hr, hιo⟩ := exists_interiorModel_of_equiv L o
  obtain ⟨φ, s, hφl, hφi, hφo, himg, -, -, hs1, hs⟩ :=
    T.exists_strandBox_preimage hι he o₀ ht (hr.symm ▸ hint)
  set A : E3 → E3 := fun z => !₂[1, 0, 0] + axisTurn z
  have hA : ∀ z, A z = !₂[1 + z 0, -z 2, z 1] := fun z => by
    ext i; fin_cases i <;> simp [A, axisTurn_apply]
  have hAd : ∀ z, HasFDerivAt A axisTurn z := fun z => axisTurn.hasFDerivAt.const_add _
  have hAs : ContMDiff (𝓡 3) (𝓡 3) ∞ A :=
    (contDiff_const.add axisTurn.contDiff).contMDiff
  have hAi : Injective A := fun p q h => by
    rw [hA, hA] at h
    ext i; fin_cases i
    · simpa using congrArg (fun w : E3 => w 0) h
    · simpa using congrArg (fun w : E3 => w 2) h
    · simpa using congrArg (fun w : E3 => w 1) h
  have hφs : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := fun x => (hφl x).contMDiffAt
  have hιφ : ContMDiff (𝓡 3) I ∞ (ι ∘ φ) := hι.contMDiff.comp hφs
  have hψs : ContMDiff (𝓡 3) I ∞ ((ι ∘ φ) ∘ A) := hιφ.comp hAs
  have hAo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) A := fun p =>
      by
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
      (hAd p).fderiv, det_axisTurn]
    exact one_pos
  have hφ' : IsOrientationPreserving (standardOrientation 3) o (ι ∘ φ) :=
    hιo.comp hφo (hι.contMDiff.mdifferentiable (by simp)) (hφs.mdifferentiable (by simp))
  have hinj : Injective ((ι ∘ φ) ∘ A) := (he.injective.comp hφi).comp hAi
  refine ⟨(ι ∘ φ) ∘ A, (lineRibbon (T.strandColour e) (Icc (-2) 2), ∅),
    isPositiveEmbedding_of_isOrientationPreserving hψs hinj
      (hφ'.comp hAo (hιφ.mdifferentiable (by simp)) (hAs.mdifferentiable (by simp))),
    ⟨!₂[0, 1, 0], ?_⟩, ?_⟩
  · rw [comp_apply, hA, ← hs1]
    simpa using (hs 1).2.1
  -- the line in the chart and the strand
  set ψ := (ι ∘ φ) ∘ A
  have hline : ∀ y : ℝ, A !₂[0, y, 0] = !₂[1, 0, y] := fun y => by
    rw [hA]; ext i; fin_cases i <;> simp
  have hcur : ∀ y, ψ !₂[0, y, 0] = T.curve e (s y) := fun y => by
    show (ι ∘ φ) (A _) = _
    rw [hline]
    exact (hs y).2.1
  have hdψ : ∀ (y : ℝ) (v : E3), differential (𝓡 3) I ψ !₂[0, y, 0] v =
      differential (𝓡 3) I (ι ∘ φ) !₂[1, 0, y] (axisTurn v) := fun y v => by
    rw [differential, differential, show mfderiv (𝓡 3) I ψ !₂[0, y, 0] =
      (mfderiv (𝓡 3) I (ι ∘ φ) (A !₂[0, y, 0])).comp (mfderiv (𝓡 3) (𝓡 3) A !₂[0, y, 0]) from
        mfderiv_comp _ (hιφ.mdifferentiableAt (by simp)) (hAs.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, (hAd _).fderiv, hline]
    rfl
  have hframe : ∀ y, tangentMap (𝓡 3) I ψ (pointVec !₂[0, y, 0] !₂[-1, 0, 0]) = T.band e (s y) :=
    fun y => by
      refine Bundle.TotalSpace.ext (hcur y) (heq_of_eq ?_)
      show differential (𝓡 3) I ψ !₂[0, y, 0] !₂[-1, 0, 0] = _
      rw [hdψ, ← (hs y).2.2.1, show axisTurn !₂[-1, 0, 0] = !₂[-1, 0, 0] by
        rw [axisTurn_apply]; ext i; fin_cases i <;> simp]
  have hdir : ∀ y, ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ,
      tangentMap (𝓡 3) I ψ (pointVec !₂[0, y, 0] (r • !₂[0, 1, 0])) =
        ⟨T.curve e (s y), (r / a) • T.velocity e (s y)⟩ := fun y => by
    obtain ⟨a, ha, hav⟩ := (hs y).2.2.2
    refine ⟨a, ha, fun r => Bundle.TotalSpace.ext (hcur y) (heq_of_eq ?_)⟩
    show differential (𝓡 3) I ψ !₂[0, y, 0] (r • !₂[0, 1, 0]) = _
    rw [hdψ, map_smul, map_smul, hav, smul_smul, div_mul_cancel₀ _ ha.ne',
      show axisTurn !₂[0, 1, 0] = !₂[0, 0, 1] by
        rw [axisTurn_apply]; ext i; fin_cases i <;> simp]
  have hmem : ∀ {z : E3}, ψ z ∈ T.image → z 0 = 0 ∧ z 2 = 0 := fun {z} hz => by
    have h := (himg (A z)).1 hz
    rw [hA] at h
    simpa using h
  have hcol : ∀ {z : E3}, z ∈ columnBox (-(1 + 1)) (1 + 1) → ψ z ∈ T.image →
      z = !₂[0, z 1, 0] ∧ z 1 ∈ Icc (-2 : ℝ) 2 := fun {z} hz hp => by
    refine ⟨?_, by norm_num at hz ⊢; exact ⟨hz.2.2.1, hz.2.2.2⟩⟩
    ext i; fin_cases i <;> simp [hmem hp]
  refine ⟨?_, ⟨fun z hz => ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
    · rintro ⟨⟨e', t, ht', r, hr, rfl⟩, z, hz, hzc⟩
      obtain ⟨hz', hz1⟩ := hcol hz (hzc ▸ Or.inl (mem_iUnion.2 ⟨e', t, ht', rfl⟩))
      have hp : T.curve e (s (z 1)) = T.curve e' t := by rw [← hcur, ← hz']; exact hzc
      obtain ⟨rfl, hb, hv⟩ :=
        T.band_velocity_eq_of_curve_eq (interior_subset (hs (z 1)).1) ht' hp
      obtain ⟨a, ha, hd⟩ := hdir (z 1)
      refine ⟨_, ⟨z 1, hz1, r * a, mul_pos hr ha, rfl⟩, Prod.ext ?_ (Prod.ext ?_ rfl)⟩
      · show tangentMap _ _ ψ _ = _
        rw [hframe, hb]
      · show tangentMap _ _ ψ _ = _
        rw [hd, mul_div_cancel_right₀ _ ha.ne']
        exact Bundle.TotalSpace.ext hp (heq_of_eq (congrArg (r • ·) hv.symm))
    · rintro ⟨_, ⟨y, hy, r, hr, rfl⟩, rfl⟩
      obtain ⟨a, ha, hd⟩ := hdir y
      refine ⟨⟨e, s y, interior_subset (hs y).1, r / a, div_pos hr ha,
        Prod.ext (hframe y) (Prod.ext (hd r) rfl)⟩, !₂[0, y, 0], ?_, ?_⟩
      · refine ⟨by simp, by simp, ?_⟩
        norm_num
        exact hy
      · rfl
    · rintro ⟨⟨k, rfl⟩, p, hpz⟩
      obtain ⟨z, hz, hzc⟩ := hpz
      have hp : T.coupon k p ∈ T.image := Or.inr (mem_iUnion.2 ⟨k, p, p.2, rfl⟩)
      obtain ⟨hz', -⟩ := hcol hz (hzc ▸ hp)
      refine (T.curve_notMem_coupon (hs (z 1)).1 k ⟨p, p.2, ?_⟩).elim
      rw [← hcur, ← hz']
      exact hzc.symm
    · rintro ⟨_, h, -⟩
      exact h.elim
  · rcases hz with ⟨d, ⟨hd, hd'⟩, rfl⟩ | h
    · obtain ⟨-, -, -, -, h0, h2, -⟩ := isFramedLeft_line hd
      exact ⟨by simp [h0], hd' 1, by simp [h2]⟩
    · obtain ⟨c, ⟨h, -⟩, -⟩ := mem_iUnion₂.1 h
      exact h.elim
  · show IsVertical _ _ _ _
    convert isVertical_line (Coupon := Coupon) (T.strandColour e) (-1) 1 using 1
    refine Prod.ext (Set.ext fun d => ⟨fun h => ?_, fun h => ?_⟩)
      (Set.eq_empty_of_forall_notMem fun c h => h.1.1.elim)
    · obtain ⟨⟨⟨y, hy, r, hr, rfl⟩, h1⟩, -⟩ := h
      exact ⟨y, by simpa [pointVec, RibbonPoint.framed] using (abs_le.1 (h1 1)), r, hr, rfl⟩
    · obtain ⟨y, hy, r, hr, rfl⟩ := h
      refine ⟨⟨⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, r, hr, rfl⟩, fun i => ?_⟩,
        by simpa [pointVec, RibbonPoint.framed] using hy⟩
      fin_cases i <;> simp [pointVec, RibbonPoint.framed, abs_le, hy.1, hy.2]
  · convert isOfArcs_line (Coupon := Coupon) (T.strandColour e) using 1
    refine Prod.ext (Set.ext fun d => ⟨fun h => ?_, fun h => ?_⟩)
      (Set.eq_empty_of_forall_notMem fun c h => h.1.elim)
    · obtain ⟨⟨y, hy, r, hr, rfl⟩, h1⟩ := h
      exact ⟨y, by simpa [pointVec, RibbonPoint.framed] using (abs_le.1 (h1 1)), r, hr, rfl⟩
    · obtain ⟨y, hy, r, hr, rfl⟩ := h
      refine ⟨⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, r, hr, rfl⟩, fun i => ?_⟩
      fin_cases i <;> simp [pointVec, RibbonPoint.framed, abs_le, hy.1, hy.2]
  all_goals
    refine ⟨fun i j h => absurd (Fin.lt_def.1 h) (by have := i.2; have := j.2; simp at *),
      fun j => by simp, Set.eq_empty_of_forall_notMem fun c h => h.1.elim,
      fun j y hy => ⟨_, ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, 1, one_pos, rfl⟩, rfl⟩,
      fun d hd _ => ?_⟩
    obtain ⟨hf, hend, h0, h2, hp0, hp2, -⟩ := isFramedLeft_line hd
    exact ⟨⟨0, by simp⟩, hp0, hp2, hf, hend, h0, h2⟩

end Canon.Skein

end
