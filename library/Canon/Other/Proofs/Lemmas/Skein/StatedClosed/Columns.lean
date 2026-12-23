import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.ChartChange
import Canon.Other.Proofs.Lemmas.Skein.Stated.Circle
import Canon.Other.Proofs.Lemmas.Skein.Torus.Chart

/-!
# Local models in columns over plane charts

Every interior point of an oriented surface is the centre of a positive plane chart, and the
column over a plane chart is a positive embedding of space into the thickened surface. So every
local model of the skein relations is isotopic to one in a column, as used for stated tangles.
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein.StatedClosed

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- A point that a smooth map of a vector space reaches with bijective differential is interior. -/
lemma isInteriorPoint_of_bijective_mfderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {g : V → M} (hg : ContMDiff 𝓘(ℝ, V) I 1 g) {p : V}
    (hb : Bijective (mfderiv 𝓘(ℝ, V) I g p)) : I.IsInteriorPoint (g p) := by
  set e := extChartAt I (g p) with he
  have hh : ContDiffAt ℝ 1 (e ∘ g) p :=
    ((contMDiffAt_extChartAt (x := g p)).comp p (hg p)).contDiffAt
  have hd : mfderiv 𝓘(ℝ, V) I g p = fderiv ℝ (e ∘ g) p := by
    rw [((hg p).mdifferentiableAt one_ne_zero).mfderiv]
    simp [writtenInExtChartAt, he]
    rfl
  let L : V ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ g) p).toLinearMap
      (by rw [hd] at hb; exact hb)).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt (e ∘ g) (L : V →L[ℝ] E) p :=
    hh.hasStrictFDerivAt' (hh.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  rw [ModelWithCorners.IsInteriorPoint, mem_interior_iff_mem_nhds]
  show range I ∈ 𝓝 ((e ∘ g) p)
  rw [← hs.map_nhds_eq_of_equiv, Filter.mem_map]
  exact univ_mem' fun q => ⟨_, rfl⟩

/-- The centre of a positive embedding in a thickened surface lies over an interior point. -/
lemma isInteriorPoint_fst_of_isPositiveEmbedding
    {φ : EuclideanSpace ℝ (Fin 3) → F × openUnitInterval}
    (hφ : IsPositiveEmbedding (thickeningOrientation o) φ) (p : EuclideanSpace ℝ (Fin 3)) :
    (𝓡∂ 2).IsInteriorPoint (φ p).1 := by
  have h : φ p ∈ ((𝓡∂ 2).prod 𝓘(ℝ)).interior (F × openUnitInterval) :=
    isInteriorPoint_of_bijective_mfderiv (hφ.2.1.of_le (by simp)) (hφ.bijective_mfderiv p)
  rw [ModelWithCorners.interior_prod] at h
  exact h.1

/-- The standard frame of the plane is positive. -/
lemma isPositiveFrame_planeBasis :
    IsPositiveFrame (euclideanOrientation 2) fun i =>
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :=
  (isPositiveFrame_pair (g := fun j => EuclideanSpace.single j (1 : ℝ)) rfl rfl).2
    (by simp [SmoothDisc.cross])

/-- An orientation preserving smooth injective map of the plane is a positive plane chart. -/
lemma isPositivePlaneChart_of_isOrientationPreserving {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (ho : IsOrientationPreserving (standardOrientation 2) o ψ) : IsPositivePlaneChart o ψ := by
  refine ⟨.of_continuous_injective_isOpenMap hs.continuous hinj
    (isOpenMap_of_bijective_mfderiv (hs.of_le (by simp)) fun p => (ho p).bijective), hs,
    fun p => ?_⟩
  obtain ⟨h, hA⟩ := ho p
  exact (hA _).1 isPositiveFrame_planeBasis

/-- A positive plane chart has bijective differentials. -/
lemma IsPositivePlaneChart.bijective_differential {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : IsPositivePlaneChart o ψ) (p : EuclideanSpace ℝ (Fin 2)) :
    Bijective (differential (𝓡 2) (𝓡∂ 2) ψ p) := by
  obtain ⟨f, -, -, hfv⟩ := hψ.2.2 p
  set D := differential (𝓡 2) (𝓡∂ 2) ψ p
  have hli : LinearIndependent ℝ fun i =>
      D (EuclideanSpace.single (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i) (1 : ℝ)) := by
    by_contra hdep
    exact hfv.ne' (f.map_linearDependent _ hdep)
  have htop := hli.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
  have hsurj : Surjective D.toLinearMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← htop, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  exact ⟨(LinearMap.injective_iff_surjective (f := D.toLinearMap)).2 hsurj, hsurj⟩

/-- A positive plane chart preserves orientations. -/
lemma IsPositivePlaneChart.isOrientationPreserving {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : IsPositivePlaneChart o ψ) :
    IsOrientationPreserving (standardOrientation 2) o ψ := fun p => by
  refine (preservesOrientationAt_or_neg
    (IsPositivePlaneChart.bijective_differential hψ p)).resolve_right fun hneg => ?_
  obtain ⟨h', hiff⟩ := hneg
  exact (hψ.2.2 p).not_neg ((hiff _).1 isPositiveFrame_planeBasis)

/-- The plane chart at a positive scale is positive. -/
lemma IsPositivePlaneChart.comp_smul {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : IsPositivePlaneChart o ψ) {δ : ℝ} (hδ : 0 < δ) :
    IsPositivePlaneChart o fun v => ψ (δ • v) := by
  refine isPositivePlaneChart_of_isOrientationPreserving
    (hψ.2.1.comp (((contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (n := ∞))).const_smul
        δ).contMDiff)
    (hψ.1.injective.comp (smul_right_injective _ hδ.ne')) fun v => ?_
  refine PreservesOrientationAt.comp (o' := standardOrientation 2)
    (IsPositivePlaneChart.isOrientationPreserving hψ _) ?_ (hψ.2.1.mdifferentiableAt (by simp))
    (((contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).const_smul δ).contMDiff.mdifferentiable
      (by simp : (∞ : ℕ∞ω) ≠ 0) v)
  have hd : differential (𝓡 2) (𝓡 2) (fun v : EuclideanSpace ℝ (Fin 2) => δ • v) v =
      δ • ContinuousLinearMap.id ℝ _ := by
    show mfderiv (𝓡 2) (𝓡 2) (fun v : EuclideanSpace ℝ (Fin 2) => δ • v) v = _
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id v).const_smul δ).fderiv
  unfold PreservesOrientationAt
  rw [hd]
  exact (preservesOrientation_self_iff_det_pos _ _).2 (by
    rw [show (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap =
      δ • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hδ _)

/-- A frame reflected in the first axis. -/
def reflection : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[v 0, -v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp
      invFun := fun v => !₂[v 0, -v 1]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }

/-- The reflection reverses the orientation of the plane. -/
lemma preservesOrientationAt_reflection (v : EuclideanSpace ℝ (Fin 2)) :
    PreservesOrientationAt (standardOrientation 2) (-standardOrientation 2) reflection v := by
  have hd : differential (𝓡 2) (𝓡 2) reflection v = reflection.toContinuousLinearMap := by
    show mfderiv (𝓡 2) (𝓡 2) reflection v = _
    rw [mfderiv_eq_fderiv, reflection.fderiv]
  refine (preservesOrientationAt_or_neg ?_).resolve_left fun h => ?_
  · rw [hd]; exact reflection.bijective
  have h' := (preservesOrientation_self_iff_det_pos _ _).1 h
  rw [hd] at h'
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two] at h'
  simp [LinearMap.toMatrix_apply, b, reflection] at h'
  linarith

/-- Every interior point of an oriented surface is the centre of a positive plane chart. -/
theorem exists_isPositivePlaneChart {x : F} (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ ψ, IsPositivePlaneChart o ψ ∧ ψ 0 = x := by
  set e := extChartAt (𝓡∂ 2) x with he
  have ht : e.target ∈ 𝓝 (e x) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hx)]
    exact extChartAt_target_mem_nhdsWithin x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ht
  set u := OpenPartialHomeomorph.univBall (e x) r
  have hu : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
  have hmem : ∀ v, u v ∈ e.target := fun v => hball (by
    rw [← OpenPartialHomeomorph.univBall_target (e x) hr]
    exact u.map_source (by simp [u]))
  set ψ := e.symm ∘ u with hψ
  have hs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ :=
    (contMDiffOn_extChartAt_symm x).comp_contMDiff hu.contMDiff hmem
  have hsrc : ∀ v, ψ v ∈ (chartAt (EuclideanHalfSpace 2) x).source := fun v => by
    rw [← extChartAt_source (𝓡∂ 2)]
    exact e.map_target (hmem v)
  have hinj : Injective ψ := fun v w h => by
    have := congrArg e h
    rw [hψ, comp_apply, comp_apply, e.right_inv (hmem v), e.right_inv (hmem w)] at this
    exact u.injOn (by simp [u]) (by simp [u]) this
  have hub : ∀ v, Injective (fderiv ℝ u v) := fun v => by
    have hd : DifferentiableAt ℝ u.symm (u v) :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
        (isOpen_ball.mem_nhds (by
          rw [← OpenPartialHomeomorph.univBall_target (e x) hr]
          exact u.map_source (by simp [u])))).differentiableAt one_ne_zero
    have hc : (u.symm ∘ u) = id := funext fun w => u.left_inv (by simp [u])
    have h := fderiv_comp v hd (hu.differentiable (by simp) v)
    rw [hc, fderiv_id] at h
    exact LeftInverse.injective fun w => (DFunLike.congr_fun h w).symm
  have hb : ∀ v, Bijective (differential (𝓡 2) (𝓡∂ 2) ψ v) := fun v => by
    have h : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ ψ) v = fderiv ℝ u v := by
      rw [show e ∘ ψ = u from funext fun w => e.right_inv (hmem w), mfderiv_eq_fderiv]
    rw [mfderiv_comp v ((contMDiffAt_extChartAt' (n := ∞) (hsrc v)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))] at h
    have hi : Injective (differential (𝓡 2) (𝓡∂ 2) ψ v) := Injective.of_comp (f := mfderiv (𝓡∂ 2)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (ψ v)) fun a b hab => hub v (by
        rw [← h]; exact hab)
    exact ⟨hi, LinearMap.surjective_of_injective
      (f := (differential (𝓡 2) (𝓡∂ 2) ψ v).toLinearMap) hi⟩
  have h0 : ψ 0 = x := by
    rw [hψ, comp_apply, OpenPartialHomeomorph.univBall_apply_zero]
    exact extChartAt_to_inv x
  have hconn : ∀ o', PreservesOrientationAt (standardOrientation 2) o' ψ 0 →
      IsOrientationPreserving (standardOrientation 2) o' ψ := fun o' h v =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hs y).of_le (by simp)) (fun y _ => hb y) (mem_univ 0) h (mem_univ v)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := o) (hb 0) with h | h
  · exact ⟨ψ, isPositivePlaneChart_of_isOrientationPreserving hs hinj (hconn o h), h0⟩
  · refine ⟨ψ ∘ reflection, isPositivePlaneChart_of_isOrientationPreserving
      (hs.comp reflection.contDiff.contMDiff) (hinj.comp reflection.injective) fun v => ?_,
      by rw [comp_apply, map_zero, h0]⟩
    refine PreservesOrientationAt.comp (preservesOrientationAt_neg_left_iff.2 (hconn _ h _))
      (preservesOrientationAt_reflection v) (hs.mdifferentiableAt (by simp))
      (reflection.contDiff.contMDiff.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0) v)

/-- A squeeze of the line into `(-1, 1)` fixing `[-1/4, 1/4]`. -/
def squeeze (x : ℝ) : ℝ := Torus.squash (4 * x) / 4

/-- Squeezed values are small. -/
lemma abs_squeeze_lt (x : ℝ) : |squeeze x| < 1 := by
  rw [squeeze, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [Torus.squash_abs_lt (4 * x)]

/-- The squeeze is the identity near zero. -/
lemma squeeze_eq_self {x : ℝ} (hx : |x| < 1 / 4) : squeeze x = x := by
  rw [squeeze, Torus.squash_eq_self
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)]
  ring

/-- The squeeze has positive derivative. -/
lemma exists_hasDerivAt_squeeze (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt squeeze d x := by
  refine ⟨deriv Torus.squash (4 * x), Torus.deriv_squash_pos _, ?_⟩
  have := (((Torus.contDiff_squash.differentiable (by simp) (4 * x)).hasDerivAt).comp x
    ((hasDerivAt_id x).const_mul 4)).div_const 4
  exact this.congr_deriv (by ring)

/-- The column over a plane chart as an embedding of space in the thickened surface. -/
def columnEmbedding (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : F × openUnitInterval :=
  (ψ (planePoint p), Torus.toHeight (c + r * squeeze (p 2)))

variable {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The height of the column embedding. -/
lemma coe_snd_columnEmbedding (hr : 0 < r) (h0 : 0 ≤ c - r) (h1 : c + r ≤ 1)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ((columnEmbedding ψ c r p).2 : ℝ) = c + r * squeeze (p 2) := by
  obtain ⟨a, b⟩ := abs_lt.1 (abs_squeeze_lt (p 2))
  exact Torus.coe_toHeight ⟨by nlinarith, by nlinarith⟩

/-- The column over a positive plane chart is a positive embedding of space. -/
theorem isPositiveEmbedding_columnEmbedding (hψ : IsPositivePlaneChart o ψ) (hr : 0 < r)
    (h0 : 0 ≤ c - r) (h1 : c + r ≤ 1) :
    IsPositiveEmbedding (thickeningOrientation o) (columnEmbedding ψ c r) ∧
      ∀ p v, differential (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ)) (columnEmbedding ψ c r) p v =
        (differential (𝓡 2) (𝓡∂ 2) ψ (planePoint p) (planePoint v),
          r * deriv squeeze (p 2) * v 2) := by
  have hsq : ContDiff ℝ ∞ squeeze :=
    (Torus.contDiff_squash.comp (contDiff_const.mul contDiff_id)).div_const 4
  have hh : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => c + r * squeeze (p 2) :=
    contDiff_const.add (contDiff_const.mul
      (hsq.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))
  have hcoe := coe_snd_columnEmbedding (ψ := ψ) hr h0 h1
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun p => (columnEmbedding ψ c r p).2 :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (hh.contMDiff.congr hcoe)
  have hP : ContMDiff (𝓡 3) (𝓡∂ 2) ∞ fun p => ψ (planePoint p) :=
    hψ.2.1.comp planeProj.contDiff.contMDiff
  have hs : ContMDiff (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (columnEmbedding ψ c r) := hP.prodMk hH
  have hd : ∀ p v, differential (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ)) (columnEmbedding ψ c r) p v =
      (differential (𝓡 2) (𝓡∂ 2) ψ (planePoint p) (planePoint v),
        r * deriv squeeze (p 2) * v 2) := fun p v => by
    show mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ))
      (fun q => ((fun q => ψ (planePoint q)) q, (columnEmbedding ψ c r q).2)) p v = _
    rw [mfderiv_prodMk (hP.mdifferentiableAt (by simp)) (hH.mdifferentiableAt (by simp))]
    refine Prod.ext ?_ ?_
    · show mfderiv (𝓡 3) (𝓡∂ 2) (ψ ∘ planeProj) p v = _
      rw [mfderiv_comp p (hψ.2.1.mdifferentiableAt (by simp))
        (planeProj.contDiff.contMDiff.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0) p),
        mfderiv_eq_fderiv, planeProj.fderiv]
      rfl
    · show mfderiv (𝓡 3) 𝓘(ℝ) (fun q => (columnEmbedding ψ c r q).2) p v = _
      have hc := mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hH.mdifferentiableAt (by simp) (x := p)) (g := (Subtype.val : openUnitInterval → ℝ))
      have hf := ((((hsq.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).const_mul r).const_add c)
      rw [Torus.differential_height,
        show Subtype.val ∘ (fun q => (columnEmbedding ψ c r q).2) =
          fun q => c + r * squeeze (q 2) from funext hcoe, mfderiv_eq_fderiv] at hc
      refine (DFunLike.congr_fun hc v).symm.trans ?_
      rw [show fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => c + r * squeeze (q 2)) p = _
        from hf.fderiv]
      simp [mul_assoc]
      rfl
  have hpos : ∀ x, 0 < deriv squeeze x := fun x => by
    obtain ⟨d, hd0, hd'⟩ := exists_hasDerivAt_squeeze x
    rwa [hd'.deriv]
  have hinj : Injective (columnEmbedding ψ c r) := fun p q h => by
    have e1 : planePoint p = planePoint q := hψ.1.injective (congrArg Prod.fst h)
    have e2 := congrArg (fun x : F × openUnitInterval => (x.2 : ℝ)) h
    simp only [hcoe] at e2
    have e2' := (strictMono_of_deriv_pos hpos).injective
        (mul_left_cancel₀ hr.ne' (add_left_cancel e2))
    ext i
    fin_cases i
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) e1
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) e1
    · exact e2'
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  have hframe : ∀ p, IsPositiveFrame ((thickeningOrientation o).orient (columnEmbedding ψ c r p))
      fun i => differential (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ)) (columnEmbedding ψ c r) p
        (EuclideanSpace.single (Fin.cast h3 i) (1 : ℝ)) := fun p => by
    have h := (isPositiveFrame_prodOrientation_iff (o.orient (columnEmbedding ψ c r p).1)
      (heightOrientation.orient (columnEmbedding ψ c r p).2) _ _).2
      (Or.inl ⟨hψ.2.2 (planePoint p),
        Torus.Window.isPositiveFrame_height _ (mul_pos hr (hpos (p 2)))⟩)
    refine Eq.mp (congrArg (IsPositiveFrame _) ?_) h
    funext i
    obtain ⟨s, rfl⟩ := (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ).surjective i
    rw [hd, prodFrame, comp_apply, Equiv.symm_apply_apply]
    rcases s with j | j
    · have hj : Fin.cast h3 (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ (Sum.inl j)) =
          Fin.castSucc (Fin.cast finrank_euclideanSpace_fin j) := Fin.ext rfl
      rw [hj]
      have hk : ∀ k : Fin 2, planePoint (EuclideanSpace.single (Fin.castSucc k) (1 : ℝ)) =
          EuclideanSpace.single k 1 := fun k => by
        ext i; fin_cases i <;> fin_cases k <;> simp [planePoint]
      simp [hk]
      exact fun h2 => absurd h2.symm (Fin.castSucc_ne_last _)
    · rw [show Fin.cast h3 (prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) ℝ (Sum.inr j)) = 2 from
        Fin.ext (by have hj : j.val = 0 := by have := j.isLt; simp at this; omega
                    simp [prodFrameEquiv, hj])]
      have : planePoint (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
        ext i; fin_cases i <;> simp [planePoint]
      simp [this]
  refine ⟨⟨.of_continuous_injective_isOpenMap hs.continuous hinj
    (isOpenMap_of_bijective_mfderiv (hs.of_le (by simp)) fun p => ?_), hs, h3, hframe⟩, hd⟩
  have hbψ : Bijective (differential (𝓡 2) (𝓡∂ 2) ψ (planePoint p)) :=
    IsPositivePlaneChart.bijective_differential hψ _
  have hi : Injective (differential (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ)) (columnEmbedding ψ c r) p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hd] at hv
    have e1 : planePoint v = 0 := hbψ.1 ((congrArg Prod.fst hv).trans (map_zero _).symm)
    have e2 : r * deriv squeeze (p 2) * v 2 = 0 := congrArg Prod.snd hv
    ext i
    fin_cases i
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) e1
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) e1
    · exact (mul_eq_zero.1 e2).resolve_left (mul_pos hr (hpos _)).ne'
  exact ⟨hi, ((differential (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ)) (columnEmbedding ψ c r) p).toLinearMap
    |>.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hi⟩

end Canon.Skein.StatedClosed
