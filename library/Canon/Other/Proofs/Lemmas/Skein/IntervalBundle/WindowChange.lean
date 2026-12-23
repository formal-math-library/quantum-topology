import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Window

/-!
# Changes of coordinates in the windows of an interval bundle

A change of the three coordinates of a window one by one, by increasing maps, the vertical one
onto, gives a window again. The points of space of a positive embedding lie over interior points
of the surface, so windows may be put around them.
-/

noncomputable section

open Set Function Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- The map of space that acts on each coordinate by its own map. -/
def coordMap (f : Fin 3 → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => f i (q i)

/-- A coordinate of the image is the image of the coordinate. -/
@[simp] lemma coordMap_apply (f : Fin 3 → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    coordMap f q i = f i (q i) := rfl

/-- Smooth maps of the line with positive derivative, the third onto. -/
structure IsCoordChange (f : Fin 3 → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  deriv_pos : ∀ i x, 0 < deriv (f i) x
  surjective : Surjective (f 2)

namespace IsCoordChange

variable {f : Fin 3 → ℝ → ℝ} (hf : IsCoordChange f)
include hf

/-- A change of coordinates is smooth. -/
lemma contDiff_coordMap : ContDiff ℝ ∞ (coordMap f) :=
  contDiff_piLp' 2 fun i => (hf.smooth i).comp
    (show ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i by fun_prop)

/-- Each coordinate map is injective. -/
lemma injective_coord (i : Fin 3) : Injective (f i) :=
  (strictMono_of_deriv_pos (hf.deriv_pos i)).injective

/-- A change of coordinates is injective. -/
lemma injective_coordMap : Injective (coordMap f) := fun p q h => by
  ext i
  exact hf.injective_coord i (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) h)

/-- The derivative of a change of coordinates is diagonal. -/
lemma fderiv_coordMap_apply (q v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (coordMap f) q v i = deriv (f i) (q i) * v i := by
  have hd := (hf.contDiff_coordMap.differentiable (by simp) q).hasFDerivAt
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hd
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => f i (x i))
      (deriv (f i) (q i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) q :=
    ((hf.smooth i).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  exact DFunLike.congr_fun ((show HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => f i (x i))
    ((EuclideanSpace.proj i).comp (fderiv ℝ (coordMap f) q)) q from h2).unique h1) v

/-- A change of coordinates is a positive embedding of space. -/
lemma isPositiveEmbedding_coordMap :
    Skein.IsPositiveEmbedding (standardOrientation 3) (coordMap f) := by
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hf.contDiff_coordMap.contMDiff
    hf.injective_coordMap fun q => (preservesOrientation_self_iff_det_pos _ _).2 ?_
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Skein.Closure.differential_eq_fderiv, b,
    hf.fderiv_coordMap_apply]
  exact mul_pos (mul_pos (hf.deriv_pos 0 _) (hf.deriv_pos 1 _)) (hf.deriv_pos 2 _)

/-- The change of the two horizontal coordinates is smooth. -/
lemma contDiff_planeMap : ContDiff ℝ ∞ fun z : ℝ × ℝ => (f 0 z.1, f 1 z.2) :=
  ((hf.smooth 0).comp contDiff_fst).prodMk ((hf.smooth 1).comp contDiff_snd)

/-- The change of the two horizontal coordinates is an immersion. -/
lemma injective_fderiv_planeMap (z : ℝ × ℝ) :
    Injective (fderiv ℝ (fun z : ℝ × ℝ => (f 0 z.1, f 1 z.2)) z) := by
  have h0 := (((hf.smooth 0).differentiable (by simp) z.1).hasDerivAt).comp_hasFDerivAt z
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h1 := (((hf.smooth 1).differentiable (by simp) z.2).hasDerivAt).comp_hasFDerivAt z
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rw [show fderiv ℝ (fun z : ℝ × ℝ => (f 0 z.1, f 1 z.2)) z = _ from (h0.prodMk h1).fderiv]
  intro u v h
  simp [(hf.deriv_pos 0 z.1).ne', (hf.deriv_pos 1 z.2).ne'] at h
  exact Prod.ext h.1 h.2

end IsCoordChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

/-- The window whose coordinates are the given coordinate-wise change of those of `W`. -/
def reparam (W : FibreWindow I o p) {f : Fin 3 → ℝ → ℝ} (hf : IsCoordChange f) :
    FibreWindow I o p where
  base z := W.base (f 0 z.1, f 1 z.2)
  space q := W.space (coordMap f q)
  isSurfaceWindow := ⟨W.isSurfaceWindow.1.comp hf.contDiff_planeMap.contMDiff,
    W.isSurfaceWindow.2.1.comp fun a b h => Prod.ext (hf.injective_coord 0 (congrArg Prod.fst h))
      (hf.injective_coord 1 (congrArg Prod.snd h)),
    fun z => ⟨(W.isSurfaceWindow.2.2 _).1, by
      rw [show (fun z : ℝ × ℝ => W.base (f 0 z.1, f 1 z.2)) =
          W.base ∘ fun z : ℝ × ℝ => (f 0 z.1, f 1 z.2) from rfl,
        mfderiv_comp z (W.isSurfaceWindow.1.mdifferentiableAt (by simp))
          ((hf.contDiff_planeMap.differentiable (by simp) z).mdifferentiableAt),
        mfderiv_eq_fderiv]
      exact (W.isSurfaceWindow.2.2 _).2.comp (hf.injective_fderiv_planeMap z)⟩⟩
  isPositiveEmbedding := hf.isPositiveEmbedding_coordMap.comp W.isPositiveEmbedding.2.1
    W.isPositiveEmbedding.1.injective W.isPositiveEmbedding.isOrientationPreserving
  proj_space q := W.proj_space _
  range_space := by
    refine Subset.antisymm
        (range_subset_iff.2 fun q => ⟨(q 0, q 1), (W.proj_space (coordMap f q)).symm⟩)
        ?_
    rintro y ⟨z, hz⟩
    obtain ⟨q, rfl, -⟩ := W.exists_space_eq (y := y) ⟨_, hz⟩
    have hq := W.planeProj_eq (z := (f 0 z.1, f 1 z.2)) hz.symm
    obtain ⟨t, ht⟩ := hf.surjective (q 2)
    refine ⟨!₂[z.1, z.2, t], congrArg W.space ?_⟩
    ext i
    fin_cases i
    · exact (congrArg Prod.fst hq).symm
    · exact (congrArg Prod.snd hq).symm
    · exact ht

/-- The coordinates of a changed window. -/
lemma reparam_space (W : FibreWindow I o p) {f : Fin 3 → ℝ → ℝ} (hf : IsCoordChange f)
    (q : EuclideanSpace ℝ (Fin 3)) : (W.reparam hf).space q = W.space (coordMap f q) := rfl

/-- The base of a changed window. -/
lemma reparam_base (W : FibreWindow I o p) {f : Fin 3 → ℝ → ℝ} (hf : IsCoordChange f)
    (z : ℝ × ℝ) : (W.reparam hf).base z = W.base (f 0 z.1, f 1 z.2) := rfl

/-- If the vertical coordinate is kept, so are vertical framing vectors. -/
lemma tangentMap_reparam (W : FibreWindow I o p) {f : Fin 3 → ℝ → ℝ} (hf : IsCoordChange f)
    (h2 : f 2 = id) (q : EuclideanSpace ℝ (Fin 3)) :
    tangentMap (𝓡 3) J (W.reparam hf).space ⟨q, Skein.vertical⟩ =
      tangentMap (𝓡 3) J W.space ⟨coordMap f q, Skein.vertical⟩ := by
  rw [show (W.reparam hf).space = W.space ∘ coordMap f from rfl,
    tangentMap_comp_at _ (W.isPositiveEmbedding.2.1.mdifferentiableAt (by simp))
      ((hf.contDiff_coordMap.differentiable (by simp) q).mdifferentiableAt)]
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv (𝓡 3) (𝓡 3) (coordMap f) q Skein.vertical = Skein.vertical
  rw [mfderiv_eq_fderiv]
  show (fderiv ℝ (coordMap f) q Skein.vertical : EuclideanSpace ℝ (Fin 3)) = Skein.vertical
  refine PiLp.ext fun i => ?_
  rw [hf.fderiv_coordMap_apply]
  fin_cases i <;> simp [Skein.vertical, h2]

end FibreWindow


/-- A positive embedding of space takes its values over interior points of the surface. -/
theorem isInteriorPoint_proj_of_isPositiveEmbedding {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Skein.IsPositiveEmbedding o φ)
    (q : EuclideanSpace ℝ (Fin 3)) : I.IsInteriorPoint (p (φ q)) := by
  obtain ⟨hp, -, -, htriv⟩ := hps
  obtain ⟨U, e, hU, he, -⟩ := htriv (p (φ q))
  let P : TopologicalSpace.Opens M := ⟨p ⁻¹' U, U.isOpen.preimage hp.continuous⟩
  let y : P := ⟨φ q, hU⟩
  have hval : MDifferentiableAt J J (Subtype.val : P → M) y :=
    contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) y
  have hvalU : MDifferentiableAt I I (Subtype.val : U → F) (e y).1 :=
    contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _
  have hed : MDifferentiableAt J (I.prod 𝓘(ℝ)) e y := e.mdifferentiable (by simp) y
  have hfst : MDifferentiableAt (I.prod 𝓘(ℝ)) I (Prod.fst : U × openUnitInterval → U) (e y) :=
    mdifferentiableAt_fst
  have hsurj : Surjective (mfderiv J I p (φ q)) := by
    have heq : p ∘ (Subtype.val : P → M) = (Subtype.val : U → F) ∘ Prod.fst ∘ e :=
      funext fun x => ((he x).symm : _)
    have h1 : mfderiv J I (p ∘ (Subtype.val : P → M)) y =
        (mfderiv J I p (φ q)).comp (mfderiv J J (Subtype.val : P → M) y) :=
      mfderiv_comp y (hp.mdifferentiableAt (by simp)) hval
    rw [heq, mfderiv_comp y hvalU (hfst.comp y hed), mfderiv_comp y hfst hed, mfderiv_fst] at h1
    intro (w : E)
    obtain ⟨w', hw'⟩ :=
      (ManifoldOrientation.bijective_differential_val (I := I) U (e y).1).surjective w
    obtain ⟨w'', hw''⟩ := (e.mfderivToContinuousLinearEquiv (by simp) y).surjective (w', 0)
    refine ⟨mfderiv J J (Subtype.val : P → M) y w'', (DFunLike.congr_fun h1 w'').symm.trans ?_⟩
    show mfderiv I I (Subtype.val : U → F) (e y).1
      ((mfderiv J (I.prod 𝓘(ℝ)) e y w'').1) = w
    rw [show mfderiv J (I.prod 𝓘(ℝ)) e y w'' = (w', 0) from hw'']
    exact hw'
  have hd : MDifferentiableAt (𝓡 3) I (p ∘ φ) q :=
    (hp.comp hφ.2.1).mdifferentiableAt (by simp)
  refine hd.isInteriorPoint_of_surjective_mfderiv ?_ BoundarylessManifold.isInteriorPoint
  rw [mfderiv_comp q (hp.mdifferentiableAt (by simp)) (hφ.2.1.mdifferentiableAt (by simp))]
  exact hsurj.comp (hφ.bijective_mfderiv q).surjective

end Canon
