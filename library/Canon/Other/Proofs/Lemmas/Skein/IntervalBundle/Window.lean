import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Windows
import Canon.Other.Proofs.Lemmas.Skein.Diagram.FramedLiftExistence
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.MobiusBundle

/-!
# Windows of an interval bundle

A window of an interval bundle `p : M → F` is a window of the surface together with positively
oriented coordinates of space on the whole of the bundle over it, in which `p` forgets the third
coordinate. Every interior point of the surface is the centre of arbitrarily small windows.
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

/-- The plane point under a point of space: its first two coordinates. -/
def planeProj (q : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (q 0, q 1)

/-- The horizontal part is smooth. -/
lemma contDiff_planeProj : ContDiff ℝ ∞ planeProj := by
  unfold planeProj; fun_prop

variable (I) in
/-- A window of a bundle over a surface: a window of the surface, and positive coordinates of
space on the whole bundle over it in which the projection forgets the third coordinate. -/
structure FibreWindow (o : ManifoldOrientation J M) (p : M → F) where
  /-- The window of the surface. -/
  base : ℝ × ℝ → F
  /-- The coordinates of space. -/
  space : EuclideanSpace ℝ (Fin 3) → M
  isSurfaceWindow : IsSurfaceWindow I base
  isPositiveEmbedding : Skein.IsPositiveEmbedding o space
  proj_space : ∀ q, p (space q) = base (planeProj q)
  range_space : range space = p ⁻¹' range base

namespace FibreWindow

variable {o : ManifoldOrientation J M} {p : M → F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A point over the window has coordinates there. -/
lemma exists_space_eq (W : FibreWindow I o p) {y : M} (hy : p y ∈ range W.base) :
    ∃ q, W.space q = y ∧ W.base (planeProj q) = p y := by
  obtain ⟨q, rfl⟩ := W.range_space.symm.subset hy
  exact ⟨q, rfl, (W.proj_space q).symm⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The coordinates of a point over the window lie over those of its projection. -/
lemma planeProj_eq (W : FibreWindow I o p) {q : EuclideanSpace ℝ (Fin 3)} {z : ℝ × ℝ}
    (h : p (W.space q) = W.base z) : planeProj q = z :=
  W.isSurfaceWindow.2.1 ((W.proj_space q).symm.trans h)

end FibreWindow

/-- The map of space over a map of the plane that moves each vertical line affinely. -/
def verticalShear (P : ℝ × ℝ → ℝ × ℝ) (h : ℝ × ℝ → ℝ) (κ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(P (planeProj q)).1, (P (planeProj q)).2, h (planeProj q) + κ * q 2]

section Shear

variable {P : ℝ × ℝ → ℝ × ℝ} {h : ℝ × ℝ → ℝ} {κ : ℝ}

/-- A shear acts on the horizontal part by its plane map. -/
@[simp] lemma planeProj_verticalShear (q : EuclideanSpace ℝ (Fin 3)) :
    planeProj (verticalShear P h κ q) = P (planeProj q) := by
  simp [planeProj, verticalShear]

/-- A shear by smooth maps is smooth. -/
lemma contDiff_verticalShear (hP : ContDiff ℝ ∞ P) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (verticalShear P h κ) := by
  have hq : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => κ * q 2 := by fun_prop
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  exacts [(hP.comp contDiff_planeProj).fst, (hP.comp contDiff_planeProj).snd,
    (hh.comp contDiff_planeProj).add hq]

/-- The differential of a shear. -/
lemma fderiv_verticalShear_apply (hP : ContDiff ℝ ∞ P) (hh : ContDiff ℝ ∞ h)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (verticalShear P h κ) q v = !₂[(fderiv ℝ P (planeProj q) (planeProj v)).1,
      (fderiv ℝ P (planeProj q) (planeProj v)).2,
      fderiv ℝ h (planeProj q) (planeProj v) + κ * v 2] := by
  have hd := ((contDiff_verticalShear (κ := κ) hP hh).differentiable (by simp) q).hasFDerivAt
  have hp : HasFDerivAt planeProj ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have hPd := (hP.differentiable (by simp) (planeProj q)).hasFDerivAt.comp q hp
  have hhd := ((hh.differentiable (by simp) (planeProj q)).hasFDerivAt.comp q hp).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul κ)
  have hi := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hd
  ext i
  fin_cases i
  · exact DFunLike.congr_fun ((hi 0).unique hPd.fst) v
  · exact DFunLike.congr_fun ((hi 1).unique hPd.snd) v
  · exact DFunLike.congr_fun ((hi 2).unique hhd) v

/-- A shear by an injective plane map and a nonzero factor is injective. -/
lemma injective_verticalShear (hP : Injective P) (hκ : κ ≠ 0) :
    Injective (verticalShear P h κ) := fun a b e => by
  have h1 : planeProj a = planeProj b := hP (by
    rw [← planeProj_verticalShear (P := P) (h := h) (κ := κ) a, e, planeProj_verticalShear])
  have h2 := congrArg (· 2) e
  simp only [verticalShear, Matrix.cons_val, PiLp.toLp_apply, h1, add_right_inj,
    mul_right_inj' hκ] at h2
  simp only [planeProj, Prod.ext_iff] at h1
  ext i
  fin_cases i
  exacts [h1.1, h1.2, h2]

/-- A shear covers the lines over the image of its plane map. -/
lemma range_verticalShear (hκ : κ ≠ 0) :
    range (verticalShear P h κ) = planeProj ⁻¹' range P := by
  refine Subset.antisymm (range_subset_iff.2 fun q => ⟨_, (planeProj_verticalShear q).symm⟩) ?_
  rintro y ⟨z, hz⟩
  refine ⟨!₂[z.1, z.2, (y 2 - h z) / κ], ?_⟩
  have he : planeProj !₂[z.1, z.2, (y 2 - h z) / κ] = z := by simp [planeProj]
  simp only [planeProj] at hz
  ext i
  fin_cases i <;> simp [verticalShear, he, hz]
  field_simp; ring

end Shear

namespace FibreWindow

variable {o : ManifoldOrientation J M} {p : M → F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- New coordinates in a window: a change of the surface coordinates of positive determinant, and
positive affine changes along the vertical lines. -/
theorem exists_reparam (W : FibreWindow I o p) {P : ℝ × ℝ → ℝ × ℝ}
    {h : ℝ × ℝ → ℝ} {κ : ℝ} (hP : ContDiff ℝ ∞ P) (hPi : Injective P)
    (hPd : ∀ z, Injective (fderiv ℝ P z))
    (hdet : 0 < (fderiv ℝ P 0 (1, 0)).1 * (fderiv ℝ P 0 (0, 1)).2 -
      (fderiv ℝ P 0 (1, 0)).2 * (fderiv ℝ P 0 (0, 1)).1)
    (hh : ContDiff ℝ ∞ h) (hκ : 0 < κ) :
    ∃ W' : FibreWindow I o p, W'.base = W.base ∘ P ∧
      W'.space = W.space ∘ verticalShear P h κ := by
  have hΦ : ContDiff ℝ ∞ (verticalShear P h κ) := contDiff_verticalShear hP hh
  have hΦd : MDifferentiable (𝓡 3) (𝓡 3) (verticalShear P h κ) :=
    hΦ.contMDiff.mdifferentiable (by simp)
  have hsm := W.isPositiveEmbedding.2.1.mdifferentiable (by simp)
  have hbij : ∀ q, Bijective (fderiv ℝ (verticalShear P h κ) q) := fun q => by
    have hinj : Injective (fderiv ℝ (verticalShear P h κ) q) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [fderiv_verticalShear_apply hP hh] at hv
      have e : ∀ i, _ = (0 : EuclideanSpace ℝ (Fin 3)) i := fun i => congrArg (· i) hv
      have e0 := e 0; have e1 := e 1; have e2 := e 2
      simp only [Matrix.cons_val, PiLp.zero_apply] at e0 e1 e2
      have h0 : planeProj v = 0 := (injective_iff_map_eq_zero _).1 (hPd _) _ (Prod.ext e0 e1)
      rw [h0, map_zero, zero_add] at e2
      simp only [planeProj, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      ext i
      fin_cases i
      exacts [h0.1, h0.2, (mul_eq_zero.1 e2).resolve_left hκ.ne']
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (verticalShear P h κ) q).toLinearMap) hinj⟩
  have hbij' : ∀ q, Bijective (differential (𝓡 3) (𝓡 3) (verticalShear P h κ) q) := fun q => by
    rw [Skein.Closure.differential_eq_fderiv]; exact hbij q
  have h0 : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (verticalShear P h κ) 0 := by
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, Skein.Closure.differential_eq_fderiv,
      fderiv_verticalShear_apply hP hh, b, planeProj, Prod.mk_zero_zero]
    nlinarith [mul_pos hdet hκ]
  refine ⟨⟨W.base ∘ P, W.space ∘ verticalShear P h κ,
    ⟨W.isSurfaceWindow.1.comp hP.contMDiff, W.isSurfaceWindow.2.1.comp hPi,
      fun z => ⟨(W.isSurfaceWindow.2.2 _).1, ?_⟩⟩,
    Skein.isPositiveEmbedding_of_isOrientationPreserving
      (W.isPositiveEmbedding.2.1.comp hΦ.contMDiff)
      (W.isPositiveEmbedding.1.injective.comp (injective_verticalShear hPi hκ.ne')) fun q => ?_,
    fun q => ?_, ?_⟩, rfl, rfl⟩
  · rw [mfderiv_comp z (W.isSurfaceWindow.1.mdifferentiable (by simp) _)
      (hP.contMDiff.mdifferentiable (n := ∞) (by simp) z)]
    refine (W.isSurfaceWindow.2.2 _).2.comp ?_
    rw [mfderiv_eq_fderiv]
    exact hPd z
  · exact PreservesOrientationAt.comp (W.isPositiveEmbedding.isOrientationPreserving _)
      (PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => (hΦ.contMDiff y).of_le (by simp)) (fun y _ => hbij' y) (mem_univ 0) h0
        (mem_univ q)) (hsm _) (hΦd q)
  · simp [W.proj_space]
  · ext y
    rw [range_comp, range_verticalShear hκ.ne']
    constructor
    · rintro ⟨q, ⟨z, hz⟩, rfl⟩
      exact ⟨z, by simp [hz, W.proj_space]⟩
    · rintro ⟨z, hz⟩
      obtain ⟨q, rfl, hq⟩ := W.exists_space_eq ⟨P z, hz⟩
      exact ⟨q, ⟨z, (W.planeProj_eq hz.symm).symm⟩, rfl⟩

end FibreWindow

/-- The reflection of space in the horizontal plane. -/
def flipVertical : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((ContinuousLinearEquiv.piCongrRight fun i : Fin 3 =>
    if i = 2 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ).trans
      (EuclideanSpace.equiv (Fin 3) ℝ).symm) |> (EuclideanSpace.equiv (Fin 3) ℝ).trans

/-- The formula for the reflection. -/
lemma flipVertical_apply (q : EuclideanSpace ℝ (Fin 3)) :
    flipVertical q = !₂[q 0, q 1, -q 2] := by
  ext i; fin_cases i <;> simp [flipVertical]

/-- The reflection reverses the orientation. -/
lemma preservesOrientationAt_flipVertical :
    PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) flipVertical 0 := by
  have hb : Bijective (differential (𝓡 3) (𝓡 3) flipVertical 0) := by
    rw [Skein.Closure.differential_eq_fderiv, flipVertical.fderiv]
    exact flipVertical.bijective
  refine (preservesOrientationAt_or_neg hb).resolve_left fun h => ?_
  have := (preservesOrientation_self_iff_det_pos _ _).1 h
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three] at this
  simp [LinearMap.toMatrix_apply, Skein.Closure.differential_eq_fderiv, flipVertical.fderiv, b,
    flipVertical_apply] at this
  linarith

/-- Every interior point of the surface is the centre of windows of the bundle over any given
neighbourhood of it. -/
theorem exists_fibreWindow (hE : finrank ℝ E = 2) (o : ManifoldOrientation J M) {p : M → F}
    {s : F → M} (hps : IsIntervalBundleWithZeroSection I J p s) {b : F}
    (hb : I.IsInteriorPoint b) {N : Set F} (hN : N ∈ 𝓝 b) :
    ∃ W : FibreWindow I o p, W.base 0 = b ∧ range W.base ⊆ N := by
  have hE' : finrank ℝ E' = 3 := by rw [hps.finrank_eq b, hE]
  obtain ⟨hp, -, -, htriv⟩ := hps
  obtain ⟨U, e, hbU, he, -⟩ := htriv b
  obtain ⟨φ, hφ, hφ0, hφN⟩ := exists_isSurfaceWindow hE hb
    (inter_mem hN (U.isOpen.mem_nhds hbU))
  have hφU : ∀ z, φ z ∈ U := fun z => (hφN (mem_range_self z)).2
  let P : TopologicalSpace.Opens M := ⟨p ⁻¹' U, U.isOpen.preimage hp.continuous⟩
  let h : EuclideanSpace ℝ (Fin 3) → U × openUnitInterval := fun q =>
    (⟨φ (planeProj q), hφU _⟩, ⟨Real.sigmoid (q 2), Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩)
  have hh : ContMDiff (𝓡 3) (I.prod 𝓘(ℝ)) ∞ h :=
    ((ContMDiff.subtypeVal_comp_iff _ _).1 (hφ.1.comp contDiff_planeProj.contMDiff)).prodMk
      ((ContMDiff.subtypeVal_comp_iff _ _).1
        ((contDiff_sigmoid.of_le le_top).comp (EuclideanSpace.proj (2 : Fin 3)).contDiff).contMDiff)
  let g : EuclideanSpace ℝ (Fin 3) → P := fun q => e.symm (h q)
  have hg : ContMDiff (𝓡 3) J ∞ g := e.symm.contMDiff.comp hh
  let σ : EuclideanSpace ℝ (Fin 3) → M := fun q => (g q : M)
  have hσ : ContMDiff (𝓡 3) J ∞ σ := contMDiff_subtype_val.comp hg
  have hproj : ∀ q, p (σ q) = φ (planeProj q) := fun q => by
    exact ((congrArg (fun a : U × openUnitInterval => ((a.1 : U) : F))
      (e.apply_symm_apply (h q))).symm.trans (he (e.symm (h q)))).symm
  let G : P → EuclideanSpace ℝ (Fin 3) := fun y =>
    !₂[(invFun φ (p y)).1, (invFun φ (p y)).2, MobiusBand.logit (e y).2]
  have hGg : LeftInverse G g := fun q => by
    have h1 : p (g q : M) = φ (planeProj q) := hproj q
    have h2 : (e (g q)).2 = (h q).2 := by simp [g]
    ext i
    fin_cases i
    · simp [G, h1, hφ.invFun_apply, planeProj]
    · simp [G, h1, hφ.invFun_apply, planeProj]
    · simp only [G, h2]
      exact Real.sigmoid_injective (MobiusBand.sigmoid_logit _)
  have hGd : ∀ q, MDifferentiableAt J (𝓡 3) G (g q) := fun q => by
    have h1 : p (g q : M) ∈ range φ := ⟨_, (hproj q).symm⟩
    have hc : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × ℝ =>
        (!₂[a.1.1, a.1.2, a.2] : EuclideanSpace ℝ (Fin 3)) := by
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    refine (ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp))
    exact hc.contMDiff.contMDiffAt.comp (g q)
      ((((hφ.contMDiffAt_invFun hE h1).comp _ hp.contMDiffAt).comp (g q)
        contMDiff_subtype_val.contMDiffAt).prodMk_space
          (MobiusBand.contMDiff_logit.comp (contMDiff_snd.comp e.contMDiff)).contMDiffAt)
  have hbij : ∀ q, Bijective (differential (𝓡 3) J σ q) := fun q => by
    have hdg : Injective (mfderiv (𝓡 3) J g q) := by
      have hc := mfderiv_comp q (hGd q) (hg.mdifferentiable (by simp) q)
      rw [hGg.id, mfderiv_id] at hc
      intro u v huv
      exact (DFunLike.congr_fun hc u).trans
        ((congrArg (mfderiv J (𝓡 3) G (g q)) huv).trans (DFunLike.congr_fun hc v).symm)
    have hinj : Injective (differential (𝓡 3) J σ q) := by
      rw [show differential (𝓡 3) J σ q = mfderiv (𝓡 3) J σ q from rfl,
        show σ = Subtype.val ∘ g from rfl,
        mfderiv_comp q (contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _)
          (hg.mdifferentiable (by simp) q)]
      exact (ManifoldOrientation.bijective_differential_val P (g q)).injective.comp hdg
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential (𝓡 3) J σ q).toLinearMap)
      (by rw [hE', finrank_euclideanSpace_fin])).1 hinj⟩
  have hinjσ : Injective σ := fun a c hac => hGg.injective (Subtype.ext hac)
  have hrange : range σ = p ⁻¹' range φ := by
    refine Subset.antisymm (range_subset_iff.2 fun q => ⟨_, (hproj q).symm⟩) fun y hy => ?_
    obtain ⟨z, hz⟩ := hy
    have hyP : y ∈ P := show p y ∈ U from hz ▸ hφU z
    set a := e ⟨y, hyP⟩
    refine ⟨!₂[z.1, z.2, MobiusBand.logit a.2], ?_⟩
    have ha : h !₂[z.1, z.2, MobiusBand.logit a.2] = a := Prod.ext
      (Subtype.ext (by simp [h, planeProj, hz, a, he]))
      (Subtype.ext (by simp [h, MobiusBand.sigmoid_logit]))
    simp [σ, g, ha, a]
  have hcase : ∀ τ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff (𝓡 3) J ∞ τ → Injective τ →
      (∀ q, Bijective (differential (𝓡 3) J τ q)) →
      PreservesOrientationAt (standardOrientation 3) o τ 0 → Skein.IsPositiveEmbedding o τ :=
    fun τ hτ hi hb h0 => Skein.isPositiveEmbedding_of_isOrientationPreserving hτ hi fun q =>
      PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => (hτ y).of_le (by simp)) (fun y _ => hb y) (mem_univ 0) h0 (mem_univ q)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o) (hbij 0) with h0 | h0
  · exact ⟨⟨φ, σ, hφ, hcase σ hσ hinjσ hbij h0, hproj, hrange⟩, hφ0,
      fun x hx => (hφN hx).1⟩
  · have hfd : MDifferentiable (𝓡 3) (𝓡 3) flipVertical :=
      flipVertical.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp)
    refine ⟨⟨φ, σ ∘ flipVertical, hφ, hcase _ (hσ.comp flipVertical.contDiff.contMDiff)
      (hinjσ.comp flipVertical.injective) (fun q => ?_) ?_, fun q => ?_, ?_⟩, hφ0,
      fun x hx => (hφN hx).1⟩
    · rw [differential_comp (hσ.mdifferentiable (by simp) _) (hfd q)]
      refine (hbij _).comp ?_
      rw [Skein.Closure.differential_eq_fderiv, flipVertical.fderiv]
      exact flipVertical.bijective
    · refine PreservesOrientationAt.comp (o' := -standardOrientation 3)
        (by rw [map_zero]; exact preservesOrientationAt_neg_left_iff.2 h0)
        preservesOrientationAt_flipVertical (hσ.mdifferentiable (by simp) _) (hfd 0)
    · rw [comp_apply, hproj]
      simp [planeProj, flipVertical_apply]
    · rw [range_comp, flipVertical.surjective.range_eq, image_univ, hrange]

end Canon
