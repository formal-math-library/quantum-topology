import Canon.Topology.Knot.Clasper.Pattern
import Mathlib.Geometry.Manifold.Instances.Icc

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

namespace SmoothBandKit

/-- The inclusion of the unit square into the plane. -/
def squareIncl : I × I → ℝ × ℝ := fun p => ((p.1 : ℝ), (p.2 : ℝ))

/-- The inclusion of the unit square into the plane is continuous. -/
theorem continuous_squareIncl : Continuous squareIncl := by unfold squareIncl; fun_prop

/-- The inclusion of the unit interval into the line is differentiable. -/
theorem mdifferentiableAt_val (z : I) :
    MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : I → ℝ) z :=
  (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := 1)).mdifferentiableAt one_ne_zero

/-- The inclusion of the unit interval into the line has injective differential. -/
theorem mfderiv_val_injective (z : I) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : I → ℝ) z) := by
  let L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : I → ℝ) z).toLinearMap
  let u : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) z)
  have hL : L u = 1 := mfderiv_subtypeVal_Icc_one z
  have hs : Function.Surjective L := fun r => ⟨r • u, by
    rw [map_smul, hL, smul_eq_mul, mul_one]⟩
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ ℝ := by
    rw [finrank_euclideanSpace, Fintype.card_fin, Module.finrank_self]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).2 hs

/-- The inclusion of the unit square into the plane is smooth. -/
theorem contMDiff_squareIncl {n : WithTop ℕ∞} :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) n squareIncl :=
  ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp contMDiff_fst).prodMk_space
    ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp contMDiff_snd)

/-- The inclusion of the unit square into the plane has injective differential. -/
theorem mfderiv_squareIncl_injective (p : I × I) :
    Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) squareIncl p) := by
  have hq : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) squareIncl p :=
    (contMDiff_squareIncl (n := 1)).mdifferentiableAt one_ne_zero
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) (squareIncl p) :=
    mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℝ × ℝ → ℝ) (squareIncl p) :=
    mdifferentiableAt_iff_differentiableAt.2 differentiableAt_snd
  have e1 : mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ((Subtype.val : I → ℝ) ∘ Prod.fst) p =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst (squareIncl p)).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) squareIncl p) :=
    mfderiv_comp p hf hq
  have e2 : mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ((Subtype.val : I → ℝ) ∘ Prod.snd) p =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd (squareIncl p)).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) squareIncl p) :=
    mfderiv_comp p hs hq
  have e1' : mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ((Subtype.val : I → ℝ) ∘ Prod.fst) p =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val p.1).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 1) Prod.fst p) :=
    mfderiv_comp p (mdifferentiableAt_val p.1) mdifferentiableAt_fst
  have e2' : mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ((Subtype.val : I → ℝ) ∘ Prod.snd) p =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val p.2).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 1) Prod.snd p) :=
    mfderiv_comp p (mdifferentiableAt_val p.2) mdifferentiableAt_snd
  rw [mfderiv_fst] at e1'
  rw [mfderiv_snd] at e2'
  rw [mfderiv_eq_fderiv, fderiv_fst] at e1
  rw [mfderiv_eq_fderiv, fderiv_snd] at e2
  have a1 : ∀ u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) squareIncl p u).1 =
        mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val p.1 u.1 := by
    intro u
    exact DFunLike.congr_fun (e1.symm.trans e1') u
  have a2 : ∀ u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) squareIncl p u).2 =
        mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val p.2 u.2 := by
    intro u
    exact DFunLike.congr_fun (e2.symm.trans e2') u
  intro v w hvw
  exact Prod.ext
    (mfderiv_val_injective p.1 ((a1 v).symm.trans ((congrArg Prod.fst hvw).trans (a1 w))))
    (mfderiv_val_injective p.2 ((a2 v).symm.trans ((congrArg Prod.snd hvw).trans (a2 w))))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map of the square that is the restriction of a map of the plane smooth near the square is
smooth. -/
theorem contMDiff_of (f : I × I → F) (g : ℝ × ℝ → F) (hfg : f = g ∘ squareIncl)
    (hg : ∀ p : I × I, ContDiffAt ℝ ∞ g (squareIncl p)) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, F) ∞ f := by
  subst hfg
  intro p
  exact (hg p).contMDiffAt.comp p (contMDiff_squareIncl p)

/-- A map of the square that is the restriction of a map of the plane with injective derivative
at the points of the square has injective differential. -/
theorem mfderiv_injective_of (f : I × I → F) (g : ℝ × ℝ → F) (hfg : f = g ∘ squareIncl)
    (hg : ∀ p : I × I, DifferentiableAt ℝ g (squareIncl p))
    (hd : ∀ p : I × I, Function.Injective (fderiv ℝ g (squareIncl p))) (p : I × I) :
    Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, F) f p) := by
  subst hfg
  rw [mfderiv_comp p (hg p).mdifferentiableAt
    ((contMDiff_squareIncl (n := 1)).mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv]
  exact (hd p).comp (mfderiv_squareIncl_injective p)

omit [NormedSpace ℝ F] in
/-- A continuous injective map of the square into a Hausdorff space is an embedding. -/
theorem isEmbedding_of [T2Space F] (f : C(I × I, F)) (hi : Function.Injective f) :
    Topology.IsEmbedding f :=
  (f.continuous.isClosedEmbedding hi).isEmbedding

/-- A real function of the form `t ↦ f 0 + (f 1 - f 0) t` has the derivative `f 1 - f 0`. -/
theorem hasDerivAt_of_affine (f : ℝ → ℝ) (hf : ∀ t, f t = f 0 + (f 1 - f 0) * t) (t : ℝ) :
    HasDerivAt f (f 1 - f 0) t := by
  have h := ((hasDerivAt_id t).const_mul (f 1 - f 0)).const_add (f 0)
  rw [mul_one] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => hf u)

/-- A map of the plane into `ℝ³` has injective derivative at `q` when its height is `c s + d` with
`c ≠ 0` (`s` the first coordinate) and its first coordinate has a nonzero derivative along the
second axis. -/
theorem fderiv_injective_of_height (g : ℝ × ℝ → ℝ × ℝ × ℝ) (q : ℝ × ℝ)
    (hg : DifferentiableAt ℝ g q) (c d : ℝ) (hc : c ≠ 0)
    (h3 : ∀ q, (g q).2.2 = c * q.1 + d) (a : ℝ) (ha : a ≠ 0)
    (hx : HasDerivAt (fun t => (g (q.1, t)).1) a q.2) :
    Function.Injective (fderiv ℝ g q) := by
  obtain ⟨x, y⟩ := q
  set D := fderiv ℝ g (x, y)
  have hD : HasFDerivAt g D (x, y) := hg.hasFDerivAt
  let P : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hP : HasFDerivAt (fun q => (g q).2.2) (P.comp D) (x, y) := P.hasFDerivAt.comp (x, y) hD
  have hL : HasFDerivAt (fun q : ℝ × ℝ => c * q.1 + d)
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul c).add_const d
  rw [show (fun q => (g q).2.2) = fun q : ℝ × ℝ => c * q.1 + d from funext h3] at hP
  have k3 : ∀ v, (D v).2.2 = c * v.1 := fun v => by
    have := DFunLike.congr_fun (hP.unique hL) v
    simpa [P] using this
  let Q : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  have hl : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hQ : HasDerivAt (fun t => (g (x, t)).1) (Q (D ((0 : ℝ), (1 : ℝ)))) y :=
    Q.hasFDerivAt.comp_hasDerivAt y (hD.comp_hasDerivAt y hl)
  have k1 : (D ((0 : ℝ), (1 : ℝ))).1 = a := hQ.unique hx
  intro v v' hv
  have e1 : v.1 = v'.1 := by
    have := congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) hv
    simp only [k3] at this
    exact mul_left_cancel₀ hc this
  have hsplit : v - v' = (v.2 - v'.2) • ((0 : ℝ), (1 : ℝ)) := by
    ext
    · simp [e1]
    · simp
  have h0 : D (v - v') = 0 := by rw [map_sub, hv, sub_self]
  rw [hsplit, map_smul] at h0
  have h01 := congrArg Prod.fst h0
  simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero, k1, mul_eq_zero, ha, or_false] at h01
  exact Prod.ext e1 (sub_eq_zero.1 h01)

/-- The smooth band of `F` cut out of a map `g` of the plane that is smooth near the unit square,
has injective derivative at its points and is injective on it: the restriction of `g`. -/
def ofPlaneMap [T2Space F] (g : ℝ × ℝ → F) (hg : ∀ p : I × I, ContDiffAt ℝ ∞ g (squareIncl p))
    (hd : ∀ p : I × I, Function.Injective (fderiv ℝ g (squareIncl p)))
    (hi : Function.Injective (g ∘ squareIncl)) : EmbeddedBand 𝓘(ℝ, F) F where
  toFun := ⟨g ∘ squareIncl, continuous_iff_continuousAt.2 fun p =>
    (hg p).continuousAt.comp continuous_squareIncl.continuousAt⟩
  contMDiff_toFun := contMDiff_of _ g rfl hg
  mfderiv_injective := mfderiv_injective_of _ g rfl
    (fun p => (hg p).differentiableAt (by simp)) hd
  isEmbedding := isEmbedding_of _ hi

/-- The band `ofPlaneMap g` is the restriction of `g` to the square. -/
theorem ofPlaneMap_apply [T2Space F] (g : ℝ × ℝ → F) (hg) (hd) (hi) (p : I × I) :
    (ofPlaneMap g hg hd hi).toFun p = g ((p.1 : ℝ), (p.2 : ℝ)) := rfl

/-- The reversal `σ` of the unit interval is smooth. -/
theorem contMDiff_symm {n : WithTop ℕ∞} : ContMDiff (𝓡∂ 1) (𝓡∂ 1) n (σ : I → I) := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  refine ⟨continuous_symm, ?_⟩
  have h : ((fun z : I => (z : ℝ)) ∘ σ) = (fun r : ℝ => 1 - r) ∘ fun z : I => (z : ℝ) := by
    funext z; rfl
  rw [h]
  exact (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc

/-- The flip `(s, t) ↦ (1 - s, t)` of the square. -/
def flipFst (p : I × I) : I × I := (σ p.1, p.2)

/-- The flip of the square is an involution. -/
theorem flipFst_flipFst (p : I × I) : flipFst (flipFst p) = p := by
  simp only [flipFst, symm_symm]

/-- The flip of the square is smooth. -/
theorem contMDiff_flipFst {n : WithTop ℕ∞} :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) n flipFst :=
  (contMDiff_symm.comp contMDiff_fst).prodMk contMDiff_snd

/-- The flip of the square has injective differential: it is a smooth involution. -/
theorem mfderiv_flipFst_injective (p : I × I) :
    Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) flipFst p) := by
  have h1 := (contMDiff_flipFst (n := 1)).mdifferentiableAt (x := p) one_ne_zero
  have h2 := (contMDiff_flipFst (n := 1)).mdifferentiableAt (x := flipFst p) one_ne_zero
  have hc := mfderiv_comp p h2 h1
  have hid : flipFst ∘ flipFst = id := funext flipFst_flipFst
  rw [hid, mfderiv_id] at hc
  intro v w hvw
  have hv := DFunLike.congr_fun hc v
  have hw := DFunLike.congr_fun hc w
  simp only [ContinuousLinearMap.id_apply] at hv hw
  rw [hv, hw]
  exact congrArg (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) flipFst (flipFst p)) hvw

/-- A smooth band read with its first parameter reversed. -/
def reverse [T2Space F] (β : EmbeddedBand 𝓘(ℝ, F) F) : EmbeddedBand 𝓘(ℝ, F) F where
  toFun := β.toFun.comp ⟨flipFst, by unfold flipFst; fun_prop⟩
  contMDiff_toFun := β.contMDiff_toFun.comp contMDiff_flipFst
  mfderiv_injective p := by
    show Function.Injective (mfderiv _ _ (β.toFun ∘ flipFst) p)
    rw [mfderiv_comp p (β.contMDiff_toFun.mdifferentiableAt (by simp))
      ((contMDiff_flipFst (n := 1)).mdifferentiableAt one_ne_zero)]
    exact (β.mfderiv_injective _).comp (mfderiv_flipFst_injective p)
  isEmbedding := isEmbedding_of _ (β.isEmbedding.injective.comp
    (Function.LeftInverse.injective flipFst_flipFst))

/-- The band `reverse β` at `(s, t)` is `β` at `(1 - s, t)`. -/
theorem reverse_apply [T2Space F] (β : EmbeddedBand 𝓘(ℝ, F) F) (p : I × I) :
    (reverse β).toFun p = β.toFun (σ p.1, p.2) := rfl

/-- A smooth involution `φ` of `F` has injective derivative everywhere. -/
theorem fderiv_injective_of_involution (φ : F → F) (hφ : ContDiff ℝ ∞ φ)
    (hφφ : ∀ x, φ (φ x) = x) (x : F) : Function.Injective (fderiv ℝ φ x) := by
  have hd : ∀ x, DifferentiableAt ℝ φ x := fun x => (hφ.differentiable (by simp)) x
  have hc := fderiv_comp x (hd (φ x)) (hd x)
  have hid : φ ∘ φ = id := funext hφφ
  rw [hid, fderiv_id] at hc
  intro v w hvw
  have hv := DFunLike.congr_fun hc v
  have hw := DFunLike.congr_fun hc w
  simp only [ContinuousLinearMap.id_apply] at hv hw
  rw [hv, hw]
  exact congrArg (fderiv ℝ φ (φ x)) hvw

/-- A smooth band moved by a smooth involution `φ` of `F`. -/
def mapInvolution [T2Space F] (φ : F → F) (hφ : ContDiff ℝ ∞ φ) (hφφ : ∀ x, φ (φ x) = x)
    (β : EmbeddedBand 𝓘(ℝ, F) F) : EmbeddedBand 𝓘(ℝ, F) F where
  toFun := ⟨φ ∘ β.toFun, hφ.continuous.comp β.toFun.continuous⟩
  contMDiff_toFun := hφ.contMDiff.comp β.contMDiff_toFun
  mfderiv_injective p := by
    have hd : ∀ x, DifferentiableAt ℝ φ x := fun x => (hφ.differentiable (by simp)) x
    show Function.Injective (mfderiv _ _ (φ ∘ β.toFun) p)
    rw [mfderiv_comp p (hd _).mdifferentiableAt
      (β.contMDiff_toFun.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    have hinj := fderiv_injective_of_involution φ hφ hφφ (β.toFun p)
    intro v w hvw
    exact β.mfderiv_injective p (hinj hvw)
  isEmbedding := isEmbedding_of _ ((Function.LeftInverse.injective hφφ).comp
    β.isEmbedding.injective)

/-- The band `mapInvolution φ β` is `φ ∘ β`. -/
theorem mapInvolution_apply [T2Space F] (φ : F → F) (hφ) (hφφ) (β : EmbeddedBand 𝓘(ℝ, F) F)
    (p : I × I) : (mapInvolution φ hφ hφφ β).toFun p = φ (β.toFun p) := rfl

end SmoothBandKit
