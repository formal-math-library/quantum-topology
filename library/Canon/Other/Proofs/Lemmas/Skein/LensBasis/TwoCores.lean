import Canon.Other.Proofs.Lemmas.Skein.LensBasis.SolidTori
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreColour

/-!
# The two cores of a lens space in the skein algebra of its Heegaard torus

The two cores of a lens space, each threaded by a polynomial, are the image of the product of the
first polynomial in the longitude of the second solid torus and the second polynomial in that of
the first.

## Main results

* `Canon.LensSpace.threadEach_twoCores`
-/

noncomputable section

open Set Function Polynomial Real
open Canon.SolidTorus (coreLink tube coverLink coverPoint windingCurve windingFraming shearedCurve)
open Canon.Skein (raise lower)
open scoped Manifold ContDiff

namespace Canon.LensSpace

variable {G : LensGluing} {R : Type*} [CommRing R] {A : Rˣ}

lemma shearedCurve_longitude :
    shearedCurve A 0 (1, 0) = Skein.Torus.threaded (R := R) A 1 0 := by simp [shearedCurve]

/-- Polynomials in the longitude of the first solid torus are its core threaded by them. -/
lemma leftShellMap_aeval (P : R[X]) :
    leftShellMap G R A (aeval (Skein.Torus.threaded A G.a G.b) P) =
      SkeinModule.threadEach SolidTorus.orientation A (coreLink 0) (fun _ => P) := by
  rw [SolidTorus.threadEach_coreLink, shearedCurve_longitude]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial n c =>
    rw [aeval_monomial, ← Algebra.smul_def, map_smul, aeval_monomial, ← Algebra.smul_def,
      map_smul, SolidTorus.shellMap_pow]
    have h := leftShellMap_pow G (R := R) (A := A) 0 n
    rw [zero_mul, add_zero, zero_mul, add_zero] at h
    rw [h]

lemma right_tube_injective : Injective (right G ∘ tube) :=
  right_injective.comp SolidTorus.tube_injective

lemma left_tube_injective : Injective (left G ∘ tube) :=
  left_injective.comp SolidTorus.tube_injective

lemma isOrientationPreserving_right_tube :
    IsOrientationPreserving SolidTorus.orientation (orientation G) (right G ∘ tube) := fun x =>
  PreservesOrientationAt.comp (isOrientationPreserving_right _)
    (SolidTorus.isOrientationPreserving_tube x) (contMDiff_right.mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_tube.mdifferentiableAt (by simp))

lemma isOrientationPreserving_left_tube :
    IsOrientationPreserving SolidTorus.orientation (orientation G) (left G ∘ tube) := fun x =>
  PreservesOrientationAt.comp (isOrientationPreserving_left _)
    (SolidTorus.isOrientationPreserving_tube x) (contMDiff_left.mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_tube.mdifferentiableAt (by simp))

/-- The two tubes about the cores are disjoint. -/
lemma disjoint_range_right_left_tube :
    Disjoint (range (right G ∘ tube)) (range (left G ∘ tube)) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  obtain ⟨hy0, he⟩ := left_eq_right_iff.1 hy
  have hn := congrArg (fun z => ‖z.2‖) he
  simp only [LensGluing.norm_torusChange] at hn
  have hx := SolidTorus.norm_tube_snd_lt_one x
  rw [← hn, inv_lt_one₀ (norm_pos_iff.2 hy0)] at hx
  exact lt_asymm hx (SolidTorus.norm_tube_snd_lt_one y)

/-- A product in the Heegaard torus is the union of its factors seen in the two tubes. -/
lemma heegaardMap_mul (x y : SkeinAlgebra Skein.Torus.orientation R A) :
    heegaardMap G R A (x * y) = SkeinModule.union₂ R A
      (contMDiff_right.comp SolidTorus.contMDiff_tube) right_tube_injective
      isOrientationPreserving_right_tube (contMDiff_left.comp SolidTorus.contMDiff_tube)
      left_tube_injective isOrientationPreserving_left_tube disjoint_range_right_left_tube
      (shellMap R A x) (leftShellMap G R A y) := by
  have hlo : IsOrientationPreserving (Skein.thickeningOrientation Skein.Torus.orientation)
      (orientation G) (heegaard G ∘ lower (F := Torus)) := fun p =>
    PreservesOrientationAt.comp (isOrientationPreserving_heegaard _)
      (Skein.isOrientationPreserving_lower Skein.Torus.orientation p)
      (contMDiff_heegaard.mdifferentiableAt (by simp))
      (Skein.contMDiff_lower.mdifferentiableAt (by simp))
  let B : SkeinModule SolidTorus.orientation R A →ₗ[R]
      SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
      SkeinModule (orientation G) R A :=
    SkeinModule.union₂ R A (contMDiff_right.comp SolidTorus.contMDiff_tube) right_tube_injective
      isOrientationPreserving_right_tube (contMDiff_heegaard.comp Skein.contMDiff_lower)
      (heegaard_injective.comp Skein.lower_injective) hlo disjoint_rightTube_lower
  let B' : SkeinModule SolidTorus.orientation R A →ₗ[R] SkeinModule SolidTorus.orientation R A →ₗ[R]
      SkeinModule (orientation G) R A :=
    SkeinModule.union₂ R A (contMDiff_right.comp SolidTorus.contMDiff_tube) right_tube_injective
      isOrientationPreserving_right_tube (contMDiff_left.comp SolidTorus.contMDiff_tube)
      left_tube_injective isOrientationPreserving_left_tube disjoint_range_right_left_tube
  suffices key : ∀ s y, B s y = B' s (leftShellMap G R A y) from
    (Skein.Torus.map_mul_eq_union₂_of_raise contMDiff_heegaard heegaard_injective
      isOrientationPreserving_heegaard (contMDiff_right.comp SolidTorus.contMDiff_tube)
      right_tube_injective isOrientationPreserving_right_tube SolidTorus.contMDiff_shell
      SolidTorus.shell_injective SolidTorus.isOrientationPreserving_shell heegaard_comp_raise hlo
      disjoint_rightTube_lower x y).trans (key (shellMap R A x) y)
  intro s y
  induction s using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  | hmk r L =>
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | hmk c K =>
  rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul (leftShellMap G R A), leftShellMap_mk, map_smul, smul_comm r c]
  congr 2
  refine ((SkeinModule.union₂_mk ..).trans ?_ : B _ (SkeinModule.mk _ R A K) = _)
  refine Eq.trans ?_ (SkeinModule.union₂_mk ..).symm
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  rw [FramedLink.support_union, FramedLink.support_union, FramedLink.support_map,
    FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, image_image]
  refine congrArg _ (image_congr' fun v => ?_)
  have e := congrFun (congrArg (fun f => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
    ((𝓡 1).prod 𝓘(ℝ, ℂ)) f) (heegaard_comp_lower (G := G))) v
  rw [tangentMap_comp ((contMDiff_left.comp SolidTorus.contMDiff_tube).mdifferentiable (by simp))
    (contMDiff_leftShell.mdifferentiable (by simp))] at e
  exact e

lemma disjoint_image_right_left {S T : Set (Circle × ℂ)} (hT : ∀ x ∈ T, x.2 = 0) :
    Disjoint (right G '' S) (left G '' T) := by
  rw [disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨y, hy, h⟩
  exact (left_eq_right_iff.1 h).1 (hT y hy)

lemma snd_eq_zero_of_mem_image_parallel {n : ℕ} {w : Fin n → ℂ}
    (h : SolidTorus.IsCoverLink (fun _ : Fin n => windingCurve 1 0 0) fun i =>
      windingFraming 0 0 (w i)) {x : Circle × ℂ}
    (hx : x ∈ (coverLink h).image) : x.2 = 0 := by
  obtain ⟨_, hv, rfl⟩ := hx
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
  show (SolidTorus.cover (windingCurve 1 0 0 t)).2 = 0
  simp [SolidTorus.cover, windingCurve]

variable (G) in
/-- The two cores of a lens space, framed along the discs of their solid tori. -/
def twoCores : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (LensSpace G) :=
  ((coreLink 0).map contMDiff_right right_injective
      isOrientationPreserving_right.injective_mfderiv).union
    ((coreLink 0).map contMDiff_left left_injective
      isOrientationPreserving_left.injective_mfderiv) (by
        rw [FramedLink.image_map, FramedLink.image_map]
        exact disjoint_image_right_left fun x hx =>
          snd_eq_zero_of_mem_image_parallel (w := fun _ => 1) _ hx)

/-- The two cores threaded by polynomials are the image of the product of the polynomials in the
two longitudes. -/
theorem threadEach_twoCores (P Q : R[X]) :
    SkeinModule.threadEach (orientation G) A (twoCores G)
        (Fin.append (fun _ => P) fun _ => Q) =
      heegaardMap G R A (aeval (Skein.Torus.threaded A 1 0) P *
        aeval (Skein.Torus.threaded A G.a G.b) Q) := by
  rw [heegaardMap_mul, ← shearedCurve_longitude (A := A), ← SolidTorus.threadEach_coreLink,
    leftShellMap_aeval, ← SkeinModule.threadEach_union_map (hd := by
      rw [FramedLink.image_map, FramedLink.image_map]
      exact disjoint_range_right_left_tube.mono (image_subset_range _ _) (image_subset_range _ _))]
  -- scale the framings
  let w : ℝ → ℝ := fun s => Real.smoothTransition s * (1 - (√2)⁻¹) + (√2)⁻¹
  have hw : ∀ s, (w s : ℂ) ≠ 0 := fun s => Complex.ofReal_ne_zero.2 (ne_of_gt (by
    have h1 := Real.smoothTransition.nonneg s
    have h2 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 one_le_two)
    have h3 : (0 : ℝ) < (√2)⁻¹ := by positivity
    show 0 < w s
    nlinarith))
  have hc := fun s => SolidTorus.isCoverLink_parallel 0 (r := fun _ : Fin 1 => (0 : ℝ))
    (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => (w s : ℂ)) fun _ => hw s
  have hX : ContDiff ℝ ∞ fun p : ℝ × ℝ => windingCurve 1 0 0 p.2 :=
    (SolidTorus.contDiff_windingCurve _ _ _).comp contDiff_snd
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => windingFraming 0 0 (w p.1 : ℂ) p.2 :=
    contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp (((Real.smoothTransition.contDiff.comp
      contDiff_fst).mul contDiff_const).add contDiff_const)).mul
        ((SolidTorus.contDiff_turn 0).comp contDiff_snd))
  let Φ : (f : Circle × ℂ → LensSpace G) → Fin 1 → ℝ × ℝ →
      TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (LensSpace G) := fun f _ p =>
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) f
      (coverPoint (windingCurve 1 0 0 p.2) (windingFraming 0 0 (w p.1 : ℂ) p.2))
  have hΦ : ∀ {f : Circle × ℂ → LensSpace G}
      (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ f) (hi : Injective f)
      (hd : ∀ x, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) f x)),
      FramedLink.IsSmoothFamily (Φ f) := fun hf hi hd =>
    ⟨fun _ => (hf.contMDiff_tangentMap le_rfl).comp (SolidTorus.contMDiff_coverPoint hX hW),
      fun s => ((coverLink (hc s)).map hf hi hd).isFramedLinkBand⟩
  have hr := hΦ contMDiff_right right_injective
    (isOrientationPreserving_right (G := G)).injective_mfderiv
  have hl := hΦ contMDiff_left left_injective
    (isOrientationPreserving_left (G := G)).injective_mfderiv
  have hfam := hr.append hl fun s => by
    show Disjoint ((coverLink (hc s)).map contMDiff_right right_injective
        isOrientationPreserving_right.injective_mfderiv).image
      ((coverLink (hc s)).map contMDiff_left left_injective
        isOrientationPreserving_left.injective_mfderiv).image
    rw [FramedLink.image_map, FramedLink.image_map]
    exact disjoint_image_right_left fun x hx =>
      snd_eq_zero_of_mem_image_parallel (w := fun _ => (w s : ℂ)) _ hx
  have h1 : ∀ i t, Fin.append ((coreLink 0).map contMDiff_right right_injective
        (isOrientationPreserving_right (G := G)).injective_mfderiv).band
      ((coreLink 0).map contMDiff_left left_injective
        (isOrientationPreserving_left (G := G)).injective_mfderiv).band i t =
      Fin.append (Φ (right G)) (Φ (left G)) i (1, t) := fun (i : Fin 2) t => by
    fin_cases i
    · show tangentMap _ _ (right G) (coverPoint (windingCurve 1 0 0 t) (windingFraming 0 0 1 t)) =
        Φ (right G) 0 (1, t)
      simp [Φ, w, Real.smoothTransition.one]
    · show tangentMap _ _ (left G) (coverPoint (windingCurve 1 0 0 t) (windingFraming 0 0 1 t)) =
        Φ (left G) 0 (1, t)
      simp [Φ, w, Real.smoothTransition.one]
  have h0 : ∀ i t, Fin.append
      ((coreLink 0).map (contMDiff_right.comp SolidTorus.contMDiff_tube) right_tube_injective
        (isOrientationPreserving_right_tube (G := G)).injective_mfderiv).band
      ((coreLink 0).map (contMDiff_left.comp SolidTorus.contMDiff_tube) left_tube_injective
        (isOrientationPreserving_left_tube (G := G)).injective_mfderiv).band i t =
      Fin.append (Φ (right G)) (Φ (left G)) i (0, t) := fun (i : Fin 2) t => by
    fin_cases i
    · show tangentMap _ _ (right G ∘ tube) ((coreLink 0).band (0 : Fin 1) t) = Φ (right G) 0 (0, t)
      rw [tangentMap_comp_at _ (contMDiff_right.mdifferentiableAt (by simp))
        (SolidTorus.contMDiff_tube.mdifferentiableAt (by simp)),
        SolidTorus.tangentMap_tube_coreLink t (0 : Fin 1)]
      simp [Φ, w, Real.smoothTransition.zero]
    · show tangentMap _ _ (left G ∘ tube) ((coreLink 0).band (0 : Fin 1) t) = Φ (left G) 0 (0, t)
      rw [tangentMap_comp_at _ (contMDiff_left.mdifferentiableAt (by simp))
        (SolidTorus.contMDiff_tube.mdifferentiableAt (by simp)),
        SolidTorus.tangentMap_tube_coreLink t (0 : Fin 1)]
      simp [Φ, w, Real.smoothTransition.zero]
  have hd : Disjoint
      ((coreLink 0).map (contMDiff_right.comp SolidTorus.contMDiff_tube) right_tube_injective
        (isOrientationPreserving_right_tube (G := G)).injective_mfderiv).image
      ((coreLink 0).map (contMDiff_left.comp SolidTorus.contMDiff_tube) left_tube_injective
        (isOrientationPreserving_left_tube (G := G)).injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact disjoint_range_right_left_tube.mono (image_subset_range _ _) (image_subset_range _ _)
  exact (SkeinModule.threadEach_of_band_eq (K := hfam.member 1) (K' := twoCores G)
    (Equiv.refl _) (fun _ => false) (fun i t => h1 i t) _).trans
    ((hfam.threadEach_eq (Fin.append (fun _ => P) fun _ => Q) 1 0).trans
      (SkeinModule.threadEach_of_band_eq (K := hfam.member 0) (K' :=
        ((coreLink 0).map (contMDiff_right.comp SolidTorus.contMDiff_tube) right_tube_injective
          (isOrientationPreserving_right_tube (G := G)).injective_mfderiv).union
        ((coreLink 0).map (contMDiff_left.comp SolidTorus.contMDiff_tube) left_tube_injective
          (isOrientationPreserving_left_tube (G := G)).injective_mfderiv) hd)
        (Equiv.refl _) (fun _ => false) (fun i t => (h0 i t : _)) _).symm)

end Canon.LensSpace

end
