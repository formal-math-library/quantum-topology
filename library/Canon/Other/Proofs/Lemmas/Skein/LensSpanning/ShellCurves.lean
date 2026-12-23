import Canon.Other.Proofs.Skein.LensSpace
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.HeegaardTorus
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.TubeLinks
import Canon.Other.Proofs.Lemmas.Skein.Torus.Threaded

/-!
# Torus curves seen in the two solid tori of a lens space

In either solid torus a curve of the Heegaard torus is a winding curve in the cover. So the
meridian of a solid torus becomes a trivial circle, the curves meeting it once become cores with
some framing, and the powers of the longitude become parallel cores.
-/

noncomputable section

open Module Real Set
open scoped Manifold ContDiff Topology

namespace Canon

namespace Skein.Torus

/-- A framed point of angle coordinates is the image of a vertical vector of the plane of
angles. -/
lemma tangentMap_angleCover (c : ℝ) (v : ℝ × ℝ) (z : openUnitInterval) :
    tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) angleCover
      ⟨(v, z), ((0 : ℝ × ℝ), c)⟩ = framedPoint c v z := by
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · exact Prod.ext rfl (toHeight_coe z).symm
  · show mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) angleCover (v, z)
      ((0 : ℝ × ℝ), c) = ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), c)
    rw [show angleCover = Prod.map (angleMap 1) id from rfl,
      mfderiv_prodMap ((contMDiff_angleMap 1).mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id]
    exact Prod.ext (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) v).map_zero rfl

/-- A map of the thickened torus to the solid torus which in the covers turns the angles linearly
and sends heights to distances carries vertical vectors to radial ones. -/
lemma tangentMap_framedPoint_of_radial {P : Torus × openUnitInterval → Circle × ℂ}
    (hP : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ P)
    {α β : (ℝ × ℝ) →L[ℝ] ℝ} {f : ℝ → ℝ}
    (hPS : ∀ (v : ℝ × ℝ) (h : openUnitInterval), P (angleCover (v, h)) =
      SolidTorus.cover (α v, ((f h : ℝ) : ℂ) * Complex.exp ((β v : ℂ) * Complex.I)))
    (c : ℝ) (v : ℝ × ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hfd : DifferentiableAt ℝ f z) :
    tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) P (framedPoint c v z) =
      SolidTorus.coverPoint (α v, ((f z : ℝ) : ℂ) * Complex.exp ((β v : ℂ) * Complex.I))
        (0, ((c * deriv f z : ℝ) : ℂ) * Complex.exp ((β v : ℂ) * Complex.I)) := by
  let S : (ℝ × ℝ) × ℝ → ℝ × ℂ :=
    fun p => (α p.1, ((f p.2 : ℝ) : ℂ) * Complex.exp ((β p.1 : ℂ) * Complex.I))
  have hS : DifferentiableAt ℝ S (v, z) := by
    refine (α.differentiableAt.comp _ differentiableAt_fst).prodMk
      (DifferentiableAt.mul ?_ ?_)
    · exact (Complex.ofRealCLM.differentiableAt).comp (v, z)
        (DifferentiableAt.comp (g := f) (v, z) hfd differentiableAt_snd)
    · exact ((Complex.ofRealCLM.differentiableAt.comp (v, z)
        (β.differentiableAt.comp _ differentiableAt_fst)).mul_const Complex.I).cexp
  have hfd' : fderiv ℝ S (v, z) ((0 : ℝ × ℝ), c) =
      (0, ((c * deriv f z : ℝ) : ℂ) * Complex.exp ((β v : ℂ) * Complex.I)) := by
    have hline : HasDerivAt (fun s : ℝ => ((v, z + s * c) : (ℝ × ℝ) × ℝ)) (0, c) 0 :=
      (hasDerivAt_const (0 : ℝ) v).prodMk
        (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add z |>.congr_deriv (one_mul c))
    refine (hS.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique ?_
    have h1 : HasDerivAt (fun s : ℝ => f (z + s * c)) (c * deriv f z) 0 :=
      ((hfd.hasDerivAt.comp_of_eq (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add z)
        (by simp)).congr_deriv (by ring))
    exact (hasDerivAt_const (0 : ℝ) (α v)).prodMk
      (h1.ofReal_comp.mul_const (Complex.exp ((β v : ℂ) * Complex.I)))
  obtain ⟨h, rfl⟩ : ∃ h : openUnitInterval, (h : ℝ) = z := ⟨⟨z, hz⟩, rfl⟩
  have hval : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (Prod.map (id : ℝ × ℝ → ℝ × ℝ) (Subtype.val : openUnitInterval → ℝ)) (v, h) :=
    (contMDiff_id.prodMap contMDiff_subtype_val).mdifferentiableAt (n := ∞) (by simp)
  have hS' : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) S (v, (h : ℝ)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hS.mdifferentiableAt
  rw [← tangentMap_angleCover, ← tangentMap_comp_at _ (hP.mdifferentiableAt (by simp))
    (contMDiff_angleCover.mdifferentiableAt (by simp)),
    show P ∘ angleCover = SolidTorus.cover ∘ (S ∘ Prod.map id Subtype.val) from
      funext fun p => hPS p.1 p.2,
    tangentMap_comp_at _ (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
      (hS'.comp (v, h) hval), tangentMap_comp_at _ hS' hval]
  refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover)
    (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  have hval' : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (Prod.map (id : ℝ × ℝ → ℝ × ℝ) (Subtype.val : openUnitInterval → ℝ)) (v, h)
      ((0 : ℝ × ℝ), c) = ((0 : ℝ × ℝ), c) := by
    rw [mfderiv_prodMap mdifferentiableAt_id
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)), mfderiv_id,
      differential_height]
    rfl
  show mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) S (v, (h : ℝ))
    (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (Prod.map (id : ℝ × ℝ → ℝ × ℝ) (Subtype.val : openUnitInterval → ℝ)) (v, h)
      ((0 : ℝ × ℝ), c)) = _
  rw [hval', ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  exact hfd'

/-- An integral linear form in the two angles. -/
def angleForm (m n : ℤ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (m : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (n : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The image of the flat lift of a curve under a radial map is a winding curve. -/
lemma support_map_flatLift_curve {P : Torus × openUnitInterval → Circle × ℂ}
    (hP : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ P)
    (hPi : Function.Injective P)
    (hPd : ∀ x, Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      ((𝓡 1).prod 𝓘(ℝ, ℂ)) P x))
    {a₁ a₂ b₁ b₂ : ℤ} {f : ℝ → ℝ}
    (hPS : ∀ (v : ℝ × ℝ) (h : openUnitInterval), P (angleCover (v, h)) =
      SolidTorus.cover (angleForm a₁ a₂ v,
        ((f h : ℝ) : ℂ) * Complex.exp ((angleForm b₁ b₂ v : ℂ) * Complex.I)))
    (hfd : DifferentiableAt ℝ f (1 / 2)) {x y : ℤ} (hxy : IsCoprime x y) :
    ((curve 1 x y hxy).flatLift.map hP hPi hPd).support =
      range fun t => SolidTorus.coverPoint
        (SolidTorus.windingCurve (a₁ * x + a₂ * y) (b₁ * x + b₂ * y) (f (1 / 2)) t)
        (SolidTorus.windingFraming (b₁ * x + b₂ * y) 0 (deriv f (1 / 2) : ℝ) t) := by
  rw [FramedLink.support_map, flatLift_curve, support_angleLink, iUnion_fin_one, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  rw [Function.comp_apply, tangentMap_framedPoint_of_radial hP hPS 1 _ (by norm_num) hfd]
  congr 1
  · refine Prod.ext ?_ ?_
    · simp [angleForm, SolidTorus.windingCurve]; ring
    · simp [angleForm, SolidTorus.windingCurve, SolidTorus.turn]; left; ring_nf
  · refine Prod.ext rfl ?_
    simp [angleForm, SolidTorus.windingFraming, SolidTorus.turn]; left; ring_nf

end Skein.Torus

namespace SolidTorus

open Skein.Torus (angleForm)

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The derivative of the radius of the shell. -/
lemma hasDerivAt_shellRadius {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt shellRadius (shellRadius h * ((-(1 - h)⁻¹ - h⁻¹) / 2)) h := by
  have hlog : HasDerivAt (fun t : ℝ => (Real.log (1 - t) - Real.log t) / 2)
      ((-(1 - h)⁻¹ - h⁻¹) / 2) h := by
    have h1 := ((hasDerivAt_id h).const_sub 1).log (sub_pos.2 hh.2).ne'
    exact ((h1.sub (Real.hasDerivAt_log hh.1.ne')).div_const 2).congr_deriv
      (by simp [div_eq_inv_mul])
  rw [shellRadius_eq_exp hh]
  refine hlog.exp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hh.1 hh.2] with t ht using shellRadius_eq_exp ht

/-- The radius of the shell decreases. -/
lemma deriv_shellRadius_neg {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : deriv shellRadius h < 0 := by
  rw [(hasDerivAt_shellRadius hh).deriv]
  exact mul_neg_of_pos_of_neg (shellRadius_pos hh)
    (by linarith [inv_pos.2 (sub_pos.2 hh.2), inv_pos.2 hh.1])

/-- The derivative of the inverse radius does not vanish. -/
lemma deriv_inv_shellRadius_ne_zero {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    deriv (fun t => (shellRadius t)⁻¹) h ≠ 0 := by
  have hd := (hasDerivAt_shellRadius hh).inv (shellRadius_pos hh).ne'
  rw [show (fun t => (shellRadius t)⁻¹) = shellRadius⁻¹ from rfl, hd.deriv,
    ← (hasDerivAt_shellRadius hh).deriv]
  exact div_ne_zero (neg_ne_zero.2 (deriv_shellRadius_neg hh).ne)
    (pow_ne_zero _ (shellRadius_pos hh).ne')

/-- The shell in angle coordinates, radially. -/
lemma shell_angleCover_radial (v : ℝ × ℝ) (h : openUnitInterval) :
    shell (Skein.Torus.angleCover (v, h)) = cover (angleForm 1 0 v,
      ((shellRadius h : ℝ) : ℂ) * Complex.exp ((angleForm 0 1 v : ℂ) * Complex.I)) := by
  simp [shell, Skein.Torus.angleCover, Skein.Torus.angleMap, cover, angleForm, Circle.coe_exp]

/-- The class of a link goes to the class of its image under the shell. -/
lemma shellMap_mk (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    LensSpace.shellMap R A (SkeinAlgebra.mk Skein.Torus.orientation R A L) =
      SkeinModule.mk orientation R A
        (L.map contMDiff_shell shell_injective isOrientationPreserving_shell.injective_mfderiv) :=
  SkeinModule.map_mk contMDiff_shell shell_injective isOrientationPreserving_shell L

/-- The meridian of the shell bounds a disc in the solid torus. -/
lemma shellMap_meridian :
    LensSpace.shellMap R A (Skein.Torus.threaded A 0 1) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • LensSpace.shellMap R A 1 := by
  have hd := deriv_shellRadius_neg (h := 1 / 2) (by norm_num)
  rw [Skein.Torus.threaded_of_isCoprime A _ _ isCoprime_one_right, SkeinAlgebra.one_eq_mk,
    shellMap_mk, shellMap_mk, SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq (L' := coverLink (isCoverLink_meridian (η := 0)
      (shellRadius_pos (h := 1 / 2) (by norm_num)) (.inr hd.ne))) ?_),
    mk_meridian R A (shellRadius_pos (h := 1 / 2) (by norm_num)) hd.ne]
  · congr 1
    exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
      ((iUnion_eq_empty.2 fun i => i.elim0).trans (iUnion_eq_empty.2 fun i => i.elim0).symm))
  · rw [Skein.Torus.support_map_flatLift_curve _ _ _ shell_angleCover_radial
      (hasDerivAt_shellRadius (by norm_num)).differentiableAt, support_coverLink,
      Skein.Torus.iUnion_fin_one]
    simp

/-- A curve of the shell meeting the meridian once is a core with some framing. -/
lemma shellMap_longitude (k : ℤ) :
    LensSpace.shellMap R A (Skein.Torus.threaded A 1 k) =
      SkeinModule.mk orientation R A (framedParallelCores k 1) := by
  have hd := deriv_shellRadius_neg (h := 1 / 2) (by norm_num)
  rw [Skein.Torus.threaded_of_isCoprime A _ _ isCoprime_one_left, shellMap_mk,
    ← mk_parallel R A k (r := fun _ : Fin 1 => shellRadius (1 / 2)) (Subsingleton.strictMono _)
      (w := fun _ => ((deriv shellRadius (1 / 2) : ℝ) : ℂ))
      (fun _ => Complex.ofReal_ne_zero.2 hd.ne)]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  rw [Skein.Torus.support_map_flatLift_curve _ _ _ shell_angleCover_radial
    (hasDerivAt_shellRadius (by norm_num)).differentiableAt, support_coverLink,
    Skein.Torus.iUnion_fin_one]
  simp

/-- The heights of the stacked longitudes. -/
def stackHeight (j : ℕ) : ℝ := 3 / 4 * (1 / 2) ^ j

/-- The stacking heights lie in the unit interval. -/
lemma stackHeight_mem (j : ℕ) : stackHeight j ∈ Ioo (0 : ℝ) 1 := by
  have := pow_le_one₀ (n := j) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  exact ⟨by unfold stackHeight; positivity, by unfold stackHeight; linarith⟩

/-- The stacking heights decrease. -/
lemma stackHeight_strictAnti : StrictAnti stackHeight := fun i j h =>
  mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h) (by norm_num)

/-- The stacked curves of slope `(a, b)` in angle coordinates. -/
lemma isAngleLink_stack {a b : ℤ} (h : IsCoprime a b) (n : ℕ) :
    Skein.Torus.IsAngleLink (fun (_ : Fin n) t => ((2 * π * a * t, 2 * π * b * t) : ℝ × ℝ))
      fun j _ => stackHeight j := by
  refine ⟨fun _ => (contDiff_const.mul contDiff_id).prodMk (contDiff_const.mul contDiff_id),
    fun _ => contDiff_const,
    fun j _ => stackHeight_mem j, fun _ t => ?_, fun _ _ => rfl, fun i j s t hv hz => ?_,
    fun _ t => ?_⟩
  · exact Skein.Torus.angleMap_one_eq_iff.2 ⟨⟨a, by ring⟩, ⟨b, by ring⟩⟩
  · obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := Skein.Torus.angleMap_one_eq_iff.1 hv
    obtain ⟨u, v, huv⟩ := h
    refine ⟨Fin.ext (stackHeight_strictAnti.injective hz), -(u * m + v * k), ?_⟩
    have huv' : (u : ℝ) * a + v * b = 1 := mod_cast huv
    simp only at hm hk
    push_cast
    refine mul_right_cancel₀ (b := 2 * π) (by positivity) ?_
    linear_combination -(u : ℝ) * hm - (v : ℝ) * hk - (2 * π * (t - s)) * huv'
  · have hd : HasDerivAt (fun u : ℝ => ((2 * π * a * u, 2 * π * b * u) : ℝ × ℝ))
        (2 * π * a, 2 * π * b) t :=
      (((hasDerivAt_id t).const_mul (2 * π * a)).congr_deriv (mul_one _)).prodMk
        (((hasDerivAt_id t).const_mul (2 * π * b)).congr_deriv (mul_one _))
    rw [hd.deriv]
    intro e
    simp [pi_ne_zero] at e
    exact not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)

/-- The powers of a curve are its stacked parallels. -/
lemma threaded_pow {a b : ℤ} (h : IsCoprime a b) (n : ℕ) :
    Skein.Torus.threaded A a b ^ n = SkeinAlgebra.mk Skein.Torus.orientation R A
      (Skein.Torus.angleLink 1 one_ne_zero (isAngleLink_stack h n)) := by
  induction n with
  | zero =>
    rw [pow_zero, SkeinAlgebra.one_eq_mk]
    exact SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (FramedLink.isIsotopic_of_support_eq
      ((iUnion_eq_empty.2 fun i => i.elim0).trans (iUnion_eq_empty.2 fun i => i.elim0).symm))
  | succ n ih =>
    rw [pow_succ', ih, Skein.Torus.threaded_of_isCoprime A _ _ h,
      SkeinAlgebra.mk_mul_mk]
    refine SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (.trans _
      (Skein.Torus.angleLink (1 / 2) (by norm_num) (isAngleLink_stack h (n + 1))) _
      (FramedLink.isIsotopic_of_support_eq ?_) ?_)
    · rw [Skein.Torus.flatLift_curve, FramedLink.stack, FramedLink.support_union,
        FramedLink.support_map, FramedLink.support_map, Skein.Torus.support_angleLink,
        Skein.Torus.support_angleLink, Skein.Torus.support_angleLink,
        Skein.Torus.iUnion_fin_one, image_iUnion, ← range_comp]
      simp only [← range_comp]
      refine Subset.antisymm (union_subset ?_ (iUnion_subset fun i => ?_))
        (iUnion_subset fun i => ?_)
      · refine subset_iUnion_of_subset 0 (range_subset_iff.2 fun t => mem_range.2 ⟨t, ?_⟩)
        rw [Function.comp_apply, Skein.raise_eq_vmap,
          Skein.Torus.tangentMap_vmap_framedPoint _ _ _ (by norm_num)]
        simp [Skein.upperHalf, stackHeight, mul_comm]
        norm_num
      · refine subset_iUnion_of_subset i.succ (range_subset_iff.2 fun t => mem_range.2 ⟨t, ?_⟩)
        rw [Function.comp_apply, Skein.lower_eq_vmap,
          Skein.Torus.tangentMap_vmap_framedPoint _ _ _ (stackHeight_mem i)]
        simp only [Skein.lowerHalf, stackHeight, Fin.val_succ, pow_succ]
        ring_nf
      · refine Fin.cases ?_ (fun j => ?_) i
        · refine subset_union_of_subset_left (range_subset_iff.2 fun t => mem_range.2 ⟨t, ?_⟩) _
          rw [Function.comp_apply, Skein.raise_eq_vmap,
            Skein.Torus.tangentMap_vmap_framedPoint _ _ _ (by norm_num)]
          simp [Skein.upperHalf, stackHeight, mul_comm]
          norm_num
        · refine subset_union_of_subset_right (subset_iUnion_of_subset j
            (range_subset_iff.2 fun t => mem_range.2 ⟨t, ?_⟩)) _
          rw [Function.comp_apply, Skein.lower_eq_vmap,
            Skein.Torus.tangentMap_vmap_framedPoint _ _ _ (stackHeight_mem j)]
          simp only [Skein.lowerHalf, stackHeight, Fin.val_succ, pow_succ]
          ring_nf
    · exact Skein.Torus.isIsotopic_angleLink (fun u => (1 - u) / 2 + u)
        (fun _ p => (2 * π * a * p.2, 2 * π * b * p.2)) (fun j _ => stackHeight j) (by fun_prop)
        (fun _ => (contDiff_const.mul contDiff_snd).prodMk (contDiff_const.mul contDiff_snd))
        (fun _ => contDiff_const) (fun u hu => by linarith [hu.1, hu.2])
        (fun u _ => isAngleLink_stack h (n + 1)) ⟨by norm_num, fun i t => ⟨rfl, rfl⟩⟩
        ⟨by norm_num, fun i t => ⟨rfl, rfl⟩⟩

/-- The powers of a curve of slope `(1, β)` are the parallel cores of framing `β`. -/
lemma shellMap_pow (β : ℤ) (n : ℕ) :
    LensSpace.shellMap R A (Skein.Torus.threaded A 1 β ^ n) =
      SkeinModule.mk orientation R A (framedParallelCores β n) := by
  have hr : StrictMono fun j : Fin n => shellRadius (stackHeight j) := fun i j h => by
    have hlt := stackHeight_strictAnti (a := (i : ℕ)) (b := (j : ℕ)) h
    have hi := stackHeight_mem i
    have hj := stackHeight_mem j
    refine Real.sqrt_lt_sqrt (div_pos (sub_pos.2 hi.2) hi.1).le ?_
    rw [div_lt_div_iff₀ hi.1 hj.1]
    nlinarith
  rw [threaded_pow isCoprime_one_left, shellMap_mk, ← mk_parallel R A β hr
    (w := fun j : Fin n => ((deriv shellRadius (stackHeight j) : ℝ) : ℂ))
    (fun j => Complex.ofReal_ne_zero.2 (deriv_shellRadius_neg (stackHeight_mem j)).ne)]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  rw [FramedLink.support_map, Skein.Torus.support_angleLink, image_iUnion, support_coverLink]
  refine iUnion_congr fun j => ?_
  rw [← range_comp]
  refine congrArg range (funext fun t => ?_)
  rw [Function.comp_apply, Skein.Torus.tangentMap_framedPoint_of_radial contMDiff_shell
    shell_angleCover_radial 1 _ (stackHeight_mem j)
    (hasDerivAt_shellRadius (stackHeight_mem j)).differentiableAt]
  simp [angleForm, windingCurve, windingFraming, turn]
  ring_nf

end SolidTorus

namespace LensSpace

open SolidTorus (shellRadius coverLink isCoverLink_meridian cover)
open Skein.Torus (angleForm)

variable (G : LensGluing) {R : Type*} [CommRing R] {A : Rˣ}

/-- The left shell in angle coordinates. -/
lemma leftShell_angleCover (v : ℝ × ℝ) (h : openUnitInterval) :
    leftShell G (Skein.Torus.angleCover (v, h)) = cover (angleForm (-G.q) G.p v,
      (((shellRadius h)⁻¹ : ℝ) : ℂ) * Complex.exp ((angleForm G.b (-G.a) v : ℂ) * Complex.I)) := by
  rw [leftShell_eq, ← Circle.coe_exp]
  refine Prod.ext ?_ ?_
  · simp [Skein.Torus.angleCover, Skein.Torus.angleMap, cover, angleForm, Circle.exp_add]
  · simp [Skein.Torus.angleCover, Skein.Torus.angleMap, cover, angleForm, Circle.exp_add]

/-- The class of a link goes to the class of its image under the left shell. -/
lemma leftShellMap_mk (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    leftShellMap G R A (SkeinAlgebra.mk Skein.Torus.orientation R A L) =
      SkeinModule.mk SolidTorus.orientation R A (L.map contMDiff_leftShell leftShell_injective
        (isOrientationPreserving_leftShell (G := G)).injective_mfderiv) :=
  SkeinModule.map_mk contMDiff_leftShell leftShell_injective isOrientationPreserving_leftShell L

/-- The curve `(p, q)` bounds a disc in the first solid torus. -/
lemma leftShellMap_meridian :
    leftShellMap G R A (Skein.Torus.threaded A G.p G.q) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • leftShellMap G R A 1 := by
  have hd := SolidTorus.deriv_inv_shellRadius_ne_zero (h := 1 / 2) (by norm_num)
  have hpq : IsCoprime G.p G.q := ⟨G.b, -G.a, by linear_combination -G.det_eq⟩
  rw [Skein.Torus.threaded_of_isCoprime A _ _ hpq, SkeinAlgebra.one_eq_mk, leftShellMap_mk,
    leftShellMap_mk, SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq (L' := coverLink (isCoverLink_meridian (η := 0)
      (inv_pos.2 (SolidTorus.shellRadius_pos (h := 1 / 2) (by norm_num))) (.inr hd))) ?_),
    SolidTorus.mk_meridian R A
      (inv_pos.2 (SolidTorus.shellRadius_pos (h := 1 / 2) (by norm_num))) hd]
  · congr 1
    exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
      ((iUnion_eq_empty.2 fun i => i.elim0).trans (iUnion_eq_empty.2 fun i => i.elim0).symm))
  · rw [Skein.Torus.support_map_flatLift_curve _ _ _ (f := fun t => (shellRadius t)⁻¹)
      (leftShell_angleCover G)
      ((SolidTorus.hasDerivAt_shellRadius (by norm_num)).inv
        (SolidTorus.shellRadius_pos (by norm_num)).ne').differentiableAt,
      SolidTorus.support_coverLink, Skein.Torus.iUnion_fin_one]
    rw [show -G.q * G.p + G.p * G.q = 0 by ring,
      show G.b * G.p + -G.a * G.q = 1 by linear_combination -G.det_eq]

/-- The curves `(a, b) + k (p, q)` are cores of the first solid torus with some framings. -/
lemma leftShellMap_longitude (k : ℤ) :
    leftShellMap G R A (Skein.Torus.threaded A (G.a + k * G.p) (G.b + k * G.q)) =
      SkeinModule.mk SolidTorus.orientation R A (SolidTorus.framedParallelCores k 1) := by
  have hd := SolidTorus.deriv_inv_shellRadius_ne_zero (h := 1 / 2) (by norm_num)
  have hxy : IsCoprime (G.a + k * G.p) (G.b + k * G.q) :=
    ⟨-G.q, G.p, by linear_combination -G.det_eq⟩
  rw [Skein.Torus.threaded_of_isCoprime A _ _ hxy, leftShellMap_mk,
    ← SolidTorus.mk_parallel R A k (r := fun _ : Fin 1 => (shellRadius (1 / 2))⁻¹)
      (Subsingleton.strictMono _)
      (w := fun _ => ((deriv (fun t => (shellRadius t)⁻¹) (1 / 2) : ℝ) : ℂ))
      (fun _ => Complex.ofReal_ne_zero.2 hd)]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  rw [Skein.Torus.support_map_flatLift_curve _ _ _ (f := fun t => (shellRadius t)⁻¹)
      (leftShell_angleCover G)
      ((SolidTorus.hasDerivAt_shellRadius (by norm_num)).inv
        (SolidTorus.shellRadius_pos (by norm_num)).ne').differentiableAt,
    SolidTorus.support_coverLink, Skein.Torus.iUnion_fin_one,
    show -G.q * (G.a + k * G.p) + G.p * (G.b + k * G.q) = 1 by linear_combination -G.det_eq,
    show G.b * (G.a + k * G.p) + -G.a * (G.b + k * G.q) = k by linear_combination -k * G.det_eq]

/-- The powers of a curve of slope `(1, β)` of the Heegaard torus are the parallel cores of the
second solid torus with framing `β`. -/
lemma heegaardMap_pow (β : ℤ) (n : ℕ) :
    heegaardMap G R A (Skein.Torus.threaded A 1 β ^ n) =
      SkeinModule.mk (orientation G) R A (rightFramedCores G β n) := by
  let F := SkeinModule.map R A (f := right G) contMDiff_right right_injective
    isOrientationPreserving_right
  have key : ∀ x, heegaardMap G R A x = F (shellMap R A x) := by
    intro x
    induction x using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp [map_add, ha, hb]
    | hmk r L =>
      rw [map_smul, map_smul, map_smul, SolidTorus.shellMap_mk]
      congr 1
      refine (SkeinModule.map_mk contMDiff_heegaard heegaard_injective
        isOrientationPreserving_heegaard L).trans (Eq.trans ?_ (SkeinModule.map_mk ..).symm)
      refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
      rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, image_image]
      refine image_congr' fun v => ?_
      show tangentMap _ _ (right G ∘ SolidTorus.shell) v = _
      rw [tangentMap_comp (contMDiff_right.mdifferentiable (by simp))
        (SolidTorus.contMDiff_shell.mdifferentiable (by simp))]
      rfl
  rw [key, SolidTorus.shellMap_pow]
  exact SkeinModule.map_mk ..

end LensSpace

end Canon
