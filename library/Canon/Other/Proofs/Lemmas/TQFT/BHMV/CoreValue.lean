import Canon.Other.Proofs.Lemmas.KnotPolynomial.ChebyshevTopTerm
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Evaluation
import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundTube
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CurveIntegrality
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Separation

/-!
# The core of the region of genus one is integral

The powers of the core of the region of genus one are the parallels of the core in a round tube
inside the handlebody. At a `4r`-th root of unity the tube coloured `r - 1` has value zero beside
every link outside it, so this colour of the core gives the zero vector of the state space: the
core satisfies a monic equation in the quotient algebra.
-/

noncomputable section

open Set Module Real Polynomial
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

open Skein (spaceFramedPoint)
open Skein.Torus (planeManifoldOrientation)

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The closed round tube lies in the open handlebody of genus one. -/
lemma closure_range_tube_subset :
    closure (range RoundTube.tube) ⊆
      (standardHandlebodyUnion [1] : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [RoundTube.closure_range_tube]
  rintro _ ⟨⟨u, z⟩, hz : ‖z‖ ≤ 1, rfl⟩
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  obtain ⟨hre, hre'⟩ := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨him, him'⟩ := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  set r := 3 / 2 * exp (z.im / 4) with hr
  have hlo : 3 / 4 < exp (z.im / 4) :=
    lt_of_lt_of_le (by linarith [add_one_lt_exp (show (-1 / 4 : ℝ) ≠ 0 by norm_num)])
      (exp_le_exp.2 (show (-1 / 4 : ℝ) ≤ z.im / 4 by linarith))
  have hhi : exp (z.im / 4) < 4 / 3 := by
    have h1 : 3 / 4 < exp (-(z.im / 4)) :=
      lt_of_lt_of_le (by linarith [add_one_lt_exp (show (-1 / 4 : ℝ) ≠ 0 by norm_num)])
        (exp_le_exp.2 (show (-1 / 4 : ℝ) ≤ -(z.im / 4) by linarith))
    have h2 : exp (z.im / 4) * exp (-(z.im / 4)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    nlinarith [exp_pos (z.im / 4)]
  refine mem_union_singleton.2 ⟨mem_planarRegion.2 ?_, ?_⟩
  · have h1 : 9 / 8 < r := by linarith
    have h2 : r < 2 := by linarith
    simp only [RoundTube.spin, ← hr]
    simp
    refine ⟨?_, ?_⟩
    · have hle : (u : ℂ).re ≤ 1 := by nlinarith [sq_nonneg ((u : ℂ).im)]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ r by linarith) (sub_nonneg.2 hle),
        show r ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) = r ^ 2 by rw [hu, mul_one]]
    · nlinarith [show r ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) = r ^ 2 by rw [hu, mul_one]]
  · simp [RoundTube.spin]
    constructor <;> linarith

/-- The round tube as a map to the handlebody of genus one. -/
def coreTube (x : Circle × ℂ) : standardHandlebodyUnion [1] :=
  ⟨RoundTube.tube x, closure_range_tube_subset (subset_closure ⟨x, rfl⟩)⟩

lemma contMDiff_coreTube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ coreTube := fun x =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ coreTube univ x).1 (RoundTube.contMDiff_tube x)

lemma coreTube_injective : Function.Injective coreTube := fun _ _ h =>
  RoundTube.tube_injective (congrArg Subtype.val h :)

lemma isOrientationPreserving_coreTube :
    IsOrientationPreserving SolidTorus.orientation (standardHandlebodyOrientation [1]) coreTube :=
  fun x => PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
    (isOrientationPreserving_standardHandlebodyOrientation [1] _)
    (RoundTube.isOrientationPreserving_tube x)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (contMDiff_coreTube.mdifferentiableAt (by simp))

/-- The height of the point of the tube at the signed distance `r` above the core. -/
def tubeHeight (r : ℝ) : ℝ := 1 / 2 + 3 / 8 * (r / √(r ^ 2 + 2))

/-- The height increases with a positive derivative. -/
lemma hasDerivAt_tubeHeight (r : ℝ) :
    HasDerivAt tubeHeight (3 / 8 * (2 / √(r ^ 2 + 2) ^ 3)) r := by
  have h2 : (0 : ℝ) < r ^ 2 + 2 := by positivity
  have hs := (((hasDerivAt_id r).pow 2).add_const 2).sqrt h2.ne'
  refine ((((hasDerivAt_id r).div hs (Real.sqrt_pos.2 h2).ne').const_mul
    (3 / 8)).const_add (1 / 2)).congr_deriv ?_
  simp only [id, Nat.cast_ofNat]
  have h3 := Real.sq_sqrt h2.le
  field_simp
  simp
  rw [h3, mul_div_cancel_right₀ _ (by positivity)]
  ring

/-- The height lies in the unit interval. -/
lemma tubeHeight_mem (r : ℝ) : tubeHeight r ∈ Ioo (0 : ℝ) 1 := by
  have h2 : (0 : ℝ) < r ^ 2 + 2 := by positivity
  have h : |r / √(r ^ 2 + 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 h2), div_le_one (Real.sqrt_pos.2 h2)]
    exact Real.abs_le_sqrt (by linarith)
  obtain ⟨h0, h1⟩ := abs_le.1 h
  constructor <;> simp only [tubeHeight] <;> linarith

/-- The height is strictly increasing. -/
lemma tubeHeight_strictMono : StrictMono tubeHeight :=
  strictMono_of_deriv_pos fun r => by rw [(hasDerivAt_tubeHeight r).deriv]; positivity

/-- A vertical vector of the thickened region in space. -/
lemma tangentMap_verticalBand (n : ℕ) (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (planarRegion n))
    (h : openUnitInterval) (w t : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion [n] → _)
        (tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (thickenedRegionMap n)
          (γ.verticalBand h w t)) =
      spaceFramedPoint !₂[(γ t : ℝ × ℝ).1, (γ t : ℝ × ℝ).2, (h : ℝ)] !₂[0, 0, w] := by
  rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_thickenedRegionMap n).mdifferentiableAt (by simp)),
    show Subtype.val ∘ thickenedRegionMap n = Skein.PlaneSpin.spaceMap ∘
      Skein.PlaneSpin.domainMap from rfl]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3)
    (Skein.PlaneSpin.spaceMap ∘ Skein.PlaneSpin.domainMap) (γ t, h) ((0 : ℝ × ℝ), w) = _
  have hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (Subtype.val : planarRegion n → ℝ × ℝ) (γ t) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have e : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (Prod.map (Subtype.val : planarRegion n → ℝ × ℝ) (id : openUnitInterval → openUnitInterval))
      (γ t, h) ((0 : ℝ × ℝ), w) = ((0 : ℝ × ℝ), w) := by
    rw [mfderiv_prodMap hv mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (Subtype.val : planarRegion n → ℝ × ℝ) (γ t))) rfl
  refine (mfderiv_comp_apply (g := Skein.PlaneSpin.spaceMap) (f := Skein.PlaneSpin.domainMap)
    (γ t, h) (Skein.PlaneSpin.contMDiff_spaceMap.mdifferentiableAt (by simp))
    (Skein.PlaneSpin.contMDiff_domainMap.mdifferentiableAt (by simp)) _).trans ?_
  rw [show Skein.PlaneSpin.domainMap = Prod.map (Subtype.val : planarRegion n → ℝ × ℝ)
    (id : openUnitInterval → openUnitInterval) from rfl, e,
    show ((0 : ℝ × ℝ), w) = w • ((0 : ℝ × ℝ), (1 : ℝ)) by simp]
  refine (ContinuousLinearMap.map_smul _ w _).trans ?_
  rw [show Prod.map Subtype.val id (γ t, h) = ((γ t : ℝ × ℝ), h) from rfl,
    Skein.PlaneSpin.mfderiv_spaceMap_vertical]
  show w • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, w]
  ext i
  fin_cases i <;> simp

/-- A parallel of the core with a vertical framing in space. -/
lemma tangentMap_coreTube_coverPoint (r t : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion [1] → _)
        (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) coreTube
          (SolidTorus.coverPoint (SolidTorus.windingCurve 1 0 r t)
            (SolidTorus.windingFraming 0 0 1 t))) =
      spaceFramedPoint !₂[(coreMap t).1, (coreMap t).2, tubeHeight r]
        !₂[0, 0, 3 / 8 * (2 / √(r ^ 2 + 2) ^ 3)] := by
  let T : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun x => RoundTube.spinLift (x.1, SolidTorus.tubeFactor x.2)
  have hT : ContDiff ℝ ∞ T := by
    have hs : ContDiff ℝ ∞ RoundTube.spinLift := by
      refine contDiff_euclidean.2 fun i => ?_
      have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
      have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
      fin_cases i <;> simp [RoundTube.spinLift] <;> fun_prop
    exact hs.comp (contDiff_fst.prodMk (SolidTorus.contDiff_tubeFactor.comp contDiff_snd))
  have hc : RoundTube.tube ∘ SolidTorus.cover = T := funext fun x => by
    show RoundTube.spin (SolidTorus.cover (x.1, SolidTorus.tubeFactor x.2)) = _
    exact RoundTube.spin_cover _
  rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (contMDiff_coreTube.mdifferentiableAt (by simp)),
    show Subtype.val ∘ coreTube = RoundTube.tube from rfl, SolidTorus.coverPoint,
    ← tangentMap_comp_at _ (RoundTube.contMDiff_tube.mdifferentiableAt (by simp))
      (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)), hc]
  have e1 : SolidTorus.windingCurve 1 0 r t = (2 * π * t, (r : ℂ)) := by
    simp [SolidTorus.windingCurve, SolidTorus.turn]
  have e2 : SolidTorus.windingFraming 0 0 1 t = ((0 : ℝ), (1 : ℂ)) := by
    simp [SolidTorus.windingFraming, SolidTorus.turn]
  rw [e1, e2]
  have hval : ∀ x : ℝ, T (2 * π * t, (x : ℂ)) =
      !₂[(coreMap t).1, (coreMap t).2, tubeHeight x] := fun x => by
    ext i
    fin_cases i <;>
      simp [T, RoundTube.spinLift, SolidTorus.tubeFactor, coreMap, holeCentre, tubeHeight,
        Skein.PlanarCircle.circleCurve, div_eq_inv_mul]
    exact .inl (by field_simp)
  refine Bundle.TotalSpace.ext (hval r) (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (2 * π * t, (r : ℂ)) ((0 : ℝ), (1 : ℂ)) = _
  rw [mfderiv_eq_fderiv]
  have hline : HasDerivAt (fun x : ℝ => ((2 * π * t, (x : ℂ)) : ℝ × ℂ)) (0, 1) r :=
    (hasDerivAt_const r _).prodMk ((hasDerivAt_id r).ofReal_comp.congr_deriv Complex.ofReal_one)
  refine ((hT.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hline).unique ?_
  rw [show T ∘ (fun x : ℝ => ((2 * π * t, (x : ℂ)) : ℝ × ℂ)) = fun x =>
    !₂[(coreMap t).1, (coreMap t).2, tubeHeight x] from funext hval]
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
    (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
  fin_cases i
  · exact (hasDerivAt_const r _).hasFDerivAt.congr_fderiv (by ext; simp [spaceFramedPoint])
  · exact (hasDerivAt_const r _).hasFDerivAt.congr_fderiv (by ext; simp [spaceFramedPoint])
  · exact (hasDerivAt_tubeHeight r).hasFDerivAt.congr_fderiv (by ext; simp [spaceFramedPoint])

/-- The powers of the core are the parallel cores of the round tube. -/
theorem regionSkein_coreCurve_pow (k : ℕ) :
    regionSkein 1 R A (SkeinAlgebra.mk _ R A coreCurve.flatLift ^ k) =
      SkeinModule.map R A contMDiff_coreTube coreTube_injective isOrientationPreserving_coreTube
        (LensSpace.shellMap R A (Skein.Torus.threaded A 1 0 ^ k)) := by
  obtain ⟨L, σ, h, w, hh, hw, hL, hprod⟩ := exists_verticalBand_prod
    (planeManifoldOrientation.restrict (planarRegion 1)) R A (List.replicate k coreCurve)
  rw [List.map_replicate, List.prod_replicate] at hprod
  let m := (List.replicate k coreCurve).length
  have hget : ∀ i, (List.replicate k coreCurve).get i = coreCurve := fun i => by simp
  -- the same curves at the heights of the tube
  let H : Fin m → openUnitInterval := fun j =>
    ⟨tubeHeight ((Fin.rev j : Fin m) : ℕ), tubeHeight_mem _⟩
  let W : Fin m → ℝ := fun j => 3 / 8 * (2 / √((((Fin.rev j : Fin m) : ℕ) : ℝ) ^ 2 + 2) ^ 3)
  have hH : StrictAnti H := fun i j hij => show tubeHeight _ < tubeHeight _ from
    tubeHeight_strictMono (by exact_mod_cast Fin.rev_lt_rev.2 hij)
  have hW : ∀ j, 0 < W j := fun j => by positivity
  let L' : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (planarRegion 1 × openUnitInterval) :=
    ⟨m, fun j => coreCurve.verticalBand (H j) (W j),
      isFramedLinkBand_verticalBand (fun _ => coreCurve) H W hW fun i j hij => .inr (hH hij)⟩
  have hiso : L.IsIsotopic L' := by
    refine .trans _ ⟨m, fun j => coreCurve.verticalBand (h j) (w j),
      isFramedLinkBand_verticalBand (fun _ => coreCurve) h w hw fun i j hij => .inr (hh hij)⟩ _
      (FramedLink.isIsotopic_of_band_eq σ fun i => ?_)
      (FramedLink.isIsotopic_verticalBand (Equiv.refl _) hw hW
        (fun i j hij => .inr ⟨hh hij, hH hij⟩) (fun j => rfl) fun j => rfl)
    show coreCurve.verticalBand (h (σ i)) (w (σ i)) = L.band i
    rw [hL, hget]
  rw [hprod, SkeinAlgebra.mk_eq_of_isIsotopic _ R A hiso, regionSkein_mk,
    SolidTorus.shellMap_pow, ← SolidTorus.mk_parallel R A 0 (r := fun j : Fin k => ((j : ℕ) : ℝ))
      (fun i j hij => by simpa using hij) (w := fun _ => 1) (fun _ => one_ne_zero),
    SkeinModule.map_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  have hinj : Function.Injective (tangentMap (𝓡 3) (𝓡 3)
      (Subtype.val : standardHandlebodyUnion [1] → EuclideanSpace ℝ (Fin 3))) := by
    rintro ⟨x, u⟩ ⟨y, v⟩ e
    obtain rfl : x = y := Subtype.ext (congrArg Bundle.TotalSpace.proj e)
    exact Bundle.TotalSpace.ext rfl (heq_of_eq
      ((isOrientationPreserving_standardHandlebodyOrientation [1]).injective_mfderiv x
        (eq_of_heq (Bundle.TotalSpace.mk.inj e).2)))
  refine hinj.image_injective ?_
  rw [FramedLink.support_map, FramedLink.support_map, SolidTorus.support_coverLink]
  show tangentMap _ _ _ '' (tangentMap _ _ _ '' ⋃ j : Fin m,
    range (coreCurve.verticalBand (H j) (W j))) = _
  simp only [image_iUnion, ← range_comp]
  have hm : m = k := List.length_replicate ..
  refine ((Fin.revPerm.trans (finCongr hm)).surjective.iUnion_comp _).symm.trans ?_ |>.symm
  refine iUnion_congr fun j => congrArg range (funext fun t => ?_)
  simp only [Function.comp_apply]
  rw [tangentMap_verticalBand, tangentMap_coreTube_coverPoint]
  simp [H, W, coreCurve]

/-- A polynomial in the core is that polynomial in the longitude of the tube. -/
theorem regionSkein_aeval_coreCurve (p : R[X]) :
    regionSkein 1 R A (aeval (SkeinAlgebra.mk _ R A coreCurve.flatLift) p) =
      SkeinModule.map R A contMDiff_coreTube coreTube_injective isOrientationPreserving_coreTube
        (LensSpace.shellMap R A (aeval (Skein.Torus.threaded A 1 0) p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, ← Algebra.smul_def, map_smul, regionSkein_coreCurve_pow]

/-- At a `4r`-th root of unity the core is a root of the colour `r - 1` in the state space, given
that threaded curves span the skein algebra of the torus. -/
theorem regionState_aeval_coreCurve
    (hspan : Submodule.span R (insert (1 : SkeinAlgebra Skein.Torus.orientation R A)
      (range fun v : ℤ × ℤ => Skein.Torus.threaded A v.1 v.2)) = ⊤)
    (hspace : SpanSpace R A)
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) :
    regionState 1 R A (aeval (SkeinAlgebra.mk _ R A coreCurve.flatLift)
      (Chebyshev.S R ((r : ℤ) - 1))) = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 (mem_pairingRadical.2 fun K hK => ?_)
  rw [regionSkein_aeval_coreCurve, SkeinModule.unionMap_map]
  set y := LensSpace.shellMap R A (aeval (Skein.Torus.threaded A 1 0)
    (Chebyshev.S R ((r : ℤ) - 1)))
  obtain ⟨K', rfl⟩ : ∃ K' : FramedLink (𝓡 3) RoundTube.outside,
      K'.map contMDiff_subtype_val Subtype.val_injective
        (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3)
          RoundTube.outside).injective_mfderiv = K :=
    FramedLink.exists_map_eq contMDiff_subtype_val Subtype.val_injective
      (ManifoldOrientation.bijective_differential_val _) K fun q hq => ⟨⟨q, fun hc =>
        hK.notMem_of_mem_left hq ⟨⟨q, closure_range_tube_subset hc⟩, rfl⟩⟩, rfl⟩
  have key := RoundTube.colour_union_eq_zero hspan (Skein.SpaceBracket.spaceBracket A)
    (Skein.SpaceBracket.spaceBracket_empty A) hreg hr hA (SkeinModule.mk _ R A K')
  set F := (SkeinModule.union₂ R A RoundTube.contMDiff_tube RoundTube.tube_injective
    RoundTube.isOrientationPreserving_tube contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3)
      RoundTube.outside) RoundTube.disjoint_range_tube_outside).flip
        (SkeinModule.mk _ R A K') with hF
  refine Eq.trans (b := F y) (LinearMap.congr_fun (SkeinModule.hom_ext fun L => ?_) y) ?_
  · rw [SkeinModule.unionMap_mk, hF, LinearMap.flip_apply, SkeinModule.union₂_mk]
    rfl
  obtain ⟨t, ht⟩ : ∃ t : R, F y =
      t • SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink _ _) := by
    generalize F y = z
    induction z using SkeinModule.induction_on with
    | h0 => exact ⟨0, (zero_smul _ _).symm⟩
    | hmk a L => obtain ⟨t, ht⟩ := hspace L; exact ⟨a * t, by rw [ht, smul_smul]⟩
    | hadd a b ha hb =>
      obtain ⟨s, rfl⟩ := ha
      obtain ⟨t, rfl⟩ := hb
      exact ⟨s + t, (add_smul _ _ _).symm⟩
  have key' : Skein.SpaceBracket.spaceBracket A (F y) = 0 := key
  rw [ht, map_smul, Skein.SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one] at key'
  rw [ht, key', zero_smul]

/-- At a `4r`-th root of unity the class of the core is integral in the quotient algebra of the
region of genus one. -/
theorem isIntegral_coreCurve [Nontrivial R]
    (hspan : Submodule.span R (insert (1 : SkeinAlgebra Skein.Torus.orientation R A)
      (range fun v : ℤ × ℤ => Skein.Torus.threaded A v.1 v.2)) = ⊤)
    (hspace : SpanSpace R A)
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) :
    IsIntegral R (Ideal.Quotient.mk (regionIdeal 1 R A)
      (SkeinAlgebra.mk _ R A coreCurve.flatLift)) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  refine ⟨Chebyshev.S R (n : ℤ), (chebyshevS_monic_and_natDegree R n).1, ?_⟩
  rw [← aeval_def, ← Ideal.Quotient.mkₐ_eq_mk R, aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, mem_regionIdeal]
  simpa using regionState_aeval_coreCurve hspan hspace hreg hr hA

end Canon.BHMVPlanar
