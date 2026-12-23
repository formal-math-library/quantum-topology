import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.VerticalLine
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Window
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalLinks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion

/-!
# Windows of the standard handlebody over charts of the planar region

The standard handlebody of genus `g` is an interval bundle over its planar region, with the middle
level as zero section. A positive chart of the plane inside the region gives a window of this
bundle in which flat points are framed as in the coordinates of space.

## Main definitions

* `Canon.BHMVPlanar.regionProj`: the projection onto the planar region.
* `Canon.BHMVPlanar.slabWindow`: the window over a positive chart.

## Main results

* `Canon.BHMVPlanar.isIntervalBundleWithZeroSection_regionProj`
* `Canon.BHMVPlanar.framed_image_slabWindow`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (IsPositiveEmbedding IsLineFibred)
open Skein.LineKink (Space framed)
open Skein.Encircling (planarLift)

variable (g : ℕ)

/-- The point of the planar region under a point of the handlebody. -/
def regionProj (x : standardHandlebodyUnion [g]) : planarRegion g := (thickenedRegionInv g x).1

/-- The point of the middle level over a point of the planar region. -/
def middleSection (b : planarRegion g) : standardHandlebodyUnion [g] :=
  thickenedRegionMap g (b, middleHeight)

@[simp] lemma coe_regionProj (x : standardHandlebodyUnion [g]) :
    (regionProj g x : ℝ × ℝ) = (x.1 0, x.1 1) := rfl

/-- The standard handlebody is an interval bundle over its planar region. -/
theorem isIntervalBundleWithZeroSection_regionProj :
    IsIntervalBundleWithZeroSection 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (regionProj g) (middleSection g) := by
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ (regionProj g) :=
    contMDiff_fst.comp (contMDiff_thickenedRegionInv g)
  refine ⟨hp, (contMDiff_thickenedRegionMap g).comp (contMDiff_id.prodMk contMDiff_const),
    fun b => congrArg Prod.fst (leftInverse_thickenedRegionInv g _), fun b => ⟨⊤,
      { toFun := fun x => (⟨regionProj g x.1, trivial⟩, (thickenedRegionInv g x.1).2)
        invFun := fun y => ⟨thickenedRegionMap g ((y.1 : planarRegion g), y.2), trivial⟩
        left_inv := fun x => Subtype.ext (rightInverse_thickenedRegionInv g x.1)
        right_inv := fun y => Prod.ext
          (Subtype.ext (congrArg Prod.fst
            (leftInverse_thickenedRegionInv g ((y.1 : planarRegion g), y.2))))
          (congrArg Prod.snd (leftInverse_thickenedRegionInv g ((y.1 : planarRegion g), y.2)) :)
        contMDiff_toFun :=
          ((ContMDiff.subtypeVal_comp_iff (⊤ : TopologicalSpace.Opens (planarRegion g)) _).1
            (hp.comp contMDiff_subtype_val)).prodMk
            ((contMDiff_snd.comp (contMDiff_thickenedRegionInv g)).comp contMDiff_subtype_val)
        contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
          ((contMDiff_thickenedRegionMap g).comp
            ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd)) },
      trivial, fun x => rfl, fun y _ => ?_⟩⟩
  exact Prod.ext
    (Subtype.ext (congrArg Prod.fst
      (leftInverse_thickenedRegionInv g ((y : planarRegion g), middleHeight))))
    (congrArg Prod.snd (leftInverse_thickenedRegionInv g ((y : planarRegion g), middleHeight)) :)

/-- The projection is fibred by lines. -/
theorem isLineFibred_regionProj : IsLineFibred 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (regionProj g) :=
  (isIntervalBundleWithZeroSection_regionProj g).isLineFibred

variable {g} {G : ℝ × ℝ → ℝ × ℝ}

/-- The height of a flat coordinate, squeezed into the unit interval with slope two at zero. -/
def slabHeight (p : Space) : Space := !₂[p 0, p 1, (Real.sigmoid (8 * p 2) - 1 / 2) / 2]

lemma contDiff_slabHeight : ContDiff ℝ ∞ slabHeight := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [(EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff,
    (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff,
    (((contDiff_sigmoid.of_le le_top).comp
      (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff)).sub
        contDiff_const).div_const 2]

lemma injective_slabHeight : Injective slabHeight := fun p q h => by
  have h0 := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (fun v : Space => v 1) h
  have h2 := congrArg (fun v : Space => v 2) h
  simp [slabHeight] at h0 h1 h2
  ext i
  fin_cases i
  exacts [h0, h1, h2]

lemma fderiv_slabHeight (p v : Space) :
    fderiv ℝ slabHeight p v = !₂[v 0, v 1,
      4 * (Real.sigmoid (8 * p 2) * (1 - Real.sigmoid (8 * p 2))) * v 2] := by
  have hd := ((contDiff_slabHeight).differentiable (by simp) p).hasFDerivAt
  have hi : ∀ (i : Fin 3) (D : Space →L[ℝ] ℝ), HasFDerivAt (fun z => slabHeight z i) D p →
      fderiv ℝ slabHeight p v i = D v := fun i D hD =>
    congrArg (fun T : Space →L[ℝ] ℝ => T v)
      (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp p hd).unique hD)
  ext i
  fin_cases i
  · exact hi 0 _ (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt
  · exact hi 1 _ (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt
  · refine (hi 2 _ ((((Real.hasDerivAt_sigmoid (8 * p 2)).comp_hasFDerivAt p
      ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.const_mul 8)).sub_const
        (1 / 2)).mul_const 2⁻¹)).trans ?_
    simp
    ring

/-- The coordinates of space over a chart of the plane, squeezed into the middle slab. -/
lemma isPositiveEmbedding_slabMap_slabHeight (hG : ContDiff ℝ ∞ G) (hinj : Injective G)
    (hdet : ∀ x, 0 < (fderiv ℝ G x (1, 0)).1 * (fderiv ℝ G x (0, 1)).2 -
      (fderiv ℝ G x (0, 1)).1 * (fderiv ℝ G x (1, 0)).2) :
    IsPositiveEmbedding (standardOrientation 3) (slabMap G ∘ slabHeight) := by
  refine (isPositiveEmbedding_slabMap hG hinj hdet).comp_of_det_pos contDiff_slabHeight
    injective_slabHeight fun p => ?_
  refine lt_of_lt_of_eq ?_ (congrArg (fun N => Matrix.det (Matrix.of N)) (funext₂ fun i j =>
    congrArg (fun v : Space => v i) (fderiv_slabHeight p (EuclideanSpace.single j 1)))).symm
  rw [Matrix.det_fin_three]
  simp
  refine mul_pos ?_ ?_
  · exact Real.sigmoid_pos _
  · exact sub_pos.2 (Real.sigmoid_lt_one _)

lemma slabMap_slabHeight_mem (hreg : ∀ z, G z ∈ planarRegion g) (q : Space) :
    slabMap G (slabHeight q) ∈ standardHandlebodyUnion [g] := by
  refine mem_union_singleton.2 ⟨by simpa [slabHeight] using hreg (q 0, q 1), ?_⟩
  have := Real.sigmoid_pos (8 * q 2)
  have := Real.sigmoid_lt_one (8 * q 2)
  simp [slabHeight]
  constructor <;> linarith

/-- The coordinates of space over a chart of the plane inside the region. -/
def slabSpace (hreg : ∀ z, G z ∈ planarRegion g) (q : Space) : standardHandlebodyUnion [g] :=
  ⟨slabMap G (slabHeight q), slabMap_slabHeight_mem hreg q⟩

@[simp] lemma coe_slabSpace (hreg : ∀ z, G z ∈ planarRegion g) (q : Space) :
    (slabSpace hreg q : Space) = !₂[(G (q 0, q 1)).1, (G (q 0, q 1)).2,
      Real.sigmoid (8 * q 2)] := by
  ext i
  fin_cases i <;> simp [slabSpace, slabHeight]
  ring

variable (hG : ContDiff ℝ ∞ G) (hinj : Injective G)
  (hdet : ∀ x, 0 < (fderiv ℝ G x (1, 0)).1 * (fderiv ℝ G x (0, 1)).2 -
    (fderiv ℝ G x (0, 1)).1 * (fderiv ℝ G x (1, 0)).2)
  (hreg : ∀ z, G z ∈ planarRegion g)
include hG hinj hdet

lemma isPositiveEmbedding_slabSpace :
    IsPositiveEmbedding (standardHandlebodyOrientation [g]) (slabSpace hreg) := by
  have h := isPositiveEmbedding_slabMap_slabHeight hG hinj hdet
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (slabSpace hreg) :=
    fun p => (ContMDiffWithinAt.subtypeVal_comp_iff _ (slabSpace hreg) univ p).1 (h.2.1 p)
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hs
    (fun a b e => h.1.injective (congrArg Subtype.val e)) fun p => ?_
  exact PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
    (isOrientationPreserving_standardHandlebodyOrientation [g] _)
    (h.isOrientationPreserving p)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))

/-- The window of the handlebody over a positive chart of the plane inside the region. -/
def slabWindow :
    FibreWindow 𝓘(ℝ, ℝ × ℝ) (standardHandlebodyOrientation [g]) (regionProj g) where
  base z := ⟨G z, hreg z⟩
  space := slabSpace hreg
  isSurfaceWindow := by
    have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        fun z => (⟨G z, hreg z⟩ : planarRegion g) :=
      (ContMDiff.subtypeVal_comp_iff _ _).1 hG.contMDiff
    refine ⟨hs, fun a b e => hinj (congrArg Subtype.val e),
      fun z => ⟨BoundarylessManifold.isInteriorPoint, ?_⟩⟩
    have e := mfderiv_comp z
      (g := (Subtype.val : planarRegion g → ℝ × ℝ)) (f := fun z => (⟨G z, hreg z⟩ : planarRegion g))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    refine Injective.of_comp (f := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (Subtype.val : planarRegion g → ℝ × ℝ) ⟨G z, hreg z⟩) ?_
    intro a b hab
    have h2 : fderiv ℝ G z a = fderiv ℝ G z b := by
      rw [← mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun e a).trans (hab.trans (DFunLike.congr_fun e b).symm)
    have hlin : ∀ w : ℝ × ℝ, fderiv ℝ G z w =
        w.1 • fderiv ℝ G z (1, 0) + w.2 • fderiv ℝ G z (0, 1) := fun w => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [hlin a, hlin b] at h2
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    simp at h3 h4
    have hd := (hdet z).ne'
    refine Prod.ext (mul_right_cancel₀ hd ?_) (mul_right_cancel₀ hd ?_)
    · linear_combination (fderiv ℝ G z (0, 1)).2 * h3 - (fderiv ℝ G z (0, 1)).1 * h4
    · linear_combination (fderiv ℝ G z (1, 0)).1 * h4 - (fderiv ℝ G z (1, 0)).2 * h3
  isPositiveEmbedding := isPositiveEmbedding_slabSpace hG hinj hdet hreg
  proj_space q := Subtype.ext (by simp [planeProj])
  range_space := by
    ext x
    refine ⟨?_, fun ⟨z, hz⟩ => ?_⟩
    · rintro ⟨q, rfl⟩
      exact ⟨planeProj q, Subtype.ext (by simp [planeProj])⟩
    · obtain ⟨hh0, hh1⟩ := (mem_union_singleton.1 x.2).2
      obtain ⟨t, ht⟩ : x.1 2 ∈ range Real.sigmoid := Real.range_sigmoid ▸ ⟨hh0, hh1⟩
      have hz' := congrArg Subtype.val hz
      simp only [coe_regionProj] at hz'
      refine ⟨!₂[z.1, z.2, t / 8], Subtype.ext ?_⟩
      ext i
      fin_cases i <;> simp [hz', mul_div_cancel₀]
      exact ht

/-- In the window flat points are framed as in the coordinates of space. -/
theorem framed_image_slabWindow (T : Set (ℝ × ℝ)) :
    tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion [g] → Space) ''
        (framed (𝓡 3) (slabWindow hG hinj hdet hreg).space '' planarLift T) =
      framed (𝓡 3) (slabMap id) '' planarLift (G '' T) := by
  have hsp := (slabWindow hG hinj hdet hreg).isPositiveEmbedding.2.1
  rw [← framed_image_planarLift hG, image_image]
  refine image_congr fun q hq => ?_
  show tangentMap (𝓡 3) (𝓡 3) Subtype.val
    (tangentMap (𝓡 3) (𝓡 3) (slabWindow hG hinj hdet hreg).space ⟨q.1, q.2⟩) = _
  rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hsp.mdifferentiableAt (by simp)),
    show Subtype.val ∘ (slabWindow hG hinj hdet hreg).space = slabMap G ∘ slabHeight from rfl,
    tangentMap_comp_at _ ((contDiff_slabMap hG).contMDiff.mdifferentiableAt (n := ∞) (by simp))
      (contDiff_slabHeight.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
  refine congrArg (tangentMap (𝓡 3) (𝓡 3) (slabMap G)) (TotalSpace.ext ?_ (heq_of_eq ?_))
  · ext i
    fin_cases i <;> simp [tangentMap, slabHeight, hq.2.1]
  · refine (DFunLike.congr_fun (mfderiv_eq_fderiv) q.2).trans ((fderiv_slabHeight _ _).trans ?_)
    ext i
    fin_cases i <;> simp [hq.2.1]
    norm_num

end Canon.BHMVPlanar

end
