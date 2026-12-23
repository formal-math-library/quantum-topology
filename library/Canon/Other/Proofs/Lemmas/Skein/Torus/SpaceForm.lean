import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Torus.Independence
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Lemmas.Skein.TwistedCircle
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# The space form of the torus

A linear form on the skein module of space with value one on the empty link, read through the
standard torus in space, is a space form on the skein algebra of the torus: a longitude on top and
a meridian underneath bound discs that miss everything else, and the curve of slope `(1, -1)` is
a circle with one positive twist.
-/

noncomputable section

open Real Set Module
open scoped Manifold ContDiff

namespace Canon.Skein.Torus

open Closure

/-- The link in the thickened torus seen in space. -/
def inSpace (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  L.map contMDiff_spaceEmbedding spaceEmbedding_injective
    isOrientationPreserving_spaceEmbedding.injective_mfderiv

/-- A framed point of the thickened torus seen in space: the vertical vector is radial. -/
lemma tangentMap_spaceEmbedding_framedPoint (a : ℝ) (v : ℝ × ℝ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) spaceEmbedding (framedPoint a v z) =
      spaceFramedPoint (angleShell (v, z))
        (a • !₂[cos v.2 * cos v.1, cos v.2 * sin v.1, sin v.2]) := by
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show spaceEmbedding (angleCover (v, toHeight z)) = angleShell (v, z)
    rw [spaceEmbedding_angleCover, coe_toHeight hz]
  · show mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) spaceEmbedding (angleMap 1 v, toHeight z)
      ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), a) = _
    rw [← mfderiv_spaceEmbedding_vertical v (toHeight z)]
    refine Eq.trans (congrArg _ ?_) (ContinuousLinearMap.map_smul _ a _)
    exact Prod.ext (smul_zero a).symm (mul_one a).symm

/-- A point of the thickened torus in space lies at distance its height from the core circle. -/
lemma exists_spaceEmbedding_eq (q : Torus × openUnitInterval) :
    ∃ (θ : ℝ) (ρ : ℝ), 0 < ρ ∧ ρ = 2 + (q.2 : ℝ) * cos θ ∧
      spaceEmbedding q 0 ^ 2 + spaceEmbedding q 1 ^ 2 = ρ ^ 2 ∧
      spaceEmbedding q 2 = (q.2 : ℝ) * sin θ := by
  obtain ⟨z, h⟩ := q
  obtain ⟨v, rfl⟩ : ∃ v, angleMap 1 v = z := ⟨(Complex.arg z.1, Complex.arg z.2),
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  refine ⟨v.2, 2 + (h : ℝ) * cos v.2, ?_, rfl, ?_⟩
  · nlinarith [h.2.1, h.2.2, neg_one_le_cos v.2]
  · show spaceEmbedding (angleCover (v, h)) 0 ^ 2 + spaceEmbedding (angleCover (v, h)) 1 ^ 2 = _ ∧
      spaceEmbedding (angleCover (v, h)) 2 = _
    rw [spaceEmbedding_angleCover]
    simp [angleShell]
    linear_combination (2 + (h : ℝ) * cos v.2) ^ 2 * sin_sq_add_cos_sq v.1

/-- The link pushed into the lower half stays inside the torus of radius one half. -/
lemma bound_lower {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ (inSpace (L.map contMDiff_lower lower_injective injective_mfderiv_lower)).image) :
    p 0 ^ 2 + p 1 ^ 2 < (5 / 2) ^ 2 ∧ |p 2| < 1 / 2 := by
  rw [inSpace, FramedLink.image_map, FramedLink.image_map] at hp
  obtain ⟨_, ⟨q, -, rfl⟩, rfl⟩ := hp
  obtain ⟨θ, ρ, hρ, rfl, h1, h2⟩ := exists_spaceEmbedding_eq (lower q)
  have hr : ((lower q).2 : ℝ) < 1 / 2 := by
    show (q.2 : ℝ) / 2 < 1 / 2
    linarith [q.2.2.2]
  have h0 := (lower q).2.2.1
  refine ⟨h1 ▸ pow_lt_pow_left₀ ?_ hρ.le two_ne_zero, ?_⟩
  · nlinarith [cos_le_one θ]
  · rw [h2, abs_mul, abs_of_pos h0]
    nlinarith [abs_sin_le_one θ, abs_nonneg (sin θ)]

/-- The link pushed into the upper half stays outside the torus of radius one half. -/
lemma bound_upper {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ (inSpace (L.map contMDiff_raise raise_injective injective_mfderiv_raise)).image) :
    ∃ ρ : ℝ, 0 < ρ ∧ p 0 ^ 2 + p 1 ^ 2 = ρ ^ 2 ∧ 1 / 4 < (ρ - 2) ^ 2 + p 2 ^ 2 := by
  rw [inSpace, FramedLink.image_map, FramedLink.image_map] at hp
  obtain ⟨_, ⟨q, -, rfl⟩, rfl⟩ := hp
  obtain ⟨θ, ρ, hρ, rfl, h1, h2⟩ := exists_spaceEmbedding_eq (raise q)
  refine ⟨_, hρ, h1, ?_⟩
  have hr : 1 / 2 < ((raise q).2 : ℝ) := by
    show 1 / 2 < (1 + (q.2 : ℝ)) / 2
    linarith [q.2.2.1]
  rw [h2, show (2 + ((raise q).2 : ℝ) * cos θ - 2) ^ 2 + (((raise q).2 : ℝ) * sin θ) ^ 2 =
    ((raise q).2 : ℝ) ^ 2 by linear_combination ((raise q).2 : ℝ) ^ 2 * sin_sq_add_cos_sq θ]
  nlinarith

/-- A circle of radius `11 / 4` about the vertical axis with a framing turned from radial to
vertical. -/
lemma isSpaceKnot_hoop {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsSpaceKnot (fun t => !₂[11 / 4 * cn t, 11 / 4 * sn t, 2 * u])
      fun t => !₂[(1 - u) / 2 * cn t, (1 - u) / 2 * sn t, u] := by
  have := contDiff_sn; have := contDiff_cn
  refine ⟨contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop,
    contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop,
    fun t => ⟨by simp [sn_add_one, cn_add_one], by simp [sn_add_one, cn_add_one]⟩,
    fun s t e => ?_, fun t => ?_⟩
  · have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
    simp at e0 e1
    exact exists_eq_add_int e1 e0
  · have hd : HasDerivAt (fun t => !₂[11 / 4 * cn t, 11 / 4 * sn t, 2 * u])
        !₂[11 / 4 * -(2 * π * sn t), 11 / 4 * (2 * π * cn t), 0] t := by
      refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
        (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
      fin_cases i
      · exact ((hasDerivAt_cn t).const_mul _).hasFDerivAt.congr_fderiv (by ext; simp)
      · exact ((hasDerivAt_sn t).const_mul _).hasFDerivAt.congr_fderiv (by ext; simp)
      · exact (hasDerivAt_const t (2 * u)).hasFDerivAt.congr_fderiv (by ext; simp)
    rw [hd.deriv]
    have hsq := sn_sq_add_cn_sq t
    rcases hu.2.lt_or_eq with h | rfl
    · refine linearIndependent_pair_of_minor 0 1 ?_
      simp
      intro e
      have : 11 / 4 * π * (1 - u) = 0 := by
        linear_combination -e - 11 / 4 * π * (1 - u) * hsq
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (by positivity)
      · linarith
    · rcases eq_or_ne (sn t) 0 with hs | hs
      · refine linearIndependent_pair_of_minor 1 2 ?_
        have hc : cn t ≠ 0 := fun h => by rw [hs, h] at hsq; norm_num at hsq
        simp [hc, pi_ne_zero]
      · refine linearIndependent_pair_of_minor 0 2 ?_
        simp [hs, pi_ne_zero]

/-- The meridian circle shrunk while its framing turns from radial to the normal of its plane. -/
lemma isSpaceKnot_shrunkMeridian {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsSpaceKnot (fun t => !₂[2 + (1 / 4 - 3 / 16 * u) * cn t, 0, (1 / 4 - 3 / 16 * u) * sn t])
      fun t => !₂[(1 - u) / 2 * cn t, -(u / 8), (1 - u) / 2 * sn t] := by
  have := contDiff_sn; have := contDiff_cn
  have hr : 0 < 1 / 4 - 3 / 16 * u := by linarith [hu.2]
  refine ⟨contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop,
    contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop,
    fun t => ⟨by simp [sn_add_one, cn_add_one], by simp [sn_add_one, cn_add_one]⟩,
    fun s t e => ?_, fun t => ?_⟩
  · have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
    have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
    simp at e0 e2
    exact exists_eq_add_int (e2.resolve_right (by linarith)) (e0.resolve_right (by linarith))
  · have hd : HasDerivAt
        (fun t => !₂[2 + (1 / 4 - 3 / 16 * u) * cn t, 0, (1 / 4 - 3 / 16 * u) * sn t])
        !₂[(1 / 4 - 3 / 16 * u) * -(2 * π * sn t), 0,
          (1 / 4 - 3 / 16 * u) * (2 * π * cn t)] t := by
      refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
        (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
      fin_cases i
      · exact (((hasDerivAt_cn t).const_mul _).const_add 2).hasFDerivAt.congr_fderiv
          (by ext; simp)
      · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt.congr_fderiv (by ext; simp)
      · exact ((hasDerivAt_sn t).const_mul _).hasFDerivAt.congr_fderiv (by ext; simp)
    rw [hd.deriv]
    have hsq := sn_sq_add_cn_sq t
    rcases hu.2.lt_or_eq with h | rfl
    · refine linearIndependent_pair_of_minor 0 2 ?_
      simp
      intro e
      have : (1 / 4 - 3 / 16 * u) * π * (1 - u) = 0 := by
        linear_combination -e - (1 / 4 - 3 / 16 * u) * π * (1 - u) * hsq
      rcases mul_eq_zero.1 this with h' | h'
      · exact (mul_ne_zero hr.ne' pi_ne_zero) h'
      · linarith
    · rcases eq_or_ne (sn t) 0 with hs | hs
      · refine linearIndependent_pair_of_minor 1 2 ?_
        have hc : cn t ≠ 0 := fun h => by rw [hs, h] at hsq; norm_num at hsq
        simp [hc, pi_ne_zero]
        norm_num
      · refine linearIndependent_pair_of_minor 0 1 ?_
        simp [hs, pi_ne_zero]
        norm_num

/-- A local model carried by an affine map keeps a constant framing. -/
lemma localPiece_affineMap (c : EuclideanSpace ℝ (Fin 3))
    (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    localPiece (I := 𝓡 3) (fun p => c + L p) S =
      (fun p => spaceFramedPoint (c + L p) (L vertical)) '' (S ∩ modelBox) := by
  refine image_congr fun p _ => Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show differential (𝓡 3) (𝓡 3) (fun q => c + L q) p vertical = L vertical
  rw [differential_eq_fderiv, (L.hasFDerivAt.const_add c).fderiv]
  rfl

/-- A circle that is the image of the model circle under a positive affine map, framed by the
image of the vertical vector, is a trivial circle beside any link that misses the image of the
box. -/
lemma isTrivialCircleExtension_spaceKnot (c : EuclideanSpace ℝ (Fin 3))
    (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hdet : 0 < Matrix.det (Matrix.of fun i j => L (EuclideanSpace.single j 1) i))
    {p w : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsSpaceKnot p w)
    (hp : ∀ t, p t = c + L !₂[cn t / 2, sn t / 2, 0]) (hw : ∀ t, w t = L vertical)
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : ∀ q ∈ modelBox, c + L q ∉ K.image) (hd : Disjoint (spaceKnot h).image K.image) :
    IsTrivialCircleExtension (standardOrientation 3) K ((spaceKnot h).union K hd) := by
  refine ⟨fun q => c + L q, ⟨(L.toHomeomorph.trans (Homeomorph.addLeft c)).isOpenEmbedding,
    (contDiff_const.add L.contDiff).contMDiff, finrank_euclideanSpace_fin,
    isPositiveFrame_affine c L hdet _⟩, ?_, ?_⟩
  · refine disjoint_right.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hK q hq
  · rw [FramedLink.support_union, union_comm, localPiece_affineMap, support_spaceKnot]
    congr 1
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨!₂[cn t / 2, sn t / 2, 0], ⟨⟨?_, by simp⟩, fun i => ?_⟩, ?_⟩
      · simp
        linear_combination (1 / 4 : ℝ) * sn_sq_add_cn_sq t
      · have h1 : |cn t| ≤ 1 := abs_cos_le_one _
        have h2 : |sn t| ≤ 1 := abs_sin_le_one _
        fin_cases i <;> simp [abs_div] <;> linarith
      · show spaceFramedPoint _ (L vertical) = spaceFramedPoint (p t) (w t)
        rw [hp, hw]
    · rintro ⟨q, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      obtain ⟨t, hs, hc⟩ := exists_sn_cn (S := 2 * q 1) (C := 2 * q 0)
        (by linear_combination 4 * h1)
      refine ⟨t, ?_⟩
      show spaceFramedPoint (p t) (w t) = spaceFramedPoint _ (L vertical)
      rw [hp, hw, show !₂[cn t / 2, sn t / 2, 0] = q from by
        ext i; fin_cases i <;> simp [hs, hc, h2]]

/-- The affine map around the hoop. -/
def hoopMap : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[11 / 2 * p 0, 11 / 2 * p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun p => !₂[2 / 11 * p 0, 2 / 11 * p 1, p 2]
      left_inv := fun p => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> simp <;> ring }

/-- The formula of the map around the hoop. -/
lemma hoopMap_apply (p : EuclideanSpace ℝ (Fin 3)) :
    hoopMap p = !₂[11 / 2 * p 0, 11 / 2 * p 1, p 2] := rfl

/-- The affine map around the small meridian. -/
def smallMap : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 0 / 8, -(p 2 / 8), p 1 / 8]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun p => !₂[8 * p 0, 8 * p 2, -(8 * p 1)]
      left_inv := fun p => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> simp; ring }

/-- The formula of the map around the small meridian. -/
lemma smallMap_apply (p : EuclideanSpace ℝ (Fin 3)) :
    smallMap p = !₂[p 0 / 8, -(p 2 / 8), p 1 / 8] := rfl

variable {R : Type*} [CommRing R] (A : Rˣ)


/-- A link in the thickened torus pushed into one half has in space the class of the link. -/
lemma mk_inSpace_lower (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    SkeinModule.mk (standardOrientation 3) R A
        (inSpace (L.map contMDiff_lower lower_injective injective_mfderiv_lower)) =
          SkeinModule.mk (standardOrientation 3) R A (inSpace L) ∧
      SkeinModule.mk (standardOrientation 3) R A
        (inSpace (L.map contMDiff_raise raise_injective injective_mfderiv_raise)) =
          SkeinModule.mk (standardOrientation 3) R A (inSpace L) := by
  constructor <;>
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.IsIsotopic.map ?_ _ _ _)
  · refine .trans _ ((FramedLink.emptyLink _ _).stack L) _
      (FramedLink.isIsotopic_of_support_eq ?_) L.empty_stack
    rw [FramedLink.stack, FramedLink.support_union, FramedLink.support_map,
      FramedLink.support_map]
    simp [FramedLink.support, FramedLink.emptyLink]
  · refine .trans _ (L.stack (FramedLink.emptyLink _ _)) _
      (FramedLink.isIsotopic_of_support_eq ?_) L.stack_empty
    rw [FramedLink.stack, FramedLink.support_union, FramedLink.support_map,
      FramedLink.support_map]
    simp [FramedLink.support, FramedLink.emptyLink]

/-- A longitude stacked above a link multiplies its class in space by the value of a circle. -/
theorem mk_inSpace_longitude_stack
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    SkeinModule.mk (standardOrientation 3) R A
        (inSpace ((curve 1 1 0 isCoprime_one_left).flatLift.stack L)) =
      Vacuum.circleValue A • SkeinModule.mk (standardOrientation 3) R A (inSpace L) := by
  set K := inSpace (L.map contMDiff_lower lower_injective injective_mfderiv_lower) with hK
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, (!₂[11 / 4 * cn t, 11 / 4 * sn t, 2 * u] :
      EuclideanSpace ℝ (Fin 3)) ∉ K.image := fun u _ t h => by
    have := (bound_lower h).1
    simp at this
    nlinarith [sn_sq_add_cn_sq t]
  have hd : ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
      Disjoint (spaceKnot (isSpaceKnot_hoop hu)).image K.image := fun u hu => by
    rw [image_spaceKnot, disjoint_left]
    rintro _ ⟨t, rfl⟩
    exact hne u hu t
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hstart : (inSpace ((curve 1 1 0 isCoprime_one_left).flatLift.stack L)).IsIsotopic
      ((spaceKnot (isSpaceKnot_hoop h0)).union K (hd 0 h0)) := by
    refine FramedLink.isIsotopic_of_support_eq ?_
    rw [FramedLink.support_union, support_spaceKnot, hK, inSpace, inSpace, FramedLink.support_map,
      FramedLink.support_map, FramedLink.stack, FramedLink.support_union, image_union,
      flatLift_curve, FramedLink.support_map _ contMDiff_raise, support_angleLink, iUnion_fin_one,
      ← range_comp, ← range_comp]
    refine congrArg (fun f => range f ∪ _) (funext fun t => ?_)
    simp only [Function.comp_apply]
    rw [raise_eq_vmap, tangentMap_vmap_framedPoint _ _ _ (by norm_num),
      tangentMap_spaceEmbedding_framedPoint _ _ (by norm_num [upperHalf])]
    congr 1 <;> ext i <;> fin_cases i <;> simp [angleShell, upperHalf, cn, sn] <;> ring_nf
  have hext : IsTrivialCircleExtension (standardOrientation 3) K
      ((spaceKnot (isSpaceKnot_hoop h1)).union K (hd 1 h1)) := by
    refine isTrivialCircleExtension_spaceKnot !₂[0, 0, 2] hoopMap ?_ _ (fun t => ?_) (fun t => ?_)
      (fun q hq h => ?_) _
    · simp [Matrix.det_fin_three, hoopMap_apply]
    · ext i; fin_cases i <;> simp [hoopMap_apply] <;> ring
    · ext i; fin_cases i <;> simp [hoopMap_apply, vertical]
    · have := abs_lt.1 (bound_lower h).2
      have := abs_lt.1 (hq 2)
      simp [hoopMap_apply] at *
      linarith
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hstart,
    SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_spaceKnot_union
      (fun x => !₂[11 / 4 * cn x.2, 11 / 4 * sn x.2, 2 * x.1])
      (fun x => !₂[(1 - x.1) / 2 * cn x.2, (1 - x.1) / 2 * sn x.2, x.1])
      ?_ ?_ (fun u hu => isSpaceKnot_hoop hu) hne (fun t => ⟨rfl, rfl⟩) (fun t => ⟨rfl, rfl⟩)
      (hd 0 h0) (hd 1 h1)),
    SkeinModule.mk_trivialCircleExtension hext, (mk_inSpace_lower A L).1]
  · rfl
  all_goals
    have := contDiff_sn; have := contDiff_cn
    exact contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop

/-- A meridian stacked below a link multiplies its class in space by the value of a circle. -/
theorem mk_inSpace_stack_meridian
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    SkeinModule.mk (standardOrientation 3) R A
        (inSpace (L.stack (curve 1 0 1 isCoprime_one_right).flatLift)) =
      Vacuum.circleValue A • SkeinModule.mk (standardOrientation 3) R A (inSpace L) := by
  set K := inSpace (L.map contMDiff_raise raise_injective injective_mfderiv_raise) with hK
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (!₂[2 + (1 / 4 - 3 / 16 * u) * cn t, 0, (1 / 4 - 3 / 16 * u) * sn t] :
        EuclideanSpace ℝ (Fin 3)) ∉ K.image := fun u hu t h => by
    obtain ⟨ρ, hρ, hρ2, hlt⟩ := bound_upper h
    simp at hρ2 hlt
    norm_num at hρ2 hlt
    have hc : |cn t| ≤ 1 := abs_cos_le_one _
    have hpos : 0 < 2 + (1 / 4 - 3 / 16 * u) * cn t := by
      nlinarith [hu.1, hu.2, abs_le.1 hc]
    have : ρ = 2 + (1 / 4 - 3 / 16 * u) * cn t :=
      (pow_left_inj₀ hρ.le hpos.le two_ne_zero).1 hρ2.symm
    rw [this, show (2 + (1 / 4 - 3 / 16 * u) * cn t - 2) ^ 2 + ((1 / 4 - 3 / 16 * u) * sn t) ^ 2 =
      (1 / 4 - 3 / 16 * u) ^ 2 by
        linear_combination (1 / 4 - 3 / 16 * u) ^ 2 * sn_sq_add_cn_sq t] at hlt
    nlinarith [hu.1, hu.2]
  have hd : ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
      Disjoint (spaceKnot (isSpaceKnot_shrunkMeridian hu)).image K.image := fun u hu => by
    rw [image_spaceKnot, disjoint_left]
    rintro _ ⟨t, rfl⟩
    exact hne u hu t
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hstart : (inSpace (L.stack (curve 1 0 1 isCoprime_one_right).flatLift)).IsIsotopic
      ((spaceKnot (isSpaceKnot_shrunkMeridian h0)).union K (hd 0 h0)) := by
    refine FramedLink.isIsotopic_of_support_eq ?_
    rw [FramedLink.support_union, support_spaceKnot, hK, inSpace, inSpace, FramedLink.support_map,
      FramedLink.support_map, FramedLink.stack, FramedLink.support_union, image_union,
      flatLift_curve, FramedLink.support_map _ contMDiff_lower, support_angleLink, iUnion_fin_one,
      ← range_comp, ← range_comp, union_comm]
    refine congrArg (fun f => range f ∪ _) (funext fun t => ?_)
    simp only [Function.comp_apply]
    rw [lower_eq_vmap, tangentMap_vmap_framedPoint _ _ _ (by norm_num),
      tangentMap_spaceEmbedding_framedPoint _ _ (by norm_num [lowerHalf])]
    congr 1 <;> ext i <;> fin_cases i <;> simp [angleShell, lowerHalf, cn, sn] <;> ring_nf
  have hext : IsTrivialCircleExtension (standardOrientation 3) K
      ((spaceKnot (isSpaceKnot_shrunkMeridian h1)).union K (hd 1 h1)) := by
    refine isTrivialCircleExtension_spaceKnot !₂[2, 0, 0] smallMap ?_ _ (fun t => ?_) (fun t => ?_)
      (fun q hq h => ?_) _
    · simp [Matrix.det_fin_three, smallMap_apply]
    · ext i; fin_cases i <;> simp [smallMap_apply] <;> ring
    · ext i; fin_cases i <;> simp [smallMap_apply, vertical]
    · obtain ⟨ρ, hρ, hρ2, hlt⟩ := bound_upper h
      simp [smallMap_apply] at hρ2 hlt
      obtain ⟨a0, a0'⟩ := abs_lt.1 (hq 0)
      obtain ⟨a1, a1'⟩ := abs_lt.1 (hq 1)
      obtain ⟨a2, a2'⟩ := abs_lt.1 (hq 2)
      have hlo : 15 / 8 ≤ ρ := by nlinarith [sq_nonneg (q 2 / 8)]
      have hhi : ρ ≤ 43 / 20 := by nlinarith
      nlinarith
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hstart,
    SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_spaceKnot_union
      (fun x => !₂[2 + (1 / 4 - 3 / 16 * x.1) * cn x.2, 0, (1 / 4 - 3 / 16 * x.1) * sn x.2])
      (fun x => !₂[(1 - x.1) / 2 * cn x.2, -(x.1 / 8), (1 - x.1) / 2 * sn x.2])
      ?_ ?_ (fun u hu => isSpaceKnot_shrunkMeridian hu) hne (fun t => ⟨rfl, rfl⟩)
      (fun t => ⟨rfl, rfl⟩) (hd 0 h0) (hd 1 h1)),
    SkeinModule.mk_trivialCircleExtension hext, (mk_inSpace_lower A L).2]
  · rfl
  all_goals
    have := contDiff_sn; have := contDiff_cn
    exact contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop

/-- The antidiagonal curve on the torus of radius `r`, framed by the normal of the torus. -/
lemma isSpaceKnot_antidiagonal {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    IsSpaceKnot (fun t => !₂[(2 + r * cn t) * cn t, (2 + r * cn t) * sn t, -(r * sn t)])
      twistedCircleFrame := by
  have := contDiff_sn; have := contDiff_cn
  have hpos : ∀ t, 0 < 2 + r * cn t := fun t => by
    have : |cn t| ≤ 1 := abs_cos_le_one _
    nlinarith [abs_le.1 this]
  refine ⟨contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop,
    isSpaceKnot_twistedCircle.smooth_framing,
    fun t => ⟨by simp [sn_add_one, cn_add_one],
      (isSpaceKnot_twistedCircle.periodic t).2⟩, fun s t e => ?_, fun t => ?_⟩
  · have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
    simp at e0 e1
    have hsq : (2 + r * cn s) ^ 2 = (2 + r * cn t) ^ 2 := by
      linear_combination ((2 + r * cn s) * cn s + (2 + r * cn t) * cn t) * e0 +
        ((2 + r * cn s) * sn s + (2 + r * cn t) * sn t) * e1 -
        (2 + r * cn s) ^ 2 * sn_sq_add_cn_sq s + (2 + r * cn t) ^ 2 * sn_sq_add_cn_sq t
    have he := (pow_left_inj₀ (hpos s).le (hpos t).le two_ne_zero).1 hsq
    rw [he] at e0 e1
    exact exists_eq_add_int (mul_left_cancel₀ (hpos t).ne' e1) (mul_left_cancel₀ (hpos t).ne' e0)
  · have hρ := ((hasDerivAt_cn t).const_mul r).const_add 2
    have hd : HasDerivAt (fun t => !₂[(2 + r * cn t) * cn t, (2 + r * cn t) * sn t, -(r * sn t)])
        !₂[r * -(2 * π * sn t) * cn t + (2 + r * cn t) * -(2 * π * sn t),
          r * -(2 * π * sn t) * sn t + (2 + r * cn t) * (2 * π * cn t),
          -(r * (2 * π * cn t))] t := by
      refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
        (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
      fin_cases i
      · exact (hρ.mul (hasDerivAt_cn t)).hasFDerivAt.congr_fderiv (by ext; simp)
      · exact (hρ.mul (hasDerivAt_sn t)).hasFDerivAt.congr_fderiv (by ext; simp)
      · exact ((hasDerivAt_sn t).const_mul r).neg.hasFDerivAt.congr_fderiv (by ext; simp)
    rw [hd.deriv]
    have hsq := sn_sq_add_cn_sq t
    by_cases hc : cn t = 0
    · rw [hc] at hsq
      refine linearIndependent_pair_of_minor 0 2 ?_
      have hs : sn t ≠ 0 := fun h => by rw [h] at hsq; norm_num at hsq
      simp [twistedCircleFrame, hc, hs, pi_ne_zero]
    · refine linearIndependent_pair_of_minor 0 1 ?_
      simp [twistedCircleFrame]
      intro e
      have : (2 * π * cn t) * (2 + r * cn t) = 0 := by
        linear_combination -e - (2 * π * cn t) * (2 + r * cn t) * hsq
      rcases mul_eq_zero.1 this with h' | h'
      · exact hc ((mul_eq_zero.1 h').resolve_left (by positivity))
      · exact (hpos t).ne' h'

/-- The antidiagonal curve has in space the class of the circle with one positive twist. -/
theorem mk_inSpace_antidiagonal (h : IsCoprime (1 : ℤ) (-1)) :
    SkeinModule.mk (standardOrientation 3) R A (inSpace (curve 1 1 (-1) h).flatLift) =
      (-((A : R) ^ 3) * Vacuum.circleValue A) •
        SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink _ _) := by
  have hr : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hs : (inSpace (curve 1 1 (-1) h).flatLift).IsIsotopic
      (spaceKnot (isSpaceKnot_antidiagonal hr.1 hr.2)) := by
    refine FramedLink.isIsotopic_of_support_eq ?_
    rw [inSpace, FramedLink.support_map, support_spaceKnot, flatLift_curve, support_angleLink,
      iUnion_fin_one, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    rw [Function.comp_apply, tangentMap_spaceEmbedding_framedPoint _ _ (by norm_num)]
    congr 1 <;> ext i <;> fin_cases i <;>
      simp [angleShell, twistedCircleFrame, cn, sn, mul_comm, mul_left_comm, sin_neg, cos_neg]
  have hm : (spaceKnot (isSpaceKnot_antidiagonal hr.1 hr.2)).IsIsotopic
      (spaceKnot isSpaceKnot_twistedCircle) := by
    refine isIsotopic_spaceKnot
      (fun x => !₂[(2 + (1 - x.1) / 2 * cn x.2) * cn x.2, (2 + (1 - x.1) / 2 * cn x.2) * sn x.2,
        -((1 - x.1) / 2 * sn x.2)]) (fun x => twistedCircleFrame x.2) ?_ ?_
      (fun u hu => isSpaceKnot_antidiagonal (r := (1 - u) / 2) (by linarith [hu.2])
        (by linarith [hu.1]))
      (fun t => ⟨by ext i; fin_cases i <;> simp, rfl⟩)
      fun t => ⟨by ext i; fin_cases i <;> simp [twistedCirclePoint], rfl⟩
    · have := contDiff_sn; have := contDiff_cn
      exact contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
    · exact isSpaceKnot_twistedCircle.smooth_framing.comp contDiff_snd
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hs, SkeinModule.mk_eq_mk_of_isIsotopic hm,
    mk_twistedCircle, Vacuum.circleValue]
  congr 1
  ring

variable {A}

/-- A linear form on the skein module of space read through the standard torus. -/
def torusFormOfSpace (ε : SkeinModule (standardOrientation 3) R A →ₗ[R] R) :
    SkeinAlgebra orientation R A →ₗ[R] R :=
  ε ∘ₗ SkeinModule.map R A contMDiff_spaceEmbedding spaceEmbedding_injective
    isOrientationPreserving_spaceEmbedding

/-- The form on a link is the form of its picture in space. -/
lemma torusFormOfSpace_mk (ε : SkeinModule (standardOrientation 3) R A →ₗ[R] R)
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    torusFormOfSpace ε (SkeinAlgebra.mk orientation R A L) =
      ε (SkeinModule.mk (standardOrientation 3) R A (inSpace L)) :=
  congrArg ε (SkeinModule.map_mk ..)

/-- A form on the skein module of space with value one on the empty link gives a space form. -/
theorem isSpaceForm_torusFormOfSpace (ε : SkeinModule (standardOrientation 3) R A →ₗ[R] R)
    (hε : ε (SkeinModule.mk (standardOrientation 3) R A (FramedLink.emptyLink _ _)) = 1) :
    IsSpaceForm (torusFormOfSpace ε) := by
  have hone : torusFormOfSpace ε 1 = 1 := by
    rw [SkeinAlgebra.one_eq_mk, torusFormOfSpace_mk, ← hε]
    exact congrArg ε (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => i.elim0))
  have hl : ∀ x, torusFormOfSpace ε (threaded A 1 0 * x) =
      Vacuum.circleValue A * torusFormOfSpace ε x := by
    intro x
    rw [threaded_of_isCoprime A 1 0 isCoprime_one_left]
    induction x using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
    | hmk r L =>
      rw [mul_smul_comm, SkeinAlgebra.mk_mul_mk, map_smul, map_smul, torusFormOfSpace_mk,
        torusFormOfSpace_mk, mk_inSpace_longitude_stack, map_smul]
      simp only [smul_eq_mul]
      ring
  have hm : ∀ x, torusFormOfSpace ε (x * threaded A 0 1) =
      Vacuum.circleValue A * torusFormOfSpace ε x := by
    intro x
    rw [threaded_of_isCoprime A 0 1 isCoprime_one_right]
    induction x using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, mul_add]
    | hmk r L =>
      rw [smul_mul_assoc, SkeinAlgebra.mk_mul_mk, map_smul, map_smul, torusFormOfSpace_mk,
        torusFormOfSpace_mk, mk_inSpace_stack_meridian, map_smul]
      simp only [smul_eq_mul]
      ring
  have hcop : IsCoprime (1 : ℤ) (-1) := isCoprime_one_left
  have hd : torusFormOfSpace ε (threaded A 1 (-1)) =
      -((A : R) ^ 3) * Vacuum.circleValue A := by
    rw [threaded_of_isCoprime A 1 (-1) hcop, torusFormOfSpace_mk, mk_inSpace_antidiagonal,
      map_smul, hε, smul_eq_mul, mul_one]
  refine ⟨hone, hl, hm, ?_⟩
  have h := congrArg (torusFormOfSpace ε) (threaded_mul_threaded_pair A (1, 0) (0, 1))
  have h01 : torusFormOfSpace ε (threaded A 0 1) = Vacuum.circleValue A := by
    simpa [hone] using hm 1
  simp only [map_add, map_smul, Prod.mk_add_mk, Prod.mk_sub_mk, one_mul, zero_mul, sub_zero,
    zpow_one, zero_add, add_zero, zero_sub, zpow_neg_one, smul_eq_mul] at h
  rw [hl, h01, hd, Vacuum.circleValue] at h
  rw [Vacuum.circleValue]
  linear_combination (-(↑A⁻¹ : R)) * h -
    (torusFormOfSpace ε (threaded A 1 1) + (↑A⁻¹ : R) * (A : R) ^ 4 +
      (↑A⁻¹ : R) ^ 3 * (A : R) ^ 2) * A.inv_mul

end Canon.Skein.Torus

end
