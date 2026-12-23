import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Lemmas.Skein.Torus.OneCrossing
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# The longitude times the meridian in the punctured torus

The crossing of the longitude and the meridian, the window around it and the zigzags around the
two diagonals all avoid the puncture. Pushing the zigzags onto the diagonals through `(1, -1)`
avoids it too, so `x₁ x₂ = A x₃ + A⁻¹ z` holds in the skein algebra of the punctured torus, where
`z` is the curve of slope `(1, -1)` through that point.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus

/-- The model with corners of the thickened torus. -/
abbrev torusModel := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)

/-- The thickened punctured torus in the thickened torus. -/
def puncturedInclusion : punctured × openUnitInterval → Torus × openUnitInterval :=
  Prod.map Subtype.val id

lemma contMDiff_puncturedInclusion : ContMDiff torusModel torusModel ∞ puncturedInclusion :=
  contMDiff_thicken contMDiff_subtype_val

lemma puncturedInclusion_injective : Function.Injective puncturedInclusion :=
  Subtype.val_injective.prodMap Function.injective_id

lemma isOrientationPreserving_puncturedInclusion :
    IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (thickeningOrientation orientation) puncturedInclusion :=
  isOrientationPreserving_thicken contMDiff_subtype_val
    (orientation.isOrientationPreserving_comap _ _ _)

lemma injective_tangentMap_puncturedInclusion :
    Function.Injective (tangentMap torusModel torusModel puncturedInclusion) :=
  injective_tangentMap puncturedInclusion_injective
    isOrientationPreserving_puncturedInclusion.injective_mfderiv

lemma angleMap_mem_punctured {v : ℝ × ℝ}
    (h : ∀ m n : ℤ, v.1 = π + m * (2 * π) → v.2 ≠ π + n * (2 * π)) :
    angleMap 1 v ∈ punctured := fun he => by
  rw [show puncture = angleMap 1 ((π, π) : ℝ × ℝ) by simp [puncture, angleMap]] at he
  obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 he
  exact h m n hm hn

lemma pi_add_mul_two_pi_ne_zero (m : ℤ) : π + m * (2 * π) ≠ 0 := fun h => by
  have h2 : ((2 * m + 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h3
    omega
  · exact pi_ne_zero h3

lemma angleMap_zero_mem_punctured : angleMap 1 (0 : ℝ × ℝ) ∈ punctured :=
  angleMap_mem_punctured fun m _ hm => absurd hm.symm (pi_add_mul_two_pi_ne_zero m)

/-- The point of the punctured torus of angles `v`, with the origin for the puncture. -/
def toPunctured (v : ℝ × ℝ) : punctured :=
  open Classical in
  if h : angleMap 1 v ∈ punctured then ⟨_, h⟩ else ⟨_, angleMap_zero_mem_punctured⟩

lemma coe_toPunctured {v : ℝ × ℝ} (h : angleMap 1 v ∈ punctured) :
    (toPunctured v : Torus) = angleMap 1 v := by
  rw [toPunctured, dif_pos h]

lemma contMDiff_toPunctured {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {v : N → ℝ × ℝ} (hv : ContMDiff J 𝓘(ℝ, ℝ × ℝ) ∞ v)
    (hmem : ∀ p, angleMap 1 (v p) ∈ punctured) :
    ContMDiff J ((𝓡 1).prod (𝓡 1)) ∞ fun p => toPunctured (v p) := by
  rw [← ContMDiff.subtypeVal_comp_iff, show Subtype.val ∘ (fun p => toPunctured (v p)) =
    angleMap 1 ∘ v from funext fun p => coe_toPunctured (hmem p)]
  exact (contMDiff_angleMap 1).comp hv

/-- The point of the thickened punctured torus of angle coordinates `v` and height `z`, framed by
the vertical vector `c`. -/
def puncturedPoint (c : ℝ) (v : ℝ × ℝ) (z : ℝ) :
    TangentBundle torusModel (punctured × openUnitInterval) :=
  (equivTangentBundleProd ((𝓡 1).prod (𝓡 1)) punctured 𝓘(ℝ) openUnitInterval).symm
    (⟨toPunctured v, 0⟩, ⟨toHeight z, c⟩)

lemma contMDiff_puncturedPoint {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {c : N → ℝ} {v : N → ℝ × ℝ} {z : N → ℝ} (hc : ContMDiff J 𝓘(ℝ) ∞ c)
    (hv : ContMDiff J 𝓘(ℝ, ℝ × ℝ) ∞ v) (hmem : ∀ p, angleMap 1 (v p) ∈ punctured)
    (hz : ContMDiff J 𝓘(ℝ) ∞ z) (hzm : ∀ p, z p ∈ Ioo (0 : ℝ) 1) :
    ContMDiff J torusModel.tangent ∞ fun p => puncturedPoint (c p) (v p) (z p) :=
  contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace ((𝓡 1).prod (𝓡 1)) : punctured → Type _)).comp
      (contMDiff_toPunctured hv hmem)).prodMk
      fun p => (contMDiff_equivTangentBundleProd.comp (contMDiff_framedPoint hc hv hz hzm) p).snd)

lemma tangentMap_puncturedPoint (c : ℝ) {v : ℝ × ℝ} (z : ℝ)
    (h : angleMap 1 v ∈ punctured) :
    tangentMap torusModel torusModel puncturedInclusion (puncturedPoint c v z) =
      framedPoint c v z := by
  simp only [tangentMap, puncturedPoint, framedPoint, equivTangentBundleProd]
  refine Bundle.TotalSpace.ext (Prod.ext (coe_toPunctured h) rfl) (heq_of_eq ?_)
  rw [puncturedInclusion, mfderiv_prodMap ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
    (by simp)) mdifferentiableAt_id, mfderiv_id]
  show (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (Subtype.val : punctured → Torus)
    (toPunctured v) 0, c) = ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), c)
  exact Prod.ext (map_zero _) rfl

lemma isFramedLinkBand_puncturedPoint {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : IsAngleLink V Z) (hp : ∀ i t, angleMap 1 (V i t) ∈ punctured) :
    IsFramedLinkBand fun i t => puncturedPoint c (V i t) (Z i t) := by
  refine .of_map (fun i => contMDiff_puncturedPoint contMDiff_const (h.smooth i).contMDiff (hp i)
    (h.smooth_height i).contMDiff (h.height_mem i)) contMDiff_puncturedInclusion
    puncturedInclusion_injective isOrientationPreserving_puncturedInclusion.injective_mfderiv ?_
  simp only [fun i t => tangentMap_puncturedPoint c (Z i t) (hp i t)]
  exact h.isFramedLinkBand hc

/-- The link of the thickened punctured torus with the given angles and heights, framed by the
vertical vector `c`. -/
def puncturedLink {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} (c : ℝ) (hc : c ≠ 0)
    (h : IsAngleLink V Z) (hp : ∀ i t, angleMap 1 (V i t) ∈ punctured) :
    FramedLink torusModel (punctured × openUnitInterval) :=
  ⟨n, fun i t => puncturedPoint c (V i t) (Z i t), isFramedLinkBand_puncturedPoint hc h hp⟩

lemma image_support_puncturedLink {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : IsAngleLink V Z) (hp : ∀ i t, angleMap 1 (V i t) ∈ punctured) :
    tangentMap torusModel torusModel puncturedInclusion '' (puncturedLink c hc h hp).support =
      (angleLink c hc h).support := by
  simp only [FramedLink.support, image_iUnion, ← range_comp]
  refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
  exact tangentMap_puncturedPoint c (Z i t) (hp i t)

/-- A smooth family of coordinates avoiding the puncture, valid for parameters in `[0, 1]`, joins
any links that lie over its two ends by an isotopy in the punctured torus. -/
lemma isIsotopic_of_family {n : ℕ}
    {L L' : FramedLink torusModel (punctured × openUnitInterval)} (C : ℝ → ℝ)
    (W : Fin n → ℝ × ℝ → ℝ × ℝ) (Y : Fin n → ℝ × ℝ → ℝ) (hC : ContDiff ℝ ∞ C)
    (hW : ∀ i, ContDiff ℝ ∞ (W i)) (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hC0 : ∀ u ∈ Icc (0 : ℝ) 1, C u ≠ 0)
    (hlink : ∀ u ∈ Icc (0 : ℝ) 1, IsAngleLink (fun i t => W i (u, t)) fun i t => Y i (u, t))
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, angleMap 1 (W i (u, t)) ∈ punctured)
    (start : tangentMap torusModel torusModel puncturedInclusion '' L.support =
      (angleLink (C 0) (hC0 0 (by simp)) (hlink 0 (by simp))).support)
    (finish : tangentMap torusModel torusModel puncturedInclusion '' L'.support =
      (angleLink (C 1) (hC0 1 (by simp)) (hlink 1 (by simp))).support) :
    L.IsIsotopic L' := by
  let a : ℝ → ℝ := Real.smoothTransition
  have ha : ∀ s, a s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let P : ∀ u ∈ Icc (0 : ℝ) 1, FramedLink torusModel (punctured × openUnitInterval) := fun u hu =>
    puncturedLink (C u) (hC0 u hu) (hlink u hu) (hmem u hu)
  have hend : ∀ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
      (K : FramedLink torusModel (punctured × openUnitInterval)),
      tangentMap torusModel torusModel puncturedInclusion '' K.support =
        (angleLink (C u) (hC0 u hu) (hlink u hu)).support → K.IsIsotopic (P u hu) := fun u hu K h =>
    FramedLink.isIsotopic_of_support_eq (injective_tangentMap_puncturedInclusion.image_injective
      (h.trans (image_support_puncturedLink _ _ _).symm))
  refine .trans _ _ _ (hend 0 (by simp) L start) (.trans _ _ _ ?_
    (.symm _ _ (hend 1 (by simp) L' finish)))
  have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) torusModel.tangent ∞ fun p : ℝ × ℝ =>
      puncturedPoint (C (a p.1)) (W i (a p.1, p.2)) (Y i (a p.1, p.2)) := fun i => by
    have ha' : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact contMDiff_puncturedPoint (hC.comp ha').contMDiff
      ((hW i).comp (ha'.prodMk contDiff_snd)).contMDiff (fun p => hmem _ (ha p.1) i p.2)
      ((hY i).comp (ha'.prodMk contDiff_snd)).contMDiff
      fun p => (hlink _ (ha p.1)).height_mem i p.2
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, _, hs, fun s => isFramedLinkBand_puncturedPoint
    (hC0 _ (ha s)) (hlink _ (ha s)) (hmem _ (ha s)), fun i t => ?_, fun i t => ?_⟩
  · simp [a, P, puncturedLink]
  · simp [a, P, puncturedLink]
    rfl

lemma image_support_stack {L K : FramedLink torusModel (punctured × openUnitInterval)}
    {L' K' : FramedLink torusModel (Torus × openUnitInterval)}
    (hL : tangentMap torusModel torusModel puncturedInclusion '' L.support = L'.support)
    (hK : tangentMap torusModel torusModel puncturedInclusion '' K.support = K'.support) :
    tangentMap torusModel torusModel puncturedInclusion '' (L.stack K).support =
      (L'.stack K').support := by
  have hd : MDifferentiable torusModel torusModel puncturedInclusion :=
    contMDiff_puncturedInclusion.mdifferentiable (by simp)
  simp only [FramedLink.stack, FramedLink.support_union, FramedLink.support_map, image_union,
    image_image, ← hL, ← hK]
  congr 1 <;> refine image_congr fun p _ => ?_
  · exact (tangentMap_comp_at p (hd _) (contMDiff_raise.mdifferentiable (by simp) _)).symm.trans
      (tangentMap_comp_at p (contMDiff_raise.mdifferentiable (by simp) _) (hd _))
  · exact (tangentMap_comp_at p (hd _) (contMDiff_lower.mdifferentiable (by simp) _)).symm.trans
      (tangentMap_comp_at p (contMDiff_lower.mdifferentiable (by simp) _) (hd _))

lemma image_support_flatLift (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus)
    (h : ∀ t, γ t ≠ puncture) :
    tangentMap torusModel torusModel puncturedInclusion ''
        (restrictToPunctured γ h).flatLift.support = γ.flatLift.support := by
  simp only [FramedLink.support, image_iUnion, ← range_comp]
  refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
  show tangentMap torusModel torusModel puncturedInclusion ((restrictToPunctured γ h).flatBand t) =
    γ.flatBand t
  simp only [tangentMap, SimpleClosedCurve.flatBand, equivTangentBundleProd]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  rw [puncturedInclusion, mfderiv_prodMap ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
    (by simp)) mdifferentiableAt_id, mfderiv_id]
  show (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (Subtype.val : punctured → Torus)
    ⟨γ t, h t⟩ 0, (1 : ℝ)) = ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), (1 : ℝ))
  exact Prod.ext (map_zero _) rfl

lemma crossing_mem_punctured (t : ℝ) (i : Fin 2) :
    angleMap 1 ((![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)] :
      Fin 2 → ℝ → ℝ × ℝ) i t) ∈ punctured := by
  refine angleMap_mem_punctured fun m n hm hn => ?_
  fin_cases i
  · exact pi_add_mul_two_pi_ne_zero n hn.symm
  · exact pi_add_mul_two_pi_ne_zero m hm.symm

/-- The zigzag moved towards the diagonal through `(0, π)`. -/
def shiftedDiagonal (e u t : ℝ) : ℝ × ℝ :=
  diagonal e (1 - u) t + (u * (π / 2), -(e * u * (π / 2)))

lemma contDiff_shiftedDiagonal (e : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => shiftedDiagonal e p.1 p.2 :=
  ((contDiff_diagonal e).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).add
    ((contDiff_fst.mul contDiff_const).prodMk
      ((contDiff_const.mul contDiff_fst).mul contDiff_const).neg)

lemma isAngleLink_shiftedDiagonal {e u : ℝ} (he : e = 1 ∨ e = -1) (hu : u ∈ Icc (0 : ℝ) 1) :
    IsAngleLink (n := 1) (fun _ => shiftedDiagonal e u) fun _ _ => 1 / 2 := by
  have h := isAngleLink_diagonal (a := 1 - u) he ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hadd : ∀ v w : ℝ × ℝ, angleMap 1 v = angleMap 1 w → ∀ x, angleMap 1 (v + x) =
      angleMap 1 (w + x) := fun v w hvw x => by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 hvw
    exact angleMap_one_eq_iff.2 ⟨⟨m, by simp [hm, add_right_comm]⟩,
      n, by simp [hn, add_right_comm]⟩
  refine ⟨fun i => (h.smooth i).add contDiff_const, h.smooth_height, h.height_mem,
    fun i t => hadd _ _ (h.periodic i t) _, h.periodic_height,
    fun i j s t hst hz => h.injective i j s t ?_ hz, fun i t => ?_⟩
  · simpa [shiftedDiagonal, add_assoc, Prod.mk_zero_zero] using
      hadd _ _ hst (-(u * (π / 2)), e * u * (π / 2))
  · unfold shiftedDiagonal
    rw [deriv_add_const]
    exact h.immersion i t

lemma shiftedDiagonal_mem_punctured {e u : ℝ} (he : e = 1 ∨ e = -1) (hu : u ∈ Icc (0 : ℝ) 1)
    (t : ℝ) : angleMap 1 (shiftedDiagonal e u t) ∈ punctured := by
  refine angleMap_mem_punctured fun m n hm hn => ?_
  obtain ⟨z0, z1⟩ := zigzag_mem Real.two_pi_pos one_lt_two_pi (4 * π * t)
  set x := zigzag Real.two_pi_pos (4 * π * t) with hx
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (1 - u) * x + u * π = k * (2 * π) := by
    simp only [shiftedDiagonal, diagonal, Prod.fst_add, Prod.snd_add, ← hx] at hm hn
    rcases he with rfl | rfl
    · exact ⟨m - n, by push_cast; linarith⟩
    · exact ⟨m + n + 1, by push_cast; linarith⟩
  have h0 : 0 < (1 - u) * x + u * π := by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · linarith
    · nlinarith [mul_pos hu0 pi_pos, hu.2]
  have h1 : (1 - u) * x + u * π < 2 * π := by
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · linarith [pi_pos]
    · nlinarith [mul_lt_mul_of_pos_left z1 (sub_pos.2 hu1), hu.1, pi_pos]
  rw [hk] at h0 h1
  have h0' : (0 : ℝ) < k := pos_of_mul_pos_left h0 Real.two_pi_pos.le
  have h1' : (k : ℝ) < 1 := (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h1
  exact absurd (Int.cast_pos.1 h0') (by have : k < 1 := (by exact_mod_cast h1'); omega)

lemma diagonalCurve_ne_puncture {e : ℤ} (he : (e : ℝ) = 1 ∨ (e : ℝ) = -1) (t : ℝ) :
    curve (1, Circle.exp π) 1 e isCoprime_one_left t ≠ puncture := by
  have h := shiftedDiagonal_mem_punctured he (u := 1) (by simp) (t - 1 / 4)
  rw [show curve (1, Circle.exp π) 1 e isCoprime_one_left t =
      angleMap 1 (shiftedDiagonal e 1 (t - 1 / 4)) from ?_]
  · exact h
  show line (1, Circle.exp π) 1 e t = _
  rw [show line (1, Circle.exp π) 1 e t = angleMap 1 (2 * π * t, π + 2 * π * e * t) by
    simp [line, angleMap, Circle.exp_add]]
  refine angleMap_one_eq_iff.2 ⟨⟨0, ?_⟩, ?_⟩
  · simp [shiftedDiagonal, diagonal]; ring
  · rcases he with he | he <;> rw [he]
    · exact ⟨1, by simp [shiftedDiagonal, diagonal]; ring⟩
    · exact ⟨0, by simp [shiftedDiagonal, diagonal]; ring⟩

/-- The window at the crossing in the thickened punctured torus. -/
def puncturedChart (p : EuclideanSpace ℝ (Fin 3)) : punctured × openUnitInterval :=
  (toPunctured (originWindow.planeMap p).1, (originWindow.planeMap p).2)

lemma planeMap_mem_punctured (p : EuclideanSpace ℝ (Fin 3)) :
    angleMap 1 (originWindow.planeMap p).1 ∈ punctured := by
  refine angleMap_mem_punctured fun m _ hm => absurd ?_ (lt_irrefl π)
  simp only [Window.planeMap, originWindow_angles] at hm
  have h1 : |squash (p 0) * modelScale| < 1 := by
    rw [abs_mul, show |modelScale| = 1 / 4 by norm_num [modelScale]]
    linarith [squash_abs_lt (p 0)]
  rw [hm] at h1
  rcases le_or_gt 0 m with h | h
  · have : (0 : ℝ) ≤ m * (2 * π) := by have : (0 : ℝ) ≤ m := mod_cast h; positivity
    linarith [(abs_lt.1 h1).2, two_le_pi]
  · have h' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [(abs_lt.1 h1).1, two_le_pi]

lemma contMDiff_puncturedChart : ContMDiff (𝓡 3) torusModel ∞ puncturedChart :=
  (contMDiff_toPunctured (fun p => (originWindow.contMDiff_planeMap p).fst)
    planeMap_mem_punctured).prodMk fun p => (originWindow.contMDiff_planeMap p).snd

lemma puncturedInclusion_comp_puncturedChart :
    puncturedInclusion ∘ puncturedChart = originWindow.chart :=
  funext fun p => Prod.ext (coe_toPunctured (planeMap_mem_punctured p)) rfl

lemma diagonal_mem_punctured {e : ℝ} (he : e = 1 ∨ e = -1) (t : ℝ) :
    angleMap 1 (diagonal e 1 t) ∈ punctured := by
  simpa [shiftedDiagonal, Prod.mk_zero_zero] using
    shiftedDiagonal_mem_punctured he (u := 0) (by simp) t

/-- The zigzag round a diagonal, framed vertically, is isotopic to the flat lift of the parallel
curve through `(1, -1)`. -/
lemma isIsotopic_puncturedLink_diagonal (e : ℤ) (d : ℝ) (he : d = 1 ∨ d = -1) (hd : d = e) :
    (puncturedLink (1 / 8) (by norm_num) (isAngleLink_diagonal (a := 1) he (by norm_num))
      fun _ => diagonal_mem_punctured he).IsIsotopic
      (restrictToPunctured (curve (1, Circle.exp π) 1 e isCoprime_one_left)
        (diagonalCurve_ne_puncture (hd ▸ he))).flatLift := by
  subst hd
  refine isIsotopic_of_family (fun u => (1 - u) / 8 + u)
    (fun _ p => shiftedDiagonal e p.1 p.2) (fun _ _ => 1 / 2) (by fun_prop)
    (fun _ => contDiff_shiftedDiagonal e) (fun _ => contDiff_const)
    (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu => isAngleLink_shiftedDiagonal he hu)
    (fun u hu _ t => shiftedDiagonal_mem_punctured he hu t) ?_ ?_
  · rw [image_support_puncturedLink, support_angleLink, support_angleLink]
    simp [shiftedDiagonal, Prod.mk_zero_zero]
  · rw [image_support_flatLift, show ((1, Circle.exp π) : Torus) = angleMap 1 ((0, π) : ℝ × ℝ) by
      simp [angleMap], flatLift_curve_angleMap, support_angleLink, support_angleLink,
      iUnion_fin_one, iUnion_fin_one]
    refine ((Equiv.addRight (1 / 4 : ℝ)).surjective.range_comp _).symm.trans
      (congrArg range (funext fun t => ?_))
    simp only [Function.comp_apply, Equiv.coe_addRight, sub_self, zero_div, zero_add]
    refine framedPoint_congr (angleMap_one_eq_iff.2 ⟨⟨0, ?_⟩, ?_⟩)
    · simp [shiftedDiagonal, diagonal]; ring
    · rcases he with he | he <;> rw [he]
      · exact ⟨1, by simp [shiftedDiagonal, diagonal]; ring⟩
      · exact ⟨0, by simp [shiftedDiagonal, diagonal]; ring⟩

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The longitude times the meridian in the skein algebra of the punctured torus. -/
theorem x₁_mul_x₂ :
    SkeinAlgebra.mk puncturedOrientation R A x₁.flatLift *
        SkeinAlgebra.mk puncturedOrientation R A x₂.flatLift =
      (A : R) • SkeinAlgebra.mk puncturedOrientation R A x₃.flatLift +
        (↑A⁻¹ : R) • SkeinAlgebra.mk puncturedOrientation R A
          (restrictToPunctured (curve (1, Circle.exp π) 1 (-1) isCoprime_one_left)
            (diagonalCurve_ne_puncture (by simp))).flatLift := by
  have h : IsAngleLink ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]
      ![crossHeight, fun _ => 1 / 2] := by
    convert isAngleLink_crossing (u := 1) (by norm_num) using 2 <;> funext t <;> simp
  have hA := isAngleLink_diagonal (e := 1) (a := 1) (.inl rfl) (by norm_num)
  have hB := isAngleLink_diagonal (e := -1) (a := 1) (.inr rfl) (by norm_num)
  set L := puncturedLink (1 / 8) (by norm_num) h (fun i t => crossing_mem_punctured t i)
  have hstack : (x₁.flatLift.stack x₂.flatLift).IsIsotopic L := by
    refine isIsotopic_of_family (fun u => (1 - u) / 2 + u / 8)
      ![fun p => (2 * π * p.2, 0), fun p => (0, 2 * π * p.2)]
      ![fun p => (1 - p.1) * (3 / 4) + p.1 * crossHeight p.2, fun p => (1 - p.1) / 4 + p.1 / 2]
      (by fun_prop) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu => ?_)
      (fun u _ => Fin.forall_fin_two.2 ⟨fun t => crossing_mem_punctured t 0,
        fun t => crossing_mem_punctured t 1⟩) ?_ ?_
    · exact (contDiff_const.mul contDiff_snd).prodMk contDiff_const
    · exact contDiff_const.prodMk (contDiff_const.mul contDiff_snd)
    · exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul (contDiff_crossHeight.comp contDiff_snd))
    · exact ((contDiff_const.sub contDiff_fst).div_const 4).add (contDiff_fst.div_const 2)
    · convert isAngleLink_crossing hu using 1 <;>
        exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    · refine (image_support_stack (image_support_flatLift _ longitude_ne_puncture)
        (image_support_flatLift _ meridian_ne_puncture)).trans ?_
      rw [flatLift_curve, flatLift_curve,
        support_stack_angleLink, support_angleLink]
      ext x
      simp only [mem_union, mem_range, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num [mul_comm]
    · rw [image_support_puncturedLink, support_angleLink, support_angleLink]
      ext x
      simp only [mem_range, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  obtain ⟨K, hK, hKA, hKB⟩ := agreesWith_oneCrossing h hA hB
  rw [← puncturedInclusion_comp_puncturedChart] at hK hKA hKB
  have hφ : IsPositiveEmbedding (thickeningOrientation puncturedOrientation) puncturedChart :=
    .of_comp (puncturedInclusion_comp_puncturedChart ▸ originWindow.isPositiveEmbedding_chart)
      contMDiff_puncturedChart contMDiff_puncturedInclusion puncturedInclusion_injective
      isOrientationPreserving_puncturedInclusion
  have htriple : IsKauffmanTriple (thickeningOrientation puncturedOrientation) L
      (puncturedLink (1 / 8) (by norm_num) hA fun _ => diagonal_mem_punctured (.inl rfl))
      (puncturedLink (1 / 8) (by norm_num) hB fun _ => diagonal_mem_punctured (.inr rfl)) := by
    refine ⟨puncturedChart, tangentMap torusModel torusModel puncturedInclusion ⁻¹' K, hφ,
      hK.of_map ?_ ?_ ?_ ?_ ?_,
      hKA.of_map ?_ ?_ ?_ ?_ ?_, hKB.of_map ?_ ?_ ?_ ?_ ?_⟩
    all_goals first
      | exact contMDiff_puncturedChart
      | exact contMDiff_puncturedInclusion
      | exact puncturedInclusion_injective
      | exact isOrientationPreserving_puncturedInclusion.injective_mfderiv
      | exact (image_support_puncturedLink ..).symm
  rw [SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ hstack]
  refine (SkeinModule.mk_kauffmanTriple htriple).trans ?_
  rw [show x₃ = restrictToPunctured (curve (1, Circle.exp π) 1 1 isCoprime_one_left)
      (diagonalCurve_ne_puncture (by simp)) from rfl,
    ← SkeinAlgebra.mk_eq_of_isIsotopic puncturedOrientation R A
      (isIsotopic_puncturedLink_diagonal 1 1 (.inl rfl) (by simp)),
    ← SkeinAlgebra.mk_eq_of_isIsotopic puncturedOrientation R A
      (isIsotopic_puncturedLink_diagonal (-1) (-1) (.inr rfl) (by simp))]
  rfl

end Canon.Skein.Torus

end
