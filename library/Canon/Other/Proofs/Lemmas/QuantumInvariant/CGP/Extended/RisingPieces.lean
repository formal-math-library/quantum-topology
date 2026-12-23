import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationFlattening
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Manifold.PlacedStrand

/-!
# Rising pieces in the box of a modification, seen in the cube

Pieces of strands that rise in the middle plane of the box over `[0, 3]` of height `2`, framed
parallel to the plane, give in the cube of drawings upward strands framed to the left, and a
picture of arcs.

## Main definitions

* `Canon.SlicedTangle.IsRisingPiece`: a smooth piece in the plane with growing height.
* `Canon.SlicedTangle.flatStrand`: a piece as a band in the cube.

## Main results

* `Canon.SlicedTangle.ribbons_flatPicture_restrict`
* `Canon.SlicedTangle.isStrands_flatStrands`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.SlicedTangle

open Skein Skein.RibbonExamples

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A smooth piece in the middle plane whose height has positive derivative. -/
structure IsRisingPiece (γ : ℝ → Space) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ γ
  /-- It stays in the middle plane. -/
  depth : ∀ u, γ u 1 = 0
  /-- Its height grows. -/
  rising : ∀ u, 0 < deriv γ u 2

lemma IsRisingPiece.deriv_ne_zero {γ : ℝ → Space} (h : IsRisingPiece γ) (u : ℝ) :
    deriv γ u ≠ 0 := fun e => (h.rising u).ne' (by simp [e])

lemma IsRisingPiece.hasDerivAt {γ : ℝ → Space} (h : IsRisingPiece γ) (u : ℝ) :
    HasDerivAt γ (deriv γ u) u :=
  (h.contDiff.differentiable (by simp) u).hasDerivAt

/-- The band in the cube of a piece framed parallel to the plane. -/
def flatStrand (γ : ℝ → Space) (u : ℝ) : TangentBundle (𝓡 3) Space :=
  framedPoint (flatten 3 2 (γ u)) (flattenLinear 3 2 (planeFraming (directionOf (deriv γ u))))

lemma IsRisingPiece.velocity_flatStrand {γ : ℝ → Space} (h : IsRisingPiece γ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun t => (flatStrand γ t).proj) (Icc 0 1) u (1 : ℝ) : Space) =
      flattenLinear 3 2 (deriv γ u) :=
  velocityWithin_eq _
    (((flattenLinear 3 2).hasFDerivAt.comp_hasDerivAt u (h.hasDerivAt u)).add_const _) hu

lemma IsRisingPiece.contMDiff_flatStrand {γ : ℝ → Space} (h : IsRisingPiece γ) :
    ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞ (flatStrand γ) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 h.contDiff).2
  have hdir : ContDiff ℝ ∞ fun u => directionOf (deriv γ u) :=
    ((hd.norm ℝ h.deriv_ne_zero).inv fun u => norm_ne_zero_iff.2 (h.deriv_ne_zero u)).smul hd
  have hpf : ContDiff ℝ ∞ fun u => planeFraming (directionOf (deriv γ u)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [planeFraming]
    exacts [(contDiff_euclidean.1 hdir 2).neg, contDiff_const, contDiff_euclidean.1 hdir 0]
  exact contMDiff_framedPoint ((contDiff_flatten 3 2).comp h.contDiff)
    ((flattenLinear 3 2).contDiff.comp hpf)

/-- Where a plane framed graph covers in the preimage of the cube rising pieces, its picture in
the cube consists of their bands. -/
theorem ribbons_flatPicture_restrict {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space} {ι : Type*}
    {c : ι → κ} {γ : ι → ℝ → Space} (hγ : ∀ i, IsRisingPiece (γ i))
    (hs : T.strandsAlong (𝓡 3) _root_.id (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1}) =
      placeStrand _root_.id '' {q | ∃ i, ∃ u ∈ Icc (0 : ℝ) 1,
        q = (c i, γ i u, directionOf (deriv (γ i) u))}) :
    ((flatPicture T 3 2).restrict {z | ∀ k, |z k| ≤ 1}).ribbons =
      ⋃ i, RibbonPicture.strandRibbon (flatStrand (γ i)) (Icc 0 1) (c i) := by
  have hid : ∀ (x : Space) (v : Space), differential (𝓡 3) (𝓡 3) (_root_.id : Space →
    Space) x v = v :=
    fun x v => by rw [differential, mfderiv_id]; rfl
  have hray : ∀ (x v w : Space), w ∈ (fun a : ℝ => a • differential (𝓡 3) (𝓡 3)
      (_root_.id : Space → Space) x v) '' Ioi 0 ↔ ∃ a : ℝ, 0 < a ∧ w = a • v := fun x v w => by
    simp [hid, eq_comm]
  ext d
  constructor
  · rintro ⟨⟨_, ⟨e, t, ht, s, hs', rfl⟩, rfl⟩, hU⟩
    have hm : (T.strandColour e, (⟨T.curve e t, differential (𝓡 3) (𝓡 3) _root_.id (T.curve e t)
        (T.band e t).2⟩ : TangentBundle (𝓡 3) Space),
        (fun a : ℝ => a • differential (𝓡 3) (𝓡 3) _root_.id (T.curve e t)
          (T.velocity e t)) '' Ioi 0) ∈
        T.strandsAlong (𝓡 3) _root_.id (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1}) :=
      ⟨e, t, ht, hU, rfl⟩
    rw [hs] at hm
    obtain ⟨_, ⟨i, u, hu, rfl⟩, e'⟩ := hm
    simp only [placeStrand, Prod.mk.injEq] at e'
    obtain ⟨hc, hp, hr⟩ := e'
    have hpt : γ i u = T.curve e t := congrArg (fun p : TangentBundle (𝓡 3) Space => p.proj) hp
    have hfr : (planeFraming (directionOf (deriv (γ i) u)) : Space) = (T.band e t).2 :=
      (hid _ _).symm.trans ((congrArg (fun p : TangentBundle (𝓡 3) Space => (p.2 : Space)) hp).trans
        (hid _ _))
    obtain ⟨a, ha, hv⟩ := (hray (γ i u) (directionOf (deriv (γ i) u)) (T.velocity e t)).1
      (by rw [hr]; exact (hray _ _ _).2 ⟨1, one_pos, (one_smul ℝ _).symm⟩)
    refine mem_iUnion.2 ⟨i, u, hu, s * (a * ‖deriv (γ i) u‖⁻¹),
      mul_pos hs' (mul_pos ha (inv_pos.2 (norm_pos_iff.2 ((hγ i).deriv_ne_zero u)))), ?_⟩
    dsimp only [tangentMapWithin]
    rw [(hγ i).velocity_flatStrand hu]
    refine Prod.ext ?_ (Prod.ext ?_ hc.symm)
    · refine (tangentMap_flatten 3 2 (T.band e t)).trans ?_
      show framedPoint (flatten 3 2 (T.curve e t)) _ = flatStrand (γ i) u
      rw [flatStrand, hpt, hfr]
    · refine (tangentMap_flatten 3 2 _).trans ?_
      show framedPoint (flatten 3 2 (T.curve e t)) _ = framedPoint (flatten 3 2 (γ i u)) _
      rw [← hpt]
      refine congrArg _ ?_
      show flattenLinear 3 2 (s • T.velocity e t) = (s * _) • flattenLinear 3 2 (deriv (γ i) u)
      rw [hv, directionOf, smul_smul, smul_smul, map_smul, mul_assoc]
  · simp only [mem_iUnion]
    rintro ⟨i, u, hu, s, hs', rfl⟩
    have hm : placeStrand _root_.id (c i, γ i u, directionOf (deriv (γ i) u)) ∈
        T.strandsAlong (𝓡 3) _root_.id (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1}) :=
      hs ▸ ⟨_, ⟨i, u, hu, rfl⟩, rfl⟩
    obtain ⟨e, t, ht, hU, e'⟩ := hm
    simp only [placeStrand, Prod.mk.injEq] at e'
    obtain ⟨hc, hp, hr⟩ := e'
    have hpt : γ i u = T.curve e t := congrArg (fun p : TangentBundle (𝓡 3) Space => p.proj) hp
    have hfr : (planeFraming (directionOf (deriv (γ i) u)) : Space) = (T.band e t).2 :=
      (hid _ _).symm.trans ((congrArg (fun p : TangentBundle (𝓡 3) Space => (p.2 : Space)) hp).trans
        (hid _ _))
    obtain ⟨a, ha, hv⟩ := (hray (γ i u) (directionOf (deriv (γ i) u)) (T.velocity e t)).1
      (by rw [hr]; exact (hray _ _ _).2 ⟨1, one_pos, (one_smul ℝ _).symm⟩)
    dsimp only [tangentMapWithin]
    rw [(hγ i).velocity_flatStrand hu]
    have hn := norm_pos_iff.2 ((hγ i).deriv_ne_zero u)
    refine ⟨⟨(T.band e t, ⟨T.curve e t, (s / (a * ‖deriv (γ i) u‖⁻¹)) • T.velocity e t⟩,
      T.strandColour e), ⟨e, t, ht, _, by positivity, rfl⟩, ?_⟩,
      show flatten 3 2 (γ i u) ∈ _ by rw [hpt]; exact hU⟩
    refine Prod.ext ?_ (Prod.ext ?_ hc.symm)
    · refine (tangentMap_flatten 3 2 (T.band e t)).trans ?_
      show framedPoint (flatten 3 2 (T.curve e t)) _ = flatStrand (γ i) u
      rw [flatStrand, hpt, hfr]
    · refine (tangentMap_flatten 3 2 _).trans ?_
      show framedPoint (flatten 3 2 (T.curve e t)) _ = framedPoint (flatten 3 2 (γ i u)) _
      rw [← hpt]
      refine congrArg _ ?_
      show flattenLinear 3 2 (_ • T.velocity e t) = s • flattenLinear 3 2 (deriv (γ i) u)
      rw [hv, directionOf, smul_smul, smul_smul, map_smul,
        mul_assoc, div_mul_cancel₀ _ (by positivity)]

variable {ι : Type*} {c : ι → κ} {γ : ι → ℝ → Space} {P : SpacePicture κ Coupon}

/-- A ribbon point of rising pieces in the cube. -/
lemma mem_flatStrands (hγ : ∀ i, IsRisingPiece (γ i))
    (hP : P.ribbons = ⋃ i, RibbonPicture.strandRibbon (flatStrand (γ i)) (Icc 0 1) (c i))
    {d : RibbonPoint κ (𝓡 3) Space} (hd : d ∈ P.ribbons) :
    ∃ i, ∃ u ∈ Icc (0 : ℝ) 1, d.framed.proj = flatten 3 2 (γ i u) ∧ d.colour = c i ∧
      IsFramedLeft d ∧ 0 < coord 1 d.direction := by
  rw [hP] at hd
  obtain ⟨i, u, hu, s, hs, rfl⟩ := mem_iUnion.1 hd
  refine ⟨i, u, hu, rfl, rfl, ?_⟩
  dsimp only [tangentMapWithin]
  rw [(hγ i).velocity_flatStrand hu]
  have hn := norm_pos_iff.2 ((hγ i).deriv_ne_zero u)
  have h2 := (hγ i).rising u
  have hd' : ∀ k, coord k (⟨(flatStrand (γ i) u).proj, s • flattenLinear 3 2 (deriv (γ i) u)⟩ :
      TangentBundle (𝓡 3) Space) = s * flattenLinear 3 2 (deriv (γ i) u) k := fun k =>
    show (s • flattenLinear 3 2 (deriv (γ i) u) : Space) k = _ by simp
  have hf : ∀ k, coord k (flatStrand (γ i) u) =
      flattenLinear 3 2 (planeFraming (directionOf (deriv (γ i) u))) k := fun k => rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show coord 2 (flatStrand (γ i) u) = 0
    simp [hf, flattenLinear_apply, planeFraming]
  · let d : TangentBundle (𝓡 3) Space :=
      ⟨(flatStrand (γ i) u).proj, s • flattenLinear 3 2 (deriv (γ i) u)⟩
    show 0 < coord 0 d * coord 1 (flatStrand (γ i) u) - coord 1 d * coord 0 (flatStrand (γ i) u)
    rw [hd', hd', hf, hf]
    simp [flattenLinear_apply, planeFraming, directionOf]
    have : 0 < s * ‖deriv (γ i) u‖⁻¹ * (deriv (γ i) u 0 ^ 2 + deriv (γ i) u 2 ^ 2) := by
      positivity
    linarith
  · refine (hd' 1).symm ▸ ?_
    simp [flattenLinear_apply]
    positivity

/-- The points of rising pieces in the cube. -/
lemma ribbonSet_flatStrands
    (hP : P.ribbons = ⋃ i, RibbonPicture.strandRibbon (flatStrand (γ i)) (Icc 0 1) (c i)) :
    P.ribbonSet = ⋃ i, (fun u => flatten 3 2 (γ i u)) '' Icc 0 1 := by
  ext z
  simp only [RibbonPicture.ribbonSet, hP, mem_image, mem_iUnion]
  constructor
  · rintro ⟨_, ⟨i, u, hu, s, -, rfl⟩, rfl⟩
    exact ⟨i, u, hu, rfl⟩
  · rintro ⟨i, u, hu, rfl⟩
    exact ⟨_, ⟨i, u, hu, 1, one_pos, rfl⟩, rfl⟩

/-- Rising pieces that meet only with one colour give in the cube a picture of arcs. -/
theorem isOfArcs_flatStrands [Finite ι] (hγ : ∀ i, IsRisingPiece (γ i))
    (hmeet : ∀ i j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, γ i u = γ j v →
      planeFraming (directionOf (deriv (γ i) u)) = planeFraming (directionOf (deriv (γ j) v)))
    (hP : P.ribbons = ⋃ i, RibbonPicture.strandRibbon (flatStrand (γ i)) (Icc 0 1) (c i)) :
    P.IsOfArcs := by
  refine RibbonPicture.isOfArcs_of_finite (fun i => ((hγ i).contMDiff_flatStrand).contMDiffOn)
    (fun i j u hu v hv e => ?_) hP
  have e' := injective_flatten (by norm_num) (by norm_num) e
  simp only [flatStrand, e', hmeet i j u hu v hv e']

/-- In a region pieces of rising pieces, listed with their ranges of heights, are upward
strands. -/
theorem isStrands_flatStrands (hγ : ∀ i, IsRisingPiece (γ i))
    (hP : P.ribbons = ⋃ i, RibbonPicture.strandRibbon (flatStrand (γ i)) (Icc 0 1) (c i))
    {U : Set Space} {m : ℕ} {e : Fin m → TangleEnd κ} {lo hi : Fin m → ℝ}
    {δ : Fin m → ℝ → Space} (hup : ∀ j, (e j).2 = true)
    (hδ : ∀ j, ContinuousOn (δ j) (Icc (lo j) (hi j)))
    (hδy : ∀ j, ∀ y ∈ Icc (lo j) (hi j), δ j y 1 = y)
    (hrange : ∀ j, ∀ y ∈ Icc (lo j) (hi j), δ j y ∈ U ∧
      ∃ i, ∃ u ∈ Icc (0 : ℝ) 1, flatten 3 2 (γ i u) = δ j y)
    (hcover : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, flatten 3 2 (γ i u) ∈ U →
      ∃ j, ∃ y ∈ Icc (lo j) (hi j), δ j y = flatten 3 2 (γ i u))
    (hcol : ∀ j, ∀ y ∈ Ioo (lo j) (hi j), ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      flatten 3 2 (γ i u) = δ j y → c i = (e j).1) :
    IsStrands (P.restrict U) e lo hi δ := by
  refine ⟨hδ, hδy, ?_, fun d hd => ?_⟩
  · rw [RibbonTangle.restrict_ribbonSet, ribbonSet_flatStrands hP]
    ext z
    simp only [mem_inter_iff, mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨i, u, hu, rfl⟩, hU⟩
      exact hcover i u hu hU
    · rintro ⟨j, y, hy, rfl⟩
      exact ⟨(hrange j y hy).2, (hrange j y hy).1⟩
  · obtain ⟨i, u, hu, hp, hc, hl, hpos⟩ := mem_flatStrands hγ hP hd.1
    refine ⟨hl, fun j y hy he => ⟨hc.trans (hcol j y hy i u hu (hp.symm.trans he)), ?_⟩⟩
    rw [hup j]
    exact hpos

/-- The straight piece through the box. -/
lemma isRisingPiece_straight : IsRisingPiece fun u : ℝ => (!₂[1, 0, 2 * u] : Space) := by
  refine ⟨RibbonGraphExamples.contDiff_vec contDiff_const contDiff_const (by fun_prop),
    fun u => by simp, fun u => ?_⟩
  rw [RibbonGraphExamples.deriv_vec (hasDerivAt_const u (1 : ℝ)) (hasDerivAt_const u (0 : ℝ))
    (((hasDerivAt_id' u).const_mul 2).congr_deriv (mul_one 2))]
  simp

end Canon.SlicedTangle

end
