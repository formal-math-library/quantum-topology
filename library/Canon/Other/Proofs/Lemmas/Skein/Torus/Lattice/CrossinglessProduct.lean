import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Link
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Refinement

/-!
# Crossingless mosaics are products of lattice cycles

The link of a crossingless mosaic is isotopic to the curves of its components, seen as cycles of
the refined lattice, all at one height: the straight line between the two roundings keeps every
strand inside its cell. So in the skein algebra of the punctured torus its class is the product of
the classes of these curves.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter

namespace Canon.Skein.Torus

namespace Mosaic

open Canon.Skein.Torus.Lattice (sidePeriods Cycle)

variable {N : ℕ} [NeZero N] {D : Mosaic N} {r : ℝ → ℝ}

/-- A crossingless mosaic has all its points at one height. -/
lemma heights_eq_half (hD : D.IsCrossingless) (i : Fin D.numComponents) (t : ℝ) :
    D.heights i t = 1 / 2 := by
  simp [heights, bumpPath, bumpPiece, bumps, Tile.bump_eq_zero (hD _)]

/-- The angles from the rounded mosaic to the rounded cycles of its components. -/
def refineFamily (hD : D.IsCrossingless) (r : ℝ → ℝ) (i : Fin D.numComponents) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  (1 - p.1) • D.angles r i p.2 + p.1 • (componentCycle hD i).angles r p.2

/-- The ramp at a stage of the family. -/
def stageRamp (r : ℝ → ℝ) (u s : ℝ) : ℝ := (1 - u) * r s + u * refineRamp r s

/-- At every stage the ramp keeps strands inside their cells. -/
lemma isStrandRamp_stageRamp (hr : IsRamp r) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsStrandRamp (stageRamp r u) :=
  hr.isStrandRamp.combination hr.isStrandRamp_refineRamp hu

variable (hD : D.IsCrossingless)

/-- Near a vertex every stage is the strand of its tile. -/
lemma refineFamily_eq (hr : IsRamp r) (u : ℝ) (i : Fin D.numComponents) {k : ℤ} {t : ℝ}
    (h : |D.length i * t - k| ≤ 7 / 12) :
    refineFamily hD r i (u, t) =
      scale N • entryPoint (stageRamp r u) (D.walk i k) (D.length i * t - k) := by
  have h1 := (D.cornerPath_vertices hr i (k := k) (h.trans (by norm_num))).1
  have h2 : (componentCycle hD i).angles r t =
      scale N • entryPoint (refineRamp r) (D.walk i k) (D.length i * t - k) := by
    rw [Cycle.angles, show (componentCycle hD i).length = 3 * D.length i from rfl,
      Nat.cast_mul, Nat.cast_ofNat, mul_assoc, rounded_componentCycle hD hr i h, smul_smul]
    congr 1
    simp only [scale]
    push_cast
    field_simp
  rw [refineFamily, h2, angles, h1]
  simp only [entryPoint, tilePoint, stageRamp]
  module

/-- Every stage of the family is smooth. -/
lemma contDiff_refineFamily (hr : IsRamp r) (i : Fin D.numComponents) :
    ContDiff ℝ ∞ (refineFamily hD r i) :=
  ((contDiff_const.sub contDiff_fst).smul (((D.isAngleLink hr).smooth i).comp contDiff_snd)).add
    (contDiff_fst.smul (((componentCycle hD i).contDiff_angles hr).comp contDiff_snd))

/-- Every stage of the family is a link in angle coordinates. -/
lemma isAngleLink_refineFamily (hr : IsRamp r) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsAngleLink (fun i t => refineFamily hD r i (u, t)) fun i t => D.heights i t := by
  have hρ := isStrandRamp_stageRamp hr hu
  have hround : ∀ a : ℝ, |a - round a| ≤ 7 / 12 := fun a =>
    (abs_sub_round a).trans (by norm_num)
  refine ⟨fun i => (contDiff_refineFamily hD hr i).comp (contDiff_const.prodMk contDiff_id),
    (D.isAngleLink hr).smooth_height, (D.isAngleLink hr).height_mem, fun i t => ?_,
    (D.isAngleLink hr).periodic_height, fun i j s t hv _ => ?_, fun i t h0 => ?_⟩
  · obtain ⟨w, hw⟩ := D.exists_winding i
    set k := round ((D.length i : ℝ) * t)
    have e : (D.length i : ℝ) * (t + 1) - ((k + D.length i : ℤ) : ℝ) = D.length i * t - k := by
      push_cast; ring
    rw [refineFamily_eq hD hr u i (k := k + D.length i) (by rw [e]; exact hround _),
      refineFamily_eq hD hr u i (hround _), e, hw, entryPoint_shift]
    exact angleMap_scale_eq_iff.2 ⟨w, rfl⟩
  · rw [refineFamily_eq hD hr u i (hround _), refineFamily_eq hD hr u j (hround _)] at hv
    obtain ⟨w, hw⟩ := angleMap_scale_eq_iff.1 hv
    rw [← entryPoint_shift] at hw
    obtain ⟨rfl, m, hm⟩ := D.eq_of_entryPoint_eq hρ (Cycle.sub_round_mem _)
      (Cycle.sub_round_mem _) hw
      (by simp [entryHeight, tileHeight, Tile.bump_eq_zero (hD _)])
    refine ⟨rfl, m, mul_left_cancel₀ (Nat.cast_ne_zero.2 (D.length_pos i).ne' :
      (D.length i : ℝ) ≠ 0) ?_⟩
    linarith
  · set L := (D.length i : ℝ)
    set k := round (L * t)
    set p := D.walk i k
    set q := p.exit.dir - p.1.2.dir
    set φ : ℝ × ℝ →L[ℝ] ℝ :=
      q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    set d : ℝ := 1 - (p.1.2.dir.1 * p.exit.dir.1 + p.1.2.dir.2 * p.exit.dir.2)
    have hd : d ≠ 0 ∧ ∀ a : ℝ × ℝ, φ a = q.1 * a.1 + q.2 * a.2 := by
      refine ⟨?_, fun a => rfl⟩
      have hne := Tile.partner_ne p.partner_eq
      revert hne
      simp only [d]
      generalize p.1.2 = a
      generalize p.exit = b
      obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
        simp [Side.dir, Side.vec]
    have hunit : ∀ a : Side, a.dir.1 * a.dir.1 + a.dir.2 * a.dir.2 = 1 := fun a => by
      obtain ⟨_ | _, _ | _⟩ := a <;> simp [Side.dir, Side.vec]
    have hev : (fun y => φ (refineFamily hD r i (u, y))) =ᶠ[𝓝 t]
        fun y => scale N * (φ (latticePoint p.1.1) + d * (L * y - k)) := by
      have hn : {y : ℝ | |L * y - k| < 7 / 12} ∈ 𝓝 t :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds
          ((abs_sub_round _).trans_lt (show (1 : ℝ) / 2 < 7 / 12 by norm_num))
      filter_upwards [hn] with y hy
      rw [refineFamily_eq hD hr u i hy.le, map_smul, smul_eq_mul, entryPoint, map_add, hd.2
        (tilePoint _ _ _ _)]
      congr 2
      simp only [tilePoint_fst, tilePoint_snd, q, d, p, Prod.fst_sub, Prod.snd_sub]
      linear_combination (stageRamp r u (L * y - k) - (L * y - k)) * (-1) * hunit p.1.2 +
        stageRamp r u (L * y - k) * hunit p.exit
    have hlin : HasDerivAt (fun y => scale N * (φ (latticePoint p.1.1) + d * (L * y - k)))
        (scale N * (d * L)) t := by
      simpa using (((((hasDerivAt_id t).const_mul L).sub_const (k : ℝ)).const_mul d).const_add
        (φ (latticePoint p.1.1))).const_mul (scale N)
    have hW : HasDerivAt (fun y => refineFamily hD r i (u, y)) 0 t := by
      rw [← h0]
      exact (((contDiff_refineFamily hD hr i).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
    have h := ((φ.hasFDerivAt.comp_hasDerivAt t hW).congr_of_eventuallyEq hev.symm).unique hlin
    rw [map_zero] at h
    exact mul_ne_zero scale_pos.ne'
      (mul_ne_zero hd.1 (Nat.cast_ne_zero.2 (D.length_pos i).ne')) h.symm

/-- Every stage of the family avoids the puncture. -/
lemma refineFamily_mem_punctured (hN : Odd N) (hr : IsRamp r) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (i : Fin D.numComponents) (t : ℝ) : angleMap 1 (refineFamily hD r i (u, t)) ∈ punctured := by
  rw [refineFamily_eq hD hr u i (k := round ((D.length i : ℝ) * t))
    ((abs_sub_round _).trans (by norm_num))]
  exact D.angleMap_entryPoint_mem_punctured hN (isStrandRamp_stageRamp hr hu) _ (abs_sub_round _)

/-- Different components give cycles with disjoint curves. -/
lemma disjoint_componentCycle (hN' : Odd (3 * N)) (hr : IsRamp r)
    {i j : Fin D.numComponents} (hij : i ≠ j) :
    Disjoint ((componentCycle hD i).puncturedCurve hN' hr).range
      ((componentCycle hD j).puncturedCurve hN' hr).range := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨s, rfl⟩ ⟨t, ht⟩
  refine hij ((isAngleLink_refineFamily hD hr (right_mem_Icc.2 zero_le_one)).injective i j s t ?_
    (by rw [heights_eq_half hD, heights_eq_half hD])).1
  have h := (congrArg Subtype.val ht).symm
  rw [Cycle.coe_puncturedCurve, Cycle.coe_puncturedCurve] at h
  simpa [refineFamily] using h

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a crossingless mosaic in the punctured torus is the product of the classes of the
cycles of its components. -/
theorem mk_puncturedLink_eq_prod (hN : Odd N) (hN' : Odd (3 * N)) (hr : IsRamp r) {c : ℝ}
    (hc : 0 < c) :
    SkeinAlgebra.mk puncturedOrientation R A (D.puncturedLink hN r hr c hc.ne') =
      (List.ofFn fun i => SkeinAlgebra.mk puncturedOrientation R A
        ((componentCycle hD i).puncturedCurve hN' hr).flatLift).prod := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set L' := Torus.puncturedLink c hc.ne' (isAngleLink_refineFamily hD hr h1)
    (refineFamily_mem_punctured hD hN hr h1)
  have hiso : (D.puncturedLink hN r hr c hc.ne').IsIsotopic L' := by
    refine isIsotopic_of_family (fun _ => c) (refineFamily hD r) (fun i p => D.heights i p.2)
      contDiff_const (contDiff_refineFamily hD hr)
      (fun i => ((D.isAngleLink hr).smooth_height i).comp contDiff_snd) (fun _ _ => hc.ne')
      (fun u hu => isAngleLink_refineFamily hD hr hu)
      (fun u hu => refineFamily_mem_punctured hD hN hr hu) ?_
      (Torus.image_support_puncturedLink _ _ _)
    rw [Mosaic.puncturedLink, Torus.image_support_puncturedLink, support_angleLink,
      support_angleLink]
    simp [refineFamily]
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A hiso]
  have hcurve : ∀ i t, ((componentCycle hD i).puncturedCurve hN' hr) t = (L'.curve i t).1 :=
    fun i t => Subtype.ext <| by
      rw [Cycle.coe_puncturedCurve]
      show _ = (toPunctured (refineFamily hD r i (1, t)) : Torus)
      rw [coe_toPunctured (refineFamily_mem_punctured hD hN hr h1 i t)]
      simp [refineFamily]
  have hd : Pairwise fun i j => Disjoint ((componentCycle hD i).puncturedCurve hN' hr).range
      ((componentCycle hD j).puncturedCurve hN' hr).range :=
    fun i j hij => disjoint_componentCycle hD hN' hr hij
  have hv : L'.IsVerticallyFramed := fun i t => ⟨c, hc, rfl⟩
  exact SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed (L := L') puncturedOrientation R A hv
    (fun i => (componentCycle hD i).puncturedCurve hN' hr) hcurve hd

variable {R}

end Mosaic

end Canon.Skein.Torus

end
