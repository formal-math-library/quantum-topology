import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.RowValue
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.HalfTurns
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SlabWindow

/-!
# The window over the legs of a net of petals below the holes

Below the holes of the standard handlebody the legs of a net of petals run straight down, so a
window over a band there sees a flat row of all the legs. A link that realises a matching in this
window is flat over a planar tangle from no points to the legs, with the legs and petals above it,
whose matching is that of the bottom of the net followed by the matching.

## Main definitions

* `Canon.BHMVPlanar.bandChart`: the chart of a band below the holes.

## Main results

* `Canon.BHMVPlanar.isFlatOver_slabWindow`, `Canon.BHMVPlanar.outsideBox_slabWindow_congr`
* `Canon.BHMVPlanar.mem_petalNet_iff_of_leg`
* `Canon.BHMVPlanar.exists_legRow`
* `Canon.BHMVPlanar.exists_legBottom`
-/

noncomputable section

open Set Function Real Bundle
open Canon.PlanarMatching (petalSize petalNest rowMap loopCount)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (IsPlanarTangle IsLineFibred)
open Skein.LineKink (Space framed)
open Skein.Encircling (planarLift capCurve capSet capTurn capRound capShare capHeight capDepth)
open Skein.BoxAlgebra (IsFlatRow IsFlatOver Realises rowTails square outsideBox flatPt)
open Skein.Encircling (rowLines)

variable {g : ℕ}

/-! ### Flat links in the handlebody -/

/-- The projection kills a vector whose plane coordinates in space vanish. -/
lemma differential_regionProj_eq_zero {z : TangentBundle (𝓡 3) (standardHandlebodyUnion [g])}
    {v : Space} (hv : (tangentMap (𝓡 3) (𝓡 3) Subtype.val z).2 = v) (h₀ : v 0 = 0) (h₁ : v 1 = 0) :
    differential (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (regionProj g) z.proj z.2 = 0 := by
  let P : Space →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have hp := (isLineFibred_regionProj g).contMDiff
  have e₁ := mfderiv_comp z.proj (g := (Subtype.val : planarRegion g → ℝ × ℝ))
    (f := regionProj g) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp))
  have e₂ := mfderiv_comp z.proj (g := ⇑P)
    (f := (Subtype.val : standardHandlebodyUnion [g] → Space))
    (P.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  rw [show (Subtype.val : planarRegion g → ℝ × ℝ) ∘ regionProj g =
    ⇑P ∘ (Subtype.val : standardHandlebodyUnion [g] → Space) from rfl, e₂] at e₁
  have e := DFunLike.congr_fun e₁ z.2
  refine (ManifoldOrientation.bijective_differential_val (I := 𝓘(ℝ, ℝ × ℝ)) (planarRegion g)
    (regionProj g z.proj)).1 ?_
  rw [map_zero]
  refine e.symm.trans ?_
  show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) P _ (tangentMap (𝓡 3) (𝓡 3) Subtype.val z).2 = 0
  rw [mfderiv_eq_fderiv, P.fderiv, hv]
  exact Prod.ext h₀ h₁

/-- A link that lies flat in the middle level of a slab is framed along the fibres. -/
lemma differential_regionProj_of_support {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {S : Set (ℝ × ℝ)} (hS : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift S) :
    ∀ z ∈ L.support, differential (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (regionProj g) z.proj z.2 = 0 := by
  intro z hz
  have hm : tangentMap (𝓡 3) (𝓡 3) Subtype.val z ∈ (inSpace L).support := by
    rw [inSpace, FramedLink.support_map]; exact mem_image_of_mem _ hz
  rw [hS] at hm
  obtain ⟨q, ⟨-, -, hv⟩, e⟩ := hm
  have e' : fderiv ℝ (slabMap id) q.1 q.2 = (tangentMap (𝓡 3) (𝓡 3) Subtype.val z).2 := by
    rw [← e, framed, ← mfderiv_eq_fderiv]; rfl
  refine differential_regionProj_eq_zero e'.symm ?_ ?_ <;>
    rw [fderiv_slabMap contDiff_id, hv] <;> simp [Skein.vertical]

/-- A link that lies flat in the middle level of a slab has regular shadow. -/
lemma isRegularShadow_of_support {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {S : Set (ℝ × ℝ)} (hS : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift S) :
    L.IsRegularShadow 𝓘(ℝ, ℝ × ℝ) (regionProj g) := by
  have hp := isLineFibred_regionProj g
  have hinj : InjOn (regionProj g) L.image := by
    have hz : ∀ y ∈ L.image, y.1 2 = (1 / 2 : ℝ) := fun y hy => by
      have hm : y.1 ∈ (inSpace L).image := by
        rw [inSpace, FramedLink.image_map]; exact mem_image_of_mem _ hy
      rw [FramedLink.image, hS, proj_image_framed_planarLift] at hm
      obtain ⟨p, -, e⟩ := hm
      simp [← e]
    intro a ha b hb e
    have e' := congrArg Subtype.val e
    simp only [coe_regionProj, Prod.mk.injEq] at e'
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [e'.1, e'.2, (hz a ha).trans (hz b hb).symm]
  refine ⟨fun _ _ => BoundarylessManifold.isInteriorPoint, fun i t hv => ?_,
    fun i j s t e hne => ?_,
    fun y hy z hz w _ hyz _ => .inl (hinj hy hz hyz)⟩
  · have hli := L.isFramedLinkBand.independent i t
    obtain ⟨k, hk⟩ := hp.exists_smul_eq (hli.ne_zero (1 : Fin 2))
      (differential_regionProj_of_support hS _ (mem_iUnion.2 ⟨i, t, rfl⟩))
      ((Skein.shadowVelocity_eq_differential hp.contMDiff i t).symm.trans hv)
    obtain ⟨h1, -⟩ := LinearIndependent.pair_iff.1 hli 1 (-k)
      (by rw [one_smul, neg_smul]; exact (add_neg_eq_zero).2 hk.symm)
    exact one_ne_zero h1
  · exact absurd (hinj (FramedLink.mem_image_iff.2 ⟨i, s, rfl⟩)
      (FramedLink.mem_image_iff.2 ⟨j, t, rfl⟩) e) hne

/-! ### Windows of the middle level -/

section Slab

variable {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G) (hinj : Injective G)
  (hdet : ∀ x, 0 < (fderiv ℝ G x (1, 0)).1 * (fderiv ℝ G x (0, 1)).2 -
    (fderiv ℝ G x (0, 1)).1 * (fderiv ℝ G x (1, 0)).2)
  (hreg : ∀ z, G z ∈ planarRegion g)
  {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {P : Set (ℝ × ℝ)}
  (hL : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift P)
include hL

/-- A link of the middle level is flat over a slab window along its set in the chart. -/
theorem isFlatOver_slabWindow :
    IsFlatOver (slabWindow hG hinj hdet hreg) L (G ⁻¹' P) := by
  have hinj' := injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
    (Subtype.val_injective : Injective (Subtype.val : standardHandlebodyUnion [g] → Space))
    fun p => (ManifoldOrientation.bijective_differential_val (I := 𝓡 3)
      (standardHandlebodyUnion [g]) p).1
  refine ⟨differential_regionProj_of_support hL, hinj'.image_injective ?_⟩
  rw [framed_image_slabWindow]
  have hs : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support =
      framed (𝓡 3) (slabMap id) '' planarLift P := by
    rw [← hL, inSpace, FramedLink.support_map]
  ext y
  constructor
  · rintro ⟨z, ⟨hz, w, hw⟩, rfl⟩
    obtain ⟨q, hq, e⟩ := hs.subset (mem_image_of_mem _ hz)
    refine ⟨q, ⟨⟨w, ?_, ?_⟩, hq.2⟩, e⟩
    all_goals
      have e' := congrArg Subtype.val hw
      have e0 := congrArg (fun v => (v.proj : Space) 0) e
      have e1 := congrArg (fun v => (v.proj : Space) 1) e
      simp [slabWindow] at e'
      simp [framed, tangentMap] at e0 e1
      have e2 : G w = (q.1 0, q.1 1) := by rw [e', e0, e1]
    · exact mem_preimage.2 (e2 ▸ hq.1)
    · exact e2
  · rintro ⟨q, ⟨⟨w, hw, ew⟩, hq⟩, rfl⟩
    obtain ⟨z, hz, e⟩ := hs.symm.subset
      (show framed (𝓡 3) (slabMap id) q ∈ _ from ⟨q, ⟨ew ▸ hw, hq⟩, rfl⟩)
    refine ⟨z, ⟨hz, w, Subtype.ext ?_⟩, e⟩
    have e0 := congrArg (fun v => (v.proj : Space) 0) e
    have e1 := congrArg (fun v => (v.proj : Space) 1) e
    simp [framed, tangentMap] at e0 e1
    simp [slabWindow, ← ew, e0, e1]

/-- The framed points outside the box, seen in space. -/
lemma image_outsideBox_slabWindow :
    tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion [g] → Space) ''
        outsideBox (slabWindow hG hinj hdet hreg) L =
      framed (𝓡 3) (slabMap id) '' planarLift (P \ G '' square) := by
  have hs : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support =
      framed (𝓡 3) (slabMap id) '' planarLift P := by
    rw [← hL, inSpace, FramedLink.support_map]
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hb⟩, rfl⟩
    obtain ⟨q, hq, e⟩ := hs.subset (mem_image_of_mem _ hz)
    refine ⟨q, ⟨⟨hq.1, ?_⟩, hq.2⟩, e⟩
    rintro ⟨w, hw, ew⟩
    refine hb ⟨flatPt w, Skein.BoxAlgebra.flatPt_mem_modelBox_iff.2 hw, Subtype.ext ?_⟩
    have e' := congrArg TotalSpace.proj e
    simp [framed, tangentMap] at e'
    rw [← e']
    show (slabSpace hreg (flatPt w) : Space) = _
    rw [coe_slabSpace]
    ext i
    fin_cases i <;> simp [flatPt, Skein.Encircling.graphPt, ew, hq.2.1]
  · rintro ⟨q, ⟨⟨hq, hn⟩, hq'⟩, rfl⟩
    obtain ⟨z, hz, e⟩ := hs.symm.subset (mem_image_of_mem (framed (𝓡 3) (slabMap id))
      (show q ∈ planarLift P from ⟨hq, hq'⟩))
    refine ⟨z, ⟨hz, fun ⟨w, hw, ew⟩ => hn ⟨(w 0, w 1), ⟨hw 0, hw 1⟩, ?_⟩⟩, e⟩
    have e' := congrArg TotalSpace.proj e
    simp [framed, tangentMap, ← ew] at e'
    have e0 := congrArg (fun v : Space => v 0) e'
    have e1 := congrArg (fun v : Space => v 1) e'
    simp [slabWindow] at e0 e1
    exact Prod.ext e0 e1

/-- Links whose sets agree outside the square are the same outside the box. -/
theorem outsideBox_slabWindow_congr {L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {P' : Set (ℝ × ℝ)}
    (hL' : (inSpace L').support = framed (𝓡 3) (slabMap id) '' planarLift P')
    (h : P \ G '' square = P' \ G '' square) :
    outsideBox (slabWindow hG hinj hdet hreg) L = outsideBox (slabWindow hG hinj hdet hreg) L' := by
  have hinj' := injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
    (Subtype.val_injective : Injective (Subtype.val : standardHandlebodyUnion [g] → Space))
    fun p => (ManifoldOrientation.bijective_differential_val (I := 𝓡 3)
      (standardHandlebodyUnion [g]) p).1
  refine hinj'.image_injective ?_
  rw [image_outsideBox_slabWindow hG hinj hdet hreg hL,
    image_outsideBox_slabWindow hG hinj hdet hreg hL', h]

end Slab

/-! ### The straight legs -/

variable (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a))

/-- The legs run straight down to the level `-21/20`, and above that level the net has nothing
else below the middle. -/
theorem mem_petalNet_iff_of_leg {p : ℝ × ℝ} (hp : p.2 ∈ Ioo (-(21 / 20) : ℝ) 0) :
    p ∈ petalNet a D ↔ ∃ r, p.1 = petalRow a r := by
  obtain ⟨hψ, -, h0, h1, h1', h7, h7', -, -⟩ := petalProfile_spec (petalSize a)
  have hm := strictMono_petalProfile (petalSize a)
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [profileMap] at hp
    rcases hx with hx | hx
    swap
    · exfalso
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      rw [sub_zero] at ht
      have := (Skein.Encircling.capHeight_bounds (u := 0) (by norm_num) i (rowMap (petalNest a) i)
        (t := t) (by simpa using ht)).1.1
      have h' : 0 ≤ (capCurve (petalRow a) 1 i (rowMap (petalNest a) i) t).2 := by
        simp only [capCurve, one_mul]; linarith
      linarith [h0 ▸ hm.monotone h', hp.2]
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
    rw [sub_zero] at ht
    simp only [profileMap]
    by_cases h₁ : t < 1 / 6
    · exact ⟨i, by rw [(Skein.Encircling.capCurve_cut _ _ i _ (by linarith)).1]⟩
    by_cases h₂ : 5 / 6 < t
    · refine ⟨rowMap D i, ?_⟩
      have h := (Skein.Encircling.capCurve_cut (petalRow a) (-1) i (rowMap D i)
        (show 1 - t ≤ 1 / 3 by linarith)).2
      rw [sub_sub_cancel] at h
      rw [h]
    obtain ⟨-, -, c₄, -⟩ := capCurve_cases (petalRow a) (PlanarMatching.rowMap_ne D i).symm
      (t := t) ⟨by linarith, by linarith⟩
    rcases c₄ with e | e | e
    · exact ⟨i, e⟩
    · exact ⟨rowMap D i, e⟩
    · exfalso
      have h' : (capCurve (petalRow a) (-1) i (rowMap D i) t).2 ≤ -7 := by
        simp only [capCurve] at e ⊢; linarith
      linarith [h7' ▸ hm.monotone h', hp.1]
  · rintro ⟨r, hr⟩
    obtain ⟨H, hH, eH⟩ := intermediate_value_Icc (by norm_num : (-7 : ℝ) ≤ 0)
      hψ.continuous.continuousOn (show p.2 ∈ Icc (petalProfile _ (-7)) (petalProfile _ 0) by
        rw [h7', h0]; exact ⟨hp.1.le, hp.2.le⟩)
    set d := capDepth r (rowMap D r)
    have hcont : Continuous fun t => capHeight d t := by
      unfold capHeight capRound capShare
      exact ((continuous_id.add ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        (((smoothTransition.continuous.comp (by fun_prop)).add
          (smoothTransition.continuous.comp (by fun_prop))).div_const 2))).const_mul 6).add
        (((smoothTransition.continuous.comp (by fun_prop)).mul
          (smoothTransition.continuous.comp (by fun_prop))).const_mul d)
    have hd : 5 ≤ d := by
      simp only [d, capDepth]
      have h1 : (1 : ℝ) ≤ |(r : ℝ) - rowMap D r| := by
        rcases lt_or_gt_of_ne (PlanarMatching.rowMap_ne D r).symm with h | h
        · have : (r : ℝ) + 1 ≤ rowMap D r := by
            exact_mod_cast (show (r : ℕ) + 1 ≤ rowMap D r from h)
          exact le_abs.2 (.inr (by linarith))
        · have : (rowMap D r : ℝ) + 1 ≤ r := by
            exact_mod_cast (show (rowMap D r : ℕ) + 1 ≤ r from h)
          exact le_abs.2 (.inl (by linarith))
      linarith
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4 / 9)
      hcont.continuousOn (show -H ∈ Icc (capHeight d 0) (capHeight d (4 / 9)) by
        have e₀ : capHeight d 0 = 0 := by
          rw [Skein.Encircling.capHeight_of_le d (by norm_num),
            smoothTransition.zero_of_nonpos (by norm_num)]
          ring
        have e₁ : capHeight d (4 / 9) = 8 / 3 + d := by
          rw [Skein.Encircling.capHeight_of_le d le_rfl,
            smoothTransition.one_of_one_le (by norm_num)]
          ring
        rw [e₀, e₁]; constructor <;> linarith [hH.1, hH.2])
    refine ⟨capCurve (petalRow a) (-1) r (rowMap D r) t,
      .inl (mem_iUnion.2 ⟨r, t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩), ?_⟩
    replace et : capHeight d t = -H := et
    simp only [capCurve, profileMap, (Skein.Encircling.capTurn_spec t).2.1 ht.2, mul_zero,
      add_zero, neg_one_mul, ← hr]
    rw [et, neg_neg, eH]

/-! ### The window -/

/-- The chart of a band: a pair of increasing charts of intervals. -/
def bandChart (ξ η : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (ξ z.1, η z.2)

lemma contDiff_bandChart {ξ η : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (bandChart ξ η) := (hξ.comp contDiff_fst).prodMk (hη.comp contDiff_snd)

lemma injective_bandChart {ξ η : ℝ → ℝ} (hξ : StrictMono ξ) (hη : StrictMono η) :
    Injective (bandChart ξ η) := fun _ _ e =>
  Prod.ext (hξ.injective (congrArg Prod.fst e :)) (hη.injective (congrArg Prod.snd e :))

lemma det_bandChart_pos {ξ η : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hη : ContDiff ℝ ∞ η)
    (hξ' : ∀ t, 0 < deriv ξ t) (hη' : ∀ t, 0 < deriv η t) (p : ℝ × ℝ) :
    0 < (fderiv ℝ (bandChart ξ η) p (1, 0)).1 * (fderiv ℝ (bandChart ξ η) p (0, 1)).2 -
      (fderiv ℝ (bandChart ξ η) p (0, 1)).1 * (fderiv ℝ (bandChart ξ η) p (1, 0)).2 := by
  have h := ((hξ.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
    ((hη.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  rw [(show HasFDerivAt (bandChart ξ η) _ p from h).fderiv]
  simpa using mul_pos (hξ' p.1) (hη' p.2)

lemma bandChart_mem_planarRegion {ξ η : ℝ → ℝ}
    (hξ : ∀ t, ξ t ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2))
    (hη : ∀ t, η t ∈ Ioo (-(26 / 25) : ℝ) (-(101 / 100))) (z : ℝ × ℝ) :
    bandChart ξ η z ∈ planarRegion g := by
  obtain ⟨h₁, h₂⟩ := hξ z.1
  obtain ⟨h₃, h₄⟩ := hη z.2
  exact mem_planarRegion.2 ⟨by simp only [bandChart]; nlinarith,
    fun i => by simp only [bandChart]; nlinarith [sq_nonneg (ξ z.1 - 3 * ((i : ℝ) + 1))]⟩

variable {a} {D} {ξ η : ℝ → ℝ}
  (hξs : ContDiff ℝ ∞ ξ) (hξ' : ∀ t, 0 < deriv ξ t)
  (hηs : ContDiff ℝ ∞ η) (hη' : ∀ t, 0 < deriv η t)
  (hξ : ∀ t, ξ t ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2))
  (hη : ∀ t, η t ∈ Ioo (-(26 / 25) : ℝ) (-(101 / 100)))
  {x : Fin (petalSize a) → ℝ} (hx : ∀ r, ξ (x r) = petalRow a r)

/-- The window over the band of a chart. -/
def legWindow : FibreWindow 𝓘(ℝ, ℝ × ℝ) (standardHandlebodyOrientation [g]) (regionProj g) :=
  slabWindow (contDiff_bandChart hξs hηs)
    (injective_bandChart (strictMono_of_deriv_pos hξ') (strictMono_of_deriv_pos hη'))
    (det_bandChart_pos hξs hηs hξ' hη') (bandChart_mem_planarRegion hξ hη)

include hx in
/-- The legs of a net are a flat row of the window. -/
theorem exists_legRow (hx1 : ∀ r, |x r| < 1) {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift (petalNet a D)) :
    IsFlatRow (legWindow hξs hξ' hηs hη' hξ hη)
        (outsideBox (legWindow hξs hξ' hηs hη' hξ hη) L) x ∧
      IsFlatOver (legWindow hξs hξ' hηs hη' hξ hη) L (rowLines x) := by
  set W := legWindow hξs hξ' hηs hη' hξ hη with hW
  have hmx : StrictMono x := fun r r' h => (strictMono_of_deriv_pos hξ').lt_iff_lt.1
    (by rw [hx, hx]; exact strictMono_petalRow a h)
  have hrow : ∀ z, bandChart ξ η z ∈ petalNet a D ↔ z ∈ rowLines x := fun z => by
    rw [mem_petalNet_iff_of_leg a D (show (bandChart ξ η z).2 ∈ _ from
      ⟨by have := (hη z.2).1; simp only [bandChart]; linarith,
        by have := (hη z.2).2; simp only [bandChart]; linarith⟩)]
    exact exists_congr fun r => by
      rw [show (bandChart ξ η z).1 = ξ z.1 from rfl, ← hx]
      exact (strictMono_of_deriv_pos hξ').injective.eq_iff
  have hover : IsFlatOver W L (rowLines x) := by
    rw [hW, legWindow, show rowLines x = bandChart ξ η ⁻¹' petalNet a D from
      Set.ext fun z => (hrow z).symm]
    exact isFlatOver_slabWindow _ _ _ _ hL
  exact ⟨hover.isFlatRow (isRegularShadow_of_support hL) hx1 hmx, hover⟩

include hx in
/-- **The bottom of a realisation.** A link that realises a matching at the legs is flat over a
tangle from no points to the legs, and the petals; in the band this tangle is what the window
shows, and above it there are legs only. -/
theorem exists_legBottom (hx1 : ∀ r, |x r| < 1)
    {L₀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL₀ : (inSpace L₀).support = framed (𝓡 3) (slabMap id) '' planarLift (petalNet a D))
    {E : PlanarMatching (petalSize a) (petalSize a)} {c : ℕ}
    (hL : Realises (legWindow hξs hξ' hηs hη' hξ hη)
      (outsideBox (legWindow hξs hξ' hηs hη' hξ hη) L₀) x E c L) :
    ∃ (lo : ℝ) (U : Set (ℝ × ℝ)), lo < -(4 / 5) ∧
      IsPlanarTangle Fin.elim0 (petalRow a) lo (-(4 / 5)) U (D.comp E) (c + loopCount D E) ∧
      (inSpace L).support =
        framed (𝓡 3) (slabMap id) '' planarLift (U ∪ ⋃ j, ⋃ i, petalStrand a j i) ∧
      (∀ q ∈ U, 3 / 2 < q.1 ∧ q.1 < 3 * g + 3 / 2 ∧ -(3 / 2) ≤ q.2) ∧
      ∃ S, IsFlatOver (legWindow hξs hξ' hηs hη' hξ hη) L S ∧
        ∀ q ∈ U, η (-1) < q.2 → q ∈ bandChart ξ η '' S ∨ ∃ r, q.1 = petalRow a r := by
  set W := legWindow hξs hξ' hηs hη' hξ hη with hW
  obtain ⟨hC, hover₀⟩ := exists_legRow hξs hξ' hηs hη' hξ hη hx hx1 hL₀
  obtain ⟨T, hT, hT1, hS, hout⟩ := hL.exists_isFlatOver (isLineFibred_regionProj g) hC
  have hinj := injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
    (Subtype.val_injective : Injective (Subtype.val : standardHandlebodyUnion [g] → Space))
    fun p => (ManifoldOrientation.bijective_differential_val (I := 𝓡 3)
      (standardHandlebodyUnion [g]) p).1
  have hmη := strictMono_of_deriv_pos hη'
  have hmξ := strictMono_of_deriv_pos hξ'
  set y₀ := η (-1)
  set y₁ := η 1
  have hy : -(21 / 20) < y₀ ∧ y₀ < y₁ ∧ y₁ < -(4 / 5) :=
    ⟨by linarith [(hη (-1)).1], hmη (by norm_num), by linarith [(hη 1).2]⟩
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ -(21 / 20) + 1 / 4 * κ = y₀ :=
    ⟨(y₀ + 21 / 20) * 4, by linarith [hy.1], by ring⟩
  -- the levels above `-21/20` pressed below the band
  set h : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1, min p.2 (-(21 / 20)) + κ * max (p.2 + 21 / 20) 0)
  have hh₀ : ∀ p : ℝ × ℝ, p.2 ≤ -(21 / 20) → h p = p := fun p hp => by
    simp [h, min_eq_left hp, max_eq_right (show p.2 + 21 / 20 ≤ 0 by linarith)]
  have hh₁ : ∀ p : ℝ × ℝ, -(21 / 20) ≤ p.2 → h p = (p.1, -(21 / 20) + κ * (p.2 + 21 / 20)) :=
    fun p hp => by simp [h, min_eq_right hp, max_eq_left (show 0 ≤ p.2 + 21 / 20 by linarith)]
  have hhinj : Injective h := fun p q e => by
    refine Prod.ext (congrArg Prod.fst e :) ?_
    have e' := congrArg Prod.snd e
    rcases le_total p.2 (-(21 / 20)) with hp | hp <;> rcases le_total q.2 (-(21 / 20)) with hq | hq
    · rw [hh₀ p hp, hh₀ q hq] at e'; exact e'
    · rw [hh₀ p hp, hh₁ q hq] at e'; simp at e'; nlinarith
    · rw [hh₁ p hp, hh₀ q hq] at e'; simp at e'; nlinarith
    · rw [hh₁ p hp, hh₁ q hq] at e'; simp at e'; exact e'.resolve_right hκ0.ne'
  obtain ⟨lo, hlo, hlo'⟩ : ∃ lo, lo = petalProfile (petalSize a) (-(5 * petalSize a + 4)) ∧
      lo < -(4 / 5) := ⟨_, rfl, by
    rw [← (petalProfile_spec (petalSize a)).2.2.2.2.1]
    exact strictMono_petalProfile _ (by linarith [(Nat.cast_nonneg (petalSize a) : (0 : ℝ) ≤ _)])⟩
  have hend : ∀ r, h (petalRow a r, -(4 / 5)) = (petalRow a r, y₀) := fun r => by
    rw [hh₁ _ (by norm_num)]; exact Prod.ext rfl (by simp; linarith)
  have hlow :
      IsPlanarTangle Fin.elim0 (petalRow a) (h (0, lo)).2 y₀ (h '' petalBottom a D) D 0 := by
    have hb := isPlanarTangle_petalBottom a D
    rw [← hlo] at hb
    refine hb.image (by fun_prop) hhinj (fun i => i.elim0) hend fun p hp => ?_
    have hmono : StrictMono fun t : ℝ => min t (-(21 / 20)) + κ * max (t + 21 / 20) 0 := by
      intro s t hst
      rcases le_total s (-(21 / 20)) with hs | hs <;> rcases le_total t (-(21 / 20)) with ht | ht
      · simp [min_eq_left hs, min_eq_left ht, max_eq_right (show s + 21 / 20 ≤ 0 by linarith),
          max_eq_right (show t + 21 / 20 ≤ 0 by linarith)]; linarith
      · simp [min_eq_left hs, min_eq_right ht, max_eq_right (show s + 21 / 20 ≤ 0 by linarith),
          max_eq_left (show 0 ≤ t + 21 / 20 by linarith)]; nlinarith
      · linarith
      · simp [min_eq_right hs, min_eq_right ht, max_eq_left (show 0 ≤ s + 21 / 20 by linarith),
          max_eq_left (show 0 ≤ t + 21 / 20 by linarith)]; nlinarith
    refine ⟨⟨hmono.monotone hp.1, ?_⟩, fun e => hmono.injective e, fun e => ?_⟩
    · exact (hmono.monotone hp.2).trans (congrArg Prod.snd (hh₁ (0, -(4 / 5)) (by norm_num))
        |>.trans (by simp; linarith)).le
    · exact hmono.injective (e.trans ((congrArg Prod.snd (hh₁ (0, -(4 / 5)) (by norm_num))
        |>.trans (by simp; linarith)).symm))
  have hband : IsPlanarTangle (petalRow a) (petalRow a) y₀ y₁ (bandChart ξ η '' T) E c :=
    hT.image (contDiff_bandChart hξs hηs).continuous (injective_bandChart hmξ hmη)
      (fun r => Prod.ext (hx r) rfl) (fun r => Prod.ext (hx r) rfl) fun p hp =>
      ⟨⟨hmη.monotone hp.1, hmη.monotone hp.2⟩, fun e => hmη.injective e,
        fun e => hmη.injective e⟩
  have hlo₀ : (h (0, lo)).2 < y₀ := by
    rcases le_total lo (-(21 / 20)) with hl | hl
    · rw [hh₀ _ hl]; exact hl.trans_lt hy.1
    · rw [hh₁ _ hl]; simp; nlinarith
  have hrow := (strictMono_petalRow a).injective
  have hall := (hlow.stack hlo₀ hy.2.1 hrow hband).stack (hlo₀.trans hy.2.1) hy.2.2 hrow
    (Skein.BoxAlgebra.isPlanarTangle_segments hrow hy.2.2)
  rw [PlanarMatching.comp_id, PlanarMatching.loopCount_id_right, add_zero, add_zero,
    zero_add] at hall
  refine ⟨_, _, (hlo₀.trans hy.2.1).trans hy.2.2, hall, ?_, ?_, _, hS, ?_⟩
  · have hleg : ∀ {q : ℝ × ℝ}, q.2 ∈ Ioo (-(21 / 20) : ℝ) 0 →
        (q ∈ petalNet a D ↔ ∃ r, q.1 = petalRow a r) := fun {q} hq =>
      mem_petalNet_iff_of_leg a D hq
    -- the framed points seen in space
    have hsup : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift
        ((petalNet a D \ bandChart ξ η '' square) ∪
          bandChart ξ η '' ((T ∪ rowTails x) ∩ square)) := by
      rw [inSpace, FramedLink.support_map, hS.holdsInBox.2, image_union, hout]
      conv_rhs => rw [planarLift_union, image_union]
      congr 1
      · ext y
        constructor
        · rintro ⟨z, ⟨hz, hb⟩, rfl⟩
          obtain ⟨q, hq, e⟩ := hL₀.subset (show tangentMap (𝓡 3) (𝓡 3) Subtype.val z ∈
            (inSpace L₀).support by
              rw [inSpace, FramedLink.support_map]; exact mem_image_of_mem _ hz)
          refine ⟨q, ⟨⟨hq.1, ?_⟩, hq.2⟩, e⟩
          rintro ⟨w, hw, ew⟩
          refine hb ⟨flatPt w, Skein.BoxAlgebra.flatPt_mem_modelBox_iff.2 hw, Subtype.ext ?_⟩
          have e' := congrArg TotalSpace.proj e
          simp [framed, tangentMap] at e'
          rw [← e']
          show (slabSpace (bandChart_mem_planarRegion hξ hη) (flatPt w) : Space) = _
          rw [coe_slabSpace]
          ext i
          fin_cases i <;> simp [flatPt, Skein.Encircling.graphPt, ew, hq.2.1]
        · rintro ⟨q, ⟨⟨hq, hn⟩, hq'⟩, rfl⟩
          have hm := hL₀.symm.subset (mem_image_of_mem (framed (𝓡 3) (slabMap id))
            (show q ∈ planarLift (petalNet a D) from ⟨hq, hq'⟩))
          rw [inSpace, FramedLink.support_map] at hm
          obtain ⟨z, hz, e⟩ := hm
          refine ⟨z, ⟨hz, fun ⟨w, hw, ew⟩ => hn ⟨(w 0, w 1), ⟨hw 0, hw 1⟩, ?_⟩⟩, e⟩
          have e' := congrArg TotalSpace.proj e
          simp [framed, tangentMap, ← ew, legWindow] at e'
          have e0 := congrArg (fun v : Space => v 0) e'
          have e1 := congrArg (fun v : Space => v 1) e'
          simp [slabWindow] at e0 e1
          exact Prod.ext e0 e1
      · have hbox : Skein.Encircling.inBox (planarLift (T ∪ rowTails x)) =
            planarLift ((T ∪ rowTails x) ∩ square) := by
          ext q
          exact ⟨fun ⟨⟨h₁, h₂, h₃⟩, hb⟩ => ⟨⟨h₁, hb 0, hb 1⟩, h₂, h₃⟩,
            fun ⟨⟨h₁, hb0, hb1⟩, h₂, h₃⟩ => ⟨⟨h₁, h₂, h₃⟩, fun i => by
              fin_cases i
              exacts [hb0, hb1, by simp [h₂]]⟩⟩
        rw [hbox, legWindow]
        exact framed_image_slabWindow _ _ _ _ _
    rw [hsup]
    refine congrArg _ (congrArg planarLift ?_)
    have hb := isPlanarTangle_petalBottom a D
    rw [← hlo] at hb
    have hstr : ∀ {q : ℝ × ℝ}, (q ∈ ⋃ j, ⋃ i, petalStrand a j i) → -(4 / 5) ≤ q.2 := by
      intro q hq
      obtain ⟨j, i, ((⟨-, hy, -⟩ | hq) | ⟨-, hy, -⟩)⟩ := mem_iUnion₂.1 hq
      exacts [hy, le_trans (by norm_num) (petalCap_cases hq).2.1.1, hy]
    have hbot : ∀ {q : ℝ × ℝ}, q ∈ petalBottom a D → q.2 ≤ -(4 / 5) := fun hq => (hb.level_mem hq).2
    have hends : ∀ r, (petalRow a r, -(4 / 5)) ∈ petalBottom a D := fun r => by
      obtain ⟨K, O, hU, hK, -⟩ := hb.exists_pieces
      exact hU ▸ .inl (mem_iUnion.2 ⟨.inr r, by simpa [Skein.stripEnd] using (hK (.inr r)).2.2.1⟩)
    have hpress : ∀ q : ℝ × ℝ, q ∈ h '' petalBottom a D ↔ q ∈ petalNet a D ∧ q.2 ≤ y₀ := by
      intro q
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' : p ∈ petalNet a D := petalNet_eq a D ▸ .inl hp
        rcases le_or_gt p.2 (-(21 / 20)) with hl | hl
        · rw [hh₀ p hl]; exact ⟨hp', hl.trans hy.1.le⟩
        · obtain ⟨r, hr⟩ := (hleg ⟨hl, by linarith [hbot hp]⟩).1 hp'
          have hz : (h p).2 ∈ Ioc (-(21 / 20)) y₀ := by
            rw [hh₁ p hl.le]; simp only [mem_Ioc]
            constructor <;> nlinarith [hbot hp]
          exact ⟨(hleg ⟨hz.1, by linarith [hz.2, hy.2.1, hy.2.2]⟩).2
            ⟨r, by rw [hh₁ p hl.le]; exact hr⟩, hz.2⟩
      · rintro ⟨hq, hq₀⟩
        rcases le_or_gt q.2 (-(21 / 20)) with hl | hl
        · refine ⟨q, ?_, hh₀ q hl⟩
          rw [petalNet_eq] at hq
          exact hq.resolve_right fun hs => by linarith [hstr hs]
        · obtain ⟨r, hr⟩ := (hleg ⟨hl, by linarith [hy.2.1, hy.2.2]⟩).1 hq
          set t := -(21 / 20) + (q.2 + 21 / 20) / κ
          have hk : 0 < (q.2 + 21 / 20) / κ := div_pos (by linarith) hκ0
          have hk' : (q.2 + 21 / 20) / κ ≤ 1 / 4 := by
            rw [div_le_iff₀ hκ0]; linarith
          refine ⟨(q.1, t), ?_, ?_⟩
          · rcases (show t ≤ -(4 / 5) by simp only [t]; linarith).lt_or_eq with ht | ht
            · have hm := (hleg (q := (q.1, t)) ⟨by simp only [t]; linarith,
                by simp only [t]; linarith⟩).2 ⟨r, hr⟩
              rw [petalNet_eq] at hm
              exact hm.resolve_right fun hs => absurd (hstr hs) (not_le.2 ht)
            · rw [ht, hr]; exact hends r
          · rw [hh₁ _ (by simp only [t]; linarith)]
            refine Prod.ext rfl ?_
            simp only [t]
            field_simp
            ring
    have hband : ∀ u : ℝ × ℝ, u.2 ∈ Icc (-1 : ℝ) 1 →
        (bandChart ξ η u).2 ∈ Icc y₀ y₁ := fun u hu => ⟨hmη.monotone hu.1, hmη.monotone hu.2⟩
    ext q
    simp only [mem_union, mem_sdiff, Skein.BoxAlgebra.mem_segments, hpress]
    constructor
    · rintro (⟨hq, hn⟩ | ⟨u, ⟨hu, hu'⟩, rfl⟩)
      · rcases le_or_gt q.2 y₀ with h₀ | h₀
        · exact .inl (.inl (.inl ⟨hq, h₀⟩))
        rcases lt_or_ge q.2 y₁ with h₁ | h₁
        · exfalso
          obtain ⟨r, hr⟩ := (hleg ⟨by linarith [hy.1], by linarith [hy.2.2]⟩).1 hq
          obtain ⟨v, hv, ev⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
            hηs.continuous.continuousOn (⟨h₀, h₁⟩ : q.2 ∈ Ioo (η (-1)) (η 1))
          exact hn ⟨(x r, v), ⟨hx1 r, abs_lt.2 hv⟩, Prod.ext ((hx r).trans hr.symm) ev⟩
        rcases le_or_gt q.2 (-(4 / 5)) with h₂ | h₂
        · obtain ⟨r, hr⟩ := (hleg ⟨by linarith [hy.1, hy.2.1], by linarith⟩).1 hq
          exact .inl (.inr ⟨⟨h₁, h₂⟩, r, hr⟩)
        · rw [petalNet_eq] at hq
          exact .inr (hq.resolve_left fun hb' => by linarith [hbot hb'])
      · rcases hu with hu | hu
        · exact .inl (.inl (.inr ⟨u, hu, rfl⟩))
        · exact absurd hu.1 (not_le.2 hu'.2)
    · rintro (((⟨hq, h₀⟩ | ⟨u, hu, rfl⟩) | ⟨⟨h₁, h₂⟩, r, hr⟩) | hq)
      · exact .inl ⟨hq, fun ⟨u, hu, e⟩ =>
          absurd h₀ (not_le.2 (e ▸ hmη (abs_lt.1 hu.2).1))⟩
      · obtain ⟨l₀, l₁⟩ := hT.level_mem hu
        have hcase : ∀ r, u.1 = x r → |u.2| = 1 → bandChart ξ η u ∈
            petalNet a D \ bandChart ξ η '' square := fun r er el => by
          obtain ⟨b₀, b₁⟩ := hband u ⟨l₀, l₁⟩
          refine ⟨(hleg ⟨by linarith [hy.1], by linarith [hy.2.2]⟩).2 ⟨r, ?_⟩, ?_⟩
          · rw [← hx, ← er]; rfl
          · rintro ⟨v, hv, ev⟩
            obtain rfl := injective_bandChart hmξ hmη ev
            exact absurd el hv.2.ne
        rcases l₀.lt_or_eq with l₀ | l₀
        · rcases l₁.lt_or_eq with l₁ | l₁
          · exact .inr ⟨u, ⟨.inl hu, hT1 u hu, abs_lt.2 ⟨l₀, l₁⟩⟩, rfl⟩
          · obtain ⟨r, hr⟩ := hT.eq_high (by norm_num) hu l₁
            exact .inl (hcase r (by rw [hr]) (by rw [l₁, abs_one]))
        · obtain ⟨r, hr⟩ := hT.eq_low (by norm_num) hu l₀.symm
          exact .inl (hcase r (by rw [hr]) (by rw [← l₀, abs_neg, abs_one]))
      · refine .inl ⟨(hleg ⟨by linarith [hy.1, hy.2.1], by linarith⟩).2 ⟨r, hr⟩, ?_⟩
        rintro ⟨u, hu, e⟩
        exact absurd h₁ (not_le.2 (e ▸ hmη (abs_lt.1 hu.2).2))
      · refine .inl ⟨petalNet_eq a D ▸ .inr hq, ?_⟩
        rintro ⟨u, hu, e⟩
        have hh : q.2 < y₁ := e ▸ hmη (abs_lt.1 hu.2).2
        linarith [hstr hq, hy.2.2]
  · intro q hq
    have hrow' : ∀ r, 3 / 2 < petalRow a r := fun r => by
      obtain ⟨j, s', i, rfl⟩ := PlanarMatching.exists_petalPlace a r
      have h1 := legX_mem a j i
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      simp only [petalCentre, mem_Ioo] at h1
      rw [petalRow_place]
      cases s' <;> linarith
    rcases hq with (⟨p, hp, rfl⟩ | ⟨u, hu, rfl⟩) | hq
    · obtain ⟨w, hw, rfl⟩ := id hp
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨⟨s0, s1⟩, -⟩ := Skein.Encircling.capTurn_spec t
      have hp' : profileMap (petalSize a) (capCurve (petalRow a) (-1) i (rowMap D i) t) ∈
          petalNet a D := petalNet_eq a D ▸ .inl hp
      refine ⟨?_, (mem_petalNet_bounds hp').2.1.trans (by linarith), ?_⟩
      · show 3 / 2 < petalRow a i + (petalRow a (rowMap D i) - petalRow a i) * capTurn t
        have hc := (convex_Ioi (3 / 2 : ℝ)) (hrow' i) (hrow' (rowMap D i)) (sub_nonneg.2 s1) s0
          (sub_add_cancel _ _)
        simp only [smul_eq_mul, mem_Ioi] at hc
        linarith
      · have hb' := abs_le.1 (mem_petalNet_bounds hp').2.2.1
        rcases le_total (profileMap (petalSize a) (capCurve (petalRow a) (-1) i (rowMap D i) t)).2
          (-(21 / 20)) with hl | hl
        · rw [hh₀ _ hl]; exact hb'.1
        · rw [hh₁ _ hl]; simp only; nlinarith
    · exact ⟨(hξ u.1).1, (hξ u.1).2, by simp only [bandChart]; linarith [(hη u.2).1]⟩
    · obtain ⟨⟨h₁, -⟩, r, hr⟩ := Skein.BoxAlgebra.mem_segments.1 hq
      exact ⟨hr ▸ hrow' r, by linarith [(petalRow_clear a r).2.1], by linarith [hy.1, hy.2.1]⟩
  · rintro q ((⟨p, hp, rfl⟩ | ⟨u, hu, rfl⟩) | hq) hq'
    · exfalso
      have hp' := ((isPlanarTangle_petalBottom a D).level_mem hp).2
      have := hq'
      rcases le_total p.2 (-(21 / 20)) with hl | hl
      · rw [hh₀ p hl] at this; linarith [hy.1]
      · rw [hh₁ p hl] at this; simp only at this; nlinarith
    · exact .inl ⟨u, .inl hu, rfl⟩
    · exact .inr (Skein.BoxAlgebra.mem_segments.1 hq).2

end Canon.BHMVPlanar

end
