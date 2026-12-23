/-
A half-twisted band and a flat band with the same ends in a thickened Möbius band.
-/
import Canon.Lemmas.Skein.HalfTwistBand
import Canon.Models.ClosedMobiusBand
import Canon.Skein.MarkedLink
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Bands in a thickened Möbius band

The half-twisted band of the thickened half-plane lies over a strip of width two, of which the
closed Möbius band is a quotient.  There its two ends are also the ends of a flat band, which runs
straight across.  Still the half-twisted band is not untwisted: a deformation of it lifts to the
strip, where no flat band has its ends.

## Main results

* `Skein.MobiusBand.isBandSystem_twisted`, `isBandSystem_straight`, `isFlatBand_straight`,
  `straight_eq_twisted`: the two bands.
* `Skein.MobiusBand.not_isUntwistedBand_twisted`: the half-twisted one is not untwisted.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Skein.MobiusBand

open Canon.Models.MobiusBand Canon.Models.ClosedMobiusBand HalfPlaneBand

/-- The plane covers the open Möbius band. -/
theorem isCoveringMap_mk : IsCoveringMap mk := by
  let _ : AddAction ℤ (ℝ × ℝ) :=
    { vadd := deck
      zero_vadd := deck_zero
      add_vadd := fun m n p => (congrArg (deck · p) (add_comm m n)).trans (deck_deck m n p).symm }
  have h : IsAddQuotientCoveringMap mk ℤ :=
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      continuous_const_vadd := continuous_deck
      apply_eq_iff_mem_orbit := fun {p q} => eq_comm.trans <| mk_eq_mk.trans
        ⟨fun ⟨n, h⟩ => ⟨n, h.symm⟩, fun ⟨n, h⟩ => ⟨n, h.symm⟩⟩
      disjoint := fun p => ⟨Canon.Models.MobiusBand.strip p.1,
        (isOpen_strip p.1).mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩,
        fun n => by
          rintro ⟨_, ⟨q, hq, rfl⟩, hq'⟩
          have h := injOn_mk p.1 hq hq' (mk_eq_mk.2 ⟨n, rfl⟩)
          exact (deck_inj ((deck_zero q).trans h)).symm⟩ }
  exact h.isCoveringMap

/-- The strip that covers the closed Möbius band. -/
def closedStrip : Set (ℝ × ℝ) := {p | |p.2| ≤ 1}

/-- The coordinates of the strip near the line `t = a`, on the closed Möbius band. -/
def coord (a : ℝ) (x : ClosedBand) : ℝ × ℝ := chart a (val x)

theorem mk_coord {a : ℝ} {x : ClosedBand} (hx : val x ∈ (chart a).source) :
    mk (coord a x) = val x :=
  (chart a).left_inv hx

theorem exists_mem_source {a : ℝ} {x : ClosedBand} (hx : val x ∈ (chart a).source) :
    ∃ b, x ∈ (cchart a b).source := by
  have h : |(chart a (val x)).2| ≤ 1 := (mk_mem_K_iff _).1 ((mk_coord hx).symm ▸ x.2)
  rcases le_total (chart a (val x)).2 0 with h' | h'
  · exact ⟨true, hx, by rw [sg_true]; linarith⟩
  · exact ⟨false, hx, by rw [sg_false]; linarith⟩

theorem mem_maximalAtlas (a : ℝ) (b : Bool) :
    cchart a b ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ ClosedBand :=
  IsManifold.subset_maximalAtlas (show cchart a b ∈ atlas (EuclideanHalfSpace 2) ClosedBand from
    ⟨(a, b), rfl⟩)

/-- The coordinates are smooth. -/
theorem contMDiffAt_coord {a : ℝ} {x : ClosedBand} (hx : val x ∈ (chart a).source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (coord a) x := by
  obtain ⟨b, hb⟩ := exists_mem_source hx
  have h : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y => psiInv b (cchart a b y).val)
      (cchart a b).source :=
    (contDiff_psiInv b).contMDiff.comp_contMDiffOn ((𝓡∂ 2).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas a b)))
  refine (h.congr fun y hy => ?_).contMDiffAt ((cchart a b).open_source.mem_nhds hb)
  have h1 : |(chart a (val y)).2| ≤ 1 := (mk_mem_K_iff _).1 ((mk_coord hy.1).symm ▸ y.2)
  show coord a y = psiInv b ((𝓡∂ 2).symm (psi b (chart a (val y)))).val
  rw [val_symm (psi_zero_nonneg b h1), psiInv_psi]
  rfl

/-- The projection of the strip is smooth. -/
theorem contMDiffOn_cmk : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ cmk closedStrip := by
  intro p hp
  obtain ⟨b, hb⟩ : ∃ b, sg b * p.2 < 1 := by
    rcases le_total p.2 0 with h' | h'
    · exact ⟨true, by rw [sg_true]; linarith⟩
    · exact ⟨false, by rw [sg_false]; linarith⟩
  have h0 := psi_zero_nonneg b hp
  have h1 : (𝓡∂ 2).symm (psi b p) ∈ (cchart p.1 b).target := by
    show (((𝓡∂ 2).symm (psi b p)).val 0 < 2 ∧ ((𝓡∂ 2).symm (psi b p)).val 1 ∈
      Ioo (p.1 - 1 / 2) (p.1 + 1 / 2))
    rw [val_symm h0, psi_zero, psi_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h2 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (cchart p.1 b).symm ((𝓡∂ 2).symm (psi b p)) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas p.1 b)).contMDiffAt
      ((cchart p.1 b).open_target.mem_nhds h1)
  have h3 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => (𝓡∂ 2).symm (psi b q)) closedStrip p :=
    ((𝓡∂ 2).contMDiffOn_symm (psi b p) (by
      rw [range_modelWithCornersEuclideanHalfSpace]; exact h0)).comp p
      (contDiff_psi b).contMDiff.contMDiffAt.contMDiffWithinAt fun q hq => by
        rw [range_modelWithCornersEuclideanHalfSpace]; exact psi_zero_nonneg b hq
  refine (h2.comp_contMDiffWithinAt p h3).congr (fun q hq => ?_) ?_
  · show cmk q = cmk (psiInv b ((𝓡∂ 2).symm (psi b q)).val)
    rw [val_symm (psi_zero_nonneg b hq), psiInv_psi]
  · show cmk p = cmk (psiInv b ((𝓡∂ 2).symm (psi b p)).val)
    rw [val_symm h0, psiInv_psi]

theorem coord_cmk {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    (ha : p ∈ Canon.Models.MobiusBand.strip a) : coord a (cmk p) = p := by
  rw [coord, val_cmk hp, chart_mk a ha]

theorem cmk_mem_source {p : ℝ × ℝ} (hp : p ∈ closedStrip) : val (cmk p) ∈ (chart p.1).source := by
  rw [val_cmk hp]
  exact ⟨p, ⟨⟨by linarith, by linarith⟩, trivial⟩, rfl⟩

section Coordinates

variable {φ : ℝ × ℝ → ℝ × ℝ} {φ' : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ}

theorem mdifferentiableWithinAt_cmk (hp : p ∈ bandRect) (hφ : HasFDerivWithinAt φ φ' bandRect p)
    (hS : MapsTo φ bandRect closedStrip) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => cmk (φ q)) bandRect p :=
  ((contMDiffOn_cmk (φ p) (hS hp)).mdifferentiableWithinAt (by simp)).comp p
    hφ.hasMFDerivWithinAt.mdifferentiableWithinAt hS

/-- The derivative of a map to the band vanishes only where that of its coordinates does. -/
theorem eq_zero_of_mfderivWithin (hp : p ∈ bandRect) (hφ : HasFDerivWithinAt φ φ' bandRect p)
    (hS : MapsTo φ bandRect closedStrip) {v : ℝ × ℝ}
    (hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => cmk (φ q)) bandRect p v = 0) : φ' v = 0 := by
  have hM := (mdifferentiableWithinAt_cmk hp hφ hS).hasMFDerivWithinAt
  have hc := ((contMDiffAt_coord (cmk_mem_source (hS hp))).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := hc.comp_hasMFDerivWithinAt p hM
  have ha : φ p ∈ Canon.Models.MobiusBand.strip (φ p).1 := ⟨⟨by linarith, by linarith⟩, trivial⟩
  have h2 := hφ.hasMFDerivWithinAt.congr_of_eventuallyEq
    (f₁ := coord (φ p).1 ∘ fun q => cmk (φ q)) (by
      filter_upwards [hφ.continuousWithinAt.eventually ((isOpen_strip _).mem_nhds ha),
        self_mem_nhdsWithin] with q hq hq'
      exact coord_cmk (hS hq') hq) (coord_cmk (hS hp) ha)
  refine (DFunLike.congr_fun ((uniqueMDiffOn_bandRect p hp).eq h2 h1) v).trans ?_
  show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (coord (φ p).1) (cmk (φ p))
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => cmk (φ q)) bandRect p v) = 0
  rw [hv, map_zero]

theorem injective_mfderivWithin_cmk (hp : p ∈ bandRect) (hφ : HasFDerivWithinAt φ φ' bandRect p)
    (hS : MapsTo φ bandRect closedStrip) (h : ∀ v, φ' v = 0 → v = 0) : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => cmk (φ q)) bandRect p) :=
  (injective_iff_map_eq_zero _).2 fun v hv => h v (eq_zero_of_mfderivWithin hp hφ hS hv)

/-- **Embedded rectangles in the thickened band**, given by coordinates and heights. -/
theorem isBandSystem_cmk {ζ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hζ : ContDiff ℝ ∞ ζ)
    (hS : MapsTo φ bandRect closedStrip)
    (hb : ∀ p ∈ bandRect, |(φ p).2| = 1 ↔ p.1 = 0 ∨ p.1 = 1)
    (hd : ∀ p ∈ bandRect, ∀ v, fderiv ℝ φ p v = 0 → fderiv ℝ ζ p v = 0 → v = 0)
    (hi : ∀ p ∈ bandRect, ∀ q ∈ bandRect, ζ p = ζ q → ∀ n : ℤ, φ q = deck n (φ p) → p = q) :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → ClosedBand × ℝ)
      (fun _ : Fin 1 => fun p => (cmk (φ p), ζ p)) := by
  refine isBandSystem_single (fun p hp => ((contMDiffOn_cmk.comp hφ.contMDiff.contMDiffOn hS) p
    hp).prodMk hζ.contMDiff.contMDiffAt.contMDiffWithinAt) (fun p hp => ?_)
    (fun p hp q hq h => ?_) fun p hp => ?_
  · have h1 := (hφ.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt (s := bandRect)
    have h2 := (hζ.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt (s := bandRect)
    have h3 := ((mdifferentiableWithinAt_cmk hp h1 hS).hasMFDerivWithinAt.prodMk
      h2.hasMFDerivWithinAt).mfderivWithin (uniqueMDiffOn_bandRect p hp)
    rw [h3]
    refine (injective_iff_map_eq_zero _).2 fun v hv => hd p hp v ?_ (congrArg Prod.snd hv)
    exact eq_zero_of_mfderivWithin hp h1 hS (congrArg Prod.fst hv)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 := congrArg val h1
    rw [val_cmk (hS hp), val_cmk (hS hq)] at h3
    obtain ⟨n, hn⟩ := mk_eq_mk.1 h3
    exact hi p hp q hq h2 n hn
  · rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact (and_iff_left trivial).trans
      ((mem_boundary_iff_of_mk (val_cmk (hS hp)).symm).trans (hb p hp))

end Coordinates

/-- The coordinates of the half-twisted band, a half-plane coordinate pair `(x, y)` being the point
`(y / 2, x - 1)` of the strip. -/
def twistCoord (p : ℝ × ℝ) : ℝ × ℝ := (twY p / 2, twX p - 1)

/-- **The half-twisted band across the Möbius band.** -/
def twisted (p : ℝ × ℝ) : ClosedBand × ℝ := (cmk (twistCoord p), twZ p)

/-- The coordinates of the straight band. -/
def straightCoord (p : ℝ × ℝ) : ℝ × ℝ := (-(7 / 16) - p.2 / 8, 2 * p.1 - 1)

/-- **The flat band** straight across the Möbius band. -/
def straight (p : ℝ × ℝ) : ClosedBand × ℝ := (cmk (straightCoord p), 0)

theorem twist_sq {p : ℝ × ℝ} (hp : p ∈ bandRect) : twX p ^ 2 + twY p ^ 2 ≤ (11 / 8) ^ 2 := by
  have h1 := rho_ge (bandRect_snd hp).1
  have h2 := rho_le (bandRect_snd hp).2
  have h3 := Real.cos_le_one (Real.pi * p.1)
  have h4 := Real.neg_one_le_cos (Real.pi * p.1)
  have h5 := tw_radius_pos hp
  have h6 : 1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1) ≤ 11 / 8 := by nlinarith
  have h7 : twX p ^ 2 + twY p ^ 2 = (1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1)) ^ 2 := by
    rw [twX_eq, twY_eq]
    linear_combination (1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1)) ^ 2 *
      Real.sin_sq_add_cos_sq (Real.pi * p.1)
  rw [h7]
  exact pow_le_pow_left₀ h5.le h6 2

theorem contDiff_twistCoord : ContDiff ℝ ∞ twistCoord :=
  (contDiff_twY.div_const 2).prodMk (contDiff_twX.sub contDiff_const)

theorem mapsTo_twistCoord : MapsTo twistCoord bandRect closedStrip := fun p hp => by
  have h1 := twX_nonneg hp
  have h2 := twist_sq hp
  show |twX p - 1| ≤ 1
  exact abs_le.2 ⟨by linarith, by nlinarith [sq_nonneg (twY p)]⟩

/-- The half-twisted band is an embedded rectangle with its ends on the boundary. -/
theorem isBandSystem_twisted :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → ClosedBand × ℝ)
      (fun _ : Fin 1 => twisted) := by
  refine isBandSystem_cmk contDiff_twistCoord contDiff_twZ mapsTo_twistCoord (fun p hp => ?_)
    (fun p hp v h1 h2 => ?_) fun p hp q hq h n hn => ?_
  · rw [← twX_eq_zero_iff hp, abs_eq zero_le_one]
    have h2 := twist_sq hp
    constructor
    · rintro (h | h)
      · have : twX p = 2 := by simp only [twistCoord] at h; linarith
        nlinarith [sq_nonneg (twY p)]
      · simp only [twistCoord] at h; linarith
    · intro h
      exact Or.inr (by simp only [twistCoord, h]; norm_num)
  · have h3 : HasFDerivAt twistCoord (((2 : ℝ)⁻¹ • twY' p).prod (twX' p)) p := by
      refine HasFDerivAt.prodMk ?_ ((hasFDerivAt_twX p).sub_const 1)
      simpa [div_eq_inv_mul] using (hasFDerivAt_twY p).const_mul (2 : ℝ)⁻¹
    rw [h3.fderiv] at h1
    rw [(hasFDerivAt_twZ p).fderiv] at h2
    have h4 : (2 : ℝ)⁻¹ * twY' p v = 0 := congrArg Prod.fst h1
    exact tw_deriv_injective (tw_radius_pos hp).ne' v (congrArg Prod.snd h1)
      ((mul_eq_zero.1 h4).resolve_left (by norm_num)) h2
  · have h1 : twY q / 2 = twY p / 2 + n := congrArg Prod.fst hn
    have h2 : twX q - 1 = (-1 : ℝ) ^ n * (twX p - 1) := congrArg Prod.snd hn
    have h3 := twist_sq hp
    have h4 := twist_sq hq
    rcases eq_or_ne n 0 with rfl | h0
    · simp only [Int.cast_zero, add_zero, zpow_zero, one_mul] at h1 h2
      refine (isBandSystem_twistBand.2.2.2.1 0 0 p hp q hq (Prod.ext ?_ h)).2
      rw [twistBand_fst, twistBand_fst, show twX p = twX q by linarith,
        show twY p = twY q by linarith]
    · exfalso
      have h5 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast (by have := Int.one_le_abs h0; nlinarith [sq_abs n] : 1 ≤ n ^ 2)
      have h6 : twY q = twY p + 2 * n := by linarith
      rcases Int.even_or_odd n with he | ho
      · obtain ⟨m, rfl⟩ := he
        have hm : m ≠ 0 := by rintro rfl; exact h0 rfl
        have h7 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
          exact_mod_cast (by have := Int.one_le_abs hm; nlinarith [sq_abs m] : 1 ≤ m ^ 2)
        push_cast at h6
        have h8 : (twY q - twY p) ^ 2 = 16 * (m : ℝ) ^ 2 := by rw [h6]; ring
        nlinarith [sq_nonneg (twY q + twY p), sq_nonneg (twX p), sq_nonneg (twX q)]
      · rw [ho.neg_one_zpow] at h2
        have h7 : twX q + twX p = 2 := by linarith
        have h8 : (twY q - twY p) ^ 2 = 4 * (n : ℝ) ^ 2 := by rw [h6]; ring
        nlinarith [sq_nonneg (twY q + twY p), sq_nonneg (twX q - twX p)]

theorem mapsTo_straightCoord : MapsTo straightCoord bandRect closedStrip := fun p hp => by
  show |2 * p.1 - 1| ≤ 1
  exact abs_le.2 ⟨by linarith [(bandRect_fst hp).1], by linarith [(bandRect_fst hp).2]⟩

theorem contDiff_straightCoord : ContDiff ℝ ∞ straightCoord := by
  unfold straightCoord
  fun_prop

theorem eq_zero_of_fderiv_straightCoord (p v : ℝ × ℝ) (h : fderiv ℝ straightCoord p v = 0) :
    v = 0 := by
  have h3 : HasFDerivAt straightCoord ((-((8 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    refine HasFDerivAt.prodMk ?_ ((hasFDerivAt_fst.const_mul 2).sub_const 1)
    simpa [div_eq_inv_mul] using
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (8 : ℝ)⁻¹).const_sub (-(7 / 16))
  rw [h3.fderiv] at h
  have h1 : -((8 : ℝ)⁻¹ * v.2) = 0 := congrArg Prod.fst h
  have h2 : 2 * v.1 = 0 := congrArg Prod.snd h
  exact Prod.ext (by simpa using h2) (by simpa using h1)

/-- The straight band is an embedded rectangle with its ends on the boundary. -/
theorem isBandSystem_straight :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → ClosedBand × ℝ)
      (fun _ : Fin 1 => straight) := by
  refine isBandSystem_cmk contDiff_straightCoord contDiff_const mapsTo_straightCoord
    (fun p hp => ?_) (fun p hp v h1 _ => eq_zero_of_fderiv_straightCoord p v h1)
    fun p hp q hq _ n hn => ?_
  · rw [abs_eq zero_le_one]
    simp only [straightCoord]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by rw [h]; norm_num)
      · exact Or.inl (by rw [h]; norm_num)
  · have h1 : -(7 / 16) - q.2 / 8 = -(7 / 16) - p.2 / 8 + n := congrArg Prod.fst hn
    have h2 : 2 * q.1 - 1 = (-1 : ℝ) ^ n * (2 * p.1 - 1) := congrArg Prod.snd hn
    have h3 := bandRect_snd hp
    have h4 := bandRect_snd hq
    have h5 : (n : ℝ) < 1 := by linarith
    have h6 : (-1 : ℝ) < n := by linarith
    obtain rfl : n = 0 := by
      have h5' : n < 1 := by exact_mod_cast h5
      have h6' : -1 < n := by exact_mod_cast h6
      omega
    simp only [Int.cast_zero, add_zero, zpow_zero, one_mul] at h1 h2
    exact Prod.ext (by linarith) (by linarith)

/-- The straight band is flat. -/
theorem isFlatBand_straight : IsFlatBand (𝓡∂ 2) straight := fun p hp =>
  injective_mfderivWithin_cmk hp
    (contDiff_straightCoord.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
    mapsTo_straightCoord fun v h => eq_zero_of_fderiv_straightCoord p v h

/-- The two bands have the same ends. -/
theorem straight_eq_twisted {p : ℝ × ℝ} (hp : p ∈ bandRect) (h : p.1 = 0 ∨ p.1 = 1) :
    straight p = twisted p := by
  have h1 : ∃ n : ℤ, twistCoord p = deck n (straightCoord p) := by
    obtain ⟨t, s⟩ := p
    rcases h with h | h
    · obtain rfl : t = 0 := h
      refine ⟨0, Prod.ext ?_ ?_⟩ <;>
        simp [twistCoord, straightCoord, deck, twX, twY, HalfPlaneBand.rho]
      ring
    · obtain rfl : t = 1 := h
      refine ⟨1, Prod.ext ?_ ?_⟩ <;>
        simp [twistCoord, straightCoord, deck, twX, twY, HalfPlaneBand.rho]
      · ring
      · norm_num
  refine Prod.ext (Canon.Models.ClosedMobiusBand.ext ?_) ?_
  · show val (cmk _) = val (cmk _)
    rw [val_cmk (mapsTo_straightCoord hp), val_cmk (mapsTo_twistCoord hp), mk_eq_mk]
    exact h1
  · show 0 = twZ p
    have h2 : (twistBand p).2 = 0 := twistBand_snd_of_end h
    exact h2.symm

/-- **The half-twisted band is not untwisted.**  A deformation of it lifts to the strip, and no flat
band of the strip has its ends. -/
theorem not_isUntwistedBand_twisted : ¬ IsUntwistedBand (𝓡∂ 2) twisted := by
  rintro ⟨G, hG, hsys, hends, h0, hflat⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨i0, by norm_num, by norm_num⟩
  let r : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2.1,
      projIcc (-1) 1 (by norm_num : (-1 : ℝ) ≤ 1) q.2.2)
  have hr : Continuous r := by
    refine (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      ((continuous_subtype_val.comp (continuous_projIcc.comp ?_)).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp ?_))) <;> fun_prop
  have hrm : ∀ q, (r q).2 ∈ bandRect := fun q =>
    ⟨(projIcc 0 1 zero_le_one q.2.1).2, (projIcc (-1) 1 (by norm_num) q.2.2).2⟩
  have hr1 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, r (u, p) = (u, p) := fun u hu p hp => by
    show ((projIcc 0 1 _ u : ℝ), (projIcc 0 1 _ p.1 : ℝ), (projIcc (-1) 1 _ p.2 : ℝ)) = _
    rw [projIcc_of_mem _ hu, projIcc_of_mem _ hp.1, projIcc_of_mem _ hp.2]
  let P : C(ℝ × ℝ × ℝ, Band) := ⟨fun q => val (G (r q).1 0 (r q).2).1,
    continuous_val.comp (continuous_fst.comp
      ((hG.2 0).continuousOn.comp_continuous hr fun q => ⟨trivial, hrm q⟩))⟩
  have hP : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, P (u, p) = val (G u 0 p).1 := fun u hu p hp => by
    show val (G (r (u, p)).1 0 (r (u, p)).2).1 = _
    rw [hr1 u hu p hp]
  have ht : ∀ p ∈ bandRect, mk (twistCoord p) = val (twisted p).1 := fun p hp =>
    (val_cmk (mapsTo_twistCoord hp)).symm
  obtain ⟨Φ, ⟨hΦ0, hΦ⟩, -⟩ := isCoveringMap_mk.existsUnique_continuousMap_lifts P (0, 0, 0)
    (twistCoord (0, 0)) (by rw [ht _ h00, hP 0 i0 _ h00, h0 _ h00])
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, mk (Φ (u, p)) = val (G u 0 p).1 :=
    fun u hu p hp => (congrFun hΦ (u, p)).trans (hP u hu p hp)
  have e0 : EqOn (fun p => Φ (0, p)) twistCoord bandRect :=
    isCoveringMap_mk.eqOn_of_comp_eqOn convex_bandRect.isPreconnected
      (Φ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      contDiff_twistCoord.continuous.continuousOn
      (fun p hp => (hm 0 i0 p hp).trans ((congrArg (fun x => val x.1) (h0 p hp)).trans
        (ht p hp).symm)) h00 hΦ0
  have e1 : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → Φ (1, p) = twistCoord p := fun p hp he =>
    isCoveringMap_mk.eqOn_of_comp_eqOn (g₁ := fun u => Φ (u, p)) (g₂ := fun _ => twistCoord p)
      isPreconnected_Icc (Φ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      continuousOn_const (fun u hu => (hm u hu p hp).trans
        ((congrArg (fun x => val x.1) (hends u hu p hp he)).trans (ht p hp).symm)) i0 (e0 hp) i1
  let f : ℝ × ℝ → ℝ × ℝ := fun p => Φ (1, p)
  have hfS : MapsTo f bandRect closedStrip := fun p hp =>
    (mk_mem_K_iff _).1 ((hm 1 i1 p hp).symm ▸ (G 1 0 p).1.2)
  have hfG : ∀ p ∈ bandRect, (G 1 0 p).1 = cmk (f p) := fun p hp =>
    Canon.Models.ClosedMobiusBand.ext ((hm 1 i1 p hp).symm.trans (val_cmk (hfS hp)).symm)
  have hfc : ContDiffOn ℝ ∞ f bandRect := fun p hp => by
    have ha : f p ∈ Canon.Models.MobiusBand.strip (f p).1 := ⟨⟨by linarith, by linarith⟩, trivial⟩
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (coord (f p).1) (G 1 0 p).1 := by
      rw [hfG p hp]
      exact contMDiffAt_coord (cmk_mem_source (hfS hp))
    have h2 := h1.comp_contMDiffWithinAt p (((hsys 1 i1).2.1 0 p hp).fst)
    refine contMDiffWithinAt_iff_contDiffWithinAt.1 (h2.congr_of_eventuallyEq ?_ ?_)
    · have hc : Continuous f := Φ.continuous.comp (continuous_const.prodMk continuous_id)
      filter_upwards [hc.continuousWithinAt.eventually ((isOpen_strip _).mem_nhds ha),
        self_mem_nhdsWithin] with q hq hq'
      show f q = coord (f p).1 (G 1 0 q).1
      rw [hfG q hq', coord_cmk (hfS hq') hq]
    · show f p = coord (f p).1 (G 1 0 p).1
      rw [hfG p hp, coord_cmk (hfS hp) ha]
  have hpos : ∀ q ∈ bandRect, 0 ≤ 1 + (f q).2 := fun q hq => by
    linarith [(abs_le.1 (show |(f q).2| ≤ 1 from hfS hq)).1]
  obtain ⟨p, hp, hnot⟩ := exists_not_injective_of_ends_twistBand
    (contMDiffOn_band (x := fun q => 1 + (f q).2) (y := fun q => 2 * (f q).1)
      (z := fun q => (G 1 0 q).2) (contDiffOn_const.add hfc.snd) (contDiffOn_const.mul hfc.fst)
      (fun q hq => contMDiffWithinAt_iff_contDiffWithinAt.1 ((hsys 1 i1).2.1 0 q hq).snd) hpos)
    fun q hq he => by
      show (pt (1 + (f q).2) (2 * (f q).1), (G 1 0 q).2) = (pt (twX q) (twY q), twZ q)
      rw [show f q = twistCoord q from e1 q hq he, hends 1 i1 q hq he]
      show (pt (1 + (twX q - 1)) (2 * (twY q / 2)), twZ q) = _
      rw [add_sub_cancel, mul_div_cancel₀ _ two_ne_zero]
  refine hnot ?_
  have hd := (hfc.differentiableOn (by simp) p hp).hasFDerivWithinAt
  refine injective_mfderivWithin_pt hp (uniqueMDiffOn_bandRect p hp) (hd.snd.const_add 1)
    (hd.fst.const_mul 2) hpos fun v h1 h2 => ?_
  have h3 : fderivWithin ℝ f bandRect p v = 0 :=
    Prod.ext ((mul_eq_zero.1 h2).resolve_left two_ne_zero) h1
  have h4 := ((contMDiffOn_cmk (f p) (hfS hp)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt.comp p hd.hasMFDerivWithinAt hfS
  have h5 := (h4.congr_mono (t := bandRect) hfG (hfG p hp) subset_rfl).mfderivWithin
    (uniqueMDiffOn_bandRect p hp)
  refine (injective_iff_map_eq_zero _).1 (hflat p hp) v ((DFunLike.congr_fun h5 v).trans ?_)
  exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) cmk closedStrip (f p)) h3).trans (map_zero _)

end Skein.MobiusBand
