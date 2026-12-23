/-
The map of four-space onto the cut of a hollow ball.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Coordinates
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HollowCut
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.HolePush
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The sphere and the cut of a hollow ball

The cut `HollowCut.cutFun` of a hollow ball is, read in the pushed
coordinates off the flat discs, a positive multiple of `|p|² - ρ²`.  So the sphere off the circles
`{w = c i}` is carried onto the zero set off the cores, by a diffeomorphism of positive determinant
that is the identity outside the holes.

## Main definitions and results

* `HandleCalculus.holeMap`.
* `HandleCalculus.cutFun_holeMap`, `HandleCalculus.det_fderiv_holeMap_pos`,
  `HandleCalculus.exists_holeMap_eq`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Kirby Kirby.Straightening

namespace HandleCalculus

variable {n : ℕ}

/-- The positive factor by which the cut is the sphere, read in the pushed coordinates. -/
def holeFactor (g A : ℝ → ℝ) (c : Fin n → ℂ) (ν ρ : ℝ) (w : ℂ) : ℝ :=
  ∏ i, if ‖w - c i‖ ^ 2 < ν then
    (ρ ^ 2 - ‖holePush A c w‖ ^ 2) * (1 - g (A (‖w - c i‖ ^ 2))) / (ρ ^ 2 - ‖w‖ ^ 2) else 1

/-- The map of four-space carrying the sphere onto the cut. -/
def holeMap (g A : ℝ → ℝ) (c : Fin n → ℂ) (ν ρ : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  join (√(holeFactor g A c ν ρ (secondCoord p)) • firstCoord p) (holePush A c (secondCoord p))

/-- Four-space without the flat discs over the centres. -/
def offDiscs (c : Fin n → ℂ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | ∀ i, 0 < ‖secondCoord p - c i‖ ^ 2}

variable {g A B m : ℝ → ℝ} {c : Fin n → ℂ} {ν q ρ : ℝ}

/-- Four-space without the flat discs is open. -/
theorem isOpen_offDiscs (c : Fin n → ℂ) : IsOpen (offDiscs c) := by
  simp only [offDiscs, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((continuous_secondCoord'.sub continuous_const).norm.pow 2)

/-- Four-space without the flat discs is preconnected. -/
theorem isPreconnected_offDiscs (c : Fin n → ℂ) : IsPreconnected (offDiscs c) := by
  have h : offDiscs c =
      (fun x : ℂ × ℂ => join x.1 x.2) '' (univ ×ˢ {w | ∀ i, 0 < ‖w - c i‖ ^ 2}) :=
    Set.ext fun p => ⟨fun hp => ⟨(firstCoord p, secondCoord p), ⟨trivial, hp⟩, join_coords p⟩,
      fun ⟨x, hx, hp⟩ => by simpa [offDiscs, ← hp] using hx.2⟩
  rw [h]
  exact (isPreconnected_univ.prod (isPreconnected_setOf_forall_pos c)).image _
    continuous_join.continuousOn

/-- Where only one hole is near, the sum of the profiles has one term. -/
theorem sum_profile_eq (hg : IsHoleProfile g ν q) {w : ℂ} {i : Fin n}
    (h : ∀ j, j ≠ i → ν ≤ ‖w - c j‖ ^ 2) :
    ∑ j, g (‖w - c j‖ ^ 2) = g (‖w - c i‖ ^ 2) :=
  Finset.sum_eq_single i (fun j _ hj => hg.eq_zero _ (h j hj)) (by simp)

section

variable (hc : IsHoleSystem c ν ρ) (hg : IsHoleProfile g ν q) (hA : IsRadialChange g ν q A B m)

/-- Outside the holes the factor is one. -/
theorem holeFactor_eq_one {w : ℂ} (h : ∀ j, ν ≤ ‖w - c j‖ ^ 2) : holeFactor g A c ν ρ w = 1 :=
  Finset.prod_eq_one fun j _ => if_neg (h j).not_gt

include hA hg hc

/-- About one hole the factor is the quotient of the two squared radii. -/
theorem holeFactor_eq {w : ℂ} {i : Fin n} (h : ∀ j, j ≠ i → ν ≤ ‖w - c j‖ ^ 2) (hw : ‖w‖ < ρ) :
    holeFactor g A c ν ρ w =
      (ρ ^ 2 - ‖holePush A c w‖ ^ 2) * (1 - g (A (‖w - c i‖ ^ 2))) / (ρ ^ 2 - ‖w‖ ^ 2) := by
  rw [holeFactor, Finset.prod_eq_single i (fun j _ hj => if_neg (h j hj).not_gt) (by simp)]
  split_ifs with hi
  · rfl
  · have hall : ∀ j, ν ≤ ‖w - c j‖ ^ 2 := fun j =>
      if hj : j = i then hj ▸ not_lt.1 hi else h j hj
    rw [holePush_eq_self hA.eq_self hall hc.pos, hA.eq_self _ (not_lt.1 hi),
      hg.eq_zero _ (not_lt.1 hi), sub_zero, mul_one, div_self]
    nlinarith [norm_nonneg w]

/-- The factor is positive off the centres. -/
theorem holeFactor_pos {w : ℂ} (h : ∀ i, 0 < ‖w - c i‖ ^ 2) : 0 < holeFactor g A c ν ρ w := by
  refine Finset.prod_pos fun i _ => ?_
  split_ifs with hi
  · have hA0 : q < A (‖w - c i‖ ^ 2) := hA.map_zero ▸ hA.strictMono (h i)
    have h1 := hc.norm_lt hi.le
    have h2 := hc.norm_lt (hc.norm_sq_holePush_le hA.eq_self hA.strictMono hi.le (h i)
      (hg.pos.trans hA0).le)
    have h3 := hg.lt_one _ hA0
    refine div_pos (mul_pos ?_ (by linarith)) ?_
    · nlinarith [norm_nonneg (holePush A c w)]
    · nlinarith [norm_nonneg w]
  · exact one_pos

omit hc in
/-- The push is smooth off the centres. -/
theorem contDiffAt_holePush_change {w : ℂ} (h : ∀ i, 0 < ‖w - c i‖ ^ 2) :
    ContDiffAt ℝ ∞ (holePush A c) w :=
  contDiffAt_holePush hA.contDiff fun i =>
    ⟨h i, hg.pos.trans (hA.map_zero ▸ hA.strictMono (h i))⟩

/-- The factor is smooth off the centres. -/
theorem contDiffAt_holeFactor {w : ℂ} (h : ∀ i, 0 < ‖w - c i‖ ^ 2) :
    ContDiffAt ℝ ∞ (holeFactor g A c ν ρ) w := by
  rcases hc.eventually_cases w with h1 | ⟨i, hi⟩
  · exact contDiffAt_const.congr_of_eventuallyEq
      (h1.mono fun v hv => holeFactor_eq_one fun j => (hv j).le)
  · refine ContDiffAt.congr_of_eventuallyEq ?_
      (hi.mono fun v hv => holeFactor_eq hc hg hA (fun j hj => (hv.1 j hj).le) hv.2)
    have hw := hi.self_of_nhds.2
    refine (((contDiffAt_const.sub ((contDiffAt_holePush_change hg hA h).norm_sq ℝ)).mul
      (contDiffAt_const.sub ((hg.contDiff.comp hA.contDiff).contDiffAt.comp w
        ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)))).div
          (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)) ?_)
    nlinarith [norm_nonneg w]

/-- The map is smooth off the flat discs. -/
theorem contDiffAt_holeMap {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ offDiscs c) :
    ContDiffAt ℝ ∞ (holeMap g A c ν ρ) p := by
  have h2 := contDiff_secondCoord.contDiffAt (x := p)
  refine contDiff_join.contDiffAt.comp p (ContDiffAt.prodMk ?_
    ((contDiffAt_holePush_change hg hA hp).comp p h2))
  exact (((contDiffAt_holeFactor hc hg hA hp).comp p h2).sqrt
    (holeFactor_pos hc hg hA hp).ne').smul contDiff_firstCoord.contDiffAt

omit hg in
/-- Outside the holes the map changes nothing. -/
theorem holeMap_eq_self {p : EuclideanSpace ℝ (Fin 4)} (h : ∀ j, ν ≤ ‖secondCoord p - c j‖ ^ 2) :
    holeMap g A c ν ρ p = p := by
  rw [holeMap, holeFactor_eq_one h, holePush_eq_self hA.eq_self h hc.pos, Real.sqrt_one,
    one_smul, join_coords]

/-- A point of four-space off the flat discs is recovered from its image. -/
theorem holeMap_leftInverse {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ offDiscs c) :
    join ((√(holeFactor g A c ν ρ (holePush B c (secondCoord (holeMap g A c ν ρ p)))))⁻¹ •
        firstCoord (holeMap g A c ν ρ p))
      (holePush B c (secondCoord (holeMap g A c ν ρ p))) = p := by
  have h : holePush B c (holePush A c (secondCoord p)) = secondCoord p :=
    hc.holePush_holePush hA.eq_self (fun x hx => hA.inv_eq_self hx) hA.strictMono hA.leftInverse
      le_rfl (hA.map_zero.symm ▸ hg.pos.le) hp
  simp only [holeMap, firstCoord_join, secondCoord_join, h]
  rw [inv_smul_smul₀ (Real.sqrt_pos.2 (holeFactor_pos hc hg hA hp)).ne', join_coords]

/-- The map is injective off the flat discs. -/
theorem holeMap_injOn : InjOn (holeMap g A c ν ρ) (offDiscs c) := fun p hp p' hp' e => by
  rw [← holeMap_leftInverse hc hg hA hp, e, holeMap_leftInverse hc hg hA hp']

/-- The image avoids the inner boundaries. -/
theorem lt_norm_sq_holeMap {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ offDiscs c) (i : Fin n) :
    q < ‖secondCoord (holeMap g A c ν ρ p) - c i‖ ^ 2 := by
  rw [holeMap, secondCoord_join, ← hA.map_zero]
  exact hc.holePush_mapsTo hA.eq_self hA.strictMono le_rfl hc.pos
    (hA.map_zero.symm ▸ hg.pos.le) hp i

/-- Every zero of the cut off the inner boundaries comes from the sphere. -/
theorem exists_holeMap_eq {y : EuclideanSpace ℝ (Fin 4)}
    (hy : ∀ i, q < ‖secondCoord y - c i‖ ^ 2) :
    ∃ p ∈ offDiscs c, holeMap g A c ν ρ p = y := by
  set w := holePush B c (secondCoord y) with hw
  have hB : ∀ x, ν ≤ x → B x = x := fun x hx => hA.inv_eq_self hx
  have hw0 : ∀ i, 0 < ‖w - c i‖ ^ 2 := fun i => hA.inv_map ▸
    hc.holePush_mapsTo hB hA.strictMono_inv hg.pos.le hg.lt (hA.inv_map.symm ▸ le_rfl) hy i
  have hinv : holePush A c w = secondCoord y :=
    hc.holePush_holePush hB hA.eq_self hA.strictMono_inv hA.rightInverse hg.pos.le
      (hA.inv_map.symm ▸ le_rfl) hy
  refine ⟨join ((√(holeFactor g A c ν ρ w))⁻¹ • firstCoord y) w,
    fun i => by simpa using hw0 i, ?_⟩
  simp only [holeMap, firstCoord_join, secondCoord_join, hinv]
  rw [smul_inv_smul₀ (Real.sqrt_pos.2 (holeFactor_pos hc hg hA hw0)).ne', join_coords]

/-- The differential of the map is injective off the flat discs. -/
theorem fderiv_holeMap_injective {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ offDiscs c) :
    Injective (fderiv ℝ (holeMap g A c ν ρ) p) := by
  set y := holeMap g A c ν ρ p
  set Φ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y =>
    join ((√(holeFactor g A c ν ρ (holePush B c (secondCoord y))))⁻¹ • firstCoord y)
      (holePush B c (secondCoord y))
  have hy := lt_norm_sq_holeMap hc hg hA hp
  have hw : holePush B c (secondCoord y) = secondCoord p := by
    conv_rhs => rw [← holeMap_leftInverse hc hg hA hp, secondCoord_join]
  have hwd : ContDiffAt ℝ ∞ (fun v => holePush B c (secondCoord v)) y :=
    (contDiffAt_holePush hA.contDiff_inv fun i => ⟨hg.pos.trans (hy i),
      hA.inv_map ▸ hA.strictMono_inv (hy i)⟩).comp y contDiff_secondCoord.contDiffAt
  have hΦ : ContDiffAt ℝ ∞ Φ y := by
    refine contDiff_join.contDiffAt.comp y (ContDiffAt.prodMk ?_ hwd)
    have hF : ContDiffAt ℝ ∞ (holeFactor g A c ν ρ) (holePush B c (secondCoord y)) := by
      rw [hw]; exact contDiffAt_holeFactor hc hg hA hp
    have hpos : 0 < holeFactor g A c ν ρ (holePush B c (secondCoord y)) := by
      rw [hw]; exact holeFactor_pos hc hg hA hp
    have h1 : ContDiffAt ℝ ∞
        (fun v => holeFactor g A c ν ρ (holePush B c (secondCoord v))) y :=
      ContDiffAt.comp (g := holeFactor g A c ν ρ) y hF hwd
    exact ((h1.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul contDiff_firstCoord.contDiffAt
  have hev : Φ ∘ holeMap g A c ν ρ =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_offDiscs c).mem_nhds hp] with v hv
    exact holeMap_leftInverse hc hg hA hv
  have h := (hΦ.differentiableAt (by simp)).hasFDerivAt.comp p
    ((contDiffAt_holeMap hc hg hA hp).differentiableAt (by simp)).hasFDerivAt
  have h' := h.unique ((hasFDerivAt_id p).congr_of_eventuallyEq hev)
  intro u v e
  have := congrArg (fderiv ℝ Φ y) e
  simpa [← ContinuousLinearMap.comp_apply, h'] using this

/-- The differential of the map has positive determinant off the flat discs. -/
theorem det_fderiv_holeMap_pos {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ offDiscs c) :
    0 < (fderiv ℝ (holeMap g A c ν ρ) p).det := by
  have hne : ∀ v ∈ offDiscs c, (fderiv ℝ (holeMap g A c ν ρ) v).det ≠ 0 := fun v hv h0 => by
    obtain ⟨x, hx, hx'⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hx' (fderiv_holeMap_injective hc hg hA hv (hx.trans (map_zero _).symm))
  have hcont : ContinuousOn (fun v => (fderiv ℝ (holeMap g A c ν ρ) v).det) (offDiscs c) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (ContDiffOn.continuousOn_fderiv_of_isOpen
        (fun v hv => (contDiffAt_holeMap hc hg hA hv).contDiffWithinAt) (isOpen_offDiscs c)
        (by simp))
  set a : ℝ := 1 + ∑ i, (‖c i‖ + √ν)
  set p₀ := join 0 (a : ℂ)
  have hlt : ∀ j, ν < ‖secondCoord p₀ - c j‖ ^ 2 := fun j => by
    have h1 : ‖c j‖ + √ν ≤ ∑ i, (‖c i‖ + √ν) :=
      Finset.single_le_sum (f := fun i => ‖c i‖ + √ν) (fun i _ => by positivity)
        (Finset.mem_univ j)
    have ha : 0 ≤ a := by positivity
    have h2 := norm_sub_norm_le ((a : ℂ)) (c j)
    rw [Complex.norm_real, Real.norm_of_nonneg ha] at h2
    rw [secondCoord_join]
    exact Real.lt_sq_of_sqrt_lt (by linarith)
  have hev : holeMap g A c ν ρ =ᶠ[𝓝 p₀] id := by
    filter_upwards [eventually_all.2 fun j => ((continuous_secondCoord'.sub
      continuous_const).norm.pow 2).continuousAt.eventually_const_lt (hlt j)] with v hv
    exact holeMap_eq_self hc hA fun j => (hv j).le
  have h1 : (fderiv ℝ (holeMap g A c ν ρ) p₀).det = 1 := by
    rw [hev.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra hle
  obtain ⟨v, hv, hv0⟩ := (isPreconnected_offDiscs c).intermediate_value hp
    (fun j => hc.pos.trans (hlt j)) hcont ⟨not_lt.1 hle, h1.symm ▸ zero_le_one⟩
  exact hne v hv hv0

end

/-- The cut in the two complex coordinates. -/
theorem cutFun_eq_coords (p : EuclideanSpace ℝ (Fin 4)) :
    HollowCut.cutFun c q ν ρ p = ‖firstCoord p‖ ^ 2 -
      (ρ ^ 2 - ‖secondCoord p‖ ^ 2) *
        (1 - ∑ i, HollowCut.bump q ν (‖secondCoord p - c i‖ ^ 2)) := by
  rw [HollowCut.cutFun, Complex.sq_norm (firstCoord p), Complex.normSq_apply]
  simp only [firstCoord]
  ring

section Cut

variable (hc : IsHoleSystem c ν ρ) (hg : IsHoleProfile (HollowCut.bump q ν) ν q)
  (hA : IsRadialChange (HollowCut.bump q ν) ν q A B m)

include hA hg hc

/-- In the pushed coordinates the cut is a positive multiple of the sphere. -/
theorem cutFun_holeMap {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ offDiscs c) :
    HollowCut.cutFun c q ν ρ (holeMap (HollowCut.bump q ν) A c ν ρ p) =
      holeFactor (HollowCut.bump q ν) A c ν ρ (secondCoord p) * (‖p‖ ^ 2 - ρ ^ 2) := by
  rcases em (∀ j, ν ≤ ‖secondCoord p - c j‖ ^ 2) with h | h
  · rw [holeMap_eq_self hc hA h, holeFactor_eq_one h, one_mul, cutFun_eq_coords,
      Finset.sum_eq_zero fun j _ => hg.eq_zero _ (h j), norm_sq_eq p]
    ring
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hA0 : 0 ≤ A (‖secondCoord p - c i‖ ^ 2) :=
      (hg.pos.trans (hA.map_zero ▸ hA.strictMono (hp i))).le
    have hle := hc.norm_sq_holePush_le hA.eq_self hA.strictMono hi.le (hp i) hA0
    have hF := holeFactor_eq hc hg hA (fun j hj => (hc.lt_of_le hi.le hj).le) (hc.norm_lt hi.le)
    have hd : ρ ^ 2 - ‖secondCoord p‖ ^ 2 ≠ 0 := by
      nlinarith [norm_nonneg (secondCoord p), hc.norm_lt hi.le]
    simp only [cutFun_eq_coords, holeMap, firstCoord_join, secondCoord_join]
    rw [sum_profile_eq hg (fun j hj => (hc.lt_of_le hle hj).le),
      hc.norm_sq_holePush hA.eq_self hi.le (hp i) hA0, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (holeFactor_pos hc hg hA hp).le, norm_sq_eq p, hF]
    field_simp
    ring

/-- Along a radius the cut increases at the sphere. -/
theorem fderiv_cutFun_holeMap_self_pos {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ offDiscs c)
    (hρ : ‖p‖ = ρ) (hρ0 : 0 < ρ) :
    0 < fderiv ℝ
      (fun v => HollowCut.cutFun c q ν ρ (holeMap (HollowCut.bump q ν) A c ν ρ v)) p p := by
  have hev : (fun v => HollowCut.cutFun c q ν ρ (holeMap (HollowCut.bump q ν) A c ν ρ v))
      =ᶠ[𝓝 p]
      fun v => holeFactor (HollowCut.bump q ν) A c ν ρ (secondCoord v) * (‖v‖ ^ 2 - ρ ^ 2) := by
    filter_upwards [(isOpen_offDiscs c).mem_nhds hp] with v hv
    exact cutFun_holeMap hc hg hA hv
  have hF : DifferentiableAt ℝ
      (fun v => holeFactor (HollowCut.bump q ν) A c ν ρ (secondCoord v)) p :=
    ((contDiffAt_holeFactor hc hg hA hp).comp p contDiff_secondCoord.contDiffAt).differentiableAt
      (by simp)
  have hN : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => ‖v‖ ^ 2 - ρ ^ 2)
      (2 • innerSL ℝ p) p := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const _
  rw [hev.fderiv_eq, (hF.hasFDerivAt.fun_mul hN).fderiv]
  simp [hρ, inner_self_eq_norm_sq_to_K]
  nlinarith [holeFactor_pos hc hg hA hp, pow_pos hρ0 2]

end Cut

end HandleCalculus

end
