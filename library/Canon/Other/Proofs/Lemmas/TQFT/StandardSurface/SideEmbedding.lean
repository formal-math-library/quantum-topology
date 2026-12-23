import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding.Plane
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding.UpperSheet
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FinitePoints
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Twist
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Puncture

/-!
# The surface without a point on one side of the chord of the next surface

The standard surface of genus `g` without its point furthest to the left embeds in that of genus
`g + 1`, onto the part right of the chord over `9 / 2`, preserving the orientations given by the
collars. Where the planar map is the translation by `(3, 0)` it is that translation of space.

## Main definitions

* `Canon.StandardSurface.sideEmbedding`: the embedding.

## Main results

* `Canon.StandardSurface.range_sideEmbedding`: its image;
* `Canon.StandardSurface.isOrientationPreserving_sideEmbedding`: it preserves the orientations;
* `Canon.StandardSurface.incl_sideEmbedding_of_le`: it translates the holes' disc.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction QuantumRep

variable {g : ℕ}

/-- A point of space carried over the planar map, its height scaled with the profile. -/
def sidePoint (g : ℕ) (q : Space) : Space :=
  !₂[(sidePlane g (q 0, q 1)).1, (sidePlane g (q 0, q 1)).2, √(sideStretch g (q 0, q 1)) * q 2]

/-- Where a point of the surface is not the one furthest to the left, the squeeze applies. -/
theorem plane_mem_sideDomain (hg : 0 < g) {p : Surface g} (hp : p ≠ base g) :
    plane p ∈ sideDomain g := by
  have hR : (0 : ℝ) < 3 * g + 5 := by positivity
  have hf : 0 ≤ rimFactor g (plane p) := by
    simpa [factor, rimFactor, plane] using factor_incl_nonneg p none
  have hf' : 0 ≤ rimFactor (g + 1) (radialPush g (plane p)) := by
    rw [← radialRatio_mul hg]
    exact mul_nonneg (radialRatio_pos hg _).le hf
  simp only [rimFactor] at hf'
  push_cast at hf'
  refine lt_of_le_of_ne (abs_le.1 (abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (radialPush g (plane p)).2]) hR.le)).1 fun he => hp ?_
  have hy : (radialPush g (plane p)).2 = 0 := by rw [← he] at hf'; nlinarith
  have hl : planeLength (fromCentre (-(3 * (g : ℝ) + 2), 0)) = 3 * g + 5 := by
    rw [show fromCentre (-(3 * (g : ℝ) + 2), 0) = (-(3 * (g : ℝ) + 5), (0 : ℝ)) from
      Prod.ext (by simp [fromCentre]; ring) rfl]
    rw [planeLength, neg_sq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hR.le]
  have hleft : radialPush g (-(3 * (g : ℝ) + 2), 0) = (-(3 * (g : ℝ) + 5), 0) := by
    have hg2 : (0 : ℝ) ≤ 3 * g + 2 := by positivity
    have e : rayGain g (fromCentre (-(3 * (g : ℝ) + 2), 0)) = 6 := by
      rw [rayGain, rayRoot, rayRoot, hl,
        show (fromCentre (-(3 * (g : ℝ) + 2), 0)).1 = -(3 * g + 5) by simp [fromCentre]; ring,
        show (fromCentre (-(3 * (g : ℝ) + 2), 0)).2 = 0 from rfl, neg_div, div_self hR.ne']
      simp [Real.sqrt_sq hR.le, Real.sqrt_sq hg2]
      ring
    rw [radialPush, pushScale, hl, e, pushStep_eq_one (by linarith)]
    exact Prod.ext (by field_simp; ring) (by simp)
  have hw : plane p = (-(3 * (g : ℝ) + 2), 0) :=
    radialPush_injective hg (by rw [hleft]; exact Prod.ext he.symm hy)
  have h0 : incl p 0 = -(3 * (g : ℝ) + 2) := congrArg Prod.fst hw
  have h1 : incl p 1 = 0 := congrArg Prod.snd hw
  have h2 : incl p 2 = 0 :=
    (height_eq_zero_iff p).2 ⟨none, by simp [factor, h0, h1]; ring⟩
  refine isEmbedding_incl.injective (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [h0, h1, h2]

/-- The profile of a point depends on its horizontal coordinates alone. -/
theorem profile_incl (p : Surface g) :
    profile g (incl p) = profile g !₂[(plane p).1, (plane p).2, 0] :=
  profile_congr (by simp [plane]) (by simp [plane])

/-- Over the squeezed abscissae the point lands on the surface. -/
theorem rounded_sidePoint (hg : 0 < g) {p : Surface g} (hp : plane p ∈ sideDomain g) :
    rounded (g + 1) (sidePoint g (incl p)) = 0 := by
  obtain ⟨hμ, he⟩ := profile_sidePlane hg hp
  have h1 : profile (g + 1) (sidePoint g (incl p)) =
      sideStretch g (plane p) * profile g (incl p) := by
    rw [profile_incl, ← he]
    exact profile_congr (by simp [sidePoint, plane]) (by simp [sidePoint, plane])
  rw [rounded, h1, show sidePoint g (incl p) 2 = √(sideStretch g (plane p)) * incl p 2 from rfl,
    mul_pow, Real.sq_sqrt hμ.le, sq_height, sub_self]

/-- The embedding of the surface without its point furthest to the left. -/
def sideEmbedding (g : ℕ) (p : puncturedOpens ({base g} : Finset (Surface g))) :
    Surface (g + 1) :=
  ofPoint (base (g + 1)) (sidePoint g (incl p.1))

/-- A point other than the one furthest to the left. -/
theorem ne_base (p : puncturedOpens ({base g} : Finset (Surface g))) : p.1 ≠ base g := fun h =>
  p.2 (by simp [h])

/-- The coordinates of an image. -/
theorem incl_sideEmbedding (hg : 0 < g) (p : puncturedOpens ({base g} : Finset (Surface g))) :
    incl (sideEmbedding g p) = sidePoint g (incl p.1) :=
  incl_ofPoint _ (rounded_sidePoint hg (plane_mem_sideDomain hg (ne_base p)))

/-- The horizontal coordinates of an image. -/
theorem plane_sideEmbedding (hg : 0 < g) (p : puncturedOpens ({base g} : Finset (Surface g))) :
    plane (sideEmbedding g p) = sidePlane g (plane p.1) := by
  simp [plane, incl_sideEmbedding hg, sidePoint]

/-- The lift of the planar map to space is smooth. -/
theorem contDiffAt_sidePoint (hg : 0 < g) {q : Space} (hq : (q 0, q 1) ∈ sideDomain g) :
    ContDiffAt ℝ ∞ (sidePoint g) q := by
  have hπ : ∀ i : Fin 3, ContDiff ℝ ∞ fun a : Space => a i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  obtain ⟨hF, hM⟩ := contDiffAt_sidePlane hg hq
  have hF' := hF.comp q ((hπ 0).prodMk (hπ 1)).contDiffAt
  have hM₀ : ContDiffAt ℝ ∞ (fun a : Space => sideStretch g (a 0, a 1)) q :=
    ContDiffAt.comp (g := sideStretch g) q hM ((hπ 0).prodMk (hπ 1)).contDiffAt
  have hM' := hM₀.sqrt (profile_sidePlane hg hq).1.ne'
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · exact hF'.fst
  · exact hF'.snd
  · exact hM'.mul (hπ 2).contDiffAt

/-- The embedding is smooth. -/
theorem contMDiff_sideEmbedding (hg : 0 < g) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (sideEmbedding g) := contMDiff_of_incl fun p => by
  rw [show incl ∘ sideEmbedding g = sidePoint g ∘ fun a => incl a.1 from
    funext (incl_sideEmbedding hg)]
  exact (contDiffAt_sidePoint hg (plane_mem_sideDomain hg (ne_base p))).contMDiffAt.comp p
    ((contMDiff_incl.comp contMDiff_subtype_val) p)

/-- The embedding is injective. -/
theorem injective_sideEmbedding (hg : 0 < g) : Function.Injective (sideEmbedding g) := by
  intro p p' h
  have hp := plane_mem_sideDomain hg (ne_base p)
  have e : plane p.1 = plane p'.1 := injOn_sidePlane hg hp (plane_mem_sideDomain hg (ne_base p'))
    (by rw [← plane_sideEmbedding hg, ← plane_sideEmbedding hg, h])
  have h' := congrArg (fun a => incl a 2) h
  simp only [incl_sideEmbedding hg] at h'
  replace h' : √(sideStretch g (plane p.1)) * incl p.1 2 =
      √(sideStretch g (plane p'.1)) * incl p'.1 2 := h'
  rw [← e] at h'
  refine Subtype.ext (isEmbedding_incl.injective (PiLp.ext fun i => ?_))
  fin_cases i
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e
  · exact mul_left_cancel₀ (Real.sqrt_pos.2 (profile_sidePlane hg hp).1).ne' h'

/-- The image is the part right of the chord over `9 / 2`. -/
theorem range_sideEmbedding (hg : 0 < g) :
    range (sideEmbedding g) = {u | 9 / 2 < incl u 0} := by
  refine Subset.antisymm (range_subset_iff.2 fun p => ?_) fun u hu => ?_
  · simpa [incl_sideEmbedding hg, sidePoint, sidePlane, plane] using
      (squeezeLeft_mem (g := g) (plane_mem_sideDomain hg (ne_base p))).1
  · obtain ⟨w, hw, hwu⟩ := exists_sidePlane_eq hg (u := plane u) hu
    obtain ⟨hμ, he⟩ := profile_sidePlane hg hw
    set z := incl u 2 / √(sideStretch g w)
    have hq : rounded g !₂[w.1, w.2, z] = 0 := by
      rw [rounded, profile_congr (q' := !₂[w.1, w.2, 0]) (by simp) (by simp)]
      have h2 := sq_height u
      rw [profile_incl, ← hwu, he] at h2
      simp [z, div_pow, Real.sq_sqrt hμ.le, h2, hμ.ne']
    set p : Surface g := ⟨!₂[w.1, w.2, z], hq⟩
    have hb : p ≠ base g := fun e => by
      have e' : (!₂[w.1, w.2, z] : Space) = !₂[-(3 * (g : ℝ) + 2), 0, 0] := congrArg incl e
      have h0 : w.1 = -(3 * (g : ℝ) + 2) := by simpa using congrArg (fun a : Space => a 0) e'
      have h1 : w.2 = 0 := by simpa using congrArg (fun a : Space => a 1) e'
      have hR : (0 : ℝ) < 3 * g + 5 := by positivity
      have hf : rimFactor (g + 1) (radialPush g w) = 0 := by
        rw [← radialRatio_mul hg, show rimFactor g w = 0 by simp [rimFactor, h0, h1]; ring,
          mul_zero]
      have hy : (radialPush g w).2 = 0 := by simp [radialPush, h1]
      have hx : (radialPush g w).1 ≤ 6 + 1 * (w.1 - 3) := by
        simp only [radialPush]
        have := one_le_pushScale hg (fromCentre w)
        rw [h0]
        nlinarith
      have hwd : -(3 * (g : ℝ) + 5) < (radialPush g w).1 := hw
      simp only [rimFactor, hy] at hf
      push_cast at hf
      rw [h0] at hx
      nlinarith [Nat.cast_nonneg (α := ℝ) g]
    refine ⟨⟨p, by simpa [puncturedOpens] using hb⟩, isEmbedding_incl.injective ?_⟩
    rw [incl_sideEmbedding hg]
    show sidePoint g !₂[w.1, w.2, z] = incl u
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simpa [sidePoint, plane] using congrArg Prod.fst hwu
    · simpa [sidePoint, plane] using congrArg Prod.snd hwu
    · simp [sidePoint, z, mul_div_cancel₀ _ (Real.sqrt_pos.2 hμ).ne']

/-- The differential of the lift to space is injective. -/
theorem injective_fderiv_sidePoint (hg : 0 < g) {q : Space} (hq : (q 0, q 1) ∈ sideDomain g) :
    Function.Injective (fderiv ℝ (sidePoint g) q) := by
  obtain ⟨hF, hM⟩ := contDiffAt_sidePlane hg hq
  have hP : HasFDerivAt (fun a : Space => (a 0, a 1)) _ q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have hD := (hF.differentiableAt (by simp)).hasFDerivAt.comp q hP
  have hS₀ : HasFDerivAt (fun a : Space => sideStretch g (a 0, a 1)) _ q :=
    HasFDerivAt.comp (g := sideStretch g) q (hM.differentiableAt (by simp)).hasFDerivAt hP
  have hS := (hS₀.sqrt (profile_sidePlane hg hq).1.ne').mul
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hd := (contDiffAt_sidePoint hg hq).differentiableAt (by simp)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hi : ∀ i, HasFDerivAt (fun a => sidePoint g a i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (sidePoint g) q)) q := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hd.hasFDerivAt
  have e0 := DFunLike.congr_fun ((hi 0).unique hD.fst) v
  have e1 := DFunLike.congr_fun ((hi 1).unique hD.snd) v
  have e2 := DFunLike.congr_fun ((hi 2).unique hS) v
  simp [hv] at e0 e1 e2
  obtain ⟨h0, h1⟩ := Prod.ext_iff.1 ((injective_iff_map_eq_zero _).1
    (injective_fderiv_sidePlane hg hq) (v 0, v 1) (Prod.ext e0.symm e1.symm))
  replace h0 : v 0 = 0 := h0
  replace h1 : v 1 = 0 := h1
  simp [h0, h1, Prod.mk_zero_zero] at e2
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact e2.resolve_left (Real.sqrt_pos.2 (profile_sidePlane hg hq).1).ne'

/-- The differential of the embedding is bijective. -/
theorem bijective_differential_sideEmbedding (hg : 0 < g)
    (p : puncturedOpens ({base g} : Finset (Surface g))) :
    Function.Bijective (differential (𝓡 2) (𝓡 2) (sideEmbedding g) p) := by
  have hq := plane_mem_sideDomain hg (ne_base p)
  suffices h : Function.Injective (differential (𝓡 2) (𝓡 2) (sideEmbedding g) p) from
    ⟨h, LinearMap.surjective_of_injective
      (f := (differential (𝓡 2) (𝓡 2) (sideEmbedding g) p).toLinearMap) h⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : differential (𝓡 2) (𝓡 3) (incl ∘ sideEmbedding g) p v = 0 := by
    rw [differential_comp (contMDiff_incl.mdifferentiableAt (by simp))
      ((contMDiff_sideEmbedding hg).mdifferentiableAt (by simp))]
    simp [hv]
  rw [show incl ∘ sideEmbedding g = sidePoint g ∘ fun a => incl a.1 from
    funext (incl_sideEmbedding hg), differential_comp (g := sidePoint g)
      (f := fun a : puncturedOpens ({base g} : Finset (Surface g)) => incl a.1)
    ((contDiffAt_sidePoint hg hq).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_incl.comp contMDiff_subtype_val).mdifferentiableAt (n := ∞) (by simp))] at h1
  have h2 : differential (𝓡 2) (𝓡 3) (fun a => incl a.1) p v = 0 :=
    (injective_iff_map_eq_zero _).1 (by
      show Function.Injective (mfderiv (𝓡 3) (𝓡 3) (sidePoint g) (incl p.1))
      rw [mfderiv_eq_fderiv]
      exact injective_fderiv_sidePoint hg hq) _ h1
  rw [show (fun a : puncturedOpens ({base g} : Finset (Surface g)) => incl a.1) =
    incl ∘ Subtype.val from rfl, differential_comp (contMDiff_incl.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))] at h2
  exact (injective_iff_map_eq_zero _).1
    (((StandardCollar.orientation g).isOrientationPreserving_restrict
      (puncturedOpens ({base g} : Finset (Surface g))) p).bijective.injective) v
    ((injective_iff_map_eq_zero _).1 (injective_differential_incl p.1) _ h2)

/-- The holes' disc is translated by `(3, 0, 0)`, right of the squeeze. -/
theorem incl_sideEmbedding_of_le (hg : 0 < g) (p : puncturedOpens ({base g} : Finset (Surface g)))
    (hr : (incl p.1 0 - 3) ^ 2 + incl p.1 1 ^ 2 ≤ (3 * g - 3 / 2) ^ 2)
    (hx : 153 / 100 ≤ incl p.1 0) :
    incl (sideEmbedding g p) = incl p.1 + !₂[3, 0, 0] := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hG : radialPush g (plane p.1) = (incl p.1 0 + 3, incl p.1 1) :=
    radialPush_of_le (w := plane p.1) (Real.sqrt_le_iff.2 ⟨by linarith, hr⟩)
  have hP : sidePlane g (plane p.1) = (incl p.1 0 + 3, incl p.1 1) := by
    simp [sidePlane, hG, squeezeLeft_eq_self (g := g) (x := incl p.1 0 + 3) (by linarith),
      squeezeScale, show (113 : ℝ) / 25 ≤ incl p.1 0 + 3 by linarith]
  have hμ : sideStretch g (plane p.1) = 1 := by
    have hf : 1 / 2 ≤ rimFactor g (plane p.1) := by
      simp only [rimFactor, plane]
      nlinarith
    have hf' : 1 / 2 ≤ rimFactor (g + 1) (sidePlane g (plane p.1)) := by
      rw [hP]
      simp only [rimFactor]
      push_cast
      nlinarith
    obtain ⟨hρ, hρe⟩ := sideRatio_mul hg (plane_mem_sideDomain hg (ne_base p))
    obtain ⟨-, hK, hKm⟩ := collarRatio_spec
    have h1 := hKm (rimFactor g (plane p.1))
    have h2 := hKm (rimFactor (g + 1) (sidePlane g (plane p.1)))
    rw [bump_of_nonpos (by linarith), sub_zero] at h1 h2
    rw [sideStretch, div_eq_one_iff_eq (hK _).ne']
    rw [hρe] at h2 ⊢
    refine mul_right_cancel₀ (b := rimFactor g (plane p.1)) (by linarith) ?_
    linear_combination h2 - h1
  rw [incl_sideEmbedding hg]
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simp [sidePoint, show ((incl p.1 0), (incl p.1 1)) = plane p.1 from rfl, hP]
  · simp [sidePoint, show ((incl p.1 0), (incl p.1 1)) = plane p.1 from rfl, hP]
  · simp [sidePoint, show ((incl p.1 0), (incl p.1 1)) = plane p.1 from rfl, hμ]

/-- The surface without a point is connected. -/
theorem isPreconnected_punctured (g : ℕ) :
    IsPreconnected (univ : Set (puncturedOpens ({base g} : Finset (Surface g)))) := by
  rw [Topology.IsInducing.subtypeVal.isPreconnected_image.symm, image_univ, Subtype.range_coe]
  have : ConnectedSpace (Surface g) := inferInstance
  have h := Canon.isPreconnected_compl_finite (E := EuclideanSpace ℝ (Fin 2)) (M := Surface g)
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast one_lt_two)
    (finite_singleton (base g))
  simpa [puncturedOpens] using h

/-- The embedding preserves the orientations given by the collars. -/
theorem isOrientationPreserving_sideEmbedding (hg : 0 < g) :
    IsOrientationPreserving
      ((StandardCollar.orientation g).restrict (puncturedOpens ({base g} : Finset (Surface g))))
      (StandardCollar.orientation (g + 1)) (sideEmbedding g) := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set P : Finset (Surface g) := {base g}
  set o := StandardCollar.orientation g
  have hc := contMDiff_sideEmbedding hg
  have hsm := (contMDiff_sideEmbedding hg).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  -- a point of the upper sheet over the flat part where the plane is translated
  have hF : ∀ k, 1 / 2 < factor g k !₂[3, 13 / 10, 0] := fun k => by
    rcases k with _ | i
    · simp [factor]; nlinarith
    · simp [factor]; nlinarith [sq_nonneg (3 - 3 * (((i : ℕ) : ℝ) + 1))]
  have hreg : InRegion g (3, 13 / 10) := fun k => by linarith [hF k]
  obtain ⟨p₀, hi⟩ : ∃ p : Surface g, incl p = !₂[3, 13 / 10, √edge] :=
    ⟨lift g true (3, 13 / 10), by
      rw [incl_lift true hreg, profile_eq_edge fun k => (hF k).le]
      simp [sign]⟩
  have hp₀ : p₀ ∈ puncturedOpens P := by
    suffices p₀ ≠ base g by simpa [P, puncturedOpens] using this
    intro e
    have := congrArg (fun a => incl a 0) e
    simp [hi] at this
    linarith
  let x₀ : puncturedOpens P := ⟨p₀, hp₀⟩
  have hmove : ∀ᶠ a in 𝓝 x₀, incl (sideEmbedding g a) = incl a.1 + !₂[3, 0, 0] := by
    have hc' : Continuous fun a : puncturedOpens P => incl a.1 :=
      isEmbedding_incl.continuous.comp continuous_subtype_val
    have hU : IsOpen {a : Space | (a 0 - 3) ^ 2 + a 1 ^ 2 < (3 * g - 3 / 2) ^ 2 ∧
        153 / 100 < a 0} := by
      refine IsOpen.and ?_ ?_ <;> apply isOpen_lt <;> fun_prop
    filter_upwards [(hU.preimage hc').mem_nhds (show x₀ ∈ _ from by
      simp [x₀, hi]; constructor <;> nlinarith)] with a ha
    exact incl_sideEmbedding_of_le hg a ha.1.le ha.2.le
  have himg : incl (sideEmbedding g x₀) = !₂[6, 13 / 10, √edge] := by
    rw [hmove.self_of_nhds, show incl x₀.1 = _ from hi]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp
    norm_num
  have hF' : ∀ k, 1 / 2 < factor (g + 1) k !₂[6, 13 / 10, √edge] := fun k => by
    rcases k with _ | i
    · simp [factor]; nlinarith
    · simp [factor]; nlinarith [sq_nonneg (6 - 3 * (((i : ℕ) : ℝ) + 1))]
  have hflat : ∀ {n : ℕ} {q : Space}, (∀ k, 1 / 2 < factor n k q) →
      profile n =ᶠ[𝓝 q] fun _ => edge := fun {n q} h => by
    filter_upwards [eventually_all.2 fun k => ((contDiff_factor n k).continuous.continuousAt
      (x := q)).eventually (eventually_gt_nhds (h k))] with a ha
    exact profile_eq_edge fun k => (ha k).le
  have hF₀ : ∀ k, 1 / 2 < factor g k !₂[3, 13 / 10, √edge] := fun k => by
    have := hF k
    cases k <;> simpa [factor] using this
  -- compare on the surface itself, where the embedding is a translation of the plane
  let ι : puncturedOpens P → Surface g := Subtype.val
  have hres := o.isOrientationPreserving_restrict (puncturedOpens P)
  set e' : Surface g → Surface (g + 1) := fun a => ofPoint (base (g + 1)) (sidePoint g (incl a))
  have he : sideEmbedding g = e' ∘ ι := rfl
  have he' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e' p₀ :=
    (contMDiffAt_subtype_iff (U := puncturedOpens P) (f := e') (x := x₀)).1 (hc x₀)
  have hlocal : PreservesOrientationAt o (StandardCollar.orientation (g + 1)) e' p₀ := by
    refine preservesOrientationAt_of_translation (3, 0) he' ?_ ?_ ?_ ?_ ?_
    · rw [hi]; simpa using edge_pos
    · rw [hi]; exact hflat hF₀
    · show 0 < incl (sideEmbedding g x₀) 2
      rw [himg]; simpa using edge_pos
    · show profile (g + 1) =ᶠ[𝓝 (incl (sideEmbedding g x₀))] _
      rw [himg]; exact hflat hF'
    · have hmap : Filter.map ι (𝓝 x₀) = 𝓝 p₀ :=
        (puncturedOpens P).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x₀
      rw [← hmap, eventually_map]
      filter_upwards [hmove] with a ha
      show plane (sideEmbedding g a) = _
      have ha' : incl (sideEmbedding g a) = incl a.1 + !₂[3, 0, 0] := ha
      rw [plane, ha']
      simp [plane, ι]
  have hx₀ : PreservesOrientationAt (o.restrict (puncturedOpens P))
      (StandardCollar.orientation (g + 1)) (sideEmbedding g) x₀ := by
    rw [he]
    exact hlocal.comp (hres x₀) (he'.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  exact fun y => PreservesOrientationAt.of_isPreconnected (isPreconnected_punctured g)
    (fun z _ => hsm z) (fun z _ => bijective_differential_sideEmbedding hg z) (mem_univ x₀) hx₀
    (mem_univ y)

end Canon.StandardSurface

end
