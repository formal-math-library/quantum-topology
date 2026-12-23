import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.Lemmas.Checks.SuturedTori
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Lemmas.Sutured.ProductTop
import Canon.Manifold3.Irreducible.Sanity
import Canon.Surface.ChiMinus.Sanity
import Canon.Sutured.Models.BallExample
import Canon.Sutured.Models.BallSurface
import Canon.Sutured.Models.BallTwoSutures
import Canon.Sutured.Models.ClosedReducible
import Canon.Sutured.Models.MeridionalSutures
import Canon.Sutured.Models.ShellManifold
import Canon.Sutured.Models.ShellSutures
import Canon.Sutured.Models.ThickPants.NormNotMinimal
import Canon.Sutured.Models.TwoSuturesNotTaut
import Canon.Sutured.Basic
import Canon.Lemmas.Sutured.ReversalTaut
import Canon.Sutured.Models.ClosedSummand

/-!
# Tests for sutured manifolds

The ball with one suture along the equator is balanced, taut and a product, its `R₊` is the
closed upper cap and the suture runs counterclockwise seen from above.  Two parallel discs
represent the class of `R`, the empty surface does not.  The ball without sutures is neither
balanced, nor taut, nor a product, and `S¹ × S²` is not taut, being reducible.  The exterior of the
unknot with two meridional sutures and the 3-sphere less two balls are balanced; a solid torus whose
boundary is toral is not.  A solid torus with two longitudes as sutures is a product, with two
circles that bound discs it is not, and the shell between two spheres is none without sutures.
Products are balanced, and the identity on the top of a product is no condition of its own.
-/

namespace Sutured.Test

open scoped Manifold ContDiff RealInnerProductSpace
open Module Set Manifold Topology

noncomputable section

attribute [local instance] finrank_real_complex_fact'

universe u

/-- Example: the ball with one suture along the equator. -/
def ballSutured : SuturedManifold (ClosedBall.orientation 3) where
  numAnnuli := 1
  collar _ := ⟨band, contMDiff_band⟩
  collar_isEmbedding _ := band_isEmbedding
  collar_subset _ := by
    rintro _ ⟨p, rfl⟩
    rw [ClosedBall.boundary_eq]
    exact norm_bandPoint p
  collar_disjoint i j h := (h (Subsingleton.elim i j)).elim
  tori := ∅
  rPlus := cap 1
  rMinus := cap (-1)
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_cap _
  isClosed_rMinus := isClosed_cap _
  disjoint_rPlus_rMinus := by
    rw [disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    linarith
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [ClosedBall.boundary_eq]
    ext x
    constructor
    · intro hx
      by_cases h : |x.val 2| < (Real.sqrt 2)⁻¹
      · obtain ⟨p, hp, rfl⟩ := exists_band_eq hx h
        exact Or.inr (mem_iUnion.2 ⟨0, p, hp, rfl⟩)
      · refine Or.inl (Or.inl ?_)
        rcases le_abs.1 (not_lt.1 h) with h' | h'
        exacts [Or.inl ⟨hx, by simpa using h'⟩, Or.inr ⟨hx, by simpa using h'⟩]
    · rintro (((h | h) | h) | h)
      exacts [h.1, h.1, h.elim, by
        obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
        exact norm_bandPoint p]
  mem_rPlus_iff _ := band_mem_cap_one
  mem_rMinus_iff _ := band_mem_cap_neg
  positive _ := positive_band

theorem annuli_ballSutured :
    ballSutured.annuli = {x | ‖x.val‖ = 1 ∧ |x.val 2| ≤ (Real.sqrt 2)⁻¹} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    refine ⟨norm_bandPoint p, ?_⟩
    show |bandPoint p 2| ≤ _
    rw [bandPoint_apply_two, abs_le, ← heightFun_one]
    refine ⟨?_, strictMono_heightFun.monotone hp.2⟩
    have := strictMono_heightFun.monotone hp.1
    simpa [neg_div] using this
  · rintro ⟨hx, h⟩
    rcases h.lt_or_eq with h | h
    · obtain ⟨p, hp, rfl⟩ := exists_band_eq hx h
      exact mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, p, Ioo_subset_Icc_self hp, rfl⟩
    · have h1 := sum_sq_of_norm_eq_one hx
      have h2 : x.val 2 ^ 2 = 1 / 2 := by
        rw [← sq_abs, h]; linarith [two_mul_inv_sqrt_two_sq]
      have hw : (⟨Real.sqrt 2 * x.val 0, Real.sqrt 2 * x.val 1⟩ : ℂ) ∈
          Submonoid.unitSphere ℂ := by
        simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
          mem_sphere_zero_iff_norm]
        rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one, mul_pow, mul_pow,
          Real.sq_sqrt (by norm_num)]
        linarith
      refine mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, (⟨_, hw⟩, Real.sqrt 2 * x.val 2), ?_, ?_⟩
      · have : |Real.sqrt 2 * x.val 2| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < Real.sqrt 2), h,
            mul_inv_cancel₀ (by positivity)]
        exact abs_le.1 this
      · refine ClosedBall.ext ?_
        have hs : Real.sqrt (1 + (Real.sqrt 2 * x.val 2) ^ 2) = Real.sqrt 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), h2]; norm_num
        show bandPoint _ = _
        ext i
        fin_cases i <;> simp [bandPoint, hs]

theorem surfaceR_ballSutured : ballSutured.surfaceR = cap 1 ∪ cap (-1) := rfl

theorem cap_subset_surfaceR {σ : ℝ} (hσ : σ ^ 2 = 1) : cap σ ⊆ ballSutured.surfaceR := by
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  exacts [subset_union_left, subset_union_right]

theorem connectedComponentIn_surfaceR {x : ClosedBall 3} (hx : x ∈ ballSutured.surfaceR) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ connectedComponentIn ballSutured.surfaceR x = cap σ := by
  obtain ⟨σ, hσ, hsub⟩ := exists_subset_cap_of_isPreconnected
    isPreconnected_connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩
    (connectedComponentIn_subset _ _)
  exact ⟨σ, hσ, subset_antisymm hsub ((isPreconnected_cap hσ).subset_connectedComponentIn
    (hsub (mem_connectedComponentIn hx)) (cap_subset_surfaceR hσ))⟩

theorem isLoopIncompressible_surfaceR :
    Manifold3.IsLoopIncompressible ballSutured.surfaceR := by
  intro d hd hpre
  set C : Set (Metric.closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1}
  have hC : Surface.IsSimpleClosedCurve (d '' C) :=
    (Surface.boundsDisk_boundary_closedBall.image hd).isSimpleClosedCurve
  obtain ⟨γ, hγ, hrange⟩ := hC
  have hsub : d '' C ⊆ cap 1 ∪ cap (-1) := by
    rw [← surfaceR_ballSutured, ← hpre]; exact image_preimage_subset _ _
  obtain ⟨σ, hσ, hT⟩ := exists_subset_cap_of_isPreconnected
    (hrange ▸ isPreconnected_range hγ.continuous) (hrange ▸ range_nonempty γ) hsub
  let g : Circle → Metric.closedBall (0 : ℂ) 1 := fun z =>
    capDisc σ hσ ⟨γ z, hT (hrange ▸ mem_range_self z)⟩
  have hg : IsEmbedding g := (capDisc σ hσ).isEmbedding.comp (hγ.codRestrict _ _)
  have h1 : Surface.BoundsDisk (range g) :=
    Surface.IsSimpleClosedCurve.boundsDisk_closedBall ⟨g, hg, rfl⟩
  let e : Metric.closedBall (0 : ℂ) 1 → ↥ballSutured.surfaceR :=
    inclusion (cap_subset_surfaceR hσ) ∘ (capDisc σ hσ).symm
  have h2 := h1.image (e := e)
    ((IsEmbedding.inclusion _).comp (capDisc σ hσ).symm.isEmbedding)
  convert h2 using 1
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz⟩ : (y : ClosedBall 3) ∈ range γ := hrange ▸ hy
    exact ⟨g z, mem_range_self z, Subtype.ext (by simp [e, g, hz])⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    show _ ∈ d '' C
    simp only [e, g, Function.comp_apply, Homeomorph.symm_apply_apply, Set.coe_inclusion]
    exact hrange ▸ mem_range_self z

theorem mem_rPlus_ballSutured (x : ClosedBall 3) :
    x ∈ ballSutured.rPlus ↔ ‖x.val‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ x.val 2 := by
  simp [ballSutured, cap]

theorem suture_ballSutured_val (z : Circle) :
    (ballSutured.suture ⟨0, Nat.one_pos⟩ z).val = !₂[(z : ℂ).re, (z : ℂ).im, 0] := by
  ext i
  fin_cases i <;> simp [SuturedManifold.suture, ballSutured, band, bandPoint]

theorem boundary_nonempty_inter_annuli {x : ClosedBall 3} (hx : x ∈ (𝓡∂ 3).boundary (ClosedBall 3)) :
    (connectedComponentIn ((𝓡∂ 3).boundary (ClosedBall 3)) x ∩ ballSutured.annuli).Nonempty := by
  rw [ClosedBall.boundary_eq] at hx ⊢
  have hS : IsPreconnected {p : ClosedBall 3 | ‖p.val‖ = 1} := by
    have he : {p : ClosedBall 3 | ‖p.val‖ = 1} =
        ClosedBall.val ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      ext p; simp
    rw [he, ← ClosedBall.isEmbedding_val.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
    · refine (isConnected_sphere ?_ (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one).isPreconnected
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    · intro v hv
      exact ⟨ClosedBall.mk v (mem_sphere_zero_iff_norm.1 hv).le, rfl⟩
  refine ⟨band (1, 0), hS.subset_connectedComponentIn hx subset_rfl (norm_bandPoint _), ?_⟩
  exact mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, (1, 0), by simp, rfl⟩

/-- Example: the ball with one suture is balanced. -/
theorem isBalanced_ballSutured : ballSutured.IsBalanced := by
  refine ⟨fun x => ⟨band (1, 0), ?_, ?_⟩,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant nonempty_homeomorph_caps.some,
    fun x hx => boundary_nonempty_inter_annuli hx⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _
  · rw [ClosedBall.boundary_eq]; exact norm_bandPoint _

/-- Example: the ball with one suture is the product over the disc. -/
theorem isProduct_ballSutured : ballSutured.IsProduct := by
  have hsq := two_mul_inv_sqrt_two_sq
  refine ⟨rfl, fun x hx => ?_, continuous_capProdEquiv.homeoOfEquivCompactToT2, fun x => ?_, ?_,
    ?_⟩
  · have hpre : IsPreconnected (cap 1) := by
      rw [isPreconnected_iff_preconnectedSpace]
      have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      exact (capDisc 1 (one_pow 2)).symm.surjective.denseRange.preconnectedSpace
        (capDisc 1 (one_pow 2)).symm.continuous
    refine ⟨band (1, 1), hpre.subset_connectedComponentIn hx subset_rfl
      ((band_mem_cap_one _).2 le_rfl), ?_⟩
    exact mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, (1, 1), by simp, rfl⟩
  · exact ClosedBall.ext (push_drum_top x _)
  · ext u
    constructor
    · rintro ⟨⟨x, t, ht⟩, hs, rfl⟩
      change t = -1 at hs
      subst hs
      have e := push_drum_bot x ht
      show ‖push _‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ -1 * push _ 2
      erw [e]
      exact ⟨norm_eq_one_of_sum_sq (by simpa using sum_sq_of_norm_eq_one x.2.1),
        by simpa using x.2.2⟩
    · intro hu
      refine ⟨capProdEquiv.symm u, ?_, capProdEquiv.apply_symm_apply u⟩
      have hu' : ‖u.val‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ -1 * u.val 2 := hu
      have h2 := half_le_sq_of_mem_cap (σ := -1) (by norm_num) hu
      have h1 := sum_sq_of_norm_eq_one hu'.1
      have hg : drumGauge u.val = 1 := by
        refine le_antisymm (max_le hu'.1.le ?_) (hu'.1.symm.le.trans (norm_le_drumGauge _))
        rw [rho, ← Real.sqrt_mul (by norm_num), Real.sqrt_le_one]; linarith
      show pull u.val 2 / footPoint (pull u.val) 2 = -1
      have hp : pull u.val = u.val := by rw [pull, hg, hu'.1, div_one, one_smul]
      have hneg : u.val 2 < 0 := by
        have : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
        linarith [hu'.2]
      simp only [hp, footPoint]
      simp
      rw [show 1 - (u.val 0 ^ 2 + u.val 1 ^ 2) = (-u.val 2) ^ 2 by linarith [neg_sq (u.val 2)],
        Real.sqrt_sq (by linarith), div_neg, div_self hneg.ne]
  · rw [annuli_ballSutured]
    ext u
    constructor
    · rintro ⟨⟨x, t⟩, hx, rfl⟩
      have hx' : ‖x.1.val‖ = 1 ∧ |x.1.val 2| ≤ (Real.sqrt 2)⁻¹ := hx
      have hz : x.1.val 2 = (Real.sqrt 2)⁻¹ :=
        le_antisymm (le_of_abs_le hx'.2) (by simpa using x.2.2)
      exact push_drum_side x t hz
    · rintro ⟨hu, hz⟩
      refine ⟨capProdEquiv.symm u, ?_, capProdEquiv.apply_symm_apply u⟩
      have h1 := sum_sq_of_norm_eq_one hu
      have h2 : u.val 2 ^ 2 ≤ 1 / 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (u.val 2)]
      have hrho : 1 / 2 ≤ u.val 0 ^ 2 + u.val 1 ^ 2 := by linarith
      have hr : 0 < Real.sqrt (u.val 0 ^ 2 + u.val 1 ^ 2) := Real.sqrt_pos.2 (by linarith)
      have hg : drumGauge u.val = Real.sqrt 2 * rho u.val := by
        refine max_eq_right ?_
        rw [hu, rho, ← Real.sqrt_mul (by norm_num), Real.one_le_sqrt]; linarith
      show ‖footPoint (pull u.val)‖ = 1 ∧ |footPoint (pull u.val) 2| ≤ _
      refine ⟨(footPoint_mem u.norm_val_le).1, ?_⟩
      have h3 : pull u.val 0 ^ 2 + pull u.val 1 ^ 2 = 1 / 2 := by
        simp [pull, hu, hg, rho, mul_pow]
        field_simp
        rw [Real.sq_sqrt (by linarith)]
      simp [footPoint, h3]
      norm_num [abs_of_nonneg]

/-- `R₊` and `R₋` of the ball are two discs and have complexity `0`. -/
theorem hasChiMinus_surfaceR_ballSutured : Surface.HasChiMinus ballSutured.surfaceR 0 := by
  let σ : Bool → ℝ := fun b => if b then 1 else -1
  have hσ : ∀ b, σ b ^ 2 = 1 := by intro b; cases b <;> simp [σ]
  let C : Bool → Set ↥ballSutured.surfaceR := fun b => Subtype.val ⁻¹' cap (σ b)
  have hopen : ∀ b, IsOpen (C b) := by
    intro b
    cases b
    · convert isOpen_lower.preimage continuous_subtype_val using 1
      ext y
      refine ⟨fun h => cap_neg_subset_lower h, fun h => y.2.resolve_left fun h' => ?_⟩
      exact lt_asymm (show 0 < (y : ClosedBall 3).val 2 from cap_one_subset_upper h') (show (y : ClosedBall 3).val 2 < 0 from h)
    · convert isOpen_upper.preimage continuous_subtype_val using 1
      ext y
      refine ⟨fun h => cap_one_subset_upper h, fun h => y.2.resolve_right fun h' => ?_⟩
      exact lt_asymm (show 0 < (y : ClosedBall 3).val 2 from h) (show (y : ClosedBall 3).val 2 < 0 from cap_neg_subset_lower h')
  have h := Surface.ChiMinusSanity.hasChiMinus_of_fintype C (fun _ => 0) (fun _ => 1) hopen ?_ ?_ ?_
  · simpa [Surface.chiMinusOfType] using h
  · intro a b hab
    refine disjoint_left.2 fun y (ha : (y : ClosedBall 3) ∈ cap (σ a)) hb => ?_
    replace hb : (y : ClosedBall 3) ∈ cap (σ b) := hb
    cases a <;> cases b <;> simp_all [σ]
    · exact notMem_cap_neg hb ha
    · exact notMem_cap_neg ha hb
  · refine eq_univ_of_forall fun y => ?_
    rcases y.2 with h | h
    exacts [mem_iUnion.2 ⟨true, h⟩, mem_iUnion.2 ⟨false, h⟩]
  · intro b
    refine Surface.BasicSanity.isOfType_closedDisc_complex.of_homeomorph
      ((capDisc (σ b) (hσ b)).symm.trans
        { toFun := fun x => ⟨⟨x.1, cap_subset_surfaceR (hσ b) x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
          continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ })

/-- Example: the ball with one suture is taut. -/
theorem isTaut_ballSutured : ballSutured.IsTaut := by
  refine ⟨?_, fun x hx => ?_, isLoopIncompressible_surfaceR, 0, hasChiMinus_surfaceR_ballSutured,
    fun _ _ _ _ => Nat.zero_le _⟩
  · have h : Manifold3.IsIrreducible (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      fun _ hc => Manifold3.exists_ball_of_bicollar_closedBall finrank_euclideanSpace_fin hc
    exact h
  · obtain ⟨σ, hσ, he⟩ := connectedComponentIn_surfaceR hx
    rw [he]
    exact Manifold3.not_nonempty_homeomorph_sphere_of_homeomorph_closedBall ⟨capDisc σ hσ⟩

theorem exp_pi_ne_one : Circle.exp Real.pi ≠ 1 := by
  intro h
  rw [← Circle.exp_zero, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have h2 : (1 : ℝ) = m * 2 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h3 : (1 : ℤ) = m * 2 := by exact_mod_cast h2
  omega

/-- A fibre with a product neighbourhood of a map with a lift `4π` on the upper and `0` on the
lower cap represents the class of `R`. -/
theorem isHomologousToR_of_lift (Φ : C(ClosedBall 3, ℝ)) {S : Set (ClosedBall 3)}
    (hS : (fun x => Circle.exp (Φ x)) ⁻¹' {Circle.exp Real.pi} = S)
    (e : ↥((fun x => Circle.exp (Φ x)) ⁻¹' {w | w ≠ 1}) ≃ₜ ↥{w : Circle | w ≠ 1} × ↥S)
    (he : ∀ x, ((e x).1 : Circle) = Circle.exp (Φ x))
    (h1 : ∀ x ∈ cap 1, Φ x = 2 * Real.pi * 2) (h0 : ∀ x ∈ cap (-1), Φ x = 0) :
    ballSutured.IsHomologousToR S := by
  refine ⟨⟨fun x => Circle.exp (Φ x), Circle.exp.continuous.comp Φ.continuous⟩,
    Circle.exp Real.pi, {w | w ≠ 1}, e, ?_, exp_pi_ne_one, isOpen_ne, exp_pi_ne_one, hS, he,
    fun c θ hθ => ?_⟩
  · rintro x (hx | hx)
    · show Circle.exp (Φ x) = 1
      rw [h1 x hx, mul_two, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · show Circle.exp (Φ x) = 1
      rw [h0 x hx, Circle.exp_zero]
  · have hk : ∀ t, θ t = Φ (c t) + (θ 0 - Φ (c 0)) := by
      refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq θ.continuous
        ((Φ.continuous.comp c.continuous).add continuous_const) (funext fun t => ?_) 0
        (by simp))
      show Circle.exp (θ t) = Circle.exp (Φ (c t) + (θ 0 - Φ (c 0)))
      rw [Circle.exp_add, Circle.exp_sub, hθ, hθ]
      show Circle.exp (Φ (c t)) = _ * (Circle.exp (Φ (c 0)) / Circle.exp (Φ (c 0)))
      rw [div_self', mul_one]
    refine ⟨fun h => by rw [hk 1, h]; ring, fun hc0 hc1 => ?_⟩
    have hd : ∀ y, y ∈ cap (-1) → y ∉ ballSutured.rPlus := fun y hy hy' =>
      notMem_cap_neg hy' hy
    rcases hc0 with a | a <;> rcases hc1 with b | b
    · rw [hk 1, h1 _ a, h1 _ b, if_pos a, if_pos b]; ring
    · rw [hk 1, h1 _ a, h0 _ b, if_pos a, if_neg (hd _ b)]; ring
    · rw [hk 1, h0 _ a, h1 _ b, if_neg (hd _ a), if_pos b]; ring
    · rw [hk 1, h0 _ a, h0 _ b, if_neg (hd _ a), if_neg (hd _ b)]; ring

/-- Example: two parallel discs represent the class of `R` in the ball. -/
theorem isHomologousToR_twoDiscs : ballSutured.IsHomologousToR twoDiscs :=
  isHomologousToR_of_lift ⟨turn, continuous_turn⟩ preimage_exp_turn slabHomeomorph (fun _ => rfl)
    (fun _ => turn_of_mem_cap_one) (fun _ => turn_of_mem_cap_neg)

/-- A sutured manifold can have an annulus. -/
theorem exists_numAnnuli_pos :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o), 0 < γ.numAnnuli :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, Nat.one_pos⟩

/-- The suture of the ball with the upper cap as `R₊` runs round this cap counterclockwise: the band
about the equator, with its circle in this sense, is a collar. -/
theorem exists_collar_band : ∃ (γ : SuturedManifold (ClosedBall.orientation 3))
    (i : Fin γ.numAnnuli), ∀ p, γ.collar i p = band p :=
  ⟨ballSutured, ⟨0, Nat.one_pos⟩, fun _ => rfl⟩

/-- **The sense of a suture**: in some sutured manifold an outward vector, the velocity along the
suture and the one across the annulus towards `R₊` are a positive basis in this order. -/
theorem exists_isPositiveFrame_suture :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (i : Fin γ.numAnnuli)
      (ν : TangentSpace (𝓡∂ 3) (γ.collar i (1, 0))),
      Manifold.IsOutwardPointing (𝓡∂ 3) (γ.collar i (1, 0)) ν ∧
        IsPositiveFrame o (γ.collar i (1, 0))
          ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (1 * Circle.exp s, 0)) 0 (1 : ℝ),
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (1, s)) 0 (1 : ℝ)] := by
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (I := 𝓡∂ 3)
    (ballSutured.collar_subset ⟨0, Nat.one_pos⟩ ⟨(1, 0), rfl⟩)
  exact ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ballSutured, ⟨0, Nat.one_pos⟩, ν, hν, ballSutured.positive _ 1 0 ν hν⟩

/-- There are sutured manifolds with annuli and every collar in one of them is injective. -/
theorem exists_numAnnuli_pos_and_injective :
    (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o), 0 < γ.numAnnuli) ∧
      ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
        [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] (o : Manifold.Orientation (𝓡∂ 3) X)
        (γ : SuturedManifold o) (i : Fin γ.numAnnuli), Function.Injective (γ.collar i) :=
  ⟨exists_numAnnuli_pos, fun _ _ _ _ _ _ _ γ i => (γ.collar_isEmbedding i).injective⟩

/-- A representative of the class of `R` can meet a path from `R₋` to `R₊` twice only: the class
is the sum of `R₊` and `R₋`. -/
theorem exists_isHomologousToR_crossed_twice :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : Set X)
      (c : C(unitInterval, X)) (a b : unitInterval),
      γ.IsHomologousToR S ∧ c 0 ∈ γ.rMinus ∧ c 1 ∈ γ.rPlus ∧ ∀ t, c t ∈ S → t = a ∨ t = b := by
  let c : C(unitInterval, ClosedBall 3) :=
    ⟨fun t => ClosedBall.mk !₂[0, 0, 2 * (t : ℝ) - 1] (by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_one]
        simp [sq_abs]
        exact abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩),
      Continuous.subtype_mk (by fun_prop) _⟩
  have hc : ∀ t, (c t).val = !₂[0, 0, 2 * (t : ℝ) - 1] := fun _ => rfl
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hs2 : (Real.sqrt 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have hk : (2 * Real.sqrt 2)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 2 by norm_num)])⟩
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ballSutured, twoDiscs, c, ⟨(1 + (2 * Real.sqrt 2)⁻¹) / 2, by
      constructor <;> linarith [hk.1, hk.2]⟩, ⟨(1 - (2 * Real.sqrt 2)⁻¹) / 2, by
      constructor <;> linarith [hk.1, hk.2]⟩, isHomologousToR_twoDiscs, ?_, ?_, fun t ht => ?_⟩
  · refine ⟨norm_eq_one_of_sum_sq (by simp [hc]), ?_⟩
    simpa [hc] using hs2
  · refine ⟨norm_eq_one_of_sum_sq (by simp [hc]; norm_num), ?_⟩
    simp [hc]; linarith
  · rcases ht with h | h <;> simp [hc] at h
    · left; ext; simp; field_simp; linarith
    · right; ext; simp; field_simp; linarith

/-- A balanced sutured manifold can have `R₊` and `R₋` of positive Euler characteristic, as the
ball with one suture has. -/
theorem exists_isBalanced_pos :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o), γ.IsBalanced ∧
        0 < AlgebraicTopology.eulerCharacteristic γ.rPlus ∧
        0 < AlgebraicTopology.eulerCharacteristic γ.rMinus := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have hcap : ∀ (σ : ℝ) (_ : σ ^ 2 = 1),
      0 < AlgebraicTopology.eulerCharacteristic (cap σ) := fun σ hσ => by
    rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
      (capDisc σ hσ), AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible]
    exact one_pos
  exact ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, isBalanced_ballSutured, hcap 1 (one_pow 2), hcap (-1) (by norm_num)⟩

/-- A product sutured manifold can have a nonempty `R₊`, as the ball with one suture has. -/
theorem exists_isProduct_rPlus_nonempty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
        γ.IsProduct ∧ γ.rPlus.Nonempty :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, isProduct_ballSutured, band (1, 1), (band_mem_cap_one _).2 le_rfl⟩

/-- In the ball a surface of complexity `4` represents the class of `R`, whose complexity is `0`:
the minimum that tautness asks for is a true restriction. -/
theorem exists_isTaut_larger_surface :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (S : Set X),
      γ.IsTaut ∧ (∀ c, Surface.HasChiMinus γ.surfaceR c → c = 0) ∧ γ.IsHomologousToR S ∧
        Surface.HasChiMinus S 4 := by
  obtain ⟨Φ, e, he, h1, h0, h4⟩ := exists_turn_genusTwo
  exact ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, _, isTaut_ballSutured, fun c hc => Surface.ChiMinusSanity.hasChiMinus_unique hc
      hasChiMinus_surfaceR_ballSutured, isHomologousToR_of_lift Φ rfl e he h1 h0, h4⟩

/-- Non-example: `S¹ × S²` without sutures is not taut, though its empty `R` is incompressible
and of least complexity: irreducibility is a true restriction. -/
theorem exists_not_isTaut_closed :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
        ¬ γ.IsTaut ∧ γ.surfaceR = ∅ ∧ Manifold3.IsLoopIncompressible γ.surfaceR ∧
          Surface.HasChiMinus γ.surfaceR 0 := by
  refine ⟨CircleSphere, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    closedReducible, fun h => ?_, union_self _, fun d _ hd => ?_, ?_⟩
  · have e : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} = Metric.sphere 0 1 := by
      ext x
      simp
    exact Manifold3.not_isIrreducible_circle_prod_sphere (h.1.of_homeomorph
      ((Homeomorph.refl Circle).prodCongr (Homeomorph.setCongr e).symm))
  · have h1 : (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1) ∈ d ⁻¹' closedReducible.surfaceR := by
      rw [hd]
      simp
    exact absurd h1 (by simp [closedReducible, SuturedManifold.surfaceR])
  · have : IsEmpty ↥closedReducible.surfaceR :=
      ⟨fun x => x.2.elim (fun h => h.elim) fun h => h.elim⟩
    exact Surface.ChiMinusSanity.hasChiMinus_of_isEmpty _

/-- The empty surface does not represent the class of `R` in the ball. -/
theorem not_isHomologousToR_empty : ¬ ballSutured.IsHomologousToR ∅ := by
  rintro ⟨f, p, U, h, -, -, -, -, hS, -, hlift⟩
  let c : C(unitInterval, ClosedBall 3) :=
    ⟨fun t => ClosedBall.mk !₂[0, 0, 2 * (t : ℝ) - 1] (by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_one]
        simp [sq_abs]
        exact abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩),
      Continuous.subtype_mk (by fun_prop) _⟩
  have hc : ∀ t, (c t).val = !₂[0, 0, 2 * (t : ℝ) - 1] := fun _ => rfl
  obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = f (c 0) := ⟨_, Circle.exp_arg _⟩
  let θ := Circle.isCoveringMap_exp.liftPath (f.comp c) a ha.symm
  have hl : ∀ t, Circle.exp (θ t) = f (c t) := fun t =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts (f.comp c) a ha.symm) t
  have hs : (Real.sqrt 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have h0 : c 0 ∈ cap (-1) := by
    refine ⟨norm_eq_one_of_sum_sq (by simp [hc]), ?_⟩
    simpa [hc] using hs
  have h1 : c 1 ∈ cap 1 := by
    refine ⟨norm_eq_one_of_sum_sq (by simp [hc]; norm_num), ?_⟩
    simp [hc]; linarith
  have e := (hlift c θ hl).2 (Or.inr h0) (Or.inl h1)
  rw [if_pos (show c 1 ∈ ballSutured.rPlus from h1), if_neg (show c 0 ∉ ballSutured.rPlus from fun h => notMem_cap_neg h h0)] at e
  obtain ⟨b, hb⟩ : ∃ b, Circle.exp b = p := ⟨_, Circle.exp_arg p⟩
  let y := toIcoMod Real.two_pi_pos (θ 0) b
  have hy : y ∈ Icc (θ 0) (θ 1) := by
    have h := toIcoMod_mem_Ico Real.two_pi_pos (θ 0) b
    exact ⟨h.1, by linarith [h.2, Real.pi_pos]⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one (α := unitInterval))
    θ.continuous.continuousOn hy
  have : f (c t) = p := by
    rw [← hl, ht, ← hb, Circle.exp_eq_exp]
    refine ⟨-toIcoDiv Real.two_pi_pos (θ 0) b, ?_⟩
    simp only [y, toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  exact Set.notMem_empty (c t) (hS ▸ this)

/-- A connected part of the boundary that meets the tori lies in them. -/
theorem subset_tori_of_isPreconnected {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} (γ : SuturedManifold o) {s : Set X}
    (hs : IsPreconnected s) (hb : s ⊆ (𝓡∂ 3).boundary X) {x : X} (hx : x ∈ s)
    (hxt : x ∈ γ.tori) : s ⊆ γ.tori := by
  have hI : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by ext p; simp
  have hA : IsClosed γ.annuli := isClosed_iUnion_of_finite fun i => by
    rw [hI]
    exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed
  have hd : γ.tori ∩ (γ.rPlus ∪ γ.rMinus ∪ γ.annuli) = ∅ :=
    disjoint_iff_inter_eq_empty.1 (disjoint_union_right.2 ⟨γ.disjoint_tori,
      disjoint_iUnion_right.2 fun i =>
        (γ.disjoint_tori_collar i).mono_right (image_subset_range _ _)⟩)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hs _ _ γ.isClosed_tori
    ((γ.isClosed_rPlus.union γ.isClosed_rMinus).union hA) (hb.trans ?_)
    (by simp [hd])).resolve_right fun h => hd.subset ⟨hxt, h hx⟩
  rw [γ.boundary_eq]
  rintro y ((hy | hy) | hy)
  · exact Or.inr (Or.inl hy)
  · exact Or.inl hy
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
    exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩))

/-- A balanced sutured manifold has no toral component. -/
theorem tori_eq_empty_of_isBalanced {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} (γ : SuturedManifold o) (h : γ.IsBalanced) :
    γ.tori = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hxb : x ∈ (𝓡∂ 3).boundary X := by rw [γ.boundary_eq]; exact Or.inl (Or.inr hx)
  obtain ⟨y, hy, hya⟩ := h.2.2 x hxb
  obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hya
  exact disjoint_left.1 (γ.disjoint_tori_collar i) (subset_tori_of_isPreconnected γ
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ x)
    (mem_connectedComponentIn hxb) hx hy) ⟨p, rfl⟩

/-- Non-example: a sutured ball has no toral boundary component, as its boundary is a sphere. -/
theorem tori_eq_empty_ball (γ : SuturedManifold (ClosedBall.orientation 3)) : γ.tori = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  let e : ↥((𝓡∂ 3).boundary (ClosedBall 3)) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun x => ⟨x.1.val, mem_sphere_zero_iff_norm.2 (ClosedBall.boundary_eq.subset x.2)⟩
      invFun := fun y => ⟨ClosedBall.mk y.1 (mem_sphere_zero_iff_norm.1 y.2).le,
        ClosedBall.boundary_eq.symm.subset (mem_sphere_zero_iff_norm.1 y.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (ClosedBall.continuous_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hs : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hc : IsPreconnected ((𝓡∂ 3).boundary (ClosedBall 3)) :=
    isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
  have ht : γ.tori ⊆ (𝓡∂ 3).boundary (ClosedBall 3) := fun y hy => by
    rw [γ.boundary_eq]
    exact Or.inl (Or.inr hy)
  obtain ⟨f⟩ := γ.tori_torus x hx
  rw [ht.antisymm (subset_tori_of_isPreconnected γ hc subset_rfl (ht hx) hx),
    hc.connectedComponentIn (ht hx)] at f
  exact (Circle.isEmpty_homeomorph_prod_sphere Circle).false (f.symm.trans e)

/-- There are product sutured manifolds with annuli. -/
theorem exists_isProduct_numAnnuli_pos :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
      γ.IsProduct ∧ 0 < γ.numAnnuli :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, isProduct_ballSutured, Nat.one_pos⟩

/-- The sutures can lie off `R(γ)`: they are in the middle of the annuli. -/
theorem exists_suture_notMem_surfaceR :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
      0 < γ.numAnnuli ∧ ∀ i z, γ.suture i z ∉ γ.surfaceR :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, Nat.one_pos, fun i z h => h.elim
      (fun h => absurd ((ballSutured.mem_rPlus_iff i (z, 0)).1 h) (by norm_num))
      fun h => absurd ((ballSutured.mem_rMinus_iff i (z, 0)).1 h) (by norm_num)⟩

/-- There are balanced sutured manifolds without tori and with boundary. -/
theorem exists_isBalanced_tori_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
      γ.IsBalanced ∧ γ.tori = ∅ ∧ ((𝓡∂ 3).boundary X).Nonempty :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, isBalanced_ballSutured, tori_eq_empty_of_isBalanced _ isBalanced_ballSutured,
    _, ballSutured.collar_subset ⟨0, Nat.one_pos⟩ ⟨(1, 0), rfl⟩⟩

/-- Example of the source: the 3-sphere less two balls, with one suture on each boundary sphere,
is balanced. -/
theorem isBalanced_shell : Shell.sutures.IsBalanced := Shell.isBalanced_sutures

/-- The solid torus is connected. -/
theorem preconnectedSpace_solidTorus : PreconnectedSpace SolidTorus := by
  have h : IsPreconnected SolidTorus.carrier := by
    rw [← SolidTorus.range_val, SolidTorus.range_val_eq_exterior, isPreconnected_iff_preconnectedSpace]
    have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    exact Surgery.Unknot.exteriorHomeo.surjective.denseRange.preconnectedSpace
      Surgery.Unknot.exteriorHomeo.continuous
  exact isPreconnected_iff_preconnectedSpace.1 h

/-- The two parts of `R(γ)` of the solid torus with two meridional sutures are exchanged by the
reflection in the coordinate `x₁`. -/
theorem nonempty_homeomorph_solidTorus :
    Nonempty (SolidTorus.sutures.rPlus ≃ₜ SolidTorus.sutures.rMinus) := by
  have key : ∀ p : SolidTorus, (!₂[p.ambient 0, -p.ambient 1, p.ambient 2, p.ambient 3] :
      SolidTorus.Space) ∈ Metric.sphere (0 : SolidTorus.Space) 1 := fun p => by
    have h := SolidTorus.sum_sq_ambient p
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simpa [sq_abs] using h
  let f : SolidTorus → SolidTorus := fun p => SolidTorus.mk ⟨_, key p⟩ (by
    show 0 ≤ 1 / 2 - SolidTorus.radial _
    have h : 0 ≤ 1 / 2 - SolidTorus.radial p.ambient := p.2
    simpa [SolidTorus.radial] using h)
  have hf : ∀ p, f (f p) = p := fun p => SolidTorus.ambient_injective (by
    ext i
    fin_cases i <;> simp [f, SolidTorus.ambient])
  have hc : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _) _
    have h := fun k : Fin 4 =>
      (EuclideanSpace.proj k : SolidTorus.Space →L[ℝ] ℝ).continuous.comp SolidTorus.continuous_ambient
    fin_cases i
    exacts [h 0, (h 1).neg, h 2, h 3]
  let e : SolidTorus ≃ₜ SolidTorus := ⟨⟨f, f, hf, hf⟩, hc, hc⟩
  have h : e '' SolidTorus.sutures.rPlus = SolidTorus.sutures.rMinus := by
    have h1 : ∀ p ∈ SolidTorus.sutures.rPlus, e p ∈ SolidTorus.sutures.rMinus := by
      rintro p ⟨hr, hp⟩
      refine ⟨?_, neg_le_neg hp⟩
      show SolidTorus.radial !₂[p.ambient 0, -p.ambient 1, p.ambient 2, p.ambient 3] = 1 / 2
      simpa [SolidTorus.radial] using hr
    refine subset_antisymm (image_subset_iff.2 h1) fun p hp => ⟨e p, ?_, hf p⟩
    obtain ⟨hr, hp⟩ := hp
    refine ⟨?_, le_neg_of_le_neg hp⟩
    show SolidTorus.radial !₂[p.ambient 0, -p.ambient 1, p.ambient 2, p.ambient 3] = 1 / 2
    simpa [SolidTorus.radial] using hr
  exact ⟨(e.image _).trans (Homeomorph.setCongr h)⟩

/-- Example of the source: the exterior of the unknot of the 3-sphere, with two oppositely oriented
meridians as its sutures, is balanced. -/
theorem isBalanced_unknotExterior :
    range SolidTorus.val = (Knot.SphereTube.tube 0).exterior ∧ SolidTorus.sutures.IsBalanced := by
  have := preconnectedSpace_solidTorus
  have hb := SolidTorus.collar_mem_boundary 0 (1, 0)
  refine ⟨SolidTorus.range_val_eq_exterior, fun x => ⟨_, ?_, hb⟩,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
      nonempty_homeomorph_solidTorus.some, fun x hx => ⟨SolidTorus.collar 0 (1, 0), ?_, ?_⟩⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _
  · rw [Checks.SuturedTori.isPreconnected_boundary.connectedComponentIn hx]
    exact hb
  · exact mem_iUnion.2 ⟨(0 : Fin 2), (1, 0), by simp, rfl⟩

/-- Example: the boundary torus of a solid torus as a toral component.  The sutured manifold is then
not balanced. -/
theorem exists_tori_eq_boundary : ∃ γ : SuturedManifold SolidTorus.orientation,
    γ.tori = (𝓡∂ 3).boundary SolidTorus ∧ γ.tori.Nonempty ∧ ¬ γ.IsBalanced := by
  have h : ((𝓡∂ 3).boundary SolidTorus).Nonempty := ⟨_, SolidTorus.collar_mem_boundary 0 (1, 0)⟩
  exact ⟨Checks.SuturedTori.toral, rfl, h, fun hb => h.ne_empty (tori_eq_empty_of_isBalanced _ hb)⟩

/-- Example: the solid torus with two longitudes as sutures is the product over an annulus. -/
theorem isProduct_longitudes : SolidTorusExample.sutured.IsProduct :=
  SolidTorusExample.isProduct_sutured

/-- The source's form: a product sutured manifold is `R × [-1, 1]` for some surface `R`, with the
top as `R₊`, the bottom as `R₋` and the product of the boundary `B` of `R` with the interval as the
annuli, `B` meeting every component of `R`. -/
theorem isProduct_iff_exists_surface {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} (γ : SuturedManifold o) :
    γ.IsProduct ↔ γ.tori = ∅ ∧ ∃ (R : Type u) (_ : TopologicalSpace R) (B : Set R)
      (g : R × Icc (-1 : ℝ) 1 ≃ₜ X), (∀ x : R, (connectedComponent x ∩ B).Nonempty) ∧
        g '' {p | (p.2 : ℝ) = 1} = γ.rPlus ∧ g '' {p | (p.2 : ℝ) = -1} = γ.rMinus ∧
          g '' {p | p.1 ∈ B} = γ.annuli := by
  constructor
  · rintro ⟨ht, hc, h, htop, hbot, hann⟩
    refine ⟨ht, γ.rPlus, inferInstance, {x | (x : X) ∈ γ.annuli}, h, fun x => ?_, ?_, hbot, hann⟩
    · obtain ⟨_, hy, hy'⟩ := hc x x.2
      rw [connectedComponentIn_eq_image x.2] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      exact ⟨y, hy, hy'⟩
    · ext x
      constructor
      · rintro ⟨⟨y, t⟩, ht, rfl⟩
        obtain rfl : t = ⟨1, by norm_num⟩ := Subtype.ext ht
        rw [htop]
        exact y.2
      · intro hx
        exact ⟨(⟨x, hx⟩, ⟨1, by norm_num⟩), rfl, htop ⟨x, hx⟩⟩
  · rintro ⟨ht, R, _, B, g, hc, htop, hbot, hann⟩
    let one : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    have hmem : ∀ x, g (x, one) ∈ γ.rPlus := fun x => by
      rw [← htop]
      exact ⟨_, rfl, rfl⟩
    have hone : ∀ y : γ.rPlus, g ((g.symm y).1, one) = y := fun y => by
      obtain ⟨p, hp, hy⟩ : (y : X) ∈ g '' {p | (p.2 : ℝ) = 1} := by rw [htop]; exact y.2
      rw [← hy, g.symm_apply_apply, show one = p.2 from Subtype.ext hp.symm]
    let e : R ≃ₜ γ.rPlus :=
      { toFun := fun x => ⟨g (x, one), hmem x⟩
        invFun := fun y => (g.symm y).1
        left_inv := fun x => by simp
        right_inv := fun y => Subtype.ext (hone y)
        continuous_toFun := Continuous.subtype_mk
          (g.continuous.comp (continuous_id.prodMk continuous_const)) hmem
        continuous_invFun := continuous_fst.comp (g.symm.continuous.comp continuous_subtype_val) }
    have he : ∀ x, (e x : X) ∈ γ.annuli ↔ x ∈ B := fun x => by
      rw [← hann]
      constructor
      · rintro ⟨p, hp, h⟩
        rwa [g.injective h] at hp
      · exact fun hx => ⟨_, hx, rfl⟩
    refine ⟨ht, fun x hx => ?_, (e.symm.prodCongr (Homeomorph.refl _)).trans g, fun x => ?_, ?_, ?_⟩
    · obtain ⟨y, hy, hB⟩ := hc (e.symm ⟨x, hx⟩)
      refine ⟨e y, ?_, (he y).2 hB⟩
      rw [connectedComponentIn_eq_image hx]
      refine ⟨e y, ?_, rfl⟩
      have := e.continuous.image_connectedComponent_subset (e.symm ⟨x, hx⟩) (mem_image_of_mem e hy)
      rwa [e.apply_symm_apply] at this
    · exact congrArg Subtype.val (e.apply_symm_apply x)
    · rw [← hbot]
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(e.symm q.1, q.2), hq, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(e p.1, p.2), hp, congrArg g (Prod.ext (e.symm_apply_apply p.1) rfl)⟩
    · conv_rhs => rw [← hann]
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨(e.symm q.1, q.2), (he _).1 ?_, rfl⟩
        rw [e.apply_symm_apply]
        exact hq
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(e p.1, p.2), (he _).2 hp, congrArg g (Prod.ext (e.symm_apply_apply p.1) rfl)⟩

/-- The identity on the top is no extra condition: if `R₊ × [-1, 1]` is homeomorphic to `M` with the
bottom as `R₋` and the side as the annuli, the top is `R₊`, and the homeomorphism can be changed so
that it is the identity there. -/
theorem isProduct_iff_exists_homeomorph {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} (γ : SuturedManifold o) :
    γ.IsProduct ↔ γ.tori = ∅ ∧
      (∀ x ∈ γ.rPlus, (connectedComponentIn γ.rPlus x ∩ γ.annuli).Nonempty) ∧
        ∃ h : γ.rPlus × Icc (-1 : ℝ) 1 ≃ₜ X,
          h '' {p | (p.2 : ℝ) = -1} = γ.rMinus ∧ h '' {p | (p.1 : X) ∈ γ.annuli} = γ.annuli := by
  refine ⟨fun ⟨ht, hc, h, _, hb, ha⟩ => ⟨ht, hc, h, hb, ha⟩, fun ⟨ht, hc, h, hb, ha⟩ =>
    (isProduct_iff_exists_surface γ).2 ⟨ht, γ.rPlus, inferInstance, {x | (x : X) ∈ γ.annuli}, h,
      fun x => ?_, γ.image_top_eq ht h hb ha, hb, ha⟩⟩
  obtain ⟨_, hy, hy'⟩ := hc x x.2
  rw [connectedComponentIn_eq_image x.2] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  exact ⟨y, hy, hy'⟩

/-! ### Non-examples -/

/-- The solid torus with two circles that bound discs as its sutures has an annulus on the boundary
of every component of `R₊` and is homeomorphic to `R₊ × [-1, 1]`, but no homeomorphism takes the
bottom to `R₋` and the side to the annuli. -/
theorem not_exists_homeomorph_meridional :
    ¬ ∃ h : SolidTorusExample.meridional.rPlus × Icc (-1 : ℝ) 1 ≃ₜ Manifold3.SolidTorus,
      h '' {p | (p.2 : ℝ) = -1} = SolidTorusExample.meridional.rMinus ∧
        h '' {p | (p.1 : Manifold3.SolidTorus) ∈ SolidTorusExample.meridional.annuli} =
          SolidTorusExample.meridional.annuli := fun h =>
  SolidTorusExample.not_isProduct_meridional ((isProduct_iff_exists_homeomorph _).2
    ⟨rfl, fun _ hx => SolidTorusExample.meridional_meets_annuli hx, h⟩)

/-- A sutured manifold without tori that is homeomorphic to `R₊ × [-1, 1]`, every component of `R₊`
meeting an annulus, need not be a product: the solid torus with two circles that bound discs as its
sutures is none. -/
theorem exists_not_isProduct_homeomorph :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
      γ.tori = ∅ ∧ (∀ x ∈ γ.rPlus, (connectedComponentIn γ.rPlus x ∩ γ.annuli).Nonempty) ∧
        Nonempty (γ.rPlus × Icc (-1 : ℝ) 1 ≃ₜ X) ∧ ¬ γ.IsProduct :=
  ⟨Manifold3.SolidTorus, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, SolidTorusExample.meridional, rfl, fun _ hx => SolidTorusExample.meridional_meets_annuli hx,
    SolidTorusExample.nonempty_meridional_homeomorph, SolidTorusExample.not_isProduct_meridional⟩

/-- The ball without sutures, all of whose boundary is `R₊`. -/
def ballNoSuture : SuturedManifold (ClosedBall.orientation 3) where
  numAnnuli := 0
  collar := Fin.elim0
  collar_isEmbedding i := i.elim0
  collar_subset i := i.elim0
  collar_disjoint i := i.elim0
  tori := ∅
  rPlus := {x | ‖x.val‖ = 1}
  rMinus := ∅
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_eq ClosedBall.continuous_val.norm continuous_const
  isClosed_rMinus := isClosed_empty
  disjoint_rPlus_rMinus := disjoint_empty _
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar i := i.elim0
  tori_torus _ h := h.elim
  boundary_eq := by rw [ClosedBall.boundary_eq]; simp
  mem_rPlus_iff i := i.elim0
  mem_rMinus_iff i := i.elim0
  positive i := i.elim0

theorem annuli_ballNoSuture : ballNoSuture.annuli = ∅ :=
  iUnion_eq_empty.2 fun i => i.elim0

theorem pole_mem_rPlus_ballNoSuture :
    ClosedBall.mk (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (by simp) ∈ ballNoSuture.rPlus := by
  show ‖_‖ = (1 : ℝ)
  simp

/-- The ball without sutures is not balanced. -/
theorem not_isBalanced_ballNoSuture : ¬ ballNoSuture.IsBalanced := fun h => by
  obtain ⟨x, -, hx⟩ := h.2.2 _ (by
    rw [ClosedBall.boundary_eq]; exact pole_mem_rPlus_ballNoSuture)
  rw [annuli_ballNoSuture] at hx
  exact hx

/-- The ball without sutures is not a product. -/
theorem not_isProduct_ballNoSuture : ¬ ballNoSuture.IsProduct := fun h => by
  obtain ⟨x, -, hx⟩ := h.2.1 _ pole_mem_rPlus_ballNoSuture
  rw [annuli_ballNoSuture] at hx
  exact hx

/-- The ball without sutures is not taut: `R₊` is a sphere. -/
theorem not_isTaut_ballNoSuture : ¬ ballNoSuture.IsTaut := fun h => by
  have hR : ballNoSuture.surfaceR =
      ClosedBall.val ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext p; simp [SuturedManifold.surfaceR, ballNoSuture]
  refine h.2.1 _ (Or.inl pole_mem_rPlus_ballNoSuture) ⟨?_⟩
  have hS : IsPreconnected ballNoSuture.surfaceR := by
    rw [hR, ← ClosedBall.isEmbedding_val.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset]
    · refine (isConnected_sphere ?_ (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one).isPreconnected
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    · intro v hv
      exact ⟨ClosedBall.mk v (mem_sphere_zero_iff_norm.1 hv).le, rfl⟩
  rw [hS.connectedComponentIn (Or.inl pole_mem_rPlus_ballNoSuture)]
  exact
    { toFun := fun x => ⟨x.1.val, by have := x.2; simp only [hR] at this; exact this⟩
      invFun := fun v => ⟨ClosedBall.mk v.1 (mem_sphere_zero_iff_norm.1 v.2).le, by
        rw [hR]; exact v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        Continuous.subtype_mk (ClosedBall.continuous_val.comp continuous_subtype_val) fun x => by
          have := x.2; simp only [hR] at this; exact this
      continuous_invFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val fun v =>
          Metric.mem_closedBall.2 (Metric.mem_sphere.1 v.2).le) fun v => by
          rw [hR]; exact v.2 }

/-- The ball with two parallel sutures has an annulus on its boundary sphere and no closed
component, but `χ(R₊) = 2` and `χ(R₋) = 0`, so it is not balanced. -/
theorem not_isBalanced_twoSutures : ¬ twoSutures.IsBalanced := fun h => by
  have h2 := h.2.1
  rw [eulerCharacteristic_twoSutures_rPlus, eulerCharacteristic_twoSutures_rMinus] at h2
  norm_num at h2

/-- An unbalanced sutured manifold can have no closed component and annuli on every boundary
component. -/
theorem exists_not_isBalanced_annuli :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
        ¬ γ.IsBalanced ∧ (∀ x : X, (connectedComponent x ∩ (𝓡∂ 3).boundary X).Nonempty) ∧
          ∀ x ∈ (𝓡∂ 3).boundary X,
            (connectedComponentIn ((𝓡∂ 3).boundary X) x ∩ γ.annuli).Nonempty :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    twoSutures, not_isBalanced_twoSutures, fun x => ⟨band (1, 0), by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, by
      rw [ClosedBall.boundary_eq]; exact norm_bandPoint _⟩,
    fun _ => boundary_inter_annuli_twoSutures⟩

/-- Non-example: `S¹ × S²` without sutures is not balanced. Its `R₊` and `R₋` are empty and it has
no boundary, so only the condition on closed components excludes it. -/
theorem exists_not_isBalanced_closed :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
        ¬ γ.IsBalanced ∧ (𝓡∂ 3).boundary X = ∅ ∧ γ.rPlus = ∅ ∧ γ.rMinus = ∅ := by
  have h0 : (𝓡∂ 3).boundary CircleSphere = ∅ := by
    rw [closedReducible.boundary_eq]
    simp [closedReducible]
  refine ⟨CircleSphere, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    closedReducible, fun h => ?_, h0, rfl, rfl⟩
  obtain ⟨y, -, hy⟩ := h.1 (1, ⟨EuclideanSpace.single 0 1, by simp⟩)
  exact h0.subset hy

/-- The shell between two spheres without sutures: the outer sphere is `R₊`, the inner one `R₋`. -/
def shellNoSuture : SuturedManifold Shell.orientation where
  numAnnuli := 0
  collar := Fin.elim0
  collar_isEmbedding i := i.elim0
  collar_subset i := i.elim0
  collar_disjoint i := i.elim0
  tori := ∅
  rPlus := {p | Shell.level p.val = 1}
  rMinus := {p | Shell.level p.val = -1}
  isClosed_tori := isClosed_empty
  isClosed_rPlus :=
    isClosed_eq (Shell.contDiff_level.continuous.comp Shell.continuous_val) continuous_const
  isClosed_rMinus :=
    isClosed_eq (Shell.contDiff_level.continuous.comp Shell.continuous_val) continuous_const
  disjoint_rPlus_rMinus := disjoint_left.2 fun p (h : Shell.level p.val = 1) h' => by
    have := h.symm.trans h'
    norm_num at this
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar i := i.elim0
  tori_torus _ h := h.elim
  boundary_eq := by
    ext p
    simp [Shell.mem_boundary_iff]
  mem_rPlus_iff i := i.elim0
  mem_rMinus_iff i := i.elim0
  positive i := i.elim0

theorem annuli_shellNoSuture : shellNoSuture.annuli = ∅ :=
  iUnion_eq_empty.2 fun i => i.elim0

/-- The level of a multiple of a point. -/
theorem level_smul (r : ℝ) (x : Shell.Space) : Shell.level (r • x) = r ^ 2 * ‖x‖ ^ 2 - 2 := by
  rw [Shell.level, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem norm_sq_of_mem_rPlus (x : shellNoSuture.rPlus) : ‖x.1.val‖ ^ 2 = 3 := by
  have h : ‖x.1.val‖ ^ 2 - 2 = 1 := x.2
  linarith

theorem norm_of_mem_rPlus (x : shellNoSuture.rPlus) : ‖x.1.val‖ = Real.sqrt 3 := by
  rw [← norm_sq_of_mem_rPlus x, Real.sqrt_sq (norm_nonneg _)]

theorem mem_carrier_of_level {x : Shell.Space} (h : Shell.level x ∈ Icc (-1 : ℝ) 1) :
    x ∈ Shell.carrier := by
  change 0 ≤ 1 - Shell.level x ^ 2
  nlinarith [h.1, h.2]

/-- The shell is the product of its outer sphere with an interval. -/
def shellProduct : shellNoSuture.rPlus × Icc (-1 : ℝ) 1 ≃ₜ Shell where
  toFun q := Shell.mk ((Real.sqrt (2 + q.2) / Real.sqrt 3) • q.1.1.val) (mem_carrier_of_level (by
    rw [level_smul, norm_sq_of_mem_rPlus, div_pow, Real.sq_sqrt (by linarith [q.2.2.1]),
      Real.sq_sqrt (by norm_num)]
    constructor <;> linarith [q.2.2.1, q.2.2.2]))
  invFun p := (⟨Shell.mk ((Real.sqrt 3 / ‖p.val‖) • p.val) (mem_carrier_of_level (by
      rw [level_smul, div_pow, Real.sq_sqrt (by norm_num),
        div_mul_cancel₀ _ (pow_ne_zero 2 (Shell.norm_val_pos p).ne')]
      norm_num)), by
      change Shell.level ((Real.sqrt 3 / ‖p.val‖) • p.val) = 1
      rw [level_smul, div_pow, Real.sq_sqrt (by norm_num),
        div_mul_cancel₀ _ (pow_ne_zero 2 (Shell.norm_val_pos p).ne')]
      norm_num⟩, ⟨Shell.level p.val, abs_le.1 (Shell.abs_level_val_le p)⟩)
  left_inv q := by
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h2 : Real.sqrt (2 + q.2) ≠ 0 := (Real.sqrt_pos.2 (by linarith [q.2.2.1])).ne'
    refine Prod.ext (Subtype.ext (Shell.ext ?_)) (Subtype.ext ?_)
    · change (Real.sqrt 3 / ‖(Real.sqrt (2 + q.2) / Real.sqrt 3) • q.1.1.val‖) •
        (Real.sqrt (2 + q.2) / Real.sqrt 3) • q.1.1.val = q.1.1.val
      rw [norm_smul, norm_of_mem_rPlus, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_mul_cancel₀ _ h3, smul_smul, div_mul_div_cancel₀ h2, div_self h3, one_smul]
    · change Shell.level ((Real.sqrt (2 + q.2) / Real.sqrt 3) • q.1.1.val) = q.2
      rw [level_smul, norm_sq_of_mem_rPlus, div_pow, Real.sq_sqrt (by linarith [q.2.2.1]),
        Real.sq_sqrt (by norm_num)]
      ring
  right_inv p := by
    refine Shell.ext ?_
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hp := (Shell.norm_val_pos p).ne'
    change (Real.sqrt (2 + Shell.level p.val) / Real.sqrt 3) • (Real.sqrt 3 / ‖p.val‖) • p.val =
      p.val
    rw [show 2 + Shell.level p.val = ‖p.val‖ ^ 2 by unfold Shell.level; ring,
      Real.sqrt_sq (norm_nonneg _), smul_smul, div_mul_div_cancel₀ h3, div_self hp, one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun q : shellNoSuture.rPlus × Icc (-1 : ℝ) 1 => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact ((Real.continuous_sqrt.comp (continuous_const.add h1)).div_const _).smul
      (Shell.continuous_val.comp (continuous_subtype_val.comp continuous_fst))
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _)
      (Continuous.subtype_mk (Shell.contDiff_level.continuous.comp Shell.continuous_val) _)
    exact (continuous_const.div Shell.continuous_val.norm fun p => (Shell.norm_val_pos p).ne').smul
      Shell.continuous_val

/-- The interval coordinate of the product is the level. -/
theorem level_shellProduct (q : shellNoSuture.rPlus × Icc (-1 : ℝ) 1) :
    Shell.level (shellProduct q).val = q.2 :=
  congrArg (fun r => (r.2 : ℝ)) (shellProduct.left_inv q)

theorem image_shellProduct_bottom :
    shellProduct '' {p | (p.2 : ℝ) = -1} = shellNoSuture.rMinus := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (level_shellProduct q).trans hq
  · exact fun hp => ⟨shellProduct.symm p, hp, shellProduct.apply_symm_apply p⟩

/-- A product `R₊ × [-1, 1]` with `R₊` as its top and `R₋` as its bottom is no product sutured
manifold if `R₊` is a closed surface: the shell between two spheres, without sutures, is none. -/
theorem exists_not_isProduct_closed :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
      γ.tori = ∅ ∧ γ.annuli = ∅ ∧ (∃ h : γ.rPlus × Icc (-1 : ℝ) 1 ≃ₜ X,
        (∀ x, h (x, ⟨1, by norm_num⟩) = x) ∧ h '' {p | (p.2 : ℝ) = -1} = γ.rMinus) ∧
          ¬ γ.IsProduct := by
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    shellNoSuture, rfl, annuli_shellNoSuture,
    ⟨shellProduct, fun x => Shell.ext ?_, image_shellProduct_bottom⟩, fun h => ?_⟩
  · change (Real.sqrt (2 + 1) / Real.sqrt 3) • x.1.val = x.1.val
    rw [show (2 + 1 : ℝ) = 3 by norm_num, div_self (by positivity), one_smul]
  · let x : Shell := Shell.mk ((Real.sqrt 3) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (mem_carrier_of_level (by rw [level_smul, Real.sq_sqrt (by norm_num)]; norm_num))
    have hx : x ∈ shellNoSuture.rPlus := by
      change Shell.level (Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1
      rw [level_smul, Real.sq_sqrt (by norm_num)]
      norm_num
    obtain ⟨y, -, hy⟩ := h.2.1 x hx
    rw [annuli_shellNoSuture] at hy
    exact hy

/-- The pieces of `R(γ)` of the ball with two sutures: the two caps and the middle band. -/
def twoSuturesPiece : Fin 3 → Set (ClosedBall 3) := ![cap 1, cap (-1), twoSutures.rMinus]

theorem iUnion_twoSuturesPiece : ⋃ i, twoSuturesPiece i = twoSutures.surfaceR := by
  rw [SuturedManifold.surfaceR, twoSutures_rPlus_eq]
  ext x
  simp [twoSuturesPiece, Fin.exists_fin_succ, or_assoc]

theorem twoSuturesPiece_subset (i : Fin 3) : twoSuturesPiece i ⊆ twoSutures.surfaceR :=
  iUnion_twoSuturesPiece ▸ subset_iUnion twoSuturesPiece i

/-- The caps are discs and the middle band is an annulus. -/
theorem isOfType_twoSuturesPiece (i : Fin 3) :
    Surface.IsOfType ↥(twoSuturesPiece i) 0 (if i = 2 then 2 else 1) 0 := by
  have hcap : ∀ σ : ℝ, σ ^ 2 = 1 → Surface.IsOfType ↥(cap σ) 0 1 0 := fun σ hσ =>
    Surface.BasicSanity.isOfType_closedDisc_complex.of_homeomorph (capDisc σ hσ).symm
  fin_cases i
  · exact hcap 1 (one_pow 2)
  · exact hcap (-1) (by norm_num)
  · refine (Surface.BasicSanity.isOfType_zero_two_zero_iff _).2 ?_
    let f : Circle × unitInterval → ↥twoSutures.rMinus := fun p =>
      ⟨band (p.1, (p.2 : ℝ) - 1 / 2), norm_bandPoint _, by
        rw [val_band_two, abs_le, ← bandHeight_neg, bandHeight_le_iff, bandHeight_le_iff]
        constructor <;> linarith [p.2.2.1, p.2.2.2]⟩
    have hf : Continuous f := Continuous.subtype_mk
      (band_isEmbedding.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const))) _
    have hb : Function.Bijective f := by
      refine ⟨fun p q h => ?_, fun ⟨x, hn, hx⟩ => ?_⟩
      · have h := band_injective (congrArg Subtype.val h)
        simp only [Prod.mk.injEq, sub_left_inj] at h
        exact Prod.ext h.1 (Subtype.ext h.2)
      · obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hn (by
          have := abs_lt.1 (abs_bandHeight_lt_one (1 / 2))
          nlinarith [abs_nonneg (x.val 2), sq_abs (x.val 2)])
        rw [val_band_two, abs_le, ← bandHeight_neg, bandHeight_le_iff, bandHeight_le_iff] at hx
        exact ⟨(z, ⟨t + 1 / 2, by constructor <;> linarith [hx.1, hx.2]⟩), by simp [f]⟩
    exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf).symm⟩

theorem isPreconnected_twoSuturesPiece (i : Fin 3) : IsPreconnected (twoSuturesPiece i) := by
  have := (isOfType_twoSuturesPiece i).connectedSpace
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance

/-- Each piece is cut out of `R(γ)` by an open condition on the height. -/
theorem exists_isOpen_twoSuturesPiece (i : Fin 3) :
    ∃ U : Set (ClosedBall 3), IsOpen U ∧ twoSuturesPiece i ⊆ U ∧
      ∀ j, j ≠ i → Disjoint (twoSuturesPiece j) U := by
  have hc : Continuous fun x : ClosedBall 3 => x.val 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val
  have hb : bandHeight (1 / 2) < bandHeight 1 := bandHeight_lt_iff.2 (by norm_num)
  have hp : 0 < bandHeight (1 / 2) := bandHeight_zero ▸ bandHeight_lt_iff.2 (by norm_num)
  have h1 : ∀ σ x, x ∈ cap σ → bandHeight 1 ≤ σ * x.val 2 := fun σ x hx =>
    (show bandHeight 1 = (Real.sqrt 2)⁻¹ from heightFun_one).le.trans hx.2
  have e0 := fun x (hx : x ∈ twoSuturesPiece 0) => h1 1 x hx
  have e1 := fun x (hx : x ∈ twoSuturesPiece 1) => h1 (-1) x hx
  have e2 := fun x (hx : x ∈ twoSuturesPiece 2) => (abs_le.1 hx.2)
  fin_cases i
  · refine ⟨{x | bandHeight (1 / 2) < x.val 2}, isOpen_lt continuous_const hc,
      fun x hx => by show bandHeight (1 / 2) < x.val 2; linarith [e0 x hx], fun j hj => disjoint_left.2 fun x hx hU => ?_⟩
    change bandHeight (1 / 2) < x.val 2 at hU
    fin_cases j
    exacts [hj rfl, by linarith [e1 x hx], by linarith [(e2 x hx).2]]
  · refine ⟨{x | x.val 2 < -bandHeight (1 / 2)}, isOpen_lt hc continuous_const,
      fun x hx => by show x.val 2 < -bandHeight (1 / 2); linarith [e1 x hx], fun j hj => disjoint_left.2 fun x hx hU => ?_⟩
    change x.val 2 < -bandHeight (1 / 2) at hU
    fin_cases j
    exacts [by linarith [e0 x hx], hj rfl, by linarith [(e2 x hx).1]]
  · refine ⟨{x | |x.val 2| < bandHeight 1}, isOpen_lt continuous_abs_two continuous_const,
      fun x hx => (abs_le.2 (e2 x hx)).trans_lt hb, fun j hj => disjoint_left.2 fun x hx hU => ?_⟩
    obtain ⟨ha, hb'⟩ := abs_lt.1 (show |x.val 2| < bandHeight 1 from hU)
    fin_cases j
    exacts [by linarith [e0 x hx], by linarith [e1 x hx], hj rfl]

/-- `R(γ)` of the ball with two sutures has complexity `0`. -/
theorem hasChiMinus_surfaceR_twoSutures : Surface.HasChiMinus twoSutures.surfaceR 0 := by
  choose U hU hsub hdisj using exists_isOpen_twoSuturesPiece
  have hmem : ∀ (i : Fin 3) (y : ↥twoSutures.surfaceR),
      y.1 ∈ twoSuturesPiece i ↔ y.1 ∈ U i := fun i y => by
    refine ⟨fun h => hsub i h, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (iUnion_twoSuturesPiece.superset y.2)
    by_contra hne
    exact disjoint_left.1 (hdisj i j fun e => hne (e ▸ hj)) hj h
  have h := Surface.ChiMinusSanity.hasChiMinus_of_fintype
    (fun i : Fin 3 => (Subtype.val ⁻¹' twoSuturesPiece i : Set ↥twoSutures.surfaceR))
    (fun _ => 0) (fun i => if i = 2 then 2 else 1) (fun i => ?_) (fun i j hij => ?_) ?_ (fun i => ?_)
  · simpa [Fin.sum_univ_three, Surface.chiMinusOfType] using h
  · convert (hU i).preimage continuous_subtype_val using 1
    exact Set.ext (hmem i)
  · exact disjoint_left.2 fun y hi hj => disjoint_left.1 (hdisj j i hij) hi (hsub j hj)
  · exact eq_univ_of_forall fun y =>
      let ⟨i, hi⟩ := mem_iUnion.1 (iUnion_twoSuturesPiece.superset y.2); mem_iUnion.2 ⟨i, hi⟩
  · exact (isOfType_twoSuturesPiece i).of_homeomorph
      { toFun := fun x => ⟨⟨x.1, twoSuturesPiece_subset i x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

/-- No component of `R(γ)` of the ball with two sutures is a sphere. -/
theorem not_sphere_component_twoSutures {x : ClosedBall 3} (hx : x ∈ twoSutures.surfaceR) :
    ¬ Nonempty (connectedComponentIn twoSutures.surfaceR x ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨e⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (iUnion_twoSuturesPiece.superset hx)
  obtain ⟨U, hU, hsub, hdisj⟩ := exists_isOpen_twoSuturesPiece i
  have hcomp : connectedComponentIn twoSutures.surfaceR x = twoSuturesPiece i := by
    refine subset_antisymm ?_ ((isPreconnected_twoSuturesPiece i).subset_connectedComponentIn hi
      (twoSuturesPiece_subset i))
    intro y hy
    by_contra hne
    have hP : IsClosed (twoSuturesPiece i) := by
      fin_cases i
      exacts [isClosed_cap 1, isClosed_cap (-1), twoSutures.isClosed_rMinus]
    have key : ∀ z ∈ twoSutures.surfaceR, z ∈ U → z ∈ twoSuturesPiece i := fun z hz hzU => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (iUnion_twoSuturesPiece.superset hz)
      by_contra hni
      exact disjoint_left.1 (hdisj j fun e => hni (e ▸ hj)) hj hzU
    obtain ⟨z, hz, hzU, hzP⟩ := isPreconnected_connectedComponentIn U (twoSuturesPiece i)ᶜ hU
      hP.isOpen_compl (fun z hz => (em (z ∈ twoSuturesPiece i)).imp (fun h => hsub h) id)
      ⟨x, mem_connectedComponentIn hx, hsub hi⟩ ⟨y, hy, hne⟩
    exact hzP (key z (connectedComponentIn_subset _ _ hz) hzU)
  rw [hcomp] at e
  have h := ((isOfType_twoSuturesPiece i).of_homeomorph e).boundaryCount_eq
    Surface.BasicSanity.isOfType_sphere
  split_ifs at h

/-- An irreducible sutured manifold whose `R(γ)` has no sphere and the least complexity need not be
taut, even if `R₊` is incompressible: in the ball with two sutures `R₋`, the middle band, is not. -/
theorem exists_not_isTaut_irreducible :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
        Manifold3.IsIrreducible X ∧
          (∀ x ∈ γ.surfaceR, ¬ Nonempty (connectedComponentIn γ.surfaceR x ≃ₜ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
          Manifold3.IsLoopIncompressible γ.rPlus ∧ Surface.HasChiMinus γ.surfaceR 0 ∧ ¬ γ.IsTaut :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    twoSutures, isIrreducible_closedBall_and_not_isTaut_twoSutures.1,
    fun _ hx => not_sphere_component_twoSutures hx,
    twoSutures_rPlus_eq ▸ isLoopIncompressible_surfaceR, hasChiMinus_surfaceR_twoSutures,
    not_isTaut_twoSutures⟩

/-- An irreducible sutured manifold with incompressible `R(γ)` need not be taut: in the thickened
pants with six sutures, six annuli represent the class of `R(γ)` with less complexity. -/
theorem exists_not_isTaut_incompressible :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
        Manifold3.IsIrreducible X ∧
          (∀ x ∈ γ.surfaceR, ¬ Nonempty (connectedComponentIn γ.surfaceR x ≃ₜ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
          Manifold3.IsLoopIncompressible γ.surfaceR ∧ ¬ γ.IsTaut :=
  ⟨ThickPants, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ThickPants.sutures, ThickPants.isIrreducible, ThickPants.not_sphere_component,
    ThickPants.isLoopIncompressible_surfaceR, ThickPants.not_isTaut_sutures⟩

/-- The bands of the thickened pants are three annuli, of complexity zero. -/
theorem hasChiMinus_bands : Surface.HasChiMinus ThickPants.sutures.rMinus 0 := by
  have hsub (i : Fin 3) : ThickPants.piece (Sum.inr i) ⊆ ThickPants.sutures.rMinus :=
    fun p h => ⟨h.1, ThickPants.le_topLevel_iff.2 ⟨i, h.2⟩⟩
  refine (Surface.hasChiMinus_of_fintype (fun i : Fin 3 =>
    (Subtype.val ⁻¹' ThickPants.piece (Sum.inr i) : Set ThickPants.sutures.rMinus))
    (fun _ => 0) (fun _ => 2) (fun i => (ThickPants.isOpen_preimage_piece (Sum.inr i)).preimage
      (continuous_inclusion subset_union_right))
    (fun i j hij => (ThickPants.disjoint_piece (Sum.inr_injective.ne hij)).preimage _)
    (eq_univ_of_forall fun p => ?_) fun i => ?_ :)
  · obtain ⟨i, hi⟩ := ThickPants.le_topLevel_iff.1 p.2.2
    exact mem_iUnion.2 ⟨i, p.2.1, hi⟩
  · exact (ThickPants.isOfType_circle_prod_Icc (neg_lt_self ThickPants.bandHalf_pos)).of_homeomorph
      ((ThickPants.bandHomeo i).symm.trans (Homeomorph.setCongr (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (hsub i)])).symm |>.trans
        (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm)

/-- The complexity of `R₋` counts as well: in the thickened pants with `R₊` the three bands and `R₋`
the two pairs of pants, `R₊` has complexity zero, but `R(γ)` has not the least complexity. -/
theorem exists_not_isTaut_hasChiMinus_rPlus :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
        Manifold3.IsIrreducible X ∧
          (∀ x ∈ γ.surfaceR, ¬ Nonempty (connectedComponentIn γ.surfaceR x ≃ₜ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
          Manifold3.IsLoopIncompressible γ.surfaceR ∧ Surface.HasChiMinus γ.rPlus 0 ∧
          ¬ γ.IsTaut := by
  have h := ThickPants.sutures.isReversal_reversed
  refine ⟨ThickPants, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ThickPants.sutures.reversed, ThickPants.isIrreducible, ?_, ?_, hasChiMinus_bands,
    fun ht => ThickPants.not_isTaut_sutures (h.symm.isTaut ht)⟩
  · rw [h.surfaceR_eq]
    exact ThickPants.not_sphere_component
  · rw [h.surfaceR_eq]
    exact ThickPants.isLoopIncompressible_surfaceR

/-- Reversing the suture spoils the orientation condition. -/
theorem not_isPositiveFrame_reverse {p : ClosedBall 3} {u a b : TangentSpace (𝓡∂ 3) p}
    (h : IsPositiveFrame (ClosedBall.orientation 3) p ![u, a, b]) :
    ¬ IsPositiveFrame (ClosedBall.orientation 3) p ![u, -a, b] := by
  obtain ⟨e, he, heo⟩ := h
  rintro ⟨e', he', heo'⟩
  have h1 := (ClosedBall.orientation_eq_iff_det_pos p e).1 heo
  have h2 := (ClosedBall.orientation_eq_iff_det_pos p e').1 heo'
  simp only [he] at h1
  simp only [he'] at h2
  rw [Basis.det_apply, Matrix.det_fin_three] at h1 h2
  simp [Basis.toMatrix_apply, Fin.cast, map_neg] at h1 h2
  linarith


/-- If `M` is the product of `R₊` with an interval and `R₋` the bottom, the two parts of `R(γ)` are
homeomorphic, so have one Euler characteristic. -/
theorem eulerCharacteristic_eq_of_image_bottom {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} (γ : SuturedManifold o) (e : γ.rPlus × Icc (-1 : ℝ) 1 ≃ₜ X)
    (hbot : e '' {p | (p.2 : ℝ) = -1} = γ.rMinus) :
    AlgebraicTopology.eulerCharacteristic γ.rPlus =
      AlgebraicTopology.eulerCharacteristic γ.rMinus := by
  let f : ↥γ.rPlus → ↥γ.rMinus := fun x =>
    ⟨e (x, ⟨-1, by norm_num⟩), hbot.subset ⟨(x, ⟨-1, by norm_num⟩), rfl, rfl⟩⟩
  have hf : Continuous f :=
    Continuous.subtype_mk (e.continuous.comp (continuous_id.prodMk continuous_const)) _
  have hb : Function.Bijective f := by
    refine ⟨fun x y hxy => congrArg Prod.fst (e.injective (congrArg Subtype.val hxy)),
      fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨⟨x, s⟩, hs, rfl⟩ := hbot.symm.subset hy
    obtain rfl : s = ⟨-1, by norm_num⟩ := Subtype.ext hs
    exact ⟨x, rfl⟩
  have : CompactSpace ↥γ.rPlus := isCompact_iff_compactSpace.1 γ.isClosed_rPlus.isCompact
  exact AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf)

/-- In a product the two parts of `R(γ)` have one Euler characteristic, the balancing of a product. -/
theorem eulerCharacteristic_eq_of_isProduct {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} (γ : SuturedManifold o) (h : γ.IsProduct) :
    AlgebraicTopology.eulerCharacteristic γ.rPlus =
      AlgebraicTopology.eulerCharacteristic γ.rMinus :=
  let ⟨_, _, e, _, hbot, _⟩ := h
  eulerCharacteristic_eq_of_image_bottom γ e hbot

/-- A product sutured manifold is balanced, as the source says. -/
theorem isBalanced_of_isProduct {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} (γ : SuturedManifold o) (hγ : γ.IsProduct) :
    γ.IsBalanced := by
  obtain ⟨ht, hc, h, h1, hb, ha⟩ := id hγ
  refine ⟨fun x => ?_, eulerCharacteristic_eq_of_isProduct γ hγ, fun x hx => ?_⟩
  · obtain ⟨⟨y, t⟩, rfl⟩ := h.surjective x
    have hI : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    refine ⟨y, (isPreconnected_range (h.continuous.comp (continuous_const.prodMk
      continuous_id))).subset_connectedComponent (mem_range_self t) ⟨⟨1, by norm_num⟩, h1 y⟩,
      γ.subset_boundary_rPlus y.2⟩
  · rcases γ.boundary_subset hx with ((h' | h') | h') | h'
    · exact (hc x h').mono (inter_subset_inter_left _
        (connectedComponentIn_mono x γ.subset_boundary_rPlus))
    · obtain ⟨⟨y, t⟩, hy, rfl⟩ := hb.superset h'
      obtain ⟨z, hz, hzA⟩ := hc y y.2
      rw [connectedComponentIn_eq_image y.2] at hz
      obtain ⟨z, hz, rfl⟩ := hz
      have hsub : (fun w => h (w, t)) '' connectedComponent y ⊆ (𝓡∂ 3).boundary X := by
        rintro _ ⟨w, -, rfl⟩
        exact γ.subset_boundary_rMinus (hb.subset ⟨(w, t), hy, rfl⟩)
      exact ⟨h (z, t), (isPreconnected_connectedComponent.image _ (h.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
          ⟨y, mem_connectedComponent, rfl⟩ hsub ⟨z, hz, rfl⟩, ha.subset ⟨(z, t), hzA, rfl⟩⟩
    · rw [ht] at h'
      exact h'.elim
    · exact ⟨x, mem_connectedComponentIn hx, h'⟩

/-- Equal Euler characteristics of `R₊` and `R₋` do not make a sutured manifold balanced if `R(γ)` is
the whole boundary: the shell between two spheres, without sutures, is not balanced. -/
theorem exists_not_isBalanced_boundary :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
        (∀ x : X, (connectedComponent x ∩ (𝓡∂ 3).boundary X).Nonempty) ∧
          AlgebraicTopology.eulerCharacteristic γ.rPlus =
            AlgebraicTopology.eulerCharacteristic γ.rMinus ∧
          (𝓡∂ 3).boundary X ⊆ γ.surfaceR ∧ ¬ γ.IsBalanced := by
  have hc := Shell.isBalanced_sutures.1
  refine ⟨Shell, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    shellNoSuture, hc, eulerCharacteristic_eq_of_image_bottom _ shellProduct
      image_shellProduct_bottom, fun x hx => ?_, fun h => ?_⟩
  · rw [shellNoSuture.boundary_eq] at hx
    rcases hx with (hx | hx) | hx
    exacts [hx, hx.elim, (mem_iUnion.1 hx).choose.elim0]
  · obtain ⟨x, -, hx⟩ := hc (Shell.mk (EuclideanSpace.single 0 1) (mem_carrier_of_level (by
      simp [Shell.level]
      norm_num)))
    obtain ⟨y, -, hy⟩ := h.2.2 x hx
    exact annuli_shellNoSuture.subset hy

/-- Non-example: the ball with one suture beside `S¹ × S²` is not balanced.  It has a boundary, an
annulus on every boundary component and `χ(R₊) = χ(R₋)`, so only the condition that no component
is closed excludes it. -/
theorem exists_not_isBalanced_closed_component :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
        ((𝓡∂ 3).boundary X).Nonempty ∧
          AlgebraicTopology.eulerCharacteristic γ.rPlus =
            AlgebraicTopology.eulerCharacteristic γ.rMinus ∧
          (∀ x ∈ (𝓡∂ 3).boundary X,
            (connectedComponentIn ((𝓡∂ 3).boundary X) x ∩ γ.annuli).Nonempty) ∧
          ¬ γ.IsBalanced := by
  have hb : (𝓡∂ 3).boundary (ClosedBall 3 ⊕ CircleSphere) =
      Sum.inl '' (𝓡∂ 3).boundary (ClosedBall 3) := boundary_besideClosed
  have hχ : AlgebraicTopology.eulerCharacteristic
      ↥(Sum.inl '' cap 1 : Set (ClosedBall 3 ⊕ CircleSphere)) =
      AlgebraicTopology.eulerCharacteristic
        ↥(Sum.inl '' cap (-1) : Set (ClosedBall 3 ⊕ CircleSphere)) :=
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
      ((IsEmbedding.inl.homeomorphImage (cap 1)).symm.trans
        (nonempty_homeomorph_caps.some.trans (IsEmbedding.inl.homeomorphImage (cap (-1)))))
  refine ⟨ClosedBall 3 ⊕ CircleSphere, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, _, besideClosed ballSutured rfl circleSphereOrientation, ?_, hχ, ?_, fun h => ?_⟩
  · rw [hb, ClosedBall.boundary_eq]
    exact ⟨Sum.inl (band (1, 0)), band (1, 0), norm_bandPoint _, rfl⟩
  · rw [hb]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, ha⟩ := boundary_nonempty_inter_annuli hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 ha
    exact ⟨_, (isPreconnected_connectedComponentIn.image _ continuous_inl.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx))
      (image_mono (connectedComponentIn_subset _ _)) (mem_image_of_mem _ hy),
      mem_iUnion.2 ⟨i, p, hp, rfl⟩⟩
  · let q : CircleSphere := (1, ⟨EuclideanSpace.single 0 1, by simp⟩)
    obtain ⟨y, hy, hy'⟩ := h.1 (Sum.inr q)
    rw [hb] at hy'
    obtain ⟨x, -, rfl⟩ := hy'
    obtain ⟨z, hz⟩ := isClopen_range_inr.connectedComponent_subset (mem_range_self _) hy
    exact Sum.inr_ne_inl hz

/-- Non-example: the suture of the ball run backwards is no suture, as the sutures are oriented as
the boundary of `R₊`. -/
theorem not_exists_reversed_suture :
    ¬ ∃ (γ : SuturedManifold (ClosedBall.orientation 3)) (i : Fin γ.numAnnuli),
      ∀ p, γ.collar i p = ballSutured.collar ⟨0, Nat.one_pos⟩ (p.1⁻¹, p.2) := by
  rintro ⟨γ, i, h⟩
  have key : ∀ (p q : ClosedBall 3) (_ : p = q) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      IsPositiveFrame (ClosedBall.orientation 3) p v →
        IsPositiveFrame (ClosedBall.orientation 3) q v := by
    rintro p _ rfl v hv
    exact hv
  have hp : γ.collar i (1, 0) = ballSutured.collar ⟨0, Nat.one_pos⟩ (1, 0) := by
    simpa using h (1, 0)
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (I := 𝓡∂ 3)
    (γ.collar_subset i ⟨(1, 0), rfl⟩)
  have h1 := γ.positive i 1 0 ν hν
  have h2 := ballSutured.positive ⟨0, Nat.one_pos⟩ 1 0 ν (hp ▸ hν)
  refine not_isPositiveFrame_reverse h2 (key _ _ hp _ ?_)
  set F : ℝ → ClosedBall 3 := fun s =>
    ballSutured.collar ⟨0, Nat.one_pos⟩ (1 * Circle.exp s, 0) with hF
  have hFd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) F (-(0 : ℝ)) :=
    (((ballSutured.collar _).contMDiff.comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
      contMDiff_const)) _).mdifferentiableAt (by simp)
  have hneg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) 0
      (-ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_id (0 : ℝ)).neg
  have e1 : (fun s : ℝ => γ.collar i (1 * Circle.exp s, 0)) = F ∘ fun s : ℝ => -s := by
    funext s
    simp [hF, h, Circle.exp_neg]
  have e2 : (fun s : ℝ => γ.collar i (1, s)) =
      fun s : ℝ => ballSutured.collar ⟨0, Nat.one_pos⟩ (1, s) := by
    funext s
    simp [h]
  have e3 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (1 * Circle.exp s, 0)) 0 (1 : ℝ) =
      (-(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) F 0 (1 : ℝ)) : EuclideanSpace ℝ (Fin 3)) := by
    rw [e1, (hFd.hasMFDerivAt.comp (0 : ℝ) hneg).mfderiv]
    show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) F (-0) (-(1 : ℝ)) = _
    rw [neg_zero]
    exact map_neg _ _
  rw [e3, e2] at h1
  exact h1

/-- Different sutures are disjoint. -/
theorem suture_ne {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
    (γ : SuturedManifold o) {i j : Fin γ.numAnnuli} (h : i ≠ j) (z w : Circle) :
    γ.suture i z ≠ γ.suture j w := fun e =>
  disjoint_left.1 (γ.collar_disjoint h) ⟨_, rfl⟩ ⟨_, e.symm⟩

/-- The sutures separate `R₊` from `R₋`: a connected part of the boundary that meets both crosses a
suture. -/
theorem exists_suture_mem_of_isPreconnected {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} (γ : SuturedManifold o) {s : Set X}
    (hs : IsPreconnected s) (hb : s ⊆ (𝓡∂ 3).boundary X) (hp : (s ∩ γ.rPlus).Nonempty)
    (hm : (s ∩ γ.rMinus).Nonempty) : ∃ i z, γ.suture i z ∈ s := by
  have hc (a b : ℝ) : IsClosed (⋃ i, γ.collar i '' (univ ×ˢ Icc a b)) :=
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed
  obtain ⟨x, hxs, hx, hx'⟩ := isPreconnected_closed_iff.1 hs _ _
    (γ.isClosed_rPlus.union (hc 0 1)) ((γ.isClosed_rMinus.union γ.isClosed_tori).union (hc (-1) 0))
    (fun x hx => by
      have hx := γ.boundary_eq.subset (hb hx)
      simp only [mem_union, mem_iUnion, mem_image, mem_prod, mem_univ, true_and, mem_Icc]
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · exact Or.inr (Or.inl (Or.inr hx))
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
        rcases le_total 0 p.2 with h | h
        exacts [Or.inl (Or.inr ⟨i, p, ⟨h, hp.2.le⟩, rfl⟩),
          Or.inr (Or.inr ⟨i, p, ⟨hp.1.le, h⟩, rfl⟩)])
    (hp.mono (inter_subset_inter_right _ subset_union_left))
    (hm.mono (inter_subset_inter_right _ (subset_union_left.trans subset_union_left)))
  rcases hx with hx | hx
  · rcases hx' with (hx' | hx') | hx'
    · exact (disjoint_left.1 γ.disjoint_rPlus_rMinus hx hx').elim
    · exact (disjoint_left.1 γ.disjoint_tori hx' (Or.inl hx)).elim
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx'
      linarith [(γ.mem_rPlus_iff i p).1 hx, hp.2.2]
  · obtain ⟨i, ⟨z, t⟩, hp, rfl⟩ := mem_iUnion.1 hx
    rcases hx' with (hx' | hx') | hx'
    · linarith [(γ.mem_rMinus_iff i _).1 hx', hp.2.1]
    · exact (disjoint_left.1 (γ.disjoint_tori_collar i) hx' ⟨_, rfl⟩).elim
    · obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hx'
      obtain rfl : j = i := by
        by_contra hne
        exact disjoint_left.1 (γ.collar_disjoint hne) ⟨q, rfl⟩ ⟨_, he.symm⟩
      obtain rfl := (γ.collar_isEmbedding j).injective he
      obtain rfl : t = 0 := le_antisymm hq.2.2 hp.2.1
      exact ⟨j, z, hxs⟩

/-- The boundary sphere of a ball is not divided between `R₊` and `R₋` without a suture. -/
theorem exists_rPlus_eq_empty_or_rMinus_eq_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X), ((𝓡∂ 3).boundary X).Nontrivial ∧
        ∀ γ : SuturedManifold o, γ.numAnnuli = 0 → γ.rPlus = ∅ ∨ γ.rMinus = ∅ := by
  have hS : ClosedBall.val '' ((𝓡∂ 3).boundary (ClosedBall 3)) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [ClosedBall.boundary_eq]
    exact Subset.antisymm (image_subset_iff.2 fun x hx => mem_sphere_zero_iff_norm.2 hx) fun v hv =>
      ⟨ClosedBall.mk v (mem_sphere_zero_iff_norm.1 hv).le, mem_sphere_zero_iff_norm.1 hv, rfl⟩
  have hc : IsPreconnected ((𝓡∂ 3).boundary (ClosedBall 3)) := by
    rw [← ClosedBall.isEmbedding_val.isInducing.isPreconnected_image, hS]
    refine (isConnected_sphere ?_ (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one).isPreconnected
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 3, ?_, fun γ h => ?_⟩
  · refine nontrivial_of_image ClosedBall.val _ (hS ▸ ?_)
    exact ⟨EuclideanSpace.single 0 1, by simp, EuclideanSpace.single 1 1, by simp, fun h => by
      simpa using congrFun (congrArg WithLp.ofLp h) 0⟩
  · by_contra! hne
    have hsub : γ.rPlus ∪ γ.rMinus ⊆ (𝓡∂ 3).boundary (ClosedBall 3) := fun x hx => by
      rw [γ.boundary_eq]
      exact Or.inl (Or.inl hx)
    obtain ⟨i, -⟩ := exists_suture_mem_of_isPreconnected γ hc subset_rfl
      (hne.1.mono fun x hx => ⟨hsub (Or.inl hx), hx⟩) (hne.2.mono fun x hx => ⟨hsub (Or.inr hx), hx⟩)
    exact (h ▸ i).elim0

/-- The toral components do not belong to `R(γ)`: the whole boundary of a solid torus can be toral, and
then `R₊` is empty. -/
theorem exists_tori_eq_boundary_rPlus_eq_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X), ((𝓡∂ 3).boundary X).Nonempty ∧
        (∃ γ : SuturedManifold o, γ.tori = (𝓡∂ 3).boundary X) ∧
          ∀ γ : SuturedManifold o, γ.tori = (𝓡∂ 3).boundary X → γ.rPlus = ∅ := by
  obtain ⟨γ, h, hn, -⟩ := exists_tori_eq_boundary
  refine ⟨SolidTorus, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    SolidTorus.orientation, h ▸ hn, ⟨γ, h⟩, fun γ' h' => eq_empty_of_forall_notMem fun x hx => ?_⟩
  refine disjoint_left.1 γ'.disjoint_tori (h' ▸ ?_) (Or.inl hx)
  rw [γ'.boundary_eq]
  exact Or.inl (Or.inl (Or.inl hx))

/-- The toral components are tori: a ball has a boundary, but no sutured ball has a toral component. -/
theorem exists_forall_tori_eq_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X), ((𝓡∂ 3).boundary X).Nonempty ∧
        ∀ γ : SuturedManifold o, γ.tori = ∅ :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 3, ⟨band (1, 0), ClosedBall.boundary_eq.superset (norm_bandPoint _)⟩,
    tori_eq_empty_ball⟩

/-- The sutures are counted once each: a ball can have sutures, and no two of them are the same. -/
theorem exists_forall_suture_ne :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X), (∃ γ : SuturedManifold o, 0 < γ.numAnnuli) ∧
        ∀ (γ : SuturedManifold o) (i j : Fin γ.numAnnuli), γ.suture i = γ.suture j → i = j :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 3, ⟨ballSutured, Nat.one_pos⟩, fun γ _ _ h => by
      by_contra hne
      exact suture_ne γ hne 1 1 (congrFun h 1)⟩

end

end Sutured.Test
