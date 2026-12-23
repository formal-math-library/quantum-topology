/-
Tests for the edges of the Reeb graph of a function.
-/
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Torus.Covering
import Canon.Published3.Manifold.ReebEdge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Tests for `Published3.IsReebEdge`

* Example: on the upright torus two edges join the two saddles.
* Properties: an edge consists of whole components of level sets; two edges with the same ends are
  equal or disjoint; for `-f` an edge runs in the other direction; on the line an edge is the
  interval between its ends.
* Non-examples: two critical points with another one between them, or far apart; a curve between two
  critical points.
-/

namespace Published3.ReebEdgeSanity

open Set
open scoped Manifold ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}
  {p q : M} {A B : Set M}

/-- An edge lies between the levels of its ends. -/
theorem subset (h : IsReebEdge I f p q A) : A ⊆ {y | f p < f y ∧ f y < f q} := by
  obtain ⟨x, -, rfl⟩ := h.isComponent
  exact connectedComponentIn_subset _ x

/-- An edge consists of whole connected components of level sets, the points of the Reeb graph. -/
theorem level_subset (h : IsReebEdge I f p q A) {x : M} (hx : x ∈ A) :
    connectedComponentIn {y | f y = f x} x ⊆ A := by
  have h1 := subset h hx
  obtain ⟨x₀, -, rfl⟩ := h.isComponent
  rw [connectedComponentIn_eq hx]
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn rfl) fun y hy => ?_
  have h2 : y ∈ {y | f y = f x} := connectedComponentIn_subset _ _ hy
  rw [mem_ofPred_eq] at h2 ⊢
  rw [h2]
  exact h1

/-- Two different edges with the same ends are disjoint. -/
theorem disjoint (h : IsReebEdge I f p q A) (h' : IsReebEdge I f p q B) (hAB : A ≠ B) :
    Disjoint A B := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨a, -, rfl⟩ := h.isComponent
  obtain ⟨b, -, rfl⟩ := h'.isComponent
  exact hAB ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm)

/-- For the function `-f` the edges are run through in the other direction. -/
theorem neg (h : IsReebEdge I f p q A) : IsReebEdge I (fun x => -f x) q p A := by
  have hc : ∀ {g : M → ℝ} {x : M}, Manifold.IsCriticalPoint I g x →
      Manifold.IsCriticalPoint I (fun x => -g x) x := by
    intro g x hx
    have h1 : mfderiv I 𝓘(ℝ, ℝ) (-g) x = 0 := by rw [mfderiv_neg, hx.2]; exact neg_zero
    exact ⟨hx.1.neg, h1⟩
  have hs : {y | -f q < -f y ∧ -f y < -f p} = {y | f p < f y ∧ f y < f q} := by
    ext y
    simp only [mem_ofPred_eq, neg_lt_neg_iff, and_comm]
  refine ⟨hc h.isCriticalPoint_upper, hc h.isCriticalPoint_lower, ?_, fun x hx h1 => ?_,
    h.upper_mem_closure, h.lower_mem_closure⟩
  · rw [hs]
    exact h.isComponent
  · refine h.not_isCriticalPoint x hx ?_
    simpa using hc h1

end General

section Line

variable {f : ℝ → ℝ} {p q : ℝ} {A : Set ℝ}

/-- On the line an edge is the open interval between its ends, two zeros of the derivative. -/
theorem line (h : IsReebEdge 𝓘(ℝ, ℝ) f p q A) :
    deriv f p = 0 ∧ deriv f q = 0 ∧ f p < f q ∧ A = uIoo p q := by
  have hc : ∀ {x}, Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) f x → deriv f x = 0 := by
    intro x hx
    rw [← fderiv_apply_one_eq_deriv, (Manifold.isCriticalPoint_iff_fderiv.1 hx).2]
    rfl
  have hA := subset h
  obtain ⟨x, hx, hAx⟩ := h.isComponent
  have hord : OrdConnected A := hAx ▸ isPreconnected_connectedComponentIn.ordConnected
  refine ⟨hc h.isCriticalPoint_lower, hc h.isCriticalPoint_upper, hx.1.trans hx.2, ?_⟩
  -- an order-connected set that reaches two points outside it is the interval between them
  have key : ∀ {a b : ℝ}, a < b → a ∉ A → b ∉ A → a ∈ closure A → b ∈ closure A → A = Ioo a b := by
    intro a b hab ha hb ha' hb'
    have h1 : Ioo a b ⊆ A := by
      intro y hy
      obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 ha' _ isOpen_Iio hy.1
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hb' _ isOpen_Ioi hy.2
      exact hord.out hu' hv' ⟨le_of_lt hu, le_of_lt hv⟩
    obtain ⟨m, hm⟩ := exists_between hab
    refine Subset.antisymm (fun y hy => ⟨?_, ?_⟩) h1
    · by_contra h2
      exact ha (hord.out hy (h1 hm) ⟨not_lt.1 h2, hm.1.le⟩)
    · by_contra h2
      exact hb (hord.out (h1 hm) hy ⟨hm.2.le, not_lt.1 h2⟩)
  have hp : p ∉ A := fun h1 => lt_irrefl _ (hA h1).1
  have hq : q ∉ A := fun h1 => lt_irrefl _ (hA h1).2
  rcases lt_trichotomy p q with h1 | rfl | h1
  · rw [uIoo_of_lt h1]
    exact key h1 hp hq h.lower_mem_closure h.upper_mem_closure
  · exact absurd (hx.1.trans hx.2) (lt_irrefl _)
  · rw [uIoo_of_gt h1]
    exact key h1 hq hp h.upper_mem_closure h.lower_mem_closure

/-- The critical points of `x - sin x` are the points with cosine `1`. -/
theorem isCriticalPoint_iff (x : ℝ) :
    Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) (fun x => x - Real.sin x) x ↔ Real.cos x = 1 := by
  have h2 : HasDerivAt (fun x => x - Real.sin x) (1 - Real.cos x) x :=
    (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
  rw [Manifold.isCriticalPoint_iff_fderiv, and_iff_right h2.differentiableAt,
    ContinuousLinearMap.ext_ring_iff, fderiv_apply_one_eq_deriv, h2.deriv]
  exact ⟨fun h => by linarith [show 1 - Real.cos x = 0 from h], fun h => by rw [h, sub_self]; rfl⟩

/-- The function `x - sin x` is increasing. -/
theorem strictMono : StrictMono fun x => x - Real.sin x := by
  intro x y hxy
  have hd : 0 < (y - x) / 2 := by linarith
  have h1 : |Real.sin ((y - x) / 2)| < (y - x) / 2 := by
    refine abs_lt.2 ⟨?_, Real.sin_lt hd⟩
    rcases lt_or_ge ((y - x) / 2) Real.pi with h | h
    · linarith [Real.sin_pos_of_pos_of_lt_pi hd h]
    · linarith [Real.neg_one_le_sin ((y - x) / 2), Real.two_le_pi]
  have h2 : Real.sin y - Real.sin x ≤ 2 * |Real.sin ((y - x) / 2)| := by
    rw [Real.sin_sub_sin]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  change x - Real.sin x < y - Real.sin y
  linarith

/-- The part of the line between two levels of this function. -/
theorem between_eq (p q : ℝ) :
    {y | p - Real.sin p < y - Real.sin y ∧ y - Real.sin y < q - Real.sin q} = Ioo p q := by
  ext y
  exact and_congr strictMono.lt_iff_lt strictMono.lt_iff_lt

/-- An edge joins the critical points `0` and `2π` of the increasing function `x - sin x`. -/
theorem increasing :
    IsReebEdge 𝓘(ℝ, ℝ) (fun x => x - Real.sin x) 0 (2 * Real.pi) (Ioo 0 (2 * Real.pi)) := by
  have h1 : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨m, hm⟩ := exists_between h1
  refine ⟨(isCriticalPoint_iff _).2 (by simp), (isCriticalPoint_iff _).2 (by simp), ⟨m, ?_, ?_⟩,
    fun x hx h3 => ?_, ?_, ?_⟩
  · rw [between_eq]
    exact hm
  · rw [between_eq, isPreconnected_Ioo.connectedComponentIn hm]
  · have h4 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hx.1]) hx.2).1
      ((isCriticalPoint_iff x).1 h3)
    exact hx.1.ne' h4
  · rw [closure_Ioo h1.ne]
    exact left_mem_Icc.2 h1.le
  · rw [closure_Ioo h1.ne]
    exact right_mem_Icc.2 h1.le

/-- There is no edge from the critical point `-2π` of this function to `2π`, as the critical point
`0` lies between them. -/
theorem not_isReebEdge_flat (A : Set ℝ) :
    ¬ IsReebEdge 𝓘(ℝ, ℝ) (fun x => x - Real.sin x) (-(2 * Real.pi)) (2 * Real.pi) A := by
  intro h
  have h1 := Real.pi_pos
  refine h.not_isCriticalPoint 0 ?_ ?_
  · rw [(line h).2.2.2, uIoo_of_lt (by linarith)]
    constructor <;> linarith
  · exact (isCriticalPoint_iff 0).2 Real.cos_zero

/-- There is no edge from the minimum `-π/2` of the sine to the maximum `5π/2`, as other extrema lie
between them. -/
theorem not_isReebEdge_far (A : Set ℝ) :
    ¬ IsReebEdge 𝓘(ℝ, ℝ) Real.sin (-(Real.pi / 2)) (5 * Real.pi / 2) A := by
  intro h
  have h1 := Real.pi_pos
  have h2 : Real.pi / 2 ∈ A := by
    rw [(line h).2.2.2, uIoo_of_lt (by linarith)]
    constructor <;> linarith
  have h3 := (subset h h2).2
  rw [Real.sin_pi_div_two] at h3
  exact h3.not_ge (Real.sin_le_one _)

/-- An edge on the plane is not a curve: for the function `x - sin x` of the first coordinate the
segment from `(0, 0)` to `(2π, 0)` is not an edge, as it does not contain the level lines. -/
theorem not_isReebEdge_segment :
    ¬ IsReebEdge 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 - Real.sin p.1) (0, 0) (2 * Real.pi, 0)
      (Ioo 0 (2 * Real.pi) ×ˢ {0}) := by
  intro h
  have h1 : (Real.pi, (0 : ℝ)) ∈ Ioo 0 (2 * Real.pi) ×ˢ ({0} : Set ℝ) :=
    ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, rfl⟩
  have h2 : IsPreconnected (({Real.pi} : Set ℝ) ×ˢ (univ : Set ℝ)) :=
    isPreconnected_singleton.prod isPreconnected_univ
  have h3 := level_subset h h1 (h2.subset_connectedComponentIn (x := (Real.pi, 0)) (by simp)
    (fun z hz => by rw [mem_ofPred_eq, hz.1]) (mk_mem_prod rfl (mem_univ 1)))
  exact one_ne_zero h3.2

end Line

section Torus

/-- The height of the upright torus, the tube about a vertical circle: `(2 + cos y) cos x` at the
point with the angles `x` around the circle and `y` around the tube. -/
noncomputable def torusHeight (z : Circle × Circle) : ℝ := (z.1 : ℂ).re * (2 + (z.2 : ℂ).re)

/-- The height is smooth. -/
theorem contMDiff_torusHeight : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ torusHeight := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun z : Circle => (z : ℂ).re :=
    Complex.reCLM.contDiff.contMDiff.comp Manifold.contMDiff_circle_coe
  exact (h.comp contMDiff_fst).mul (contMDiff_const.add (h.comp contMDiff_snd))

/-- The critical points of a smooth function on the torus, in the two angles. -/
theorem isCriticalPoint_iff_angles {g : Circle × Circle → ℝ}
    (hg : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ g) (p : ℝ × ℝ) :
    Manifold.IsCriticalPoint ((𝓡 1).prod (𝓡 1)) g (SmoothCover.torus p) ↔
      fderiv ℝ (g ∘ SmoothCover.torus) p = 0 := by
  have hf : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) g (SmoothCover.torus p) :=
    hg.mdifferentiableAt (by simp)
  have hp := SmoothCover.mdifferentiableAt_torus p
  have h1 : Manifold.IsCriticalPoint ((𝓡 1).prod (𝓡 1)) g (SmoothCover.torus p) ↔
      Manifold.IsCriticalPoint (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (g ∘ SmoothCover.torus) p := by
    have h2 := mfderiv_comp p hf hp
    refine ⟨fun h => ⟨hf.comp p hp, ?_⟩, fun h => ⟨hf, ?_⟩⟩
    · rw [h2, h.2]
      exact ContinuousLinearMap.zero_comp _
    · ext w
      obtain ⟨v, rfl⟩ := (SmoothCover.mfderiv_torus_bijective p).2 w
      exact DFunLike.congr_fun (h2.symm.trans h.2) v
  have h2 : Manifold.IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) (g ∘ SmoothCover.torus) p ↔
      fderiv ℝ (g ∘ SmoothCover.torus) p = 0 := by
    rw [Manifold.isCriticalPoint_iff_fderiv, and_iff_right]
    have h3 := hf.comp p hp
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
    exact mdifferentiableAt_iff_differentiableAt.1 h3
  rw [h1, ← h2, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- The critical points of the height are the four points with horizontal tangent planes. -/
theorem isCriticalPoint_torusHeight_iff (x y : ℝ) :
    Manifold.IsCriticalPoint ((𝓡 1).prod (𝓡 1)) torusHeight (SmoothCover.torus (x, y)) ↔
      Real.sin x = 0 ∧ Real.sin y = 0 := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => Real.cos p.1)
      (-Real.sin x • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y))).cos
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => Real.cos p.2)
      (-Real.sin y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))).cos
  have h3 := (h1.mul (h2.const_add 2)).fderiv
  have h4 : ((fun p : ℝ × ℝ => Real.cos p.1) * fun p => 2 + Real.cos p.2) =
      torusHeight ∘ SmoothCover.torus := by
    funext p
    simp [torusHeight, SmoothCover.torus_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [isCriticalPoint_iff_angles contMDiff_torusHeight, ← h4, h3]
  constructor
  · intro h
    have h5 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h
    have h6 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one,
      zero_add, add_zero, mul_neg, neg_eq_zero, mul_eq_zero, zero_apply] at h5 h6
    have h7 : Real.sin x = 0 := h5.resolve_left (by linarith [Real.neg_one_le_cos y])
    refine ⟨h7, h6.resolve_left fun h8 => ?_⟩
    have h9 := Real.sin_sq_add_cos_sq x
    rw [h7, h8] at h9
    norm_num at h9
  · rintro ⟨hx, hy⟩
    simp [hx, hy]

/-- The points at the angle `t` on the vertical circle. -/
theorem coe_exp (t : ℝ) :
    (Circle.exp t : ℂ).re = Real.cos t ∧ (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- **The upright torus.**  Its two saddles are joined by two edges, the two halves of the middle
part of the torus. -/
theorem torus {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsReebEdge ((𝓡 1).prod (𝓡 1)) torusHeight (-1, -1) (1, -1)
      {z | 0 < σ * (z.1 : ℂ).im ∧ -1 < torusHeight z ∧ torusHeight z < 1} := by
  have hpi : Circle.exp Real.pi = -1 := Circle.ext (by simp [Circle.coe_exp])
  have hlow : (-1, -1) = SmoothCover.torus (Real.pi, Real.pi) := by
    rw [SmoothCover.torus_apply, hpi]
  have hup : (1, -1) = SmoothCover.torus (0, Real.pi) := by
    rw [SmoothCover.torus_apply, hpi, Circle.exp_zero]
  have hf1 : torusHeight (-1, -1) = -1 := by norm_num [torusHeight]
  have hf2 : torusHeight (1, -1) = 1 := by norm_num [torusHeight]
  have hre : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    intro z
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    linarith
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcos : ∀ t, (Circle.exp (σ * t) : ℂ).re = Real.cos t := by
    intro t
    rw [(coe_exp _).1]
    rcases hσ with rfl | rfl <;> simp
  have hsin : ∀ t, (Circle.exp (σ * t) : ℂ).im = σ * Real.sin t := by
    intro t
    rw [(coe_exp _).2]
    rcases hσ with rfl | rfl <;> simp
  have hpos : ∀ w : Circle, 1 ≤ 2 + (w : ℂ).re := by
    intro w
    nlinarith [hre w, sq_nonneg (w : ℂ).im]
  -- the arc that joins the two saddles
  have harc : MapsTo (fun t => (Circle.exp (σ * t), (-1 : Circle))) (Ioo 0 Real.pi)
      {z | 0 < σ * (z.1 : ℂ).im ∧ -1 < torusHeight z ∧ torusHeight z < 1} := by
    intro t ht
    have h1 := Real.sin_pos_of_mem_Ioo ht
    have h2 := Real.sin_sq_add_cos_sq t
    have h3 : torusHeight (Circle.exp (σ * t), (-1 : Circle)) = Real.cos t := by
      rw [torusHeight, hcos]
      norm_num
    rw [mem_ofPred_eq, h3, hsin, ← mul_assoc, hσ2, one_mul]
    exact ⟨h1, by nlinarith, by nlinarith⟩
  have hcl : ∀ t ∈ Icc 0 Real.pi, (Circle.exp (σ * t), (-1 : Circle)) ∈
      closure {z | 0 < σ * (z.1 : ℂ).im ∧ -1 < torusHeight z ∧ torusHeight z < 1} := by
    intro t ht
    have hc : Continuous fun t => (Circle.exp (σ * t), (-1 : Circle)) := by fun_prop
    refine map_mem_closure (f := fun t => (Circle.exp (σ * t), (-1 : Circle))) hc ?_ harc
    rwa [closure_Ioo Real.pi_pos.ne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlow, isCriticalPoint_torusHeight_iff]
    simp
  · rw [hup, isCriticalPoint_torusHeight_iff]
    simp
  · rw [hf1, hf2]
    -- the part over one half of the vertical circle is the image of a cylinder
    have h1 : {z : Circle × Circle |
          0 < σ * (z.1 : ℂ).im ∧ -1 < torusHeight z ∧ torusHeight z < 1} =
        (fun p : ℝ × Circle => (Circle.exp (σ * Real.arccos (p.1 / (2 + (p.2 : ℂ).re))), p.2)) ''
          Ioo (-1) 1 ×ˢ univ := by
      ext z
      constructor
      · rintro ⟨h3, h4⟩
        have h5 : torusHeight z / (2 + (z.2 : ℂ).re) = (z.1 : ℂ).re :=
          mul_div_cancel_right₀ _ (by linarith [hpos z.2])
        refine ⟨(torusHeight z, z.2), ⟨h4, mem_univ _⟩, Prod.ext (Circle.ext ?_) rfl⟩
        simp only [h5]
        refine Complex.ext ?_ ?_
        · rw [hcos, Real.cos_arccos] <;> nlinarith [hre z.1, sq_nonneg (z.1 : ℂ).im]
        · rw [hsin, Real.sin_arccos, show 1 - (z.1 : ℂ).re ^ 2 = (σ * (z.1 : ℂ).im) ^ 2 by
            linear_combination (-1 : ℝ) * hre z.1 - (z.1 : ℂ).im ^ 2 * hσ2, Real.sqrt_sq h3.le,
            ← mul_assoc, hσ2, one_mul]
      · rintro ⟨⟨r, w⟩, ⟨hr, -⟩, rfl⟩
        have h3 := hpos w
        have h4 : -1 < r / (2 + (w : ℂ).re) := by
          rw [lt_div_iff₀ (by linarith)]
          linarith [hr.1]
        have h5 : r / (2 + (w : ℂ).re) < 1 := by
          rw [div_lt_iff₀ (by linarith)]
          linarith [hr.2]
        have h6 : torusHeight (Circle.exp (σ * Real.arccos (r / (2 + (w : ℂ).re))), w) = r := by
          rw [torusHeight, hcos, Real.cos_arccos h4.le h5.le]
          exact div_mul_cancel₀ _ (by linarith)
        refine ⟨?_, by rw [h6]; exact hr⟩
        rw [hsin, ← mul_assoc, hσ2, one_mul, Real.sin_arccos]
        exact Real.sqrt_pos.2 (by nlinarith)
    have h2 : IsPreconnected
        {z : Circle × Circle | 0 < σ * (z.1 : ℂ).im ∧ -1 < torusHeight z ∧ torusHeight z < 1} := by
      rw [h1]
      refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
      have h3 : Continuous fun p : ℝ × Circle => p.1 / (2 + (p.2 : ℂ).re) :=
        continuous_fst.div (by fun_prop) fun p => by linarith [hpos p.2]
      exact (Circle.exp.continuous.comp
        (continuous_const.mul (Real.continuous_arccos.comp h3))).prodMk continuous_snd
    have h3 : (Circle.exp (σ * (Real.pi / 2)), (-1 : Circle)) ∈
        {z | 0 < σ * (z.1 : ℂ).im ∧ -1 < torusHeight z ∧ torusHeight z < 1} :=
      harc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    refine ⟨_, h3.2, Subset.antisymm (h2.subset_connectedComponentIn h3 fun z hz => hz.2) ?_⟩
    intro z hz
    have hz' : z ∈ {y | -1 < torusHeight y ∧ torusHeight y < 1} :=
      connectedComponentIn_subset _ _ hz
    refine ⟨?_, hz'⟩
    by_contra hneg
    have hg : Continuous fun z : Circle × Circle => σ * (z.1 : ℂ).im := by fun_prop
    obtain ⟨y, hy, hy0⟩ := isPreconnected_connectedComponentIn.intermediate_value hz
      (mem_connectedComponentIn h3.2) hg.continuousOn ⟨not_lt.1 hneg, h3.1.le⟩
    have hy' : y ∈ {y | -1 < torusHeight y ∧ torusHeight y < 1} :=
      connectedComponentIn_subset _ _ hy
    have h4 : (y.1 : ℂ).im = 0 := by
      rcases hσ with rfl | rfl <;> simpa using hy0
    have h5 := hre y.1
    rw [h4, zero_pow two_ne_zero, add_zero, ← one_pow 2, sq_eq_sq_iff_eq_or_eq_neg] at h5
    rw [mem_ofPred_eq, torusHeight] at hy'
    rcases h5 with h5 | h5 <;> rw [h5] at hy' <;> linarith [hpos y.2, hy'.1, hy'.2]
  · intro z hz h
    obtain ⟨x, hx⟩ := Circle.exp_surjective z.1
    obtain ⟨y, hy⟩ := Circle.exp_surjective z.2
    have h1 : z = SmoothCover.torus (x, y) := by
      rw [SmoothCover.torus_apply, hx, hy]
    rw [h1, isCriticalPoint_torusHeight_iff] at h
    have h2 := hz.1
    rw [← hx, (coe_exp x).2, h.1, mul_zero] at h2
    exact lt_irrefl _ h2
  · have h1 := hcl Real.pi ⟨Real.pi_pos.le, le_rfl⟩
    have h2 : Circle.exp (σ * Real.pi) = -1 := by
      rcases hσ with rfl | rfl <;> simp [hpi]
    rwa [h2] at h1
  · have h1 := hcl 0 ⟨le_rfl, Real.pi_pos.le⟩
    rwa [mul_zero, Circle.exp_zero] at h1

end Torus

end Published3.ReebEdgeSanity
