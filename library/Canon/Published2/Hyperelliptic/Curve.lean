/-
The hyperelliptic curve of genus `g`, a compact Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Published2.Hyperelliptic.AffineCurve
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hyperelliptic curves

Let `p` be a polynomial without multiple roots, of degree `2 g + 1` or `2 g + 2`.  The affine curve
`y ^ 2 = p(x)` becomes a compact Riemann surface when one point over `x = ∞` is added to it, for odd
degree, or two such points, for even degree.  Near them `u = 1 / x` and `v = y / x ^ (g + 1)` are
finite, and lie on the affine curve `v ^ 2 = q(u)` with `q(u) = u ^ (2 g + 2) p(1 / u)`.

## Main definitions

* `Published2.Hyperelliptic.Equation g`: the equations `y ^ 2 = p(x)` of genus `g`.
* `Published2.Hyperelliptic.Curve E`: the Riemann surface of the equation `E`.
-/

open Polynomial Set Topology Manifold

open scoped ContDiff

namespace Published2.Hyperelliptic

/-- The values of the polynomial `x ^ n p(1 / x)`. -/
theorem eval_reflect {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) {x : ℂ} (hx : x ≠ 0) :
    (p.reflect n).eval x = x ^ n * p.eval x⁻¹ := by
  have : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) x⁻¹ n p hp
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h
  rw [← h, inv_pow, mul_comm, inv_mul_cancel_right₀ (pow_ne_zero n hx)]

/-- The derivative of the polynomial `x ^ (n + 1) p(1 / x)`. -/
theorem eval_derivative_reflect {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n + 1) {x : ℂ}
    (hx : x ≠ 0) : (p.reflect (n + 1)).derivative.eval x =
      (n + 1 : ℕ) * x ^ n * p.eval x⁻¹ + x ^ (n + 1) * (p.derivative.eval x⁻¹ * -(x ^ 2)⁻¹) := by
  have h : HasDerivAt (fun s => s ^ (n + 1) * p.eval s⁻¹)
      ((n + 1 : ℕ) * x ^ n * p.eval x⁻¹ + x ^ (n + 1) * (p.derivative.eval x⁻¹ * -(x ^ 2)⁻¹)) x :=
    (hasDerivAt_pow (n + 1) x).mul ((p.hasDerivAt x⁻¹).comp x (hasDerivAt_inv hx))
  refine ((p.reflect (n + 1)).hasDerivAt x).unique (h.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_ne.mem_nhds hx] with s hs using eval_reflect hp hs

/-- A polynomial has no multiple roots if and only if it has no root in common with its
derivative. -/
theorem separable_iff {p : ℂ[X]} :
    p.Separable ↔ ∀ a, p.eval a ≠ 0 ∨ p.derivative.eval a ≠ 0 := by
  simpa [Separable] using isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ p p.derivative

/-- If `p` has no multiple roots, and degree `n` or `n + 1`, then `x ^ (n + 1) p(1 / x)` has no
multiple roots. -/
theorem separable_reflect {p : ℂ[X]} {n : ℕ} (hp : p.Separable) (hn : p.natDegree ≤ n + 1)
    (hn' : n ≤ p.natDegree) : (p.reflect (n + 1)).Separable := by
  rw [separable_iff]
  intro u
  by_contra! h
  rcases eq_or_ne u 0 with rfl | hu
  · rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_derivative, coeff_reflect,
      coeff_reflect, revAt_le (by simp), revAt_le (by simp)] at h
    have h₁ : p.coeff p.natDegree = 0 := by
      obtain h' | h' := (show p.natDegree = n + 1 ∨ p.natDegree = n by omega) <;> rw [h']
      · exact h.1
      · simpa using h.2
    exact hp.ne_zero (leadingCoeff_eq_zero.1 h₁)
  · have h₁ : p.eval u⁻¹ = 0 := by simpa [eval_reflect hn hu, hu] using h.1
    have h₂ : p.derivative.eval u⁻¹ = 0 := by
      simpa [eval_derivative_reflect hn hu, h₁, hu] using h.2
    exact (separable_iff.1 hp u⁻¹).elim (· h₁) (· h₂)

/-- An equation `y ^ 2 = p(x)` of genus `g`: a polynomial `p` without multiple roots, of degree
`2 g + 1` or `2 g + 2`. -/
abbrev Equation (g : ℕ) : Type :=
  {p : ℂ[X] // p.Separable ∧ (p.natDegree = 2 * g + 1 ∨ p.natDegree = 2 * g + 2)}

variable {g : ℕ}

theorem Equation.natDegree_le (E : Equation g) : E.1.natDegree ≤ 2 * g + 2 := by
  have := E.2.2
  omega

/-- The equation `v ^ 2 = q(u)` at infinity, with `q(u) = u ^ (2 g + 2) p(1 / u)`. -/
noncomputable def Equation.atInfinity (E : Equation g) : Equation g :=
  ⟨E.1.reflect (2 * g + 2),
    separable_reflect E.2.1 E.natDegree_le (by have := E.2.2; omega), by
    have h₁ : (E.1.reflect (2 * g + 2)).natDegree ≤ 2 * g + 2 :=
      natDegree_reflect_le.trans (max_le le_rfl E.natDegree_le)
    by_contra! h
    have h₂ : (E.1.reflect (2 * g + 2)).natDegree < 2 * g + 1 := by omega
    have h₃ := coeff_eq_zero_of_natDegree_lt h₂
    have h₄ := coeff_eq_zero_of_natDegree_lt (h₂.trans (Nat.lt_succ_self _))
    rw [coeff_reflect, revAt_le (by omega)] at h₃ h₄
    refine (separable_iff.1 E.2.1 0).elim (· ?_) (· ?_)
    · simpa [coeff_zero_eq_eval_zero] using h₄
    · rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simpa using h₃⟩

/-- The change of coordinates `(x, y) ↦ (1 / x, y / x ^ (g + 1))`. -/
noncomputable def change (g : ℕ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1⁻¹, z.2 / z.1 ^ (g + 1))

theorem change_change {z : ℂ × ℂ} (hz : z.1 ≠ 0) : change g (change g z) = z := by
  refine Prod.ext (inv_inv _) ?_
  change z.2 / z.1 ^ (g + 1) / z.1⁻¹ ^ (g + 1) = z.2
  rw [inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ (pow_ne_zero _ hz)]

theorem differentiableAt_change {z : ℂ × ℂ} (hz : z.1 ≠ 0) :
    DifferentiableAt ℂ (change g) z := by
  unfold change
  fun_prop (disch := simp [hz])

theorem change_mem (E : Equation g) {z : ℂ × ℂ} (hz : z ∈ affineCurve E.1) (hz' : z.1 ≠ 0) :
    change g z ∈ affineCurve E.atInfinity.1 := by
  change (z.2 / z.1 ^ (g + 1)) ^ 2 = (E.1.reflect (2 * g + 2)).eval z.1⁻¹
  rw [eval_reflect E.natDegree_le (inv_ne_zero hz'), inv_inv, div_pow,
    ← show z.2 ^ 2 = E.1.eval z.1 from hz, ← pow_mul, add_mul, one_mul, mul_comm g, inv_pow,
    div_eq_inv_mul]

theorem change_mem' (E : Equation g) {w : ℂ × ℂ} (hw : w ∈ affineCurve E.atInfinity.1)
    (hw' : w.1 ≠ 0) : change g w ∈ affineCurve E.1 := by
  have h := change_mem E.atInfinity hw hw'
  rwa [show E.atInfinity.atInfinity.1 = E.1 from reflect_reflect] at h

/-- The point `(x, y)` of the affine curve `y ^ 2 = p(x)`, where `x ≠ 0`, is identified with the
point `(u, v) = (1 / x, y / x ^ (g + 1))` of the affine curve `v ^ 2 = q(u)` at infinity. -/
def Glue (E : Equation g) (a b : affineCurve E.1 ⊕ affineCurve E.atInfinity.1) : Prop :=
  ∃ z w, a = .inl z ∧ b = .inr w ∧ z.1.1 ≠ 0 ∧ w.1 = change g z.1

/-- The *hyperelliptic curve* `y ^ 2 = p(x)` *of genus* `g`, for a polynomial `p` of degree
`2 g + 1` or `2 g + 2` without multiple roots.  It is the compact Riemann surface that arises from
the affine curves `y ^ 2 = p(x)` and `v ^ 2 = q(u)`, with `q(u) = u ^ (2 g + 2) p(1 / u)`, by gluing
along `u = 1 / x` and `v = y / x ^ (g + 1)`.

See more: Agostini, Sinn, Riemann Surfaces and Algebraic Curves, WiSe 2020/21, exercise sheet 2,
Exercise 2.2; Taylor, Notes on Compact Riemann Surfaces, §2; Poonen, Lectures on rational points on
curves, Definition 2.8.4
Convention: the genus may be any natural number; for `g = 0` the curve is a sphere and for `g = 1` a torus. -/
def Curve (E : Equation g) : Type :=
  Quot (Glue E)

namespace Curve

variable (E : Equation g)

instance : TopologicalSpace (Curve E) :=
  inferInstanceAs (TopologicalSpace (Quot (Glue E)))

/-- The point with the coordinates `(x, y)`. -/
def ofAffine (z : affineCurve E.1) : Curve E :=
  Quot.mk _ (.inl z)

/-- The point with the coordinates `(u, v)` at infinity. -/
def ofInfinity (w : affineCurve E.atInfinity.1) : Curve E :=
  Quot.mk _ (.inr w)

theorem ofAffine_or_ofInfinity (z : Curve E) :
    (∃ w, ofAffine E w = z) ∨ ∃ w, ofInfinity E w = z := by
  induction z using Quot.ind with
  | mk z => exact z.casesOn (fun w => .inl ⟨w, rfl⟩) fun w => .inr ⟨w, rfl⟩

theorem isOpen_iff {U : Set (Curve E)} :
    IsOpen U ↔ IsOpen (ofAffine E ⁻¹' U) ∧ IsOpen (ofInfinity E ⁻¹' U) :=
  isQuotientMap_quot_mk.isOpen_preimage.symm.trans isOpen_sum_iff

theorem ofAffine_injective : Function.Injective (ofAffine E) := by
  intro z w h
  exact Subtype.ext (congrArg (Quot.lift (Sum.elim Subtype.val fun w => change g w.1) (by
    rintro _ _ ⟨z, w, rfl, rfl, hz, hw⟩
    exact ((congrArg (change g) hw).trans (change_change hz)).symm)) h)

/-- The coordinates `(u, v)` of a point. -/
theorem exists_coord : ∃ c : Curve E → ℂ × ℂ,
    (∀ z, c (ofAffine E z) = change g z.1) ∧ ∀ w, c (ofInfinity E w) = w.1 :=
  ⟨Quot.lift (Sum.elim (fun z => change g z.1) Subtype.val) (by
    rintro _ _ ⟨z, w, rfl, rfl, hz, hw⟩
    exact hw.symm), fun _ => rfl, fun _ => rfl⟩

theorem ofInfinity_injective : Function.Injective (ofInfinity E) := by
  obtain ⟨c, -, hc⟩ := exists_coord E
  exact fun z w h => Subtype.ext ((hc z).symm.trans ((congrArg c h).trans (hc w)))

theorem ofAffine_eq_ofInfinity_iff (z : affineCurve E.1) (w : affineCurve E.atInfinity.1) :
    ofAffine E z = ofInfinity E w ↔ z.1.1 ≠ 0 ∧ w.1 = change g z.1 := by
  refine ⟨fun h => ?_, fun h => Quot.sound ⟨z, w, rfl, rfl, h⟩⟩
  obtain ⟨c, hz, hw⟩ := exists_coord E
  have h₁ : w.1 = change g z.1 := by rw [← hz, h, hw]
  let f : Curve E → Prop := Quot.lift (Sum.elim (fun _ => True) fun w => w.1.1 ≠ 0) (by
    rintro _ _ ⟨z, w, rfl, rfl, hz, hw⟩
    refine (eq_true ?_).symm
    change w.1.1 ≠ 0
    rw [hw]
    exact inv_ne_zero hz)
  have h₂ : w.1.1 ≠ 0 := (congrArg f h).mp trivial
  rw [h₁] at h₂
  exact ⟨fun h₀ => h₂ (inv_eq_zero.2 h₀), h₁⟩

theorem ofInfinity_eq_ofAffine_iff (w : affineCurve E.atInfinity.1) (z : affineCurve E.1) :
    ofInfinity E w = ofAffine E z ↔ w.1.1 ≠ 0 ∧ z.1 = change g w.1 := by
  rw [eq_comm, ofAffine_eq_ofInfinity_iff]
  constructor <;>
  · rintro ⟨h₁, h₂⟩
    rw [h₂]
    exact ⟨inv_ne_zero h₁, (change_change h₁).symm⟩

/-- The affine curves are open in a space that is glued from them. -/
theorem isOpenEmbedding_of_glue {X : Type*} [TopologicalSpace X] {p q : ℂ[X]}
    {i : affineCurve p → X} {j : affineCurve q → X} (hi : Continuous i)
    (hi' : Function.Injective i)
    (hX : ∀ U : Set X, IsOpen (i ⁻¹' U) → IsOpen (j ⁻¹' U) → IsOpen U)
    (h : ∀ a b, i a = j b ↔ b.1.1 ≠ 0 ∧ a.1 = change g b.1)
    (hq : ∀ b ∈ affineCurve q, b.1 ≠ 0 → change g b ∈ affineCurve p) : IsOpenEmbedding i := by
  refine .of_continuous_injective_isOpenMap hi hi' ?_
  rintro _ ⟨V, hV, rfl⟩
  refine hX _ ?_ ?_
  · rw [preimage_image_eq _ hi']
    exact hV.preimage continuous_subtype_val
  · have h' : j ⁻¹' (i '' (Subtype.val ⁻¹' V)) =
        Subtype.val ⁻¹' ({z | z.1 ≠ 0} ∩ change g ⁻¹' V) := by
      ext b
      constructor
      · rintro ⟨a, ha, hab⟩
        obtain ⟨h₁, h₂⟩ := (h a b).1 hab
        exact ⟨h₁, by rw [mem_preimage, ← h₂]; exact ha⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨change g b.1, hq b.1 b.2 h₁⟩, h₂, (h _ b).2 ⟨h₁, rfl⟩⟩
    rw [h']
    exact (ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (differentiableAt_change hz).continuousAt.continuousWithinAt)
      (isOpen_ne_fun continuous_fst continuous_const) hV).preimage continuous_subtype_val

theorem isOpenEmbedding_ofAffine : IsOpenEmbedding (ofAffine E) :=
  isOpenEmbedding_of_glue (continuous_quot_mk.comp continuous_inl) (ofAffine_injective E)
    (fun _ h h' => (isOpen_iff E).2 ⟨h, h'⟩)
    (fun z w => eq_comm.trans (ofInfinity_eq_ofAffine_iff E w z)) fun _ => change_mem' E

theorem isOpenEmbedding_ofInfinity : IsOpenEmbedding (ofInfinity E) :=
  isOpenEmbedding_of_glue (continuous_quot_mk.comp continuous_inr) (ofInfinity_injective E)
    (fun _ h h' => (isOpen_iff E).2 ⟨h', h⟩)
    (fun w z => eq_comm.trans (ofAffine_eq_ofInfinity_iff E z w)) fun _ => change_mem E

/-- The charts of the curve: the standard coordinates `x` and `y` of the affine curve
`y ^ 2 = p(x)`, and `u` and `v` of the affine curve `v ^ 2 = q(u)`. -/
def charts : Set (OpenPartialHomeomorph (Curve E) ℂ) :=
  (·.lift_openEmbedding (isOpenEmbedding_ofAffine E)) '' coordinates E.1 ∪
    (·.lift_openEmbedding (isOpenEmbedding_ofInfinity E)) '' coordinates E.atInfinity.1

theorem exists_mem_charts (z : Curve E) : ∃ e ∈ charts E, z ∈ e.source := by
  rcases ofAffine_or_ofInfinity E z with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨e, he, hw⟩ := exists_mem_coordinates E.2.1 w
    exact ⟨_, .inl ⟨e, he, rfl⟩, w, hw, rfl⟩
  · obtain ⟨e, he, hw⟩ := exists_mem_coordinates E.atInfinity.2.1 w
    exact ⟨_, .inr ⟨e, he, rfl⟩, w, hw, rfl⟩

noncomputable instance : ChartedSpace ℂ (Curve E) where
  atlas := charts E
  chartAt z := (exists_mem_charts E z).choose
  mem_chart_source z := (exists_mem_charts E z).choose_spec.2
  chart_mem_atlas z := (exists_mem_charts E z).choose_spec.1

/-- The changes of charts of a surface glued from affine curves are holomorphic. -/
theorem differentiableOn_trans {X : Type*} [TopologicalSpace X] {p q : ℂ[X]}
    {i : affineCurve p → X} {j : affineCurve q → X} (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding j) {e : OpenPartialHomeomorph (affineCurve p) ℂ} (he : e ∈ coordinates p)
    {e' : OpenPartialHomeomorph (affineCurve q) ℂ} (he' : e' ∈ coordinates q) {G : ℂ × ℂ → ℂ × ℂ}
    (hG : ∀ a b, i a = j b → b.1 = G a.1 ∧ DifferentiableAt ℂ G a.1) :
    DifferentiableOn ℂ ((e.lift_openEmbedding hi).symm ≫ₕ e'.lift_openEmbedding hj)
      ((e.lift_openEmbedding hi).symm ≫ₕ e'.lift_openEmbedding hj).source := by
  have hs : ∀ t ∈ ((e.lift_openEmbedding hi).symm ≫ₕ e'.lift_openEmbedding hj).source,
      t ∈ e.target ∧ ∃ b ∈ e'.source, j b = i (e.symm t) := fun t ht => ⟨ht.1, ht.2⟩
  have hd : DifferentiableOn ℂ (fun t => G (e.symm t).1)
      ((e.lift_openEmbedding hi).symm ≫ₕ e'.lift_openEmbedding hj).source := fun t ht => by
    obtain ⟨h₁, b, -, hb⟩ := hs t ht
    exact ((hG _ b hb.symm).2.comp t ((differentiableOn_symm he).differentiableAt
      (e.open_target.mem_nhds h₁))).differentiableWithinAt
  rcases he' with he' | he'
  · refine hd.fst.congr fun t ht => ?_
    obtain ⟨-, b, hb, hbt⟩ := hs t ht
    change e'.lift_openEmbedding hj (i (e.symm t)) = _
    rw [← hbt, e'.lift_openEmbedding_apply, (he' b hb).1, (hG _ b hbt.symm).1]
  · refine hd.snd.congr fun t ht => ?_
    obtain ⟨-, b, hb, hbt⟩ := hs t ht
    change e'.lift_openEmbedding hj (i (e.symm t)) = _
    rw [← hbt, e'.lift_openEmbedding_apply, (he' b hb).1, (hG _ b hbt.symm).1]

instance : IsManifold 𝓘(ℂ) ω (Curve E) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  have h : DifferentiableOn ℂ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    rcases he with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ <;> rcases he' with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact differentiableOn_trans _ _ he he' (G := id) fun a b h =>
        ⟨congrArg Subtype.val (ofAffine_injective E h.symm), differentiableAt_id⟩
    · exact differentiableOn_trans _ _ he he' (G := change g) fun a b h =>
        have h := (ofAffine_eq_ofInfinity_iff E a b).1 h
        ⟨h.2, differentiableAt_change h.1⟩
    · exact differentiableOn_trans _ _ he he' (G := change g) fun a b h =>
        have h := (ofInfinity_eq_ofAffine_iff E a b).1 h
        ⟨h.2, differentiableAt_change h.1⟩
    · exact differentiableOn_trans _ _ he he' (G := id) fun a b h =>
        ⟨congrArg Subtype.val (ofInfinity_injective E h.symm), differentiableAt_id⟩
  simpa using h.contDiffOn (e.symm ≫ₕ e').open_source

/-- Two points, one of the affine curve and one at infinity, have disjoint neighbourhoods. -/
theorem separated (z : affineCurve E.1) (w : affineCurve E.atInfinity.1)
    (h : ofAffine E z ≠ ofInfinity E w) : ∃ u v : Set (Curve E),
      IsOpen u ∧ IsOpen v ∧ ofAffine E z ∈ u ∧ ofInfinity E w ∈ v ∧ Disjoint u v := by
  by_cases hz : z.1.1 = 0
  · by_cases hw : w.1.1 = 0
    · have ho (q : ℂ[X]) : IsOpen {z : affineCurve q | ‖z.1.1‖ < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      refine ⟨_, _, (isOpenEmbedding_ofAffine E).isOpenMap _ (ho _),
        (isOpenEmbedding_ofInfinity E).isOpenMap _ (ho _), ⟨z, by simp [hz], rfl⟩,
        ⟨w, by simp [hw], rfl⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      obtain ⟨h₁, h₂⟩ := (ofInfinity_eq_ofAffine_iff E w z).1 h
      have h₃ : ‖z.1.1‖ = ‖w.1.1‖⁻¹ := by rw [h₂]; exact norm_inv _
      exact (h₃ ▸ hz : ‖w.1.1‖⁻¹ < 1).not_gt (one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h₁, hw⟩)
    · have h' := (ofInfinity_eq_ofAffine_iff E w ⟨_, change_mem' E w.2 hw⟩).2 ⟨hw, rfl⟩
      rw [h'] at h ⊢
      exact separated_by_isOpenEmbedding (isOpenEmbedding_ofAffine E) (ne_of_apply_ne _ h)
  · have h' := (ofAffine_eq_ofInfinity_iff E z ⟨_, change_mem E z.2 hz⟩).2 ⟨hz, rfl⟩
    rw [h'] at h ⊢
    exact separated_by_isOpenEmbedding (isOpenEmbedding_ofInfinity E) (ne_of_apply_ne _ h)

instance : RiemannSurface (Curve E) where
  t2 a b hab := by
    rcases ofAffine_or_ofInfinity E a with ⟨z, rfl⟩ | ⟨w, rfl⟩ <;>
      rcases ofAffine_or_ofInfinity E b with ⟨z', rfl⟩ | ⟨w', rfl⟩
    · exact separated_by_isOpenEmbedding (isOpenEmbedding_ofAffine E) (ne_of_apply_ne _ hab)
    · exact separated E z w' hab
    · obtain ⟨u, v, hu, hv, hz, hw, huv⟩ := separated E z' w hab.symm
      exact ⟨v, u, hv, hu, hw, hz, huv.symm⟩
    · exact separated_by_isOpenEmbedding (isOpenEmbedding_ofInfinity E) (ne_of_apply_ne _ hab)

end Curve

end Published2.Hyperelliptic
