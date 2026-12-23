import Canon.RingTheory.MonoidAlgebra.TExpansion
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MonoidAlgebra

open Multiplicative

section General

variable {H : Type*} [CommGroup H]

/-- Convolution of a finitely supported `d` with any `f : H → ℚ`. -/
noncomputable def conv (d : MonoidAlgebra ℚ H) (f : H → ℚ) : H → ℚ :=
  fun x => ∑ y ∈ d.coeff.support, d.coeff y * f (y⁻¹ * x)

lemma conv_eq_sum (d : MonoidAlgebra ℚ H) (f : H → ℚ) (x : H) :
    conv d f x = d.coeff.sum fun y c => c * f (y⁻¹ * x) := rfl

lemma conv_add_left (d₁ d₂ : MonoidAlgebra ℚ H) (f : H → ℚ) :
    conv (d₁ + d₂) f = conv d₁ f + conv d₂ f := by
  funext x
  simp only [conv_eq_sum, Pi.add_apply, coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma conv_sub_left (d₁ d₂ : MonoidAlgebra ℚ H) (f : H → ℚ) :
    conv (d₁ - d₂) f = conv d₁ f - conv d₂ f := by
  funext x
  simp only [conv_eq_sum, Pi.sub_apply, coeff_sub]
  exact Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)

lemma conv_zero_left (f : H → ℚ) : conv 0 f = 0 := by
  have h := conv_sub_left (0 : MonoidAlgebra ℚ H) 0 f
  rw [sub_self] at h
  exact sub_eq_self.mp h.symm

lemma conv_single (g : H) (c : ℚ) (f : H → ℚ) (x : H) :
    conv (single g c) f x = c * f (g⁻¹ * x) := by
  rw [conv_eq_sum, coeff_single]
  exact Finsupp.sum_single_index (zero_mul _)

lemma conv_one (f : H → ℚ) : conv 1 f = f := by
  funext x; rw [one_def, conv_single, one_mul, inv_one, one_mul]

lemma conv_sub_one (g : H) (f : H → ℚ) (x : H) :
    conv (single g 1 - 1) f x = f (g⁻¹ * x) - f x := by
  rw [conv_sub_left, Pi.sub_apply, conv_single, conv_one, one_mul]

lemma conv_add_right (d : MonoidAlgebra ℚ H) (f₁ f₂ : H → ℚ) :
    conv d (f₁ + f₂) = conv d f₁ + conv d f₂ := by
  funext x; simp only [conv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma conv_sub_right (d : MonoidAlgebra ℚ H) (f₁ f₂ : H → ℚ) :
    conv d (f₁ - f₂) = conv d f₁ - conv d f₂ := by
  funext x; simp only [conv, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma conv_mul (d₁ d₂ : MonoidAlgebra ℚ H) (f : H → ℚ) :
    conv (d₁ * d₂) f = conv d₁ (conv d₂ f) := by
  induction d₁ using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, conv_zero_left, conv_zero_left]
  | add x y hx hy => rw [add_mul, conv_add_left, conv_add_left, hx, hy]
  | single a c =>
    induction d₂ using MonoidAlgebra.induction_linear with
    | zero =>
      rw [mul_zero, conv_zero_left]
      funext x; simp only [conv_single, Pi.zero_apply, mul_zero]
    | add x y hx hy => rw [mul_add, conv_add_left, hx, hy, conv_add_left, conv_add_right]
    | single b e =>
      funext x
      rw [single_mul_single, conv_single, conv_single, conv_single]
      simp only [mul_inv_rev, mul_assoc]

lemma conv_coeff (d p : MonoidAlgebra ℚ H) : conv d ⇑p.coeff = ⇑(d * p).coeff := by
  funext x; exact (coeff_mul_apply_left d p x).symm

/-- The set of the products of the `g - 1`, `g` of infinite order. -/
noncomputable abbrev denoms (H : Type*) [CommGroup H] : Submonoid (MonoidAlgebra ℚ H) :=
  Submonoid.closure {x : MonoidAlgebra ℚ H | ∃ g : H, ¬ IsOfFinOrder g ∧ x = single g 1 - 1}

variable {t : H}

theorem deg_unique (ht : ¬ IsOfFinOrder t) {g : H} {K L : ℤ}
    (hK : IsOfFinOrder (g * t ^ (-K))) (hL : IsOfFinOrder (g * t ^ (-L))) : K = L := by
  by_contra hne
  have e : (g * t ^ (-L))⁻¹ * (g * t ^ (-K)) = t ^ (L - K) := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← zpow_neg, neg_neg, ← zpow_add,
      sub_eq_add_neg]
  have hfo : IsOfFinOrder (t ^ (L - K)) := e ▸ hL.inv.mul hK
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_zpow_eq_one.mp hfo
  exact ht (isOfFinOrder_iff_zpow_eq_one.mpr
    ⟨(L - K) * n, mul_ne_zero (sub_ne_zero.mpr fun h => hne h.symm) hn, by rw [zpow_mul, hpow]⟩)

theorem exists_deg (ht : IsGeneratorModTorsion t) :
    ∃ deg : H → ℤ, (∀ x y, deg (x * y) = deg x + deg y) ∧
      (∀ g, IsTNegative t g ↔ deg g < 0) ∧ (∀ g, ¬ IsOfFinOrder g → deg g ≠ 0) := by
  choose deg hdeg using ht.2
  refine ⟨deg, fun x y => ?_, fun g => ⟨?_, fun h => ⟨deg g, h, hdeg g⟩⟩, fun g hg h0 => ?_⟩
  · refine deg_unique ht.1 (hdeg (x * y)) ?_
    have e : x * y * t ^ (-(deg x + deg y)) = (x * t ^ (-deg x)) * (y * t ^ (-deg y)) := by
      rw [neg_add, zpow_add]; exact mul_mul_mul_comm _ _ _ _
    rw [e]; exact (hdeg x).mul (hdeg y)
  · rintro ⟨K, hK, hfo⟩; rw [deg_unique ht.1 (hdeg g) hfo]; exact hK
  · apply hg; simpa [h0] using hdeg g

section Deg

variable {deg : H → ℤ} (hmul : ∀ x y, deg (x * y) = deg x + deg y)
include hmul

lemma deg_one : deg 1 = 0 := by have := hmul 1 1; rw [mul_one] at this; linarith

lemma deg_inv (g : H) : deg g⁻¹ = -deg g := by
  have := hmul g g⁻¹; rw [mul_inv_cancel, deg_one hmul] at this; linarith

lemma deg_pow_mul (u y : H) (n : ℕ) : deg (u ^ n * y) = n * deg u + deg y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, hmul, ih]; push_cast; ring

lemma bdd_conv (d : MonoidAlgebra ℚ H) {h : H → ℚ} (hh : ∃ m, ∀ x, h x ≠ 0 → m ≤ deg x) :
    ∃ m, ∀ x, conv d h x ≠ 0 → m ≤ deg x := by
  obtain ⟨m, hm⟩ := hh
  refine ⟨m - ∑ y ∈ d.coeff.support, |deg y|, fun x hx => ?_⟩
  have hx' : ∑ y ∈ d.coeff.support, d.coeff y * h (y⁻¹ * x) ≠ 0 := hx
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
  have h1 : m ≤ deg (y⁻¹ * x) := hm _ (right_ne_zero_of_mul hne)
  have h2 : deg x = deg y + deg (y⁻¹ * x) := by rw [← hmul, mul_inv_cancel_left]
  have h3 : |deg y| ≤ ∑ z ∈ d.coeff.support, |deg z| :=
    Finset.single_le_sum (f := fun z => |deg z|) (fun z _ => abs_nonneg _) hy
  have h4 := neg_abs_le (deg y)
  linarith

end Deg

lemma periodic_pow {h : H → ℚ} {u : H} (hu : ∀ y, h (u * y) = h y) (n : ℕ) (y : H) :
    h (u ^ n * y) = h y := by
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc, hu, ih]

omit [CommGroup H] in
lemma bdd_of_finite {deg : H → ℤ} {S : Set H} (hS : (S ∩ {x | deg x < 0}).Finite) :
    ∃ m, ∀ x ∈ S, m ≤ deg x := by
  obtain ⟨b, hb⟩ := (hS.image deg).bddBelow
  refine ⟨min b 0, fun x hx => ?_⟩
  by_cases h : deg x < 0
  · exact (min_le_left _ _).trans (hb ⟨x, ⟨hx, h⟩, rfl⟩)
  · exact (min_le_right _ _).trans (not_lt.mp h)

theorem eq_zero_of_conv_eq_zero {deg : H → ℤ} (hmul : ∀ x y, deg (x * y) = deg x + deg y)
    (hinf : ∀ g, ¬ IsOfFinOrder g → deg g ≠ 0) {d : MonoidAlgebra ℚ H} (hd : d ∈ denoms H) :
    ∀ h : H → ℚ, (∃ m, ∀ x, h x ≠ 0 → m ≤ deg x) → conv d h = 0 → h = 0 := by
  induction hd using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rintro h ⟨m, hm⟩ hc
    have hper : ∀ y, h (g⁻¹ * y) = h y := fun y => by
      have := congrFun hc y; rw [conv_sub_one, Pi.zero_apply] at this; linarith
    have hper' : ∀ y, h (g * y) = h y := fun y => by rw [← hper (g * y), inv_mul_cancel_left]
    funext y
    by_contra hy
    obtain ⟨u, hu, hdu⟩ : ∃ u, (∀ z, h (u * z) = h z) ∧ deg u < 0 := by
      rcases lt_or_gt_of_ne (hinf g hg) with hlt | hgt
      · exact ⟨g, hper', hlt⟩
      · exact ⟨g⁻¹, hper, by rw [deg_inv hmul]; linarith⟩
    have h1 := hm (u ^ ((deg y - m).toNat + 1) * y) (by rw [periodic_pow hu]; exact hy)
    rw [deg_pow_mul hmul] at h1
    have h3 : deg y - m ≤ ((deg y - m).toNat : ℤ) := by omega
    have h4 : (((deg y - m).toNat + 1 : ℕ) : ℤ) * deg u ≤ -(((deg y - m).toNat + 1 : ℕ) : ℤ) := by
      have : (0 : ℤ) ≤ (((deg y - m).toNat + 1 : ℕ) : ℤ) := by positivity
      nlinarith
    push_cast at h4 h1
    linarith
  | one => intro h _ hc; rwa [conv_one] at hc
  | mul x y _ _ ihx ihy =>
    intro h hb hc
    rw [conv_mul] at hc
    exact ihy h hb (ihx _ (bdd_conv hmul y hb) hc)

/-- Uniqueness: two solutions of the defining condition (with their own denominators) agree. -/
theorem eq_of_isExpansion (ht : IsGeneratorModTorsion t) (a : FractionRing (MonoidAlgebra ℚ H))
    {f₁ f₂ : H → ℚ} (e₁ : IsEssentiallyTPositive t (Function.support f₁))
    (e₂ : IsEssentiallyTPositive t (Function.support f₂)) {d₁ d₂ p₁ p₂ : MonoidAlgebra ℚ H}
    (hd₁ : d₁ ∈ denoms H) (hd₂ : d₂ ∈ denoms H)
    (hp₁ : ∀ x, p₁.coeff x = ∑ y ∈ d₁.coeff.support, d₁.coeff y * f₁ (y⁻¹ * x))
    (hp₂ : ∀ x, p₂.coeff x = ∑ y ∈ d₂.coeff.support, d₂.coeff y * f₂ (y⁻¹ * x))
    (ha₁ : algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) p₁ =
      algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) d₁ * a)
    (ha₂ : algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) p₂ =
      algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) d₂ * a) : f₁ = f₂ := by
  obtain ⟨deg, hmul, hneg, hinf⟩ := exists_deg ht
  have hc₁ : conv d₁ f₁ = ⇑p₁.coeff := funext fun x => (hp₁ x).symm
  have hc₂ : conv d₂ f₂ = ⇑p₂.coeff := funext fun x => (hp₂ x).symm
  have hq : d₂ * p₁ = d₁ * p₂ := by
    apply IsFractionRing.injective (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H))
    rw [map_mul, map_mul, ha₁, ha₂]; ring
  have hess : ∀ f : H → ℚ, IsEssentiallyTPositive t (Function.support f) →
      ∃ m, ∀ x, f x ≠ 0 → m ≤ deg x := fun f hf => by
    obtain ⟨m, hm⟩ := bdd_of_finite (deg := deg) (S := Function.support f)
      (hf.subset fun x hx => ⟨hx.1, (hneg x).mpr hx.2⟩)
    exact ⟨m, fun x hx => hm x hx⟩
  obtain ⟨m₁, hm₁⟩ := hess f₁ e₁
  obtain ⟨m₂, hm₂⟩ := hess f₂ e₂
  have hb : ∃ m, ∀ x, (f₁ - f₂) x ≠ 0 → m ≤ deg x := ⟨min m₁ m₂, fun x hx => by
    by_cases h1 : f₁ x = 0
    · have : f₂ x ≠ 0 := fun h2 => hx (by simp [h1, h2])
      exact (min_le_right _ _).trans (hm₂ x this)
    · exact (min_le_left _ _).trans (hm₁ x h1)⟩
  have h1 : conv (d₁ * d₂) f₁ = ⇑(d₂ * p₁).coeff := by
    rw [mul_comm d₁ d₂, conv_mul, hc₁, conv_coeff]
  have h2 : conv (d₁ * d₂) f₂ = ⇑(d₁ * p₂).coeff := by rw [conv_mul, hc₂, conv_coeff]
  have hz : conv (d₁ * d₂) (f₁ - f₂) = 0 := by rw [conv_sub_right, h1, h2, hq, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_conv_eq_zero hmul hinf (mul_mem hd₁ hd₂) _ hb hz)

lemma epsilon_eq_of {α : Type*} [Nonempty α] {P : α → Prop} {f : α} (hf : P f)
    (h : ∀ g₁ g₂, P g₁ → P g₂ → g₁ = g₂) : Classical.epsilon P = f :=
  h _ _ (Classical.epsilon_spec ⟨f, hf⟩) hf

/-- Evaluation: any solution of the defining condition is the expansion. -/
theorem tExpansion_eq_of [Group.FG H] (ht : IsGeneratorModTorsion t) (a : subringQ H)
    (f : H → ℚ)
    (hf : IsEssentiallyTPositive t (Function.support f) ∧
      ∃ d ∈ Submonoid.closure
          {x : MonoidAlgebra ℚ H | ∃ g : H, ¬ IsOfFinOrder g ∧ x = single g 1 - 1},
        ∃ p : MonoidAlgebra ℚ H,
          (∀ x, p.coeff x = ∑ y ∈ d.coeff.support, d.coeff y * f (y⁻¹ * x)) ∧
          algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) p =
            algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) d * ↑a) :
    tExpansion t ht a = f := by
  unfold tExpansion
  exact epsilon_eq_of hf fun g₁ g₂ h₁ h₂ => by
    obtain ⟨e₁, d₁, hd₁, p₁, hp₁, ha₁⟩ := h₁
    obtain ⟨e₂, d₂, hd₂, p₂, hp₂, ha₂⟩ := h₂
    exact eq_of_isExpansion ht _ e₁ e₂ hd₁ hd₂ hp₁ hp₂ ha₁ ha₂

lemma solve_pos {deg : H → ℤ} (hmul : ∀ x y, deg (x * y) = deg x + deg y) {g : H}
    (hg : 0 < deg g) {q : H → ℚ} (hq : ∀ N : ℤ, {x | q x ≠ 0 ∧ deg x < N}.Finite) :
    ∃ f : H → ℚ, (∀ N : ℤ, {x | f x ≠ 0 ∧ deg x < N}.Finite) ∧
      ∀ x, f (g⁻¹ * x) - f x = q x := by
  obtain ⟨m, hm⟩ := bdd_of_finite (deg := deg) (S := {x | q x ≠ 0})
    ((hq 0).subset fun x hx => hx)
  have hvan : ∀ x (n : ℕ), (deg x - m).toNat < n → q (g⁻¹ ^ n * x) = 0 := by
    intro x n hn
    by_contra hne
    have h1 := hm _ hne
    rw [deg_pow_mul hmul, deg_inv hmul] at h1
    have h2 : (n : ℤ) ≤ (n : ℤ) * deg g := by nlinarith
    have h3 : deg x - m < n := by omega
    linarith
  have hsum : ∀ x (N : ℕ), (deg x - m).toNat + 1 ≤ N →
      ∑ n ∈ Finset.range N, q (g⁻¹ ^ n * x) =
        ∑ n ∈ Finset.range ((deg x - m).toNat + 1), q (g⁻¹ ^ n * x) := by
    intro x N hN
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr hN) fun n hn hn' => hvan x n ?_
    simp only [Finset.mem_range] at hn hn'
    omega
  refine ⟨fun x => -∑ n ∈ Finset.range ((deg x - m).toNat + 1), q (g⁻¹ ^ n * x), ?_, ?_⟩
  · intro N
    refine (((Set.finite_lt_nat (N - m).toNat).prod (hq N)).image
      (fun p : ℕ × H => g ^ p.1 * p.2)).subset ?_
    rintro x ⟨hx, hxN⟩
    have hx' : ∑ n ∈ Finset.range ((deg x - m).toNat + 1), q (g⁻¹ ^ n * x) ≠ 0 :=
      fun h => hx (by simp only [h, neg_zero])
    obtain ⟨n, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
    have h1 := hm _ hne
    have hd : deg (g⁻¹ ^ n * x) = n * (-deg g) + deg x := by
      rw [deg_pow_mul hmul, deg_inv hmul]
    have h2 : (n : ℤ) ≤ (n : ℤ) * deg g := by nlinarith
    refine ⟨(n, g⁻¹ ^ n * x), ⟨?_, hne, ?_⟩, ?_⟩
    · show n < (N - m).toNat
      have h5 : (n : ℤ) < N - m := by linarith
      omega
    · show deg (g⁻¹ ^ n * x) < N
      have h6 : (0 : ℤ) ≤ n := by positivity
      linarith
    · show g ^ n * (g⁻¹ ^ n * x) = x
      rw [inv_pow, mul_inv_cancel_left]
  · intro x
    have e1 := hsum (g⁻¹ * x) ((deg x - m).toNat + 1 + ((deg (g⁻¹ * x) - m).toNat + 1))
      (by omega)
    have e2 := hsum x ((deg x - m).toNat + 1 + ((deg (g⁻¹ * x) - m).toNat + 1) + 1) (by omega)
    simp only
    rw [← e1, ← e2, Finset.sum_range_succ']
    simp only [pow_succ, mul_assoc, pow_zero, one_mul]
    ring

lemma solve_gen {deg : H → ℤ} (hmul : ∀ x y, deg (x * y) = deg x + deg y) {g : H}
    (hg : deg g ≠ 0) {q : H → ℚ} (hq : ∀ N : ℤ, {x | q x ≠ 0 ∧ deg x < N}.Finite) :
    ∃ f : H → ℚ, (∀ N : ℤ, {x | f x ≠ 0 ∧ deg x < N}.Finite) ∧
      ∀ x, f (g⁻¹ * x) - f x = q x := by
  rcases lt_or_gt_of_ne hg with hlt | hgt
  · have hq' : ∀ N : ℤ, {y | (fun y => -q (g * y)) y ≠ 0 ∧ deg y < N}.Finite := by
      intro N
      refine ((hq (N + deg g)).image (fun x => g⁻¹ * x)).subset ?_
      rintro y ⟨hy, hyN⟩
      refine ⟨g * y, ⟨neg_ne_zero.mp hy, ?_⟩, inv_mul_cancel_left g y⟩
      show deg (g * y) < N + deg g
      rw [hmul]; linarith
    obtain ⟨f, hf, hfe⟩ := solve_pos hmul (g := g⁻¹) (by rw [deg_inv hmul]; linarith) hq'
    refine ⟨f, hf, fun x => ?_⟩
    have := hfe (g⁻¹ * x)
    simp only [inv_inv, mul_inv_cancel_left] at this
    linarith
  · exact solve_pos hmul hgt hq

theorem exists_solve {deg : H → ℤ} (hmul : ∀ x y, deg (x * y) = deg x + deg y)
    (hinf : ∀ g, ¬ IsOfFinOrder g → deg g ≠ 0) {d : MonoidAlgebra ℚ H} (hd : d ∈ denoms H) :
    ∀ q : H → ℚ, (∀ N : ℤ, {x | q x ≠ 0 ∧ deg x < N}.Finite) →
      ∃ f : H → ℚ, (∀ N : ℤ, {x | f x ≠ 0 ∧ deg x < N}.Finite) ∧ conv d f = q := by
  induction hd using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    intro q hq
    obtain ⟨f, hf, hfe⟩ := solve_gen hmul (hinf g hg) hq
    exact ⟨f, hf, funext fun x => by rw [conv_sub_one, hfe]⟩
  | one => intro q hq; exact ⟨q, hq, conv_one q⟩
  | mul x y _ _ ihx ihy =>
    intro q hq
    obtain ⟨f₁, hf₁, he₁⟩ := ihx q hq
    obtain ⟨f, hf, he⟩ := ihy f₁ hf₁
    exact ⟨f, hf, by rw [conv_mul, he, he₁]⟩

/-- The upper bound on `Q`: every `a ∈ Q` is `p / d` with `p ∈ ℚ[H]` and `d` a product of
elements `g - 1`, `g` of infinite order (the empty product allowed). -/
theorem exists_denom {a : FractionRing (MonoidAlgebra ℚ H)} (ha : a ∈ subringQ H) :
    ∃ d ∈ Submonoid.closure
        {x : MonoidAlgebra ℚ H | ∃ g : H, ¬ IsOfFinOrder g ∧ x = single g 1 - 1},
      ∃ p : MonoidAlgebra ℚ H,
      algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) p =
        algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) d * a := by
  induction ha using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨q, rfl⟩ | ⟨g, hg, hx⟩
    · exact ⟨1, one_mem _, q, by rw [map_one, one_mul]⟩
    · exact ⟨single g 1 - 1, Submonoid.subset_closure ⟨g, hg, rfl⟩, 1,
        by rw [map_one, mul_comm, hx]⟩
  | zero => exact ⟨1, one_mem _, 0, by rw [map_zero, mul_zero]⟩
  | one => exact ⟨1, one_mem _, 1, by rw [map_one, one_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, p₁, h₁⟩ := hx
    obtain ⟨d₂, hd₂, p₂, h₂⟩ := hy
    exact ⟨d₁ * d₂, mul_mem hd₁ hd₂, d₂ * p₁ + d₁ * p₂, by
      simp only [map_add, map_mul, h₁, h₂]; ring⟩
  | neg x _ hx =>
    obtain ⟨d, hd, p, h⟩ := hx
    exact ⟨d, hd, -p, by rw [map_neg, h, mul_neg]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, p₁, h₁⟩ := hx
    obtain ⟨d₂, hd₂, p₂, h₂⟩ := hy
    exact ⟨d₁ * d₂, mul_mem hd₁ hd₂, p₁ * p₂, by simp only [map_mul, h₁, h₂]; ring⟩

/-- L1 (the guard of the `Classical.epsilon` in `tExpansion`): for every `a ∈ Q` an essentially
t-positive `f` satisfying the denominator condition exists and is unique. -/
theorem tExpansion_existsUnique [Group.FG H] (t : H) (ht : IsGeneratorModTorsion t)
    (a : subringQ H) :
    ∃! f : H → ℚ, IsEssentiallyTPositive t (Function.support f) ∧
      ∃ d ∈ Submonoid.closure
          {x : MonoidAlgebra ℚ H | ∃ g : H, ¬ IsOfFinOrder g ∧ x = single g 1 - 1},
        ∃ p : MonoidAlgebra ℚ H,
          (∀ x, p.coeff x = ∑ y ∈ d.coeff.support, d.coeff y * f (y⁻¹ * x)) ∧
          algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) p =
            algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) d * ↑a := by
  obtain ⟨deg, hmul, hneg, hinf⟩ := exists_deg ht
  obtain ⟨d, hd, p, hp⟩ := exists_denom a.2
  have hsb : ∀ N : ℤ, {x | p.coeff x ≠ 0 ∧ deg x < N}.Finite := fun N =>
    p.coeff.support.finite_toSet.subset fun x hx => Finsupp.mem_support_iff.mpr hx.1
  obtain ⟨f, hf, hcf⟩ := exists_solve hmul hinf hd _ hsb
  have hess : IsEssentiallyTPositive t (Function.support f) :=
    (hf 0).subset fun x hx => ⟨hx.1, (hneg x).mp hx.2⟩
  have hpf : ∀ x, p.coeff x = ∑ y ∈ d.coeff.support, d.coeff y * f (y⁻¹ * x) :=
    fun x => (congrFun hcf x).symm
  refine ⟨f, ⟨hess, d, hd, p, hpf, hp⟩, fun f' hf' => ?_⟩
  obtain ⟨e', d', hd', p', hp', ha'⟩ := hf'
  exact eq_of_isExpansion ht _ e' hess hd' hd hp' hpf ha' hp

/-- L2: the expansion of every `a ∈ Q` is essentially t-positive. -/
theorem tExpansion_isEssentiallyTPositive [Group.FG H] (t : H) (ht : IsGeneratorModTorsion t)
    (a : subringQ H) : IsEssentiallyTPositive t (Function.support (tExpansion t ht a)) :=
  (Classical.epsilon_spec (tExpansion_existsUnique t ht a).exists).1

/-- L3: if `t` is a generator modulo torsion, so is `t⁻¹`. -/
theorem isGeneratorModTorsion_inv (ht : IsGeneratorModTorsion t) :
    IsGeneratorModTorsion t⁻¹ := by
  refine ⟨fun h => ht.1 (isOfFinOrder_inv_iff.mp h), fun g => ?_⟩
  obtain ⟨K, hK⟩ := ht.2 g
  exact ⟨-K, by rwa [inv_zpow', neg_neg]⟩

theorem single_sub_one_mem_nonZeroDivisors {g : H} (hg : ¬ IsOfFinOrder g) :
    (single g (1 : ℚ) - 1 : MonoidAlgebra ℚ H) ∈ nonZeroDivisors (MonoidAlgebra ℚ H) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  have hc : conv (single g 1 - 1) ⇑x.coeff = 0 := by
    rw [conv_coeff, mul_comm, hx]
    rfl
  have hper : ∀ y, x.coeff (g⁻¹ * y) = x.coeff y := fun y => by
    have := congrFun hc y; rw [conv_sub_one, Pi.zero_apply] at this; linarith
  by_contra hx0
  obtain ⟨y, hy⟩ : ∃ y, x.coeff y ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hx0 (coeff_injective (Finsupp.ext fun y => by rw [h y]; rfl))
  have hinj : Function.Injective fun n : ℕ => g⁻¹ ^ n * y :=
    (mul_left_injective y).comp
      (injective_pow_iff_not_isOfFinOrder.mpr fun h => hg (isOfFinOrder_inv_iff.mp h))
  have hfin : (Set.range fun n : ℕ => g⁻¹ ^ n * y).Finite := by
    refine x.coeff.support.finite_toSet.subset ?_
    rintro _ ⟨n, rfl⟩
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    rw [periodic_pow hper]; exact hy
  exact Set.infinite_range_of_injective hinj hfin

/-- The inverse of `g - 1` in `Q(H)` (test object). -/
noncomputable def invSub (g : H) (hg : ¬ IsOfFinOrder g) : FractionRing (MonoidAlgebra ℚ H) :=
  IsLocalization.mk' _ (1 : MonoidAlgebra ℚ H)
    (⟨single g 1 - 1, single_sub_one_mem_nonZeroDivisors hg⟩ : nonZeroDivisors _)

lemma invSub_mul {g : H} (hg : ¬ IsOfFinOrder g) :
    invSub g hg * algebraMap (MonoidAlgebra ℚ H) _ (single g 1 - 1) = 1 :=
  (IsLocalization.mk'_spec _ _ _).trans (map_one _)

lemma invSub_mem {g : H} (hg : ¬ IsOfFinOrder g) : invSub g hg ∈ subringQ H :=
  Subring.subset_closure (Or.inr ⟨g, hg, invSub_mul hg⟩)

/-- `(g - 1)⁻¹` as an element of `Q` (test object). -/
noncomputable def invSubQ (g : H) (hg : ¬ IsOfFinOrder g) : subringQ H :=
  ⟨invSub g hg, invSub_mem hg⟩

/-- The image of `p ∈ ℚ[H]` as an element of `Q` (test object). -/
noncomputable def polyQ (p : MonoidAlgebra ℚ H) : subringQ H :=
  ⟨algebraMap _ _ p, Subring.subset_closure (Or.inl ⟨p, rfl⟩)⟩

/-- (Printed p. 24 for `h - 1 ∈ ℤ[H]`; here over `ℚ[H]`.) For `g` of infinite order the
image of `g - 1` is a unit of `Q(H)` and its inverse lies in `Q`. -/
theorem single_sub_one_isUnit_inv_mem_T10 [Group.FG H] {g : H} (hg : ¬ IsOfFinOrder g) :
    IsUnit (algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) (single g 1 - 1)) ∧
      ∃ x ∈ subringQ H, x * algebraMap (MonoidAlgebra ℚ H) _ (single g 1 - 1) = 1 :=
  ⟨IsLocalization.map_units _
      (⟨_, single_sub_one_mem_nonZeroDivisors hg⟩ : nonZeroDivisors (MonoidAlgebra ℚ H)),
    invSub g hg, invSub_mem hg, invSub_mul hg⟩

lemma invSubQ_spec {g : H} (hg : ¬ IsOfFinOrder g) :
    algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) 1 =
      algebraMap (MonoidAlgebra ℚ H) _ (single g 1 - 1) * ↑(invSubQ g hg) := by
  rw [map_one, mul_comm]; exact (invSub_mul hg).symm

lemma spec_sq (p : MonoidAlgebra ℚ H) {g : H} (hg : ¬ IsOfFinOrder g) :
    algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) p =
      algebraMap (MonoidAlgebra ℚ H) _ ((single g 1 - 1) * (single g 1 - 1)) *
        ↑(polyQ p * (invSubQ g hg * invSubQ g hg)) := by
  have h := invSub_mul hg
  simp only [Subring.coe_mul, map_mul]
  show _ = _ * _ * (algebraMap _ _ p * (invSub g hg * invSub g hg))
  calc algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) p
      = algebraMap _ _ p * ((invSub g hg *
          algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) (single g 1 - 1)) *
          (invSub g hg *
          algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) (single g 1 - 1))) := by
        rw [h, mul_one, mul_one]
    _ = _ := by ring

/-- The printed finite case: the expansion of the image of `p ∈ ℚ[H]` is `p`. -/
theorem tExpansion_polyQ [Group.FG H] (ht : IsGeneratorModTorsion t) (p : MonoidAlgebra ℚ H) :
    tExpansion t ht (polyQ p) = ⇑p.coeff :=
  tExpansion_eq_of ht _ _ ⟨p.coeff.support.finite_toSet.subset fun x hx =>
      Finsupp.mem_support_iff.mpr hx.1, 1, one_mem _, p,
    fun x => (congrFun (conv_one (⇑p.coeff)) x).symm, by rw [map_one, one_mul]; rfl⟩

lemma expansion_mul {d : MonoidAlgebra ℚ H} {f : H → ℚ} (hf : conv d f = ⇑(1 : MonoidAlgebra ℚ H).coeff)
    (p : MonoidAlgebra ℚ H) : conv d (conv p f) = ⇑p.coeff := by
  rw [← conv_mul, mul_comm, conv_mul, hf, conv_coeff, mul_one]

open Classical in
/-- The series `-1 - g - g² - …` as a function on `H` (test object). -/
noncomputable def geomPos (g : H) (x : H) : ℚ := if ∃ k : ℕ, x = g ^ k then -1 else 0

open Classical in
/-- The series `g⁻¹ + g⁻² + …` as a function on `H` (test object). -/
noncomputable def geomNeg (g : H) (x : H) : ℚ := if ∃ k : ℕ, x = g⁻¹ ^ (k + 1) then 1 else 0

lemma pow_succ_ne_one {u : H} (hu : ¬ IsOfFinOrder u) (k : ℕ) : u ^ (k + 1) ≠ 1 :=
  fun h => hu (isOfFinOrder_iff_pow_eq_one.mpr ⟨k + 1, k.succ_pos, h⟩)

lemma exists_pow_iff (u x : H) :
    (∃ k : ℕ, x = u ^ k) ↔ x = 1 ∨ ∃ k : ℕ, x = u ^ (k + 1) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => left; rw [hk, pow_zero]
    | succ k => right; exact ⟨k, hk⟩
  · rintro (h | ⟨k, hk⟩)
    · exact ⟨0, by rw [h, pow_zero]⟩
    · exact ⟨k + 1, hk⟩

lemma conv_geomPos {g : H} (hg : ¬ IsOfFinOrder g) :
    conv (single g 1 - 1) (geomPos g) = ⇑(1 : MonoidAlgebra ℚ H).coeff := by
  classical
  funext x
  rw [conv_sub_one, one_def, coeff_single, Finsupp.single_apply]
  have e1 : (∃ k : ℕ, g⁻¹ * x = g ^ k) ↔ ∃ k : ℕ, x = g ^ (k + 1) :=
    ⟨fun ⟨k, hk⟩ => ⟨k, by rw [pow_succ', ← hk, mul_inv_cancel_left]⟩,
      fun ⟨k, hk⟩ => ⟨k, by rw [hk, pow_succ', inv_mul_cancel_left]⟩⟩
  have e2 := exists_pow_iff g x
  simp only [geomPos]
  by_cases h1 : x = 1
  · have h0 : ¬ ∃ k : ℕ, x = g ^ (k + 1) := fun ⟨k, hk⟩ => pow_succ_ne_one hg k (h1 ▸ hk).symm
    rw [if_neg (mt e1.mp h0), if_pos (e2.mpr (Or.inl h1)), if_pos h1.symm]; norm_num
  · by_cases h2 : ∃ k : ℕ, x = g ^ (k + 1)
    · rw [if_pos (e1.mpr h2), if_pos (e2.mpr (Or.inr h2)), if_neg (Ne.symm h1)]; norm_num
    · rw [if_neg (mt e1.mp h2), if_neg fun h => (e2.mp h).elim h1 h2, if_neg (Ne.symm h1)]
      norm_num

lemma conv_geomNeg {g : H} (hg : ¬ IsOfFinOrder g) :
    conv (single g 1 - 1) (geomNeg g) = ⇑(1 : MonoidAlgebra ℚ H).coeff := by
  classical
  funext x
  rw [conv_sub_one, one_def, coeff_single, Finsupp.single_apply]
  have hg' : ¬ IsOfFinOrder g⁻¹ := fun h => hg (isOfFinOrder_inv_iff.mp h)
  have e1 : (∃ k : ℕ, g⁻¹ * x = g⁻¹ ^ (k + 1)) ↔ ∃ k : ℕ, x = g⁻¹ ^ k :=
    ⟨fun ⟨k, hk⟩ => ⟨k, mul_left_cancel (hk.trans (pow_succ' _ _))⟩,
      fun ⟨k, hk⟩ => ⟨k, by rw [hk, pow_succ']⟩⟩
  have e2 := exists_pow_iff g⁻¹ x
  simp only [geomNeg]
  by_cases h1 : x = 1
  · have h0 : ¬ ∃ k : ℕ, x = g⁻¹ ^ (k + 1) :=
      fun ⟨k, hk⟩ => pow_succ_ne_one hg' k (h1 ▸ hk).symm
    rw [if_pos (e1.mpr (e2.mpr (Or.inl h1))), if_neg h0, if_pos h1.symm]; norm_num
  · by_cases h2 : ∃ k : ℕ, x = g⁻¹ ^ (k + 1)
    · rw [if_pos (e1.mpr (e2.mpr (Or.inr h2))), if_pos h2, if_neg (Ne.symm h1)]; norm_num
    · rw [if_neg fun h => (e2.mp (e1.mp h)).elim h1 h2, if_neg h2, if_neg (Ne.symm h1)]
      norm_num

end General

/-- On `ℤ` with `t = ofAdd 1` (p. 40): for `a = (t - 1)⁻¹`, given as `a · (t - 1) = 1` in
`Q(H)`, the t-expansion of `a` is `-1 - t - t² - …`, with coefficient `-1` at every `tⁿ`,
`n ≥ 0`, and `0` elsewhere (the t⁻¹-expansion `t⁻¹ + t⁻² + …` has `0` at `1`). -/
theorem tExpansion_ofAdd_one_of_mul_single_sub_one
    (ht : IsGeneratorModTorsion (Multiplicative.ofAdd (1 : ℤ)))
    (a : subringQ (Multiplicative ℤ))
    (ha : (a : FractionRing (MonoidAlgebra ℚ (Multiplicative ℤ))) *
      algebraMap (MonoidAlgebra ℚ (Multiplicative ℤ))
        (FractionRing (MonoidAlgebra ℚ (Multiplicative ℤ)))
        (single (Multiplicative.ofAdd (1 : ℤ)) 1 - 1) = 1) :
    tExpansion (Multiplicative.ofAdd (1 : ℤ)) ht a =
      fun x => if 0 ≤ Multiplicative.toAdd x then (-1 : ℚ) else 0 := by
  have hdeg : ∀ (x : Multiplicative ℤ) (K : ℤ),
      IsOfFinOrder (x * Multiplicative.ofAdd (1 : ℤ) ^ (-K)) → Multiplicative.toAdd x = K := by
    intro x K hK
    have h0 : IsOfFinOrder (x * Multiplicative.ofAdd (1 : ℤ) ^ (-Multiplicative.toAdd x)) := by
      have e : x * Multiplicative.ofAdd (1 : ℤ) ^ (-Multiplicative.toAdd x) = 1 := by
        apply Multiplicative.toAdd.injective
        simp [_root_.toAdd_zpow]
      rw [e]; exact IsOfFinOrder.one
    exact deg_unique ht.1 h0 hK
  refine tExpansion_eq_of ht a _ ⟨?_, _, Submonoid.subset_closure ⟨_, ht.1, rfl⟩, 1,
    fun x => ?_, by rw [map_one, mul_comm]; exact ha.symm⟩
  · refine Set.finite_empty.subset ?_
    rintro x ⟨hx, K, hK, hfo⟩
    have := hdeg x K hfo
    exact hx (if_neg (by omega))
  · show _ = conv (single (Multiplicative.ofAdd (1 : ℤ)) 1 - 1)
      (fun x => if 0 ≤ Multiplicative.toAdd x then (-1 : ℚ) else 0) x
    rw [conv_sub_one, one_def, coeff_single, Finsupp.single_apply]
    have e1 : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ))⁻¹ * x) =
        Multiplicative.toAdd x - 1 := by
      rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]; ring
    have e2 : (1 = x) ↔ Multiplicative.toAdd x = 0 :=
      ⟨fun h => h ▸ toAdd_one,
        fun h => (Multiplicative.toAdd.injective (h.trans toAdd_one.symm)).symm⟩
    rw [e1]
    by_cases h : Multiplicative.toAdd x = 0
    · rw [if_pos (e2.mpr h), h]; norm_num
    · rw [if_neg (mt e2.mp h)]
      split_ifs <;> first | omega | norm_num

/-- On `ℤ × ℤ/2` with `t = (1, 0)` and `s = (0, 1)`: the t-expansions of `0` and of `1 + s`
differ (`0` and `1` at `1`). With a torsion `s` allowed in the denominators, `s - 1` kills
`1 + s` and the two defining conditions coincide. -/
theorem tExpansion_zero_ne_tExpansion_one_add_single_torsion
    (ht : IsGeneratorModTorsion (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2)))
    (a b : subringQ (Multiplicative (ℤ × ZMod 2)))
    (ha : (a : FractionRing (MonoidAlgebra ℚ (Multiplicative (ℤ × ZMod 2)))) = 0)
    (hb : (b : FractionRing (MonoidAlgebra ℚ (Multiplicative (ℤ × ZMod 2)))) =
      algebraMap (MonoidAlgebra ℚ (Multiplicative (ℤ × ZMod 2)))
        (FractionRing (MonoidAlgebra ℚ (Multiplicative (ℤ × ZMod 2))))
        (single 1 1 + single (Multiplicative.ofAdd ((0, 1) : ℤ × ZMod 2)) 1)) :
    tExpansion (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2)) ht a ≠
      tExpansion (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2)) ht b := by
  obtain rfl : a = polyQ 0 := Subtype.ext (by rw [ha]; exact (map_zero _).symm)
  obtain rfl : b = polyQ _ := Subtype.ext hb
  rw [tExpansion_polyQ, tExpansion_polyQ]
  intro h
  have h1 := congrFun h 1
  have hs : (Multiplicative.ofAdd ((0, 1) : ℤ × ZMod 2)) ≠ 1 := by decide
  simp [coeff_add, coeff_single, hs] at h1

/-- `H₀ = ℤ/2`, written multiplicatively. -/
abbrev H₀ := Multiplicative (ZMod 2)
/-- `H₁ = ℤ`, written multiplicatively. -/
abbrev H₁ := Multiplicative ℤ
/-- `H₂ = ℤ × ℤ/2`, written multiplicatively: rank one with torsion. -/
abbrev H₂ := Multiplicative (ℤ × ZMod 2)

/-- `t = ofAdd 1` in `H₁`. -/
def t₁ : H₁ := ofAdd 1
/-- `t = ofAdd (1, 0)` in `H₂`. -/
def t₂ : H₂ := ofAdd ((1, 0) : ℤ × ZMod 2)
/-- `s = ofAdd (0, 1)` in `H₂`, the torsion element. -/
def s₂ : H₂ := ofAdd ((0, 1) : ℤ × ZMod 2)

instance instFGH₁ : Group.FG H₁ := inferInstance
instance instFGH₂ : Group.FG H₂ := inferInstance

/-- Every element of `ℤ/2` is its own negative (cited by `isOfFinOrder_H₂` and
`isGeneratorModTorsion_P2`). -/
lemma zmod2_add_self : ∀ e : ZMod 2, e + e = 0 := by decide

lemma isOfFinOrder_H₂ (x : H₂) : IsOfFinOrder x ↔ (toAdd x).1 = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have h1 : (n : ℤ) * (toAdd x).1 = 0 := by
      have := congrArg (fun y : H₂ => (toAdd y).1) hx
      simpa [toAdd_pow, nsmul_eq_mul] using this
    rcases mul_eq_zero.mp h1 with h | h
    · omega
    · exact h
  · intro h
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, two_nsmul]
    exact Prod.ext (by simp [h]) (zmod2_add_self _)

lemma isOfFinOrder_mul_zpow_H₂ (x u : H₂) (K : ℤ) :
    IsOfFinOrder (x * u ^ (-K)) ↔ (toAdd x).1 = K * (toAdd u).1 := by
  rw [isOfFinOrder_H₂, toAdd_mul, toAdd_zpow, Prod.fst_add, Prod.smul_fst, smul_eq_mul, neg_mul]
  constructor <;> intro h <;> linarith

lemma isTNegative_H₂ {u : H₂} (hu : (toAdd u).1 = 1) (x : H₂) :
    IsTNegative u x ↔ (toAdd x).1 < 0 := by
  simp only [IsTNegative, isOfFinOrder_mul_zpow_H₂, hu, mul_one]
  exact ⟨fun ⟨K, hK, h⟩ => h ▸ hK, fun h => ⟨_, h, rfl⟩⟩

lemma isTPositive_H₂ {u : H₂} (hu : (toAdd u).1 = 1) (x : H₂) :
    IsTPositive u x ↔ 0 < (toAdd x).1 := by
  simp only [IsTPositive, isOfFinOrder_mul_zpow_H₂, hu, mul_one]
  exact ⟨fun ⟨K, hK, h⟩ => h ▸ hK, fun h => ⟨_, h, rfl⟩⟩

lemma isTNegative_H₂_neg {u : H₂} (hu : (toAdd u).1 = -1) (x : H₂) :
    IsTNegative u x ↔ 0 < (toAdd x).1 := by
  simp only [IsTNegative, isOfFinOrder_mul_zpow_H₂, hu]
  constructor
  · rintro ⟨K, hK, h⟩; omega
  · intro h; exact ⟨-(toAdd x).1, by omega, by omega⟩

lemma isGen_H₂ {u : H₂} (hu : (toAdd u).1 = 1) : IsGeneratorModTorsion u :=
  ⟨by rw [isOfFinOrder_H₂, hu]; exact one_ne_zero,
    fun g => ⟨(toAdd g).1, by rw [isOfFinOrder_mul_zpow_H₂, hu, mul_one]⟩⟩

lemma fst_t₂ : (toAdd t₂).1 = 1 := rfl
lemma fst_ts : (toAdd (t₂ * s₂)).1 = 1 := by simp [t₂, s₂]
lemma fst_tinv_s : (toAdd (t₂⁻¹ * s₂)).1 = -1 := by simp [t₂, s₂]
lemma fst_t₂inv : (toAdd t₂⁻¹).1 = -1 := by simp [t₂]

lemma s₂_ne_one : s₂ ≠ 1 := by simp [s₂]; decide

lemma ht₂ : IsGeneratorModTorsion t₂ := isGen_H₂ fst_t₂
lemma hts : IsGeneratorModTorsion (t₂ * s₂) := isGen_H₂ fst_ts

lemma notFin_of_fst {x : H₂} (h : (toAdd x).1 ≠ 0) : ¬ IsOfFinOrder x := by
  rw [isOfFinOrder_H₂]; exact h

lemma fst_toAdd_pow (x : H₂) (k : ℕ) : (toAdd (x ^ k)).1 = k * (toAdd x).1 := by
  rw [toAdd_pow, Prod.smul_fst, nsmul_eq_mul]

lemma isOfFinOrder_H₁ (x : H₁) : IsOfFinOrder x ↔ toAdd x = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have h1 := congrArg toAdd hx
    rw [_root_.toAdd_pow, toAdd_one, nsmul_eq_mul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · omega
    · exact h
  · intro h
    have : x = 1 := Multiplicative.toAdd.injective (by rw [h, toAdd_one])
    rw [this]; exact IsOfFinOrder.one

lemma toAdd_t₁_zpow (k : ℤ) : toAdd (t₁ ^ k) = k := by
  rw [_root_.toAdd_zpow]; simp [t₁]

lemma isOfFinOrder_mul_zpow_H₁ (x : H₁) (K : ℤ) :
    IsOfFinOrder (x * t₁ ^ (-K)) ↔ toAdd x = K := by
  rw [isOfFinOrder_H₁, toAdd_mul, toAdd_t₁_zpow]
  constructor <;> intro h <;> omega

lemma isTNegative_H₁ (x : H₁) : IsTNegative t₁ x ↔ toAdd x < 0 := by
  simp only [IsTNegative, isOfFinOrder_mul_zpow_H₁]
  exact ⟨fun ⟨K, hK, h⟩ => h ▸ hK, fun h => ⟨_, h, rfl⟩⟩

/-- P1 (p. 40): on `H₂`, `t s` is t-positive, `t⁻¹ s` is t-negative, `s` is neither. -/
theorem tPositive_tNegative_P1 :
    IsTPositive t₂ (t₂ * s₂) ∧ IsTNegative t₂ (t₂⁻¹ * s₂) ∧
      ¬ IsTPositive t₂ s₂ ∧ ¬ IsTNegative t₂ s₂ := by
  rw [isTPositive_H₂ fst_t₂, isTNegative_H₂ fst_t₂, isTPositive_H₂ fst_t₂,
    isTNegative_H₂ fst_t₂, fst_ts, fst_tinv_s]
  simp [s₂]

/-- P2: `t` is a generator modulo torsion on `H₁` and `H₂`; `t²` is not on `H₁`; `s` is not on
`H₂`; `ofAdd 1` is not on the finite `H₀`. -/
theorem isGeneratorModTorsion_P2 :
    IsGeneratorModTorsion t₁ ∧ IsGeneratorModTorsion t₂ ∧ ¬ IsGeneratorModTorsion (t₁ ^ 2) ∧
      ¬ IsGeneratorModTorsion s₂ ∧ ¬ IsGeneratorModTorsion (ofAdd 1 : H₀) := by
  have h0 : IsOfFinOrder (ofAdd 1 : H₀) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, two_nsmul, toAdd_ofAdd]; exact zmod2_add_self 1
  refine ⟨⟨by rw [isOfFinOrder_H₁]; exact one_ne_zero, fun g => ⟨toAdd g, by
      rw [isOfFinOrder_mul_zpow_H₁]⟩⟩, ht₂, ?_, fun h => h.1 ((isOfFinOrder_H₂ s₂).mpr rfl),
    fun h => h.1 h0⟩
  rintro ⟨-, h⟩
  obtain ⟨K, hK⟩ := h t₁
  rw [isOfFinOrder_H₁, toAdd_mul, ← zpow_natCast, ← zpow_mul, toAdd_t₁_zpow] at hK
  have : toAdd t₁ = 1 := rfl
  omega

/-- P3: on `H₁`, `{tⁿ | n ≥ 0}` is essentially t-positive and `{t⁻ⁿ | n ≥ 1}` is not. -/
theorem isEssentiallyTPositive_P3 :
    IsEssentiallyTPositive t₁ (Set.range fun n : ℕ => t₁ ^ n) ∧
      ¬ IsEssentiallyTPositive t₁ (Set.range fun n : ℕ => t₁ ^ (-((n : ℤ) + 1))) := by
  constructor
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨⟨n, rfl⟩, hneg⟩
    have := (isTNegative_H₁ (t₁ ^ n)).mp hneg
    rw [← zpow_natCast, toAdd_t₁_zpow] at this
    omega
  · intro h
    have hinj : Function.Injective fun n : ℕ => t₁ ^ (-((n : ℤ) + 1)) := by
      intro m n hmn
      have := congrArg toAdd hmn
      simp only [toAdd_t₁_zpow] at this
      omega
    refine Set.infinite_range_of_injective hinj (h.subset ?_)
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨n, rfl⟩, (isTNegative_H₁ _).mpr ?_⟩
    rw [toAdd_t₁_zpow]
    omega

/-- A function on `H₂` supported on the powers `tⁿ = ofAdd (n, 0)` of `t`, with coefficient
`φ n` at `tⁿ`. -/
def liftZPow (φ : ℤ → ℚ) (x : H₂) : ℚ := if (toAdd x).2 = 0 then φ (toAdd x).1 else 0

lemma liftZPow_translate (φ : ℤ → ℚ) (k : ℤ) (x : H₂) :
    liftZPow φ ((ofAdd ((k, 0) : ℤ × ZMod 2))⁻¹ * x) = liftZPow (fun n => φ (n - k)) x := by
  simp only [liftZPow, toAdd_mul, toAdd_inv, toAdd_ofAdd, neg_add_eq_sub, Prod.fst_sub,
    Prod.snd_sub, sub_zero]

lemma t₂_zpow (k : ℤ) : t₂ ^ k = ofAdd ((k, 0) : ℤ × ZMod 2) := by
  apply Multiplicative.toAdd.injective; simp [t₂]

lemma conv_lift_t (φ : ℤ → ℚ) :
    conv (single t₂ 1 - 1) (liftZPow φ) = liftZPow (fun n => φ (n - 1) - φ n) := by
  funext x
  rw [conv_sub_one, show t₂ = ofAdd ((1, 0) : ℤ × ZMod 2) from rfl, liftZPow_translate]
  simp only [liftZPow]; split_ifs <;> simp

lemma conv_poly3 (φ : ℤ → ℚ) (a b c : ℤ) :
    conv (single (t₂ ^ a) 1 - single (t₂ ^ b) 1 + single (t₂ ^ c) 1) (liftZPow φ) =
      liftZPow (fun n => φ (n - a) - φ (n - b) + φ (n - c)) := by
  funext x
  rw [conv_add_left, conv_sub_left]
  simp only [Pi.add_apply, Pi.sub_apply, conv_single, one_mul, t₂_zpow, liftZPow_translate]
  simp only [liftZPow]; split_ifs <;> simp

lemma liftZPow_delta :
    liftZPow (fun n => if n = 0 then 1 else 0) = ⇑(1 : MonoidAlgebra ℚ H₂).coeff := by
  funext x
  rw [one_def, coeff_single, Finsupp.single_apply]
  have : ((1 : H₂) = x) ↔ (toAdd x).2 = 0 ∧ (toAdd x).1 = 0 := by
    rw [eq_comm, ← Multiplicative.toAdd.injective.eq_iff, toAdd_one, Prod.ext_iff]
    simp [and_comm]
  simp only [liftZPow]
  by_cases h1 : (toAdd x).2 = 0 <;> by_cases h2 : (toAdd x).1 = 0 <;> simp [this, h1, h2]

lemma liftZPow_one (φ : ℤ → ℚ) : liftZPow φ 1 = φ 0 := by simp [liftZPow]
lemma liftZPow_s (φ : ℤ → ℚ) : liftZPow φ s₂ = 0 := if_neg (by decide)

/-- Coefficients of the t-expansion of `(t - 1)⁻²`: `n + 1` at `tⁿ`, `n ≥ 0`. -/
def φE (n : ℤ) : ℚ := if 0 ≤ n then (n : ℚ) + 1 else 0
/-- Coefficients of the t-expansion of `(t - 1)⁻¹`: `-1` at `tⁿ`, `n ≥ 0`. -/
def φG (n : ℤ) : ℚ := if 0 ≤ n then -1 else 0
/-- Coefficients of the t⁻¹-expansion of `(t - 1)⁻²`: `-n - 1` at `tⁿ`, `n < 0`. -/
def φE' (n : ℤ) : ℚ := if n < 0 then -(n : ℚ) - 1 else 0
/-- Coefficients of the t⁻¹-expansion of `(t - 1)⁻¹`: `1` at `tⁿ`, `n < 0`. -/
def φG' (n : ℤ) : ℚ := if n < 0 then 1 else 0

lemma diff_E : (fun n => φE (n - 1) - φE n) = φG := by
  funext n
  rcases lt_trichotomy n 0 with h | rfl | h
  · have h1 : ¬ (0 ≤ n - 1) := by omega
    have h2 : ¬ (0 ≤ n) := by omega
    simp only [φE, φG, if_neg h1, if_neg h2]; norm_num
  · norm_num [φE, φG]
  · have h1 : 0 ≤ n - 1 := by omega
    simp only [φE, φG, if_pos h1, if_pos h.le]; push_cast; ring

lemma diff_G : (fun n => φG (n - 1) - φG n) = fun n => if n = 0 then 1 else 0 := by
  funext n
  rcases lt_trichotomy n 0 with h | rfl | h
  · have h1 : ¬ (0 ≤ n - 1) := by omega
    have h2 : ¬ (0 ≤ n) := by omega
    simp only [φG, if_neg h1, if_neg h2, if_neg h.ne]; norm_num
  · norm_num [φG]
  · have h1 : 0 ≤ n - 1 := by omega
    simp only [φG, if_pos h1, if_pos h.le, if_neg h.ne']; norm_num

lemma diff_E' : (fun n => φE' (n - 1) - φE' n) = φG' := by
  funext n
  rcases lt_trichotomy n 0 with h | rfl | h
  · have h1 : n - 1 < 0 := by omega
    simp only [φE', φG', if_pos h1, if_pos h]; push_cast; ring
  · norm_num [φE', φG']
  · have h1 : ¬ (n - 1 < 0) := by omega
    have h2 : ¬ (n < 0) := by omega
    simp only [φE', φG', if_neg h1, if_neg h2]; norm_num

lemma diff_G' : (fun n => φG' (n - 1) - φG' n) = fun n => if n = 0 then 1 else 0 := by
  funext n
  rcases lt_trichotomy n 0 with h | rfl | h
  · have h1 : n - 1 < 0 := by omega
    simp only [φG', if_pos h1, if_pos h, if_neg h.ne]; norm_num
  · norm_num [φG']
  · have h1 : ¬ (n - 1 < 0) := by omega
    have h2 : ¬ (n < 0) := by omega
    simp only [φG', if_neg h1, if_neg h2, if_neg h.ne']; norm_num

lemma conv_E : conv ((single t₂ 1 - 1) * (single t₂ 1 - 1)) (liftZPow φE) =
    ⇑(1 : MonoidAlgebra ℚ H₂).coeff := by
  rw [conv_mul, conv_lift_t, diff_E, conv_lift_t, diff_G, liftZPow_delta]

lemma conv_E' : conv ((single t₂ 1 - 1) * (single t₂ 1 - 1)) (liftZPow φE') =
    ⇑(1 : MonoidAlgebra ℚ H₂).coeff := by
  rw [conv_mul, conv_lift_t, diff_E', conv_lift_t, diff_G', liftZPow_delta]

lemma conv_G : conv (single t₂ 1 - 1) (liftZPow φG) = ⇑(1 : MonoidAlgebra ℚ H₂).coeff := by
  rw [conv_lift_t, diff_G, liftZPow_delta]

/-- Essential t-positivity of `liftZPow φ` when `φ` is bounded below on its support. -/
lemma ess_lift_pos {u : H₂} (hu : (toAdd u).1 = 1) {φ : ℤ → ℚ} (B : ℤ)
    (hφ : ∀ n, φ n ≠ 0 → B ≤ n) : IsEssentiallyTPositive u (Function.support (liftZPow φ)) := by
  refine (((Finset.Ico B 0).finite_toSet).image
    fun n : ℤ => (ofAdd ((n, 0) : ℤ × ZMod 2) : H₂)).subset ?_
  rintro x ⟨hx, hneg⟩
  have hneg' := (isTNegative_H₂ hu x).mp hneg
  simp only [Function.mem_support, liftZPow] at hx
  by_cases he : (toAdd x).2 = 0
  · rw [if_pos he] at hx
    refine ⟨(toAdd x).1, ?_, ?_⟩
    · simp only [Finset.coe_Ico, Set.mem_Ico]; exact ⟨hφ _ hx, hneg'⟩
    · apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd]; exact Prod.ext rfl he.symm
  · rw [if_neg he] at hx; exact absurd rfl hx

/-- Essential t⁻¹-positivity of `liftZPow φ` when `φ` is bounded above on its support. -/
lemma ess_lift_neg {u : H₂} (hu : (toAdd u).1 = -1) {φ : ℤ → ℚ} (B : ℤ)
    (hφ : ∀ n, φ n ≠ 0 → n ≤ B) : IsEssentiallyTPositive u (Function.support (liftZPow φ)) := by
  refine (((Finset.Ioc 0 B).finite_toSet).image
    fun n : ℤ => (ofAdd ((n, 0) : ℤ × ZMod 2) : H₂)).subset ?_
  rintro x ⟨hx, hneg⟩
  have hneg' := (isTNegative_H₂_neg hu x).mp hneg
  simp only [Function.mem_support, liftZPow] at hx
  by_cases he : (toAdd x).2 = 0
  · rw [if_pos he] at hx
    refine ⟨(toAdd x).1, ?_, ?_⟩
    · simp only [Finset.coe_Ioc, Set.mem_Ioc]; exact ⟨hneg', hφ _ hx⟩
    · apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd]; exact Prod.ext rfl he.symm
  · rw [if_neg he] at hx; exact absurd rfl hx

lemma bound3_pos {φ : ℤ → ℚ} {B : ℤ} (hφ : ∀ n, φ n ≠ 0 → B ≤ n) (a b c : ℤ) :
    ∀ n, φ (n - a) - φ (n - b) + φ (n - c) ≠ 0 → B + min a (min b c) ≤ n := by
  intro n hn
  by_contra h
  have ha : φ (n - a) = 0 := by by_contra h'; have := hφ _ h'; omega
  have hb : φ (n - b) = 0 := by by_contra h'; have := hφ _ h'; omega
  have hc : φ (n - c) = 0 := by by_contra h'; have := hφ _ h'; omega
  exact hn (by rw [ha, hb, hc]; ring)

lemma bound3_neg {φ : ℤ → ℚ} {B : ℤ} (hφ : ∀ n, φ n ≠ 0 → n ≤ B) (a b c : ℤ) :
    ∀ n, φ (n - a) - φ (n - b) + φ (n - c) ≠ 0 → n ≤ B + max a (max b c) := by
  intro n hn
  by_contra h
  have ha : φ (n - a) = 0 := by by_contra h'; have := hφ _ h'; omega
  have hb : φ (n - b) = 0 := by by_contra h'; have := hφ _ h'; omega
  have hc : φ (n - c) = 0 := by by_contra h'; have := hφ _ h'; omega
  exact hn (by rw [ha, hb, hc]; ring)

lemma φE_bdd : ∀ n, φE n ≠ 0 → 0 ≤ n := fun n h => by
  by_contra h'; exact h (by simp only [φE, if_neg h'])
lemma φE'_bdd : ∀ n, φE' n ≠ 0 → n ≤ 0 := fun n h => by
  by_contra h'; exact h (by simp only [φE', if_neg (show ¬ n < 0 by omega)])
lemma φG_bdd : ∀ n, φG n ≠ 0 → 0 ≤ n := fun n h => by
  by_contra h'; exact h (by simp only [φG, if_neg h'])

lemma ht₂inv : IsGeneratorModTorsion t₂⁻¹ := isGeneratorModTorsion_inv ht₂
lemma hnt₂ : ¬ IsOfFinOrder t₂ := notFin_of_fst (by rw [fst_t₂]; norm_num)

/-- T1 (printed, p. 40): for the t-positive `g = t s` on `H₂`, `(g - 1)⁻¹ = -1 - g - g² - …`:
`-1` at `1`, `-1` at `t s`, `0` at `t`. -/
theorem tExpansion_T1 (hg : ¬ IsOfFinOrder (t₂ * s₂)) :
    tExpansion t₂ ht₂ (invSubQ (t₂ * s₂) hg) 1 = -1 ∧
      tExpansion t₂ ht₂ (invSubQ (t₂ * s₂) hg) (t₂ * s₂) = -1 ∧
      tExpansion t₂ ht₂ (invSubQ (t₂ * s₂) hg) t₂ = 0 := by
  have hess : IsEssentiallyTPositive t₂ (Function.support (geomPos (t₂ * s₂))) := by
    refine Set.finite_empty.subset ?_
    rintro x ⟨hx, hneg⟩
    have hneg' := (isTNegative_H₂ fst_t₂ x).mp hneg
    by_cases h : ∃ k : ℕ, x = (t₂ * s₂) ^ k
    · obtain ⟨k, rfl⟩ := h
      rw [fst_toAdd_pow, fst_ts] at hneg'; omega
    · exact hx (by simp only [geomPos, if_neg h])
  rw [tExpansion_eq_of ht₂ _ (geomPos (t₂ * s₂)) ⟨hess, single (t₂ * s₂) 1 - 1,
    Submonoid.subset_closure ⟨_, hg, rfl⟩, 1,
    fun x => (congrFun (conv_geomPos hg) x).symm, invSubQ_spec hg⟩]
  refine ⟨if_pos ⟨0, (pow_zero _).symm⟩, if_pos ⟨1, (pow_one _).symm⟩, if_neg ?_⟩
  rintro ⟨k, hk⟩
  have h1 := congrArg (fun y : H₂ => (toAdd y).1) hk
  simp only [fst_toAdd_pow, fst_ts, fst_t₂] at h1
  obtain rfl : k = 1 := by omega
  rw [pow_one] at hk
  exact s₂_ne_one (mul_left_cancel (hk.symm.trans (mul_one t₂).symm))

/-- T2 (printed, p. 40): for the t-negative `g = t⁻¹ s` on `H₂`, `(g - 1)⁻¹ = g⁻¹ + g⁻² + …`:
`0` at `1`, `1` at `t s`, `0` at `t`. -/
theorem tExpansion_T2 (hg : ¬ IsOfFinOrder (t₂⁻¹ * s₂)) :
    tExpansion t₂ ht₂ (invSubQ (t₂⁻¹ * s₂) hg) 1 = 0 ∧
      tExpansion t₂ ht₂ (invSubQ (t₂⁻¹ * s₂) hg) (t₂ * s₂) = 1 ∧
      tExpansion t₂ ht₂ (invSubQ (t₂⁻¹ * s₂) hg) t₂ = 0 := by
  have hfi : (toAdd (t₂⁻¹ * s₂)⁻¹).1 = 1 := by simp [t₂, s₂]
  have hess : IsEssentiallyTPositive t₂ (Function.support (geomNeg (t₂⁻¹ * s₂))) := by
    refine Set.finite_empty.subset ?_
    rintro x ⟨hx, hneg⟩
    have hneg' := (isTNegative_H₂ fst_t₂ x).mp hneg
    by_cases h : ∃ k : ℕ, x = (t₂⁻¹ * s₂)⁻¹ ^ (k + 1)
    · obtain ⟨k, rfl⟩ := h
      rw [fst_toAdd_pow, hfi] at hneg'; omega
    · exact hx (by simp only [geomNeg, if_neg h])
  have hg' : ¬ IsOfFinOrder (t₂⁻¹ * s₂)⁻¹ := fun h => hg (isOfFinOrder_inv_iff.mp h)
  rw [tExpansion_eq_of ht₂ _ (geomNeg (t₂⁻¹ * s₂)) ⟨hess, single (t₂⁻¹ * s₂) 1 - 1,
    Submonoid.subset_closure ⟨_, hg, rfl⟩, 1,
    fun x => (congrFun (conv_geomNeg hg) x).symm, invSubQ_spec hg⟩]
  refine ⟨if_neg fun ⟨k, hk⟩ => pow_succ_ne_one hg' k hk.symm, if_pos ⟨0, ?_⟩, if_neg ?_⟩
  · rintro ⟨k, hk⟩
    have h1 := congrArg (fun y : H₂ => (toAdd y).1) hk
    simp only [fst_toAdd_pow, hfi, fst_t₂] at h1
    obtain rfl : k = 0 := by omega
    have h2 := congrArg (fun y : H₂ => (toAdd y).2) hk
    simp [t₂, s₂] at h2
    exact absurd h2 (by decide)
  · apply Multiplicative.toAdd.injective
    simp [t₂, s₂]
    decide

/-- T3 (pp. 34 and 41): on `H₂`, the t-expansion of `(t - 1)⁻²` has `1, 2, 3` at `1, t, t²`
and `0` at every `tⁿ s`; its t⁻¹-expansion has `1` at `t⁻²`, `2` at `t⁻³`, `0` at `1`. -/
theorem tExpansion_T3 :
    (tExpansion t₂ ht₂ (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂) 1 = 1 ∧
      tExpansion t₂ ht₂ (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂) t₂ = 2 ∧
      tExpansion t₂ ht₂ (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂) (t₂ ^ 2) = 3 ∧
      ∀ n : ℤ, tExpansion t₂ ht₂ (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂) (t₂ ^ n * s₂) = 0) ∧
    (tExpansion t₂⁻¹ ht₂inv (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂) (t₂ ^ (-2 : ℤ)) = 1 ∧
      tExpansion t₂⁻¹ ht₂inv (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂) (t₂ ^ (-3 : ℤ)) = 2 ∧
      tExpansion t₂⁻¹ ht₂inv (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂) 1 = 0) := by
  have ha : ∀ p : MonoidAlgebra ℚ H₂, p = 1 →
      algebraMap (MonoidAlgebra ℚ H₂) (FractionRing (MonoidAlgebra ℚ H₂)) p =
        algebraMap (MonoidAlgebra ℚ H₂) (FractionRing (MonoidAlgebra ℚ H₂))
          ((single t₂ 1 - 1) * (single t₂ 1 - 1)) * ↑(invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂) := by
    rintro p rfl
    have h := invSub_mul hnt₂
    simp only [Subring.coe_mul, map_mul, map_one]
    show (1 : FractionRing (MonoidAlgebra ℚ H₂)) = _ * _ * (invSub t₂ hnt₂ * invSub t₂ hnt₂)
    calc (1 : FractionRing (MonoidAlgebra ℚ H₂))
        = (invSub t₂ hnt₂ * algebraMap (MonoidAlgebra ℚ H₂) (FractionRing (MonoidAlgebra ℚ H₂))
            (single t₂ 1 - 1)) * (invSub t₂ hnt₂ * algebraMap (MonoidAlgebra ℚ H₂)
            (FractionRing (MonoidAlgebra ℚ H₂)) (single t₂ 1 - 1)) := by rw [h, mul_one]
      _ = _ := by ring
  have hmem : (single t₂ 1 - 1) * (single t₂ 1 - 1) ∈ denoms H₂ :=
    mul_mem (Submonoid.subset_closure ⟨_, hnt₂, rfl⟩) (Submonoid.subset_closure ⟨_, hnt₂, rfl⟩)
  rw [tExpansion_eq_of ht₂ _ (liftZPow φE) ⟨ess_lift_pos fst_t₂ 0 φE_bdd, _, hmem, 1,
      fun x => (congrFun conv_E x).symm, ha 1 rfl⟩,
    tExpansion_eq_of ht₂inv _ (liftZPow φE') ⟨ess_lift_neg fst_t₂inv 0 φE'_bdd, _, hmem, 1,
      fun x => (congrFun conv_E' x).symm, ha 1 rfl⟩]
  refine ⟨⟨?_, ?_, ?_, fun n => ?_⟩, ?_, ?_, ?_⟩
  · rw [liftZPow_one]; norm_num [φE]
  · rw [show t₂ = t₂ ^ (1 : ℤ) from (zpow_one _).symm, t₂_zpow]; norm_num [liftZPow, φE]
  · rw [← zpow_natCast, t₂_zpow]; norm_num [liftZPow, φE]
  · rw [t₂_zpow]; simp [liftZPow, s₂]; intro h; exact absurd h (by decide)
  · rw [t₂_zpow]; norm_num [liftZPow, φE']
  · rw [t₂_zpow]; norm_num [liftZPow, φE']
  · rw [liftZPow_one]; norm_num [φE']

/-- `k = 5`: `a = (t² - t³ + t⁴)(t - 1)⁻²` on `H₂`. Its t⁻¹-expansion has `2 = z₁ + 2z₀ + 3z₋₁`
at `1` and `0` at `s`; its t-expansion has `0` at `1` and at `s`. -/
theorem tExpansion_T4_five :
    tExpansion t₂⁻¹ ht₂inv (polyQ (single (t₂ ^ (2 : ℤ)) 1 - single (t₂ ^ (3 : ℤ)) 1 +
      single (t₂ ^ (4 : ℤ)) 1) * (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂)) 1 = 2 ∧
    tExpansion t₂⁻¹ ht₂inv (polyQ (single (t₂ ^ (2 : ℤ)) 1 - single (t₂ ^ (3 : ℤ)) 1 +
      single (t₂ ^ (4 : ℤ)) 1) * (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂)) s₂ = 0 ∧
    tExpansion t₂ ht₂ (polyQ (single (t₂ ^ (2 : ℤ)) 1 - single (t₂ ^ (3 : ℤ)) 1 +
      single (t₂ ^ (4 : ℤ)) 1) * (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂)) 1 = 0 ∧
    tExpansion t₂ ht₂ (polyQ (single (t₂ ^ (2 : ℤ)) 1 - single (t₂ ^ (3 : ℤ)) 1 +
      single (t₂ ^ (4 : ℤ)) 1) * (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂)) s₂ = 0 := by
  have hmem : (single t₂ 1 - 1) * (single t₂ 1 - 1) ∈ denoms H₂ :=
    mul_mem (Submonoid.subset_closure ⟨_, hnt₂, rfl⟩) (Submonoid.subset_closure ⟨_, hnt₂, rfl⟩)
  have e := conv_poly3 φE 2 3 4
  have e' := conv_poly3 φE' 2 3 4
  rw [tExpansion_eq_of ht₂ _ (liftZPow fun n => φE (n - 2) - φE (n - 3) + φE (n - 4))
      ⟨ess_lift_pos fst_t₂ _ (bound3_pos φE_bdd 2 3 4), _, hmem, _,
        fun x => by rw [← e]; exact (congrFun (expansion_mul conv_E _) x).symm, spec_sq _ hnt₂⟩,
    tExpansion_eq_of ht₂inv _ (liftZPow fun n => φE' (n - 2) - φE' (n - 3) + φE' (n - 4))
      ⟨ess_lift_neg fst_t₂inv _ (bound3_neg φE'_bdd 2 3 4), _, hmem, _,
        fun x => by rw [← e']; exact (congrFun (expansion_mul conv_E' _) x).symm, spec_sq _ hnt₂⟩]
  refine ⟨?_, liftZPow_s _, ?_, liftZPow_s _⟩ <;> rw [liftZPow_one] <;> norm_num [φE, φE']

/-- `k = -3`: `a = (t⁻² - t⁻¹ + 1)(t - 1)⁻²` on `H₂`. Its t-expansion has `2 = z₋₁ + 2z₀ + 3z₁`
at `1` and `0` at `s`; its t⁻¹-expansion has `0` at `1` and at `s`. -/
theorem tExpansion_T4_minus_three :
    tExpansion t₂ ht₂ (polyQ (single (t₂ ^ (-2 : ℤ)) 1 - single (t₂ ^ (-1 : ℤ)) 1 +
      single (t₂ ^ (0 : ℤ)) 1) * (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂)) 1 = 2 ∧
    tExpansion t₂ ht₂ (polyQ (single (t₂ ^ (-2 : ℤ)) 1 - single (t₂ ^ (-1 : ℤ)) 1 +
      single (t₂ ^ (0 : ℤ)) 1) * (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂)) s₂ = 0 ∧
    tExpansion t₂⁻¹ ht₂inv (polyQ (single (t₂ ^ (-2 : ℤ)) 1 - single (t₂ ^ (-1 : ℤ)) 1 +
      single (t₂ ^ (0 : ℤ)) 1) * (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂)) 1 = 0 ∧
    tExpansion t₂⁻¹ ht₂inv (polyQ (single (t₂ ^ (-2 : ℤ)) 1 - single (t₂ ^ (-1 : ℤ)) 1 +
      single (t₂ ^ (0 : ℤ)) 1) * (invSubQ t₂ hnt₂ * invSubQ t₂ hnt₂)) s₂ = 0 := by
  have hmem : (single t₂ 1 - 1) * (single t₂ 1 - 1) ∈ denoms H₂ :=
    mul_mem (Submonoid.subset_closure ⟨_, hnt₂, rfl⟩) (Submonoid.subset_closure ⟨_, hnt₂, rfl⟩)
  have e := conv_poly3 φE (-2) (-1) 0
  have e' := conv_poly3 φE' (-2) (-1) 0
  rw [tExpansion_eq_of ht₂ _ (liftZPow fun n => φE (n - -2) - φE (n - -1) + φE (n - 0))
      ⟨ess_lift_pos fst_t₂ _ (bound3_pos φE_bdd (-2) (-1) 0), _, hmem, _,
        fun x => by rw [← e]; exact (congrFun (expansion_mul conv_E _) x).symm, spec_sq _ hnt₂⟩,
    tExpansion_eq_of ht₂inv _ (liftZPow fun n => φE' (n - -2) - φE' (n - -1) + φE' (n - 0))
      ⟨ess_lift_neg fst_t₂inv _ (bound3_neg φE'_bdd (-2) (-1) 0), _, hmem, _,
        fun x => by rw [← e']; exact (congrFun (expansion_mul conv_E' _) x).symm, spec_sq _ hnt₂⟩]
  refine ⟨?_, liftZPow_s _, ?_, liftZPow_s _⟩ <;> rw [liftZPow_one] <;> norm_num [φE, φE']

/-- After the printed finite case of p. 40: on `H₁` the expansion of `3t² - 1/2` has `3` at
`t²`, `-1/2` at `1`, `0` at `t`. -/
theorem tExpansion_T5 (ht : IsGeneratorModTorsion t₁) :
    tExpansion t₁ ht (polyQ (single (t₁ ^ 2) 3 - single 1 (1 / 2))) (t₁ ^ 2) = 3 ∧
      tExpansion t₁ ht (polyQ (single (t₁ ^ 2) 3 - single 1 (1 / 2))) 1 = -1 / 2 ∧
      tExpansion t₁ ht (polyQ (single (t₁ ^ 2) 3 - single 1 (1 / 2))) t₁ = 0 := by
  rw [tExpansion_polyQ]
  have h2 : t₁ ^ 2 = ofAdd 2 := rfl
  have a1 : (1 : H₁) ≠ ofAdd 2 := by decide
  have a2 : (ofAdd 2 : H₁) ≠ ofAdd 1 := by decide
  have a3 : (1 : H₁) ≠ ofAdd 1 := by decide
  simp only [h2]
  simp only [coeff_sub, coeff_single, Finsupp.sub_apply, Finsupp.single_apply, t₁]
  norm_num [a1, a2, a3]

/-- on `H₂`, `σ = (1 + s)/2` has `1/2` at `1` and at `s` (coefficients in `ℚ`). -/
theorem tExpansion_T6 :
    tExpansion t₂ ht₂ (polyQ (single 1 (1 / 2) + single s₂ (1 / 2))) 1 = 1 / 2 ∧
      tExpansion t₂ ht₂ (polyQ (single 1 (1 / 2) + single s₂ (1 / 2))) s₂ = 1 / 2 := by
  rw [tExpansion_polyQ]
  simp only [coeff_add, coeff_single, Finsupp.add_apply, Finsupp.single_apply]
  simp [s₂_ne_one, Ne.symm s₂_ne_one]

/-- On `H₂` the `(t s)`-expansion of `(t - 1)⁻¹` has `-1` at `1` and at `t`, as the
t-expansion has. -/
theorem tExpansion_T7 :
    tExpansion (t₂ * s₂) hts (invSubQ t₂ hnt₂) 1 = -1 ∧
      tExpansion (t₂ * s₂) hts (invSubQ t₂ hnt₂) t₂ = -1 ∧
      tExpansion t₂ ht₂ (invSubQ t₂ hnt₂) 1 = -1 ∧
      tExpansion t₂ ht₂ (invSubQ t₂ hnt₂) t₂ = -1 := by
  have hd : single t₂ 1 - 1 ∈ denoms H₂ := Submonoid.subset_closure ⟨_, hnt₂, rfl⟩
  rw [tExpansion_eq_of hts _ (liftZPow φG) ⟨ess_lift_pos fst_ts 0 φG_bdd, _, hd, 1,
      fun x => (congrFun conv_G x).symm, invSubQ_spec hnt₂⟩,
    tExpansion_eq_of ht₂ _ (liftZPow φG) ⟨ess_lift_pos fst_t₂ 0 φG_bdd, _, hd, 1,
      fun x => (congrFun conv_G x).symm, invSubQ_spec hnt₂⟩]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [liftZPow, φG, t₂]

/-- On `ℤ × ℤ/2`, `t = (1, 0)` and `t s = (1, 1)` both project to a generator of
`H / Tors H = ℤ`, though `s = (0, 1)` is a power of neither. -/
theorem isGeneratorModTorsion_ofAdd_one_zero_and_one_one :
    IsGeneratorModTorsion (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2)) ∧
      IsGeneratorModTorsion (Multiplicative.ofAdd ((1, 1) : ℤ × ZMod 2)) :=
  ⟨isGen_H₂ rfl, isGen_H₂ rfl⟩

/-- On `ℤ`, `t = 2` is of infinite order but does not project to a generator of `ℤ`:
`1 ∉ 2^K · Tors ℤ`, though `1² = 2¹`. -/
theorem not_isGeneratorModTorsion_ofAdd_two :
    ¬ IsGeneratorModTorsion (Multiplicative.ofAdd (2 : ℤ)) := by
  rintro ⟨-, h⟩
  obtain ⟨K, hK⟩ := h (Multiplicative.ofAdd 1)
  rw [isOfFinOrder_H₁, toAdd_mul, _root_.toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, smul_eq_mul] at hK
  omega

/-- On `ℤ × ℤ/2` with `t = (1, 0)`: `g = (1, 1) = t s` is t-positive though no power of `t`. -/
theorem isTPositive_ofAdd_one_one :
    IsTPositive (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2)) (Multiplicative.ofAdd (1, 1)) ∧
      ∀ K : ℤ, Multiplicative.ofAdd ((1, 1) : ℤ × ZMod 2) ≠
        Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2) ^ K := by
  refine ⟨(isTPositive_H₂ rfl _).mpr (show (0 : ℤ) < 1 from one_pos), fun K hK => ?_⟩
  have h2 := congrArg (fun y : Multiplicative (ℤ × ZMod 2) => (Multiplicative.toAdd y).2) hK
  simp [_root_.toAdd_zpow] at h2
  exact absurd h2 (by decide)

/-- On `ℤ × ℤ/2` with `t = (1, 0)` of infinite order: the torsion elements `g = 1` and
`g = s = (0, 1)` (`K = 0`) are neither t-positive nor t-negative. -/
theorem not_isTPositive_not_isTNegative_one_and_ofAdd_zero_one :
    ¬ IsTPositive (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2)) 1 ∧
      ¬ IsTNegative (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2)) 1 ∧
      ¬ IsTPositive (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2))
        (Multiplicative.ofAdd ((0, 1) : ℤ × ZMod 2)) ∧
      ¬ IsTNegative (Multiplicative.ofAdd ((1, 0) : ℤ × ZMod 2))
        (Multiplicative.ofAdd ((0, 1) : ℤ × ZMod 2)) := by
  rw [isTPositive_H₂ rfl, isTNegative_H₂ rfl, isTPositive_H₂ rfl, isTNegative_H₂ rfl]
  simp

/-- On `ℤ` with `t = 1`: `t⁻¹ = -1` is t-negative and `t` is not. -/
theorem isTNegative_ofAdd_neg_one_and_not_ofAdd_one :
    IsTNegative (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) ∧
      ¬ IsTNegative (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd 1) :=
  ⟨(isTNegative_H₁ _).mpr (show (-1 : ℤ) < 0 by norm_num),
    fun h => absurd ((isTNegative_H₁ _).mp h) (show ¬ (1 : ℤ) < 0 by norm_num)⟩

/-- On `ℤ` with `t = 1`: the finite set `{t⁻¹}` (the support of the expansion of `t⁻¹ ∈ ℚ[H]`)
holds a t-negative element and is essentially t-positive. -/
theorem isEssentiallyTPositive_singleton_ofAdd_neg_one :
    IsTNegative (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) ∧
      IsEssentiallyTPositive (Multiplicative.ofAdd (1 : ℤ)) {Multiplicative.ofAdd (-1)} :=
  ⟨(isTNegative_H₁ _).mpr (show (-1 : ℤ) < 0 by norm_num),
    (Set.finite_singleton _).subset Set.inter_subset_left⟩

/-- On `ℤ`, `(t - 1)⁻¹` lies in `Q` for `t = ofAdd 1` of infinite order, though it is not the
image of a Laurent polynomial. -/
theorem exists_mem_subringQ_mul_single_ofAdd_one_sub_one :
    ∃ x ∈ subringQ (Multiplicative ℤ), x * algebraMap (MonoidAlgebra ℚ (Multiplicative ℤ))
      (FractionRing (MonoidAlgebra ℚ (Multiplicative ℤ)))
        (single (Multiplicative.ofAdd (1 : ℤ)) 1 - 1) = 1 := by
  have hg : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [isOfFinOrder_H₁]; exact one_ne_zero
  exact ⟨invSub _ hg, invSub_mem hg, invSub_mul hg⟩

/-- `subringQ` (p. 24 and p. 40), on `ℤ` with `t = ofAdd 1`: the image of `t - 1`
in `Q(H)` is a unit, and every `x` with `x (t - 1) = 1` lies in `Q`. -/
theorem isUnit_and_mem_subringQ_of_mul_single_ofAdd_one_sub_one :
    IsUnit (algebraMap (MonoidAlgebra ℚ (Multiplicative ℤ))
        (FractionRing (MonoidAlgebra ℚ (Multiplicative ℤ)))
        (single (Multiplicative.ofAdd (1 : ℤ)) 1 - 1)) ∧
      ∀ x : FractionRing (MonoidAlgebra ℚ (Multiplicative ℤ)),
        x * algebraMap (MonoidAlgebra ℚ (Multiplicative ℤ))
            (FractionRing (MonoidAlgebra ℚ (Multiplicative ℤ)))
            (single (Multiplicative.ofAdd (1 : ℤ)) 1 - 1) = 1 →
          x ∈ subringQ (Multiplicative ℤ) := by
  have hg : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [isOfFinOrder_H₁]; exact one_ne_zero
  exact ⟨IsLocalization.map_units _ (⟨_, single_sub_one_mem_nonZeroDivisors hg⟩ :
      nonZeroDivisors (MonoidAlgebra ℚ (Multiplicative ℤ))),
    fun x hx => Subring.subset_closure (Or.inr ⟨_, hg, hx⟩)⟩

section Degenerate

variable {H : Type*} [CommGroup H]

/-- For `t` of finite order every torsion element `g` is both t-positive and t-negative: then
`t ^ K · Tors H = Tors H` for every `K`. -/
theorem isTPositive_and_isTNegative_of_isOfFinOrder {t g : H} (ht : IsOfFinOrder t)
    (hg : IsOfFinOrder g) : IsTPositive t g ∧ IsTNegative t g :=
  ⟨⟨1, one_pos, hg.mul ht.zpow⟩, ⟨-1, by norm_num, hg.mul ht.zpow⟩⟩

/-- When every element of `H` is of finite order (`H` torsion, e.g. finite or trivial), no
`g - 1` is inverted and `Q` is the image of `ℚ[H]`. -/
theorem subringQ_eq_range_of_torsion (hH : ∀ g : H, IsOfFinOrder g) :
    subringQ H = (algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H))).range := by
  unfold subringQ
  have : {x : FractionRing (MonoidAlgebra ℚ H) | ∃ g : H, ¬ IsOfFinOrder g ∧
      x * algebraMap (MonoidAlgebra ℚ H) _ (single g 1 - 1) = 1} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨g, hg, -⟩; exact hg (hH g)
  rw [this, Set.union_empty, ← RingHom.coe_range, Subring.closure_eq]

end Degenerate

end MonoidAlgebra
