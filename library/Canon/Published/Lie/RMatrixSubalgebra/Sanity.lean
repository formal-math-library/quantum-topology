import Canon.Lemmas.Links.Lie.RMatrixContraction
import Canon.Published.Lie.ModifiedYangBaxter.Sanity
import Canon.Published.Lie.RMatrixSubalgebra
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.Projection

/-!
# Tests for the subalgebra of a classical r-matrix

The subalgebra is a complement of the diagonal and isotropic for the difference of the forms of the
two summands. For a Manin triple it is the product of the two subalgebras, and for traceless
matrices it consists of the pairs of an upper and a lower triangular matrix with opposite diagonals.
For a classical r-matrix in `L ⊗ L` it is the image of the dual of `L`.
-/

namespace Published.Lie.RMatrixSubalgebraSanity

open TensorProduct

section General

variable {K L : Type*} [CommRing K] [Invertible (2 : K)] [LieRing L] [LieAlgebra K L]
  {B : LinearMap.BilinForm K L} {R : L →ₗ[K] L} (hR : IsModifiedYangBaxter B 1 R)

omit [LieAlgebra K L] in
/-- One can divide by two. -/
theorem eq_of_two_smul_eq [Module K L] {u v : L} (h : (2 : K) • u = (2 : K) • v) : u = v := by
  simpa only [smul_smul, invOf_mul_self, one_smul] using congrArg (⅟(2 : K) • ·) h

/-- The two operators differ by the identity. -/
theorem rPlus_sub_rMinus (R : L →ₗ[K] L) (x : L) : rPlus R x - rMinus R x = x := by
  have h : ⅟(2 : K) • ((2 : K) • x) = x := by rw [smul_smul, invOf_mul_self, one_smul]
  simp only [rPlus, rMinus, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply]
  linear_combination (norm := module) h

/-- The two operators add up to `R`. -/
theorem rPlus_add_rMinus (R : L →ₗ[K] L) (x : L) : rPlus R x + rMinus R x = R x := by
  have h : ⅟(2 : K) • ((2 : K) • R x) = R x := by rw [smul_smul, invOf_mul_self, one_smul]
  simp only [rPlus, rMinus, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply]
  linear_combination (norm := module) h

/-- The subalgebra is the graph of `R` with respect to sums and differences. -/
theorem mem_rMatrixSubalgebra_iff (a b : L) :
    (a, b) ∈ rMatrixSubalgebra R hR ↔ a + b = R (a - b) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
    simp only [LinearMap.prod_apply, Function.prod, rPlus_sub_rMinus, rPlus_add_rMinus]
  · intro h
    have h₁ := rPlus_sub_rMinus R (a - b)
    have h₂ := rPlus_add_rMinus R (a - b)
    refine ⟨a - b, Prod.ext (eq_of_two_smul_eq (K := K) ?_) (eq_of_two_smul_eq (K := K) ?_)⟩
    · simp only [LinearMap.prod_apply, Function.prod]
      linear_combination (norm := module) h₁ + h₂ - h
    · simp only [LinearMap.prod_apply, Function.prod]
      linear_combination (norm := module) h₂ - h₁ - h

/-- Every element is in exactly one way the difference of the entries of a pair in the
subalgebra. -/
theorem existsUnique_sub_eq (x : L) :
    ∃! p : L × L, p ∈ rMatrixSubalgebra R hR ∧ p.1 - p.2 = x := by
  refine ⟨(rPlus R x, rMinus R x), ⟨⟨x, rfl⟩, rPlus_sub_rMinus R x⟩, ?_⟩
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  obtain rfl : y = x := (rPlus_sub_rMinus R y).symm.trans hy
  rfl

/-- The subalgebra is a complement of the diagonal. -/
theorem isCompl_diagonal : IsCompl (rMatrixSubalgebra R hR).toSubmodule
    (LinearMap.range (LinearMap.id.prod LinearMap.id : L →ₗ[K] L × L)) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun p _ => ?_⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hy
    have hx : x = 0 := by
      rw [← rPlus_sub_rMinus R x, sub_eq_zero]
      exact h₁.symm.trans h₂
    rw [hx, map_zero]
  · refine Submodule.mem_sup.2 ⟨_, ⟨p.1 - p.2, rfl⟩, _, ⟨p.1 - rPlus R (p.1 - p.2), rfl⟩,
      Prod.ext (add_sub_cancel _ _) ?_⟩
    simp only [LinearMap.prod_apply, Function.prod, LinearMap.id_apply, Prod.snd_add]
    linear_combination (norm := module) -rPlus_sub_rMinus R (p.1 - p.2)

/-- The subalgebra is isotropic for the difference of the forms of the two summands. -/
theorem form_fst_eq_form_snd {p q : L × L} (hp : p ∈ rMatrixSubalgebra R hR)
    (hq : q ∈ rMatrixSubalgebra R hR) : B p.1 q.1 = B p.2 q.2 := by
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  simp only [LinearMap.prod_apply, Function.prod, rPlus, rMinus, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add, map_sub,
    ModifiedYangBaxterSanity.skew_apply hR, smul_eq_mul]
  ring

/-- For the identity operator the subalgebra is the first summand. -/
theorem mem_rMatrixSubalgebra_id_iff (h : IsModifiedYangBaxter B 1 (LinearMap.id : L →ₗ[K] L))
    (a b : L) : (a, b) ∈ rMatrixSubalgebra LinearMap.id h ↔ b = 0 := by
  rw [mem_rMatrixSubalgebra_iff, LinearMap.id_apply]
  refine ⟨fun hb => eq_of_two_smul_eq (K := K) ?_, fun hb => by rw [hb, add_zero, sub_zero]⟩
  linear_combination (norm := module) hb

end General

section ManinTriple

variable {K P : Type*} [CommRing K] [LieRing P] [LieAlgebra K P] (T : ManinTriple K P)

/-- The difference of the projections to the two subalgebras of a Manin triple. -/
noncomputable def triangularOperator : P →ₗ[K] P :=
  T.p₁.toSubmodule.projection T.p₂.toSubmodule T.isCompl -
    T.p₂.toSubmodule.projection T.p₁.toSubmodule T.isCompl.symm

/-- The value of the operator at a sum of elements of the two subalgebras. -/
theorem triangularOperator_add {x y : P} (hx : x ∈ T.p₁) (hy : y ∈ T.p₂) :
    triangularOperator T (x + y) = x - y := by
  rw [triangularOperator, LinearMap.sub_apply, map_add, map_add,
    Submodule.projection_apply_of_mem_left T.isCompl hx,
    Submodule.projection_apply_of_mem_left T.isCompl.symm hy,
    (Submodule.projection_apply_eq_zero_iff T.isCompl).2 hy,
    (Submodule.projection_apply_eq_zero_iff T.isCompl.symm).2 hx, add_zero, zero_add]

/-- Every element is a sum of elements of the two subalgebras. -/
theorem exists_eq_add (x : P) : ∃ y ∈ T.p₁, ∃ z ∈ T.p₂, x = y + z :=
  ⟨_, Submodule.projection_apply_mem T.isCompl x, _,
    Submodule.projection_apply_mem T.isCompl.symm x,
    (Submodule.projection_add_projection_eq_self T.isCompl x).symm⟩

/-- For a Manin triple the difference of the projections is a classical r-matrix. -/
theorem isModifiedYangBaxter_triangularOperator :
    IsModifiedYangBaxter T.form 1 (triangularOperator T) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := exists_eq_add T x
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := exists_eq_add T y
    rw [Pi.neg_apply, triangularOperator_add T hx₁ hx₂, triangularOperator_add T hy₁ hy₂]
    simp only [map_add, map_sub, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
      T.isotropic₁ x₁ hx₁ y₁ hy₁, T.isotropic₂ x₂ hx₂ y₂ hy₂]
    ring
  · obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := exists_eq_add T x
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := exists_eq_add T y
    have h : ⁅x₁ - x₂, y₁ + y₂⁆ + ⁅x₁ + x₂, y₁ - y₂⁆ =
        (2 : K) • ⁅x₁, y₁⁆ + -((2 : K) • ⁅x₂, y₂⁆) := by
      simp only [add_lie, sub_lie, lie_add, lie_sub]
      module
    rw [triangularOperator_add T hx₁ hx₂, triangularOperator_add T hy₁ hy₂, h,
      triangularOperator_add T (T.p₁.smul_mem _ (T.p₁.lie_mem hx₁ hy₁))
        (neg_mem (T.p₂.smul_mem _ (T.p₂.lie_mem hx₂ hy₂)))]
    simp only [add_lie, sub_lie, lie_add, lie_sub]
    module

/-- The subalgebra of a Manin triple is the product of the two subalgebras. -/
theorem mem_rMatrixSubalgebra_triangularOperator_iff [Invertible (2 : K)] (u v : P) :
    (u, v) ∈ rMatrixSubalgebra _ (isModifiedYangBaxter_triangularOperator T) ↔
      u ∈ T.p₁ ∧ v ∈ T.p₂ := by
  rw [mem_rMatrixSubalgebra_iff]
  constructor
  · intro H
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := exists_eq_add T u
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := exists_eq_add T v
    rw [show u₁ + u₂ - (v₁ + v₂) = (u₁ - v₁) + (u₂ - v₂) by abel,
      triangularOperator_add T (sub_mem hu₁ hv₁) (sub_mem hu₂ hv₂)] at H
    have h₀ : u₂ = -v₁ := eq_of_two_smul_eq (K := K) (by linear_combination (norm := module) H)
    have h₁ : u₂ = 0 := Submodule.disjoint_def.1 T.isCompl.disjoint _ (h₀ ▸ neg_mem hv₁) hu₂
    rw [h₁, zero_eq_neg] at h₀
    rw [h₀, h₁, add_zero, zero_add]
    exact ⟨hu₁, hv₂⟩
  · rintro ⟨hu, hv⟩
    rw [sub_eq_add_neg, triangularOperator_add T hu (neg_mem hv), sub_neg_eq_add]

end ManinTriple

section Matrices

variable (n : ℕ) (K : Type*) [CommRing K] [Invertible (2 : K)]

/-- For the standard r-matrix of the traceless matrices the subalgebra consists of the pairs of an
upper triangular and a lower triangular matrix with opposite diagonals. -/
theorem mem_rMatrixSubalgebra_upperSubLower_iff (X Y : LieAlgebra.SpecialLinear.sl (Fin n) K) :
    (X, Y) ∈ rMatrixSubalgebra _ (ModifiedYangBaxterSanity.isModifiedYangBaxter_upperSubLower n K) ↔
      (∀ i j, j < i → X.1 i j = 0) ∧ (∀ i j, i < j → Y.1 i j = 0) ∧ ∀ i, X.1 i i = -Y.1 i i := by
  rw [mem_rMatrixSubalgebra_iff]
  have h : X + Y = ModifiedYangBaxterSanity.upperSubLower n K (X - Y) ↔ ∀ i j,
      X.1 i j + Y.1 i j = ModifiedYangBaxterSanity.side n K i j * (X.1 i j - Y.1 i j) :=
    ⟨fun h i j => congrFun (congrFun (congrArg Subtype.val h) i) j,
      fun h => Subtype.ext (Matrix.ext h)⟩
  rw [h]
  constructor
  · intro H
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i => ?_⟩
    · have H₁ := H i j
      rw [ModifiedYangBaxterSanity.side, if_neg hij.not_gt, if_pos hij] at H₁
      exact (isUnit_of_invertible (2 : K)).mul_left_cancel (by linear_combination H₁)
    · have H₁ := H i j
      rw [ModifiedYangBaxterSanity.side, if_pos hij] at H₁
      exact (isUnit_of_invertible (2 : K)).mul_left_cancel (by linear_combination H₁)
    · have H₁ := H i i
      rw [ModifiedYangBaxterSanity.side, if_neg (lt_irrefl i), if_neg (lt_irrefl i)] at H₁
      linear_combination H₁
  · rintro ⟨h₁, h₂, h₃⟩ i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [ModifiedYangBaxterSanity.side, hij, h₂ i j hij]
    · simp [ModifiedYangBaxterSanity.side, h₃]
    · simp [ModifiedYangBaxterSanity.side, hij, hij.not_gt, h₁ i j hij]

end Matrices

section Tensor

open HopfAlgebra

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] {B : LinearMap.BilinForm K L}
  {r : L ⊗[K] L}

/-- The operator of a tensor `r` for a bilinear form: the sum of the two components of the map
from the dual of `L` to `L ⊕ L`, with `L` mapped to its dual by the form. -/
noncomputable def skewOperator (B : LinearMap.BilinForm K L) (r : L ⊗[K] L) : L →ₗ[K] L :=
  (LinearMap.fst K L L + LinearMap.snd K L L) ∘ₗ dressingEmbedding r ∘ₗ B

/-- The operator is skew-symmetric for a symmetric form. -/
theorem skewOperator_skew (hs : B.IsSymm) (x y : L) :
    B (skewOperator B r x) y = -B x (skewOperator B r y) := by
  induction r using TensorProduct.induction_on with
  | zero => simp [skewOperator, dressingEmbedding_apply]
  | add r r' h h' =>
    have e (z : L) : skewOperator B (r + r') z = skewOperator B r z + skewOperator B r' z := by
      simp only [skewOperator, dressingEmbedding_add, LinearMap.comp_apply, LinearMap.add_apply,
        map_add]
    rw [e, e, map_add, map_add, LinearMap.add_apply, h, h']
    ring
  | tmul a b =>
    simp only [skewOperator, LinearMap.comp_apply, dressingEmbedding_tmul, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_add, map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply, smul_eq_mul, hs.eq a y, hs.eq b y]
    ring

/-- Let `r` be a tensor that satisfies the classical Yang–Baxter equation and whose symmetric part
belongs to an invariant symmetric form. Then its operator solves the modified equation. -/
theorem isModifiedYangBaxter_skewOperator (hs : B.IsSymm) (hB : B.lieInvariant L)
    (hr : LieAlgebra.IsClassicalYangBaxter K r)
    (h : ∀ x, (dressingEmbedding r (B x)).1 - (dressingEmbedding r (B x)).2 = x) :
    IsModifiedYangBaxter B 1 (skewOperator B r) := by
  have hB' (x u : L) : B x ∘ₗ (LieAlgebra.ad K L u : L →ₗ[K] L) = B ⁅x, u⁆ := by
    ext z
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hB, neg_neg]
    rfl
  obtain ⟨f, hf⟩ : ∃ f : L →ₗ[K] L, ∀ x, (dressingEmbedding r (B x)).1 = f x :=
    ⟨LinearMap.fst K L L ∘ₗ dressingEmbedding r ∘ₗ B, fun _ => rfl⟩
  have hf' (x : L) : (dressingEmbedding r (B x)).2 = f x - x := by
    linear_combination (norm := module) hf x - h x
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [Pi.neg_apply, map_neg, skewOperator_skew hs]
  · have hc := lie_dressingEmbedding_fst hr (B x) (B y)
    rw [hB', hB', ← map_sub, hf, hf, hf, hf', lie_sub, ← lie_skew y, sub_neg_eq_add] at hc
    simp only [skewOperator, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, hf, hf', add_lie, lie_add, sub_lie, lie_sub, hc, map_add, map_sub]
    module

/-- The image of the dual of `L` in `L ⊕ L` is the subalgebra of the operator of `r`. -/
theorem range_dressingEmbedding [Invertible (2 : K)] (hs : B.IsSymm) (hB : B.lieInvariant L)
    (hr : LieAlgebra.IsClassicalYangBaxter K r)
    (h : ∀ x, (dressingEmbedding r (B x)).1 - (dressingEmbedding r (B x)).2 = x)
    (hB₁ : Function.Surjective B) :
    LinearMap.range (dressingEmbedding r) =
      (rMatrixSubalgebra _ (isModifiedYangBaxter_skewOperator hs hB hr h)).toSubmodule := by
  rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hB₁)]
  ext ⟨a, b⟩
  rw [LieSubalgebra.mem_toSubmodule, mem_rMatrixSubalgebra_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
    rw [LinearMap.comp_apply, h]
    rfl
  · intro H
    have H' : a + b = (dressingEmbedding r (B (a - b))).1 + (dressingEmbedding r (B (a - b))).2 := H
    refine ⟨a - b, Prod.ext (eq_of_two_smul_eq (K := K) ?_) (eq_of_two_smul_eq (K := K) ?_)⟩
    · rw [LinearMap.comp_apply]
      linear_combination (norm := module) h (a - b) - H'
    · rw [LinearMap.comp_apply]
      linear_combination (norm := module) -(h (a - b)) - H'

end Tensor

end Published.Lie.RMatrixSubalgebraSanity
