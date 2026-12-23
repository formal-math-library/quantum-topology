import Canon.Subfactor.InnerProductBimodule
import Canon.Lemmas.Subfactor.EvenPartForm
import Canon.Lemmas.Subfactor.InnerProductBimoduleFour
import Canon.Lemmas.Subfactor.InnerProductBimoduleTensor
import Canon.Subfactor.UnitaryBimodFunctor
import Canon.Subfactor.Witnesses.AlgebraicData
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Tests of inner products on bimodules over a C⋆-algebra

Examples of `Subfactor.BimodForm`: the inner product `⟨a, b⟩ = a⋆ b` of a C⋆-algebra as a
bimodule over itself, the inner product of a tensor product, which is determined by its values
on pure tensors, and the inner product `E (x⋆ y)` of a subfactor of finite index `N ≤ M` on the
bimodule `M` over `N`.

The inner product is positive and definite: `⟨x, x⟩` is a finite sum of elements `a⋆ a` by the
frame, it is `0 ≤ ⟨x, x⟩` in every order of the C⋆-algebra that makes it a star-ordered ring, and
it vanishes only for `x = 0`. With the norm `√‖⟨x, x⟩‖` the bimodule is a Hilbert C⋆-module in
Mathlib's sense, `CStarModule`, and it is complete. The inner product is non-degenerate, the
frame generates the bimodule as a right module and makes it a direct summand of a free module of
finite rank, and every map of bimodules has exactly one adjoint. The maps `-(a⋆ b)`, `0`, and
over the complex numbers the bilinear maps `a b` and `-(a b)`, are not inner products, and an
inner product is not determined by its bimodule.

A positive faithful functional `τ` on the algebra that commutes with the involutions, such as
the trace of a factor of type II₁, turns an inner product into the inner product `τ ⟨x, y⟩` of a
complex vector space in Mathlib's sense, for which the left action respects the involution, and
the right action too when `τ` is a trace: this is the Hilbert space structure of the bimodule.
Over the complex numbers an inner product with a finite frame is an inner product on a vector
space of finite dimension.
-/

namespace Subfactor.InnerProductBimoduleSanity

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

/-! ### Positivity and definiteness -/

section Positive

variable {A : Type u} [CStarAlgebra A] {X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}

/-- The inner product of an element with itself is a finite sum of elements `a⋆ a`, by the
expansion in a frame: `⟨x, x⟩ = ∑ ⟨u i, x⟩⋆ ⟨u i, x⟩`. -/
theorem exists_self_eq_sum (φ : BimodForm X) (x : X) :
    ∃ (n : ℕ) (c : Fin n → A), φ x x = ∑ i, star (c i) * c i :=
  ⟨φ.frame.n, fun i => φ (φ.frame.u i) x, φ.self_eq_sum φ.frame x⟩

/-- An inner product with a finite frame makes the bimodule a Hilbert C⋆-module in Mathlib's
sense, with the norm `‖x‖ = √‖⟨x, x⟩‖`, for every order of the C⋆-algebra `A` that makes it a
star-ordered ring. Mathlib writes the action of the algebra on the left, so the right action of
`A` is read as an action of the opposite algebra, in which the inner product then takes its
values. The last two clauses say which action and which norm the statement uses. -/
theorem exists_cstarModule [PartialOrder A] [StarOrderedRing A] (φ : BimodForm X) :
    letI : SMul Aᵐᵒᵖ X := ⟨fun b x => ((1 : A) ⊗ₜ[ℂ] b) • x⟩
    letI : Norm X := ⟨fun x => √‖φ x x‖⟩
    ∃ c : CStarModule Aᵐᵒᵖ X, (∀ x y : X, c.inner x y = op (φ x y)) ∧
      (∀ (b : Aᵐᵒᵖ) (x : X), b • x = ((1 : A) ⊗ₜ[ℂ] b) • x) ∧ ∀ x : X, ‖x‖ = √‖φ x x‖ := by
  let _ : SMul Aᵐᵒᵖ X := ⟨fun b x => ((1 : A) ⊗ₜ[ℂ] b) • x⟩
  let _ : Norm X := ⟨fun x => √‖φ x x‖⟩
  refine ⟨{ inner := fun x y => op (φ x y)
            inner_add_right := ?_
            inner_self_nonneg := ?_
            inner_self := ?_
            inner_op_smul_right := ?_
            inner_smul_right_complex := ?_
            star_inner := ?_
            norm_eq_sqrt_norm_inner_self := ?_ }, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · intro x y z
    show op (φ x (y + z)) = op (φ x y) + op (φ x z)
    rw [φ.map_add_right, MulOpposite.op_add]
  · intro x
    show 0 ≤ φ x x
    rw [φ.self_eq_sum φ.frame]
    exact Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
  · intro x
    show op (φ x x) = 0 ↔ x = 0
    rw [MulOpposite.op_eq_zero_iff]
    refine ⟨fun h => ?_, fun h => by rw [h, φ.map_zero_right]⟩
    rw [φ.self_eq_sum φ.frame] at h
    have h0 : ∀ i, φ (φ.frame.u i) x = 0 := fun i =>
      (CStarRing.star_mul_self_eq_zero_iff _).1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => star_mul_self_nonneg _).1 h i
          (Finset.mem_univ i))
    rw [← φ.frame.sum_eq x]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h0, MulOpposite.op_zero, tmul_zero]
    exact Module.zero_smul (φ.frame.u i)
  · intro b x y
    show op (φ x (((1 : A) ⊗ₜ[ℂ] b) • y)) = b * op (φ x y)
    rw [← MulOpposite.op_unop b, φ.map_rsmul_right, MulOpposite.op_mul, MulOpposite.op_unop]
  · intro z x y
    show op (φ x (z • y)) = z • op (φ x y)
    rw [φ.map_smul_right, MulOpposite.op_smul]
  · intro x y
    show star (op (φ x y)) = op (φ y x)
    rw [← MulOpposite.op_star, φ.star_apply]
  · intro x
    rfl

/-- **The inner product is positive and definite**: `0 ≤ ⟨x, x⟩`, and `⟨x, x⟩ = 0` only for
`x = 0`. Neither is asked by the definition; both follow from the frame, because `A` is a
C⋆-algebra. -/
theorem nonneg_and_eq_zero_iff [PartialOrder A] [StarOrderedRing A] (φ : BimodForm X)
    (x : X) : 0 ≤ φ x x ∧ (φ x x = 0 ↔ x = 0) := by
  have h := exists_cstarModule φ
  obtain ⟨c, hc, -, -⟩ := h
  have h1 := c.inner_self_nonneg (x := x)
  have h2 := c.inner_self (x := x)
  rw [hc] at h1 h2
  exact ⟨h1, by rw [← h2, MulOpposite.op_eq_zero_iff]⟩

/-- The inner product is definite; no order of the C⋆-algebra is needed to say so. -/
theorem eq_zero_of_self_eq_zero (φ : BimodForm X) {x : X} (h : φ x x = 0) : x = 0 := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact (nonneg_and_eq_zero_iff φ x).2.1 h

/-- The inner product of an element with itself is a positive element of the C⋆-algebra, in the
form that needs no order: it is `a⋆ a` for one element `a`. -/
theorem exists_self_eq_star_mul_self (φ : BimodForm X) (x : X) :
    ∃ a : A, φ x x = star a * a := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (nonneg_and_eq_zero_iff φ x).1

open Filter Topology in
/-- The bimodule is complete for the norm `‖x‖ = √‖⟨x, x⟩‖`: a sequence `x k` that is a Cauchy
sequence for this norm, `‖⟨x m - x n, x m - x n⟩‖ → 0`, has a limit `y` for it,
`‖⟨x n - y, x n - y⟩‖ → 0`. Completeness is not asked by the definition; it follows from the
frame, because `A` is complete: the coefficients `⟨u i, x n⟩` converge in `A`, to `a i` say, and
`y = ∑ u i (a i)`. -/
theorem exists_tendsto_of_cauchy (φ : BimodForm X) (x : ℕ → X)
    (hx : Tendsto (fun p : ℕ × ℕ => ‖φ (x p.1 - x p.2) (x p.1 - x p.2)‖) atTop (𝓝 0)) :
    ∃ y : X, Tendsto (fun n => ‖φ (x n - y) (x n - y)‖) atTop (𝓝 0) := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have F := φ.frame
  have hle : ∀ (i : Fin F.n) (z : X), ‖φ (F.u i) z‖ ≤ √‖φ z z‖ := fun i z => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, ← CStarRing.norm_star_mul_self]
    refine CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg _) ?_
    rw [φ.self_eq_sum F z]
    exact Finset.single_le_sum (f := fun j => star (φ (F.u j) z) * φ (F.u j) z)
      (fun j _ => star_mul_self_nonneg _) (Finset.mem_univ i)
  have hc : ∀ i, ∃ a : A, Tendsto (fun k => φ (F.u i) (x k)) atTop (𝓝 a) := fun i => by
    refine cauchySeq_tendsto_of_complete ?_
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hx
    rw [Real.sqrt_zero] at h0
    refine squeeze_zero (fun p => dist_nonneg) (fun p => ?_) h0
    rw [dist_eq_norm, ← φ.map_sub_right]
    exact hle i _
  choose a ha using hc
  obtain ⟨y, hy⟩ : ∃ y : X, y = ∑ i, ((1 : A) ⊗ₜ[ℂ] op (a i)) • F.u i := ⟨_, rfl⟩
  have hz : ∀ j, Tendsto (fun k => φ (F.u j) (x k - y)) atTop (𝓝 0) := fun j => by
    have h1 : ∀ k, φ (F.u j) (x k - y) = ∑ i, φ (F.u j) (F.u i) * (φ (F.u i) (x k) - a i) :=
      fun k => by
        conv_lhs => rw [hy, ← F.sum_eq (x k), ← Finset.sum_sub_distrib, φ.map_sum_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [φ.map_sub_right, φ.map_rsmul_right, φ.map_rsmul_right, mul_sub]
    have h2 : Tendsto (fun k => ∑ i, φ (F.u j) (F.u i) * (φ (F.u i) (x k) - a i)) atTop
        (𝓝 (∑ i, φ (F.u j) (F.u i) * (a i - a i))) :=
      tendsto_finsetSum _ fun i _ => ((ha i).sub_const (a i)).const_mul _
    simp only [sub_self, mul_zero, Finset.sum_const_zero] at h2
    exact h2.congr fun k => (h1 k).symm
  have h3 : Tendsto (fun k => ‖∑ j, star (φ (F.u j) (x k - y)) * φ (F.u j) (x k - y)‖) atTop
      (𝓝 ‖∑ _j : Fin F.n, star (0 : A) * 0‖) :=
    (tendsto_finsetSum _ fun j _ => (hz j).star.mul (hz j)).norm
  simp only [mul_zero, Finset.sum_const_zero, norm_zero] at h3
  exact ⟨y, h3.congr fun k => by rw [φ.self_eq_sum F]⟩

end Positive

/-! ### Inner products -/

section Form

variable {A : Type u} [CStarAlgebra A] {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}

/-- A C⋆-algebra `A`, as a bimodule over itself, has the inner product `⟨a, b⟩ = a⋆ b`. -/
theorem exists_bimodForm_regularBimod :
    ∃ φ : BimodForm (regularBimod ℂ A),
      ∀ a b : A, φ (regularBimod.equiv ℂ A a) (regularBimod.equiv ℂ A b) = star a * b :=
  ⟨BimodPairing.unit A, BimodPairing.unit_apply⟩

/-- The tensor product over `A` of two bimodules with inner products has the inner product
`⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩`. -/
theorem exists_bimodForm_bimodTensor (φ : BimodForm X) (ψ : BimodForm Y) :
    ∃ χ : BimodForm (bimodTensor X Y), ∀ (x x' : X) (y y' : Y),
      χ (bimodTensor.tmul x y) (bimodTensor.tmul x' y') = ψ y ((φ x x' ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y') :=
  ⟨BimodPairing.tensor φ ψ, BimodPairing.tensor_tmul φ ψ⟩

/-- An inner product on a tensor product of bimodules is determined by its values on the
classes of pure tensors. -/
theorem bimodForm_bimodTensor_ext (χ χ' : BimodForm (bimodTensor X Y))
    (h : ∀ (x x' : X) (y y' : Y), χ (bimodTensor.tmul x y) (bimodTensor.tmul x' y') =
      χ' (bimodTensor.tmul x y) (bimodTensor.tmul x' y')) (s t : bimodTensor X Y) :
    χ s t = χ' s t := by
  refine BimodPairing.tensor_induction₂ (fun s t => χ s t) (fun s t => χ' s t)
    (fun s s' t => χ.map_add_left s s' t) (fun s s' t => χ'.map_add_left s s' t) (fun x y t => ?_)
    s t
  induction t using bimodTensor.induction with
  | h x' y' => exact h x x' y y'
  | hadd t t' ht ht' => rw [χ.map_add_right, χ'.map_add_right, ht, ht']

/-- The inner product is non-degenerate. -/
theorem eq_of_forall_apply_eq (φ : BimodForm X) {x x' : X} (h : ∀ y, φ x y = φ x' y) :
    x = x' :=
  φ.ext_left h

/-- The inner product is additive in its first variable too; the definition asks for
additivity in the second variable only. -/
theorem map_add_left (φ : BimodForm X) (x y z : X) : φ (x + y) z = φ x z + φ y z :=
  φ.map_add_left x y z

/-- The inner product is conjugate linear in its first variable: `⟨x a, y⟩ = a⋆ ⟨x, y⟩` for
`a` in `A`, and `⟨c x, y⟩ = c̄ ⟨x, y⟩` for a scalar `c`. -/
theorem map_smul_left (φ : BimodForm X) (x y : X) (a : A) (c : ℂ) :
    φ (((1 : A) ⊗ₜ[ℂ] op a) • x) y = star a * φ x y ∧ φ (c • x) y = star c • φ x y :=
  ⟨φ.map_rsmul_left x y a, φ.map_smul_left c x y⟩

/-- The inner product is linear over the scalars in its second variable:
`⟨x, c y⟩ = c ⟨x, y⟩`. -/
theorem map_smul_right (φ : BimodForm X) (c : ℂ) (x y : X) : φ x (c • y) = c • φ x y :=
  φ.map_smul_right c x y

/-- Every map of bimodules has exactly one adjoint for given inner products. -/
theorem existsUnique_adjoint (φ : BimodForm X) (ψ : BimodForm Y) (f : X ⟶ Y) :
    ∃! g : Y ⟶ X, ∀ (y : Y) (x : X), φ (g.hom y) x = ψ y (f.hom x) :=
  ⟨BimodPairing.adjoint φ ψ f, BimodPairing.adjoint_apply_left φ ψ f,
    fun _ hg => BimodPairing.eq_adjoint hg⟩

/-- The map `(a, b) ↦ -(a⋆ b)` is not an inner product on a C⋆-algebra that is not zero: it is
additive, right linear, hermitian and compatible with the left action, but it is negative, so it
has no frame. -/
theorem not_exists_bimodForm_neg [Nontrivial A] :
    ¬ ∃ φ : BimodForm (regularBimod ℂ A),
      ∀ a b : A, φ (regularBimod.equiv ℂ A a) (regularBimod.equiv ℂ A b) = -(star a * b) := by
  rintro ⟨φ, hφ⟩
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have h := (nonneg_and_eq_zero_iff φ (regularBimod.equiv ℂ A 1)).1
  rw [hφ, star_one, one_mul] at h
  exact one_ne_zero (le_antisymm (neg_nonneg.1 h) zero_le_one)

/-- The zero map is not an inner product on a bimodule that is not zero. -/
theorem not_exists_bimodForm_zero [Nontrivial X] :
    ¬ ∃ φ : BimodForm X, ∀ x y : X, φ x y = 0 := by
  rintro ⟨φ, hφ⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (φ.ext_left fun z => by rw [hφ, hφ])

/-- The bilinear pairing `(a, b) ↦ a b` of the complex numbers is not an inner product on the
complex numbers as a bimodule over themselves: it is symmetric, not hermitian. -/
theorem not_exists_bimodForm_mul :
    ¬ ∃ φ : BimodForm (regularBimod ℂ ℂ),
      ∀ a b : ℂ, φ (regularBimod.equiv ℂ ℂ a) (regularBimod.equiv ℂ ℂ b) = a * b := by
  rintro ⟨φ, hφ⟩
  have h := φ.star_apply (regularBimod.equiv ℂ ℂ Complex.I) (regularBimod.equiv ℂ ℂ 1)
  rw [hφ, hφ, mul_one, one_mul] at h
  have h2 := congrArg Complex.im h
  norm_num at h2

/-- The pairing `(a, b) ↦ -(a b)` of the complex numbers, with the frame `i`, satisfies every law
of an inner product for the identity as involution of the complex numbers. It is not an inner
product on the complex numbers as a bimodule over themselves: the involution of the C⋆-algebra
of the complex numbers is the conjugation, for which the pairing is not hermitian. -/
theorem not_exists_bimodForm_neg_mul :
    ¬ ∃ φ : BimodForm (regularBimod ℂ ℂ),
      ∀ a b : ℂ, φ (regularBimod.equiv ℂ ℂ a) (regularBimod.equiv ℂ ℂ b) = -(a * b) := by
  rintro ⟨φ, hφ⟩
  have h := φ.star_apply (regularBimod.equiv ℂ ℂ Complex.I) (regularBimod.equiv ℂ ℂ 1)
  rw [hφ, hφ, mul_one, one_mul] at h
  have h2 := congrArg Complex.im h
  norm_num at h2

/-- An inner product is a structure on a bimodule, not a property of it: the algebra, as a
bimodule over itself, also has the inner product `⟨a, b⟩ = 4 a⋆ b`, with the frame `1 / 2`. -/
theorem exists_bimodForm_regularBimod_four :
    ∃ φ : BimodForm (regularBimod ℂ A), ∀ a b : A,
      φ (regularBimod.equiv ℂ A a) (regularBimod.equiv ℂ A b) = (4 : ℂ) • (star a * b) :=
  ⟨(BimodPairing.unit A).four, fun a b => by
    rw [BimodPairing.four_apply, BimodPairing.unit_apply]⟩

/-- A bimodule with an inner product is finitely generated as a right module: a frame generates
it. -/
theorem exists_generators (φ : BimodForm X) :
    ∃ (n : ℕ) (u : Fin n → X), ∀ x : X, ∃ c : Fin n → A,
      x = ∑ i, ((1 : A) ⊗ₜ[ℂ] op (c i)) • u i :=
  ⟨φ.frame.n, φ.frame.u, fun x => ⟨fun i => φ (φ.frame.u i) x, (φ.frame.sum_eq x).symm⟩⟩

/-- A bimodule with an inner product is, as a right module, a direct summand of a free module of
finite rank: for a frame `u` with `n` elements, the map `x ↦ (⟨u i, x⟩)` from `X` to `A ^ n` and
the map `(c i) ↦ ∑ u i (c i)` from `A ^ n` to `X` are additive and right `A`-linear, and the
second is a left inverse of the first. -/
theorem exists_rightInverse (φ : BimodForm X) :
    ∃ (n : ℕ) (i : X → Fin n → A) (p : (Fin n → A) → X), (∀ x, p (i x) = x) ∧
      (∀ x y, i (x + y) = i x + i y) ∧
      (∀ x (a : A), i (((1 : A) ⊗ₜ[ℂ] op a) • x) = fun k => i x k * a) ∧
      (∀ c d, p (c + d) = p c + p d) ∧
      ∀ c (a : A), p (fun k => c k * a) = ((1 : A) ⊗ₜ[ℂ] op a) • p c := by
  refine ⟨φ.frame.n, fun x k => φ (φ.frame.u k) x,
    fun c => ∑ k, ((1 : A) ⊗ₜ[ℂ] op (c k)) • φ.frame.u k, φ.frame.sum_eq,
    fun x y => funext fun k => φ.map_add_right _ x y,
    fun x a => funext fun k => φ.map_rsmul_right _ x a, fun c d => ?_, fun c a => ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.add_apply, MulOpposite.op_add, tmul_add]
    exact Module.add_smul _ _ _
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bimodTensor.rsmul_rsmul]

end Form

/-! ### The Hilbert space of a bimodule with an inner product -/

section Hilbert

open scoped ComplexOrder

variable {A : Type u} [CStarAlgebra A] {X : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}

/-- Let `τ` be a positive and faithful linear functional on the algebra that commutes with the
involutions, such as the trace of a factor of type II₁. For an inner product with a finite frame
on a bimodule `X`, the scalars `τ ⟨x, y⟩` are an inner product on the complex vector space `X`
in Mathlib's sense: hermitian, conjugate linear in the first variable, positive and definite. -/
theorem exists_innerProductSpaceCore (τ : A →ₗ[ℂ] ℂ)
    (hpos : ∀ a : A, 0 ≤ τ (star a * a)) (hfaithful : ∀ a : A, τ (star a * a) = 0 → a = 0)
    (hstar : ∀ a : A, τ (star a) = star (τ a)) (φ : BimodForm X) :
    ∃ c : InnerProductSpace.Core ℂ X, ∀ x y : X, c.inner x y = τ (φ x y) := by
  have hsum : ∀ x : X, τ (φ x x) = ∑ i, τ (star (φ (φ.frame.u i) x) * φ (φ.frame.u i) x) :=
    fun x => by rw [φ.self_eq_sum φ.frame, map_sum]
  refine ⟨{ inner := fun x y => τ (φ x y)
            conj_inner_symm := fun x y => ?_
            re_inner_nonneg := fun x => ?_
            add_left := fun x y z => ?_
            smul_left := fun x y r => ?_
            definite := fun x h => ?_ }, fun _ _ => rfl⟩
  · show star (τ (φ y x)) = τ (φ x y)
    rw [← hstar, φ.star_apply]
  · show 0 ≤ (τ (φ x x)).re
    rw [hsum]
    exact (Complex.nonneg_iff.1 (Finset.sum_nonneg fun i _ => hpos _)).1
  · show τ (φ (x + y) z) = τ (φ x z) + τ (φ y z)
    rw [φ.map_add_left, map_add]
  · show τ (φ (r • x) y) = star r * τ (φ x y)
    rw [φ.map_smul_left, map_smul, smul_eq_mul]
  · have h' : τ (φ x x) = 0 := h
    rw [hsum] at h'
    have h0 : ∀ i, φ (φ.frame.u i) x = 0 := fun i =>
      hfaithful _ ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hpos _).1 h' i
        (Finset.mem_univ i))
    exact φ.ext_right fun y => by
      rw [← φ.frame.sum_eq y, φ.map_sum_left, φ.map_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [φ.map_rsmul_left, φ.map_rsmul_left, h0, φ.map_zero_right]

/-- For the scalar product `τ ⟨x, y⟩`, the left action of `a⋆` is the adjoint of the left
action of `a`. -/
theorem apply_lsmul_eq (τ : A →ₗ[ℂ] ℂ) (φ : BimodForm X) (a : A) (x y : X) :
    τ (φ ((a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x) y) = τ (φ x ((star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y)) := by
  rw [φ.map_lsmul_left]

/-- For the scalar product `τ ⟨x, y⟩` of a trace `τ`, the right action of `a⋆` is the adjoint of
the right action of `a`. -/
theorem apply_rsmul_eq_of_trace (τ : A →ₗ[ℂ] ℂ) (htr : ∀ a b : A, τ (a * b) = τ (b * a))
    (φ : BimodForm X) (a : A) (x y : X) :
    τ (φ (((1 : A) ⊗ₜ[ℂ] op a) • x) y) = τ (φ x (((1 : A) ⊗ₜ[ℂ] op (star a)) • y)) := by
  rw [φ.map_rsmul_left, φ.map_rsmul_right, htr]

/-- Over the complex numbers, an inner product with a finite frame on a bimodule is an inner
product on a complex vector space in Mathlib's sense. -/
theorem exists_innerProductSpaceCore_complex {X : ModuleCat.{0} (ℂ ⊗[ℂ] ℂᵐᵒᵖ)}
    (φ : BimodForm X) : ∃ c : InnerProductSpace.Core ℂ X, ∀ x y : X, c.inner x y = φ x y :=
  exists_innerProductSpaceCore LinearMap.id (fun a => star_mul_self_nonneg a)
    (fun a h => by simpa using h) (fun _ => rfl) φ

/-- Over the complex numbers, a bimodule with an inner product with a finite frame is a vector
space of finite dimension, spanned by the frame. -/
theorem finite_complex {X : ModuleCat.{0} (ℂ ⊗[ℂ] ℂᵐᵒᵖ)} (φ : BimodForm X) :
    Module.Finite ℂ X := by
  refine ⟨?_⟩
  have h : (⊤ : Submodule ℂ X) = Submodule.span ℂ (Set.range φ.frame.u) := by
    refine (eq_top_iff.2 fun x _ => ?_).symm
    rw [← φ.frame.sum_eq x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have e : ((1 : ℂ) ⊗ₜ[ℂ] op (φ (φ.frame.u i) x)) • φ.frame.u i =
        (φ (φ.frame.u i) x) • φ.frame.u i := by
      rw [bimodTensor.base_smul_eq_rsmul]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  rw [h]
  exact Submodule.fg_span (Set.finite_range _)

/-- Over the complex numbers the inner product of an element that is not zero with itself is a
positive real number. -/
theorem self_pos_complex {X : ModuleCat.{0} (ℂ ⊗[ℂ] ℂᵐᵒᵖ)} (φ : BimodForm X) {x : X}
    (hx : x ≠ 0) : 0 < φ x x :=
  lt_of_le_of_ne (nonneg_and_eq_zero_iff φ x).1
    fun h => hx ((nonneg_and_eq_zero_iff φ x).2.1 h.symm)

end Hilbert

/-! ### The bimodule of a subfactor -/

section Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For factors `N ≤ M` of type II₁ with `[M : N] < ∞`, with the trace `τ` of `M` and the
conditional expectation `E` of `M` onto `N` that preserves it, the `N`-`N`-bimodule `M` has the
inner product `⟨x, y⟩ = E (x⋆ y)` with values in `N`, a C⋆-algebra with the operator norm and the
adjoint of operators; a Pimsner–Popa basis is a frame. -/
theorem exists_bimodForm_subfactor (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (τ : (H →L[ℂ] H) → ℂ) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
      (φ : @BimodForm _ (comapCStarAlgebra N M)
        (inclusionBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)).toModuleCat),
      IsConditionalExpectation N M τ E ∧ ∀ x y : ↥M.toSubalgebra,
        (((φ (inclusionBimodule.equiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) x)
          (inclusionBimodule.equiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) y) :
            ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) : ↥M.toSubalgebra) :
              H →L[ℂ] H) = E (star (x : H →L[ℂ] H) * (y : H →L[ℂ] H)) := by
  have hdata := exists_algebraic_data N M hN hM hNM hfin
  obtain ⟨τ, E₀, n, b₀, r, -, hpp, hE₀star, -, -, -, E, b, bs, tr, hE, hbc, hbsc, -, hEN, -,
    hEr, hb, -, -, -, -⟩ := hdata
  let _ : StarRing ↥M.toSubalgebra :=
    starRingOfStarMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have hEstar : ∀ x : ↥M.toSubalgebra, E (star x) = star (E x) := fun x =>
    Subtype.ext ((hE (star x)).trans ((hE₀star x x.2).trans (congrArg star (hE x).symm)))
  have hbs : ∀ j, bs j = star (b j) := fun j =>
    Subtype.ext ((hbsc j).trans (congrArg star (hbc j).symm))
  have hform := exists_bimodForm_inclusionBimodule
    (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (star_mem_comap N M) hEN hEr hEstar b
    (fun x => by simpa only [hbs] using hb x)
  obtain ⟨φ, hφ⟩ := hform
  refine ⟨τ, E₀, φ, hpp.isConditionalExpectation, fun x y => ?_⟩
  rw [hφ, hE]
  rfl

end Subfactor

end Subfactor.InnerProductBimoduleSanity
