import Canon.RepresentationTheory.Soergel.GradedRing
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

open Module
open scoped TensorProduct

universe u v

namespace GradedRingSanity

/-- For the grading with `V` in degree two, `R₀ = k`, `R₁ = 0` and `R₂ = V`. -/
theorem doubledGrading_zero_one_two (k M : Type*) [CommRing k] [AddCommGroup M] [Module k M] :
    SymmetricAlgebra.doubledGrading k M 0 =
        LinearMap.range (Algebra.linearMap k (SymmetricAlgebra k M)) ∧
      SymmetricAlgebra.doubledGrading k M 1 = ⊥ ∧
      SymmetricAlgebra.doubledGrading k M 2 = LinearMap.range (SymmetricAlgebra.ι k M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SymmetricAlgebra.doubledGrading, if_pos (Nat.even_iff.2 rfl), Nat.zero_div, pow_zero,
      Submodule.one_eq_range]
  · rw [SymmetricAlgebra.doubledGrading, if_neg Nat.not_even_one]
  · rw [SymmetricAlgebra.doubledGrading, if_pos (Nat.even_iff.2 rfl),
      show (2 : ℕ) / 2 = 1 from rfl, pow_one]

/-- Degenerate case: the odd degrees vanish, `R_{2n+1} = 0`. -/
theorem doubledGrading_odd (k M : Type*) [CommRing k] [AddCommGroup M] [Module k M] (n : ℕ) :
    SymmetricAlgebra.doubledGrading k M (2 * n + 1) = ⊥ := by
  rw [SymmetricAlgebra.doubledGrading, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one n))]

/-- `R^{s,r} = R^s ∩ R^r` for `s = (x y)`, `r = (y z)` acting on `k[x, y, z]`. -/
theorem adjacentInvariants_pair (k : Type*) [CommRing k] :
    MvPolynomial.adjacentInvariants k 2 {0, 1} =
      MvPolynomial.adjacentInvariants k 2 {0} ⊓ MvPolynomial.adjacentInvariants k 2 {1} := by
  ext f
  rw [Algebra.mem_inf]
  constructor
  · intro h
    exact ⟨fun g hg ↦ h g (by obtain ⟨i, hi, rfl⟩ := hg; exact ⟨i, Or.inl hi, rfl⟩),
      fun g hg ↦ h g (by obtain ⟨i, hi, rfl⟩ := hg; exact ⟨i, Or.inr hi, rfl⟩)⟩
  · rintro ⟨h₀, h₁⟩ g ⟨i, hi | hi, rfl⟩
    exacts [h₀ _ ⟨i, hi, rfl⟩, h₁ _ ⟨i, hi, rfl⟩]

/-- Non-instance: `x` is not in `R^{s,r}`; it is moved by `s = (x y)`. -/
theorem X_zero_not_mem_adjacentInvariants :
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ∉ MvPolynomial.adjacentInvariants ℚ 2 {0, 1} := by
  intro h
  have h0 := h _ ⟨0, Or.inl rfl, rfl⟩
  rw [MvPolynomial.rename_X, MvPolynomial.X_inj] at h0
  exact absurd h0 (by decide)

section GeometricQuotient

open MvPolynomial

variable (k : Type*) [CommRing k]

/-- In `R₁` the coordinates sum to zero: `x_0 + ⋯ + x_n = 0`. -/
theorem geometricQuotient_sum_X (n : ℕ) :
    ∑ i, algebraMap (MvPolynomial (Fin (n + 1)) k) (GeometricQuotient k n) (X i) = 0 := by
  rw [← map_sum, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, ← esymm_one]
  exact Ideal.subset_span rfl

/-- Degenerate case `n = 0`: `R₁ = k[x]/(x)`, in which `x = 0`. -/
theorem geometricQuotient_zero_X :
    algebraMap (MvPolynomial (Fin 1) k) (GeometricQuotient k 0) (X 0) = 0 := by
  rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by rw [Set.mem_singleton_iff, esymm_one, Fin.sum_univ_one])

/-- Non-instance: for `n = 1`, `R₁ = k[x_0, x_1]/(x_0 + x_1)` is not `k`: `x_0 ≠ 0` in it. -/
theorem geometricQuotient_one_X_ne_zero [Nontrivial k] :
    algebraMap (MvPolynomial (Fin 2) k) (GeometricQuotient k 1) (X 0) ≠ 0 := by
  rw [Ne, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton', esymm_one, Fin.sum_univ_two]
  rintro ⟨a, ha⟩
  have := congrArg (MvPolynomial.eval ![(1 : k), -1]) ha
  simp at this

/-- Characterisation (grading): in `R₁` each `x_i` lies in degree two. -/
theorem geometricQuotient_X_mem_grading_two (n : ℕ) (i : Fin (n + 1)) :
    algebraMap (MvPolynomial (Fin (n + 1)) k) (GeometricQuotient k n) (X i) ∈
      geometricQuotientGrading k n 2 :=
  ⟨X i, isWeightedHomogeneous_X k _ i, rfl⟩

end GeometricQuotient

section Bigraded

variable {k : Type*} [CommRing k] {Y : Type*} [AddCommMonoid Y] [DecidableEq Y] {A : Type*}
  [Ring A]

/-- Non-instance: if some `h_α` has degree `0`, nothing is a finite graded `S_k`-algebra. -/
theorem not_isFiniteBigradedAlgebra_deg_zero [Algebra (MvPolynomial Unit k) A]
    (𝒜 : Y × ℤ → AddSubgroup A) [GradedRing 𝒜] :
    ¬ MvPolynomial.IsFiniteBigradedAlgebra k (fun _ : Unit ↦ (0 : ℤ)) Y A 𝒜 :=
  fun h ↦ lt_irrefl 0 (h.deg_pos ())

variable {Λ : Type*} [Finite Λ] {deg : Λ → ℤ} [Algebra (MvPolynomial Λ k) A]
  {𝒜 : Y × ℤ → AddSubgroup A} [GradedRing 𝒜]

/-- Characterisation: the generator `h_α` lands in bidegree `(0, n_α)`. -/
theorem IsFiniteBigradedAlgebra.algebraMap_X_mem
    (h : MvPolynomial.IsFiniteBigradedAlgebra k deg Y A 𝒜) (α : Λ) :
    algebraMap (MvPolynomial Λ k) A (MvPolynomial.X α) ∈ 𝒜 (0, deg α) :=
  h.algebraMap_mem _ _ (MvPolynomial.isWeightedHomogeneous_X k deg α)

/-- Characterisation: the constants `k ⊆ S_k` land in bidegree `(0, 0)`. -/
theorem IsFiniteBigradedAlgebra.algebraMap_C_mem
    (h : MvPolynomial.IsFiniteBigradedAlgebra k deg Y A 𝒜) (c : k) :
    algebraMap (MvPolynomial Λ k) A (MvPolynomial.C c) ∈ 𝒜 (0, 0) :=
  h.algebraMap_mem _ _ (MvPolynomial.isWeightedHomogeneous_C deg c)

end Bigraded

section BigradedModel

open MvPolynomial

variable (k : Type*) [CommRing k] {Λ : Type*} (deg : Λ → ℤ) (Y : Type*) [AddCommMonoid Y]
  [DecidableEq Y]

/-- The weight `α ↦ (0, n_α) ∈ Y × ℤ`, placing `h_α` in bidegree `(0, n_α)`. -/
def bideg (α : Λ) : Y × ℤ := (0, deg α)

/-- `S_k` graded by `Y × ℤ` with the trivial `Y`-grading, as additive subgroups:
`(S_k)_{(0,i)} = (S_k)_i` and `(S_k)_{(ν,i)} = 0` for `ν ≠ 0`. -/
noncomputable def bigrading (d : Y × ℤ) : AddSubgroup (MvPolynomial Λ k) :=
  (weightedHomogeneousSubmodule k (bideg deg Y) d).toAddSubgroup

/-- The `(Y × ℤ)`-grading of `S_k` is a graded ring (Mathlib's weighted grading). -/
noncomputable instance bigrading.gradedRing : GradedRing (bigrading k deg Y) where
  decompose' := (weightedDecomposition k (bideg deg Y)).decompose'
  left_inv := (weightedDecomposition k (bideg deg Y)).left_inv
  right_inv := (weightedDecomposition k (bideg deg Y)).right_inv
  one_mem := (WeightedHomogeneousSubmodule.gradedMonoid (R := k) (w := bideg deg Y)).one_mem
  mul_mem := (WeightedHomogeneousSubmodule.gradedMonoid (R := k) (w := bideg deg Y)).mul_mem

omit [DecidableEq Y] in
/-- The bi-weight of a monomial is `(0, weight)`. -/
theorem weight_bideg (m : Λ →₀ ℕ) :
    Finsupp.weight (bideg deg Y) m = (0, Finsupp.weight deg m) := by
  induction m using Finsupp.induction_linear with
  | zero => rfl
  | add f g hf hg => simp [hf, hg]
  | single a n => simp [Finsupp.weight_single, bideg]

/-- Characterisation (item 2): `S_k` itself, with positive degrees `n_α` and the trivial
`Y`-grading, is a finite `(Y × ℤ)`-graded `S_k`-algebra. -/
theorem isFiniteBigradedAlgebra_self [Finite Λ] (hdeg : ∀ α, 0 < deg α) :
    IsFiniteBigradedAlgebra k deg Y (MvPolynomial Λ k) (bigrading k deg Y) where
  deg_pos := hdeg
  algebraMap_mem i p hp := by
    intro m hm
    rw [weight_bideg, hp hm]
  finite := Module.Finite.self _

/-- Characterisation (item 2) at a point: `S = ℚ[h_1, h_2]` with `deg h_1 = deg h_2 = 2` (the
doubled grading of `Sym(𝔥^*)`, `𝔥` two-dimensional), graded by `ℤ × ℤ` with the trivial first
grading, is a finite `(ℤ × ℤ)`-graded `S`-algebra over itself (identity structure map, `Y`-grading
concentrated at `0`: a degenerate instance, not the model). -/
theorem polyTwo_isFiniteBigraded :
    IsFiniteBigradedAlgebra ℚ (fun _ : Fin 2 ↦ (2 : ℤ)) ℤ (MvPolynomial (Fin 2) ℚ)
      (bigrading ℚ (fun _ : Fin 2 ↦ (2 : ℤ)) ℤ) :=
  isFiniteBigradedAlgebra_self ℚ _ ℤ fun _ ↦ by norm_num

end BigradedModel

section SquareModel

open MvPolynomial

/-- `S = ℚ[h]`, one variable `h` (`Λ = Unit`). -/
abbrev SquareBase : Type := MvPolynomial Unit ℚ

/-- `A = ℚ[x]`, one variable `x`. -/
abbrev SquareTop : Type := MvPolynomial (Fin 1) ℚ

/-- `ℚ[x]` as a `ℚ[h]`-algebra through `h ↦ x²` (not the identity). -/
noncomputable local instance squareAlgebra : Algebra SquareBase SquareTop :=
  (aeval fun _ : Unit ↦ (X 0 : SquareTop) ^ 2).toRingHom.toAlgebra

theorem squareAlgebra_apply (p : SquareBase) :
    algebraMap SquareBase SquareTop p = aeval (fun _ : Unit ↦ (X 0 : SquareTop) ^ 2) p := rfl

/-- The bi-weight `x ↦ (1, 1) ∈ ZMod 2 × ℤ`. -/
def squareWeight (_ : Fin 1) : ZMod 2 × ℤ := (1, 1)

/-- `ℚ[x]` graded by `ZMod 2 × ℤ`, `x^n` in bidegree `(n mod 2, n)`. -/
noncomputable def squareGrading (d : ZMod 2 × ℤ) : AddSubgroup SquareTop :=
  (weightedHomogeneousSubmodule ℚ squareWeight d).toAddSubgroup

/-- The `(ZMod 2 × ℤ)`-grading of `ℚ[x]` is a graded ring (Mathlib's weighted grading). -/
noncomputable instance squareGrading.gradedRing : GradedRing squareGrading where
  decompose' := (weightedDecomposition ℚ squareWeight).decompose'
  left_inv := (weightedDecomposition ℚ squareWeight).left_inv
  right_inv := (weightedDecomposition ℚ squareWeight).right_inv
  one_mem := (WeightedHomogeneousSubmodule.gradedMonoid (R := ℚ) (w := squareWeight)).one_mem
  mul_mem := (WeightedHomogeneousSubmodule.gradedMonoid (R := ℚ) (w := squareWeight)).mul_mem

/-- The `Y`-grading of the model is not concentrated at `0`: `x` has bidegree `(1, 1)`. -/
theorem X_mem_squareGrading : (X 0 : SquareTop) ∈ squareGrading (1, 1) :=
  isWeightedHomogeneous_X ℚ squareWeight 0

/-- `x` is integral over `ℚ[h]`, a root of `T² - h`. -/
theorem isIntegral_squareTop_X : IsIntegral SquareBase (X 0 : SquareTop) :=
  ⟨Polynomial.X ^ 2 - Polynomial.C (X ()), Polynomial.monic_X_pow_sub_C _ two_ne_zero, by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, squareAlgebra_apply,
      aeval_X, sub_self]⟩

/-- `x` generates `ℚ[x]` as a `ℚ[h]`-algebra. -/
theorem adjoin_squareTop_X : Algebra.adjoin SquareBase (Set.range (X : Fin 1 → SquareTop)) = ⊤ := by
  rw [eq_top_iff]
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : (C a : SquareTop) = algebraMap SquareBase SquareTop (C a) := by
      rw [squareAlgebra_apply, aeval_C]; rfl
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- `ℚ[x]` is finite over `ℚ[h]` (free on `1, x`). -/
theorem squareTop_finite : Module.Finite SquareBase SquareTop := by
  refine ⟨?_⟩
  rw [← Algebra.top_toSubmodule, ← adjoin_squareTop_X]
  refine fg_adjoin_of_finite (Set.finite_range _) ?_
  rintro _ ⟨i, rfl⟩
  rw [Subsingleton.elim i 0]
  exact isIntegral_squareTop_X

/-- The model: `S_k = ℚ[h]` with `deg h = 2` acting on `A = ℚ[x]` by `h ↦ x²`, `A` graded by
`Y × ℤ = ZMod 2 × ℤ` with `x` in bidegree `(1, 1)`, is a finite `(Y × ℤ)`-graded `S_k`-algebra:
`h` lands in bidegree `(2, 2) = (0, 2)`, and `A` is free of rank two over `S_k` (basis `1, x`). The
structure map is not the identity and the `Y`-grading is not concentrated at `0`.
See more: Andersen–Jantzen–Soergel, §E.6, opening paragraphs (a finite graded `S_k`-algebra with
`S_k` a polynomial ring in the `h_α`).
Catalogue: rt-def-finite-graded-s-k-algebra. -/
theorem squareTop_isFiniteBigraded :
    IsFiniteBigradedAlgebra ℚ (fun _ : Unit ↦ (2 : ℤ)) (ZMod 2) SquareTop squareGrading where
  deg_pos _ := by norm_num
  algebraMap_mem i p hp := by
    rw [mem_weightedHomogeneousSubmodule] at hp
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
    | monomial d r hr =>
      show _ ∈ weightedHomogeneousSubmodule ℚ squareWeight (0, i)
      rw [mem_weightedHomogeneousSubmodule, squareAlgebra_apply, aeval_monomial]
      have h := ((isWeightedHomogeneous_X ℚ squareWeight (0 : Fin 1)).pow 2).pow (d ())
      have hd : d = Finsupp.single () (d ()) := by
        refine Finsupp.ext fun u ↦ ?_
        rw [Subsingleton.elim u (), Finsupp.single_eq_same]
      rw [hd, Finsupp.prod_single_index (h := fun _ k ↦ ((X 0 : SquareTop) ^ 2) ^ k)
        (pow_zero _)]
      convert h.C_mul r using 2
      · rfl
      · rw [Prod.smul_fst, Prod.smul_fst, squareWeight, show (2 • (1 : ZMod 2)) = 0 from rfl,
          smul_zero]
      · rw [hd, Finsupp.weight_single] at hr
        rw [← hr, Prod.smul_snd, Prod.smul_snd, squareWeight, two_nsmul]
        rfl
  finite := squareTop_finite

end SquareModel

section Graded

variable (k : Type*) [Field k]

/-- `k` placed in degree `d`. -/
def lineInDegree (d : ℤ) : ℤ → Submodule k k := fun i ↦ if i = d then ⊤ else ⊥

/-- `k[X]` graded by degree, `X^n` in degree `n`. -/
noncomputable def polyGrading (i : ℤ) : Submodule k (Polynomial k) :=
  if 0 ≤ i then LinearMap.range (Polynomial.monomial i.toNat) else ⊥

/-- Characterisation: `k` in degree `d` has graded dimension `v^{-d}` (so `k` in degree `1` has
`v⁻¹`). -/
theorem gradedDim_lineInDegree (d : ℤ) :
    GradedModule.gradedDim (lineInDegree k d) = LaurentPolynomial.T (-d) := by
  rw [GradedModule.gradedDim, finsum_eq_single _ d fun i hi ↦ by
    rw [show lineInDegree k d i = ⊥ from if_neg hi, finrank_bot, zero_smul]]
  rw [show lineInDegree k d d = ⊤ from if_pos rfl, finrank_top, Module.finrank_self, one_smul]

/-- Degenerate case: the zero graded space has graded dimension `0`. -/
theorem gradedDim_bot {V : Type*} [AddCommGroup V] [Module k V] :
    GradedModule.gradedDim (fun _ : ℤ ↦ (⊥ : Submodule k V)) = 0 := by
  simp [GradedModule.gradedDim, finrank_bot]

variable {k}

private theorem finrank_map_eq_zero {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (f : M →ₗ[k] N) (p : Submodule k M) (h : ∀ x ∈ p, f x = 0) :
    finrank k (p.map f) = 0 := by
  rw [show p.map f = ⊥ from eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 fun x hx ↦
    Submodule.mem_comap.2 ((Submodule.mem_bot k).2 (h x hx))), finrank_bot]

private theorem finrank_map_of_injOn {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (f : M →ₗ[k] N) (p : Submodule k M) (h : ∀ x ∈ p, f x = 0 → x = 0) :
    finrank k (p.map f) = finrank k p := by
  have hinj : Function.Injective (f ∘ₗ p.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot k).2 (Subtype.ext (h x x.2 (LinearMap.mem_ker.1 hx)))
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]

private theorem finrank_map_mkQ {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Module k M] [IsScalarTower k A M] (P : Submodule A M) (p : Submodule k M)
    (h : ∀ x ∈ p, x ∈ P → x = 0) : finrank k (p.map (P.mkQ.restrictScalars k)) = finrank k p :=
  finrank_map_of_injOn _ p fun x hx hq ↦ h x hx ((Submodule.Quotient.mk_eq_zero P).1 hq)

private theorem finrank_map_mkQ_eq_zero {A M : Type*} [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (P : Submodule A M)
    (p : Submodule k M) (h : ∀ x ∈ p, x ∈ P) : finrank k (p.map (P.mkQ.restrictScalars k)) = 0 :=
  finrank_map_eq_zero _ p fun x hx ↦ (Submodule.Quotient.mk_eq_zero P).2 (h x hx)

variable (k)

/-- Characterisation: over `k[X]` graded by degree, the free module of rank one generated in
degree `d` has graded rank `v^{-d}` (its quotient by `M R₊` is `k` in degree `d`); `d = 0` gives
`rk R = 1`. -/
theorem gradedRank_polyGrading_shift (d : ℤ) :
    GradedModule.gradedRank (polyGrading k) (fun i ↦ polyGrading k (i - d)) =
      LaurentPolynomial.T (-d) := by
  have hker : Ideal.span (⋃ j > 0, (polyGrading k j : Set (Polynomial k))) ≤
      RingHom.ker (Polynomial.evalRingHom (0 : k)) := by
    refine Ideal.span_le.2 (Set.iUnion₂_subset fun j hj x hx ↦ ?_)
    rw [SetLike.mem_coe, polyGrading, if_pos (le_of_lt hj)] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [SetLike.mem_coe, RingHom.mem_ker, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
      zero_pow (by omega), mul_zero]
  have hp : Ideal.span (⋃ j > 0, (polyGrading k j : Set (Polynomial k))) •
      (⊤ : Submodule (Polynomial k) (Polynomial k)) ≤
        RingHom.ker (Polynomial.evalRingHom (0 : k)) :=
    Submodule.smul_le.2 fun r hr n _ ↦ Ideal.mul_mem_right n _ (hker hr)
  rw [GradedModule.gradedRank, GradedModule.gradedDim, finsum_eq_single _ d]
  · rw [finrank_map_mkQ, sub_self, polyGrading, if_pos le_rfl,
      LinearMap.finrank_range_of_inj (Polynomial.monomial_injective _), Module.finrank_self,
      one_smul]
    intro x hx hqx
    rw [sub_self, polyGrading, if_pos le_rfl] at hx
    obtain ⟨a, rfl⟩ := hx
    have ha : a = 0 := by simpa using hp hqx
    rw [ha, map_zero]
  · intro i hi
    rw [finrank_map_mkQ_eq_zero, zero_smul]
    intro x hx
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hi) with h | h
    · rw [polyGrading, if_neg (not_le.2 h)] at hx
      rw [(Submodule.mem_bot k).1 hx]
      exact zero_mem _
    · rw [← mul_one x]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_iUnion₂.2 ⟨i - d, h, hx⟩))
        Submodule.mem_top

/-- Agreement: over `k` graded trivially (`R₊ = 0`) the graded rank is the graded dimension. -/
theorem gradedRank_trivialGrading {V : Type*} [AddCommGroup V] [Module k V]
    (ℳ : ℤ → Submodule k V) :
    GradedModule.gradedRank (fun i : ℤ ↦ if i = 0 then (⊤ : Submodule k k) else ⊥) ℳ =
      GradedModule.gradedDim ℳ := by
  have hI : Ideal.span
      (⋃ (j : ℤ) (_ : j > 0), ((if j = 0 then ⊤ else ⊥ : Submodule k k) : Set k)) ≤ ⊥ :=
    Ideal.span_le.2 (Set.iUnion₂_subset fun j hj ↦ by rw [if_neg (ne_of_gt hj)])
  have hp : Ideal.span (⋃ (j : ℤ) (_ : j > 0), ((if j = 0 then ⊤ else ⊥ : Submodule k k) : Set k)) •
      (⊤ : Submodule k V) ≤ ⊥ :=
    Submodule.smul_le.2 fun r hr n _ ↦ by
      rw [(Submodule.mem_bot k).1 (hI hr), zero_smul]
      exact zero_mem _
  unfold GradedModule.gradedRank GradedModule.gradedDim
  congr 1
  funext i
  rw [finrank_map_mkQ]
  intro x _ hx
  exact (Submodule.mem_bot k).1 (hp hx)

end Graded

end GradedRingSanity
