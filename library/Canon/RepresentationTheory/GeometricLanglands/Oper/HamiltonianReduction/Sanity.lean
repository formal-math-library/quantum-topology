import Canon.RepresentationTheory.GeometricLanglands.Oper.HamiltonianReduction
import Canon.AlgebraicGeometry.DModule.OrderFiltration
import Canon.RingTheory.FilteredRing.AssociatedGraded
import Mathlib.Algebra.Polynomial.Derivation

noncomputable section

open TensorProduct HahnSeries
open scoped Polynomial

namespace HamiltonianReductionSanity

section Higgs

/-- On a point (`X = S = Spec k`) every element of `Λ^Higgs` is a scalar, so a
`Λ^Higgs`-module is a vector space with zero Higgs field (`T(X/S) = 0`). Fails for the absolute
tangent `Der_ℤ`.
Catalogue: rt-con-dolbeault-higgs-sheaf-differential-operators. -/
theorem higgsDiffOp_point_surjective (k : Type*) [CommRing k] :
    Function.Surjective (algebraMap k (Algebra.HiggsDiffOp k k)) := by
  have h0 (D : Derivation k k k) : D = 0 := Derivation.ext fun a => by
    simpa using D.map_algebraMap a
  intro a
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨r, rfl⟩
  | ι D => exact ⟨0, by rw [h0 D, map_zero, map_zero]⟩
  | mul a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r * s, map_mul _ _ _⟩
  | add a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r + s, map_add _ _ _⟩

/-- Non-degeneracy: on the line `Spec k[x]` over `Spec k` the vector field `∂ₓ` is a nonzero
element of `Λ^Higgs`. Fails for derivations over the wrong base (`Der_{k[x]} = 0`).
Catalogue: rt-con-dolbeault-higgs-sheaf-differential-operators. -/
theorem higgsDiffOp_derivative_ne_zero (k : Type*) [CommRing k] [Nontrivial k] :
    (SymmetricAlgebra.ι _ _ Polynomial.derivative' : Algebra.HiggsDiffOp k k[X]) ≠ 0 := by
  let f : Derivation k k[X] k[X] →ₗ[k[X]] k[X] :=
    { toFun := fun D => D Polynomial.X, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  intro h
  have := congrArg (SymmetricAlgebra.lift f) h
  rw [SymmetricAlgebra.lift_ι_apply, map_zero] at this
  simp [f] at this

/-- Characterisation: `Λ^Higgs` is commutative, so the components of a Higgs field commute
(`θ ∧ θ = 0`). Fails for the tensor algebra of `T(X/S)`.
Catalogue: rt-con-dolbeault-higgs-sheaf-differential-operators. -/
theorem higgsDiffOp_mul_comm (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (a b : Algebra.HiggsDiffOp R A) : a * b = b * a :=
  mul_comm a b

end Higgs

section Rees

variable {R Λ : Type*} [CommRing R] [Ring Λ] [Algebra R Λ] (F : ℕ → Submodule R Λ)

/-- Characterisation (fibre at `τ = 0`): the constant term of a section of `Λ^R` lies in `Λ_0`,
when `Λ_0` is a subalgebra. Fails for generators `τⁿ λ` with `λ ∈ Λ_{n+1}`, and for `Λ^R = Λ[τ]`.
Catalogue: rt-con-deformation-lambda-associated-graded-lambda-r. -/
theorem coeff_zero_mem (h1 : ∀ r, algebraMap R Λ r ∈ F 0)
    (hmul : ∀ a ∈ F 0, ∀ b ∈ F 0, a * b ∈ F 0) {p : Λ[X]}
    (hp : p ∈ Algebra.deformationToGraded Λ F) : p.coeff 0 ∈ F 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n, l, hl, rfl⟩ := hx
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; exact hl
    · exact zero_mem _
  | algebraMap r => rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]; exact h1 r
  | add x y _ _ hx hy => rw [Polynomial.coeff_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [Polynomial.mul_coeff_zero]; exact hmul _ hx _ hy

/-- Characterisation (fibre at `τ = 0` contains `Gr_0 = Λ_0`): `λ ∈ Λ_0` is a constant section of
`Λ^R`. Fails for generators `τⁿ λ` with `λ ∈ Λ_{n+1}`.
Catalogue: rt-con-deformation-lambda-associated-graded-lambda-r. -/
theorem C_mem {l : Λ} (hl : l ∈ F 0) : Polynomial.C l ∈ Algebra.deformationToGraded Λ F :=
  Algebra.subset_adjoin ⟨0, l, hl, by rw [Polynomial.monomial_zero_left]⟩

/-- Characterisation (fibre at `τ = 1` is `Λ`): each `λ ∈ Λ_n` is the value at `τ = 1` of a section
of `Λ^R`. Fails for `Λ^R` the constant family `R[τ]`.
Catalogue: rt-con-deformation-lambda-associated-graded-lambda-r. -/
theorem exists_eval_one {n : ℕ} {l : Λ} (hl : l ∈ F n) :
    ∃ q ∈ Algebra.deformationToGraded Λ F, q.eval 1 = l :=
  ⟨Polynomial.monomial n l, Algebra.subset_adjoin ⟨n, l, hl, rfl⟩, by
    rw [Polynomial.eval_monomial, one_pow, mul_one]⟩

/-- Agreement with the existing Canon notion: for a ring filtration (`IsRingFiltration`), `Λ^R`
is the Rees ring `FilteredRing.rees` of `Canon.RingTheory.FilteredRing.AssociatedGraded`,
`{Σ τⁿ λ_n : λ_n ∈ Λ_n}`.
Fails for generators `τⁿ λ` with `λ ∈ Λ_{n+1}`, and for `Λ^R = Λ[τ]`.
See more: simpson-moduli-i, p. 86-87.
Catalogue: rt-con-deformation-lambda-associated-graded-lambda-r. -/
theorem deformationToGraded_eq_rees {F_lt : ℕ → AddSubgroup Λ}
    [IsRingFiltration (fun n => (F n).toAddSubgroup) F_lt] (p : Λ[X]) :
    p ∈ Algebra.deformationToGraded Λ F ↔
      p ∈ FilteredRing.rees (fun n => (F n).toAddSubgroup) := by
  constructor
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨n, l, hl, rfl⟩ := hx
      intro m
      rw [Polynomial.coeff_monomial]
      split_ifs with h
      · subst h; exact hl
      · exact zero_mem _
    | algebraMap r =>
      intro m
      rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
      split_ifs with h
      · subst h
        rw [Algebra.algebraMap_eq_smul_one]
        exact (F 0).smul_mem r (SetLike.one_mem_graded (fun n => (F n).toAddSubgroup))
      · exact zero_mem (F m)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro hp
    rw [p.as_sum_support]
    exact Subalgebra.sum_mem _ fun n _ => Algebra.subset_adjoin ⟨n, p.coeff n, hp n, rfl⟩

end Rees

section ReesDiffOp

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The order filtration `D_A^n` of `D_A` (`DModule.OrderFiltration`) as `k`-submodules. -/
def diffOpOrderSubmodule (n : ℕ) : Submodule k (Algebra.diffOp k A) where
  carrier := Algebra.diffOpOrderFiltration k A n
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' c P hP := by
    change (c • P.1) ∈ Algebra.diffOpOrderLT (AlgHom.id k A) (n + 1)
    rw [← algebraMap_smul A c P.1]
    exact Submodule.smul_mem _ _ hP

/-- Test (fibre at `τ = 1`): for `Λ = Λ^DR = D_A` with its order filtration, evaluation at
`τ = 1` maps `Λ^R` onto `D_A`. Fails for `Λ^R` the constant family `R[τ]`.
Catalogue: rt-con-deformation-lambda-associated-graded-lambda-r. -/
theorem deformationToGraded_diffOp_eval_one_surjective :
    Function.Surjective (fun p : Algebra.deformationToGraded (Algebra.diffOp k A)
      (diffOpOrderSubmodule k A) => (p : (Algebra.diffOp k A)[X]).eval 1) := by
  rintro ⟨D, hD⟩
  induction hD using Submodule.iSup_induction' with
  | mem m P hP =>
    rcases m with _ | n
    · rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hP
      subst hP
      exact ⟨0, by simp; rfl⟩
    · obtain ⟨q, hq, h⟩ := exists_eval_one (diffOpOrderSubmodule k A) (n := n)
        (l := (⟨P, _⟩ : Algebra.diffOp k A)) hP
      exact ⟨⟨q, hq⟩, h⟩
  | zero => exact ⟨0, by simp; rfl⟩
  | add P Q hP hQ ihP ihQ =>
    obtain ⟨p, hp⟩ := ihP
    obtain ⟨q, hq⟩ := ihQ
    exact ⟨p + q, by simp only [Subalgebra.coe_add, Polynomial.eval_add] at *; rw [hp, hq]; rfl⟩

/-- Test (fibre at `τ = 0`, not proved): for `A` smooth over `k` of characteristic `0` and
`Λ = D_A` with its order filtration, `Λ^R/(τ) ≅ Λ^Higgs = Sym_A(Der_k A)`. The quotient is by the
two-sided ideal `τ Λ^R` (`τ ∈ Λ^R` is central), not by `τ Λ[τ] ∩ Λ^R`. Stated as a `Prop`: it is
the theorem `gr D_A ≅ Sym Θ_A` for smooth `A`.
Catalogue: rt-con-deformation-lambda-associated-graded-lambda-r. -/
def DiffOpReesFibreZeroTest (k A : Type*) [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] : Prop :=
  Nonempty (RingQuot (fun p q : Algebra.deformationToGraded (Algebra.diffOp k A)
      (diffOpOrderSubmodule k A) => ∃ r : Algebra.deformationToGraded (Algebra.diffOp k A)
        (diffOpOrderSubmodule k A),
        (p : (Algebra.diffOp k A)[X]) = (q : (Algebra.diffOp k A)[X]) +
          Polynomial.X * (r : (Algebra.diffOp k A)[X])) ≃+*
    Algebra.HiggsDiffOp k A)

variable (k : Type*) [CommRing k]

/-- On the line, `[∂ₓ, b]` is multiplication by `b'`. -/
theorem commutator_derivative (b : k[X]) :
    Algebra.diffOpCommutator (AlgHom.id k k[X]) Polynomial.derivative b =
      LinearMap.mulLeft k (Polynomial.derivative b) := LinearMap.ext fun x => by
  simp [Algebra.diffOpCommutator, Polynomial.derivative_mul]

/-- `∂ₓ` has order `< 2`. -/
theorem derivative_mem_diffOpOrderLT_two :
    Polynomial.derivative ∈ Algebra.diffOpOrderLT (AlgHom.id k k[X]) 2 := fun b c => by
  rw [commutator_derivative, Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
  exact LinearMap.ext fun x => by simp [Algebra.diffOpCommutator, mul_left_comm]

/-- `∂ₓ` as an element of `D_{k[x]}`. -/
def derivDiffOp : Algebra.diffOp k k[X] :=
  ⟨Polynomial.derivative, Submodule.mem_iSup_of_mem 2 (derivative_mem_diffOpOrderLT_two k)⟩

/-- `∂ₓ ∈ D^1`. -/
theorem derivDiffOp_mem_one : derivDiffOp k ∈ diffOpOrderSubmodule k k[X] 1 :=
  derivative_mem_diffOpOrderLT_two k

/-- `∂ₓ ∉ D^0` (`[∂ₓ, x] = 1`). -/
theorem derivDiffOp_not_mem_zero [Nontrivial k] :
    derivDiffOp k ∉ diffOpOrderSubmodule k k[X] 0 := by
  intro h
  have h1 := congrArg (fun f : k[X] →ₗ[k] k[X] => f 1) ((Submodule.mem_bot _).1 (h Polynomial.X))
  change Algebra.diffOpCommutator (AlgHom.id k k[X]) Polynomial.derivative Polynomial.X 1 = 0 at h1
  simp [commutator_derivative] at h1

/-- Non-instance: for `Λ = D_{k[x]}` with its order filtration, `τ ∂ₓ ∈ Λ^R` but the constant
section `∂ₓ ∉ Λ^R`, so `Λ^R ≠ Λ[τ]`. Fails for `Λ^R = Λ[τ]` and for generators `τⁿ λ` with
`λ ∈ Λ_{n+1}`.
Catalogue: rt-con-deformation-lambda-associated-graded-lambda-r. -/
theorem C_derivDiffOp_not_mem [Nontrivial k] :
    Polynomial.C (derivDiffOp k) ∉
        Algebra.deformationToGraded (Algebra.diffOp k k[X]) (diffOpOrderSubmodule k k[X]) ∧
      Polynomial.monomial 1 (derivDiffOp k) ∈
        Algebra.deformationToGraded (Algebra.diffOp k k[X]) (diffOpOrderSubmodule k k[X]) := by
  refine ⟨fun h => derivDiffOp_not_mem_zero k ?_, ?_⟩
  swap
  · exact Algebra.subset_adjoin ⟨1, derivDiffOp k, derivDiffOp_mem_one k, rfl⟩
  have hF := Algebra.isRingFiltration_diffOpOrderFiltration k k[X]
  have h1 : (1 : Algebra.diffOp k k[X]) ∈ diffOpOrderSubmodule k k[X] 0 :=
    hF.toGradedOne.one_mem
  have hmul (a : Algebra.diffOp k k[X]) (ha : a ∈ diffOpOrderSubmodule k k[X] 0)
      (b : Algebra.diffOp k k[X]) (hb : b ∈ diffOpOrderSubmodule k k[X] 0) :
      a * b ∈ diffOpOrderSubmodule k k[X] 0 :=
    hF.toGradedMul.mul_mem (i := 0) (j := 0) ha hb
  have h1' (r : k) : algebraMap k (Algebra.diffOp k k[X]) r ∈ diffOpOrderSubmodule k k[X] 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r h1
  have key : (Polynomial.C (derivDiffOp k)).coeff 0 ∈ diffOpOrderSubmodule k k[X] 0 :=
    coeff_zero_mem _ h1' hmul h
  rwa [Polynomial.coeff_C_zero] at key

end ReesDiffOp

section Classical

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- Degenerate: for `π = id` (`Y = S`), `Θ_{S/S} = 0` and `I^cl = 0`. Fails if `Θ_{S/Y}` is all of
`Θ_S` or `I^cl` is generated by all of `Θ_S`.
Catalogue: rt-con-ideal-i-cl-s-sym-y. -/
theorem classicalIdeal_self : Algebra.classicalIdeal k A A = ⊥ := by
  rw [Algebra.classicalIdeal, Ideal.span_eq_bot]
  rintro _ ⟨ξ, hξ, rfl⟩
  have : ξ = 0 := Derivation.ext fun a => by simpa using hξ a
  rw [this, map_zero]

/-- Degenerate: for `Y` a point every vector field is vertical, `ξ ∈ I^cl`. Fails if `Θ_{S/Y}` is
taken to be `0`.
Catalogue: rt-con-ideal-i-cl-s-sym-y. -/
theorem ι_mem_classicalIdeal_point (ξ : Derivation k A A) :
    SymmetricAlgebra.ι A _ ξ ∈ Algebra.classicalIdeal k A k :=
  Ideal.subset_span ⟨ξ, fun b => ξ.map_algebraMap b, rfl⟩

/-- Non-instance: `I^cl` is proper (`π_S* Sym Θ_Y ≠ 0`): it lies in the augmentation ideal. Fails
if `I^cl` also contains functions on `S`.
Catalogue: rt-con-ideal-i-cl-s-sym-y. -/
theorem one_not_mem_classicalIdeal [Nontrivial A] (B : Type*) [CommRing B] [Algebra B A] :
    (1 : SymmetricAlgebra A (Derivation k A A)) ∉ Algebra.classicalIdeal k A B := by
  intro h
  have hle : Algebra.classicalIdeal k A B ≤ RingHom.ker
      (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra A (Derivation k A A) →ₐ[A] A) := by
    rw [Algebra.classicalIdeal, Ideal.span_le]
    rintro _ ⟨ξ, -, rfl⟩
    exact SymmetricAlgebra.algebraMapInv_ι ξ
  have h1 := hle h
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- Agreement: for a scalar tower `k → B → A`, `Θ_{S/Y}` is Mathlib's `Derivation B A A` (the
`B`-derivations), embedded by `Derivation.restrictScalars`. Fails if the vertical condition is
dropped (every `k`-derivation vertical).
Catalogue: rt-con-ideal-i-cl-s-sym-y. -/
theorem mem_relativeTangent_iff {B : Type*} [CommRing B] [Algebra k B] [Algebra B A]
    [IsScalarTower k B A] (ξ : Derivation k A A) :
    ξ ∈ Algebra.relativeTangent k A B ↔ ∃ d : Derivation B A A, d.restrictScalars k = ξ := by
  constructor
  · intro hξ
    let l : A →ₗ[B] A :=
      { toFun := ⇑ξ
        map_add' := ξ.map_add
        map_smul' := fun b a => by
          change ξ (b • a) = b • ξ a
          rw [Algebra.smul_def, ξ.leibniz, hξ b, smul_zero, add_zero, smul_eq_mul,
            ← Algebra.smul_def] }
    exact ⟨⟨l, ξ.map_one_eq_zero, ξ.leibniz⟩, rfl⟩
  · rintro ⟨d, rfl⟩ b
    exact d.map_algebraMap b

/-- Characterisation: `{a, ξ} = -ξ(a)` (the Hamiltonian vector field of `a` is vertical). Fails for
the opposite sign of `{ξ, a}`.
Catalogue: rt-con-poisson-normalizer-p-i-cl. -/
theorem br_algebraMap_ι (P : Algebra.TangentPoissonBracket k A) (a : A) (ξ : Derivation k A A) :
    P.br (algebraMap A _ a) (SymmetricAlgebra.ι A _ ξ) = -algebraMap A _ (ξ a) := by
  rw [P.antisymm, P.vec_fun]

/-- Two brackets agree on `{f, ·}` for `f` a function or a vector field. -/
theorem br_gen_eq (P Q : Algebra.TangentPoissonBracket k A)
    (f : SymmetricAlgebra A (Derivation k A A))
    (hf : (∃ a, f = algebraMap A _ a) ∨ ∃ ξ, f = SymmetricAlgebra.ι A _ ξ)
    (g : SymmetricAlgebra A (Derivation k A A)) : P.br f g = Q.br f g := by
  induction g using SymmetricAlgebra.induction with
  | algebraMap b =>
    rcases hf with ⟨a, rfl⟩ | ⟨ξ, rfl⟩
    · rw [P.fun_fun, Q.fun_fun]
    · rw [P.vec_fun, Q.vec_fun]
  | ι η =>
    rcases hf with ⟨a, rfl⟩ | ⟨ξ, rfl⟩
    · rw [P.antisymm, P.vec_fun, Q.antisymm, Q.vec_fun]
    · rw [P.vec_vec, Q.vec_vec]
  | mul g h hg hh => rw [P.leibniz, Q.leibniz, hg, hh]
  | add g h hg hh => rw [map_add, map_add, hg, hh]

/-- Characterisation: the usual bracket on `Sym Θ_S` is unique (`Sym Θ_S` is generated by `A` and
`Θ_S`), so the normaliser `P̃` does not depend on `P`. Fails if a generator value (`{a, b}`,
`{ξ, a}` or `{ξ, η}`) or the Leibniz rule is dropped from the structure.
Catalogue: rt-con-poisson-normalizer-p-i-cl. -/
theorem tangentPoissonBracket_unique (P Q : Algebra.TangentPoissonBracket k A) :
    P.br = Q.br := by
  refine AddMonoidHom.ext fun f => AddMonoidHom.ext fun g => ?_
  induction f using SymmetricAlgebra.induction generalizing g with
  | algebraMap a => exact br_gen_eq k A P Q _ (.inl ⟨a, rfl⟩) g
  | ι ξ => exact br_gen_eq k A P Q _ (.inr ⟨ξ, rfl⟩) g
  | mul f f' hf hf' =>
    have e (h : SymmetricAlgebra A (Derivation k A A))
        (hh : ∀ g, P.br h g = Q.br h g) (g) : P.br g h = Q.br g h := by
      rw [P.antisymm, Q.antisymm, hh]
    rw [P.antisymm, Q.antisymm (f * f') g, P.leibniz, Q.leibniz, e f hf, e f' hf']
  | add f f' hf hf' =>
    rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hf, hf']

/-- Characterisation: functions pulled back from `Y` normalise `I^cl`. Fails for the Poisson
centraliser `{f, I^cl} = 0` in place of the normaliser.
Catalogue: rt-con-poisson-normalizer-p-i-cl. -/
theorem algebraMap_mem_normalizer {B : Type*} [CommRing B] [Algebra B A]
    (P : Algebra.TangentPoissonBracket k A) (b : B) :
    algebraMap A _ (algebraMap B A b) ∈ P.normalizer B := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ξ, hξ, rfl⟩ := hx
    rw [P.antisymm, P.vec_fun, hξ b, map_zero, neg_zero]
    exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x hx' hx =>
    rw [smul_eq_mul, P.leibniz]
    exact add_mem (Ideal.mul_mem_left _ _ hx') (Ideal.mul_mem_left _ _ hx)

/-- Non-instance: on the line `Spec k[x] → pt`, the coordinate `x` does not normalise `I^cl`
(`{x, ∂ₓ} = -1`). Fails for `P̃` the whole of `Sym Θ_S`.
Catalogue: rt-con-poisson-normalizer-p-i-cl. -/
theorem X_not_mem_normalizer (k : Type*) [CommRing k] [Nontrivial k]
    (P : Algebra.TangentPoissonBracket k k[X]) :
    algebraMap k[X] _ Polynomial.X ∉ P.normalizer k := by
  intro h
  have hmem := h _ (ι_mem_classicalIdeal_point k k[X] Polynomial.derivative')
  rw [P.antisymm, P.vec_fun, Polynomial.derivative'_apply, Polynomial.derivative_X, map_one] at hmem
  have h1 := neg_mem hmem
  rw [neg_neg] at h1
  exact one_not_mem_classicalIdeal k k[X] k h1

end Classical

section Modes

variable (σ k : Type*) [CommRing k]

/-- The substitution `u_{i,n} ↦ 0` for `n > N`, `u_{i,n} ↦ u_{i,n}` otherwise. -/
def killAbove (N : ℤ) : MvPolynomial (σ × ℤ) k →ₐ[k] MvPolynomial (σ × ℤ) k :=
  MvPolynomial.aeval fun i => if N < i.2 then 0 else MvPolynomial.X i

/-- `killAbove N` kills `I_N`. -/
theorem killAbove_of_mem {N : ℤ} {q : MvPolynomial (σ × ℤ) k}
    (hq : q ∈ MvPolynomial.modeIdeal σ k N) : killAbove σ k N q = 0 := by
  have : MvPolynomial.modeIdeal σ k N ≤ RingHom.ker (killAbove σ k N) := by
    rw [MvPolynomial.modeIdeal, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    simp [killAbove, show N < i.2 from hi]
  exact this hq

/-- `killAbove N` fixes polynomials in the `u_{i,n}`, `n ≤ N`. -/
theorem killAbove_eq_self {N : ℤ} {q : MvPolynomial (σ × ℤ) k} (hq : ∀ i ∈ q.vars, i.2 ≤ N) :
    killAbove σ k N q = q := by
  have := MvPolynomial.hom_congr_vars (f₁ := (killAbove σ k N).toRingHom)
    (f₂ := RingHom.id _) (p₁ := q) (p₂ := q)
    (RingHom.ext fun r => by simp [killAbove]) (fun i hi _ => by
      simp [killAbove, not_lt.2 (hq i hi)]) rfl
  simpa using this

/-- Every polynomial involves finitely many modes. -/
theorem exists_upperBound (q : MvPolynomial (σ × ℤ) k) : ∃ N : ℤ, ∀ i ∈ q.vars, i.2 ≤ N :=
  ⟨∑ i ∈ q.vars, |i.2|, fun _ hi => (le_abs_self _).trans (Finset.single_le_sum
    (f := fun j : σ × ℤ => |j.2|) (fun _ _ => abs_nonneg _) hi)⟩

/-- `I_N ⊆ I_M` forces `M ≤ N` (over a nonzero `k`, `σ` nonempty). -/
theorem le_of_modeIdeal_le [Nontrivial k] (i : σ) {N M : ℤ}
    (h : MvPolynomial.modeIdeal σ k N ≤ MvPolynomial.modeIdeal σ k M) : M ≤ N := by
  by_contra hlt
  have hmem := h (Ideal.subset_span ⟨(i, M), show N < M by omega, rfl⟩)
  have := killAbove_of_mem σ k hmem
  simp [killAbove] at this

variable {σ k}

/-- The partial sums `Σ_{0 ≤ n ≤ N} u_{i,n}`. -/
def partialSum (i : σ) (N : ℤ) : MvPolynomial (σ × ℤ) k :=
  ∑ n ∈ Finset.Icc 0 N, MvPolynomial.X (i, n)

/-- `Σ_{0 ≤ n ≤ N} u_{i,n} - Σ_{0 ≤ n ≤ M} u_{i,n} ∈ I_M` for `M ≤ N`. -/
theorem partialSum_sub_mem (i : σ) {N M : ℤ} (h : M ≤ N) :
    partialSum (k := k) i N - partialSum i M ∈ MvPolynomial.modeIdeal σ k M := by
  have hs : Finset.Icc 0 M = (Finset.Icc 0 N).filter (fun n => ¬ M < n) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_filter, not_lt]; omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 0 N) (fun n => M < n)
    (fun n => (MvPolynomial.X (i, n) : MvPolynomial (σ × ℤ) k))
  rw [partialSum, partialSum, hs, ← hsplit, add_sub_cancel_right]
  exact Ideal.sum_mem _ fun n hn => Ideal.subset_span ⟨(i, n), (Finset.mem_filter.1 hn).2, rfl⟩

/-- The convergent sum `Σ_{n ≥ 0} u_{i,n}` in `Fun Conn(Σ)_{D×}`. -/
def tailSum [Nontrivial k] (i : σ) : MvPolynomial.modeCompletion σ k :=
  ⟨fun N => Ideal.Quotient.mk _ (partialSum i N), fun _ _ h =>
    (Ideal.Quotient.factor_mk h _).trans
      (Ideal.Quotient.eq.2 (partialSum_sub_mem i (le_of_modeIdeal_le σ k i h)))⟩

variable (σ k)

/-- Degenerate: for `ℓ = 0` (no generators) `Fun Conn(Σ)_{D×}` is `k`. Fails for the product
`∏_N k[u]/I_N` without the compatibility condition.
Catalogue: rt-def-topological-algebra-fun-conn-d. -/
theorem modeCompletion_empty (x : MvPolynomial.modeCompletion Empty k) :
    ∃ c : k, x = algebraMap k _ c := by
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (x.1 0)
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Empty × ℤ) q
  have hI (N : ℤ) : MvPolynomial.modeIdeal Empty k N = ⊥ := by
    rw [MvPolynomial.modeIdeal, Ideal.span_eq_bot]
    rintro _ ⟨i, -, rfl⟩
    exact i.1.elim
  refine ⟨c, Subtype.ext (funext fun N => ?_)⟩
  have h := x.2 0 N (by rw [hI, hI])
  rw [← h, ← hq]
  rfl

/-- Characterisation: `k[u_{i,n}] → Fun Conn(Σ)_{D×}` is injective (the ideals `I_N` meet in `0`).
Fails for the evaluation of all modes at `0` in place of the completion map.
Catalogue: rt-def-topological-algebra-fun-conn-d. -/
theorem toModeCompletion_injective : Function.Injective (MvPolynomial.toModeCompletion σ k) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨N, hN⟩ := exists_upperBound σ k q
  have h : Ideal.Quotient.mk (MvPolynomial.modeIdeal σ k N) q = 0 :=
    congrFun (congrArg Subtype.val hq) N
  rw [Ideal.Quotient.eq_zero_iff_mem] at h
  rw [← killAbove_eq_self σ k hN]
  exact killAbove_of_mem σ k h

/-- `I_M ⊆ I_N` for `N ≤ M`. -/
theorem modeIdeal_anti {N M : ℤ} (h : N ≤ M) :
    MvPolynomial.modeIdeal σ k M ≤ MvPolynomial.modeIdeal σ k N :=
  Ideal.span_mono (Set.image_mono fun i (hi : M < i.2) => show N < i.2 by omega)

/-- Characterisation: `k[u_{i,n}]` is dense in `Fun Conn(Σ)_{D×}` for its inverse-limit topology.
Fails for the full product `∏_N k[u]/I_N` (no compatibility condition).
Catalogue: rt-def-topological-algebra-fun-conn-d. -/
theorem toModeCompletion_denseRange : DenseRange (MvPolynomial.toModeCompletion σ k) := by
  let _ : ∀ N, TopologicalSpace (MvPolynomial (σ × ℤ) k ⧸ MvPolynomial.modeIdeal σ k N) :=
    fun _ => ⊥
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, hu, hIV⟩ := isOpen_pi_iff.1 hV x.1 hx
  obtain ⟨N, hN⟩ := I.exists_le
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (x.1 N)
  refine ⟨MvPolynomial.toModeCompletion σ k q, hIV fun a ha => ?_, q, rfl⟩
  have hle : a ≤ N := hN a ha
  have h := x.2 _ a (modeIdeal_anti σ k hle)
  change Ideal.Quotient.mk _ q ∈ u a
  rw [← Ideal.Quotient.factor_mk (modeIdeal_anti σ k hle), hq]
  exact h ▸ (hu a ha).2

/-- Non-instance: `Σ_{n ≥ 0} u_{i,n}` converges in `Fun Conn(Σ)_{D×}` but is not a polynomial, so
the completion is not `k[u_{i,n}]`. Fails for the completion in the printed direction, as we read it
(`I_N = (u_{i,n} : n < N)`), where this sum does not converge.
Catalogue: rt-def-topological-algebra-fun-conn-d. -/
theorem tailSum_not_mem_range [Nontrivial k] (i : σ) :
    tailSum (k := k) i ∉ Set.range (MvPolynomial.toModeCompletion σ k) := by
  rintro ⟨q, hq⟩
  obtain ⟨N₀, hN₀⟩ := exists_upperBound σ k q
  have key (N : ℤ) (hN : N₀ ≤ N) : q = partialSum i N := by
    have h : Ideal.Quotient.mk (MvPolynomial.modeIdeal σ k N) q =
        Ideal.Quotient.mk _ (partialSum i N) := congrFun (congrArg Subtype.val hq) N
    rw [Ideal.Quotient.eq] at h
    have h2 := killAbove_of_mem σ k h
    rw [map_sub, killAbove_eq_self σ k (fun j hj => (hN₀ j hj).trans hN), sub_eq_zero] at h2
    rw [h2, partialSum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [killAbove, not_lt.2 (Finset.mem_Icc.1 hn).2]
  obtain ⟨m, hm1, hm2⟩ : ∃ m, N₀ ≤ m ∧ 0 ≤ m := ⟨max N₀ 0, le_max_left _ _, le_max_right _ _⟩
  have hI : Finset.Icc 0 (m + 1) = insert (m + 1) (Finset.Icc 0 m) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplit : partialSum (k := k) i (m + 1) = MvPolynomial.X (i, m + 1) + partialSum i m := by
    rw [partialSum, partialSum, hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have h := (key (m + 1) (by omega)).symm.trans (key m hm1)
  rw [hsplit] at h
  simp at h

/-- Characterisation: evaluation at a point of `Conn(Σ)_{D×}` is continuous. For `u` with
`u_{i,n} = 0` for `n ≥ M` (a point `u_i(t) = Σ u_{i,n} t^{-n-1}` of `𝔥((t))`), `I_M` lies in the
kernel of evaluation at `u`. Fails for the printed ideals, as we read them, `(u_{i,n} : n < N)`, where no
`I_N` lies in the kernel at `u_{i,n} = 1` (`n < 0`), the regular connection `u_i(t) = 1/(1 - t)`.
Catalogue: rt-def-topological-algebra-fun-conn-d. -/
theorem modeIdeal_le_ker_eval (u : σ × ℤ → k) (M : ℤ) (hu : ∀ i : σ × ℤ, M ≤ i.2 → u i = 0) :
    MvPolynomial.modeIdeal σ k M ≤ RingHom.ker (MvPolynomial.eval u) := by
  rw [MvPolynomial.modeIdeal, Ideal.span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact (RingHom.mem_ker).2 (by rw [MvPolynomial.eval_X]; exact hu i (le_of_lt hi))

end Modes

section Conn

variable (k : Type*) [Field k] {g : Type*} [LieRing g] [LieAlgebra k g]
  (Φ : LinearMap.BilinForm k g)

/-- The function `1 ⊗ x` on `Conn_𝔤` takes the value `Res Φ(x, y) t⁻¹dt = Φ(x, y)` at the
connection `d + (t⁻¹ ⊗ y) dt`. Fails for the `dt/t` convention (`coeff₀`) and for the pairing
taken in the order `(η, u)` (non-symmetric `Φ`).
Catalogue: rt-con-poisson-manifold-conn-g-connections-trivial-g-bundle-punctur. -/
theorem connectionEval_residue (x y : g) :
    LieAlgebra.connectionEval k Φ (SymmetricAlgebra.ι k _ ((1 : LaurentSeries k) ⊗ₜ x))
      (single (-1) (1 : k) ⊗ₜ y) = Φ x y := by
  simp [LieAlgebra.connectionEval, LieAlgebra.loopResidueForm,
    LinearMap.BilinForm.tensorDistrib_tmul]

/-- Agreement: the value of `u` at `η` is `CoadjointDual`'s point `connectionFunctional η` of the
level-one dual, evaluated on `u`.
Catalogue: rt-con-poisson-manifold-conn-g-connections-trivial-g-bundle-punctur. -/
theorem connectionEval_eq_connectionFunctional [CharZero k] (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) (u η : LieAlgebra.formalLoopAlgebra k g) :
    LieAlgebra.connectionEval k Φ (SymmetricAlgebra.ι k _ u) η =
      (LieAlgebra.connectionFunctional k Φ hΦ hΦs η).1 (LieAlgebra.ofProd _ (u, 0)) := by
  simp [LieAlgebra.connectionEval, LieAlgebra.loopResidueForm, LieAlgebra.connectionFunctional]

/-- The derivation extending `f` restricts to `f`. -/
theorem extendDerivation_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] SymmetricAlgebra R M) (m : M) :
    SymmetricAlgebra.extendDerivation f (SymmetricAlgebra.ι R M m) = f m := by
  simp [SymmetricAlgebra.extendDerivation]

/-- `{x, y} = β x y` on generators. -/
theorem biderivation_ι_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (β : M →ₗ[R] M →ₗ[R] SymmetricAlgebra R M) (x y : M) :
    SymmetricAlgebra.biderivation β (SymmetricAlgebra.ι R M x) (SymmetricAlgebra.ι R M y) =
      β x y := by
  simp [SymmetricAlgebra.biderivation, extendDerivation_ι]

/-- `E(a tⁿ) = n a tⁿ`. -/
theorem eulerDerivation_single (n : ℤ) (a : k) :
    LaurentSeries.eulerDerivation k (single n a) = single n ((n : k) * a) := by
  ext m
  change (m : k) * (single n a).coeff m = _
  by_cases h : m = n
  · subst h; simp
  · simp [coeff_single_of_ne h]

/-- On `Conn_𝔤`, `{t ⊗ x, t⁻¹ ⊗ y} = 1 ⊗ [x, y] + Φ(x, y)`: the central term
`Res Φ(d(t) x, t⁻¹ y) = Φ(x, y)` of the level-one hyperplane. Fails for the Kirillov–Kostant bracket
of `𝔤((t))*` (no central term) and for a sign-flipped cocycle.
Catalogue: rt-con-poisson-manifold-conn-g-connections-trivial-g-bundle-punctur. -/
theorem connectionBracket_t_tinv [CharZero k] (hΦ : Φ.lieInvariant g) (hΦs : Φ.IsSymm)
    (x y : g) :
    LieAlgebra.connectionBracket k Φ hΦ hΦs
      (SymmetricAlgebra.ι k _ ((single 1 (1 : k) : LaurentSeries k) ⊗ₜ x))
      (SymmetricAlgebra.ι k _ ((single (-1) (1 : k) : LaurentSeries k) ⊗ₜ y)) =
      SymmetricAlgebra.ι k _ ((1 : LaurentSeries k) ⊗ₜ ⁅x, y⁆) + algebraMap k _ (Φ x y) := by
  rw [LieAlgebra.connectionBracket, LieAlgebra.levelOneKirillovKostantBracket, biderivation_ι_ι]
  simp [LieAlgebra.kacMoodyCocycle, LinearMap.BilinForm.tensorDistrib_tmul,
    LaurentSeries.residuePairing, LaurentSeries.constantPairing, eulerDerivation_single,
    single_mul_single]

/-- Degenerate: on constant loops there is no central term, `{1 ⊗ x, 1 ⊗ y} = 1 ⊗ [x, y]`. Fails
for a cocycle pairing by the constant term in place of the residue.
Catalogue: rt-con-poisson-manifold-conn-g-connections-trivial-g-bundle-punctur. -/
theorem connectionBracket_const [CharZero k] (hΦ : Φ.lieInvariant g) (hΦs : Φ.IsSymm) (x y : g) :
    LieAlgebra.connectionBracket k Φ hΦ hΦs (SymmetricAlgebra.ι k _ ((1 : LaurentSeries k) ⊗ₜ x))
      (SymmetricAlgebra.ι k _ ((1 : LaurentSeries k) ⊗ₜ y)) =
      SymmetricAlgebra.ι k _ ((1 : LaurentSeries k) ⊗ₜ ⁅x, y⁆) := by
  rw [LieAlgebra.connectionBracket, LieAlgebra.levelOneKirillovKostantBracket, biderivation_ι_ι]
  simp [LieAlgebra.kacMoodyCocycle, LinearMap.BilinForm.tensorDistrib_tmul,
    LaurentSeries.residuePairing, LaurentSeries.constantPairing]

variable (g) in
/-- Characterisation: `tⁿ ⊗ x ∈ Conn^reg` for `n ≥ 0`; at `n = 0` fails for the connections
vanishing at `0` (`η ∈ t𝔤[[t]]`).
Catalogue: rt-def-subscheme-conn-g-reg-regular-connections-trivial-g-bundle. -/
theorem single_tmul_mem_regularConnections {n : ℤ} (hn : 0 ≤ n) (x : g) :
    single n (1 : k) ⊗ₜ x ∈ LieAlgebra.regularConnections k g :=
  Submodule.subset_span ⟨single n 1, x, fun m hm => coeff_single_of_ne (by omega), rfl⟩

/-- Non-instance: `d + (t⁻¹ ⊗ x) dt` (a simple pole) is not regular for `x ≠ 0`. Fails for all of
`𝔤((t))` and for connections with at most a simple pole (`t⁻¹𝔤[[t]]`).
Catalogue: rt-def-subscheme-conn-g-reg-regular-connections-trivial-g-bundle. -/
theorem single_neg_one_tmul_not_mem_regularConnections {x : g} (hx : x ≠ 0) :
    single (-1) (1 : k) ⊗ₜ x ∉ LieAlgebra.regularConnections k g := by
  let ψ : LieAlgebra.formalLoopAlgebra k g →ₗ[k] g := (TensorProduct.lid k g).toLinearMap ∘ₗ
    (HahnSeries.coeff.linearMap (R := k) (-1) : LaurentSeries k →ₗ[k] k).rTensor g
  have hle : LieAlgebra.regularConnections k g ≤ LinearMap.ker ψ := by
    rw [LieAlgebra.regularConnections, Submodule.span_le]
    rintro _ ⟨f, y, hf, rfl⟩
    simp [ψ, hf (-1) (by norm_num)]
  intro h
  have h0 := hle h
  simp [ψ] at h0
  exact hx h0

/-- Characterisation: the basepoint `d + p₋₁ dt` lies on the level set `μ⁻¹(χ)`. Fails for the
level `χ = 0` or `χ = -Res Φ(·, p₋₁)`.
Catalogue: rt-con-oper-space-punctured-disc-hamiltonian-reduction. -/
theorem one_tmul_mem_operLevelSet (n : LieSubalgebra k g) (p : g) :
    (1 : LaurentSeries k) ⊗ₜ p ∈ LieAlgebra.operLevelSet k Φ n p := fun _ _ _ => rfl

/-- Non-instance: the trivial connection `d` is not on the level set when `Φ(x, p₋₁) ≠ 0` for some
`x ∈ 𝔫`. Fails for the unconstrained space of connections and for the `dt/t` convention.
Catalogue: rt-con-oper-space-punctured-disc-hamiltonian-reduction. -/
theorem zero_not_mem_operLevelSet {n : LieSubalgebra k g} {p x : g} (hx : x ∈ n)
    (hxp : Φ x p ≠ 0) :
    (0 : LieAlgebra.formalLoopAlgebra k g) ∉ LieAlgebra.operLevelSet k Φ n p := by
  intro h
  have h0 := h (single (-1) 1) x hx
  simp [LieAlgebra.loopResidueForm, LinearMap.BilinForm.tensorDistrib_tmul] at h0
  exact hxp (by first | exact h0 | exact h0.symm)

/-- Characterisation: the level set is a translate `p₋₁ + 𝔫((t))^⊥`, not a point: `1 ⊗ p₋₁ + f ⊗ h`
lies on it whenever `Φ(𝔫, h) = 0`. Fails for the level `χ = 0` and for the single point
`1 ⊗ p₋₁`.
Catalogue: rt-con-oper-space-punctured-disc-hamiltonian-reduction. -/
theorem operLevelSet_add (n : LieSubalgebra k g) (p h : g) (hh : ∀ x ∈ n, Φ x h = 0)
    (f : LaurentSeries k) :
    (1 : LaurentSeries k) ⊗ₜ p + f ⊗ₜ h ∈ LieAlgebra.operLevelSet k Φ n p := by
  intro f' x hx
  simp [LieAlgebra.loopResidueForm, LinearMap.BilinForm.tensorDistrib_tmul, hh x hx]

/-- The identity acts trivially by the gauge action. -/
theorem gaugeAction_one {Γ : Type*} [Group Γ] (A : LieAlgebra.LoopGroupAction k g Γ)
    (η : LieAlgebra.formalLoopAlgebra k g) : A.gaugeAction 1 η = η := by
  have hmc1 : A.mc 1 = 0 := by
    have h := A.mc_mul 1 1
    rw [mul_one, inv_one, map_one, LinearEquiv.coe_one, id_eq] at h
    exact left_eq_add.mp h
  simp [LieAlgebra.LoopGroupAction.gaugeAction, hmc1]

/-- Degenerate: reducing by the trivial group identifies nothing. Fails for the quotient by all of
`Γ` in place of `N`.
Catalogue: rt-con-oper-space-punctured-disc-hamiltonian-reduction. -/
theorem operReduction_mk_injective_bot {Γ : Type*} [Group Γ] (A : LieAlgebra.LoopGroupAction k g Γ)
    (n : LieSubalgebra k g) (p : g) (a b : LieAlgebra.operLevelSet k Φ n p)
    (hab : (Quot.mk _ a : LieAlgebra.OperReduction k Φ A ⊥ n p) = Quot.mk _ b) : a = b := by
  have h := Quot.eqvGen_exact hab
  clear hab
  induction h with
  | rel x y hxy =>
    obtain ⟨γ, hγ, hxy⟩ := hxy
    rw [Subgroup.mem_bot] at hγ
    subst hγ
    exact Subtype.ext (by rw [← hxy, gaugeAction_one])
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The trivial loop-group action (`Ad = 1`, `mc = 0`). -/
def trivialLoopGroupAction (Γ : Type*) [Group Γ] : LieAlgebra.LoopGroupAction k g Γ where
  Ad := 1
  map_lie _ _ _ := rfl
  killingForm_Ad _ _ _ := rfl
  mc _ := 0
  mc_mul _ _ := by simp
  euler_Ad _ u := by simp; exact zero_lie u

/-- Degenerate: for the trivial action, reducing by any `N` identifies nothing: identifications
come from gauge moves, not from `N` alone. Fails for a quotient by `𝔫((t))`-translations.
Catalogue: rt-con-oper-space-punctured-disc-hamiltonian-reduction. -/
theorem operReduction_mk_injective_trivial {Γ : Type*} [Group Γ] (N : Subgroup Γ)
    (n : LieSubalgebra k g) (p : g) (a b : LieAlgebra.operLevelSet k Φ n p)
    (hab : (Quot.mk _ a : LieAlgebra.OperReduction k Φ (trivialLoopGroupAction k Γ) N n p) =
      Quot.mk _ b) : a = b := by
  have h := Quot.eqvGen_exact hab
  clear hab
  induction h with
  | rel x y hxy =>
    obtain ⟨γ, -, hxy⟩ := hxy
    refine Subtype.ext (hxy ▸ ?_)
    simp [LieAlgebra.LoopGroupAction.gaugeAction, trivialLoopGroupAction]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Characterisation: points of the level set related by a gauge transformation in `N` define the
same oper. Fails for the level set itself (no quotient).
Catalogue: rt-con-oper-space-punctured-disc-hamiltonian-reduction. -/
theorem operReduction_mk_eq {Γ : Type*} [Group Γ] (A : LieAlgebra.LoopGroupAction k g Γ)
    (N : Subgroup Γ) (n : LieSubalgebra k g) (p : g) {γ : Γ} (hγ : γ ∈ N)
    (η η' : LieAlgebra.operLevelSet k Φ n p) (h : A.gaugeAction γ η = η') :
    (Quot.mk _ η : LieAlgebra.OperReduction k Φ A N n p) = Quot.mk _ η' :=
  Quot.sound ⟨γ, hγ, h⟩

end Conn

end HamiltonianReductionSanity
