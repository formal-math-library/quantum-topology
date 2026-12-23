/-
Tests for the quantum function algebra `O_q(G)` of a quantum group at a parameter that is not a
root of unity.
-/
import Canon.QuantumGroup.FunctionAlgebra
import Canon.QuantumGroup.GenericCategory.Sanity
import Canon.Lemmas.QuantumGroup.FunctionAlgebra.Translates
import Canon.Lemmas.QuantumGroup.FunctionAlgebra.SlTwo
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tests for the quantum function algebra `O_q(G)`

* Elements: every matrix coefficient of a finite-dimensional representation of type 1 is an
  element of `O_q(G)`, and every element is a matrix coefficient of one such representation.  A
  linear functional is an element if and only if it lies in a space of functionals that is
  stable under right translations and is a representation of type 1.  The sign character, which
  spans a stable line, is not an element when `2 ≠ 0`.
* The category `C_q(G)`: over every field the matrix coefficients of the simple modules `V_λ` of
  dominant highest weights are elements; over an algebraically closed field in which `2 ≠ 0`
  the elements are exactly the matrix coefficients of the finite direct sums of modules `V_λ`;
  over `ℂ` they are the matrix coefficients of the objects of `QuantumGroup.genericCategory`.
* Product and unit: the product is the convolution product, so that the value of `f * g` at
  `K_μ` is `f K_μ * g K_μ` and its value at `E_i` is `f E_i * g K_i + f 1 * g E_i`; the unit is
  the counit of the quantum group.
* Coproduct: the coproduct of `f` is a tensor `∑ aᵢ ⊗ bᵢ` with `f (x * y) = ∑ aᵢ x * bᵢ y`, and
  it is the only such tensor; the coproduct of a matrix coefficient is the matrix coproduct
  `Δ u_{ij} = ∑ u_{il} ⊗ u_{lj}`.
* Counit and antipode: the counit is the evaluation at `1`, and the antipode of `f` is `f ∘ S`.
* Quantum `SL₂`, over any field: the matrix coefficients `a`, `b`, `c`, `d` of the
  two-dimensional representation (`IsVectorMatrix`) are elements of `O_q(SL₂)`, they are
  determined by the values of the representation at `E`, `F` and `K_μ`, and they satisfy
  `b a = q a b`, `d c = q c d`, `c a = q a c`, `d b = q b d`, `b c = c b`,
  `a d - q⁻¹ b c = 1` and `d a - q c b = 1`; their coproduct is the matrix coproduct; the
  algebra is not commutative.  The field `ℚ(q)` of rational functions, at the variable, is an
  instance.
-/

namespace QuantumGroup

namespace FunctionAlgebraSanity

open CategoryTheory MonoidalCategory

universe u v

section Elements

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] (q : kˣ)
  [hC : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- Property. Every matrix coefficient of a finite-dimensional representation `M` of type 1 is
an element of `O_q(G)`: for a vector `v` and a linear functional `φ` on `M`, some element of
`O_q(G)` is the functional `x ↦ φ (x • v)`. -/
theorem exists_eq_coeff (M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C)))
    (hM : IsTypeOne q (RootDatum.rootLattice C) (RepModule M.ρ)) (v : M.V)
    (φ : Module.Dual k M.V) :
    ∃ f : functionAlgebra C q, ∀ x : Uq k q (RootDatum.rootLattice C), f.1 x = φ (M.ρ x v) :=
  ⟨⟨WithConv.toConv (M.coeff v φ),
    Hopf.FDRep.toConv_coeff_mem_coeffSpan (P := functionAlgebra.isTypeOne C q) hM v φ⟩,
    fun _ => rfl⟩

/-- Property. An element of `O_q(G)` is determined by its values: two elements that agree as
functionals on the quantum group are equal. -/
theorem ext {f g : functionAlgebra C q}
    (h : ∀ x : Uq k q (RootDatum.rootLattice C), f.1 x = g.1 x) : f = g :=
  Subtype.ext (WithConv.ext (LinearMap.ext h))

/-- Property. Every element of `O_q(G)` is a matrix coefficient of a single finite-dimensional
representation of type 1: it is the functional `x ↦ φ (x • v)` for a vector `v` and a linear
functional `φ` on such a representation. -/
theorem exists_coeff_eq (f : functionAlgebra C q) :
    ∃ (M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C))) (v : M.V) (φ : Module.Dual k M.V),
      IsTypeOne q (RootDatum.rootLattice C) (RepModule M.ρ) ∧
        ∀ x : Uq k q (RootDatum.rootLattice C), f.1 x = φ (M.ρ x v) := by
  obtain ⟨M, j, hM, -, hj, w, hw⟩ := functionAlgebra.exists_injective_of_mem C q f.2
  refine ⟨M, w, Module.Dual.eval k _ 1 ∘ₗ j, hM, fun x => ?_⟩
  change f.1.ofConv x = j (M.ρ x w) 1
  rw [hj, one_mul, hw]

/-- Property (the second description of `O_q(G)`, by translations). A linear functional `f` on
the quantum group is an element of `O_q(G)` if and only if it lies in a space of linear
functionals that is stable under the right translations `ψ ↦ (x ↦ ψ (x * a))` and is, as a
representation of the quantum group, finite-dimensional of type 1: the image of an injective
linear map `j` from such a representation to the linear functionals with
`j (a • v) x = j v (x * a)`. -/
theorem exists_eq_iff_exists_injective
    (f : Module.Dual k (Uq k q (RootDatum.rootLattice C))) :
    (∃ g : functionAlgebra C q, ∀ x, g.1 x = f x) ↔
      ∃ (M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C)))
        (j : M.V →ₗ[k] Module.Dual k (Uq k q (RootDatum.rootLattice C))),
        IsTypeOne q (RootDatum.rootLattice C) (RepModule M.ρ) ∧ Function.Injective j ∧
          (∀ a v x, j (M.ρ a v) x = j v (x * a)) ∧ f ∈ LinearMap.range j := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨M, j, hM, hinj, hj, hmem⟩ := functionAlgebra.exists_injective_of_mem C q g.2
    have hfg : g.1.ofConv = f := LinearMap.ext hg
    exact ⟨M, j, hM, hinj, hj, hfg ▸ hmem⟩
  · rintro ⟨M, j, hM, -, hj, w, rfl⟩
    obtain ⟨g, hg⟩ := exists_eq_coeff C q M hM w (Module.Dual.eval k _ 1 ∘ₗ j)
    refine ⟨g, fun x => (hg x).trans ?_⟩
    change j (M.ρ x w) 1 = j w x
    rw [hj, one_mul]

/-- Non-example. When `2 ≠ 0`, the character of the quantum group that sends `K_μ` to
`(-1) ^ μ_i` and kills the `E_j` and the `F_j` is a linear functional that spans a
one-dimensional space stable under translations, but it is not an element of `O_q(G)`: on that
space `K_i` acts as `-1`, which is not a power of `q`. -/
theorem not_exists_eq_signHom (h2 : (2 : k) ≠ 0) (i : I) :
    ¬ ∃ f : functionAlgebra C q, ∀ x : Uq k q (RootDatum.rootLattice C),
      f.1 x = Uq.signHom q (RootDatum.rootLattice C) (Finsupp.applyAddHom i) x := by
  classical
  rintro ⟨f, hf⟩
  set χ := Uq.signHom q (RootDatum.rootLattice C) (Finsupp.applyAddHom i) with hχ
  obtain ⟨M, j, hM, hinj, hj, w, hw⟩ :=
    (exists_eq_iff_exists_injective C q χ.toLinearMap).1 ⟨f, hf⟩
  have hact : ∀ a, M.ρ a w = χ a • w := by
    intro a
    refine hinj (LinearMap.ext fun x => ?_)
    rw [hj, hw, map_smul, hw, LinearMap.smul_apply]
    change χ (x * a) = χ a • χ x
    rw [map_mul, smul_eq_mul, mul_comm]
  have hw0 : w ≠ 0 := by
    rintro rfl
    have h1 : χ.toLinearMap 1 = 0 := by rw [← hw, map_zero, LinearMap.zero_apply]
    exact one_ne_zero ((map_one χ).symm.trans h1)
  refine hw0 (functionAlgebra.eq_zero_of_K_apply_eq_neg h2 hq.out M.ρ hM
    (μ₀ := Finsupp.single i 1) ?_)
  rw [hact, hχ, Uq.signHom_K]
  simp

end Elements

section Category

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] (q : kˣ)
  [hC : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- Property. The matrix coefficients of a finite-dimensional module `W` of type 1 over the
quantum group, on a space in any universe, are elements of `O_q(G)`: for a vector `v` and a
linear functional `φ` on `W`, some element is the functional `x ↦ φ (x • v)`. -/
theorem exists_eq_smul {W : Type*} [AddCommGroup W] [Module k W]
    [Module (Uq k q (RootDatum.rootLattice C)) W]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) W] [FiniteDimensional k W]
    (hW : IsTypeOne q (RootDatum.rootLattice C) W) (v : W) (φ : Module.Dual k W) :
    ∃ f : functionAlgebra C q, ∀ x : Uq k q (RootDatum.rootLattice C), f.1 x = φ (x • v) := by
  obtain ⟨X, e, he⟩ := Hopf.FDRep.exists_linearEquiv_isRepHom (k := k)
    (A := Uq k q (RootDatum.rootLattice C)) (Algebra.lsmul k k W)
  have hX : IsTypeOne q (RootDatum.rootLattice C) (RepModule X.ρ) :=
    IsTypeOne.of_surjective_linearMap hW (RepModule.equivOfIsRepHom e he).symm.toLinearMap
      (RepModule.equivOfIsRepHom e he).symm.surjective
  obtain ⟨f, hf⟩ := exists_eq_coeff C q X hX (e.symm v) (φ ∘ₗ e.toLinearMap)
  refine ⟨f, fun x => (hf x).trans ?_⟩
  have h1 : e (X.ρ x (e.symm v)) = x • e (e.symm v) := he.apply x (e.symm v)
  change φ (e (X.ρ x (e.symm v))) = φ (x • v)
  rw [h1, e.apply_symm_apply]

/-- Example (the modules `V_λ`). Over every field, the matrix coefficients of the simple module
`V_λ` of a dominant highest weight `λ` are elements of `O_q(G)`. -/
theorem exists_eq_smul_simpleModule {x : I → ℤ} (hx : C.IsDominant x)
    (v : SimpleModule q (RootDatum.rootLattice C) (C.weight x))
    (φ : Module.Dual k (SimpleModule q (RootDatum.rootLattice C) (C.weight x))) :
    ∃ f : functionAlgebra C q, ∀ a : Uq k q (RootDatum.rootLattice C), f.1 a = φ (a • v) := by
  classical
  have hfin := finiteDimensional_simpleModule (k := k) hC.out hq.out hx
  exact exists_eq_smul C q (isTypeOne_simpleModule x) v φ

/-- Property (the category `C_q(G)` of the source). Over an algebraically closed field in which
`2 ≠ 0`, a linear functional on the quantum group is an element of `O_q(G)` if and only if it
is a matrix coefficient `x ↦ φ (x • v)` of a finite direct sum of simple modules `V_λ` of
dominant highest weights. -/
theorem exists_eq_iff_exists_pi_simpleModule [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (f : Module.Dual k (Uq k q (RootDatum.rootLattice C))) :
    (∃ g : functionAlgebra C q, ∀ a, g.1 a = f a) ↔
      ∃ (n : ℕ) (x : Fin n → I → ℤ), (∀ j, C.IsDominant (x j)) ∧
        ∃ (v : (j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (x j)))
          (φ : Module.Dual k
            ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (x j)))),
          ∀ a : Uq k q (RootDatum.rootLattice C), f a = φ (a • v) := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨M, v, φ, hM, hgM⟩ := exists_coeff_eq C q g
    obtain ⟨n, x, hx, e, he⟩ :=
      (exists_isRepHom_pi_simpleModule_iff h2 hC.out hq.out M.ρ).2 hM
    refine ⟨n, x, hx, e v, φ ∘ₗ e.symm.toLinearMap, fun a => ?_⟩
    have h1 : e (M.ρ a v) = a • e v := he.apply a v
    rw [← hg, hgM]
    change φ (M.ρ a v) = φ (e.symm (a • e v))
    rw [← h1, e.symm_apply_apply]
  · rintro ⟨n, x, hx, v, φ, hf⟩
    have hfin : ∀ j, FiniteDimensional k
        (SimpleModule q (RootDatum.rootLattice C) (C.weight (x j))) :=
      fun j => finiteDimensional_simpleModule hC.out hq.out (hx j)
    obtain ⟨g, hg⟩ := exists_eq_smul C q
      (isTypeOne_pi_of_forall _ fun j => isTypeOne_simpleModule (C := C) (q := q) (x j)) v φ
    exact ⟨g, fun a => (hg a).trans (hf a).symm⟩

end Category

section Complex

variable {I : Type v} [Fintype I] (C : CartanDatum I) (q : ℂˣ) [hC : Fact C.IsFiniteType]
  [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- Property (the category `QuantumGroup.genericCategory`). Over `ℂ`, a linear functional on the
quantum group is an element of `O_q(G)` if and only if it is a matrix coefficient
`x ↦ φ (x • v)` of an object of the category `C_q(G)` of `QuantumGroup.genericCategory`, the
finite direct sums of simple modules `V_λ` of dominant highest weights. -/
theorem exists_eq_iff_exists_genericCategory
    (f : Module.Dual ℂ (Uq ℂ q (RootDatum.rootLattice C))) :
    (∃ g : functionAlgebra C q, ∀ a, g.1 a = f a) ↔
      ∃ (X : genericCategory.category C q) (v : X.obj.V) (φ : Module.Dual ℂ X.obj.V),
        ∀ a : Uq ℂ q (RootDatum.rootLattice C), f a = φ (X.obj.ρ a v) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨M, v, φ, hM, hgM⟩ := exists_coeff_eq C q g
    exact ⟨⟨M, (GenericCategorySanity.isSumOfSimples_iff_isTypeOne C q M).2 hM⟩, v, φ,
      fun a => (hg a).symm.trans (hgM a)⟩
  · rintro ⟨X, v, φ, hf⟩
    obtain ⟨g, hg⟩ := exists_eq_coeff C q X.obj
      ((GenericCategorySanity.isSumOfSimples_iff_isTypeOne C q X.obj).1 X.property) v φ
    exact ⟨g, fun a => (hg a).trans (hf a).symm⟩

end Complex

section Algebra

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] (q : kˣ)
  [hC : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- Value. The unit of `O_q(G)` is the counit of the quantum group: its value at `K_μ` is `1`
and its values at `E_i` and at `F_i` are `0`. -/
theorem one_apply (μ : I →₀ ℤ) (i : I) :
    (1 : functionAlgebra C q).1 (Uq.K k q (RootDatum.rootLattice C) μ) = 1 ∧
      (1 : functionAlgebra C q).1 (Uq.E k q (RootDatum.rootLattice C) i) = 0 ∧
      (1 : functionAlgebra C q).1 (Uq.F k q (RootDatum.rootLattice C) i) = 0 :=
  ⟨(Uq.counit_apply _).trans (Uq.counit_K μ), (Uq.counit_apply _).trans (Uq.counit_E i),
    (Uq.counit_apply _).trans (Uq.counit_F i)⟩

/-- Value. The product of `O_q(G)` is the convolution product.  At the group-like element `K_μ`
the value of `f * g` is the product of the values. -/
theorem mul_apply_K (f g : functionAlgebra C q) (μ : I →₀ ℤ) :
    (f * g).1 (Uq.K k q (RootDatum.rootLattice C) μ) =
      f.1 (Uq.K k q (RootDatum.rootLattice C) μ) * g.1 (Uq.K k q (RootDatum.rootLattice C) μ) := by
  change LinearMap.mul' k k (TensorProduct.map f.1.ofConv g.1.ofConv
    (Coalgebra.comul (Uq.K k q (RootDatum.rootLattice C) μ))) = _
  rw [Uq.comul_apply, Uq.comul_K, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- Value. The product of `O_q(G)` is the convolution product.  At `E_i`, whose coproduct is
`E_i ⊗ K_i + 1 ⊗ E_i`, the value of `f * g` is `f E_i * g K_i + f 1 * g E_i`. -/
theorem mul_apply_E (f g : functionAlgebra C q) (i : I) :
    (f * g).1 (Uq.E k q (RootDatum.rootLattice C) i) =
      f.1 (Uq.E k q (RootDatum.rootLattice C) i) *
          g.1 (Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) +
        f.1 1 * g.1 (Uq.E k q (RootDatum.rootLattice C) i) := by
  change LinearMap.mul' k k (TensorProduct.map f.1.ofConv g.1.ofConv
    (Coalgebra.comul (Uq.E k q (RootDatum.rootLattice C) i))) = _
  rw [Uq.comul_apply, Uq.comul_E, map_add, map_add, TensorProduct.map_tmul,
    TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply]

/-- Value. The product of `O_q(G)` is the convolution product.  At `F_i`, whose coproduct is
`F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, the value of `f * g` is `f F_i * g 1 + f K_i⁻¹ * g F_i`. -/
theorem mul_apply_F (f g : functionAlgebra C q) (i : I) :
    (f * g).1 (Uq.F k q (RootDatum.rootLattice C) i) =
      f.1 (Uq.F k q (RootDatum.rootLattice C) i) * g.1 1 +
        f.1 (Uq.K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) *
          g.1 (Uq.F k q (RootDatum.rootLattice C) i) := by
  change LinearMap.mul' k k (TensorProduct.map f.1.ofConv g.1.ofConv
    (Coalgebra.comul (Uq.F k q (RootDatum.rootLattice C) i))) = _
  rw [Uq.comul_apply, Uq.comul_F, map_add, map_add, TensorProduct.map_tmul,
    TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply]

end Algebra

section Coalgebra

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] (q : kˣ)
  [hC : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- Property. The coproduct of `O_q(G)` is the transpose of the multiplication of the quantum
group: the coproduct of `f` is a finite sum `∑ aᵢ ⊗ bᵢ` with `f (x * y) = ∑ aᵢ x * bᵢ y` for
all `x` and `y`. -/
theorem exists_comul_eq_sum (f : functionAlgebra C q) :
    ∃ (n : ℕ) (a b : Fin n → functionAlgebra C q),
      Coalgebra.comul (R := k) f = ∑ i, a i ⊗ₜ[k] b i ∧
        ∀ x y : Uq k q (RootDatum.rootLattice C), f.1 (x * y) = ∑ i, (a i).1 x * (b i).1 y := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (R := k) (Coalgebra.comul (R := k) f)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  have h3 : Coalgebra.comul (R := k) f = ∑ i : Fin n, (e.symm i).1.1 ⊗ₜ[k] (e.symm i).1.2 := by
    rw [hs, ← Finset.sum_coe_sort s]
    exact (Equiv.sum_comp e.symm fun p : s => p.1.1 ⊗ₜ[k] p.1.2).symm
  refine ⟨n, fun i => (e.symm i).1.1, fun i => (e.symm i).1.2, h3, fun x y => ?_⟩
  exact (Hopf.DualSubalgebra.tensor_comul (functionAlgebra.isClosed_subalgebra C q)
    f x y).symm.trans ((congrArg (fun t =>
      Hopf.DualSubalgebra.tensor (functionAlgebra.subalgebra C q) t (x ⊗ₜ[k] y)) h3).trans
    (functionAlgebra.tensor_sum_tmul C q Finset.univ (fun i => (e.symm i).1.1)
      (fun i => (e.symm i).1.2) x y))

/-- Property. The coproduct of `f` is the only tensor with this property: if
`f (x * y) = ∑ aᵢ x * bᵢ y` for all `x` and `y`, then the coproduct of `f` is `∑ aᵢ ⊗ bᵢ`. -/
theorem comul_eq_sum {ι : Type*} (s : Finset ι) (f : functionAlgebra C q)
    (a b : ι → functionAlgebra C q)
    (h : ∀ x y : Uq k q (RootDatum.rootLattice C),
      f.1 (x * y) = ∑ i ∈ s, (a i).1 x * (b i).1 y) :
    Coalgebra.comul (R := k) f = ∑ i ∈ s, a i ⊗ₜ[k] b i :=
  Hopf.DualSubalgebra.comul_eq (functionAlgebra.isClosed_subalgebra C q) fun x y =>
    (functionAlgebra.tensor_sum_tmul C q s a b x y).trans (h x y).symm

/-- Value. The coproduct of a matrix coefficient is the matrix coproduct.  Let `B` be a basis of
a finite-dimensional representation `M`, and let `f`, `aᵢ` and `bᵢ` be elements of `O_q(G)` that
are the matrix coefficients `x ↦ φ (x • v)`, `x ↦ φ (x • Bᵢ)` and `x ↦ Bᵢ* (x • v)`.  Then
`Δ f = ∑ aᵢ ⊗ bᵢ`. -/
theorem comul_coeff {ι : Type*} [Fintype ι]
    (M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C))) (B : Module.Basis ι k M.V) (v : M.V)
    (φ : Module.Dual k M.V) (f : functionAlgebra C q) (a b : ι → functionAlgebra C q)
    (hf : ∀ x, f.1 x = φ (M.ρ x v)) (ha : ∀ i x, (a i).1 x = φ (M.ρ x (B i)))
    (hb : ∀ i x, (b i).1 x = B.coord i (M.ρ x v)) :
    Coalgebra.comul (R := k) f = ∑ i, a i ⊗ₜ[k] b i := by
  refine comul_eq_sum C q Finset.univ f a b fun x y => ?_
  rw [hf, map_mul, Module.End.mul_apply]
  conv_lhs => rw [← B.sum_repr (M.ρ y v)]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, ha, hb, mul_comm]
  rfl

/-- Value. The counit of `O_q(G)` is the evaluation at the unit of the quantum group. -/
theorem counit_apply (f : functionAlgebra C q) : Coalgebra.counit (R := k) f = f.1 1 :=
  rfl

/-- Value. The counit of the matrix coefficient `x ↦ φ (x • v)` is `φ v`. -/
theorem counit_coeff (M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C))) (v : M.V)
    (φ : Module.Dual k M.V) (f : functionAlgebra C q)
    (hf : ∀ x, f.1 x = φ (M.ρ x v)) : Coalgebra.counit (R := k) f = φ v := by
  rw [counit_apply, hf, map_one, Module.End.one_apply]

/-- Value. Elements `u i j` of `O_q(G)` that are the matrix coefficients
`x ↦ Bᵢ* (x • Bⱼ)` of a finite-dimensional representation in a basis `B` form a matrix
corepresentation: `Δ (u i j) = ∑ l, u i l ⊗ u l j`, and the counit of `u i j` is `1` for `i = j`
and `0` otherwise. -/
theorem comul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C))) (B : Module.Basis ι k M.V)
    (u : ι → ι → functionAlgebra C q)
    (hu : ∀ i j x, (u i j).1 x = B.coord i (M.ρ x (B j))) (i j : ι) :
    Coalgebra.comul (R := k) (u i j) = ∑ l, u i l ⊗ₜ[k] u l j ∧
      Coalgebra.counit (R := k) (u i j) = if i = j then 1 else 0 := by
  refine ⟨comul_coeff C q M B (B j) (B.coord i) (u i j) (fun l => u i l) (fun l => u l j)
    (hu i j) (fun l => hu i l) (fun l => hu l j), ?_⟩
  rw [counit_coeff C q M (B j) (B.coord i) (u i j) (hu i j), Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Value. The antipode of `O_q(G)` is the transpose of the antipode `S` of the quantum group:
the antipode of `f` is `f ∘ S`. -/
theorem antipode_apply (f : functionAlgebra C q) (x : Uq k q (RootDatum.rootLattice C)) :
    (HopfAlgebra.antipode k f).1 x = f.1 (HopfAlgebra.antipode k x) :=
  Hopf.DualSubalgebra.val_antipode (functionAlgebra.isClosed_subalgebra C q) f x

/-- Value. The antipode of `f` at `K_μ` is the value of `f` at `K_μ⁻¹`. -/
theorem antipode_apply_K (f : functionAlgebra C q) (μ : I →₀ ℤ) :
    (HopfAlgebra.antipode k f).1 (Uq.K k q (RootDatum.rootLattice C) μ) =
      f.1 (Uq.K k q (RootDatum.rootLattice C) (-μ)) := by
  rw [antipode_apply, Uq.antipode_apply, Uq.antipode_K, MulOpposite.unop_op]

end Coalgebra

section SlTwo

attribute [local instance] GenericCategorySanity.fact_isFiniteType_typeA_one

variable {k : Type u} [Field k] (q : kˣ) [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- The elements `a`, `b`, `c`, `d` of `O_q(SL₂)` are the matrix coefficients of the vector
representation of quantum `𝔰𝔩₂`: the map `x ↦ !![a x, b x; c x, d x]` is a homomorphism of
algebras from the quantum group to the `2 × 2` matrices, and it sends `E` to `!![0, 1; 0, 0]`,
`F` to `!![0, 0; 1, 0]` and `K_μ` to `!![q ^ μ, 0; 0, q ^ (-μ)]`. -/
def IsVectorMatrix (a b c d : functionAlgebra (CartanDatum.typeA 1) q) : Prop :=
  ∃ ρ : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1)) →ₐ[k] Matrix (Fin 2) (Fin 2) k,
    (∀ x, ρ x = !![a.1 x, b.1 x; c.1 x, d.1 x]) ∧
      (∀ i, ρ (Uq.E k q _ i) = !![0, 1; 0, 0] ∧ ρ (Uq.F k q _ i) = !![0, 0; 1, 0]) ∧
        ∀ μ, ρ (Uq.K k q _ μ) = !![((q ^ μ 0 : kˣ) : k), 0; 0, ((q ^ (-μ 0) : kˣ) : k)]

/-- Example (quantum `SL₂`). Over any field, the algebra `O_q(SL₂)` contains the four matrix
coefficients `a`, `b`, `c`, `d` of the vector representation, whose highest weight is the
fundamental weight, and they satisfy the relations of the quantum `2 × 2` matrices of quantum
determinant one: `b a = q a b`, `d c = q c d`, `c a = q a c`, `d b = q b d`, `b c = c b`,
`a d - q⁻¹ b c = 1` and `d a - q c b = 1`. -/
theorem exists_isVectorMatrix :
    ∃ a b c d : functionAlgebra (CartanDatum.typeA 1) q, IsVectorMatrix q a b c d ∧
      b * a = (q : k) • (a * b) ∧ d * c = (q : k) • (c * d) ∧ c * a = (q : k) • (a * c) ∧
      d * b = (q : k) • (b * d) ∧ b * c = c * b ∧
      a * d - (q : k)⁻¹ • (b * c) = 1 ∧ d * a - (q : k) • (c * b) = 1 := by
  have hmem : ∀ i j : Fin 2, SlTwoVector.entry q hq.out i j ∈
      functionAlgebra.subalgebra (CartanDatum.typeA 1) q := fun i j =>
    Hopf.FDRep.toConv_coeff_mem_coeffSpan
      (P := functionAlgebra.isTypeOne (CartanDatum.typeA 1) q)
      (M := SlTwoVector.vectorObj q hq.out) (SlTwoVector.isTypeOne_vectorRep q hq.out) _ _
  refine ⟨⟨_, hmem 0 0⟩, ⟨_, hmem 0 1⟩, ⟨_, hmem 1 0⟩, ⟨_, hmem 1 1⟩,
    ⟨SlTwoVector.matrixRep q hq.out, fun x => ?_,
      fun i => ⟨SlTwoVector.matrixRep_E q hq.out i, SlTwoVector.matrixRep_F q hq.out i⟩,
      SlTwoVector.matrixRep_K q hq.out⟩,
    Subtype.ext (SlTwoVector.entry_zero_one_mul_entry_zero_zero q hq.out),
    Subtype.ext (SlTwoVector.entry_one_one_mul_entry_one_zero q hq.out),
    Subtype.ext (SlTwoVector.entry_one_zero_mul_entry_zero_zero q hq.out),
    Subtype.ext (SlTwoVector.entry_one_one_mul_entry_zero_one q hq.out),
    Subtype.ext (SlTwoVector.entry_zero_one_mul_entry_one_zero q hq.out),
    Subtype.ext (SlTwoVector.entry_zero_zero_mul_entry_one_one_sub q hq.out),
    Subtype.ext (SlTwoVector.entry_one_one_mul_entry_zero_zero_sub q hq.out)⟩
  ext i j
  fin_cases i <;> fin_cases j <;> exact (SlTwoVector.entry_apply_eq q hq.out _ _ x).symm

/-- Property. The matrix coefficients of the vector representation are determined by the
condition `IsVectorMatrix`: two quadruples of elements of `O_q(SL₂)` that satisfy it are
equal. -/
theorem IsVectorMatrix.unique {a b c d a' b' c' d' : functionAlgebra (CartanDatum.typeA 1) q}
    (h : IsVectorMatrix q a b c d) (h' : IsVectorMatrix q a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨ρ, hρ, hEF, hK⟩ := h
  obtain ⟨ρ', hρ', hEF', hK'⟩ := h'
  have e : ρ = ρ' :=
    (SlTwoVector.eq_matrixRep q hq.out (fun i => (hEF i).1) (fun i => (hEF i).2) hK).trans
      (SlTwoVector.eq_matrixRep q hq.out (fun i => (hEF' i).1) (fun i => (hEF' i).2) hK').symm
  have key : ∀ (x : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1))) (i j : Fin 2),
      (!![a.1 x, b.1 x; c.1 x, d.1 x] : Matrix (Fin 2) (Fin 2) k) i j =
        (!![a'.1 x, b'.1 x; c'.1 x, d'.1 x] : Matrix (Fin 2) (Fin 2) k) i j := fun x i j => by
    rw [← hρ, ← hρ', e]
  exact ⟨ext (CartanDatum.typeA 1) q fun x => key x 0 0,
    ext (CartanDatum.typeA 1) q fun x => key x 0 1,
    ext (CartanDatum.typeA 1) q fun x => key x 1 0,
    ext (CartanDatum.typeA 1) q fun x => key x 1 1⟩

/-- Value (quantum `SL₂`). The coproduct of the matrix coefficients of the vector representation
is the matrix coproduct: `Δ a = a ⊗ a + b ⊗ c`, `Δ b = a ⊗ b + b ⊗ d`, `Δ c = c ⊗ a + d ⊗ c`
and `Δ d = c ⊗ b + d ⊗ d`. -/
theorem IsVectorMatrix.comul {a b c d : functionAlgebra (CartanDatum.typeA 1) q}
    (h : IsVectorMatrix q a b c d) :
    Coalgebra.comul (R := k) a = a ⊗ₜ[k] a + b ⊗ₜ[k] c ∧
      Coalgebra.comul (R := k) b = a ⊗ₜ[k] b + b ⊗ₜ[k] d ∧
      Coalgebra.comul (R := k) c = c ⊗ₜ[k] a + d ⊗ₜ[k] c ∧
      Coalgebra.comul (R := k) d = c ⊗ₜ[k] b + d ⊗ₜ[k] d := by
  obtain ⟨ρ, hρ, -, -⟩ := h
  have key : ∀ (x y : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1))) (i j : Fin 2),
      (!![a.1 (x * y), b.1 (x * y); c.1 (x * y), d.1 (x * y)] : Matrix (Fin 2) (Fin 2) k) i j =
        ((!![a.1 x, b.1 x; c.1 x, d.1 x] : Matrix (Fin 2) (Fin 2) k) *
          !![a.1 y, b.1 y; c.1 y, d.1 y]) i j := fun x y i j => by
    rw [← hρ, ← hρ, ← hρ, map_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [comul_eq_sum (CartanDatum.typeA 1) q Finset.univ a ![a, b] ![a, c] fun x y =>
      (key x y 0 0).trans (by simp [Matrix.mul_apply]), Fin.sum_univ_two]
    rfl
  · rw [comul_eq_sum (CartanDatum.typeA 1) q Finset.univ b ![a, b] ![b, d] fun x y =>
      (key x y 0 1).trans (by simp [Matrix.mul_apply]), Fin.sum_univ_two]
    rfl
  · rw [comul_eq_sum (CartanDatum.typeA 1) q Finset.univ c ![c, d] ![a, c] fun x y =>
      (key x y 1 0).trans (by simp [Matrix.mul_apply]), Fin.sum_univ_two]
    rfl
  · rw [comul_eq_sum (CartanDatum.typeA 1) q Finset.univ d ![c, d] ![b, d] fun x y =>
      (key x y 1 1).trans (by simp [Matrix.mul_apply]), Fin.sum_univ_two]
    rfl

/-- Property. The algebra `O_q(SL₂)` is not commutative: `b a = q a b`, the value of `a b` at
`E` is `1`, and `q` is not `1`. -/
theorem not_forall_mul_comm :
    ¬ ∀ f g : functionAlgebra (CartanDatum.typeA 1) q, f * g = g * f := by
  intro h
  obtain ⟨a, b, c, d, ⟨ρ, hρ, hEF, -⟩, hba, -⟩ := exists_isVectorMatrix q
  have key : ∀ (x : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1))) (i j : Fin 2),
      ρ x i j = (!![a.1 x, b.1 x; c.1 x, d.1 x] : Matrix (Fin 2) (Fin 2) k) i j := fun x i j => by
    rw [hρ]
  have ha1 : a.1 1 = 1 := by
    have h1 := key 1 0 0
    rw [map_one] at h1
    exact h1.symm
  have haE : a.1 (Uq.E k q _ 0) = 0 := by
    have h1 := key (Uq.E k q _ 0) 0 0
    rw [(hEF 0).1] at h1
    exact h1.symm
  have hbE : b.1 (Uq.E k q _ 0) = 1 := by
    have h1 := key (Uq.E k q _ 0) 0 1
    rw [(hEF 0).1] at h1
    exact h1.symm
  have hab : (a * b).1 (Uq.E k q _ 0) = 1 := by
    rw [mul_apply_E, haE, ha1, hbE, zero_mul, zero_add, one_mul]
  have h2 : (a * b).1 (Uq.E k q _ 0) = (q : k) * (a * b).1 (Uq.E k q _ 0) :=
    congrArg (fun f : functionAlgebra (CartanDatum.typeA 1) q => f.1 (Uq.E k q _ 0))
      ((h a b).trans hba)
  rw [hab, mul_one] at h2
  exact hq.out 1 one_ne_zero (by rw [pow_one]; exact Units.ext h2.symm)

end SlTwo

section RatFunc

attribute [local instance] GenericCategorySanity.fact_isFiniteType_typeA_one

/-- The variable of the field `ℚ(q)` of rational functions is not a root of unity. -/
theorem fact_ratFuncX_pow_ne_one :
    Fact (∀ n : ℕ, n ≠ 0 → Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ n ≠ 1) := by
  refine ⟨fun n hn h => ?_⟩
  have h1 : (RatFunc.X : RatFunc ℚ) ^ n = 1 := by simpa using congrArg Units.val h
  have h2 : (Polynomial.X : Polynomial ℚ) ^ n = 1 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_pow, RatFunc.algebraMap_X, h1, map_one]
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h3
  exact hn h3

attribute [local instance] fact_ratFuncX_pow_ne_one

/-- Example (the field `ℚ(q)`). Over the field of rational functions in one variable, which is
not algebraically closed, at the variable itself, the algebra `O_q(SL₂)` contains the matrix
coefficients `a`, `b`, `c`, `d` of the vector representation, with `b a = q a b`, and it is not
commutative. -/
theorem exists_isVectorMatrix_ratFunc :
    (∃ a b c d : functionAlgebra (CartanDatum.typeA 1)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero),
      IsVectorMatrix (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) a b c d ∧
        b * a = (RatFunc.X : RatFunc ℚ) • (a * b)) ∧
      ¬ ∀ f g : functionAlgebra (CartanDatum.typeA 1)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero), f * g = g * f := by
  obtain ⟨a, b, c, d, h, hba, -⟩ :=
    exists_isVectorMatrix (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
  exact ⟨⟨a, b, c, d, h, hba⟩, not_forall_mul_comm _⟩

end RatFunc

end FunctionAlgebraSanity

end QuantumGroup
