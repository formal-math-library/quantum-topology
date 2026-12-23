/-
Tests for the quasi-R-matrix of a quantum group.
-/
import Canon.QuantumGroup.QuasiRFamily
import Canon.Lemmas.FurtherNotions.QuasiRFamily.AffineA1
import Canon.Lemmas.FurtherNotions.QuasiRFamily.Value
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Finite
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Relations
import Canon.Lemmas.QuantumGroup.Sl2WeylParts
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedOfRootLattice
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.LusztigFormFiber
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiRRankOne
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.QuantumGroup.SerreLadder
import Canon.Lemmas.Tilting.IntegralLattice
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.Tilting.Ribbon.WeylLattice
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the quasi-R-matrix of a quantum group

* For every Cartan datum, at a unit `ζ` of a commutative ring: the quasi-R-matrix is unique;
  `Θ_0 = 1` and `Θ_(α_i) = -(ζ_i - ζ_i⁻¹) • F_i ⊗ E_i`; the components outside the positive cone
  vanish; `Δ(u) Θ = Θ Δ̄(u)` for `u = K_μ` and, if `I` is finite, for `u = E_i` and `u = F_i`.  In
  finite type it exists at every `ζ`, and the condition that its components are integral follows
  from the others.
* In a field, if `ζ` is not a root of unity, it exists and is that of the quantum group that is
  given at `ζ` by generators and relations.  At the formal parameter, `B = ℚ(X)` and `ζ = X`, it is
  the quasi-R-matrix of the quantum group over `ℚ(X)`.
* In type `A₁⁽¹⁾` the component of degree `α₀ + α₁` has the denominator `ζ + ζ⁻¹`: at the formal
  parameter it does not lie in the tensor square of Lusztig's form, and at the complex number `i`
  there is no quasi-R-matrix.
* For quantum `sl₂` it is
  `Θ_(n α) = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) ⋯ (v ^ n - v ^ (-n)) • F^(n) ⊗ E^(n)`,
  `v = ζ ^ d`; at a root of unity the sum is finite.  On the square of the natural module, with
  highest weight vector `v₀` and `v₁ = F v₀`, the component of degree `α` sends `v₀ ⊗ v₁` to
  `-(v - v⁻¹) • v₁ ⊗ v₀` and the components of degree `n α`, `n ≥ 2`, act by zero.
* At a unit of a field: a component `Θ_ν` acts by zero on `V ⊗ W`, `W` of type 1, unless `ν` is
  the difference of two weights of `W`; so in finite type all but finitely many components act
  by zero on `V ⊗ W` when `W` is finite-dimensional of type 1, for instance a Weyl module of
  dominant highest weight.
* In rank one the sum of the components acts as the operator `LusztigRep.quasiR` of the product
  formula.
-/

namespace QuantumGroup

namespace QuasiRFamilySanity

open scoped TensorProduct

section Coproduct

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- The coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` of the relations is the opposite of the
coproduct `Uq.comul` of the library. -/
theorem comm_comul_E (i : I) :
    Algebra.TensorProduct.comm k _ _
        (Uq.comul k q (RootDatum.rootLattice C) (Uq.E k q _ i)) =
      Uq.E k q _ i ⊗ₜ[k] 1 +
        Uq.K k q _ ((RootDatum.rootLattice C).root i) ⊗ₜ[k] Uq.E k q _ i := by
  rw [Uq.comul_E, map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
    add_comm]

/-- The coproduct `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` of the relations is the opposite of the
coproduct `Uq.comul` of the library. -/
theorem comm_comul_F (i : I) :
    Algebra.TensorProduct.comm k _ _
        (Uq.comul k q (RootDatum.rootLattice C) (Uq.F k q _ i)) =
      Uq.F k q _ i ⊗ₜ[k] Uq.K k q _ (-(RootDatum.rootLattice C).root i) +
        1 ⊗ₜ[k] Uq.F k q _ i := by
  rw [Uq.comul_F, map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
    add_comm]

end Coproduct

section Field

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The pieces of degree zero of `U⁻` and `U⁺` are the line of the scalars. -/
theorem piece_zero (x : I → Uq k q (RootDatum.rootLattice C)) :
    Uq.monomialSpan k q C x 0 = Submodule.span k {1} :=
  Uq.monomialSpan_zero x

/-- The pieces of degree `α_i` of `U⁻` and `U⁺` are the lines of `F_i` and of `E_i`. -/
theorem piece_root (x : I → Uq k q (RootDatum.rootLattice C)) (i : I) :
    Uq.monomialSpan k q C x ((RootDatum.rootLattice C).root i) = Submodule.span k {x i} :=
  Uq.monomialSpan_root x i

/-- The pieces of `U⁻` and `U⁺` of a degree outside the positive cone are zero. -/
theorem piece_eq_bot (x : I → Uq k q (RootDatum.rootLattice C)) {ν : I →₀ ℤ} (hν : ¬ 0 ≤ ν) :
    Uq.monomialSpan k q C x ν = ⊥ :=
  Uq.monomialSpan_eq_bot x hν

/-- For every Cartan datum and `q` not a root of unity the quasi-R-matrix exists and is unique. -/
theorem existsUnique_isQuasiRMatrix (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃! Θ, Uq.IsQuasiRMatrix k q C Θ := by
  classical
  exact ⟨_, FurtherNotions.QuasiRFamily.isQuasiRMatrix_quasiFamily hq,
    fun _ h => FurtherNotions.QuasiRFamily.isQuasiRMatrix_unique hq h
      (FurtherNotions.QuasiRFamily.isQuasiRMatrix_quasiFamily hq)⟩

/-- If `q` is not a root of unity then `v - v⁻¹ ≠ 0` for `v = q ^ (d_i)`. -/
theorem val_pow_d_sub_inv_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0 :=
  Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one _ (by
    rw [← pow_mul]
    exact hq _ (Nat.mul_ne_zero (C.d_pos i).ne' two_ne_zero))

end Field

section Specialised

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
    RestrictedUq (RootDatum.rootLattice C) B ζ}

/-- The component of degree zero of the quasi-R-matrix at a unit of a commutative ring is
`1 ⊗ 1`, for every Cartan datum. -/
theorem apply_zero (h : RestrictedUq.IsQuasiRMatrix C B ζ Θ) : Θ 0 = 1 :=
  h.zero

/-- The components of the quasi-R-matrix at a unit of a commutative ring outside the positive
cone vanish: the sum runs over `ν ≥ 0`. -/
theorem apply_eq_zero_restricted (h : RestrictedUq.IsQuasiRMatrix C B ζ Θ) {ν : I →₀ ℤ}
    (hν : ¬ 0 ≤ ν) : Θ ν = 0 :=
  h.eq_zero hν

/-- The relation `Δ(u) Θ = Θ Δ̄(u)` for `u = K_μ` at a unit of a commutative ring: the
components commute with `K_μ ⊗ K_μ`. -/
theorem K_tmul_K_mul_restricted (h : RestrictedUq.IsQuasiRMatrix C B ζ Θ) (μ ν : I →₀ ℤ) :
    (RestrictedUq.K (RootDatum.rootLattice C) B ζ μ ⊗ₜ[B]
        RestrictedUq.K (RootDatum.rootLattice C) B ζ μ) * Θ ν =
      Θ ν * (RestrictedUq.K (RootDatum.rootLattice C) B ζ μ ⊗ₜ[B]
        RestrictedUq.K (RootDatum.rootLattice C) B ζ μ) :=
  h.K_tmul_K_mul μ ν

open RestrictedUq in
/-- The value at `ζ` of a tensor of monomials in the `F_i` and in the `E_i`. -/
theorem isSpecialization_monomials {ν : I →₀ ℤ} {w w' : List I}
    (hw : (w.map (RootDatum.rootLattice C).root).sum = ν)
    (hw' : (w'.map (RootDatum.rootLattice C).root).sum = ν) :
    IsSpecialization C B ζ ν
      ((w.map (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))).prod ⊗ₜ
        (w'.map (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))).prod)
      ((w.map fun i => F (RootDatum.rootLattice C) B ζ i 1).prod ⊗ₜ[B]
        (w'.map fun i => E (RootDatum.rootLattice C) B ζ i 1).prod) := by
  let R := RootDatum.rootLattice C
  let f : I → Uq.lusztigForm ℤ ℚ R := fun i => ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
    (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩
  let e : I → Uq.lusztigForm ℤ ℚ R := fun i => ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
    (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩
  have key : ∀ (g : I → Uq.lusztigForm ℤ ℚ R) (G : I → Uq (RatFunc ℚ) (genericParameter ℚ) R),
      (∀ i, (g i : Uq (RatFunc ℚ) (genericParameter ℚ) R) = G i) → ∀ l : List I,
        ((l.map g).prod : Uq (RatFunc ℚ) (genericParameter ℚ) R) = (l.map G).prod ∧
          ofLusztigForm R B ζ (l.map g).prod = (l.map fun i => ofLusztigForm R B ζ (g i)).prod :=
    fun g G h l => ⟨by
      rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ => h i), by
      rw [map_list_prod, List.map_map]
      rfl⟩
  obtain ⟨hf, hf'⟩ := key f _ (fun i => dividedPower_one _ _) w
  obtain ⟨he, he'⟩ := key e _ (fun i => dividedPower_one _ _) w'
  have h1 := FurtherNotions.QuasiRFamily.isSpecialization_tmul (B := B) (ζ := ζ) (ν := ν)
    (x := (w.map f).prod) (y := (w'.map e).prod)
    (by
      rw [hf]
      exact list_prod_mem fun a ha => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        exact Algebra.subset_adjoin ⟨i, 1, (dividedPower_one _ _).symm⟩)
    (hf ▸ Submodule.subset_span ⟨w, hw, rfl⟩)
    (by
      rw [he]
      exact list_prod_mem fun a ha => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        exact Algebra.subset_adjoin ⟨i, 1, (dividedPower_one _ _).symm⟩)
    (he ▸ Submodule.subset_span ⟨w', hw', rfl⟩)
  rw [hf, he, hf', he'] at h1
  exact h1

open RestrictedUq in
/-- A value at `ζ` is determined by that of a multiple. -/
theorem smul_eq_of_isSpecialization {ν : I →₀ ℤ} {c d : laurentSubalgebra ℤ ℚ}
    {t : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    {s' t' : RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice C) B ζ} (hd : IsUnit (specializationHom B ζ d))
    (h : IsSpecialization C B ζ ν ((d : RatFunc ℚ) • t) (specializationHom B ζ d • t'))
    (h' : IsSpecialization C B ζ ν ((c : RatFunc ℚ) • t) s') :
    specializationHom B ζ c • t' = s' := by
  have h1 := h'.smul d
  rw [smul_comm] at h1
  have h2 := (h.smul c).eq h1
  rw [smul_comm] at h2
  exact hd.smul_left_cancel.1 h2

/-- The component of degree `α_i` of the quasi-R-matrix at `ζ` is `-(ζ_i - ζ_i⁻¹) • F_i ⊗ E_i`, with
`ζ_i = ζ ^ (d_i)`, for every Cartan datum. -/
theorem apply_root_restricted (h : RestrictedUq.IsQuasiRMatrix C B ζ Θ) (i : I) :
    Θ ((RootDatum.rootLattice C).root i) =
      -(((ζ ^ C.d i : Bˣ) : B) - (((ζ ^ C.d i)⁻¹ : Bˣ) : B)) •
        (RestrictedUq.F (RootDatum.rootLattice C) B ζ i 1 ⊗ₜ[B]
          RestrictedUq.E (RootDatum.rootLattice C) B ζ i 1) := by
  classical
  let u := (RestrictedUq.parameterUnit : (laurentSubalgebra ℤ ℚ)ˣ) ^ C.d i
  have hu : Units.map (RestrictedUq.specializationHom B ζ : laurentSubalgebra ℤ ℚ →* B) u =
      ζ ^ C.d i := by rw [map_pow, RestrictedUq.map_parameterUnit]
  have hX : Units.map ((laurentSubalgebra ℤ ℚ).val : laurentSubalgebra ℤ ℚ →* RatFunc ℚ) u =
      genericParameter ℚ ^ C.d i := by
    rw [map_pow]
    exact congrArg (· ^ C.d i) (Units.ext rfl)
  have h1 := (isSpecialization_monomials (B := B) (ζ := ζ) (C := C) (w := [i]) (w' := [i])
    List.sum_singleton List.sum_singleton).smul (-((u : laurentSubalgebra ℤ ℚ) - u⁻¹.1))
  obtain ⟨Θ₀, h₀, h⟩ := h.exists_isSpecialization_smul
  obtain ⟨d, hd, h⟩ := h ((RootDatum.rootLattice C).root i)
  have h2 := smul_eq_of_isSpecialization (c := 1) hd h (by
    rw [OneMemClass.coe_one, one_smul,
      FurtherNotions.QuasiRFamily.apply_root Uq.genericParameter_pow_ne_one h₀ i, ← hX, ← map_inv]
    rw [List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton] at h1
    exact h1)
  rw [map_one, one_smul] at h2
  rw [h2, map_neg, map_sub, ← hu, ← map_inv, List.map_singleton, List.map_singleton,
    List.prod_singleton, List.prod_singleton]
  rfl

variable (C B ζ) in
/-- The tensor square of the restricted quantum group over a nontrivial ring is not the zero
ring. -/
theorem nontrivial_tensor_restricted [Nontrivial B] :
    Nontrivial (RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice C) B ζ) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 := congrArg ((Algebra.TensorProduct.lmul' B).comp
    (Algebra.TensorProduct.map (RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0)
      (RestrictedUq.signHom (RootDatum.rootLattice C) B ζ 0))) h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

/-- The zero family is not a quasi-R-matrix at a unit of a nontrivial commutative ring. -/
theorem not_isQuasiRMatrix_zero_restricted [Nontrivial B] :
    ¬ RestrictedUq.IsQuasiRMatrix C B ζ fun _ => 0 := fun h =>
  haveI := nontrivial_tensor_restricted C B ζ
  one_ne_zero h.zero.symm

/-- For every Cartan datum the quasi-R-matrix at a unit of a commutative ring is unique: the value
of a component does not depend on the way in which its denominators are cleared and in which it is
written as a sum of tensors of elements of the integral forms. -/
theorem eq_restricted {Θ' : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice C) B ζ}
    (h : RestrictedUq.IsQuasiRMatrix C B ζ Θ) (h' : RestrictedUq.IsQuasiRMatrix C B ζ Θ') :
    Θ = Θ' :=
  FurtherNotions.QuasiRFamily.isQuasiRMatrix_unique_restricted h h'

variable (B ζ) in
/-- In finite type the quasi-R-matrix exists at every unit of every commutative ring. -/
theorem exists_of_isFiniteType_restricted [Fintype I] (hC : C.IsFiniteType) :
    ∃ Θ, RestrictedUq.IsQuasiRMatrix C B ζ Θ := by
  classical
  exact RestrictedUq.exists_isQuasiRMatrix hC

/-- The relation `Δ(E_i) Θ = Θ Δ̄(E_i)` at a unit of a commutative ring. -/
theorem comul_E_mul_restricted [Fintype I] (h : RestrictedUq.IsQuasiRMatrix C B ζ Θ)
    (ν : I →₀ ℤ) (i : I) :
    (RestrictedUq.E _ B ζ i 1 ⊗ₜ[B] 1) * Θ ν +
        (RestrictedUq.K _ B ζ ((RootDatum.rootLattice C).root i) ⊗ₜ[B]
          RestrictedUq.E _ B ζ i 1) * Θ (ν - (RootDatum.rootLattice C).root i) =
      Θ ν * (RestrictedUq.E _ B ζ i 1 ⊗ₜ[B] 1) + Θ (ν - (RootDatum.rootLattice C).root i) *
        (RestrictedUq.K _ B ζ (-(RootDatum.rootLattice C).root i) ⊗ₜ[B]
          RestrictedUq.E _ B ζ i 1) :=
  h.comul_E_mul ν i

/-- The relation `Δ(F_i) Θ = Θ Δ̄(F_i)` at a unit of a commutative ring. -/
theorem comul_F_mul_restricted [Fintype I] (h : RestrictedUq.IsQuasiRMatrix C B ζ Θ)
    (ν : I →₀ ℤ) (i : I) :
    (1 ⊗ₜ[B] RestrictedUq.F _ B ζ i 1) * Θ ν +
        (RestrictedUq.F _ B ζ i 1 ⊗ₜ[B]
          RestrictedUq.K _ B ζ (-(RootDatum.rootLattice C).root i)) *
            Θ (ν - (RootDatum.rootLattice C).root i) =
      Θ ν * (1 ⊗ₜ[B] RestrictedUq.F _ B ζ i 1) + Θ (ν - (RootDatum.rootLattice C).root i) *
        (RestrictedUq.F _ B ζ i 1 ⊗ₜ[B]
          RestrictedUq.K _ B ζ ((RootDatum.rootLattice C).root i)) :=
  h.comul_F_mul ν i

variable (C B ζ) in
/-- `Θ` is the value at `ζ` of the family `Θ₀` over `ℚ(X)`: in each degree some `d` in `ℤ[X, X⁻¹]`,
a unit at `ζ`, clears the denominators of `Θ₀`. -/
def IsValue (Θ₀ : (I →₀ ℤ) → Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
      ⊗[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice C) B ζ) : Prop :=
  letI := specializationAlgebra B ζ
  ∀ ν, ∃ d : laurentSubalgebra ℤ ℚ, IsUnit (algebraMap (laurentSubalgebra ℤ ℚ) B d) ∧
    ∃ (n : ℕ) (x y : Fin n → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)),
      (∀ s, (x s).1 ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ∧
        (x s).1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.F _ _ _) ν ∧
        (y s).1 ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) ∧
        (y s).1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.E _ _ _) ν) ∧
      (d : RatFunc ℚ) • Θ₀ ν = ∑ s, (x s).1 ⊗ₜ[RatFunc ℚ] (y s).1 ∧
      algebraMap (laurentSubalgebra ℤ ℚ) B d • Θ ν = ∑ s,
        ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] x s : RestrictedUq (RootDatum.rootLattice C) B ζ) ⊗ₜ[B]
          ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] y s : RestrictedUq (RootDatum.rootLattice C) B ζ)

/-- The last condition of the definition, that in finite type the components over `ℚ(X)` themselves
are integral, with the components at `ζ` as their specialisations, follows from the others. -/
theorem isQuasiRMatrix_iff : RestrictedUq.IsQuasiRMatrix C B ζ Θ ↔
    ∃ Θ₀, Uq.IsQuasiRMatrix (RatFunc ℚ) (genericParameter ℚ) C Θ₀ ∧ IsValue C B ζ Θ₀ Θ :=
  FurtherNotions.QuasiRFamily.isQuasiRMatrix_iff

end Specialised

section Affine

open CartanDatum RestrictedUq

variable {B : Type*} [CommRing B] {ζ : Bˣ}

/-- The tensors `F_i F_j ⊗ E_m E_n` in type `A₁⁽¹⁾`. -/
noncomputable def affineTensor (ζ : Bˣ) (i j m n : Fin 2) :
    RestrictedUq (RootDatum.rootLattice affineA1) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice affineA1) B ζ :=
  (F _ B ζ i 1 * F _ B ζ j 1) ⊗ₜ[B] (E _ B ζ m 1 * E _ B ζ n 1)

/-- **The quasi-R-matrix of type `A₁⁽¹⁾`** in the degree `α₀ + α₁`: it has the denominator
`ζ + ζ⁻¹`. -/
theorem affine_apply {Θ : (Fin 2 →₀ ℤ) → RestrictedUq (RootDatum.rootLattice affineA1) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice affineA1) B ζ} (h : IsQuasiRMatrix affineA1 B ζ Θ) :
    ((ζ : B) + (ζ⁻¹ : Bˣ)) • Θ ((RootDatum.rootLattice affineA1).root 0 +
        (RootDatum.rootLattice affineA1).root 1) =
      ((ζ : B) - (ζ⁻¹ : Bˣ)) • ((ζ : B) ^ 2 • affineTensor ζ 0 1 0 1 - affineTensor ζ 0 1 1 0 -
        affineTensor ζ 1 0 0 1 + (ζ : B) ^ 2 • affineTensor ζ 1 0 1 0) := by
  let u := (parameterUnit : (laurentSubalgebra ℤ ℚ)ˣ)
  have hu : (specializationHom B ζ u.1 : B) = ζ := congrArg Units.val (map_parameterUnit B ζ)
  have hu' : (specializationHom B ζ u⁻¹.1 : B) = (ζ⁻¹ : Bˣ) :=
    congrArg (fun u : Bˣ => u⁻¹.1) (map_parameterUnit B ζ)
  let R := RootDatum.rootLattice affineA1
  have h01 : (([0, 1] : List (Fin 2)).map R.root).sum = R.root 0 + R.root 1 := by simp
  have h10 : (([1, 0] : List (Fin 2)).map R.root).sum = R.root 0 + R.root 1 := by
    simp [add_comm]
  have key := (((((isSpecialization_monomials (B := B) (ζ := ζ) h01 h01).smul (u.1 ^ 2)).add
    ((isSpecialization_monomials (B := B) (ζ := ζ) h01 h10).smul (-1))).add
      ((isSpecialization_monomials (B := B) (ζ := ζ) h10 h01).smul (-1))).add
        ((isSpecialization_monomials (B := B) (ζ := ζ) h10 h10).smul (u.1 ^ 2))).smul (u.1 - u⁻¹.1)
  obtain ⟨Θ₀, h₀, h⟩ := h.exists_isSpecialization_smul
  obtain ⟨d, hd, h⟩ := h (R.root 0 + R.root 1)
  have h2 := smul_eq_of_isSpecialization (c := u.1 + u⁻¹.1) hd h (by
    rw [FurtherNotions.QuasiRFamily.affineA1_apply Uq.genericParameter_pow_ne_one h₀]
    convert key using 1
    let x := genericParameter ℚ
    have hx : (x : RatFunc ℚ) + (x : RatFunc ℚ)⁻¹ ≠ 0 := fun h0 =>
      Uq.genericParameter_pow_ne_one 4 (by norm_num) (Units.ext (by
        have h1 : (x : RatFunc ℚ) * (x : RatFunc ℚ)⁻¹ = 1 := mul_inv_cancel₀ x.ne_zero
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        linear_combination x.1 * (x.1 ^ 2 - 1) * h0 - (x.1 ^ 2 - 1) * h1))
    have e1 : ((u.1 + u⁻¹.1 : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = x + (x : RatFunc ℚ)⁻¹ :=
      congrArg (x.1 + ·) x.val_inv_eq_inv_val
    have e2 : ((u.1 - u⁻¹.1 : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = x - (x : RatFunc ℚ)⁻¹ :=
      congrArg (x.1 - ·) x.val_inv_eq_inv_val
    have e3 : ((u.1 ^ 2 : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = (x : RatFunc ℚ) ^ 2 := rfl
    rw [e1, e2, e3, FurtherNotions.QuasiRFamily.affineComponent, smul_smul, mul_div_cancel₀ _ hx]
    simp [sub_eq_add_neg]
    rfl)
  rw [map_add, hu, hu'] at h2
  rw [h2]
  simp only [map_sub, map_pow, map_neg, map_one, hu, hu']
  simp [affineTensor, sub_eq_add_neg]

/-- In type `A₁⁽¹⁾` no family is the quasi-R-matrix at the complex number `i`: the component of
degree `α₀ + α₁` has a pole there. -/
theorem affine_not_isQuasiRMatrix_I
    (Θ : (Fin 2 →₀ ℤ) →
      RestrictedUq (RootDatum.rootLattice affineA1) ℂ (Units.mk0 Complex.I Complex.I_ne_zero) ⊗[ℂ]
        RestrictedUq (RootDatum.rootLattice affineA1) ℂ (Units.mk0 Complex.I Complex.I_ne_zero)) :
    ¬ IsQuasiRMatrix affineA1 ℂ (Units.mk0 Complex.I Complex.I_ne_zero) Θ :=
  FurtherNotions.QuasiRFamily.affineA1_not_isQuasiRMatrix (by simp) two_ne_zero Θ

end Affine

section SpecialisedField

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}

/-- **The source's definition**, for every Cartan datum, at each element `ζ` of a field that is not
a root of unity: the quasi-R-matrix at `ζ` is the family with `Θ_0 = 1 ⊗ 1`, `Θ_ν` in `U⁻_ν ⊗ U⁺_ν`
and `Δ(u) Θ = Θ Δ̄(u)` in the quantum group that is given at `ζ` by generators and relations. -/
theorem isQuasiRMatrix_iff_of_pow_ne_one (hζ : ∀ n : ℕ, n ≠ 0 → ζ ^ n ≠ 1) :
    ∃ φ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] RestrictedUq (RootDatum.rootLattice C) k ζ,
      (∀ i, φ (Uq.E k ζ _ i) = RestrictedUq.E _ k ζ i 1) ∧
      (∀ i, φ (Uq.F k ζ _ i) = RestrictedUq.F _ k ζ i 1) ∧
      (∀ μ, φ (Uq.K k ζ _ μ) = RestrictedUq.K _ k ζ μ) ∧
      ∀ Θ, RestrictedUq.IsQuasiRMatrix C k ζ Θ ↔ ∃ Θ₁, Uq.IsQuasiRMatrix k ζ C Θ₁ ∧
        Θ = fun ν => Algebra.TensorProduct.map φ φ (Θ₁ ν) := by
  classical
  have h := val_pow_d_sub_inv_ne_zero (C := C) hζ
  obtain ⟨Θ₁, h₁, -⟩ := existsUnique_isQuasiRMatrix (C := C) hζ
  refine ⟨RestrictedUq.ofUq (RootDatum.rootLattice C) k ζ h, RestrictedUq.ofUq_E _ _ _ _,
    RestrictedUq.ofUq_F _ _ _ _, RestrictedUq.ofUq_K _ _ _ _, fun Θ => ⟨fun hΘ => ⟨Θ₁, h₁,
      eq_restricted hΘ (FurtherNotions.QuasiRFamily.isQuasiRMatrix_map_ofUq hζ h h₁)⟩, ?_⟩⟩
  rintro ⟨Θ₂, h₂, rfl⟩
  exact FurtherNotions.QuasiRFamily.isQuasiRMatrix_map_ofUq hζ h h₂

/-- For every Cartan datum the quasi-R-matrix exists at each element of a field that is not a root
of unity. -/
theorem exists_isQuasiRMatrix_restricted (hζ : ∀ n : ℕ, n ≠ 0 → ζ ^ n ≠ 1) :
    ∃ Θ, RestrictedUq.IsQuasiRMatrix C k ζ Θ :=
  let ⟨_, h, _⟩ := existsUnique_isQuasiRMatrix hζ
  let ⟨_, _, _, _, H⟩ := isQuasiRMatrix_iff_of_pow_ne_one (C := C) hζ
  ⟨_, (H _).2 ⟨_, h, rfl⟩⟩

end SpecialisedField

section SpecialisedRankOne

variable {I : Type*} [Unique I] {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
    RestrictedUq (RootDatum.rootLattice C) B ζ}

/-- **The quasi-R-matrix of quantum `sl₂` at a unit `ζ` of a commutative ring**, roots of unity
included, in the divided powers: `Θ_(n α) = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) (v² - v⁻²) ⋯
(v ^ n - v ^ (-n)) • F^(n) ⊗ E^(n)` for `n ≥ 0`, with `v = ζ ^ d`, and `Θ_ν = 0` in the other
degrees. -/
theorem isQuasiRMatrix_rankOne_iff :
    RestrictedUq.IsQuasiRMatrix C B ζ Θ ↔ (∀ ν, ν default < 0 → Θ ν = 0) ∧
      ∀ (ν : I →₀ ℤ) (n : ℕ), ν default = n →
        Θ ν = ((-1) ^ n * (((ζ ^ C.d default)⁻¹ : Bˣ) : B) ^ n.choose 2 *
            ∏ a ∈ Finset.range n, (((ζ ^ C.d default : Bˣ) : B) ^ (a + 1) -
              (((ζ ^ C.d default)⁻¹ : Bˣ) : B) ^ (a + 1))) •
          (RestrictedUq.F (RootDatum.rootLattice C) B ζ default n ⊗ₜ[B]
            RestrictedUq.E (RootDatum.rootLattice C) B ζ default n) := by
  have h0 := RestrictedUq.isQuasiRMatrix_rankOneFamily C B ζ
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rw [eq_restricted h h0]
    exact ⟨fun _ => RestrictedUq.rankOneFamily_of_neg, fun _ _ => RestrictedUq.rankOneFamily_of_eq⟩
  · convert h0 using 1
    funext ν
    rcases lt_or_ge (ν default) 0 with hν | hν
    · rw [h1 ν hν, RestrictedUq.rankOneFamily_of_neg hν]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hν
      rw [h2 ν n hn, RestrictedUq.rankOneFamily_of_eq hn]
      rfl

/-- At a root of unity the sum is finite: if `v ^ (2 a) = 1` for `v = ζ ^ d` and some
`1 ≤ a ≤ n`, then the component of degree `n α` of the quasi-R-matrix of quantum `sl₂` at `ζ`
vanishes. -/
theorem apply_eq_zero_of_pow_eq (h : RestrictedUq.IsQuasiRMatrix C B ζ Θ) {a n : ℕ}
    (ha : a ≠ 0) (han : a ≤ n)
    (hζ : ((ζ ^ C.d default : Bˣ) : B) ^ a = (((ζ ^ C.d default)⁻¹ : Bˣ) : B) ^ a)
    {ν : I →₀ ℤ} (hν : ν default = n) : Θ ν = 0 := by
  refine ((isQuasiRMatrix_rankOne_iff.1 h).2 ν n hν).trans ?_
  exact (congrArg (· • _) (quasiRTermCoeff_eq_zero _ ha han hζ)).trans (zero_smul _ _)

end SpecialisedRankOne

section Natural

open Tilting

variable {I : Type*} [Unique I] {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
    RestrictedUq (RootDatum.rootLattice C) B ζ} {x : I → ℤ}

/-- On the natural module of quantum `sl₂`, with highest weight vector `v₀` and `v₁ = F v₀`:
`E v₁ = v₀`. -/
theorem E_smul_lowVector (hx : x default = 1) :
    RestrictedUq.E (RootDatum.rootLattice C) B ζ default 1 • WeylModule.lowVector C B ζ x =
      WeylModule.highestWeightVector C B ζ x := by
  refine (WeylModule.naturalCoord C B ζ x hx).injective ?_
  rw [WeylModule.lowVector, naturalCoord_E_one_smul, naturalCoord_F_one_smul,
    WeylModule.naturalCoord_highestWeightVector]
  ext j
  fin_cases j <;> simp

/-- On the natural module of quantum `sl₂` the divided powers `E^(n)`, `n ≥ 2`, act by zero. -/
theorem E_smul_eq_zero (hx : x default = 1) {n : ℕ} (hn : 2 ≤ n) (w : WeylModule C B ζ x) :
    RestrictedUq.E (RootDatum.rootLattice C) B ζ default n • w = 0 := by
  refine (WeylModule.naturalCoord C B ζ x hx).injective ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [WeylModule.naturalCoord_E_smul, map_zero, show 2 + m = m + 2 from add_comm 2 m]
  simp [WeightData.nat2E]

/-- **The quasi-R-matrix on the square of the natural module of quantum `sl₂`**, with highest
weight vector `v₀` and `v₁ = F v₀`: the component of degree `α` sends `v₀ ⊗ v₁` to
`-(v - v⁻¹) • v₁ ⊗ v₀`, `v = ζ ^ d`. -/
theorem action_apply_root_tmul (h : RestrictedUq.IsQuasiRMatrix C B ζ Θ) (hx : x default = 1) :
    let v₀ := WeylModule.highestWeightVector C B ζ x
    let v₁ := RestrictedUq.F (RootDatum.rootLattice C) B ζ default 1 • v₀
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (Algebra.TensorProduct.map (WeylModule.action C B ζ x) (WeylModule.action C B ζ x)
          (Θ ((RootDatum.rootLattice C).root default))) (v₀ ⊗ₜ[B] v₁) =
      -(((ζ ^ C.d default : Bˣ) : B) - (((ζ ^ C.d default)⁻¹ : Bˣ) : B)) • (v₁ ⊗ₜ[B] v₀) := by
  intro v₀ v₁
  rw [apply_root_restricted h, map_smul, map_smul, LinearMap.smul_apply,
    Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, ← WeylModule.smul_eq_action,
    ← WeylModule.smul_eq_action]
  exact congrArg (fun w => _ • (v₁ ⊗ₜ[B] w)) (E_smul_lowVector hx)

/-- On the square of the natural module of quantum `sl₂` only the components of degrees `0` and
`α` of the quasi-R-matrix act: those of degree `n α`, `n ≥ 2`, act by zero. -/
theorem action_apply_eq_zero (h : RestrictedUq.IsQuasiRMatrix C B ζ Θ) (hx : x default = 1)
    {ν : I →₀ ℤ} {n : ℕ} (hn : 2 ≤ n) (hν : ν default = n) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (Algebra.TensorProduct.map (WeylModule.action C B ζ x) (WeylModule.action C B ζ x)
          (Θ ν)) = 0 := by
  have hE : WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ default n) =
      0 := LinearMap.ext fun w => by
    rw [← WeylModule.smul_eq_action, E_smul_eq_zero hx hn, LinearMap.zero_apply]
  rw [(isQuasiRMatrix_rankOne_iff.1 h).2 ν n hν, map_smul, map_smul,
    Algebra.TensorProduct.map_tmul, hE, TensorProduct.tmul_zero, map_zero, smul_zero]

end Natural

section NaturalField

open Tilting

variable {I : Type*} [Unique I] {C : CartanDatum I} {B : Type*} [Field B] {ζ : Bˣ}

/-- A family whose components of degree `ν ≠ 0` all vanish, such as the family with the only
component `Θ_0 = 1`, is not a quasi-R-matrix of quantum `sl₂` at a unit `ζ` of a field with
`v² ≠ 1`, `v = ζ ^ d`: the component of degree `α` of a quasi-R-matrix does not act by zero on
the square of the natural module. -/
theorem not_isQuasiRMatrix_of_forall_eq_zero
    {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice C) B ζ}
    (hζ : ((ζ ^ C.d default : Bˣ) : B) ≠ (((ζ ^ C.d default)⁻¹ : Bˣ) : B))
    (hΘ : ∀ ν, ν ≠ 0 → Θ ν = 0) : ¬ RestrictedUq.IsQuasiRMatrix C B ζ Θ := by
  intro h
  have hx : (fun _ : I => (1 : ℤ)) default = 1 := rfl
  have h1 := action_apply_root_tmul (x := fun _ => 1) h hx
  dsimp only at h1
  have hne : (RootDatum.rootLattice C).root default ≠ 0 := by
    rw [LatticeDatum.rootLattice_root]
    exact Finsupp.single_ne_zero.mpr one_ne_zero
  rw [hΘ _ hne, map_zero, map_zero, LinearMap.zero_apply] at h1
  have h2 := (smul_eq_zero.mp h1.symm).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hζ))
  have h3 := congrArg ((TensorProduct.lid B B).toLinearMap ∘ₗ TensorProduct.map
    ((LinearMap.proj 1).comp (WeylModule.naturalCoord C B ζ _ hx).toLinearMap)
    ((LinearMap.proj 0).comp (WeylModule.naturalCoord C B ζ _ hx).toLinearMap)) h2
  simp [naturalCoord_F_one_smul, WeylModule.naturalCoord_highestWeightVector] at h3

end NaturalField

section Action

open Tilting

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
    RestrictedUq (RootDatum.rootLattice C) k ζ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A component `Θ_ν` of the quasi-R-matrix at a unit of a field acts by zero on `V ⊗ W`, for
any module `V` of the quantum group at that unit and any module `W` of type 1, unless `ν` is
the difference of two weights of `W`: the second tensor factors of `Θ_ν` lie in `U⁺_ν` and
raise the weights by `ν`. -/
theorem action_eq_zero_of_forall_weightSpace_eq_bot (h : RestrictedUq.IsQuasiRMatrix C k ζ Θ)
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}
    (hρ : RestrictedUq.IsTypeOne ρ) {ν : I →₀ ℤ}
    (hν : ∀ x, RestrictedUq.weightSpace ρ x ≠ ⊥ →
      RestrictedUq.weightSpace ρ (x + C.toWeight ν) = ⊥) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map σ ρ (Θ ν)) = 0 := by
  rw [h.map_eq_zero σ hρ hν, map_zero]

/-- **Only finitely many components of the quasi-R-matrix act on a tensor product.**  For a
Cartan datum of finite type, let `V` be any module of the quantum group at a unit `ζ` of a
field and `W` a finite-dimensional module of type 1.  Then all but finitely many components
`Θ_ν` of the quasi-R-matrix at `ζ` act by zero on `V ⊗ W`, so that the sum of the `Θ_ν` is an
operator on `V ⊗ W`. -/
theorem finite_setOf_action_ne_zero (h : RestrictedUq.IsQuasiRMatrix C k ζ Θ)
    (hC : C.IsFiniteType)
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W) [Module.Finite k W]
    (hρ : RestrictedUq.IsTypeOne ρ) :
    {ν : I →₀ ℤ | Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map σ ρ (Θ ν)) ≠ 0}.Finite :=
  (h.finite_setOf_map_ne_zero hC σ ρ hρ).subset fun ν hν h0 => hν (by rw [h0, map_zero])

/-- On the tensor product `W(x) ⊗ W(y)` of two Weyl modules of a Cartan datum of finite type at
a unit of a field, `y` dominant, all but finitely many components of the quasi-R-matrix act by
zero. -/
theorem finite_setOf_action_weylModule_ne_zero (h : RestrictedUq.IsQuasiRMatrix C k ζ Θ)
    (hC : C.IsFiniteType) (x : I → ℤ) {y : I → ℤ} (hy : C.IsDominant y) :
    {ν : I →₀ ℤ | Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (WeylModule.action C k ζ x) (WeylModule.action C k ζ y)
        (Θ ν)) ≠ 0}.Finite :=
  haveI := finite_weylModule C hC ζ hy
  finite_setOf_action_ne_zero h hC _ _ (WeylModule.isTypeOne C k ζ y)

end Action

section Complex

/-- The quasi-R-matrix of quantum `sl₂` at the complex number `i`, a primitive fourth root of
unity: the components of degree `n α` with `n ≥ 2` vanish. -/
theorem apply_eq_zero_complex_I
    {Θ : (Fin 1 →₀ ℤ) →
      RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (Units.mk0 Complex.I Complex.I_ne_zero) ⊗[ℂ]
        RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (Units.mk0 Complex.I Complex.I_ne_zero)}
    (h : RestrictedUq.IsQuasiRMatrix (CartanDatum.typeA 1) ℂ
      (Units.mk0 Complex.I Complex.I_ne_zero) Θ)
    {n : ℕ} (hn : 2 ≤ n) {ν : Fin 1 →₀ ℤ} (hν : ν 0 = n) : Θ ν = 0 := by
  refine apply_eq_zero_of_pow_eq h (a := 2) two_ne_zero hn ?_ hν
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [hd, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, Complex.I_sq]
  norm_num

end Complex

section Formal

variable {I : Type*} (C : CartanDatum I)

/-- At the formal parameter the quantum group `U_X` over `ℚ(X)` — the integral form with scalars
extended along the inclusion of `ℤ[X, X⁻¹]` into `ℚ(X)` — maps to the quantum group `U` over
`ℚ(X)` by `b ⊗ u ↦ b u`. -/
noncomputable def toGeneric :
    RestrictedUq (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ) →ₐ[RatFunc ℚ]
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) :=
  { toRingHom := (Uq.fiberHom (algB := specializationAlgebra (RatFunc ℚ) (genericParameter ℚ))
      (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (RatFunc ℚ)
      (RingHom.id (RatFunc ℚ)) algebraMap_specialization_genericParameter).toRingHom
    commutes' := fun b =>
      Uq.fiberHom_algebraMap (algB := specializationAlgebra (RatFunc ℚ) (genericParameter ℚ))
        (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (RatFunc ℚ)
        (RingHom.id (RatFunc ℚ)) algebraMap_specialization_genericParameter b }

/-- The map `toGeneric` sends `1 ⊗ u` to `u`. -/
theorem toGeneric_ofLusztigForm (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    toGeneric C (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) (RatFunc ℚ)
      (genericParameter ℚ) u) = u.1 :=
  Uq.fiberHom_includeRight (algB := specializationAlgebra (RatFunc ℚ) (genericParameter ℚ))
    (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (RatFunc ℚ)
    (RingHom.id (RatFunc ℚ)) algebraMap_specialization_genericParameter u

/-- The map `toGeneric` is the inverse of the map of the quantum group over `ℚ(X)` that takes `E_i`,
`F_i` and `K_μ` to the elements of the same names. -/
theorem toGeneric_comp_ofUq :
    (toGeneric C).comp (RestrictedUq.ofUq (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ)
      (val_pow_d_sub_inv_ne_zero Uq.genericParameter_pow_ne_one)) = AlgHom.id _ _ := by
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
  · rw [AlgHom.comp_apply, RestrictedUq.ofUq_E]
    exact (toGeneric_ofLusztigForm C _).trans (dividedPower_one _ _)
  · rw [AlgHom.comp_apply, RestrictedUq.ofUq_F]
    exact (toGeneric_ofLusztigForm C _).trans (dividedPower_one _ _)
  · rw [AlgHom.comp_apply, RestrictedUq.ofUq_K]
    exact toGeneric_ofLusztigForm C _

/-- The map of the quantum group over `ℚ(X)` that takes `E_i`, `F_i` and `K_μ` to the elements of
the same names is the inverse of `toGeneric`. -/
theorem ofUq_comp_toGeneric :
    (RestrictedUq.ofUq (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ)
      (val_pow_d_sub_inv_ne_zero Uq.genericParameter_pow_ne_one)).comp (toGeneric C) =
        AlgHom.id _ _ := by
  have h0 (i : I) (n : ℕ) : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  refine AlgHom.ext_of_adjoin_eq_top (RestrictedUq.adjoin_generators _ _ _) ?_
  rintro _ ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
  · refine (congrArg (RestrictedUq.ofUq _ _ _ _) ((toGeneric_ofLusztigForm C _).trans
      (dividedPower_eq_inv_smul ..))).trans ?_
    rw [map_smul, map_pow, RestrictedUq.ofUq_E, RestrictedUq.E_one_pow, inv_smul_smul₀ (h0 i n)]
    rfl
  · refine (congrArg (RestrictedUq.ofUq _ _ _ _) ((toGeneric_ofLusztigForm C _).trans
      (dividedPower_eq_inv_smul ..))).trans ?_
    rw [map_smul, map_pow, RestrictedUq.ofUq_F, RestrictedUq.F_one_pow, inv_smul_smul₀ (h0 i n)]
    rfl
  · exact (congrArg (RestrictedUq.ofUq _ _ _ _) (toGeneric_ofLusztigForm C _)).trans
      (RestrictedUq.ofUq_K ..)

variable {C}

/-- **The formal parameter.**  For `B = ℚ(X)` and `ζ = X` the notion is the quasi-R-matrix of the
quantum group over `ℚ(X)`, for every Cartan datum: a family is the quasi-R-matrix at `X` if and only
if the map `b ⊗ u ↦ b u` carries it to a family with `Θ_0 = 1 ⊗ 1`, `Θ_ν` in `U⁻_ν ⊗ U⁺_ν` and
`Δ(u) Θ = Θ Δ̄(u)`. -/
theorem isQuasiRMatrix_formal_iff
    {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ)
      ⊗[RatFunc ℚ] RestrictedUq (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ)} :
    RestrictedUq.IsQuasiRMatrix C (RatFunc ℚ) (genericParameter ℚ) Θ ↔
      Uq.IsQuasiRMatrix (RatFunc ℚ) (genericParameter ℚ) C fun ν =>
        Algebra.TensorProduct.map (toGeneric C) (toGeneric C) (Θ ν) := by
  classical
  constructor
  · rintro ⟨Θ₀, ⟨h₀, h⟩, -⟩
    convert h₀ using 1
    funext ν
    obtain ⟨d, hd, n, x, y, -, h1, h2⟩ := h ν
    replace hd : (d : RatFunc ℚ) ≠ 0 :=
      (algebraMap_specialization_genericParameter d).symm.trans_ne hd.ne_zero
    replace h2 : (d : RatFunc ℚ) • Θ ν = ∑ s,
        (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) (RatFunc ℚ)
          (genericParameter ℚ) (x s)) ⊗ₜ[RatFunc ℚ]
        (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) (RatFunc ℚ)
          (genericParameter ℚ) (y s)) :=
      (congrArg (· • Θ ν) (algebraMap_specialization_genericParameter d).symm).trans h2
    refine smul_right_injective _ hd ?_
    beta_reduce
    rw [h1, ← map_smul, h2, map_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [Algebra.TensorProduct.map_tmul, toGeneric_ofLusztigForm, toGeneric_ofLusztigForm]
  · intro h
    refine (congrArg (RestrictedUq.IsQuasiRMatrix C (RatFunc ℚ) (genericParameter ℚ))
      (funext fun ν => ?_)).mp (FurtherNotions.QuasiRFamily.isQuasiRMatrix_map_ofUq
        Uq.genericParameter_pow_ne_one
          (val_pow_d_sub_inv_ne_zero Uq.genericParameter_pow_ne_one) h)
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, ofUq_comp_toGeneric,
      Algebra.TensorProduct.map_id, AlgHom.id_apply]

open CartanDatum in
/-- In type `A₁⁽¹⁾` not all components at the formal parameter `X` are integral: that of degree
`α₀ + α₁` is no combination, with coefficients in `ℤ[X, X⁻¹]`, of tensors `x ⊗ y` of elements of
Lusztig's form, let alone of its parts in `U⁻` and in `U⁺`. -/
theorem affine_notMem_span {Θ : (Fin 2 →₀ ℤ) →
      RestrictedUq (RootDatum.rootLattice affineA1) (RatFunc ℚ) (genericParameter ℚ) ⊗[RatFunc ℚ]
        RestrictedUq (RootDatum.rootLattice affineA1) (RatFunc ℚ) (genericParameter ℚ)}
    (h : RestrictedUq.IsQuasiRMatrix affineA1 (RatFunc ℚ) (genericParameter ℚ) Θ) :
    Algebra.TensorProduct.map (toGeneric affineA1) (toGeneric affineA1)
        (Θ ((RootDatum.rootLattice affineA1).root 0 + (RootDatum.rootLattice affineA1).root 1)) ∉
      Submodule.span (laurentSubalgebra ℤ ℚ)
        {t | ∃ x ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice affineA1),
          ∃ y ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice affineA1), t = x ⊗ₜ[RatFunc ℚ] y} := by
  intro hmem
  obtain ⟨n, f, g, hg⟩ := Submodule.mem_span_set'.1 hmem
  choose x hx y hy hxy using fun s => (g s).2
  obtain ⟨r, hr⟩ := FurtherNotions.QuasiRFamily.exists_mul_eq_of_smul_affineComponent
    (fun s => f s • (⟨x s, hx s⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice affineA1)))
    (fun s => ⟨y s, hy s⟩) 1 (by
      rw [OneMemClass.coe_one, one_smul, ← FurtherNotions.QuasiRFamily.affineA1_apply
        Uq.genericParameter_pow_ne_one
          (isQuasiRMatrix_formal_iff.1 h), ← hg]
      exact Finset.sum_congr rfl fun s _ => by rw [hxy]; rfl)
  -- the Laurent polynomials at the complex number `i`
  let ζ : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have h1 := congrArg (RestrictedUq.specializationHom ℂ ζ) hr
  have h2 : RestrictedUq.specializationHom ℂ ζ (RestrictedUq.parameterUnit : _) = ζ :=
    congrArg Units.val (RestrictedUq.map_parameterUnit ℂ ζ)
  have h3 : RestrictedUq.specializationHom ℂ ζ
      ((RestrictedUq.parameterUnit⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) : _) = ((ζ⁻¹ : ℂˣ) : ℂ) :=
    congrArg (fun u : ℂˣ => ((u⁻¹ : ℂˣ) : ℂ)) (RestrictedUq.map_parameterUnit ℂ ζ)
  rw [map_mul, map_mul, map_add, map_sub, h2, h3, map_one, mul_one] at h1
  have h4 := congrArg Complex.im h1
  norm_num [ζ] at h4

end Formal

section LusztigRep

variable {I : Type*} [Fintype I] [Unique I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [CommRing k] {q : kˣ}
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice G.cartan) k q}

/-- **The link with the operator `Θ` on `V ⊗ W` of the product formula** (`LusztigRep.quasiR`), in
rank one: that operator is the sum of the components. -/
theorem lusztigRep_quasiR_rankOne (h : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ)
    (V W : LusztigRep G k q) :
    LusztigRep.quasiR V W [default] =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V.V) (N := W.V)
        (∑ᶠ ν, Algebra.TensorProduct.map
          (V.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q))
          (W.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q)) (Θ ν)) := by
  obtain ⟨hneg, hpos⟩ := isQuasiRMatrix_rankOne_iff.1 h
  let g : ℕ → I →₀ ℤ := fun n => Finsupp.single default (n : ℤ)
  have hg : Function.Injective g := (Finsupp.single_injective _).comp Int.ofNat_injective
  have hr : ∀ ν, ν ∉ Set.range g → Θ ν = 0 := fun ν hν => by
    refine hneg ν (lt_of_not_ge fun h0 => hν ?_)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    exact ⟨n, by rw [Uq.eq_single_default ν, hn]⟩
  rw [LusztigRep.quasiR_rankOne]
  let f : (I →₀ ℤ) → Module.End k V.V ⊗[k] Module.End k W.V := fun ν => Algebra.TensorProduct.map
    (V.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q))
    (W.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q)) (Θ ν)
  refine congrArg _ (Eq.trans (finsum_congr fun n => ?_) ((finsum_mem_range (f := f) hg).symm.trans
    ((finsum_mem_def _ _).trans (finsum_congr fun ν => ?_))))
  · dsimp only [f]
    rw [hpos (g n) n (by simp [g]), map_smul, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply,
      AlgHom.comp_apply, RestrictedUq.ofRootLattice_E, RestrictedUq.ofRootLattice_F]
    refine congrArg (· • _) ?_
    simp only [curlyQFactorial, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val, ← inv_pow]
  · by_cases hν : ν ∈ Set.range g
    · rw [Set.indicator_of_mem hν]
    · rw [Set.indicator_of_notMem hν, hr ν hν, map_zero]

end LusztigRep

end QuasiRFamilySanity

end QuantumGroup
