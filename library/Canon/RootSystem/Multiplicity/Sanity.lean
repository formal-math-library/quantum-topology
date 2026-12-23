/-
Tests of the tensor product multiplicities of a Cartan datum.
-/
import Canon.RootSystem.Multiplicity
import Canon.QuantumGroup.WeylCharacter.Sanity
import Canon.Lemmas.RootSystem.Racah
import Canon.Lemmas.RootSystem.WeylMultiplicity
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests of `Canon.RootSystem.Multiplicity`

## The multiplicities are the structure constants of the Weyl characters

For a Cartan datum `C` of finite type and dominant weights `x`, `y`:

* `IsFiniteType.weylCharacter_mul_weylCharacter`: the multiplicities `m_{xy}^z` vanish for all
  but finitely many `z`, and `χ_x χ_y = ∑ z, m_{xy}^z χ_z` in the group ring of the weight
  lattice.  As the Weyl character `χ_x` is the formal character of the simple module `V(x)`, this
  says that `V(x) ⊗ V(y)` and the sum of the modules `V(z)`, taken `m_{xy}^z` times, have the
  same character.
* `IsFiniteType.tensorMultiplicity_eq_finsum_finrank`: the multiplicity is the alternating sum
  over the Weyl group of the dimensions of the weight spaces of weights `w · z - y` of the simple
  module of highest weight `x` of the quantum group at a parameter that is not a root of unity.
* `IsFiniteType.eq_tensorMultiplicity`: this identity determines the multiplicities, the
  characters of the dominant weights being linearly independent.
* `IsFiniteType.tensorMultiplicity_comm`, `IsFiniteType.tensorMultiplicity_zero_left`: the
  multiplicities are symmetric in `x` and `y`, and the trivial module is the unit.

## Values

* `tensorMultiplicity_of_unique`: the rule of Clebsch and Gordan for `𝔰𝔩₂`, in rank one.
* The Cartan datum `typeA 2` of `𝔰𝔩₃` of `Canon.Lemmas.QuantumGroup.CartanExamples`, with weights
  `(a, b) = a ϖ₁ + b ϖ₂`.  The rule of Pieri: for all dominant `y` and `z`, the module `V(z)`
  occurs in `V(ϖ₁) ⊗ V(y)` exactly when `z - y` is one of the weights `(1, 0)`, `(-1, 1)`,
  `(0, -1)` of the vector representation `V(ϖ₁)`, and then once; and the same for the dual
  `V(ϖ₂)`.  Values: `3 ⊗ 3 = 6 ⊕ 3̄`, `3 ⊗ 3̄ = 8 ⊕ 1`, and
  `8 ⊗ 8 = 1 ⊕ 8 ⊕ 8 ⊕ 10 ⊕ 10̄ ⊕ 27`, where the adjoint module `8 = V(ρ)` occurs twice; in
  `8 ⊗ 3` the module `3` occurs once, a difference `2 - 1` of two terms of the formula.

## Outside the domain

The multiplicity is `0` when one of the three weights is not dominant, and when the Weyl group
is infinite, as for the affine datum `A₁⁽¹⁾`.
-/

namespace QuantumGroup

namespace CartanDatum

open WeylCharacterSanity

section Defaults

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The multiplicity is `0` when the first weight is not dominant. -/
theorem tensorMultiplicity_of_not_isDominant_left {x : I → ℤ} (hx : ¬ C.IsDominant x)
    (y z : I → ℤ) : C.tensorMultiplicity x y z = 0 :=
  if_neg fun h => hx h.1

/-- The multiplicity is `0` when the second weight is not dominant. -/
theorem tensorMultiplicity_of_not_isDominant_right (x : I → ℤ) {y : I → ℤ}
    (hy : ¬ C.IsDominant y) (z : I → ℤ) : C.tensorMultiplicity x y z = 0 :=
  if_neg fun h => hy h.2.1

/-- The multiplicity is `0` when the third weight is not dominant. -/
theorem tensorMultiplicity_of_not_isDominant (x y : I → ℤ) {z : I → ℤ}
    (hz : ¬ C.IsDominant z) : C.tensorMultiplicity x y z = 0 :=
  if_neg fun h => hz h.2.2

/-- The multiplicity is `0` when the Weyl group is infinite: the Weyl characters are `0`. -/
theorem tensorMultiplicity_of_infinite [Infinite C.weylGroup] (x y z : I → ℤ) :
    C.tensorMultiplicity x y z = 0 := by
  rw [tensorMultiplicity]
  split_ifs
  · rw [weylCharacter_eq_zero_of_weylAlternant_rho_eq_zero C x
      (weylAlternant_eq_zero_of_infinite C _)]
    simp
  · rfl

/-- Example: the multiplicities of the affine datum `A₁⁽¹⁾` are `0`. -/
theorem tensorMultiplicity_affineA1 (x y z : Fin 2 → ℤ) :
    Witness.typeAffineA1.tensorMultiplicity x y z = 0 := by
  have := infinite_weylGroup_affineA1
  exact tensorMultiplicity_of_infinite _ x y z

end Defaults

section Character

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- **The multiplicities are the structure constants of the Weyl characters.** In finite type,
for dominant weights `x` and `y`, the multiplicities `m_{xy}^z` are `0` for all but finitely
many `z`, and `χ_x χ_y = ∑ z, m_{xy}^z χ_z`: the character of `V(x) ⊗ V(y)` is the sum of the
characters of the modules `V(z)`, each taken `m_{xy}^z` times. -/
theorem IsFiniteType.weylCharacter_mul_weylCharacter (hC : C.IsFiniteType) {x y : I → ℤ}
    (hx : C.IsDominant x) (hy : C.IsDominant y) :
    (Function.support fun z => C.tensorMultiplicity x y z).Finite ∧
      C.weylCharacter x * C.weylCharacter y =
        ∑ᶠ z, C.tensorMultiplicity x y z • C.weylCharacter z := by
  classical
  have := hC.finite_weylGroup
  have : Fintype C.weylGroup := Fintype.ofFinite _
  have hfin : (Function.support fun z => C.tensorMultiplicity x y z).Finite := by
    refine Set.Finite.subset (Set.Finite.image2 (fun (w : C.weylGroup) (η : I → ℤ) =>
      ((w⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (η + y + C.rho) - C.rho) Set.finite_univ
      (C.weylCharacter x).coeff.support.finite_toSet) ?_
    intro z hz
    rw [Function.mem_support, tensorMultiplicity] at hz
    split_ifs at hz with hd
    · rw [finsum_eq_sum_of_fintype] at hz
      obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      refine ⟨w, Set.mem_univ _, C.dotAction (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) z - y,
        Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hw), ?_⟩
      simp [dotAction]
    · exact absurd rfl hz
  have hdom : ∀ z ∈ hfin.toFinset, C.IsDominant z := by
    intro z hz
    by_contra hnd
    exact (hfin.mem_toFinset.mp hz) (tensorMultiplicity_of_not_isDominant C x y hnd)
  refine ⟨hfin, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (fun z hz => by
    rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support]
    exact fun h0 => hz (by simp only [h0, zero_smul]))]
  rw [hC.weylCharacter_mul_weylCharacter_eq_sum x y hfin.toFinset hdom]
  · refine Finset.sum_congr rfl fun z hz => ?_
    rw [tensorMultiplicity, if_pos ⟨hx, hy, hdom z hz⟩]
  · intro z hz hzS
    have h := Function.notMem_support.mp fun h => hzS (hfin.mem_toFinset.mpr h)
    rw [tensorMultiplicity, if_pos ⟨hx, hy, hz⟩] at h
    exact h

/-- **The classical Racah formula.** For a Cartan datum of finite type, `q` not a root of
unity and dominant weights `x`, `y`, `z`, the multiplicity is the alternating sum over the Weyl
group of the dimensions of the weight spaces of weights `w · z - y` of the simple module of
highest weight `x` of the quantum group: the coefficients of the Weyl character in the
definition are these dimensions. -/
theorem IsFiniteType.tensorMultiplicity_eq_finsum_finrank [DecidableEq I] (hC : C.IsFiniteType)
    {k : Type*} [Field k] {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x y z : I → ℤ}
    (hx : C.IsDominant x) (hy : C.IsDominant y) (hz : C.IsDominant z) :
    C.tensorMultiplicity x y z =
      ∑ᶠ w : C.weylGroup, ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) *
        (Module.finrank k (weightSpace q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight x))
          (C.weight (C.dotAction (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) z - y))) : ℤ) := by
  rw [tensorMultiplicity, if_pos ⟨hx, hy, hz⟩]
  refine finsum_congr fun w => ?_
  rw [hC.coeff_weylCharacter hq hx]

/-- **The multiplicities are determined by the product of the characters.** In finite type,
for dominant weights `x` and `y`, every family `n` of integers that is `0` outside a finite set
of dominant weights and satisfies `χ_x χ_y = ∑ z, n_z χ_z` is the family of the
multiplicities `m_{xy}^z`. -/
theorem IsFiniteType.eq_tensorMultiplicity (hC : C.IsFiniteType) {x y : I → ℤ}
    (hx : C.IsDominant x) (hy : C.IsDominant y) {n : (I → ℤ) → ℤ}
    (hfin : (Function.support n).Finite) (hdom : ∀ z, n z ≠ 0 → C.IsDominant z)
    (h : C.weylCharacter x * C.weylCharacter y = ∑ᶠ z, n z • C.weylCharacter z) (z : I → ℤ) :
    n z = C.tensorMultiplicity x y z := by
  classical
  obtain ⟨hmfin, hm⟩ := hC.weylCharacter_mul_weylCharacter hx hy
  set S : Finset (I → ℤ) := hfin.toFinset ∪ hmfin.toFinset with hS
  have hSdom : ∀ z ∈ S, C.IsDominant z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h1
    · exact hdom z (hfin.mem_toFinset.mp h1)
    · by_contra hnd
      exact (hmfin.mem_toFinset.mp h1) (tensorMultiplicity_of_not_isDominant C x y hnd)
  have hn : ∑ᶠ z, n z • C.weylCharacter z = ∑ z ∈ S, n z • C.weylCharacter z :=
    finsum_eq_sum_of_support_subset _ fun z hz => by
      rw [Finset.mem_coe, hS, Finset.mem_union, hfin.mem_toFinset, Function.mem_support]
      exact Or.inl fun h0 => hz (by simp only [h0, zero_smul])
  have hm' : ∑ᶠ z, C.tensorMultiplicity x y z • C.weylCharacter z =
      ∑ z ∈ S, C.tensorMultiplicity x y z • C.weylCharacter z :=
    finsum_eq_sum_of_support_subset _ fun z hz => by
      rw [Finset.mem_coe, hS, Finset.mem_union, hmfin.mem_toFinset, Function.mem_support]
      exact Or.inr fun h0 => hz (by simp only [h0, zero_smul])
  have hzero : ∑ z ∈ S, (n z - C.tensorMultiplicity x y z) • C.weylCharacter z = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hn, ← hm', ← h, ← hm, sub_self]
  by_cases hz : z ∈ S
  · exact sub_eq_zero.mp (hC.eq_zero_of_sum_smul_weylCharacter_eq_zero S hSdom _ hzero hz)
  · rw [hS, Finset.mem_union, hfin.mem_toFinset, hmfin.mem_toFinset, not_or,
      Function.notMem_support, Function.notMem_support] at hz
    rw [hz.1, hz.2]

/-- **Commutativity.** In finite type the multiplicity of `V(z)` is the same in `V(x) ⊗ V(y)`
and in `V(y) ⊗ V(x)`. -/
theorem IsFiniteType.tensorMultiplicity_comm (hC : C.IsFiniteType) (x y z : I → ℤ) :
    C.tensorMultiplicity x y z = C.tensorMultiplicity y x z := by
  by_cases hx : C.IsDominant x
  · by_cases hy : C.IsDominant y
    · obtain ⟨hfin, hm⟩ := hC.weylCharacter_mul_weylCharacter hy hx
      refine (hC.eq_tensorMultiplicity hx hy hfin (fun z hz => ?_) (by rw [mul_comm, hm]) z).symm
      by_contra hnd
      exact hz (tensorMultiplicity_of_not_isDominant C y x hnd)
    · rw [tensorMultiplicity, if_neg fun h => hy h.2.1, tensorMultiplicity,
        if_neg fun h => hy h.1]
  · rw [tensorMultiplicity, if_neg fun h => hx h.1, tensorMultiplicity,
      if_neg fun h => hx h.2.1]

/-- **The trivial module is the unit.** In finite type, for dominant weights `y` and `z`, the
multiplicity of `V(z)` in `V(0) ⊗ V(y)` is `1` for `z = y` and `0` otherwise. -/
theorem IsFiniteType.tensorMultiplicity_zero_left (hC : C.IsFiniteType) {y : I → ℤ}
    (hy : C.IsDominant y) (z : I → ℤ) [Decidable (z = y)] :
    C.tensorMultiplicity 0 y z = if z = y then 1 else 0 := by
  classical
  have h0 : C.IsDominant 0 := fun i => le_rfl
  have hfin : (Function.support fun z : I → ℤ => if z = y then (1 : ℤ) else 0).Finite :=
    (Set.finite_singleton y).subset fun z hz => by
      by_contra hne
      exact hz (if_neg hne)
  have h := hC.eq_tensorMultiplicity h0 hy (n := fun z => if z = y then 1 else 0) hfin
    (fun z hz => by
      by_cases hzy : z = y
      · rw [hzy]
        exact hy
      · exact absurd (if_neg hzy) hz)
    (by
      rw [weylCharacter_zero C hC.weylAlternant_rho_ne_zero, one_mul,
        finsum_eq_single _ y fun z hz => by rw [if_neg hz, zero_smul], if_pos rfl, one_smul]) z
  rw [← h]
  congr

/-- In finite type, for dominant weights `x` and `z`, the multiplicity of `V(z)` in
`V(x) ⊗ V(0)` is `1` for `z = x` and `0` otherwise. -/
theorem IsFiniteType.tensorMultiplicity_zero_right (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) (z : I → ℤ) [Decidable (z = x)] :
    C.tensorMultiplicity x 0 z = if z = x then 1 else 0 := by
  rw [hC.tensorMultiplicity_comm, hC.tensorMultiplicity_zero_left hx]

end Character

section RankOne

variable {I : Type*} [Unique I] [Fintype I] (C : CartanDatum I)

/-- In rank one the weights of the Weyl character of the weight `a ≥ 0` are
`a, a - 2, …, -a`, with multiplicity one. -/
theorem coeff_weylCharacter_of_unique (a : ℕ) (e : ℤ) :
    (C.weylCharacter fun _ => (a : ℤ)).coeff (fun _ => e) =
      if -(a : ℤ) ≤ e ∧ e ≤ a ∧ (2 : ℤ) ∣ a - e then 1 else 0 := by
  classical
  rw [weylCharacter_of_unique C _ a rfl, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hs : ∀ j : ℕ, (j • C.simpleRoot default) default = 2 * (j : ℤ) := by
    intro j
    have h2 : C.simpleRoot default default = 2 := C.cartan_diag default
    rw [Pi.smul_apply, nsmul_eq_mul, h2, mul_comm]
  have hα : ∀ j : ℕ, ((fun _ : I => (a : ℤ)) - j • C.simpleRoot default = fun _ => e) ↔
      (a : ℤ) - 2 * j = e := by
    intro j
    constructor
    · intro h
      have h1 := congrFun h default
      rw [Pi.sub_apply, hs] at h1
      exact h1
    · intro h
      funext i
      rw [Unique.eq_default i, Pi.sub_apply, hs]
      exact h
  simp only [hα]
  split_ifs with hc
  · obtain ⟨k, hk⟩ := hc.2.2
    rw [Finset.sum_eq_single k.toNat]
    · rw [if_pos]
      omega
    · intro j _ hj
      rw [if_neg]
      omega
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg]
    intro h
    have := Finset.mem_range.mp hj
    exact hc ⟨by omega, by omega, ⟨j, by omega⟩⟩

/-- **The rule of Clebsch and Gordan for `𝔰𝔩₂`.** In rank one, the module `V(c)` occurs in
`V(a) ⊗ V(b)` exactly when `|a - b| ≤ c ≤ a + b` and `a + b + c` is even, and then once. -/
theorem tensorMultiplicity_of_unique (a b c : ℕ) :
    C.tensorMultiplicity (fun _ => (a : ℤ)) (fun _ => (b : ℤ)) (fun _ => (c : ℤ)) =
      if (a : ℤ) - b ≤ c ∧ (b : ℤ) - a ≤ c ∧ (c : ℤ) ≤ a + b ∧ (2 : ℤ) ∣ a + b + c
        then 1 else 0 := by
  have hd : ∀ n : ℕ, C.IsDominant fun _ => (n : ℤ) := fun n _ => Int.natCast_nonneg n
  have h1 : C.dotAction ((1 : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (fun _ => (c : ℤ)) -
      (fun _ => (b : ℤ)) = fun _ => (c : ℤ) - b := by
    funext i
    simp [dotAction]
  have h2 : C.dotAction (LinearEquiv.neg ℤ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (fun _ => (c : ℤ)) -
      (fun _ => (b : ℤ)) = fun _ => -(c : ℤ) - 2 - b := by
    funext i
    simp [dotAction, rho]
    ring
  rw [tensorMultiplicity, if_pos ⟨hd a, hd b, hd c⟩, C.finsum_weylGroup_of_unique, h1, h2,
    coeff_weylCharacter_of_unique, coeff_weylCharacter_of_unique, det_neg_of_unique]
  simp only [Subgroup.coe_one, map_one, Units.val_one, one_mul, Units.val_neg, neg_mul]
  split_ifs <;> omega

/-- A weight of rank one is the vector of its coordinate. -/
private theorem vec1_eq (n : ℕ) : (![(n : ℤ)] : Fin 1 → ℤ) = fun _ => (n : ℤ) := by
  funext i
  fin_cases i
  rfl

/-- `2 ⊗ 2 = 3 ⊕ 1` for the Cartan datum `typeA 1` of `𝔰𝔩₂`: in `V(ϖ) ⊗ V(ϖ)` the modules
`V(2ϖ)` and `V(0)` occur once, and `V(ϖ)` and `V(4ϖ)` do not occur. -/
theorem tensorMultiplicity_typeA1_two_two :
    (typeA 1).tensorMultiplicity ![1] ![1] ![2] = 1 ∧
      (typeA 1).tensorMultiplicity ![1] ![1] ![0] = 1 ∧
      (typeA 1).tensorMultiplicity ![1] ![1] ![1] = 0 ∧
      (typeA 1).tensorMultiplicity ![1] ![1] ![4] = 0 := by
  have h := fun c : ℕ => tensorMultiplicity_of_unique (typeA 1) 1 1 c
  simp only [← vec1_eq] at h
  exact ⟨by simpa using h 2, by simpa using h 0, by simpa using h 1, by simpa using h 4⟩

end RankOne

section TypeA2

/-- The Cartan matrix of `typeA 2`. -/
private theorem cartan_typeA2 : (typeA 2).cartan = !![2, -1; -1, 2] := by decide

/-- A weight of rank two is the vector of its two coordinates. -/
private theorem eq_vec2 (y : Fin 2 → ℤ) : y = ![y 0, y 1] := by
  funext j
  fin_cases j <;> rfl

/-- **The rule of Pieri for `𝔰𝔩₃`.** For dominant weights `y` and `z`, the multiplicity of
`V(z)` in `V(ϖ₁) ⊗ V(y)` is `1` when `z - y` is one of the three weights `(1, 0)`, `(-1, 1)`,
`(0, -1)` of the vector representation, and `0` otherwise. -/
theorem tensorMultiplicity_typeA2_fundamental {y z : Fin 2 → ℤ} (hy : (typeA 2).IsDominant y)
    (hz : (typeA 2).IsDominant z) :
    (typeA 2).tensorMultiplicity ![1, 0] y z =
      if z - y = ![1, 0] ∨ z - y = ![-1, 1] ∨ z - y = ![0, -1] then 1 else 0 := by
  have hx : (typeA 2).IsDominant ![1, 0] := fun i => by fin_cases i <;> simp
  rw [tensorMultiplicity, if_pos ⟨hx, hy, hz⟩, eq_vec2 y, eq_vec2 z,
    finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
  simp only [coeff_weylCharacter_fundamental_of_typeA2 _ cartan_typeA2]
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hz 0
  have h3 := hz 1
  have e : ∀ p q : ℤ, (![z 0, z 1] : Fin 2 → ℤ) - ![y 0, y 1] = ![p, q] ↔
      z 0 - y 0 = p ∧ z 1 - y 1 = q := by
    intro p q
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩
      funext j
      fin_cases j <;> rfl
  simp only [e]
  rw [if_neg (by omega : ¬ ((-z 0 - 2 - y 0 = 1 ∧ z 0 + z 1 + 1 - y 1 = 0) ∨
      (-z 0 - 2 - y 0 = -1 ∧ z 0 + z 1 + 1 - y 1 = 1) ∨
      (-z 0 - 2 - y 0 = 0 ∧ z 0 + z 1 + 1 - y 1 = -1))),
    if_neg (by omega : ¬ ((z 0 + z 1 + 1 - y 0 = 1 ∧ -z 1 - 2 - y 1 = 0) ∨
      (z 0 + z 1 + 1 - y 0 = -1 ∧ -z 1 - 2 - y 1 = 1) ∨
      (z 0 + z 1 + 1 - y 0 = 0 ∧ -z 1 - 2 - y 1 = -1))),
    if_neg (by omega : ¬ ((-z 0 - z 1 - 3 - y 0 = 1 ∧ z 0 - y 1 = 0) ∨
      (-z 0 - z 1 - 3 - y 0 = -1 ∧ z 0 - y 1 = 1) ∨
      (-z 0 - z 1 - 3 - y 0 = 0 ∧ z 0 - y 1 = -1))),
    if_neg (by omega : ¬ ((z 1 - y 0 = 1 ∧ -z 0 - z 1 - 3 - y 1 = 0) ∨
      (z 1 - y 0 = -1 ∧ -z 0 - z 1 - 3 - y 1 = 1) ∨
      (z 1 - y 0 = 0 ∧ -z 0 - z 1 - 3 - y 1 = -1))),
    if_neg (by omega : ¬ ((-z 1 - 2 - y 0 = 1 ∧ -z 0 - 2 - y 1 = 0) ∨
      (-z 1 - 2 - y 0 = -1 ∧ -z 0 - 2 - y 1 = 1) ∨
      (-z 1 - 2 - y 0 = 0 ∧ -z 0 - 2 - y 1 = -1)))]
  ring

/-- A vector of two nonnegative integers is a dominant weight. -/
private theorem isDominant_vec2 {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (typeA 2).IsDominant ![a, b] := fun i => by
  fin_cases i
  · exact ha
  · exact hb

/-- **The rule of Pieri for the dual of the vector representation of `𝔰𝔩₃`.** For dominant
weights `y` and `z`, the multiplicity of `V(z)` in `V(ϖ₂) ⊗ V(y)` is `1` when `z - y` is one of
the three weights `(0, 1)`, `(1, -1)`, `(-1, 0)`, and `0` otherwise. -/
theorem tensorMultiplicity_typeA2_fundamental_dual {y z : Fin 2 → ℤ}
    (hy : (typeA 2).IsDominant y) (hz : (typeA 2).IsDominant z) :
    (typeA 2).tensorMultiplicity ![0, 1] y z =
      if z - y = ![0, 1] ∨ z - y = ![1, -1] ∨ z - y = ![-1, 0] then 1 else 0 := by
  rw [tensorMultiplicity, if_pos ⟨isDominant_vec2 le_rfl zero_le_one, hy, hz⟩, eq_vec2 y,
    eq_vec2 z, finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
  simp only [coeff_weylCharacter_fundamental_dual_of_typeA2 _ cartan_typeA2]
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hz 0
  have h3 := hz 1
  have e : ∀ p q : ℤ, (![z 0, z 1] : Fin 2 → ℤ) - ![y 0, y 1] = ![p, q] ↔
      z 0 - y 0 = p ∧ z 1 - y 1 = q := by
    intro p q
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩
      funext j
      fin_cases j <;> rfl
  simp only [e]
  rw [if_neg (by omega : ¬ ((-z 0 - 2 - y 0 = 0 ∧ z 0 + z 1 + 1 - y 1 = 1) ∨
      (-z 0 - 2 - y 0 = 1 ∧ z 0 + z 1 + 1 - y 1 = -1) ∨
      (-z 0 - 2 - y 0 = -1 ∧ z 0 + z 1 + 1 - y 1 = 0))),
    if_neg (by omega : ¬ ((z 0 + z 1 + 1 - y 0 = 0 ∧ -z 1 - 2 - y 1 = 1) ∨
      (z 0 + z 1 + 1 - y 0 = 1 ∧ -z 1 - 2 - y 1 = -1) ∨
      (z 0 + z 1 + 1 - y 0 = -1 ∧ -z 1 - 2 - y 1 = 0))),
    if_neg (by omega : ¬ ((-z 0 - z 1 - 3 - y 0 = 0 ∧ z 0 - y 1 = 1) ∨
      (-z 0 - z 1 - 3 - y 0 = 1 ∧ z 0 - y 1 = -1) ∨
      (-z 0 - z 1 - 3 - y 0 = -1 ∧ z 0 - y 1 = 0))),
    if_neg (by omega : ¬ ((z 1 - y 0 = 0 ∧ -z 0 - z 1 - 3 - y 1 = 1) ∨
      (z 1 - y 0 = 1 ∧ -z 0 - z 1 - 3 - y 1 = -1) ∨
      (z 1 - y 0 = -1 ∧ -z 0 - z 1 - 3 - y 1 = 0))),
    if_neg (by omega : ¬ ((-z 1 - 2 - y 0 = 0 ∧ -z 0 - 2 - y 1 = 1) ∨
      (-z 1 - 2 - y 0 = 1 ∧ -z 0 - 2 - y 1 = -1) ∨
      (-z 1 - 2 - y 0 = -1 ∧ -z 0 - 2 - y 1 = 0)))]
  ring

/-- `3 ⊗ 3 = 6 ⊕ 3̄`: in `V(ϖ₁) ⊗ V(ϖ₁)` the modules `V(2ϖ₁)` and `V(ϖ₂)` occur once, and
`V(ϖ₁)`, the trivial module and `V(ϖ₁ + ϖ₂)` do not occur. -/
theorem tensorMultiplicity_typeA2_three_three :
    (typeA 2).tensorMultiplicity ![1, 0] ![1, 0] ![2, 0] = 1 ∧
      (typeA 2).tensorMultiplicity ![1, 0] ![1, 0] ![0, 1] = 1 ∧
      (typeA 2).tensorMultiplicity ![1, 0] ![1, 0] ![1, 0] = 0 ∧
      (typeA 2).tensorMultiplicity ![1, 0] ![1, 0] ![0, 0] = 0 ∧
      (typeA 2).tensorMultiplicity ![1, 0] ![1, 0] ![1, 1] = 0 := by
  simp only [tensorMultiplicity_typeA2_fundamental (isDominant_vec2 zero_le_one le_rfl)
    (isDominant_vec2 zero_le_two le_rfl),
    tensorMultiplicity_typeA2_fundamental (isDominant_vec2 zero_le_one le_rfl)
    (isDominant_vec2 le_rfl zero_le_one),
    tensorMultiplicity_typeA2_fundamental (isDominant_vec2 zero_le_one le_rfl)
    (isDominant_vec2 zero_le_one le_rfl),
    tensorMultiplicity_typeA2_fundamental (isDominant_vec2 zero_le_one le_rfl)
    (isDominant_vec2 le_rfl le_rfl),
    tensorMultiplicity_typeA2_fundamental (isDominant_vec2 zero_le_one le_rfl)
    (isDominant_vec2 zero_le_one zero_le_one)]
  decide

/-- `3 ⊗ 3̄ = 8 ⊕ 1`: in `V(ϖ₁) ⊗ V(ϖ₂)` the adjoint module `V(ϖ₁ + ϖ₂)` and the trivial module
occur once, and `V(ϖ₁)` and `V(ϖ₂)` do not occur. -/
theorem tensorMultiplicity_typeA2_three_dual :
    (typeA 2).tensorMultiplicity ![1, 0] ![0, 1] ![1, 1] = 1 ∧
      (typeA 2).tensorMultiplicity ![1, 0] ![0, 1] ![0, 0] = 1 ∧
      (typeA 2).tensorMultiplicity ![1, 0] ![0, 1] ![1, 0] = 0 ∧
      (typeA 2).tensorMultiplicity ![1, 0] ![0, 1] ![0, 1] = 0 := by
  simp only [tensorMultiplicity_typeA2_fundamental (isDominant_vec2 le_rfl zero_le_one)
    (isDominant_vec2 zero_le_one zero_le_one),
    tensorMultiplicity_typeA2_fundamental (isDominant_vec2 le_rfl zero_le_one)
    (isDominant_vec2 le_rfl le_rfl),
    tensorMultiplicity_typeA2_fundamental (isDominant_vec2 le_rfl zero_le_one)
    (isDominant_vec2 zero_le_one le_rfl),
    tensorMultiplicity_typeA2_fundamental (isDominant_vec2 le_rfl zero_le_one)
    (isDominant_vec2 le_rfl zero_le_one)]
  decide

/-- The trivial module is the unit: for a dominant weight `y`, the module `V(ϖ₁)` occurs in
`V(ϖ₁) ⊗ V(0)` once and `V(y)` occurs in `V(ϖ₁) ⊗ V(0)` only for `y = ϖ₁`. -/
theorem tensorMultiplicity_typeA2_fundamental_zero {z : Fin 2 → ℤ}
    (hz : (typeA 2).IsDominant z) :
    (typeA 2).tensorMultiplicity ![1, 0] 0 z = if z = ![1, 0] then 1 else 0 := by
  have h0 : (typeA 2).IsDominant 0 := fun i => le_rfl
  have h2 := hz 0
  have h3 := hz 1
  rw [tensorMultiplicity_typeA2_fundamental h0 hz, sub_zero]
  have e : ∀ p q : ℤ, z = ![p, q] ↔ z 0 = p ∧ z 1 = q := by
    intro p q
    constructor
    · rintro h
      rw [h]
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact eq_vec2 z
  simp only [e]
  split_ifs <;> omega

/-- The tensor product is commutative on the fundamental weights: `V(z)` has the same
multiplicity in `V(ϖ₁) ⊗ V(ϖ₂)` and in `V(ϖ₂) ⊗ V(ϖ₁)`, for every dominant weight `z`. -/
theorem tensorMultiplicity_typeA2_fundamental_comm {z : Fin 2 → ℤ}
    (hz : (typeA 2).IsDominant z) :
    (typeA 2).tensorMultiplicity ![1, 0] ![0, 1] z =
      (typeA 2).tensorMultiplicity ![0, 1] ![1, 0] z := by
  have h2 := hz 0
  have h3 := hz 1
  rw [tensorMultiplicity_typeA2_fundamental (isDominant_vec2 le_rfl zero_le_one) hz,
    tensorMultiplicity_typeA2_fundamental_dual (isDominant_vec2 zero_le_one le_rfl) hz]
  have e : ∀ a b p q : ℤ, z - ![a, b] = ![p, q] ↔ z 0 - a = p ∧ z 1 - b = q := by
    intro a b p q
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩
      funext j
      fin_cases j <;> rfl
  simp only [e]
  split_ifs <;> omega

/-- `8 ⊗ 8 = 1 ⊕ 8 ⊕ 8 ⊕ 10 ⊕ 10̄ ⊕ 27`: in the tensor square of the adjoint module `V(ρ)`,
`ρ = ϖ₁ + ϖ₂`, the adjoint module occurs twice, the trivial module and the modules `V(3ϖ₁)`,
`V(3ϖ₂)`, `V(2ρ)` occur once, and `V(ϖ₁)` does not occur.  The dimensions add up:
`1 + 2 * 8 + 10 + 10 + 27 = 64`. -/
theorem tensorMultiplicity_typeA2_adjoint_adjoint :
    (typeA 2).tensorMultiplicity ![1, 1] ![1, 1] ![1, 1] = 2 ∧
      (typeA 2).tensorMultiplicity ![1, 1] ![1, 1] ![0, 0] = 1 ∧
      (typeA 2).tensorMultiplicity ![1, 1] ![1, 1] ![3, 0] = 1 ∧
      (typeA 2).tensorMultiplicity ![1, 1] ![1, 1] ![0, 3] = 1 ∧
      (typeA 2).tensorMultiplicity ![1, 1] ![1, 1] ![2, 2] = 1 ∧
      (typeA 2).tensorMultiplicity ![1, 1] ![1, 1] ![1, 0] = 0 := by
  have hρ : (typeA 2).IsDominant ![1, 1] := isDominant_vec2 zero_le_one zero_le_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tensorMultiplicity, if_pos ⟨hρ, hρ, hρ⟩,
      finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
    simp only [coeff_weylCharacter_adjoint_of_typeA2 _ cartan_typeA2]
    decide
  · rw [tensorMultiplicity, if_pos ⟨hρ, hρ, isDominant_vec2 le_rfl le_rfl⟩,
      finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
    simp only [coeff_weylCharacter_adjoint_of_typeA2 _ cartan_typeA2]
    decide
  · rw [tensorMultiplicity, if_pos ⟨hρ, hρ, isDominant_vec2 zero_le_three le_rfl⟩,
      finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
    simp only [coeff_weylCharacter_adjoint_of_typeA2 _ cartan_typeA2]
    decide
  · rw [tensorMultiplicity, if_pos ⟨hρ, hρ, isDominant_vec2 le_rfl zero_le_three⟩,
      finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
    simp only [coeff_weylCharacter_adjoint_of_typeA2 _ cartan_typeA2]
    decide
  · rw [tensorMultiplicity, if_pos ⟨hρ, hρ, isDominant_vec2 zero_le_two zero_le_two⟩,
      finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
    simp only [coeff_weylCharacter_adjoint_of_typeA2 _ cartan_typeA2]
    decide
  · rw [tensorMultiplicity, if_pos ⟨hρ, hρ, isDominant_vec2 zero_le_one le_rfl⟩,
      finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
    simp only [coeff_weylCharacter_adjoint_of_typeA2 _ cartan_typeA2]
    decide

/-- `8 ⊗ 3 = 3 ⊕ 6̄ ⊕ 15`: the module `V(ϖ₁)` occurs once in `V(ρ) ⊗ V(ϖ₁)`.  In the formula
the identity contributes the multiplicity `2` of the weight `0` of the adjoint module, and a
reflection contributes `-1`. -/
theorem tensorMultiplicity_typeA2_adjoint_three :
    (typeA 2).tensorMultiplicity ![1, 1] ![1, 0] ![1, 0] = 1 ∧
      (typeA 2).tensorMultiplicity ![1, 1] ![1, 0] ![0, 2] = 1 ∧
      (typeA 2).tensorMultiplicity ![1, 1] ![1, 0] ![2, 1] = 1 ∧
      (typeA 2).tensorMultiplicity ![1, 1] ![1, 0] ![0, 0] = 0 := by
  have hρ : (typeA 2).IsDominant ![1, 1] := isDominant_vec2 zero_le_one zero_le_one
  have h1 : (typeA 2).IsDominant ![1, 0] := isDominant_vec2 zero_le_one le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tensorMultiplicity, if_pos ⟨hρ, h1, h1⟩,
      finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
    simp only [coeff_weylCharacter_adjoint_of_typeA2 _ cartan_typeA2]
    decide
  · rw [tensorMultiplicity, if_pos ⟨hρ, h1, isDominant_vec2 le_rfl zero_le_two⟩,
      finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
    simp only [coeff_weylCharacter_adjoint_of_typeA2 _ cartan_typeA2]
    decide
  · rw [tensorMultiplicity, if_pos ⟨hρ, h1, isDominant_vec2 zero_le_two zero_le_one⟩,
      finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
    simp only [coeff_weylCharacter_adjoint_of_typeA2 _ cartan_typeA2]
    decide
  · rw [tensorMultiplicity, if_pos ⟨hρ, h1, isDominant_vec2 le_rfl le_rfl⟩,
      finsum_det_mul_coeff_dotAction_of_typeA2 _ cartan_typeA2]
    simp only [coeff_weylCharacter_adjoint_of_typeA2 _ cartan_typeA2]
    decide

/-- The dominance conditions matter: the weight `(-3, 2) = s₁ · ϖ₁` is not dominant and the
multiplicity of `V(ϖ₁) ⊗ V(0)` at it is `0`, where the alternating sum of the formula would
give `-1`. -/
theorem tensorMultiplicity_typeA2_not_isDominant :
    (typeA 2).tensorMultiplicity ![1, 0] 0 ![-3, 2] = 0 :=
  tensorMultiplicity_of_not_isDominant _ _ _ fun h => absurd (h 0) (by decide)

end TypeA2

end CartanDatum

end QuantumGroup
