/-
Tests for Weyl alternants and Weyl characters.
-/
import Canon.QuantumGroup.WeylCharacter
import Canon.Lemmas.Links3.QuantumGroup.HarishChandra
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.QuantumGroup.UhXiHom
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.RootSystem.Witnesses.SmallRank
import Mathlib

/-!
# Tests for the Weyl character formula

* The alternant: it is the alternating sum over a finite Weyl group, it is alternating in the
  weight and skew under the action of the Weyl group on the group ring, and it vanishes on the
  walls.
* The character: it is the unique quotient of the two alternants, it is invariant under the
  Weyl group and alternating for the shifted action, and `χ_0 = 1`.
* Rank one: the Weyl group has two elements, `χ_n = e^n + e^(n - 2) + ⋯ + e^(-n)`, and this is
  the character of the simple module of highest weight `n` of the quantum group.
* Finite type: the alternant of `ρ` is not `0` and divides every alternant, so that no default
  value is reached; the coefficients of the character of a dominant weight are the dimensions of
  the weight spaces of the simple module.
* Central elements: for quantum `𝔰𝔩₂` the quantum trace of the clasp element in the simple module
  of highest weight `n` is the one central element with the Harish-Chandra image `χ_n`.
* Type `A₂`: the six terms of the alternant, the characters of the two fundamental weights and
  of the adjoint representation.
* Outside the domain of the sources: for the affine datum `A₁⁽¹⁾` the Weyl group is infinite and
  alternants and characters are `0`.
-/

namespace QuantumGroup

namespace WeylCharacterSanity

open CartanDatum

/-! ### The alternant -/

section Alternant

variable {I : Type*} (C : CartanDatum I)

/-- When the Weyl group is finite, the alternant is the alternating sum over it. -/
theorem weylAlternant_eq_sum [Fintype C.weylGroup] (x : I → ℤ) :
    C.weylAlternant x = ∑ w : C.weylGroup,
      AddMonoidAlgebra.single ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x)
        ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) := by
  rw [weylAlternant, finsum_eq_sum_of_fintype]

/-- When the Weyl group is infinite, the alternant is `0`. -/
theorem weylAlternant_eq_zero_of_infinite [Infinite C.weylGroup] (x : I → ℤ) :
    C.weylAlternant x = 0 := by
  rw [weylAlternant]
  apply finsum_of_infinite_support
  have : (Function.support fun w : C.weylGroup =>
      AddMonoidAlgebra.single ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x)
        ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ)) = Set.univ := by
    ext w
    simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq,
      AddMonoidAlgebra.single_eq_zero]
    exact Units.ne_zero _
  rw [this]
  exact Set.infinite_univ

/-- When the index set is infinite, the simple reflections are infinitely many elements of the
Weyl group, so that every alternant is `0`. -/
theorem weylAlternant_eq_zero_of_infinite_index [Infinite I] (x : I → ℤ) :
    C.weylAlternant x = 0 := by
  classical
  have hinj : Function.Injective fun i : I =>
      (⟨C.simpleReflectionEquiv i, C.simpleReflectionEquiv_mem i⟩ : C.weylGroup) := by
    intro i j h
    by_contra hij
    have h1 := congrArg (fun w : C.weylGroup =>
      (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (Pi.single i 1) i) h
    simp only [simpleReflectionEquiv_apply, simpleReflection, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (Ne.symm hij), simpleRoot, C.cartan_diag, one_smul, zero_smul] at h1
    norm_num at h1
  have := Infinite.of_injective _ hinj
  exact weylAlternant_eq_zero_of_infinite C x

/-- The sign of an element of the Weyl group squares to `1`. -/
theorem det_mul_self (w : C.weylGroup) :
    ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) *
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) = 1 := by
  rcases Int.units_eq_one_or (LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) with h | h <;>
    rw [h] <;> norm_num

/-- The alternant is alternating in the weight: moving the weight by an element `w` of the Weyl
group multiplies the alternant by the sign of `w`. -/
theorem weylAlternant_apply (w : C.weylGroup) (x : I → ℤ) :
    C.weylAlternant ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x) =
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) • C.weylAlternant x := by
  have h := finsum_comp_equiv (Equiv.mulRight w) (f := fun u : C.weylGroup =>
    ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) •
      AddMonoidAlgebra.single ((u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x)
        ((LinearEquiv.det (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ))
  rw [weylAlternant, weylAlternant, smul_finsum, ← h]
  refine finsum_congr fun u => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, LinearEquiv.mul_apply, map_mul, Units.val_mul,
    AddMonoidAlgebra.smul_single, smul_eq_mul]
  rw [mul_comm, mul_assoc, det_mul_self, mul_one]

/-- The alternant changes sign when the weight is moved by a simple reflection. -/
theorem weylAlternant_simpleReflection [Fintype I] (i : I) (x : I → ℤ) :
    C.weylAlternant (C.simpleReflection i x) = -C.weylAlternant x := by
  have h := weylAlternant_apply C ⟨C.simpleReflectionEquiv i, C.simpleReflectionEquiv_mem i⟩ x
  rw [C.simpleReflectionEquiv_apply, C.det_simpleReflectionEquiv] at h
  rw [h]
  simp

/-- The alternant vanishes on the walls: at a weight fixed by a simple reflection it is `0`. -/
theorem weylAlternant_eq_zero_of_simpleReflection_eq [Fintype I] {i : I} {x : I → ℤ}
    (h : C.simpleReflection i x = x) : C.weylAlternant x = 0 := by
  have h1 := weylAlternant_simpleReflection C i x
  rw [h] at h1
  have h2 : (2 : ℤ) • C.weylAlternant x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The alternant is skew under the action of the Weyl group on the group ring. -/
theorem mapDomain_weylAlternant (w : C.weylGroup) (x : I → ℤ) :
    AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) (C.weylAlternant x) =
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) • C.weylAlternant x := by
  rcases finite_or_infinite C.weylGroup with hfin | hinf
  · have := Fintype.ofFinite C.weylGroup
    have hmap : AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)))
        (∑ u : C.weylGroup, AddMonoidAlgebra.single ((u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x)
          ((LinearEquiv.det (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ)) =
        ∑ u : C.weylGroup, AddMonoidAlgebra.single
          ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) ((u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x))
          ((LinearEquiv.det (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) := by
      have hφ : ∀ y, AddMonoidAlgebra.mapDomainRingHom ℤ
          (AddMonoidHomClass.toAddMonoidHom (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) y =
          AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) y := fun _ => rfl
      rw [← hφ, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hφ, AddMonoidAlgebra.mapDomain_single]
    have h := Equiv.sum_comp (Equiv.mulLeft w) (fun u : C.weylGroup =>
      ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) •
        AddMonoidAlgebra.single ((u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) x)
          ((LinearEquiv.det (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ))
    rw [weylAlternant_eq_sum, hmap, Finset.smul_sum, ← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, LinearEquiv.mul_apply, map_mul,
      Units.val_mul, AddMonoidAlgebra.smul_single, smul_eq_mul]
    rw [← mul_assoc, det_mul_self, one_mul]
  · rw [weylAlternant_eq_zero_of_infinite, smul_zero]
    exact AddMonoidAlgebra.mapDomain_zero _

end Alternant

/-! ### The character -/

section Character

variable {I : Type*} (C : CartanDatum I)

/-- The Weyl character is the only solution `χ` of `A_ρ χ = A_(x + ρ)`, when the alternant
`A_ρ` of `ρ` is not `0`. -/
theorem weylCharacter_eq_of_mul_eq {x : I → ℤ} {χ : AddMonoidAlgebra ℤ (I → ℤ)}
    (hρ : C.weylAlternant C.rho ≠ 0)
    (h : C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho)) : C.weylCharacter x = χ := by
  have hex : C.weylAlternant C.rho ≠ 0 ∧
      ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho) := ⟨hρ, χ, h⟩
  rw [weylCharacter, dif_pos hex]
  exact mul_left_cancel₀ hρ (hex.2.choose_spec.trans h.symm)

/-- When the alternant of `ρ` is `0`, the character is `0`. -/
theorem weylCharacter_eq_zero_of_weylAlternant_rho_eq_zero (x : I → ℤ)
    (h : C.weylAlternant C.rho = 0) : C.weylCharacter x = 0 := by
  rw [weylCharacter, dif_neg fun h' => h'.1 h]

/-- When the alternant of `x + ρ` is not a multiple of the alternant of `ρ`, the character is
`0`. -/
theorem weylCharacter_eq_zero_of_not_exists (x : I → ℤ)
    (h : ¬ ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho)) :
    C.weylCharacter x = 0 := by
  rw [weylCharacter, dif_neg fun h' => h h'.2]

/-- Weyl's formula as an identity in the group ring: `A_ρ χ_x = A_(x + ρ)`, whenever the
alternant of `x + ρ` is a multiple of the alternant of `ρ`. -/
theorem weylAlternant_rho_mul_weylCharacter (x : I → ℤ)
    (h : ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho)) :
    C.weylAlternant C.rho * C.weylCharacter x = C.weylAlternant (x + C.rho) := by
  obtain ⟨χ, hχ⟩ := h
  by_cases hρ : C.weylAlternant C.rho = 0
  · rw [← hχ, hρ, zero_mul, zero_mul]
  · rw [weylCharacter_eq_of_mul_eq C hρ hχ, hχ]

/-- The character of the weight `0` is `1`. -/
theorem weylCharacter_zero (hρ : C.weylAlternant C.rho ≠ 0) : C.weylCharacter 0 = 1 :=
  weylCharacter_eq_of_mul_eq C hρ (by rw [mul_one, zero_add])

/-- The character is invariant under the action of the Weyl group on the group ring. -/
theorem mapDomain_weylCharacter (w : C.weylGroup) (x : I → ℤ) :
    AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) (C.weylCharacter x) =
      C.weylCharacter x := by
  by_cases h : C.weylAlternant C.rho ≠ 0 ∧
      ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho)
  · obtain ⟨hρ, χ, hχ⟩ := h
    rw [weylCharacter_eq_of_mul_eq C hρ hχ]
    have h1 := congrArg (AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)))) hχ
    rw [AddMonoidAlgebra.mapDomain_mul, mapDomain_weylAlternant, mapDomain_weylAlternant,
      smul_mul_assoc] at h1
    have h2 := smul_right_injective (AddMonoidAlgebra ℤ (I → ℤ))
      (Units.ne_zero (LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)))) h1
    exact mul_left_cancel₀ hρ (h2.trans hχ.symm)
  · rw [weylCharacter, dif_neg h]
    exact AddMonoidAlgebra.mapDomain_zero _

/-- The character is alternating for the shifted action of the simple reflections:
`χ_(s_i (x + ρ) - ρ) = -χ_x`. -/
theorem weylCharacter_simpleReflection_add_rho_sub_rho [Fintype I] (i : I) (x : I → ℤ) :
    C.weylCharacter (C.simpleReflection i (x + C.rho) - C.rho) = -C.weylCharacter x := by
  have hs : ∀ y : I → ℤ, C.weylAlternant (C.simpleReflection i (y + C.rho) - C.rho + C.rho) =
      -C.weylAlternant (y + C.rho) := by
    intro y
    rw [sub_add_cancel, weylAlternant_simpleReflection]
  have hinv : C.simpleReflection i (C.simpleReflection i (x + C.rho) - C.rho + C.rho) - C.rho =
      x := by
    rw [sub_add_cancel, C.simpleReflection_involutive i, add_sub_cancel_right]
  by_cases hρ : C.weylAlternant C.rho = 0
  · rw [weylCharacter_eq_zero_of_weylAlternant_rho_eq_zero C _ hρ,
      weylCharacter_eq_zero_of_weylAlternant_rho_eq_zero C _ hρ, neg_zero]
  · by_cases h : ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho)
    · obtain ⟨χ, hχ⟩ := h
      rw [weylCharacter_eq_of_mul_eq C hρ hχ]
      exact weylCharacter_eq_of_mul_eq C hρ (by rw [hs, mul_neg, hχ])
    · rw [weylCharacter_eq_zero_of_not_exists C x h, neg_zero]
      refine weylCharacter_eq_zero_of_not_exists C _ ?_
      rintro ⟨χ, hχ⟩
      refine h ⟨-χ, ?_⟩
      rw [hs] at hχ
      rw [mul_neg, hχ, neg_neg]

end Character

/-! ### Rank one -/

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- In rank one the Weyl group has exactly two elements. -/
theorem card_weylGroup_of_unique : Nat.card C.weylGroup = 2 := by
  classical
  have h : (C.weylGroup : Set ((I → ℤ) ≃ₗ[ℤ] (I → ℤ))) = {1, LinearEquiv.neg ℤ} := by
    ext w
    exact C.mem_weylGroup_iff_of_unique w
  rw [← SetLike.coe_sort_coe, h, Nat.card_coe_set_eq,
    Set.ncard_pair (Ne.symm neg_ne_one_of_unique)]

/-- In rank one the alternant of `x` is `e^x - e^(-x)`. -/
theorem weylAlternant_of_unique (x : I → ℤ) :
    C.weylAlternant x = AddMonoidAlgebra.single x 1 - AddMonoidAlgebra.single (-x) 1 := by
  rw [weylAlternant, C.finsum_weylGroup_of_unique]
  simp [det_neg_of_unique, sub_eq_add_neg, AddMonoidAlgebra.single_neg]

/-- In rank one the alternant of `ρ` is not `0`. -/
theorem weylAlternant_rho_ne_zero_of_unique : C.weylAlternant C.rho ≠ 0 := by
  rw [weylAlternant_of_unique, sub_ne_zero]
  intro h
  have h1 := AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) h
  have h2 := congrFun h1 default
  simp [rho] at h2

/-- In rank one the character of the weight `n ≥ 0` is
`e^n + e^(n - 2) + ⋯ + e^(-n)`: the sum of the `e^(x - j α)` for `0 ≤ j ≤ n`. -/
theorem weylCharacter_of_unique (x : I → ℤ) (n : ℕ) (hx : x default = n) :
    C.weylCharacter x = ∑ j ∈ Finset.range (n + 1),
      AddMonoidAlgebra.single (x - j • C.simpleRoot default) (1 : ℤ) := by
  have hα : ∀ j : ℕ, -C.rho + (x - j • C.simpleRoot default) =
      x + C.rho - (j + 1) • C.simpleRoot default := by
    intro j
    funext i
    rw [Unique.eq_default i]
    simp [simpleRoot, rho, C.cartan_diag]
    ring
  have hlast : x + C.rho - (n + 1) • C.simpleRoot default = -(x + C.rho) := by
    funext i
    rw [Unique.eq_default i]
    simp [simpleRoot, rho, C.cartan_diag, hx]
    ring
  refine weylCharacter_eq_of_mul_eq C (weylAlternant_rho_ne_zero_of_unique C) ?_
  have hterm : ∀ j : ℕ, (AddMonoidAlgebra.single C.rho 1 - AddMonoidAlgebra.single (-C.rho) 1) *
      AddMonoidAlgebra.single (x - j • C.simpleRoot default) (1 : ℤ) =
      AddMonoidAlgebra.single (x + C.rho - j • C.simpleRoot default) (1 : ℤ) -
        AddMonoidAlgebra.single (x + C.rho - (j + 1) • C.simpleRoot default) (1 : ℤ) := by
    intro j
    rw [sub_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one,
      hα j]
    congr 2
    abel
  rw [weylAlternant_of_unique, weylAlternant_of_unique, Finset.mul_sum,
    Finset.sum_congr rfl fun j _ => hterm j,
    Finset.sum_range_sub' (fun j : ℕ =>
      AddMonoidAlgebra.single (x + C.rho - j • C.simpleRoot default) (1 : ℤ)),
    hlast, zero_smul, sub_zero]

/-- In rank one the character of the weight `-ρ` is `0`: the alternant of `0` vanishes. -/
theorem weylCharacter_neg_rho_of_unique : C.weylCharacter (-C.rho) = 0 :=
  weylCharacter_eq_of_mul_eq C (weylAlternant_rho_ne_zero_of_unique C)
    (by rw [mul_zero, neg_add_cancel, weylAlternant_of_unique, neg_zero, sub_self])

/-- In rank one, for `q` not a root of unity, the character of the simple module of highest
weight `n ≥ 0` of the quantum group is the Weyl character, read in the group ring of the
weights of the root lattice datum. -/
theorem character_simpleModule_of_unique {k : Type*} [Field k] (q : kˣ)
    (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (x : I → ℤ) (n : ℕ) (hx : x default = n) :
    character q (RootDatum.rootLattice C)
        (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) =
      AddMonoidAlgebra.mapDomain C.weight (C.weylCharacter x) := by
  have hwt : C.weight x ((RootDatum.rootLattice C).root default) =
      (C.d default : ℤ) * (n : ℤ) := by
    simp [CartanDatum.weight, RootDatum.rootLattice, hx]
  have hw : ∀ j : ℕ, C.weight (x - j • C.simpleRoot default) =
      C.weight x - j • (RootDatum.rootLattice C).pairing default := by
    intro j
    ext i
    rw [Unique.eq_default i]
    simp [CartanDatum.weight, RootDatum.rootLattice, simpleRoot, C.cartan_diag]
    ring
  have hmap : ∀ m : ℕ, AddMonoidAlgebra.mapDomain C.weight
      (∑ j ∈ Finset.range m, AddMonoidAlgebra.single (x - j • C.simpleRoot default) (1 : ℤ)) =
      ∑ j ∈ Finset.range m, AddMonoidAlgebra.single
        (C.weight x - j • (RootDatum.rootLattice C).pairing default) (1 : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, AddMonoidAlgebra.mapDomain_add, ih,
        AddMonoidAlgebra.mapDomain_single, hw]
  rw [weylCharacter_of_unique C x n hx, hmap,
    SimpleModule.character_rankOne q (RootDatum.rootLattice C) (C.weight x) n hq hwt,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => AddMonoidAlgebra.single
      (C.weight x - j • (RootDatum.rootLattice C).pairing default) (1 : ℤ))]

end RankOne

/-! ### Closed examples: type `A₁` -/

section Closed

variable (C : CartanDatum Unit)

/-- Example: for `𝔰𝔩₂`, that is for every Cartan datum on a one-point index set, the alternant of
the fundamental weight is `e^ϖ - e^(-ϖ)`. -/
theorem weylAlternant_rankOne_one :
    C.weylAlternant (fun _ => 1) =
      AddMonoidAlgebra.single (fun _ => 1) 1 - AddMonoidAlgebra.single (fun _ => -1) 1 := by
  rw [weylAlternant_of_unique]
  rfl

/-- Example: for `𝔰𝔩₂` the character of the fundamental weight is `e^ϖ + e^(-ϖ)`, the
character of the module of dimension two. -/
theorem weylCharacter_rankOne_one :
    C.weylCharacter (fun _ => 1) =
      AddMonoidAlgebra.single (fun _ => 1) 1 + AddMonoidAlgebra.single (fun _ => -1) 1 := by
  have h : (fun _ : Unit => (1 : ℤ)) - C.simpleRoot default = fun _ => -1 := by
    funext i
    simp [simpleRoot, C.cartan_diag]
  rw [weylCharacter_of_unique C (fun _ => 1) 1 rfl, Finset.sum_range_succ,
    Finset.sum_range_one, zero_smul, sub_zero, one_smul, h]

/-- Example: for `𝔰𝔩₂` the character of the weight `2 ϖ` is `e^(2ϖ) + 1 + e^(-2ϖ)`, the
character of the adjoint module. -/
theorem weylCharacter_rankOne_two :
    C.weylCharacter (fun _ => 2) =
      AddMonoidAlgebra.single (fun _ => 2) 1 + 1 + AddMonoidAlgebra.single (fun _ => -2) 1 := by
  have h1 : (fun _ : Unit => (2 : ℤ)) - C.simpleRoot default = 0 := by
    funext i
    simp [simpleRoot, C.cartan_diag]
  have h2 : (fun _ : Unit => (2 : ℤ)) - 2 • C.simpleRoot default = fun _ => -2 := by
    funext i
    simp [simpleRoot, C.cartan_diag]
  rw [weylCharacter_of_unique C (fun _ => 2) 2 rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, zero_smul, sub_zero, one_smul, h1, h2,
    AddMonoidAlgebra.one_def]

/-- Example: for `𝔰𝔩₂` the character of `-ϖ = -ρ` is `0` and the character of `-2ϖ` is `-1`. -/
theorem weylCharacter_rankOne_neg :
    C.weylCharacter (fun _ => -1) = 0 ∧ C.weylCharacter (fun _ => -2) = -1 := by
  constructor
  · exact weylCharacter_neg_rho_of_unique C
  · have h := weylCharacter_simpleReflection_add_rho_sub_rho C () 0
    rw [weylCharacter_zero C (weylAlternant_rho_ne_zero_of_unique C)] at h
    rw [← h]
    congr 1
    funext i
    simp [simpleReflection, simpleRoot, rho, C.cartan_diag]

end Closed

/-! ### Finite type: the defaults are not reached -/

section FiniteType

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- For a Cartan datum of finite type the Weyl group is finite and the alternant of `ρ` is not
`0`: the alternants are honest alternating sums and the first default of the character is not
reached. -/
theorem weylAlternant_rho_ne_zero_of_isFiniteType (hC : C.IsFiniteType) :
    Finite C.weylGroup ∧ C.weylAlternant C.rho ≠ 0 :=
  ⟨hC.finite_weylGroup, hC.weylAlternant_rho_ne_zero⟩

/-- Weyl's formula holds at every weight of a Cartan datum of finite type,
`A_ρ χ_x = A_(x + ρ)`: the alternant of `ρ` divides every alternant, and the second default of
the character is not reached either. -/
theorem weylAlternant_rho_mul_weylCharacter_of_isFiniteType (hC : C.IsFiniteType) (x : I → ℤ) :
    C.weylAlternant C.rho * C.weylCharacter x = C.weylAlternant (x + C.rho) :=
  hC.weylAlternant_rho_mul_weylCharacter x

/-- The character of a weight `x` with `x + ρ` on a wall, that is fixed by a simple reflection,
is `0`. -/
theorem weylCharacter_eq_zero_of_wall (C : CartanDatum I) {x : I → ℤ} {i : I}
    (h : C.simpleReflection i (x + C.rho) = x + C.rho) : C.weylCharacter x = 0 :=
  C.weylCharacter_eq_zero_of_wall h

/-- For a Cartan datum of finite type and `q` not a root of unity, the coefficient of `e^z` in
the Weyl character of a dominant weight `x` is the dimension of the weight space of weight `z`
of the simple module of highest weight `x` of the quantum group. -/
theorem coeff_weylCharacter_of_isFiniteType [DecidableEq I] (hC : C.IsFiniteType) {k : Type*}
    [Field k] {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : I → ℤ} (hx : C.IsDominant x)
    (z : I → ℤ) :
    (C.weylCharacter x).coeff z = Module.finrank k (weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) (C.weight z)) :=
  hC.coeff_weylCharacter hq hx z

end FiniteType

/-! ### Central elements of quantum `𝔰𝔩₂` -/

section CentralElements

open PowerSeries Published3.Links.HarishChandra UhB

variable (k : Type*) [Field k] [CharZero k]

/-- The central element `z_n` of the source for the simple module `V_n` of quantum `𝔰𝔩₂`: the
quantum trace in `V_n` of the first leg of the clasp element. -/
noncomputable def traceElement (n : ℕ) : UhB k (typeA 1) (halfParameter k) :=
  Hadic.completedTensorSliceRight (stdQuantumTrace k n)
    (claspElement k (typeA 1) (isFiniteType_of_fin_one _) ⟨[0], isLongestWord_typeA_one⟩)

/-- The two legs of the clasp element have the same quantum traces. -/
theorem traceElement_eq (n : ℕ) : traceElement k n =
    Hadic.completedTensorSliceLeft (stdQuantumTrace k n)
      (claspElement k (typeA 1) (isFiniteType_of_fin_one _) ⟨[0], isLongestWord_typeA_one⟩) :=
  sliceRight_mulLeft_K_inv_claspElement k (constantCoeff_halfParameter_ne_zero k) _
    (Matrix.traceLinearMap (Fin (n + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ
      (stdRep k (typeA 1) (halfParameter k) n
        (constantCoeff_halfParameter_ne_zero k)).toLinearMap) fun a c => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply,
        map_mul]
      exact Matrix.trace_mul_comm _ _

/-- The action on the highest weight vector of the simple module `V_m`. -/
noncomputable def vacuumForm (m : ℕ) : UhB k (typeA 1) (halfParameter k) →ₗ[k⟦X⟧] k⟦X⟧ :=
  Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ 0 0 ∘ₗ (stdRep k (typeA 1) (halfParameter k) m
    (constantCoeff_halfParameter_ne_zero k)).toLinearMap

variable {k}

/-- The form is the first diagonal entry of the matrix by which an element acts. -/
theorem vacuumForm_apply (m : ℕ) (z : UhB k (typeA 1) (halfParameter k)) :
    vacuumForm k m z = stdRep k (typeA 1) (halfParameter k) m
      (constantCoeff_halfParameter_ne_zero k) z 0 0 :=
  rfl

/-- The form vanishes on the right multiples of `F`. -/
theorem vacuumForm_F_mul (m : ℕ) (i : Fin 1) (z : UhB k (typeA 1) (halfParameter k)) :
    vacuumForm k m (F k _ _ i * z) = 0 := by
  rw [vacuumForm_apply, map_mul, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [stdRep_F, stdF_apply, if_neg (by simp), zero_mul]

/-- The form vanishes on the left multiples of `E`. -/
theorem vacuumForm_mul_E (m : ℕ) (i : Fin 1) (z : UhB k (typeA 1) (halfParameter k)) :
    vacuumForm k m (z * E k _ _ i) = 0 := by
  rw [vacuumForm_apply, map_mul, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [stdRep_E, stdE_apply, if_neg (by simp), mul_zero]

/-- On the monomials in `H` the form is the value at the weight `m`. -/
theorem vacuumForm_cartanMonomial (m : ℕ) (κ : Fin 1 →₀ ℕ) :
    vacuumForm k m (cartanMonomial k (typeA 1) (halfParameter k) κ) =
      PowerSeries.C (κ.prod fun i e => (((typeA 1).d i * m : ℕ) : k) ^ e) := by
  have h := map_cartanMonomial_of_map_H_diagonal k (typeA 1) (halfParameter k)
    (stdRep k (typeA 1) (halfParameter k) m (constantCoeff_halfParameter_ne_zero k))
    (fun a _ => (m : ℤ) - 2 * (a : ℕ))
    (fun i => stdRep_H_eq_diagonal_intCast (typeA 1) (constantCoeff_halfParameter_ne_zero k) i) κ
  rw [vacuumForm_apply, h, Matrix.diagonal_apply_eq]
  simp [Finsupp.prod]

/-- A central element acts on `V_m` by the number by which it acts on the highest weight vector. -/
theorem stdRep_eq_smul_one {z : UhB k (typeA 1) (halfParameter k)}
    (hz : z ∈ Subalgebra.center k⟦X⟧ (UhB k (typeA 1) (halfParameter k))) (m : ℕ) :
    stdRep k (typeA 1) (halfParameter k) m (constantCoeff_halfParameter_ne_zero k) z =
      vacuumForm k m z • 1 := by
  set ht := constantCoeff_halfParameter_ne_zero k
  have : CharZero k⟦X⟧ := charZero_of_injective_ringHom (PowerSeries.C_injective (R := k))
  have hcomm := fun x => (Subalgebra.mem_center_iff.1 hz x).symm
  have hcol : ∀ a : Fin (m + 1), a ≠ 0 → stdRep k (typeA 1) (halfParameter k) m ht z a 0 = 0 := by
    intro a ha
    have h := congrFun (congrFun (congrArg (stdRep k (typeA 1) (halfParameter k) m ht)
      (hcomm (H k _ _ 0))) a) 0
    rw [map_mul, map_mul, stdRep_H_eq_diagonal_intCast, Matrix.mul_diagonal,
      Matrix.diagonal_mul] at h
    have h2 : ((a : ℕ) : k⟦X⟧) * stdRep k (typeA 1) (halfParameter k) m ht z a 0 = 0 := by
      push_cast at h
      have h3 : (2 : k⟦X⟧) * (((a : ℕ) : k⟦X⟧) *
          stdRep k (typeA 1) (halfParameter k) m ht z a 0) = 0 := by
        simp at h
        linear_combination h
      exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
    exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 fun h => ha (Fin.ext h))
  have h0 : stdEnd k (typeA 1) (halfParameter k) m ht z (stdVec k m 0) =
      vacuumForm k m z • stdVec k m 0 := by
    funext a
    rw [stdEnd_apply, mulVec_stdVec, dif_pos (Nat.succ_pos m), Pi.smul_apply, smul_eq_mul]
    by_cases ha : a = 0
    · subst ha
      simp [stdVec, vacuumForm_apply]
    · have h1 : stdVec k m 0 a = 0 := if_neg fun h => ha (Fin.ext h)
      rw [h1, mul_zero]
      exact hcol a ha
  refine Matrix.ext fun a b => ?_
  have hb : stdEnd k (typeA 1) (halfParameter k) m ht z (stdVec k m b) =
      vacuumForm k m z • stdVec k m b := by
    rw [← stdEnd_dividedPower_F_stdVec_zero (typeA 1) ht 0 b, ← Module.End.mul_apply, ← map_mul,
      hcomm, map_mul, Module.End.mul_apply, h0, map_smul]
  have h1 := congrFun hb a
  rw [stdEnd_apply, mulVec_stdVec, dif_pos b.isLt, Pi.smul_apply, smul_eq_mul, stdVec] at h1
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simpa [Fin.ext_iff] using h1

/-- The Harish-Chandra projection `p` does not change the action on the highest weight vectors. -/
theorem vacuumForm_projection {p : UhB k (typeA 1) (halfParameter k) →ₗ[k⟦X⟧]
      triangularPieces.hadic k (typeA 1) (halfParameter k) .zero}
    (hp : ∀ y ∈ triangularPieces.hadic k (typeA 1) (halfParameter k) .neg,
      ∀ u : triangularPieces.hadic k (typeA 1) (halfParameter k) .zero,
      ∀ x ∈ triangularPieces.hadic k (typeA 1) (halfParameter k) .pos, p (y * u * x) =
        (counit k (typeA 1) (halfParameter k) y * counit k (typeA 1) (halfParameter k) x) • u)
    (m : ℕ) (z : UhB k (typeA 1) (halfParameter k)) :
    vacuumForm k m (p z) = vacuumForm k m z := by
  set ht := constantCoeff_halfParameter_ne_zero k
  have hC := isFiniteType_of_fin_one (typeA 1)
  have he := isTopologicalBasis_pbwFamily_of_isLongestWord k (typeA 1) (halfParameter k) ht
    isLongestWord_typeA_one
  refine LinearMap.congr_fun (f := (vacuumForm k m).comp
    ((triangularPieces.hadic k (typeA 1) (halfParameter k) .zero).val.toLinearMap.comp p))
    (g := vacuumForm k m) (ext_of_basis he fun σ => ?_) z
  have h2 := hp _ (negDividedMonomial_mem hC ht isLongestWord_typeA_one.1 σ.1)
    ⟨_, mul_mem (rootK_mem (∑ r, σ.1 r • (typeA 1).wordRoot [0] r)) (cartanMonomial_mem σ.2.2)⟩ _
    (posDividedMonomial_mem hC ht isLongestWord_typeA_one.1 σ.2.1)
  rw [pbwFamily_eq, LinearMap.comp_apply, LinearMap.comp_apply, h2,
    apply_mul_pos (vacuumForm_mul_E m) (posDividedMonomial_mem hC ht isLongestWord_typeA_one.1 _),
    apply_neg_mul (vacuumForm_F_mul m) (negDividedMonomial_mem hC ht isLongestWord_typeA_one.1 _),
    map_smul, map_smul, smul_eq_mul, mul_assoc, mul_left_comm]
  rfl

/-- The elements of the Cartan piece are determined by the action on the highest weight vectors. -/
theorem eq_of_vacuumForm_eq {u u' : UhB k (typeA 1) (halfParameter k)}
    (hu : u ∈ triangularPieces.hadic k (typeA 1) (halfParameter k) .zero)
    (hu' : u' ∈ triangularPieces.hadic k (typeA 1) (halfParameter k) .zero)
    (h : ∀ m, vacuumForm k m u = vacuumForm k m u') : u = u' :=
  sub_eq_zero.1 (eq_zero_of_forall_apply_eq_zero (φ := fun x => vacuumForm k (x 0))
    (isTopologicalBasis_pbwFamily_of_isLongestWord k (typeA 1) (halfParameter k)
      (constantCoeff_halfParameter_ne_zero k) isLongestWord_typeA_one)
    (fun x κ => by
      rw [vacuumForm_cartanMonomial]
      exact congrArg _ (Finsupp.prod_congr fun i _ => by rw [Subsingleton.elim i 0]))
    (sub_mem hu hu') fun x => by rw [map_sub, h, sub_self])

/-- The Weyl character `χ_n` in the Cartan piece: `e^x` stands for `v^(-x) K^(-x)`, the element
`K_(-2x)` of the source with the shift by `ρ` of the Harish-Chandra homomorphism undone. -/
noncomputable def shiftedCharacter (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    UhB k (typeA 1) (halfParameter k) :=
  ((typeA 1).weylCharacter fun _ => (n : ℤ)).coeff.sum fun x c =>
    ((c : k⟦X⟧) * ((q k (halfParameter k) ^ (-x 0) : k⟦X⟧ˣ) : k⟦X⟧)) •
      ((K k (typeA 1) (halfParameter k) 0 ^ (-x 0) : (UhB k (typeA 1) (halfParameter k))ˣ) :
        UhB k (typeA 1) (halfParameter k))

/-- The powers of `K` act on the highest weight vector of `V_m` by powers of `v`. -/
theorem vacuumForm_K_zpow (m : ℕ) (a : ℤ) :
    vacuumForm k m ((K k (typeA 1) (halfParameter k) 0 ^ a :
        (UhB k (typeA 1) (halfParameter k))ˣ) : UhB k (typeA 1) (halfParameter k)) =
      ((q k (halfParameter k) ^ (m * a) : k⟦X⟧ˣ) : k⟦X⟧) := by
  have h := stdRep_K (typeA 1) (n := m) (constantCoeff_halfParameter_ne_zero k) 0
  rw [q_pow_d_typeA_one] at h
  obtain a | a := a
  · rw [vacuumForm_apply, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow,
      h.1, Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply, zpow_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]
    simp
  · rw [vacuumForm_apply, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow,
      h.2, Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply, zpow_mul, zpow_negSucc,
      ← inv_pow, Units.val_pow_eq_pow_val]
    simp

/-- The character acts on the highest weight vector of `V_m` as the element `z_n` does. -/
theorem vacuumForm_shiftedCharacter (m n : ℕ) :
    vacuumForm k m (shiftedCharacter k n) =
      qInt (q k (halfParameter k) ^ ((m : ℤ) + 1)) ((n : ℤ) + 1) := by
  have h := weylCharacter_of_unique (typeA 1) (fun _ => (n : ℤ)) n rfl
  have hα : ∀ j : ℕ, ((fun _ => (n : ℤ)) - j • (typeA 1).simpleRoot default : Fin 1 → ℤ) 0 =
      n - 2 * j := fun j => by
    rw [Pi.sub_apply, Pi.smul_apply, simpleRoot, Subsingleton.elim (default : Fin 1) 0,
      (typeA 1).cartan_diag, nsmul_eq_mul, mul_comm]
  rw [shiftedCharacter, h, AddMonoidAlgebra.coeff_sum, ← Finsupp.sum_finsetSum_index
    (fun x => by rw [Int.cast_zero, zero_mul, zero_smul])
    (fun x a b => by rw [Int.cast_add, add_mul, add_smul]), map_sum,
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by rfl, qInt_natCast, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by rw [Int.cast_zero, zero_mul, zero_smul]), hα, map_smul,
    vacuumForm_K_zpow, Int.cast_one, one_mul, smul_eq_mul, ← Units.val_mul, ← zpow_add, ← zpow_mul]
  refine congrArg (fun a => ((q k (halfParameter k) ^ a : k⟦X⟧ˣ) : k⟦X⟧)) ?_
  have : ((n + 1 - 1 - j : ℕ) : ℤ) = n - j := by omega
  rw [this]
  push_cast
  ring

/-- **The central elements of the source.** For quantum `𝔰𝔩₂` the central element `z_n`, the quantum
trace of the clasp element in the simple module of highest weight `n`, is the one central element
whose image under the Harish-Chandra projection `p` is the Weyl character `χ_n`. -/
theorem mem_center_and_harishChandra_iff {p : UhB k (typeA 1) (halfParameter k) →ₗ[k⟦X⟧]
      triangularPieces.hadic k (typeA 1) (halfParameter k) .zero}
    (hp : ∀ y ∈ triangularPieces.hadic k (typeA 1) (halfParameter k) .neg,
      ∀ u : triangularPieces.hadic k (typeA 1) (halfParameter k) .zero,
      ∀ x ∈ triangularPieces.hadic k (typeA 1) (halfParameter k) .pos, p (y * u * x) =
        (counit k (typeA 1) (halfParameter k) y * counit k (typeA 1) (halfParameter k) x) • u)
    (n : ℕ) (z : UhB k (typeA 1) (halfParameter k)) :
    z ∈ Subalgebra.center k⟦X⟧ (UhB k (typeA 1) (halfParameter k)) ∧
        (p z : UhB k (typeA 1) (halfParameter k)) = shiftedCharacter k n ↔
      z = traceElement k n := by
  have hn : ∀ m, vacuumForm k m (traceElement k n) = vacuumForm k m (shiftedCharacter k n) :=
    fun m => by
      rw [vacuumForm_shiftedCharacter, vacuumForm_apply, traceElement_eq,
        stdRep_sliceLeft_stdQuantumTrace_claspElement, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
  have hc : traceElement k n ∈ Subalgebra.center k⟦X⟧ (UhB k (typeA 1) (halfParameter k)) := by
    rw [traceElement_eq]
    exact sliceLeft_stdQuantumTrace_claspElement_mem_center k n
  constructor
  · rintro ⟨hz, h⟩
    refine eq_of_forall_stdRep_eq (typeA 1) (constantCoeff_halfParameter_ne_zero k) 0 fun m => ?_
    rw [stdRep_eq_smul_one hz, stdRep_eq_smul_one hc, hn, ← h, vacuumForm_projection hp]
  · rintro rfl
    refine ⟨hc, eq_of_vacuumForm_eq (Subtype.property _) ?_ fun m => ?_⟩
    · refine sum_mem fun x _ => Subalgebra.smul_mem _ ?_ _
      rw [← rootK_lattice_single]
      exact rootK_mem _
    · rw [vacuumForm_projection hp, hn]

end CentralElements

/-! ### Type `A₂` -/

section TypeA2

variable (C : CartanDatum (Fin 2))

/-- For the Cartan matrix of type `A₂` the Weyl group has six elements, and the alternant of the
weight `(a, b)` is the alternating sum of six exponentials. -/
theorem weylAlternant_typeA2 (hC : C.cartan = !![2, -1; -1, 2]) (x : Fin 2 → ℤ) :
    Nat.card C.weylGroup = 6 ∧ C.weylAlternant x =
      AddMonoidAlgebra.single ![x 0, x 1] 1 - AddMonoidAlgebra.single ![-x 0, x 0 + x 1] 1 -
        AddMonoidAlgebra.single ![x 0 + x 1, -x 1] 1 +
        AddMonoidAlgebra.single ![-x 0 - x 1, x 0] 1 +
        AddMonoidAlgebra.single ![x 1, -x 0 - x 1] 1 -
        AddMonoidAlgebra.single ![-x 1, -x 0] 1 :=
  ⟨C.card_weylGroup_of_typeA2 hC, C.weylAlternant_of_typeA2 hC x⟩

/-- In type `A₂` the character of the first fundamental weight is
`e^(1, 0) + e^(-1, 1) + e^(0, -1)`: the three weights of the vector representation of `𝔰𝔩₃`. -/
theorem weylCharacter_typeA2_fundamental (hC : C.cartan = !![2, -1; -1, 2]) :
    C.weylCharacter ![1, 0] =
      AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![-1, 1] 1 +
        AddMonoidAlgebra.single ![0, -1] 1 :=
  C.weylCharacter_fundamental_of_typeA2 hC

/-- In type `A₂` the character of `ρ = (1, 1)` is the character of the adjoint representation of
`𝔰𝔩₃`: the six roots with multiplicity one and the weight `0` with multiplicity two. -/
theorem weylCharacter_typeA2_adjoint (hC : C.cartan = !![2, -1; -1, 2]) :
    C.weylCharacter ![1, 1] =
      AddMonoidAlgebra.single ![1, 1] 1 + AddMonoidAlgebra.single ![2, -1] 1 +
        AddMonoidAlgebra.single ![-1, 2] 1 + AddMonoidAlgebra.single ![0, 0] 2 +
        AddMonoidAlgebra.single ![1, -2] 1 + AddMonoidAlgebra.single ![-2, 1] 1 +
        AddMonoidAlgebra.single ![-1, -1] 1 :=
  C.weylCharacter_adjoint_of_typeA2 hC

/-- Example: the datum `Witness.typeA2` has the Cartan matrix of type `A₂`, so that its character
of the second fundamental weight is `e^(0, 1) + e^(1, -1) + e^(-1, 0)`, the negatives of the
weights of the vector representation. -/
theorem weylCharacter_typeA2_witness :
    Witness.typeA2.weylCharacter ![0, 1] =
      AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![1, -1] 1 +
        AddMonoidAlgebra.single ![-1, 0] 1 :=
  Witness.typeA2.weylCharacter_fundamental_dual_of_typeA2 rfl

end TypeA2

/-! ### Outside the domain of the sources: the affine datum `A₁⁽¹⁾` -/

section Affine

/-- The Weyl group of the affine datum `A₁⁽¹⁾` is infinite: the powers of `s_0 s_1` move the
weight `(1, 0)` to the pairwise different weights `(1 - 2 n, 2 n)`. -/
theorem infinite_weylGroup_affineA1 : Infinite Witness.typeAffineA1.weylGroup := by
  have hs : ∀ (i : Fin 2) (y : Fin 2 → ℤ) (j : Fin 2),
      Witness.typeAffineA1.simpleReflection i y j =
        y j - y i * Witness.typeAffineA1.cartan j i := fun _ _ _ => rfl
  have h0 : ∀ a b : ℤ, Witness.typeAffineA1.simpleReflection 0 ![a, b] = ![-a, 2 * a + b] := by
    intro a b
    funext j
    fin_cases j
    · rw [hs]
      simp [Witness.typeAffineA1]
      ring
    · rw [hs]
      simp [Witness.typeAffineA1]
      ring
  have h1 : ∀ a b : ℤ, Witness.typeAffineA1.simpleReflection 1 ![a, b] = ![a + 2 * b, -b] := by
    intro a b
    funext j
    fin_cases j
    · rw [hs]
      simp [Witness.typeAffineA1]
      ring
    · rw [hs]
      simp [Witness.typeAffineA1]
      ring
  set t : Witness.typeAffineA1.weylGroup :=
    ⟨Witness.typeAffineA1.simpleReflectionEquiv 0 * Witness.typeAffineA1.simpleReflectionEquiv 1,
      mul_mem (Witness.typeAffineA1.simpleReflectionEquiv_mem 0)
        (Witness.typeAffineA1.simpleReflectionEquiv_mem 1)⟩ with ht
  have hstep : ∀ a b : ℤ, (t : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) ![a, b] =
      ![-a - 2 * b, 2 * a + 3 * b] := by
    intro a b
    rw [ht, LinearEquiv.mul_apply, simpleReflectionEquiv_apply, simpleReflectionEquiv_apply,
      h1, h0]
    congr 1
    · ring
    · congr 1
      ring
  have hpow : ∀ n : ℕ, ((t ^ n : Witness.typeAffineA1.weylGroup) :
      (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) ![1, 0] = ![1 - 2 * (n : ℤ), 2 * (n : ℤ)] := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Subgroup.coe_mul, LinearEquiv.mul_apply, ih, hstep]
      congr 1
      · push_cast
        ring
      · congr 1
        push_cast
        ring
  refine Infinite.of_injective (fun n : ℕ => t ^ n) fun n m h => ?_
  have h2 := congrArg (fun w : Witness.typeAffineA1.weylGroup =>
    (w : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) ![1, 0] 1) h
  simp only [hpow] at h2
  simpa using h2

/-- Example: for the affine datum `A₁⁽¹⁾` every alternant and every character is `0`. -/
theorem weylCharacter_affineA1 (x : Fin 2 → ℤ) :
    Witness.typeAffineA1.weylAlternant x = 0 ∧ Witness.typeAffineA1.weylCharacter x = 0 := by
  have := infinite_weylGroup_affineA1
  exact ⟨weylAlternant_eq_zero_of_infinite _ x,
    weylCharacter_eq_zero_of_weylAlternant_rho_eq_zero _ x
      (weylAlternant_eq_zero_of_infinite _ _)⟩

end Affine

end WeylCharacterSanity

end QuantumGroup
