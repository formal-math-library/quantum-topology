/-
Tests for Goldman's fundamental cycle of a surface group.
-/
import Canon.Lemmas.Goldman.Parabolic.RelatorChain
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Links3.Goldman.FoxChain
import Canon.Published3.Goldman.FundamentalCycle
import Canon.SU2Rep.SymplecticVolume
import Canon.Surface.StandardGenerators

/-!
# Tests for `Published3.surfaceFundamentalCycle`

* the chain written out, and its value in genus one;
* it is a cycle when the relation holds, and it differs by a boundary from `Goldman.relatorChain`,
  so for standard generators of a closed oriented surface it represents the fundamental class;
* products of homomorphisms to the integers have on it the value of the intersection form, so that
  it is no boundary and no multiple in positive genus;
* Goldman's pairing for `SU(2)` is the value of a cup product on it.
-/

namespace Published3.SurfaceFundamentalCycleSanity

open groupHomology
open scoped commutatorElement Manifold ContDiff

variable {g : ℕ}

/-- The chain written out: with `P` the product of the commutators before the `i`-th, it is the sum
over `i` of `(P, aᵢ) + (P aᵢ, bᵢ) - (P aᵢ bᵢ aᵢ⁻¹, aᵢ) - (P ⁅aᵢ, bᵢ⁆, bᵢ)`. -/
theorem eq_sum {π : Type*} [Group π] (a b : Fin g → π) :
    surfaceFundamentalCycle a b = ∑ i : Fin g,
      (Finsupp.single (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod, a i) 1 +
        Finsupp.single (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod * a i, b i) 1 -
        Finsupp.single (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod *
          (a i * b i * (a i)⁻¹), a i) 1 -
        Finsupp.single (((List.ofFn fun j => ⁅a j, b j⁆).take i).prod * ⁅a i, b i⁆, b i) 1) :=
  surfaceFundamentalCycle_eq a b

/-- **Value.**  In genus one, for two elements `a` and `b` that commute, the cycle is
`(1, a) + (a, b) - (b, a) - (1, b)`. -/
theorem genus_one {π : Type} [Group π] (a b : π) (h : a * b = b * a) :
    surfaceFundamentalCycle ![a] ![b] = Finsupp.single (1, a) 1 + Finsupp.single (a, b) 1 -
      Finsupp.single (b, a) 1 - Finsupp.single (1, b) 1 := by
  have h1 : a * b * a⁻¹ = b := by rw [h, mul_inv_cancel_right]
  have h2 : ⁅a, b⁆ = 1 := by rw [commutatorElement_def, h1, mul_inv_cancel]
  rw [eq_sum, Fin.sum_univ_one]
  simp [h1, h2]

/-- In genus zero the cycle vanishes. -/
theorem genus_zero {π : Type*} [Group π] (a b : Fin 0 → π) : surfaceFundamentalCycle a b = 0 := by
  rw [eq_sum, Fin.sum_univ_zero]

/-- The chain is a cycle when the product of the commutators is `1`. -/
theorem boundary_eq_zero {π : Type} [Group π] (a b : Fin g → π)
    (h : (List.ofFn fun i => ⁅a i, b i⁆).prod = 1) :
    surfaceFundamentalCycle a b ∈ cycles₂ (Rep.trivial ℤ π ℤ) := by
  have h1 := Goldman.d₂₁_relatorChain (a := a) (b := b) (c := ![])
    (by rw [Goldman.commutatorPrefix_self, h, List.ofFn_zero, List.prod_nil, mul_one])
  have h2 := mem_cycles₂_of_mem_boundaries₂ _ (surfaceFundamentalCycle_sub_relatorChain_mem a b ![])
  rw [← sub_add_cancel (surfaceFundamentalCycle a b) (Goldman.relatorChain a b ![])]
  exact Submodule.add_mem _ h2 (LinearMap.mem_ker.2 (h1.trans (by simp)))

/-- The chain differs by a boundary from the chain of the relation that the library uses. -/
theorem sub_relatorChain_mem {π : Type} [Group π] (a b : Fin g → π) (c : Fin 0 → π) :
    surfaceFundamentalCycle a b - Goldman.relatorChain a b c ∈ boundaries₂ (Rep.trivial ℤ π ℤ) :=
  surfaceFundamentalCycle_sub_relatorChain_mem a b c

/-- For standard generators of the fundamental group of a closed oriented surface the cycle
represents the fundamental class. -/
theorem isFundamentalGroupCycle {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) (a b : Fin g → FundamentalGroup.Concat S x)
    (c : Fin 0 → FundamentalGroup.Concat S x) (h : Surface.IsStandardGeneratorSystem o x a b c) :
    Goldman.IsFundamentalGroupCycle o x (surfaceFundamentalCycle a b) := by
  obtain ⟨z, q, hz, hc⟩ := h.2.2 rfl
  refine ⟨z, q, hz, ?_⟩
  have h1 := Submodule.add_mem _ (surfaceFundamentalCycle_sub_relatorChain_mem a b c) hc
  rwa [sub_add_sub_cancel] at h1

/-- The product of two homomorphisms to the integers has on the cycle the value
`∑ᵢ A(aᵢ) B(bᵢ) - A(bᵢ) B(aᵢ)` of the intersection form. -/
theorem linearCombination_mul {π : Type} [Group π] (A B : π →* Multiplicative ℤ)
    (a b : Fin g → π) :
    Finsupp.linearCombination ℤ
        (fun xy => Multiplicative.toAdd (A xy.1) * Multiplicative.toAdd (B xy.2))
        (surfaceFundamentalCycle a b) =
      ∑ i, (Multiplicative.toAdd (A (a i)) * Multiplicative.toAdd (B (b i)) -
        Multiplicative.toAdd (A (b i)) * Multiplicative.toAdd (B (a i))) := by
  have h := Goldman.linearCombination_eq_zero_of_mem_boundaries₂
    (f := fun x y => Multiplicative.toAdd (A x) * Multiplicative.toAdd (B y))
    (fun x y z => by simp only [map_mul, toAdd_mul]; ring)
    (surfaceFundamentalCycle_sub_relatorChain_mem a b ![])
  rw [map_sub, Goldman.linearCombination_mul_relatorChain, sub_eq_zero] at h
  exact h

/-- In positive genus the class of the cycle of a surface group is not a multiple `n • z`, up to a
boundary, unless `n = ±1`; in particular the cycle is no boundary. -/
theorem isUnit_of_sub_smul_mem {π : Type} [Group π] {a b : Fin (g + 1) → π} {c : Fin 0 → π}
    (h : Surface.IsPresentedBySurfaceRelation a b c) {n : ℤ} {z : π × π →₀ ℤ}
    (hz : surfaceFundamentalCycle a b - n • z ∈ boundaries₂ (Rep.trivial ℤ π ℤ)) : IsUnit n := by
  obtain ⟨A, hA, hA'⟩ := h.exists_monoidHom (A := Multiplicative ℤ)
    (Pi.mulSingle 0 (Multiplicative.ofAdd 1)) 1
  obtain ⟨B, hB, hB'⟩ := h.exists_monoidHom (A := Multiplicative ℤ)
    1 (Pi.mulSingle 0 (Multiplicative.ofAdd 1))
  have h1 := Goldman.linearCombination_eq_zero_of_mem_boundaries₂
    (f := fun x y => Multiplicative.toAdd (A x) * Multiplicative.toAdd (B y))
    (fun x y z => by simp only [map_mul, toAdd_mul]; ring) hz
  rw [map_sub, map_smul, linearCombination_mul, Fin.sum_univ_succ] at h1
  simp only [hA, hA', hB, hB', Pi.mulSingle_eq_same, Pi.one_apply, toAdd_ofAdd, toAdd_one, mul_one,
    mul_zero, sub_zero, Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero _), Finset.sum_const_zero, add_zero,
    smul_eq_mul] at h1
  exact IsUnit.of_mul_eq_one _ (sub_eq_zero.1 h1).symm

/-- **Link.**  Goldman's pairing of two crossed homomorphisms into `su(2)` is the value of their cup
product on the cycle. -/
theorem goldmanForm_eq {π : Type*} [Group π] (a b : Fin g → π)
    (ρ : π →* Matrix.specialUnitaryGroup (Fin 2) ℂ) (u v : π → Matrix (Fin 2) (Fin 2) ℂ) :
    SU2Rep.goldmanForm a b ρ u v = Finsupp.linearCombination ℤ
      (fun xy => SU2Rep.cupForm ρ u v xy.1 xy.2) (surfaceFundamentalCycle a b) := by
  rw [linearCombination_surfaceFundamentalCycle, SU2Rep.goldmanForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [SU2Rep.commutatorProd, commutatorElement_def, mul_assoc]
  ring

end Published3.SurfaceFundamentalCycleSanity
