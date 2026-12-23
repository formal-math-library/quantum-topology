import Canon.TensorCat.PrimeModularCategory
import Canon.TensorCat.Prime.Sanity
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# Tests for prime modular tensor categories

`CategoryTheory.BraidedCategory.IsPrimeModular` is `TensorCat.IsPrimeModular` under the name
of the classification of modular tensor categories; the first two tests say so and spell the
three clauses out.

* Properties: a prime modular tensor category is modular; one of its modular subcategories
  that contains a simple object other than the unit object is the whole category; a modular
  tensor category with two classes of simple objects is prime.
* Examples: the semion category; the pointed modular categories of a cyclic group of prime
  order; the toric code and the three fermion category, in which each of the three proper
  subcategories with two classes of simple objects is symmetric; the pointed modular category
  of the cyclic group of order four, which is prime although it contains a copy of the super
  vector spaces.
* Non-examples: the vector spaces, a modular tensor category whose only modular subcategory
  is itself; the super vector spaces, which are not modular; the pointed modular category of
  the cyclic group of order six, which contains a copy of the semion category.
* Values: for the graded vector spaces of a finite abelian group with the braiding of an
  abelian 3-cocycle, primality is read off from the subgroups on which the double braiding
  pairing is non-degenerate.
-/

namespace TensorCat

namespace PrimeModularCategorySanity

open CategoryTheory MonoidalCategory

universe w v u

/-! ### The definition and its clauses -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A prime modular tensor category is a prime modular category in the sense of
`TensorCat.IsPrimeModular`, and conversely. -/
theorem isPrimeModularCategory_iff_isPrimeModular :
    BraidedCategory.IsPrimeModular k θ ↔ IsPrimeModular k θ :=
  Iff.rfl

/-- The three clauses: the category is modular, it has a simple object that is not isomorphic
to the unit object, and each of its modular subcategories has only simple objects isomorphic
to the unit object or contains every object. -/
theorem isPrimeModularCategory_iff :
    BraidedCategory.IsPrimeModular k θ ↔
      IsModular k θ ∧ (∃ X : C, Simple X ∧ IsEmpty (X ≅ 𝟙_ C)) ∧
        ∀ P : ObjectProperty C, IsModularSubcategory k θ P →
          (∀ X : C, P X → Simple X → Nonempty (X ≅ 𝟙_ C)) ∨ ∀ X : C, P X :=
  Iff.rfl

/-- A prime modular tensor category is modular. -/
theorem isModular_of_isPrimeModularCategory (h : BraidedCategory.IsPrimeModular k θ) :
    IsModular k θ :=
  PrimeSanity.isModular_of_isPrimeModular k θ h

/-- A category all of whose simple objects are isomorphic to the unit object is not a prime
modular tensor category. -/
theorem not_isPrimeModularCategory_of_simple_iso_unit
    (h : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) : ¬ BraidedCategory.IsPrimeModular k θ :=
  PrimeSanity.not_isPrimeModular_of_simple_iso_unit k θ h

/-- A modular subcategory of a prime modular tensor category that contains a simple object
not isomorphic to the unit object contains every object. -/
theorem prop_of_isPrimeModularCategory (h : BraidedCategory.IsPrimeModular k θ)
    (P : ObjectProperty C) (hP : IsModularSubcategory k θ P) (X : C) (hX : Simple X) (hPX : P X)
    (hne : IsEmpty (X ≅ 𝟙_ C)) (Y : C) : P Y :=
  PrimeSanity.prop_of_isPrimeModular k θ h P hP X hX hPX hne Y

/-- A modular tensor category with exactly two isomorphism classes of simple objects is
prime. -/
theorem isPrimeModularCategory_of_card_simpleClass_eq_two (h : IsModular k θ)
    (h2 : Nat.card (SimpleClass C) = 2) : BraidedCategory.IsPrimeModular k θ :=
  PrimeSanity.isPrimeModular_of_card_simpleClass_eq_two k θ h h2

end General

/-! ### Vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- The category of finite-dimensional vector spaces, with the trivial twist, is a modular
tensor category and is not prime. -/
theorem not_isPrimeModularCategory_vec :
    IsModular k (Iso.refl (𝟭 (FGModuleCat.{u} k))) ∧
      ¬ BraidedCategory.IsPrimeModular k (Iso.refl (𝟭 (FGModuleCat.{u} k))) :=
  PrimeSanity.not_isPrimeModular_vec k

end Vec

/-! ### Graded vector spaces with the braiding of an abelian 3-cocycle -/

section VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- Graded vector spaces of a finite abelian group `G`, with the associator and the braiding
of an abelian 3-cocycle `(ω, c)` and the twist `θ_g = c g g`, form a prime modular tensor
category exactly when the double braiding pairing `c g h * c h g` is non-degenerate on `G`,
the group has more than one element, and every subgroup on which the pairing is
non-degenerate is trivial or the whole group. -/
theorem isPrimeModularCategory_vecG_iff [Finite G] :
    BraidedCategory.IsPrimeModular k (VecG.twist ζ) ↔
      (∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) ∧ Nontrivial G ∧
        ∀ H : Subgroup G, (∀ g ∈ H, (∀ h ∈ H, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) →
          H = ⊥ ∨ H = ⊤ :=
  PrimeSanity.isPrimeModular_vecG_iff ζ

/-- Graded vector spaces of the cyclic group of prime order `p` with the cyclic abelian
3-cocycle of `ξ`, whose braiding is `c(a, b) = ξ ^ (a b)`, form a prime modular tensor
category exactly when `ξ ^ 2 ≠ 1`. -/
theorem isPrimeModularCategory_vecG_cyclic_iff_of_prime {p : ℕ} [Fact p.Prime] (ξ : kˣ)
    (h₁ : ξ ^ (2 * p) = 1) (h₂ : ξ ^ (p * p) = 1) :
    BraidedCategory.IsPrimeModular k (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) ↔
      ξ ^ 2 ≠ 1 :=
  PrimeSanity.isPrimeModular_vecG_cyclic_iff_of_prime ξ h₁ h₂

/-- Super vector spaces, the graded vector spaces of the group with two elements with the
braiding `c(1, 1) = -1`, are not modular, hence not a prime modular tensor category. -/
theorem not_isPrimeModularCategory_superVec (h₁ : (-1 : kˣ) ^ (2 * 2) = 1)
    (h₂ : (-1 : kˣ) ^ (2 * 2) = 1) :
    ¬ BraidedCategory.IsPrimeModular k (VecG.twist (mulAbelianCocycles₃.cyclic (-1 : kˣ) h₁ h₂)) :=
  PrimeSanity.not_isPrimeModular_superVec h₁ h₂

/-- The semion category, the graded vector spaces of the group with two elements over `ℂ`
with the associator and the braiding of the cyclic abelian 3-cocycle of `i`, is a prime
modular tensor category. -/
theorem isPrimeModularCategory_semion
    (h₁ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (h₂ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1) :
    BraidedCategory.IsPrimeModular ℂ (VecG.twist
      (mulAbelianCocycles₃.cyclic (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) :=
  PrimeSanity.isPrimeModular_semion h₁ h₂

end VecG

/-! ### The toric code and the three fermion category -/

section Klein

open groupCohomology

variable {k : Type u} [Field k]

/-- Graded vector spaces of `ℤ/2 × ℤ/2` with an abelian 3-cocycle whose double braiding is
the sign `(-1)^(a b' + a' b)` of the pair `(a, b)`, `(a', b')` form a prime modular category
when `2 ≠ 0`: the pairing is non-degenerate, and on each subgroup of order two it is trivial,
so the subgroups on which it is non-degenerate are the trivial one and the whole group. -/
theorem isPrimeModular_of_pairing_eq_zsign (h2 : (2 : k) ≠ 0)
    (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) kˣ)
    (hζ : ∀ p q : Multiplicative (ZMod 2 × ZMod 2), ζ.1.2 p q * ζ.1.2 q p =
      VecG.zsign k (p.toAdd.1 * q.toAdd.2 + q.toAdd.1 * p.toAdd.2)) :
    IsPrimeModular k (VecG.twist ζ) := by
  have hnd : ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
    intro g hg
    have h1 := hg (Multiplicative.ofAdd (0, 1))
    have h3 := hg (Multiplicative.ofAdd (1, 0))
    rw [hζ, VecG.zsign_eq_one_iff k h2] at h1 h3
    simp only [toAdd_ofAdd, mul_one, zero_mul, add_zero, mul_zero, one_mul, zero_add] at h1 h3
    exact Multiplicative.toAdd.injective (Prod.ext h1 h3)
  refine (PrimeSanity.isPrimeModular_vecG_iff ζ).2
    ⟨hnd, ⟨⟨Multiplicative.ofAdd (1, 0), 1, by decide⟩⟩, fun H hH => ?_⟩
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨⟨g, hgH⟩, hg1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hbot
  have hg1 : g ≠ 1 := fun h => hg1' (Subtype.ext h)
  have hex : ¬ ∀ h ∈ H, ζ.1.2 g h * ζ.1.2 h g = 1 := fun hall => hg1 (hH g hgH hall)
  obtain ⟨h, hh⟩ := not_forall.1 hex
  obtain ⟨hhH, hne⟩ := Classical.not_imp.1 hh
  have hh1 : h ≠ 1 := by
    rintro rfl
    apply hne
    rw [hζ]
    simp [VecG.zsign_zero]
  have hhg : h ≠ g := by
    rintro rfl
    apply hne
    rw [hζ, CharTwo.add_self_eq_zero, VecG.zsign_zero]
  have key : ∀ a b x : Multiplicative (ZMod 2 × ZMod 2), a ≠ 1 → b ≠ 1 → b ≠ a →
      x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by decide
  refine (Subgroup.eq_top_iff' H).2 fun x => ?_
  rcases key g h x hg1 hh1 hhg with rfl | rfl | rfl | rfl
  exacts [H.one_mem, hgH, hhH, H.mul_mem hgH hhH]

/-- The toric code, the graded vector spaces of `ℤ/2 × ℤ/2` with trivial associator and
braiding `(-1)^(a b')`, is a prime modular tensor category over a field in which `2 ≠ 0`: its
subcategories generated by the electric line `e = (1, 0)`, by the magnetic line `m = (0, 1)`
and by the fermion `f = (1, 1)` are symmetric, hence not modular. -/
theorem isPrimeModularCategory_toricCode (h2 : (2 : k) ≠ 0) :
    BraidedCategory.IsPrimeModular k (VecG.twist (VecG.toricCocycle k)) :=
  isPrimeModular_of_pairing_eq_zsign h2 _ VecG.toricCocycle_pairing

/-- The three fermion category, the graded vector spaces of `ℤ/2 × ℤ/2` with trivial
associator and braiding `(-1)^(a a' + b b' + a b')`, is a prime modular tensor category over
a field in which `2 ≠ 0`: each of its three fermions generates a copy of the super vector
spaces, which is not modular. -/
theorem isPrimeModularCategory_threeFermion (h2 : (2 : k) ≠ 0) :
    BraidedCategory.IsPrimeModular k (VecG.twist (VecG.threeFermionCocycle k)) :=
  isPrimeModular_of_pairing_eq_zsign h2 _ VecG.threeFermionCocycle_pairing

end Klein

/-! ### Cyclic groups of order four and six -/

section Cyclic

open groupCohomology

variable {k : Type u} [Field k]

/-- For `ξ` of order `8`, the graded vector spaces of the cyclic group of order four with the
cyclic abelian 3-cocycle of `ξ`, whose braiding is `c(a, b) = ξ ^ (a b)`, form a prime
modular tensor category, although the objects of even degree form a fusion subcategory,
closed under duals, that contains a simple object not isomorphic to the unit object and does
not contain every object: that subcategory, a copy of the super vector spaces, is not
modular. -/
theorem isPrimeModularCategory_vecG_cyclic_four (ξ : kˣ) (hξ : orderOf ξ = 8)
    (h₁ : ξ ^ (2 * 4) = 1) (h₂ : ξ ^ (4 * 4) = 1) :
    BraidedCategory.IsPrimeModular k (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) ∧
      ∃ P : ObjectProperty
          (VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.cyclic ξ h₁ h₂))),
        IsFusionSubcategory k P ∧ (∀ X, P X → P Xᘁ) ∧
          (∃ X, P X ∧ Simple X ∧ IsEmpty (X ≅ 𝟙_ _)) ∧ ¬ ∀ X, P X :=
  PrimeSanity.isPrimeModular_vecG_cyclic_four ξ hξ h₁ h₂

/-- The field with `17` elements has an element of order `8`, namely `2`, so the hypotheses
of `isPrimeModularCategory_vecG_cyclic_four` hold there. -/
theorem exists_isPrimeModularCategory_vecG_cyclic_four [Fact (Nat.Prime 17)] :
    ∃ (ξ : (ZMod 17)ˣ) (h₁ : ξ ^ (2 * 4) = 1) (h₂ : ξ ^ (4 * 4) = 1), orderOf ξ = 8 ∧
      BraidedCategory.IsPrimeModular (ZMod 17) (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) :=
  PrimeSanity.exists_isPrimeModular_vecG_cyclic_four

/-- For `ξ` of order `12`, the graded vector spaces of the cyclic group of order six with the
cyclic abelian 3-cocycle of `ξ`, whose braiding is `c(a, b) = ξ ^ (a b)`, form a modular
tensor category that is not prime: the objects with degree `0` or `3` form a modular
subcategory, a copy of a semion category. -/
theorem not_isPrimeModularCategory_vecG_cyclic_six (ξ : kˣ) (hξ : orderOf ξ = 12)
    (h₁ : ξ ^ (2 * 6) = 1) (h₂ : ξ ^ (6 * 6) = 1) :
    IsModular k (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) ∧
      ¬ BraidedCategory.IsPrimeModular k (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) :=
  PrimeSanity.not_isPrimeModular_vecG_cyclic_six ξ hξ h₁ h₂

/-- The field with `13` elements has an element of order `12`, namely `2`, so the hypotheses
of `not_isPrimeModularCategory_vecG_cyclic_six` hold there. -/
theorem exists_not_isPrimeModularCategory_vecG_cyclic_six [Fact (Nat.Prime 13)] :
    ∃ (ξ : (ZMod 13)ˣ) (h₁ : ξ ^ (2 * 6) = 1) (h₂ : ξ ^ (6 * 6) = 1), orderOf ξ = 12 ∧
      IsModular (ZMod 13) (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) ∧
      ¬ BraidedCategory.IsPrimeModular (ZMod 13)
        (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) :=
  PrimeSanity.exists_not_isPrimeModular_vecG_cyclic_six

end Cyclic

end PrimeModularCategorySanity

end TensorCat
