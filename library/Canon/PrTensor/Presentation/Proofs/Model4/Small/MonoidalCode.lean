import Canon.PrTensor.Presentation.Proofs.Model4.Small.LinearCode

/-!
# Codes of small monoidal and braided linear categories

A monoidal, or braided monoidal, linear category with countably many objects up to isomorphism and
finite-dimensional spaces of morphisms is monoidally equivalent to the category of a code with such
a structure, transported along the equivalence of linear categories.

## Main results

* `BraidedDualizability.BrTensModel.exists_monCode`
* `BraidedDualizability.BrTensModel.exists_brMonCode`
-/

open CategoryTheory Monoidal MonoidalCategory

universe v w u

namespace BraidedDualizability.BrTensModel

/-- A code with a monoidal structure on its category. -/
structure MonCode (k : Type u) [Field k] : Type u where
  /-- The linear code. -/
  lin : LinCode k
  /-- The monoidal structure on its category. -/
  monoidal : MonoidalCategory lin.Obj

/-- The category of a monoidal code. -/
abbrev MonCode.Obj {k : Type u} [Field k] (c : MonCode k) : Type u := c.lin.Obj

instance MonCode.monoidalCategory {k : Type u} [Field k] (c : MonCode k) :
    MonoidalCategory c.Obj :=
  c.monoidal

/-- A code with a braided monoidal structure on its category. -/
structure BrMonCode (k : Type u) [Field k] : Type u extends MonCode k where
  /-- The braiding. -/
  braided : @BraidedCategory lin.Obj _ monoidal

/-- The category of a braided code. -/
abbrev BrMonCode.Obj {k : Type u} [Field k] (c : BrMonCode k) : Type u := c.lin.Obj

instance BrMonCode.monoidalCategory {k : Type u} [Field k] (c : BrMonCode k) :
    MonoidalCategory c.Obj :=
  c.monoidal

instance BrMonCode.braidedCategory {k : Type u} [Field k] (c : BrMonCode k) :
    BraidedCategory c.Obj :=
  c.braided

variable (k : Type u) [Field k] {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A monoidal linear category with countably many objects up to isomorphism and finite-dimensional
spaces of morphisms receives a linear monoidal equivalence from a monoidal code. -/
theorem exists_monCode [MonoidalCategory C] [∀ X Y : C, Module.Finite k (X ⟶ Y)] (r : ℕ → C)
    (hr : ∀ X, ∃ a, Nonempty (r a ≅ X)) :
    ∃ (c : MonCode k) (F : c.Obj ⥤ C) (_ : F.Monoidal),
      F.IsEquivalence ∧ F.Additive ∧ F.Linear k := by
  let e := (LinCode.equivalenceOfCover (k := k) r hr).symm
  exact ⟨⟨LinCode.ofCover r, Transported.instMonoidalCategory e⟩,
    (equivalenceTransported e).inverse,
    (inferInstance : (equivalenceTransported e).inverse.Monoidal),
    Equivalence.isEquivalence_inverse _, LinCode.additive_toCover r,
    LinCode.linear_toCover r⟩

/-- A braided linear category with countably many objects up to isomorphism and finite-dimensional
spaces of morphisms receives a linear braided equivalence from a braided code. -/
theorem exists_brMonCode [MonoidalCategory C] [BraidedCategory C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] (r : ℕ → C) (hr : ∀ X, ∃ a, Nonempty (r a ≅ X)) :
    ∃ (c : BrMonCode k) (F : c.Obj ⥤ C) (_ : F.Braided),
      F.IsEquivalence ∧ F.Additive ∧ F.Linear k := by
  let e := (LinCode.equivalenceOfCover (k := k) r hr).symm
  exact ⟨⟨⟨LinCode.ofCover r, Transported.instMonoidalCategory e⟩,
      Transported.instBraidedCategory e⟩,
    (equivalenceTransported e).inverse,
    (inferInstance : (equivalenceTransported e).inverse.Braided),
    Equivalence.isEquivalence_inverse _, LinCode.additive_toCover r,
    LinCode.linear_toCover r⟩

end BraidedDualizability.BrTensModel
