import Canon.TensorCat.ModularRep
import Canon.TensorCat.Simples
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Notation

/-!
# The Galois permutation of the simple objects of a modular category

The field `Q̄` of algebraic numbers is `algebraicClosure ℚ ℂ`.  For a modular category the
quotients `s_{ij}/s_{oj}`, as functions of `i`, are the characters of the fusion rules, and an
automorphism `σ` of `Q̄` permutes them; the permutation of the labels `j` is the Galois
permutation `σ̂` of de Boer–Goeree and of Coste–Gannon.

* `StandardForms.CentralCharge.IsGaloisPermutation`: a permutation of the classes of simple
  objects is the Galois permutation of `σ`.
-/

universe v u

namespace StandardForms.CentralCharge

open CategoryTheory MonoidalCategory TensorCat

/-- `π` is the Galois permutation `σ̂` of the automorphism `σ` of the algebraic numbers in the
modular category `C` with ribbon structure `θ`: with `o` the class of the unit object and `s` the
S-matrix, each quotient `s_{ij}/s_{oj}` is algebraic and `σ` maps it to `s_{i,π j}/s_{o,π j}`.
Thus `σ` sends the character `i ↦ s_{ij}/s_{oj}` of the fusion rules to that of `π j`.

Convention: the condition includes that `θ` makes `C` modular; the S-matrix is `s_{ab} = Tr(c_{b,a*} ∘ c_{a*,b})` of `θ`, and `σ̂` acts on the index of the character, the second one.

See more: nrwz-higher-central-charges p.14
See more: nrwz-higher-central-charges p.9 -/
def IsGaloisPermutation {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
    (θ : 𝟭 C ≅ 𝟭 C) (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (π : Equiv.Perm (SimpleClass C)) : Prop :=
  IsModular ℂ θ ∧ ∀ i j : SimpleClass C,
    ∃ h : dualSMatrix ℂ θ i j / dualSMatrix ℂ θ (SimpleClass.unit ℂ C) j ∈ algebraicClosure ℚ ℂ,
      ((σ ⟨_, h⟩ : algebraicClosure ℚ ℂ) : ℂ) =
        dualSMatrix ℂ θ i (π j) / dualSMatrix ℂ θ (SimpleClass.unit ℂ C) (π j)

end StandardForms.CentralCharge
