/-
The modular category of a simple Lie algebra at a positive integer level.
-/
import Canon.QuantumGroup.LevelParameter
import Canon.Tilting.QuantumGroupRibbon

/-!
# The category of a simple Lie algebra at a level

The tilting modules of a quantum group at `q = exp(πi/ℓ)` modulo the negligible morphisms form a
ribbon fusion category, with the braiding and the twist of the R-matrix.  For a lattice `Λ` between
the root lattice and the weight lattice the objects with weights in `Λ` form a subcategory of it.

## Main definitions

* `Published3.IsLevelCategory C k Λ θ`: a braided category with the twist `θ` is this subcategory.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting

universe v u w

namespace Published3

variable {I : Type w} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : ℕ)
  (Λ : AddSubgroup (I → ℤ))

/-- The objects of the category of the quantum group of `C` at the level `k` that are isomorphic to
the class of a tilting module with all weights in `Λ`. -/
def hasWeightsIn : ObjectProperty (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) :=
  fun Y => ∃ Z : quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index),
    (∀ x, RestrictedUq.weightSpace Z.as.obj.ρ x ≠ ⊥ → x ∈ Λ) ∧ Nonempty (Y ≅ Z)

/-- The braided category `𝒞` with the twist `θ` is **the category of `𝔤` at level `k`** with weights
in `Λ`, for the simple Lie algebra `𝔤` with the Cartan datum `C` and a lattice `Λ` that contains the
root lattice.  It is equivalent, as a linear braided category with a twist, to the full subcategory
of the objects with weights in `Λ` of the category of tilting modules modulo negligible morphisms at
`q = exp(πi/ℓ)`, where `ℓ` is the lacing number times `k + h^∨`.  For `Λ = ⊤` this is the modular
category `𝔤_k`, for the root lattice its part of integer weights.

See more: rowell-wang-math-tqc p.36
See more: rowell-stong-wang-classification-mtc p.41
See more: sawin-roots-of-unity p.25
Convention: weights are in the basis of fundamental weights; the braiding and the twist are those of the R-matrix for the root of `q` of least positive argument; duals are not part of the data, being unique. -/
def IsLevelCategory {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalCategory 𝒞] [BraidedCategory 𝒞] (θ : 𝟭 𝒞 ≅ 𝟭 𝒞) : Prop :=
  C.IsSimple ∧ (∀ i, C.simpleRoot i ∈ Λ) ∧
    ∃ (_ : BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)))
      (Θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅ 𝟭 _)
      (F : 𝒞 ⥤ quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) (_ : F.Braided)
      (_ : F.Additive),
      quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) Θ ∧ F.Full ∧ F.Faithful ∧
        F.Linear ℂ ∧ (∀ X, F.map (θ.hom.app X) = Θ.hom.app (F.obj X)) ∧
        F.essImage = hasWeightsIn C k Λ

end Published3
