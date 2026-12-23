/-
The duals and pivotal structure that a pivotal category gives bimodules over a pair.
-/
import Canon.TensorCat.Pivotal
import Canon.TensorCat.SurfaceDefects.BimodulesOverPair

/-!
# The pivotal structure of bimodules over a pair

The two evaluations of a bimodule over a pair `(A, B)`, read on the underlying objects through
the projection of the product and the counits, are those of the braided category; this fixes the
duals and the pivotal structure.

* `DefectTQFT.IsUnderlyingPivotal p`: the given duals and pivotal structure
  of bimodules over the pair are those of the underlying category.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj PivotalCategoryB BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [FrobeniusObj A]
  [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B] {hA : Δ[A] ≫ μ[A] = 𝟙 A}
  {hB : Δ[B] ≫ μ[B] = 𝟙 B} {_ : RightRigidCategory (BimodulesOverPair hA hB)}

/-- The chosen duals and pivotal structure of bimodules over the pair are **those of the
underlying category**: an isomorphism identifies the underlying object of the dual of `P` with the
dual of that of `P`, and carries the two evaluations there, after the projection of the product and
before the counits of `A` and `B`, to the evaluation of the object and to the one given by its
pivotal isomorphism.

See more: kmrs-domain-walls-between p.26
Convention: the structures are compared and not constructed; as a bimodule map to `A ⊗ B` is fixed by its composite with the counits, the two equations determine them up to the unique isomorphism of duals. -/
def IsUnderlyingPivotal (p : PivotalCategoryB (BimodulesOverPair hA hB)) : Prop :=
  ∀ P : BimodulesOverPair hA hB,
    ∃ φ : (underlying hA hB).obj (Pᘁ) ≅ (((underlying hA hB).obj P)ᘁ : E),
      φ.hom ▷ (underlying hA hB).obj P ≫
            ε_ ((underlying hA hB).obj P) (((underlying hA hB).obj P)ᘁ : E) =
          Functor.LaxMonoidal.μ (underlying hA hB) (Pᘁ) P ≫
            (underlying hA hB).map (ε_ P (Pᘁ : BimodulesOverPair hA hB)) ≫
              (ComonObj.counit (X := A) ⊗ₘ ComonObj.counit (X := B)) ≫ (λ_ (𝟙_ E)).hom ∧
        (underlying hA hB).obj P ◁ φ.hom ≫
            (pivotalIso ((underlying hA hB).obj P)).hom ▷
              (((underlying hA hB).obj P)ᘁ : E) ≫
            ε_ (((underlying hA hB).obj P)ᘁ : E) _ =
          Functor.LaxMonoidal.μ (underlying hA hB) P (Pᘁ) ≫
            (underlying hA hB).map ((p.pivotalIso P).hom ▷ (Pᘁ : BimodulesOverPair hA hB) ≫
              ε_ (Pᘁ : BimodulesOverPair hA hB) _) ≫
              (ComonObj.counit (X := A) ⊗ₘ ComonObj.counit (X := B)) ≫ (λ_ (𝟙_ E)).hom

end DefectTQFT
