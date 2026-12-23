import Canon.TensorCat.Simples
import Canon.TensorCat.Unitary.CStarTensor
import Canon.TensorCat.UnitaryEquivalence

/-!
# Polar decomposition of monoidal equivalences of semisimple C*-tensor categories

Reutter's corollary for semisimple C*-tensor categories with possibly infinitely many simple
objects: a monoidal equivalence is a unitary one followed by a positive auto-equivalence, which
in general is needed, and the C*-structure is unique up to unitary monoidal equivalence.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Unitarity of monoidal equivalences between semisimple C*-tensor categories.** Let `C` and
`D` be semisimple C*-tensor categories. Then

1. every `ℂ`-linear monoidal equivalence `F : C ⥤ D` is monoidally naturally isomorphic to a
   unitary monoidal equivalence followed by a positive monoidal auto-equivalence of `D`;
2. the positive factor cannot be omitted in general: some semisimple C*-tensor category `C'`
   with duals, simple unit and infinitely many simple objects has a linear monoidal
   auto-equivalence that is not monoidally isomorphic to a unitary monoidal equivalence;
3. if `C` and `D` are linearly monoidally equivalent, then they are unitarily monoidally
   equivalent; in particular, with `C` and `D` the same monoidal category, a C*-structure is
   unique up to unitary monoidal equivalence.

Catalogue: qt-thm-w-unitarity-of-monoidal-equivalences-between-semis
First proved or stated (we believe): Reutter (2023), Uniqueness of unitary structure for unitarizable fusion categories [revised preprint]; Ciamprone, Giannone, Pinzari (2021), Unitary coboundary weak quasi-Hopf algebras in the Kazhdan–Lusztig–Finkelberg theorem [with an integral weak dimension function].
See more: reutter-uniqueness-unitary-structure p.10
Convention: C*-tensor categories are those of the source's p.6, so rigidity and a simple unit are not assumed; the example of 2 has both. -/
theorem semisimpleCStarTensor_polarDecomposition {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
    [IsCStarTensorCategory C] [IsSemisimpleCStarCategory C] {D : Type u₂} [Category.{v₂} D]
    [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [DaggerCategory D]
    [IsCStarTensorCategory D] [IsSemisimpleCStarCategory D] :
    (∀ (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence],
      ∃ (G : C ⥤ D) (_ : G.Monoidal) (P : D ⥤ D) (_ : P.Monoidal) (η : F ≅ G ⋙ P),
        IsUnitaryMonoidalEquivalence G ∧ IsPositiveMonoidalAutoequivalence P ∧
          NatTrans.IsMonoidal η.hom) ∧
    (∃ (C' : Type 1) (_ : Category.{0} C') (_ : Preadditive C') (_ : Linear ℂ C')
        (_ : MonoidalCategory C') (_ : DaggerCategory C'),
      IsCStarTensorCategory C' ∧ IsSemisimpleCStarCategory C' ∧ IsTensor ℂ C' ∧
        Infinite (SimpleClass C') ∧
        ∃ (F : C' ⥤ C') (_ : F.Monoidal), IsTensorFunctor ℂ F ∧ F.IsEquivalence ∧
          ∀ (G : C' ⥤ C') [G.Monoidal] (η : F ≅ G),
            IsUnitaryMonoidalEquivalence G → ¬ NatTrans.IsMonoidal η.hom) ∧
    (IsTensorEquivalent ℂ C D →
      ∃ (G : C ⥤ D) (_ : G.Monoidal), IsUnitaryMonoidalEquivalence G) := sorry

end TensorCat
