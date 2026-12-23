import Canon.TensorCat.Basic
import Canon.TensorCat.Functor

/-!
# Surjective functors and quotients of tensor categories

* `TensorCat.IsSurjective k F`: for an additive functor `F` between locally finite abelian
  categories over `k`, every simple object of the target is a subquotient of an object in the
  image of `F`. This is much weaker than essential surjectivity.
* `TensorCat.IsQuotient k C D`: for a fusion category `C` and a multifusion category `D`,
  there is a surjective tensor functor from `C` to `D`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

section Surjective

/-- An additive functor `F : C ⥤ D` between locally finite `k`-linear abelian categories is
surjective when every simple object `S` of `D` is a subquotient of `F X` for some object `X`
of `C`: some object `B` has a monomorphism to `F X` and an epimorphism to `S`.

Convention: a subquotient of `Y` is a quotient of a subobject of `Y`, that is an object `S` with a monomorphism `B ⟶ Y` and an epimorphism `B ⟶ S` for some `B`.

See more: egno-tensor-categories p.26 -/
def IsSurjective (k : Type w) [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
    (F : C ⥤ D) [F.Additive] : Prop :=
  ∀ S : D, Simple S → ∃ (X : C) (B : D) (i : B ⟶ F.obj X) (q : B ⟶ S), Mono i ∧ Epi q

end Surjective

section Quotient

/-- A multifusion category `D` is a quotient of a fusion category `C` when there is a
surjective tensor functor from `C` to `D`: a monoidal functor `F : C ⥤ D` that is a tensor
functor over `k` (linear, faithful and exact) and such that every simple object of `D` is a
subquotient of some `F X`.

Convention: `IsQuotient k C D` says that the second category `D` is a quotient of the first category `C`.

See more: egno-tensor-categories p.306 -/
def IsQuotient (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsMultifusion k D] : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Monoidal) (_ : F.Additive), IsTensorFunctor k F ∧ IsSurjective k F

end Quotient

end TensorCat
