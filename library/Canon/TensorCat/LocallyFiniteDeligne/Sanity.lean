/-
Tests for the Deligne tensor product of locally finite abelian categories.
-/
import Canon.TensorCat.LocallyFiniteDeligne
import Canon.TensorCat.DeligneTensor.Sanity
import Canon.Lemmas.TensorCat.FiniteModules.Deligne
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.FiniteModules.TensorNoetherian
import Canon.Lemmas.TensorCat.UnitGenerated
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Tests for the Deligne tensor product of locally finite abelian categories

Examples: the tensor product of finite-dimensional vector spaces exhibits `Vect` as
`Vect ⊠ Vect`; for finite-dimensional algebras `A` and `B` the finitely generated modules over
`A ⊗ B` are a Deligne tensor product of those over `A` and those over `B`.
Non-examples: a bilinear right exact functor `Vect × Vect → Vect` that kills the pair of lines,
such as the zero functor.
Properties: every bilinear right exact functor factors through the universal one, by a right
exact linear functor that is unique up to isomorphism; natural transformations of such
functors correspond to those of their composites; two Deligne tensor products of the same
categories differ by an equivalence; the product does not vanish where some bilinear right
exact functor does not vanish.
Link: on an abelian target the notion is `TensorCat.IsDeligneTensorProduct`, the universal
property for linear categories in general.
-/

namespace TensorCat.LocallyFiniteDeligneSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe w v u

attribute [local instance] fgModuleCat_isLocallyFinite FiniteModules.isLocallyFinite
  FiniteModules.isNoetherianRing_tensorProduct

section General

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
variable {E : Type u} [Category.{v} E] [Abelian E] [Linear k E]

/-- Link. For locally finite abelian categories `C` and `D` and an abelian target, the notion
is the universal property `TensorCat.IsDeligneTensorProduct`, which is stated for linear
categories in general and asks the target to be abelian in a clause of its own. -/
theorem iff_isDeligneTensorProduct (T : C ⥤ D ⥤ E) :
    IsLocallyFiniteDeligneProduct k T ↔ IsDeligneTensorProduct k T :=
  ⟨fun h => ⟨h.isRightExactBilinear, ⟨inferInstance, rfl⟩, h.isEquivalence⟩,
    fun h => ⟨h.isRightExactBilinear, h.isEquivalence⟩⟩

/-- Property. The universal functor is `k`-linear and right exact in each variable. -/
theorem isRightExactBilinear {T : C ⥤ D ⥤ E} (h : IsLocallyFiniteDeligneProduct k T) :
    IsRightExactBilinear k T :=
  h.isRightExactBilinear

/-- Property, the factorization of the source. Every functor `F : C × D → A` to a `k`-linear
abelian category that is `k`-linear and right exact in each variable is isomorphic to the
universal functor followed by a `k`-linear right exact functor `E ⥤ A`. -/
theorem exists_factorization {T : C ⥤ D ⥤ E} (h : IsLocallyFiniteDeligneProduct k T)
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A] (F : C ⥤ D ⥤ A)
    (hF : IsRightExactBilinear k F) :
    ∃ (G : E ⥤ A) (_ : IsRightExactLinear k G),
      Nonempty (T ⋙ (Functor.whiskeringRight D E A).obj G ≅ F) :=
  DeligneTensorSanity.exists_factorization ((iff_isDeligneTensorProduct T).1 h) F hF

/-- Property. The factorization is unique up to isomorphism. -/
theorem factorization_unique {T : C ⥤ D ⥤ E} (h : IsLocallyFiniteDeligneProduct k T)
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A] {G G' : E ⥤ A}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (e : T ⋙ (Functor.whiskeringRight D E A).obj G ≅
      T ⋙ (Functor.whiskeringRight D E A).obj G') : Nonempty (G ≅ G') :=
  DeligneTensorSanity.factorization_unique ((iff_isDeligneTensorProduct T).1 h) hG hG' e

/-- Property. Every natural transformation between the composites of the universal functor
with two right exact linear functors comes from exactly one natural transformation of these
functors, so the isomorphism of a factorization is unique too. -/
theorem existsUnique_natTrans {T : C ⥤ D ⥤ E} (h : IsLocallyFiniteDeligneProduct k T)
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A] {G G' : E ⥤ A}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (β : T ⋙ (Functor.whiskeringRight D E A).obj G ⟶
      T ⋙ (Functor.whiskeringRight D E A).obj G') :
    ∃! θ : G ⟶ G', ∀ (X : C) (Y : D), θ.app ((T.obj X).obj Y) = (β.app X).app Y :=
  DeligneTensorSanity.existsUnique_natTrans ((iff_isDeligneTensorProduct T).1 h) hG hG' β

/-- Property. The Deligne tensor product of two categories is unique up to equivalence: two
universal functors out of `C × D` differ by a right exact linear equivalence of their
targets. -/
theorem exists_equivalence {E' : Type u} [Category.{v} E'] [Abelian E'] [Linear k E']
    {T : C ⥤ D ⥤ E} {T' : C ⥤ D ⥤ E'} (h : IsLocallyFiniteDeligneProduct k T)
    (h' : IsLocallyFiniteDeligneProduct k T') :
    ∃ (e : E ≌ E') (_ : IsRightExactLinear k e.functor),
      Nonempty (T ⋙ (Functor.whiskeringRight D E E').obj e.functor ≅ T') :=
  DeligneTensorSanity.exists_equivalence ((iff_isDeligneTensorProduct T).1 h)
    ((iff_isDeligneTensorProduct T').1 h')

/-- Property. A universal functor does not vanish at a pair of objects at which some bilinear
right exact functor to an abelian category does not vanish. -/
theorem not_isZero_obj {T : C ⥤ D ⥤ E} (h : IsLocallyFiniteDeligneProduct k T) {A : Type u}
    [Category.{v} A] [Abelian A] [Linear k A] (F : C ⥤ D ⥤ A) (hF : IsRightExactBilinear k F)
    {X : C} {Y : D} (hFXY : ¬ IsZero ((F.obj X).obj Y)) : ¬ IsZero ((T.obj X).obj Y) :=
  DeligneTensorSanity.not_isZero_obj ((iff_isDeligneTensorProduct T).1 h) F hF hFXY

end General

section Examples

variable (k : Type w) [Field k]

/-- Example. The tensor product of finite-dimensional vector spaces is a Deligne tensor
product of the category of finite-dimensional vector spaces with itself. -/
theorem tensor_fgModuleCat :
    IsLocallyFiniteDeligneProduct k (Functor.curry.obj (tensor (FGModuleCat.{w} k))) :=
  (iff_isDeligneTensorProduct _).2 (DeligneTensorSanity.isDeligneTensorProduct_tensor_fgModuleCat k)

/-- Example. For finite-dimensional algebras `A` and `B` over `k` the finitely generated
modules over `A ⊗ B` are a Deligne tensor product of those over `A` and those over `B`, by a
functor that sends the pair of regular modules to the regular module. -/
theorem exists_fgModuleCat (A B : Type v) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    [Module.Finite k A] [Module.Finite k B] :
    ∃ T : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ FGModuleCat.{v} (A ⊗[k] B),
      Nonempty ((T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅
        FGModuleCat.of (A ⊗[k] B) (A ⊗[k] B)) ∧ IsLocallyFiniteDeligneProduct k T := by
  obtain ⟨T, e, h⟩ := DeligneTensorSanity.exists_isDeligneTensorProduct_fgModuleCat k A B
  exact ⟨T, e, (iff_isDeligneTensorProduct T).2 h⟩

/-- Non-example. A functor `Vect × Vect → Vect` that vanishes at the pair of lines is not a
Deligne tensor product of `Vect` with itself. -/
theorem not_of_isZero_vect
    (T : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ FGModuleCat.{w} k)
    (hT : IsZero ((T.obj (𝟙_ (FGModuleCat.{w} k))).obj (𝟙_ (FGModuleCat.{w} k)))) :
    ¬ IsLocallyFiniteDeligneProduct k T := fun h =>
  DeligneTensorSanity.not_isDeligneTensorProduct_of_isZero_vect k T hT
    ((iff_isDeligneTensorProduct T).1 h)

/-- Non-example. Some functor `Vect × Vect → Vect` is `k`-linear and right exact in each
variable and is not a Deligne tensor product: the universal property is a condition. -/
theorem exists_isRightExactBilinear_not :
    ∃ T : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ FGModuleCat.{w} k,
      IsRightExactBilinear k T ∧ ¬ IsLocallyFiniteDeligneProduct k T := by
  obtain ⟨T, hT, -, h⟩ := DeligneTensorSanity.exists_not_isDeligneTensorProduct_vect k
  exact ⟨T, hT, fun h' => h ((iff_isDeligneTensorProduct T).1 h')⟩

end Examples

end TensorCat.LocallyFiniteDeligneSanity
