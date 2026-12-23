import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.RightDerived

/-!
# The complex `RHom(K, L)` of two complexes of sheaves

The complex `Hom(K, L)` of the sheaves of maps between two complexes of sheaves of modules on a site
has a right derived functor `RHom(K, L)` in both variables.

## Main definitions

* `WebsterWilliamson.derivedBifunctor H`: the right derived functor of a functor `H` of two
  complexes.
* `WebsterWilliamson.derivedHom J R`: the functor `RHom` of two complexes of sheaves of modules.
-/

open CategoryTheory DerivedCategory

noncomputable section

namespace WebsterWilliamson

section

variable {A B : Type*} [Category* A] [Abelian A] [EnoughInjectives A] [HasDerivedCategory A]
  [Category* B] [Abelian B] [HasDerivedCategory B]
  (H : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ CochainComplex B ℤ)
  [((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q).HasRightDerivedFunctor
    (quasiIsoPairs A)]

/-- The right derived functor, in both variables, of a functor `H` of two complexes. The complexes
are bounded below. -/
def derivedBifunctor : (Plus A)ᵒᵖ × Plus A ⥤ DerivedCategory B :=
  ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q).totalRightDerived
    (derivedPairs A) (quasiIsoPairs A)

/-- The map from the values of a functor `H` of two complexes to those of its right derived
functor. -/
def derivedBifunctorUnit : (CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q ⟶
    derivedPairs A ⋙ derivedBifunctor H :=
  ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q).totalRightDerivedUnit
    (derivedPairs A) (quasiIsoPairs A)

instance : (derivedBifunctor H).IsRightDerivedFunctor (derivedBifunctorUnit H) (quasiIsoPairs A) :=
  inferInstanceAs (Functor.IsRightDerivedFunctor _ (Functor.totalRightDerivedUnit _
    (derivedPairs A) (quasiIsoPairs A)) _)

end

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  (R : Type) [CommRing R] [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))]

/-- The functor `RHom` of two complexes `K` and `L` of sheaves of modules on a site: the right
derived functor, in both variables, of the complex `Hom(K, L)` of the sheaves of maps. Both
complexes are bounded below.

See more: decataldo-migliorini-decomposition p.86
Convention: wider: modules over any ring on any site; the source's complexes are constructible complexes of vector spaces on a variety, which are bounded. -/
def derivedHom : (Plus (Sheaf J (ModuleCat.{0} R)))ᵒᵖ × Plus (Sheaf J (ModuleCat.{0} R)) ⥤
    DerivedCategory (Sheaf J (ModuleCat.{0} R)) :=
  derivedBifunctor (homFunctor J R)

end WebsterWilliamson
