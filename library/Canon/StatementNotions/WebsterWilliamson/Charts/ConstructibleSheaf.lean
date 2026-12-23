import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstructibleSystem
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Constructible `ℓ`-adic Weil sheaves on a quotient stack

A constructible `ℓ`-adic sheaf is a projective system of constructible sheaves with finite stalks,
where the sheaf of level `m` is the quotient by `ℓ ^ m` of the sheaves of higher level. On a
quotient stack it is cartesian: it is compatible with inverse images between the charts.

## Main definitions

* `WebsterWilliamson.Charts.IsConstructible ℓ E`: the sheaf `E` is a constructible `ℓ`-adic sheaf.
* `WebsterWilliamson.Charts.constructibleComplex S F R ℓ`: the lattices of the equivariant
  constructible complexes.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Charts

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The sheaves on the charts whose projective system is a constructible `ℓ`-adic sheaf. -/
def IsConstructible (ℓ : ℕ) : ObjectProperty (WeilSheaf S F R) := fun E ↦
  Weil.IsConstructible ℓ (levelSystem E)

/-- A zero sheaf is constructible. -/
theorem isConstructible_of_isZero {ℓ : ℕ} {E : WeilSheaf S F R} (hE : Limits.IsZero E) :
    IsConstructible ℓ E :=
  Weil.isConstructible_of_isZero ((Limits.IsZero.iff_id_eq_zero _).2
    congr(($(((toSystem S F R).map_isZero hE).eq_of_src (𝟙 _) 0)).hom.f))

variable (S F R) in
/-- The complexes of projective systems in the triangulated category that the constructible `ℓ`-adic
sheaves on a quotient stack generate. They are lattices of the objects of the bounded equivariant
derived category, not those objects themselves: systems that are zero in the sense of Artin and
Rees are not yet zero here, for example the kernel of `ℓ` on the constant sheaf. With these set to
zero, the category is `WebsterWilliamson.Weil.constructibleComplex`. -/
def constructibleComplex (ℓ : ℕ) : ObjectProperty (DerivedCategory.Plus (WeilSheaf S F R)) :=
  ((IsConstructible ℓ).map (DerivedCategory.Plus.singleFunctor _ 0)).triangEnvelope

instance (ℓ : ℕ) : (constructibleComplex S F R ℓ).IsTriangulated :=
  have : ((IsConstructible ℓ : ObjectProperty (WeilSheaf S F R)).map
      (DerivedCategory.Plus.singleFunctor _ 0)).Nonempty :=
    ⟨_, ObjectProperty.prop_map_obj _ _ (isConstructible_of_isZero (Limits.isZero_zero _))⟩
  inferInstanceAs (ObjectProperty.triangEnvelope _).IsTriangulated

end WebsterWilliamson.Charts
