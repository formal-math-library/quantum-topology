/-
The localization functor of Beilinson and Bernstein and its left derived functor.
-/
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctor.BoundedAbove
import Canon.Lemmas.ComplementaryLemmas.Localization.GlobalSections

universe w u

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ComplementaryLemmas.Localization
open CochainComplex.Minus (quasiIso)

namespace BeilinsonBernstein

/-- What a localization functor `Δ_λ` is made from: a sheaf of rings `𝒟` on a scheme `X`,
quasi-coherent over `O_X`, and a map from a ring `U` to the ring of its global sections.

In the source `X` is the flag variety of a complex semisimple Lie algebra, `𝒟` is its sheaf `D_λ` of
twisted differential operators, and `U` is the ring `U_θ`, which is that of the global sections of
`D_λ`. Here all of this is left free.
See more: milicic-localization-book, p. 38, prose (between Thm 1.6 and Lem 1.7).
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
structure LocalizationData (U : Type u) [Ring U] (X : Scheme.{u}) where
  /-- The sheaf of rings. -/
  𝒟 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}
  /-- The map from the functions on `X`. -/
  ofFunctions : X.ringCatSheaf ⟶ 𝒟
  /-- The sheaf of rings is quasi-coherent over the functions. -/
  isQuasicoherent : Scheme.isQuasicoherentDModule ofFunctions (SheafOfModules.unit 𝒟)
  /-- The map to the global sections. -/
  toGlobalSections : U →+* 𝒟.obj.obj (op ⊤)

namespace LocalizationData

variable {U : Type u} [Ring U] {X : Scheme.{u}} (D : LocalizationData U X)

/-- The category `M_qc(D_λ)` of quasi-coherent modules over the sheaf of rings.
See more: milicic-localization-book, p. 38, prose (between Thm 1.6 and Lem 1.7).
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
abbrev Modules := Scheme.QCohDMod D.ofFunctions

/-- The global sections `Γ(X, -)` of quasi-coherent modules, as modules over `U`.
See more: milicic-localization-book, p. 38, prose (between Thm 1.6 and Lem 1.7).
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
abbrev Γ : D.Modules ⥤ ModuleCat.{u} U :=
  (Scheme.isQuasicoherentDModule D.ofFunctions).ι ⋙ globalSectionsAlong D.𝒟 D.toGlobalSections

/-- The localization functor `Δ_λ`, which sends `V` to `𝒟 ⊗_U V`. It is left adjoint to global
sections.
See more: milicic-localization-book, p. 38, prose (between Thm 1.6 and Lem 1.7).
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
abbrev Δ : ModuleCat.{u} U ⥤ D.Modules :=
  localizationQuasicoherent D.toGlobalSections D.isQuasicoherent

instance additive : D.Δ.Additive :=
  (localizationQuasicoherentAdjunction D.toGlobalSections D.isQuasicoherent).left_adjoint_additive

/-- The left derived functor `LΔ_λ` of localization, from bounded-above complexes of `U`-modules to
the derived category of quasi-coherent modules.
See more: milicic-localization-book, p. 38, prose (between Thm 1.6 and Lem 1.7).
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
def leftDerived [HasDerivedCategory.{w} D.Modules] :
    (quasiIso (ModuleCat.{u} U)).Localization ⥤ DerivedCategory D.Modules :=
  D.Δ.mapMinusQ.totalLeftDerived (quasiIso _).Q (quasiIso _)

/-- The left derived functor `LΔ_λ` of localization, with values in bounded-above complexes.
See more: milicic-localization-book, p. 38, prose (between Thm 1.6 and Lem 1.7).
Catalogue: rt-con-left-derived-localization-functor-l-delta-lambda. -/
def leftDerivedMinus :
    (quasiIso (ModuleCat.{u} U)).Localization ⥤ (quasiIso D.Modules).Localization :=
  (D.Δ.mapMinus ⋙ (quasiIso D.Modules).Q).totalLeftDerived (quasiIso _).Q (quasiIso _)

end LocalizationData

end BeilinsonBernstein
