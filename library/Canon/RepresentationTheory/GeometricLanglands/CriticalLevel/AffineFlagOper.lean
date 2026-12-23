import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

noncomputable section

open CategoryTheory MonoidalCategory

attribute [local instance] endofunctorMonoidalCategory

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] {H : Type u₂} [Category.{v₂} H]
  [MonoidalCategory H] {D : Type u₃} [Category.{v₃} D]

/-- The monoidal action of `P` on `D` obtained by restricting an action of `H` on `D` along a
monoidal functor `F : P ⥤ H`: `p ⊙ d = F(p) ⊙ d`. Take `F` to be the [AB] tensor functor
`D^b Coh(Ñ_Ǧ/Ǧ) → D^b(D(Fl_G)-mod)^I`, with the convolution action of `D^b(D(Fl_G)-mod)^I`
on `D^b(D(Fl_G)-mod)`. This gives the monoidal action of `D^b Coh(Ñ_Ǧ/Ǧ)` on
`D^b(D(Fl_G)-mod)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §6.2, prose (p. 51).
Catalogue: rt-con-monoidal-action-d-b-coh-d-b-mod-upgraded-category-stack. -/
@[instance_reducible]
def comap (F : P ⥤ H) [F.Monoidal] [MonoidalLeftAction H D] : MonoidalLeftAction P D :=
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop H D)

variable {Q : Type u₂} [Category.{v₂} Q] [MonoidalCategory Q] [Preadditive Q]

/-- The upgrade, following [Ga2], of a monoidal action of `P = Coh(Y)` on `D` to a structure of
category over the stack `Y` (for `Y = Ñ_Ǧ/Ǧ`, `D = D^b(D(Fl_G)-mod)`: the action
`MonoidalLeftAction.comap` of `D^b Coh(Ñ_Ǧ/Ǧ)`), modelled as an action of `Q = QCoh(Y)` on `D`,
additive in each variable, whose restriction along the monoidal functor `j : P ⥤ Q` is the given
action, by a monoidal natural isomorphism of the associated monoidal functors to `(D ⥤ D)ᴹᵒᵖ`.
The `QCoh(Y)`-action model is this module's choice (uncited; see the module docstring). Only the
homotopy-category shadow of the source's triangulated structure is recorded: no exactness is
imposed. The abelian notion of a category over a stack [Ga1] is
`AlgebraicGeometry.CategoryOverStack`.
See more: frenkel-gaitsgory-local-geometric-langlands, §6.2, prose (p. 51).
Catalogue: rt-con-monoidal-action-d-b-coh-d-b-mod-upgraded-category-stack. -/
structure QCohUpgrade (j : P ⥤ Q) [j.Monoidal] (D : Type u₃) [Category.{v₃} D] [Preadditive D]
    [MonoidalLeftAction P D] where
  /-- The action of `QCoh(Y)` on `D`. -/
  action : MonoidalLeftAction Q D
  /-- Each `c ⊙ -` is additive. -/
  additive_left : letI := action; ∀ c : Q, ((curriedAction Q D).obj c).Additive
  /-- Each `- ⊙ d` is additive. -/
  additive_right : letI := action; ∀ d : D, ((curriedAction Q D).flip.obj d).Additive
  /-- Restricted along `j`, the action of `QCoh(Y)` is the given action of `Coh(Y)`. -/
  restrictIso : letI := action; j ⋙ curriedActionMop Q D ≅ curriedActionMop P D
  /-- The comparison respects the monoidal structures (the action constraints). -/
  isMonoidal_restrictIso : letI := action; NatTrans.IsMonoidal restrictIso.hom

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

/-- The objects of `D(O_X-mod)` in `D^b(QCoh(X))`: those bounded for the canonical t-structure
whose cohomology sheaves `H^n` are all quasi-coherent (`D^b_qc(X)`, equivalent to `D^b(QCoh(X))`
for `X` quasi-compact and separated). For `X = MOp^nilp_ǧ` it is `D^b(QCoh(MOp^nilp_ǧ))`.
See more: frenkel-gaitsgory-local-geometric-langlands, §6.1, p. 49, unnumbered.
Catalogue: rt-con-bounded-derived-category-d-b. -/
def boundedDerivedQCoh : ObjectProperty (DerivedCategory X.Modules) :=
  DerivedCategory.TStructure.t.bounded ⊓ fun K =>
    ∀ n : ℤ, SheafOfModules.isQuasicoherent X.ringCatSheaf
      ((DerivedCategory.homologyFunctor X.Modules n).obj K)

/-- The bounded derived category `D^b(QCoh(X))`, as the full subcategory `boundedDerivedQCoh` of
`D(O_X-mod)`. For `X = MOp^nilp_ǧ` it is `D^b(QCoh(MOp^nilp_ǧ))`.
See more: frenkel-gaitsgory-local-geometric-langlands, §6.1, p. 49, unnumbered.
Catalogue: rt-con-bounded-derived-category-d-b. -/
abbrev BoundedDerivedQCoh : Type _ := X.boundedDerivedQCoh.FullSubcategory

end AlgebraicGeometry.Scheme
