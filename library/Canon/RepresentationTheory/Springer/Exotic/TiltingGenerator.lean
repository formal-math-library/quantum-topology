import Canon.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

universe u

open CategoryTheory Limits

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

/-- `Coh(X) ⊆ qCoh(X)`: a sheaf of `𝒪_X`-modules on a locally Noetherian scheme `X` is coherent
when it is of finite presentation (then quasi-coherent, Mathlib's
`SheafOfModules.IsQuasicoherent`).
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §0.1, unnumbered.
Catalogue: rt-not-coh-contained-qcoh-rhom-y-shorthand-fiber-product-convention. -/
def coherent (X : Scheme.{u}) [IsLocallyNoetherian X] : ObjectProperty X.Modules :=
  fun M => SheafOfModules.IsFinitePresentation M

/-- `D^b(Coh(X))`, in which `RHom_X` is taken (as `ShiftedHom`): complexes of `𝒪_X`-modules with
bounded cohomology, every cohomology sheaf coherent.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §0.1, unnumbered.
Catalogue: rt-not-coh-contained-qcoh-rhom-y-shorthand-fiber-product-convention. -/
def boundedDerivedCoh (X : Scheme.{u}) [IsLocallyNoetherian X] :
    ObjectProperty (DerivedCategory X.Modules) := fun K =>
  DerivedCategory.TStructure.t.bounded K ∧
    ∀ n : ℤ, X.coherent ((DerivedCategory.homologyFunctor X.Modules n).obj K)

/-- `D^b(Coh(A))` for a ring `A`: complexes of left `A`-modules with bounded, finitely presented
cohomology (the target of `RHom(E, -)`, with `A = End(E)ᵐᵒᵖ`).
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.4.2, unnumbered.
Catalogue: rt-def-tilting-generator. -/
def _root_.ModuleCat.boundedCoherent (A : Type u) [Ring A] :
    ObjectProperty (DerivedCategory (ModuleCat.{u} A)) := fun K =>
  DerivedCategory.TStructure.t.bounded K ∧
    ∀ n : ℤ,
      Module.FinitePresentation A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj K)

/-- The base change of `π : Y ⟶ Z` along `s : S ⟶ Z` is exact (Tor-independent): for
affine opens `U ⊆ Z`, `V ⊆ s⁻¹U`, `W ⊆ π⁻¹U`,
`Tor_i^{𝒪(U)}(𝒪(W), 𝒪(V)) = 0` for `i > 0`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.3, unnumbered.
Catalogue: rt-con-categories-bc-bc-exact-base-changes-g-schemes-s-s. -/
def IsExactBaseChange {S Y Z : Scheme.{u}} (s : S ⟶ Z) (π : Y ⟶ Z) : Prop :=
  ∀ (U : Z.affineOpens) (V : S.affineOpens) (W : Y.affineOpens) (hV : V.1 ≤ s ⁻¹ᵁ U.1)
    (hW : W.1 ≤ π ⁻¹ᵁ U.1) (i : ℕ), 0 < i →
    IsZero (((Tor (ModuleCat.{u} Γ(Z, U.1)) i).obj
      ((ModuleCat.restrictScalars (π.appLE U.1 W.1 hW).hom).obj
        (ModuleCat.of Γ(Y, W.1) Γ(Y, W.1)))).obj
      ((ModuleCat.restrictScalars (s.appLE U.1 V.1 hV).hom).obj
        (ModuleCat.of Γ(S, V.1) Γ(S, V.1))))

/-- `BC` (for `π = g̃ → 𝔤`) and `BC'` (for `π = Ñ → 𝔤`): affine Noetherian
`Z`-schemes `S` along which the base change of `π` is exact; `S̃ = S ×_Z Y` is
`Limits.pullback S.hom π`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.3, unnumbered.
Catalogue: rt-con-categories-bc-bc-exact-base-changes-g-schemes-s-s. -/
def exactBaseChanges {Y Z : Scheme.{u}} (π : Y ⟶ Z) : ObjectProperty (Over Z) := fun S =>
  IsAffine S.left ∧ IsNoetherian S.left ∧ IsExactBaseChange S.hom π

/-- A t-structure `t` on `D^b(Coh(Y))` (a Mathlib `TStructure` on the triangulated full
subcategory `Y.boundedDerivedCoh`) is braid positive for the generators `σ α = s̃_α` (`α` a
vertex of the affine Dynkin graph) if each `σ α` is right t-exact:
`σ α (D^{≤0}) ⊆ D^{≤0}`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.4.1, unnumbered.
Catalogue: rt-def-exotic-t-structure. -/
def IsBraidPositive {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [Y.boundedDerivedCoh.IsTriangulated] {I : Type*}
    (σ : I → Y.boundedDerivedCoh.FullSubcategory ⥤ Y.boundedDerivedCoh.FullSubcategory)
    (t : Triangulated.TStructure Y.boundedDerivedCoh.FullSubcategory) : Prop :=
  ∀ (α : I) (K : Y.boundedDerivedCoh.FullSubcategory), t.le 0 K → t.le 0 ((σ α).obj K)

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [((Modules.pullback f).mapHomologicalComplex
  (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasLeftDerivedFunctor
  (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))]

/-- The derived pull-back `Lf^* : D(Y) ⥤ D(X)`, the total left derived functor of `f^*` on
complexes (pull-backs are derived, BM §0.1). For `s : S ⟶ Z`, `π : Y ⟶ Z` and a complex `E` on
`Y`, `E_S` is `(Limits.pullback.snd s π).derivedPullback.obj E` on `g̃_S = Limits.pullback s π`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §0.1, unnumbered.
Catalogue: rt-not-base-change-notation-g-s-n-s-e-s-e-s. -/
noncomputable def Hom.derivedPullback :
    DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  ((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q).totalLeftDerived DerivedCategory.Q
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))

end Pullback

variable {Y S : Scheme.{u}} (f : Y ⟶ S) [((Modules.pushforward f).mapHomologicalComplex
  (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
  (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))]

/-- The derived direct image `Rf_* : D(Y) ⥤ D(S)`, the total right derived functor of `f_*`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.4.1, unnumbered.
Catalogue: rt-def-exotic-t-structure. -/
noncomputable def Hom.derivedPushforward :
    DerivedCategory Y.Modules ⥤ DerivedCategory S.Modules :=
  ((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q).totalRightDerived DerivedCategory.Q
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))

/-- A t-structure `t` on `D^b(Coh(S̃))` (a Mathlib `TStructure` on the triangulated full
subcategory `Y.boundedDerivedCoh`) is exotic if it is braid positive and `Rf_*` to `S` is t-exact
for it and the standard t-structure on `D(S)`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.4.1, unnumbered.
Catalogue: rt-def-exotic-t-structure. -/
def IsExoticTStructure [IsLocallyNoetherian Y] [Y.boundedDerivedCoh.IsTriangulated] {I : Type*}
    (σ : I → Y.boundedDerivedCoh.FullSubcategory ⥤ Y.boundedDerivedCoh.FullSubcategory)
    (t : Triangulated.TStructure Y.boundedDerivedCoh.FullSubcategory) : Prop :=
  IsBraidPositive σ t ∧ (∀ K, t.le 0 K → (f.derivedPushforward.obj K.obj).IsLE 0) ∧
    ∀ K, t.ge 0 K → (f.derivedPushforward.obj K.obj).IsGE 0

namespace Modules

variable {X : Scheme.{u}} (E : X.Modules)

/-- `Hom(E, -)` applied to complexes, valued in left `End(E)ᵐᵒᵖ`-modules, then
localised.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.4.2, unnumbered.
Catalogue: rt-def-tilting-generator. -/
noncomputable abbrev homComplex :
    CochainComplex X.Modules ℤ ⥤ DerivedCategory (ModuleCat.{u} (End E)ᵐᵒᵖ) :=
  (preadditiveCoyonedaObj E).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

variable [(homComplex E).HasRightDerivedFunctor
  (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))]

/-- `RHom(E, -) : D(X) ⥤ D(End(E)ᵐᵒᵖ)`, the total right derived functor of `Hom(E, -)`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.4.2, unnumbered.
Catalogue: rt-def-tilting-generator. -/
noncomputable def rHom :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} (End E)ᵐᵒᵖ) :=
  (homComplex E).totalRightDerived DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))

/-- A coherent sheaf `E` is a tilting generator of `D^b(Coh(X))` (the affine-base case of a
relative tilting generator) if `RHom(E, -)` restricts to an equivalence
`D^b(Coh(X)) ≃ D^b(Coh(End(E)ᵐᵒᵖ))`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.4.2, unnumbered.
Catalogue: rt-def-tilting-generator. -/
structure IsTiltingGenerator [IsLocallyNoetherian X] : Prop where
  coherent : X.coherent E
  mapsTo : ∀ K, X.boundedDerivedCoh K → ModuleCat.boundedCoherent _ ((rHom E).obj K)
  full : (X.boundedDerivedCoh.ι ⋙ rHom E).Full
  faithful : (X.boundedDerivedCoh.ι ⋙ rHom E).Faithful
  essSurj : ∀ M, ModuleCat.boundedCoherent _ M →
    ∃ K, X.boundedDerivedCoh K ∧ Nonempty ((rHom E).obj K ≅ M)

/-- The `E` t-structure `T_E`, lower halves: `F ∈ D^b(Coh(X))` with `H^i RHom(E, F) = 0`, `i > n`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.4.2, unnumbered.
Catalogue: rt-def-e-t-structure-t-e-locally-free-t-structures. -/
def tiltingLE [IsLocallyNoetherian X] (n : ℤ) : ObjectProperty (DerivedCategory X.Modules) :=
  fun K => X.boundedDerivedCoh K ∧ ((rHom E).obj K).IsLE n

/-- The `E` t-structure `T_E`, upper halves: `F ∈ D^b(Coh(X))` with `H^i RHom(E, F) = 0`, `i < n`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.4.2, unnumbered.
Catalogue: rt-def-e-t-structure-t-e-locally-free-t-structures. -/
def tiltingGE [IsLocallyNoetherian X] (n : ℤ) : ObjectProperty (DerivedCategory X.Modules) :=
  fun K => X.boundedDerivedCoh K ∧ ((rHom E).obj K).IsGE n

/-- A tilting generator `E` of `D^b(Coh(g̃_S))` is exotic if `T_E` is braid positive for the
action `σ` of the generators `s̃_α`: each `σ α` maps `T_E^{≤0}` into itself.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §2.5, unnumbered.
Catalogue: rt-def-exotic-tilting-generator. -/
def IsExoticTiltingGenerator [IsLocallyNoetherian X] {I : Type*}
    (σ : I → DerivedCategory X.Modules ⥤ DerivedCategory X.Modules) : Prop :=
  E.IsTiltingGenerator ∧
    ∀ (α : I) (K : DerivedCategory X.Modules), E.tiltingLE 0 K → E.tiltingLE 0 ((σ α).obj K)

/-- The noncommutative Springer resolution `A⁰ = End(E|_Ñ)ᵐᵒᵖ` (for `i : Ñ ⟶ g̃`
and `E` the exotic tilting bundle; `A = (End E)ᵐᵒᵖ` is the noncommutative Grothendieck
resolution), the opposite ring as in both sources, so that `D^b(Coh(Ñ)) ≃ D^b(mod^fg A⁰)`
(`rHom` lands in left `(End E)ᵐᵒᵖ`-modules); an `𝒪(Ñ) = 𝒪(N)`-algebra through
`Modules.algebraEnd` and `MulOpposite.instAlgebra`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.5.3, unnumbered.
See more: Bezrukavnikov, *Two geometric realizations of affine Hecke algebras*, §11.2, unnumbered.
Catalogue: rt-def-noncommutative-springer-resolution. -/
abbrev noncommutativeSpringerResolution {Z : Scheme.{u}} (i : Z ⟶ X) : Type u :=
  (End ((Scheme.Modules.pullback i).obj E))ᵐᵒᵖ

/-- Multiplication by global functions, `Γ(X, ⊤) → End(M)`: `r` acts on the sections `Γ(M, U)`
by its restriction `r|_U`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.5.3, unnumbered.
Catalogue: rt-def-noncommutative-springer-resolution. -/
noncomputable def globalSMul (M : X.Modules) : Γ(X, ⊤) →+* End M where
  toFun r := ⟨PresheafOfModules.homMk (M₁ := M.val) (M₂ := M.val)
    (show M.presheaf ⟶ M.presheaf from
    { app U := M.smul (X.presheaf.map (homOfLE le_top).op r)
      naturality U V i := by
        change M.presheaf.map i.unop.op ≫ M.smul (U := V.unop) _ =
          M.smul (U := U.unop) _ ≫ M.presheaf.map i.unop.op
        rw [map_comp_smul, ← CategoryTheory.comp_apply, ← Functor.map_comp]
        rfl })
    (fun U s x => smul_comm (M := Γ(X, U.unop)) (N := Γ(X, U.unop)) (α := Γ(M, U.unop))
      (X.presheaf.map (homOfLE le_top).op r) s x)⟩
  map_one' := Modules.hom_ext _ _ fun U => by
    ext x
    change (X.presheaf.map (homOfLE le_top).op 1 : Γ(X, U)) • x = x
    rw [map_one, one_smul]
  map_mul' r s := Modules.hom_ext _ _ fun U => by
    ext x
    change (X.presheaf.map (homOfLE le_top).op (r * s) : Γ(X, U)) • x =
      (X.presheaf.map (homOfLE le_top).op r : Γ(X, U)) •
        (X.presheaf.map (homOfLE le_top).op s : Γ(X, U)) • x
    rw [map_mul, mul_smul]
  map_zero' := Modules.hom_ext _ _ fun U => by
    ext x
    change (X.presheaf.map (homOfLE le_top).op 0 : Γ(X, U)) • x = 0
    rw [map_zero, zero_smul]
  map_add' r s := Modules.hom_ext _ _ fun U => by
    ext x
    change (X.presheaf.map (homOfLE le_top).op (r + s) : Γ(X, U)) • x =
      (X.presheaf.map (homOfLE le_top).op r : Γ(X, U)) • x +
        (X.presheaf.map (homOfLE le_top).op s : Γ(X, U)) • x
    rw [map_add, add_smul]

/-- `End(M)` is a `Γ(X, ⊤)`-algebra through `globalSMul` (morphisms of `𝒪_X`-modules commute
with global functions). For `M = E|_Ñ` it gives (through `MulOpposite`) the `𝒪(N)`-algebra
structure of `A⁰ = End(E|_Ñ)ᵐᵒᵖ`, since `Γ(Ñ, 𝒪) = 𝒪(N)`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.5.3, unnumbered.
Catalogue: rt-def-noncommutative-springer-resolution. -/
noncomputable instance algebraEnd (M : X.Modules) : Algebra Γ(X, ⊤) (End M) :=
  (globalSMul M).toAlgebra' fun r φ => Modules.hom_ext _ _ fun U => by
    ext x
    change (X.presheaf.map (homOfLE le_top).op r : Γ(X, U)) • φ.app U x =
      φ.app U ((X.presheaf.map (homOfLE le_top).op r : Γ(X, U)) • x)
    exact (Hom.app_smul _ _ _).symm

end Modules

/-- A pair of halves on `D^b(Coh(X))` is a locally free t-structure if it is `T_E` for a tilting
generator `E` that is a vector bundle (coherent and locally free).
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §1.4.2, unnumbered.
Catalogue: rt-def-e-t-structure-t-e-locally-free-t-structures. -/
def IsLocallyFreeTStructure (X : Scheme.{u}) [IsLocallyNoetherian X]
    (le ge : ℤ → ObjectProperty (DerivedCategory X.Modules)) : Prop :=
  ∃ (E : X.Modules) (_ : (Modules.homComplex E).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))),
    E.IsTiltingGenerator ∧ SheafOfModules.IsLocallyFree E ∧ E.tiltingLE = le ∧
      E.tiltingGE = ge

end AlgebraicGeometry.Scheme
