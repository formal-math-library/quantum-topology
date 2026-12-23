import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.SatakeTheory.ClosedCohomology.RestrictionAdjoint

/-!
# Cohomology of a closed subset and its cup product

Let `i : Z → X` be the inclusion of a closed subset of a smooth proper variety over a field of
characteristic zero. The holonomic complexes on `X` that vanish off `Z` take the place of the
complexes on `Z`, and their inclusion among all holonomic complexes that of `i_*`. Its left adjoint
`i^*` sends the structure sheaf to the constant sheaf on `Z`. The cohomology of `Z` consists of the
maps from the constant sheaf to its own shifts, and the cup product is composition.

## Main definitions

* `SatakeTheory.constantComplex`: the constant sheaf on `Z`.
* `SatakeTheory.closedCohomology`: `H^a(Z)`.
* `SatakeTheory.closedCup`: the cup product with a class of `Z`.
* `SatakeTheory.IsCupProduct`: an element of `H^{e+a}(X, M)` is the cup product of two given ones.
* `SatakeTheory.IsRestriction`: a class is the restriction of another along a closed immersion.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The complexes on a closed subset `Z` of `X`: the holonomic complexes on `X` that vanish off
`Z`. -/
def complexesOn (Z : Closeds X.left) : ObjectProperty (holonomicComplexes X).FullSubcategory :=
  (supportOutside Z.compl (differentialOperatorSheaf X)).inverseImage (holonomicComplexes X).ι

variable [CharZero k] [Smooth X.hom]

/-- The structure sheaf of `X`, the constant sheaf on `X`, as a holonomic complex. -/
def structureComplex : (holonomicComplexes X).FullSubcategory :=
  ⟨(singleFunctor _ 0).obj (structureModule X), holonomicComplexes_structureModule X⟩

variable [IsProper X.hom]

/-- The inclusion `i_*` of the complexes on `Z` has a left adjoint, the restriction `i^*`. -/
instance (Z : Closeds X.left) : (complexesOn X Z).ι.IsRightAdjoint :=
  isRightAdjoint_supportOutside_holonomic X _

variable {Z : Set X.left} (hZ : IsClosed Z)

/-- The constant sheaf on a closed subset `Z`, the restriction `i^*` of the structure sheaf. -/
def constantComplex : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  ((complexesOn X ⟨Z, hZ⟩).ι.leftAdjoint.obj (structureComplex X)).obj.obj

/-- The restriction of the structure sheaf to the constant sheaf on `Z`, the unit of the
adjunction. -/
def toConstantComplex : (singleFunctor _ 0).obj (structureModule X) ⟶ constantComplex X hZ :=
  ((Adjunction.ofIsRightAdjoint (complexesOn X ⟨Z, hZ⟩).ι).unit.app (structureComplex X)).hom

/-- The cohomology `H^a(Z) = Hom(k_Z, k_Z[a])` of a closed subset `Z` of a smooth proper `X`: the
vector space over `k` of the maps of degree `a` from the constant sheaf `k_Z` to itself.

See more: decataldo-migliorini-decomposition p.89-90 ; standard (Stacks Project, Tag 0D5Y)
Convention: `X` is smooth and proper over a field `k` of characteristic zero and holonomic D-modules on `X` take the place of constructible sheaves, so this is de Rham cohomology, with coefficients in `k`. -/
def closedCohomology (a : ℕ) : ModuleCat.{u + 1} k :=
  ModuleCat.of k (ShiftedHom (constantComplex X hZ) (constantComplex X hZ) (a : ℤ))

variable {X hZ}

/-- The cup product of a class `x` of degree `a` on `Z` with a class `g` of degree `b` on `Z` with
coefficients in a complex `M`, a map of degree `b` from the constant sheaf to `M`: their
composite. For the constant sheaf as `M` this is the product of the cohomology of `Z`.

See more: decataldo-migliorini-decomposition p.90 ; standard (cup product by H^*(Z) on the cohomology of a sheaf, through the Yoneda product)
Convention: the class acts from the left with no Koszul sign, as in `pointPushforwardCup`. -/
def closedCup {a : ℕ} (x : closedCohomology X hZ a)
    {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))} {b : ℤ}
    (g : ShiftedHom (constantComplex X hZ) M b) (c : ℤ) (h : b + a = c) :
    ShiftedHom (constantComplex X hZ) M c :=
  ShiftedHom.comp (C := DerivedCategory _) x g h

/-- The class on the components of dimension `n` of `X` given by a class `g` on `Z`: the composite
of `g` with the restriction of the structure sheaf. -/
def ambientClass (n : ℕ) {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {i : ℤ}
    (g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) i) :
    IntExt (structureModuleOfDim X n) M i :=
  fun m => Ext.homEquiv.symm (m.2.symm ▸
    (singleFunctor _ 0).map (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) ≫
      toConstantComplex X hZ ≫ g)

/-- An element `h'` of `H^{e+a}(X, M)` is the cup product of `h` in `H^e(X, M)` with the class `x`
of degree `a` on the closed subset `Z`: on the components of each dimension `h` comes from a class
on `Z` with coefficients in `M`, and `h'` from the cup product of `x` with every such class. For a
holonomic `M` supported on `Z` each `h` has exactly one cup product.

See more: decataldo-migliorini-decomposition p.90 ; standard (cup product by H^*(Z) on the cohomology of a sheaf supported on Z)
Convention: stated for every module; for those not supported on `Z` some `h` have no cup product. -/
def IsCupProduct {a : ℕ} (x : closedCohomology X hZ a) {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (h : (pointPushforward X e).obj M)
    (h' : (pointPushforward X (e + a)).obj M) : Prop :=
  ∀ n : ℕ, (∃ g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) ((n : ℤ) + e),
      ambientClass n g = h n) ∧
    ∀ g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) ((n : ℤ) + e),
      ambientClass n g = h n → ambientClass n (closedCup x g _ (add_assoc _ _ _)) = h' n

/-- A class `y` on a closed subset `W` of `Y` is the restriction of a class `x` on a closed subset
`Z` of `X` along a closed immersion `i` of codimension `d` with `i(W) ⊆ Z`: the restriction `r` of
the constant sheaf on `Z` to that on `W` carries `x` to `y`. There is exactly one such `r`, the map
that extends the fundamental class `γ` of the immersion, by which the constant sheaf of `X` is
restricted to `Y`. -/
def IsRestriction {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [IsProper Y.hom] {i : Y ⟶ X}
    [PreservesFiniteLimits (pushforwardDModule i)] [PreservesFiniteColimits (pushforwardDModule i)]
    {W : Set Y.left} {hW : IsClosed W} {d : ℕ}
    (γ : Ext (structureModule X) ((pushforwardDModule i).obj (structureModule Y)) d) {a : ℕ}
    (x : closedCohomology X hZ a) (y : closedCohomology Y hW a) : Prop :=
  ∀ r : ShiftedHom (constantComplex X hZ)
      ((pushforwardDModule i).mapDerivedCategory.obj (constantComplex Y hW)) (d : ℤ),
    toConstantComplex X hZ ≫ r = γ.hom ≫
        (((pushforwardDModule i).mapDerivedCategorySingleFunctor 0).inv.app _ ≫
          (pushforwardDModule i).mapDerivedCategory.map (toConstantComplex Y hW))⟦(d : ℤ)⟧' →
      ShiftedHom.comp (C := DerivedCategory _) x r rfl =
        r.comp (ShiftedHom.map (C := DerivedCategory _) y (pushforwardDModule i).mapDerivedCategory)
          (add_comm _ _)

namespace IsRestriction

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [IsProper Y.hom] {i : Y ⟶ X}
  [PreservesFiniteLimits (pushforwardDModule i)] [PreservesFiniteColimits (pushforwardDModule i)]
  {W : Set Y.left} {hW : IsClosed W} {d : ℕ}
  {γ : Ext (structureModule X) ((pushforwardDModule i).obj (structureModule Y)) d} {a : ℕ}
  {x x' : closedCohomology X hZ a} {y y' : closedCohomology Y hW a}

/-- The class zero restricts to zero. -/
theorem zero : IsRestriction γ (0 : closedCohomology X hZ a) (0 : closedCohomology Y hW a) :=
  fun _ _ => (ShiftedHom.zero_comp _ _ _ _).trans ((congrArg (fun z => ShiftedHom.comp _ z _)
    (ShiftedHom.map_zero (C := DerivedCategory _) _)).trans (ShiftedHom.comp_zero _ _ _)).symm

/-- Restrictions add. -/
theorem add (h : IsRestriction γ x y) (h' : IsRestriction γ x' y') :
    IsRestriction γ (x + x') (y + y') := fun r hr =>
  (ShiftedHom.add_comp _ _ _ _).trans ((congrArg₂ (· + ·) (h r hr) (h' r hr)).trans
    ((congrArg (fun z => ShiftedHom.comp r z _)
      (ShiftedHom.map_add (C := DerivedCategory _) _ _ _)).trans
        (ShiftedHom.comp_add _ _ _ _)).symm)

/-- Restrictions scale. -/
theorem smul (h : IsRestriction γ x y) (c : k) : IsRestriction γ (c • x) (c • y) := fun r hr =>
  (ShiftedHom.smul_comp _ _ _ _).trans ((congrArg (c • ·) (h r hr)).trans
    ((congrArg (fun z => ShiftedHom.comp r z _)
      (ShiftedHom.map_smul (C := DerivedCategory _) _ _ _)).trans
        (ShiftedHom.comp_smul _ _ _ _)).symm)

end IsRestriction

end SatakeTheory
