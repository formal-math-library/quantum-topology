import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory

section Preadditive

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Preadditive C]
  [Preadditive D]

/-- The degrading map `⊕_{n ∈ ℤ} Hom(X, Y{n}) → Hom(F X, F Y)` of an additive functor
`F : C ⥤ D` for a twist `τ` of `C` (`{n} = τ.F n`) with isomorphisms `ζ_n : F ∘ {n} ≅ F`: the
additive map sending `f : X ⟶ Y{n}` in the `n`-th summand to `F f ≫ ζ_n : F X ⟶ F (Y{n}) ≅ F Y`.
See more: amrw-koszul-tilting, §1.5, unnumbered (prose); AR4, §1.2, unnumbered (definition).
Catalogue: rt-con-ar4-functor-relating-rep0-coherent-sheaves-springer-resoluti. -/
def Functor.degradingMap (F : C ⥤ D) [F.Additive] (τ : ShiftMkCore C ℤ)
    (ζ : ∀ n : ℤ, τ.F n ⋙ F ≅ F) (X Y : C) :
    (DirectSum ℤ fun n => X ⟶ (τ.F n).obj Y) →+ (F.obj X ⟶ F.obj Y) :=
  DirectSum.toAddMonoid fun n : ℤ =>
    (Preadditive.rightComp (F.obj X) ((ζ n).hom.app Y)).comp
      (F.mapAddHom (X := X) (Y := (τ.F n).obj Y))

variable (C D) in
/-- A degrading functor `F : C ⥤ D` for a twist `τ` of `C` (`{n} = τ.F n`, an explicit datum,
not the instance `HasShift C ℤ`): an additive functor with isomorphisms `ζ_n : F ∘ {n} ≅ F`
(`ζ_0` induced by `{0} ≅ 𝟭`, `ζ_{a+b}` the composite of `ζ_b` and `ζ_a`) such that for all
`X Y : C` the map `⊕_{n ∈ ℤ} Hom(X, Y{n}) → Hom(F X, F Y)`, `f ↦ F f ≫ ζ_n`, is bijective.
The Achar–Riche functor `D^b Coh^{G×𝔾ₘ}(Ñ) ⥤ D^b Rep₀(G)` (the analogue of the ABG functor) is
a degrading functor for `{1} = ⟨1⟩[1]`, the `𝔾ₘ`-twist composed with the cohomological shift
(AR4, Theorem 1.1, with the equivalence of Theorem 1.2), with `C = D^b Coh^{G×𝔾ₘ}(Ñ)` and
`D = D^b Rep₀(G)`. AR4's generation condition (§1.2 (i)) is a triangulated notion; it is the field
`generates` of the refinement `TriangulatedDegradingFunctor`.
See more: amrw-koszul-tilting, §1.5, unnumbered (prose); AR4, §1.2, unnumbered (definition).
Catalogue: rt-con-ar4-functor-relating-rep0-coherent-sheaves-springer-resoluti. -/
structure DegradingFunctor (τ : ShiftMkCore C ℤ) where
  /-- The functor `F : C ⥤ D`. -/
  functor : C ⥤ D
  /-- `F` is additive. -/
  [additive : functor.Additive]
  /-- The isomorphisms `ζ_n : F ∘ {n} ≅ F`. -/
  commShiftIso (n : ℤ) : τ.F n ⋙ functor ≅ functor
  /-- `ζ_0` is `F` applied to `{0} ≅ 𝟭`. -/
  commShiftIso_zero (X : C) :
    (commShiftIso 0).hom.app X = functor.map (τ.zero.hom.app X)
  /-- `ζ_{a+b} = ζ_a ∘ ζ_b ∘ F({a+b} ≅ {b}{a})`. -/
  commShiftIso_add (a b : ℤ) (X : C) :
    (commShiftIso (a + b)).hom.app X = functor.map ((τ.add a b).hom.app X) ≫
      (commShiftIso b).hom.app ((τ.F a).obj X) ≫ (commShiftIso a).hom.app X
  /-- `⊕_n Hom(X, Y{n}) → Hom(F X, F Y)`, `f ↦ F f ≫ ζ_n`, is bijective. -/
  bijective (X Y : C) : Function.Bijective (functor.degradingMap τ commShiftIso X Y)

attribute [instance] DegradingFunctor.additive

variable (C D) in
/-- A triangulated degrading functor: `C` and `D` pretriangulated (with their cohomological
shifts `[1]`, the instances `HasShift C ℤ` and `HasShift D ℤ`), a twist `τ` of `C` whose every
`τ.F n` commutes with `[1]`, and a degrading functor `F` for `τ` which commutes with `[1]`, is
triangulated, whose `ζ_n : F ∘ {n} ≅ F` are compatible with `[1]`, and whose image generates `D`
as a triangulated category (AR4, §1.2 (i)): every isomorphism-closed triangulated subcategory of
`D` (`ObjectProperty.IsTriangulated`) containing the essential image of `F` is all of `D`. This is
the triangulated reading of ⸢generates⸣, not the thick one
(`ObjectProperty.IsClassicalTriangulatedGenerator`, which also closes under direct summands). Then
`⊕_n Hom(X, (Y[m]){n}) ≅ Hom(F X, (F Y)[m])` for every `m`. The Achar–Riche functor
`D^b Coh^{G×𝔾ₘ}(Ñ) ⥤ D^b Rep₀(G)` is one, for `{1} = ⟨1⟩[1]` (AR4, Theorem 1.1).
See more: amrw-koszul-tilting, §1.5, unnumbered (prose); AR4, §1.2, unnumbered (definition).
Catalogue: rt-con-ar4-functor-relating-rep0-coherent-sheaves-springer-resoluti. -/
structure TriangulatedDegradingFunctor [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
    (τ : ShiftMkCore C ℤ) extends DegradingFunctor C D τ where
  /-- Each twist `{n}` commutes with `[1]`. -/
  [twistCommShift (n : ℤ) : (τ.F n).CommShift ℤ]
  /-- `F` commutes with `[1]`. -/
  [commShift : functor.CommShift ℤ]
  /-- `F` is triangulated. -/
  [isTriangulated : functor.IsTriangulated]
  /-- `ζ_n : F ∘ {n} ≅ F` is compatible with `[1]`. -/
  commShiftIso_commShift (n : ℤ) : NatTrans.CommShift (commShiftIso n).hom ℤ
  /-- The image of `F` generates `D` as a triangulated category: every isomorphism-closed
  triangulated subcategory containing the essential image of `F` is all of `D`. -/
  generates (P : ObjectProperty D) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    functor.essImage ≤ P → P = ⊤

attribute [instance] TriangulatedDegradingFunctor.commShift
  TriangulatedDegradingFunctor.isTriangulated

end Preadditive

section Abelian

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [Abelian C] [Abelian D]
  [HasExt.{w} C] [HasExt.{w} D]

variable (C D) in
/-- A grading on the abelian category `D` by the abelian category `C` (AR4's ⸢grading⸣, the
⸢graded version⸣ of AMRW): a degrading functor `F : C ⥤ D` for a twist `τ` of `C`
(`{n} = τ.F n`, `ζ_n : F ∘ {n} ≅ F`) which is exact (it preserves finite limits and finite
colimits), whose essential image contains every simple object of `D`, and such that for all
`X Y : C` and every `k` the map `⊕_{n ∈ ℤ} Ext^k_C(X, Y{n}) → Ext^k_D(F X, F Y)`,
`e ↦ F(e) · ζ_n` (Mathlib's `Functor.mapExtAddHom` followed by composition with `Ext.mk₀ ζ_n`),
is bijective; the case `k = 0` is the degrading bijection on `Hom`. The `Ext` groups are those of
a choice `HasExt.{w}` on `C` and `D`. AR4 also asks every object of `D` to have finite length;
that condition on `D` alone is not a field. The functor `Q : Perv^mix_(Iw)(Gr, k) ⥤ Rep₀(G)` of
Achar–Riche (with Rider and Mautner) is one, with `C = Perv^mix_(Iw)(Gr, k)`, `{1} = ⟨1⟩` its
Tate twist and `D = Rep₀(G)` (AR4, Theorem 11.7 = Theorem 1.5).
See more: AR4, Definition 11.5 (grading; mention achar-riche-loop-grassmannian-springer-def-grading).
See more: AR4, Theorem 11.7 = Theorem 1.5 (mention achar-riche-loop-grassmannian-springer-thm-11.7).
See more: amrw-koszul-tilting, §1.5, unnumbered (prose).
Catalogue: rt-con-functor-realizing-pervmix-graded-version-rep0. -/
structure GradedVersion (τ : ShiftMkCore C ℤ) extends DegradingFunctor C D τ where
  /-- `F` is left exact. -/
  [preservesFiniteLimits : PreservesFiniteLimits functor]
  /-- `F` is right exact. -/
  [preservesFiniteColimits : PreservesFiniteColimits functor]
  /-- The essential image of `F` contains every simple object of `D`. -/
  essImage_simple : ∀ S : D, Simple S → functor.essImage S
  /-- `⊕_n Ext^k(X, Y{n}) → Ext^k(F X, F Y)`, `e ↦ F(e) · ζ_n`, is bijective for every `k`. -/
  mapExt_bijective (X Y : C) (k : ℕ) : Function.Bijective
    (DirectSum.toAddMonoid fun n : ℤ =>
      ((Abelian.Ext.mk₀ ((commShiftIso n).hom.app Y)).postcomp (functor.obj X)
        (add_zero k)).comp (functor.mapExtAddHom X ((τ.F n).obj Y) k))

attribute [instance] GradedVersion.preservesFiniteLimits GradedVersion.preservesFiniteColimits

end Abelian

end CategoryTheory
