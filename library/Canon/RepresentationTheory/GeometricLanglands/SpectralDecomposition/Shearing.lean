import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.RingTheory.Bialgebra.RepresentationCategory
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

universe w u v u' v' x

noncomputable section

open CategoryTheory Limits MonoidalCategory

open scoped TensorProduct

namespace Rep

variable (k : Type u) [Field k] (M : Type v) [Group M]

/-- The representations of `M` on which a subgroup `Z` acts through the character `χ`.
See more: glc-iii-parabolic-induction, §D.1.1, unnumbered.
Catalogue: rt-con-shearing-automorphism-rep. -/
def HasCentralCharacter (Z : Subgroup M) (χ : Z →* kˣ) : ObjectProperty (Rep.{w} k M) :=
  fun V => ∀ z : Z, V.ρ z = (χ z : k) • LinearMap.id

/-- A cocharacter `γ : 𝔾_m → Z` of a central subgroup `Z` of `M` (for shearing, `γ = 2ρ̌_P`),
with a character lattice `X` of `Z` (for `Rep(M̌)`, `X = X^*(Z_{M̌})`) and the integer pairing
`⟨γ, χ⟩` of `γ` with the characters `χ ∈ X`: `χ(γ(t)) = t ^ ⟨γ, χ⟩` for `χ ∈ X` only.
See more: glc-iii-parabolic-induction, §D.1.1, unnumbered.
Catalogue: rt-con-shearing-automorphism-rep. -/
structure CentralCocharacter (X : Type x) [AddCommGroup X] where
  /-- The central subgroup `Z_{M̌}`. -/
  central : Subgroup M
  /-- `Z_{M̌}` is central in `M`. -/
  le_center : central ≤ Subgroup.center M
  /-- The cocharacter `𝔾_m → Z_{M̌}`. -/
  cochar : kˣ →* central
  /-- The character lattice `X → Hom(Z_{M̌}, 𝔾_m)`, `χ ↦ χ` (written additively). -/
  toChar : X →+ Additive (central →* kˣ)
  /-- The pairing `χ ↦ ⟨γ, χ⟩` on the character lattice. -/
  pairing : X →+ ℤ
  /-- `χ(γ(t)) = t ^ ⟨γ, χ⟩` for every `χ ∈ X` and `t ∈ kˣ`. -/
  pairing_spec (χ : X) (t : kˣ) : (toChar χ).toMul (cochar t) = t ^ pairing χ

/-- `Rep(M̌)` at chain level, split by central character: a complex of representations with
central character `χ` for each `χ` in the character lattice `X`.
See more: glc-iii-parabolic-induction, §D.1.1, unnumbered.
Catalogue: rt-con-shearing-automorphism-rep. -/
abbrev CentralDecomposition {X : Type x} [AddCommGroup X] (γ : CentralCocharacter k M X) :
    Type _ :=
  ∀ χ : X, CochainComplex (HasCentralCharacter k M γ.central (γ.toChar χ).toMul :
    ObjectProperty (Rep.{w} k M)).FullSubcategory ℤ

/-- The shearing automorphism `Shear_M̌`: an object with central character `λ` goes to
`V[⟨2ρ̌_P, λ⟩]`.
See more: glc-iii-parabolic-induction, §D.1.1, unnumbered.
Catalogue: rt-con-shearing-automorphism-rep. -/
def shear {X : Type x} [AddCommGroup X] (γ : CentralCocharacter k M X) :
    CentralDecomposition.{w} k M γ ≌ CentralDecomposition.{w} k M γ :=
  Equivalence.pi fun χ => shiftEquiv _ (γ.pairing χ)

end Rep

namespace CochainComplex

section Unit

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]
  [∀ X₂ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]

/-- `k[a]`: one copy of the unit `k = 𝟙_ C` placed in degree `-a`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.5.5, unnumbered.
Catalogue: rt-con-shift-complex-k-m-monoidal-identifications. -/
abbrev unitShift (a : ℤ) : CochainComplex C ℤ :=
  (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ))⟦a⟧

/-- The shift `M[a] = k[a] ⊗ M` of a complex, for the tensor product of complexes.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.5.5, unnumbered.
Catalogue: rt-con-shift-complex-k-m-monoidal-identifications. -/
abbrev tensorShift (a : ℤ) (M : CochainComplex C ℤ) : CochainComplex C ℤ :=
  mapBifunctor (unitShift C a) M (curriedTensor C)

/-- `k[a] ⊗ M ≅ M⟦a⟧`: the shift of the source is Mathlib's, differential times `(-1)^a`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.5.5, unnumbered.
Catalogue: rt-con-shift-complex-k-m-monoidal-identifications. -/
def tensorShiftIso (a : ℤ) (M : CochainComplex C ℤ) : tensorShift C a M ≅ M⟦a⟧ :=
  mapBifunctorShift₁Iso (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) M
      (curriedTensor C) a ≪≫
    (CategoryTheory.shiftFunctor (CochainComplex C ℤ) a).mapIso (HomologicalComplex.leftUnitor M)

end Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]

/-- `M[a] ⊗ N[b] ≅ (M ⊗ N)[a + b]`: first `k[a]` is pulled out, then `k[b]` is moved past `M`,
with the Koszul sign `(-1)^{b p}` on `M^p ⊗ N^q`; the two orders differ by `(-1)^{ab}`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.5.5, unnumbered.
Catalogue: rt-con-shift-complex-k-m-monoidal-identifications. -/
def shiftTensorShiftIso (a b : ℤ) (M N : CochainComplex C ℤ)
    [HasMapBifunctor M N (curriedTensor C)] :
    mapBifunctor (M⟦a⟧) (N⟦b⟧) (curriedTensor C) ≅ (mapBifunctor M N (curriedTensor C))⟦a + b⟧ :=
  mapBifunctorShift₁Iso M (N⟦b⟧) (curriedTensor C) a ≪≫
    (CategoryTheory.shiftFunctor (CochainComplex C ℤ) a).mapIso
      (mapBifunctorShift₂Iso M N (curriedTensor C) b) ≪≫
    (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) b a (a + b) (add_comm b a)).symm.app
      (mapBifunctor M N (curriedTensor C))

/-- `Hom(M, N)^m ≅ Hom(M[a], N[b])^n` for `m + a = n + b`, i.e. `Hom(M[a], N[b]) ≅ Hom(M, N)[b - a]`
on Hom complexes, with the signs of Mathlib's `Cochain.leftShift` and `Cochain.rightShift`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.5.5, unnumbered.
Catalogue: rt-con-shift-complex-k-m-monoidal-identifications. -/
def HomComplex.Cochain.shiftHomAddEquiv {D : Type u} [Category.{v} D] [Preadditive D]
    (M N : CochainComplex D ℤ) (a b m n : ℤ) (h : m + a = n + b) :
    HomComplex.Cochain M N m ≃+ HomComplex.Cochain (M⟦a⟧) (N⟦b⟧) n :=
  (HomComplex.Cochain.leftShiftAddEquiv M N m a (m + a) rfl).trans
    (HomComplex.Cochain.rightShiftAddEquiv (M⟦a⟧) N (m + a) b n h.symm)

end CochainComplex

namespace GeometricLanglands

open AlgebraicGeometry

/-- `z_λ`-mod: modules over `z_λ = Fun(Op^λ)`, the functions on the affine space of opers
`Op^λ_{^LG}`, equivalently `QCoh(Op^λ_{^LG})`.
See more: frenkel-langlands-loop-groups, §10.3.8, prose.
Catalogue: rt-def-category-z-modules. -/
abbrev OperModuleCat (Op : Scheme.{u}) [IsAffine Op] : Type (u + 1) :=
  ModuleCat.{u} Γ(Op, ⊤)

end GeometricLanglands

namespace ComplementaryLemmas

/-- The structure sheaf of the affine group scheme `H = Spec A`: the algebra `A`, as a module over
itself. -/
def structureSheaf (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A] :
    BialgebraRep k A where
  carrier := A
  ρ := Algebra.lmul k A

end ComplementaryLemmas

section WeakAction

open MonoidalLeftAction Pretriangulated

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {C : Type u'} [Category.{v'} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (k A C) in
/-- A weak action of the affine group scheme `H = Spec A` on a triangulated category `C`: the
quasi-coherent sheaves on `H` act on `C`, and convolution of sheaves acts as composition. A sheaf
is an `A`-module, and the convolution `F ⋆ G` is the tensor product over `k`, on which `A` acts
through its comultiplication; the unit is the skyscraper `k` at the unit of `H`.

The action respects colimits in both variables: it preserves direct sums, takes triangles in `C` to
triangles and short exact sequences of sheaves to triangles; and since `O_H` generates the sheaves
on `H`, every `X` is built from `O_H ⋆ X`. -/
structure AlgebraicGeometry.AffineGroupScheme.WeakActionFunctor where
  /-- The action `F ⋆ X`, associative and unital up to coherent isomorphism. -/
  [action : MonoidalLeftAction (BialgebraRep k A) C]
  /-- `F ⋆ −` is a triangulated functor. -/
  isTriangulated (F : BialgebraRep k A) :
    ∃ _ : (actionLeft C F).CommShift ℤ, (actionLeft C F).IsTriangulated
  preservesCoproducts_left (F : BialgebraRep k A) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (actionLeft C F)
  preservesCoproducts_right (X : C) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (actionRight (BialgebraRep k A) X)
  /-- A short exact sequence `0 → F → G → G' → 0` gives a triangle `F ⋆ X → G ⋆ X → G' ⋆ X`. -/
  exists_distinguished {F G G' : BialgebraRep k A} (i : F ⟶ G) (p : G ⟶ G')
    (hi : Function.Injective i.toLinearMap) (hip : Function.Exact i.toLinearMap p.toLinearMap)
    (hp : Function.Surjective p.toLinearMap) (X : C) :
    ∃ δ : G' ⊙ₗ X ⟶ (F ⊙ₗ X)⟦(1 : ℤ)⟧,
      Triangle.mk (i ⊵ₗ X) (p ⊵ₗ X) δ ∈ distinguishedTriangles
  /-- `X` lies in the localizing subcategory generated by `O_H ⋆ X`. -/
  localizingClosure (X : C) : ObjectProperty.localizingClosure.{u}
    (.singleton (ComplementaryLemmas.structureSheaf k A ⊙ₗ X)) X

/-- Averaging over `H`, followed by forgetting the equivariance: the functor `O_H ⋆ −`. -/
def ComplementaryLemmas.averaging (α : AlgebraicGeometry.AffineGroupScheme.WeakActionFunctor k A C) :
    C ⥤ C :=
  letI := α.action
  actionLeft C (structureSheaf k A)

/-- A t-structure is compatible with a weak action if averaging is t-exact.
See more: raskin-w-algebras-whittaker, §B.3, unnumbered.
Catalogue: rt-def-t-structure-compatible-weak-group-action. -/
def AlgebraicGeometry.AffineGroupScheme.WeakActionFunctor.IsCompatible
    (α : AlgebraicGeometry.AffineGroupScheme.WeakActionFunctor k A C)
    (t : Triangulated.TStructure C) : Prop :=
  ∀ (X : C) (n : ℤ), (t.IsLE X n → t.IsLE ((ComplementaryLemmas.averaging α).obj X) n) ∧
    (t.IsGE X n → t.IsGE ((ComplementaryLemmas.averaging α).obj X) n)

end WeakAction
