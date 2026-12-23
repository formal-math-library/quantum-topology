import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Defs.Filter

open CategoryTheory TensorProduct Topology Opposite

universe u v w u₁ v₁

/-- A *perfect* module: one with a finite resolution by finitely generated projective modules
(equivalently, perfect as an object of `D(R-mod)` placed in degree `0`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (p. 150).
Catalogue: rt-def-reasonable-admissible-discrete-quotients-topological-algebra. -/
inductive ModuleCat.IsPerfect {R : Type u} [Ring R] : ModuleCat.{v} R → Prop
  /-- A finitely generated projective module is perfect. -/
  | of_projective (M : ModuleCat.{v} R) [Module.Projective R M] [Module.Finite R M] : IsPerfect M
  /-- `0 → K → P → M → 0` exact, `P` finitely generated projective, `K` perfect: `M` perfect. -/
  | of_exact {K P M : ModuleCat.{v} R} [Module.Projective R P] [Module.Finite R P] (i : K ⟶ P)
      (f : P ⟶ M) (hi : Function.Injective i.hom) (hf : Function.Surjective f.hom)
      (hex : Function.Exact i.hom f.hom) : IsPerfect K → IsPerfect M

/-- A presentation `𝔷 = lim_{i ∈ ι} Zᵢ`, `Zᵢ = 𝔷 ⧸ Iᵢ`, of the topological commutative ring `𝔷`:
a directed decreasing family of open ideals forming a basis of neighbourhoods of `0`. The ring `𝔷`
need not be complete: the limit of the `Zᵢ` is its completion, which has the same discrete
quotients.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (p. 150).
Catalogue: rt-def-reasonable-admissible-discrete-quotients-topological-algebra. -/
structure ProDiscretePresentation (𝔷 : Type u) [CommRing 𝔷] [TopologicalSpace 𝔷]
    [IsTopologicalRing 𝔷] (ι : Type w) [Preorder ι] where
  /-- The ideal `Iᵢ = ker(𝔷 → Zᵢ)`. -/
  ideal : ι → Ideal 𝔷
  /-- `j ≥ i` gives a transition map `Zⱼ → Zᵢ`. -/
  antitone : Antitone ideal
  /-- The index set is directed. -/
  directed : IsDirected ι (· ≤ ·)
  /-- Each `Zᵢ` is a discrete quotient. -/
  isOpen (i : ι) : IsOpen (ideal i : Set 𝔷)
  /-- The `Iᵢ` form a basis of neighbourhoods of `0`. -/
  exists_subset (U : Set 𝔷) : U ∈ 𝓝 (0 : 𝔷) → ∃ i, (ideal i : Set 𝔷) ⊆ U

/-- The assumption of the source on the presentation `𝔷 = lim Zᵢ`, made for the whole of §23.2: for
`i ≤ j` the kernel `Iᵢ ⧸ Iⱼ` of the transition map `Zⱼ → Zᵢ` is a perfect `Zⱼ`-module.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (p. 150).
Catalogue: rt-def-reasonable-admissible-discrete-quotients-topological-algebra. -/
def ComplementaryLemmas.HasPerfectKernels {𝔷 : Type u} [CommRing 𝔷] [TopologicalSpace 𝔷]
    [IsTopologicalRing 𝔷] {ι : Type w} [Preorder ι] (P : ProDiscretePresentation 𝔷 ι) : Prop :=
  ∀ i j, i ≤ j → (ModuleCat.of (𝔷 ⧸ P.ideal j)
    ((P.ideal i).map (Ideal.Quotient.mk (P.ideal j)))).IsPerfect

namespace ProDiscretePresentation

variable {𝔷 : Type u} [CommRing 𝔷] [TopologicalSpace 𝔷] [IsTopologicalRing 𝔷] {ι : Type w}
  [Preorder ι] (P : ProDiscretePresentation 𝔷 ι)

/-- The discrete quotient `𝔷 ⧸ I` is *reasonable*: `I` is open, and for every `i` with `𝔷 → 𝔷 ⧸ I`
factoring through `Zᵢ` (i.e. `Iᵢ ≤ I`), `𝔷 ⧸ I` is finitely presented as a `Zᵢ`-module. For a
presentation as in the source, with `ComplementaryLemmas.HasPerfectKernels P`, it is enough to know this
for one such `i`. For other presentations it is not enough; asked for every `i`, it does not depend
on the presentation.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (p. 150).
Catalogue: rt-def-reasonable-admissible-discrete-quotients-topological-algebra. -/
def IsReasonable (I : Ideal 𝔷) : Prop :=
  IsOpen (I : Set 𝔷) ∧ ∀ i, P.ideal i ≤ I →
    Module.FinitePresentation (𝔷 ⧸ P.ideal i) ((𝔷 ⧸ P.ideal i) ⊗[𝔷] (𝔷 ⧸ I))

/-- The discrete quotient `𝔷 ⧸ I` is *admissible*: the presentation is as in the source, with
`ComplementaryLemmas.HasPerfectKernels P`, and for some `i` with `Iᵢ ≤ I`, `𝔷 ⧸ I` is perfect as an object
of `D(Zᵢ-mod)`. It is then perfect over every later `Zⱼ`, `j ≥ i`, but not always over an earlier
one. It does not matter which presentation as in the source is taken; for a presentation of another
kind no quotient is called admissible.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (p. 150).
Catalogue: rt-def-reasonable-admissible-discrete-quotients-topological-algebra. -/
def IsAdmissible (I : Ideal 𝔷) : Prop :=
  ComplementaryLemmas.HasPerfectKernels P ∧ ∃ i, P.ideal i ≤ I ∧
    (ModuleCat.of (𝔷 ⧸ P.ideal i) ((𝔷 ⧸ P.ideal i) ⊗[𝔷] (𝔷 ⧸ I))).IsPerfect

/-- A finitely presented object of `𝔷-mod`: a module killed by a reasonable discrete quotient
`𝔷 ⧸ I` and finitely presented as a `𝔷 ⧸ I`-module. It does not matter which reasonable quotient is
taken; over a discrete ring these are the finitely presented modules.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (p. 150).
Catalogue: rt-def-finitely-presented-object-z-mod. -/
def IsFinitelyPresentedModule (M : Type v) [AddCommGroup M] [Module 𝔷 M] : Prop :=
  ∃ I : Ideal 𝔷, P.IsReasonable I ∧ (∀ z ∈ I, ∀ m : M, z • m = 0) ∧
    Module.FinitePresentation (𝔷 ⧸ I) ((𝔷 ⧸ I) ⊗[𝔷] M)

end ProDiscretePresentation

namespace CategoryTheory

section Central

variable {C : Type u₁} [Category.{v₁} C] {Z : Type u} [CommRing Z]

/-- An object `X` is *flat over `Z`*: `F_Z(X)` is flat (equivalently, `M ↦ M ⊗_Z X` is exact).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.148).
Catalogue: rt-def-flat-module-2. -/
def Functor.IsFlatObj (F : C ⥤ ModuleCat.{w} Z) (X : C) : Prop :=
  Module.Flat Z (F.obj X)

/-- `C` is *flat over `Z`*: every object `X` of `C` receives an epimorphism `X' ⟶ X` from an
object `X'` whose image under `F` is a `Z`-flat object.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.148).
Catalogue: rt-def-category-flat-central-algebra-z. -/
def Functor.IsFlatCat (F : C ⥤ ModuleCat.{w} Z) : Prop :=
  ∀ X : C, ∃ (X' : C) (p : X' ⟶ X), Epi p ∧ F.IsFlatObj X'

variable [Preadditive C] [Linear Z C]

variable (Z) in
/-- Objects on which `Z` acts through `Z ⧸ I`: every `z ∈ I` acts by `0`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (opening) (p. 150).
Catalogue: rt-def-subcategory-c-z-discrete-quotient-z-topological-algebra-z. -/
def Linear.torsionBy (I : Ideal Z) : ObjectProperty C :=
  fun X => ∀ z ∈ I, z • 𝟙 X = 0

variable (C Z) in
/-- The full subcategory `C_{Z ⧸ I}` of objects on which `Z` acts through `Z ⧸ I`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (opening) (p. 150).
Catalogue: rt-def-subcategory-c-z-discrete-quotient-z-topological-algebra-z. -/
abbrev Linear.TorsionBy (I : Ideal Z) : Type u₁ :=
  (Linear.torsionBy (C := C) Z I).FullSubcategory

/-- `C` is *flat over the topological algebra `Z`*: for every discrete quotient `Z ⧸ I` (`I`
open), `C_{Z ⧸ I}` is flat over `Z ⧸ I`: each of its objects is a quotient of one whose image
under `F` is flat as a `Z ⧸ I`-module.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (p. 150).
Catalogue: rt-def-c-flat-topological-algebra-z. -/
def Functor.IsProFlat [TopologicalSpace Z] (F : C ⥤ ModuleCat.{w} Z) : Prop :=
  ∀ I : Ideal Z, IsOpen (I : Set Z) → ∀ X : C, Linear.torsionBy Z I X →
    ∃ (X' : C) (p : X' ⟶ X), Linear.torsionBy Z I X' ∧ Epi p ∧
      Module.Flat (Z ⧸ I) ((Z ⧸ I) ⊗[Z] F.obj X')

variable (Z) in
/-- The functor `Y ↦ Hom_Z(M, Hom_C(Y, X))` on `Cᵒᵖ`; it is represented by `Hom_Z(M, X)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (p. 150).
Catalogue: rt-con-internal-hom-z-m-finitely-presented-pro-algebra-z. -/
def Linear.internalHomFunctor (M : Type v₁) [AddCommGroup M] [Module Z M] (X : C) :
    Cᵒᵖ ⥤ Type v₁ where
  obj Y := M →ₗ[Z] (unop Y ⟶ X)
  map g := ↾fun φ ↦ Linear.leftComp Z X g.unop ∘ₗ φ

variable (Z) in
/-- The internal Hom `Hom_Z(M, X) ∈ C`: the object representing `Y ↦ Hom_Z(M, Hom_C(Y, X))`
(for `M` finitely presented over the pro-algebra `Z` this is `colim Hom_{Zᵢ}(M, Xᵢ)`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (p. 150).
Catalogue: rt-con-internal-hom-z-m-finitely-presented-pro-algebra-z. -/
noncomputable def Linear.internalHom (M : Type v₁) [AddCommGroup M] [Module Z M] (X : C)
    [(Linear.internalHomFunctor Z M X).IsRepresentable] : C :=
  (Linear.internalHomFunctor Z M X).reprX

end Central

section ModTensor

variable (Z : Type u) [CommRing Z] (A : Type v) [Ring A] [Algebra Z A] (C : Type u₁)
  [Category.{v₁} C] [Preadditive C] [Linear Z C]

/-- `A–mod⊗C`: objects of `C` with an action of the `Z`-algebra `A` by endomorphisms.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.4, prose (p. 114).
Catalogue: rt-def-category-mod-c-objects-c-acted-algebra. -/
structure ModTensorCat where
  /-- The underlying object of `C`. -/
  obj : C
  /-- The action of `A` by endomorphisms. -/
  act : A →ₐ[Z] End obj

variable {Z A C}

/-- A morphism of `A–mod⊗C`: a morphism of `C` commuting with the `A`-actions.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.4, prose (p. 114).
Catalogue: rt-def-category-mod-c-objects-c-acted-algebra. -/
@[ext]
structure ModTensorCat.Hom (M N : ModTensorCat Z A C) where
  /-- The underlying morphism of `C`. -/
  hom : M.obj ⟶ N.obj
  /-- It intertwines the actions. -/
  comm (a : A) : M.act a ≫ hom = hom ≫ N.act a

/-- The category `A–mod⊗C`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.4, prose (p. 114).
Catalogue: rt-def-category-mod-c-objects-c-acted-algebra. -/
instance ModTensorCat.instCategory : Category.{v₁} (ModTensorCat Z A C) where
  Hom := ModTensorCat.Hom
  id M := ⟨𝟙 M.obj, fun a => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a => by
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]⟩
  id_comp f := ModTensorCat.Hom.ext (Category.id_comp f.hom)
  comp_id f := ModTensorCat.Hom.ext (Category.comp_id f.hom)
  assoc f g h := ModTensorCat.Hom.ext (Category.assoc f.hom g.hom h.hom)

end ModTensor

end CategoryTheory
