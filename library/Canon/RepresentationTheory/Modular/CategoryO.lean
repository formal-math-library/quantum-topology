import Canon.RepresentationTheory.FiniteGroup.Constructions
import Canon.RepresentationTheory.Modular.Block
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RepresentationTheory.Induced

open CategoryTheory Limits MonoidalCategory
universe w

namespace CategoryTheory.Abelian

/-- AJS's *special projective* `Q` with `Q^∅ = ⊕_{i∈I} Z^∅(μᵢ)` (`μᵢ ∈ Ω` distinct: `I` a finite
set of weights), where `M^∅ = M ⊗_A A^∅` is the generic base change (`base₀ : Q ↦ Q^∅`) and
`Z^∅(μ)` the generic deformed Verma module (AJS §9.2), with its pieces after deformation to each
`β ∈ R⁺` (`base β : Q ↦ Q^β`): `Q^β ≅ ⊕_{i∈I(β)} Q^β(μᵢ)`, `I(β) ⊆ I`, where `Q^β(μ)` is
described directly in one case given in the source, and otherwise `Q^β(μ)` is the middle term
of an extension `0 → Z^β(β↑μ) → Q^β(μ) → Z^β(μ) → 0` of class `e_β(μ)`.
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root of unity
and of semisimple groups in characteristic p: independence of p*, §19.1, equations (1)-(2)
(notation `M^∅`, `Z^∅(λ)` of §9.2).
Catalogue: rt-con-special-projective-module-q-z-0-wall-crossing-decomposition. -/
structure SpecialProjective {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {D₀ : Type*} [Category D₀] [Preadditive D₀] [HasFiniteBiproducts D₀]
    {B X : Type*} {D : B → Type*} [∀ β, Category (D β)] [∀ β, Abelian (D β)]
    [∀ β, HasFiniteBiproducts (D β)] [∀ β, HasExt.{w} (D β)] (Ω : Set X)
    (base₀ : C ⥤ D₀) (Z₀ : X → D₀) (base : ∀ β, C ⥤ D β) (Z : ∀ β, X → D β) (up : B → X → X)
    (e : ∀ β μ, Ext.{w} (Z β μ) (Z β (up β μ)) 1) where
  /-- The index set `I`, as the set of the distinct weights `μᵢ`. -/
  support : Finset X
  support_subset : ↑support ⊆ Ω
  /-- The module `Q`. -/
  obj : C
  projective : Projective obj
  /-- Equation (1): `Q^∅ ≅ ⊕_{i∈I} Z^∅(μᵢ)`. -/
  iso : base₀.obj obj ≅ ⨁ fun μ : support => Z₀ μ
  /-- The module `Q^β(μ)` (a fixed representative). -/
  piece : ∀ β, X → D β
  piece_of_eq (β : B) (μ : X) : up β μ = μ → Nonempty (piece β μ ≅ Z β μ)
  piece_of_ne (β : B) (μ : X) : up β μ ≠ μ → ∃ (f : Z β (up β μ) ⟶ piece β μ)
    (g : piece β μ ⟶ Z β μ) (hfg : f ≫ g = 0) (hS : (ShortComplex.mk f g hfg).ShortExact),
    hS.extClass = e β μ
  /-- The subset `I(β) ⊆ I`. -/
  supportAt : B → Finset X
  supportAt_subset (β : B) : supportAt β ⊆ support
  /-- Equation (2): `Q^β ≅ ⊕_{i∈I(β)} Q^β(μᵢ)`. -/
  isoAt (β : B) : (base β).obj obj ≅ ⨁ fun μ : supportAt β => piece β μ

end CategoryTheory.Abelian

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V] {H : Subgroup G}

/-- The summand `g ⊗ V` of `V↑^G_H = ⊕_{g∈[G/H]} g ⊗ V`: the map `v ↦ g ⊗ v`, intertwining the
conjugate representation `Representation.conjugate g ρ` of `^gH` with `g ⊗ V`. Mathlib's model
of `V↑^G_H` is `(k[G] ⊗ V)_H` with `x·⟦a ⊗ v⟧ = ⟦ax⁻¹ ⊗ v⟧`, in which `g ⊗ v` is `⟦g⁻¹ ⊗ v⟧`.
See more: Webb, *A Course in Finite Group Representation Theory*, §5.2, unnumbered, p. 76.
Catalogue: rt-con-summand-g-v-induced-representation-representation-conjugate-. -/
noncomputable def indSummand (ρ : Representation k H V) (g : G) :
    V →ₗ[k] IndV H.subtype ρ :=
  IndV.mk H.subtype ρ g⁻¹

end Representation

namespace CategoryTheory.MonoidalCategory

variable {k A C : Type*} [CommRing k] [Ring A] [Algebra k A] [Category C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] (box : A →ₐ[k] End (𝟙_ C))

/-- The *left* action of `R` on `Hom(X, Y)`: a polynomial box `p` added to the left of `f`,
`p · f = λ ∘ (box p ⊗ f) ∘ λ⁻¹`. For `D(𝔥, W)` take `A = R = Sym(𝔥^*)` and `box` the boxes
`R → End(𝟙)`; `Hom(X, Y)` there is `⊕_n Hom(X, Y(n))`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for tilting objects*, §2.1,
unnumbered (prose).
Catalogue: rt-con-polynomial-ring-r-sym-acting-morphisms-dbs. -/
def leftBoxSMul (p : A) {X Y : C} (f : X ⟶ Y) : X ⟶ Y :=
  (λ_ X).inv ≫ box p ▷ X ≫ (λ_ X).hom ≫ f

/-- The *right* action of `R` on `Hom(X, Y)`: a polynomial box `p` added to the right of `f`,
`f · p = ρ ∘ (f ⊗ box p) ∘ ρ⁻¹`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for tilting objects*, §2.1,
unnumbered (prose).
Catalogue: rt-con-polynomial-ring-r-sym-acting-morphisms-dbs. -/
def rightBoxSMul (p : A) {X Y : C} (f : X ⟶ Y) : X ⟶ Y :=
  f ≫ (ρ_ Y).inv ≫ Y ◁ box p ≫ (ρ_ Y).hom

end CategoryTheory.MonoidalCategory

namespace SymmetricAlgebra

/-- The type of *right monodromy actions* of `R^∨ = Sym(V)` on a `ℤ²`-graded `k`-module `M`, `V`
in bidegree `(0, -2)`: the bigraded `Sym(V)`-actions, i.e. algebra maps `Sym(V) → End_k(M)`
(`Sym(V)` is commutative: right and left actions agree) with `v · M^{(i,j)} ⊆ M^{(i, j-2)}`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for tilting objects*, §2.3,
unnumbered (prose).
Catalogue: rt-def-right-monodromy-action. -/
structure RightMonodromyAction (k V : Type*) {M : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] [AddCommGroup M] [Module k M] (grading : ℤ × ℤ → Submodule k M) where
  /-- The action of `Sym(V)`. -/
  act : SymmetricAlgebra k V →ₐ[k] Module.End k M
  map_mem (v : V) (i : ℤ × ℤ) (m : M) :
    m ∈ grading i → act (SymmetricAlgebra.ι k V v) m ∈ grading (i + (0, -2))

end SymmetricAlgebra

namespace CategoryTheory

/-- `T_w^k = For^FM_LM(T̃_w^k)` for an expression `w` (a word in the simple reflections `B`): the
image of the free-monodromic object `T̃_w` under the forgetful functor to the left-monodromic
category.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for tilting objects*, §2.4,
unnumbered, prose before Proposition 2.1.
Catalogue: rt-not-notation-t-w-k-expression-w. -/
def leftMonodromicTilting {B FM LM : Type*} [Category FM] [Category LM] (forget : FM ⥤ LM)
    (T : List B → FM) (w : List B) : LM :=
  forget.obj (T w)

end CategoryTheory
