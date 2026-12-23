import Canon.RingTheory.Perfectoid.Algebra
import Mathlib.Algebra.Module.Lattice
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.RingTheory.Etale.Finite
import Mathlib.Topology.Algebra.Module.ModuleTopology

universe u v w u₁ v₁ u₂ v₂

open CategoryTheory Filter

noncomputable section

namespace Module

variable (A : Type u) [CommRing A] (B : Type v) [CommRing B] [Algebra A B]
  (M : Type w) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

/-- The canonical topology on a `B = A[t⁻¹]`-module `M`: the translation-invariant topology in
which the `A`-lattices of `M` (finitely generated `A`-submodules `M₀` with `B`-span `M`, i.e.
`M₀[t⁻¹] = M`) generate the neighbourhood filter of `0`. Equivalently, any such `M₀` is open and
carries its `t`-adic topology.
See more: Scholze, *Perfectoid spaces*, Remark 5.24.
Catalogue: nt-def-canonical-topology-on-a-finite-etale-cover-of-a-perfectoid-a. -/
@[instance_reducible]
def latticeTopology : TopologicalSpace M :=
  .mkOfNhds fun x ↦
    Filter.map (x + ·) (⨅ (L : Submodule A M) (_ : L.IsLattice B), 𝓟 (L : Set M))

end Module

namespace PerfectoidAlgebra

variable (R : Type v) [NormedCommRing R]

/-- The canonical (natural) topology on a finite étale cover `S` of a perfectoid algebra `R`:
Mathlib's module topology of `S` over the normed ring `R`. For uniform Tate `R` with
`R = R°[ϖ⁻¹]` it is the lattice topology of `S` for `R° ⊆ R`, in which every finitely generated
`R°`-submodule `S₀ ⊆ S` with `S₀[ϖ⁻¹] = S` is open with its `ϖ`-adic topology.
See more: Scholze, *Perfectoid spaces*, Remark 5.24.
Catalogue: nt-def-canonical-topology-on-a-finite-etale-cover-of-a-perfectoid-a. -/
@[instance_reducible]
def finiteEtaleTopology (S : CommAlgCat.FiniteEtale.{v} R) : TopologicalSpace S :=
  moduleTopology R S

end PerfectoidAlgebra

namespace CategoryTheory.Pseudofunctor

variable {I : Type u₁} [Category.{v₁} I] (F : Pseudofunctor (LocallyDiscrete I) Cat.{v₂, u₂})

/-- The cocartesian morphisms of the Grothendieck construction `∫ F` of a directed system of
categories: the morphisms `(f, φ) : (i, X) ⟶ (j, Y)` whose fibre part `φ : F_f X ⟶ Y` is an
isomorphism in `C_j`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Remark 7.4.7.
Catalogue: nt-con-filtered-2-colimit-of-categories. -/
def Grothendieck.cocartesian : MorphismProperty (Grothendieck F) :=
  fun _ _ f ↦ IsIso f.fiber

/-- The 2-colimit `2-lim Cᵢ` of a directed system of categories `F`: the localisation of the
Grothendieck construction `∫ F` at its cocartesian morphisms. Its objects are the objects of the
`Cᵢ`; for filtered `I`, `Hom((i, X), (j, Y)) = colim_{i → k ← j} Hom_{C_k}(F_{ik} X, F_{jk} Y)`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Remark 7.4.7.
Catalogue: nt-con-filtered-2-colimit-of-categories. -/
abbrev PseudoColimit : Type _ :=
  (Grothendieck.cocartesian F).Localization

/-- The functor `∫ F ⥤ 2-lim Cᵢ` sending `(i, X)` to the image of `X ∈ Cᵢ` in the 2-colimit.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Remark 7.4.7.
Catalogue: nt-con-filtered-2-colimit-of-categories. -/
abbrev PseudoColimit.fromGrothendieck : Grothendieck F ⥤ PseudoColimit F :=
  MorphismProperty.Q _

end CategoryTheory.Pseudofunctor
