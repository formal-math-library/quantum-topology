import Canon.Algebra.Homology.DerivedCategory.Perfect
import Canon.Algebra.Module.ProjectiveInjective
import Canon.RepresentationTheory.FiniteGroup.ModuleSeries
import Canon.RepresentationTheory.FiniteGroup.Vertex
import Canon.RepresentationTheory.Modular.Lattice
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.RepresentationTheory.Rep.Basic

universe v u w

open CategoryTheory Limits MonoidalCategory

namespace Module

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- An indecomposable projective module (a PIM): a projective module `M` that is indecomposable in
`ModuleCat R` (Mathlib's `CategoryTheory.Indecomposable`): `M ≠ 0`, and whenever `M ≅ N₁ ⊕ N₂`
one of `N₁`, `N₂` is zero. The zero module is not indecomposable.
See more: Webb, A Course in Finite Group Representation Theory, p. 106, prose.
Catalogue: rt-def-indecomposable-projective-module. -/
def IsIndecomposableProjective : Prop :=
  Indecomposable (ModuleCat.of R M) ∧ Module.Projective R M

end Module

namespace LinearMap

variable {R : Type u} {M : Type v} {N : Type w} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- An essential epimorphism `f : M → N`: `f` is surjective and no proper submodule of `M` maps
onto `N` (if `f(U) = N` then `U = M`).
See more: Webb, A Course in Finite Group Representation Theory, p. 109, prose.
Catalogue: rt-def-essential-epimorphism. -/
def IsEssentialEpi (f : M →ₗ[R] N) : Prop :=
  Function.Surjective f ∧ ∀ U : Submodule R M, U.map f = ⊤ → U = ⊤

end LinearMap

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- `f : P ⟶ M` is a projective cover: `P` is projective, `f` is an epimorphism, and for every
`g : Q ⟶ P` such that `f ∘ g` is an epimorphism, `g` is an epimorphism.
See more: Fiebig, An upper bound on the exceptional characteristics for Lusztig's character
formula, §2.8, unnumbered (prose after Theorem 2.6).
See more: Webb, A Course in Finite Group Representation Theory, p. 111, prose.
Catalogue: rt-def-projective-cover-2. -/
def IsProjectiveCover {P M : C} (f : P ⟶ M) : Prop :=
  Projective P ∧ Epi f ∧ ∀ ⦃Q : C⦄ (g : Q ⟶ P), Epi (g ≫ f) → Epi g

/-- A projective cover of `M`: an object `P` with an epimorphism `π : P ⟶ M` that is a
projective cover.
See more: Fiebig, An upper bound on the exceptional characteristics for Lusztig's character
formula, §2.8, unnumbered (prose after Theorem 2.6).
See more: Webb, A Course in Finite Group Representation Theory, p. 111, prose.
Catalogue: rt-def-projective-cover-2. -/
structure ProjectiveCover (M : C) where
  /-- the projective object `P_M` -/
  P : C
  /-- the essential epimorphism `P_M ⟶ M` -/
  π : P ⟶ M
  /-- `π` is a projective cover: `P` projective, `π` epi, and essential. -/
  isProjectiveCover : IsProjectiveCover π

section Abelian

variable [Abelian C]

/-- The Heller translate `Ω M`: the kernel of the projective cover `P_M ⟶ M`, so that
`0 → Ω M → P_M → M → 0` is exact.
See more: Webb, A Course in Finite Group Representation Theory, §11.7, pp. 216-217, prose.
Catalogue: rt-con-heller-operator. -/
noncomputable def ProjectiveCover.heller {M : C} (c : ProjectiveCover M) : C :=
  kernel c.π

/-- The iterated Heller operator `Ω^i` for `i ∈ ℤ` on a class `S` of objects (e.g. the finitely
generated `kG`-modules, `k` a field). It takes a projective cover `cov M` and an injective hull
`hull N` of each object of `S`. The hull is a projective cover of `op N` in `Cᵒᵖ`, so that
`(hull N).π.unop : N ⟶ I_N` is an essential monomorphism into an injective object. `S` must be
stable under `Ω M = ker(P_M → M)` (`hΩ`) and `Ω⁻¹ N = coker(N → I_N)` (`hΩinv`). `Ω^0 M = M`,
`Ω^i` for `i > 0` iterates `Ω`, and `Ω^i` for `i < 0` iterates `Ω⁻¹` `-i` times. For
`RG`-lattices over a complete DVR, `Ω⁻¹ N` is instead `cokernel (Rep.relativeInjectiveHull c)`.
See more: Webb, A Course in Finite Group Representation Theory, §11.7, pp. 216-217, prose.
Catalogue: rt-con-heller-operator. -/
noncomputable def hellerPow (S : ObjectProperty C)
    (cov : ∀ M : S.FullSubcategory, ProjectiveCover M.obj)
    (hull : ∀ N : S.FullSubcategory, ProjectiveCover (Opposite.op N.obj))
    (hΩ : ∀ M, S (cov M).heller) (hΩinv : ∀ N, S (cokernel (hull N).π.unop)) :
    ℤ → S.FullSubcategory → S.FullSubcategory
  | Int.ofNat n, M => (fun X => ⟨(cov X).heller, hΩ X⟩)^[n] M
  | Int.negSucc n, M => (fun X => ⟨cokernel (hull X).π.unop, hΩinv X⟩)^[n + 1] M

/-- A projective resolution `⋯ → P₁ → P₀ → Z` is minimal if `P₀ → Z` is a projective cover and
each map `P_{n+1} → ker(P_n → P_{n-1})` (with `P_{-1} = Z`) is a projective cover.
See more: Webb, A Course in Finite Group Representation Theory, p. 218, prose, unnumbered.
Catalogue: rt-def-minimal-projective-resolution. -/
def ProjectiveResolution.IsMinimal {Z : C} (P : ProjectiveResolution Z) : Prop :=
  IsProjectiveCover (P.π.f 0) ∧
    IsProjectiveCover (kernel.lift (P.π.f 0) (P.complex.d 1 0) P.complex_d_comp_π_f_zero) ∧
    ∀ n : ℕ, IsProjectiveCover
      (kernel.lift (P.complex.d (n + 1) n) (P.complex.d (n + 2) (n + 1)) (P.complex.d_comp_d _ _ _))

end Abelian

end CategoryTheory

namespace Rep

variable {R : Type u} [CommRing R] {G : Type v} [Group G]

/-- The relative injective hull `N → I_N` of an `RG`-lattice `N`. Take a projective cover
`π : P ⟶ N*` of the dual `N* = Hom_R(N, R)`. The hull is the double-dual map `N → N**`
(`n ↦ (φ ↦ φ n)`) followed by the dual `π* : N** → P* = I_N`, so `n ↦ (p ↦ (π p) n)`.
The construction makes sense for every representation `N` in `Rep R G` and any group `G` (not
necessarily finite); the source applies it to lattices, where `N ≅ N**`.
See more: Webb, A Course in Finite Group Representation Theory, §11.7, pp. 216-217, prose.
Catalogue: rt-con-relative-injective-hull-rg-lattice. -/
noncomputable def relativeInjectiveHull {N : Rep.{u} R G}
    (c : ProjectiveCover ((ihom N).obj (𝟙_ (Rep.{u} R G)))) :
    N ⟶ (ihom c.P).obj (𝟙_ (Rep.{u} R G)) :=
  MonoidalClosed.curry ((β_ _ N).hom ≫ (ihom.ev N).app (𝟙_ _)) ≫
    (MonoidalClosed.pre c.π).app (𝟙_ _)

/-- The iterated Heller operator `Ω^i`, `i ∈ ℤ`, aimed at `RG`-lattices over a complete DVR,
stated here for any commutative ring `R`, any group `G` (not necessarily finite) and any class
`S` of `RG`-modules (e.g. the `RG`-lattices). It takes a projective cover `cov M` of each
object of `S` and a projective cover `covDual N` of the dual `N*` of each object of `S`.
`Ω M = ker(P_M → M)`, and `Ω⁻¹ N = cokernel (Rep.relativeInjectiveHull (covDual N))`, the cokernel
of the relative injective hull `N → I_N` (not an injective hull in `Rep R G`, so `hellerPow` does
not apply). `S` must be stable under `Ω` (`hΩ`) and `Ω⁻¹` (`hΩinv`). `Ω^0 M = M`, `Ω^i` for
`i > 0` iterates `Ω`, and `Ω^i` for `i < 0` iterates `Ω⁻¹` `-i` times.
See more: Webb, A Course in Finite Group Representation Theory, §11.7, pp. 216-217, prose.
Catalogue: rt-con-heller-operator. -/
noncomputable def hellerPowLattice (S : ObjectProperty (Rep.{u} R G))
    (cov : ∀ M : S.FullSubcategory, ProjectiveCover M.obj)
    (covDual : ∀ N : S.FullSubcategory, ProjectiveCover ((ihom N.obj).obj (𝟙_ (Rep.{u} R G))))
    (hΩ : ∀ M, S (cov M).heller)
    (hΩinv : ∀ N, S (cokernel (relativeInjectiveHull (covDual N)))) :
    ℤ → S.FullSubcategory → S.FullSubcategory
  | Int.ofNat n, M => (fun X => ⟨(cov X).heller, hΩ X⟩)^[n] M
  | Int.negSucc n, M =>
      (fun X => ⟨cokernel (relativeInjectiveHull (covDual X)), hΩinv X⟩)^[n + 1] M

end Rep

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- An object `X` of the derived category of `R`-modules is perfect (Grothendieck) if it is
isomorphic to `Q K` for a bounded complex `K` of finitely generated projective `R`-modules
(`CochainComplex.IsPerfect K`).
See more: Broué, Isométries parfaites, types de blocs, catégories dérivées, §3, unnumbered (step 2 of
the proof sketch of Théorème 3.1).
Catalogue: rt-def-perfect-complex-4. -/
def IsPerfect (X : DerivedCategory (ModuleCat.{v} R)) : Prop :=
  ∃ K : CochainComplex (ModuleCat.{v} R) ℤ, CochainComplex.IsPerfect K ∧ Nonempty (Q.obj K ≅ X)

end DerivedCategory
