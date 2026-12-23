import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Canon.NumberTheory.Automorphic.LGroup.Geometric
import Canon.RepresentationTheory.GeometricLanglands.Relative.Anomaly
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section

universe u w

open CategoryTheory WithConv

namespace HopfAlgebra.SplitReductiveGroup.LanglandsDualGroup

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup k H ι X Y} {E : Type u} [CommRing E] {ι' X' Y' : Type u} [Finite ι']
  [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y']

/-- The dual group `Ǧ_X ⊆ Ǧ` of a spherical `G`-variety `X` (untwisted case `f = 0`), with
`Λ_X = X^*(A_X)`, `j : Λ_X → X^*(A)` and valuation cone `V`: a split reductive subgroup of `Ǧ`
whose maximal torus `Ǎ_X ⊆ Ť` is dual to `A → A_X`, such that `Ǧ_X ∩ B̌` is a Borel subgroup of
`Ǧ_X` (`B̌` the Borel of the pinning `pv`) and `V` is its negative Weyl chamber.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.2, unnumbered prose, p. 83-84.
Catalogue: rt-def-dual-group-spherical-variety. -/
structure SphericalDualGroup (Gv : G.LanglandsDualGroup E ι' X' Y') (pv : Gv.split.Pinning)
    (Λ : Type u) [AddCommGroup Λ] [Module.Finite ℤ Λ] (j : Λ →+ X) (V : Set (Λ →+ ℚ))
    (ιX XX : Type u) [Finite ιX] [AddCommGroup XX] [Module.Finite ℤ XX] where
  /-- The coordinate ring `E[Ǧ_X]`. -/
  coord : Type u
  [commRing : CommRing coord]
  [hopfAlgebra : HopfAlgebra E coord]
  /-- `(Ǧ_X, Ǎ_X)` split reductive, with `X_*(Ǎ_X) = Λ_X`. -/
  split : SplitReductiveGroup E coord ιX XX Λ
  /-- The closed immersion `Ǧ_X ↪ Ǧ`. -/
  incl : Gv.coord →ₐc[E] coord
  incl_surjective : Function.Surjective incl
  /-- Restriction of characters `X^*(Ť) → X^*(Ǎ_X)`. -/
  res : X' →+ XX
  /-- `Ǎ_X ↪ Ǧ_X ↪ Ǧ` is `Ǎ_X → Ť ↪ Ǧ`. -/
  torus_comp : split.torus.comp incl =
    (AddMonoidAlgebra.mapDomainBialgHom E res).comp Gv.split.torus
  /-- `Ǎ_X → Ť` is dual to `A → A_X`: on cocharacters it is `j : Λ_X → X^*(A) = X_*(Ť)`. -/
  pairing_res (χ : X') (l : Λ) : split.rootDatum.toLinearMap (res χ) l =
    Gv.split.rootDatum.toLinearMap χ (Gv.equiv.coweightMap (j l))
  /-- The simple roots of the Borel subgroup `Ǧ_X ∩ B̌`. -/
  base : split.rootDatum.Base
  /-- `Ǧ_X ∩ B̌` is the Borel of `base`: at every `E`-algebra `R`, the points of `Ǧ_X` lying in
  `B̌(R)` are the image of `B_X(R)`. -/
  range_inf_borelSubgroup (R : Type u) [CommRing R] [Algebra E R] :
    (Points.comap E incl R).range ⊓ Gv.split.borelSubgroup pv.base R =
      (split.borelSubgroup base R).map (Points.comap E incl R)
  /-- `V_X` is the negative Weyl chamber of `base`. -/
  valuationCone : V = {v | ∀ i, base.IsPos i → v (split.rootDatum.coroot i) ≤ 0}

attribute [instance] SphericalDualGroup.commRing SphericalDualGroup.hopfAlgebra

namespace SphericalDualGroup

variable {Gv : G.LanglandsDualGroup E ι' X' Y'} {pv : Gv.split.Pinning} {Λ : Type u}
  [AddCommGroup Λ] [Module.Finite ℤ Λ] {j : Λ →+ X} {V : Set (Λ →+ ℚ)} {ιX XX : Type u}
  [Finite ιX] [AddCommGroup XX] [Module.Finite ℤ XX] (S : Gv.SphericalDualGroup pv Λ j V ιX XX)

/-- The map `Ǧ_X(R) → Ǧ(R)` of points induced by `Ǧ_X ↪ Ǧ`, `f ↦ f ∘ incl`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.2, unnumbered prose, p. 83-84.
Catalogue: rt-def-dual-group-spherical-variety. -/
def pointsHom (R : Type*) [CommRing R] [Algebra E R] :
    Points E S.coord R →* Points E Gv.coord R :=
  Points.comap E S.incl R

/-- `Ǧ_X(R)` as a subgroup of `Ǧ(R)`: the image of `Ǧ_X(R) → Ǧ(R)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.2, unnumbered prose, p. 83-84.
Catalogue: rt-def-dual-group-spherical-variety. -/
def points (R : Type*) [CommRing R] [Algebra E R] : Subgroup (Points E Gv.coord R) :=
  (S.pointsHom R).range

variable {Γ : Type*} [Group Γ]

/-- The L-group `ᴸG_X = Ǧ_X ⋊ Γ` of `X` (untwisted), at an `E`-algebra `R`: for an action `D` of
`Γ` on `Ǧ` by pinned automorphisms preserving `Ǧ_X` (`hS`), the subgroup of
`ᴸG(R) = Ǧ(R) ⋊ Γ` of the `(n, γ)` with `n ∈ Ǧ_X(R)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 4.8.4.
Catalogue: rt-def-l-group-spherical-variety. -/
def lGroup (D : Gv.DualAction pv Γ) (hS : ∀ (γ : Γ) (R : CommAlgCat.{u} E)
      (g : Points E Gv.coord R), g ∈ S.points R → ((D.act γ).hom.app R).hom g ∈ S.points R)
    (R : CommAlgCat.{u} E) : Subgroup (LanglandsDual.SemidirectLGroup D.act R) where
  carrier := {g | g.left ∈ S.points R}
  mul_mem' {a b} ha hb := (S.points R).mul_mem ha (hS a.right R b.left hb)
  one_mem' := (S.points R).one_mem
  inv_mem' {a} ha := hS a.right⁻¹ R a.left⁻¹ ((S.points R).inv_mem ha)

end SphericalDualGroup

end HopfAlgebra.SplitReductiveGroup.LanglandsDualGroup

namespace HopfAlgebra

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup k H ι X Y}

/-- `f ∈ 𝔤^*` is the canonical nilpotent of the pinning `p`: `f` vanishes on `Lie T` and on the
tangent vector `du(∂_x)` of every root homomorphism `u` of a root that is not simple, and takes
the value `1` on the tangent vector of each simple root homomorphism `u_α` of `p`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.8, unnumbered, p. 105, prose.
Catalogue: rt-def-pinned-hyperspherical-g-space. -/
def SplitReductiveGroup.Pinning.IsPrincipalNilpotent (p : G.Pinning)
    (f : Module.Dual k (tangentAtOne k H)) : Prop :=
  (∀ (ξ : tangentAtOne k H) (η : AddMonoidAlgebra k X →ₗ[k] k),
    (ξ : H →ₗ[k] k) = η ∘ₗ (G.torus : H →ₗ[k] AddMonoidAlgebra k X) → f ξ = 0) ∧
  (∀ (i : ι) (u : H →ₐ[k] Polynomial k),
    IsRootHom (G.torus : H →ₐ[k] AddMonoidAlgebra k X) (G.rootDatum.root i) u →
    i ∉ p.base.support → ∀ ξ : tangentAtOne k H,
      (ξ : H →ₗ[k] k) = Polynomial.lcoeff k 1 ∘ₗ u.toLinearMap → f ξ = 0) ∧
  ∀ (i : p.base.support) (ξ : tangentAtOne k H),
    (ξ : H →ₗ[k] k) = Polynomial.lcoeff k 1 ∘ₗ (p.rootHom i).toLinearMap → f ξ = 1

/-- A pinned Hamiltonian `G`-space `(M, m)`, `G` pinned by `p`: a Hamiltonian `G`-space
`M = Spec A` with a point `m ∈ M(k)` whose moment `μ(m) ∈ 𝔤^*` is the canonical nilpotent `f`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.8, unnumbered, p. 105, prose.
Catalogue: rt-def-pinned-hyperspherical-g-space. -/
structure PinnedHamiltonianSpace (G : SplitReductiveGroup k H ι X Y) (p : G.Pinning) (A : Type*)
    [CommRing A] [Algebra k A] extends HamiltonianSpace k H A where
  /-- The point `m ∈ M(k)`. -/
  point : A →ₐ[k] k
  /-- `μ(m) = f`: `ξ ↦ m(μ^* ξ)` is the canonical nilpotent of `p`. -/
  isPrincipalNilpotent : p.IsPrincipalNilpotent (point.toLinearMap ∘ₗ comoment)

end HopfAlgebra

namespace CommRingCat

/-- The ring map `ℤ[1/N] → F` to a field `F` in which `N` is invertible (`char F ∤ N`).
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 3.9.9.
Catalogue: rt-def-distinguished-split-form-hyperspherical-variety. -/
def awayNatHom (N : ℕ) (F : Type) [Field F] (hF : (N : F) ≠ 0) :
    of (Localization.Away (N : ℤ)) ⟶ of F :=
  ofHom (IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom F) (by simpa using hF))

end CommRingCat

namespace CategoryTheory.Functor

/-- `dF` is the distinguished split form over `F` (`char F ∤ N`, `N = N_G`) of the datum `dC` over
`ℂ`, for `D` the functor of data up to isomorphism with base change and `split` the split data over
`ℤ[1/N]`, whose groups are Chevalley forms: `dF ← d → dC` for some split datum `d` over `ℤ[1/N]`, and
every split `d` with `d ↦ dC` has `d ↦ dF`. That `d` be split is in the name of the form and not in
the text of the definition. It is needed: the norm one torus of `ℤ[1/2, √-1]` is a form over `ℤ[1/2]`
of `𝔾_m ⊂ SL₂`, and is not isomorphic to `𝔾_m` over `𝔽₃`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 3.9.9.
Catalogue: rt-def-distinguished-split-form-hyperspherical-variety. -/
def IsDistinguishedSplitForm (D : CommRingCat.{0} ⥤ Type w) (N : ℕ) [NeZero N]
    (split : Set (D.obj (.of (Localization.Away (N : ℤ))))) (dC : D.obj (.of ℂ)) {F : Type}
    [Field F] (hF : (N : F) ≠ 0) (dF : D.obj (.of F)) : Prop :=
  (∃ d ∈ split, D.map (CommRingCat.awayNatHom N ℂ (Nat.cast_ne_zero.2 (NeZero.ne N))) d = dC ∧
    D.map (CommRingCat.awayNatHom N F hF) d = dF) ∧
  ∀ d ∈ split, D.map (CommRingCat.awayNatHom N ℂ (Nat.cast_ne_zero.2 (NeZero.ne N))) d = dC →
    D.map (CommRingCat.awayNatHom N F hF) d = dF

/-- A distinguished split form over `F` of a twisted polarization: a polarized datum `pF` over
`F` (`π : P ⟶ D` forgets the polarization) polarizing a distinguished split form of `dC`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 3.9.9.
Catalogue: rt-def-distinguished-split-form-hyperspherical-variety. -/
def IsDistinguishedSplitPolarization {D P : CommRingCat.{0} ⥤ Type w} (π : P ⟶ D) (N : ℕ)
    [NeZero N] (split : Set (D.obj (.of (Localization.Away (N : ℤ))))) (dC : D.obj (.of ℂ))
    {F : Type} [Field F] (hF : (N : F) ≠ 0) (pF : P.obj (.of F)) : Prop :=
  D.IsDistinguishedSplitForm N split dC hF (π.app _ pF)

end CategoryTheory.Functor
