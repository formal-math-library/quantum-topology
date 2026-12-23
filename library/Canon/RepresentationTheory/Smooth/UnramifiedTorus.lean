import Canon.RepresentationTheory.Smooth.NilpotentOrbit
import Canon.AlgebraicGeometry.Group.Linear.Torus
import Mathlib.GroupTheory.Coxeter.Basic

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- `T ≤ G` is an unramified torus over the local field `K = Frac A`, `A` a DVR: `T` is a torus
that splits over a finite extension `L/K` with `A → 𝒪_L` unramified. The source's subgroup is
`T(K)`.
See more: clay-harmonic-analysis-trace-formula, §6.5, unnumbered.
Catalogue: nt-def-unramified-torus. -/
def ClosedSubgroup.IsUnramifiedTorus (A : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra A K] [IsFractionRing A K] (T : ClosedSubgroup G) :
    Prop :=
  IsTorus T.group ∧ ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
    (_ : Algebra A L) (_ : IsScalarTower A K L), Algebra.Unramified A (integralClosure A L) ∧
      IsSplitTorus (CommAlgCat.restrictScalarsAlgebraMap K L ⋙ T.group)

/-- `T ≤ G` is an `f`-minisotropic torus: a torus whose `f`-split subtori (so its maximal
`f`-split subtorus) are central in `G`: their points commute with `G(R)` for every `R`.
See more: clay-harmonic-analysis-trace-formula, footnote 10, p. 546 (printed).
Catalogue: nt-def-f-minisotropic-torus. -/
def ClosedSubgroup.IsMinisotropic (T : ClosedSubgroup G) : Prop :=
  IsTorus T.group ∧ ∀ S : ClosedSubgroup T.group, IsSplitTorus S.group →
    ∀ (R : CommAlgCat.{u} K) (s : S.group.obj R) (g : G.obj R),
      (T.ι.app R).hom ((S.ι.app R).hom s) * g = g * (T.ι.app R).hom ((S.ι.app R).hom s)

/-- The `G(K)`-conjugacy class `G(K)·T` of a closed subgroup: the `T'` with
`T'(R) = g T(R) g⁻¹` for every `R`, for one `g ∈ G(K)` (read in `G(R)` along `K → R`).
See more: clay-harmonic-analysis-trace-formula, §6.5, unnumbered.
Catalogue: nt-def-index-set-of-facet-minisotropic-torus-class-pairs. -/
def ClosedSubgroup.conjClass (T : ClosedSubgroup G) : Set (ClosedSubgroup G) :=
  {T' | ∃ g : G.obj (.of K K), ∀ R : CommAlgCat.{u} K, (T'.ι.app R).hom.range =
    (T.ι.app R).hom.range.map
      (MulAut.conj ((G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom g)).toMonoidHom}

end AlgebraicGeometry.AffineGroupScheme

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A conjugacy class of the Weyl group `(W, S)` is anisotropic: it meets no proper parabolic
subgroup, i.e. no `W_J = ⟨s_j | j ∈ J⟩` with `J ≠ S` (nor, being conjugation-stable, any of
its conjugates).
See more: clay-harmonic-analysis-trace-formula, footnote 11, p. 548 (printed).
Catalogue: nt-def-anisotropic-conjugacy-class-weyl-group. -/
def IsAnisotropicClass (c : ConjClasses W) : Prop :=
  ∀ J : Set B, J ≠ Set.univ → ∀ w ∈ c.carrier, w ∉ Subgroup.closure (cs.simple '' J)

end CoxeterSystem

namespace RootPairing

open AlgebraicGeometry.AffineGroupScheme

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) {k : Type u} [Field k] (Gf : Set N → CommAlgCat.{u} k ⥤ GrpCat.{u})
  [∀ F, (Gf F ⋙ forget GrpCat).IsCorepresentable]

/-- DeBacker's index set `I^m`: the pairs `(F, G_F(f)·T)` of a facet `F` of the apartment and the
`G_F(f)`-conjugacy class of a maximal `f`-minisotropic torus `T` of the `f`-group `G_F`.
See more: clay-harmonic-analysis-trace-formula, §6.5, unnumbered.
Catalogue: nt-def-index-set-of-facet-minisotropic-torus-class-pairs. -/
def minisotropicIndexSet : Set (Σ F : Set N, Set (ClosedSubgroup (Gf F))) :=
  {p | BruhatTits.IsFacet (Set.range P.root') p.1 ∧ ∃ T : ClosedSubgroup (Gf p.1),
    T.IsMaximalTorus ∧ T.IsMinisotropic ∧ p.2 = T.conjClass}

/-- The identifications `ι_n : G_{F₂} ≅ G_{F₁}` of the relation on `I^m`, for facets `F₁, F₂` and
`n ∈ Nrm` (in the source `N_G(A)(k)`) acting through `ν : Nrm →* W̃` with `A(F₁) = A(ν(n) F₂)`;
data, with `ι_1 = id`, `ι_{n⁻¹} = ι_n⁻¹`, `ι_{nn'} = ι_n ∘ ι_{n'}`.
See more: clay-harmonic-analysis-trace-formula, §6.5, unnumbered.
Catalogue: nt-def-index-set-of-facet-minisotropic-torus-class-pairs. -/
structure FacetGroupIdentification (Λ : AddSubgroup N) (Nrm : Type*) [Group Nrm] where
  /-- The action `ν : Nrm →* W̃` on the apartment. -/
  toWeyl : Nrm →* P.apartmentWeylGroup Λ
  /-- The identification `ι_n : G_{F₂} ≅ G_{F₁}` when `A(F₁) = A(ν(n) F₂)`. -/
  toIso : ∀ (n : Nrm) (F₁ F₂ : Set N),
    BruhatTits.IsFacet (Set.range P.root') F₁ → BruhatTits.IsFacet (Set.range P.root') F₂ →
    affineSpan ℝ F₁ = affineSpan ℝ (((toWeyl n : P.apartmentWeylGroup Λ) : N ≃ᵃ[ℝ] N) '' F₂) →
    (Gf F₂ ≅ Gf F₁)
  /-- `ι_1 = id`. -/
  toIso_one : ∀ F hF h, toIso 1 F F hF hF h = Iso.refl _
  /-- `ι_{n⁻¹} = ι_n⁻¹`. -/
  toIso_inv : ∀ n F₁ F₂ h₁ h₂ h h', toIso n⁻¹ F₂ F₁ h₂ h₁ h' = (toIso n F₁ F₂ h₁ h₂ h).symm
  /-- `ι_{nn'} = ι_n ∘ ι_{n'}`. -/
  toIso_mul : ∀ n n' F₁ F₂ F₃ h₁ h₂ h₃ h h' h'',
    toIso (n * n') F₁ F₃ h₁ h₃ h'' = toIso n' F₂ F₃ h₂ h₃ h' ≪≫ toIso n F₁ F₂ h₁ h₂ h

variable {P Gf} in
/-- The relation `∼` on `I^m`: `(F₁, C₁) ∼ (F₂, C₂)` iff `F₁, F₂` are facets and some `n ∈ Nrm`
has `A(F₁) = A(ν(n) F₂)` and `C₁ = ι_n(C₂)`: the members of `C₁` are the closed subgroups whose
images are those of a member of `C₂` under `ι_n`.
See more: clay-harmonic-analysis-trace-formula, §6.5, unnumbered.
Catalogue: nt-def-index-set-of-facet-minisotropic-torus-class-pairs. -/
def MinisotropicIndexRel {Λ : AddSubgroup N} {Nrm : Type*} [Group Nrm]
    (ident : P.FacetGroupIdentification Gf Λ Nrm)
    (p q : Σ F : Set N, Set (ClosedSubgroup (Gf F))) : Prop :=
  ∃ (hp : BruhatTits.IsFacet (Set.range P.root') p.1)
    (hq : BruhatTits.IsFacet (Set.range P.root') q.1) (n : Nrm)
    (h : affineSpan ℝ p.1 =
      affineSpan ℝ (((ident.toWeyl n : P.apartmentWeylGroup Λ) : N ≃ᵃ[ℝ] N) '' q.1)),
    ∀ T₁ : ClosedSubgroup (Gf p.1), T₁ ∈ p.2 ↔ ∃ T₂ ∈ q.2, ∀ R, (T₁.ι.app R).hom.range =
      (T₂.ι.app R).hom.range.map ((ident.toIso n p.1 q.1 hp hq h).hom.app R).hom

end RootPairing
