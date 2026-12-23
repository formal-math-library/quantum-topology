import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.AlgebraicGeometry.IndCoh.Monoidal
import Canon.CategoryTheory.Monoidal.AlgebraObject
import Canon.CategoryTheory.Monoidal.AlgebraObject.RelativeTensorProduct
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.InfinityFoundations.Yoneda
import Canon.RepresentationTheory.GeometricLanglands.LocSys.Betti
import Canon.RepresentationTheory.GeometricLanglands.SpectralCategory

universe u v w w' u' u₁ v₁ u₂ v₂ u₃ z

open CategoryTheory Limits Opposite Simplicial

set_option linter.checkUnivs false

namespace AlgebraicGeometry.SheafCategories

variable {C : Type u₁} [Category.{v₁} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  (S : SheafCategories.{w'} C V μ)

/-- A family of points `pt p : T_p → Y` of `Y` (arrows `Y ⟶ T_p` of `Cᵒᵖ`), indexed by `P`, that
detects zero objects of `QCoh(Y)`: `F` is zero iff every derived fibre `(pt p)^* F` is zero (the
fibres are jointly conservative, and `(pt p)^*` sends zero objects to zero objects).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture I, §0.3.3, unnumbered.
Catalogue: rt-def-set-theoretically-supported-subcategory-qcoh-restr. -/
structure PointFamily (Y : Cᵒᵖ) (P : Type*) where
  /-- The point `pt p : T_p → Y`. -/
  pt : P → Σ T : Cᵒᵖ, Y ⟶ T
  /-- `(pt p)^*` sends zero objects to zero objects. -/
  isZeroObject_fibre (p : P) {F : (S.qc Y).carrier _⦋0⦌} :
    SSet.IsZeroObject (S.qc Y).carrier F →
      SSet.IsZeroObject (S.qc (pt p).1).carrier ((S.pullback (pt p).2).app _ F)
  /-- The points are jointly conservative: an object with every fibre zero is zero. -/
  detects_zero {F : (S.qc Y).carrier _⦋0⦌} :
    (∀ p, SSet.IsZeroObject (S.qc (pt p).1).carrier ((S.pullback (pt p).2).app _ F)) →
      SSet.IsZeroObject (S.qc Y).carrier F

/-- `QCoh(Y)_Z ⊆ QCoh(Y)`: the objects set-theoretically supported on a set `Z` of the points
`pt.pt p : T → Y` of a zero-detecting family `pt`: the derived fibre `(pt p)^* F` is zero for
`p ∉ Z`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture I, §0.3.3, unnumbered.
Catalogue: rt-def-set-theoretically-supported-subcategory-qcoh-restr. -/
def supportedOn {Y : Cᵒᵖ} {P : Type*} (pt : S.PointFamily Y P) (Z : Set P) :
    (S.qc Y).carrier.Subcomplex :=
  (S.qc Y).carrier.fullSubcomplex fun F =>
    ∀ p ∉ Z, SSet.IsZeroObject (S.qc (pt.pt p).1).carrier ((S.pullback (pt.pt p).2).app _ F)

/-- `QCoh(LS_Ǧ)^red = ker(ι^* : QCoh(LS_Ǧ) → QCoh(LS_Ǧ^irred))`: for `ι` the irreducible locus
(an arrow `LS_Ǧ ⟶ LS_Ǧ^irred` of `Cᵒᵖ`), the `F` with `ι^* F` zero.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture IV, §1.5.6, unnumbered.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §16.4.8, (16.15).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture V, §1.3.2, (1.3).
Catalogue: rt-def-qcoh-red-ker. -/
def restrictionKernel {Y T : Cᵒᵖ} (ι : Y ⟶ T) : (S.qc Y).carrier.Subcomplex :=
  (S.qc Y).carrier.fullSubcomplex fun F =>
    SSet.IsZeroObject (S.qc T).carrier ((S.pullback ι).app _ F)

end AlgebraicGeometry.SheafCategories

namespace AlgebraicGeometry

/-- `Z_n = S_n ×_S Z`: the base change along `r : Z → S = Z_coarse` of the exhaustion
`S_n → S` (`S ≃ colim S_n`), with `ĩ_{n,∞} : Z_n → Z`, as a tower over `Z`.
See more: Arinkin et al., The stack of local systems with restricted variation, §7.9.8-7.9.9,
(7.26)-(7.29).
Catalogue: rt-con-z-n-adjunction-colimit-resolution-identity-qcoh. -/
noncomputable def FormalAffineScheme.baseChangeExhaustion {C : Type u₁} [Category.{v₁} C]
    [HasPullbacks C] {Z S : C} (r : Z ⟶ S) (tower : ℕ ⥤ Over S) : ℕ ⥤ Over Z :=
  tower ⋙ Over.pullback r

/-- `r : LocSys^restr_G(X) = ⊔_Z Z → LocSys^restr,coarse_G(X) = ⊔_Z Z_coarse`, induced
componentwise by the coarse maps `r_Z : Z → Z_coarse` of the connected components.
See more: Arinkin et al., The stack of local systems with restricted variation, §5.4.3, unnumbered.
Catalogue: rt-con-locsysrestr-coarse-g-disjoint-union-coarse-ind-schemes-conne. -/
noncomputable def restrictedCoarseMap {C : Type u₁} [Category.{v₁} C] {I : Type*} {Z S : I → C}
    [HasCoproduct Z] [HasCoproduct S] (r : ∀ i, Z i ⟶ S i) : ∐ Z ⟶ ∐ S :=
  Limits.Sigma.map r

end AlgebraicGeometry

namespace GeometricLanglands

open AlgebraicGeometry Polynomial

/-- The singular support `⊆ A¹(k)` of `F ∈ QC^!(A¹[-1])`, read on its Koszul dual
`S^♮ = k[x]`-module `N`: `∅` if `N = 0`, `{0}` if `N ≠ 0` is torsion (every element killed by a
power of `x`), all of `A¹` otherwise.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §A.1.7, unnumbered.
Catalogue: rt-def-singular-support-ind-coherent-sheaves-1-1. -/
def koszulSingularSupport (K N : Type*) [Field K] [AddCommGroup N] [Module K[X] N] : Set K :=
  {a | ∃ n : N, n ≠ 0 ∧ (a = 0 ∨ ∀ m : ℕ, (X : K[X]) ^ m • n ≠ 0)}

/-- The support of `M ∈ D-mod(Bun_G)` (`e : Ho(D-mod(Bun_G)) ≃ E`): the coarse support of `e(M)`
in `Spec A` for the given even central action `φ` of a graded `A`, the intersection of the conical
closed `Y` with `e(M) ∈ E_Y`. In the source `A = Γ(Sing(LocSys_Ǧ), O)` with its canonical action;
here `dmod`, `A` and `φ` are parameters, and containment in `Nilp^glob` is AG's theorem, not
expressed here.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §3.5.4.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §12.8.1, unnumbered.
Catalogue: rt-def-singular-support-10. -/
def bunGSupport {A : Type u₂} [CommRing A] {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜]
    {E : Type u₃} [Category.{v₂} E] [Preadditive E] [HasShift E ℤ] (φ : EvenCentralAction 𝒜 E)
    {W : SSet.{u'}} {ν : W.MonoidalData} {dmod : SSet.DGCat.{w'} W ν}
    (e : ((SSet.truncation 2).obj dmod.carrier).HomotopyCategory ≌ E) (M : dmod.carrier _⦋0⦌) :
    Set (PrimeSpectrum A) :=
  φ.coarseSupport (e.functor.obj
    (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _) M))

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] {V : SSet.{u'}}
  {μ : V.MonoidalData}

namespace LocSysSingularSupport

variable [IsAlgClosed k] [CharZero k] {T : LocSysDomain k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] (D : LocSysSingularSupport T H)

/-- An action of `A = Sym(ǧ[-2])^Ǧ` on the identity of `QC^!(Loc_Ǧ(S))`, whose homotopy category is
`E`: an evenly graded `A ≅ Sym(ǧ)^Ǧ`, so `Spec A = ǧ* // Ǧ`, acting by natural transformations, for which
the coherent sheaves with nilpotent singular support are those whose `A`-support is the origin or empty.
Of the action of the source only this is asked: it need not be the one by global functions on the stack of
singularities.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, p. 11, prose; Definition 3.12(1).
Catalogue: rt-def-support-object-qc. -/
structure SupportAction {A : Type u₂} [CommRing A] [Algebra k A] (𝒜 : ℕ → AddSubgroup A)
    [GradedRing 𝒜] (E : Type u₃) [Category.{v₂} E] [Preadditive E] [HasShift E ℤ] where
  /-- `Ho(QC^!(Loc_Ǧ)) ≃ E`. -/
  equiv : ((SSet.truncation 2).obj (D.indSupported ⊤ : SSet.{u + 1})).HomotopyCategory ≌ E
  /-- The action of `A` on the identity functor. -/
  action : EvenCentralAction 𝒜 E
  /-- `A ≅ Sym(ǧ)^Ǧ ⊆ Sym(ǧ)`. -/
  toSym : A →ₐ[k] SymmetricAlgebra k (HopfAlgebra.PointDerivation k H)
  injective : Function.Injective toSym
  range_eq : Set.range toSym =
    adjointInvariantPolynomials (HopfAlgebra.lieAdjointRepresentation k H)
  mem_pow (i : ℕ) (a : 𝒜 i) : toSym a ∈ LinearMap.range (SymmetricAlgebra.ι k _) ^ i
  /-- A coherent sheaf has nilpotent singular support if and only if all positive degree elements of `A`
  vanish on its support. -/
  mem_cohNilp_iff
    (j : (D.cohSupported ⊤ : SSet.{u + 1}) ⟶ (D.indSupported ⊤ : SSet.{u + 1}))
    (_ : InfinityFoundations.IsYonedaEmbedding (j ≫ (D.indSupported ⊤).ι))
    (F : (D.cohSupported ⊤ : SSet.{u + 1}) _⦋0⦌) :
    F.1 ∈ D.cohNilp.obj (op ⦋0⦌) ↔
      ∀ p ∈ action.endSupport (equiv.functor.obj
        (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _) (j.app _ F))),
        ∀ i ≠ 0, ∀ a ∈ 𝒜 i, a ∈ p.asIdeal

/-- The `A`-support `Supp_A(F) = Supp_A(End^*(F)) ⊆ Spec A = ǧ*//Ǧ` of `F ∈ QC^!(Loc_Ǧ(S))`.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, p. 11, prose.
Catalogue: rt-def-support-object-qc. -/
def SupportAction.aSupport {D : LocSysSingularSupport T H} {A : Type u₂} [CommRing A] [Algebra k A]
    {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜] {E : Type u₃} [Category.{v₂} E] [Preadditive E]
    [HasShift E ℤ] (α : D.SupportAction 𝒜 E) (F : (D.indSupported ⊤ : SSet.{u + 1}) _⦋0⦌) :
    Set (PrimeSpectrum A) :=
  α.action.endSupport (α.equiv.functor.obj
    (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _) F))

end LocSysSingularSupport

/-- `Spec_Ǧ(S,∂S,M) = Coh(Loc_Ǧ(S,∂S)) ⊗_{H_Ǧ} M` (`P`): the affine Hecke category `H_Ǧ` an
algebra object of DG categories `(𝒞, ν)`, `Coh(Loc_Ǧ(S,∂S))` a right and `M` a left `H_Ǧ`-module.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.7.1, prose.
Catalogue: rt-def-ramified-spectral-category. -/
noncomputable def ramifiedSpectralCategory {𝒞 : SSet.{u}} {ν : 𝒞.MonoidalData}
    {H : ν.AlgebraObject} {cohLoc : ν.RightModule H} {M : ν.LeftModule H}
    (P : ν.RelativeTensorProduct cohLoc M) : 𝒞 _⦋0⦌ :=
  P.obj

/-- For split `G`, `^L G = Ǧ ⋊[1] Gal ≃ Ǧ × Gal`; the projection to the connected part `^L G°`,
which the source renames `^L G` from then on.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.1, unnumbered, p. 24.
Catalogue: rt-not-reduction-langlands-dual-group-connected-component-renaming-. -/
def lGroupConnectedPart (Gv Gal : Type*) [Group Gv] [Group Gal] : Gv ⋊[1] Gal →* Gv :=
  (MonoidHom.fst Gv Gal).comp SemidirectProduct.mulEquivProd.toMonoidHom

end GeometricLanglands
