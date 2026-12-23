import Canon.AlgebraicGeometry.FundamentalGroup.Arithmetic
import Canon.AlgebraicGeometry.Perverse.LocalMonodromy
import Canon.NumberTheory.LocalField.TameInertia
import Canon.RepresentationTheory.GeometricLanglands.Relative.SphericalVariety
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {H Hv : Type u} [CommRing H] [HopfAlgebra k H] [CommRing Hv]
  [HopfAlgebra k Hv] {ι Λ Λv : Type*} [Finite ι] [AddCommGroup Λ] [AddCommGroup Λv]
  [Module.Finite ℤ Λ] [Module.Finite ℤ Λv]

/-- The standing players of geometric Langlands: `k` algebraically closed of characteristic `0`,
`X` a smooth projective (equivalently proper) connected curve over `k`, `G` a (split) reductive
group over `k`, and `Ǧ` its Langlands dual group over `k`, whose root datum is the dual of `G`'s.
See more: glc-ii-kac-moody-fle, §0.4.1, unnumbered (prose), p. 13.
Catalogue: rt-not-standing-players-k-x-g. -/
structure IsGeometricLanglandsSetting (X : Over (Spec (.of k)))
    (G : HopfAlgebra.SplitReductiveGroup k H ι Λ Λv)
    (Gv : HopfAlgebra.SplitReductiveGroup k Hv ι Λv Λ) : Prop where
  isAlgClosed : IsAlgClosed k
  charZero : CharZero k
  isProper : IsProper X.hom
  smoothOfRelativeDimension : SmoothOfRelativeDimension 1 X.hom
  connectedSpace : ConnectedSpace X.left
  rootDatum_dual : Gv.rootDatum = G.rootDatum.flip

namespace Scheme.EtaleFundamentalGroup

variable {U : Scheme.{u}} {K Ks : Type u} [Field K] [Field Ks] [Algebra K Ks] [IsSepClosed Ks]

/-- The action of `Gal(Ks/K)` on `π₁(U, ξ̄)` through a trait `ξ : Spec K → U`, with
`ξ̄ : Spec Ks → Spec K → U`: `σ` acts on the fibre `Hom_U(ξ̄, Y)` by `y ↦ Spec(σ) ≫ y`.
See more: laumon-1987-fourier-weil, §2.2.2, unnumbered, p. 156.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
def ofTraitGalois (ξ : Spec (.of K) ⟶ U) : (Ks ≃ₐ[K] Ks) →*
    EtaleFundamentalGroup U ⟨Ks, Spec.map (CommRingCat.ofHom (algebraMap K Ks)) ≫ ξ⟩ where
  toFun σ := Functor.isoWhiskerLeft (MorphismProperty.Over.forget _ ⊤ U) (coyoneda.mapIso
    (Over.isoMk (Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op) (by
      dsimp
      rw [← Category.assoc, ← Spec.map_comp]
      congr 2
      ext x
      simp only [Iso.op_hom, RingEquiv.toCommRingCatIso_hom, AlgEquiv.toRingEquiv_toRingHom,
        Quiver.Hom.unop_op, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, RingHom.coe_comp,
        RingHom.coe_coe, Function.comp_apply, AlgEquiv.commutes])).op)
  map_one' := by
    apply Iso.ext; ext Y y
    exact Over.OverMorphism.ext
      ((congrArg (· ≫ y.left) (Spec.map_id (CommRingCat.of Ks))).trans (Category.id_comp _))
  map_mul' σ τ := by
    apply Iso.ext; ext Y y
    have e := (congrArg (· ≫ y.left) (Spec.map_comp (CommRingCat.ofHom (τ : Ks →+* Ks))
      (CommRingCat.ofHom (σ : Ks →+* Ks)))).trans (Category.assoc _ _ _)
    exact Over.OverMorphism.ext e

/-- The restriction `π₁(U, x̄) → π₁^P(U, x̄) = Aut(F_x̄|_P)` to a class `P` of finite étale covers,
by whiskering along the inclusion. For `P` the covers tame along `ξ_∞` (resp. along `ξ_0`, `ξ_∞`)
and `U = G_m` it is `π₁(G_m) → π₁(G_m)^{tame,∞}` (resp. `π₁(G_m)^{tame,0,∞}`).
See more: laumon-1987-fourier-weil, §2.2.2, unnumbered, p. 156.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
def toRestricted (P : ObjectProperty U.FiniteEtale) (x : U.GeometricPoint) :
    EtaleFundamentalGroup U x →* Aut (P.ι ⋙ FiniteEtale.fiberFunctor x) :=
  ((Functor.whiskeringLeft _ _ (Type u)).obj P.ι).mapAut (FiniteEtale.fiberFunctor x)

/-- The functoriality `π₁^{P'}(X, x̄) → π₁^P(S, f(x̄))` of restricted fundamental groups along
`f : X ⟶ S`, for classes with `f* P ⊆ P'` (`h`): `EtaleFundamentalGroup.map` restricted to `P`,
whiskering along `f* : P ⥤ P'` and transporting along `F_x̄ ∘ f* ≅ F_{f(x̄)}`. For
`f : G_m ⊗ k̄ ⟶ G_m` and the tame classes it maps the diagram over `k̄` to the diagram over `k`.
See more: laumon-1987-fourier-weil, §2.2.2, unnumbered, p. 156.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
def mapRestricted {X S : Scheme.{u}} (f : X ⟶ S) (x : X.GeometricPoint)
    (P : ObjectProperty S.FiniteEtale) (P' : ObjectProperty X.FiniteEtale)
    (h : ∀ Y, P Y → P' ((MorphismProperty.Over.pullback (@IsFinite ⊓ @Etale) ⊤ f).obj Y)) :
    Aut (P'.ι ⋙ FiniteEtale.fiberFunctor x) →* Aut (P.ι ⋙ FiniteEtale.fiberFunctor (x.map f)) :=
  (Functor.isoWhiskerLeft P.ι (Functor.isoWhiskerLeft (MorphismProperty.Over.forget _ ⊤ S)
      ((Over.mapPullbackAdj f).compCoyonedaIso.app (op (Over.mk x.hom))).symm :
        MorphismProperty.Over.pullback (@IsFinite ⊓ @Etale) ⊤ f ⋙ FiniteEtale.fiberFunctor x ≅
          FiniteEtale.fiberFunctor (x.map f)) :
      P'.lift (P.ι ⋙ MorphismProperty.Over.pullback _ ⊤ f) (fun Y => h Y.1 Y.2) ⋙ P'.ι ⋙
          FiniteEtale.fiberFunctor x ≅
        P.ι ⋙ FiniteEtale.fiberFunctor (x.map f)).conjAut.toMonoidHom.comp
    (((Functor.whiskeringLeft _ _ (Type u)).obj
      (P'.lift (P.ι ⋙ MorphismProperty.Over.pullback _ ⊤ f) (fun Y => h Y.1 Y.2))).mapAut
        (P'.ι ⋙ FiniteEtale.fiberFunctor x))

variable (Ks) in
/-- A finite étale cover `Y → U` is tamely ramified along the trait `ξ : Spec K → U` (`K` the
fraction field of the henselian `A`) if the wild inertia `P = Gal(Ks/K^tame)`
(`HenselianLocalRing.wildInertiaGroup A K Ks`, Laumon §2.1.1) acts trivially on its fibre at `ξ̄`.
See more: laumon-1987-fourier-weil, §2.2.2, unnumbered, p. 156.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
def IsTameAlong (A : Type u) [CommRing A] [HenselianLocalRing A] [Algebra A K] [Algebra A Ks]
    [IsScalarTower A K Ks] [IsSepClosure K Ks] (ξ : Spec (.of K) ⟶ U) :
    ObjectProperty U.FiniteEtale := fun Y =>
  ∀ σ ∈ HenselianLocalRing.wildInertiaGroup A K Ks, ∀ y, (ofTraitGalois ξ σ).hom.app Y y = y

/-- The comparison `ζ^{0,∞} : π₁(ξ̄)^{tame} = Gal(Ks/K)/P → π₁^P(U, ξ̄)`, the map `σ ↦ σ|_P`, for
a class `P` of covers on whose fibres the wild inertia `P = Gal(Ks/K^tame)`
(`HenselianLocalRing.wildInertiaGroup A K Ks`, normal) acts trivially (`h`).
See more: laumon-1987-fourier-weil, §2.2.2, unnumbered, p. 156.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
def ofTameGalois (A : Type u) [CommRing A] [HenselianLocalRing A] [Algebra A K] [Algebra A Ks]
    [IsScalarTower A K Ks] [IsSepClosure K Ks] (ξ : Spec (.of K) ⟶ U)
    (P : ObjectProperty U.FiniteEtale)
    (h : HenselianLocalRing.wildInertiaGroup A K Ks ≤
      ((toRestricted P _).comp (ofTraitGalois ξ)).ker) :
    (Ks ≃ₐ[K] Ks) ⧸ HenselianLocalRing.wildInertiaGroup A K Ks →*
      Aut (P.ι ⋙ FiniteEtale.fiberFunctor
        ⟨Ks, Spec.map (CommRingCat.ofHom (algebraMap K Ks)) ≫ ξ⟩) :=
  QuotientGroup.lift _ ((toRestricted P _).comp (ofTraitGalois ξ)) h

end Scheme.EtaleFundamentalGroup

end AlgebraicGeometry

namespace SphericalVariety

variable {D N : Type*} [AddCommGroup N]

/-- `C_X`: the multiset of the valuations `v d` of the colors `d` of even sphere type, counted
with multiplicity, since distinct colors may have the same valuation.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3-4.3.4, unnumbered (prose), p. 89-90.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
def evenSphereColors [Fintype D] (v : D → N) (even : D → Prop) [DecidablePred even] :
    Multiset N :=
  (Finset.univ.filter even).val.map v

variable {ι M : Type*} [AddCommGroup M] (P : RootPairing ι ℤ M N) (b : P.Base)

/-- The coroot ordering on `X_*(A_X)`: `v̌₁ ≤ v̌₂` iff the difference `v̌₂ - v̌₁` is a
non-negative integral combination of positive coroots of the root pairing of `Ǧ_X` (whose
coroots lie in `X_*(A_X)`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3-4.3.4, unnumbered (prose), p. 89-90.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
def CorootLE (v₁ v₂ : N) : Prop :=
  v₂ - v₁ ∈ AddSubmonoid.closure (P.coroot '' {i | b.IsPos i})

/-- `D_X`: the dominant `W_X`-translates of elements of `C`, as a set. `W_X` is generated by the
coreflections; dominant means `⟨α, v̌⟩ ≥ 0` for the simple roots `α`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3-4.3.4, unnumbered (prose), p. 89-90.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
def dominantTranslates (C : Multiset N) : Set N :=
  {v | (∀ i ∈ b.support, 0 ≤ P.root' i v) ∧
    ∃ c ∈ C, ∃ g ∈ Subgroup.closure (Set.range P.coreflection), g c = v}

/-- `D_X^max`: the elements of `S` (for `S = D_X`) maximal for the coroot ordering.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3-4.3.4, unnumbered (prose), p. 89-90.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
def corootMaximal (S : Set N) : Set N :=
  {v | v ∈ S ∧ ∀ v' ∈ S, CorootLE P b v v' → v' = v}

end SphericalVariety
