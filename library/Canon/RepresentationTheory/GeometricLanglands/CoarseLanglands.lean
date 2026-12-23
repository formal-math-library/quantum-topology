import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.AlgebraicGeometry.IndCoh.EventuallyCoconnective
import Canon.RepresentationTheory.GeometricLanglands.LocSys.ContinuousVariation
import Canon.RepresentationTheory.GeometricLanglands.SpectralCategory
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Endomorphism

universe w x u₁ v₁ u₂ v₂ u' w' u
open CategoryTheory Limits AlgebraicGeometry Opposite

set_option linter.checkUnivs false

namespace GeometricLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {T : LocSysDomain k}

/-- `QC^!_N(Conn_Ǧ(X))`: the ind-coherent sheaves with nilpotent singular support on the stack of
`Ǧ`-torsors with a connection on `X`.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.2, unnumbered.
Catalogue: rt-con-indcoh-nilpotent-singular-support. -/
noncomputable abbrev LocSysSingularSupport.deRhamNilp {X : Over (Spec (CommRingCat.of k))}
    (D : LocSysSingularSupport (.deRham X) H) :
    (SSet.presheaves.{u} (D.cohNilp : SSet.{u + 1})).Subcomplex :=
  D.qcNilp

/-- The two forms of the Langlands correspondence: the ind-safe (homological) form, sheaves on `BG`
as `H_*(G)`-modules, and the ind-finite (cohomological) form, as `H^*(BG)`-modules.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §12.1, unnumbered, prose
and footnote 97.
Catalogue: rt-def-ind-finite-versus-ind-safe-forms-langlands-correspondence. -/
inductive LanglandsForm
  /-- The ind-safe (homological) form. -/ | indSafe
  /-- The ind-finite (cohomological) form. -/ | indFinite

/-- The spectral side of each form: the ind-coherent sheaves on `Loc_Ǧ` with nilpotent singular
support (ind-safe), or all of them (ind-finite).
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §12.1, unnumbered, prose
and footnote 97.
Catalogue: rt-def-ind-finite-versus-ind-safe-forms-langlands-correspondence. -/
noncomputable def LocSysSingularSupport.spectralSide (D : LocSysSingularSupport T H)
    (form : LanglandsForm) : SSet.{u + 1} :=
  match form with
  | .indSafe => D.qcNilp
  | .indFinite => D.indSupported ⊤

variable {HP HM : Type u} [CommRing HP] [HopfAlgebra k HP] [Algebra.Smooth k HP] [CommRing HM]
  [HopfAlgebra k HM]

/-- The nilpotent cone for a parabolic, in `Sing(LocSys_P̌)`: the pairs `(σ, A)` with `A` a nilpotent
section of `m̌*_σ ⊂ p̌*_σ`, the codirections that come from nilpotent ones of `LocSys_M̌`.
See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture*, §6.4.2.
Catalogue: rt-def-nilpglob-p-category-indcohnilpglob-p. -/
noncomputable def LeviQuotient.nilpGlob (L : LeviQuotient k HP HM)
    (D : LocSysSingularSupport T HP) : DerivedGeometry.Prestack.SupportCondition D.loc :=
  L.inverseImage D fun M => M.nilp

/-- The ind-coherent sheaves on `LocSys_P̌` with singular support in the nilpotent cone for the
parabolic.
See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture*, §6.4.2.
Catalogue: rt-def-nilpglob-p-category-indcohnilpglob-p. -/
noncomputable def LocSysSingularSupport.indCohNilpGlob (D : LocSysSingularSupport T HP)
    (L : LeviQuotient k HP HM) :
    (SSet.presheaves.{u} (D.cohSupported (L.nilpGlob D) : SSet.{u + 1})).Subcomplex :=
  D.indSupported (L.nilpGlob D)

variable {C : Type u₁} [Category.{v₁} C] {V : SSet.{u'}} {μ : V.MonoidalData}

/-- `X ↦ QC(X)`, `f ↦ f^*`, as a functor `Cᵒᵖ ⥤ SSet`.
See more: Gaitsgory, *Recent progress in geometric Langlands theory* (Séminaire Bourbaki), §3.4.4.
Catalogue: rt-def-glue-spec-glued-qcoh-conn-locsys. -/
@[simps]
def _root_.AlgebraicGeometry.SheafCategories.qcFunctor (S : SheafCategories.{w'} C V μ) :
    Cᵒᵖ ⥤ SSet.{u'} where
  obj X := (S.qc X).carrier
  map f := S.pullback f
  map_id := S.pullback_id
  map_comp := S.pullback_comp

/-- The relative de Rham prestack `(Y/Z)_dR = Y_dR ×_{Z_dR} Z` of `Y → Z` (`dR` a de Rham functor
with unit `η : Y → Y_dR`): its `QCoh` is `QCoh(Y)` with a connection along the fibres of `Y → Z`.
See more: Gaitsgory, *Recent progress in geometric Langlands theory* (Séminaire Bourbaki), §3.4.4.
Catalogue: rt-def-glue-spec-glued-qcoh-conn-locsys. -/
noncomputable def relativeDeRham (dR : C ⥤ C) (η : 𝟭 C ⟶ dR) (Z : C)
    [HasPullbacksAlong (η.app Z)] : Over Z ⥤ Over Z :=
  Over.post dR ⋙ Over.pullback (η.app Z)

/-- `QCoh^{conn/Z}(Y) = QCoh((Y/Z)_dR)`: for `Y = LocSys_P̌(X) → Z = LocSys_Ǧ(X)`, quasi-coherent
sheaves on `LocSys_P̌(X)` with a connection along the fibres of the map to `LocSys_Ǧ(X)`.
See more: Gaitsgory, *Recent progress in geometric Langlands theory* (Séminaire Bourbaki), §3.4.4.
Catalogue: rt-def-glue-spec-glued-qcoh-conn-locsys. -/
noncomputable def relativeConnectionQCoh (S : SheafCategories.{w'} C V μ) (dR : C ⥤ C)
    (η : 𝟭 C ⟶ dR) {Z : C} [HasPullbacksAlong (η.app Z)] (Y : Over Z) : SSet.DGCat.{w'} V μ :=
  S.qc (op ((relativeDeRham dR η Z).obj Y).left)

/-- The gluing diagram of `Glue(Ǧ)^spec` (its lax limit): `P̌ ↦ QCoh^{conn/LocSys_Ǧ}(LocSys_P̌)` on
the standard parabolics `I`, with `*`-pullbacks along `LocSys_P̌ → LocSys_P̌'` for `P̌ ⊆ P̌'`.
See more: Gaitsgory, *Recent progress in geometric Langlands theory* (Séminaire Bourbaki), §3.4.4.
Catalogue: rt-def-glue-spec-glued-qcoh-conn-locsys. -/
noncomputable def glueDiagram (S : SheafCategories.{w'} C V μ) (dR : C ⥤ C) (η : 𝟭 C ⟶ dR)
    {Z : C} [HasPullbacksAlong (η.app Z)] {I : Type*} [Category I] (P : I ⥤ Over Z) :
    Iᵒᵖ ⥤ SSet.{u'} :=
  (P ⋙ relativeDeRham dR η Z ⋙ Over.forget Z).op ⋙ S.qcFunctor

/-- `L^restr_{G,coarse} : D-mod_{1/2,Nilp}(Bun_G) → QCoh(LS_Ǧ)^restr`, the restriction of
`L = L_{G,coarse}` to `P = D-mod_{1/2,Nilp}(Bun_G)`, which it maps into `Q = QCoh(LS_Ǧ)^restr`.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture I: construction of the
functor*, §2.3.7.
Catalogue: rt-con-restricted-coarse-langlands-functor-l-restr-g-coarse. -/
def restrictedCoarseLanglands {A B : Type*} [Category A] [Category B] (P : ObjectProperty A)
    (Q : ObjectProperty B) (L : A ⥤ B) (h : ∀ X, P X → Q (L.obj X)) :
    P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ L) fun X => h X.1 X.2

end GeometricLanglands

namespace CategoryTheory.Triangulated.TStructure

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞]
  {𝒟 : Type u₂} [Category.{v₂} 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟]

/-- `t` is the natural t-structure on `IndCoh^*(L∇(H))`: `𝒞^{≤0}` is generated by the pushforwards
`ιᵢ(Dᵢ^{≤0})` along the closed embeddings `Sᵢ → L∇(H)` (`Dᵢ = IndCoh^*(Sᵢ)`).
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE*, §E.5.1.
Catalogue: rt-con-natural-t-structure-indcoh. -/
def IsNaturalIndCoh (t : TStructure 𝒞) {I : Type w} {D : I → Type u₂} [∀ i, Category.{v₂} (D i)]
    [∀ i, Preadditive (D i)] [∀ i, HasZeroObject (D i)] [∀ i, HasShift (D i) ℤ]
    [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
    (tD : ∀ i, TStructure (D i)) (ι : ∀ i, D i ⥤ 𝒞) : Prop :=
  t.IsGeneratedByConnectiveImages.{w} tD ι

/-- The t-structure on `𝒟 = IndCoh^*(Hecke^{spec,loc}_H)` through the comonadic left adjoint
`L : 𝒟 ⥤ 𝒞 = IndCoh^*(L∇(H))` of the projection: `𝒟^{≤0} = L⁻¹(𝒞^{≤0})`, `𝒟^{≥0} = L⁻¹(𝒞^{≥0})`.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE*, §E.5.2.
Catalogue: rt-con-t-structure-indcoh-via-t-exact-comonad. -/
def IsInducedByComonadic (tD : TStructure 𝒟) (tC : TStructure 𝒞) (L : 𝒟 ⥤ 𝒞) : Prop :=
  ∀ X, (tD.le 0 X ↔ tC.le 0 (L.obj X)) ∧ (tD.ge 0 X ↔ tC.ge 0 (L.obj X))

end CategoryTheory.Triangulated.TStructure

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- `Frob` on the `R`-points of `LocSys^restr_Ǧ(X)`, transported from `Frob_X^*` on `QLisse(X)`,
restriction along `φ = Frob_*` on the fundamental groupoid `Γ`: `F ↦ φ ⋙ F`. Here `φ` is continuous
on the groups of loops, and `LocSys^restr_Ǧ(X)` consists of the local systems of restricted
variation for their topologies.
See more: Arinkin et al., *The stack of local systems with restricted variation*, §24.1.1.
Catalogue: rt-con-frobenius-automorphism-locsysrestr. -/
def restrictedVariationFrobenius [TopologicalSpace k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    {Γ : Type x} [Groupoid Γ] [∀ x : Γ, TopologicalSpace (x ⟶ x)] (φ : Γ ⥤ Γ)
    (hφ : ∀ x : Γ, Continuous fun γ : x ⟶ x => φ.map γ) (R : CommAlgCat.{u} k) :
    ComplementaryLemmas.RestrictedLocalSystem G Γ R ⥤ ComplementaryLemmas.RestrictedLocalSystem G Γ R :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj φ)
    fun F V _ _ _ ρ x v =>
      ComplementaryLemmas.finiteContinuousMaps_comp (hφ x) (F.property V ρ (φ.obj x) v)

variable {k₀ k₁ : Type u} [Field k₀] [Field k₁] [Algebra k₀ k₁]

/-- `Gal(k₁/k₀)` acting on `Spec k₁` over `Spec k₀` on the left, `σ ↦ Spec(σ⁻¹)`.
See more: Deligne, *La conjecture de Weil. II*, (5.2.3).
Catalogue: rt-con-galois-action. -/
noncomputable def galoisSpecAut :
    (k₁ ≃ₐ[k₀] k₁) →* Aut (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k₀ k₁)))) where
  toFun σ := Over.isoMk (Scheme.Spec.mapIso σ.symm.toRingEquiv.toCommRingCatIso.op) (by
    simp only [Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op,
      Over.mk_hom, ← Spec.map_comp]
    congr 1; ext a; exact σ.symm.commutes a)
  map_one' := Aut.ext (Over.OverMorphism.ext (by
    change Spec.map _ = 𝟙 _
    rw [← Spec.map_id]; congr 1))
  map_mul' σ τ := Aut.ext (Over.OverMorphism.ext (by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]; congr 1))

/-- `Gal(k₁/k₀)` acting on `X₁ = X₀ ×_{k₀} k₁` on the left, `σ ↦ 1 × Spec(σ⁻¹)`.
See more: Deligne, *La conjecture de Weil. II*, (5.2.3).
Catalogue: rt-con-galois-action. -/
noncomputable def galoisAction (X₀ : Over (Spec (.of k₀))) :
    (k₁ ≃ₐ[k₀] k₁) →* Aut (pullback (Spec.map (CommRingCat.ofHom (algebraMap k₀ k₁))) X₀.hom) :=
  ((Over.pullback X₀.hom ⋙ Over.forget X₀.left).mapAut _).comp galoisSpecAut

/-- The Galois action on `A(X₁)` by transport of structure, for a functor `A : Scheme ⥤ 𝒟`.
See more: Deligne, *La conjecture de Weil. II*, (5.2.3).
Catalogue: rt-con-galois-action. -/
noncomputable def galoisActionOn {𝒟 : Type*} [Category 𝒟] (A : Scheme.{u} ⥤ 𝒟)
    (X₀ : Over (Spec (.of k₀))) : (k₁ ≃ₐ[k₀] k₁) →*
      Aut (A.obj (pullback (Spec.map (CommRingCat.ofHom (algebraMap k₀ k₁))) X₀.hom)) :=
  (A.mapAut _).comp (galoisAction X₀)

end AlgebraicGeometry
