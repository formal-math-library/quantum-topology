import Canon.RepresentationTheory.Smooth.OrthogonalSet
import Canon.AlgebraicGeometry.Toric.Basic
import Canon.RepresentationTheory.Smooth.Unramified
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Geometry.Convex.Cone.Dual
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.LinearAlgebra.Trace

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry CartesianMonoidalCategory
  TensorProduct

namespace RootPairing

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (L : Set ι)

/-- The image of the coroot `α_i^∨` in `Λ_M^0 = X^*(Z(M̂)/Z(Ĝ))`: the root `α_i^∨` of `Ĝ`
restricted to `Z(M̂)/Z(Ĝ)`.
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-toric-variety-associated-to-the-weyl-fan. -/
def leviCoroot (i : ι) : P.leviCorootKernel L :=
  ⟨Submodule.Quotient.mk (P.coroot i), LinearMap.mem_ker.2 <| by
    rw [← Submodule.mkQ_apply, Submodule.factor_mk]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, rfl⟩)⟩

variable [Module.Free ℤ (P.leviCorootKernel L)] [Module.Finite ℤ (P.leviCorootKernel L)]

/-- The cone `σ_Ψ = {v ∈ X_*(Z(M̂)/Z(Ĝ))_ℝ | ⟨α^∨, v⟩ ≥ 0 for α ∈ Ψ}` of the Weyl fan for the
parabolic with roots `Ψ` (for `L = ∅`: the Weyl fan in `X_*(Â/Z(Ĝ))_ℝ`).
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-toric-variety-associated-to-the-weyl-fan. -/
def leviWeylCone (Ψ : Set ι) :
    PointedCone ℝ (ℝ ⊗[ℤ] Module.Dual ℤ (P.leviCorootKernel L)) :=
  PointedCone.dual LinearMap.id
    ((fun i => PointedCone.dualPairing (Module.Dual.eval ℤ _ (P.leviCoroot L i))) '' Ψ)

/-- The Weyl fan of `(G, M)`: a fan whose cones are the `σ_Ψ`, `Ψ` parabolic with `L ⊆ Ψ`
(`Q ∈ F(M)`); for `L = ∅` the Weyl fan of `Â/Z(Ĝ)`, with a cone for each `P ∈ F(A)`.
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-toric-variety-associated-to-the-weyl-fan. -/
structure LeviWeylFan extends PointedCone.Fan (Module.Dual ℤ (P.leviCorootKernel L)) where
  cones_eq : (cones : Set (PointedCone ℝ (ℝ ⊗[ℤ] Module.Dual ℤ (P.leviCorootKernel L)))) =
    P.leviWeylCone L '' {Ψ | (∃ b : P.Base, b.IsParabolicRootSet Ψ) ∧ L ⊆ Ψ}

variable {P L} (F : P.LeviWeylFan L)

/-- `Y_M = Y^G_M`: the toric variety over `ℂ` of the fan of the `σ_Q`, `Q ∈ F(M)`, for the torus
`Z(M̂)/Z(Ĝ)`.
See more: clay-harmonic-analysis-trace-formula, §23.2, unnumbered.
Catalogue: nt-con-the-toric-variety-y-m-for-z-m-z-adjoint-case. -/
abbrev LeviWeylFan.toricVariety [HasColimit (F.chartDiagram ℂ)] : Over (Spec (.of ℂ)) :=
  F.toricVarietyOver ℂ

/-- `V = V^G`: the toric variety over `ℂ` of the Weyl fan, for the torus `Â/Z(Ĝ)` (`M = A`).
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-toric-variety-associated-to-the-weyl-fan. -/
abbrev weylFanVariety [Module.Free ℤ (P.leviCorootKernel ∅)]
    [Module.Finite ℤ (P.leviCorootKernel ∅)] (F : P.LeviWeylFan ∅) [HasColimit (F.chartDiagram ℂ)] :
    Over (Spec (.of ℂ)) :=
  F.toricVariety

variable (P L)

/-- `Z(M̂) = Spec ℂ[Λ_M]`, the centre of `M̂`, as a commutative group scheme over `ℂ`.
See more: clay-harmonic-analysis-trace-formula, §23.2, unnumbered.
Catalogue: nt-con-the-toric-variety-y-m-for-a-general-split-group-g-via-g0. -/
abbrev leviCenter : Mon (Over (Spec (.of ℂ))) :=
  (bialgSpec (CommRingCat.of ℂ)).obj
    (op (CommBialgCat.of ℂ (AddMonoidAlgebra ℂ (N ⧸ Submodule.span ℤ (P.coroot '' L)))))

/-- `X^*(Z(M̂)/Z(Ĝ)) → X^*(Z(M̂))`: `Hom(Hom(Λ_M^0, ℤ), ℤ) ≅ Λ_M^0 ⊆ Λ_M`.
See more: clay-harmonic-analysis-trace-formula, §23.2, unnumbered.
Catalogue: nt-con-the-toric-variety-y-m-for-a-general-split-group-g-via-g0. -/
def leviCenterCharacterMap : Module.Dual ℤ (Module.Dual ℤ (P.leviCorootKernel L)) →ₗ[ℤ]
    N ⧸ Submodule.span ℤ (P.coroot '' L) :=
  (P.leviCorootKernel L).subtype ∘ₗ (Module.evalEquiv ℤ (P.leviCorootKernel L)).symm.toLinearMap

/-- The surjection `Z(M̂) ↠ Z(M̂)/Z(Ĝ)` onto the torus of `Y_M`, as a morphism of monoid schemes.
See more: clay-harmonic-analysis-trace-formula, §23.2, unnumbered.
Catalogue: nt-con-the-toric-variety-y-m-for-a-general-split-group-g-via-g0. -/
def leviCenterToTorusMon : P.leviCenter L ⟶ (bialgSpec (CommRingCat.of ℂ)).obj (op
    (CommBialgCat.of ℂ
      (AddMonoidAlgebra ℂ (Module.Dual ℤ (Module.Dual ℤ (P.leviCorootKernel L)))))) :=
  (bialgSpec (CommRingCat.of ℂ)).map (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom ℂ
    (P.leviCenterCharacterMap L).toAddMonoidHom)).op

/-- The surjection `Z(M̂) ↠ Z(M̂)/Z(Ĝ) = T_{Hom(Λ_M^0, ℤ)}`.
See more: clay-harmonic-analysis-trace-formula, §23.2, unnumbered.
Catalogue: nt-con-the-toric-variety-y-m-for-a-general-split-group-g-via-g0. -/
def leviCenterToTorus : (P.leviCenter L).X ⟶ splitTorus ℂ (Module.Dual ℤ (P.leviCorootKernel L)) :=
  (P.leviCenterToTorusMon L).hom

/-- `Z(M̂) ↠ Z(M̂)/Z(Ĝ)` is a morphism of monoid schemes.
See more: clay-harmonic-analysis-trace-formula, §23.2, unnumbered.
Catalogue: nt-con-the-toric-variety-y-m-for-a-general-split-group-g-via-g0. -/
instance isMonHom_leviCenterToTorus : IsMonHom (P.leviCenterToTorus L) :=
  inferInstanceAs (IsMonHom (P.leviCenterToTorusMon L).hom)

/-- The character `χ^n ∈ Γ(Z(M̂), 𝒪) = ℂ[Λ_M]` of `n ∈ Λ_M`.
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v. -/
def leviCharacter (n : N ⧸ Submodule.span ℤ (P.coroot '' L)) : Γ((P.leviCenter L).X.left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ (N ⧸ Submodule.span ℤ (P.coroot '' L))))).inv
    (AddMonoidAlgebra.single n 1)

/-- `Z_M = Hom(Λ_M/X_*(A_M), ℂ^×)`, `X_*(A_M) = {x ∈ X_*(A) | ⟨α, x⟩ = 0, α ∈ R_M}` mapped to `Λ_M`.
See more: clay-harmonic-analysis-trace-formula, §23.5, eq. (23.5.3).
Catalogue: nt-def-the-finite-abelian-group-z-m. -/
abbrev dualDerivedCenter : Type :=
  Multiplicative ((N ⧸ Submodule.span ℤ (P.coroot '' L)) ⧸
    (P.rootVanishingSubspace L).map (Submodule.span ℤ (P.coroot '' L)).mkQ) →* ℂˣ

end RootPairing

namespace AlgebraicGeometry

variable {S : Scheme.{0}}

/-- `(h ≫ f)^*L ≅ (h ≫ g)^*L`, the pullback along `h` of `φ : f^*L ≅ g^*L`.
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v. -/
def Scheme.Modules.pullbackMapIsoComp {X Y Z : Scheme.{0}} {f g : Y ⟶ X} {L : X.Modules}
    (φ : (Scheme.Modules.pullback f).obj L ≅ (Scheme.Modules.pullback g).obj L) (h : Z ⟶ Y) :
    (Scheme.Modules.pullback (h ≫ f)).obj L ≅ (Scheme.Modules.pullback (h ≫ g)).obj L :=
  (Scheme.Modules.pullbackComp h f).symm.app L ≪≫ (Scheme.Modules.pullback h).mapIso φ ≪≫
    (Scheme.Modules.pullbackComp h g).app L

open MonObj in
/-- A `G`-equivariant line bundle on `X`: an invertible `𝒪_X`-module `L` with a linearisation
`φ : a^*L ≅ pr₂^*L` satisfying the cocycle `(μ × 1)^*φ = pr₂₃^*φ ∘ (1 × a)^*φ` on `G × G × X`.
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v. -/
structure EquivariantLineBundle (G : Over S) [MonObj G] (X : Over S) [ModObj G X] where
  /-- The underlying `𝒪_X`-module. -/
  L : X.left.Modules
  isInvertible : ∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧
    Nonempty (L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
  /-- The linearisation `a^*L ≅ pr₂^*L`. -/
  linearization : (Scheme.Modules.pullback (ModObj.smul (M := G) (X := X)).left).obj L ≅
    (Scheme.Modules.pullback (snd G X).left).obj L
  cocycle : Scheme.Modules.pullbackMapIsoComp linearization ((α_ G G X).inv ≫ μ[G] ▷ X).left =
    (Scheme.Modules.pullbackCongr (by
        have h := ModObj.mul_smul (M := G) X
        dsimp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft,
          selfLeftAction_actionAssocIso, selfLeftAction_actionHomRight] at h
        rw [← Over.comp_left, ← Over.comp_left, Category.assoc, h, Iso.inv_hom_id_assoc])).app L ≪≫
      Scheme.Modules.pullbackMapIsoComp linearization (G ◁ ModObj.smul (M := G) (X := X)).left ≪≫
      (Scheme.Modules.pullbackCongr (by
        rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
        rfl)).app L ≪≫
      Scheme.Modules.pullbackMapIsoComp linearization (snd G (G ⊗ X)).left ≪≫
      (Scheme.Modules.pullbackCongr (by
        rw [← Over.comp_left, ← Over.comp_left, Category.assoc, whiskerRight_snd,
          associator_inv_snd])).app L

variable {G : Over S} [MonObj G] {X : Over S} [ModObj G X]

variable (G) in
/-- A `ℂ`-point (an `S`-point) `x` of `X` is fixed by `G`: `g · x = x`, i.e. `G → G × X → X` is
`G → S → X`.
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v. -/
def IsFixedPoint (x : 𝟙_ (Over S) ⟶ X) : Prop :=
  ((ρ_ G).inv ≫ G ◁ x).left ≫ (ModObj.smul (M := G) (X := X)).left = (toUnit G ≫ x).left

/-- The automorphism of the pullback of `L` along `G → S → X` induced by the linearisation at a
fixed point `x` (the action of `G` on the fibre `L_x`).
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v. -/
def EquivariantLineBundle.fixedPointAut (E : EquivariantLineBundle G X) (x : 𝟙_ (Over S) ⟶ X)
    (hx : IsFixedPoint G x) :
    (Scheme.Modules.pullback (toUnit G ≫ x).left).obj E.L ≅
      (Scheme.Modules.pullback (toUnit G ≫ x).left).obj E.L :=
  (Scheme.Modules.pullbackCongr hx.symm).app E.L ≪≫
    Scheme.Modules.pullbackMapIsoComp E.linearization ((ρ_ G).inv ≫ G ◁ x).left ≪≫
    (Scheme.Modules.pullbackCongr (by
      rw [← Over.comp_left, Category.assoc, whiskerLeft_snd,
        ← Category.assoc, toUnit_unique ((ρ_ G).inv ≫ snd G _) (toUnit G)])).app E.L

/-- `G` acts on the fibre of `L` at the fixed point `x` by `c ∈ Γ(G, 𝒪_G)`. The action of `g` on
the line is `L_x → L_{gx} = L_x`, the INVERSE of the linearisation's `φ_(g,x) : L_{gx} → L_x`, so
`(E.fixedPointAut x hx).inv` multiplies every global section by `c` (`φ = χ^n` gives `c = χ^{-n}`).
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v. -/
def EquivariantLineBundle.HasFixedPointCharacter (E : EquivariantLineBundle G X)
    (x : 𝟙_ (Over S) ⟶ X) (hx : IsFixedPoint G x) (c : Γ(G.left, ⊤)) : Prop :=
  ∀ s : Γ((Scheme.Modules.pullback (toUnit G ≫ x).left).obj E.L, ⊤),
    Scheme.Modules.Hom.app (E.fixedPointAut x hx).inv ⊤ s = c • s

/-- Isomorphism of equivariant line bundles: `e : L ≅ L'` with `pr₂^*e ∘ φ = φ' ∘ a^*e`.
See more: clay-harmonic-analysis-trace-formula, §23.8.
Catalogue: nt-def-the-group-e-pic-z-m-y-m-of-equivariant-line-bundles. -/
def EquivariantLineBundle.IsIsomorphic (E E' : EquivariantLineBundle G X) : Prop :=
  ∃ e : E.L ≅ E'.L, E.linearization ≪≫ (Scheme.Modules.pullback (snd G X).left).mapIso e =
    (Scheme.Modules.pullback (ModObj.smul (M := G) (X := X)).left).mapIso e ≪≫ E'.linearization

variable (G X) in
/-- `Pic_G(X)`, e.g. `E = Pic_{Z(M̂)}(Y_M)`: isomorphism classes of `G`-equivariant line bundles
(the underlying set; the group law ⊗ is not defined here).
See more: clay-harmonic-analysis-trace-formula, §23.8.
Catalogue: nt-def-the-group-e-pic-z-m-y-m-of-equivariant-line-bundles. -/
def EquivariantPic : Type 1 :=
  Quot (EquivariantLineBundle.IsIsomorphic (G := G) (X := X))

/-- `K(X)`: the Grothendieck group of coherent (quasi-coherent, finite type) `𝒪_X`-modules,
`[F₂] = [F₁] + [F₃]` for `0 → F₁ → F₂ → F₃ → 0` exact.
See more: clay-harmonic-analysis-trace-formula, §24.5, eq. (24.5.1)-(24.5.2).
Catalogue: nt-con-pullback-and-pushforward-maps-between-k-v-and-k-y-m. -/
abbrev Scheme.CoherentKGroup (X : Scheme.{0}) : Type 1 :=
  FreeAbelianGroup {F : X.Modules // SheafOfModules.IsQuasicoherent F ∧
      SheafOfModules.IsFiniteType F} ⧸
    AddSubgroup.closure {x | ∃ (T : ShortComplex X.Modules) (h₁ : _) (h₂ : _) (h₃ : _),
      T.ShortExact ∧ x = .of ⟨T.X₂, h₂⟩ - .of ⟨T.X₁, h₁⟩ - .of ⟨T.X₃, h₃⟩}

/-- The class `[F] ∈ K(X)` of a coherent `𝒪_X`-module.
See more: clay-harmonic-analysis-trace-formula, §24.5, eq. (24.5.1)-(24.5.2).
Catalogue: nt-con-pullback-and-pushforward-maps-between-k-v-and-k-y-m. -/
def Scheme.CoherentKGroup.mk {X : Scheme.{0}} (F : X.Modules)
    (hF : SheafOfModules.IsQuasicoherent F ∧ SheafOfModules.IsFiniteType F) : X.CoherentKGroup :=
  QuotientAddGroup.mk (FreeAbelianGroup.of ⟨F, hF⟩)

/-- `i^* : K(X) → K(Y)` and `i_* : K(Y) → K(X)` for a closed immersion `i` (`i_M : Y_M → V`):
`i^*[E] = [i^*E]` for `E` locally free of finite rank, `i_*[F] = [i_*F]` for coherent `F`.
See more: clay-harmonic-analysis-trace-formula, §24.5, eq. (24.5.1)-(24.5.2).
Catalogue: nt-con-pullback-and-pushforward-maps-between-k-v-and-k-y-m. -/
structure Scheme.KTheoryMaps {Y X : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] where
  /-- `i^* : K(X) → K(Y)`. -/
  pullback : X.CoherentKGroup →+ Y.CoherentKGroup
  /-- `i_* : K(Y) → K(X)`. -/
  pushforward : Y.CoherentKGroup →+ X.CoherentKGroup
  pullback_mk : ∀ (F : X.Modules) (hF) (hF'), (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ n : ℕ,
      Nonempty (F.restrict U.ι ≅ ∐ fun _ : Fin n =>
        (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules))) →
    pullback (.mk F hF) = .mk ((Scheme.Modules.pullback i).obj F) hF'
  pushforward_mk : ∀ (F : Y.Modules) (hF) (hF'),
    pushforward (.mk F hF) = .mk ((Scheme.Modules.pushforward i).obj F) hF'

/-- `E_P : K(X) → ℤ`, pushforward to a point: `[F] ↦ Σ_n (-1)^n dim_ℂ Hⁿ(X, F)`, `Hⁿ = RⁿΓ(X, -)`.
See more: clay-harmonic-analysis-trace-formula, §24.5, eq. (24.5.4).
Catalogue: nt-def-holomorphic-sheaf-euler-characteristic. -/
structure Scheme.EulerCharHom (X : Over (Spec (.of ℂ)))
    [EnoughInjectives (SheafOfModules.{0} X.left.ringCatSheaf)] where
  /-- The homomorphism `K(X) → ℤ`. -/
  toHom : X.left.CoherentKGroup →+ ℤ
  map_mk : ∀ (F : X.left.Modules) (hF), toHom (.mk F hF) =
    letI : (SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).Additive :=
      inferInstanceAs (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op ⊤)).Additive
    GradedObject.eulerChar (ComplexShape.up ℕ) fun n =>
      (ModuleCat.restrictScalars (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop).hom :
        ℂ →+* X.left.ringCatSheaf.obj.obj (op ⊤))).obj
        (((SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).rightDerived n).obj F)

end AlgebraicGeometry

namespace RootPairing.LeviWeylFan

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} {L : Set ι}
  [Module.Free ℤ (P.leviCorootKernel L)] [Module.Finite ℤ (P.leviCorootKernel L)]
  (F : P.LeviWeylFan L) [HasColimit (F.chartDiagram ℂ)]
  [∀ Y : Over (Spec (CommRingCat.of ℂ)), PreservesColimit (F.chartDiagramOver ℂ) (tensorLeft Y)]

/-- The action of `Z(M̂)` on `Y_M` through `Z(M̂) ↠ Z(M̂)/Z(Ĝ)` (for `L = ∅`: `Â` on `V`).
See more: clay-harmonic-analysis-trace-formula, §23.2, unnumbered.
Catalogue: nt-con-the-toric-variety-y-m-for-a-general-split-group-g-via-g0. -/
@[instance_reducible]
noncomputable instance centerAction : ModObj (P.leviCenter L).X F.toricVariety :=
  Mod.scalarRestriction (P.leviCenterToTorus L) (F.toricVarietyOver ℂ)

/-- `Z(M̂)` acts by `χ^n`, `n ∈ Λ_M`, on the fibre of `E` at each fixed point of the chart `U_σ`,
`σ = σ_Ψ` (for `L = ∅`, `Ψ` the roots of `B`: `x_B = n`); ⸤acts⸥ is the action `L_x → L_{gx}`,
the inverse of the linearisation (`EquivariantLineBundle.HasFixedPointCharacter`).
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v. -/
def HasFixedPointCharacter (E : EquivariantLineBundle (P.leviCenter L).X F.toricVariety)
    (Ψ : Set ι) (n : N ⧸ Submodule.span ℤ (P.coroot '' L)) : Prop :=
  ∀ (h : P.leviWeylCone L Ψ ∈ F.cones) (y : 𝟙_ _ ⟶ (F.chartDiagramOver ℂ).obj ⟨_, h⟩)
    (hx : IsFixedPoint (P.leviCenter L).X (y ≫ F.chartι ℂ ⟨_, h⟩)),
    E.HasFixedPointCharacter _ hx (P.leviCharacter L n)

/-- The fixed-point characters `Ψ ↦ x_Ψ ∈ Λ_M` of `E` (`B ↦ x_B ∈ X_*(A)` for `V`): the
characters by which `Z(M̂)` acts on the fibres, i.e. of the inverse linearisation.
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered.
Catalogue: nt-con-fixed-point-characters-of-an-equivariant-line-bundle-on-v. -/
def fixedPointCharacter (E : EquivariantLineBundle (P.leviCenter L).X F.toricVariety)
    (Ψ : Set ι) : N ⧸ Submodule.span ℤ (P.coroot '' L) :=
  Classical.epsilon (F.HasFixedPointCharacter E Ψ)

end RootPairing.LeviWeylFan

namespace RootPairing.LeviWeylFan

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Module.Free ℤ (P.leviCorootKernel ∅)] [Module.Finite ℤ (P.leviCorootKernel ∅)]
  (F : P.LeviWeylFan ∅) [HasColimit (F.chartDiagram ℂ)]
  [∀ Y : Over (Spec (CommRingCat.of ℂ)), PreservesColimit (F.chartDiagramOver ℂ) (tensorLeft Y)]

/-- `E = L(g₁,g₂;µ)`: for opposite `B, B̄` and `µ_B` the `B`-dominant `W`-conjugate of `µ`,
`x_B = µ_B − H_B(g₂) + H_{B̄}(g₁)` (`H_B = harishChandraMap A U_B K H`), `x_B` the character by
which `Â` acts on the fibre at the fixed point of `U_B` (`LeviWeylFan.HasFixedPointCharacter`).
See more: clay-harmonic-analysis-trace-formula, §23.1, unnumbered (preceding eq. 23.1.2).
Catalogue: nt-con-the-line-bundle-l-g1-g2-on-v. -/
def IsWeightLineBundle (E : EquivariantLineBundle (P.leviCenter ∅).X F.toricVariety)
    {Gp : Type*} [Group Gp] (A K : Subgroup Gp) (U : P.Base → Subgroup Gp)
    (H : A →* Multiplicative N) (μ : N) (g₁ g₂ : Gp) : Prop :=
  ∀ b b' : P.Base, (∀ i, b'.IsPos i ↔ ¬ b.IsPos i) → ∀ ν : N,
    (∃ w ∈ Subgroup.closure (Set.range P.coreflection), w μ = ν) → b.IsDominantCocharacter ν →
    F.HasFixedPointCharacter E {i | b.IsPos i} (Submodule.Quotient.mk
      (ν - Subgroup.harishChandraMap A (U b) K H g₂ + Subgroup.harishChandraMap A (U b') K H g₁))

end RootPairing.LeviWeylFan

/-- The Lefschetz number `EP(s, H^•) = Σ_i (-1)^i tr(s | Hⁱ)` (for `Hⁱ = Hⁱ(Y_M, 𝓜)` with its
`Z(M̂)`-action: `EP(s, 𝓜)`; `EP(1, 𝓜) = EP(𝓜)`).
See more: clay-harmonic-analysis-trace-formula, equations (23.5.1)-(23.5.2).
Catalogue: nt-not-equivariant-lefschetz-euler-characteristic. -/
def Representation.lefschetzNumber {Γ : Type*} [Monoid Γ] {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (ρ : ∀ i, Representation ℂ Γ (V i))
    (s : Γ) : ℂ :=
  ∑ᶠ i, (-1 : ℂ) ^ i * LinearMap.trace ℂ (V i) (ρ i s)
