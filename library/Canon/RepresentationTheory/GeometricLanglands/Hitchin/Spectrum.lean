import Canon.Algebra.Vertex.FieldTheory.Basic
import Canon.AlgebraicGeometry.Stack.BunG.PicardFunctor
import Canon.RepresentationTheory.GeometricLanglands.HalfForm
import Canon.RepresentationTheory.GeometricLanglands.Hitchin.Quantization
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Wakimoto
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.WakimotoCritical
import Canon.RepresentationTheory.GeometricLanglands.Oper.FeiginFrenkel
import Mathlib.Algebra.Vertex.VertexOperator
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic

universe u v w

noncomputable section

open CategoryTheory TensorProduct

namespace AlgebraicGeometry

variable (O Ω : Type*) [CommRing O] [AddCommGroup Ω] [Module O Ω]

/-- The local Hitchin space `Hitch_x = Ω^{⊗d₁} × ⋯ × Ω^{⊗d_r}` over `O = O_x`, `Ω = ω_{O_x}`,
for `d₁, …, d_r` the degrees of the fundamental invariant polynomials of `G`.
See more: gaitsgory-seminar-notes-2009, §2.8, unnumbered.
Catalogue: rt-def-local-hitchin-space-point. -/
abbrev localHitchinSpace {r : ℕ} (d : Fin r → ℕ) : Type _ := (i : Fin r) → ⨂[O]^(d i) Ω

/-- `Hitch_x = Ω × Ω^{⊗2} × ⋯ × Ω^{⊗n}` for `G = GL_n`.
See more: gaitsgory-seminar-notes-2009, §2.8, unnumbered.
Catalogue: rt-def-local-hitchin-space-point. -/
abbrev localHitchinSpaceGL (n : ℕ) : Type _ := localHitchinSpace O Ω fun i : Fin n ↦ i.val + 1

end AlgebraicGeometry

namespace Subalgebra

variable {k D : Type*} [CommRing k] [Ring D] [Algebra k D] (A : Subalgebra k D) (σ : A →ₐ[k] k)

/-- The D-module `F_σ = D ⊗_A k = D / D·ker σ` attached to the point `σ ∈ Spec A` of a
subalgebra `A ⊆ D = Γ(Z, D_Z)` (a QCIS).
See more: gaitsgory-seminar-notes-2009, §2.2, unnumbered.
Catalogue: rt-con-d-module-attached-point-spectrum-qcis. -/
abbrev pointModule : Type _ := D ⧸ Submodule.span D (Subtype.val '' (RingHom.ker σ : Set A))

end Subalgebra

namespace ModuleCat

variable {Γ : Type v} {D : Type u} [CommRing Γ] [Ring D] (ζ : Γ →+* D)

/-- The balancing relations `ζ(a) ⊗ m - 1 ⊗ a m` in `D ⊗_ℤ M`.
See more: frenkel-lectures-langlands-cft, p. 113, prose, unnumbered.
Catalogue: rt-con-functor-fun-op-lg-modules-d-h-modules-bun-g. -/
def baseChangeBalancingRelations (M : Type w) [AddCommGroup M] [Module Γ M] : Set (D ⊗[ℤ] M) :=
  {x | ∃ (a : Γ) (m : M), x = ζ a ⊗ₜ m - 1 ⊗ₜ (a • m)}

/-- The functor `M ↦ D ⊗_Γ M` from `Γ`-modules to `D`-modules along `ζ : Γ → D`; for
`Γ = Fun Op_{^L𝔤}(X)` and `ζ` the composite of (9.15) `Fun Op_{^L𝔤}(X) ≅ Γ(Bun_G, D'_{-h^∨})`
with the inclusion of global sections, the functor to `D'_{-h^∨}`-modules on `Bun_G`.
See more: frenkel-lectures-langlands-cft, p. 113, prose, unnumbered.
Catalogue: rt-con-functor-fun-op-lg-modules-d-h-modules-bun-g. -/
def baseChangeAlong : ModuleCat.{w} Γ ⥤ ModuleCat.{max u w} D where
  obj M := ModuleCat.of D ((D ⊗[ℤ] M) ⧸ Submodule.span D (baseChangeBalancingRelations ζ M))
  map {M N} f := ModuleCat.ofHom <| Submodule.mapQ _ _
    (TensorProduct.AlgebraTensorModule.lTensor D D f.hom.toAddMonoidHom.toIntLinearMap) <|
    Submodule.span_le.mpr <| by
      rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨a, f.hom m, by
        simp only [TensorProduct.AlgebraTensorModule.coe_lTensor, map_sub, LinearMap.lTensor_tmul,
          AddMonoidHom.coe_toIntLinearMap, LinearMap.toAddMonoidHom_coe, map_smul]⟩
  map_id M := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    TensorProduct.AlgebraTensorModule.ext fun a m ↦ by
      simp only [ModuleCat.hom_id, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
        Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
        TensorProduct.AlgebraTensorModule.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap,
        LinearMap.toAddMonoidHom_coe, LinearMap.id_coe, id_eq, LinearMap.id_comp]
  map_comp f f' := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    TensorProduct.AlgebraTensorModule.ext fun a m ↦ by
      simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
        Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
        TensorProduct.AlgebraTensorModule.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap,
        LinearMap.toAddMonoidHom_coe]

variable (k V L : Type*) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup L] [Module k L]
  (ι : SymmetricAlgebra k L →+* D) (s : Module.Dual k V ≃ₗ[k] L)

/-- The Fourier–Mukai functor restricted to `O`-modules supported on `H⁰(X, Ω) ⊂ Loc_1`:
`M ↦ D ⊗_{D_Jac} M` from `Fun H⁰(X, Ω) = Sym(V^*)`-modules (`V = H⁰(X, Ω)`) to `D`-modules on
`Jac`, through `Sym(V^*) ≅ Sym(L) = D_Jac` (`L = H¹(X, O)`, Serre duality `s`) and `ι : D_Jac → D`.
See more: frenkel-lectures-langlands-cft, §4.5, formula (4.9), p. 56.
Catalogue: rt-con-fourier-mukai-transform-restricted-o-modules-supported-h-0-l. -/
abbrev fourierMukaiRestricted :
    ModuleCat.{w} (SymmetricAlgebra k (Module.Dual k V)) ⥤ ModuleCat.{max u w} D :=
  baseChangeAlong (ι.comp (SymmetricAlgebra.lift (SymmetricAlgebra.ι k L ∘ₗ s.toLinearMap)))

end ModuleCat

namespace MulAction

variable (Gr T GO Y : Type*) [Group Gr] [MulAction Grᵐᵒᵖ T] [Group GO] [MulAction Gr Y]
  [MulAction GO Y] [SMulCommClass GO Gr Y]

/-- The action `g · [t, y] = [t, g y]` of `G(O)` on the twist `T ×^{G_gr(O)} Y`, for a `G(O)`-action
on `Y` commuting with the `G_gr(O)`-action.
See more: ben-zvi-sakellaridis-venkatesh-relative, §15.1.2, unnumbered.
Catalogue: rt-con-spin-twisted-local-stacks-bun-x-g-bun-x-g. -/
instance twistMulAction : MulAction GO (Twist Gr T Y) where
  smul g := Quotient.map (fun p ↦ (p.1, g • p.2)) fun _ _ ⟨h, h₁, h₂⟩ ↦
    ⟨h, h₁, by rw [h₂, smul_comm g h]⟩
  one_smul x :=
    Quotient.inductionOn x fun p ↦ congrArg (Quotient.mk _) (Prod.ext rfl (one_smul _ _))
  mul_smul g g' x :=
    Quotient.inductionOn x fun p ↦ congrArg (Quotient.mk _) (Prod.ext rfl (mul_smul g g' _))

/-- The spin-twisted local stack `Bun^X_G(D, D*) = X_F/G_O ×^{G_gr(O)} K^{1/2}(O)^×` (for
`Y = X(F)`, `T = K^{1/2}(O)^×`, `GO = G(O)`, `Gr = G_gr(O)`), as the action groupoid of `G(O)` on
the twist; for `Y = X(O)` it is `Bun^X_G(D)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §15.1.2, unnumbered.
Catalogue: rt-con-spin-twisted-local-stacks-bun-x-g-bun-x-g. -/
abbrev spinTwistedLocalStack : Type _ := ActionCategory GO (Twist Gr T Y)

variable {Gr T GO Y} {Y' : Type*} [MulAction Gr Y'] [MulAction GO Y'] [SMulCommClass GO Gr Y']

/-- The map `T ×^{G_gr(O)} Y → T ×^{G_gr(O)} Y'`, `[t, y] ↦ [t, f y]`, induced by a
`G_gr(O)`-equivariant `f : Y → Y'`; for `X(O) → X(F)`, the map `i` on points.
See more: ben-zvi-sakellaridis-venkatesh-relative, §15.1.2, unnumbered.
Catalogue: rt-con-spin-twisted-local-stacks-bun-x-g-bun-x-g. -/
def Twist.map (f : Y →[Gr] Y') : Twist Gr T Y → Twist Gr T Y' :=
  Quotient.map (fun p ↦ (p.1, f p.2)) fun _ _ ⟨h, h₁, h₂⟩ ↦ ⟨h, h₁, by rw [h₂, map_smul]⟩

/-- The functor `i : Bun^X_G(D) → Bun^X_G(D, D*)` (for `f : X(O) → X(F)`) between spin-twisted
local stacks induced by a `G_gr(O)`- and `G(O)`-equivariant `f : Y → Y'`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §15.1.2, unnumbered.
Catalogue: rt-con-spin-twisted-local-stacks-bun-x-g-bun-x-g. -/
def spinTwistedLocalStack.map (f : Y →[Gr] Y') (hf : ∀ (g : GO) (y : Y), f (g • y) = g • f y) :
    spinTwistedLocalStack Gr T GO Y ⥤ spinTwistedLocalStack Gr T GO Y' where
  obj x := ActionCategory.objEquiv GO _ (Twist.map f x.back)
  map {x y} g := ⟨g.val, by
    have hg : (g.val : GO) • x.back = y.back := g.property
    change (g.val : GO) • Twist.map f x.back = Twist.map f y.back
    rw [← hg]
    generalize x.back = z
    exact Quotient.inductionOn z fun p ↦ by
      change Quotient.mk _ _ = Quotient.mk _ _
      exact Quotient.sound
        ⟨1, by simp only [MulOpposite.op_one, one_smul], by simp only [hf, one_smul]⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end MulAction

namespace VertexOperator

/-- A canonical vertex algebra structure on `W = Ind Fun(U[[t]])`: a vertex algebra on `W` for
which the identification `e u : W ≃ M^g` with the vertex algebra `A₀` on `M^g = Ind Fun(N₊[[t]])`
is an isomorphism of vertex algebras for every point `u` of the `N₊`-torsor `U`, hence independent
of `N₊ ≅ U`.
See more: frenkel-langlands-loop-groups, §5.4.2, p. 145, prose.
Catalogue: rt-con-canonical-vertex-algebra-structure-ind-fun-independent-n-u. -/
structure TorsorStateField {k V W U : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (A₀ : VertexAlgebra k V) (e : U → W ≃ₗ[k] V)
    extends VertexAlgebra k W where
  /-- Every mode of `Y` is the transport of the corresponding mode of `A₀` along `e u`. -/
  transport (u : U) (w w' : W) (n : ℤ) :
    e u (HVertexOperator.coeff (Y w) n w') = HVertexOperator.coeff (A₀.Y (e u w)) n (e u w')
  /-- The vacuum is the transport of that of `A₀` along every `e u`. -/
  transport_vacuum (u : U) : e u vacuum = A₀.vacuum
  /-- The translation is the transport of that of `A₀` along every `e u`. -/
  transport_translation (u : U) : (e u).toLinearMap ∘ₗ translation = A₀.translation ∘ₗ e u

end VertexOperator

namespace CategoryTheory.ObjectProperty

variable {C C₁ C₂ : Type*} [Category C] [Category C₁] [Category C₂]

/-- `(ĝ-mod^{IP}_{crit,reg})_trans`: the objects of `C` sent into `P` by the chain
`C ≌ C₁ ≌ C₂`, where `C₁` is a category of critical-level D-modules on `Gr_G`, `C₂` is its
rewriting through `Rep B̌`, and `P` is a property of objects of `C₂` (also built from
`D-mod_crit(Gr_G …)`).
See more: glc-iii-parabolic-induction, §F.2.5.
Catalogue: rt-con-explicit-description-trans-via-borel-factorization. -/
def borelTransverse (e₁ : C ≌ C₁) (e₂ : C₁ ≌ C₂) (P : ObjectProperty C₂) : ObjectProperty C :=
  P.inverseImage (e₁.trans e₂).functor

end CategoryTheory.ObjectProperty

namespace MonoidHom

variable {E G : Type*} [Group E] [Group G] (π : E →* G) (Zfin : Subgroup E) [Zfin.Normal]

/-- The intermediate isogeny `G^fin = G̃/Z^fin → G` (resp. `T^fin = T̃/Z^fin → T`) through which
the cover `π : G̃ → G` factors, for `Z^fin ⊆ Z = ker π` the finite part of the kernel.
See more: heinloth-uniformization-g-bundles, §5, unnumbered, prose following Claim 12.
Catalogue: rt-con-intermediate-isogenies-t-fin-g-fin. -/
def intermediateIsogeny (h : Zfin ≤ π.ker) : E ⧸ Zfin →* G := QuotientGroup.lift Zfin π h

end MonoidHom
