import Canon.Algebra.Lie.SLTwoTriple.Kostant
import Canon.Algebra.Lie.YangBaxter.Trichotomy
import Canon.AlgebraicGeometry.Stack.BunG.NilpotentCone
import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition.Lisse
import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.SpectralProjector
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.Algebra.Lie.Sl2

universe w v u u₀ u₁ u₂ u₃ u₄ u₅ v₄ v₅

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (p : X ⟶ S) {𝒢 : Over X} [GrpObj 𝒢] (A : HiggsCoefficient p 𝒢)

set_option linter.checkUnivs false in
/-- `Shv(U)`, `U ⊆ Bun_𝒢` a substack, pretriangulated, with `SS(F) ⊆ T*U ⊆ Higgs_𝒢` a substack,
invariant under isomorphism and shift, empty on zero objects, subadditive on triangles.
See more: ben-zvi-nadler-betti, Definition 4.2(1).
See more: agkrrv-restricted-variation, §0.7, unnumbered.
Catalogue: rt-def-nilpotent-sheaf. -/
structure Bun.Sheaves (U : ObjectProperty (Bun p 𝒢)) where
  /-- The category `Shv(U)`. -/
  Shv : Type w
  [category : Category.{v} Shv] [preadditive : Preadditive Shv] [hasZeroObject : HasZeroObject Shv]
  [hasShift : HasShift Shv ℤ] [shiftFunctor_additive : ∀ n : ℤ, (shiftFunctor Shv n).Additive]
  [pretriangulated : Pretriangulated Shv]
  /-- The singular support `SS(F) ⊆ T*U ⊆ Higgs_𝒢`. -/
  singSupp : Shv → ObjectProperty (HiggsStack p A)
  /-- `SS(F)` lies over `U`. -/
  singSupp_le (F : Shv) {a : HiggsStack p A} : singSupp F a → U a.toBun
  /-- `SS(F)` is a substack: stable under pullback. -/
  singSupp_of_hom (F : Shv) {a b : HiggsStack p A} (φ : a ⟶ b) : singSupp F b → singSupp F a
  singSupp_eq_of_iso {F G : Shv} (e : F ≅ G) : singSupp F = singSupp G
  singSupp_of_isZero {F : Shv} (hF : IsZero F) : singSupp F = ⊥
  singSupp_shift (F : Shv) (n : ℤ) : singSupp (F⟦n⟧) = singSupp F
  singSupp_le_sup (T : Pretriangulated.Triangle Shv)
    (hT : T ∈ Pretriangulated.distinguishedTriangles) :
    singSupp T.obj₂ ≤ singSupp T.obj₁ ⊔ singSupp T.obj₃

attribute [instance] Bun.Sheaves.category Bun.Sheaves.preadditive Bun.Sheaves.hasZeroObject
  Bun.Sheaves.hasShift Bun.Sheaves.shiftFunctor_additive Bun.Sheaves.pretriangulated

namespace Bun.Sheaves

variable {p A} {U : ObjectProperty (Bun p 𝒢)} (E : Bun.Sheaves.{w, v} p A U)

/-- A nilpotent sheaf: `F` with `SS(F) ⊆ Nilp` (for `𝒢` Iwahori, `N_{G,(X,x)}`).
See more: ben-zvi-nadler-betti, Definition 4.2(1).
See more: agkrrv-restricted-variation, §0.7, unnumbered.
See more: ben-zvi-nadler-betti, §4.5, unnumbered.
Catalogue: rt-def-nilpotent-sheaf, rt-def-nilpotent-sheaves-bung. -/
def nilpotent : ObjectProperty E.Shv := fun F => E.singSupp F ≤ globalNilpotentCone p A

/-- `ShvNilp(U) ⊆ Shv(U)`, the nilpotent sheaves (`ι` is Mathlib's `ObjectProperty.ι`).
See more: agkrrv-restricted-variation, §14.1.3-14.1.4.
Catalogue: rt-def-category-shvnilp-sheaves-nilpotent-singular-support. -/
abbrev NilpotentSheaf : Type w := E.nilpotent.FullSubcategory

section Projector

open scoped MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

variable {C : Type*} [Category C] [MonoidalCategory C] {N : Type*} [Category N]
  [MonoidalCategory.MonoidalLeftAction C N] [MonoidalCategory.MonoidalRightAction C N]
  (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) (unitZ : E.Shv ⥤ N)
  [unitZ.IsLeftAdjoint] [(oblvHecke (HeckeEigen.oblv β) unitZ).IsRightAdjoint]

/-- Beilinson's projector `P : Shv(Bun_G) → ShvNilp(Bun_G)`: `P^enh_Z` at `Z = LocSys^restr_Ǧ(X)`
(`HeckeEigen.spectralProjector`, `N = Shv(Bun_G) ⊗ QCoh(Z)`, `unitZ = Id ⊗ O_Z`), followed by the
input equivalence `e : Hecke(LocSys^restr, Shv) ≃ ShvNilp` (Prop. 13.3.9 / 15.4.4, under which
`(Id ⊗ Γ^!) ∘ oblv_{Hecke,Z}` is `ι`). A left inverse of `ι` (13.4.7); the right adjoint of `ι`
only under Conjecture 14.1.8 (Prop. 17.2.3).
See more: agkrrv-restricted-variation, §15.4.5-15.4.6.
See more: agkrrv-restricted-variation, §13.4.4, unnumbered.
Catalogue: rt-con-beilinson-s-spectral-projector. -/
def spectralProjector (e : HeckeEigen β ≌ E.NilpotentSheaf) : E.Shv ⥤ E.NilpotentSheaf :=
  HeckeEigen.spectralProjector β unitZ ⋙ e.functor

/-- Beilinson's projector as the endofunctor `ι ∘ P` of `Shv(Bun_G)` (Remark 15.4.6), a projector
onto `ShvNilp`.
See more: agkrrv-restricted-variation, §15.4.5-15.4.6.
Catalogue: rt-con-beilinson-s-spectral-projector. -/
def spectralProjectorEnd (e : HeckeEigen β ≌ E.NilpotentSheaf) : E.Shv ⥤ E.Shv :=
  E.spectralProjector β unitZ e ⋙ E.nilpotent.ι

end Projector

/-- The ind-constructible sheaves `Ind(Shv^constr) ⊆ Shv`: the least triangulated subcategory of
`Shv` with all coproducts that contains `Shv^constr`.
See more: glc-i-construction-functor, §0.3.1, unnumbered.
Catalogue: rt-def-restricted-automorphic-category. -/
def indConstructible (constr : ObjectProperty E.Shv) : ObjectProperty E.Shv :=
  sInf {Q | constr ≤ Q ∧ Q.IsClosedUnderIsomorphisms ∧ Q.IsTriangulated ∧
    ∀ J : Type v, Q.IsClosedUnderColimitsOfShape (Discrete J)}

/-- The restricted automorphic category `Shv^constr_{1/2,Nilp}(Bun_G) ⊆ Shv_{1/2,Nilp}(Bun_G)`
(Betti): the ind-constructible nilpotent sheaves.
See more: glc-i-construction-functor, §0.3.1, unnumbered.
Catalogue: rt-def-restricted-automorphic-category. -/
def restricted (constr : ObjectProperty E.Shv) : ObjectProperty E.Shv :=
  E.nilpotent ⊓ E.indConstructible constr

end Bun.Sheaves

end AlgebraicGeometry

namespace GeometricLanglands

open AlgebraicGeometry

variable {k : Type u₁} [CommRing k] {G : Type u₂} [Group G] {X : Type u₃} [TopologicalSpace X]

variable {S' X' : Scheme.{u}} {p : X' ⟶ S'} {𝒢 : Over X'} [GrpObj 𝒢] {A : HiggsCoefficient p 𝒢}
  {U : ObjectProperty (Bun p 𝒢)} (E : Bun.Sheaves.{w, v} p A U) [Linear k E.Shv]

variable (k G X) in
/-- An action of `Rep(Ǧ)^{⊗X-lisse}` on the nilpotent sheaves `ShvNilp(Bun_G)` to which given Hecke
functors give rise (Betti, `X` the analytic curve). For a finite set `I` the Hecke functors take a
representation of `Ǧ^I` and a sheaf on `Bun_G` to a sheaf on `Bun_G × X^I`. On nilpotent sheaves
they have to come from functors `K` with values in `Q I`, which stands for the category
`ShvNilp(Bun_G) ⊗ QLisse(X)^{⊗I}`: the external product `ext` embeds it into the sheaves on
`Bun_G × X^I`, and `fib` takes an object to the local system of its fibres on `X^I`. The action
consists of monoidal functors from `Rep(Ǧ^I)` to the local systems on `X^I` of endofunctors of
`ShvNilp(Bun_G)`, compatible over the finite sets `I`; its local systems are the fibres of the
values of `K`. These categories and functors are left to the user.
See more: agkrrv-restricted-variation, §14.2.7-14.2.9, unnumbered.
Catalogue: rt-con-hecke-action-action-rep-x-lisse-shvnilp. -/
structure LisseHeckeAction {Q : LocallyDiscrete FintypeCat.{u₀} → Type u₄}
    [∀ I, Category.{v₄} (Q I)] {ShvX : LocallyDiscrete FintypeCat.{u₀} → Type u₅}
    [∀ I, Category.{v₅} (ShvX I)] (Hecke : ∀ I, (repPowers k G).obj I ⥤ E.Shv ⥤ ShvX I)
    (ext : ∀ I, Q I ⥤ ShvX I) (fib : ∀ I : LocallyDiscrete FintypeCat.{u₀},
      Q I ⥤ FundamentalGroupoid (I.as → X) ⥤ E.NilpotentSheaf)
    extends BettiAction.{u₀} k G X E.NilpotentSheaf where
  /-- The Hecke functors give rise to the action. -/
  exists_fibres (I : LocallyDiscrete FintypeCat.{u₀}) :
    ∃ K : (repPowers k G).obj I ⥤ E.NilpotentSheaf ⥤ Q I,
      Nonempty (K ⋙ (Functor.whiskeringRight _ _ _).obj (ext I) ≅
        Hecke I ⋙ (Functor.whiskeringLeft _ _ _).obj E.nilpotent.ι) ∧
      Nonempty (K ⋙ (Functor.whiskeringRight _ _ _).obj (fib I) ≅
        app I ⋙ (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _) ⋙ flipFunctor _ _ _)

/-- `Shv^all(Bun_G)^{Hecke-loc.const.}`: the `F` with `H(V, F) ∈ Shv^all(Bun_G) ⊗
Shv^all_loc.const(X)`, the essential image of `e : Fun(Π₁(X), Shv) ↪ Shv(Bun_G × X)`, for all `V`.
See more: agkrrv-restricted-variation, Sect. 18.1.1, unnumbered.
Catalogue: rt-def-hecke-locally-constant-sheaves-bung. -/
def heckeLocallyConstant {Shv : Type*} [Category Shv] {ShvX : Type*} [Category ShvX]
    (H : Rep.{u₁} k G ⥤ Shv ⥤ ShvX) (e : (FundamentalGroupoid X ⥤ Shv) ⥤ ShvX) :
    ObjectProperty Shv :=
  heckeLisse H e.essImage

end GeometricLanglands

namespace LieAlgebra

variable {𝔤 : Type u₂} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-- A principal `sl₂`-triple `τ = (h, e, f)` of a complex Lie algebra `𝔤` with `h` and `e` in the
Borel subalgebra `𝔟`: the triple of `2ρ̌`, `p₁` and `p₋₁` in the source. The canonical subspace
`V^can` of `𝔟` depends on it and is the sum of the graded parts `τ.space i`.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 115.
Catalogue: rt-con-abstract-graded-vector-space-v-abs. -/
structure PrincipalTriple (𝔟 : LieSubalgebra ℂ 𝔤) where
  /-- The semisimple element `2ρ̌`. -/
  h : 𝔤
  /-- The nilpositive element `p₁`. -/
  e : 𝔤
  /-- The nilnegative element `p₋₁`. -/
  f : 𝔤
  isSl2Triple : IsSl2Triple h e f
  isPrincipalNilpotent : IsPrincipalNilpotent ℂ e
  h_mem : h ∈ 𝔟
  e_mem : e ∈ 𝔟

namespace PrincipalTriple

variable {𝔟 : LieSubalgebra ℂ 𝔤}

/-- The part `V^can_{τ,i}` of degree `i` of the canonical subspace of a triple `τ = (h, e, f)`: the
elements of `𝔟` that `ad e` kills and on which `ad h` is multiplication by `2i`.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 116.
Catalogue: rt-con-abstract-graded-vector-space-v-abs. -/
def space (τ : PrincipalTriple 𝔟) (i : ℤ) : Submodule ℂ 𝔟 where
  carrier := {x | ⁅τ.e, (x : 𝔤)⁆ = 0 ∧ ⁅τ.h, (x : 𝔤)⁆ = (2 * i : ℂ) • (x : 𝔤)}
  add_mem' {a b} ha hb := by
    change ⁅τ.e, (a + b : 𝔤)⁆ = 0 ∧ ⁅τ.h, (a + b : 𝔤)⁆ = (2 * i : ℂ) • (a + b : 𝔤)
    rw [lie_add, lie_add, ha.1, hb.1, ha.2, hb.2, smul_add, add_zero]
    exact ⟨rfl, rfl⟩
  zero_mem' := by simp
  smul_mem' c a ha := by
    change ⁅τ.e, c • (a : 𝔤)⁆ = 0 ∧ ⁅τ.h, c • (a : 𝔤)⁆ = (2 * i : ℂ) • c • (a : 𝔤)
    rw [lie_smul, lie_smul, ha.1, ha.2, smul_comm, smul_zero]
    exact ⟨rfl, rfl⟩

variable [FiniteDimensional ℂ 𝔤]

variable (𝔟) in
/-- The part of degree `i` of the abstract graded vector space `V^abs` of a Borel subalgebra `𝔟`:
the families of elements `v τ` of `V^can_{τ,i}`, one for each triple `τ`, that the adjoint action of
the Borel subgroup takes into each other. The exponentials of the elements of `𝔟` generate that
action, so `e^{ad x}` has to take `v τ` to `v τ'` for all `x ∈ 𝔟` for which it takes `τ` to `τ'`.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 116.
Catalogue: rt-con-abstract-graded-vector-space-v-abs. -/
def absSpace (i : ℤ) : Submodule ℂ (∀ τ : PrincipalTriple 𝔟, τ.space i) where
  carrier := {v | ∀ τ τ' : PrincipalTriple 𝔟, ∀ x ∈ 𝔟, expAdjoint x 1 τ.h = τ'.h →
    expAdjoint x 1 τ.e = τ'.e → expAdjoint x 1 τ.f = τ'.f →
      expAdjoint x 1 (v τ : 𝔟) = ((v τ' : 𝔟) : 𝔤)}
  add_mem' ha hb τ τ' x hx hh he hf := by
    simpa using congrArg₂ (· + ·) (ha τ τ' x hx hh he hf) (hb τ τ' x hx hh he hf)
  zero_mem' τ τ' x _ _ _ _ := by simp
  smul_mem' c v hv τ τ' x hx hh he hf := by
    simpa using congrArg (c • ·) (hv τ τ' x hx hh he hf)

end PrincipalTriple

end LieAlgebra
