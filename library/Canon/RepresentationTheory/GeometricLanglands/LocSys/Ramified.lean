import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Canon.AlgebraicGeometry.Stack.LocalSystem.Moduli
import Canon.RepresentationTheory.GeometricLanglands.Oper.Miura
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.LinearAlgebra.Projectivization.Action

noncomputable section

universe w v u₁ v₁ u

open CategoryTheory TensorProduct
open scoped PowerSeries LinearAlgebra.Projectivization MatrixGroups

namespace AlgebraicGeometry.PrincipalBundle

variable (G : Type*) [Group G] (k A B : Type u) [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [MulSemiringAction G B]
  [SMulCommClass G A B]

/-- The flat connections on `P = Spec B → Spec A`: connections `∇ ∈ Conn(P)` (splittings of the
Atiyah sequence) with zero curvature, `[∇δ, ∇δ'] = ∇[δ, δ']` on the invariant vector fields of `P`
(the second components agree automatically). Locally `∇ = d + Σ Aᵢ dzᵢ`, flat iff
`∂ᵢAⱼ - ∂ⱼAᵢ + [Aᵢ, Aⱼ] = 0`.
See more: frenkel-langlands-loop-groups, §1.2.4, unnumbered, p. 29.
Catalogue: rt-def-flat-connection-principal-bundle. -/
def flatConnections : Set (Derivation k A A →ₗ[A] atiyahAlgebra G k A B) :=
  {c | c ∈ connections G k A B ∧
    ∀ δ δ' : Derivation k A A, (c ⁅δ, δ'⁆).1.1 = ⁅(c δ).1.1, (c δ').1.1⁆}

variable {k A B}

/-- A `ℂ*`-equivariant principal bundle `P = Spec B → Spec A`: the `ℂ*`-action on `Spec A` is the
`ℕ`-grading `𝒜` of `A`, the one on `P` a `ℤ`-grading `ℬ` of `B`; `π` is equivariant (`A → B`
preserves degrees) and the action commutes with that of `G` (`G` preserves degrees).
See more: ginzburg-perverse-loop-group, §7.2, unnumbered (p. 78, prose).
Catalogue: rt-con-c-equivariant-principal-g-bundles-spec-associated-bundle-fun. -/
structure IsGradedEquivariant (𝒜 : ℕ → Submodule k A) (ℬ : ℤ → Submodule k B) [GradedAlgebra 𝒜]
    [GradedAlgebra ℬ] : Prop where
  algebraMap_mem (n : ℕ) (a : A) : a ∈ 𝒜 n → algebraMap A B a ∈ ℬ n
  smul_mem (g : G) (n : ℤ) (b : B) : b ∈ ℬ n → g • b ∈ ℬ n

variable {G} {V : Type u} [AddCommGroup V] [Module k V]

variable (A B) in
/-- The sections `Γ_P(V) = Γ(Spec A, P ×^G V) = (B ⊗ V)^G` of the bundle associated with a
representation `ρ`: the `G`-invariants of `B ⊗_k V` under `g ⊗ ρ g` (equivariant maps `P → V`), an
`A`-module.
See more: ginzburg-perverse-loop-group, §7.2, unnumbered (p. 78, prose).
Catalogue: rt-con-c-equivariant-principal-g-bundles-spec-associated-bundle-fun. -/
def associatedSections (ρ : Representation k G V) : Submodule A (B ⊗[k] V) :=
  ⨅ g : G, LinearMap.ker (AlgebraTensorModule.map (MulSemiringAction.toAlgHom A B g).toLinearMap
    (ρ g) - LinearMap.id)

variable (A) in
/-- The degree `n` part `Γ_P(V)_n = Γ_P(V) ∩ (B_n ⊗ V)` of the graded `A`-module `Γ_P(V)`, for the
grading `ℬ` of `B` by the weights of `ℂ*` on `P`.
See more: ginzburg-perverse-loop-group, §7.2, unnumbered (p. 78, prose).
Catalogue: rt-con-c-equivariant-principal-g-bundles-spec-associated-bundle-fun. -/
def associatedSectionsDeg (ρ : Representation k G V) (ℬ : ℤ → Submodule k B) (n : ℤ) :
    Submodule k (B ⊗[k] V) :=
  (associatedSections A B ρ).restrictScalars k ⊓
    LinearMap.range (TensorProduct.map (ℬ n).subtype LinearMap.id)

variable (A B) in
/-- The associated-bundle functor `Γ_P` on morphisms: a `G`-map `φ : V → W` (intertwining `ρ` and
`σ`) acts on sections by `id_B ⊗ φ`, `Γ_P(φ) : Γ_P(V) → Γ_P(W)`, an `A`-linear map.
See more: ginzburg-perverse-loop-group, §7.2, unnumbered (p. 78, prose).
Catalogue: rt-con-c-equivariant-principal-g-bundles-spec-associated-bundle-fun. -/
def associatedSectionsMap {W : Type u} [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (φ : ρ.IntertwiningMap σ) :
    associatedSections A B ρ →ₗ[A] associatedSections A B σ :=
  (AlgebraTensorModule.map LinearMap.id φ.toLinearMap).restrict fun x hx => by
    simp only [associatedSections, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero] at hx ⊢
    intro g
    conv_rhs => rw [← hx g]
    rw [← LinearMap.comp_apply (AlgebraTensorModule.map _ _), ← AlgebraTensorModule.map_comp,
      ← LinearMap.comp_apply (AlgebraTensorModule.map _ _), ← AlgebraTensorModule.map_comp]
    simp only [LinearMap.comp_id, LinearMap.id_comp, φ.isIntertwining' g]

end AlgebraicGeometry.PrincipalBundle

namespace AlgebraicGeometry

/-- The universal flat line bundle `P` on `Loc_1` (Betti model, `Λ = π₁(Jac) = H₁(X, ℤ)`,
`Loc_1 = Spec k[Λ]`): the tautological character `Λ → k[Λ]ˣ`, `λ ↦ e^λ`, the monodromy of the
flat connection of `P` along `Jac`. Its restriction to the point `χ : k[Λ] → R` of `Loc_1` is `χ`.
See more: frenkel-lectures-langlands-cft, §4.4, p. 52-53, prose.
Catalogue: rt-con-universal-bundle. -/
def universalFlatLineBundle (k : Type u) [CommRing k] (Λ : Type u) [AddCommGroup Λ] :
    Multiplicative Λ →* (AddMonoidAlgebra k Λ)ˣ :=
  (AddMonoidAlgebra.of k Λ).toHomUnits

variable {C : Type u₁} [Category.{v₁} C]

/-- The stack of ramified local systems, built from `Loc_Ǧ(S)` and `Z` over `Loc_Ǧ(∂S)`, on
`c`-points, for the boundary `i : T → S` (`T = ∂S = S¹`) and ramification `π : Z → Loc_Ǧ(T)`:
triples of a local system `L` on `S`, a point `z ∈ Z(c)` and an isomorphism `i^* L ≅ π(z)`
(the comma category).
See more: ben-zvi-nadler-betti, §3.7.1, prose.
Catalogue: rt-def-stack-ramified-g-local-systems. -/
abbrev RamifiedLocalSystems (G : C ⥤ GrpCat.{v}) {S T : Type w} [TopologicalSpace S]
    [TopologicalSpace T] (i : C(T, S)) (Z : C ⥤ Cat.{max w v, max w v})
    (π : Z ⟶ bettiLocalSystems G T) (c : C) : Type _ :=
  Comma ((Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map i) :
    ((bettiLocalSystems G S).obj c) ⥤ ((bettiLocalSystems G T).obj c)) (π.app c).toFunctor

/-- The morphisms of `Loc_Ǧ(S, ∂S, Z)(c)`: pairs `L → L'`, `z → z'` compatible with the boundary
isomorphisms `i^* L ≅ π(z)`, `i^* L' ≅ π(z')` (those of the comma category).
See more: ben-zvi-nadler-betti, §3.7.1, prose.
Catalogue: rt-def-stack-ramified-g-local-systems. -/
instance RamifiedLocalSystems.instCategory (G : C ⥤ GrpCat.{v}) {S T : Type w}
    [TopologicalSpace S] [TopologicalSpace T] (i : C(T, S)) (Z : C ⥤ Cat.{max w v, max w v})
    (π : Z ⟶ bettiLocalSystems G T) (c : C) : Category (RamifiedLocalSystems G i Z π c) :=
  commaCategory

/-- The prestack `Loc_Ǧ(S, ∂S, Z) = Loc_Ǧ(S) ×_{Loc_Ǧ(∂S)} Z`, `c ↦ Loc_Ǧ(S, ∂S, Z)(c)` (the comma
category): `f : c ⟶ c'` acts on `L`, `z` and `i^* L → π(z)` through `Loc_Ǧ(S)(f)`, `Z(f)` and
`Loc_Ǧ(∂S)(f)` (restriction along `i` commutes with `Loc_Ǧ(f)` on the nose, and the naturality of
`π` gives the boundary square). A strict functor `C ⥤ Cat`.
See more: ben-zvi-nadler-betti, §3.7.1, prose.
Catalogue: rt-def-stack-ramified-g-local-systems. -/
def ramifiedLocalSystemsPrestack (G : C ⥤ GrpCat.{v}) {S T : Type w} [TopologicalSpace S]
    [TopologicalSpace T] (i : C(T, S)) (Z : C ⥤ Cat.{max w v, max w v})
    (π : Z ⟶ bettiLocalSystems G T) : C ⥤ Cat.{max w v, max w v} :=
  have mapId : ∀ {A B T : Type (max w v)} [Category.{max w v} A] [Category.{max w v} B]
      [Category.{max w v} T] {L : A ⥤ T} {R : B ⥤ T} {F₁ : A ⥤ A} {F₂ : B ⥤ B} {F : T ⥤ T}
      (hα : F₁ ⋙ L = L ⋙ F) (hβ : R ⋙ F = F₂ ⋙ R), F₁ = 𝟭 A → F₂ = 𝟭 B → F = 𝟭 T →
      Comma.map (eqToHom hα) (eqToHom hβ) = 𝟭 (Comma L R) := by
    intro A B T _ _ _ L R F₁ F₂ F hα hβ h₁ h₂ h
    subst h₁ h₂ h
    refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y φ => ?_)
    · cases X
      simp only [Comma.map, Functor.id_obj, Functor.comp_obj, eqToHom_refl, NatTrans.id_app,
        Functor.id_map, Category.comp_id, Category.id_comp]
    · ext
      · simp only [Comma.comp_left]
        rw [Comma.eqToHom_left, Comma.eqToHom_left]
        simp only [eqToHom_refl, Comma.map_obj_left, Functor.id_obj, Comma.map_map_left,
          Functor.id_map, Category.comp_id, Category.id_comp]
      · simp only [Comma.comp_right]
        rw [Comma.eqToHom_right, Comma.eqToHom_right]
        simp only [eqToHom_refl, Comma.map_obj_right, Functor.id_obj, Comma.map_map_right,
          Functor.id_map, Category.comp_id, Category.id_comp]
  have mapComp : ∀ {A B T A' B' T' A'' B'' T'' : Type (max w v)} [Category.{max w v} A]
      [Category.{max w v} B] [Category.{max w v} T] [Category.{max w v} A']
      [Category.{max w v} B'] [Category.{max w v} T'] [Category.{max w v} A'']
      [Category.{max w v} B''] [Category.{max w v} T''] {L : A ⥤ T} {R : B ⥤ T} {L' : A' ⥤ T'}
      {R' : B' ⥤ T'} {L'' : A'' ⥤ T''} {R'' : B'' ⥤ T''} {F₁ : A ⥤ A'} {F₂ : B ⥤ B'}
      {F : T ⥤ T'} {F₁' : A' ⥤ A''} {F₂' : B' ⥤ B''} {F' : T' ⥤ T''} {F₁'' : A ⥤ A''}
      {F₂'' : B ⥤ B''} {F'' : T ⥤ T''} (hα : F₁ ⋙ L' = L ⋙ F) (hβ : R ⋙ F = F₂ ⋙ R')
      (hα' : F₁' ⋙ L'' = L' ⋙ F') (hβ' : R' ⋙ F' = F₂' ⋙ R'') (hα'' : F₁'' ⋙ L'' = L ⋙ F'')
      (hβ'' : R ⋙ F'' = F₂'' ⋙ R''), F₁'' = F₁ ⋙ F₁' → F₂'' = F₂ ⋙ F₂' → F'' = F ⋙ F' →
      Comma.map (eqToHom hα'') (eqToHom hβ'') =
        Comma.map (eqToHom hα) (eqToHom hβ) ⋙ Comma.map (eqToHom hα') (eqToHom hβ') := by
    intro A B T A' B' T' A'' B'' T'' _ _ _ _ _ _ _ _ _ L R L' R' L'' R'' F₁ F₂ F F₁' F₂' F'
      F₁'' F₂'' F'' hα hβ hα' hβ' hα'' hβ'' h₁ h₂ h
    subst h₁ h₂ h
    refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y φ => ?_)
    · cases X
      simp only [Comma.map, Functor.comp_obj, Functor.comp_map, eqToHom_app, Functor.map_comp,
        eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · ext
      · simp only [Comma.map_obj_left, Functor.comp_obj, Comma.map_map_left, Functor.comp_map,
          Comma.comp_left, Comma.eqToHom_left, eqToHom_refl, Category.comp_id, Category.id_comp]
      · simp only [Comma.map_obj_right, Functor.comp_obj, Comma.map_map_right, Functor.comp_map,
          Comma.comp_right, Comma.eqToHom_right, eqToHom_refl, Category.comp_id, Category.id_comp]
  { obj c := Cat.of (RamifiedLocalSystems G i Z π c)
    map f := (Comma.map (F₁ := ((bettiLocalSystems G S).map f).toFunctor)
      (F₂ := (Z.map f).toFunctor) (F := ((bettiLocalSystems G T).map f).toFunctor)
      (eqToHom rfl) (eqToHom (congrArg Cat.Hom.toFunctor (π.naturality f)).symm)).toCatHom
    map_id c := Cat.Hom.ext (mapId _ _
      (congrArg Cat.Hom.toFunctor ((bettiLocalSystems G S).map_id c))
      (congrArg Cat.Hom.toFunctor (Z.map_id c))
      (congrArg Cat.Hom.toFunctor ((bettiLocalSystems G T).map_id c)))
    map_comp f g := Cat.Hom.ext (mapComp _ _ _ _ _ _
      (congrArg Cat.Hom.toFunctor ((bettiLocalSystems G S).map_comp f g))
      (congrArg Cat.Hom.toFunctor (Z.map_comp f g))
      (congrArg Cat.Hom.toFunctor ((bettiLocalSystems G T).map_comp f g))) }

/-- `MOp_G(D) = (G/B)_{F_univ} = F_univ ×_{N⟦t⟧} G/B`, `G = PGL₂`: pairs of an oper form
`∂ₜ + p₋₁ + v` and a line `ℓ ∈ ℙ¹(k) = G/B` in the fibre `F_0 = k²` at the origin, modulo the gauge
group `N⟦t⟧ ≅ k⟦t⟧`, `a` acting on opers by `a +ᵥ ·` and on `ℓ` by `(1, a(0); 0, 1)`.
See more: frenkel-langlands-loop-groups, §8.2.1, pp. 233-234, prose.
Catalogue: rt-con-space-miura-opers-disc-flag-manifold-twist. -/
def MiuraOperTwist (k : Type u) [Field k] : Type u :=
  Quot fun p q : PoleOperForm k 0 × ℙ k (Fin 2 → k) => ∃ a : k⟦X⟧, a +ᵥ p.1 = q.1 ∧
    (show SL(2, k) from ⟨!![1, PowerSeries.constantCoeff a; 0, 1], by
      rw [Matrix.det_fin_two_of]; ring⟩) • p.2 = q.2

/-- The prestack `MapsLie(𝔥, 𝔤)`: `Spec A ↦` maps of Lie algebras `𝔥 ⊗ A → 𝔤 ⊗ A` in `A`-mod, as
`k`-Lie maps `𝔥 → A ⊗ 𝔤` (their restriction to `𝔥 = 1 ⊗ 𝔥`), functorial by `f ⊗ 𝔤`.
See more: agkrrv-restricted-variation, §10.2.1.
Catalogue: rt-def-prestack-maps-lie-algebras-mapslie. -/
abbrev Prestack.mapsLie (k : Type u) [CommRing k] (𝔥 𝔤 : Type u) [LieRing 𝔥] [LieAlgebra k 𝔥]
    [LieRing 𝔤] [LieAlgebra k 𝔤] : CommAlgCat.{u} k ⥤ Type u where
  obj A := 𝔥 →ₗ⁅k⁆ A ⊗[k] 𝔤
  map f := TypeCat.ofHom fun φ => (LieAlgebra.ExtendScalars.map f.hom (LieHom.id)).comp φ
  map_id A := by
    ext φ x
    exact congrArg (fun F : A ⊗[k] 𝔤 →ₗ[k] A ⊗[k] 𝔤 => F (φ x)) TensorProduct.map_id
  map_comp {A₁ _ A₃} f g := by
    ext φ x
    exact congrArg (fun F : A₁ ⊗[k] 𝔤 →ₗ[k] A₃ ⊗[k] 𝔤 => F (φ x))
      (TensorProduct.map_comp g.hom.toLinearMap LinearMap.id f.hom.toLinearMap LinearMap.id)

end AlgebraicGeometry
