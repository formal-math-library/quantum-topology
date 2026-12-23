import Canon.NumberTheory.Motive.SemisimpleIsocrystal
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RepresentationTheory.Coinvariants

/-!
# Isocrystals with `G`-structure and Kottwitz's set

For `L = W(k)[1/p]` with its Frobenius `σ`, a group functor `G` over the fixed field of `σ` has
representations, isocrystals with `G`-structure (a Frobenius on `L ⊗ V` for each representation,
natural and compatible with tensor products) and Kottwitz's set of `σ`-conjugacy classes in `G(L)`.
The file also has heights, slope subspaces, Tate twists, slope morphisms and images of cocharacters.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct
open scoped Isocrystal

namespace AlgebraicGroup

/-- A representation of the group functor `G` on `V`: `R`-linear actions of `G(R)` on
`R ⊗_F V`, natural in the `F`-algebra `R`; equivalently a morphism of group functors `G ⟶ GL_V`.
Convention: `G` is any group functor and `V` any vector space; the source's representations are the case of an affine group and finite-dimensional `V`, the only `V` an isocrystal with `G`-structure evaluates.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 22.4.1.
Catalogue: nt-def-isocrystal-with-g-structure. -/
structure Representation {F : Type} [Field F] (G : CommAlgCat.{0} F ⥤ GrpCat.{0}) (V : Type)
    [AddCommGroup V] [Module F V] where
  /-- The action of `G(R)` on `R ⊗_F V`. -/
  act : ∀ R : CommAlgCat.{0} F, G.obj R →* LinearMap.GeneralLinearGroup R (R ⊗[F] V)
  /-- Naturality: `ρ_S(G(f) g) ∘ (f ⊗ 1) = (f ⊗ 1) ∘ ρ_R(g)`. -/
  natural : ∀ {R S : CommAlgCat.{0} F} (f : R ⟶ S) (g : G.obj R) (x : R ⊗[F] V),
    (act S ((G.map f).hom g)).1 (f.hom.toLinearMap.rTensor V x) =
      f.hom.toLinearMap.rTensor V ((act R g).1 x)

end AlgebraicGroup

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

set_option hygiene false in
local notation "L₀" => FractionRing.frobeniusFixedField p k

namespace Isocrystal

variable (V : Type) [AddCommGroup V] [Isocrystal p k V]

/-- The height of an isocrystal `(V, Φ)`: the dimension of `V` over `L = K(p, k)`.
The source's isocrystals are finite-dimensional; here `V` is any `L`-space with a Frobenius, and
an infinite-dimensional `V` gets height `0` by the `Module.finrank` convention, the same value as
`V = 0`. So `height = 0` does not say `V = 0`: statements about height (isocrystals of height `n`
and `B(GL_n)`, additivity in direct sums, `height = Σ_λ dim V_λ`) carry
`[FiniteDimensional K(p, k) V]`, or `n ≥ 1` in `height = n` (a positive height forces finite
dimension).
See more: Caraiani–Scholze (2017), Definition 3.1.1, p. 24.
Catalogue: nt-def-height-of-an-isocrystal. -/
def height : ℕ := Module.finrank K(p, k) V

/-- The operator `p^{-r} Φ^s` on an isocrystal, as a permutation of `V`.
See more: Caraiani–Scholze (2017), §3.1, unnumbered, p. 24.
Catalogue: nt-def-slope-decomposition-subspace-of-slope. -/
def slopeOperator (r : ℤ) (s : ℕ) : Equiv.Perm V :=
  (LinearEquiv.smulOfNeZero K(p, k) V _ (zpow_ne_zero (-r) (FractionRing.p_nonzero p k))).toEquiv *
    (Φ(p, k) : V ≃ᶠˡ[p, k] V).toEquiv ^ s

/-- The subspace `V_λ` of slope `λ = r/s`: the `L`-span of the vectors whose `p^{-r} Φ^s`-orbit
(over `n ∈ ℤ`) spans a finitely generated `W(k)`-module (is bounded).
See more: Caraiani–Scholze (2017), §3.1, unnumbered, p. 24.
Catalogue: nt-def-slope-decomposition-subspace-of-slope. -/
def slopeSubspace (slope : ℚ) : Submodule K(p, k) V :=
  letI : Module (WittVector p k) V := Module.compHom V (algebraMap (WittVector p k) K(p, k))
  Submodule.span K(p, k) {v | (Submodule.span (WittVector p k)
    (Set.range fun n : ℤ => (slopeOperator p k V slope.num slope.den ^ n) v)).FG}

/-- The twist `V(n)`: the same space with Frobenius `p^{-n} Φ`. Caraiani–Scholze's covariant
Dieudonné module is `D(X)(1)` (`Φ` divided by `p`): `μ_{p^∞}` gives `(ℤ_p, p^{-1}σ)`, slope `-1`.
See more: Caraiani–Scholze (2017), p. 9, Notation and conventions.
Catalogue: nt-not-sign-and-slope-convention-for-covariant-dieudonn-theory-used. -/
def TateTwist (_n : ℤ) (V : Type) : Type := V

/-- `V(n)` has the additive group of `V`.
See more: Caraiani–Scholze (2017), p. 9, Notation and conventions.
Catalogue: nt-not-sign-and-slope-convention-for-covariant-dieudonn-theory-used. -/
instance instAddCommGroupTateTwist (n : ℤ) : AddCommGroup (TateTwist n V) :=
  inferInstanceAs (AddCommGroup V)

/-- `V(n)` is an isocrystal with Frobenius `p^{-n} Φ`.
See more: Caraiani–Scholze (2017), p. 9, Notation and conventions.
Catalogue: nt-not-sign-and-slope-convention-for-covariant-dieudonn-theory-used. -/
instance instIsocrystalTateTwist (n : ℤ) : Isocrystal p k (TateTwist n V) :=
  { (inferInstance : Module K(p, k) V) with
    frob := (Φ(p, k) : V ≃ᶠˡ[p, k] V).trans (LinearEquiv.smulOfNeZero K(p, k) V _
      (zpow_ne_zero (-n) (FractionRing.p_nonzero p k))) }

end Isocrystal

/-- `σ` as an `L₀`-algebra automorphism of `L = K(p, k)`.
See more: Caraiani–Scholze (2017), §3.1, unnumbered (recalling Kottwitz [Kot85]), p. 23.
Catalogue: nt-def-kottwitz-set-b-g. -/
def FractionRing.frobeniusAlgEquiv : K(p, k) ≃ₐ[L₀] K(p, k) :=
  { FractionRing.frobenius p k with commutes' := fun c => c.2 }

set_option hygiene false in
local notation "𝕃" => CommAlgCat.of L₀ K(p, k)

/-- `σ ⊗ 1` on `L ⊗_{L₀} V`, a `σ`-semilinear automorphism.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 22.4.1.
Catalogue: nt-def-isocrystal-with-g-structure. -/
def FractionRing.frobeniusBaseChange (V : Type) [AddCommGroup V] [Module L₀ V] :
    (K(p, k) ⊗[L₀] V) ≃ᶠˡ[p, k] (K(p, k) ⊗[L₀] V) where
  toFun := TensorProduct.congr (FractionRing.frobeniusAlgEquiv p k).toLinearEquiv (.refl L₀ V)
  invFun := (TensorProduct.congr (FractionRing.frobeniusAlgEquiv p k).toLinearEquiv
    (.refl L₀ V)).symm
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul a v =>
      simp only [TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply, LinearEquiv.refl_apply,
        TensorProduct.smul_tmul', smul_eq_mul, map_mul]
      rfl
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  left_inv := (TensorProduct.congr _ _).symm_apply_apply
  right_inv := (TensorProduct.congr _ _).apply_symm_apply

variable (G : CommAlgCat.{0} L₀ ⥤ GrpCat.{0})

/-- An isocrystal with `G`-structure, with underlying fibre functor `ω ⊗ L`: a Frobenius on
`L ⊗ V` for each finite-dimensional `V ∈ Rep G`, natural in `G`-maps, compatible with `⊗` and
equal to `σ ⊗ 1` on the unit representation.
Convention: `E` is `ℚ_p` (no other `E`) and the fibre functor is `V ↦ L ⊗ V`: for connected linear algebraic `G`, algebraically closed `k` this is every isocrystal with `G`-structure up to isomorphism; for other `G` or `k` (`ℤ/2`; `PGL₂`, `k = 𝔽_p`) only those with trivial underlying torsor.
See more: standard textbooks
See more: Caraiani–Scholze (2017), Definition 3.1.1, p. 24.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 22.4.1.
Catalogue: nt-def-isocrystal-with-g-structure. -/
structure GIsocrystal where
  /-- The isocrystal `(L ⊗ V, Φ_V)` attached to `V ∈ Rep G`. -/
  frob : ∀ {V : Type} [AddCommGroup V] [Module L₀ V] [FiniteDimensional L₀ V],
    AlgebraicGroup.Representation G V → (K(p, k) ⊗[L₀] V) ≃ᶠˡ[p, k] (K(p, k) ⊗[L₀] V)
  /-- Functoriality in `G`-equivariant maps `f : V → W`. -/
  natural : ∀ {V W : Type} [AddCommGroup V] [Module L₀ V] [FiniteDimensional L₀ V]
    [AddCommGroup W] [Module L₀ W] [FiniteDimensional L₀ W] (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W) (f : V →ₗ[L₀] W),
    (∀ R g x, (ρ'.act R g).1 (f.lTensor R x) = f.lTensor R ((ρ.act R g).1 x)) →
      ∀ x, frob ρ' (f.lTensor _ x) = f.lTensor _ (frob ρ x)
  /-- `⊗`-compatibility: `τ` is `ρ ⊗ ρ'` (on `1 ⊗ v ⊗ w`), then `Φ_τ = Φ_ρ ⊗ Φ_ρ'`. -/
  tensor : ∀ {V W : Type} [AddCommGroup V] [Module L₀ V] [FiniteDimensional L₀ V]
    [AddCommGroup W] [Module L₀ W] [FiniteDimensional L₀ W] (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W) (τ : AlgebraicGroup.Representation G (V ⊗[L₀] W)),
    (∀ (R : CommAlgCat.{0} L₀) g v w,
      AlgebraTensorModule.distribBaseChange L₀ R V W ((τ.act R g).1 (1 ⊗ₜ (v ⊗ₜ w))) =
        (ρ.act R g).1 (1 ⊗ₜ v) ⊗ₜ (ρ'.act R g).1 (1 ⊗ₜ w)) → ∀ v w,
    AlgebraTensorModule.distribBaseChange L₀ _ V W (frob τ (1 ⊗ₜ (v ⊗ₜ w))) =
      frob ρ (1 ⊗ₜ v) ⊗ₜ frob ρ' (1 ⊗ₜ w)
  /-- On the unit representation `𝟙 = L₀`, `Φ(1 ⊗ 1) = 1 ⊗ 1`. -/
  unit : ∀ τ : AlgebraicGroup.Representation G L₀, (∀ R, τ.act R = 1) → frob τ (1 ⊗ₜ 1) = 1 ⊗ₜ 1

/-- Kottwitz's set `B(G)`: `G(L)` modulo `σ`-conjugacy `b ∼ g b σ(g)⁻¹`.
See more: Caraiani–Scholze (2017), §3.1, unnumbered (recalling Kottwitz [Kot85]), p. 23.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §12.1,
p. 628.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, p. 210, prose.
Catalogue: nt-def-kottwitz-set-b-g. -/
abbrev KottwitzSet : Type :=
  Quot fun b b' : G.obj 𝕃 => ∃ g : G.obj 𝕃,
    b' = g * b * ((G.map (CommAlgCat.ofHom (FractionRing.frobeniusAlgEquiv p k).toAlgHom)).hom g)⁻¹

variable {p k G}

/-- The Frobenius `Φ = b σ = ρ(b) ∘ (σ ⊗ 1)` of the isocrystal `N_b(V)` attached to `b ∈ G(L)`.
See more: Caraiani–Scholze (2017), §3.1, unnumbered (recalling Kottwitz [Kot85]), p. 23.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §12.1,
p. 628.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, p. 210, prose.
Catalogue: nt-def-kottwitz-set-b-g. -/
def GIsocrystal.frobeniusOfElement (b : G.obj 𝕃) {V : Type} [AddCommGroup V] [Module L₀ V]
    (ρ : AlgebraicGroup.Representation G V) : (K(p, k) ⊗[L₀] V) ≃ᶠˡ[p, k] (K(p, k) ⊗[L₀] V) :=
  (FractionRing.frobeniusBaseChange p k V).trans
    (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.act 𝕃 b) :
      (K(p, k) ⊗[L₀] V) ≃ₗ[K(p, k)] (K(p, k) ⊗[L₀] V))

/-- The bridge `b ↦ N_b`: the `G`-isocrystal `V ↦ (L ⊗ V, ρ(b) ∘ (σ ⊗ 1))` attached to
`b ∈ G(L)`; equivariance at `R = L` gives naturality and the tensor law.
See more: Caraiani–Scholze (2017), §3.1, unnumbered (recalling Kottwitz [Kot85]), p. 23.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 22.4.1.
Catalogue: nt-def-isocrystal-with-g-structure. -/
def GIsocrystal.ofElement (b : G.obj 𝕃) : GIsocrystal p k G where
  frob ρ := frobeniusOfElement b ρ
  natural {V W} _ _ _ _ _ _ ρ ρ' f hf x := by
    have hσ : ∀ y : K(p, k) ⊗[L₀] V, FractionRing.frobeniusBaseChange p k W (f.lTensor _ y) =
        f.lTensor _ (FractionRing.frobeniusBaseChange p k V y) := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a v => rfl
      | add y z hy hz => simp only [map_add, hy, hz]
    simp only [frobeniusOfElement, LinearEquiv.trans_apply,
      LinearMap.GeneralLinearGroup.coe_toLinearEquiv, hσ]
    exact hf 𝕃 _ _
  tensor {V W} _ _ _ _ _ _ ρ ρ' τ hτ v w := by
    simp only [frobeniusOfElement, LinearEquiv.trans_apply,
      LinearMap.GeneralLinearGroup.coe_toLinearEquiv]
    have h1 : ∀ {U : Type} [AddCommGroup U] [Module L₀ U] (u : U),
        FractionRing.frobeniusBaseChange p k U (1 ⊗ₜ u) = 1 ⊗ₜ u := fun u => by
      change φ(p, k) 1 ⊗ₜ u = _
      rw [map_one]
    rw [h1, h1, h1]
    exact hτ 𝕃 _ v w
  unit τ hτ := by
    simp only [frobeniusOfElement, LinearEquiv.trans_apply,
      LinearMap.GeneralLinearGroup.coe_toLinearEquiv, hτ 𝕃]
    change (1 : Module.End K(p, k) (K(p, k) ⊗[L₀] L₀)) (φ(p, k) 1 ⊗ₜ 1) = 1 ⊗ₜ 1
    rw [map_one, Module.End.one_apply]

/-- The isocrystal `N_b(V) = (L ⊗_{L₀} V, ρ(b) ∘ (σ ⊗ 1))` attached to `b ∈ G(L)` and a
representation `ρ` of `G` on `V`: a type synonym for `L ⊗_{L₀} V`.
See more: Caraiani–Scholze (2017), §3.1, unnumbered, p. 24.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 20, prose.
Catalogue: nt-def-slope-morphism-of-an-isocrystal. -/
@[nolint unusedArguments]
def IsocrystalOfElement (_b : G.obj 𝕃) {V : Type} [AddCommGroup V] [Module L₀ V]
    (_ρ : AlgebraicGroup.Representation G V) : Type :=
  K(p, k) ⊗[L₀] V

/-- `N_b(V)` has the additive group of `L ⊗_{L₀} V`.
See more: Caraiani–Scholze (2017), §3.1, unnumbered, p. 24.
Catalogue: nt-def-slope-morphism-of-an-isocrystal. -/
instance IsocrystalOfElement.instAddCommGroup (b : G.obj 𝕃) {V : Type} [AddCommGroup V]
    [Module L₀ V] (ρ : AlgebraicGroup.Representation G V) :
    AddCommGroup (IsocrystalOfElement b ρ) :=
  inferInstanceAs (AddCommGroup (K(p, k) ⊗[L₀] V))

/-- `N_b(V)` is an isocrystal with Frobenius `Φ = ρ(b) ∘ (σ ⊗ 1)`.
See more: Caraiani–Scholze (2017), §3.1, unnumbered, p. 24.
Catalogue: nt-def-slope-morphism-of-an-isocrystal. -/
instance IsocrystalOfElement.instIsocrystal (b : G.obj 𝕃) {V : Type} [AddCommGroup V]
    [Module L₀ V] (ρ : AlgebraicGroup.Representation G V) :
    Isocrystal p k (IsocrystalOfElement b ρ) :=
  { (inferInstance : Module K(p, k) (K(p, k) ⊗[L₀] V)) with
    frob := GIsocrystal.frobeniusOfElement b ρ }

/-- The slope morphism `ν_b`, as the `ℚ`-grading it induces on `ω ⊗ L`: the slope-`λ` subspace
of `N_b(V) = (L ⊗ V, b σ)` for each `V ∈ Rep G`.
See more: Caraiani–Scholze (2017), §3.1, unnumbered, p. 24.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 20, prose.
Catalogue: nt-def-slope-morphism-of-an-isocrystal. -/
def GIsocrystal.slopeMorphism (b : G.obj 𝕃) {V : Type} [AddCommGroup V] [Module L₀ V]
    (ρ : AlgebraicGroup.Representation G V) (slope : ℚ) :
    Submodule K(p, k) (IsocrystalOfElement b ρ) :=
  Isocrystal.slopeSubspace p k _ slope

end WittVector

namespace RootPairing

variable {ι M N Γ : Type} [AddCommGroup M] [AddCommGroup N] [Group Γ]

/-- `μ♭`: the image of a cocharacter `μ ∈ X_*(T)` in `π₁(G)_Γ = (X_*(T)/⟨coroots⟩)_Γ`.
See more: Caraiani–Scholze (2017), §3.1, unnumbered, p. 25.
Catalogue: nt-not-the-image. -/
def cocharacterImage (P : RootPairing ι ℤ M N) (ρ : Representation ℤ Γ N) (μ : N) :
    N ⧸ (Submodule.span ℤ (Set.range P.coroot) ⊔ Representation.Coinvariants.ker ρ) :=
  Submodule.mkQ _ μ

end RootPairing
