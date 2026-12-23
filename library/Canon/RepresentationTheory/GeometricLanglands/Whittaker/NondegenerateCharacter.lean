import Canon.Algebra.Lie.SLTwoTriple.Principal
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup.Iwahori
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Shift.Basic

noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct

universe u

namespace HopfAlgebra

variable (k : Type*) [CommRing k] {H : Type*} [CommRing H]

/-- `χ ∈ k[U]` is an additive character `U → 𝔾_a` of `U = Spec H`: `Δχ = χ ⊗ 1 + 1 ⊗ χ`.
See more: frenkel-gaitsgory-local-geometric-langlands, §14.2, unnumbered (p. 90).
Catalogue: rt-def-non-degenerate-character-unipotent-radical. -/
def IsAdditiveCharacter [Bialgebra k H] (χ : H) : Prop :=
  Coalgebra.comul (R := k) χ = χ ⊗ₜ[k] 1 + 1 ⊗ₜ[k] χ

variable {k}

/-- `ψ : U → 𝔾_a` is a non-degenerate character for the simple root homomorphisms `u_i : 𝔾_a → U`
(for `U = N⁻`, the negative simple roots): each `u_i` is a group homomorphism
(`u_i(x + y) = u_i(x) u_i(y)` at the universal point, the additivity clause of `IsRootHom`), and `ψ`
is an additive character with every `ψ ∘ u_i ≠ 0`.
See more: frenkel-gaitsgory-local-geometric-langlands, §14.2, unnumbered (p. 90).
Catalogue: rt-def-non-degenerate-character-unipotent-radical. -/
def IsNondegenerateCharacter [Bialgebra k H] {I : Type*} (u : I → (H →ₐ[k] Polynomial k))
    (χ : H) : Prop :=
  (∀ i, WithConv.toConv ((Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 :
      MvPolynomial (Fin 2) k)).comp (u i)) =
    WithConv.toConv ((Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)).comp (u i)) *
      WithConv.toConv ((Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)).comp
        (u i))) ∧
  IsAdditiveCharacter k χ ∧ ∀ i, u i χ ≠ 0

/-- Natural coordinates `u_i : N → N/[N,N] → 𝔾_a` for the simple roots: additive characters with
`u_i ∘ u_{α_j} = δ_ij` for the simple root homomorphisms `u_{α_j} : 𝔾_a → N`, which are group
homomorphisms (the additivity clause of `IsRootHom`).
See more: fgkv-geometric-whittaker, §5.3, unnumbered (p. 20).
See more: glc-ii-kac-moody-fle, §1.3.2, equation (1.4).
Catalogue: rt-def-generic-character-unipotent-radical. -/
structure SimpleRootCoordinates [Bialgebra k H] {I : Type*} (u : I → (H →ₐ[k] Polynomial k)) where
  /-- The coordinate `u_i : N → 𝔾_a`. -/
  coord : I → H
  rootHom_add (i : I) : WithConv.toConv ((Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 :
      MvPolynomial (Fin 2) k)).comp (u i)) =
    WithConv.toConv ((Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)).comp (u i)) *
      WithConv.toConv ((Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)).comp (u i))
  isAdditiveCharacter (i : I) : IsAdditiveCharacter k (coord i)
  rootHom_coord_self (i : I) : u i (coord i) = Polynomial.X
  rootHom_coord_of_ne {i j : I} : i ≠ j → u j (coord i) = 0

variable [HopfAlgebra k H] {I : Type*} [Fintype I] {u : I → (H →ₐ[k] Polynomial k)}

/-- The generic (Whittaker) character `Ψ : N(k((t))) → M`, `Ψ(g) = ψ(Σ_i Res u_i(g))`, that is
`ψ(Res g(Σ_i u_i))`, for an additive character `ψ : k → M`.
See more: fgkv-geometric-whittaker, §5.3, unnumbered (p. 20).
See more: glc-ii-kac-moody-fle, §1.3.2, equation (1.4).
Catalogue: rt-def-generic-character-unipotent-radical. -/
def SimpleRootCoordinates.whittakerCharacter (c : SimpleRootCoordinates u) {M : Type*} [Monoid M]
    (ψ : AddChar k M) : Points k H (LaurentSeries k) →* M :=
  have hs : Coalgebra.comul (R := k) (∑ i, c.coord i) =
      (∑ i, c.coord i) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ∑ i, c.coord i := by
    rw [map_sum, Finset.sum_congr rfl fun i _ =>
      (c.isAdditiveCharacter i : Coalgebra.comul (R := k) (c.coord i) = _),
      Finset.sum_add_distrib, ← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum]
  { toFun := fun g => ψ ((g.val (∑ i, c.coord i)).coeff (-1))
    map_one' := by
      have h := Coalgebra.rTensor_counit_comul (R := k) (∑ i, c.coord i)
      rw [hs, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Bialgebra.counit_one] at h
      have h0 := congrArg (fun z => Coalgebra.counit (R := k) (TensorProduct.lid k H z))
        (add_eq_right.mp h)
      simp only [TensorProduct.lid_tmul, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one,
        map_zero] at h0
      simp only [Units.val_one, AlgHom.convOne_apply, h0, map_zero, HahnSeries.coeff_zero,
        AddChar.map_zero_eq_one]
    map_mul' := fun g g' => by
      have e : (g * g').val (∑ i, c.coord i) =
          g.val (∑ i, c.coord i) + g'.val (∑ i, c.coord i) := by
        rw [Units.val_mul, AlgHom.convMul_apply, hs, map_add]
        change g.val.ofConv _ * g'.val.ofConv 1 + g.val.ofConv 1 * g'.val.ofConv _ = _
        rw [map_one, map_one, mul_one, one_mul]
      simp only [e, HahnSeries.coeff_add, AddChar.map_add_eq_mul] }

end HopfAlgebra

namespace LieAlgebra.Basis

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} (b : Basis ι H)

/-- The Whittaker character `ψ : 𝔫 → k`, `ψ(e_i) = 1`: the pinning functional restricted to `𝔫`,
for `𝔤` finite-dimensional over a field of characteristic zero (where `κ(e_i, f_i) ≠ 0`).
See more: raskin-w-algebras-whittaker, §1.2, unnumbered (p. 2).
Catalogue: rt-def-non-degenerate-character-maximal-unipotent. -/
def whittakerCharacter [CharZero K] [FiniteDimensional K L] :
    LieSubalgebra.lieSpan K L (Set.range b.e) →ₗ[K] K :=
  b.pinningNilpotent ∘ₗ ((LieSubalgebra.lieSpan K L (Set.range b.e)).incl :
    LieSubalgebra.lieSpan K L (Set.range b.e) →ₗ[K] L)

/-- The partial Whittaker character `ψ_Q` on `Lie(I₀) = {X ∈ 𝔤[[t]] | X(0) ∈ 𝔫}`, `J` the simple
roots of the Levi of `Q`: `X ↦ Σ_{i ∈ J} κ(e_i, f_i)⁻¹ κ(f_i, X(0))`, zero on `t𝔤[[t]]`, for `𝔤`
finite-dimensional over a field of characteristic zero.
See more: bezrukavnikov-two-realizations-affine-hecke, §11.6, unnumbered (p. 58).
Catalogue: rt-def-partial-whittaker-character-q-category-d-iwq-partial-whittak. -/
def partialWhittakerCharacter [CharZero K] [FiniteDimensional K L] (J : Finset ι) :
    (LieSubalgebra.lieSpan K L (Set.range b.e)).toSubmodule.comap
      ((TensorProduct.lid K L).toLinearMap ∘ₗ (PowerSeries.coeff (R := K) 0).rTensor L) →ₗ[K] K :=
  ((∑ i ∈ J, (killingForm K L (b.e i) (b.f i))⁻¹ • killingForm K L (b.f i)) ∘ₗ
    (TensorProduct.lid K L).toLinearMap ∘ₗ (PowerSeries.coeff (R := K) 0).rTensor L).domRestrict _

end LieAlgebra.Basis

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k]

/-- The vector group `V(V)` of a `k`-module: `B ↦ Hom_k(V^∨, B)` (`= B ⊗ V` for `V` finite).
See more: fgv-whittaker-patterns, §3.1, formula (3.2) (p. 9).
Catalogue: rt-con-whittaker-evaluation-map-ev-q-g. -/
def linearVectorGroup (V : Type u) [AddCommGroup V] [Module k V] : CommAlgCat.{u} k ⥤ Type u where
  obj B := Module.Dual k V →ₗ[k] B
  map f := TypeCat.ofHom fun (t : Module.Dual k V →ₗ[k] _) => f.hom.toLinearMap ∘ₗ t
  map_id _ := rfl
  map_comp _ _ := rfl

variable {k} {Y : CommAlgCat.{u} k ⥤ Type u} {I : Type*} [Fintype I]

/-- The Whittaker character `χ = Σ_i χ_i : Y → 𝔾_a` of the vertex maps `χ_i : Y → 𝔾_a` (for
`Y = Bun_{N,ρ(ω_X)}`: `Y → Bun_{N_i,ρ_i(ω_X)} → 𝔾_a`): `Y → Π_i 𝔾_a → 𝔾_a`, the sum map.
See more: glc-i-construction-functor, §1.3.6 (p. 12).
Catalogue: rt-con-whittaker-character-2. -/
def whittakerCharacterMap (χ : I → (Y ⟶ forget (CommAlgCat.{u} k))) :
    Y ⟶ forget (CommAlgCat.{u} k) where
  app B := TypeCat.ofHom fun y => (∑ i, ((χ i).app B y : B) : B)
  naturality B B' f := by
    refine TypeCat.homEquiv.injective (funext fun y => ?_)
    change ∑ i, ((χ i).app B' (Y.map f y) : B') = f.hom (∑ i, ((χ i).app B y : B))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => ConcreteCategory.congr_hom ((χ i).naturality f) y

/-- The evaluation map `ev = Σ_i τ_i ∘ ev_i : Q̃ → 𝔾_a` of the extension-class maps
`ev_i : Q̃ → V(Ext¹(Ω^i, Ω^{i-1}))` and `τ_i : Ext¹(Ω^i, Ω^{i-1}) → k` (`GL_n`: `I = Fin (n-1)`).
See more: fgv-whittaker-patterns, §3.1, formula (3.2) (p. 9).
Catalogue: rt-con-whittaker-evaluation-map-ev-q-g. -/
def whittakerEvaluationMap (V : I → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ev : ∀ i, Y ⟶ linearVectorGroup k (V i)) (τ : ∀ i, Module.Dual k (V i)) :
    Y ⟶ forget (CommAlgCat.{u} k) :=
  whittakerCharacterMap fun i => ev i ≫
    { app := fun B => TypeCat.ofHom fun (t : Module.Dual k (V i) →ₗ[k] B) => (t (τ i) : B)
      naturality := fun _ _ _ => rfl }

/-- The ideal sheaf `ker(𝒪_X → Λ)` of a map from `𝒪_X` to a presheaf of rings `Λ` (the largest
quasi-coherent ideal sheaf inside the kernel on every affine open), cutting out `X₀ ⊆ X`.
See more: simpson-moduli-i, p. 32 (printed p. 77), prose.
Catalogue: rt-def-closed-subscheme-x-0-associated-lambda-0. -/
def Scheme.imageIdealSheaf {X : Scheme.{u}} {Λ : X.Opensᵒᵖ ⥤ RingCat.{u}}
    (φ : X.presheaf ⋙ forget₂ CommRingCat RingCat ⟶ Λ) : X.IdealSheafData :=
  Scheme.IdealSheafData.ofIdeals fun U => RingHom.ker (φ.app (op U.1)).hom

/-- The closed subscheme `X₀ ⊆ X` with `𝒪_{X₀} = Λ₀ = im(𝒪_X → Λ)`, the subscheme of the ideal
sheaf `Scheme.imageIdealSheaf φ` (its closed immersion into `X` is `subschemeι`).
See more: simpson-moduli-i, p. 32 (printed p. 77), prose.
Catalogue: rt-def-closed-subscheme-x-0-associated-lambda-0. -/
def Scheme.imageSubscheme {X : Scheme.{u}} {Λ : X.Opensᵒᵖ ⥤ RingCat.{u}}
    (φ : X.presheaf ⋙ forget₂ CommRingCat RingCat ⟶ Λ) : Scheme.{u} :=
  (Scheme.imageIdealSheaf φ).subscheme

end AlgebraicGeometry

/-- The right infinitesimal action `ψ^R(x) = (id ⊗ x) ∘ Δ` of `x ∈ 𝔫₊ ⊆ H^∨` on `H = k[N₊]`.
See more: frenkel-langlands-loop-groups, §5.2.5, unnumbered, prose and formula (p. 136).
Catalogue: rt-con-right-action-anti-homomorphism-r-n-d-1. -/
def Coalgebra.rightInfinitesimalAction {k H : Type*} [CommRing k] [AddCommGroup H] [Module k H]
    [Coalgebra k H] (x : Module.Dual k H) : Module.End k H :=
  (_root_.TensorProduct.rid k H).toLinearMap ∘ₗ x.lTensor H ∘ₗ Coalgebra.comul

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] {F : D ⥤ C} {G : C ⥤ D}

/-- `exp/𝔾_m = j_*(e[-1])` for `j : pt ≃ (𝔾_a − 0)/𝔾_m ↪ 𝔾_a/𝔾_m`, with `j^* ⊣ j_*`.
See more: glc-i-construction-functor, §3.3.1 (p. 24).
Catalogue: rt-def-gm-averaged-exponential-sheaf. -/
def gmAveragedExp [MonoidalCategory C] (_ : F ⊣ G) : D :=
  G.obj ((shiftFunctor C (-1 : ℤ)).obj (𝟙_ C))

/-- `(⊠exp)/T = j_*(R_{Z_G}[-r])` for `j : pt/Z_G ≃ (Π_{i ∈ I}(𝔾_a − 0))/T ↪ (Π_{i ∈ I} 𝔾_a)/T`,
`r = |I|` the semisimple rank.
See more: glc-i-construction-functor, §3.3.3 (p. 24).
Catalogue: rt-con-t-twisted-boxed-exponential-sheaf. -/
def twistedBoxedExp (_ : F ⊣ G) (R : C) (I : Type*) [Fintype I] : D :=
  G.obj ((shiftFunctor C (-(Fintype.card I : ℤ))).obj R)

end CategoryTheory.Adjunction
