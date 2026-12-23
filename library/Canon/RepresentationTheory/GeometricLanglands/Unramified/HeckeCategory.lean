import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.HarishChandraAction
import Canon.RepresentationTheory.Modular.Koszul.Parity
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Derivation.Lie

universe w v₁ u₁ u

noncomputable section

open CategoryTheory Limits MeasureTheory
open scoped InnerProductSpace ComplexOrder TensorProduct

namespace CategoryTheory.BottSamelsonDatum

variable {B : Type*} {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Preadditive D]
  [HasShift D ℤ] [HasBinaryBiproducts D] [Linear ℂ D] [MonoidalPreadditive D]
  [MonoidalLinear ℂ D] [HasFiniteBiproducts D]

/-- The Hecke category `H ⊆ D^b_{B×B}(G) = (D^b(B\G/B, ℂ), ⋆)` of the Bott–Samelson datum `P`:
the retracts (direct summands) of the objects isomorphic to a finite direct sum `⊕ᵢ E_{wᵢ}[kᵢ]` of
shifted Bott–Samelson objects `E_w = P.bottSamelson w`. Over `ℂ`, by the decomposition theorem,
these are exactly the finite direct sums `⊕ᵢ IC_{wᵢ}[kᵢ]` of shifted intersection cohomology
complexes `IC_w` attached to the double cosets `BwB` (`IC_w` is a summand of `E_w` for a reduced
expression of `w`, and `E_w` is a sum of shifted `IC_v`).
See more: elias-williamson-soergel-calculus, §1.2, unnumbered (p. 2).
Catalogue: rt-def-hecke-category. -/
def heckeCategory (P : BottSamelsonDatum B D ℂ) : ObjectProperty D :=
  ObjectProperty.retractClosure fun M => ∃ (n : ℕ) (w : Fin n → List B) (k : Fin n → ℤ),
    Nonempty (M ≅ ⨁ fun i => (P.bottSamelson (w i))⟦k i⟧)

/-- The Hecke category as a category: the full subcategory `P.heckeCategory` of `D(B\G/B)`.
See more: elias-williamson-soergel-calculus, §1.2, unnumbered (p. 2).
Catalogue: rt-def-hecke-category. -/
abbrev HeckeCategory (P : BottSamelsonDatum B D ℂ) : Type u₁ :=
  P.heckeCategory.FullSubcategory

end CategoryTheory.BottSamelsonDatum

namespace LieAlgebra

open FormalAffineKacMoody

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤]

/-- `ĝ_c-mod_γ` is unramified: it contains a non-zero `(ĝ_c, G[[t]])` Harish-Chandra module, i.e.
`ĝ_c-mod_γ^{G[[t]]} ≠ 0`. Here `ĝ_c` is `FormalAffineKacMoody` at the critical level
`κ_c = kacMoodyForm` (`𝔤` semisimple), and `K` is the `G[[t]]` datum, `G` simply connected: the
Levi is the constant loops `𝔤`, `Lie K⁰ = t𝔤[[t]]`, `Lie K⁰_n = t^(n+1)𝔤[[t]]`, the torus is the
constant loops of a Cartan `𝔥` and the weights are the weight lattice `{λ | λ(α∨) ∈ ℤ}` (a free
`K` would express other conditions, e.g. the Iwahori one). `ζ : Z ≃ Z(ĝ_c-mod)` is an isomorphism
onto the centre of the smooth `ĝ_c`-modules (as in `CriticalFiber`), so `χ` is a point of
`Spec Z(ĝ_c-mod)`, the central character of `γ`; `ĝ_c-mod_γ^{G[[t]]}` is
`ModuleCat.harishChandraAt ζ χ`.
See more: frenkel-langlands-loop-groups, §10.3.2, unnumbered, prose (p. 317).
Catalogue: rt-def-unramified-category-c-mod. -/
def IsUnramifiedCategory (𝔥 : LieSubalgebra ℂ 𝔤) [𝔥.IsCartanSubalgebra]
    (hκ : (kacMoodyForm ℂ 𝔤).lieInvariant 𝔤) (hκs : (kacMoodyForm ℂ 𝔤).IsSymm)
    (K : ProAlgebraicDatum ℂ (FormalAffineKacMoody ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs))
    {Z : Type*} [CommRing Z] [Algebra ℂ Z]
    (ζ : Z ≃+* CatCenter (ModuleCat.Smooth.{w} (ofLie ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs) K))
    (χ : Z →ₐ[ℂ] ℂ) : Prop :=
  let ι : formalLoopAlgebra ℂ 𝔤 → FormalAffineKacMoody ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs :=
    fun u => ofProd _ (u, 0)
  ((K.levi : Set _) = Set.range fun x : 𝔤 => ι (1 ⊗ₜ x)) ∧
    ((K.nil : Set _) = ι '' FormalLoopAlgebra.congruence ℂ 𝔤 1) ∧
    (∀ n, Subtype.val '' (K.congruence.ideal n : Set K.nil) =
      ι '' FormalLoopAlgebra.congruence ℂ 𝔤 (n + 1)) ∧
    ((K.torus : Set _) = (fun x : 𝔤 => ι (1 ⊗ₜ x)) '' 𝔥) ∧
    (∀ l, l ∈ K.weights ↔ ∀ (α : LieModule.Weight ℂ 𝔥 𝔤) (h : K.torus),
      (h : FormalAffineKacMoody ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs) =
        ι (1 ⊗ₜ (IsKilling.coroot α : 𝔤)) → ∃ n : ℤ, l h = (n : ℂ)) ∧
    ∃ X, ModuleCat.harishChandraAt (ofLie ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs) K ζ.toRingHom χ X ∧
      ¬ IsZero X

end LieAlgebra

namespace MonoidHom

variable {H Mp Sp E Λ : Type*} [Group H] [Group Mp] [Group Sp] [MeasurableSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Hecke operator `T_V v = ∫_H f_V(h) ω(s h) v dh` on the metaplectic representation
`ω : Mp → End E` on a Hilbert space `E` (complete: on an incomplete `E` the Bochner integral is
the junk value `0`), through the splitting `s : H → Mp`, for `f_V` the Satake function of `V`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.9, equation (10.28) (p. 221).
Catalogue: rt-con-positivity-criterion-proposed-splitting-metaplectic-cover-lo. -/
def metaplecticHecke (s : H →* Mp) (ω : Mp →* (E →L[ℂ] E)) (μ : Measure H) (f : H → ℂ)
    (v : E) : E :=
  ∫ h, f h • ω (s h) v ∂μ

/-- The positivity criterion: `s : H → Mp` splits the metaplectic cover `π : Mp → Sp` over
`ι : H → Sp`, and for every `V ∈ Rep(Ȟ)` the integrand `h ↦ f_V(h) ω(s h) δ_X` of `T_V δ_X` is
integrable (so `T_V δ_X` is defined) and `⟨T_V δ_X, δ_X⟩ ≥ 0` (real and non-negative), `E` a
Hilbert space (on an incomplete `E`, `T_V δ_X = 0` and positivity would be vacuous).
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.9, equation (10.28) (p. 221).
Catalogue: rt-con-positivity-criterion-proposed-splitting-metaplectic-cover-lo. -/
def IsPositiveSplitting (s : H →* Mp) (π : Mp →* Sp) (ι : H →* Sp) (ω : Mp →* (E →L[ℂ] E))
    (μ : Measure H) (δ : E) (f : Λ → H → ℂ) : Prop :=
  π.comp s = ι ∧ (∀ V, Integrable (fun h => f V h • ω (s h) δ) μ) ∧
    ∀ V, 0 ≤ ⟪δ, s.metaplecticHecke ω μ (f V) δ⟫_ℂ

end MonoidHom

/-- An algebra `A` with an action of `Aut O`, through `ℂL₋₁ + ℂL₀ + ℂL₁ ⊂ Der O` (`[Lₘ, Lₙ] =
(m - n)L_{m+n}`) acting by derivations, `L₀` diagonalizable with integer eigenvalues, positive on
`A/ℂ` (eigenvalue `n ≤ 0` only on constants).
See more: beilinson-drinfeld-hitchin, §3.5.7, unnumbered (p. 84).
Catalogue: rt-con-distinguished-point-0-morphism-sl2-g-graded-aut-o-algebra. -/
structure AutOAlgebra (A : Type*) [CommRing A] [Algebra ℂ A] where
  /-- `L₋₁`. -/
  lMinusOne : Derivation ℂ A A
  /-- `L₀`. -/
  lZero : Derivation ℂ A A
  /-- `L₁`. -/
  lOne : Derivation ℂ A A
  /-- `[L₀, L₋₁] = L₋₁`. -/ lie_lZero_lMinusOne : ⁅lZero, lMinusOne⁆ = lMinusOne
  /-- `[L₀, L₁] = -L₁`. -/ lie_lZero_lOne : ⁅lZero, lOne⁆ = -lOne
  /-- `[L₁, L₋₁] = 2L₀`. -/ lie_lOne_lMinusOne : ⁅lOne, lMinusOne⁆ = (2 : ℂ) • lZero
  /-- `L₀` is diagonalizable with integer eigenvalues. -/
  iSup_eigenspace : ⨆ n : ℤ, Module.End.eigenspace lZero.toLinearMap (n : ℂ) = ⊤
  /-- The eigenvalues of `L₀` on `A/ℂ` are positive. -/ eigenspace_le_span_one : ∀ n : ℤ, n ≤ 0 →
    Module.End.eigenspace lZero.toLinearMap (n : ℂ) ≤ Submodule.span ℂ {1}

namespace AutOAlgebra

variable {A : Type*} [CommRing A] [Algebra ℂ A] (S : AutOAlgebra A)

/-- `A₊`, spanned by the `L₀`-eigenvectors of positive eigenvalue: the ideal of the point `0`.
See more: beilinson-drinfeld-hitchin, §3.5.7, unnumbered (p. 84).
Catalogue: rt-con-distinguished-point-0-morphism-sl2-g-graded-aut-o-algebra. -/
def positivePart : Ideal A :=
  Ideal.span {a | ∃ n : ℤ, 0 < n ∧ a ∈ Module.End.eigenspace S.lZero.toLinearMap (n : ℂ)}

/-- Condition (71): `L₁ A₊ ⊂ A₊`, so that `ℂL₋₁ + ℂL₀ + ℂL₁` fixes `0 ∈ Spec A`.
See more: beilinson-drinfeld-hitchin, §3.5.7, unnumbered (p. 84).
Catalogue: rt-con-distinguished-point-0-morphism-sl2-g-graded-aut-o-algebra. -/
def IsLOneInvariant : Prop :=
  ∀ a ∈ S.positivePart, S.lOne a ∈ S.positivePart

/-- An `Aut O`-equivariant `G`-bundle `E` on `Spec A` (`G` adjoint, Lie algebra `𝔤`), trivialised:
the gauge fields `ξᵢ ∈ A ⊗ 𝔤` by which `Lᵢ` (`i = -1, 0, 1`) acts, `Lᵢ ↦ Lᵢ + ξᵢ` on sections,
with the equivariance (flatness) relations `Lᵢ ξⱼ - Lⱼ ξᵢ + [ξᵢ, ξⱼ] = (i - j) ξ_{i+j}`, i.e.
`[Lᵢ + ξᵢ, Lⱼ + ξⱼ] = (i - j)(L_{i+j} + ξ_{i+j})`; `Lᵢ` acts on `A ⊗ 𝔤` through `A`.
See more: beilinson-drinfeld-hitchin, §3.5.7, unnumbered (p. 84).
Catalogue: rt-con-distinguished-point-0-morphism-sl2-g-graded-aut-o-algebra. -/
structure EquivariantBundle (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] where
  /-- The gauge field `ξ₋₁` of `L₋₁`. -/
  xiMinusOne : A ⊗[ℂ] 𝔤
  /-- The gauge field `ξ₀` of `L₀`. -/
  xiZero : A ⊗[ℂ] 𝔤
  /-- The gauge field `ξ₁` of `L₁`. -/
  xiOne : A ⊗[ℂ] 𝔤
  /-- `(i, j) = (0, -1)`: `L₀ ξ₋₁ - L₋₁ ξ₀ + [ξ₀, ξ₋₁] = ξ₋₁`. -/
  zero_minusOne : S.lZero.toLinearMap.rTensor 𝔤 xiMinusOne -
    S.lMinusOne.toLinearMap.rTensor 𝔤 xiZero + ⁅xiZero, xiMinusOne⁆ = xiMinusOne
  /-- `(i, j) = (0, 1)`: `L₀ ξ₁ - L₁ ξ₀ + [ξ₀, ξ₁] = -ξ₁`. -/
  zero_one : S.lZero.toLinearMap.rTensor 𝔤 xiOne - S.lOne.toLinearMap.rTensor 𝔤 xiZero +
    ⁅xiZero, xiOne⁆ = -xiOne
  /-- `(i, j) = (1, -1)`: `L₁ ξ₋₁ - L₋₁ ξ₁ + [ξ₁, ξ₋₁] = 2ξ₀`. -/
  one_minusOne : S.lOne.toLinearMap.rTensor 𝔤 xiMinusOne -
    S.lMinusOne.toLinearMap.rTensor 𝔤 xiOne + ⁅xiOne, xiMinusOne⁆ = (2 : ℂ) • xiZero

variable {S} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-- `σ : 𝔰𝔩₂ = ℂL₋₁ + ℂL₀ + ℂL₁ → 𝔤`, the action on the fibre `E₀ ≅ G` at the point `0`:
`(σ(L₋₁), σ(L₀), σ(L₁))` are the gauge fields evaluated along `ev : A → A/A₊ ≅ ℂ` (the `ℂ`-point
`0`, `ker ev = A₊`). Under (71) every `Lᵢ` maps `A` into `A₊`, so `σ` is a Lie map.
See more: beilinson-drinfeld-hitchin, §3.5.7, unnumbered (p. 84).
Catalogue: rt-con-distinguished-point-0-morphism-sl2-g-graded-aut-o-algebra. -/
def EquivariantBundle.sigma (E : S.EquivariantBundle 𝔤) (ev : A →ₐ[ℂ] ℂ)
    (_hev : RingHom.ker ev = S.positivePart) (_h71 : S.IsLOneInvariant) : 𝔤 × 𝔤 × 𝔤 :=
  let e : A ⊗[ℂ] 𝔤 →ₗ[ℂ] 𝔤 := TensorProduct.lid ℂ 𝔤 ∘ₗ ev.toLinearMap.rTensor 𝔤
  (e E.xiMinusOne, e E.xiZero, e E.xiOne)

/-- `σ : 𝔰𝔩₂ → 𝔤` up to `Ad(G)`-conjugation, as `(σ h, σ e, σ f) = (2σ(L₀), σ(L₋₁), -σ(L₁))`;
`Ad` acts by Lie algebra automorphisms (`hAd`), `G` the adjoint group.
See more: beilinson-drinfeld-hitchin, §3.5.7, unnumbered (p. 84).
Catalogue: rt-con-distinguished-point-0-morphism-sl2-g-graded-aut-o-algebra. -/
def EquivariantBundle.sl2Class {G : Type*} [Group G] (Ad : Representation ℂ G 𝔤)
    (_hAd : ∀ (x : G) (a b : 𝔤), Ad x ⁅a, b⁆ = ⁅Ad x a, Ad x b⁆) (E : S.EquivariantBundle 𝔤)
    (ev : A →ₐ[ℂ] ℂ) (hev : RingHom.ker ev = S.positivePart) (h71 : S.IsLOneInvariant) :
    Quot fun t t' : 𝔤 × 𝔤 × 𝔤 => ∃ x : G, t' = (Ad x t.1, Ad x t.2.1, Ad x t.2.2) :=
  Quot.mk _ ((2 : ℂ) • (E.sigma ev hev h71).2.1, (E.sigma ev hev h71).1,
    -(E.sigma ev hev h71).2.2)

end AutOAlgebra
