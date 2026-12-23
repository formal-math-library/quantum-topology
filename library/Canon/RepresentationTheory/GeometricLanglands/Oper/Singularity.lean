import Canon.AlgebraicGeometry.Group.Reductive.RootSL2
import Canon.CategoryTheory.Monoidal.SquareRoot
import Canon.RepresentationTheory.GeometricLanglands.Oper.Basic
import Canon.RepresentationTheory.GeometricLanglands.Oper.Stack

noncomputable section

universe u v w

open Function

section Singular

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [Algebra k A]
  {E : Type w} [AddCommGroup E] [Module A E]

/-- A connection with `(≤D)`-singularities on a `G`-torsor with Atiyah sequence
`0 → 𝔤_F → E_F → Θ_X → 0` (anchor `π`), a section of the `𝔤_F ⊗ ω_X(D)`-torsor `ConnD(F_G)`
induced from `Conn(F_G)` along `ω_X ↪ ω_X(D)`. `D` is given by a local equation `f`, a
non-zero-divisor, and `∇` by `ξ ↦ ∇_{f ξ}`: an `𝒪_X`-linear `Θ_X → E_F` with `π ∘ ∇ = f · id`.
For `f = 1` (`D = ∅`) these are the connections.
See more: beilinson-drinfeld-hitchin, §3.8.23, unnumbered.
Catalogue: rt-con-torsor-connections-singularities-connd. -/
structure SingularConnection (π : E →ₗ[A] Derivation k A A)
    [Module.Invertible A (Derivation k A A)] (D : nonZeroDivisors A) where
  /-- The map `ξ ↦ ∇_{f ξ}`, `f` the equation of `D`. -/
  toLinearMap : Derivation k A A →ₗ[A] E
  anchor_comp : π ∘ₗ toLinearMap = (D : A) • LinearMap.id

end Singular

section SingularOper

open ComplementaryLemmas

variable {k A P H : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing P]
  [Algebra k P] [Algebra A P] [IsScalarTower k A P] [CommRing H] [HopfAlgebra k H]

/-- A `(≤D)`-singular `𝔤`-oper on the `G`-torsor `F`: a `B`-reduction `F_B` (an `OperStructure`) and
a connection with `(≤D)`-singularities `∇` such that `c(∇) ∈ (𝔤/𝔟)_F ⊗ ω_X(D)` lies in `E^{-1}` and
each `α`-component is nowhere vanishing, i.e. `ξ ↦ c(∇_{f ξ})_α`, `Θ_X → 𝔤^F_{-α}`, is bijective
(BD 3.1.3 with `ConnD`, `ω_X(D)` for `Conn`, `ω_X`). Locally `∇ = ∂ + f⁻¹ (Σ ψ_α f_α + v)`,
`ψ_α` units.
See more: beilinson-drinfeld-hitchin, §3.8.23, unnumbered.
See more: frenkel-gaitsgory-local-geometric-langlands, §2.1, unnumbered.
Catalogue: rt-def-oper-singularities. -/
structure SingularOper (F : AlgebraicGeometry.AffineTorsor k A P H)
    [Module.Invertible A (Derivation k A A)] (I : Ideal H) (ι : Type*) (D : nonZeroDivisors A)
    extends SingularConnection (atiyahModuleAnchor F) D where
  /-- The underlying `B`-bundle `F_B`. -/
  bBundle : OperStructure F I ι
  mem_minusOne (ξ : Derivation k A A) : (toLinearMap ξ : Derivation k P P) ∈ bBundle.minusOne
  bijective_component (i : ι) : Bijective fun ξ => bBundle.component i ⟨_, mem_minusOne ξ⟩

end SingularOper

namespace AlgebraicGeometry.SlTwoOperForm

open PowerSeries

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- The universal `𝔤`-oper over `Op_𝔤(D) × D̂ = Spec (Fun Op_𝔤(D))⟦t⟧`, `𝔤 = 𝔰𝔩₂`, `G = PGL₂`,
in the trivialisation of `F_{B,Op_𝔤(D)}` given by the coordinate `t`: `Fun Op_𝔤(D) = k[q₀, q₁, …]`
and `∇ = ∂_t + f + (Σ qₙ tⁿ) e`.
See more: frenkel-gaitsgory-local-geometric-langlands, §1.3, unnumbered.
Catalogue: rt-con-universal-oper-bundle-reduction-connection-op-g. -/
def universal (k : Type u) [CommRing k] : SlTwoOperForm (MvPolynomial ℕ k)⟦X⟧ where
  form := !![0, PowerSeries.mk MvPolynomial.X; 1, 0]
  trace_form := by
    simp only [Matrix.trace_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, add_zero]
  isUnit_form := by
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, isUnit_one]

/-- The universal family of `G`-opers (`G = SL₂`) `(F_B, F_G, ∇)` over `Op_𝔤(O) = Spec A_𝔤(O)`,
`A_𝔤(O) = k[q₀, q₁, …]`: the lift of the universal `𝔤`-oper fixed by `ω_O^{1/2} = O dt^{1/2}` and
`y_α = y f`, `y ∈ kˣ`: `∇ = ∂_t + y f + y⁻¹ (Σ qₙ tⁿ) e` (`p₋₁ = y f`, `V_can = k · y⁻¹ e`).
See more: beilinson-drinfeld-hitchin, §3.5.1, unnumbered.
Catalogue: rt-con-universal-family-g-opers-opg. -/
def universalLift (k : Type u) [CommRing k] (y : kˣ) : SlTwoOperForm (MvPolynomial ℕ k)⟦X⟧ where
  form := !![0, algebraMap k _ ↑y⁻¹ * PowerSeries.mk MvPolynomial.X; algebraMap k _ ↑y, 0]
  trace_form := by
    simp only [Matrix.trace_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, add_zero]
  isUnit_form := by
    simpa only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one] using
      y.isUnit.map (algebraMap k (MvPolynomial ℕ k)⟦X⟧)

/-- A gauge action of `g ∈ B_ad(A)` (`G` adjoint, `B_ad = B(PGL₂)`), represented by
`(a, b; 0, 1)`, `a ∈ Aˣ`, on an oper connection in coordinate form (FG (1.1)) `∇ = ∂ + M`,
`M = ψ f + q`, `q ∈ 𝔟`: `∂ + g M g⁻¹ - ((∂ g) g⁻¹ - ½ tr((∂ g) g⁻¹))`, the Maurer–Cartan term
taken in `𝔭𝔤𝔩₂ ≅ 𝔰𝔩₂`, i.e. with its scalar part `½ tr((∂ g) g⁻¹) = ½ (∂ a) a⁻¹` removed (`2`
invertible). The Maurer–Cartan term is `(∂ g) g⁻¹`, as in `SlTwoOperForm.AdGauge`
(`M' g = g M - ∂ g - s g`). This departs from the gauge action of FG (1.2): the Maurer–Cartan
term used here is not the one in the cited formula, so the definition above is a change of
convention and not a transcription of (1.2).
See more: frenkel-gaitsgory-local-geometric-langlands, §1.1, equations (1.1)-(1.2).
Catalogue: rt-not-coordinate-form-oper-connection-gauge-transformation. -/
def gaugeAct [Invertible (2 : A)] (F : SlTwoOperForm A) (c : CurveCoordinate k A) (a : Aˣ)
    (b : A) : SlTwoOperForm A where
  form := !![(a : A), b; 0, 1] * F.form * !![↑a⁻¹, -(↑a⁻¹ * b); 0, 1] -
    (!![c.deriv a, c.deriv b; 0, 0] * !![↑a⁻¹, -(↑a⁻¹ * b); 0, 1] -
      (⅟2 * (c.deriv a * ↑a⁻¹)) • 1)
  trace_form := by
    have htr : F.form 0 0 + F.form 1 1 = 0 := by rw [← Matrix.trace_fin_two]; exact F.trace_form
    have ha : (a : A) * ↑a⁻¹ = 1 := a.mul_inv
    have h2 : (2 : A) * ⅟2 = 1 := mul_invOf_self 2
    simp only [Matrix.trace_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    linear_combination htr + F.form 0 0 * ha + (c.deriv a * ↑a⁻¹) * h2
  isUnit_form := by
    convert F.isUnit_form.mul a⁻¹.isUnit using 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.one_apply_ne one_ne_zero, smul_eq_mul, mul_zero, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    ring

end AlgebraicGeometry.SlTwoOperForm

namespace CategoryTheory.CharacterLineBundles

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}

/-- The `H`-bundle `ω_X^ρ̌` (`G` adjoint, `H = B/N`, characters the root lattice `ℤΦ`) induced
from `ω_X`, a `𝔾_m`-torsor given by its system `n ↦ ω_X^n`, along `ρ̌ : 𝔾_m → H`:
`L_μ = ω_X^{⟨μ, ρ̌⟩}`, `ρ̌` the sum of the fundamental coweights (`rhoCheckAdjoint`).
See more: frenkel-gaitsgory-local-geometric-langlands, §1.1, unnumbered.
Catalogue: rt-con-h-bundle-x-induced-canonical-bundle. -/
def omegaRhoCheck (b : P.Base) (Ω : CharacterLineBundles ℤ C) :
    CharacterLineBundles (P.rootSpan ℤ) C :=
  Ω.ofCocharacter b.rhoCheckAdjoint.toAddMonoidHom

/-- The lift attached to a square root `L` of `ω_X` (given by its system `n ↦ Lⁿ`) of the
`H_ad`-bundle `F_{H_ad} ≅ ω_X^ρ̌` of a `𝔤`-oper to an `H`-bundle (`G` semisimple, characters
`M`): `λ#(L)`, `L_μ = L^{⟨μ, 2ρ̌⟩}`; a lift of `F_{B_ad}` to `B`, hence of the oper to a
`G`-oper, is a lift of `F_{H_ad}`. At the fibre `ω_O^{1/2} / t ω_O^{1/2}` it is `F_H`.
See more: beilinson-drinfeld-hitchin, §3.4.1, unnumbered.
See more: beilinson-drinfeld-hitchin, §3.5.5, unnumbered.
Catalogue: rt-con-section-op-g-op-g-attached-square-root-omega-x.
Catalogue: rt-con-h-bundle-f0-h-opg-origin-fh-spec-c. -/
def sqrtLift [Fintype ι] (b : P.Base) (L : CharacterLineBundles ℤ C) : CharacterLineBundles M C :=
  L.ofCocharacter (P.toLinearMap.flip b.twoRhoCheck).toAddMonoidHom

end CategoryTheory.CharacterLineBundles

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}

open PowerSeries in
/-- The morphism `Der⁰ O → 𝔥` through which `Der⁰ O` acts on `F_H` beyond its obvious action:
`f(t) t d/dt ↦ f(0) ρ̌` (`f ∈ k⟦t⟧`), `ρ̌` the sum of the fundamental coweights, with
`𝔥 = Hom(ℤΦ, k)` the additive maps `ℤΦ →+ k` (`G` semisimple, characteristic zero).
See more: beilinson-drinfeld-hitchin, §3.5.5, unnumbered.
Catalogue: rt-con-h-bundle-f0-h-opg-origin-fh-spec-c. -/
def derZeroToCartan (b : P.Base) (k : Type*) [CommRing k] : k⟦X⟧ →ₗ[k] (P.rootSpan ℤ →+ k) :=
  LinearMap.smulRight (coeff (R := k) 0)
    ((Int.castAddHom k).comp b.rhoCheckAdjoint.toAddMonoidHom)

end RootPairing.Base

namespace CategoryTheory.MonoidalCategory.SquareRoot

variable {C : Type*} [Category C] [MonoidalCategory C] {K : C}

/-- An isomorphism of square roots of `K` (in the groupoid of square roots): `φ : L ≅ L'` with
`(φ ⊗ φ) ≫ (L' ⊗ L' ≅ K) = (L ⊗ L ≅ K)`. For `K = R ⊗̂ ω_O` the isomorphisms
`H⁰(α^* L_R) → R ⊗̂ ω_O^{1/2}` form the fibre of the double cover `X₂^ → X^` over `α`.
See more: beilinson-drinfeld-hitchin, §4.3.16, unnumbered.
Catalogue: rt-con-2-sheeted-covering-x2-x. -/
structure Iso (θ θ' : SquareRoot K) where
  /-- The isomorphism of the roots. -/
  hom : θ.root ≅ θ'.root
  comm : (hom.hom ⊗ₘ hom.hom) ≫ θ'.iso.hom = θ.iso.hom

end CategoryTheory.MonoidalCategory.SquareRoot
