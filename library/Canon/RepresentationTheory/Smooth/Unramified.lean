import Canon.AlgebraicGeometry.Group.Reductive.Split
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Group.ModularCharacter

noncomputable section

universe u

open CategoryTheory Polynomial
open scoped WithZero Matrix

namespace Valuation

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

/-- The normalised order `ord_F(x) = -log v(x)` of a unit, a homomorphism `F^× → ℤ`.
See more: getz-hahn, §9.3, unnumbered.
Catalogue: nt-con-the-map-ord-m. -/
def ordUnitsMul : Fˣ →* Multiplicative ℤ where
  toFun x := .ofAdd (-WithZero.log (v x))
  map_one' := by simp only [Units.val_one, map_one, WithZero.log_one, neg_zero, ofAdd_zero]
  map_mul' x y := by
    rw [Units.val_mul, map_mul, WithZero.log_mul (v.ne_zero_iff.2 x.ne_zero)
      (v.ne_zero_iff.2 y.ne_zero), neg_add, ofAdd_add]

end Valuation

namespace AlgebraicGeometry.AffineGroupScheme

variable {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (M : CommAlgCat.{u} F ⥤ GrpCat.{u})

/-- `ord_M : M(F) → X_*(M) = Hom(X^*(M), ℤ)`, `⟨ord_M(m), χ⟩ = ord_F(χ(m)) = -log v(χ(m))` for every
`F`-rational character `χ ∈ X^*(M)`; a homomorphism in `m`.
See more: getz-hahn, §9.3, unnumbered.
Catalogue: nt-con-the-map-ord-m. -/
def ord : M.obj (.of F F) →* (characterGroup M →* Multiplicative ℤ) where
  toFun m :=
    { toFun := fun χ => v.ordUnitsMul (χ.1 (.of F F) m)
      map_one' := map_one v.ordUnitsMul
      map_mul' := fun χ ψ => map_mul v.ordUnitsMul (χ.1 (.of F F) m) (ψ.1 (.of F F) m) }
  map_one' := MonoidHom.ext fun χ =>
    show v.ordUnitsMul (χ.1 (.of F F) 1) = 1 by rw [map_one, map_one]
  map_mul' m n := MonoidHom.ext fun χ =>
    show v.ordUnitsMul (χ.1 (.of F F) (m * n)) =
        v.ordUnitsMul (χ.1 (.of F F) m) * v.ordUnitsMul (χ.1 (.of F F) n) by rw [map_mul, map_mul]

/-- `M(F)^o = ker ord_M`: the `m` with `v(χ(m)) = 1`, i.e. `χ(m) ∈ O_F^×`, for all `χ ∈ X^*(M)`.
See more: getz-hahn, §9.3, eq. (9.3.3).
Catalogue: nt-def-the-subgroup-m-f-o-and-the-lattice-m. -/
abbrev ordKernel : Subgroup (M.obj (.of F F)) := (ord v M).ker

/-- `Λ(M) ⊆ X_*(M)`, the image of `ord_M`; `1 → M(F)^o → M(F) → Λ(M) → 1` is exact.
See more: getz-hahn, §9.3, eq. (9.3.3).
Catalogue: nt-def-the-subgroup-m-f-o-and-the-lattice-m. -/
abbrev ordLattice : Subgroup (characterGroup M →* Multiplicative ℤ) := (ord v M).range

/-- The unramified quasi-characters `χ : M(F) → ℂ^×`: those trivial on `M(F)^o`, i.e. the
characters of `M(F)/M(F)^o ≅ Λ(M)`.
See more: getz-hahn, Definition 9.7.
Catalogue: nt-def-unramified-character-2. -/
def unramifiedCharacters : Subgroup (M.obj (.of F F) →* ℂˣ) where
  carrier := {χ | ∀ m ∈ ordKernel v M, χ m = 1}
  one_mem' _ _ := rfl
  mul_mem' {χ ψ} hχ hψ m hm := by rw [MonoidHom.mul_apply, hχ m hm, hψ m hm, one_mul]
  inv_mem' {χ} hχ m hm := by rw [MonoidHom.inv_apply, hχ m hm, inv_one]

end AlgebraicGeometry.AffineGroupScheme

namespace MonoidHom

/-- A character `χ` of `M(F)`, embedded in `G(F)` by `ι`, is regular: its stabiliser in the relative
Weyl group `W = N_{G(F)}(M(F))/M(F)` is trivial, i.e. every `n ∈ N_{G(F)}(M(F))` with
`χ(n m n⁻¹) = χ(m)` for all `m ∈ M(F)` lies in `M(F)`.
See more: getz-hahn, §9.3, unnumbered.
Catalogue: nt-def-regular-character. -/
def IsRegularCharacter {M G : Type*} [Group M] [Group G] (ι : M →* G) (χ : M →* ℂˣ) : Prop :=
  ∀ n ∈ Subgroup.normalizer (ι.range : Set G),
    (∀ m m' : M, ι m' = n * ι m * n⁻¹ → χ m' = χ m) → n ∈ ι.range

end MonoidHom

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] (P : Subgroup G)

/-- The space of `Ind_P^G(σ)`: `f : G → ℂ` with `f(pg) = σ(p) f(g)`, right invariant under some
open subgroup (smooth).
See more: getz-hahn, Definition 9.8.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 181.
See more: arthur-intro-trace-formula, (26.1).
Catalogue: nt-def-unramified-principal-series-representation. -/
def smoothInducedSpace (σ : P → ℂ) : Submodule ℂ (G → ℂ) where
  carrier := {f | (∀ (p : P) g, f (p * g) = σ p * f g) ∧
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ g, ∀ u ∈ U, f (g * u) = f g}
  zero_mem' := ⟨fun _ _ => (mul_zero _).symm, ⊤, isOpen_univ, fun _ _ _ => rfl⟩
  add_mem' {f f'} hf hf' := by
    obtain ⟨hf, U, hU, hfU⟩ := hf
    obtain ⟨hf', U', hU', hfU'⟩ := hf'
    exact ⟨fun p g => by simp only [Pi.add_apply, hf p g, hf' p g, mul_add], U ⊓ U',
      hU.inter hU', fun g u hu => by simp only [Pi.add_apply, hfU g u hu.1, hfU' g u hu.2]⟩
  smul_mem' c {f} hf := by
    obtain ⟨hf, U, hU, hfU⟩ := hf
    exact ⟨fun p g => by simp only [Pi.smul_apply, smul_eq_mul, hf p g, mul_left_comm], U, hU,
      fun g u hu => by simp only [Pi.smul_apply, hfU g u hu]⟩

/-- `Ind_P^G(σ)`: `G` acting on `smoothInducedSpace P σ` by right translation, `(h · f)(g) = f(gh)`.
See more: getz-hahn, Definition 9.8.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 181.
See more: arthur-intro-trace-formula, (26.1).
Catalogue: nt-def-unramified-principal-series-representation. -/
def inducedRep [IsTopologicalGroup G] (σ : P → ℂ) :
    Representation ℂ G (P.smoothInducedSpace σ) where
  toFun h := (LinearMap.funLeft ℂ ℂ (· * h)).restrict fun f ⟨hf, U, hU, hfU⟩ =>
    ⟨fun p g => by simp only [LinearMap.funLeft_apply, mul_assoc, hf p (g * h)],
      U.comap (MulAut.conj h⁻¹).toMonoidHom,
      show IsOpen ((fun g => h⁻¹ * g * h⁻¹⁻¹) ⁻¹' (U : Set G)) from hU.preimage (by fun_prop),
      fun g u hu => by
        have e : g * u * h = g * h * (h⁻¹ * u * h⁻¹⁻¹) := by group
        show f (g * u * h) = f (g * h)
        rw [e]; exact hfU _ _ hu⟩
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    simp only [LinearMap.restrict_apply, LinearMap.funLeft_apply, mul_one, Module.End.one_apply])
  map_mul' h h' := LinearMap.ext fun f => Subtype.ext (funext fun g =>
    show f.1 (g * (h * h')) = f.1 (g * h * h') by rw [mul_assoc])

/-- The unramified principal series `I(χ) = Ind_P^G(δ_P^{1/2} χ)` of `G(F)`, for `P = P(F)` a
minimal parabolic with Levi quotient `π : P(F) → M(F)` and `χ` an unramified character of `M(F)`:
`f(pg) = δ_P(p)^{1/2} χ(π p) f(g)`, `δ_P` the modular character of `P(F)`.
See more: getz-hahn, Definition 9.8.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 181.
See more: arthur-intro-trace-formula, (26.1).
Catalogue: nt-def-unramified-principal-series-representation. -/
def unramifiedPrincipalSeries [IsTopologicalGroup G] [LocallyCompactSpace P] {F : Type u} [Field F]
    (v : Valuation F ℤᵐ⁰) {M : CommAlgCat.{u} F ⥤ GrpCat.{u}} (π : P →* M.obj (.of F F))
    (χ : AlgebraicGeometry.AffineGroupScheme.unramifiedCharacters v M) :
    Representation ℂ G (P.smoothInducedSpace fun p =>
      ((NNReal.sqrt (MeasureTheory.Measure.modularCharacter p) : ℝ) : ℂ) * (χ.1 (π p) : ℂ)) :=
  P.inducedRep _

end Subgroup

namespace ConjClasses

/-- The Satake parameters of a semisimple class `c` of `Ĝ` (the Langlands class of an unramified
representation) through `r : Ĝ → GL_n(ℂ)`: the eigenvalues of `r(t)`, `t ∈ c`, with multiplicity,
i.e. the roots of its characteristic polynomial (independent of `t`).
See more: getz-hahn, §9.2, unnumbered (after Corollary 9.5).
Catalogue: nt-def-satake-parameters. -/
def satakeParameters {Ĝ : Type*} [Group Ĝ] {n : ℕ} (r : Ĝ →* GL (Fin n) ℂ) (c : ConjClasses Ĝ) :
    Multiset ℂ :=
  Quotient.lift (fun t => (r t : Matrix (Fin n) (Fin n) ℂ).charpoly.roots) (fun a b hab => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 hab
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
      Matrix.charpoly_units_conj]) c

end ConjClasses
