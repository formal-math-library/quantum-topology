/-
The classical limit of the skein algebra of arcs and links.
-/
import Canon.RingTheory.Poisson.ClassicalLimit
import Canon.Skein.RogerYang
import Canon.Skein.RogerYang.ClassicalLimit
import Canon.Skein.RogerYang.ClassicalLimit.Projection
import Canon.Skein.RogerYang.Simple
import Canon.Surface.Punctured
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Teichmuller.MondelloBracket
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The classical limit of the skein algebra of arcs and links

At `q ^ (1/2) = 1` the skein algebra of arcs and links becomes `Skein.RogerYang.ClassicalLimit`, a
commutative Poisson algebra whose bracket comes from commutators, and arcs go to lambda lengths,
loops to traces, compatibly with the bracket of Mondello.  Over formal power series the algebra is
free and so deformation-quantises its image in functions on decorated Teichmüller space.

## Main statements

* `Skein.RogerYang.classicalLimit_isPoissonMap`: the classical limit and the map to functions.
* `Skein.RogerYang.deformationQuantises_decoratedTeichmuller`: the deformation quantisation.
-/

open scoped Manifold ContDiff
open Teichmuller

noncomputable section

universe u

namespace Skein.RogerYang

/-- **Roger–Yang's classical limit.**  Over the Laurent polynomials in `s = q ^ (1/2)` and the
punctures with complex coefficients the skein module is an algebra `A` under stacking, whose
commutators are multiples of `s - 1`.  The algebra `C(Σ)` at `s = 1` (`ClassicalLimit`) is
commutative, and `ClassicalLimit.projection` is a homomorphism `π` from `A` onto it with kernel
`(s - 1) A`.  It has a Poisson bracket that divides commutators by `s - 1`: the bracket of `π a`
and `π b` is `π z` for every `z` with `a b - b a = (s - 1) z`.  There is one homomorphism `Φ` of
`ℂ`-algebras of `C(Σ)` to the smooth functions on decorated Teichmüller space that sends a
puncture to the length of its horocycle and a reduced multicurve (`IsEssentialParam`) to the
product of its generalized traces.  It gives every crossingless link that product, and it is
Poisson up to one nonzero real constant `c`, for Mondello's bracket in the lambda lengths of any
ideal triangulation.

Catalogue: qt-thm-w-rogeryang-classical-limit-arcs-to-lambda-lengths
Convention: the base change to `ℂ` of the integral algebra is the module over `ℂ[s^±][v^±]`; triangulations are smooth and positively oriented.
First proved or stated (we believe): Roger, Yang (2011), The skein algebra of arcs and links and the decorated Teichmüller space. -/
theorem classicalLimit_isPoissonMap :
    ∃ c : ℝ, c ≠ 0 ∧
    ∀ (Sbar : Type u) [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
      [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (o : Manifold.Orientation (𝓡 2) Sbar)
      (U : TopologicalSpace.Opens Sbar) (g n : ℕ),
      Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n → 1 ≤ n → 2 < 2 * g + n →
    let ι : U → Sbar := Subtype.val
    let V : Set Sbar := (Set.range ι)ᶜ
    ∀ (s : (AddMonoidAlgebra (LaurentPolynomial ℂ) (V →₀ ℤ))ˣ)
      (u : V → (AddMonoidAlgebra (LaurentPolynomial ℂ) (V →₀ ℤ))ˣ)
      (u₁ : V → (AddMonoidAlgebra ℂ (V →₀ ℤ))ˣ),
      s.val = AddMonoidAlgebra.single 0 (LaurentPolynomial.T 1) →
      (∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
      (∀ v, (u₁ v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
    let R := AddMonoidAlgebra (LaurentPolynomial ℂ) (V →₀ ℤ)
    let R₁ := AddMonoidAlgebra ℂ (V →₀ ℤ)
    let spec : R →+* R₁ :=
      AddMonoidAlgebra.mapRingHom _ (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1)
    let C := ClassicalLimit o R₁ u₁
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (e : SkeinModule o R s u ≃ₗ[R] A),
      (∀ α β : Link V, e (SkeinModule.mk o R s u (α.stack β)) =
        e (SkeinModule.mk o R s u α) * e (SkeinModule.mk o R s u β)) ∧
      e (SkeinModule.mk o R s u (Link.empty V)) = 1 ∧
      (∀ a b : A, ∃ z, a * b - b * a = (s.val - 1) • z) ∧
    ∃ hc : ∀ a b : C, a * b = b * a,
    letI : CommRing C := { (inferInstance : Ring C) with mul_comm := hc }
    ∃ (π : A →+* C) (B : PoissonAlgebra R₁ C),
      (∃ (hs₁ : spec s.val = 1) (hu : ∀ v, spec (u v).val = (u₁ v).val),
        ∀ a, π (e a) = ClassicalLimit.projection o spec hs₁ hu a) ∧
      Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∃ b, a = (s.val - 1) • b) ∧
      (∀ a b z, a * b - b * a = (s.val - 1) • z → B.bracket (π a) (π b) = π z) ∧
    letI : Algebra ℂ C := ((algebraMap R₁ C).comp (algebraMap ℂ R₁)).toAlgebra
    let P : (C →ₐ[ℂ] DecoratedSpace ι → ℂ) → Prop := fun Φ =>
      (∀ (v : V) x,
        Φ (algebraMap R₁ C (u₁ v).val) x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ)) ∧
      (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
      ∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ),
        IsEssentialParam L k w →
        ∀ x, Φ (π (e (SkeinModule.mk o R s u L))) x = classicalValue x k w
    ∃ Φ, P Φ ∧ (∀ Φ', P Φ' → Φ' = Φ) ∧
      (∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless k w →
        ∀ x, Φ (π (e (SkeinModule.mk o R s u L))) x = classicalValue x k w) ∧
      ∀ oU : Manifold.Orientation (𝓡 2) U, oU.Preserves o ι →
      ∀ (F E : Type) [Fintype F] [Fintype E] [DecidableEq E]
        (T : Surface.IdealTriangulation U F E), T.IsSmooth (𝓡 2) oU →
      let coord : DecoratedSpace ι → E → ℝ := fun x e =>
        Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)
      ∀ (a b : C) (Ga Gb : (E → ℝ) → ℂ),
        ContDiffOn ℝ ∞ Ga {y | ∀ e, 0 < y e} → ContDiffOn ℝ ∞ Gb {y | ∀ e, 0 < y e} →
        (∀ x, Φ a x = Ga (coord x)) → (∀ x, Φ b x = Gb (coord x)) →
        ∀ x, mondelloBracket T (coord x) Ga Gb = (c : ℂ) * Φ (B.bracket a b) x :=
  sorry

/-- **The Roger–Yang skein algebra deformation-quantises decorated Teichmüller space.**  Over the
Laurent polynomials in the punctures with coefficients in `ℂ⟦h⟧`, at `q = exp (h / 4)`, the skein
algebra is free, so free of `h`-torsion; the algebra `C(Σ)` at `h = 0` (`ClassicalLimit`) is
commutative and, with a Poisson bracket, is its classical limit at `h` along the map `p` of
Roger and Yang (`ClassicalLimit.projection`, `PoissonAlgebra.IsClassicalLimit`); and the Roger–Yang map to smooth functions on decorated
Teichmüller space, with horocycle lengths as values of the punctures and the products of lambda
lengths and `2 cosh (ℓ / 2)` as values of crossingless links, is an injective homomorphism of
Poisson algebras.

Catalogue: qt-thm-w-the-rogeryang-skein-algebra-deformation-quantise
Convention: `R_h` is Mathlib's monoid algebra of `V →₀ ℤ` over its power series; the bracket of functions in Roger–Yang's normalisation is `4` times the bivector with coefficient `1/4` per unordered pair of ends, as their p.26 gives for `q = exp (h / 4)`; `2cosh` is taken on simple knots, of curling number `0`.
First proved or stated (we believe): Roger, Yang (2011), The skein algebra of arcs and links and the decorated Teichmüller space (quantisation of classical limit, Poisson map); Moon, Wong (2022), Consequences of the compatibility of skein algebra and cluster algebra on surfaces (injectivity); Bloomquist, Karuo, Lê (2023), Degenerations of skein algebras and quantum traces (injectivity, independently). -/
theorem deformationQuantises_decoratedTeichmuller (Sbar : Type u) [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) (U : TopologicalSpace.Opens Sbar) (g n : ℕ)
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) :
    let ι : U → Sbar := Subtype.val
    let V : Set Sbar := (Set.range ι)ᶜ
    ∀ (s : (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ)
      (u : V → (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ)
      (u₁ : V → (AddMonoidAlgebra ℂ (V →₀ ℤ))ˣ),
      s.val = AddMonoidAlgebra.single 0 (PowerSeries.rescale (1 / 8 : ℂ) (PowerSeries.exp ℂ)) →
      (∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
      (∀ v, (u₁ v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
    let R := AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ)
    let h : R := AddMonoidAlgebra.single 0 PowerSeries.X
    let R₁ := AddMonoidAlgebra ℂ (V →₀ ℤ)
    let spec : R →+* R₁ := AddMonoidAlgebra.mapRingHom _ PowerSeries.constantCoeff
    let C := ClassicalLimit o R₁ u₁
    Module.Free R (SkeinModule o R s u) ∧ (∀ x : SkeinModule o R s u, h • x = 0 → x = 0) ∧
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (e : SkeinModule o R s u ≃ₗ[R] A),
      (∀ α β : Link V, e (SkeinModule.mk o R s u (α.stack β)) =
        e (SkeinModule.mk o R s u α) * e (SkeinModule.mk o R s u β)) ∧
      e (SkeinModule.mk o R s u (Link.empty V)) = 1 ∧
      (∀ a b : A, ∃ z, a * b - b * a = h • z) ∧
    ∃ hc : ∀ a b : C, a * b = b * a,
    letI : CommRing C := { (inferInstance : Ring C) with mul_comm := hc }
    ∃ (π : A →+* C) (B : PoissonAlgebra R₁ C),
      (∃ (hs₁ : spec s.val = 1) (hu : ∀ v, spec (u v).val = (u₁ v).val),
        ∀ a, π (e a) = ClassicalLimit.projection o spec hs₁ hu a) ∧
      B.IsClassicalLimit spec π h ∧
    letI : Algebra ℂ C := ((algebraMap R₁ C).comp (algebraMap ℂ R₁)).toAlgebra
    ∃ Φ : C →ₐ[ℂ] DecoratedSpace ι → ℂ, Function.Injective Φ ∧
      (∀ (v : V) x,
        Φ (algebraMap R₁ C (u₁ v).val) x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ)) ∧
      (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
      (∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless k w →
        ∀ x, Φ (π (e (SkeinModule.mk o R s u L))) x = classicalValue x k w) ∧
      ∀ oU : Manifold.Orientation (𝓡 2) U, oU.Preserves o ι →
      ∀ (F E : Type) [Fintype F] [Fintype E] [DecidableEq E]
        (T : Surface.IdealTriangulation U F E), T.IsSmooth (𝓡 2) oU →
      ∀ (a b : C) (Ga Gb : (E → ℝ) → ℂ),
        ContDiffOn ℝ ∞ Ga {y | ∀ e, 0 < y e} → ContDiffOn ℝ ∞ Gb {y | ∀ e, 0 < y e} →
        (∀ x, Φ a x = Ga fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) →
        (∀ x, Φ b x = Gb fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) →
        ∀ x, 4 * mondelloBracket T
            (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) Ga Gb =
          Φ (B.bracket a b) x :=
  sorry

end Skein.RogerYang
