/-
Statements: the classical limit of the SLn quantum trace and the SL3 quantum trace of punctured
surfaces.
-/
import Canon.QuantumTrace.SLn.DoublePointSign
import Canon.QuantumTrace.SLn.Monodromy
import Canon.QuantumTrace.SLn.Trace
import Canon.Surface.PuncturedBordered
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Classical limit and `SL₃` trace: statements

At `q = 1` the quantum trace of a knot is, up to a sign that only the self-crossings of its
projection decide, the trace of the Fock–Goncharov monodromy; for `n = 3` the trace exists on
closed webs of punctured surfaces over `ℤ[ω, ω⁻¹]` and there is no sign.
-/

open scoped Manifold ContDiff

universe u v t

namespace Skein

/-- **Classical limit of the Lê–Yu quantum trace.**  Let `n ≥ 2` and take `R = ℂ` and `q = 1`,
with all its roots `1`.  There is a quantum trace, and for every quantum trace `Tr`, every
triangulated punctured bordered surface and every generically immersed closed curve `α` in it:

* `α` is contractible or freely homotopic to a generically immersed tight curve;
* there is a sign `ε`, which is `1` for odd `n` and `(-1)^(n-1)` if `α` is contractible and
  simple, and which is the product of the signs of the double points
  (`Surface.doublePointSign`) of `α` and of a tight such curve, and `(-1)^(n-1)` times that of
  `α` if `α` is contractible, such that every vertically framed knot over `α` has at every point
  `x` the value `ε tr ρ_x(l)`, where `ρ_x(l)` is the monodromy along the itinerary `l` of such a
  curve, and `ε n` if `α` is contractible.

So the sign does not depend on the resolution of the crossings or on `x`, and each kink changes
it by `(-1)^(n-1)`.  The monodromy is that of an `SLₙ` local system `ρ_x`, which on a surface
without boundary lifts the framed `PGLₙ` local system with the coordinates `x ^ n`: the value of
every vertically framed knot over `α` is `ε(α) tr ρ_x(α)`, with a sign independent of `x`
(`Skein.slnQuantumTrace_eq_trace`).

Catalogue: qt-thm-w-classical-limit-of-the-leyu-sl-n-quantum-trace

Convention: the monodromy is the product of snake matrices along a tight representative, the correction of each self-crossing is taken against this representative, so that a tight curve has sign 1.
First proved or stated (we believe): Bonahon, Wong (2011), Quantum traces for representations of surface groups in SL2(C) [n = 2]; Kim (2020), SL3-laminations as bases for PGL3 cluster varieties for surfaces [n = 3]; Lê, Yu (2023), Quantum traces for SL_n-skein algebras [general n]. -/
theorem slnQuantumTrace_classicalLimit {n : ℕ} (hn : 2 ≤ n) :
    (∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] FockGoncharovTorus ℂ (1 : ℂˣ) lam n),
      IsSLnQuantumTrace n 1 Tr) ∧
    ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] FockGoncharovTorus ℂ (1 : ℂˣ) lam n),
      IsSLnQuantumTrace n 1 Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
        (h : lam.IsSmooth (𝓡∂ 2) o), Surface.IsPuncturedBordered o →
      ∀ α : C(AddCircle (1 : ℝ), S), Surface.IsGenericLoop (𝓡∂ 2) α →
        (α.Nullhomotopic ∨ ∃ β : C(AddCircle (1 : ℝ), S), α.Homotopic β ∧
          Surface.IsGenericLoop (𝓡∂ 2) β ∧ ∃ l, lam.IsTightLoop β l) ∧
        ∃ ε : ℤˣ, (Odd n → ε = 1) ∧
          (α.Nullhomotopic → Function.Injective α → ε = (-1) ^ (n - 1)) ∧
          (∀ (β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)),
            α.Homotopic β → Surface.IsGenericLoop (𝓡∂ 2) β → lam.IsTightLoop β l →
            ε = Surface.doublePointSign n α * Surface.doublePointSign n β) ∧
          (α.Nullhomotopic → ε = (-1) ^ (n - 1) * Surface.doublePointSign n α) ∧
        ∀ (W : FramedWeb (𝓡∂ 2) S n) (x : lam.smallVertices n → ℂˣ), W.IsVerticalKnot α →
          (∀ (β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)),
            α.Homotopic β → Surface.IsGenericLoop (𝓡∂ 2) β → lam.IsTightLoop β l →
            FockGoncharovTorus.eval x
                (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W)) =
              ((ε : ℤ) : ℂ) * (lam.monodromy n x
                (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace) ∧
          (α.Nullhomotopic →
            FockGoncharovTorus.eval x
                (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W)) =
              ((ε : ℤ) : ℂ) * n) := sorry

/-- **The `SL₃` quantum trace of a punctured surface** (Douglas; Kim; Lê–Yu).  Let `S` be a
surface without boundary, closed but for finitely many punctures, with an ideal triangulation
`lam`, let `R = ℤ[ω, ω⁻¹]` and `q = ω^9`.  There is one `R`-algebra homomorphism `Tr` from the
`SL₃` skein algebra at `q^(1/3) = ω^3` to the cube-root Fock–Goncharov torus, with
`Z_v Z_u = ω^(2 ε(v,u)) Z_u Z_v`, such that

* for every `c ≠ 0` in `ℂ`, substituting `c` for `ω` in the coefficients of the monomials gives a
  `ℂ`-algebra homomorphism between the specialised algebras;
* at `c = 1` the value at `z` of the class of any vertically framed knot, its projection any
  closed curve `γ`, is the trace of the monodromy `ρ_z(γ)`: that of the product of snake matrices
  along a tight curve freely homotopic to `γ`, and `3` if `γ` is contractible; one of the two cases
  always occurs.

Here `ρ_z` is the representation of the fundamental group in `SL₃(ℂ)`, well defined up to
conjugation, that Fock and Goncharov build from the cube roots `z`: the value is its trace at `γ`
(`Skein.slThreeQuantumTrace_eq_trace`).

Catalogue: qt-thm-w-sl-3-quantum-trace-for-punctured-surfaces-dougla

Convention: naturality and injectivity are no part of the claim; surfaces and triangulations are smooth; χ < 0 enters through the existence of the triangulation; ρ_z(γ) is computed from an itinerary of γ by snake matrices in the cube roots z.
First proved or stated (we believe): Douglas (2021), Quantum traces for SL_n(C): the case n = 3; Kim (2020), SL3-laminations as bases for PGL3 cluster varieties for surfaces. -/
theorem exists_slThreeQuantumTrace (S : Type u) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hS : Surface.IsPuncturedBordered o)
    (hb : (𝓡∂ 2).boundary S = ∅)
    {F : Type v} {E : Type t} [Fintype F] (lam : Surface.IdealTriangulation S F E)
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ Tr : SLnSkeinAlgebra 3 o (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (1 : ℤ)).unit ^ 3) →ₐ[LaurentPolynomial ℤ]
        QuantumTorus (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T (1 : ℤ)).unit
          (lam.exchangeForm 3),
      (∀ c : ℂˣ, ∃ Tc : SLnSkeinAlgebra 3 o ℂ (c ^ 3) →ₐ[ℂ] QuantumTorus ℂ c (lam.exchangeForm 3),
        ∀ (W : {W : FramedWeb (𝓡∂ 2) S 3 // W.IsClosed})
          (k : (lam.smallVertices 3 → ℤ) →₀ LaurentPolynomial ℤ),
          Tr (SLnSkeinAlgebra.mk o _ _ W) =
              k.sum (fun a r => r • QuantumTorus.e _ (lam.exchangeForm 3) a) →
          Tc (SLnSkeinAlgebra.mk o ℂ (c ^ 3) W) =
              k.sum (fun a r => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) c r •
                QuantumTorus.e c (lam.exchangeForm 3) a)) ∧
      ∀ (γ : C(AddCircle (1 : ℝ), S)) (W : {W : FramedWeb (𝓡∂ 2) S 3 // W.IsClosed}),
        W.1.IsVerticalKnot γ →
        (γ.Nullhomotopic ∨ ∃ β : C(AddCircle (1 : ℝ), S), γ.Homotopic β ∧
          ∃ l, lam.IsTightLoop β l) ∧
        ∀ (z : lam.smallVertices 3 → ℂˣ)
          (k : (lam.smallVertices 3 → ℤ) →₀ LaurentPolynomial ℤ),
          Tr (SLnSkeinAlgebra.mk o _ _ W) =
              k.sum (fun a r => r • QuantumTorus.e _ (lam.exchangeForm 3) a) →
          (∀ (β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)),
            γ.Homotopic β → lam.IsTightLoop β l →
            k.sum (fun a r => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 r *
                ∏ v, (z v : ℂ) ^ a v) = (lam.monodromy 3 z
                  (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace) ∧
          (γ.Nullhomotopic →
            k.sum (fun a r => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 r *
                ∏ v, (z v : ℂ) ^ a v) = 3) := sorry

end Skein
