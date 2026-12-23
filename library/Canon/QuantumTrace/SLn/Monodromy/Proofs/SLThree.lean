/-
Proof of the existence of the SL3 quantum trace of a punctured surface.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.LimitValues
import Canon.Lemmas.QuantumTrace.SLn.SignInvariantModelTrace
import Canon.Lemmas.QuantumTrace.SLn.SLThreeAssembly
import Canon.Lemmas.Skein.SLnCounit.HalfPlaneEvaluation
import Canon.Lemmas.Skein.SLnCounit.RowBalance
import Canon.Lemmas.Skein.SLnCounit.SignWebVal
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem
import Canon.QuantumTrace.SLn.Monodromy.Statements

/-!
# The `SL₃` quantum trace of a punctured surface: proof

The proof of `Skein.exists_slThreeQuantumTrace`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Surface SLnSkein SLnSkein.VectorCat

universe u v t

noncomputable section

namespace Skein

/-- `Skein.exists_slThreeQuantumTrace`.

Route: Lê–Yu's trace at `n = 3`, in place of Douglas's construction by bridge position and
moves.  As there, a web is cut along the triangulation, by the cut theorem of Lê and Sikora
(`Surface.IsEdgeGluing.existsUnique_isSLnSplittingHom`), and the traces of the triangles match
along the edges, being homogeneous there (`SLnTriangle.triangleImage_mem_span`).  The trace of one
triangle does not come from a quantum torus frame of its skein algebra, but from the relations of
Chekhov and Shapiro between the transport matrices of its corners
(`SLnTriangle.isExchange_cornerArcs`, `SLnTriangle.exists_algHom_triangleTorus`), with the
half-plane evaluation that the Reshetikhin–Turaev functor gives on standard drawings
(`Skein.SLnCounit.exists_isEvaluation`).  So far the trace is over `ℤ[t, t⁻¹]`, where `t ↦ -t`
acts on a web by the parity of its vertices
(`SLnTriangle.exists_signInvariant_trace_of_evaluation`).  On closed webs of a surface without
boundary the coefficients are then even, so the trace descends to the cube roots, with all its
specialisations (`Skein.exists_slThreeQuantumTrace_of_trace`).  At `1` it is a complex quantum
trace: a knot is moved to general position over a generic curve, and its value is the classical
limit, computed by a state sum over short pieces (`Skein.classicalLimit_of_splitting`). -/
theorem exists_slThreeQuantumTrace_proved (S : Type u) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hS : Surface.IsPuncturedBordered o)
    (hb : (𝓡∂ 2).boundary S = ∅)
    {F : Type v} {E : Type t} [Fintype F] (lam : Surface.IdealTriangulation S F E)
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ Tr : SLnSkeinAlgebra 3 o (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (1 : ℤ)).unit ^ 3) →ₐ[LaurentPolynomial ℤ]
        QuantumTorus (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T (1 : ℤ)).unit
          (lam.exchangeForm 3),
      (∀ c : ℂˣ, ∃ Tc : SLnSkeinAlgebra 3 o ℂ (c ^ 3) →ₐ[ℂ]
          QuantumTorus ℂ c (lam.exchangeForm 3),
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
                ∏ v, (z v : ℂ) ^ a v) = 3) := by
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  have hσ : LaurentPolynomial.negVariable
      (((LaurentPolynomial.isUnit_T (R := ℤ) (1 : ℤ)).unit : (LaurentPolynomial ℤ)ˣ) :
        LaurentPolynomial ℤ) =
      -(((LaurentPolynomial.isUnit_T (R := ℤ) (1 : ℤ)).unit : (LaurentPolynomial ℤ)ˣ) :
        LaurentPolynomial ℤ) := by
    rw [IsUnit.unit_spec, LaurentPolynomial.negVariable, LaurentPolynomial.eval₂_T, zpow_one,
      Units.val_neg, IsUnit.unit_spec]
  set q := (LaurentPolynomial.isUnit_T (R := ℤ) (1 : ℤ)).unit with hq
  obtain ⟨ε, hev, hval⟩ := SLnCounit.exists_isEvaluation (n := 3) (q ^ 3) (by decide)
  have hσ3 : LaurentPolynomial.negVariable
      ((q ^ 3 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      -((q ^ 3 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hσ, Odd.neg_pow (by decide)]
  refine exists_slThreeQuantumTrace_of_trace
    (fun R _ _ w S S₀ _ _ _ _ _ _ o o₀ a b pr _ hg =>
      hg.existsUnique_isSLnSplittingHom (by decide) (w ^ 3))
    (_root_.SLnTriangle.exists_signInvariant_trace_of_evaluation hσ hev
      (fun W L G hL hG j hj => SLnCounit.exists_signCount_eq_of_isValue _ hval hL hG hj)
      (fun W => by rw [hval]; exact SLnCounit.map_webVal hσ3 W)
      fun S S₀ _ _ _ _ _ _ o o₁ a b pr hg =>
        (hg.existsUnique_isSLnSplittingHom (by decide) (q ^ 3)).exists)
    ?_ hS hb h
  intro Tr hTr S _ _ _ o F E _ lam h hS α hα
  have := classicalLimit_of_splitting (n := 3) (by decide)
    (fun S S₀ _ _ _ _ _ _ o o₀ a b pr _ hg =>
      hg.existsUnique_isSLnSplittingHom (by decide) ((1 : ℂˣ) ^ 3)) Tr hTr o lam h hα
  simpa only [Nat.cast_ofNat] using this

end Skein
