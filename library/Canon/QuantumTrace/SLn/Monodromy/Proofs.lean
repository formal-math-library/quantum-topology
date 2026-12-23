/-
Proof of the classical limit of Lê and Yu's SLn quantum trace.
-/
import Canon.QuantumTrace.SLn.Monodromy.Statements
import Canon.QuantumTrace.SLn.Trace.Proofs
import Canon.Lemmas.QuantumTrace.SLn.Classical.LimitValues
import Canon.Lemmas.QuantumTrace.SLn.Classical.TightParity

/-!
# The classical limit of the `SLₙ` quantum trace: proof

A trace exists by `Skein.exists_slnQuantumTrace_proved`, and the splitting homomorphisms that come
with it determine the values of every trace on vertically framed knots.
-/

open scoped Manifold ContDiff

universe u v t

namespace Skein

/-- **Classical limit of the Lê–Yu quantum trace**, proof of
`Skein.slnQuantumTrace_classicalLimit`.

Route: for `n = 2` the source's Theorem 1 is its Theorem 11 on a surface without boundary, whose
state sum is at `ω = 1` the one that Lemmas 3 and 4 give for the trace of the monodromy.  For every
`n` the existence of the trace and the compatibility with cutting, its Theorem 11, are Lê and Yu's
theorem and Lê and Sikora's splitting theorem (`Skein.exists_slnQuantumTrace_proved`).  As in
Lemmas 3 and 4 a knot is cut along the edges and its value is the trace of the product of the
corner matrices of its pieces (`Skein.exists_eval_mk_verticalKnot_eq_routeValue`,
`Surface.IdealTriangulation.IsSmooth.exists_tightRoute`).  Departures: the source takes the sign
from a lift of the monodromy along the tangent of the curve or from a spin structure (Theorem 9,
obtained from Theorem 8 by Barrett's isomorphism, and Proposition 10); none of these is used, and
the sign comes from the self-crossings: the end points of the pieces on an edge may exchange their
heights (`Skein.hasEndExchange_isTransverseArc`), turning pieces have the value of the cancelled
pair (`Skein.hasTurnValue_of_exchange`), the crossing word of a loop up to conjugation depends on
its homotopy class alone (`Surface.IdealTriangulation.exists_isSideLabel_crossingWord`), and so its
reduction gives the monodromy and the parity of the self-crossings
(`Skein.classicalLimit_of_splitting`).  Every loop is contractible or homotopic to a tight one
(`Surface.IdealTriangulation.IsSmooth.nullhomotopic_or_exists_isTightLoop`).  No tight loop is
contractible, and homotopic tight loops have one sign of double points, since at the coordinates
`1` the monodromy has positive trace
(`Surface.IdealTriangulation.IsSmooth.neg_one_pow_doublePoints_eq`). -/
theorem slnQuantumTrace_classicalLimit_proved {n : ℕ} (hn : 2 ≤ n) :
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
              ((ε : ℤ) : ℂ) * n) := by
  obtain ⟨hsplit, Tr, hTr⟩ :=
    exists_slnQuantumTrace_proved.{u, v, t} hn (R := ℂ) (1 : ℂˣ)
  refine ⟨⟨Tr, hTr⟩, fun Tr' hTr' S _ _ _ o F E _ lam h _ α hα => ?_⟩
  have key := classicalLimit_of_splitting (by omega) hsplit Tr' hTr' o lam h hα
  refine ⟨key.1, ?_⟩
  have hodd : Odd n → ∀ k : ℕ, ((-1 : ℤˣ)) ^ ((n - 1) * k) = 1 := fun hn' k => by
    obtain ⟨m, rfl⟩ := hn'
    simp [pow_mul]
  have hnot : ∀ (β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)),
      α.Nullhomotopic → α.Homotopic β → Surface.IsGenericLoop (𝓡∂ 2) β →
      ¬ lam.IsTightLoop β l :=
    fun β l ⟨c, hc⟩ hαβ hβ hl =>
      h.not_nullhomotopic_of_isTightLoop hβ hl ⟨c, hαβ.symm.trans hc⟩
  rcases key.1 with hnull | ⟨β₀, hαβ₀, hβ₀, l₀, hl₀⟩
  · refine ⟨(-1) ^ (n - 1) * Surface.doublePointSign n α, fun hn' => ?_, fun _ hinj => ?_,
      fun β l hαβ hβ hl => absurd hl (hnot β l hnull hαβ hβ), fun _ => rfl,
      fun W x hW => ⟨fun β l hαβ hβ hl => absurd hl (hnot β l hnull hαβ hβ), fun _ => ?_⟩⟩
    · rw [Surface.doublePointSign, hodd hn' _, mul_one]
      simpa using hodd hn' 1
    · have : Surface.doublePoints α = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hne, ha, hb⟩ => hne (hinj (ha.trans hb.symm))
      simp [Surface.doublePointSign, this]
    · rw [(key.2 W x hW).2 hnull, Surface.doublePointSign, Surface.doublePoints]
      push_cast
      ring
  · refine ⟨Surface.doublePointSign n α * Surface.doublePointSign n β₀, fun hn' => ?_,
      fun hnull => absurd hl₀ (hnot β₀ l₀ hnull hαβ₀ hβ₀), fun β l hαβ hβ hl => ?_,
      fun hnull => absurd hl₀ (hnot β₀ l₀ hnull hαβ₀ hβ₀),
      fun W x hW => ⟨fun β l hαβ hβ hl => ?_,
        fun hnull => absurd hl₀ (hnot β₀ l₀ hnull hαβ₀ hβ₀)⟩⟩
    · simp only [Surface.doublePointSign, hodd hn', mul_one]
    · exact congrArg _ (h.neg_one_pow_doublePoints_eq (by omega) hβ₀ hβ hl₀ hl
        (hαβ₀.symm.trans hαβ))
    · rw [(key.2 W x hW).1 β l hαβ hβ hl]
      have e : Surface.doublePointSign n β₀ = Surface.doublePointSign n β :=
        h.neg_one_pow_doublePoints_eq (by omega) hβ₀ hβ hl₀ hl (hαβ₀.symm.trans hαβ)
      rw [e, Surface.doublePointSign, Surface.doublePointSign, Surface.doublePoints,
        Surface.doublePoints]
      push_cast
      ring

end Skein
