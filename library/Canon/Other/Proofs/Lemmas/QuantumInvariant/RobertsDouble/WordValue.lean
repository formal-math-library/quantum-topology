import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelledNumbering
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Signature
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyKappa

/-!
# The value `⟨·⟩'_r` of a chain mail

The chain mail has signature zero and one component for each edge and each triangle, so its value
`⟨·⟩'_r` is a power of `η'_r` times its even Kirby bracket. When that bracket is `η'_r ^ (-2 f)`
times a sum `Z`, for `f` triangles, the value is `η'_r ^ (1 + e - f) Z`, for `e` edges.

## Main result

* `Canon.RobertsDouble.isSO3RTValue_word`
-/

noncomputable section

namespace Canon.RobertsDouble

open SlicedTangle LinkDiagram ChainMail

variable {V : Type*} [DecidableEq V] [Fintype V] (S : OrientedSingularManifold V) {m : ℕ}
  (lab : S.Simplex 1 ⊕ S.Simplex 2 ≃ Fin m)

/-- A framed link drawn by the chain mail has the value `η'_r ^ (1 + e - f) Z` when the even Kirby
bracket of the chain mail times `η'_r ^ (2 f)` is `Z`. -/
theorem isSO3RTValue_word {r : ℕ} {a : ℂˣ} (hr : 3 ≤ r) (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
    {L : SpatialFramedLink}
    (hL : (word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L) {Z : ℂ}
    (hZ : bracketEval a ((word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
        SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.evenKirbyBracket r) *
      (so3Eta r a ^ 2) ^ Fintype.card (S.Simplex 2) = Z) :
    L.IsSO3RTValue r a (so3Eta r a ^
      ((1 + Fintype.card (S.Simplex 1) : ℤ) - Fintype.card (S.Simplex 2)) * Z) := by
  set d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] [] :=
    word S (lab ∘ Sum.inl) (lab ∘ Sum.inr)
  refine ⟨d.linkDiagram, hL, ?_⟩
  have hd : d.IsComponentLabelled := isComponentLabelled_word S lab
  have hσ : L.sigmaPos = L.sigmaNeg := sigmaPos_eq_sigmaNeg_word S (lab ∘ Sum.inl) (lab ∘ Sum.inr)
    (fun a b h => Sum.inr.inj (lab.injective h))
    (fun e s h => Sum.inr_ne_inl (lab.injective h)) hd hL
  obtain ⟨σ, -⟩ := hd.exists_isNumberedDiagram hL
  have hn : d.linkDiagram.numComponents =
      Fintype.card (S.Simplex 1) + Fintype.card (S.Simplex 2) := by
    rw [hL.represents.numComponents_eq, ← Fintype.card_sum, Fintype.card_congr (lab.trans σ),
      Fintype.card_fin]
  obtain ⟨hp, hq⟩ := hL.indices_eq_inertia
  have hpq : d.linkDiagram.positiveIndex = d.linkDiagram.negativeIndex :=
    hp.trans (hσ.trans hq.symm)
  rw [so3RTValue, hn, hpq, sub_self, neg_zero, zpow_zero, mul_one, ← hZ]
  have hη : so3Eta r a ≠ 0 := eta_ne_zero ha hr
  rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, mul_comm (bracketEval a _), ← mul_assoc,
    ← zpow_add₀ hη]
  congr 2
  push_cast
  ring

end Canon.RobertsDouble

end
