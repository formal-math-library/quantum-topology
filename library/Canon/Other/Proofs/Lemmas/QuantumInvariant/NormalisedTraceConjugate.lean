import Canon.Other.Proofs.Lemmas.QuantumInvariant.BracketEvalMap
import Canon.Other.Proofs.QuantumInvariant.WRT.LinkInManifold

/-!
# Galois conjugates of normalised traces

A normalised trace is a quotient of values of integer Laurent polynomials at the root, so an
automorphism of the complex numbers carries it to the normalised trace at the image of the root.
In particular an identity of the trace with a root power times a complex number over a natural
number holds at all conjugates as soon as it holds at one root.

## Main results

* `Canon.LinkDiagram.IsNormalisedTrace.map`
* `Canon.LinkDiagram.normalisedTrace_map_eq`
-/

noncomputable section

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {S : Finset D.Component} {n p : ℕ} {a : ℂˣ} {x : ℂ}

/-- An automorphism of `ℂ` carries normalised traces to normalised traces. -/
theorem IsNormalisedTrace.map (h : D.IsNormalisedTrace S n p a x) (σ : ℂ ≃+* ℂ) :
    D.IsNormalisedTrace S n p (Units.map (σ : ℂ →* ℂ) a) (σ x) := by
  obtain ⟨⟨hn, hp, he, ha⟩, hd, rfl⟩ := h
  have hmap : ∀ q, σ (bracketEval a q) = bracketEval (Units.map (σ : ℂ →* ℂ) a) q :=
    fun q => map_bracketEval (σ : ℂ →+* ℂ) a q
  refine ⟨⟨hn, hp, he, ha.map_of_injective σ.injective⟩, ?_, ?_⟩
  · rw [← hmap]
    exact (map_ne_zero_iff σ σ.injective).2 hd
  · rw [map_div₀, hmap, hmap]

/-- If the normalised traces `t` at a level satisfy `t a = a ^ k * x / d` at one root, they satisfy
the conjugate identity at every conjugate of the root. -/
theorem normalisedTrace_map_eq {t : ℂˣ → ℂ}
    (ht : ∀ b : ℂˣ, IsPrimitiveRoot b (2 * p) → D.IsNormalisedTrace S n p b (t b))
    (ha : IsPrimitiveRoot a (2 * p)) {k : ℤ} {d : ℕ}
    (hx : t a = ((a ^ k : ℂˣ) : ℂ) * x / d) (σ : ℂ ≃+* ℂ) :
    t (Units.map (σ : ℂ →* ℂ) a) =
      ((Units.map (σ : ℂ →* ℂ) a ^ k : ℂˣ) : ℂ) * σ x / (d : ℝ) := by
  have hσ : IsPrimitiveRoot (Units.map (σ : ℂ →* ℂ) a) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.1 ((IsPrimitiveRoot.coe_units_iff.2 ha).map_of_injective
        σ.injective)
  rw [(ht _ hσ).2.2, ← ((ht a ha).map σ).2.2, hx]
  simp [map_zpow₀]

end Canon.LinkDiagram

end
