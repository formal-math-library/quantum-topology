/-
Framed links of the three-sphere as framed closures of braid words.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum

/-!
# Framed closures of braid words

Alexander's theorem with framings: every integer-framed link of the three-sphere is the framed
closure of a braid word, through a model in space.

## Main results

* `HandleCalculus.exists_isFramedClosure`
-/

noncomputable section

open scoped Manifold ContDiff

namespace HandleCalculus

/-- Every framed link of the three-sphere is a framed closure of a braid word. -/
theorem exists_isFramedClosure {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w),
      Braid.IsFramedClosure w L e := by
  obtain ⟨F, a, hF⟩ := exists_spatialModel L
  obtain ⟨n, β, g, hg⟩ := Canon.BraidGroup.exists_isLabelledClosure F
  obtain ⟨w, rfl⟩ : ∃ w, Canon.BraidGroup.ofWord w = β := ⟨hg.choose, hg.choose_spec.1⟩
  obtain ⟨e, he, -⟩ :=
    Braid.exists_isFramedClosure_of_isLabelledClosure hg a hF.isotopic hF.framing
  exact ⟨n, w, e, he⟩

end HandleCalculus

end
