import Canon.Knot.Morse

/-!
# Isotopy in the class of Morse links

The Kontsevich integral of a link in `ℝ³ = ℂ × ℝ` does not change when the link is deformed without
leaving the class of Morse links, whereas a deformation that makes a new pair of critical points of
the height changes it.

## Main definitions

* `Published2.KontsevichIntegral.MorseIsotopic L L'`: the links `L` and `L'` are isotopic in the
  class of Morse links.
-/

open scoped Manifold ContDiff

namespace Published2.KontsevichIntegral

variable {n : ℕ}

/-- Two links in `ℝ³ = ℂ × ℝ` are **isotopic in the class of Morse links** if a smooth isotopy of
links carries one to the other such that at every moment the link is a Morse link: the height has
only non-degenerate critical points on it.

See more: cdm-vassiliev-book p.240
See more: chmutov-duzhin-kontsevich-integral p.5
Convention: the links are parametrized, and the isotopy is a family of links that depends smoothly on a real parameter, with the two links at `0` and `1`; two critical points may be at the same height. -/
def MorseIsotopic
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧ (∀ u, (F u).IsMorse) ∧ F 0 = L ∧ F 1 = L'

end Published2.KontsevichIntegral
