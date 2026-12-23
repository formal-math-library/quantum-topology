/-
Tests for coloured links.
-/
import Canon.Published3.Knot.ColouredLink
import Canon.Knot.Standard

/-!
# Tests for coloured links

* The two components of the Hopf link can have any two colours, equal or different ones.
* With `k` colours there are `k ^ n` ways to colour a link with `n` components.
* A function on the ambient manifold that is constant on each component of a link colours the link,
  with its value on each component as the colour, and every coloured link is given by a function in
  this way.
* The height is not constant on the components of the Hopf link, so it does not colour it.
-/

namespace Published3.ColouredLinkSanity

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {C : Type*}

/-- The components of the Hopf link can have any two numbers `a` and `b` as their colours. -/
theorem exists_coloured_hopfLink (a b : ℕ) :
    ∃ K : ColouredLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 ℕ,
      K.link = Knot.hopfLink ∧ K.colour 0 = a ∧ K.colour 1 = b :=
  ⟨⟨Knot.hopfLink, ![a, b]⟩, rfl, rfl, rfl⟩

/-- The number of ways to colour the components of a link with `n` components by `k` colours. -/
theorem card_colourings (L : Knot.Link I M n) (k : ℕ) :
    Nat.card {K : ColouredLink I M n (Fin k) // K.link = L} = k ^ n := by
  refine (Nat.card_congr (β := Fin n → Fin k)
    ⟨fun K => K.1.colour, fun c => ⟨⟨L, c⟩, rfl⟩, ?_, fun c => rfl⟩).trans (by simp)
  rintro ⟨⟨K, c⟩, rfl⟩
  rfl

/-- The function `f` on the ambient manifold colours the link `L` when it is constant on each
component of `L`. -/
theorem exists_colouredLink_iff (L : Knot.Link I M n) (f : M → C) :
    (∃ K : ColouredLink I M n C, K.link = L ∧ ∀ i t, f (L i t) = K.colour i) ↔
      ∀ i s t, f (L i s) = f (L i t) := by
  constructor
  · rintro ⟨K, rfl, h⟩ i s t
    rw [h, h]
  · exact fun h => ⟨⟨L, fun i => f (L i 0)⟩, rfl, fun i t => h i t 0⟩

/-- Every coloured link is coloured by a function on the ambient manifold. -/
theorem exists_function [Nonempty C] (K : ColouredLink I M n C) :
    ∃ f : M → C, ∀ i t, f (K.link i t) = K.colour i := by
  classical
  refine ⟨fun x => if h : ∃ i t, K.link i t = x then K.colour h.choose else
    Classical.arbitrary C, fun i t => ?_⟩
  have h : ∃ j s, K.link j s = K.link i t := ⟨i, t, rfl⟩
  obtain ⟨s, hs⟩ := h.choose_spec
  exact (dif_pos h).trans (congrArg K.colour (K.link.injective hs).1)

/-- The height does not colour the Hopf link: it is not constant on the second component, which is
a circle in a vertical plane. -/
theorem not_exists_hopfLink_height :
    ¬ ∃ K : ColouredLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 ℝ,
      K.link = Knot.hopfLink ∧ ∀ i t, Knot.hopfLink i t 2 = K.colour i := by
  rintro ⟨K, -, hK⟩
  have h := (hK 1 (Real.pi / 2)).trans (hK 1 0).symm
  simp [Knot.hopfLink, Knot.Link.ofContDiff, Knot.hopfCurve] at h

end Published3.ColouredLinkSanity
