import Canon.Lemmas.Links2.TriangleDomain.PlaneTriangle
import Canon.Published2.TriangleDomain.Nonneg
import Canon.Published2.TriangleDomain.Sanity

/-!
# Tests for the classes of Whitney triangles with a non-negative domain
-/

namespace Published2.TriangleDomainSanity

open FloerAnalysis HeegaardFloer Set TriangleDomain PlaneTriangle TriangleModel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {x x' y v : SymmetricProductSpace S d}

/-- The condition for a given domain: its values off the curves are not negative. -/
theorem isNonneg_iff {ψ : TriangleClass (torus a) (torus b) (torus c) x y v} {f : S → ℤ}
    (hf : IsTriangleDomain a b c ψ f) : IsNonneg a b c ψ ↔ ∀ p ∉ ⋃ k, a k ∪ b k ∪ c k, 0 ≤ f p := by
  classical
  refine ⟨fun ⟨g, h, hg⟩ p hp => ((isTriangleDomain_iff_eqOn hf).1 hg hp) ▸ h p, fun h =>
    ⟨fun p => if p ∈ ⋃ k, a k ∪ b k ∪ c k then 0 else f p, fun p => ?_,
      (isTriangleDomain_iff_eqOn hf).2 fun p hp => if_neg hp⟩⟩
  by_cases hp : p ∈ ⋃ k, a k ∪ b k ∪ c k
  · exact (if_pos hp).ge
  · exact (h p hp).trans (if_neg hp).ge

/-- Splicing a disk with a non-negative domain to such a triangle. -/
theorem isNonneg_spliceFirst {φ : WhitneyClass (torus a) (torus b) x x'}
    {ψ : TriangleClass (torus a) (torus b) (torus c) x' y v} {f : S → ℤ} (hf : IsDomain a b φ f)
    (h : 0 ≤ f) (hψ : IsNonneg a b c ψ) : IsNonneg a b c (spliceFirst φ ψ) :=
  let ⟨g, h₁, hg⟩ := hψ
  ⟨f + g, add_nonneg h h₁, isTriangleDomain_spliceFirst hf hg⟩

/-- Example. The triangle with the vertices `0`, `i` and `1` in the plane. -/
theorem isNonneg_triangle :
    IsNonneg (single horizontal) (single vertical) (single oblique)
      (Quot.mk _ ⟨_, isWhitneyTriangle_symDisk⟩) :=
  ⟨_, indicator_nonneg fun _ _ => zero_le_one, isTriangleDomain_triangleClass⟩

/-- Non-example. The same triangle with the vertices in the other order. -/
theorem not_isNonneg_mirrorClass :
    ¬ IsNonneg (single horizontal) (single oblique) (single vertical)
      TriangleSanity.mirrorClass := by
  rintro ⟨f, h, hf⟩
  have h₁ := apply_of_isTriangleDomain_mirrorClass hf (w := ⟨1 / 4, 1 / 4⟩)
    (by norm_num) (by norm_num)
    (by norm_num)
  have h₂ := h ⟨1 / 4, 1 / 4⟩
  rw [h₁] at h₂
  exact absurd h₂ (by decide)

end Published2.TriangleDomainSanity
