/-
Tests for the domain of a class of Whitney triangles.
-/
import Canon.Published2.TriangleDomain
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Triangle.Sanity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Tests for the domain of a class of Whitney triangles

* Every class has a domain, and two domains of a class agree off the curves.
* The domain of a triangle in the plane is `1` inside the triangle and `0` outside; with the
  vertices in the other order it is `-1` inside.
* A class avoids the basepoints if its domain vanishes there.
* Splicing a disk at the first vertex adds the domains.
-/

namespace Published2.TriangleDomainSanity

open FloerAnalysis HeegaardFloer Set TriangleDomain

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {x x' y v : SymmetricProductSpace S d} {f g : S → ℤ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off all the curves. -/
theorem notMem_iff {p : S} :
    p ∉ ⋃ k, a k ∪ b k ∪ c k ↔ (∀ k, p ∉ a k) ∧ (∀ k, p ∉ b k) ∧ ∀ k, p ∉ c k := by
  simp only [mem_iUnion, mem_union, not_exists, not_or, forall_and, and_assoc]

/-- Every class of triangles has a domain. -/
theorem exists_isTriangleDomain (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) :
    ∃ f, IsTriangleDomain a b c ψ f := by
  have h : ∀ p : S, ∃ m : ℤ, p ∉ ⋃ k, a k ∪ b k ∪ c k →
      ∀ n, IsTriangleMultiplicity p ψ n ↔ n = m := fun p => by
    by_cases hp : p ∈ ⋃ k, a k ∪ b k ∪ c k
    · exact ⟨0, fun h => absurd hp h⟩
    · obtain ⟨ha, hb, hc⟩ := notMem_iff.1 hp
      obtain ⟨m, hm, hu⟩ := existsUnique_isTriangleMultiplicity ha hb hc ψ
      exact ⟨m, fun _ n => ⟨hu n, fun h => h ▸ hm⟩⟩
  choose f hf using h
  exact ⟨f, fun p hp => hf p hp⟩

/-- The domain of a class is unique off the curves, and arbitrary on them. -/
theorem isTriangleDomain_iff_eqOn {ψ : TriangleClass (torus a) (torus b) (torus c) x y v}
    (hf : IsTriangleDomain a b c ψ f) :
    IsTriangleDomain a b c ψ g ↔ EqOn g f (⋃ k, a k ∪ b k ∪ c k)ᶜ :=
  ⟨fun hg p hp => (hf p hp _).1 ((hg p hp _).2 rfl), fun h p hp n => by rw [hf p hp, h hp]⟩

/-- A class avoids the basepoints exactly when its domain vanishes at them. -/
theorem isWFreeTriangle_iff {ψ : TriangleClass (torus a) (torus b) (torus c) x y v}
    (hf : IsTriangleDomain a b c ψ f) {k : ℕ} {w : Fin k → S}
    (hw : ∀ i, w i ∉ ⋃ k, a k ∪ b k ∪ c k) : IsWFreeTriangle w ψ ↔ ∀ i, f (w i) = 0 :=
  forall_congr' fun i => ⟨fun h => (h _).1 ((hf _ (hw i) _).2 rfl), fun h n => by
    rw [hf _ (hw i), h]⟩

/-- Splicing a disk at the first vertex of a triangle adds the domains. -/
theorem isTriangleDomain_spliceFirst {φ : WhitneyClass (torus a) (torus b) x x'}
    {ψ : TriangleClass (torus a) (torus b) (torus c) x' y v} (hf : IsDomain a b φ f)
    (hg : IsTriangleDomain a b c ψ g) : IsTriangleDomain a b c (spliceFirst φ ψ) (f + g) := by
  intro p hp n
  obtain ⟨ha, hb, hc⟩ := notMem_iff.1 hp
  have hab : p ∈ offCurves a b := by simp [offCurves, curveUnion, ha, hb]
  have h := isTriangleMultiplicity_spliceFirst ha hb hc ((hf p hab _).2 rfl) ((hg p hp _).2 rfl)
  exact ⟨fun hn => (existsUnique_isTriangleMultiplicity ha hb hc _).unique hn h, fun hn => hn ▸ h⟩

open PlaneTriangle TriangleModel TriangleSanity

/-- The domain of the triangle with the vertices `0`, `i`, `1` in the plane is the open triangle. -/
theorem isTriangleDomain_triangleClass :
    IsTriangleDomain (single horizontal) (single vertical) (single oblique) triangleClass
      (indicator {w | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} 1) := by
  intro p hp n
  obtain ⟨ha, hb, hc⟩ := notMem_iff.1 hp
  have h := isTriangleMultiplicity_triangleClass_iff (w := p) (n := n)
  by_cases hin : p ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1}
  · rw [indicator_of_mem hin]
    exact h.1 hin.1 hin.2.1 hin.2.2
  · rw [indicator_of_notMem hin]
    refine h.2 (hb 0) (ha 0) (hc 0) ?_
    by_contra hn
    push Not at hn
    exact hin ⟨hn.1.lt_of_ne' (hb 0), hn.2.1.lt_of_ne' (ha 0), hn.2.2.lt_of_ne (hc 0)⟩

/-- With the vertices in the other order the domain is `-1` inside the triangle. -/
theorem apply_of_isTriangleDomain_mirrorClass {f : ℂ → ℤ}
    (hf : IsTriangleDomain (single horizontal) (single oblique) (single vertical)
      TriangleSanity.mirrorClass f)
    {w : ℂ} (ha : 0 < w.re) (hb : 0 < w.im) (hab : w.re + w.im < 1) : f w = -1 :=
  ((hf w (notMem_iff.2 ⟨fun _ => hb.ne', fun _ => hab.ne, fun _ => ha.ne'⟩) _).1
    ((isTriangleMultiplicity_mirrorClass_iff ha hb hab).2 rfl)).symm

end Published2.TriangleDomainSanity
