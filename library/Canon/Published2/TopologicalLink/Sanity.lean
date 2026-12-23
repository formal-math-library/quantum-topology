/-
Tests of links in a topological space.
-/
import Canon.Knot.Basic
import Canon.Published2.HopfLink.Sphere
import Canon.Published2.TopologicalLink
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests of links in a topological space

In a Hausdorff space a family of closed curves is a link if and only if the curves are continuous,
have no double points and are pairwise disjoint; in terms of periodic curves on the line, two
parameters have the same image only if they lie on one component and differ by a period.  Smooth
links in a manifold are links, for example the Hopf link of the 3-sphere.  A circle run twice and a
circle taken twice are no links, and a space in which points are not separated carries no knot.
-/

namespace Published2.TopologicalLinkTest

open Metric

section Hausdorff

variable {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ}

/-- In a Hausdorff space, closed curves form a link if and only if each is continuous and injective
and the images of different curves are disjoint. -/
theorem isTopologicalLink_iff (L : Fin n → Circle → M) :
    IsTopologicalLink L ↔ (∀ i, Continuous (L i)) ∧ (∀ i, Function.Injective (L i)) ∧
      ∀ i j, i ≠ j → Disjoint (Set.range (L i)) (Set.range (L j)) := by
  constructor
  · intro h
    refine ⟨fun i => h.continuous.comp continuous_sigmaMk, fun i z w hzw => ?_, fun i j hij => ?_⟩
    · have := @h.injective ⟨i, z⟩ ⟨i, w⟩ hzw
      simpa using this
    · rw [Set.disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact hij (congrArg Sigma.fst (@h.injective ⟨j, w⟩ ⟨i, z⟩ hw)).symm
  · rintro ⟨hc, hi, hd⟩
    refine (Continuous.isClosedEmbedding (continuous_sigma hc) ?_).isEmbedding
    rintro ⟨i, z⟩ ⟨j, w⟩ h
    have hij : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hd i j hij) ⟨z, rfl⟩ ⟨w, h.symm⟩
    subst hij
    exact congrArg _ (hi i h)

/-- The same for the curves `t ↦ L i (exp (i t))` of period `2π` on the line: they are continuous,
and two parameters have the same image only if they belong to one component and differ by a multiple
of `2π`. -/
theorem isTopologicalLink_iff_periodic (L : Fin n → Circle → M) (γ : Fin n → ℝ → M)
    (h : ∀ i t, L i (Circle.exp t) = γ i t) :
    IsTopologicalLink L ↔ (∀ i, Continuous (γ i)) ∧
      ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hγ : ∀ i, γ i = L i ∘ Circle.exp := fun i => funext fun t => (h i t).symm
  have hc : ∀ i, Continuous (γ i) ↔ Continuous (L i) := fun i => by
    rw [hγ, ← Circle.isAddQuotientCoveringMap_exp.toIsQuotientMap.continuous_iff]
  simp_rw [isTopologicalLink_iff, hc, ← h]
  refine and_congr_right fun _ => ⟨fun ⟨hi, hd⟩ i j s t hst => ?_, fun hi => ⟨fun i => ?_, ?_⟩⟩
  · obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hd i j hij) ⟨_, rfl⟩ ⟨_, hst.symm⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hi i hst)
    exact ⟨rfl, k, by rw [hk]; ring⟩
  · intro z w hzw
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    obtain ⟨-, k, hk⟩ := hi i i s t hzw
    exact Circle.exp_eq_exp.2 ⟨k, by rw [← hk]; ring⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    exact hij (hi i j s t hw.symm).1

/-- The components of a smooth link in a manifold form a link. -/
theorem isTopologicalLink_of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    (K : Knot.Link I M n) (L : Fin n → Circle → M) (h : ∀ i t, L i (Circle.exp t) = K i t) :
    IsTopologicalLink L :=
  (isTopologicalLink_iff_periodic L K h).2
    ⟨fun i => (K.contMDiff i).continuous, fun _ _ _ _ => K.injective⟩

end Hausdorff

/-- The two coordinate circles of the unit sphere of `ℂ²`, the Hopf link, form a link. -/
theorem isTopologicalLink_hopf : IsTopologicalLink fun i (z : Circle) =>
    (HopfLink.sphereLink i (Complex.arg z) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine isTopologicalLink_of_smooth HopfLink.sphereLink _ fun i t => ?_
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  rw [hk]
  exact (HopfLink.sphereLink.periodic i).int_mul k t

/-- The unit circle of the plane is a knot. -/
theorem isTopologicalLink_circle : IsTopologicalLink fun (_ : Fin 1) (z : Circle) => (z : ℂ) := by
  rw [isTopologicalLink_iff]
  exact ⟨fun _ => continuous_subtype_val, fun _ => Circle.coe_injective,
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩

/-- The unit circle of the plane, run twice, is no knot. -/
theorem not_isTopologicalLink_twice :
    ¬ IsTopologicalLink fun (_ : Fin 1) (z : Circle) => (z : ℂ) ^ 2 := by
  rw [isTopologicalLink_iff]
  rintro ⟨-, h, -⟩
  have h1 : (1 : Circle) = -1 := h 0 (by simp)
  have h2 : (1 : ℂ) = -1 := congrArg Subtype.val h1
  norm_num at h2

/-- A circle taken as both components is no link. -/
theorem not_isTopologicalLink_same :
    ¬ IsTopologicalLink fun (_ : Fin 2) (z : Circle) => (z : ℂ) := by
  rw [isTopologicalLink_iff]
  rintro ⟨-, -, h⟩
  exact Set.disjoint_left.1 (h 0 1 (by simp)) ⟨1, rfl⟩ ⟨1, rfl⟩

/-- A space in which only the empty set and the whole are open carries no knot, although every map
to it is continuous, and the identity of the circle with this topology is injective. -/
theorem not_isTopologicalLink_indiscrete (M : Type) [TopologicalSpace M] [IndiscreteTopology M]
    (L : Fin 1 → Circle → M) : ¬ IsTopologicalLink L := by
  intro h
  have := h.isInducing.indiscreteTopology
  have h1 : IsClosed ({⟨0, 1⟩} : Set (Σ _ : Fin 1, Circle)) := isClosed_singleton
  have h2 : (⟨0, -1⟩ : Σ _ : Fin 1, Circle) ∉ ({⟨0, 1⟩} : Set (Σ _ : Fin 1, Circle)) := fun h3 => by
    have h4 : (-1 : ℂ) = 1 := congrArg (fun x : Σ _ : Fin 1, Circle => (x.2 : ℂ)) h3
    norm_num at h4
  rcases (IndiscreteTopology.isClosed_iff _).1 h1 with h3 | h3
  · exact Set.singleton_ne_empty _ h3
  · exact h2 (h3 ▸ trivial)

end Published2.TopologicalLinkTest
