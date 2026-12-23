import Canon.Published3.Manifold3.AttachingCircles
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.InessentialCircle
import Canon.Lemmas.Manifold3.DoubleDiagram
import Canon.Lemmas.HandleCalculus.Euler.Models

/-!
# Tests for attaching circles

* A Heegaard diagram is a pair of handlebodies that cover the space, meet in their common boundary
  surface, and carry attaching circles each.
* Solid torus: in the lower solid torus `‖z‖ ≤ ‖w‖` of the unit sphere of `ℂ²` the meridian
  `u ↦ (u, a) / √2` of its boundary torus is an attaching circle; the longitude `u ↦ (b, u) / √2`
  is none, because it bounds no disc; a small circle on the torus, which bounds a disc, is none,
  because it cuts the torus into two pieces.
* Every genus has attaching circles; two of one handlebody have equally many curves, so one
  meridian of a handlebody of genus two is not enough.
* Genus two: two disjoint meridians that together cut the surface are not attaching circles.
* The order of the curves does not matter.
-/

namespace Published3

open Set Topology Metric Manifold3 HandleCalculus

section General

variable {M : Type*} [TopologicalSpace M] {g : ℕ}

/-- Link to the library's Heegaard diagrams: two subsets that cover a Hausdorff space carry a
Heegaard diagram exactly when each of them is a handlebody bounded by their intersection and the
curves are attaching circles for it. -/
theorem isHeegaardDiagram_iff_isAttachingCircles [T2Space M] {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} :
    IsHeegaardDiagram g H₁ H₂ α β ↔ H₁ ∪ H₂ = univ ∧
      IsAttachingCircles H₁ (H₁ ∩ H₂) α ∧ IsAttachingCircles H₂ (H₁ ∩ H₂) β := by
  constructor
  · intro h
    obtain ⟨hu, ⟨e₁, he₁⟩, e₂, he₂⟩ := h.isHeegaardSplitting
    refine ⟨hu, ⟨inter_subset_left, ⟨e₁, fun x => ?_⟩, h.lower_isEmbedding, h.lower_subset,
      h.lower_disjoint, fun i => ?_, h.lower_connected⟩, inter_subset_right, ⟨e₂, fun x => ?_⟩,
      h.upper_isEmbedding, h.upper_subset, h.upper_disjoint, fun i => ?_, h.upper_connected⟩
    · rw [← he₁, mem_inter_iff, and_iff_right x.2]
    · obtain ⟨F, h1, h2, h3, h4⟩ := h.lower_bounds i
      exact ⟨F, h1, h2, fun z => by
        rw [← h3, mem_inter_iff, and_iff_right (h2 (mem_range_self z))], h4⟩
    · rw [← he₂, mem_inter_iff, and_iff_left x.2]
    · obtain ⟨F, h1, h2, h3, h4⟩ := h.upper_bounds i
      exact ⟨F, h1, h2, fun z => by
        rw [← h3, mem_inter_iff, and_iff_left (h2 (mem_range_self z))], h4⟩
  · rintro ⟨hu, ha, hb⟩
    obtain ⟨e₁, he₁⟩ := ha.exists_homeomorph
    obtain ⟨e₂, he₂⟩ := hb.exists_homeomorph
    refine ⟨⟨hu, ⟨e₁, fun x => ?_⟩, e₂, fun x => ?_⟩, ha.isEmbedding, hb.isEmbedding,
      ha.range_subset, hb.range_subset, ha.disjoint, hb.disjoint, fun i => ?_, fun i => ?_,
      ha.isConnected, hb.isConnected⟩
    · rw [← he₁, mem_inter_iff, and_iff_right x.2]
    · rw [← he₂, mem_inter_iff, and_iff_left x.2]
    · obtain ⟨F, h1, h2, h3, h4⟩ := ha.exists_disc i
      exact ⟨F, h1, h2, fun z => by
        rw [← h3, mem_inter_iff, and_iff_right (h2 (mem_range_self z))], h4⟩
    · obtain ⟨F, h1, h2, h3, h4⟩ := hb.exists_disc i
      exact ⟨F, h1, h2, fun z => by
        rw [← h3, mem_inter_iff, and_iff_left (h2 (mem_range_self z))], h4⟩

/-- Property. Attaching circles may be numbered in any order. -/
theorem IsAttachingCircles.comp_perm {U S : Set M} {γ : Fin g → Circle → M}
    (h : IsAttachingCircles U S γ) (σ : Equiv.Perm (Fin g)) : IsAttachingCircles U S (γ ∘ σ) :=
  ⟨h.surface_subset, h.exists_homeomorph, fun i => h.isEmbedding _, fun i => h.range_subset _,
    fun _ _ hij => h.disjoint (σ.injective.ne hij), fun i => h.exists_disc _, by
      rw [show ⋃ i, range ((γ ∘ σ) i) = ⋃ i, range (γ i) from
        σ.surjective.iUnion_comp fun i => range (γ i)]
      exact h.isConnected⟩

/-- Property. The number of attaching circles of a handlebody is its genus, so any two systems of
attaching circles of the same handlebody have equally many curves. -/
theorem IsAttachingCircles.card_eq {M : Type} [TopologicalSpace M] {U S S' : Set M} {k : ℕ}
    {γ : Fin g → Circle → M} {δ : Fin k → Circle → M} (h : IsAttachingCircles U S γ)
    (h' : IsAttachingCircles U S' δ) : g = k := by
  obtain ⟨e, -⟩ := h.exists_homeomorph
  obtain ⟨e', -⟩ := h'.exists_homeomorph
  have h1 := (hasFiniteEuler_of_homeomorph_handlebody e).eq
  have h2 := (hasFiniteEuler_of_homeomorph_handlebody e').eq
  omega

end General

section SolidTorus

/-- The unit sphere of `ℂ²`. -/
abbrev sphere3 : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

/-- The solid torus `‖w‖ ≤ ‖z‖` of the unit sphere of `ℂ²`. -/
abbrev solidTorus : Set sphere3 := {p | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}

/-- The complementary solid torus `‖z‖ ≤ ‖w‖`. -/
abbrev solidTorus' : Set sphere3 := {p | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}

/-- The torus `‖z‖ = ‖w‖`, the common boundary of the two solid tori. -/
abbrev torus : Set sphere3 := {p | ‖(p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).2‖}

private theorem inter_eq : solidTorus' ∩ solidTorus = torus := by
  ext p
  exact (le_antisymm_iff (a := ‖(p : ℂ × ℂ).1‖) (b := ‖(p : ℂ × ℂ).2‖)).symm

private theorem exists_circle (f : Circle → ℂ × ℂ)
    (hf : ∀ u, ‖(f u).1‖ = 1 ∧ ‖(f u).2‖ = 1) :
    ∃ γ : Fin 1 → Circle → sphere3, ∀ i u, (γ i u : ℂ × ℂ) = ((f u).1 / √2, (f u).2 / √2) := by
  refine ⟨fun _ u => ⟨((f u).1 / √2, (f u).2 / √2), ?_⟩, fun _ _ => rfl⟩
  have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  simp only [mem_ofPred_eq, norm_div, hf, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, h]
  norm_num

/-- Example. In the solid torus `‖w‖ ≤ ‖z‖` of the unit sphere of `ℂ²`, the meridian
`u ↦ (b, u) / √2` of the boundary torus `‖z‖ = ‖w‖` is an attaching circle. -/
theorem isAttachingCircles_meridian (b : Circle) {γ : Fin 1 → Circle → sphere3}
    (hγ : ∀ i u, (γ i u : ℂ × ℂ) = ((b : ℂ) / √2, (u : ℂ) / √2)) :
    IsAttachingCircles solidTorus torus γ := by
  obtain ⟨α, hα⟩ := exists_circle (fun u => (u, 1)) fun u => ⟨Circle.norm_coe u, norm_one⟩
  have h := isHeegaardDiagram_iff_isAttachingCircles.1
    (isHeegaardDiagram_clifford 1 b (by simpa using hα) hγ)
  rw [inter_eq] at h
  exact h.2.2

/-- Non-example. The longitude `u ↦ (u, a) / √2` of the same torus is a simple closed curve with
connected complement, but it bounds no disc in the solid torus `‖w‖ ≤ ‖z‖`, so it is not an
attaching circle for it. -/
theorem not_isAttachingCircles_longitude (a : Circle) {γ : Fin 1 → Circle → sphere3}
    (hγ : ∀ i u, (γ i u : ℂ × ℂ) = ((u : ℂ) / √2, (a : ℂ) / √2)) :
    ¬ IsAttachingCircles solidTorus torus γ := by
  intro h
  obtain ⟨β, hβ⟩ := exists_circle (fun u => (1, u)) fun u => ⟨norm_one, Circle.norm_coe u⟩
  have h' := isHeegaardDiagram_iff_isAttachingCircles.1
    (isHeegaardDiagram_clifford a 1 hγ (by simpa using hβ))
  refine not_isHeegaardDiagram_clifford_meridians a hγ
    (isHeegaardDiagram_iff_isAttachingCircles.2 ⟨h'.1, h'.2.1, ?_⟩)
  rw [inter_eq]
  exact h

/-- Non-example. There is a simple closed curve on the torus `‖z‖ = ‖w‖` that bounds a disc
embedded in the solid torus `‖z‖ ≤ ‖w‖`, meeting the torus exactly along the curve, and is not an
attaching circle, because it cuts the torus into two pieces. -/
theorem exists_disc_not_isAttachingCircles : ∃ γ : Fin 1 → Circle → sphere3,
    (∀ i, IsEmbedding (γ i)) ∧ (∀ i, range (γ i) ⊆ torus) ∧
    (∀ i, ∃ F : closedBall (0 : ℂ) 1 → sphere3, IsEmbedding F ∧ range F ⊆ solidTorus' ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ torus ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ i u) ∧
    ¬ IsAttachingCircles solidTorus' torus γ := by
  obtain ⟨γ, hγ⟩ := exists_inessentialCircle
  refine ⟨γ, isEmbedding_inessentialCircle hγ, fun i => ?_, fun i => ?_, fun h => ?_⟩
  · rw [range_inessentialCircle hγ]
    exact fun p hp => hp.1
  · obtain ⟨F, h1, h2, h3, h4⟩ := exists_disc_inessentialCircle hγ i
    exact ⟨F, h1, h2, fun z => by
      rw [← h3, ← inter_eq, mem_inter_iff, and_iff_right (h2 (mem_range_self z))], h4⟩
  · refine not_isConnected_cliffordTorus_diff (range_inessentialCircle hγ) ?_
    rw [inter_eq]
    exact h.isConnected

end SolidTorus

section EveryGenus

/-- The double of the standard handlebody of genus `g`: two copies of it, glued along their
boundary surfaces, as a subset of `(ℂ × ℝ) × ℝ`. -/
abbrev double (g : ℕ) : Set ((ℂ × ℝ) × ℝ) :=
  {q | q.1 ∈ handlebody g ∧ |q.2| = infDist q.1 (frontier (handlebody g))}

/-- The upper copy of the handlebody in its double. -/
abbrev upperBody (g : ℕ) : Set (double g) := {q | 0 ≤ (q : (ℂ × ℝ) × ℝ).2}

/-- The common boundary surface of the two copies. -/
abbrev middle (g : ℕ) : Set (double g) := {q | (q : (ℂ × ℝ) × ℝ).2 = 0}

private theorem inter_eq_double (g : ℕ) :
    upperBody g ∩ {q : double g | (q : (ℂ × ℝ) × ℝ).2 ≤ 0} = middle g := by
  ext q
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- Example. A handlebody of any genus has attaching circles: in the upper half of the double of
the standard handlebody there are `g` of them, over `g` segments of the real axis. -/
theorem exists_isAttachingCircles (g : ℕ) : ∃ γ : Fin g → Circle → double g,
    IsAttachingCircles (upperBody g) (middle g) γ ∧
      ∀ i p, p ∈ range (γ i) → (p : (ℂ × ℝ) × ℝ).1.1.im = 0 := by
  obtain ⟨γ, h, hr⟩ := exists_isHeegaardDiagram_double g
  have h' := isHeegaardDiagram_iff_isAttachingCircles.1 h
  rw [inter_eq_double] at h'
  refine ⟨γ, h'.2.1, fun i p hp => ?_⟩
  have h2 : (p : (ℂ × ℝ) × ℝ) ∈ Subtype.val '' range (γ i) := mem_image_of_mem _ hp
  rw [hr] at h2
  exact h2.2.2.1

/-- Non-example. In genus two there are two disjoint simple closed curves on the boundary surface,
each of which bounds a disc in the handlebody and alone leaves the surface connected, that are not
attaching circles: together they cut the surface into two pieces. -/
theorem exists_meridians_not_isAttachingCircles : ∃ γ : Fin 2 → Circle → double 2,
    (∀ i, IsEmbedding (γ i)) ∧ (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
    (∀ i, ∃ F : closedBall (0 : ℂ) 1 → double 2, IsEmbedding F ∧ range F ⊆ upperBody 2 ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ middle 2 ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ i u) ∧
    (∀ i, IsConnected (middle 2 \ range (γ i))) ∧
    ¬ IsAttachingCircles (upperBody 2) (middle 2) γ := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := exists_circles_double_imaginary
  rw [inter_eq_double] at h4
  refine ⟨γ, h1, h2, fun i => ?_, h4, fun h => ?_⟩
  · obtain ⟨F, f1, f2, f3, f4⟩ := h5 i
    exact ⟨F, f1, f2, fun z => by
      rw [← f3, ← inter_eq_double, mem_inter_iff, and_iff_right (f2 (mem_range_self z))], f4⟩
  · obtain ⟨δ, hδ, -⟩ := exists_isHeegaardDiagram_double 2
    have h' := isHeegaardDiagram_iff_isAttachingCircles.1 hδ
    refine not_isHeegaardDiagram_double_of_iUnion_range h3
      (isHeegaardDiagram_iff_isAttachingCircles.2 ⟨h'.1, ?_, h'.2.2⟩)
    rw [inter_eq_double]
    exact h

end EveryGenus

end Published3
