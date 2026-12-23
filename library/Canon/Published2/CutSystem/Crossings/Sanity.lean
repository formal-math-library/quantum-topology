/-
Tests for the number of crossings of two systems of curves.
-/
import Canon.Lemmas.Surface.Intersection
import Canon.Published2.CutSystem.Crossings
import Canon.Published2.Heegaard.DualCurves
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Tests for the number of crossings

The crossings of two systems of disjoint curves are the common points of their unions.  On the torus
`m` meridians cross `n` longitudes `m * n` times, dual systems cross once for each index, and two
overlapping round circles of the plane cross twice.
-/

namespace Published2.CutSystemCrossingsTests

open CutSystem Set Metric

section General

variable {S ι κ : Type*} [Fintype ι] [Fintype κ] {C : ι → Set S} {D : κ → Set S}

/-- The systems can be exchanged. -/
theorem crossings_comm (C : ι → Set S) (D : κ → Set S) : crossings C D = crossings D C := by
  rw [crossings, Finset.sum_comm]
  simp_rw [crossings, inter_comm]

/-- Two systems do not cross exactly when all the curves of the one miss those of the other. -/
theorem crossings_eq_zero_iff : crossings C D = 0 ↔ ∀ i j, Disjoint (C i) (D j) := by
  simp [crossings, Finset.sum_eq_zero_iff, disjoint_iff_inter_eq_empty]

/-- For systems of disjoint curves the crossings are the common points of their unions. -/
theorem crossings_eq_encard (hC : Pairwise fun i i' => Disjoint (C i) (C i'))
    (hD : Pairwise fun j j' => Disjoint (D j) (D j')) :
    crossings C D = ((⋃ i, C i) ∩ ⋃ j, D j).encard := by
  rw [iUnion_inter, encard_iUnion_of_finite fun i i' h => (hC h).mono inter_subset_left
    inter_subset_left, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inter_iUnion, encard_iUnion_of_finite fun j j' h => (hD h).mono inter_subset_right
    inter_subset_right, finsum_eq_sum_of_fintype]

/-- The crossings do not depend on the surface up to an injective map. -/
theorem crossings_image {T : Type*} {f : S → T} (hf : Function.Injective f) :
    crossings (fun i => f '' C i) (fun j => f '' D j) = crossings C D := by
  simp_rw [crossings, ← image_inter hf, hf.encard_image]

/-- Isotopic systems cross at least as often as the geometric intersection numbers say. -/
theorem sum_geometricIntersection_le [TopologicalSpace S] :
    ∑ i, ∑ j, Surface.geometricIntersection (C i) (D j) ≤ crossings C D := by
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Surface.geometricIntersection_le_encard_inter_self _ _

end General

/-- Geometrically dual systems of curves cross once for each index. -/
theorem crossings_dual {E H S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    [Fintype ι] {α β : ι → Circle → S} (h : Heegaard.IsGeometricallyDual J α β) :
    crossings (fun i => range (α i)) (fun i => range (β i)) = Fintype.card ι := by
  classical
  have h1 : ∀ i j, (range (α i) ∩ range (β j)).encard = if i = j then 1 else 0 := fun i j => by
    split_ifs with hij
    · obtain ⟨p, hp, hu⟩ := h.existsUnique_mem i
      exact encard_eq_one.2 ⟨p, by rw [← hij]; exact eq_singleton_iff_unique_mem.2 ⟨hp, hu⟩⟩
    · exact encard_eq_zero.2 (h.disjoint i j hij).inter_eq
  simp [crossings, h1]

/-- On the torus, meridians through the points `a i` and longitudes through the points `b j` cross
once for each pair. -/
theorem crossings_torus {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → Circle) (b : κ → Circle) :
    crossings (fun i => {a i} ×ˢ univ) (fun j => (univ ×ˢ {b j} : Set (Circle × Circle))) =
      Fintype.card ι * Fintype.card κ := by
  simp [crossings, prod_inter_prod]

/-- Two round circles of the plane through each other's centres cross twice. -/
theorem crossings_circles :
    crossings (fun _ : Unit => sphere (0 : ℂ) 1) (fun _ : Unit => sphere (1 : ℂ) 1) = 2 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h : sphere (0 : ℂ) 1 ∩ sphere 1 1 = {⟨1 / 2, √3 / 2⟩, ⟨1 / 2, -(√3 / 2)⟩} := by
    ext z
    have h0 : z ∈ sphere (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg z) zero_le_one,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow, sq, sq]
    have h1 : z ∈ sphere (1 : ℂ) 1 ↔ (z.re - 1) ^ 2 + z.im ^ 2 = 1 := by
      rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow, sq, sq]
      simp
    simp only [mem_inter_iff, h0, h1, mem_insert_iff, mem_singleton_iff, Complex.ext_iff]
    constructor
    · rintro ⟨h, h'⟩
      have hre : z.re = 1 / 2 := by linarith
      have him : (z.im - √3 / 2) * (z.im + √3 / 2) = 0 := by
        rw [hre] at h
        linear_combination h - h3 / 4
      rcases mul_eq_zero.1 him with h | h
      · exact Or.inl ⟨hre, by linarith⟩
      · exact Or.inr ⟨hre, by linarith⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> rw [h, h'] <;> constructor <;> linear_combination h3 / 4
  have hne : (⟨1 / 2, √3 / 2⟩ : ℂ) ≠ ⟨1 / 2, -(√3 / 2)⟩ := fun h => by
    have h0 : 0 < √3 := by positivity
    have := congrArg Complex.im h
    simp only at this
    linarith
  simp only [crossings, h, encard_pair hne]
  simp

end Published2.CutSystemCrossingsTests
