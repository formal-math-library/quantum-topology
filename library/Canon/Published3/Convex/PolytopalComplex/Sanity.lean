/-
Tests of polytopal complexes.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.PolyhedralComplex
import Canon.Lemmas.Links3.Convex.AffineDependence
import Canon.Lemmas.Links3.Convex.PolytopalComplex
import Canon.Published3.Convex.Flag.Sanity
import Canon.Published3.Convex.PolytopalComplex
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Tests of polytopal complexes

The cells of a complex are a polyhedral complex in the sense of `Topology.IsPolyhedralComplex`.
Simplicial complexes are examples.
-/

namespace Published3.PolytopalComplexSanity

open Set

/-- Example: a single polytope. -/
theorem single {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {s : Finset E}
    (hs : s.Nonempty) : IsPolytopalComplex fun _ : Unit => convexHull ℝ (s : Set E) :=
  ⟨fun _ => ⟨s, hs, rfl⟩, fun _ _ => by rw [inter_self]⟩

/-- Value: an interval has three cells, its ends and itself. -/
theorem cells_interval :
    polytopeCells (fun _ : Unit => Icc (0 : ℝ) 1) = {{0}, {1}, Icc 0 1} := by
  ext F
  simp only [polytopeCells, mem_ofPred_eq, exists_const, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hF, h⟩
    obtain ⟨l, rfl⟩ := h hF
    have hl : ∀ x : ℝ, l x = l 1 * x := fun x => by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    generalize l 1 = p at hl
    simp only [hl]
    rw [maximum_Icc]
    split_ifs <;> simp
  · have key : ∀ p : ℝ, IsExposed ℝ (Icc (0 : ℝ) 1)
        {x ∈ Icc (0 : ℝ) 1 | ∀ y ∈ Icc (0 : ℝ) 1, p * y ≤ p * x} := fun p _ =>
      ⟨p • ContinuousLinearMap.id ℝ ℝ, rfl⟩
    rintro (rfl | rfl | rfl)
    · have h := key (-1)
      rw [maximum_Icc, if_neg (by norm_num), if_pos (by norm_num)] at h
      exact ⟨singleton_nonempty _, h⟩
    · have h := key 1
      rw [maximum_Icc, if_pos one_pos] at h
      exact ⟨singleton_nonempty _, h⟩
    · exact ⟨nonempty_Icc.2 zero_le_one, IsExposed.refl _⟩

/-- Two overlapping intervals are no complex. -/
theorem not_overlap : ¬ IsPolytopalComplex ![Icc (0 : ℝ) 2, Icc (1 : ℝ) 3] := by
  intro h
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 2 ∩ Icc (1 : ℝ) 3 := by norm_num
  obtain ⟨l, hl⟩ := h.isExposed_inter 0 1 ⟨1, h1⟩
  change Icc (0 : ℝ) 2 ∩ Icc (1 : ℝ) 3 = {x ∈ Icc (0 : ℝ) 2 | ∀ y ∈ Icc (0 : ℝ) 2, l y ≤ l x} at hl
  have hl1 : ∀ x : ℝ, l x = x * l 1 := fun x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hl] at h1
  have h0 := h1.2 0 (by norm_num)
  have h2 := h1.2 2 (by norm_num)
  rw [hl1] at h0 h2
  have h00 : l 1 = 0 := by linarith
  have : (0 : ℝ) ∈ Icc (0 : ℝ) 2 ∩ Icc (1 : ℝ) 3 := by
    rw [hl]
    exact ⟨by norm_num, fun y _ => by rw [hl1 y, h00, mul_zero, map_zero]⟩
  norm_num at this

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ι → Set E}

/-- The cells of a finite complex are a polyhedral complex. -/
theorem isPolyhedralComplex_cells [Finite ι] (hP : IsPolytopalComplex P) :
    Topology.IsPolyhedralComplex (polytopeCells P) := by
  have := hP.finite_cells.to_subtype
  refine ⟨fun F hF => hP.isPolytope_cell hF, fun F hF G hG hFG => ?_, fun F hF G hG =>
    ⟨hP.isExposed_cells hF hG, inter_comm F G ▸ hP.isExposed_cells hG hF⟩,
    locallyFinite_of_finite _⟩
  obtain ⟨-, i, hi⟩ := hF
  obtain ⟨s, -, hs⟩ := hP.isPolytope i
  refine ⟨hG, i, ?_⟩
  rw [hs] at hi ⊢
  exact Polytope.isExposed_trans hi hFG

/-- A polyhedral complex is the complex of its cells. -/
theorem _root_.Topology.IsPolyhedralComplex.isPolytopalComplex {K : Set (Set E)}
    (hK : Topology.IsPolyhedralComplex K) : IsPolytopalComplex fun F : K => (F : Set E) :=
  ⟨fun F => hK.1 F F.2, fun F G => (hK.2.2.1 F F.2 G G.2).1⟩

/-- The cells of a polyhedral complex are its members. -/
theorem polytopeCells_eq {K : Set (Set E)} (hK : Topology.IsPolyhedralComplex K) :
    polytopeCells (fun F : K => (F : Set E)) = K := by
  ext F
  refine ⟨fun ⟨hF, G, hG⟩ => hK.2.1 G G.2 F hF hG, fun hF => ⟨?_, ⟨F, hF⟩, IsExposed.refl F⟩⟩
  obtain ⟨s, hs, rfl⟩ := hK.1 F hF
  exact convexHull_nonempty_iff.2 hs

/-- Some vertices of a simplex span a face. -/
theorem isExposed_simplex [FiniteDimensional ℝ E] {s : Finset E} {t : Set E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : t ⊆ s) :
    IsExposed ℝ (convexHull ℝ (s : Set E)) (convexHull ℝ t) := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨v₀, hv₀⟩ := convexHull_nonempty_iff.1 ⟨x, hx⟩
  obtain ⟨f, hf⟩ := AffineDependence.exists_affineMap_eq hs fun v => if (v : E) ∈ t then 1 else 0
  let l : StrongDual ℝ E := f.linear.toContinuousLinearMap
  have hl : ∀ v ∈ s, l v = l v₀ - if v ∈ t then 0 else 1 := fun v hv => by
    have h1 := hf ⟨v, hv⟩
    have h2 := hf ⟨v₀, ht hv₀⟩
    have h3 : l (v - v₀) = f v - f v₀ := f.linearMap_vsub v v₀
    rw [map_sub] at h3
    simp only [hv₀, if_true] at h1 h2
    split_ifs at h1 ⊢ <;> linarith
  have hle : ∀ v ∈ s, l v ≤ l v₀ := fun v hv => by
    rw [hl v hv]
    split_ifs <;> linarith
  have hmax : convexHull ℝ (s : Set E) ⊆ {z | l z ≤ l v₀} :=
    convexHull_min hle (convex_halfSpace_le l.toLinearMap.isLinear _)
  have hval : convexHull ℝ t ⊆ {z | l z = l v₀} :=
    convexHull_min (fun v hv => by simp [hl v (ht hv), hv])
      (convex_hyperplane l.toLinearMap.isLinear _)
  refine ⟨l, subset_antisymm (fun y hy => ?_) fun y hy => ?_⟩
  · exact ⟨convexHull_mono ht hy, fun z hz => (hmax hz).trans_eq (hval hy).symm⟩
  · obtain ⟨w, hw, h1, rfl⟩ := Finset.mem_convexHull'.1 hy.1
    have h := hy.2 v₀ (subset_convexHull ℝ _ (ht hv₀))
    rw [map_sum, ← one_mul (l v₀), ← h1] at h
    simp only [map_smul, smul_eq_mul] at h
    refine Polytope.sum_mem (convex_convexHull ℝ t) hw h1 fun v hv hwv => subset_convexHull ℝ _ ?_
    have hv' := Polytope.eq_of_sum_eq (f := fun v => l v) hw hle h hv hwv
    by_contra hvt
    simp [hl v hv, hvt] at hv'

/-- Example: the simplices of a simplicial complex. -/
theorem simplicialComplex [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) :
    IsPolytopalComplex fun s : K.faces => convexHull ℝ (s : Set E) :=
  ⟨fun s => ⟨s, K.nonempty_of_mem_faces s.2, rfl⟩, fun s t => by
    rw [K.convexHull_inter_convexHull s.2 t.2]
    exact isExposed_simplex (K.indep s.2) inter_subset_left⟩

end Published3.PolytopalComplexSanity
