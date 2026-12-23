import Canon.Lemmas.Links2.ConeFace
import Canon.Published2.ConeFace
import Mathlib.Analysis.Convex.Visible

/-!
# Tests for the faces of a polyhedral cone seen from a point

* A face is determined by the inequalities that are tight on it.
* The nontrivial faces of the positive orthant are given by the sets of coordinates, neither empty
  nor full.
* A face is visible from a point outside the cone exactly when the segments from the point to the
  points in its relative interior meet the cone in their end only, and it lies on the horizon
  exactly when the lines through the point do.
* Values: what a point next to a triangle sees of its sides and vertices.
-/

namespace Published2.ConeFace.Sanity

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] {a : ι → Module.Dual 𝕜 E} {F G : PointedCone 𝕜 E} {x p : E}

/-- The points of the cone are those that satisfy all the inequalities. -/
theorem mem_polyhedralCone : x ∈ polyhedralCone a ↔ ∀ i, 0 ≤ a i x :=
  ConeFace.mem_polyhedralCone

/-- Nontrivial faces with the same tight inequalities are equal. -/
theorem eq_of_tight_eq [Finite ι] (hF : F ∈ nontrivialFaces a) (hG : G ∈ nontrivialFaces a)
    (h : tight a F = tight a G) : F = G :=
  tight_injOn hF.1 hG.1 h

/-- The nontrivial faces of the positive orthant are given by the sets of coordinates, neither empty
nor full, that vanish on them. -/
theorem nontrivialFaces_orthant {κ : Type*} [Finite κ] :
    tight (fun i : κ => (LinearMap.proj i : Module.Dual 𝕜 (κ → 𝕜))) ''
      nontrivialFaces (fun i : κ => (LinearMap.proj i : Module.Dual 𝕜 (κ → 𝕜))) =
      {I | I.Nonempty ∧ I ≠ Set.univ} := by
  classical
  ext I
  rw [mem_tight_image_nontrivialFaces]
  constructor
  · rintro ⟨hI, -, i, hi, -⟩
    exact ⟨⟨i, hi⟩, hI⟩
  · rintro ⟨⟨i, hi⟩, hI⟩
    refine ⟨hI, ⟨fun j => if j ∈ I then 0 else 1, mem_polyhedralCone.2 fun j => ?_, ?_⟩, i, hi, 1,
      mem_polyhedralCone.2 fun j => ?_, ?_⟩
    · simp only [LinearMap.proj_apply]
      split_ifs <;> simp
    · ext j
      simp
    · simp
    · simp

/-- A nontrivial face is visible from `p` if and only if `p` sees the points in its relative
interior, those at which no further inequality is tight: the segment from `p` meets the cone only at
its end. -/
theorem mem_visibleFaces_iff [Finite ι] (hp : p ∉ polyhedralCone a) (hF : F ∈ nontrivialFaces a)
    (hx : x ∈ F) (hx' : ∀ i, a i x = 0 → i ∈ tight a F) :
    F ∈ visibleFaces a p ↔ IsVisible 𝕜 (polyhedralCone a : Set E) p x := by
  have hxC := hF.1.le hx
  have hpx : p ≠ x := fun h => hp (h ▸ hxC)
  rw [isVisible_iff_lineMap hpx]
  constructor
  · rintro ⟨-, i, hi, hip⟩ t ht hmem
    have h := mem_polyhedralCone.1 hmem i
    rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, hi x hx] at h
    simp only [smul_eq_mul, mul_zero, add_zero] at h
    exact (mul_neg_of_pos_of_neg (sub_pos.2 ht.2) hip).not_ge h
  · intro h
    refine ⟨hF, ?_⟩
    by_contra! hle
    obtain ⟨ε, hε, hε1, hle⟩ := exists_pos_forall_mul_le (v := fun i => a i x - a i p)
      (mem_polyhedralCone.1 hxC) fun i hi => by simpa [hi] using hle i (hx' i hi)
    refine h (1 - ε) ⟨sub_pos.2 hε1, sub_lt_self 1 hε⟩ (mem_polyhedralCone.2 fun i => ?_)
    rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    linarith [hle i]

/-- A nontrivial face lies on the horizon if and only if the lines through `p` and the points in its
relative interior touch the cone there: they meet it nowhere else. -/
theorem mem_horizonFaces_iff [Finite ι] (hp : p ∉ polyhedralCone a) (hF : F ∈ nontrivialFaces a)
    (hx : x ∈ F) (hx' : ∀ i, a i x = 0 → i ∈ tight a F) :
    F ∈ horizonFaces a p ↔ ∀ t : 𝕜, AffineMap.lineMap p x t ∈ polyhedralCone a → t = 1 := by
  have hxC := hF.1.le hx
  have hline (t : 𝕜) (i : ι) : a i (AffineMap.lineMap p x t) = (1 - t) * a i p + t * a i x := by
    simp [AffineMap.lineMap_apply_module]
  constructor
  · rintro ⟨⟨-, i, hi, hip⟩, j, hj, hjp⟩ t ht
    have h1 := mem_polyhedralCone.1 ht i
    have h2 := mem_polyhedralCone.1 ht j
    rw [hline, hi x hx, mul_zero, add_zero] at h1
    rw [hline, hj x hx, mul_zero, add_zero] at h2
    have h3 : 1 - t ≤ 0 := nonpos_of_mul_nonneg_left h1 hip
    have h4 : 0 ≤ 1 - t := nonneg_of_mul_nonneg_left h2 hjp
    linarith
  · intro h
    have hpx : p ≠ x := fun e => hp (e ▸ hxC)
    refine ⟨(mem_visibleFaces_iff hp hF hx hx').2 ((isVisible_iff_lineMap hpx).2
      fun t ht hmem => ht.2.ne (h t hmem)), ?_⟩
    by_contra! hle
    obtain ⟨ε, hε, -, hle⟩ := exists_pos_forall_mul_le (v := fun i => a i p - a i x)
      (mem_polyhedralCone.1 hxC) fun i hi => by simpa [hi] using hle i (hx' i hi)
    have h1 := h (1 + ε) (mem_polyhedralCone.2 fun i => by rw [hline]; linarith [hle i])
    linarith

/-! ### An octant -/

/-- The inequalities `0 ≤ x 0`, `0 ≤ x 1` and `0 ≤ x 2` of an octant of space, the cone over a
triangle. -/
abbrev octant : Fin 3 → Module.Dual ℚ (Fin 3 → ℚ) :=
  LinearMap.proj

/-- A point beyond one side of the triangle sees this side and its two ends. -/
theorem visibleFaces_octant :
    tight octant '' visibleFaces octant ![-1, 1, 1] = {{0}, {0, 1}, {0, 2}} := by
  have h : tight octant '' nontrivialFaces octant = {I | I.Nonempty ∧ I ≠ Set.univ} :=
    nontrivialFaces_orthant
  have h' : tight octant '' visibleFaces octant ![-1, 1, 1] =
      {I ∈ tight octant '' nontrivialFaces octant | 0 ∈ I} := by
    ext I
    constructor
    · rintro ⟨F, ⟨hF, i, hi, hip⟩, rfl⟩
      refine ⟨⟨F, hF, rfl⟩, ?_⟩
      fin_cases i
      · exact hi
      · exact absurd hip (by simp)
      · exact absurd hip (by simp)
    · rintro ⟨⟨F, hF, rfl⟩, h0⟩
      exact ⟨F, ⟨hF, 0, h0, by simp⟩, rfl⟩
  ext I
  have hI : I = Set.univ ↔ 0 ∈ I ∧ 1 ∈ I ∧ 2 ∈ I := by
    simp [Set.eq_univ_iff_forall, Fin.forall_fin_succ]
  rw [h', h]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.ext_iff,
    Fin.forall_fin_succ, Set.Nonempty, ne_eq]
  simp
  tauto

/-- The horizon seen from this point consists of the two ends of the side. -/
theorem horizonFaces_octant :
    tight octant '' horizonFaces octant ![-1, 1, 1] = {{0, 1}, {0, 2}} := by
  have h' : tight octant '' horizonFaces octant ![-1, 1, 1] =
      {I ∈ tight octant '' visibleFaces octant ![-1, 1, 1] | 1 ∈ I ∨ 2 ∈ I} := by
    ext I
    constructor
    · rintro ⟨F, ⟨hF, i, hi, hip⟩, rfl⟩
      refine ⟨⟨F, hF, rfl⟩, ?_⟩
      fin_cases i
      · exact absurd hip (by simp)
      · exact .inl hi
      · exact .inr hi
    · rintro ⟨⟨F, hF, rfl⟩, h1 | h2⟩
      exacts [⟨F, ⟨hF, 1, h1, by simp⟩, rfl⟩, ⟨F, ⟨hF, 2, h2, by simp⟩, rfl⟩]
  ext I
  rw [h', visibleFaces_octant]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.ext_iff,
    Fin.forall_fin_succ]
  simp
  tauto

end Published2.ConeFace.Sanity
