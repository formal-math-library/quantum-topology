/-
Tests for the elementary cubes of the integer lattice.
-/
import Canon.Published3.Topology.ElementaryCube
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for `Published3.ElementaryCube` and `Published3.cubicalStar`

The cubes of small dimension, the faces of a cube and the space that it spans, the decomposition of
the space into cells, the closures of the cells, and the open stars as open boxes.
-/

namespace Published3.ElementaryCubeSanity

variable {d : ℕ}

/-- The dimensions of a vertex, of an edge, of a square and of a cube of the lattice `ℤ³`. -/
theorem dim_examples :
    ElementaryCube.dim ⟨![1, 2, 3], ∅⟩ = 0 ∧ ElementaryCube.dim ⟨![1, 2, 3], {1}⟩ = 1 ∧
      ElementaryCube.dim ⟨![-1, 0, 2], {0, 2}⟩ = 2 ∧
      ElementaryCube.dim ⟨![0, 0, 0], {0, 1, 2}⟩ = 3 := by
  decide

/-- The unit squares of the lattice `ℤ³` with a given lowest vertex are three, one parallel to each
coordinate plane. -/
theorem dim_eq_two_iff (v : Fin 3 → ℤ) (s : Finset (Fin 3)) :
    ElementaryCube.dim ⟨v, s⟩ = 2 ↔ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} := by
  change s.card = 2 ↔ _
  decide +revert

/-- The unit square of `ℤ³` parallel to the plane of the first and the third coordinate with the
lowest vertex `(-1, 0, 2)`. -/
theorem toSet_square :
    ElementaryCube.toSet ⟨![-1, 0, 2], {0, 2}⟩ =
      {x | (-1 ≤ x 0 ∧ x 0 ≤ 0) ∧ x 1 = 0 ∧ 2 ≤ x 2 ∧ x 2 ≤ 3} := by
  ext x
  simp [ElementaryCube.toSet, Fin.forall_fin_succ]
  norm_num

/-- Every product of intervals `[l, l]` and `[l, l + 1]`, with integers `l`, is an elementary cube,
and every elementary cube is such a product. -/
theorem range_toSet :
    Set.range (ElementaryCube.toSet (d := d)) =
      {A | ∃ I : Fin d → Set ℝ, (∀ i, ∃ l : ℤ, I i = Set.Icc (l : ℝ) l ∨
        I i = Set.Icc (l : ℝ) (l + 1)) ∧ A = Set.univ.pi I} := by
  classical
  ext A
  constructor
  · rintro ⟨Q, rfl⟩
    refine ⟨_, fun i => ⟨Q.corner i, ?_⟩, rfl⟩
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl (Set.Icc_self _).symm
  · rintro ⟨I, hI, rfl⟩
    choose l hl using hI
    refine ⟨⟨l, Finset.univ.filter fun i => I i ≠ Set.Icc (l i : ℝ) (l i)⟩, ?_⟩
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact ((hl i).resolve_left h).symm
    · rw [not_not.1 h, Set.Icc_self]

/-- The interval from `0` to `2` is not an elementary cube of the line. -/
theorem toSet_ne_long_interval (Q : ElementaryCube 1) : Q.toSet ≠ {x | 0 ≤ x 0 ∧ x 0 ≤ 2} := by
  intro h
  have h0 := (h ▸ by norm_num : (fun _ => 0) ∈ Q.toSet) 0 trivial
  have h2 := (h ▸ by norm_num : (fun _ => 2) ∈ Q.toSet) 0 trivial
  dsimp only at h0 h2
  split_ifs at h0 h2
  · linarith [h0.1, h2.2]
  · rw [Set.mem_singleton_iff] at h0 h2
    linarith

/-! ### Vertices and faces -/

/-- A point of an elementary cube lies between the two ends in the directions of the cube and has
the coordinates of the lowest vertex otherwise. -/
theorem mem_toSet_iff {Q : ElementaryCube d} {x : Fin d → ℝ} :
    x ∈ Q.toSet ↔ ∀ i, (i ∈ Q.directions → x i ∈ Set.Icc (Q.corner i : ℝ) (Q.corner i + 1)) ∧
      (i ∉ Q.directions → x i = Q.corner i) := by
  simp only [ElementaryCube.toSet, Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ Q.directions <;> simp [hi]

/-- The lattice points of a cube are its vertices: they arise from the lowest vertex by raising some
of the coordinates in the directions of the cube by one. -/
theorem intCast_mem_toSet_iff {Q : ElementaryCube d} (p : Fin d → ℤ) :
    (fun i => (p i : ℝ)) ∈ Q.toSet ↔
      ∃ T ⊆ Q.directions, ∀ i, p i = Q.corner i + if i ∈ T then 1 else 0 := by
  have key : (fun i => (p i : ℝ)) ∈ Q.toSet ↔ ∀ i,
      (i ∈ Q.directions → Q.corner i ≤ p i ∧ p i ≤ Q.corner i + 1) ∧
        (i ∉ Q.directions → p i = Q.corner i) :=
    mem_toSet_iff.trans <| forall_congr' fun i => by
      simp only [Set.mem_Icc]
      norm_cast
  rw [key]
  constructor
  · intro h
    refine ⟨Q.directions.filter fun i => p i = Q.corner i + 1, Finset.filter_subset _ _,
      fun i => ?_⟩
    have := h i
    simp only [Finset.mem_filter]
    split_ifs with hi
    · exact hi.2
    · by_cases hQ : i ∈ Q.directions
      · have h1 := this.1 hQ
        have h2 : p i ≠ Q.corner i + 1 := fun h => hi ⟨hQ, h⟩
        omega
      · simpa using this.2 hQ
  · rintro ⟨T, hT, h⟩ i
    have := h i
    split_ifs at this with hi
    · exact ⟨fun _ => by omega, fun hQ => absurd (hT hi) hQ⟩
    · exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- The elementary cubes inside an elementary cube are its faces: some of the directions are kept,
and in each of the others one of the two ends is chosen. -/
theorem toSet_subset_iff {Q Q' : ElementaryCube d} : Q'.toSet ⊆ Q.toSet ↔
    Q'.directions ⊆ Q.directions ∧ ∀ i, Q'.corner i = Q.corner i ∨
      i ∈ Q.directions ∧ i ∉ Q'.directions ∧ Q'.corner i = Q.corner i + 1 := by
  constructor
  · intro h
    obtain ⟨T, hT, hc⟩ := (intCast_mem_toSet_iff Q'.corner).1
      (h ((intCast_mem_toSet_iff _).2 ⟨∅, Finset.empty_subset _, fun i => by simp⟩))
    have hS : ∀ i ∈ Q'.directions, i ∈ Q.directions ∧ i ∉ T := by
      intro i hi
      obtain ⟨T', hT', hc'⟩ := (intCast_mem_toSet_iff fun j =>
        Q'.corner j + if j ∈ ({i} : Finset (Fin d)) then 1 else 0).1
          (h ((intCast_mem_toSet_iff _).2 ⟨{i}, Finset.singleton_subset_iff.2 hi, fun _ => rfl⟩))
      have h1 := hc' i
      have h2 := hc i
      rw [if_pos (Finset.mem_singleton_self i)] at h1
      split_ifs at h1 h2 with h3 h4 h4
      · omega
      · exact ⟨hT' h3, h4⟩
      · omega
      · omega
    refine ⟨fun i hi => (hS i hi).1, fun i => ?_⟩
    have := hc i
    split_ifs at this with hi
    · exact Or.inr ⟨hT hi, fun h' => (hS i h').2 hi, this⟩
    · exact Or.inl (by omega)
  · rintro ⟨hS, hc⟩ x hx
    rw [mem_toSet_iff] at hx ⊢
    intro i
    rcases hc i with hi | ⟨hi, hi', hi''⟩
    · refine ⟨fun h => ?_, fun h => hi ▸ (hx i).2 fun h' => h (hS h')⟩
      by_cases h' : i ∈ Q'.directions
      · exact hi ▸ (hx i).1 h'
      · rw [(hx i).2 h', hi]
        exact ⟨le_rfl, by linarith⟩
    · refine ⟨fun _ => ?_, fun h => absurd hi h⟩
      rw [(hx i).2 hi', hi'']
      push_cast
      exact ⟨by linarith, le_rfl⟩

/-- Different elementary cubes are different sets of points. -/
theorem toSet_injective : Function.Injective (ElementaryCube.toSet (d := d)) := fun Q Q' h => by
  obtain ⟨h1, h2⟩ := toSet_subset_iff.1 h.le
  have h3 := (toSet_subset_iff.1 h.ge).1
  refine ElementaryCube.ext (funext fun i => ?_) (h1.antisymm h3)
  rcases h2 i with h | ⟨h, h', _⟩
  · exact h
  · exact absurd (h3 h) h'

/-- The dimension of an elementary cube is the dimension of the affine space that it spans. -/
theorem finrank_vectorSpan_toSet (Q : ElementaryCube d) :
    Module.finrank ℝ (vectorSpan ℝ Q.toSet) = Q.dim := by
  have h : vectorSpan ℝ Q.toSet =
      Submodule.span ℝ (Set.range (Pi.basisFun ℝ (Fin d) ∘ ((↑) : Q.directions → Fin d))) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [mem_toSet_iff] at hx hy
      have e : x - y = ∑ i, (x - y) i • Pi.basisFun ℝ (Fin d) i :=
        ((Pi.basisFun ℝ (Fin d)).sum_repr (x - y)).symm
      change x - y ∈ Submodule.span ℝ _
      rw [e]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : i ∈ Q.directions
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [Pi.sub_apply, (hx i).2 hi, (hy i).2 hi, sub_self, zero_smul]
        exact Submodule.zero_mem _
    · rintro _ ⟨i, rfl⟩
      have h1 := (intCast_mem_toSet_iff (Q := Q) fun j =>
        Q.corner j + if j ∈ ({i.1} : Finset (Fin d)) then 1 else 0).2
          ⟨{i.1}, Finset.singleton_subset_iff.2 i.2, fun _ => rfl⟩
      have h2 := (intCast_mem_toSet_iff (Q := Q) Q.corner).2
        ⟨∅, Finset.empty_subset _, fun i => by simp⟩
      have h3 : (Pi.basisFun ℝ (Fin d) ∘ ((↑) : Q.directions → Fin d)) i = (fun j =>
          ((Q.corner j + if j ∈ ({i.1} : Finset (Fin d)) then 1 else 0 : ℤ) : ℝ)) -ᵥ
            fun j => (Q.corner j : ℝ) := by
        ext j
        by_cases hj : j = i <;> simp [hj]
      exact h3 ▸ vsub_mem_vectorSpan ℝ h1 h2
  rw [h, finrank_span_eq_card
    ((Pi.basisFun ℝ (Fin d)).linearIndependent.comp _ Subtype.val_injective), Fintype.card_coe]
  rfl

/-! ### The cells -/

/-- Every point of the space lies in exactly one cell. -/
theorem existsUnique_mem_cell (x : Fin d → ℝ) : ∃! Q : ElementaryCube d, x ∈ Q.cell := by
  classical
  refine ⟨⟨fun i => ⌊x i⌋, Finset.univ.filter fun i => x i ≠ ⌊x i⌋⟩, ?_, ?_⟩
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact ⟨lt_of_le_of_ne (Int.floor_le _) (Ne.symm h), Int.lt_floor_add_one _⟩
    · exact not_not.1 h
  · intro Q hQ
    have h : ∀ i, ⌊x i⌋ = Q.corner i ∧ (i ∈ Q.directions ↔ x i ≠ ⌊x i⌋) := by
      intro i
      have := hQ i trivial
      dsimp only at this
      split_ifs at this with hi
      · have hf : ⌊x i⌋ = Q.corner i := Int.floor_eq_iff.2 ⟨this.1.le, this.2⟩
        exact ⟨hf, iff_of_true hi (by rw [hf]; exact this.1.ne')⟩
      · have hx : x i = Q.corner i := this
        have hf : ⌊x i⌋ = Q.corner i := by rw [hx, Int.floor_intCast]
        exact ⟨hf, iff_of_false hi (by rw [hf]; exact not_not.2 hx)⟩
    ext i
    · exact (h i).1.symm
    · simp [(h i).2]

/-- The elementary cube is the closure of its cell. -/
theorem closure_cell (Q : ElementaryCube d) : closure Q.cell = Q.toSet := by
  rw [ElementaryCube.cell, ElementaryCube.toSet, closure_pi_set]
  refine congrArg _ (funext fun i => ?_)
  split_ifs
  · exact closure_Ioo (by simp)
  · exact closure_singleton

/-- The open star of a point is an open box: in each coordinate it reaches from the last integer
before the coordinate of the point to the first integer after it. -/
theorem cubicalStar_eq (x : Fin d → ℝ) :
    cubicalStar x = Set.univ.pi fun i => Set.Ioo ((⌈x i⌉ - 1 : ℤ) : ℝ) (⌊x i⌋ + 1 : ℤ) := by
  ext y
  simp only [cubicalStar, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨Q, hx, hy⟩ i _
    have hxi := hx i trivial
    have hyi := hy i trivial
    dsimp only at hxi hyi
    split_ifs at hxi hyi with hi
    · have h1 : ⌈x i⌉ ≤ Q.corner i + 1 := Int.ceil_le.2 (by push_cast; exact hxi.2)
      have h2 : Q.corner i ≤ ⌊x i⌋ := Int.le_floor.2 hxi.1
      constructor
      · exact lt_of_le_of_lt (Int.cast_le.2 (by omega)) hyi.1
      · refine lt_of_lt_of_le hyi.2 ?_
        exact_mod_cast (by omega : Q.corner i + 1 ≤ ⌊x i⌋ + 1)
    · have hx' : x i = Q.corner i := hxi
      have hy' : y i = Q.corner i := hyi
      simp [hx', hy']
  · intro hy
    obtain ⟨Q, hQ, -⟩ := existsUnique_mem_cell y
    refine ⟨Q, fun i _ => ?_, hQ⟩
    have hyi := hy i trivial
    have hQi := hQ i trivial
    dsimp only at hQi ⊢
    split_ifs at hQi ⊢ with hi
    · have h1 : ⌈x i⌉ - 1 < Q.corner i + 1 := by exact_mod_cast hyi.1.trans hQi.2
      have h2 : Q.corner i < ⌊x i⌋ + 1 := by exact_mod_cast hQi.1.trans hyi.2
      constructor
      · exact Int.le_floor.1 (by omega)
      · have := Int.ceil_le.1 (show ⌈x i⌉ ≤ Q.corner i + 1 by omega)
        exact_mod_cast this
    · have hy' : y i = Q.corner i := hQi
      rw [hy'] at hyi
      have h1 : ⌈x i⌉ - 1 < Q.corner i := by exact_mod_cast hyi.1
      have h2 : Q.corner i < ⌊x i⌋ + 1 := by exact_mod_cast hyi.2
      exact le_antisymm (Int.ceil_le.1 (by omega)) (Int.le_floor.1 (by omega))

/-- The open star of the lattice point `0` is the open cube of side length two about it. -/
theorem cubicalStar_zero :
    cubicalStar (0 : Fin 3 → ℝ) = {y | ∀ i, -1 < y i ∧ y i < 1} := by
  rw [cubicalStar_eq]
  ext y
  simp

/-- The open star of a point is a neighbourhood of the point. -/
theorem cubicalStar_mem_nhds (x : Fin d → ℝ) : cubicalStar x ∈ nhds x := by
  rw [cubicalStar_eq]
  refine (isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo).mem_nhds fun i _ => ⟨?_, ?_⟩
  · have := Int.ceil_lt_add_one (x i)
    push_cast
    linarith
  · have := Int.lt_floor_add_one (x i)
    push_cast
    exact this

end Published3.ElementaryCubeSanity
