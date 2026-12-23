import Canon.Lemmas.StatementNotions.PLPolytope.FacetDecomposition
import Canon.StatementNotions.PLCompactManifold.Sanity
import Canon.StatementNotions.PLManifold

/-!
# Tests for boundaries and gluings of compact piecewise-linear manifolds

* The boundary is the topological one, and it has no boundary.
* The cube is a ball, its boundary consists of its faces, and no boundary is a ball of positive
  dimension.  Balls have any shape: what is homeomorphic to a ball is a ball, and so is a broken
  line.  Balls are contractible, so two intervals are none.
* The points of a disjoint union are counted in dimension `0`.  A connected manifold is no disjoint
  union of two non-empty ones.
* The ends of an interval are glued to each other, which gives the boundary of a square, and two
  intervals are glued to one.
* A gluing identifies boundary points, two at a time, and it folds nothing.  A manifold without
  boundary is not glued.  Without a seam nothing changes, and on curves a seam of `n` points uses
  `2 n` ends.
* In dimension `0` gluing decompositions are bijections.  The boundary of the cube is glued from its
  faces, and three of them meet in a vertex.
-/

noncomputable section

namespace PLBlob.PLManifoldSanity

open Set Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-! ### The boundary -/

/-- The inclusion of the boundary has the topological boundary as its range. -/
theorem range_incl (X : Manifold (k + 1)) : range X.incl = TopManifold.boundary (k + 1) X :=
  Set.ext fun _ => Manifold.mem_range_incl_iff

/-- The boundary is homeomorphic to the topological boundary. -/
def boundaryHomeo (X : Manifold (k + 1)) : X.boundary ≃ₜ TopManifold.boundary (k + 1) X :=
  (IsEmbedding.inclusion (boundarySet_subset X.carrier)).toHomeomorph.trans
    (Homeomorph.setCongr (range_incl X))

/-- A boundary has no boundary. -/
theorem isEmpty_boundary_boundary (X : Manifold (k + 2)) : IsEmpty X.boundary.boundary := by
  refine ⟨fun x => ?_⟩
  have h := Manifold.mem_range_incl_iff.1 (mem_range_self x)
  rw [← TopManifold.preimage_boundary (boundaryHomeo X), mem_preimage,
    TopManifold.boundary_eq_empty_of_forall_exists_chart TopManifold.exists_chart_boundary] at h
  exact h

theorem isBall_cubeManifold (k : ℕ) : (cubeManifold k).IsBall := ⟨.refl _⟩

/-- The boundary of the cube consists of its faces. -/
theorem range_incl_cubeManifold (x : cube (k + 1)) :
    (x : cubeManifold (k + 1)) ∈ range (cubeManifold (k + 1)).incl ↔
      ∃ i : Fin (k + 1), x.1 i = 0 ∨ x.1 i = 1 :=
  (Manifold.mem_range_incl_iff.trans (mem_boundarySet_iff (P := cube (k + 1)) x).symm).trans
    (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) x.2)

/-- The boundary of a manifold is no ball of positive dimension. -/
theorem not_isBall_boundary (X : Manifold (k + 2)) : ¬X.boundary.IsBall := by
  rintro ⟨e⟩
  have e' : (cubeManifold (k + 1)).Homeo X.boundary := e.symm
  obtain ⟨x, -⟩ := (range_incl_cubeManifold (k := k)
    ⟨fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one⟩).2 ⟨0, Or.inl rfl⟩
  exact (isEmpty_boundary_boundary X).false (e'.boundary x)

/-! ### Disjoint unions -/

/-- Two intervals on a line. -/
def twoIntervals : Set (Fin 1 → ℝ) := Icc 0 1 ∪ Icc 2 3

theorem left_mem_nhdsWithin {x : Fin 1 → ℝ} (hx : x ∈ Icc (0 : Fin 1 → ℝ) 1) :
    Icc (0 : Fin 1 → ℝ) 1 ∈ 𝓝[twoIntervals] x := by
  have h : {y : Fin 1 → ℝ | y 0 < 2} ∈ 𝓝 x := (isOpen_lt (continuous_apply 0)
    continuous_const).mem_nhds ((hx.2 0).trans_lt one_lt_two)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with y hy hy'
  exact hy'.resolve_right fun h => (hy.trans_le (h.1 0)).false

theorem right_mem_nhdsWithin {x : Fin 1 → ℝ} (hx : x ∈ Icc (2 : Fin 1 → ℝ) 3) :
    Icc (2 : Fin 1 → ℝ) 3 ∈ 𝓝[twoIntervals] x := by
  have h : {y : Fin 1 → ℝ | 1 < y 0} ∈ 𝓝 x := (isOpen_lt continuous_const
    (continuous_apply 0)).mem_nhds (one_lt_two.trans_le (hx.1 0))
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with y hy hy'
  exact hy'.resolve_left fun h => (hy.trans_le (h.2 0)).false

/-- Two intervals form a manifold. -/
abbrev twoIntervalsManifold : Manifold 1 where
  ambientDim := 1
  carrier := twoIntervals
  isCompact := isCompact_Icc.union isCompact_Icc
  isLocallyCube x hx := hx.elim
    (fun h => ⟨_, subset_union_left, left_mem_nhdsWithin h, ⟨.refl _⟩⟩)
    fun h => ⟨_, subset_union_right, right_mem_nhdsWithin h, ⟨boxToCube fun _ => by norm_num⟩⟩

/-- They are the disjoint union of the unit interval and a translate of it. -/
theorem exists_isSum : ∃ i j : cubeManifold 1 → twoIntervalsManifold,
    Manifold.IsSum i j ∧ (∀ x, (i x).1 (0 : Fin 1) = x.1 0) ∧
      ∀ x, (j x).1 (0 : Fin 1) = x.1 0 + 2 := by
  have hj (x : cube 1) : x.1 + 2 ∈ Icc (2 : Fin 1 → ℝ) 3 :=
    ⟨fun i => le_add_of_nonneg_left (x.2.1 i), fun i => by
      have : x.1 i ≤ 1 := x.2.2 i
      show x.1 i + 2 ≤ 3
      linarith⟩
  have hjc : Continuous fun x : cube 1 => (⟨x.1 + 2, Or.inr (hj x)⟩ : twoIntervals) :=
    (continuous_subtype_val.add continuous_const).subtype_mk _
  refine ⟨inclusion subset_union_left, fun x => ⟨x.1 + 2, Or.inr (hj x)⟩,
    ⟨isPL_inclusion subset_union_left, isPL_of_affine hjc (AffineMap.id ℝ _ + AffineMap.const ℝ _ 2)
      fun _ => rfl, inclusion_injective _, fun x y h => Subtype.ext (add_right_cancel
        (congrArg Subtype.val h)), ?_⟩, fun _ => rfl, fun _ => rfl⟩
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h : y.1 0 + 2 = x.1 0 := congrFun (congrArg Subtype.val hy) 0
    have hx : x.1 0 ≤ 1 := x.2.2 0
    have hy0 : 0 ≤ y.1 0 := y.2.1 0
    linarith
  · refine codisjoint_iff.2 (eq_univ_of_forall fun x => x.2.elim (fun h => Or.inl ⟨⟨x, h⟩, rfl⟩)
      fun h => Or.inr ⟨⟨x.1 - 2, fun i => sub_nonneg.2 (h.1 i), fun i => ?_⟩,
        Subtype.ext (sub_add_cancel x.1 2)⟩)
    have : x.1 i ≤ 3 := h.2 i
    show x.1 i - 2 ≤ 1
    linarith

/-- **Maps out of a disjoint union**: a map is piecewise linear if and only if its restrictions to
the summands are. -/
theorem isPL_iff_of_isSum {l : ℕ} {X Y Z : Manifold k} {W : Manifold l} {i : X → Z} {j : Y → Z}
    (h : Manifold.IsSum i j) {f : Z → W} : IsPL f ↔ IsPL (f ∘ i) ∧ IsPL (f ∘ j) := by
  refine ⟨fun hf => ⟨hf.comp h.isPL_left, hf.comp h.isPL_right⟩, fun ⟨hi, hj⟩ => ?_⟩
  obtain ⟨u, hu, hui, huj⟩ := PLTopology.IsSum.exists_desc h hi hj
  rwa [show f = u from funext fun z => by
    rcases PLTopology.IsSum.exists_left_or_right h z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    exacts [(hui x).symm, (huj y).symm]]

/-- **Points are counted**: in dimension `0` the numbers of points of a disjoint union add. -/
theorem card_of_isSum {X Y Z : Manifold 0} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j) :
    Nat.card Z = Nat.card X + Nat.card Y := by
  have := finite_zero X
  have := finite_zero Y
  rw [← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective (Sum.elim i j) ⟨h.injective_left.sumElim
    h.injective_right fun a b hab => ?_, fun z => ?_⟩)).symm
  · exact Set.disjoint_left.1 h.isCompl_range.disjoint ⟨a, rfl⟩ ⟨b, hab.symm⟩
  · rcases (codisjoint_iff.1 h.isCompl_range.codisjoint).ge (mem_univ z) with ⟨a, ha⟩ | ⟨b, hb⟩
    exacts [⟨.inl a, ha⟩, ⟨.inr b, hb⟩]

/-- A connected manifold is no disjoint union of two non-empty ones. -/
theorem isEmpty_or_isEmpty_of_isSum {X Y Z : Manifold k} [PreconnectedSpace Z] {i : X → Z}
    {j : Y → Z} (h : Manifold.IsSum i j) : IsEmpty X ∨ IsEmpty Y := by
  have hi : IsClosed (range i) := (isCompact_range h.isPL_left.continuous).isClosed
  have hj : IsClosed (range j) := (isCompact_range h.isPL_right.continuous).isClosed
  have ho : IsOpen (range i) := by
    rw [h.isCompl_range.eq_compl]
    exact hj.isOpen_compl
  rcases isClopen_iff.1 ⟨hi, ho⟩ with h0 | h0
  · exact Or.inl (range_eq_empty_iff.1 h0)
  · refine Or.inr ((range_eq_empty_iff (f := j)).1 ?_)
    rw [h.isCompl_range.symm.eq_compl, h0, compl_univ]

/-! ### Balls -/

/-- A continuous map is piecewise linear if each of its coordinates takes at every point the value
of one of finitely many affine functions. -/
theorem isPL_pi {P : Set V} {m : ℕ} {Q : Set (Fin m → ℝ)} {f : P → Q} (hf : Continuous f)
    (A : Fin m → Finset (V →ᵃ[ℝ] ℝ)) (h : ∀ x i, ∃ a ∈ A i, (f x).1 i = a x) : IsPL f := by
  classical
  refine isPL_iff.2 ⟨hf, fun _ => ⟨univ, univ_mem, (Fintype.piFinset A).image AffineMap.pi,
    fun y _ => ?_⟩⟩
  choose a ha h using h y
  exact ⟨AffineMap.pi a, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 ha), funext h⟩

/-- The affine function `t ↦ c t + d`. -/
def line (c d : ℝ) : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := c • AffineMap.proj 0 + AffineMap.const ℝ _ d

theorem line_apply (c d : ℝ) (t : Fin 1 → ℝ) : line c d t = c * t 0 + d := by
  simp [line]

/-- Balls have any shape: a manifold that is homeomorphic to a ball is a ball. -/
theorem isBall_congr {X Y : Manifold k} (e : X.Homeo Y) : X.IsBall ↔ Y.IsBall :=
  ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Balls are contractible. -/
theorem contractibleSpace_of_isBall {X : Manifold k} (h : X.IsBall) : ContractibleSpace X := by
  obtain ⟨e⟩ := h
  have := (convex_Icc (0 : Fin k → ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  exact e.toHomeomorph.contractibleSpace

/-- Two intervals on a line are no ball. -/
theorem not_isBall_twoIntervals : ¬twoIntervalsManifold.IsBall := fun h => by
  have := contractibleSpace_of_isBall h
  obtain ⟨i, j, hij, -⟩ := exists_isSum
  have : Nonempty (cubeManifold 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  exact (isEmpty_or_isEmpty_of_isSum hij).elim (not_isEmpty_of_nonempty _)
    (not_isEmpty_of_nonempty _)

/-- A line that is broken above `1 / 2`. -/
def brokenLine : Set (Fin 2 → ℝ) := {p | p 0 ∈ Icc 0 1 ∧ p 1 = max (p 0) (-1 * p 0 + 1)}

/-- The projection of the broken line to the interval. -/
def straighten (p : brokenLine) : cube 1 := ⟨fun _ => p.1 0, fun _ => p.2.1.1, fun _ => p.2.1.2⟩

/-- The inverse of the projection. -/
def bend (t : cube 1) : brokenLine :=
  ⟨![t.1 0, max (t.1 0) (-1 * t.1 0 + 1)], ⟨t.2.1 0, t.2.2 0⟩, rfl⟩

theorem isPL_straighten : IsPL straighten := by
  have h0 : Continuous fun p : brokenLine => p.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  exact isPL_of_affine (.subtype_mk (continuous_pi fun _ => h0) _)
    (AffineMap.pi fun _ => AffineMap.proj 0) fun _ => rfl

theorem isPL_bend : IsPL bend := by
  classical
  have h0 : Continuous fun t : cube 1 => t.1 0 := (continuous_apply 0).comp continuous_subtype_val
  refine isPL_pi (.subtype_mk (continuous_pi (Fin.forall_fin_two.2
    ⟨h0, h0.max ((continuous_const.mul h0).add continuous_const)⟩)) _)
    (fun _ => {line 1 0, line (-1) 1}) fun t => Fin.forall_fin_two.2 ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, line_apply]
  refine ⟨.inl (by simp [bend]), (max_choice (t.1 0) (-1 * t.1 0 + 1)).imp (fun h => ?_) fun h => h⟩
  exact h.trans (by ring)

/-- A **broken line is a ball**, although it is not convex. -/
theorem exists_isBall_not_convex : ∃ X : Manifold 1, X.IsBall ∧ ¬Convex ℝ X.carrier := by
  let e : PLHomeo brokenLine (cube 1) :=
    ⟨⟨⟨straighten, bend, fun p => Subtype.ext (funext (Fin.forall_fin_two.2 ⟨rfl, p.2.2.symm⟩)),
      fun t => Subtype.ext (funext fun i => congrArg t.1 (Subsingleton.elim 0 i))⟩,
      isPL_straighten.continuous, isPL_bend.continuous⟩, isPL_straighten, isPL_bend⟩
  refine ⟨⟨2, brokenLine, isCompact_iff_compactSpace.2 e.toHomeomorph.symm.compactSpace, fun x hx =>
    isLocallyCube_of_plHomeo (X := cubeManifold 1) e hx⟩, ⟨e⟩, fun h => ?_⟩
  have h := (h (x := ![0, 1]) ⟨⟨le_rfl, zero_le_one⟩, by simp⟩ (y := ![1, 1])
    ⟨⟨zero_le_one, le_rfl⟩, by simp⟩ one_half_pos.le one_half_pos.le (by norm_num)).2
  norm_num at h

/-! ### Gluings -/

/-- The first coordinate of a path once around the square. -/
def pathFst (t : ℝ) : ℝ := max 0 (min 1 (min (4 * t) (-4 * t + 3)))

/-- The second coordinate of a path once around the square. -/
def pathSnd (t : ℝ) : ℝ := max 0 (min 1 (min (4 * t + -1) (-4 * t + 4)))

/-- The path runs along the four edges one after the other. -/
theorem path_cases {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (t ≤ 1 / 4 ∧ pathFst t = 4 * t ∧ pathSnd t = 0) ∨
      (1 / 4 ≤ t ∧ t ≤ 1 / 2 ∧ pathFst t = 1 ∧ pathSnd t = 4 * t + -1) ∨
      (1 / 2 ≤ t ∧ t ≤ 3 / 4 ∧ pathFst t = -4 * t + 3 ∧ pathSnd t = 1) ∨
      (3 / 4 ≤ t ∧ pathFst t = 0 ∧ pathSnd t = -4 * t + 4) := by
  rcases le_total t (1 / 2) with h | h
  · rcases le_total t (1 / 4) with h' | h'
    · refine Or.inl ⟨h', ?_, ?_⟩
      · rw [pathFst, min_eq_left (b := -4 * t + 3) (by linarith), min_eq_right (by linarith),
          max_eq_right (by linarith)]
      · rw [pathSnd, min_eq_left (b := -4 * t + 4) (by linarith), min_eq_right (by linarith),
          max_eq_left (by linarith)]
    · refine Or.inr (Or.inl ⟨h', h, ?_, ?_⟩)
      · rw [pathFst, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right (by linarith)]
      · rw [pathSnd, min_eq_left (b := -4 * t + 4) (by linarith), min_eq_right (by linarith),
          max_eq_right (by linarith)]
  · rcases le_total t (3 / 4) with h' | h'
    · refine Or.inr (Or.inr (Or.inl ⟨h, h', ?_, ?_⟩))
      · rw [pathFst, min_eq_right (a := 4 * t) (by linarith), min_eq_right (by linarith),
          max_eq_right (by linarith)]
      · rw [pathSnd, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right (by linarith)]
    · refine Or.inr (Or.inr (Or.inr ⟨h', ?_, ?_⟩))
      · rw [pathFst, min_eq_right (a := 4 * t) (by linarith), min_eq_right (by linarith),
          max_eq_left (by linarith)]
      · rw [pathSnd, min_eq_right (a := 4 * t + -1) (by linarith), min_eq_right (by linarith),
          max_eq_right (by linarith)]

/-- The path around the square. -/
def path (t : ℝ) (i : Fin 2) : ℝ := if i = 0 then pathFst t else pathSnd t

theorem path_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : path t ∈ boundarySet 2 (cube 2) := by
  have h : path t ∈ cube 2 :=
    ⟨fun i => by
      fin_cases i
      exacts [le_max_left _ _, le_max_left _ _],
    fun i => by
      fin_cases i
      exacts [max_le zero_le_one (min_le_left _ _), max_le zero_le_one (min_le_left _ _)]⟩
  refine (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) h).2 ?_
  rcases path_cases h0 h1 with ⟨-, -, h⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, h, -⟩
  exacts [⟨1, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inr h⟩, ⟨0, Or.inl h⟩]

theorem isPL_path : IsPL fun x : cube 1 =>
    (⟨path (x.1 0), path_mem (x.2.1 0) (x.2.2 0)⟩ : boundarySet 2 (cube 2)) := by
  classical
  refine isPL_pi (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    (fun _ => {line 0 0, line 0 1, line 4 0, line (-4) 3, line 4 (-1), line (-4) 4}) fun x i => ?_
  · have h0 : Continuous fun x : cube 1 => x.1 0 := (continuous_apply 0).comp continuous_subtype_val
    fin_cases i
    · exact continuous_const.max (continuous_const.min ((continuous_const.mul h0).min
        ((continuous_const.mul h0).add continuous_const)))
    · exact continuous_const.max (continuous_const.min (((continuous_const.mul h0).add
        continuous_const).min ((continuous_const.mul h0).add continuous_const)))
  · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      line_apply]
    fin_cases i
    · show pathFst (x.1 0) = _ ∨ pathFst (x.1 0) = _ ∨ pathFst (x.1 0) = _ ∨ pathFst (x.1 0) = _ ∨
        pathFst (x.1 0) = _ ∨ pathFst (x.1 0) = _
      rcases path_cases (x.2.1 0) (x.2.2 0) with
        ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> simp
    · show pathSnd (x.1 0) = _ ∨ pathSnd (x.1 0) = _ ∨ pathSnd (x.1 0) = _ ∨ pathSnd (x.1 0) = _ ∨
        pathSnd (x.1 0) = _ ∨ pathSnd (x.1 0) = _
      rcases path_cases (x.2.1 0) (x.2.2 0) with
        ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> simp

/-- The path meets itself only at its ends. -/
theorem path_eq_path {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : path s = path t) : s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  have h0 : pathFst s = pathFst t := congrFun h 0
  have h1 : pathSnd s = pathSnd t := congrFun h 1
  have key : s = t ∨ s ≤ 0 ∧ 1 ≤ t ∨ 1 ≤ s ∧ t ≤ 0 := by
    rcases path_cases hs hs' with ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩ <;>
      rcases path_cases ht ht' with ⟨d, e, f⟩ | ⟨d, d', e, f⟩ | ⟨d, d', e, f⟩ | ⟨d, e, f⟩ <;>
      rw [b, e] at h0 <;> rw [c, f] at h1 <;>
      first
        | exact Or.inl (by linarith)
        | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
        | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  exact key.imp_right (Or.imp (fun h => ⟨h.1.antisymm hs, ht'.antisymm h.2⟩)
    fun h => ⟨hs'.antisymm h.1, h.2.antisymm ht⟩)

/-- The path passes through every point of the boundary of the square. -/
theorem exists_path_eq {y : Fin 2 → ℝ} (hy : y ∈ boundarySet 2 (cube 2)) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ path t = y := by
  have hy' := boundarySet_subset _ hy
  have h0 : 0 ≤ y 0 := hy'.1 0
  have h1 : 0 ≤ y 1 := hy'.1 1
  have h0' : y 0 ≤ 1 := hy'.2 0
  have h1' : y 1 ≤ 1 := hy'.2 1
  have key {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : pathFst t = y 0 ∧ pathSnd t = y 1) :
      ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ path t = y := ⟨t, ht, ht', funext (Fin.forall_fin_two.2 h)⟩
  rcases Fin.exists_fin_two.1 ((mem_boundarySet_Icc_iff (fun _ => zero_lt_one) hy').1 hy) with
    (h | h) | (h | h)
  · refine key (t := (4 - y 1) / 4) (by linarith) (by linarith) ?_
    rcases path_cases (t := (4 - y 1) / 4) (by linarith) (by linarith) with
      ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩ <;> constructor <;> linarith
  · refine key (t := (y 1 + 1) / 4) (by linarith) (by linarith) ?_
    rcases path_cases (t := (y 1 + 1) / 4) (by linarith) (by linarith) with
      ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩ <;> constructor <;> linarith
  · refine key (t := y 0 / 4) (by linarith) (by linarith) ?_
    rcases path_cases (t := y 0 / 4) (by linarith) (by linarith) with
      ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩ <;> constructor <;> linarith
  · refine key (t := (3 - y 0) / 4) (by linarith) (by linarith) ?_
    rcases path_cases (t := (3 - y 0) / 4) (by linarith) (by linarith) with
      ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩ <;> constructor <;> linarith

/-- The initial point of the interval. -/
def start : boundarySet 1 (cube 1) := ⟨fun _ => 0, (mem_boundarySet_Icc_iff
  (fun _ => zero_lt_one) ⟨fun _ => le_rfl, fun _ => zero_le_one⟩).2 ⟨0, Or.inl rfl⟩⟩

/-- The end point of the interval. -/
def finish : boundarySet 1 (cube 1) := ⟨fun _ => 1, (mem_boundarySet_Icc_iff
  (fun _ => zero_lt_one) ⟨fun _ => zero_le_one, fun _ => le_rfl⟩).2 ⟨0, Or.inr rfl⟩⟩

/-- Gluing the ends of the interval gives the boundary of the square. -/
def closeUp : Gluing (cubeManifold 1) (cubeManifold 2).boundary where
  seam := cubeManifold 0
  fst _ := start
  snd _ := finish
  isPL_fst := isPL_of_affine continuous_const (AffineMap.const ℝ _ _) fun _ => rfl
  isPL_snd := isPL_of_affine continuous_const (AffineMap.const ℝ _ _) fun _ => rfl
  fst_injective _ _ _ := Subtype.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  snd_injective _ _ _ := Subtype.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    exact one_ne_zero (congrFun (congrArg Subtype.val h) (0 : Fin 1))
  proj x := ⟨path (x.1 0), path_mem (x.2.1 0) (x.2.2 0)⟩
  isPL_proj := isPL_path
  proj_surjective y := by
    obtain ⟨t, ht, ht', h⟩ := exists_path_eq y.2
    exact ⟨⟨fun _ => t, fun _ => ht, fun _ => ht'⟩, Subtype.ext h⟩
  proj_eq_iff x y := by
    have hp : path 0 = path 1 := funext (Fin.forall_fin_two.2
      ⟨by norm_num [path, pathFst], by norm_num [path, pathSnd]⟩)
    constructor
    · intro h
      rcases path_eq_path (x.2.1 0) (x.2.2 0) (y.2.1 0) (y.2.2 0) (congrArg Subtype.val h) with
        h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (Subtype.ext (funext (Fin.forall_fin_one.2 h)))
      · exact Or.inr ⟨⟨0, le_rfl, fun _ => zero_le_one⟩, Or.inl
          ⟨Subtype.ext (funext (Fin.forall_fin_one.2 h)),
            Subtype.ext (funext (Fin.forall_fin_one.2 h'))⟩⟩
      · exact Or.inr ⟨⟨0, le_rfl, fun _ => zero_le_one⟩, Or.inr
          ⟨Subtype.ext (funext (Fin.forall_fin_one.2 h)),
            Subtype.ext (funext (Fin.forall_fin_one.2 h'))⟩⟩
    · rintro (rfl | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      exacts [rfl, Subtype.ext hp, Subtype.ext hp.symm]

/-- The inner ends of the two intervals are boundary points. -/
theorem mem_boundarySet_twoIntervals : (1 : Fin 1 → ℝ) ∈ boundarySet 1 twoIntervals ∧
    (2 : Fin 1 → ℝ) ∈ boundarySet 1 twoIntervals := by
  have h1 : (1 : Fin 1 → ℝ) ∈ Icc (0 : Fin 1 → ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 : (2 : Fin 1 → ℝ) ∈ Icc (2 : Fin 1 → ℝ) 3 := ⟨le_rfl, fun _ => by norm_num⟩
  constructor
  · exact (mem_boundarySet_iff_of_germ subset_union_left subset_rfl (.refl _)
      (⟨1, h1⟩ : Icc (0 : Fin 1 → ℝ) 1) (left_mem_nhdsWithin h1) self_mem_nhdsWithin).2
        ((mem_boundarySet_Icc_iff (fun _ => zero_lt_one) h1).2 ⟨0, Or.inr rfl⟩)
  · exact (mem_boundarySet_iff_of_germ subset_union_right subset_rfl (.refl _)
      (⟨2, h2⟩ : Icc (2 : Fin 1 → ℝ) 3) (right_mem_nhdsWithin h2) self_mem_nhdsWithin).2
        ((mem_boundarySet_Icc_iff (fun _ => by norm_num) h2).2 ⟨0, Or.inl rfl⟩)

/-- The map that joins the two intervals. -/
def join (t : ℝ) : ℝ := 2⁻¹ * (min t 1 + max t 2 + -2)

theorem join_cases {x : Fin 1 → ℝ} (hx : x ∈ twoIntervals) :
    (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ join (x 0) = 2⁻¹ * x 0) ∨
      (2 ≤ x 0 ∧ x 0 ≤ 3 ∧ join (x 0) = 2⁻¹ * (x 0 + -1)) := by
  rcases hx with h | h
  · have h0 : 0 ≤ x 0 := h.1 0
    have h1 : x 0 ≤ 1 := h.2 0
    refine Or.inl ⟨h0, h1, ?_⟩
    rw [join, min_eq_left h1, max_eq_right (by linarith)]
    ring
  · have h0 : 2 ≤ x 0 := h.1 0
    have h1 : x 0 ≤ 3 := h.2 0
    refine Or.inr ⟨h0, h1, ?_⟩
    rw [join, min_eq_right (by linarith), max_eq_left h0]
    ring

theorem join_mem {x : Fin 1 → ℝ} (hx : x ∈ twoIntervals) :
    (fun _ : Fin 1 => join (x 0)) ∈ cube 1 := by
  have h : 0 ≤ join (x 0) ∧ join (x 0) ≤ 1 := by
    rcases join_cases hx with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [c] <;> constructor <;> linarith
  exact ⟨fun _ => h.1, fun _ => h.2⟩

theorem isPL_join :
    IsPL fun x : twoIntervals => (⟨fun _ => join (x.1 0), join_mem x.2⟩ : cube 1) := by
  classical
  have h0 : Continuous fun x : twoIntervals => x.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  refine isPL_pi (Continuous.subtype_mk (continuous_pi fun _ => continuous_const.mul
    (((h0.min continuous_const).add (h0.max continuous_const)).add continuous_const)) _)
    (fun _ => {line 2⁻¹ 0, line 2⁻¹ (-2⁻¹)}) fun x i => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, line_apply]
  rcases join_cases x.2 with ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact Or.inl (h.trans (by ring))
  · exact Or.inr (h.trans (by ring))

/-- Gluing two intervals at their inner ends gives an interval. -/
def joinIntervals : Gluing twoIntervalsManifold (cubeManifold 1) where
  seam := cubeManifold 0
  fst _ := ⟨1, mem_boundarySet_twoIntervals.1⟩
  snd _ := ⟨2, mem_boundarySet_twoIntervals.2⟩
  isPL_fst := isPL_of_affine continuous_const (AffineMap.const ℝ _ _) fun _ => rfl
  isPL_snd := isPL_of_affine continuous_const (AffineMap.const ℝ _ _) fun _ => rfl
  fst_injective _ _ _ := Subtype.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  snd_injective _ _ _ := Subtype.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    exact (by norm_num : (2 : ℝ) ≠ 1) (congrFun (congrArg Subtype.val h) (0 : Fin 1))
  proj x := ⟨fun _ => join (x.1 0), join_mem x.2⟩
  isPL_proj := isPL_join
  proj_surjective y := by
    have h0 : 0 ≤ y.1 0 := y.2.1 0
    have h1 : y.1 0 ≤ 1 := y.2.2 0
    rcases le_total (y.1 0) 2⁻¹ with h | h
    · have hx : (fun _ : Fin 1 => 2 * y.1 0) ∈ twoIntervals :=
        Or.inl ⟨fun _ => by show 0 ≤ 2 * y.1 0; linarith, fun _ => by show 2 * y.1 0 ≤ 1; linarith⟩
      refine ⟨⟨_, hx⟩, Subtype.ext (funext (Fin.forall_fin_one.2 ?_))⟩
      rcases join_cases hx with ⟨-, -, h'⟩ | ⟨h', -, -⟩
      · exact h'.trans (by ring)
      · linarith
    · have hx : (fun _ : Fin 1 => 2 * y.1 0 + 1) ∈ twoIntervals :=
        Or.inr ⟨fun _ => by show 2 ≤ 2 * y.1 0 + 1; linarith,
          fun _ => by show 2 * y.1 0 + 1 ≤ 3; linarith⟩
      refine ⟨⟨_, hx⟩, Subtype.ext (funext (Fin.forall_fin_one.2 ?_))⟩
      rcases join_cases hx with ⟨-, h', -⟩ | ⟨-, -, h'⟩
      · linarith
      · exact h'.trans (by ring)
  proj_eq_iff x y := by
    have hj : join 1 = join 2 := by norm_num [join]
    constructor
    · intro h
      have h' : join (x.1 0) = join (y.1 0) := congrFun (congrArg Subtype.val h) 0
      rcases join_cases x.2 with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
        rcases join_cases y.2 with ⟨d, e, f⟩ | ⟨d, e, f⟩ <;> rw [c, f] at h'
      · exact Or.inl (Subtype.ext (funext (Fin.forall_fin_one.2 (by linarith))))
      · exact Or.inr ⟨⟨0, le_rfl, fun _ => zero_le_one⟩, Or.inl
          ⟨Subtype.ext (funext (Fin.forall_fin_one.2 (by show x.1 0 = 1; linarith))),
            Subtype.ext (funext (Fin.forall_fin_one.2 (by show y.1 0 = 2; linarith)))⟩⟩
      · exact Or.inr ⟨⟨0, le_rfl, fun _ => zero_le_one⟩, Or.inr
          ⟨Subtype.ext (funext (Fin.forall_fin_one.2 (by show x.1 0 = 2; linarith))),
            Subtype.ext (funext (Fin.forall_fin_one.2 (by show y.1 0 = 1; linarith)))⟩⟩
      · exact Or.inl (Subtype.ext (funext (Fin.forall_fin_one.2 (by linarith))))
    · rintro (rfl | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      exacts [rfl, Subtype.ext (funext fun _ => hj), Subtype.ext (funext fun _ => hj.symm)]

/-- A gluing along a non-empty seam identifies different points. -/
theorem not_injective_proj {X W : Manifold (k + 1)} (g : Gluing X W) [h : Nonempty g.seam] :
    ¬Function.Injective g.proj := by
  obtain ⟨p⟩ := h
  intro hinj
  have h := hinj ((g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩))
  exact Set.disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨p, (X.incl_injective h).symm⟩

/-- A gluing identifies only boundary points. -/
theorem mem_range_incl_of_proj_eq {X W : Manifold (k + 1)} (g : Gluing X W) {x y : X}
    (h : g.proj x = g.proj y) (hxy : x ≠ y) : x ∈ range X.incl := by
  rcases (g.proj_eq_iff x y).1 h with h | ⟨p, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
  exacts [(hxy h).elim, mem_range_self _, mem_range_self _]

/-- A gluing identifies at most two points at a time. -/
theorem eq_or_eq_of_proj_eq {X W : Manifold (k + 1)} (g : Gluing X W) {x y z : X}
    (hxy : g.proj x = g.proj y) (hxz : g.proj x = g.proj z) : x = y ∨ x = z ∨ y = z := by
  have hd {p q : g.seam} : X.incl (g.fst p) ≠ X.incl (g.snd q) := fun h =>
    Set.disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨q, (X.incl_injective h).symm⟩
  rcases (g.proj_eq_iff x y).1 hxy with h | ⟨p, hp⟩
  · exact Or.inl h
  rcases (g.proj_eq_iff x z).1 hxz with h | ⟨q, hq⟩
  · exact Or.inr (Or.inl h)
  rcases hp with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;> rcases hq with ⟨hx', rfl⟩ | ⟨hx', rfl⟩
  · rw [g.fst_injective (X.incl_injective (hx.symm.trans hx'))]
    exact Or.inr (Or.inr rfl)
  · exact (hd (hx.symm.trans hx')).elim
  · exact (hd (hx'.symm.trans hx)).elim
  · rw [g.snd_injective (X.incl_injective (hx.symm.trans hx'))]
    exact Or.inr (Or.inr rfl)

/-- **Nothing is folded**: the identification map of a gluing is locally injective. -/
theorem isLocallyInjective_proj {X W : Manifold (k + 1)} (g : Gluing X W) :
    IsLocallyInjective g.proj := by
  have hc {f : g.seam → X.boundary} (hf : IsPL f) : IsOpen (range (X.incl ∘ f))ᶜ :=
    (isCompact_range (X.isPL_incl.comp hf).continuous).isClosed.isOpen_compl
  intro x
  by_cases hx : x ∈ range (X.incl ∘ g.fst)
  · refine ⟨_, hc g.isPL_snd, fun ⟨q, hq⟩ => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨p, rfl⟩ := hx
      exact Set.disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨q, X.incl_injective hq⟩
    · rcases (g.proj_eq_iff a b).1 hab with h | ⟨p, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
      exacts [h, (hb ⟨p, rfl⟩).elim, (ha ⟨p, rfl⟩).elim]
  · refine ⟨_, hc g.isPL_fst, hx, fun a ha b hb hab => ?_⟩
    rcases (g.proj_eq_iff a b).1 hab with h | ⟨p, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
    exacts [h, (ha ⟨p, rfl⟩).elim, (hb ⟨p, rfl⟩).elim]

/-- A manifold without boundary is not glued. -/
theorem isEmpty_seam {X W : Manifold (k + 1)} (g : Gluing X W) [h : IsEmpty X.boundary] :
    IsEmpty g.seam :=
  ⟨fun p => h.false (g.fst p)⟩

/-- **Where nothing is glued nothing changes:** a gluing along an empty seam is a piecewise-linear
homeomorphism. -/
theorem exists_homeo_eq_proj {X W : Manifold (k + 1)} (g : Gluing X W) [IsEmpty g.seam] :
    ∃ e : X.Homeo W, ⇑e = g.proj := by
  have h := PLTopology.exists_plHomeo_range g.isPL_proj fun x y h =>
    ((g.proj_eq_iff x y).1 h).resolve_right fun ⟨p, _⟩ => isEmptyElim p
  rw [g.proj_surjective.range_eq, image_univ, Subtype.range_coe] at h
  exact h.imp fun e he => funext fun x => Subtype.ext (he x)

/-- **Ends are glued in pairs:** a gluing of curves along a seam of `n` points uses `2 n` of the
boundary points. -/
theorem two_mul_card_seam_le {X W : Manifold 1} (g : Gluing X W) :
    2 * Nat.card g.seam ≤ Nat.card X.boundary := by
  have := finite_zero g.seam
  have := finite_zero X.boundary
  rw [two_mul, ← Nat.card_sum]
  exact Nat.card_le_card_of_injective (Sum.elim g.fst g.snd) (g.fst_injective.sumElim
    g.snd_injective fun p q h => Set.disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨q, h.symm⟩)

/-! ### Gluing decompositions -/

/-- In dimension `0` the gluing decompositions are bijections. -/
theorem bijective_proj_zero : ∀ {X W : Manifold 0} (h : GluingSequence X W),
    Function.Bijective h.proj
  | _, _, .homeo e => EquivLike.bijective e

/-- In dimension `0` two manifolds have a gluing decomposition if they have equally many points. -/
theorem nonempty_gluingSequence_zero (X W : Manifold 0) :
    Nonempty (GluingSequence X W) ↔ Nonempty (X ≃ W) := by
  refine ⟨fun ⟨h⟩ => ⟨Equiv.ofBijective h.proj (bijective_proj_zero h)⟩, fun ⟨e⟩ => ⟨.homeo ?_⟩⟩
  have hX := (isTopologicalManifold X).discreteTopology
  have hW := (isTopologicalManifold W).discreteTopology
  have key {X Y : Manifold 0} [DiscreteTopology X] (f : X → Y) : IsPL f :=
    isPL_iff.2 ⟨continuous_of_discreteTopology, fun x =>
      PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.const ℝ _ (f x).1) (by
        rw [nhds_discrete]
        rfl)⟩
  exact ⟨⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩, key _, key _⟩

/-- Starting at a manifold without boundary nothing is identified. -/
theorem bijective_proj : ∀ {k : ℕ} {X W : Manifold (k + 1)} (h : GluingSequence X W),
    IsEmpty X.boundary → Function.Bijective h.proj
  | _, _, _, .homeo e, _ => EquivLike.bijective e
  | k, X, _, .glue (Z := Z) g h, hX => by
    have hg : Function.Bijective g.proj := ⟨fun x y hxy => by
      rcases (g.proj_eq_iff x y).1 hxy with h | ⟨p, -⟩
      exacts [h, (hX.false (g.fst p)).elim], g.proj_surjective⟩
    let e : X ≃ₜ Z := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective g.proj hg) g.isPL_proj.continuous
    refine (bijective_proj h ⟨fun z => ?_⟩).comp hg
    have hz := Manifold.mem_range_incl_iff.1 (mem_range_self z)
    rw [← TopManifold.image_boundary e] at hz
    obtain ⟨x, hx, -⟩ := hz
    obtain ⟨x', -⟩ := Manifold.mem_range_incl_iff.2 hx
    exact hX.false x'

/-- The boundary of the square has a gluing decomposition that starts at an interval. -/
theorem exists_not_injective_gluingSequence :
    ∃ h : GluingSequence (cubeManifold 1) (cubeManifold 2).boundary, ¬Function.Injective h.proj :=
  ⟨.glue closeUp (.homeo (.refl _)), fun h => not_injective_proj closeUp
    (h := ⟨⟨0, le_rfl, fun _ => zero_le_one⟩⟩) h⟩

/-- The affine functions that are `1` at the centre of the cube and vanish on a face. -/
def face (i : Fin 3) (a : ℝ) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
  a • AffineMap.proj i + AffineMap.const ℝ _ (1 - 2⁻¹ * a)

theorem face_apply (i : Fin 3) (a : ℝ) (x : Fin 3 → ℝ) : face i a x = a * x i + (1 - 2⁻¹ * a) := rfl

open scoped Classical in
/-- The functions that define the faces of the cube. -/
def faces : Finset ((Fin 3 → ℝ) →ᵃ[ℝ] ℝ) :=
  Finset.univ.image (face · 2) ∪ Finset.univ.image (face · (-2))

theorem forall_mem_faces {p : ((Fin 3 → ℝ) →ᵃ[ℝ] ℝ) → Prop} :
    (∀ l ∈ faces, p l) ↔ ∀ i, p (face i 2) ∧ p (face i (-2)) := by
  simp [faces, or_imp, forall_and]

/-- The faces of the cube. -/
theorem isFacetSystem_cube : IsFacetSystem (cube 3) (fun _ => 2⁻¹) faces := by
  have hspan : affineSpan ℝ (cube 3) = ⊤ := by
    refine (convex_Icc _ _).interior_nonempty_iff_affineSpan_eq_top.1 ⟨fun _ => 2⁻¹, ?_⟩
    rw [interior_Icc_pi]
    exact fun i => ⟨by norm_num, by norm_num⟩
  have hup (i j : Fin 3) (t : ℝ) :
      Function.update (fun _ => (2⁻¹ : ℝ)) i t j = if j = i then t else 2⁻¹ :=
    Function.update_apply _ _ _ _
  refine ⟨forall_mem_faces.2 fun i => ?_, fun x => ?_, forall_mem_faces.2 fun i =>
    ⟨⟨Function.update (fun _ => 2⁻¹) i (-1), hspan ▸ trivial, ?_, forall_mem_faces.2 fun j => ?_⟩,
      ⟨Function.update (fun _ => 2⁻¹) i 2, hspan ▸ trivial, ?_, forall_mem_faces.2 fun j => ?_⟩⟩⟩
  · simp only [face_apply]
    norm_num
  · rw [forall_mem_faces, hspan]
    simp only [face_apply]
    refine ⟨fun h => ⟨trivial, fun i => ?_⟩, fun ⟨_, h⟩ => ⟨fun i => ?_, fun i => ?_⟩⟩
    · have h0 : 0 ≤ x i := h.1 i
      have h1 : x i ≤ 1 := h.2 i
      constructor <;> linarith
    · show 0 ≤ x i
      linarith [(h i).1]
    · show x i ≤ 1
      linarith [(h i).2]
  · simp only [face_apply, hup]
    norm_num
  · simp only [face_apply, hup]
    split_ifs with h
    · subst h
      norm_num
    · norm_num
  · simp only [face_apply, hup]
    norm_num
  · simp only [face_apply, hup]
    split_ifs with h
    · subst h
      norm_num
    · norm_num

/-- **Three points are identified**: the boundary of the cube is glued from its faces, and three of
them meet in each vertex. -/
theorem exists_proj_eq_proj_eq : ∃ (Z : Manifold 2)
    (h : GluingSequence Z (cubeManifold 3).boundary) (x y z : Z),
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ h.proj x = h.proj y ∧ h.proj x = h.proj z := by
  let P : Polytope 3 3 := ⟨cube 3, isPolytope_cube 3, ⟨0, ⟨le_rfl, zero_le_one⟩⟩,
    finrank_vectorSpan_cube 3⟩
  obtain ⟨Z, i, h, hi, hp⟩ := P.isDecomposition_facets isFacetSystem_cube
    ⟨fun _ => by norm_num, fun _ => by norm_num⟩
  have hl (j : Fin 3) : face j 2 ∈ faces := by simp [faces]
  have h0 (j : Fin 3) : (0 : Fin 3 → ℝ) ∈ {x ∈ cube 3 | face j 2 x = 0} :=
    ⟨⟨le_rfl, zero_le_one⟩, by simp [face_apply]⟩
  let q (j : Fin 3) : Z := i ⟨face j 2, hl j⟩ ⟨0, h0 j⟩
  have hq {j j' : Fin 3} (hj : j ≠ j') : q j ≠ q j' := fun h => by
    have h1 := congrArg Sigma.fst (hi.bijective.1 (a₁ := ⟨_, _⟩) (a₂ := ⟨_, _⟩) h)
    have h2 := DFunLike.congr_fun (congrArg Subtype.val h1) (Pi.single j 1)
    simp [face_apply, hj.symm] at h2
  have hpq (j : Fin 3) : h.proj (q 0) = h.proj (q j) :=
    (hp ⟨_, hl 0⟩ ⟨0, h0 0⟩).trans (hp ⟨_, hl j⟩ ⟨0, h0 j⟩).symm
  exact ⟨Z, h, q 0, q 1, q 2, hq (by decide), hq (by decide), hq (by decide), hpq 1, hpq 2⟩

end PLBlob.PLManifoldSanity

end
