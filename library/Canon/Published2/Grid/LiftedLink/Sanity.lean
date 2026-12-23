import Canon.Grid.Link
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Links2.CyclicPolygon
import Canon.Published2.Grid.LiftedLink
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for the lifted link of a grid diagram

* The lifted link is a polygonal link, with one component for each component of the grid diagram.
* Seen from above it is the picture in the grid, and the vertical segments pass over the horizontal
  ones.
* The links in grid position that define the link presented by a grid diagram have the same picture.
-/

namespace Published2.GridLink.Sanity

open Links.CyclicPolygon

variable {n : ℕ} (G : Grid.Diagram n)

/-- How the edges follow each other: up over the `X` of a column, along the column to its `O`, down,
and along the row to the `X` of the next column. -/
def succ : Equiv.Perm (Fin 4 × Fin n) :=
  Equiv.Perm.prodExtendRight 0 G.next * Equiv.prodCongr (finRotate 4) (Equiv.refl _)

/-- The middle of the column or of the row `i`. -/
noncomputable def mid (i : Fin n) : ℝ := (i : ℕ) + 1 / 2

theorem mid_injective : Function.Injective (mid (n := n)) := fun _ _ h =>
  Fin.ext (Nat.cast_injective (add_right_cancel h))

/-- The vertex at which an edge starts. -/
noncomputable def vertex (e : Fin 4 × Fin n) : EuclideanSpace ℝ (Fin 3) :=
  !₂[mid e.2, mid (![G.X, G.X, G.O, G.O] e.1 e.2), ![0, 1, 1, 0] e.1]

theorem succ_zero (i : Fin n) : succ G (0, i) = (1, i) := rfl

theorem succ_one (i : Fin n) : succ G (1, i) = (2, i) := rfl

theorem succ_two (i : Fin n) : succ G (2, i) = (3, i) := rfl

theorem succ_three (i : Fin n) : succ G (3, i) = (0, G.next i) := rfl

theorem path_zero (i : Fin n) (t : ℝ) : path (succ G) (vertex G) ((0, i), t) =
    !₂[mid i, mid (G.X i), t] := by
  rw [path, succ_zero]
  ext k
  fin_cases k <;> simp [vertex, AffineMap.lineMap_apply]

theorem path_one (i : Fin n) (t : ℝ) : path (succ G) (vertex G) ((1, i), t) =
    !₂[mid i, AffineMap.lineMap (mid (G.X i)) (mid (G.O i)) t, 1] := by
  rw [path, succ_one]
  ext k
  fin_cases k <;> simp [vertex, AffineMap.lineMap_apply]

theorem path_two (i : Fin n) (t : ℝ) : path (succ G) (vertex G) ((2, i), t) =
    !₂[mid i, mid (G.O i), 1 - t] := by
  rw [path, succ_two]
  ext k
  fin_cases k <;> simp [vertex, AffineMap.lineMap_apply, sub_eq_neg_add]

theorem path_three (i : Fin n) (t : ℝ) : path (succ G) (vertex G) ((3, i), t) =
    !₂[AffineMap.lineMap (mid i) (mid (G.next i)) t, mid (G.O i), 0] := by
  rw [path, succ_three]
  ext k
  fin_cases k <;> simp [vertex, AffineMap.lineMap_apply, G.next_apply]

theorem lineMap_inj {i j : Fin n} (hij : i ≠ j) {t u : ℝ}
    (h : AffineMap.lineMap (mid i) (mid j) t = AffineMap.lineMap (mid i) (mid j) u) : t = u :=
  AffineMap.lineMap_injective ℝ (mid_injective.ne hij) h

theorem lineMap_ne {i j : Fin n} (hij : i ≠ j) {t : ℝ} (ht : t < 1) :
    AffineMap.lineMap (mid i) (mid j) t ≠ mid j := fun h =>
  ht.ne (lineMap_inj hij (h.trans (by rw [AffineMap.lineMap_apply_one])))

/-- The edges of the lifted link meet in their ends only. -/
theorem injOn_path : Set.InjOn (path (succ G) (vertex G)) (Set.univ ×ˢ Set.Ico 0 1) := by
  have h01 {i j : Fin n} {t u : ℝ} (ht : t ∈ Set.Ico 0 1) :
      path (succ G) (vertex G) ((0, i), t) ≠ path (succ G) (vertex G) ((1, j), u) := fun h => by
    rw [path_zero, path_one] at h
    exact ht.2.ne (congr($h 2))
  have h02 {i j : Fin n} {t u : ℝ} :
      path (succ G) (vertex G) ((0, i), t) ≠ path (succ G) (vertex G) ((2, j), u) := fun h => by
    rw [path_zero, path_two] at h
    obtain rfl := mid_injective congr($h 0)
    exact G.O_ne_X i (mid_injective congr($h 1)).symm
  have h03 {i j : Fin n} {t u : ℝ} (hu : u ∈ Set.Ico 0 1) :
      path (succ G) (vertex G) ((0, i), t) ≠ path (succ G) (vertex G) ((3, j), u) := fun h => by
    rw [path_zero, path_three] at h
    have h1 : i = G.next j := by
      rw [G.next_apply, ← mid_injective congr($h 1), Equiv.symm_apply_apply]
    exact lineMap_ne (G.next_ne j).symm hu.2 (h1 ▸ congr($h 0)).symm
  have h12 {i j : Fin n} {t u : ℝ} (ht : t ∈ Set.Ico 0 1) :
      path (succ G) (vertex G) ((1, i), t) ≠ path (succ G) (vertex G) ((2, j), u) := fun h => by
    rw [path_one, path_two] at h
    obtain rfl := mid_injective congr($h 0)
    exact lineMap_ne (G.O_ne_X i).symm ht.2 congr($h 1)
  have h13 {i j : Fin n} {t u : ℝ} :
      path (succ G) (vertex G) ((1, i), t) ≠ path (succ G) (vertex G) ((3, j), u) := fun h => by
    rw [path_one, path_three] at h
    exact one_ne_zero (congr($h 2))
  have h23 {i j : Fin n} {t u : ℝ} (ht : t ∈ Set.Ico 0 1) :
      path (succ G) (vertex G) ((2, i), t) ≠ path (succ G) (vertex G) ((3, j), u) := fun h => by
    rw [path_two, path_three] at h
    exact (sub_pos.mpr ht.2).ne' (congr($h 2))
  rintro ⟨⟨k, i⟩, t⟩ ⟨-, ht⟩ ⟨⟨l, j⟩, u⟩ ⟨-, hu⟩ h
  match k, l with
  | 0, 0 =>
    rw [path_zero, path_zero] at h
    obtain rfl := mid_injective congr($h 0)
    exact Prod.ext rfl (congr($h 2))
  | 1, 1 =>
    rw [path_one, path_one] at h
    obtain rfl := mid_injective congr($h 0)
    exact Prod.ext rfl (lineMap_inj (G.O_ne_X i).symm congr($h 1))
  | 2, 2 =>
    rw [path_two, path_two] at h
    obtain rfl := mid_injective congr($h 0)
    exact Prod.ext rfl (sub_right_injective congr($h 2))
  | 3, 3 =>
    rw [path_three, path_three] at h
    obtain rfl := G.O.injective (mid_injective congr($h 1))
    exact Prod.ext rfl (lineMap_inj (G.next_ne i).symm congr($h 0))
  | 0, 1 => exact (h01 ht h).elim
  | 0, 2 => exact (h02 h).elim
  | 0, 3 => exact (h03 hu h).elim
  | 1, 0 => exact (h01 hu h.symm).elim
  | 1, 2 => exact (h12 ht h).elim
  | 1, 3 => exact (h13 h).elim
  | 2, 0 => exact (h02 h.symm).elim
  | 2, 1 => exact (h12 hu h.symm).elim
  | 2, 3 => exact (h23 ht h).elim
  | 3, 0 => exact (h03 ht h.symm).elim
  | 3, 1 => exact (h13 h.symm).elim
  | 3, 2 => exact (h23 hu h.symm).elim

/-- The edges make up the lifted link. -/
theorem liftedLink_eq : liftedLink G = path (succ G) (vertex G) '' (Set.univ ×ˢ Set.Ico 0 1) := by
  rw [image_path]
  refine Set.Subset.antisymm (Set.iUnion_subset fun k => ?_) (Set.iUnion_subset fun ⟨l, k⟩ => ?_)
  · refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_
    · refine (subset_of_eq ?_).trans (Set.subset_iUnion _ (3, G.O.symm k))
      simp [succ_three, vertex, G.next_apply, mid]
    · refine (subset_of_eq ?_).trans (Set.subset_iUnion _ (1, k))
      simp [succ_one, vertex, mid]
    · refine (subset_of_eq ?_).trans (Set.subset_iUnion _ (2, k))
      rw [segment_symm]
      simp [succ_two, vertex, mid]
    · refine (subset_of_eq ?_).trans (Set.subset_iUnion _ (0, k))
      simp [succ_zero, vertex, mid]
  · intro x hx
    match l with
    | 0 => exact Set.mem_iUnion.mpr ⟨k, .inr (by simpa [succ_zero, vertex, mid] using hx)⟩
    | 1 =>
      exact Set.mem_iUnion.mpr ⟨k, .inl (.inl (.inr (by simpa [succ_one, vertex, mid] using hx)))⟩
    | 2 =>
      rw [segment_symm] at hx
      exact Set.mem_iUnion.mpr ⟨k, .inl (.inr (by simpa [succ_two, vertex, mid] using hx))⟩
    | 3 => exact Set.mem_iUnion.mpr ⟨G.O k, .inl (.inl (.inl (by
        simpa [succ_three, vertex, G.next_apply, mid] using hx)))⟩

/-- The cycles of the edges are the components of the grid diagram. -/
theorem sameCycle_iff {i : Fin n} {e : Fin 4 × Fin n} :
    (succ G).SameCycle (0, i) e ↔ G.comp e.2 = G.comp i := by
  have hcol (e) (k) (j : Fin n) : (succ G).SameCycle e (k, j) ↔ (succ G).SameCycle e (0, j) := by
    match k with
    | 0 => rfl
    | 1 => rw [← succ_zero G, Equiv.Perm.sameCycle_apply_right]
    | 2 => rw [← succ_one G, ← succ_zero G, Equiv.Perm.sameCycle_apply_right,
        Equiv.Perm.sameCycle_apply_right]
    | 3 => rw [← succ_two G, ← succ_one G, ← succ_zero G, Equiv.Perm.sameCycle_apply_right,
        Equiv.Perm.sameCycle_apply_right, Equiv.Perm.sameCycle_apply_right]
  have hnext (e) (j : Fin n) :
      (succ G).SameCycle e (0, G.next j) ↔ (succ G).SameCycle e (0, j) := by
    rw [← succ_three, Equiv.Perm.sameCycle_apply_right, hcol]
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
      obtain ⟨k, j⟩ := (succ G ^ m) (0, i)
      match k with
      | 0 | 1 | 2 => rfl
      | 3 => exact G.comp_next j
  · intro h
    obtain ⟨k, j⟩ := e
    rw [hcol]
    obtain ⟨m, rfl⟩ := (G.comp_eq_comp_iff.mp h.symm).exists_nat_pow_eq
    clear h
    induction m with
    | zero => exact .refl _ _
    | succ m ih => rwa [pow_succ', Equiv.Perm.mul_apply, hnext]

/-- **The lifted link is a polygonal link, with one component for each component of the grid
diagram.** -/
theorem isPolygonalLink : Knot.IsPolygonalLink (liftedLink G) (Fintype.card G.Component) := by
  choose u hu using G.comp_surjective
  have hinj := injOn_path G
  let c : Fin (Fintype.card G.Component) ≃ G.Component := (Fintype.equivFin _).symm
  refine ⟨fun k => path (succ G) (vertex G) ''
    ({e | (succ G).SameCycle (0, u (c k)) e} ×ˢ Set.Ico 0 1), fun k => ?_, fun k l hkl => ?_, ?_⟩
  · exact isPolygonal_cycle _ (hinj.mono (Set.prod_mono_left (Set.subset_univ _)))
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    obtain rfl := hinj ⟨trivial, hq.2⟩ ⟨trivial, hp.2⟩ h
    refine hkl (c.injective ?_)
    rw [← hu (c k), ← hu (c l), ← (sameCycle_iff G).mp hp.1, ← (sameCycle_iff G).mp hq.1]
  · rw [liftedLink_eq, ← Set.image_iUnion, ← Set.iUnion_prod_const]
    congr
    refine (Set.eq_univ_of_forall fun e => Set.mem_iUnion.mpr ⟨c.symm (G.comp e.2), ?_⟩).symm
    refine (sameCycle_iff G).mpr ?_
    rw [hu, Equiv.apply_symm_apply]

/-- The vertical segment of the column `i` in the plane. -/
def verticalSegment (i : Fin n) : Set (ℝ × ℝ) := {mid i} ×ˢ Set.uIcc (mid (G.X i)) (mid (G.O i))

/-- The horizontal segment in the plane that leaves the `O` of the column `i`. -/
def horizontalSegment (i : Fin n) : Set (ℝ × ℝ) :=
  Set.uIcc (mid i) (mid (G.next i)) ×ˢ {mid (G.O i)}

theorem mem_uIcc {a b x : ℝ} :
    x ∈ Set.uIcc a b ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a b t = x := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap, Set.mem_image]

theorem mem_liftedLink {x : EuclideanSpace ℝ (Fin 3)} : x ∈ liftedLink G ↔
    ∃ e, ∃ t ∈ Set.Icc (0 : ℝ) 1, path (succ G) (vertex G) (e, t) = x := by
  rw [liftedLink_eq, image_path, Set.mem_iUnion]
  simp only [segment_eq_image_lineMap, Set.mem_image]
  rfl

/-- Seen from above, the lifted link is the picture in the grid. -/
theorem image_liftedLink : (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) '' liftedLink G =
    ⋃ i, verticalSegment G i ∪ horizontalSegment G i := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => Set.union_subset ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨k, i⟩, t, ht, rfl⟩ := (mem_liftedLink G).mp hx
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    match k with
    | 0 => exact .inl (by rw [path_zero]; exact ⟨rfl, Set.left_mem_uIcc⟩)
    | 1 => exact .inl (by rw [path_one]; exact ⟨rfl, mem_uIcc.mpr ⟨t, ht, rfl⟩⟩)
    | 2 => exact .inl (by rw [path_two]; exact ⟨rfl, Set.right_mem_uIcc⟩)
    | 3 => exact .inr (by rw [path_three]; exact ⟨mem_uIcc.mpr ⟨t, ht, rfl⟩, rfl⟩)
  · rintro ⟨x, y⟩ ⟨rfl, hy⟩
    obtain ⟨t, ht, rfl⟩ := mem_uIcc.mp hy
    exact ⟨_, (mem_liftedLink G).mpr ⟨(1, i), t, ht, rfl⟩, by rw [path_one]; rfl⟩
  · rintro ⟨x, y⟩ ⟨hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := mem_uIcc.mp hx
    exact ⟨_, (mem_liftedLink G).mpr ⟨(3, i), t, ht, rfl⟩, by rw [path_three]; rfl⟩

/-- The vertical segments pass over the horizontal ones: they lie at height one, and the horizontal
segments lie at height zero. -/
theorem mem_liftedLink_of_height (i : Fin n) :
    (∀ y ∈ Set.uIcc (mid (G.X i)) (mid (G.O i)), !₂[mid i, y, 1] ∈ liftedLink G) ∧
      ∀ x ∈ Set.uIcc (mid i) (mid (G.next i)), !₂[x, mid (G.O i), 0] ∈ liftedLink G := by
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := mem_uIcc.mp hy
    exact (mem_liftedLink G).mpr ⟨(1, i), t, ht, path_one G i t⟩
  · obtain ⟨t, ht, rfl⟩ := mem_uIcc.mp hx
    exact (mem_liftedLink G).mpr ⟨(3, i), t, ht, path_three G i t⟩

/-- The upright segments over the decorations belong to the lifted link. -/
theorem upright_mem (i : Fin n) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    !₂[mid i, mid (G.X i), z] ∈ liftedLink G ∧ !₂[mid i, mid (G.O i), z] ∈ liftedLink G := by
  refine ⟨(mem_liftedLink G).mpr ⟨(0, i), z, hz, path_zero G i z⟩,
    (mem_liftedLink G).mpr ⟨(2, i), 1 - z, ⟨sub_nonneg.mpr hz.2, sub_le_self 1 hz.1⟩, ?_⟩⟩
  rw [path_two, sub_sub_cancel]

/-- The unknot in the grid of grid number two: the left side of the square lies at height one, the
lower side at height zero, and an upright segment joins them at the corner. -/
theorem mem_liftedLink_unknot :
    !₂[1 / 2, 1, 1] ∈ liftedLink (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2) ∧
      !₂[1, 1 / 2, 0] ∈ liftedLink (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2) ∧
      !₂[1 / 2, 1 / 2, 1 / 2] ∈ liftedLink (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2) := by
  have h := mem_liftedLink_of_height (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2) 0
  have h' := (upright_mem (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2) 0
    (z := 1 / 2) (by norm_num)).2
  have h0 : mid (0 : Fin 2) = 1 / 2 := by simp [mid]
  have h1 : mid (1 : Fin 2) = 3 / 2 := by norm_num [mid]
  have h2 : (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2).next 0 = 1 := by decide
  rw [h2] at h
  simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply, h0, h1] at h h'
  exact ⟨h.1 1 (Set.mem_uIcc.mpr (by norm_num)), h.2 1 (Set.mem_uIcc.mpr (by norm_num)), h'⟩

/-- A function that moves in one direction runs through the interval between its ends. -/
theorem image_eq_uIcc {f : ℝ → ℝ} (hf : Continuous f) {a b d : ℝ} (hab : a < b)
    (h : ∀ s ∈ Set.Ioo a b, 0 < d * deriv f s) : f '' Set.Icc a b = Set.uIcc (f a) (f b) := by
  rw [← Set.uIcc_of_le hab.le]
  refine Set.Subset.antisymm ?_ (intermediate_value_uIcc hf.continuousOn)
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · refine (strictAntiOn_of_deriv_neg (convex_uIcc a b) hf.continuousOn fun s hs => ?_).antitoneOn
      |>.image_uIcc_subset
    rw [Set.uIcc_of_le hab.le, interior_Icc] at hs
    exact neg_of_mul_pos_right (h s hs) hd.le
  · exact absurd (h _ (Set.nonempty_Ioo.mpr hab).some_mem) (by simp)
  · refine (strictMonoOn_of_deriv_pos (convex_uIcc a b) hf.continuousOn fun s hs => ?_).monotoneOn
      |>.image_uIcc_subset
    rw [Set.uIcc_of_le hab.le, interior_Icc] at hs
    exact (mul_pos_iff_of_pos_left hd).mp (h s hs)

section

open scoped Manifold

variable {G}

theorem part_pos (i : Fin n) : 0 < Real.pi / Function.minimalPeriod G.next i :=
  div_pos Real.pi_pos (Nat.cast_pos.mpr (Function.minimalPeriod_pos_of_mem_periodicPts
    (G.next.injective.mem_periodicPts i)))

/-- The vertical part number `q` of a grid curve. -/
theorem image_vertical {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c)
    (h : G.IsGridCurve i c) (q : ℤ) :
    (fun s => (c s 0, c s 1)) '' Set.Icc (2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)) =
      verticalSegment G ((G.next ^ q) i) := by
  have hP := part_pos (G := G) i
  rw [Grid.Diagram.IsGridCurve] at h
  generalize Real.pi / (Function.minimalPeriod G.next i : ℝ) = P at h hP ⊢
  have h1 := image_eq_uIcc (f := fun s => c s 1) (by fun_prop) (by nlinarith)
    fun s hs => ((h q).2.1 s hs).1
  have h2 : c (2 * q * P) 1 = mid (G.X ((G.next ^ q) i)) := by
    have := (h (q - 1)).2.2.1 (2 * q * P) (by push_cast; constructor <;> nlinarith)
    have h0 : G.next ((G.next ^ (q - 1)) i) = (G.next ^ q) i := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
    rw [this, ← h0, G.next_apply, Equiv.apply_symm_apply]
    rfl
  have h3 : c ((2 * q + 1) * P) 1 = mid (G.O ((G.next ^ q) i)) :=
    (h q).2.2.1 _ ⟨le_rfl, by nlinarith⟩
  simp only [h2, h3] at h1
  rw [verticalSegment, ← h1]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨(h q).1 s hs, s, hs, rfl⟩
  · rintro ⟨_, _⟩ ⟨rfl, s, hs, rfl⟩
    exact ⟨s, hs, Prod.ext ((h q).1 s hs) rfl⟩

/-- The horizontal part number `q` of a grid curve. -/
theorem image_horizontal {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c)
    (h : G.IsGridCurve i c) (q : ℤ) :
    (fun s => (c s 0, c s 1)) '' Set.Icc
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i)) =
      horizontalSegment G ((G.next ^ q) i) := by
  have hP := part_pos (G := G) i
  rw [Grid.Diagram.IsGridCurve] at h
  generalize Real.pi / (Function.minimalPeriod G.next i : ℝ) = P at h hP ⊢
  have h1 := image_eq_uIcc (f := fun s => c s 0) (by fun_prop) (by nlinarith)
    fun s hs => ((h q).2.2.2 s hs).1
  have h2 : c ((2 * q + 2) * P) 0 = mid (G.next ((G.next ^ q) i)) := by
    have := (h (q + 1)).1 ((2 * q + 2) * P) (by push_cast; constructor <;> nlinarith)
    rw [this, add_comm q, zpow_one_add, Equiv.Perm.mul_apply]
    rfl
  have h3 : c ((2 * q + 1) * P) 0 = mid ((G.next ^ q) i) := (h q).1 _ ⟨by nlinarith, le_rfl⟩
  simp only [h2, h3] at h1
  rw [horizontalSegment, ← h1]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, (h q).2.2.1 s hs⟩
  · rintro ⟨_, _⟩ ⟨⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, Prod.ext rfl ((h q).2.2.1 s hs)⟩

/-- The picture of a link in grid position for `G`, as in the definition of the link that `G`
presents, is that of the lifted link. -/
theorem image_isGridLink {l : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    {start : Fin l → Fin n} (h : G.IsGridLink L start) :
    ⋃ k, Set.range (fun s => (L k s 0, L k s 1)) =
      (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) '' liftedLink G := by
  have hL (k) : Continuous (L k) := (L.contMDiff k).continuous
  rw [image_liftedLink]
  refine Set.Subset.antisymm (Set.iUnion_subset fun k => ?_) (Set.iUnion_subset fun i => ?_)
  · rintro _ ⟨s, rfl⟩
    have hv := image_vertical (hL k) (h.2 k)
    have hh := image_horizontal (hL k) (h.2 k)
    have hP := part_pos (G := G) (start k)
    generalize Real.pi / (Function.minimalPeriod G.next (start k) : ℝ) = P at hv hh hP
    have h1 : ⌊s / (2 * P)⌋ * (2 * P) ≤ s := (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
    have h2 : s < (⌊s / (2 * P)⌋ + 1) * (2 * P) :=
      (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one _)
    refine Set.mem_iUnion.mpr ⟨(G.next ^ ⌊s / (2 * P)⌋) (start k), ?_⟩
    rcases le_total s ((2 * ⌊s / (2 * P)⌋ + 1) * P) with h3 | h3
    · exact .inl (hv _ ▸ ⟨s, ⟨by linarith, h3⟩, rfl⟩)
    · exact .inr (hh _ ▸ ⟨s, ⟨h3, by linarith⟩, rfl⟩)
  · obtain ⟨k, hk⟩ := h.1.surjective (G.comp i)
    obtain ⟨q, rfl⟩ := G.comp_eq_comp_iff.mp hk
    refine Set.Subset.trans (Set.union_subset ?_ ?_) (Set.subset_iUnion _ k)
    · exact (image_vertical (hL k) (h.2 k) q).symm.trans_subset (Set.image_subset_range _ _)
    · exact (image_horizontal (hL k) (h.2 k) q).symm.trans_subset (Set.image_subset_range _ _)

end

end Published2.GridLink.Sanity
