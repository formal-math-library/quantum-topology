import Canon.Topology.CWComplex.Decomposition
import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.UnitInterval

/-!
# Tests for `Topology.IsCWDecomposition`

A discrete space is a CW complex with its points as cells, the unit interval is one with two end
points and an open interval, and the sphere `S^n` is one with a point and its complement; with
finitely many cells the first two requirements suffice. The rational numbers have no CW
decomposition, and the closed disc with every boundary point as a cell is not one. Cells are
connected, their closures are compact and meet finitely many cells, the skeleta are closed, a
cell does not meet the closure of another cell of the same or of a lower dimension and so is
open in its skeleton, requirement (3) follows from the others, and the open cells of a CW
complex in Mathlib's sense on a whole Hausdorff space, in particular of a `Topology.CWSpace`,
form a CW decomposition.
-/

namespace Topology.IsCWDecomposition.Sanity

open Set Metric

section General

variable {K : Type*} [TopologicalSpace K] [T2Space K] {ι : Type*} {e : ι → Set K} {dim : ι → ℕ}

/-- A cell is not empty. -/
theorem nonempty_cell (h : IsCWDecomposition e dim) (i : ι) : (e i).Nonempty := by
  obtain ⟨f, -, g, -⟩ := h.exists_characteristicMap i
  exact ⟨g ⟨0, mem_ball_self one_pos⟩, (g _).2⟩

/-- A cell is connected, being the continuous image of an open ball. -/
theorem isPreconnected_cell (h : IsCWDecomposition e dim) (i : ι) : IsPreconnected (e i) := by
  obtain ⟨f, -, g, -⟩ := h.exists_characteristicMap i
  have : PreconnectedSpace (ball (0 : EuclideanSpace ℝ (Fin (dim i))) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball 0 1).isPreconnected
  have hr : range (fun x => (g x : K)) = e i := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (g x).2
    · intro hy
      exact ⟨g.symm ⟨y, hy⟩, by simp⟩
  rw [← hr]
  exact isPreconnected_range (continuous_subtype_val.comp g.continuous)

/-- A cell with at most one point has dimension `0`: an open ball of positive dimension has
more than one point. -/
theorem dim_eq_zero_of_subsingleton (h : IsCWDecomposition e dim) (i : ι)
    (hs : (e i).Subsingleton) : dim i = 0 := by
  obtain ⟨f, -, g, -⟩ := h.exists_characteristicMap i
  by_contra hn
  have h0 : (0 : EuclideanSpace ℝ (Fin (dim i))) ∈ ball (0 : EuclideanSpace ℝ (Fin (dim i))) 1 :=
    mem_ball_self one_pos
  have h1 : EuclideanSpace.single (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin (dim i)) (1 / 2 : ℝ) ∈
      ball (0 : EuclideanSpace ℝ (Fin (dim i))) 1 := by
    rw [mem_ball_zero_iff, PiLp.norm_single]
    norm_num
  have h2 := g.injective (Subtype.ext (hs (g ⟨0, h0⟩).2 (g ⟨_, h1⟩).2))
  have h3 := congrArg (fun x : ball (0 : EuclideanSpace ℝ (Fin (dim i))) 1 =>
    (x : EuclideanSpace ℝ (Fin (dim i))) ⟨0, Nat.pos_of_ne_zero hn⟩) h2
  simp at h3

/-- A cell of dimension `0` is a point. -/
theorem subsingleton_cell_of_dim_eq_zero (h : IsCWDecomposition e dim) (i : ι)
    (hi : dim i = 0) : (e i).Subsingleton := by
  obtain ⟨f, -, g, -⟩ := h.exists_characteristicMap i
  have : IsEmpty (Fin (dim i)) := by
    rw [hi]
    infer_instance
  intro x hx y hy
  have := g.symm.injective (Subsingleton.elim (g.symm ⟨x, hx⟩) (g.symm ⟨y, hy⟩))
  exact congrArg Subtype.val this

/-- If all cells have dimension `0`, the space is discrete: the finite subcomplexes are finite
sets, so every subset is closed in the weak topology. -/
theorem discreteTopology_of_forall_dim_eq_zero (h : IsCWDecomposition e dim)
    (h0 : ∀ i, dim i = 0) : DiscreteTopology K := by
  rw [discreteTopology_iff_forall_isClosed]
  intro A
  refine h.isClosed_of_forall_inter A fun s hs _ => ?_
  exact ((hs.biUnion fun i _ =>
    (subsingleton_cell_of_dim_eq_zero h i (h0 i)).finite).subset inter_subset_right).isClosed

/-- A totally disconnected space with a CW decomposition is discrete. -/
theorem discreteTopology_of_totallyDisconnectedSpace [TotallyDisconnectedSpace K]
    (h : IsCWDecomposition e dim) : DiscreteTopology K :=
  discreteTopology_of_forall_dim_eq_zero h fun i =>
    dim_eq_zero_of_subsingleton h i (isPreconnected_cell h i).subsingleton

/-- The closure of a cell is compact: it is the image of the closed unit ball under a
characteristic map. -/
theorem isCompact_closure_cell (h : IsCWDecomposition e dim) (i : ι) :
    IsCompact (closure (e i)) := by
  obtain ⟨f, hf, g, hg⟩ := h.exists_characteristicMap i
  have hc : IsCompact (f '' closedBall 0 1) := (isCompact_closedBall 0 1).image_of_continuousOn hf
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  intro y hy
  exact ⟨g.symm ⟨y, hy⟩, ball_subset_closedBall (g.symm ⟨y, hy⟩).2, by rw [← hg]; simp⟩

/-- The union of the cells of dimension at most `n`, the `n`-skeleton, is closed. -/
theorem isClosed_iUnion_dim_le (h : IsCWDecomposition e dim) (n : ℕ) :
    IsClosed (⋃ i ∈ {i | dim i ≤ n}, e i) := by
  refine h.isClosed_of_forall_inter _ fun s hs hcl => ?_
  have key : (⋃ i ∈ {i | dim i ≤ n}, e i) ∩ ⋃ i ∈ s, e i =
      ⋃ i ∈ s ∩ {i | dim i ≤ n}, closure (e i) := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨⟨j, hj, hxj⟩, i, hi, hxi⟩
      have hij : i = j := by
        by_contra hne
        exact (h.disjoint i j hne).le_bot ⟨hxi, hxj⟩
      subst hij
      exact ⟨i, ⟨hi, hj⟩, subset_closure hxi⟩
    · rintro ⟨i, ⟨hi, hin⟩, hxi⟩
      refine ⟨?_, ?_⟩
      · by_cases hx : x ∈ e i
        · exact ⟨i, hin, hx⟩
        · obtain ⟨j, hj, hxj⟩ := h.exists_dim_lt i x hxi hx
          exact ⟨j, by omega, hxj⟩
      · have : closure (e i) ⊆ ⋃ i ∈ s, e i :=
          closure_minimal (subset_biUnion_of_mem (u := e) hi) hcl
        simpa using this hxi
  rw [key]
  exact (hs.subset inter_subset_left).isClosed_biUnion fun i _ => isClosed_closure

/-- A union of cells that contains, with each of its cells, every cell of lower dimension is
closed. -/
theorem isClosed_iUnion_of_forall_dim_lt (h : IsCWDecomposition e dim) (T : Set ι)
    (hT : ∀ i ∈ T, ∀ j, dim j < dim i → j ∈ T) : IsClosed (⋃ i ∈ T, e i) := by
  refine h.isClosed_of_forall_inter _ fun s hs hcl => ?_
  have key : (⋃ i ∈ T, e i) ∩ ⋃ i ∈ s, e i = ⋃ i ∈ s ∩ T, closure (e i) := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨j, hj, hxj⟩, i, hi, hxi⟩
      have hij : i = j := by
        by_contra hne
        exact (h.disjoint i j hne).le_bot ⟨hxi, hxj⟩
      subst hij
      exact ⟨i, ⟨hi, hj⟩, subset_closure hxi⟩
    · rintro ⟨i, ⟨hi, hin⟩, hxi⟩
      refine ⟨?_, ?_⟩
      · by_cases hx : x ∈ e i
        · exact ⟨i, hin, hx⟩
        · obtain ⟨j, hj, hxj⟩ := h.exists_dim_lt i x hxi hx
          exact ⟨j, hT i hin j hj, hxj⟩
      · have : closure (e i) ⊆ ⋃ i ∈ s, e i :=
          closure_minimal (subset_biUnion_of_mem (u := e) hi) hcl
        simpa using this hxi
  rw [key]
  exact (hs.subset inter_subset_left).isClosed_biUnion fun i _ => isClosed_closure

/-- Requirement (2) with its strict inequality: a cell does not meet the closure of another
cell of the same or of a lower dimension. With `dim j ≤ dim i` in (2) an arc could end in the
interior of another arc, as the stem of the letter T does. -/
theorem disjoint_closure_of_dim_le (h : IsCWDecomposition e dim) {i j : ι} (hij : i ≠ j)
    (hd : dim j ≤ dim i) : Disjoint (e i) (closure (e j)) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  by_cases hx : x ∈ e j
  · exact (h.disjoint i j hij).le_bot ⟨hxi, hx⟩
  · obtain ⟨k, hk, hxk⟩ := h.exists_dim_lt j x hxj hx
    have hik : i ≠ k := fun h' => by subst h'; omega
    exact (h.disjoint i k hik).le_bot ⟨hxi, hxk⟩

/-- Each cell is open in the skeleton of its own dimension: it is the trace on the skeleton of
an open subset of `K`. -/
theorem exists_isOpen_inter_skeleton_eq (h : IsCWDecomposition e dim) (i : ι) :
    ∃ U : Set K, IsOpen U ∧ U ∩ ⋃ j ∈ {j | dim j ≤ dim i}, e j = e i := by
  refine ⟨(⋃ j ∈ {j | dim j ≤ dim i ∧ j ≠ i}, e j)ᶜ,
    (isClosed_iUnion_of_forall_dim_lt h _ ?_).isOpen_compl, ?_⟩
  · rintro j ⟨hj, -⟩ k hk
    exact ⟨by omega, fun h' => by subst h'; omega⟩
  · ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists,
      not_and]
    constructor
    · rintro ⟨hx, j, hj, hxj⟩
      by_cases hji : j = i
      · subst hji; exact hxj
      · exact absurd hxj (hx j ⟨hj, hji⟩)
    · intro hx
      exact ⟨fun j hj hxj => (h.disjoint j i hj.2).le_bot ⟨hxj, hx⟩, i, le_rfl, hx⟩

/-- If there are finitely many cells, requirements (1) and (2) suffice. -/
theorem of_finite [Finite ι] (hd : ∀ i j, i ≠ j → Disjoint (e i) (e j))
    (hc : ∀ x, ∃ i, x ∈ e i)
    (h1 : ∀ i, ∃ f : EuclideanSpace ℝ (Fin (dim i)) → K, ContinuousOn f (closedBall 0 1) ∧
      ∃ h : ball (0 : EuclideanSpace ℝ (Fin (dim i))) 1 ≃ₜ e i, ∀ x, (h x : K) = f x)
    (h2 : ∀ i x, x ∈ closure (e i) → x ∉ e i → ∃ j, dim j < dim i ∧ x ∈ e j) :
    IsCWDecomposition e dim := by
  have hu : ⋃ i ∈ (univ : Set ι), e i = univ := by
    ext x
    simpa using hc x
  exact
    { disjoint := hd
      exists_mem := hc
      exists_characteristicMap := h1
      exists_dim_lt := h2
      exists_finite_subcomplex := fun x => ⟨univ, finite_univ, by rw [hu]; exact isClosed_univ,
        by rw [hu]; exact mem_univ x⟩
      isClosed_of_forall_inter := fun A hA => by
        have := hA univ finite_univ (by rw [hu]; exact isClosed_univ)
        rwa [hu, inter_univ] at this }

/-- Closure finiteness in Whitehead's form: the closure of a cell lies in a finite subcomplex. -/
theorem exists_finite_subcomplex_closure_cell (h : IsCWDecomposition e dim) (i : ι) :
    ∃ s : Set ι, s.Finite ∧ IsClosed (⋃ j ∈ s, e j) ∧ closure (e i) ⊆ ⋃ j ∈ s, e j := by
  obtain ⟨x, hx⟩ := nonempty_cell h i
  obtain ⟨s, hs, hcl, hxs⟩ := h.exists_finite_subcomplex x
  refine ⟨s, hs, hcl, closure_minimal ?_ hcl⟩
  obtain ⟨j, hj, hxj⟩ : ∃ j ∈ s, x ∈ e j := by simpa using hxs
  have hji : j = i := by
    by_contra hne
    exact (h.disjoint j i hne).le_bot ⟨hxj, hx⟩
  subst hji
  exact subset_biUnion_of_mem (u := e) hj

/-- The closure of a cell meets only finitely many cells. -/
theorem finite_setOf_inter_closure_nonempty (h : IsCWDecomposition e dim) (i : ι) :
    {j | (e j ∩ closure (e i)).Nonempty}.Finite := by
  obtain ⟨s, hs, -, hsub⟩ := exists_finite_subcomplex_closure_cell h i
  refine hs.subset fun j hj => ?_
  obtain ⟨x, hxj, hxi⟩ := hj
  obtain ⟨k, hk, hxk⟩ : ∃ k ∈ s, x ∈ e k := by simpa using hsub hxi
  have hkj : k = j := by
    by_contra hne
    exact (h.disjoint k j hne).le_bot ⟨hxk, hxj⟩
  exact hkj ▸ hk

/-- Requirement (3) need not be checked separately: it follows from (4), because the weak
topology is taken with respect to the finite subcomplexes. A cell that lies in no finite
subcomplex meets none, so it is closed by (4) and is a finite subcomplex itself. -/
theorem of_forall_inter (hd : ∀ i j, i ≠ j → Disjoint (e i) (e j)) (hc : ∀ x, ∃ i, x ∈ e i)
    (h1 : ∀ i, ∃ f : EuclideanSpace ℝ (Fin (dim i)) → K, ContinuousOn f (closedBall 0 1) ∧
      ∃ h : ball (0 : EuclideanSpace ℝ (Fin (dim i))) 1 ≃ₜ e i, ∀ x, (h x : K) = f x)
    (h2 : ∀ i x, x ∈ closure (e i) → x ∉ e i → ∃ j, dim j < dim i ∧ x ∈ e j)
    (h4 : ∀ A : Set K, (∀ s : Set ι, s.Finite → IsClosed (⋃ i ∈ s, e i) →
      IsClosed (A ∩ ⋃ i ∈ s, e i)) → IsClosed A) :
    IsCWDecomposition e dim := by
  refine ⟨hd, hc, h1, h2, fun x => ?_, h4⟩
  obtain ⟨i, hi⟩ := hc x
  by_contra hno
  have hcl : IsClosed (e i) := h4 _ fun s hs hscl => by
    have hempty : e i ∩ ⋃ j ∈ s, e j = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨j, hj, hyj⟩ : ∃ j ∈ s, y ∈ e j := by simpa using hy.2
      have hji : j = i := by
        by_contra hne
        exact (hd j i hne).le_bot ⟨hyj, hy.1⟩
      subst hji
      exact hno ⟨s, hs, hscl, mem_biUnion hj hi⟩
    rw [hempty]
    exact isClosed_empty
  exact hno ⟨{i}, finite_singleton i, by simpa using hcl, by simpa using hi⟩

end General

section Examples

variable {K : Type*} [TopologicalSpace K] [T2Space K]

omit [T2Space K] in
/-- A point of `K` is a cell of dimension `0`, with the constant map as characteristic map. -/
theorem exists_characteristicMap_singleton (x : K) :
    ∃ f : EuclideanSpace ℝ (Fin 0) → K, ContinuousOn f (closedBall 0 1) ∧
      ∃ h : ball (0 : EuclideanSpace ℝ (Fin 0)) 1 ≃ₜ ({x} : Set K), ∀ y, (h y : K) = f y := by
  have : Unique (ball (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    ⟨⟨⟨0, mem_ball_self one_pos⟩⟩, fun y => Subtype.ext (Subsingleton.elim _ _)⟩
  refine ⟨fun _ => x, continuousOn_const, Homeomorph.homeomorphOfUnique _ _, fun y => ?_⟩
  exact (Homeomorph.homeomorphOfUnique (ball (0 : EuclideanSpace ℝ (Fin 0)) 1) ({x} : Set K) y).2

/-- A discrete space is a CW complex whose cells are its points. -/
theorem of_discreteTopology [DiscreteTopology K] :
    IsCWDecomposition (fun x : K => ({x} : Set K)) (fun _ => 0) :=
  { disjoint := fun i j hij => disjoint_singleton.2 hij
    exists_mem := fun x => ⟨x, rfl⟩
    exists_characteristicMap := fun x => exists_characteristicMap_singleton x
    exists_dim_lt := fun i x hx hx' => absurd (closure_singleton (x := i) ▸ hx) hx'
    exists_finite_subcomplex := fun x => ⟨{x}, finite_singleton x, isClosed_discrete _, by simp⟩
    isClosed_of_forall_inter := fun A _ => isClosed_discrete A }

/-- The homeomorphism of the Euclidean line `EuclideanSpace ℝ (Fin 1)` with `ℝ`. -/
noncomputable def lineHomeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

theorem norm_eq_abs_lineHomeomorph (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |lineHomeomorph y| := by
  rw [EuclideanSpace.norm_eq]
  simp [lineHomeomorph, Real.sqrt_sq_eq_abs]

/-- The characteristic map of the open interval in the unit interval. -/
theorem exists_characteristicMap_Ioo :
    ∃ f : EuclideanSpace ℝ (Fin 1) → unitInterval, ContinuousOn f (closedBall 0 1) ∧
      ∃ h : ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ≃ₜ (Ioo 0 1 : Set unitInterval),
        ∀ y, (h y : unitInterval) = f y := by
  have hb : ∀ y : EuclideanSpace ℝ (Fin 1), y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔
      |lineHomeomorph y| < 1 := fun y => by
    rw [mem_ball_zero_iff, norm_eq_abs_lineHomeomorph]
  refine ⟨fun y => projIcc 0 1 zero_le_one ((lineHomeomorph y + 1) / 2),
    (continuous_projIcc.comp (by fun_prop)).continuousOn,
    { toFun := fun y => ⟨projIcc 0 1 zero_le_one ((lineHomeomorph y + 1) / 2), ?_⟩
      invFun := fun t => ⟨lineHomeomorph.symm (2 * (t : unitInterval) - 1), ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun y => rfl⟩
  · have h1 := abs_lt.1 ((hb y).1 y.2)
    have h2 : (lineHomeomorph (y : EuclideanSpace ℝ (Fin 1)) + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith, by linarith⟩
    rw [projIcc_of_mem zero_le_one h2]
    constructor
    · exact Subtype.mk_lt_mk.2 (by linarith)
    · exact Subtype.mk_lt_mk.2 (by linarith)
  · rw [hb, Homeomorph.apply_symm_apply, abs_lt]
    have h1 : (0 : ℝ) < (t : unitInterval) := t.2.1
    have h2 : ((t : unitInterval) : ℝ) < 1 := t.2.2
    constructor <;> linarith
  · intro y
    have h1 := abs_lt.1 ((hb y).1 y.2)
    have h2 : (lineHomeomorph (y : EuclideanSpace ℝ (Fin 1)) + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith, by linarith⟩
    apply Subtype.ext
    simp only [projIcc_of_mem zero_le_one h2]
    rw [← lineHomeomorph.symm_apply_apply (y : EuclideanSpace ℝ (Fin 1))]
    congr 1
    simp
    ring
  · intro t
    apply Subtype.ext
    apply Subtype.ext
    simp only [Homeomorph.apply_symm_apply]
    have h2 : (2 * ((t : unitInterval) : ℝ) - 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
      have : (2 * ((t : unitInterval) : ℝ) - 1 + 1) / 2 = ((t : unitInterval) : ℝ) := by ring
      rw [this]
      exact (t : unitInterval).2
    rw [projIcc_of_mem zero_le_one h2]
    simp
  · exact Continuous.subtype_mk (continuous_projIcc.comp (by fun_prop)) _
  · exact Continuous.subtype_mk (lineHomeomorph.symm.continuous.comp (by fun_prop)) _

/-- The unit interval is a CW complex with two cells of dimension `0`, its end points, and one
cell of dimension `1`, the open interval. -/
theorem unitInterval_isCWDecomposition :
    IsCWDecomposition (K := unitInterval) ![{0}, {1}, Ioo 0 1] ![0, 0, 1] := by
  have hx : ∀ x : unitInterval, x ∉ Ioo (0 : unitInterval) 1 → x = 0 ∨ x = 1 := by
    intro x hx
    by_cases h0 : x = 0
    · exact Or.inl h0
    · refine Or.inr (le_antisymm unitInterval.le_one' (not_lt.1 fun h1 => hx ⟨?_, h1⟩))
      exact lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0)
  apply of_finite
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro x
    by_cases h : x ∈ Ioo (0 : unitInterval) 1
    · exact ⟨2, h⟩
    · rcases hx x h with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  · intro i
    fin_cases i
    · exact exists_characteristicMap_singleton 0
    · exact exists_characteristicMap_singleton 1
    · exact exists_characteristicMap_Ioo
  · intro i x hx1 hx2
    fin_cases i
    · exact absurd (closure_singleton (x := (0 : unitInterval)) ▸ hx1) hx2
    · exact absurd (closure_singleton (x := (1 : unitInterval)) ▸ hx1) hx2
    · rcases hx x hx2 with rfl | rfl
      · exact ⟨0, Nat.zero_lt_one, rfl⟩
      · exact ⟨1, Nat.zero_lt_one, rfl⟩

/-- The rational numbers admit no CW decomposition: they are totally disconnected and not
discrete. -/
theorem not_exists_isCWDecomposition_rat :
    ¬ ∃ (ι : Type) (e : ι → Set ℚ) (dim : ι → ℕ), IsCWDecomposition e dim := by
  rintro ⟨ι, e, dim, h⟩
  have hd : DiscreteTopology ℚ := discreteTopology_of_totallyDisconnectedSpace h
  have h2 : (nhdsWithin (0 : ℚ) {0}ᶜ).NeBot := inferInstance
  have h3 := mem_closure_iff_nhdsWithin_neBot.2 h2
  rw [(isClosed_discrete _).closure_eq] at h3
  exact h3 rfl

end Examples

section Disc

/-- The closed unit disc with its interior as one cell of dimension `2` and every point of the
boundary circle as a cell of dimension `0` is not a CW complex: the closure of the open disc
meets infinitely many cells. -/
theorem not_isCWDecomposition_disc :
    ¬ IsCWDecomposition (K := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (ι := Option {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 // ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1})
      (fun i => i.elim {x | ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 1} fun p => {p.1})
      (fun i => i.elim 2 fun _ => 0) := by
  intro h
  have hfin := finite_setOf_inter_closure_nonempty h none
  have hcl : closure {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 1} = univ := by
    ext x
    simp only [mem_univ, iff_true]
    rw [closure_subtype]
    have himg : (Subtype.val '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 1}) = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      ext y
      simp only [mem_image, mem_ofPred_eq, mem_ball_zero_iff]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        exact ⟨⟨y, mem_closedBall_zero_iff.2 hy.le⟩, hy, rfl⟩
    rw [himg, closure_ball _ one_ne_zero]
    exact x.2
  have hsub : range (some : {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 //
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} → _) ⊆
      {j | ((j.elim {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 1} fun p => {p.1}) ∩
        closure {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 1}).Nonempty} := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, rfl, by rw [hcl]; exact mem_univ _⟩
  have hfin2 : (range (some : {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 //
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} → _)).Finite := hfin.subset hsub
  have hfin3 : Finite {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 //
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
    have := hfin2.to_subtype
    exact Finite.of_injective (fun p => (⟨some p, mem_range_self p⟩ : range (some :
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 //
        ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} → _)))
      fun p q hpq => Option.some_injective _ (congrArg Subtype.val hpq)
  -- the points `(t, √(1 - t²))` of the circle are pairwise distinct
  have hnorm : ∀ t : Icc (0 : ℝ) 1, ‖(!₂[(t : ℝ), Real.sqrt (1 - (t : ℝ) ^ 2)] :
      EuclideanSpace ℝ (Fin 2))‖ = 1 := fun t => by
    have ht : 0 ≤ 1 - (t : ℝ) ^ 2 := by nlinarith [t.2.1, t.2.2]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    show Real.sqrt ((t : ℝ) ^ 2 + Real.sqrt (1 - (t : ℝ) ^ 2) ^ 2) = 1
    rw [Real.sq_sqrt ht]
    simp
  let g : Icc (0 : ℝ) 1 → {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 //
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := fun t =>
    ⟨⟨!₂[(t : ℝ), Real.sqrt (1 - (t : ℝ) ^ 2)], mem_closedBall_zero_iff.2 (hnorm t).le⟩, hnorm t⟩
  have hg : Function.Injective g := fun s t hst => by
    have := congrArg (fun p : {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 //
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} => (p.1 : EuclideanSpace ℝ (Fin 2)) 0) hst
    exact Subtype.ext this
  have : Infinite (Icc (0 : ℝ) 1) := (Icc_infinite zero_lt_one).to_subtype
  have := Finite.of_injective g hg
  exact not_finite (Icc (0 : ℝ) 1)

end Disc

section OnePoint

variable {K : Type*} [TopologicalSpace K] [T2Space K]

omit [T2Space K] in
/-- If the complement of a point `v` of a compact Hausdorff space is homeomorphic to the open
unit ball, the homeomorphism extends to a continuous map on the whole Euclidean space, with the
value `v` outside the ball. -/
theorem exists_continuous_extend_of_homeomorph_compl [CompactSpace K] (v : K) {n : ℕ}
    (h : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ ({v}ᶜ : Set K)) :
    ∃ f : EuclideanSpace ℝ (Fin n) → K, Continuous f ∧
      ∀ x : ball (0 : EuclideanSpace ℝ (Fin n)) 1, (h x : K) = f x := by
  classical
  refine ⟨fun x => if hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 then (h ⟨x, hx⟩ : K) else v,
    continuous_def.2 fun N hN => ?_, fun x => by dsimp only; rw [dif_pos x.2]⟩
  by_cases hv : v ∈ N
  · have hc : IsCompact (Subtype.val ⁻¹' Nᶜ : Set ({v}ᶜ : Set K)) := by
      refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2
        hN.isClosed_compl.isCompact
      rw [Subtype.range_coe]
      exact fun x hx hxv => hx (hxv ▸ hv)
    have hT : IsCompact (Subtype.val '' (h.symm '' (Subtype.val ⁻¹' Nᶜ)) :
        Set (EuclideanSpace ℝ (Fin n))) :=
      (hc.image h.symm.continuous).image continuous_subtype_val
    have heq : (fun x : EuclideanSpace ℝ (Fin n) =>
        if hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 then (h ⟨x, hx⟩ : K) else v) ⁻¹' N =
        (Subtype.val '' (h.symm '' (Subtype.val ⁻¹' Nᶜ)))ᶜ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_image, not_exists, not_and]
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
      · rw [dif_pos hx]
        constructor
        · rintro hxN y ⟨z, hz, rfl⟩ hyx
          have : z = h ⟨x, hx⟩ := by
            rw [← (Subtype.ext hyx : h.symm z = ⟨x, hx⟩), Homeomorph.apply_symm_apply]
          exact hz (this ▸ hxN)
        · intro hall
          by_contra hxN
          exact hall ⟨x, hx⟩ ⟨h ⟨x, hx⟩, hxN, h.symm_apply_apply _⟩ rfl
      · rw [dif_neg hx]
        exact ⟨fun _ y _ hyx => hx (hyx ▸ y.2), fun _ => hv⟩
    rw [heq]
    exact hT.isClosed.isOpen_compl
  · have heq : (fun x : EuclideanSpace ℝ (Fin n) =>
        if hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 then (h ⟨x, hx⟩ : K) else v) ⁻¹' N =
        Subtype.val '' (h ⁻¹' (Subtype.val ⁻¹' N)) := by
      ext x
      simp only [mem_preimage, mem_image]
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
      · rw [dif_pos hx]
        constructor
        · intro hxN
          exact ⟨⟨x, hx⟩, hxN, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact hy
      · rw [dif_neg hx]
        constructor
        · intro hvN
          exact absurd hvN hv
        · rintro ⟨y, -, rfl⟩
          exact absurd y.2 hx
    rw [heq]
    exact isOpen_ball.isOpenMap_subtype_val _
      ((hN.preimage continuous_subtype_val).preimage h.continuous)

/-- A compact Hausdorff space in which the complement of a point `v` is homeomorphic to the open
unit ball of dimension `n` is a CW complex with the cell `{v}` of dimension `0` and the
complement of `v` as its only other cell, of dimension `n`. -/
theorem of_homeomorph_compl [CompactSpace K] (v : K) {n : ℕ}
    (h : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ ({v}ᶜ : Set K)) :
    IsCWDecomposition (K := K) ![{v}, {v}ᶜ] ![0, n] := by
  apply of_finite
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro x
    by_cases hx : x = v
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
  · intro i
    fin_cases i
    · exact exists_characteristicMap_singleton v
    · obtain ⟨f, hf, hfh⟩ := exists_continuous_extend_of_homeomorph_compl v h
      exact ⟨f, hf.continuousOn, h, hfh⟩
  · intro i x hx1 hx2
    fin_cases i
    · exact absurd (closure_singleton (x := v) ▸ hx1) hx2
    · have hxv : x = v := not_not.1 hx2
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hsub : ({v}ᶜ : Set K).Subsingleton := fun a ha b hb => by
          have := Subsingleton.elim (h.symm ⟨a, ha⟩ : EuclideanSpace ℝ (Fin 0)) (h.symm ⟨b, hb⟩)
          exact congrArg Subtype.val (h.symm.injective (Subtype.ext this))
        exact absurd (hsub.isClosed.closure_eq ▸ hx1) hx2
      · exact ⟨0, hn, hxv⟩

end OnePoint

section Sphere

/-- The sphere `S^n` is a CW complex with two cells: a point `v`, of dimension `0`, and its
complement, of dimension `n`, which stereographic projection from `v` identifies with the
Euclidean space of dimension `n`. -/
theorem sphere_isCWDecomposition (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsCWDecomposition (K := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ![{v}, {v}ᶜ]
      ![0, n] := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine of_homeomorph_compl v ?_
  exact Homeomorph.unitBall.symm.trans <| (Homeomorph.Set.univ _).symm.trans <|
    (Homeomorph.setCongr (stereographic'_target v).symm).trans <|
    (stereographic' n v).toHomeomorphSourceTarget.symm.trans <|
    Homeomorph.setCongr (stereographic'_source v)

end Sphere

section Mathlib

open RelCWComplex

/-- A homeomorphism of the Euclidean space of dimension `n` with `Fin n → ℝ` that carries the
round unit balls onto the unit balls of the supremum norm, which Mathlib's CW complexes use. -/
theorem exists_homeomorph_image_ball (n : ℕ) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ),
      ψ '' ball 0 1 = ball 0 1 ∧ ψ '' closedBall 0 1 = closedBall 0 1 := by
  let φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hs : Convex ℝ (φ ⁻¹' closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall 0 1).linear_preimage φ.toLinearMap
  have hcl : IsClosed (φ ⁻¹' closedBall (0 : Fin n → ℝ) 1) :=
    isClosed_closedBall.preimage φ.continuous
  have hint : interior (φ ⁻¹' closedBall (0 : Fin n → ℝ) 1) = φ ⁻¹' ball 0 1 := by
    rw [← interior_closedBall (0 : Fin n → ℝ) one_ne_zero]
    exact (φ.toHomeomorph.preimage_interior _).symm
  have hne : (interior (φ ⁻¹' closedBall (0 : Fin n → ℝ) 1)).Nonempty :=
    ⟨0, by rw [hint]; simp⟩
  have hb : Bornology.IsBounded (φ ⁻¹' closedBall (0 : Fin n → ℝ) 1) := by
    rw [← φ.image_symm_eq_preimage]
    exact φ.symm.lipschitz.isBounded_image isBounded_closedBall
  obtain ⟨g, hg1, hg2, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs hne hb
  rw [hint] at hg1
  rw [hcl.closure_eq] at hg2
  have hcoe : ⇑(g.symm.trans φ.toHomeomorph) = φ ∘ g.symm := rfl
  refine ⟨g.symm.trans φ.toHomeomorph, ?_, ?_⟩
  · rw [hcoe, image_comp, ← hg1, ← image_comp g.symm g, g.symm_comp_self, image_id]
    exact image_preimage_eq _ φ.surjective
  · rw [hcoe, image_comp, ← hg2, ← image_comp g.symm g, g.symm_comp_self, image_id]
    exact image_preimage_eq _ φ.surjective

variable {K : Type*} [TopologicalSpace K] [T2Space K]

/-- Every cell of a CW complex in Mathlib's sense lies in a finite subcomplex: a finite set of
cells whose union is closed. -/
theorem exists_finite_isClosed_of_cwComplex [CWComplex (univ : Set K)] (n : ℕ)
    (i : cell (univ : Set K) n) :
    ∃ s : Set (Σ n, cell (univ : Set K) n), s.Finite ∧
      IsClosed (⋃ c ∈ s, openCell c.1 c.2) ∧ ⟨n, i⟩ ∈ s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set K)) n i
    choose! S hSfin hScl hSmem using ih
    refine ⟨{⟨n, i⟩} ∪ ⋃ m ∈ Finset.range n, ⋃ j ∈ I m, S m j, ?_, ?_, Or.inl rfl⟩
    · exact (finite_singleton _).union ((Finset.range n).finite_toSet.biUnion fun m hm =>
        (I m).finite_toSet.biUnion fun j _ => hSfin m (Finset.mem_range.1 hm) j)
    · have key : (⋃ c ∈ ({⟨n, i⟩} ∪ ⋃ m ∈ Finset.range n, ⋃ j ∈ I m, S m j :
            Set (Σ n, cell (univ : Set K) n)), openCell c.1 c.2) =
          closedCell n i ∪ ⋃ m ∈ Finset.range n, ⋃ j ∈ I m, ⋃ c ∈ S m j, openCell c.1 c.2 := by
        rw [biUnion_union, biUnion_singleton]
        have h1 : (⋃ c ∈ (⋃ m ∈ Finset.range n, ⋃ j ∈ I m, S m j :
            Set (Σ n, cell (univ : Set K) n)), openCell c.1 c.2) =
            ⋃ m ∈ Finset.range n, ⋃ j ∈ I m, ⋃ c ∈ S m j, openCell c.1 c.2 := by
          ext x
          simp only [mem_iUnion, exists_prop]
          constructor
          · rintro ⟨c, ⟨m, hm, j, hj, hc⟩, hx⟩
            exact ⟨m, hm, j, hj, c, hc, hx⟩
          · rintro ⟨m, hm, j, hj, c, hc, hx⟩
            exact ⟨c, ⟨m, hm, j, hj, hc⟩, hx⟩
        rw [h1, ← cellFrontier_union_openCell_eq_closedCell, union_comm (cellFrontier n i),
          union_assoc]
        congr 1
        refine (union_eq_self_of_subset_left fun x hx => ?_).symm
        obtain ⟨m, hm, j, hj, hx'⟩ : ∃ m, m < n ∧ ∃ j ∈ I m, x ∈ openCell m j := by
          simpa using hI hx
        simp only [mem_iUnion, exists_prop]
        exact ⟨m, Finset.mem_range.2 hm, j, hj, ⟨m, j⟩, hSmem m hm j, hx'⟩
      rw [key]
      exact isClosed_closedCell.union ((Finset.range n).finite_toSet.isClosed_biUnion fun m hm =>
        (I m).finite_toSet.isClosed_biUnion fun j _ => hScl m (Finset.mem_range.1 hm) j)

/-- The open cells of a CW complex in Mathlib's sense whose underlying set is a whole Hausdorff
space form a CW decomposition, the dimension of a cell being its index. -/
theorem of_cwComplex [CWComplex (univ : Set K)] :
    IsCWDecomposition (fun c : Σ n, cell (univ : Set K) n => openCell c.1 c.2) fun c => c.1 :=
  { disjoint := fun c d hcd => disjoint_openCell_of_ne hcd
    exists_mem := fun x => by
      have hx : x ∈ ⋃ n, ⋃ j : cell (univ : Set K) n, openCell n j := by
        rw [CWComplex.iUnion_openCell_eq_complex]
        exact mem_univ x
      obtain ⟨n, j, hj⟩ : ∃ n, ∃ j : cell (univ : Set K) n, x ∈ openCell n j := by
        simpa using hx
      exact ⟨⟨n, j⟩, hj⟩
    exists_characteristicMap := fun c => by
      obtain ⟨n, i⟩ := c
      obtain ⟨ψ, hψ1, hψ2⟩ := exists_homeomorph_image_ball n
      have hball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ψ y ∈ ball (0 : Fin n → ℝ) 1 :=
        fun y hy => hψ1 ▸ mem_image_of_mem ψ hy
      have hclosed : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ψ y ∈ closedBall (0 : Fin n → ℝ) 1 := fun y hy => hψ2 ▸ mem_image_of_mem ψ hy
      have hsymm : ∀ z ∈ ball (0 : Fin n → ℝ) 1,
          ψ.symm z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        intro z hz
        rw [← hψ1] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        simpa using hy
      have hsrc : (map (C := (univ : Set K)) n i).source = ball 0 1 := source_eq n i
      have htgt : ∀ z ∈ openCell (C := (univ : Set K)) n i,
          z ∈ (map (C := (univ : Set K)) n i).target := by
        intro z hz
        rw [← PartialEquiv.image_source_eq_target, hsrc]
        exact hz
      refine ⟨fun y => map (C := (univ : Set K)) n i (ψ y),
        (continuousOn n i).comp ψ.continuous.continuousOn hclosed,
        { toFun := fun y => ⟨map (C := (univ : Set K)) n i (ψ y), ψ y, hball y y.2, rfl⟩
          invFun := fun z => ⟨ψ.symm ((map (C := (univ : Set K)) n i).symm z),
            hsymm _ (hsrc ▸ (map (C := (univ : Set K)) n i).map_target (htgt z z.2))⟩
          left_inv := fun y => by
            apply Subtype.ext
            have := (map (C := (univ : Set K)) n i).left_inv (hsrc ▸ hball y y.2)
            simp [this]
          right_inv := fun z => by
            apply Subtype.ext
            simp [(map (C := (univ : Set K)) n i).right_inv (htgt z z.2)]
          continuous_toFun := Continuous.subtype_mk
            (((continuousOn n i).mono ball_subset_closedBall).comp_continuous
              (ψ.continuous.comp continuous_subtype_val) fun y => hball y y.2) _
          continuous_invFun := Continuous.subtype_mk (ψ.symm.continuous.comp
            ((continuousOn_symm n i).comp_continuous continuous_subtype_val
              fun z => htgt z z.2)) _ }, fun y => rfl⟩
    exists_dim_lt := fun c x hx hx' => by
      obtain ⟨n, i⟩ := c
      rw [closure_openCell_eq_closedCell, ← cellFrontier_union_openCell_eq_closedCell] at hx
      obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set K)) n i
      obtain ⟨m, hm, j, -, hj⟩ : ∃ m, m < n ∧ ∃ j ∈ I m, x ∈ openCell m j := by
        simpa using hI (hx.resolve_right hx')
      exact ⟨⟨m, j⟩, hm, hj⟩
    exists_finite_subcomplex := fun x => by
      have hx : x ∈ ⋃ n, ⋃ j : cell (univ : Set K) n, openCell n j := by
        rw [CWComplex.iUnion_openCell_eq_complex]
        exact mem_univ x
      obtain ⟨n, j, hj⟩ : ∃ n, ∃ j : cell (univ : Set K) n, x ∈ openCell n j := by
        simpa using hx
      obtain ⟨s, hs, hcl, hmem⟩ := exists_finite_isClosed_of_cwComplex n j
      exact ⟨s, hs, hcl, mem_biUnion hmem hj⟩
    isClosed_of_forall_inter := fun A hA => by
      refine (CWComplex.closed (univ : Set K) A (subset_univ A)).2 fun n j => ?_
      obtain ⟨s, hs, hcl, hmem⟩ := exists_finite_isClosed_of_cwComplex n j
      have hsub : closedCell n j ⊆ ⋃ c ∈ s, openCell c.1 c.2 := by
        rw [← closure_openCell_eq_closedCell]
        exact closure_minimal (subset_biUnion_of_mem (u := fun c : Σ n, cell (univ : Set K) n =>
          openCell c.1 c.2) hmem) hcl
      have : A ∩ closedCell n j = (A ∩ ⋃ c ∈ s, openCell c.1 c.2) ∩ closedCell n j := by
        rw [inter_assoc, inter_eq_self_of_subset_right hsub]
      rw [this]
      exact (hA s hs hcl).inter isClosed_closedCell }

/-- A CW space of `Canon.Topology.CWComplex.Classical.Basic`, a Hausdorff space with a CW
structure in Mathlib's sense on the whole space, is partitioned by its open cells into a CW
decomposition. -/
theorem of_cwSpace {X : Type*} [TopologicalSpace X] [CWSpace X] :
    IsCWDecomposition (fun c : Σ n, cell (univ : Set X) n => openCell c.1 c.2) fun c => c.1 :=
  of_cwComplex

end Mathlib

end Topology.IsCWDecomposition.Sanity
