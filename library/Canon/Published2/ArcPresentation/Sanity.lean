import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Links2.RegularPolygon
import Canon.Lemmas.Links3.SimplicialComplex.Join
import Canon.Published2.ArcPresentation
import Canon.Triangulation.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for arc presentations in Dynnikov's triangulation

* A tetrahedron of the triangulation is spanned by an edge of each circle.
* The polyhedron of the triangulation is the three-sphere when the circles have three points or
  more.
* The link of a grid diagram is a subcomplex. Two of its edges meet at each of its vertices, it has
  one arc in every page, and its components are those of the grid diagram.
-/

namespace Published2.ArcPresentation.Sanity

open AbstractSimplicialComplex Links.RegularPolygon

variable {n : ℕ}

/-- Every simplex is a face of a simplex spanned by an edge of the one circle and an edge of the
other. -/
theorem mem_triangulation {u : Finset (Fin n ⊕ Fin n)} :
    u ∈ triangulation n ↔ u.Nonempty ∧
      ∃ i j, u ⊆ {.inl i, .inl (finRotate n i)} ∪ {.inr j, .inr (finRotate n j)} := by
  refine Published3.mem_join_iff.trans (and_congr_right fun hu => ⟨?_, ?_⟩)
  · rintro ⟨s, t, hs, ht, rfl⟩
    obtain ⟨k⟩ : Nonempty (Fin n) := by
      obtain ⟨k | k, -⟩ := hu <;> exact ⟨k⟩
    have hs' : ∃ i, s ⊆ {.inl i, .inl (finRotate n i)} := by
      rcases hs with rfl | ⟨-, _, ⟨i, rfl⟩, h⟩
      exacts [⟨k, Finset.empty_subset _⟩, ⟨i, h⟩]
    have ht' : ∃ j, t ⊆ {.inr j, .inr (finRotate n j)} := by
      rcases ht with rfl | ⟨-, _, ⟨j, rfl⟩, h⟩
      exacts [⟨k, Finset.empty_subset _⟩, ⟨j, h⟩]
    obtain ⟨i, hi⟩ := hs'
    obtain ⟨j, hj⟩ := ht'
    exact ⟨i, j, Finset.union_subset_union hi hj⟩
  · rintro ⟨i, j, h⟩
    have key {s t : Finset (Fin n ⊕ Fin n)} {F : Set (Finset (Fin n ⊕ Fin n))} (ht : t ∈ F) :
        s ∩ t ∈ insert ∅ (SimplicialComplex.generatedBy F).faces :=
      (s ∩ t).eq_empty_or_nonempty.imp id fun h => ⟨h, t, ht, Finset.inter_subset_right⟩
    refine ⟨_, _, key (s := u) ⟨i, rfl⟩, key (s := u) ⟨j, rfl⟩, ?_⟩
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr h]

/-- Both circles close up: the last vertex and the first one span an edge. -/
theorem edges_mem : ({.inl 2, .inl 0} : Finset (Fin 3 ⊕ Fin 3)) ∈ triangulation 3 ∧
    ({.inr 2, .inr 0} : Finset (Fin 3 ⊕ Fin 3)) ∈ triangulation 3 :=
  ⟨mem_triangulation.mpr ⟨by simp, 2, 2, by decide⟩,
    mem_triangulation.mpr ⟨by simp, 2, 2, by decide⟩⟩

/-- The polyhedron of the triangulation. -/
def polyhedron (n : ℕ) : Set (Fin n ⊕ Fin n → ℝ) :=
  ⋃ s ∈ (triangulation n).faces, closedFace s

/-- The points of the polyhedron have their weights on an edge of each circle. -/
theorem mem_polyhedron {x : Fin n ⊕ Fin n → ℝ} :
    x ∈ polyhedron n ↔ x ∈ stdSimplex ℝ (Fin n ⊕ Fin n) ∧
      IsEdgeWeight (fun i => x (.inl i)) ∧ IsEdgeWeight (fun j => x (.inr j)) := by
  simp only [polyhedron, Set.mem_iUnion₂]
  constructor
  · rintro ⟨s, hs, hx, h⟩
    obtain ⟨-, i, j, hij⟩ := mem_triangulation.mp hs
    refine ⟨hx, ⟨fun k => hx.1 _, i, fun k h1 h2 => h _ fun hk => ?_⟩,
      ⟨fun k => hx.1 _, j, fun k h1 h2 => h _ fun hk => ?_⟩⟩
    all_goals
      have := hij hk
      simp_all
  · rintro ⟨hx, ⟨-, i, hi⟩, ⟨-, j, hj⟩⟩
    refine ⟨{.inl i, .inl (finRotate n i)} ∪ {.inr j, .inr (finRotate n j)},
      mem_triangulation.mpr ⟨by simp, i, j, subset_rfl⟩, hx, ?_⟩
    rintro (k | k) hk
    · exact hi k (fun h => hk (by simp [h])) fun h => hk (by simp [h])
    · exact hj k (fun h => hk (by simp [h])) fun h => hk (by simp [h])

/-- The point of `ℂ²` with the given barycentric coordinates, when the vertices on the two circles
are the corners of regular polygons in the two coordinate planes. -/
noncomputable def point (x : Fin n ⊕ Fin n → ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[∑ i, x (.inl i) * corner i, ∑ j, x (.inr j) * corner j]

theorem continuous_point : Continuous (point (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
  · change Continuous fun x : Fin n ⊕ Fin n → ℝ => ∑ i, (x (.inl i) : ℂ) * corner i
    fun_prop
  · change Continuous fun x : Fin n ⊕ Fin n → ℝ => ∑ j, (x (.inr j) : ℂ) * corner j
    fun_prop

theorem point_smul (c : ℝ) (x : Fin n ⊕ Fin n → ℝ) : point (c • x) = (c : ℂ) • point x := by
  ext k
  fin_cases k <;> simp [point, Finset.mul_sum, mul_assoc]

theorem isEdgeWeight_smul {u : Fin n → ℝ} (hu : IsEdgeWeight u) {c : ℝ} (hc : 0 ≤ c) :
    IsEdgeWeight (c • u) :=
  ⟨fun k => mul_nonneg hc (hu.nonneg k),
    hu.exists_edge.imp fun i hi k h1 h2 => by simp [hi k h1 h2]⟩

/-- Different points of the polyhedron lie on different rays of `ℂ²`. -/
theorem eq_of_point_eq_smul (hn : 3 ≤ n) {x y : Fin n ⊕ Fin n → ℝ} (hx : x ∈ polyhedron n)
    (hy : y ∈ polyhedron n) {c : ℝ} (hc : 0 ≤ c) (h : point x = (c : ℂ) • point y) :
    c = 1 ∧ x = y := by
  obtain ⟨hx, hx1, hx2⟩ := mem_polyhedron.mp hx
  obtain ⟨hy, hy1, hy2⟩ := mem_polyhedron.mp hy
  rw [← point_smul] at h
  have h1 := (existsUnique_isEdgeWeight hn _).unique ⟨hx1, rfl⟩
    ⟨isEdgeWeight_smul hy1 hc, (congr($h 0)).symm⟩
  have h2 := (existsUnique_isEdgeWeight hn _).unique ⟨hx2, rfl⟩
    ⟨isEdgeWeight_smul hy2 hc, (congr($h 1)).symm⟩
  have h3 : x = c • y := funext fun k => k.casesOn (congrFun h1) (congrFun h2)
  have h4 : c = 1 := by
    have := hx.2
    rw [h3] at this
    simpa [← Finset.mul_sum, hy.2] using this
  exact ⟨h4, by rw [h3, h4, one_smul]⟩

theorem isCompact_polyhedron : IsCompact (polyhedron n) := by
  refine Set.Finite.isCompact_biUnion (Set.toFinite _) fun s _ => ?_
  have : IsClosed {x : Fin n ⊕ Fin n → ℝ | ∀ i, i ∉ s → x i = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  exact (isCompact_stdSimplex ℝ _).inter_right this

/-- **The polyhedron of the triangulation is the three-sphere**, here in `ℂ²`, when there are three
vertices or more on each circle.  The vertices on the binding circle go to the corners of a regular
polygon in the first coordinate line, those on the other circle to the corners of a regular polygon
in the second one. -/
theorem exists_homeomorph (hn : 3 ≤ n) :
    ∃ e : polyhedron n ≃ₜ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ∀ x : polyhedron n, (e x : EuclideanSpace ℂ (Fin 2)) = (‖point x.1‖⁻¹ : ℂ) • point x.1 := by
  have h0 (x : polyhedron n) : ‖point x.1‖ ≠ 0 := fun h =>
    zero_ne_one (eq_of_point_eq_smul hn x.2 x.2 le_rfl (by simpa using h)).1
  let f (x : polyhedron n) : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨(‖point x.1‖⁻¹ : ℂ) • point x.1, by simp [norm_smul, h0 x]⟩
  have hf : Continuous f := by
    have h1 : Continuous fun x : polyhedron n => point x.1 :=
      continuous_point.comp continuous_subtype_val
    exact ((Complex.continuous_ofReal.comp h1.norm).inv₀
      (fun x => Complex.ofReal_ne_zero.mpr (h0 x)) |>.smul h1).subtype_mk _
  have hf' : Function.Bijective f := by
    constructor
    · intro x y h
      have h1 : (‖point x.1‖⁻¹ : ℂ) • point x.1 = (‖point y.1‖⁻¹ : ℂ) • point y.1 :=
        congrArg Subtype.val h
      refine Subtype.ext (eq_of_point_eq_smul hn x.2 y.2 (c := ‖point x.1‖ * ‖point y.1‖⁻¹)
        (by positivity) ?_).2
      rw [Complex.ofReal_mul, mul_smul, Complex.ofReal_inv, ← h1,
        smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (h0 x))]
    · intro v
      obtain ⟨u, ⟨hu, hu'⟩, -⟩ := existsUnique_isEdgeWeight hn (v.1 0)
      obtain ⟨w, ⟨hw, hw'⟩, -⟩ := existsUnique_isEdgeWeight hn (v.1 1)
      set x : Fin n ⊕ Fin n → ℝ := Sum.elim u w with hx
      have hxv : point x = v.1 := PiLp.ext (Fin.forall_fin_two.mpr ⟨hu', hw'⟩)
      have hx0 (k) : 0 ≤ x k := k.casesOn hu.nonneg hw.nonneg
      have hv : ‖v.1‖ = 1 := norm_eq_of_mem_sphere v
      have hs : 0 < ∑ k, x k := by
        refine (Finset.sum_nonneg fun k _ => hx0 k).lt_of_ne' fun h => ?_
        have h1 : x = (0 : ℝ) • x := funext fun k => by
          simpa using (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hx0 k).mp h k (Finset.mem_univ k)
        rw [h1, point_smul, Complex.ofReal_zero, zero_smul] at hxv
        simp [← hxv] at hv
      refine ⟨⟨(∑ k, x k)⁻¹ • x, mem_polyhedron.mpr ⟨⟨fun k => ?_, ?_⟩,
        isEdgeWeight_smul hu (by positivity), isEdgeWeight_smul hw (by positivity)⟩⟩,
        Subtype.ext ?_⟩
      · exact mul_nonneg (by positivity) (hx0 k)
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hs.ne'
      · change (‖point ((∑ k, x k)⁻¹ • x)‖⁻¹ : ℂ) • point ((∑ k, x k)⁻¹ • x) = v.1
        rw [point_smul, hxv, norm_smul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg
          (by positivity), inv_smul_smul₀]
        exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hs.ne')
  have := isCompact_iff_compactSpace.mp (isCompact_polyhedron (n := n))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf') hf, fun _ => rfl⟩

variable {G : Grid.Diagram n}

/-- The simplices of the link are all columns and all rows, and the edges from the columns to the
rows of their decorations. -/
theorem mem_link {s : Finset (Fin n ⊕ Fin n)} :
    s ∈ link G ↔ (∃ v, s = {v}) ∨ ∃ i j, (j = G.O i ∨ j = G.X i) ∧ s = {.inl i, .inr j} := by
  have key {a b : Fin n ⊕ Fin n} (hs : s.Nonempty) (h : s ⊆ {a, b}) :
      s = {a} ∨ s = {b} ∨ s = {a, b} := by
    exact_mod_cast (Set.Nonempty.subset_pair_iff_eq (s := (s : Set (Fin n ⊕ Fin n))) hs).mp
      fun x hx => by simpa using h hx
  constructor
  · rintro ⟨hs, _, ⟨i, rfl | rfl⟩, h⟩
    · exact (key hs h).elim (fun h => .inl ⟨_, h⟩) fun h =>
        h.elim (fun h => .inl ⟨_, h⟩) fun h => .inr ⟨i, _, .inl rfl, h⟩
    · exact (key hs h).elim (fun h => .inl ⟨_, h⟩) fun h =>
        h.elim (fun h => .inl ⟨_, h⟩) fun h => .inr ⟨i, _, .inr rfl, h⟩
  · rintro (⟨i | j, rfl⟩ | ⟨i, _, rfl | rfl, rfl⟩)
    · exact ⟨by simp, _, ⟨i, .inl rfl⟩, by simp⟩
    · exact ⟨by simp, _, ⟨G.O.symm j, .inl rfl⟩, by simp⟩
    · exact ⟨by simp, _, ⟨i, .inl rfl⟩, subset_rfl⟩
    · exact ⟨by simp, _, ⟨i, .inr rfl⟩, subset_rfl⟩

/-- The link is a subcomplex of the triangulation. -/
theorem link_le : link G ≤ triangulation n := by
  rintro s ⟨hs, _, ⟨i, rfl | rfl⟩, h⟩
  · exact mem_triangulation.mpr ⟨hs, i, G.O i, h.trans (by simp [Finset.insert_subset_iff])⟩
  · exact mem_triangulation.mpr ⟨hs, i, G.X i, h.trans (by simp [Finset.insert_subset_iff])⟩

/-- Two edges of the link meet at each vertex on the binding circle: they lie in the pages of the
`O` and of the `X` of the column. -/
theorem pair_mem_link {i j : Fin n} : {.inl i, .inr j} ∈ link G ↔ j = G.O i ∨ j = G.X i := by
  rw [mem_link]
  constructor
  · rintro (⟨v, h⟩ | ⟨i', j', h, h'⟩)
    · exact absurd (congrArg Finset.card h) (by simp)
    · have h1 : (Sum.inl i : Fin n ⊕ Fin n) ∈ ({.inl i', .inr j'} : Finset (Fin n ⊕ Fin n)) :=
        h' ▸ by simp
      have h2 : (Sum.inr j : Fin n ⊕ Fin n) ∈ ({.inl i', .inr j'} : Finset (Fin n ⊕ Fin n)) :=
        h' ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, or_false, false_or] at h1 h2
      rwa [h1, h2]
  · exact fun h => .inr ⟨i, j, h, rfl⟩

/-- In the grid diagram of grid number two with the `O`s on the diagonal, which presents the unknot,
the column `0` is joined to both rows. -/
theorem pair_mem_link_unknot :
    {.inl 0, .inr 0} ∈ link (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2) ∧
      {.inl 0, .inr 1} ∈ link (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2) :=
  ⟨pair_mem_link.mpr (.inl rfl), pair_mem_link.mpr (.inr rfl)⟩

/-- Every page with a centre `Sum.inr j` contains one arc, which joins two different vertices on the
binding circle: the columns of the `O` and of the `X` of row `j`. -/
theorem page (j : Fin n) :
    {i | {.inl i, .inr j} ∈ link G} = {G.O.symm j, G.X.symm j} ∧ G.O.symm j ≠ G.X.symm j := by
  refine ⟨Set.ext fun i => ?_, fun h => G.O_ne_X (G.O.symm j) ?_⟩
  · simp only [Set.mem_ofPred_eq, pair_mem_link, Set.mem_insert_iff, Set.mem_singleton_iff,
      Equiv.eq_symm_apply, eq_comm]
  · rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]

/-- The component of the link on which a vertex lies. -/
def comp (G : Grid.Diagram n) : Fin n ⊕ Fin n → G.Component :=
  Sum.elim G.comp fun j => G.comp (G.O.symm j)

/-- Two vertices of the link can be joined by edges exactly when they lie on the same component of
the link of the grid diagram. -/
theorem reflTransGen_iff {v w : Fin n ⊕ Fin n} :
    Relation.ReflTransGen (fun v w => {v, w} ∈ link G) v w ↔ comp G v = comp G w := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | @tail x y _ h ih =>
      refine ih.trans ?_
      have hX (i : Fin n) : G.comp i = G.comp (G.O.symm (G.X i)) := by
        rw [← G.comp_X_symm, Equiv.symm_apply_apply]
      have hO (i : Fin n) : G.comp i = G.comp (G.O.symm (G.O i)) := by
        rw [Equiv.symm_apply_apply]
      rcases mem_link.mp h with ⟨v, h⟩ | ⟨i, j, hj, h⟩
      · have hx : x = v := Finset.mem_singleton.mp (h ▸ by simp)
        have hy : y = v := Finset.mem_singleton.mp (h ▸ by simp)
        rw [hx, hy]
      · have hij : comp G (.inl i) = comp G (.inr j) := by
          rcases hj with rfl | rfl
          exacts [hO i, hX i]
        have hx : x ∈ ({.inl i, .inr j} : Finset (Fin n ⊕ Fin n)) := h ▸ by simp
        have hy : y ∈ ({.inl i, .inr j} : Finset (Fin n ⊕ Fin n)) := h ▸ by simp
        rcases Finset.mem_insert.mp hx with rfl | hx <;>
          rcases Finset.mem_insert.mp hy with rfl | hy
        · rfl
        · rwa [Finset.mem_singleton.mp hy]
        · rw [Finset.mem_singleton.mp hx, hij]
        · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  · intro h
    have hnext (i : Fin n) :
        Relation.ReflTransGen (fun v w => {v, w} ∈ link G) (.inl i) (.inl (G.next i)) := by
      refine .head (b := .inr (G.O i)) (pair_mem_link.mpr (.inl rfl)) (.single ?_)
      rw [Finset.pair_comm, pair_mem_link, G.next_apply, Equiv.apply_symm_apply]
      exact .inr rfl
    have hpow (i : Fin n) (m : ℕ) :
        Relation.ReflTransGen (fun v w => {v, w} ∈ link G) (.inl i) (.inl ((G.next ^ m) i)) := by
      induction m with
      | zero => exact .refl
      | succ m ih => exact ih.trans (by rw [pow_succ']; exact hnext _)
    have hcol (v : Fin n ⊕ Fin n) : ∃ i, comp G v = G.comp i ∧ {v, .inl i} ∈ link G := by
      rcases v with i | j
      · exact ⟨i, rfl, mem_link.mpr (.inl ⟨_, Finset.pair_eq_singleton _⟩)⟩
      · refine ⟨G.O.symm j, rfl, ?_⟩
        rw [Finset.pair_comm, pair_mem_link, Equiv.apply_symm_apply]
        exact .inl rfl
    obtain ⟨i, hi, hvi⟩ := hcol v
    obtain ⟨k, hk, hwk⟩ := hcol w
    obtain ⟨m, rfl⟩ := (G.comp_eq_comp_iff.mp (hi.symm.trans (h.trans hk))).exists_nat_pow_eq
    exact .head hvi ((hpow i m).tail (by rwa [Finset.pair_comm]))

end Published2.ArcPresentation.Sanity
