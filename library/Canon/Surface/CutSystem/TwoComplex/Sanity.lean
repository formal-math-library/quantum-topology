/-
Tests for two-dimensional complexes.
-/
import Canon.Combinatorics.WalkHomotopy.Sanity
import Canon.Surface.CutSystem.TwoComplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Cycle
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests for two-dimensional complexes

* One graph, the triangle, carries different complexes: the circle, without two-cells; the disc,
  with a two-cell round the triangle; the projective plane, whose two-cell runs round it twice.
  Only the disc is simply connected, and in the projective plane the triangle has order two.
* The two-skeleton of a simplex, with a two-cell round every triangle, is simply connected.
* Homotopy of paths does not depend on the boundary walks by which a two-cell is listed, and nor
  does the number of two-cells: the triangle listed in both senses bounds one disc.
* The circle, the disc, the projective plane, the boundary of the tetrahedron, which is a sphere,
  and a torus made of squares have the right Euler characteristics.
* The boundaries of the two-cells and the graph determine the complex, up to the choice of the walks
  by which the two-cells are listed.  They determine the second homology group, which is infinite
  cyclic for the sphere and zero for the disc and the projective plane.
* A constant walk may be the boundary of a two-cell, which then makes a sphere of one vertex.
* A complex is a graph with any choice of closed walks: the graph need not be connected, a two-cell
  may have any number of sides and pass a vertex more than once, and there may be infinitely many
  two-cells at a vertex.
-/

namespace Surface.TwoComplexSanity

open SimpleGraph SimpleGraph.WalkHomotopySanity

variable {V : Type*}

/-! ### Examples -/

/-- The circle: a triangle without two-cells. -/
def circle : TwoComplex (Fin 3) where
  toSimpleGraph := ⊤
  cells _ := ∅

/-- The disc: a triangle with a two-cell round it. -/
def disc : TwoComplex (Fin 3) where
  toSimpleGraph := ⊤
  cells := oneCell

/-- The projective plane: a triangle with a two-cell that runs round it twice. -/
def projectivePlane : TwoComplex (Fin 3) where
  toSimpleGraph := ⊤
  cells := doubleCell

/-- The two-skeleton of the simplex with the vertices `V`. -/
def simplex (V : Type*) : TwoComplex V where
  toSimpleGraph := ⊤
  cells := triangles V

/-- Example. The disc is simply connected. -/
theorem isSimplyConnectedWith_disc : disc.IsSimplyConnectedWith disc.cells :=
  isSimplyConnectedWith_oneCell

/-- Example. The two-skeleton of a simplex is simply connected. -/
theorem isSimplyConnectedWith_simplex [Nonempty V] :
    (simplex V).IsSimplyConnectedWith (simplex V).cells :=
  WalkHomotopySanity.isSimplyConnectedWith_simplex V

/-- Non-example. The circle is not simply connected. -/
theorem not_isSimplyConnectedWith_circle : ¬ circle.IsSimplyConnectedWith circle.cells :=
  not_isSimplyConnectedWith_triangle

/-- Non-example. The projective plane is not simply connected, but twice round the triangle is a
trivial loop. -/
theorem not_isSimplyConnectedWith_projectivePlane :
    ¬ projectivePlane.IsSimplyConnectedWith projectivePlane.cells ∧
      WalkHomotopic projectivePlane.cells (loop.append loop) .nil :=
  not_isSimplyConnectedWith_doubleCell

/-- **A loop of order two**: two-cells on the triangle can make a loop that is not trivial but
becomes so when it is run twice, as on the projective plane. -/
theorem exists_loop_of_order_two : ∃ K : TwoComplex (Fin 3), K.toSimpleGraph = ⊤ ∧
    ∃ p : K.Walk 0 0, ¬ WalkHomotopic K.cells p .nil ∧ WalkHomotopic K.cells (p.append p) .nil := by
  refine ⟨projectivePlane, rfl, loop, fun h => ?_, not_isSimplyConnectedWith_projectivePlane.2⟩
  have hF : ∀ u, ∀ c ∈ doubleCell u, (6 : ℤ) ∣ winding c := by
    intro u c (hc : c.support = _)
    obtain rfl : u = 0 := (List.cons.inj ((Walk.cons_tail_support c).trans
      (hc.trans (Walk.cons_tail_support _).symm))).1
    rw [Walk.ext_support hc]
    simp [winding, loop, step, Walk.cons_append]
  simpa [winding, loop, step] using dvd_winding_sub_of_homotopic hF h

/-- The two-cells belong to the complex: circle and disc have one graph and are different. -/
theorem toSimpleGraph_circle_eq_disc_and_ne :
    circle.toSimpleGraph = disc.toSimpleGraph ∧ circle ≠ disc :=
  ⟨rfl, fun h => not_isSimplyConnectedWith_circle (h ▸ isSimplyConnectedWith_disc)⟩

/-- The graph does not determine the complex. -/
theorem not_injective_toSimpleGraph :
    ¬ Function.Injective (TwoComplex.toSimpleGraph : TwoComplex (Fin 3) → SimpleGraph (Fin 3)) :=
  fun h => toSimpleGraph_circle_eq_disc_and_ne.2 (h toSimpleGraph_circle_eq_disc_and_ne.1)

/-! ### The boundary walks of a two-cell -/

/-- The complex `K` with every two-cell listed by all its boundary walks: from any vertex on the
boundary and in either sense. -/
def turned (K : TwoComplex V) : TwoComplex V where
  toSimpleGraph := K.toSimpleGraph
  cells v := {c | ∃ (u : V) (p : K.Walk v u) (q : K.Walk u v), c = p.append q ∧
    (q.append p ∈ K.cells u ∨ (q.append p).reverse ∈ K.cells u)}

/-- It makes no difference for the homotopy of paths by how many of its boundary walks a two-cell is
listed. -/
theorem walkHomotopic_turned_iff (K : TwoComplex V) {u v : V} (p q : K.Walk u v) :
    WalkHomotopic (turned K).cells p q ↔ WalkHomotopic K.cells p q := by
  constructor
  · intro h
    induction h with
    | refl p => exact .refl p
    | symm _ h => exact h.symm
    | trans _ _ h h' => exact h.trans h'
    | backtrack p h q => exact .backtrack p h q
    | cell p hc q =>
      obtain ⟨w, r, s, rfl, hc | hc⟩ := hc
      · exact append_left p (append_right (cell_rotate_nil hc) q)
      · rw [Walk.reverse_append] at hc
        have := reverse_congr (cell_rotate_nil hc)
        rw [Walk.reverse_append, Walk.reverse_reverse, Walk.reverse_reverse] at this
        exact append_left p (append_right this q)
  · refine mono (F := K.cells) (F' := (turned K).cells) fun w c hc => ?_
    exact ⟨w, .nil, c, rfl, .inl (by rwa [Walk.append_nil])⟩

/-! ### The number of two-cells -/

/-- The vertices that a closed walk passes, one for each step; a constant walk passes one vertex. -/
def passed {G : SimpleGraph V} : {u v : V} → G.Walk u v → List V
  | u, _, .nil => [u]
  | _, _, .cons _ p => p.support

/-- The boundary of a two-cell: the vertices that a closed walk passes, in cyclic order and in
either sense. -/
def boundary {G : SimpleGraph V} {v : V} (c : G.Walk v v) : Sym2 (Cycle V) :=
  s((passed c : Cycle V), ((passed c).reverse : Cycle V))

/-- The boundary does not depend on the vertex at which the walk begins. -/
theorem boundary_append_comm {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (q : G.Walk v u) :
    boundary (p.append q) = boundary (q.append p) := by
  cases p with
  | nil => rw [Walk.nil_append, Walk.append_nil]
  | cons h p =>
    cases q with
    | nil => rw [Walk.nil_append, Walk.append_nil]
    | cons h' q =>
      simp only [boundary, Walk.cons_append, passed, Walk.support_append, Walk.support_cons,
        List.tail_cons, List.reverse_append]
      exact congrArg₂ (fun a b : Cycle V => s(a, b)) (Cycle.coe_eq_coe.2 List.isRotated_append)
        (Cycle.coe_eq_coe.2 List.isRotated_append)

/-- A walk and its reverse pass the same vertices, in opposite cyclic orders. -/
theorem isRotated_passed_reverse {G : SimpleGraph V} {v : V} (c : G.Walk v v) :
    passed c.reverse ~r (passed c).reverse := by
  have h0 : ∀ {u w : V} (c : G.Walk u w), ¬ c.Nil → passed c = c.support.tail := fun c hc => by
    cases c with
    | nil => exact absurd .nil hc
    | cons h p => rfl
  cases c with
  | nil => exact .refl _
  | cons h p =>
    rw [h0 _ (Walk.nil_reverse.not.2 Walk.not_nil_cons), Walk.support_reverse, List.tail_reverse,
      Walk.support_cons, List.dropLast_cons_of_ne_nil p.support_ne_nil]
    refine List.IsRotated.reverse ?_
    change _ ~r p.support
    conv_rhs => rw [← p.dropLast_support_concat]
    exact List.isRotated_append (l := [v])

/-- The boundary does not depend on the sense of the walk. -/
theorem boundary_reverse {G : SimpleGraph V} {v : V} (c : G.Walk v v) :
    boundary c.reverse = boundary c := by
  have h := isRotated_passed_reverse c
  rw [boundary, Sym2.eq_swap]
  exact congrArg₂ (fun a b : Cycle V => s(a, b))
    (Cycle.coe_eq_coe.2 ((List.reverse_reverse (passed c)) ▸ h.reverse)) (Cycle.coe_eq_coe.2 h)

/-- Closed walks that pass the same vertices in the same order have the same boundary. -/
theorem boundary_eq_of_support_eq {G : SimpleGraph V} {v w : V} {c : G.Walk v v} {d : G.Walk w w}
    (h : c.support = d.support) : boundary c = boundary d := by
  obtain rfl : v = w := (List.cons.inj ((c.cons_tail_support.trans h).trans
    d.cons_tail_support.symm)).1
  rw [Walk.ext_support h]

/-- The two-cells of a complex, one for each boundary. -/
def twoCells (K : TwoComplex V) : Set (Sym2 (Cycle V)) :=
  {b | ∃ v, ∃ c ∈ K.cells v, boundary c = b}

/-- Property. However many of its boundary walks are listed, a two-cell is counted once. -/
theorem twoCells_turned (K : TwoComplex V) : twoCells (turned K) = twoCells K := by
  ext b
  constructor
  · rintro ⟨v, _, ⟨u, p, q, rfl, h | h⟩, rfl⟩
    · exact ⟨u, _, h, boundary_append_comm q p⟩
    · exact ⟨u, _, h, (boundary_reverse _).trans (boundary_append_comm q p)⟩
  · rintro ⟨v, c, hc, rfl⟩
    exact ⟨v, c, ⟨v, .nil, c, rfl, .inl (by rwa [Walk.append_nil])⟩, rfl⟩

/-- The Euler characteristic of a finite complex: vertices less edges plus two-cells. -/
noncomputable def eulerChar {n : ℕ} (K : TwoComplex (Fin n)) : ℤ :=
  n - K.edgeSet.ncard + (twoCells K).ncard

theorem ncard_edgeSet_top (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  rw [Set.ncard_eq_toFinset_card', ← edgeFinset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- Value. The circle has Euler characteristic `0`, the disc and the projective plane `1`. -/
theorem eulerChar_triangle :
    eulerChar circle = 0 ∧ eulerChar disc = 1 ∧ eulerChar projectivePlane = 1 := by
  have h0 : twoCells circle = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hc, _⟩ => hc
  have h1 : twoCells disc = {boundary loop} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, loop, rfl, rfl⟩, ?_⟩
    rintro _ ⟨v, c, hc, rfl⟩
    exact boundary_eq_of_support_eq hc
  have h2 : twoCells projectivePlane = {boundary (loop.append loop)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, _, rfl, rfl⟩, ?_⟩
    rintro _ ⟨v, c, hc, rfl⟩
    exact boundary_eq_of_support_eq hc
  have he : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := ncard_edgeSet_top 3
  refine ⟨?_, ?_, ?_⟩
  · rw [eulerChar, h0, Set.ncard_empty]
    exact congrArg (fun k : ℕ => (3 : ℤ) - k + 0) he
  · rw [eulerChar, h1, Set.ncard_singleton]
    exact congrArg (fun k : ℕ => (3 : ℤ) - k + 1) he
  · rw [eulerChar, h2, Set.ncard_singleton]
    exact congrArg (fun k : ℕ => (3 : ℤ) - k + 1) he

/-- Value. The boundary of the tetrahedron is a sphere: it has four two-cells, each listed by six
walks, and Euler characteristic `2`. -/
theorem eulerChar_tetrahedron :
    (twoCells (simplex (Fin 4))).ncard = 4 ∧ eulerChar (simplex (Fin 4)) = 2 := by
  have h : twoCells (simplex (Fin 4)) = ((Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 =>
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1).image fun t =>
        s(([t.2.1, t.2.2, t.1] : Cycle (Fin 4)), ([t.1, t.2.2, t.2.1] : Cycle (Fin 4))) :
          Finset (Sym2 (Cycle (Fin 4)))) := by
    ext b
    simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, c, hc, rfl⟩
      have hc : c.length = 3 := hc
      match c, hc with
      | .cons (v := a) h (.cons (v := b) h' (.cons h'' .nil)), _ =>
        exact ⟨(v, a, b), ⟨h.ne, h'.ne, h''.ne⟩, rfl⟩
    · rintro ⟨⟨v, a, b⟩, ⟨h, h', h''⟩, rfl⟩
      exact ⟨v, .cons h (.cons h' (.cons h'' .nil)), rfl, rfl⟩
  have h4 : (twoCells (simplex (Fin 4))).ncard = 4 := by
    rw [h, Set.ncard_coe_finset]
    decide
  refine ⟨h4, ?_⟩
  rw [eulerChar, h4]
  exact congrArg (fun k : ℕ => (4 : ℤ) - k + 4) (ncard_edgeSet_top 4)

/-- Value. One triangle listed in both senses bounds one two-cell, not two. -/
theorem eulerChar_turned_disc : eulerChar (turned disc) = 1 := by
  rw [eulerChar, twoCells_turned]
  exact eulerChar_triangle.2.1

/-- The sphere with one vertex, whose two-cell is attached along the constant path. -/
def onePointSphere : TwoComplex Unit where
  toSimpleGraph := ⊥
  cells _ := {.nil}

/-! ### No further conditions -/

/-- The boundary of a two-cell may be a constant path. -/
theorem exists_nil_mem_cells : ∃ K : TwoComplex Unit, .nil ∈ K.cells () :=
  ⟨onePointSphere, rfl⟩

/-- A complex is a graph with a set of closed walks at every vertex, and nothing else. -/
def equivSigma : TwoComplex V ≃ (G : SimpleGraph V) × ∀ v, Set (G.Walk v v) where
  toFun K := ⟨K.toSimpleGraph, K.cells⟩
  invFun K := ⟨K.1, K.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A complex need not be connected. -/
theorem exists_not_connected : ∃ K : TwoComplex (Fin 2), ¬ K.Connected :=
  ⟨⟨⊥, fun _ => ∅⟩, fun h => by simpa using h.preconnected 0 1⟩

/-- The boundary of a two-cell may pass a vertex twice and need not have three sides: so it is in
the projective plane. -/
theorem exists_mem_cells_not_nodup : ∃ (K : TwoComplex (Fin 3)) (p : K.Walk 0 0),
    p ∈ K.cells 0 ∧ ¬ p.support.tail.Nodup ∧ p.length ≠ 3 :=
  ⟨projectivePlane, loop.append loop, rfl, by decide, by decide⟩

/-- A complex stands for its graph where a graph is expected. -/
theorem coe_eq_toSimpleGraph (K : TwoComplex V) : (K : SimpleGraph V) = K.toSimpleGraph :=
  rfl

end Surface.TwoComplexSanity

namespace Supplements.TwoComplexSanity

open SimpleGraph Surface Surface.TwoComplexSanity WalkHomotopySanity

variable {V : Type*} {G : SimpleGraph V}

/-! ### Which two-cells there are -/

/-- Closed walks that pass the same vertices in the same cyclic order begin at different points of
one boundary. -/
theorem exists_append_of_isRotated {v w : V} {c : G.Walk v v} {d : G.Walk w w}
    (h : passed c ~r passed d) :
    ∃ (p : G.Walk v w) (q : G.Walk w v), c = p.append q ∧ d = q.append p := by
  have hnil {x : V} (e : G.Walk x x) (he : (passed e).length = 1) : e.Nil := by
    cases e with
    | nil => exact .nil
    | cons a p =>
      cases p with
      | nil => exact absurd a G.irrefl
      | cons b p => simp [passed] at he
  by_cases hc : c.Nil
  · have hd := hnil d (h.perm.length_eq.symm.trans (by rw [hc.eq_nil]; rfl))
    rw [hc.eq_nil, hd.eq_nil] at h
    obtain rfl : v = w := by simpa [passed] using h.perm
    exact ⟨.nil, .nil, hc.eq_nil, hd.eq_nil⟩
  have hd : ¬ d.Nil := fun hd => hc (hnil c (h.perm.length_eq.trans (by rw [hd.eq_nil]; rfl)))
  have hpassed {x : V} (e : G.Walk x x) (he : ¬ e.Nil) : passed e = e.support.tail := by
    cases e with
    | nil => exact absurd .nil he
    | cons a p => rfl
  have hlast {x : V} (e : G.Walk x x) (he : e.support.tail ≠ []) : e.support.tail.getLast he = x :=
    (List.getLast_tail _).trans e.getLast_support
  rw [hpassed c hc, hpassed d hd] at h
  obtain ⟨n, hn, h⟩ := List.isRotated_iff_mod.1 h
  obtain ⟨u, p, q, rfl, hp⟩ : ∃ (u : V) (p : G.Walk v u) (q : G.Walk u v), c = p.append q ∧
      p.support.tail.length = n :=
    ⟨_, c.take n, c.drop n, (c.append_take_drop_eq n).symm, by simpa using hn⟩
  rw [Walk.tail_support_append, ← hp, List.rotate_append_length_eq, ← Walk.tail_support_append] at h
  have hne : (q.append p).support.tail ≠ [] := by
    simpa [and_comm, ← List.length_eq_zero_iff, ← Walk.length_eq_zero_iff] using hc
  obtain rfl : u = w := by
    rw [← hlast _ hne, ← hlast d (h ▸ hne)]
    simp only [h]
  exact ⟨p, q, rfl, Walk.ext_support
    (by rw [← Walk.cons_tail_support, ← Walk.cons_tail_support (q.append p), h])⟩

/-- Closed walks with the same boundary differ by the vertex at which they begin and by the sense in
which they run. -/
theorem exists_append_of_boundary_eq {v w : V} {c : G.Walk v v} {d : G.Walk w w}
    (h : boundary c = boundary d) : ∃ (p : G.Walk v w) (q : G.Walk w v),
      c = p.append q ∧ (q.append p = d ∨ (q.append p).reverse = d) := by
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨p, q, hp, hq⟩ := exists_append_of_isRotated (Cycle.coe_eq_coe.1 h)
    exact ⟨p, q, hp, .inl hq.symm⟩
  · obtain ⟨p, q, hp, hq⟩ := exists_append_of_isRotated (d := d.reverse)
      ((Cycle.coe_eq_coe.1 h).trans (isRotated_passed_reverse d).symm)
    exact ⟨p, q, hp, .inr (by rw [← hq, Walk.reverse_reverse])⟩

/-- **Which two-cells there are**: a complex is its graph with the set of the boundaries of its
two-cells, up to the choice of the walks by which these are listed. -/
theorem turned_eq_turned_iff {F F' : ∀ v, Set (G.Walk v v)} :
    turned ⟨G, F⟩ = turned ⟨G, F'⟩ ↔ twoCells ⟨G, F⟩ = twoCells ⟨G, F'⟩ := by
  have key : ∀ {F F' : ∀ v, Set (G.Walk v v)}, twoCells ⟨G, F⟩ = twoCells ⟨G, F'⟩ →
      ∀ v, (turned ⟨G, F⟩).cells v ⊆ (turned ⟨G, F'⟩).cells v := by
    intro F F' h v c hc
    obtain ⟨w, d, hd, hdc⟩ : boundary c ∈ twoCells ⟨G, F'⟩ := by
      rw [← h, ← twoCells_turned]
      exact ⟨v, c, hc, rfl⟩
    obtain ⟨p, q, rfl, rfl | rfl⟩ := exists_append_of_boundary_eq hdc.symm
    · exact ⟨w, p, q, rfl, .inl hd⟩
    · exact ⟨w, p, q, rfl, .inr hd⟩
  refine ⟨fun h => ?_, fun h => congrArg (TwoComplex.mk G) (funext fun v =>
    (key h v).antisymm (key h.symm v))⟩
  rw [← twoCells_turned, h, twoCells_turned]

/-- The Euler characteristic does not depend on the walks by which the two-cells are listed. -/
theorem eulerChar_turned {n : ℕ} (K : TwoComplex (Fin n)) : eulerChar (turned K) = eulerChar K := by
  rw [eulerChar, twoCells_turned]
  rfl

/-! ### The second homology group -/

section Homology

variable [DecidableEq V]

/-- How often a walk runs from `a` to `b`, less how often it runs from `b` to `a`. -/
def flow : {u v : V} → G.Walk u v → V → V → ℤ
  | _, _, .nil, _, _ => 0
  | u, _, .cons (v := w) _ p, a, b =>
    (if u = a ∧ w = b then 1 else 0) - (if u = b ∧ w = a then 1 else 0) + flow p a b

theorem flow_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) (a b : V) :
    flow (p.append q) a b = flow p a b + flow q a b := by
  induction p with
  | nil => simp [flow]
  | cons h p ih => simp [flow, ih, add_assoc]

theorem flow_reverse {u v : V} (p : G.Walk u v) (a b : V) : flow p.reverse a b = -flow p a b := by
  induction p with
  | nil => simp [flow]
  | cons h p ih =>
    rw [Walk.reverse_cons, flow_append, ih]
    simp only [flow, and_comm]
    ring

/-- Walks with the same boundary have the same flow, up to the sign. -/
theorem exists_flow_eq {v w : V} {c : G.Walk v v} {d : G.Walk w w}
    (h : boundary c = boundary d) : ∃ ε : ℤ, ε * ε = 1 ∧ ∀ a b, flow d a b = ε * flow c a b := by
  obtain ⟨p, q, rfl, rfl | rfl⟩ := exists_append_of_boundary_eq h
  · exact ⟨1, rfl, fun a b => by rw [flow_append, flow_append]; ring⟩
  · exact ⟨-1, rfl, fun a b => by rw [flow_reverse, flow_append, flow_append]; ring⟩

/-- The second homology group of a complex whose two-cells have the boundary walks `c i`: the
combinations of two-cells in which every edge cancels. -/
def secondHomology {ι : Type*} [Fintype ι] (c : ι → Σ v, G.Walk v v) : AddSubgroup (ι → ℤ) where
  carrier := {f | ∀ a b, ∑ i, f i * flow (c i).2 a b = 0}
  add_mem' hf hg a b := by simp [add_mul, Finset.sum_add_distrib, hf a b, hg a b]
  zero_mem' a b := by simp
  neg_mem' hf a b := by simp [hf a b]

/-- The walks `c i` run once round every two-cell of `K`. -/
def IsListing (K : TwoComplex V) {ι : Type*} (c : ι → Σ v, K.Walk v v) : Prop :=
  Set.BijOn (fun i => boundary (c i).2) Set.univ (twoCells K)

/-- **The second homology group** does not depend on the walks by which the two-cells are listed. -/
theorem nonempty_secondHomology_equiv {K : TwoComplex V} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c : ι → Σ v, K.Walk v v} {d : κ → Σ v, K.Walk v v} (hc : IsListing K c) (hd : IsListing K d) :
    Nonempty (secondHomology c ≃+ secondHomology d) := by
  let e : ι ≃ κ := ((Equiv.Set.univ ι).symm.trans hc.equiv).trans
    ((Equiv.Set.univ κ).symm.trans hd.equiv).symm
  have he : ∀ i, boundary (c i).2 = boundary (d (e i)).2 := fun i =>
    (congrArg Subtype.val (((Equiv.Set.univ κ).symm.trans hd.equiv).apply_symm_apply
      (((Equiv.Set.univ ι).symm.trans hc.equiv) i))).symm
  choose ε hε hf using fun i => exists_flow_eq (he i)
  let E : (ι → ℤ) ≃+ (κ → ℤ) :=
    { toFun := fun f k => ε (e.symm k) * f (e.symm k)
      invFun := fun f i => ε i * f (e i)
      left_inv := fun f => funext fun i => by simp [← mul_assoc, hε]
      right_inv := fun f => funext fun k => by simp [← mul_assoc, hε]
      map_add' := fun f g => funext fun k => by simp [mul_add] }
  have hE : (secondHomology c).map E.toAddMonoidHom = secondHomology d := by
    ext g
    obtain ⟨f, rfl⟩ := E.surjective g
    rw [AddSubgroup.mem_map_equiv, E.symm_apply_apply]
    refine forall₂_congr fun a b => ?_
    rw [← e.sum_comp]
    refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun i _ => ?_))
    change _ = ε (e.symm (e i)) * f (e.symm (e i)) * _
    rw [e.symm_apply_apply, hf]
    linear_combination -(f i * flow (c i).2 a b) * hε i
  exact ⟨(E.addSubgroupMap _).trans (AddEquiv.addSubgroupCongr hE)⟩

end Homology

/-- Value. The disc and the projective plane have no second homology. -/
theorem secondHomology_disc_and_projectivePlane :
    (IsListing disc (fun _ : Unit => ⟨0, loop⟩) ∧
      secondHomology (G := disc.toSimpleGraph) (fun _ : Unit => ⟨0, loop⟩) = ⊥) ∧
    IsListing projectivePlane (fun _ : Unit => ⟨0, loop.append loop⟩) ∧
      secondHomology (G := projectivePlane.toSimpleGraph) (fun _ : Unit => ⟨0, loop.append loop⟩) =
        ⊥ := by
  have key : ∀ (K : TwoComplex (Fin 3)) (l : K.Walk 0 0), flow l 0 1 ≠ 0 → l ∈ K.cells 0 →
      (∀ v, ∀ c ∈ K.cells v, c.support = l.support) → IsListing K (fun _ : Unit => ⟨0, l⟩) ∧
        secondHomology (G := K.toSimpleGraph) (fun _ : Unit => ⟨0, l⟩) = ⊥ := by
    intro K l h0 hm hc
    refine ⟨⟨fun _ _ => ⟨_, _, hm, rfl⟩, Set.injOn_of_subsingleton _ _, ?_⟩,
      (AddSubgroup.eq_bot_iff_forall _).2 fun f hf => funext fun i => ?_⟩
    · rintro _ ⟨v, c, h, rfl⟩
      exact ⟨(), trivial, boundary_eq_of_support_eq (hc v c h).symm⟩
    · simpa [h0] using hf 0 1
  exact ⟨key disc loop (by decide) rfl fun _ _ h => h,
    key projectivePlane (loop.append loop) (by decide) rfl fun _ _ h => h⟩

/-- The four triangles of the tetrahedron, run round in the sense in which they bound it. -/
def faces : Fin 4 → Σ v, (simplex (Fin 4)).Walk v v :=
  let t (a b c : Fin 4) (h : a ≠ b ∧ b ≠ c ∧ c ≠ a) : (simplex (Fin 4)).Walk a a :=
    .cons (v := b) h.1 (.cons (v := c) h.2.1 (.cons (v := a) h.2.2 .nil))
  ![⟨1, t 1 2 3 (by decide)⟩, ⟨0, t 0 3 2 (by decide)⟩, ⟨0, t 0 1 3 (by decide)⟩,
    ⟨0, t 0 2 1 (by decide)⟩]

/-- Value. The boundary of the tetrahedron has the second homology of a sphere: the multiples of the
sum of its triangles. -/
theorem secondHomology_tetrahedron : IsListing (simplex (Fin 4)) faces ∧
    ∀ f, f ∈ secondHomology faces ↔ ∀ i, f i = f 0 := by
  refine ⟨?_, fun f => ⟨fun h => ?_, fun h a b => ?_⟩⟩
  · have hm : ∀ i, boundary (faces i).2 ∈ twoCells (simplex (Fin 4)) := fun i =>
      ⟨_, _, by fin_cases i <;> exact rfl, rfl⟩
    have hi : Function.Injective fun i => boundary (faces i).2 := by
      unfold faces
      decide
    refine ⟨fun i _ => hm i, hi.injOn, ?_⟩
    rw [Set.SurjOn, Set.image_univ]
    refine (Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.2 hm) ?_
      (Set.finite_of_ncard_pos ?_)).ge <;> rw [eulerChar_tetrahedron.1]
    · rw [← Set.image_univ, Set.ncard_image_of_injective _ hi, Set.ncard_univ]
      simp
    · exact Nat.succ_pos 3
  · have h1 := h 2 3
    have h2 := h 1 3
    have h3 := h 1 2
    simp [Fin.sum_univ_succ, faces, flow] at h1 h2 h3
    intro i
    fin_cases i <;> simp <;> omega
  · have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_succ, faces, flow] <;> omega

/-! ### Spheres with one vertex -/

/-- One sphere at each of `n` vertices: a two-cell with constant boundary. -/
def spheres (n : ℕ) : TwoComplex (Fin n) where
  toSimpleGraph := ⊥
  cells _ := {.nil}

/-- Value. A two-cell with constant boundary makes a sphere of its vertex: `n` spheres have Euler
characteristic `2 n`, and every combination of their two-cells is a class of second homology. -/
theorem spheres_values (n : ℕ) : eulerChar (spheres n) = 2 * n ∧
    IsListing (spheres n) (fun v => ⟨v, .nil⟩) ∧
      secondHomology (G := (spheres n).toSimpleGraph) (fun v => ⟨v, .nil⟩) = ⊤ := by
  have hi : Function.Injective fun v : Fin n => boundary (.nil : (spheres n).Walk v v) := by
    intro v w h
    obtain ⟨p, -, -, -⟩ := exists_append_of_boundary_eq h
    cases p with
    | nil => rfl
    | cons h p => exact h.elim
  have hc : twoCells (spheres n) = Set.range fun v => boundary (.nil : (spheres n).Walk v v) := by
    ext b
    constructor
    · rintro ⟨v, c, hc, rfl⟩
      obtain rfl : c = .nil := hc
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, _, rfl, rfl⟩
  refine ⟨?_, ⟨fun v _ => ⟨v, _, rfl, rfl⟩, hi.injOn, fun b hb => ?_⟩, ?_⟩
  · have he : (spheres n).edgeSet = ∅ := edgeSet_bot
    rw [eulerChar, he, Set.ncard_empty, hc, ← Set.image_univ, Set.ncard_image_of_injective _ hi,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    ring
  · rw [hc] at hb
    exact hb.imp fun v hv => ⟨trivial, hv⟩
  · exact eq_top_iff.2 fun f _ a b => by simp [flow]

/-! ### A torus made of squares -/

/-- The vertex to the right of `v` in a grid of three rows and three columns whose opposite sides
are joined. -/
def right (v : Fin 9) : Fin 9 :=
  if v.1 % 3 = 2 then v - 2 else v + 1

/-- The grid on the torus: `v + 3` lies above `v`. -/
def grid : SimpleGraph (Fin 9) :=
  .fromRel fun v w => w = right v ∨ w = v + 3

/-- Once round the square to the right of `v` and above it. -/
def square (v : Fin 9) : grid.Walk v v :=
  have h1 : ∀ v, grid.Adj v (right v) := by unfold grid; decide
  have h2 : ∀ v, grid.Adj v (v + 3) := by unfold grid; decide
  have h3 : right (v + 3) = right v + 3 := by revert v; decide
  .cons (h1 v) (.cons (h2 _) (.cons (h3 ▸ (h1 (v + 3)).symm) (.cons (h2 v).symm .nil)))

/-- The torus: the grid with a two-cell on every square. -/
def torus : TwoComplex (Fin 9) where
  toSimpleGraph := grid
  cells v := {square v}

/-- Value. The torus has eighteen edges and nine squares, so its Euler characteristic is `0`. -/
theorem eulerChar_torus : eulerChar torus = 0 := by
  have h1 : torus.edgeSet.ncard = 18 := by
    change (SimpleGraph.fromRel _).edgeSet.ncard = 18
    rw [Set.ncard_eq_toFinset_card']
    decide
  have h2 : twoCells torus = ((Finset.univ.image fun v => boundary (square v) :
      Finset (Sym2 (Cycle (Fin 9)))) : Set (Sym2 (Cycle (Fin 9)))) := by
    ext b
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    constructor
    · rintro ⟨v, c, hc, rfl⟩
      obtain rfl : c = square v := hc
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, _, rfl, rfl⟩
  have h3 : (twoCells torus).ncard = 9 := by
    rw [h2, Set.ncard_coe_finset]
    unfold boundary
    decide
  rw [eulerChar, h1, h3]
  rfl

/-- There may be infinitely many two-cells at a vertex, as in the simplex with the natural numbers
as vertices. -/
theorem exists_infinite_cells : ∃ K : TwoComplex ℕ, (K.cells 0).Infinite := by
  let c (n : ℕ) : (simplex ℕ).Walk 0 0 :=
    .cons (v := n + 1) (Nat.succ_ne_zero n).symm (.cons (v := n + 2) (Nat.succ_ne_self _).symm
      (.cons (v := 0) (Nat.succ_ne_zero _) .nil))
  refine ⟨simplex ℕ, Set.infinite_of_injective_forall_mem (f := c) (fun m n h => ?_) fun n => rfl⟩
  exact Nat.succ_injective (congrArg (fun p : (simplex ℕ).Walk 0 0 => p.snd) h)

end Supplements.TwoComplexSanity
