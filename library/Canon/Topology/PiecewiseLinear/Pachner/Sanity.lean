import Canon.Topology.PiecewiseLinear.Pachner
import Canon.Lemmas.Links3.Triangulation.SimplexBoundary
import Canon.Lemmas.PL.ConeNeighborhood
import Canon.Models.DoubledTetrahedron
import Canon.Lemmas.Topology.TorusSuspension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for orientations of a simplex

An orientation of a simplex with vertex set `V` is a class of orderings of `V` up to even
permutations. The tests: the criterion for two orderings to agree, the effect of a transposition,
of an even permutation and of the cyclic rotations of a triangle and of a tetrahedron, the number
of orientations, and, for a triangle in the plane, the agreement with the sign of the determinant
of the edge vectors issuing from the first vertex.
-/

namespace SimplexOrientation.Sanity

open Equiv

section Classes

variable {V : Type*} {n : ℕ}

/-- Two orderings of the vertices define the same orientation exactly when the permutation of the
positions carrying one to the other is even. -/
theorem mk_eq_mk_iff (e e' : Fin (n + 1) ≃ V) :
    (Quotient.mk (SimplexOrientation.setoid V n) e : SimplexOrientation V n) =
        Quotient.mk (SimplexOrientation.setoid V n) e' ↔
      Perm.sign (e.trans e'.symm) = 1 :=
  Quotient.eq

/-- Every orientation comes from an ordering of the vertices. -/
theorem exists_ordering (o : SimplexOrientation V n) :
    ∃ e : Fin (n + 1) ≃ V, Quotient.mk (SimplexOrientation.setoid V n) e = o :=
  Quotient.exists_rep o

/-- Exchanging two positions of an ordering reverses the orientation. -/
theorem swap_trans_ne (e : Fin (n + 1) ≃ V) {i j : Fin (n + 1)} (hij : i ≠ j) :
    (Quotient.mk (SimplexOrientation.setoid V n) ((swap i j).trans e) : SimplexOrientation V n) ≠
      Quotient.mk (SimplexOrientation.setoid V n) e := by
  rw [Ne, mk_eq_mk_iff]
  have h : ((swap i j).trans e).trans e.symm = swap i j := by
    ext x
    simp
  rw [h, Perm.sign_swap hij]
  decide

/-- Permuting the positions of an ordering by an even permutation keeps the orientation. -/
theorem perm_trans_eq (e : Fin (n + 1) ≃ V) (σ : Perm (Fin (n + 1))) (hσ : Perm.sign σ = 1) :
    (Quotient.mk (SimplexOrientation.setoid V n) (σ.trans e) : SimplexOrientation V n) =
      Quotient.mk (SimplexOrientation.setoid V n) e := by
  rw [mk_eq_mk_iff]
  have h : (σ.trans e).trans e.symm = σ := by
    ext x
    simp
  rw [h, hσ]

/-- Two orderings of the vertices of a triangle that differ by a cyclic rotation define the same
orientation. -/
theorem finRotate_three_trans_eq (e : Fin 3 ≃ V) :
    (Quotient.mk (SimplexOrientation.setoid V 2) ((finRotate 3).trans e) : SimplexOrientation V 2) =
      Quotient.mk (SimplexOrientation.setoid V 2) e :=
  perm_trans_eq e (finRotate 3) (by decide)

/-- For a tetrahedron a cyclic rotation of the four vertices is odd and reverses the
orientation. -/
theorem finRotate_four_trans_ne (e : Fin 4 ≃ V) :
    (Quotient.mk (SimplexOrientation.setoid V 3) ((finRotate 4).trans e) : SimplexOrientation V 3) ≠
      Quotient.mk (SimplexOrientation.setoid V 3) e := by
  rw [Ne, mk_eq_mk_iff]
  have h : ((finRotate 4).trans e).trans e.symm = finRotate 4 := by
    ext x
    simp
  rw [h]
  decide

end Classes

section Counting

/-- A simplex of positive dimension has exactly two orientations. -/
theorem card_eq_two (n : ℕ) : Nat.card (SimplexOrientation (Fin (n + 2)) (n + 1)) = 2 := by
  have hwd : ∀ e e' : Fin (n + 2) ≃ Fin (n + 2),
      (SimplexOrientation.setoid (Fin (n + 2)) (n + 1)).r e e' → Perm.sign e = Perm.sign e' := by
    intro e e' h
    have h1 : Perm.sign (e.trans e'.symm) = 1 := h
    have h2 : e.trans e'.symm = e'⁻¹ * e := rfl
    rw [h2, Perm.sign_mul, Perm.sign_inv] at h1
    have h3 := congrArg (fun u => Perm.sign e' * u) h1
    simpa [← mul_assoc] using h3
  let f : SimplexOrientation (Fin (n + 2)) (n + 1) → ℤˣ := Quotient.lift (fun e => Perm.sign e) hwd
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with | _ e => ?_
      induction b using Quotient.inductionOn with | _ e' => ?_
      intro h
      have h1 : Perm.sign e = Perm.sign e' := h
      refine Quotient.sound ?_
      change Perm.sign (e.trans e'.symm) = 1
      have h2 : e.trans e'.symm = e'⁻¹ * e := rfl
      rw [h2, Perm.sign_mul, Perm.sign_inv, h1, Int.units_mul_self]
    · intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨Quotient.mk _ (Equiv.refl _), Perm.sign_refl⟩
      · exact ⟨Quotient.mk _ (swap 0 1), Perm.sign_swap (by simp)⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf)]
  simp

/-- A point has a single orientation in this sense: it has only one ordering. -/
theorem card_zero : Nat.card (SimplexOrientation (Fin 1) 0) = 1 := by
  have : Subsingleton (SimplexOrientation (Fin 1) 0) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | _ e => ?_
    induction b using Quotient.inductionOn with | _ e' => ?_
    exact congrArg _ (Subsingleton.elim e e')
  have : Nonempty (SimplexOrientation (Fin 1) 0) := ⟨Quotient.mk _ (Equiv.refl _)⟩
  exact Nat.card_unique

/-- A set with the wrong number of elements carries no orientation: two points are not the
vertices of a triangle. -/
theorem isEmpty_of_card_ne : IsEmpty (SimplexOrientation (Fin 2) 2) := by
  refine ⟨fun o => ?_⟩
  induction o using Quotient.inductionOn with | _ e => ?_
  have := Fintype.card_congr e
  simp at this

end Counting

section Plane

/-- The determinant of the two edge vectors issuing from the first of three points of the plane
is the determinant of the three points in homogeneous coordinates. -/
theorem det_edges_eq_det_homogeneous (q : Fin 3 → Fin 2 → ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 2 => q i.succ j - q 0 j) =
      Matrix.det (Matrix.of fun (i : Fin 3) (j : Fin 3) => (Fin.cons 1 (q i) : Fin 3 → ℝ) j) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.isValue]
  have h1 : ∀ i : Fin 3, (Fin.cons 1 (q i) : Fin 3 → ℝ) 1 = q i 0 := fun i => rfl
  have h2 : ∀ i : Fin 3, (Fin.cons 1 (q i) : Fin 3 → ℝ) 2 = q i 1 := fun i => rfl
  simp only [h1, h2]
  have e1 : (Fin.succ 0 : Fin 3) = 1 := rfl
  have e2 : (Fin.succ 1 : Fin 3) = 2 := rfl
  simp only [e1, e2]
  ring

/-- The orientation of the plane that the source attaches to an ordering: for three points of the
plane that are not on a line, two orderings `e`, `e'` of them define the same orientation exactly
when the pairs of edge vectors issuing from the first point,
`(p (e 1) - p (e 0), p (e 2) - p (e 0))` and the same for `e'`, have determinants of the same
sign. -/
theorem mk_eq_mk_iff_det_mul_pos {V : Type*} (p : V → Fin 2 → ℝ) (e e' : Fin 3 ≃ V)
    (h : Matrix.det (Matrix.of fun i j : Fin 2 => p (e i.succ) j - p (e 0) j) ≠ 0) :
    (Quotient.mk (SimplexOrientation.setoid V 2) e : SimplexOrientation V 2) =
        Quotient.mk (SimplexOrientation.setoid V 2) e' ↔
      0 < Matrix.det (Matrix.of fun i j : Fin 2 => p (e i.succ) j - p (e 0) j) *
        Matrix.det (Matrix.of fun i j : Fin 2 => p (e' i.succ) j - p (e' 0) j) := by
  set σ : Perm (Fin 3) := e'.trans e.symm with hσ
  have he' : ∀ i, e' i = e (σ i) := fun i => by simp [hσ]
  have hD : Matrix.det (Matrix.of fun i j : Fin 2 => p (e' i.succ) j - p (e' 0) j) =
      (Perm.sign σ : ℤ) * Matrix.det (Matrix.of fun i j : Fin 2 => p (e i.succ) j - p (e 0) j) := by
    rw [det_edges_eq_det_homogeneous fun i => p (e' i),
      det_edges_eq_det_homogeneous fun i => p (e i), ← Matrix.det_permute σ]
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, he', id]
  have hsign : Perm.sign (e.trans e'.symm) = Perm.sign σ := by
    have : e.trans e'.symm = σ⁻¹ := by
      ext x
      simp [hσ, Perm.inv_def]
    rw [this, Perm.sign_inv]
  rw [mk_eq_mk_iff, hsign, hD]
  rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1
  · rw [h1]
    simp only [Units.val_one, Int.cast_one, one_mul, true_iff]
    exact mul_self_pos.2 h
  · rw [h1]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, mul_neg]
    constructor
    · intro h2
      exact absurd h2 (by decide)
    · intro h2
      have := mul_self_pos.2 h
      linarith

end Plane

end SimplexOrientation.Sanity

/-!
# Tests for gluings of tetrahedra

A gluing pairs the faces of a family of tetrahedra, each face with another one, by bijections of
the vertex labels.  The tests: the relation between glued points is symmetric, relates points of
a face to points of the partner face, leaves the interior points of the tetrahedra alone and
relates each interior point of a face to exactly one other point; a vertex is carried to the
vertex that the vertex map names, and an edge of a face onto the edge of the partner face that
the vertex map names; the glued space of finitely many tetrahedra is compact.  The examples: the
doubled tetrahedron, a 3-sphere with four vertices; the face pairing of the Gieseking manifold,
one tetrahedron with a single vertex and a single edge; infinitely many copies of it, a gluing
whose space is not compact; a twisted double, in which exactly two of the four vertices are
identified; the face pairing of the triangulation of the complement of the figure-eight knot by
two tetrahedra, with a single vertex and exactly two edges, each the image of six of the twelve
edges of the tetrahedra.  The face pairings of the figure-eight gluing are odd permutations of
the vertex labels, those of the Gieseking gluing even ones: tetrahedra oriented by the order of
their labels induce opposite orientations on two glued faces exactly when the pairing is odd.
The moves: a triangular 0–2 move adds exactly one vertex.
-/

namespace TetrahedralGluing.Sanity

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- The gluing relation is symmetric: if `x` is glued to `y` across a face, then `y` is glued to
`x` across the partner face by the inverse vertex map. -/
theorem glued_symm {x y : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued x y) : g.Glued y x := by
  obtain ⟨a, hxa, hp, hc⟩ := h
  have hb : (y.2 : Fin 4 → ℝ) (g.partner (x.1, a)).2 = 0 := by
    rw [← g.vertexMap_self (x.1, a), hc, hxa]
  have hf : (y.1, (g.partner (x.1, a)).2) = g.partner (x.1, a) := Prod.ext hp.symm rfl
  refine ⟨(g.partner (x.1, a)).2, hb, ?_, fun c => ?_⟩
  · rw [hf, g.partner_partner]
  · rw [hf, g.vertexMap_partner, ← hc, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- A point glued to another lies on a face, and the other point lies on the partner face, in the
partner tetrahedron. -/
theorem Glued.exists_face {x y : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued x y) :
    ∃ a, (x.2 : Fin 4 → ℝ) a = 0 ∧ (g.partner (x.1, a)).1 = y.1 ∧
      (y.2 : Fin 4 → ℝ) (g.partner (x.1, a)).2 = 0 := by
  obtain ⟨a, hxa, hp, hc⟩ := h
  exact ⟨a, hxa, hp, by rw [← g.vertexMap_self (x.1, a), hc, hxa]⟩

/-- A point in the interior of a tetrahedron is glued to no point. -/
theorem not_glued_of_pos {x : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (hx : ∀ c, 0 < (x.2 : Fin 4 → ℝ) c) (y : Σ _ : τ, stdSimplex ℝ (Fin 4)) : ¬g.Glued x y := by
  rintro ⟨a, hxa, -⟩
  exact (hx a).ne' hxa

/-- The interiors of the tetrahedra inject into the glued space: a point all of whose barycentric
coordinates are positive is identified with no other point. -/
theorem mk_eq_mk_iff_of_pos {x : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (hx : ∀ c, 0 < (x.2 : Fin 4 → ℝ) c) (y : Σ _ : τ, stdSimplex ℝ (Fin 4)) :
    @Eq g.space (Quot.mk _ x) (Quot.mk _ y) ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have key : ∀ u v : Σ _ : τ, stdSimplex ℝ (Fin 4), Relation.EqvGen g.Glued u v →
      (u = x ↔ v = x) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      constructor
      · rintro rfl
        exact absurd huv (not_glued_of_pos g hx v)
      · rintro rfl
        exact absurd (glued_symm g huv) (not_glued_of_pos g hx u)
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  exact ((key x y (Quot.eq.1 h)).1 rfl).symm

/-- A point in the interior of a face, that is with exactly one vanishing barycentric coordinate,
is glued to a point other than itself: no face is glued to itself. -/
theorem Glued.ne_of_face_interior {x y : Σ _ : τ, stdSimplex ℝ (Fin 4)} {a : Fin 4}
    (hx : ∀ c, (x.2 : Fin 4 → ℝ) c = 0 ↔ c = a) (h : g.Glued x y) : x ≠ y := by
  rintro rfl
  obtain ⟨b, hxb, hp, hc⟩ := h
  obtain rfl : b = a := (hx b).1 hxb
  have h1 : (x.2 : Fin 4 → ℝ) (g.partner (x.1, b)).2 = 0 := by
    rw [← g.vertexMap_self (x.1, b), hc, hxb]
  have h2 : (g.partner (x.1, b)).2 = b := (hx _).1 h1
  exact g.partner_ne (x.1, b) (Prod.ext hp h2)

/-- A point in the interior of a face is glued to exactly one point. -/
theorem Glued.eq_of_face_interior {x y y' : Σ _ : τ, stdSimplex ℝ (Fin 4)} {a : Fin 4}
    (hx : ∀ c, (x.2 : Fin 4 → ℝ) c = 0 ↔ c = a) (h : g.Glued x y) (h' : g.Glued x y') :
    y = y' := by
  obtain ⟨b, hxb, hp, hc⟩ := h
  obtain ⟨b', hxb', hp', hc'⟩ := h'
  obtain rfl : b = a := (hx b).1 hxb
  obtain rfl : b' = b := (hx b').1 hxb'
  obtain ⟨t, y⟩ := y
  obtain ⟨t', y'⟩ := y'
  obtain rfl : (g.partner (x.1, b')).1 = t := hp
  obtain rfl : (g.partner (x.1, b')).1 = t' := hp'
  congr 1
  ext c
  have h1 := hc ((g.vertexMap (x.1, b'))⁻¹ c)
  have h2 := hc' ((g.vertexMap (x.1, b'))⁻¹ c)
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1 h2
  exact h1.trans h2.symm

/-- The vertex `a` of a tetrahedron lies on every face `b ≠ a`, and the gluing of that face
identifies it with the vertex of the partner tetrahedron that the vertex map assigns to it. -/
theorem vertex_eq_vertex (t : τ) {a b : Fin 4} (hab : a ≠ b) :
    g.vertex t a = g.vertex (g.partner (t, b)).1 (g.vertexMap (t, b) a) := by
  refine Quot.sound ⟨b, ?_, rfl, fun c => ?_⟩
  · simp [hab.symm]
  · simp [Pi.single_apply]

/-- The glued space of finitely many tetrahedra is compact. -/
theorem compactSpace_space [Finite τ] : CompactSpace g.space :=
  inferInstance

section Edges

/-- The point of the tetrahedron `t` on the edge from the vertex `k` to the vertex `l` with
barycentric coordinates `1 - s` at `k` and `s` at `l`, as a point of the disjoint union of the
tetrahedra. -/
def edgePoint (t : τ) (k l : Fin 4) (s : unitInterval) : Σ _ : τ, stdSimplex ℝ (Fin 4) :=
  ⟨t, (1 - (s : ℝ)) • Pi.single k 1 + (s : ℝ) • Pi.single l 1,
    convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ k) (single_mem_stdSimplex ℝ l)
      (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))⟩

/-- The edge of the triangulation that the edge `k l` of the tetrahedron `t` gives: the image of
that edge in the glued space. -/
def edgeImage (t : τ) (k l : Fin 4) : Set g.space :=
  Set.range fun s : unitInterval => (Quot.mk _ (edgePoint t k l s) : g.space)

/-- The gluing of the face `a` identifies each point of an edge `k l` of that face with the point
at the same parameter of the edge of the partner face that the vertex map assigns to it. -/
theorem mk_edgePoint_eq (t : τ) {a k l : Fin 4} (hk : k ≠ a) (hl : l ≠ a) (s : unitInterval) :
    (Quot.mk _ (edgePoint t k l s) : g.space) = Quot.mk _
      (edgePoint (g.partner (t, a)).1 (g.vertexMap (t, a) k) (g.vertexMap (t, a) l) s) := by
  refine Quot.sound ⟨a, ?_, rfl, fun c => ?_⟩
  · change ((1 - (s : ℝ)) • Pi.single k 1 + (s : ℝ) • Pi.single l 1 : Fin 4 → ℝ) a = 0
    simp [hk.symm, hl.symm]
  · change ((1 - (s : ℝ)) • Pi.single (g.vertexMap (t, a) k) 1 +
        (s : ℝ) • Pi.single (g.vertexMap (t, a) l) 1 : Fin 4 → ℝ) (g.vertexMap (t, a) c) =
      ((1 - (s : ℝ)) • Pi.single k 1 + (s : ℝ) • Pi.single l 1 : Fin 4 → ℝ) c
    simp [Pi.single_apply]

/-- The gluing of a face carries each edge of the face onto an edge of the partner face: the two
have the same image in the glued space. -/
theorem edgeImage_eq_of_face (t : τ) {a k l : Fin 4} (hk : k ≠ a) (hl : l ≠ a) :
    edgeImage g t k l =
      edgeImage g (g.partner (t, a)).1 (g.vertexMap (t, a) k) (g.vertexMap (t, a) l) :=
  congrArg Set.range (funext fun s => mk_edgePoint_eq g t hk hl s)

/-- An edge of a tetrahedron and the same edge with its ends exchanged have the same image. -/
theorem edgeImage_comm (t : τ) (k l : Fin 4) : edgeImage g t k l = edgeImage g t l k := by
  have h : ∀ k l : Fin 4, edgeImage g t k l ⊆ edgeImage g t l k := by
    rintro k l _ ⟨s, rfl⟩
    refine ⟨unitInterval.symm s, congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))⟩
    simp [edgePoint, add_comm]
  exact (h k l).antisymm (h l k)

/-- The two ends of an edge of a tetrahedron are vertices of the triangulation on its image. -/
theorem vertex_mem_edgeImage (t : τ) (k l : Fin 4) :
    g.vertex t k ∈ edgeImage g t k l ∧ g.vertex t l ∈ edgeImage g t k l := by
  refine ⟨⟨0, congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))⟩,
    ⟨1, congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))⟩⟩ <;>
  simp [edgePoint]

end Edges

section Double

open Canon.Models.DoubledTetrahedron

/-- The doubled tetrahedron, two tetrahedra glued along all four faces by the identity of the
vertex labels, has the 3-sphere as its glued space. -/
theorem doubleGluing_space_homeomorph :
    Nonempty (doubleGluing.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨kHomeoSphere⟩

/-- In the doubled tetrahedron each vertex of the first tetrahedron is the vertex with the same
label of the second one. -/
theorem doubleGluing_vertex_zero_eq_one (a : Fin 4) :
    doubleGluing.vertex 0 a = doubleGluing.vertex 1 a := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 4, a ≠ b := ⟨a + 1, by decide +revert⟩
  exact vertex_eq_vertex doubleGluing 0 hb

/-- The doubled tetrahedron has four distinct vertices. -/
theorem doubleGluing_vertex_injective :
    Function.Injective fun a : Fin 4 => doubleGluing.vertex 0 a :=
  vertex_zero_injective

end Double

section Gieseking

/-- The face pairing of the Gieseking manifold: one tetrahedron with vertices `0, 1, 2, 3`, the
face `0 1 2` glued to the face `3 1 0` and the face `0 2 3` to the face `3 2 1`, in these orders
of the vertices.  Faces are numbered by the opposite vertex, so face `3` goes to face `2` by
`0 ↦ 3, 1 ↦ 1, 2 ↦ 0` and face `1` goes to face `0` by `0 ↦ 3, 2 ↦ 2, 3 ↦ 1`. -/
def giesekingGluing : TetrahedralGluing Unit where
  partner f := ((), ![1, 0, 3, 2] f.2)
  vertexMap f :=
    ![(⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩ : Equiv.Perm (Fin 4)),
      ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩,
      ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩,
      ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The Gieseking gluing has a single vertex: all four vertices of the tetrahedron are
identified. -/
theorem giesekingGluing_vertex_eq (a b : Fin 4) :
    giesekingGluing.vertex () a = giesekingGluing.vertex () b := by
  have h03 : giesekingGluing.vertex () 0 = giesekingGluing.vertex () 3 :=
    vertex_eq_vertex giesekingGluing () (a := 0) (b := 3) (by decide)
  have h20 : giesekingGluing.vertex () 2 = giesekingGluing.vertex () 0 :=
    vertex_eq_vertex giesekingGluing () (a := 2) (b := 3) (by decide)
  have h31 : giesekingGluing.vertex () 3 = giesekingGluing.vertex () 1 :=
    vertex_eq_vertex giesekingGluing () (a := 3) (b := 1) (by decide)
  have key : ∀ c : Fin 4, giesekingGluing.vertex () c = giesekingGluing.vertex () 0 := by
    intro c
    fin_cases c
    · rfl
    · exact (h03.trans h31).symm
    · exact h20
    · exact h03.symm
  rw [key a, key b]

/-- The Gieseking gluing has a single edge: the six edges of the tetrahedron have the same image
in the glued space. -/
theorem giesekingGluing_edgeImage_eq {k l k' l' : Fin 4} (hkl : k ≠ l) (hkl' : k' ≠ l') :
    edgeImage giesekingGluing () k l = edgeImage giesekingGluing () k' l' := by
  have h12 : edgeImage giesekingGluing () 1 2 = edgeImage giesekingGluing () 1 0 :=
    edgeImage_eq_of_face giesekingGluing () (a := 3) (by decide) (by decide)
  have h13 : edgeImage giesekingGluing () 1 3 = edgeImage giesekingGluing () 1 0 :=
    edgeImage_eq_of_face giesekingGluing () (a := 2) (by decide) (by decide)
  have h03 : edgeImage giesekingGluing () 0 3 = edgeImage giesekingGluing () 3 1 :=
    edgeImage_eq_of_face giesekingGluing () (a := 1) (by decide) (by decide)
  have h02 : edgeImage giesekingGluing () 0 2 = edgeImage giesekingGluing () 3 0 :=
    edgeImage_eq_of_face giesekingGluing () (a := 3) (by decide) (by decide)
  have h23 : edgeImage giesekingGluing () 2 3 = edgeImage giesekingGluing () 2 0 :=
    edgeImage_eq_of_face giesekingGluing () (a := 0) (by decide) (by decide)
  have c := edgeImage_comm giesekingGluing ()
  have key : ∀ {k l : Fin 4}, k ≠ l →
      edgeImage giesekingGluing () k l = edgeImage giesekingGluing () 0 1 := by
    intro k l h
    have e12 := h12.trans (c 1 0)
    have e13 := h13.trans (c 1 0)
    have e03 := (h03.trans (c 3 1)).trans e13
    have e02 := (h02.trans (c 3 0)).trans e03
    have e23 := (h23.trans (c 2 0)).trans e02
    fin_cases k <;> fin_cases l <;>
      first
      | exact absurd rfl h
      | rfl
      | assumption
      | exact (c _ _).trans (by assumption)
      | exact c _ _
  rw [key hkl, key hkl']

/-- Every face pairing of the Gieseking gluing is an even permutation of the four vertex
labels. -/
theorem giesekingGluing_sign_vertexMap (f : Unit × Fin 4) :
    Equiv.Perm.sign (giesekingGluing.vertexMap f) = 1 := by
  revert f
  decide

/-- Infinitely many tetrahedra, one for each natural number, each with its faces glued in pairs
by the face pairing of the Gieseking manifold. -/
def giesekingCopies : TetrahedralGluing ℕ where
  partner f := (f.1, (giesekingGluing.partner ((), f.2)).2)
  vertexMap f := giesekingGluing.vertexMap ((), f.2)
  partner_partner := fun ⟨n, a⟩ =>
    congrArg (Prod.mk n) (congrArg Prod.snd (giesekingGluing.partner_partner ((), a)))
  partner_ne := fun ⟨_, a⟩ h =>
    giesekingGluing.partner_ne ((), a)
      (Prod.ext rfl (show (giesekingGluing.partner ((), a)).2 = a from congrArg Prod.snd h))
  vertexMap_self f := giesekingGluing.vertexMap_self ((), f.2)
  vertexMap_partner f := giesekingGluing.vertexMap_partner ((), f.2)

/-- A gluing need not have finitely many tetrahedra, and then its space need not be compact: the
space of infinitely many copies of the Gieseking gluing maps continuously onto the natural
numbers.  A triangulation of a space takes finitely many tetrahedra. -/
theorem not_compactSpace_giesekingCopies : ¬CompactSpace giesekingCopies.space := by
  intro h
  let idx : giesekingCopies.space → ℕ := Quot.lift (fun x => x.1) fun x y hxy => by
    obtain ⟨a, -, h1, -⟩ := hxy
    exact h1
  have hc : Continuous idx :=
    continuous_quot_lift _ (continuous_sigma_iff.2 fun i => continuous_const)
  have hs : Function.Surjective idx := fun n => ⟨giesekingCopies.vertex n 0, rfl⟩
  have : CompactSpace ℕ := hs.compactSpace hc
  have : Finite ℕ := finite_of_compact_of_discrete
  exact not_finite ℕ

end Gieseking

section Twist

/-- Two tetrahedra glued along all four faces, three of them by the identity of the vertex labels
and the faces numbered `0` by the exchange of the vertices `2` and `3`. -/
def twistGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap f := if f.2 = 0 then Equiv.swap 2 3 else 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- In the twisted double the vertices `2` and `3` of a tetrahedron are identified. -/
theorem twistGluing_vertex_two_eq_three : twistGluing.vertex 0 2 = twistGluing.vertex 0 3 := by
  have h1 : twistGluing.vertex 0 2 = twistGluing.vertex 1 3 :=
    vertex_eq_vertex twistGluing 0 (a := 2) (b := 0) (by decide)
  have h2 : twistGluing.vertex 1 3 = twistGluing.vertex 0 3 :=
    vertex_eq_vertex twistGluing 1 (a := 3) (b := 1) (by decide)
  exact h1.trans h2

/-- In the twisted double the vertices `0` and `1` of a tetrahedron are not identified: the
barycentric coordinate at the vertex `0` is the same at glued points. -/
theorem twistGluing_vertex_zero_ne_one : twistGluing.vertex 0 0 ≠ twistGluing.vertex 0 1 := by
  have hwd : ∀ x y : Σ _ : Fin 2, stdSimplex ℝ (Fin 4), twistGluing.Glued x y →
      (x.2 : Fin 4 → ℝ) 0 = (y.2 : Fin 4 → ℝ) 0 := by
    rintro x y ⟨a, -, -, hc⟩
    have h0 : twistGluing.vertexMap (x.1, a) 0 = 0 := by
      change (if a = 0 then Equiv.swap 2 3 else 1 : Equiv.Perm (Fin 4)) 0 = 0
      split_ifs <;> decide
    rw [← hc 0, h0]
  intro h
  have := congrArg (Quot.lift (fun x : Σ _ : Fin 2, stdSimplex ℝ (Fin 4) =>
    (x.2 : Fin 4 → ℝ) 0) hwd) h
  simp [TetrahedralGluing.vertex] at this

end Twist

section Iso

/-- Every gluing is isomorphic to itself. -/
theorem isIso_refl (K : TetrahedralGluing τ) : K.IsIso K :=
  ⟨Equiv.refl τ, fun _ => 1, fun f => by simp⟩

/-- Isomorphism of gluings is symmetric. -/
theorem isIso_symm {τ' : Type*} {K : TetrahedralGluing τ} {L : TetrahedralGluing τ'}
    (h : K.IsIso L) : L.IsIso K := by
  obtain ⟨e, π, h⟩ := h
  refine ⟨e.symm, fun t => (π (e.symm t))⁻¹, fun ⟨t, a⟩ => ?_⟩
  obtain ⟨hp, hm⟩ := h (e.symm t, (π (e.symm t))⁻¹ a)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hp hm ⊢
  rw [hp, hm]
  refine ⟨by simp, ?_⟩
  simp only [Equiv.symm_apply_apply, ← Equiv.Perm.inv_def]
  group

/-- The doubled tetrahedron with the labels `0` and `1` of its first tetrahedron exchanged. -/
def relabelledDouble : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, Equiv.swap 0 1 f.2)
  vertexMap _ := Equiv.swap 0 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- Relabelling the vertices of one tetrahedron gives an isomorphic gluing. -/
theorem isIso_relabelledDouble :
    Canon.Models.DoubledTetrahedron.doubleGluing.IsIso relabelledDouble := by
  refine ⟨Equiv.refl _, ![Equiv.swap 0 1, 1], ?_⟩
  decide

/-- The Gieseking gluing with the labels `0, 1, 2, 3` renamed `1, 2, 0, 3`: so the face `0 1 2`,
glued to `3 1 0` before, is the face `1 2 0` glued to `3 2 1`. -/
def rotatedGieseking : TetrahedralGluing Unit where
  partner f := ((), ![3, 2, 1, 0] f.2)
  vertexMap f :=
    ![(⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩ : Equiv.Perm (Fin 4)),
      ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩,
      ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
      ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- A relabelling that is not its own inverse: turning three labels of the tetrahedron of the
Gieseking gluing gives an isomorphic gluing. -/
theorem isIso_rotatedGieseking : giesekingGluing.IsIso rotatedGieseking := by
  refine ⟨Equiv.refl _, fun _ => ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩, ?_⟩
  decide

/-- Isomorphism of gluings is transitive. -/
theorem isIso_trans {τ₁ τ₂ τ₃ : Type*} {K : TetrahedralGluing τ₁} {L : TetrahedralGluing τ₂}
    {M : TetrahedralGluing τ₃} (h : K.IsIso L) (h' : L.IsIso M) : K.IsIso M := by
  obtain ⟨e, π, h⟩ := h
  obtain ⟨e', π', h'⟩ := h'
  refine ⟨e.trans e', fun t => π' (e t) * π t, fun f => ?_⟩
  obtain ⟨hp, hm⟩ := h f
  obtain ⟨hp', hm'⟩ := h' (e f.1, π f.1 f.2)
  rw [hp] at hp' hm'
  refine ⟨hp', hm'.trans ?_⟩
  rw [hm]
  group

/-- An isomorphism carries glued points to glued points, the point with barycentric coordinates
`x` of the tetrahedron `t` going to the point of `e t` whose coordinate at `π t c` is that of `x`
at `c`: so isomorphic gluings have homeomorphic spaces, with corresponding vertices. -/
theorem exists_homeomorph_of_isIso {τ' : Type*} {K : TetrahedralGluing τ}
    {L : TetrahedralGluing τ'} (h : K.IsIso L) :
    ∃ (e : τ ≃ τ') (π : τ → Equiv.Perm (Fin 4)) (φ : K.space ≃ₜ L.space),
      ∀ t a, φ (K.vertex t a) = L.vertex (e t) (π t a) := by
  obtain ⟨e, π, h⟩ := h
  let F : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → Σ _ : τ', stdSimplex ℝ (Fin 4) := fun x =>
    ⟨e x.1, stdSimplex.map (π x.1) x.2⟩
  let G : (Σ _ : τ', stdSimplex ℝ (Fin 4)) → Σ _ : τ, stdSimplex ℝ (Fin 4) := fun y =>
    ⟨e.symm y.1, stdSimplex.map (π (e.symm y.1)).symm y.2⟩
  have hmap : ∀ (σ : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) c,
      (stdSimplex.map σ x : Fin 4 → ℝ) (σ c) = (x : Fin 4 → ℝ) c := fun σ x c => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_single_of_mem c (by simp) fun d hd hdc =>
      absurd (σ.injective (Finset.mem_filter.1 hd).2) hdc
  have hmap' : ∀ (σ : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) c,
      (stdSimplex.map σ x : Fin 4 → ℝ) c = (x : Fin 4 → ℝ) (σ.symm c) := fun σ x c => by
    conv_lhs => rw [← σ.apply_symm_apply c]
    exact hmap σ x _
  have hF : ∀ x y, K.Glued x y → L.Glued (F x) (F y) := by
    rintro x y ⟨a, hxa, hp, hc⟩
    obtain ⟨hLp, hLm⟩ := h (x.1, a)
    refine ⟨π x.1 a, (hmap _ _ _).trans hxa, ?_, fun c => ?_⟩
    · change (L.partner (e x.1, π x.1 a)).1 = e y.1
      rw [hLp, ← hp]
    · change (stdSimplex.map (π y.1) y.2 : Fin 4 → ℝ) (L.vertexMap (e x.1, π x.1 a) c) =
        (stdSimplex.map (π x.1) x.2 : Fin 4 → ℝ) c
      rw [hLm, hp, hmap' (π x.1), ← hc ((π x.1).symm c)]
      exact hmap (π y.1) y.2 _
  have hG : ∀ x y, L.Glued x y → K.Glued (G x) (G y) := by
    rintro x y ⟨b, hxb, hp, hc⟩
    have hx : (e (e.symm x.1), π (e.symm x.1) ((π (e.symm x.1)).symm b)) = (x.1, b) := by simp
    obtain ⟨hLp, hLm⟩ := h (e.symm x.1, (π (e.symm x.1)).symm b)
    rw [hx] at hLp hLm
    have hp' : (K.partner (e.symm x.1, (π (e.symm x.1)).symm b)).1 = e.symm y.1 := by
      rw [← hp, hLp, Equiv.symm_apply_apply]
    refine ⟨(π (e.symm x.1)).symm b, (hmap _ _ _).trans hxb, hp', fun c => ?_⟩
    change (stdSimplex.map (π (e.symm y.1)).symm y.2 : Fin 4 → ℝ) (K.vertexMap _ c) =
      (stdSimplex.map (π (e.symm x.1)).symm x.2 : Fin 4 → ℝ) c
    have := hc (π (e.symm x.1) c)
    rw [hLm, hp'] at this
    simp only [hmap', Equiv.symm_symm]
    rw [← this]
    simp [G, Equiv.Perm.inv_def]
  have hFc : Continuous F := continuous_sigma fun t => (continuous_sigmaMk (i := e t)).comp
    (stdSimplex.continuous_map (S := ℝ) (π t))
  have hGc : Continuous G := continuous_sigma fun t => (continuous_sigmaMk (i := e.symm t)).comp
    (stdSimplex.continuous_map (S := ℝ) (π (e.symm t)).symm)
  have hGF : ∀ x, G (F x) = x := fun ⟨t, x⟩ => by
    change (⟨e.symm (e t), stdSimplex.map (π (e.symm (e t))).symm (stdSimplex.map (π t) x)⟩ :
      Σ _ : τ, stdSimplex ℝ (Fin 4)) = ⟨t, x⟩
    rw [Equiv.symm_apply_apply]
    exact congrArg (Sigma.mk t) (by rw [stdSimplex.map_comp_apply,
      Equiv.symm_comp_self, stdSimplex.map_id_apply])
  have hFG : ∀ y, F (G y) = y := fun ⟨t, x⟩ => by
    change (⟨e (e.symm t), stdSimplex.map (π (e.symm t)) (stdSimplex.map (π (e.symm t)).symm x)⟩ :
      Σ _ : τ', stdSimplex ℝ (Fin 4)) = ⟨t, x⟩
    rw [Equiv.apply_symm_apply]
    exact congrArg (Sigma.mk t) (by rw [stdSimplex.map_comp_apply,
      Equiv.self_comp_symm, stdSimplex.map_id_apply])
  refine ⟨e, π,
    { toFun := Quot.map F hF
      invFun := Quot.map G hG
      left_inv := fun q => Quot.inductionOn q fun x => congrArg (Quot.mk _) (hGF x)
      right_inv := fun q => Quot.inductionOn q fun y => congrArg (Quot.mk _) (hFG y)
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp hFc)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp hGc) }, fun t a => ?_⟩
  refine congrArg (Quot.mk _) (congrArg (Sigma.mk (e t)) (Subtype.ext (funext fun c => ?_)))
  change (stdSimplex.map (π t) ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ : Fin 4 → ℝ) c =
    (Pi.single (π t a) 1 : Fin 4 → ℝ) c
  rw [hmap' (π t) ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ c]
  simp [Pi.single_apply, Equiv.symm_apply_eq]

/-- Gluings with one pairing of faces need not be isomorphic: the vertex maps count.  The twisted
double is not isomorphic to the doubled tetrahedron. -/
theorem not_isIso_twistGluing :
    ¬Canon.Models.DoubledTetrahedron.doubleGluing.IsIso twistGluing := by
  rintro ⟨e, π, h⟩
  have h0 := (h (0, (π 0).symm 0)).2
  have h1 := (h (0, (π 0).symm 1)).2
  simp only [Equiv.apply_symm_apply, Canon.Models.DoubledTetrahedron.doubleGluing,
    twistGluing, if_pos] at h0 h1
  rw [← h1] at h0
  revert h0
  simp only [show (1 : Fin 4) ≠ 0 by decide, if_false]
  decide

/-- Four tetrahedra: the faces `a` with `s a = 0` join the tetrahedra `0, 1` and `2, 3`, the
other faces join `0, 2` and `1, 3`, all by the identity of the labels. -/
def fourGluing (s : Fin 4 → Fin 2) : TetrahedralGluing (Fin 4) where
  partner f := (![![1, 0, 3, 2], ![2, 3, 0, 1]] (s f.2) f.1, f.2)
  vertexMap _ := 1
  partner_partner := by
    rintro ⟨t, a⟩
    simp only [Prod.mk.injEq, and_true]
    generalize s a = i
    revert t i
    decide
  partner_ne := fun ⟨t, a⟩ h => by
    have key : ∀ (i : Fin 2) (t : Fin 4),
        ![![(1 : Fin 4), 0, 3, 2], ![2, 3, 0, 1]] i t ≠ t := by decide
    exact key (s a) t (congrArg Prod.fst h)
  vertexMap_self _ := rfl
  vertexMap_partner _ := inv_one.symm

/-- Gluings with the same vertex maps need not be isomorphic: the partners count.  Two doubled
tetrahedra are not isomorphic to four tetrahedra in a ring. -/
theorem not_isIso_fourGluing : ¬(fourGluing 0).IsIso (fourGluing ![0, 0, 1, 1]) := by
  rintro ⟨e, π, h⟩
  have key : ∀ b, ((fourGluing ![0, 0, 1, 1]).partner (e 0, b)).1 = e 1 := fun b => by
    have h0 := congrArg Prod.fst (h (0, (π 0).symm b)).1
    simpa [fourGluing] using h0
  have h02 := (key 0).trans (key 2).symm
  revert h02
  generalize e 0 = t
  revert t
  decide

/-- Isomorphic gluings have equally many tetrahedra. -/
theorem card_eq_of_isIso {n m : ℕ} {K : TetrahedralGluing (Fin n)} {L : TetrahedralGluing (Fin m)}
    (h : K.IsIso L) : n = m := by
  obtain ⟨e, -⟩ := h
  simpa using Fintype.card_congr e

end Iso

section FigureEight

/-- The vertex maps of the four face pairings of the figure-eight gluing, from the first
tetrahedron to the second. -/
def figureEightPerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
    ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩,
    ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩]

/-- The face pairing of Thurston's triangulation of the complement of the figure-eight knot by
two tetrahedra: the faces `0, 1, 2, 3` of the first tetrahedron are glued to the faces
`0, 1, 3, 2` of the second, by `1 2 3 ↦ 2 1 3`, `0 2 3 ↦ 2 0 3`, `0 1 3 ↦ 1 2 0` and
`0 1 2 ↦ 1 3 0`.  Faces are numbered by the opposite vertex. -/
def figureEightGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1 + 1, ![0, 1, 3, 2] f.2)
  vertexMap f := if f.1 = 0 then figureEightPerm f.2 else (figureEightPerm (![0, 1, 3, 2] f.2))⁻¹
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The figure-eight gluing has a single vertex: the eight vertices of the two tetrahedra are
identified. -/
theorem figureEightGluing_vertex_eq (t t' : Fin 2) (a b : Fin 4) :
    figureEightGluing.vertex t a = figureEightGluing.vertex t' b := by
  have h01 : figureEightGluing.vertex 0 1 = figureEightGluing.vertex 1 2 :=
    vertex_eq_vertex figureEightGluing 0 (a := 1) (b := 0) (by decide)
  have h00 : figureEightGluing.vertex 0 0 = figureEightGluing.vertex 1 2 :=
    vertex_eq_vertex figureEightGluing 0 (a := 0) (b := 1) (by decide)
  have h02 : figureEightGluing.vertex 0 2 = figureEightGluing.vertex 1 1 :=
    vertex_eq_vertex figureEightGluing 0 (a := 2) (b := 0) (by decide)
  have h00' : figureEightGluing.vertex 0 0 = figureEightGluing.vertex 1 1 :=
    vertex_eq_vertex figureEightGluing 0 (a := 0) (b := 2) (by decide)
  have h03 : figureEightGluing.vertex 0 3 = figureEightGluing.vertex 1 3 :=
    vertex_eq_vertex figureEightGluing 0 (a := 3) (b := 0) (by decide)
  have h01' : figureEightGluing.vertex 0 1 = figureEightGluing.vertex 1 3 :=
    vertex_eq_vertex figureEightGluing 0 (a := 1) (b := 3) (by decide)
  have h02' : figureEightGluing.vertex 0 2 = figureEightGluing.vertex 1 0 :=
    vertex_eq_vertex figureEightGluing 0 (a := 2) (b := 1) (by decide)
  have key : ∀ (t : Fin 2) (a : Fin 4),
      figureEightGluing.vertex t a = figureEightGluing.vertex 1 2 := by
    intro t a
    have e02 := h02.trans (h00'.symm.trans h00)
    have e03 := h03.trans (h01'.symm.trans h01)
    fin_cases t <;> fin_cases a <;>
      first
      | rfl
      | assumption
      | exact h02'.symm.trans e02
      | exact h02.symm.trans e02
      | exact h03.symm.trans e03
  rw [key t a, key t' b]

/-- Every face pairing of the figure-eight gluing is an odd permutation of the four vertex
labels. -/
theorem figureEightGluing_sign_vertexMap (f : Fin 2 × Fin 4) :
    Equiv.Perm.sign (figureEightGluing.vertexMap f) = -1 := by
  revert f
  decide

/-- Whether the edge `k l` of the tetrahedron `t` of the figure-eight gluing is one of the six
edges `0 1`, `1 2`, `2 3` of the first tetrahedron and `1 2`, `0 3`, `1 3` of the second. -/
def figureEightFirst (t : Fin 2) (k l : Fin 4) : Bool :=
  if t = 0 then
    decide ((k, l) ∈ ([(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)] : List (Fin 4 × Fin 4)))
  else decide ((k, l) ∈ ([(1, 2), (2, 1), (0, 3), (3, 0), (1, 3), (3, 1)] : List (Fin 4 × Fin 4)))

/-- The face pairings of the figure-eight gluing carry the six edges of `figureEightFirst` to
one another, and the six other edges to one another. -/
theorem figureEightFirst_vertexMap : ∀ (t : Fin 2) (a k l : Fin 4), k ≠ a → l ≠ a →
    figureEightFirst (figureEightGluing.partner (t, a)).1 (figureEightGluing.vertexMap (t, a) k)
      (figureEightGluing.vertexMap (t, a) l) = figureEightFirst t k l := by
  decide

/-- The figure-eight gluing has at most two edges: each of the twelve edges of the two
tetrahedra has the image of the edge `0 1` or of the edge `0 2` of the first tetrahedron,
according to `figureEightFirst`. -/
theorem figureEightGluing_edgeImage_eq (t : Fin 2) {k l : Fin 4} (hkl : k ≠ l) :
    edgeImage figureEightGluing t k l =
      edgeImage figureEightGluing 0 0 (if figureEightFirst t k l then 1 else 2) := by
  have c := edgeImage_comm figureEightGluing
  have a1 : edgeImage figureEightGluing 0 0 1 = edgeImage figureEightGluing 1 1 2 :=
    edgeImage_eq_of_face figureEightGluing 0 (a := 2) (by decide) (by decide)
  have a2 : edgeImage figureEightGluing 0 0 1 = edgeImage figureEightGluing 1 1 3 :=
    edgeImage_eq_of_face figureEightGluing 0 (a := 3) (by decide) (by decide)
  have a3 : edgeImage figureEightGluing 0 1 2 = edgeImage figureEightGluing 1 2 1 :=
    edgeImage_eq_of_face figureEightGluing 0 (a := 0) (by decide) (by decide)
  have a4 : edgeImage figureEightGluing 0 1 2 = edgeImage figureEightGluing 1 3 0 :=
    edgeImage_eq_of_face figureEightGluing 0 (a := 3) (by decide) (by decide)
  have a5 : edgeImage figureEightGluing 0 2 3 = edgeImage figureEightGluing 1 1 3 :=
    edgeImage_eq_of_face figureEightGluing 0 (a := 0) (by decide) (by decide)
  have b1 : edgeImage figureEightGluing 0 0 2 = edgeImage figureEightGluing 1 2 0 :=
    edgeImage_eq_of_face figureEightGluing 0 (a := 1) (by decide) (by decide)
  have b2 : edgeImage figureEightGluing 0 0 2 = edgeImage figureEightGluing 1 1 0 :=
    edgeImage_eq_of_face figureEightGluing 0 (a := 3) (by decide) (by decide)
  have b3 : edgeImage figureEightGluing 0 0 3 = edgeImage figureEightGluing 1 2 3 :=
    edgeImage_eq_of_face figureEightGluing 0 (a := 1) (by decide) (by decide)
  have b4 : edgeImage figureEightGluing 0 0 3 = edgeImage figureEightGluing 1 1 0 :=
    edgeImage_eq_of_face figureEightGluing 0 (a := 2) (by decide) (by decide)
  have b5 : edgeImage figureEightGluing 0 1 3 = edgeImage figureEightGluing 1 2 3 :=
    edgeImage_eq_of_face figureEightGluing 0 (a := 0) (by decide) (by decide)
  -- the six edges of the first class
  have e012 : edgeImage figureEightGluing 0 1 2 = edgeImage figureEightGluing 0 0 1 :=
    (a3.trans (c 1 2 1)).trans a1.symm
  have e112 : edgeImage figureEightGluing 1 1 2 = edgeImage figureEightGluing 0 0 1 := a1.symm
  have e113 : edgeImage figureEightGluing 1 1 3 = edgeImage figureEightGluing 0 0 1 := a2.symm
  have e103 : edgeImage figureEightGluing 1 0 3 = edgeImage figureEightGluing 0 0 1 :=
    ((c 1 0 3).trans a4.symm).trans e012
  have e023 : edgeImage figureEightGluing 0 2 3 = edgeImage figureEightGluing 0 0 1 :=
    a5.trans e113
  -- the six edges of the second class
  have f102 : edgeImage figureEightGluing 1 0 2 = edgeImage figureEightGluing 0 0 2 :=
    (c 1 0 2).trans b1.symm
  have f101 : edgeImage figureEightGluing 1 0 1 = edgeImage figureEightGluing 0 0 2 :=
    (c 1 0 1).trans b2.symm
  have f003 : edgeImage figureEightGluing 0 0 3 = edgeImage figureEightGluing 0 0 2 :=
    b4.trans b2.symm
  have f123 : edgeImage figureEightGluing 1 2 3 = edgeImage figureEightGluing 0 0 2 :=
    b3.symm.trans f003
  have f013 : edgeImage figureEightGluing 0 1 3 = edgeImage figureEightGluing 0 0 2 :=
    b5.trans f123
  fin_cases t <;> fin_cases k <;> fin_cases l <;>
    first
    | exact absurd rfl hkl
    | rfl
    | assumption
    | exact (c _ _ _).trans (by assumption)
    | exact c _ _ _

/-- In the figure-eight gluing, being an inner point of one of the six edges outside
`figureEightFirst` is preserved by the gluing relation. -/
theorem figureEightGluing_glued_inner {x y : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)}
    (h : figureEightGluing.Glued x y)
    (hx : ∃ k l, figureEightFirst x.1 k l = false ∧ k ≠ l ∧ 0 < (x.2 : Fin 4 → ℝ) k ∧
      0 < (x.2 : Fin 4 → ℝ) l ∧ ∀ c, c ≠ k → c ≠ l → (x.2 : Fin 4 → ℝ) c = 0) :
    ∃ k l, figureEightFirst y.1 k l = false ∧ k ≠ l ∧ 0 < (y.2 : Fin 4 → ℝ) k ∧
      0 < (y.2 : Fin 4 → ℝ) l ∧ ∀ c, c ≠ k → c ≠ l → (y.2 : Fin 4 → ℝ) c = 0 := by
  obtain ⟨a, hxa, hp, hc⟩ := h
  obtain ⟨k, l, hf, hkl, hk, hl, h0⟩ := hx
  have hka : k ≠ a := fun e => hk.ne' (e ▸ hxa)
  have hla : l ≠ a := fun e => hl.ne' (e ▸ hxa)
  refine ⟨figureEightGluing.vertexMap (x.1, a) k, figureEightGluing.vertexMap (x.1, a) l, ?_,
    fun e => hkl (EmbeddingLike.apply_eq_iff_eq _ |>.1 e), (hc k).symm ▸ hk, (hc l).symm ▸ hl,
    fun c hck hcl => ?_⟩
  · rw [← hp, figureEightFirst_vertexMap x.1 a k l hka hla, hf]
  · have h1 := hc ((figureEightGluing.vertexMap (x.1, a))⁻¹ c)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    rw [h1]
    exact h0 _ (fun e => hck (by rw [← e, Equiv.apply_symm_apply]))
      (fun e => hcl (by rw [← e, Equiv.apply_symm_apply]))

/-- The figure-eight gluing has exactly two edges: the edges `0 1` and `0 2` of the first
tetrahedron have different images.  The midpoint of the edge `0 2` is an inner point of an edge
outside `figureEightFirst`, and no point identified with a point of the edge `0 1` is one. -/
theorem figureEightGluing_edgeImage_ne :
    edgeImage figureEightGluing 0 0 1 ≠ edgeImage figureEightGluing 0 0 2 := by
  intro heq
  have hmid : (Quot.mk _ (edgePoint 0 0 2 ⟨1 / 2, by norm_num, by norm_num⟩) :
      figureEightGluing.space) ∈ edgeImage figureEightGluing 0 0 1 := heq ▸ ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hmid
  have hwd : ∀ x y : Σ _ : Fin 2, stdSimplex ℝ (Fin 4), figureEightGluing.Glued x y →
      (∃ k l, figureEightFirst x.1 k l = false ∧ k ≠ l ∧ 0 < (x.2 : Fin 4 → ℝ) k ∧
        0 < (x.2 : Fin 4 → ℝ) l ∧ ∀ c, c ≠ k → c ≠ l → (x.2 : Fin 4 → ℝ) c = 0) =
      ∃ k l, figureEightFirst y.1 k l = false ∧ k ≠ l ∧ 0 < (y.2 : Fin 4 → ℝ) k ∧
        0 < (y.2 : Fin 4 → ℝ) l ∧ ∀ c, c ≠ k → c ≠ l → (y.2 : Fin 4 → ℝ) c = 0 :=
    fun x y h => propext ⟨figureEightGluing_glued_inner h,
      figureEightGluing_glued_inner (glued_symm figureEightGluing h)⟩
  have hP := congrArg (Quot.lift _ hwd) hs
  have hval : ∀ (k l : Fin 4) (s : unitInterval) (c : Fin 4),
      ((edgePoint (0 : Fin 2) k l s).2 : Fin 4 → ℝ) c =
        (1 - (s : ℝ)) * (if c = k then 1 else 0) + (s : ℝ) * (if c = l then 1 else 0) := by
    intro k l s c
    change ((1 - (s : ℝ)) • Pi.single k 1 + (s : ℝ) • Pi.single l 1 : Fin 4 → ℝ) c = _
    simp [Pi.single_apply]
  have hright : ∃ k l, figureEightFirst (0 : Fin 2) k l = false ∧ k ≠ l ∧
      0 < ((edgePoint (0 : Fin 2) 0 2 ⟨1 / 2, by norm_num, by norm_num⟩).2 : Fin 4 → ℝ) k ∧
      0 < ((edgePoint (0 : Fin 2) 0 2 ⟨1 / 2, by norm_num, by norm_num⟩).2 : Fin 4 → ℝ) l ∧
      ∀ c, c ≠ k → c ≠ l →
        ((edgePoint (0 : Fin 2) 0 2 ⟨1 / 2, by norm_num, by norm_num⟩).2 : Fin 4 → ℝ) c = 0 := by
    refine ⟨0, 2, by decide, by decide, ?_, ?_, fun c h0 h2 => ?_⟩
    · rw [hval, if_pos rfl, if_neg (by decide)]
      norm_num
    · rw [hval, if_neg (by decide), if_pos rfl]
      norm_num
    · rw [hval, if_neg h0, if_neg h2]
      simp
  obtain ⟨k, l, hf, hkl, hk, hl, -⟩ := hP.mpr hright
  change figureEightFirst 0 k l = false at hf
  rw [hval] at hk hl
  have hk01 : k = 0 ∨ k = 1 := by
    by_contra hne
    rw [if_neg (not_or.1 hne).1, if_neg (not_or.1 hne).2] at hk
    simp at hk
  have hl01 : l = 0 ∨ l = 1 := by
    by_contra hne
    rw [if_neg (not_or.1 hne).1, if_neg (not_or.1 hne).2] at hl
    simp at hl
  rcases hk01 with rfl | rfl <;> rcases hl01 with rfl | rfl <;>
    first
    | exact hkl rfl
    | exact absurd hf (by decide)

end FigureEight

section Moves

variable {K : TetrahedralGluing τ} {L : TetrahedralGluing (τ ⊕ Fin 2)}

/-- A triangular 0–2 move adds exactly one vertex, a vertex of both new tetrahedra: the old vertices
stay apart and are different from it, and every other vertex is an old one. -/
theorem exists_new_vertex_of_isMove02 (h : K.IsMove02 L) : ∃ v : L.space,
    (∃ j, ∀ i, L.vertex (.inr i) j = v) ∧ (∀ t a, L.vertex (.inl t) a ≠ v) ∧
    (∀ s a, L.vertex s a = v ∨ ∃ t b, L.vertex (.inl t) b = L.vertex s a) ∧
    ∀ t a t' a', L.vertex (.inl t) a = L.vertex (.inl t') a' ↔ K.vertex t a = K.vertex t' a' := by
  classical
  have ai (σ : Equiv.Perm (Fin 4)) (c : Fin 4) : σ (σ⁻¹ c) = c := σ.apply_symm_apply c
  have ia (σ : Equiv.Perm (Fin 4)) (c : Fin 4) : σ⁻¹ (σ c) = c := σ.symm_apply_apply c
  obtain ⟨f₀, j, hin, h0, h1, hv, hkeep⟩ := h
  set ρ := L.vertexMap (.inl f₀.1, f₀.2) with hρ
  have hρj : ρ f₀.2 = j := (L.vertexMap_self (.inl f₀.1, f₀.2)).trans (congrArg Prod.snd h0)
  have back0 : L.partner (.inr 0, j) = (.inl f₀.1, f₀.2) ∧ L.vertexMap (.inr 0, j) = ρ⁻¹ := by
    rw [← h0]
    exact ⟨L.partner_partner _, L.vertexMap_partner _⟩
  have back1 : L.partner (.inr 1, j) = (.inl (K.partner f₀).1, (K.partner f₀).2) ∧
      L.vertexMap (.inr 1, j) = K.vertexMap f₀ * ρ⁻¹ := by
    rw [← h1]
    refine ⟨L.partner_partner _, (L.vertexMap_partner _).trans ?_⟩
    rw [hv, mul_inv_rev, inv_inv]
  have inner (i : Fin 2) {k : Fin 4} (hk : k ≠ j) :
      L.partner (.inr i, k) = (.inr (1 - i), k) ∧ L.vertexMap (.inr i, k) = 1 := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hin k hk
    · rw [← (hin k hk).1]
      exact ⟨L.partner_partner _, by rw [L.vertexMap_partner, (hin k hk).2, inv_one]⟩
  -- the old vertex at a corner, if there is one
  let n : τ ⊕ Fin 2 → Fin 4 → Option K.space := Sum.elim (fun t a => some (K.vertex t a))
    fun _ a => if a = j then none else some (K.vertex f₀.1 (ρ⁻¹ a))
  have hn : ∀ f c, c ≠ f.2 → n (L.partner f).1 (L.vertexMap f c) = n f.1 c := by
    rintro ⟨t | i, b⟩ c hc
    · by_cases hf : (t, b) = f₀
      · subst hf
        rw [h0]
        have : ρ c ≠ j := fun e => hc (ρ.injective (e.trans hρj.symm))
        simp [n, ← hρ, this]
      · by_cases hf' : (t, b) = K.partner f₀
        · have e1 : (Sum.inl t, b) = ((Sum.inl (K.partner f₀).1, (K.partner f₀).2) :
              (τ ⊕ Fin 2) × Fin 4) := by rw [← hf']
          have hc' : (K.vertexMap f₀)⁻¹ c ≠ f₀.2 := fun e => hc <| by
            have := K.vertexMap_self f₀
            rw [← e, ai] at this
            exact this.trans (congrArg Prod.snd hf').symm
          have h3 : ρ ((K.vertexMap f₀)⁻¹ c) ≠ j := fun e =>
            hc' (ρ.injective (e.trans hρj.symm))
          have h4 := K.vertex_vertexMap f₀ hc'
          rw [ai, ← hf'] at h4
          rw [e1, h1, hv]
          simp only [n, Sum.elim_inr, Equiv.Perm.mul_apply, h3, if_false, ia]
          rw [← hf']
          exact congrArg some h4.symm
        · have := hkeep (t, b) hf hf'
          rw [this.1, this.2]
          exact congrArg some (K.vertex_vertexMap (t, b) hc)
    · by_cases hb : b = j
      · subst hb
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [back0.1, back0.2]
          exact (if_neg hc).symm
        · rw [back1.1, back1.2]
          refine Eq.trans ?_ (if_neg hc).symm
          have : ρ⁻¹ c ≠ f₀.2 := fun e => hc (by rw [← hρj, ← e, ai])
          exact congrArg some (K.vertex_vertexMap f₀ this)
      · rw [(inner i hb).1, (inner i hb).2]
        rfl
  have vnew (i : Fin 2) : L.vertex (.inr i) j = L.vertex (.inr 0) j := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    · obtain ⟨k, hk⟩ := exists_ne j
      have := L.vertex_vertexMap (.inr 1, k) (c := j) hk.symm
      rw [(inner 1 hk).1, (inner 1 hk).2] at this
      exact this.symm
  have vold (i : Fin 2) {a : Fin 4} (ha : a ≠ j) :
      L.vertex (.inr i) a = L.vertex (.inl f₀.1) (ρ⁻¹ a) := by
    have e0 : L.vertex (.inr 0) a = L.vertex (.inl f₀.1) (ρ⁻¹ a) := by
      have := L.vertex_vertexMap (.inr 0, j) (c := a) ha
      rw [back0.1, back0.2] at this
      exact this.symm
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact e0
    · obtain ⟨b, hb, hab⟩ := (by decide : ∀ j a : Fin 4, ∃ b, b ≠ j ∧ a ≠ b) j a
      have := L.vertex_vertexMap (.inr 1, b) (c := a) hab
      rw [(inner 1 hb).1, (inner 1 hb).2] at this
      exact this.symm.trans e0
  refine ⟨L.vertex (.inr 0) j, ⟨j, vnew⟩, fun t a h => ?_, ?_, fun t a t' a' => ⟨fun h => ?_, ?_⟩⟩
  · have := L.names_eq_of_vertex_eq hn h
    simp [n] at this
  · rintro (t | i) a
    · exact .inr ⟨t, a, rfl⟩
    · by_cases ha : a = j
      · exact .inl (ha ▸ vnew i)
      · exact .inr ⟨_, _, (vold i ha).symm⟩
  · exact Option.some_injective _ (L.names_eq_of_vertex_eq hn h)
  · have key (c : Fin 4) (hc : c ≠ f₀.2) : L.vertex (.inl (K.partner f₀).1) (K.vertexMap f₀ c) =
        L.vertex (.inl f₀.1) c := by
      have h3 : ρ c ≠ j := fun e => hc (ρ.injective (e.trans hρj.symm))
      have e1 := L.vertex_vertexMap (.inr 1, j) h3
      rw [back1.1, back1.2, Equiv.Perm.mul_apply, ia] at e1
      rw [e1, vold 1 h3, ia]
    refine K.names_eq_of_vertex_eq (n := fun t => L.vertex (.inl t)) fun f c hc => ?_
    by_cases hf : f = f₀
    · subst hf
      exact key c hc
    by_cases hf' : f = K.partner f₀
    · subst hf'
      have e1 : K.vertexMap f₀ (K.vertexMap (K.partner f₀) c) = c := by
        rw [K.vertexMap_partner, ai]
      have e2 := key (K.vertexMap (K.partner f₀) c) fun e => hc <| by
        rw [← e1, e, K.vertexMap_self]
      rw [e1] at e2
      rw [K.partner_partner]
      exact e2.symm
    · have := L.vertex_vertexMap (.inl f.1, f.2) hc
      rwa [(hkeep f hf hf').1, (hkeep f hf hf').2] at this

/-- The number of vertices grows by one in a triangular 0–2 move. -/
theorem ncard_vertices_of_isMove02 [Finite τ] (h : K.IsMove02 L) :
    (Set.range fun x : (τ ⊕ Fin 2) × Fin 4 => L.vertex x.1 x.2).ncard =
      (Set.range fun x : τ × Fin 4 => K.vertex x.1 x.2).ncard + 1 := by
  classical
  obtain ⟨v, ⟨j, hj⟩, hne, hall, hiff⟩ := exists_new_vertex_of_isMove02 h
  have hL : (Set.range fun x : (τ ⊕ Fin 2) × Fin 4 => L.vertex x.1 x.2) =
      insert v (Set.range fun x : τ × Fin 4 => L.vertex (.inl x.1) x.2) := by
    ext p
    constructor
    · rintro ⟨⟨s, a⟩, rfl⟩
      obtain h | ⟨t, b, h⟩ := hall s a
      · exact .inl h
      · exact .inr ⟨(t, b), h⟩
    · rintro (rfl | ⟨⟨t, b⟩, rfl⟩)
      · exact ⟨(.inr 0, j), hj 0⟩
      · exact ⟨(.inl t, b), rfl⟩
  rw [hL, Set.ncard_insert_of_notMem (by rintro ⟨⟨t, a⟩, h⟩; exact hne t a h) (Set.finite_range _)]
  congr 1
  refine (Set.ncard_congr (fun p hp => L.vertex (.inl hp.choose.1) hp.choose.2) ?_ ?_ ?_).symm
  · exact fun p hp => ⟨hp.choose, rfl⟩
  · intro p q hp hq h
    rw [← hp.choose_spec, ← hq.choose_spec]
    exact (hiff _ _ _ _).1 h
  · rintro _ ⟨⟨t, a⟩, rfl⟩
    have hp : ∃ x : τ × Fin 4, K.vertex x.1 x.2 = K.vertex t a := ⟨(t, a), rfl⟩
    exact ⟨_, hp, (hiff _ _ _ _).2 hp.choose_spec⟩

end Moves

end TetrahedralGluing.Sanity

/-!
# Tests for cone neighbourhoods, pseudo 3-manifolds and singular points

A cone neighbourhood of a point is a neighbourhood with a homeomorphism onto a cone that carries
the point to the vertex.  The tests: closed balls of `ℝ³` and segments of the line are cone
neighbourhoods of their centres over the unit sphere, and a cone of its vertex; a cone
neighbourhood is connected, compact over a compact space, and stays connected over a connected
space when the point is removed, so that the midpoint of a segment has no cone neighbourhood over
a point and no point of the line one over a connected space.  Every 3-manifold is a pseudo
3-manifold without singular points, for instance `ℝ³`, the 3-sphere and the doubled tetrahedron;
the line and a point are not pseudo 3-manifolds; the notions are invariant under homeomorphism;
the vertex of the cone over the torus is a singular point.  The pairs of complex numbers of equal
norm, the cone over the torus `‖u‖ = ‖v‖ = 1`, form a pseudo 3-manifold that is not a
3-manifold: the origin is a singular point, and the only one.
-/

namespace PseudoThreeManifold.Sanity

open Set Metric Topology

section ConeNeighborhood

variable {M : Type*} [TopologicalSpace M] {X : Type*} [TopologicalSpace X]

/-- In `ℝ³` the closed ball of radius `r > 0` around a point is a cone neighbourhood of the point
over the 2-sphere: the class of `(x, t)` in the cone corresponds to `c + (r t) • x`. -/
theorem isConeNeighborhood_closedBall (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    IsConeNeighborhood c (closedBall c r) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  IsConeNeighborhood.closedBall c hr

/-- On the real line the segment `[c - r, c + r]` is a cone neighbourhood of its midpoint over
the two-point space `{-1, 1}`, the unit sphere of the line. -/
theorem isConeNeighborhood_Icc (c : ℝ) {r : ℝ} (hr : 0 < r) :
    IsConeNeighborhood c (Icc (c - r) (c + r)) (sphere (0 : ℝ) 1) := by
  rw [← Real.closedBall_eq_Icc]
  exact IsConeNeighborhood.closedBall c hr

/-- The cone over any space is a cone neighbourhood of its vertex. -/
theorem isConeNeighborhood_univ (x : X) :
    IsConeNeighborhood (Quot.mk _ (x, 0) : ClosedCone X) univ X :=
  ⟨Filter.univ_mem, Homeomorph.Set.univ _, x, rfl⟩

/-- A cone neighbourhood of a point is a neighbourhood of the point that is connected, and
compact when it is a cone over a compact space. -/
theorem isConnected_of_isConeNeighborhood {p : M} {U : Set M} (h : IsConeNeighborhood p U X) :
    U ∈ 𝓝 p ∧ IsConnected U ∧ (CompactSpace X → IsCompact U) :=
  ⟨h.mem_nhds, h.isConnected, fun _ => h.isCompact⟩

/-- A cone neighbourhood over a connected space stays connected when its point is removed: the
complement of the vertex in the cone is the product of the space with a half-open interval. -/
theorem isPreconnected_diff_of_isConeNeighborhood [PreconnectedSpace X] {p : M} {U : Set M}
    (h : IsConeNeighborhood p U X) : IsPreconnected (U \ {p}) :=
  h.isPreconnected_diff

/-- The point must go to the vertex: the segment `[0, 1]`, which is the cone over a point, is not
a cone neighbourhood over a point of its midpoint, although it is homeomorphic to that cone. -/
theorem not_isConeNeighborhood_midpoint :
    ¬IsConeNeighborhood
      (Quot.mk _ ((), ⟨1 / 2, by norm_num, by norm_num⟩) : ClosedCone Unit) univ Unit := by
  intro h
  have hc := h.isPreconnected_diff.image _ ConeQuotient.continuous_height.continuousOn
  have hne : ∀ t : unitInterval, (t : ℝ) ≠ 1 / 2 → (Quot.mk _ ((), t) : ClosedCone Unit) ∈
      (univ : Set (ClosedCone Unit)) \
        {(Quot.mk _ ((), ⟨1 / 2, by norm_num, by norm_num⟩) : ClosedCone Unit)} :=
    fun t ht => ⟨mem_univ _, fun h0 => ht (congrArg ConeQuotient.height h0)⟩
  have h0 := mem_image_of_mem ConeQuotient.height (hne 0 (by norm_num))
  have h1 := mem_image_of_mem ConeQuotient.height (hne 1 (by norm_num))
  obtain ⟨q, ⟨-, hq⟩, hq2⟩ := hc.Icc_subset h0 h1
    (show (1 / 2 : ℝ) ∈ Icc (ConeQuotient.height (Quot.mk _ ((), (0 : unitInterval))))
      (ConeQuotient.height (Quot.mk _ ((), (1 : unitInterval)))) from
        ⟨by norm_num [ConeQuotient.height_mk], by norm_num [ConeQuotient.height_mk]⟩)
  induction q using Quot.ind with | _ a => ?_
  exact hq (congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext hq2)))

/-- No point of the real line has a cone neighbourhood over a connected space: removing the point
disconnects each of its neighbourhoods. -/
theorem not_isConeNeighborhood_real [PreconnectedSpace X] (p : ℝ) (U : Set ℝ) :
    ¬IsConeNeighborhood p U X :=
  IsConeNeighborhood.not_real p U

/-- Cone neighbourhoods are carried along open embeddings, in particular along
homeomorphisms. -/
theorem isConeNeighborhood_image {N : Type*} [TopologicalSpace N] {f : M → N}
    (hf : IsOpenEmbedding f) {p : M} {U : Set M} (h : IsConeNeighborhood p U X) :
    IsConeNeighborhood (f p) (f '' U) X :=
  h.image hf

end ConeNeighborhood

section PseudoManifold

variable {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]

/-- Every 3-manifold, that is every space with charts into `ℝ³`, is a pseudo 3-manifold having
no singular point: the preimage of a closed ball under a chart is a cone neighbourhood over the
2-sphere. -/
theorem isPseudoThreeManifold_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    IsPseudoThreeManifold M ∧ ∀ p : M, ¬IsConeSingularPoint p :=
  ⟨IsPseudoThreeManifold.of_chartedSpace, not_isConeSingularPoint_of_chartedSpace⟩

/-- Euclidean 3-space is a pseudo 3-manifold. -/
theorem isPseudoThreeManifold_euclideanSpace : IsPseudoThreeManifold (EuclideanSpace ℝ (Fin 3)) :=
  IsPseudoThreeManifold.of_chartedSpace

/-- The 3-sphere is a pseudo 3-manifold. -/
theorem isPseudoThreeManifold_sphere :
    IsPseudoThreeManifold (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  IsPseudoThreeManifold.of_chartedSpace

/-- Being a pseudo 3-manifold is invariant under homeomorphism. -/
theorem isPseudoThreeManifold_of_homeomorph (hM : IsPseudoThreeManifold M) (f : M ≃ₜ N) :
    IsPseudoThreeManifold N :=
  hM.of_homeomorph f

/-- The glued space of the doubled tetrahedron, a 3-sphere, is a pseudo 3-manifold. -/
theorem isPseudoThreeManifold_doubleGluing_space :
    IsPseudoThreeManifold Canon.Models.DoubledTetrahedron.doubleGluing.space :=
  isPseudoThreeManifold_sphere.of_homeomorph Canon.Models.DoubledTetrahedron.kHomeoSphere.symm

/-- The pairs of complex numbers of equal norm form a pseudo 3-manifold that is not a 3-manifold.
This set is the cone from the origin over the torus `‖u‖ = ‖v‖ = 1`: its part `‖u‖ ≤ 1` is a cone
neighbourhood of the origin over the torus, and away from the origin it is the product of the
torus with a line, a 3-manifold. -/
theorem isPseudoThreeManifold_torusCone :
    IsPseudoThreeManifold {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖} :=
  _root_.isPseudoThreeManifold_torusCone

/-- Every point of a pseudo 3-manifold has a compact connected neighbourhood that stays connected
when the point is removed: the surfaces `Σ_p` are compact and connected. -/
theorem exists_nhds_of_isPseudoThreeManifold (hM : IsPseudoThreeManifold M) (p : M) :
    ∃ U ∈ 𝓝 p, IsCompact U ∧ IsConnected U ∧ IsPreconnected (U \ {p}) :=
  hM.exists_nhds p

/-- The real line is not a pseudo 3-manifold. -/
theorem not_isPseudoThreeManifold_real : ¬IsPseudoThreeManifold ℝ :=
  _root_.not_isPseudoThreeManifold_real

/-- A one-point space is not a pseudo 3-manifold: a cone over a nonempty space has more than one
point. -/
theorem not_isPseudoThreeManifold_punit : ¬IsPseudoThreeManifold PUnit := fun h => by
  obtain ⟨S, tS, cS, -, -, h3, U, hU, e, x, -⟩ := h PUnit.unit
  have h01 : e.symm (Quot.mk _ (x, 0)) = e.symm (Quot.mk _ (x, 1)) := Subsingleton.elim _ _
  have := congrArg ConeQuotient.height (e.symm.injective h01)
  simp [ConeQuotient.height_mk] at this

end PseudoManifold

section SingularPoint

variable {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]

/-- No point of Euclidean 3-space is singular. -/
theorem not_isConeSingularPoint_euclideanSpace (p : EuclideanSpace ℝ (Fin 3)) :
    ¬IsConeSingularPoint p :=
  not_isConeSingularPoint_of_chartedSpace p

/-- The vertex of the cone over the torus is a singular point: it has a cone neighbourhood over
the torus, the cone itself, and none over the 2-sphere, because a small loop around one circle
factor is not null-homotopic off the vertex. -/
theorem isConeSingularPoint_vertex_torus (a : Circle × Circle) :
    IsConeNeighborhood (Quot.mk _ (a, 0) : ClosedCone (Circle × Circle)) univ (Circle × Circle) ∧
      IsConeSingularPoint (Quot.mk _ (a, 0) : ClosedCone (Circle × Circle)) :=
  ⟨isConeNeighborhood_univ a, isConeSingularPoint_vertex_prod_circle a⟩

/-- The singular points of the cone over the torus, the set of the pairs of complex numbers of
equal norm: the origin, and no other point.  At the origin a small loop around one circle of the
torus is not null-homotopic off the origin, as it would be in a cone over the 2-sphere; every
other point has a neighbourhood in the product of the torus with a line. -/
theorem isConeSingularPoint_torusCone_iff (p : {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖}) :
    IsConeSingularPoint p ↔ (p : ℂ × ℂ) = 0 :=
  (_root_.isConeSingularPoint_torusCone_iff p).trans
    ⟨fun h => h ▸ ConeQuotient.coe_torusConeVertex, fun h => Subtype.ext h⟩

/-- Homeomorphisms carry singular points to singular points. -/
theorem isConeSingularPoint_homeomorph_iff (f : M ≃ₜ N) (p : M) :
    IsConeSingularPoint (f p) ↔ IsConeSingularPoint p :=
  _root_.isConeSingularPoint_homeomorph_iff f p

/-- Outside pseudo 3-manifolds the predicate only says that the point has no cone neighbourhood
over the 2-sphere: every point of the real line satisfies it. -/
theorem isConeSingularPoint_real (p : ℝ) : IsConeSingularPoint p :=
  _root_.isConeSingularPoint_real p

end SingularPoint

end PseudoThreeManifold.Sanity

/-!
# Tests for triangulations of a space by glued tetrahedra

A triangulation of a space `M` is a gluing of finitely many tetrahedra with a homeomorphism from
its glued space onto `M` that carries some vertex to each singular point of `M`; a vertex that
goes to a point that is not singular is an inner vertex.  The tests: a space has a triangulation
exactly when these data exist for it; a triangulated space is compact and has finitely many
singular points and finitely many inner vertices, so that the real line has no triangulation;
the doubled tetrahedron with its homeomorphism onto the 3-sphere is a triangulation of the
3-sphere, with `2` tetrahedra, whose eight corners are inner vertices, four in number, while the
centre of a tetrahedron is not an inner vertex; four tetrahedra triangulate the suspension of the
torus, with three vertices, of which the two poles are the singular points of the space, so that
one is an inner vertex and two are not.
-/

namespace SingularTriangulation.Sanity

open Set Metric Canon.Models.DoubledTetrahedron

section General

variable {M : Type*} [TopologicalSpace M]

/-- A space has a triangulation exactly when the three data of the source exist for it: finitely
many tetrahedra, a pairing of their faces, and a homeomorphism from the glued space onto the
space that carries some vertex to each singular point. -/
theorem nonempty_singularTriangulation_iff :
    Nonempty (SingularTriangulation M) ↔
      ∃ (n : ℕ) (g : TetrahedralGluing (Fin n)) (h : g.space ≃ₜ M),
        ∀ p : M, IsConeSingularPoint p → ∃ t a, h (g.vertex t a) = p :=
  ⟨fun ⟨T⟩ => ⟨T.n, T.gluing, T.homeo, T.isVertex_of_singular⟩,
    fun ⟨n, g, h, hs⟩ => ⟨⟨n, g, h, hs⟩⟩⟩

/-- A space that has a triangulation is compact: it is the image of the glued space of finitely
many tetrahedra. -/
theorem compactSpace_of_singularTriangulation (T : SingularTriangulation M) : CompactSpace M :=
  T.homeo.compactSpace

/-- The vertices of a triangulation are finitely many points of the space. -/
theorem finite_range_vertex (T : SingularTriangulation M) :
    (range fun p : Fin T.n × Fin 4 => T.homeo (T.gluing.vertex p.1 p.2)).Finite :=
  finite_range _

/-- A triangulated space has finitely many singular points: each of them is a vertex of the
triangulation. -/
theorem finite_setOf_isConeSingularPoint (T : SingularTriangulation M) :
    {p : M | IsConeSingularPoint p}.Finite :=
  (finite_range_vertex T).subset fun p hp => by
    obtain ⟨t, a, h⟩ := T.isVertex_of_singular p hp
    exact ⟨(t, a), h⟩

/-- A point of a tetrahedron with two positive barycentric coordinates, for instance a point
inside an edge or inside a face, is identified with no corner, so its image in a triangulated
space is not a singular point. -/
theorem not_isConeSingularPoint_of_pos_pos (T : SingularTriangulation M) (t : Fin T.n)
    (x : stdSimplex ℝ (Fin 4)) {i j : Fin 4} (hij : i ≠ j) (hi : 0 < (x : Fin 4 → ℝ) i)
    (hj : 0 < (x : Fin 4 → ℝ) j) : ¬IsConeSingularPoint (T.homeo (Quot.mk _ ⟨t, x⟩)) := by
  intro h
  obtain ⟨t', a, ha⟩ := T.isVertex_of_singular _ h
  let twoPos : (Σ _ : Fin T.n, stdSimplex ℝ (Fin 4)) → Prop := fun z =>
    ∃ i j : Fin 4, i ≠ j ∧ 0 < (z.2 : Fin 4 → ℝ) i ∧ 0 < (z.2 : Fin 4 → ℝ) j
  have hmap : ∀ y z : Σ _ : Fin T.n, stdSimplex ℝ (Fin 4), T.gluing.Glued y z →
      twoPos y → twoPos z := by
    rintro y z ⟨c, -, -, hc⟩ ⟨i, j, hij, hi, hj⟩
    exact ⟨T.gluing.vertexMap (y.1, c) i, T.gluing.vertexMap (y.1, c) j,
      fun e => hij ((T.gluing.vertexMap (y.1, c)).injective e),
      (hc i).symm ▸ hi, (hc j).symm ▸ hj⟩
  have hwd : ∀ y z : Σ _ : Fin T.n, stdSimplex ℝ (Fin 4), T.gluing.Glued y z →
      twoPos y = twoPos z := fun y z hyz => propext
    ⟨hmap y z hyz, hmap z y (TetrahedralGluing.Sanity.glued_symm T.gluing hyz)⟩
  have h' : twoPos ⟨t', Pi.single a 1, single_mem_stdSimplex ℝ a⟩ = twoPos ⟨t, x⟩ :=
    congrArg (Quot.lift twoPos hwd) (T.homeo.injective ha)
  obtain ⟨k, l, hkl, hk, hl⟩ := h'.mpr ⟨i, j, hij, hi, hj⟩
  refine hkl ?_
  have hzero : ∀ c : Fin 4, 0 < (Pi.single a 1 : Fin 4 → ℝ) c → c = a := fun c hc => by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hc
    exact lt_irrefl _ hc
  rw [hzero k hk, hzero l hl]

/-- A triangulation has finitely many inner vertices. -/
theorem finite_setOf_isInnerVertex (T : SingularTriangulation M) :
    {p : M | T.IsInnerVertex p}.Finite :=
  (finite_range_vertex T).subset fun p hp => by
    obtain ⟨⟨t, a, h⟩, -⟩ := hp
    exact ⟨(t, a), h⟩

/-- A vertex of a triangulation is an inner vertex exactly when it is not a singular point of
the space. -/
theorem isInnerVertex_vertex_iff (T : SingularTriangulation M) (t : Fin T.n) (a : Fin 4) :
    T.IsInnerVertex (T.homeo (T.gluing.vertex t a)) ↔
      ¬IsConeSingularPoint (T.homeo (T.gluing.vertex t a)) :=
  ⟨fun h => h.2, fun h => ⟨⟨t, a, rfl⟩, h⟩⟩

/-- A triangulated space is a pseudo 3-manifold exactly when each vertex that is a singular point
has a cone neighbourhood over a closed connected surface: every other point has one over the
2-sphere, as the singular points lie at the vertices. -/
theorem isPseudoThreeManifold_iff_of_triangulation (T : SingularTriangulation M) :
    IsPseudoThreeManifold M ↔ ∀ t a, IsConeSingularPoint (T.homeo (T.gluing.vertex t a)) →
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S),
        CompactSpace S ∧ T2Space S ∧ ConnectedSpace S ∧
          ∃ U : Set M, IsConeNeighborhood (T.homeo (T.gluing.vertex t a)) U S := by
  refine ⟨fun h t a _ => h _, fun h p => ?_⟩
  by_cases hp : IsConeSingularPoint p
  · obtain ⟨t, a, rfl⟩ := T.isVertex_of_singular p hp
    exact h t a hp
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    exact ⟨sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, inferInstance, inferInstance, inferInstance,
      inferInstance, connectedSpace_sphere_three, not_not.1 hp⟩

end General

/-- The real line has no triangulation: it is not compact. -/
theorem isEmpty_singularTriangulation_real : IsEmpty (SingularTriangulation ℝ) :=
  ⟨fun T => by
    have := compactSpace_of_singularTriangulation T
    exact noncompact_univ ℝ isCompact_univ⟩

/-- The doubled tetrahedron as a triangulation of the 3-sphere: its two tetrahedra, its face
pairing, and the homeomorphism from its glued space onto the sphere.  The sphere, a 3-manifold,
has no singular point. -/
noncomputable def sphereTriangulation :
    SingularTriangulation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  n := 2
  gluing := doubleGluing
  homeo := kHomeoSphere
  isVertex_of_singular p hp := absurd hp (not_isConeSingularPoint_of_chartedSpace p)

/-- The triangulation of the 3-sphere by the doubled tetrahedron has two tetrahedra. -/
theorem sphereTriangulation_n : sphereTriangulation.n = 2 :=
  rfl

/-- Every corner of the doubled tetrahedron is an inner vertex of the triangulation of the
3-sphere. -/
theorem sphereTriangulation_isInnerVertex (t : Fin 2) (a : Fin 4) :
    sphereTriangulation.IsInnerVertex (kHomeoSphere (doubleGluing.vertex t a)) :=
  ⟨⟨t, a, rfl⟩, not_isConeSingularPoint_of_chartedSpace _⟩

/-- The triangulation of the 3-sphere by the doubled tetrahedron has exactly four inner
vertices: the images of the four corners of the first tetrahedron, which are those of the
second. -/
theorem sphereTriangulation_ncard_isInnerVertex :
    {p | sphereTriangulation.IsInnerVertex p}.ncard = 4 := by
  have hinj : Function.Injective fun a : Fin 4 => kHomeoSphere (doubleGluing.vertex 0 a) :=
    kHomeoSphere.injective.comp vertex_zero_injective
  have h : {p | sphereTriangulation.IsInnerVertex p} =
      range fun a : Fin 4 => kHomeoSphere (doubleGluing.vertex 0 a) := by
    ext p
    constructor
    · intro hp
      obtain ⟨t, a, rfl⟩ : ∃ (t : Fin 2) (a : Fin 4),
          kHomeoSphere (doubleGluing.vertex t a) = p := hp.1
      refine ⟨a, ?_⟩
      fin_cases t
      · rfl
      · exact congrArg kHomeoSphere
          (TetrahedralGluing.Sanity.doubleGluing_vertex_zero_eq_one a)
    · rintro ⟨a, rfl⟩
      exact sphereTriangulation_isInnerVertex 0 a
  rw [h, ncard_range_of_injective hinj]
  simp

/-- The centre of a tetrahedron of the doubled tetrahedron is not an inner vertex of the
triangulation of the 3-sphere: it is identified with no vertex. -/
theorem sphereTriangulation_not_isInnerVertex_barycentre (t : Fin 2) :
    ¬sphereTriangulation.IsInnerVertex
      (kHomeoSphere (Quot.mk _ ⟨t, barycentre, barycentre_mem⟩)) := by
  intro hin
  obtain ⟨t', a, h⟩ : ∃ (t' : Fin 2) (a : Fin 4), kHomeoSphere (doubleGluing.vertex t' a) =
      kHomeoSphere (Quot.mk _ ⟨t, barycentre, barycentre_mem⟩) := hin.1
  have h1 : (Quot.mk _ ⟨t, barycentre, barycentre_mem⟩ : doubleGluing.space) =
      Quot.mk _ ⟨t', Pi.single a 1, single_mem_stdSimplex ℝ a⟩ :=
    (kHomeoSphere.injective h).symm
  rw [TetrahedralGluing.Sanity.mk_eq_mk_iff_of_pos doubleGluing
    (x := ⟨t, barycentre, barycentre_mem⟩) (fun c => by
      change 0 < barycentre c
      norm_num [barycentre])] at h1
  have h2 := congrArg
    (fun x : Σ _ : Fin 2, stdSimplex ℝ (Fin 4) => (x.2 : Fin 4 → ℝ) (a + 1)) h1
  have hb : a + 1 ≠ a := by
    clear h h1 h2 hin
    decide +revert
  change barycentre (a + 1) = (Pi.single a 1 : Fin 4 → ℝ) (a + 1) at h2
  rw [Pi.single_eq_of_ne hb] at h2
  norm_num [barycentre] at h2

section TorusSuspension

open TorusSuspension

/-- A point of the suspension of the torus that is no pole is not singular: off the poles the
suspension is the product of the torus with a line, a 3-manifold. -/
theorem torusSuspension_not_isConeSingularPoint {p : space} (hn : p ≠ northPole)
    (hs : p ≠ southPole) : ¬IsConeSingularPoint p := by
  obtain ⟨a, rfl⟩ := exists_polar_eq hn hs
  let _ := ConeQuotient.chartedSpaceTorusProdReal
  obtain ⟨U, hU⟩ := IsConeNeighborhood.exists_of_chartedSpace (E := EuclideanSpace ℝ (Fin 3)) a
  exact fun h => h ⟨_, hU.image (f := fun a => (polar a : space)) isOpenEmbedding_polar⟩

/-- The poles of the suspension of the torus are singular points: a small loop around one circle
of the torus is not null-homotopic off the pole, as it would be in a cone over the 2-sphere. -/
theorem torusSuspension_isConeSingularPoint_pole :
    IsConeSingularPoint northPole ∧ IsConeSingularPoint southPole := by
  have h : IsConeSingularPoint northPole := by
    rintro ⟨U, hU, e, x, hx⟩
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    exact not_homeomorph_northPole hU e x hx
  refine ⟨h, ?_⟩
  rw [← isConeSingularPoint_homeomorph_iff flipPoles, flipPoles_southPole]
  exact h

/-- The singular points of the suspension of the torus are its two poles. -/
theorem torusSuspension_setOf_isConeSingularPoint :
    {p : space | IsConeSingularPoint p} = {northPole, southPole} := by
  ext p
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hp
    exact torusSuspension_not_isConeSingularPoint (fun e => hp (.inl e)) (fun e => hp (.inr e)) h
  · rintro (rfl | rfl)
    exacts [torusSuspension_isConeSingularPoint_pole.1, torusSuspension_isConeSingularPoint_pole.2]

/-- The suspension of the torus triangulated by four tetrahedra: two triangles make the torus,
and each of them is coned from each of the two poles. -/
noncomputable def torusSuspensionTriangulation : SingularTriangulation space where
  n := 4
  gluing :=
    { partner := partner
      vertexMap := vertexMap
      partner_partner := by decide
      partner_ne := by decide
      vertexMap_self := by decide
      vertexMap_partner := by decide }
  homeo := TorusSuspension.homeo
  isVertex_of_singular p hp := by
    have h : p ∈ {p : space | IsConeSingularPoint p} := hp
    rw [torusSuspension_setOf_isConeSingularPoint] at h
    rcases h with rfl | rfl
    exacts [⟨0, 3, (coord_single 0 3).trans rfl⟩, ⟨2, 3, (coord_single 2 3).trans rfl⟩]

/-- The vertices of the triangulation of the suspension of the torus are three points: the two
poles and the common image of the corners of the two triangles. -/
theorem torusSuspensionTriangulation_vertices :
    {p | ∃ t a, torusSuspensionTriangulation.homeo
      (torusSuspensionTriangulation.gluing.vertex t a) = p} =
      {northPole, southPole, equatorPoint} := by
  have hv : ∀ t a : Fin 4, torusSuspensionTriangulation.homeo
      (torusSuspensionTriangulation.gluing.vertex t a) =
      if a = 3 then (if isNorth t then northPole else southPole) else equatorPoint :=
    coord_single
  ext p
  constructor
  · rintro ⟨t, a, rfl⟩
    refine (hv t a).symm ▸ ?_
    split_ifs
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨(0 : Fin 4), 3, (hv 0 3).trans rfl⟩, ⟨(2 : Fin 4), 3, (hv 2 3).trans rfl⟩,
      ⟨(0 : Fin 4), 0, (hv 0 0).trans rfl⟩]

/-- A vertex that is a singular point is no inner vertex: the poles of the suspension of the
torus are vertices of its triangulation and not inner vertices. -/
theorem torusSuspensionTriangulation_not_isInnerVertex_pole :
    (∃ t a, torusSuspensionTriangulation.homeo
      (torusSuspensionTriangulation.gluing.vertex t a) = northPole) ∧
      ¬torusSuspensionTriangulation.IsInnerVertex northPole ∧
      ¬torusSuspensionTriangulation.IsInnerVertex southPole :=
  ⟨torusSuspensionTriangulation.isVertex_of_singular _ torusSuspension_isConeSingularPoint_pole.1,
    fun h => h.2 torusSuspension_isConeSingularPoint_pole.1,
    fun h => h.2 torusSuspension_isConeSingularPoint_pole.2⟩

/-- Of the three vertices of the triangulation of the suspension of the torus one is an inner
vertex, the point on the equator. -/
theorem torusSuspensionTriangulation_setOf_isInnerVertex :
    {p | torusSuspensionTriangulation.IsInnerVertex p} = {equatorPoint} := by
  ext p
  constructor
  · intro hp
    have h : p ∈ {p | ∃ t a, torusSuspensionTriangulation.homeo
        (torusSuspensionTriangulation.gluing.vertex t a) = p} := hp.1
    rw [torusSuspensionTriangulation_vertices] at h
    rcases h with rfl | rfl | h
    · exact absurd hp torusSuspensionTriangulation_not_isInnerVertex_pole.2.1
    · exact absurd hp torusSuspensionTriangulation_not_isInnerVertex_pole.2.2
    · exact h
  · rintro rfl
    have h : equatorPoint ∈ {p | ∃ t a, torusSuspensionTriangulation.homeo
        (torusSuspensionTriangulation.gluing.vertex t a) = p} := by
      rw [torusSuspensionTriangulation_vertices]
      exact .inr (.inr rfl)
    exact ⟨h, torusSuspension_not_isConeSingularPoint poles_ne.2.1.symm poles_ne.2.2.symm⟩

/-- The triangulation of the suspension of the torus has exactly one inner vertex. -/
theorem torusSuspensionTriangulation_ncard_isInnerVertex :
    {p | torusSuspensionTriangulation.IsInnerVertex p}.ncard = 1 := by
  rw [torusSuspensionTriangulation_setOf_isInnerVertex, ncard_singleton]

/-- The part of nonnegative height of the suspension of the torus is the cone over the torus of
radius `1`, the north pole at the vertex: forget the height. -/
noncomputable def upperHalfHomeo :
    ConeQuotient.torusConeBall 1 ≃ₜ {q : space | 0 ≤ (q : ℂ × ℂ × ℝ).2.2} where
  toFun p := ⟨⟨((p.1 : ℂ × ℂ).1, (p.1 : ℂ × ℂ).2, 1 - ‖(p.1 : ℂ × ℂ).1‖), by
      have h : ‖(p.1 : ℂ × ℂ).1‖ = ‖(p.1 : ℂ × ℂ).2‖ := p.1.2
      have h' : |1 - ‖(p.1 : ℂ × ℂ).1‖| = 1 - ‖(p.1 : ℂ × ℂ).1‖ := abs_of_nonneg (sub_nonneg.2 p.2)
      exact ⟨by rw [h', sub_sub_cancel], by rw [h', sub_sub_cancel, h]⟩⟩,
    (sub_nonneg.2 p.2 : (0 : ℝ) ≤ 1 - ‖(p.1 : ℂ × ℂ).1‖)⟩
  invFun q := ⟨⟨((q.1 : ℂ × ℂ × ℝ).1, (q.1 : ℂ × ℂ × ℝ).2.1), q.1.2.1.trans q.1.2.2.symm⟩,
    q.1.2.1.le.trans (sub_le_self _ (abs_nonneg _))⟩
  left_inv p := rfl
  right_inv q := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
    show 1 - ‖(q.1 : ℂ × ℂ × ℝ).1‖ = _
    rw [q.1.2.1, abs_of_nonneg q.2, sub_sub_cancel]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ ?_) ?_
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ ?_) ?_
    fun_prop

/-- The suspension of the torus is a pseudo 3-manifold: at each pole it is a cone over the torus,
elsewhere a 3-manifold. -/
theorem torusSuspension_isPseudoThreeManifold : IsPseudoThreeManifold space := by
  have hn : IsConeNeighborhood northPole {q : space | 0 ≤ (q : ℂ × ℂ × ℝ).2.2}
      (Circle × Circle) := by
    refine IsConeNeighborhood.of_homeomorph ?_
      ((ConeQuotient.torusConeHomeo one_pos).trans upperHalfHomeo) (1, 1) ?_
    · exact Filter.mem_of_superset
        ((isOpen_lt continuous_const (by fun_prop : Continuous fun q : space =>
          (q : ℂ × ℂ × ℝ).2.2)).mem_nhds (by simp [northPole]))
        fun q (hq : (0 : ℝ) < (q : ℂ × ℂ × ℝ).2.2) => hq.le
    · have h := congrArg Subtype.val (ConeQuotient.torusConeHomeo_vertex one_pos (1, 1))
      refine Subtype.ext ?_
      simp only [Homeomorph.trans_apply, upperHalfHomeo, northPole, Homeomorph.homeomorph_mk_coe,
        Equiv.coe_fn_mk]
      rw [show ((ConeQuotient.torusConeHomeo one_pos (Quot.mk _ ((1, 1), 0))).1 : ℂ × ℂ) = 0 from h]
      simp
  refine (isPseudoThreeManifold_iff_of_triangulation torusSuspensionTriangulation).2
    fun t a hs => ⟨Circle × Circle, inferInstance, ConeQuotient.chartedSpaceTorus, inferInstance,
      inferInstance, inferInstance, ?_⟩
  have hp : torusSuspensionTriangulation.homeo (torusSuspensionTriangulation.gluing.vertex t a) ∈
      {p : space | IsConeSingularPoint p} := hs
  rw [torusSuspension_setOf_isConeSingularPoint] at hp
  obtain hp | hp := hp <;> rw [hp]
  · exact ⟨_, hn⟩
  · have h := hn.image flipPoles.isOpenEmbedding
    rw [show flipPoles northPole = southPole from
      Subtype.ext (by simp [flipPoles, southPole, northPole])] at h
    exact ⟨_, h⟩

/-- Vertices of a triangulation need not be singular points: some triangulation of the suspension
of the torus has an inner vertex. -/
theorem exists_triangulation_isInnerVertex :
    ∃ T : SingularTriangulation space, ∃ p, T.IsInnerVertex p :=
  ⟨torusSuspensionTriangulation, equatorPoint, by
    have h : equatorPoint ∈ {p | torusSuspensionTriangulation.IsInnerVertex p} := by
      rw [torusSuspensionTriangulation_setOf_isInnerVertex]; exact rfl
    exact h⟩

/-- A triangulation need not be simplicial: two vertices of one tetrahedron may go to one point of
the space, as in the suspension of the torus by four tetrahedra. -/
theorem exists_triangulation_vertex_eq :
    ∃ T : SingularTriangulation space, ∃ t a b, a ≠ b ∧
      T.homeo (T.gluing.vertex t a) = T.homeo (T.gluing.vertex t b) :=
  ⟨torusSuspensionTriangulation, (0 : Fin 4), 0, 1, by decide,
    (coord_single 0 0).trans ((coord_single 0 1).trans rfl).symm⟩

end TorusSuspension

end SingularTriangulation.Sanity
