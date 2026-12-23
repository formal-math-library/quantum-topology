import Canon.Skein.QuantumTrace.Basic
import Canon.Skein.Triangulation.Realization

noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace LeadTermSanity

variable {X : Type*} [TopologicalSpace X] {F : Type*} [TopologicalSpace F] (R : Type*) [CommRing R]
  {n : ℕ} {Δ : CombinatorialTriangulation}

/-- The once-punctured torus: two faces, each with sides `a, b, c = 0, 1, 2` counter-clockwise. -/
def puncturedTorus : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- One folded face with sides `a, a, b` (`a = 0`, `b = 1`). -/
def folded : CombinatorialTriangulation where
  Edge := Fin 2
  Face := Unit
  side _ := ![0, 0, 1]
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The gluing relation of `Δ`: side `(f, i)` at `t` to side `(g, j)` at `1 - t` when they carry
one edge, the generator in `IdealRealization.apply_eq_iff`. -/
def glueRel (Δ : CombinatorialTriangulation)
    (x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧
    y.1 = g ∧ y.2.1 = triangleEdge j (σ t)

/-- The surface glued from `Δ`: the faces `Δ²` minus their vertices, modulo `glueRel`, with the
quotient topology. -/
abbrev GluedSurface (Δ : CombinatorialTriangulation) : Type :=
  Quot (glueRel Δ)

/-- Every combinatorial triangulation is the ideal triangulation of its glued surface. -/
def gluedRealization (Δ : CombinatorialTriangulation) : Δ.IdealRealization (GluedSurface Δ) where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- The once-punctured torus ideally triangulated by two triangles with three edges `a, b, c`
(an ideal triangulation in the sense of FKL §3.4 and Frohman §2): the square with opposite sides
identified, cut along a diagonal, its vertex removed — the faces of `puncturedTorus` glued.
Triangulable by FKL §3.4: one puncture, not a sphere with at most two punctures. -/
def puncturedTorusRealization :
    puncturedTorus.IdealRealization (GluedSurface puncturedTorus) :=
  gluedRealization puncturedTorus

/-- With no faces the triangulated surface is empty: the gluing map is onto. Catches a gluing map
that need not be onto.
Catalogue: qt-def-normal-position-of-a-simple-diagram-with-respect-to-a-triang. -/
theorem isEmpty_of_isEmpty_face [IsEmpty Δ.Face] (T : Δ.IdealRealization X) : IsEmpty X :=
  ⟨fun x => by obtain ⟨y, -⟩ := T.isQuotientMap.surjective x; exact isEmptyElim y.1⟩

/-- Two sides carrying one edge are glued by `e_{i+1}(t) ~ e_{j+1}(1 - t)`: each edge is read
backwards on its second side (the orientable gluing of counter-clockwise faces). Catches the
gluing without the reversal.
Catalogue: qt-def-normal-position-of-a-simple-diagram-with-respect-to-a-triang. -/
theorem apply_eq_of_side_eq (T : Δ.IdealRealization X)
    (x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) (i j : Fin 3) (t : I)
    (hne : (x.1, i) ≠ (y.1, j)) (he : Δ.side x.1 i = Δ.side y.1 j)
    (hx : x.2.1 = triangleEdge i t) (hy : y.2.1 = triangleEdge j (σ t)) :
    T.toFun x = T.toFun y :=
  (T.apply_eq_iff x y).2 (Relation.EqvGen.rel _ _ ⟨x.1, y.1, i, j, t, hne, he, rfl, hx, rfl, hy⟩)

/-- Every point of an open side lies on the edge that side carries, not only its middle third.
Catches edges cut down to the middle thirds `CombinatorialTriangulation.sideMiddleThird` of the sides.
Catalogue: qt-def-normal-position-of-a-simple-diagram-with-respect-to-a-triang. -/
theorem apply_mem_edge (T : Δ.IdealRealization X)
    (x : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) (i : Fin 3) (t : I)
    (hx : x.2.1 = triangleEdge i t) : T.toFun x ∈ T.edge (Δ.side x.1 i) :=
  ⟨x, rfl, i, t, rfl, hx⟩

/-- The point `e_{i+1}(t)` of the side `i` of a triangle has barycentric coordinate `0` at the
vertex `i + 2`, the one opposite to that side. -/
theorem triangleEdge_apply_add_two (i : Fin 3) (t : I) : (triangleEdge i t).1 (i + 2) = 0 := by
  fin_cases i <;> simp [triangleEdge]

/-- A point of a face without its vertices lies on at most one side. -/
theorem eq_of_triangleEdge_eq {p : stdSimplex ℝ (Fin 3)} (hp : ∀ j, p.1 j ≠ 1) {i j : Fin 3}
    {s t : I} (hi : p = triangleEdge i s) (hj : p = triangleEdge j t) : i = j := by
  by_contra hij
  have h₁ : p.1 (i + 2) = 0 := by rw [hi]; exact triangleEdge_apply_add_two i s
  have h₂ : p.1 (j + 2) = 0 := by rw [hj]; exact triangleEdge_apply_add_two j t
  have hsum : p.1 0 + p.1 1 + p.1 2 = 1 := by
    have := p.2.2
    rw [Fin.sum_univ_three] at this
    exact this
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  fin_cases i <;> fin_cases j <;> simp_all

/-- Two points of the faces with one image in the surface are equal or lie both on sides: an
ideal triangulation glues nothing but sides. -/
theorem eq_or_side_of_apply_eq (T : Δ.IdealRealization X)
    {x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}}
    (h : T.toFun x = T.toFun y) :
    x = y ∨ ((∃ i t, x.2.1 = triangleEdge i t) ∧ ∃ j s, y.2.1 = triangleEdge j s) := by
  have key := (T.apply_eq_iff x y).1 h
  clear h
  induction key with
  | rel x y h =>
    obtain ⟨f, g, i, j, t, -, -, -, hx, -, hy⟩ := h
    exact Or.inr ⟨⟨i, t, hx⟩, j, _, hy⟩
  | refl x => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with h | ⟨h₁, h₂⟩
    exacts [Or.inl h.symm, Or.inr ⟨h₂, h₁⟩]
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | ⟨a, b⟩
    · rcases ih₂ with h₂ | c
      exacts [Or.inl (h₁.trans h₂), Or.inr (h₁ ▸ c)]
    · rcases ih₂ with h₂ | ⟨-, c⟩
      exacts [Or.inr ⟨a, h₂ ▸ b⟩, Or.inr ⟨a, c⟩]

/-- The gluing map of an ideal triangulation is injective off the sides: a point of a face with
positive barycentric coordinates is glued to no other point. -/
theorem eq_of_apply_eq_of_pos (T : Δ.IdealRealization X)
    {x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}}
    (hx : ∀ j, 0 < x.2.1.1 j) (h : T.toFun x = T.toFun y) : x = y := by
  rcases eq_or_side_of_apply_eq T h with rfl | ⟨⟨i, t, hi⟩, -⟩
  · rfl
  · exact absurd (hi ▸ triangleEdge_apply_add_two i t) (hx (i + 2)).ne'

/-- A point of a face with positive barycentric coordinates lies on no edge of the ideal
triangulation: the edges are proper subsets of the surface. -/
theorem apply_notMem_edge_of_pos (T : Δ.IdealRealization X)
    (x : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1})
    (hx : ∀ j, 0 < x.2.1.1 j) (e : Δ.Edge) : T.toFun x ∉ T.edge e := by
  rintro ⟨y, hy, i, t, -, hi⟩
  obtain rfl := eq_of_apply_eq_of_pos T hx hy.symm
  exact absurd (hi ▸ triangleEdge_apply_add_two i t) (hx (i + 2)).ne'

/-- Two points on sides with one image in the surface lie on sides that carry one edge. -/
theorem side_eq_of_apply_eq (T : Δ.IdealRealization X)
    {x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}}
    (h : T.toFun x = T.toFun y) {i j : Fin 3} {s t : I} (hx : x.2.1 = triangleEdge i s)
    (hy : y.2.1 = triangleEdge j t) : Δ.side x.1 i = Δ.side y.1 j := by
  have key : ∀ e, (∃ i s, x.2.1 = triangleEdge i s ∧ Δ.side x.1 i = e) ↔
      ∃ j t, y.2.1 = triangleEdge j t ∧ Δ.side y.1 j = e := by
    have rel := (T.apply_eq_iff x y).1 h
    clear h hx hy
    induction rel with
    | rel x y h =>
      obtain ⟨f, g, i, j, t, -, hside, rfl, hx, rfl, hy⟩ := h
      intro e
      constructor
      · rintro ⟨i', s, hi', rfl⟩
        obtain rfl := eq_of_triangleEdge_eq x.2.2 hi' hx
        exact ⟨j, _, hy, hside.symm⟩
      · rintro ⟨j', s, hj', rfl⟩
        obtain rfl := eq_of_triangleEdge_eq y.2.2 hj' hy
        exact ⟨i, _, hx, hside⟩
    | refl x => exact fun e => Iff.rfl
    | symm x y _ ih => exact fun e => (ih e).symm
    | trans x y z _ _ ih₁ ih₂ => exact fun e => (ih₁ e).trans (ih₂ e)
  obtain ⟨j', t', hj', hside⟩ := (key _).1 ⟨i, s, hx, rfl⟩
  obtain rfl := eq_of_triangleEdge_eq y.2.2 hj' hy
  exact hside.symm

/-- Distinct edges of an ideal triangulation are disjoint subsets of the surface. -/
theorem disjoint_edge (T : Δ.IdealRealization X) {e e' : Δ.Edge} (h : e ≠ e') :
    Disjoint (T.edge e) (T.edge e') := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, i, s, rfl, hi⟩ ⟨y, hy, j, t, rfl, hj⟩
  exact h (side_eq_of_apply_eq T (hx.trans hy.symm) hi hj)

/-- On the once-punctured torus, cut into two triangles with sides `a, b, c`, the edge number
`e` is the image of the sides number `e` of the two faces. -/
theorem edge_puncturedTorusRealization (e : Fin 3) :
    puncturedTorusRealization.edge e =
      puncturedTorusRealization.toFun '' {p | ∃ t, p.2.1 = triangleEdge e t} := by
  ext z
  constructor
  · rintro ⟨x, hx, i, t, rfl, hi⟩
    exact ⟨x, ⟨t, hi⟩, hx⟩
  · rintro ⟨x, ⟨t, hi⟩, hx⟩
    exact ⟨x, hx, e, t, rfl, hi⟩

/-- The surface of an ideal triangulation is determined by the combinatorial data: two ideal
triangulations with the same faces and sides are related by a homeomorphism of their surfaces
that commutes with the gluing maps. -/
theorem exists_homeomorph_apply_eq (T : Δ.IdealRealization X) {Y : Type*} [TopologicalSpace Y]
    (T' : Δ.IdealRealization Y) : ∃ h : X ≃ₜ Y, ∀ x, h (T.toFun x) = T'.toFun x := by
  have hφ : Function.FactorsThrough T'.toFun T.toFun := fun a b hab =>
    (T'.apply_eq_iff a b).2 ((T.apply_eq_iff a b).1 hab)
  have hψ : Function.FactorsThrough T.toFun T'.toFun := fun a b hab =>
    (T.apply_eq_iff a b).2 ((T'.apply_eq_iff a b).1 hab)
  have h₁ : ∀ x, T.isQuotientMap.lift T'.toFun hφ (T.toFun x) = T'.toFun x := fun x =>
    congrArg (fun g : C(_, Y) => g x) (T.isQuotientMap.lift_comp T'.toFun hφ)
  have h₂ : ∀ x, T'.isQuotientMap.lift T.toFun hψ (T'.toFun x) = T.toFun x := fun x =>
    congrArg (fun g : C(_, X) => g x) (T'.isQuotientMap.lift_comp T.toFun hψ)
  refine ⟨⟨⟨T.isQuotientMap.lift T'.toFun hφ, T'.isQuotientMap.lift T.toFun hψ, fun z => ?_,
    fun z => ?_⟩, (T.isQuotientMap.lift T'.toFun hφ).continuous,
    (T'.isQuotientMap.lift T.toFun hψ).continuous⟩, h₁⟩
  · obtain ⟨x, rfl⟩ := T.isQuotientMap.surjective z
    rw [h₁, h₂]
  · obtain ⟨x, rfl⟩ := T'.isQuotientMap.surjective z
    rw [h₂, h₁]

/-- The point with barycentric coordinates `(a, b, c)`, all positive, of the face `f`. -/
def facePoint (f : Δ.Face) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = 1) : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨f, ⟨⟨![a, b, c], fun i => by fin_cases i <;> simp <;> positivity,
    by simp [Fin.sum_univ_three, h]⟩, fun j => by
      fin_cases j <;> simp <;> linarith⟩⟩

/-- A one-point space is the surface of no ideal triangulation that has a face: two different
points of a face off the sides have different images. -/
theorem isEmpty_idealRealization_punit [Nonempty Δ.Face] : IsEmpty (Δ.IdealRealization PUnit) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨f⟩ := ‹Nonempty Δ.Face›
  have h := eq_of_apply_eq_of_pos T
    (x := facePoint f (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (y := facePoint f (1 / 4) (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun j => by fin_cases j <;> simp [facePoint]) (Subsingleton.elim _ _)
  have h0 := congrArg (fun p : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} =>
    p.2.1.1 0) h
  norm_num [facePoint] at h0

/-- The point of a face with barycentric coordinates `(1/2, 1/4, 1/4)` lies on no edge. -/
theorem apply_facePoint_notMem_edge (T : Δ.IdealRealization X) (f : Δ.Face) (e : Δ.Edge) :
    T.toFun (facePoint f (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) ∉ T.edge e :=
  apply_notMem_edge_of_pos T _ (fun j => by fin_cases j <;> simp [facePoint]) e

/-- The point at the parameter `t`, strictly between `0` and `1`, of the side `i` of the face
`f`. -/
def sidePoint (f : Δ.Face) (i : Fin 3) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨f, ⟨triangleEdge i t, fun j => by
    fin_cases i <;> fin_cases j <;> simp [triangleEdge] <;> first | exact h0 | exact h1⟩⟩

/-- The parameter one third. -/
def third : I :=
  ⟨1 / 3, by norm_num, by norm_num⟩

theorem third_ne_zero : third ≠ 0 := fun h => by
  have := congrArg (fun t : I => (t : ℝ)) h
  norm_num [third] at this

theorem third_ne_one : third ≠ 1 := fun h => by
  have := congrArg (fun t : I => (t : ℝ)) h
  norm_num [third] at this

/-- On the folded face with sides `a, a, b` the two sides `a` are glued with the parameter
reversed, one third of the first side to two thirds of the second: the points at one third of
both sides are different points of the surface. -/
theorem apply_sidePoint_folded_ne (T : folded.IdealRealization X) :
    T.toFun (sidePoint () 0 third third_ne_zero third_ne_one) ≠
      T.toFun (sidePoint () 1 third third_ne_zero third_ne_one) := by
  intro h
  have inv : ∀ p q : Σ _ : folded.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1},
      T.toFun p = T.toFun q → p.2.1.1 1 = q.2.1.1 1 := by
    intro p q hpq
    have rel := (T.apply_eq_iff p q).1 hpq
    clear hpq
    induction rel with
    | rel p q h =>
      obtain ⟨f, g, i, j, t, hne, hside, -, hp, -, hq⟩ := h
      have hij : i ≠ j := fun h => hne (Prod.ext (Subsingleton.elim (α := Unit) f g) h)
      have key : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
        revert hside hij
        fin_cases i <;> fin_cases j <;> simp [folded]
      rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hp, hq] <;> simp [triangleEdge]
    | refl p => rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h3 := inv _ _ h
  simp [sidePoint, triangleEdge, third] at h3
  norm_num at h3

/-- The all-zero coloring is admissible.
Catalogue: qt-def-admissible-edge-coloring. -/
theorem zero_mem_admissibleColorings (Δ : CombinatorialTriangulation) :
    0 ∈ Δ.admissibleColorings :=
  fun _ => ⟨by simp, fun _ => by simp⟩

/-- On a folded face `a, a, b`, admissibility is the source's clause (ii): `f(b)` even and
`f(b) ≤ 2 f(a)`. Catches dropping the triangle inequalities, or the parity.
Catalogue: qt-def-admissible-edge-coloring. -/
theorem mem_admissibleColorings_folded (f : Fin 2 → ℕ) :
    f ∈ folded.admissibleColorings ↔ Even (f 1) ∧ f 1 ≤ 2 * f 0 := by
  have key : f ∈ folded.admissibleColorings ↔
      Even (f 0 + f 0 + f 1) ∧ f 0 ≤ f 0 + f 1 ∧ f 0 ≤ f 1 + f 0 ∧ f 1 ≤ f 0 + f 0 :=
    ⟨fun h => ⟨(h ()).1, (h ()).2 0, (h ()).2 1, (h ()).2 2⟩,
      fun ⟨h₁, h₂, h₃, h₄⟩ _ => ⟨h₁, fun i => by fin_cases i; exacts [h₂, h₃, h₄]⟩⟩
  rw [key, Nat.even_add]
  exact ⟨fun ⟨h₁, _, _, h₄⟩ => ⟨h₁.1 ⟨_, rfl⟩, by omega⟩,
    fun ⟨h₁, h₂⟩ => ⟨iff_of_true ⟨_, rfl⟩ h₁, by omega, by omega, by omega⟩⟩

/-- `(1, 1, 0)` on a single triangle is admissible (the arc joining two sides). Catches strict
triangle inequalities.
Catalogue: qt-def-admissible-edge-coloring. -/
theorem mem_admissibleColorings_triangle :
    (fun p : Unit × Fin 3 => ![1, 1, 0] p.2) ∈ (disjointTriangles Unit).admissibleColorings := by
  intro T
  cases T
  exact ⟨by decide, by decide⟩

/-- `(2, 0, 0)` on a single triangle is not admissible: `2 > 0 + 0`. Catches dropping the triangle
inequalities.
Catalogue: qt-def-admissible-edge-coloring. -/
theorem not_mem_admissibleColorings_triangle :
    (fun p : Unit × Fin 3 => ![2, 0, 0] p.2) ∉ (disjointTriangles Unit).admissibleColorings :=
  fun h => absurd ((h ()).2 0) (by decide)

/-- On the once-punctured torus, the curve `α` meeting `b` and `c` once (`f_α = (0, 1, 1)`) has
`q_α = (0, 1, -1)`: `q_α(a) = f(b) - f(c)`, read on both faces. Catches the sign flip.
Catalogue: qt-def-the-quantity-q-e-at-an-edge. -/
theorem edgeQuantity_puncturedTorus :
    puncturedTorus.edgeQuantity (fun e : Fin 3 => ![0, 1, 1] e) = ![0, 1, -1] := by
  funext e
  change Fin 3 at e
  fin_cases e <;> decide

/-- `q_α · f_β = -1` and `q_α · f_α = 0` for `f_α = (0, 1, 1)`, `f_β = (1, 0, 1)` on the punctured
torus: odd and even as `i(α, β) = 1` and `i(α, α) = 0` (eq. (3.17)), with the sign fixed by the
counter-clockwise orientation.
Catalogue: qt-def-the-quantity-q-e-at-an-edge. -/
theorem edgeQuantity_dot_puncturedTorus :
    ∑ e, puncturedTorus.edgeQuantity (fun e : Fin 3 => ![0, 1, 1] e) e * ![1, 0, 1] e = -1 ∧
      ∑ e, puncturedTorus.edgeQuantity (fun e : Fin 3 => ![0, 1, 1] e) e * ![0, 1, 1] e = 0 := by
  decide

/-- On the folded face `a, a, b`, the doubled edge `a` has `q(a) = 0` for every coloring: FKL's
coincidence case among `a, b, c, d` (here `(a, b, c, d)` is `(a, b, b, a)`), the two sides carrying
`a` contributing `f(a) - f(b)` and `f(b) - f(a)`.
Catalogue: qt-def-the-quantity-q-e-at-an-edge. -/
theorem edgeQuantity_folded (f : Fin 2 → ℤ) : folded.edgeQuantity f (0 : Fin 2) = 0 := by
  change (∑ p ∈ Finset.univ.filter (fun p : Unit × Fin 3 => ![(0 : Fin 2), 0, 1] p.2 = 0),
    (f (![(0 : Fin 2), 0, 1] (p.2 + 1)) - f (![(0 : Fin 2), 0, 1] (p.2 + 2)))) / 2 = 0
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_three]
  simp

/-- An edge carried by exactly two sides `(T, i) ≠ (T', j)`: `edgeQuantity f e` is
`(f(a) - f(b) + f(c) - f(d)) / 2` of FKL (3.13), with `a = side T (i + 1)`, `b = side T (i + 2)`,
`c = side T' (j + 1)`, `d = side T' (j + 2)`. The sides `side T 0, 1, 2` of a face are numbered
counter-clockwise for the surface orientation in which FKL Figure 2 is drawn: `T` is the face left
of the vertical `e`, `T'` the face right of it.
Catalogue: qt-def-the-quantity-q-e-at-an-edge. -/
theorem edgeQuantity_eq_of_two_sides (f : Δ.Edge → ℤ) {e : Δ.Edge} {T T' : Δ.Face} {i j : Fin 3}
    (hne : (T, i) ≠ (T', j)) (hi : Δ.side T i = e) (hj : Δ.side T' j = e)
    (honly : ∀ p : Δ.Face × Fin 3, Δ.side p.1 p.2 = e → p = (T, i) ∨ p = (T', j)) :
    Δ.edgeQuantity f e = (f (Δ.side T (i + 1)) - f (Δ.side T (i + 2)) +
      f (Δ.side T' (j + 1)) - f (Δ.side T' (j + 2))) / 2 := by
  classical
  have hs : Finset.univ.filter (fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e) =
      {(T, i), (T', j)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨honly p, by rintro (rfl | rfl) <;> assumption⟩
  unfold CombinatorialTriangulation.edgeQuantity
  rw [hs, Finset.sum_pair hne]
  congr 1
  ring

/-- On an admissible coloring the three side colors of a face, read from any side on, have even
sum: the parity clause of `admissibleColorings` turned round the face.
Catalogue: qt-def-admissible-edge-coloring. -/
theorem even_side_add_of_mem_admissibleColorings {f : Δ.Edge → ℕ}
    (hf : f ∈ Δ.admissibleColorings) (T : Δ.Face) (i : Fin 3) :
    Even (f (Δ.side T i) + f (Δ.side T (i + 1)) + f (Δ.side T (i + 2))) := by
  obtain ⟨r, hr⟩ := (hf T).1
  fin_cases i
  · exact ⟨r, hr⟩
  · exact ⟨r, by simp only [Fin.isValue, Fin.mk_one, Fin.reduceAdd]; omega⟩
  · exact ⟨r, by simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceAdd]; omega⟩

/-- FKL (3.12)-(3.13) for an admissible coloring `f` and an edge `e` carried by exactly two sides
`(T, i) ≠ (T', j)`: the numerator `f(a) - f(b) + f(c) - f(d)` is even, and `edgeQuantity f e` is
`g(c3) - g(c1) = g(c2) - g(c4)`, with the corner numbers of (3.11),
`g(T, {x, y}) = (f(x) + f(y) - f(z)) / 2` (`z` the remaining side), written out: `c1 = {e, b}` and
`c2 = {e, a}` of `T`, `c3 = {e, c}` and `c4 = {e, d}` of `T'`, as in FKL Figure 2 with the sides
numbered counter-clockwise. Where no triangle is folded these pairs are corners in FKL's sense;
the identity holds as written without that.
Catalogue: qt-def-the-quantity-q-e-at-an-edge. -/
theorem edgeQuantity_eq_corner_sub {f : Δ.Edge → ℕ} (hf : f ∈ Δ.admissibleColorings)
    {e : Δ.Edge} {T T' : Δ.Face} {i j : Fin 3}
    (hne : (T, i) ≠ (T', j)) (hi : Δ.side T i = e) (hj : Δ.side T' j = e)
    (honly : ∀ p : Δ.Face × Fin 3, Δ.side p.1 p.2 = e → p = (T, i) ∨ p = (T', j)) :
    Even ((f (Δ.side T (i + 1)) : ℤ) - f (Δ.side T (i + 2)) +
      f (Δ.side T' (j + 1)) - f (Δ.side T' (j + 2))) ∧
    Δ.edgeQuantity (fun a => (f a : ℤ)) e =
      ((f e : ℤ) + f (Δ.side T' (j + 1)) - f (Δ.side T' (j + 2))) / 2 -
        ((f e : ℤ) + f (Δ.side T (i + 2)) - f (Δ.side T (i + 1))) / 2 ∧
    ((f e : ℤ) + f (Δ.side T' (j + 1)) - f (Δ.side T' (j + 2))) / 2 -
        ((f e : ℤ) + f (Δ.side T (i + 2)) - f (Δ.side T (i + 1))) / 2 =
      ((f e : ℤ) + f (Δ.side T (i + 1)) - f (Δ.side T (i + 2))) / 2 -
        ((f e : ℤ) + f (Δ.side T' (j + 2)) - f (Δ.side T' (j + 1))) / 2 := by
  rw [LeadTermSanity.edgeQuantity_eq_of_two_sides _ hne hi hj honly]
  obtain ⟨r, hr⟩ := LeadTermSanity.even_side_add_of_mem_admissibleColorings hf T i
  obtain ⟨s, hs⟩ := LeadTermSanity.even_side_add_of_mem_admissibleColorings hf T' j
  rw [hi] at hr
  rw [hj] at hs
  refine ⟨Int.even_iff.2 ?_, ?_, ?_⟩ <;> omega

/-- On the once-punctured torus every edge is carried once by each face, and
`q_f(e) = f(e + 1) - f(e + 2)` for every coloring `f` (the halves of the two faces add up).
Catches the sign flip: it gives `f(e + 2) - f(e + 1)`.
Catalogue: qt-def-the-quantity-q-e-at-an-edge. -/
theorem edgeQuantity_puncturedTorus_apply :
    ∀ (f : Fin 3 → ℤ) (e : Fin 3), puncturedTorus.edgeQuantity f e = f (e + 1) - f (e + 2) := by
  intro f e
  refine (LeadTermSanity.edgeQuantity_eq_of_two_sides (Δ := puncturedTorus) (T := (0 : Fin 2))
    (T' := (1 : Fin 2)) (i := e) (j := e) (e := e) f
    (fun h => (Fin.zero_ne_one : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)) rfl rfl ?_).trans ?_
  · rintro ⟨T, k⟩ hk
    change k = e at hk
    subst hk
    fin_cases T
    · exact Or.inl rfl
    · exact Or.inr rfl
  · change (f (e + 1) - f (e + 2) + f (e + 1) - f (e + 2)) / 2 = _
    omega

/-- Catches the sign flip.
lt is not named here; −1 is computed from (3.13), not printed in FKL.
Catalogue: qt-def-the-quantity-q-e-at-an-edge. -/
theorem edgeQuantity_dot_sign_puncturedTorus :
    ∑ e, puncturedTorus.edgeQuantity (fun e : Fin 3 => ![0, 1, 1] e) e * ![1, 0, 1] e = -1 ∧
      ∑ e, puncturedTorus.edgeQuantity (fun e : Fin 3 => ![1, 0, 1] e) e * ![0, 1, 1] e = 1 ∧
      ∑ e, puncturedTorus.edgeQuantity (fun e : Fin 3 => ![0, 1, 1] e) e * ![1, 0, 1] e =
        ∑ e, puncturedTorus.edgeQuantity (fun e : Fin 3 => ![1, 0, 1] e) e * ![0, 1, 1] e +
          2 * ∑ e, puncturedTorus.edgeQuantity (fun e : Fin 3 => ![0, 1, 1] e) e * ![1, 0, 1] e ∧
      (∑ e, puncturedTorus.edgeQuantity (fun e : Fin 3 => ![0, 1, 1] e) e * ![1, 0, 1] e) % 2 =
        1 := by
  decide

/-- At the edge of the printed domain, a boundary edge (carried by one side only; FKL's punctured
surfaces have none): the half is floored. For `(1, 1, 0)` on a single triangle the side sums are
`1`, `-1`, `0`, and `edgeQuantity` is `0`, `-1`, `0`: not a value of FKL (3.13).
Catalogue: qt-def-the-quantity-q-e-at-an-edge. -/
theorem edgeQuantity_triangle :
    (disjointTriangles Unit).edgeQuantity (fun p : Unit × Fin 3 => ![1, 1, 0] p.2) ((), 0) = 0 ∧
      (disjointTriangles Unit).edgeQuantity (fun p : Unit × Fin 3 => ![1, 1, 0] p.2) ((), 1) = -1 ∧
      (disjointTriangles Unit).edgeQuantity (fun p : Unit × Fin 3 => ![1, 1, 0] p.2) ((), 2) =
        0 := by
  decide

/-- On the once-punctured torus, cut into two triangles with the same sides `a, b, c`, a coloring
is admissible exactly when `f a + f b + f c` is even and the three triangle inequalities hold.
Catalogue: qt-def-admissible-edge-coloring. -/
theorem mem_admissibleColorings_puncturedTorus (f : Fin 3 → ℕ) :
    f ∈ puncturedTorus.admissibleColorings ↔
      Even (f 0 + f 1 + f 2) ∧ f 0 ≤ f 1 + f 2 ∧ f 1 ≤ f 2 + f 0 ∧ f 2 ≤ f 0 + f 1 :=
  ⟨fun h => ⟨(h (0 : Fin 2)).1, (h (0 : Fin 2)).2 0, (h (0 : Fin 2)).2 1, (h (0 : Fin 2)).2 2⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ _ => ⟨h₁, fun i => by fin_cases i; exacts [h₂, h₃, h₄]⟩⟩

/-- The colorings of the three simple closed curves of slopes `0`, `∞`, `1` on the once-punctured
torus, which meet two of the three edges once each, are admissible; the constant coloring `1`
is not (odd sum), nor is `(2, 0, 0)` (no triangle inequality).
Catalogue: qt-def-admissible-edge-coloring. -/
theorem admissibleColorings_puncturedTorus_values :
    (fun e : Fin 3 => ![0, 1, 1] e) ∈ puncturedTorus.admissibleColorings ∧
      (fun e : Fin 3 => ![1, 0, 1] e) ∈ puncturedTorus.admissibleColorings ∧
      (fun e : Fin 3 => ![1, 1, 0] e) ∈ puncturedTorus.admissibleColorings ∧
      (fun e : Fin 3 => ![1, 1, 1] e) ∉ puncturedTorus.admissibleColorings ∧
      (fun e : Fin 3 => ![2, 0, 0] e) ∉ puncturedTorus.admissibleColorings := by
  simp only [LeadTermSanity.mem_admissibleColorings_puncturedTorus]
  decide

/-- `(1, 1, 1)` on a single triangle is not admissible: the sum of the three colors is odd.
Catches dropping the parity clause.
Catalogue: qt-def-admissible-edge-coloring. -/
theorem not_mem_admissibleColorings_triangle_odd :
    (fun p : Unit × Fin 3 => ![1, 1, 1] p.2) ∉ (disjointTriangles Unit).admissibleColorings :=
  fun h => absurd (h ()).1 (by decide)

/-- The admissible colorings are closed under addition: with the zero coloring they form a
submonoid of `ℕ^E`.
Catalogue: qt-def-admissible-edge-coloring. -/
theorem add_mem_admissibleColorings {f g : Δ.Edge → ℕ} (hf : f ∈ Δ.admissibleColorings)
    (hg : g ∈ Δ.admissibleColorings) : f + g ∈ Δ.admissibleColorings := by
  intro T
  obtain ⟨r, hr⟩ := (hf T).1
  obtain ⟨s, hs⟩ := (hg T).1
  refine ⟨⟨r + s, by simp only [Pi.add_apply]; omega⟩, fun i => ?_⟩
  have h1 := (hf T).2 i
  have h2 := (hg T).2 i
  simp only [Pi.add_apply]
  omega

/-- On an admissible coloring, the corner numbers `(f x + f y - f z) / 2` of a face are
non-negative integers whose pairwise sums give back the colors of the three sides: the colors of
the sides of a face are the numbers of arcs of a curve system cutting off its three corners.
Catalogue: qt-def-admissible-edge-coloring. -/
theorem exists_corner_numbers_of_mem_admissibleColorings {f : Δ.Edge → ℕ}
    (hf : f ∈ Δ.admissibleColorings) (T : Δ.Face) :
    ∃ c : Fin 3 → ℕ, ∀ i : Fin 3, f (Δ.side T i) = c (i + 1) + c (i + 2) := by
  obtain ⟨r, hr⟩ := (hf T).1
  have h0 := (hf T).2 0
  have h1 := (hf T).2 1
  have h2 := (hf T).2 2
  simp only [Fin.isValue, zero_add, Fin.reduceAdd] at h0 h1 h2
  refine ⟨![r - f (Δ.side T 0), r - f (Δ.side T 1), r - f (Δ.side T 2)], fun i => ?_⟩
  fin_cases i
  · show f (Δ.side T 0) = (r - f (Δ.side T 1)) + (r - f (Δ.side T 2))
    omega
  · show f (Δ.side T 1) = (r - f (Δ.side T 2)) + (r - f (Δ.side T 0))
    omega
  · show f (Δ.side T 2) = (r - f (Δ.side T 0)) + (r - f (Δ.side T 1))
    omega

/-- Conversely, side colors that are sums of corner numbers are admissible on that face: the
parity and the triangle inequalities say no more than the existence of the corner numbers. -/
theorem admissible_of_corner_numbers (f : Δ.Edge → ℕ)
    (h : ∀ T, ∃ c : Fin 3 → ℕ, ∀ i : Fin 3, f (Δ.side T i) = c (i + 1) + c (i + 2)) :
    f ∈ Δ.admissibleColorings := by
  intro T
  obtain ⟨c, hc⟩ := h T
  have e0 := hc 0
  have e1 := hc 1
  have e2 := hc 2
  simp only [Fin.isValue, zero_add, Fin.reduceAdd] at e0 e1 e2
  refine ⟨⟨c 0 + c 1 + c 2, by omega⟩, fun i => ?_⟩
  fin_cases i
  · show f (Δ.side T 0) ≤ f (Δ.side T (0 + 1)) + f (Δ.side T (0 + 2))
    simp only [Fin.isValue, zero_add]
    omega
  · show f (Δ.side T 1) ≤ f (Δ.side T (1 + 1)) + f (Δ.side T (1 + 2))
    simp only [Fin.isValue, Fin.reduceAdd]
    omega
  · show f (Δ.side T 2) ≤ f (Δ.side T (2 + 1)) + f (Δ.side T (2 + 2))
    simp only [Fin.isValue, Fin.reduceAdd]
    omega

end LeadTermSanity
