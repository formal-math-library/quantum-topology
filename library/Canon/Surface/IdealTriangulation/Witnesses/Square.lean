/-
The square without its corners, cut into two ideal triangles by a diagonal.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Topology.UnitInterval

/-!
# The square without its corners as a triangulated surface

Two faces, five edges: the diagonal is an interior edge, the four sides of the square are
boundary edges.  The surface is the unit square minus its four corners, a subspace of the plane.

`square` is cut by the diagonal from `(0, 0)` to `(1, 1)`; its edges are computed in
`square_edgeSet`.  `squareFlip` is cut by the other diagonal, from `(1, 0)` to `(0, 1)`, with the
same labels on the four sides: it is the image of `square` under the quarter turn of the square,
the labels of the sides being turned back (`squareFlip_side`, `squareFlip_edgeSet`).
`squareHalfTurn` is the quarter turn of `squareFlip`, made in the same way: the square cut by the
first diagonal again, with the edges of `square` and its two faces interchanged
(`squareHalfTurn_side`, `squareHalfTurn_edgeSet`).
`squareCurved` is cut by the arc `v (2 - u) = u` from `(0, 0)` to `(1, 1)`: it is the image of
`square` under the last of a continuous family of homeomorphisms `squareSlide t` of the square,
which starts at the identity.
-/

open Topology

namespace Surface

namespace IdealTriangulation

/-- The four corners of the unit square. -/
def squareCorners : Set (unitInterval × unitInterval) :=
  {p | ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧ ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1)}

/-- The side labelling of the square cut along a diagonal: the edge `0` is the diagonal, the
edges `1, 2, 3, 4` are the bottom, right, top and left sides. -/
def squareSide : Fin 2 → Fin 3 → Fin 5 :=
  ![![1, 2, 0], ![0, 3, 4]]

/-- The two triangles of the unit square below and above the diagonal from `(0, 0)` to `(1, 1)`:
the face `0` has vertices `(0, 0), (1, 0), (1, 1)` and the face `1` has vertices
`(0, 0), (1, 1), (0, 1)`, in this order. -/
def squareMap (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : unitInterval × unitInterval :=
  if f = 0 then
    (⟨x 1 + x 2, by obtain ⟨h0, h1, h2, h⟩ := stdSimplex_coords x; constructor <;> linarith⟩,
      ⟨x 2, by obtain ⟨h0, h1, h2, h⟩ := stdSimplex_coords x; constructor <;> linarith⟩)
  else
    (⟨x 1, by obtain ⟨h0, h1, h2, h⟩ := stdSimplex_coords x; constructor <;> linarith⟩,
      ⟨x 1 + x 2, by obtain ⟨h0, h1, h2, h⟩ := stdSimplex_coords x; constructor <;> linarith⟩)

/-- The coordinates of the image of a point of the face `0`. -/
theorem squareMap_zero (x : stdSimplex ℝ (Fin 3)) :
    ((squareMap 0 x).1 : ℝ) = x 1 + x 2 ∧ ((squareMap 0 x).2 : ℝ) = x 2 := by
  simp [squareMap]

/-- The coordinates of the image of a point of the face `1`. -/
theorem squareMap_one (x : stdSimplex ℝ (Fin 3)) :
    ((squareMap 1 x).1 : ℝ) = x 1 ∧ ((squareMap 1 x).2 : ℝ) = x 1 + x 2 := by
  simp [squareMap]

/-- The two triangle maps of the square are continuous. -/
theorem continuous_squareMap (f : Fin 2) : Continuous (squareMap f) := by
  have h : ∀ i : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => (x : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have h12 : Continuous fun x : stdSimplex ℝ (Fin 3) => (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 :=
    (h 1).add (h 2)
  refine Continuous.prodMk (f := fun x => (squareMap f x).1) (g := fun x => (squareMap f x).2)
    (IsInducing.subtypeVal.continuous_iff.2 ?_) (IsInducing.subtypeVal.continuous_iff.2 ?_)
  · fin_cases f
    · simpa [squareMap, Function.comp_def] using h12
    · simpa [squareMap, Function.comp_def] using h 1
  · fin_cases f
    · simpa [squareMap, Function.comp_def] using h 2
    · simpa [squareMap, Function.comp_def] using h12

/-- The two triangles cover the square. -/
theorem squareMap_cover (y : unitInterval × unitInterval) :
    ∃ f x, squareMap f x = y := by
  obtain ⟨⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩⟩ := y
  rcases le_total v u with h | h
  · have hx : ![1 - u, u - v, v] ∈ stdSimplex ℝ (Fin 3) := by
      refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]⟩
      fin_cases i <;> simp <;> linarith
    refine ⟨0, ⟨_, hx⟩, ?_⟩
    ext <;> simp [squareMap]
  · have hx : ![1 - v, u, v - u] ∈ stdSimplex ℝ (Fin 3) := by
      refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]⟩
      fin_cases i <;> simp <;> linarith
    refine ⟨1, ⟨_, hx⟩, ?_⟩
    ext <;> simp [squareMap]

/-- A point of a triangle goes to a corner of the square exactly when it is a vertex. -/
theorem squareMap_mem_corners (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    squareMap f x ∈ squareCorners ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords x
  have e0 := squareMap_zero x
  have e1 := squareMap_one x
  simp only [squareCorners, Set.mem_ofPred_eq, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
  change _ ↔ x 0 = 1 ∨ x 1 = 1 ∨ x 2 = 1
  fin_cases f
  · change (((squareMap 0 x).1 : ℝ) = 0 ∨ ((squareMap 0 x).1 : ℝ) = 1) ∧
      (((squareMap 0 x).2 : ℝ) = 0 ∨ ((squareMap 0 x).2 : ℝ) = 1) ↔ _
    rw [e0.1, e0.2]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · left; linarith
      · left; linarith
      · right; left; linarith
      · right; right; linarith
    · rintro (h | h | h)
      · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
  · change (((squareMap 1 x).1 : ℝ) = 0 ∨ ((squareMap 1 x).1 : ℝ) = 1) ∧
      (((squareMap 1 x).2 : ℝ) = 0 ∨ ((squareMap 1 x).2 : ℝ) = 1) ↔ _
    rw [e1.1, e1.2]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · left; linarith
      · right; right; linarith
      · right; left; linarith
      · right; left; linarith
    · rintro (h | h | h)
      · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
      · exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩

/-- Equality of two images, in real coordinates. -/
theorem squareMap_eq_iff_real (f f' : Fin 2) (x y : stdSimplex ℝ (Fin 3)) :
    squareMap f x = squareMap f' y ↔
      ((squareMap f x).1 : ℝ) = (squareMap f' y).1 ∧
        ((squareMap f x).2 : ℝ) = (squareMap f' y).2 := by
  rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]

/-- The triangle below the diagonal is embedded. -/
theorem square00 (x y : idealTriangle) :
    squareMap 0 (toSimplex x) = squareMap 0 (toSimplex y) ↔
      (⟨0, x⟩ : (_ : Fin 2) × idealTriangle) = ⟨0, y⟩ ∨ SideGlued squareSide ⟨0, x⟩ ⟨0, y⟩ := by
  obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
  obtain ⟨c0, c1, c2, cs, d0, d1, d2⟩ := idealTriangle_facts y
  rw [squareMap_eq_iff_real, (squareMap_zero _).1, (squareMap_zero _).2, (squareMap_zero _).1,
    (squareMap_zero _).2]
  simp only [toSimplex_apply]
  constructor
  · rintro ⟨h1, h2⟩
    left
    rw [idealTriangle_ext (x := x) (y := y) (by linarith) (by linarith) (by linarith)]
  · rintro (h | h)
    · rw [Sigma.mk.injEq] at h
      rw [eq_of_heq h.2]
      exact ⟨rfl, rfl⟩
    · obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
      exfalso
      fin_cases k <;> fin_cases l <;> simp [squareSide] at hs hne

/-- A point of the lower triangle and a point of the upper triangle have the same image exactly
when they are glued: they lie on the diagonal, at corresponding positions. -/
theorem square01 (x y : idealTriangle) :
    squareMap 0 (toSimplex x) = squareMap 1 (toSimplex y) ↔
      (⟨0, x⟩ : (_ : Fin 2) × idealTriangle) = ⟨1, y⟩ ∨ SideGlued squareSide ⟨0, x⟩ ⟨1, y⟩ := by
  obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
  obtain ⟨c0, c1, c2, cs, d0, d1, d2⟩ := idealTriangle_facts y
  rw [squareMap_eq_iff_real, (squareMap_zero _).1, (squareMap_zero _).2, (squareMap_one _).1,
    (squareMap_one _).2]
  simp only [toSimplex_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine Or.inr ⟨2, 0, by simp, rfl, ?_, ?_, ?_, ?_⟩
    · show (x : Fin 3 → ℝ) 1 = 0
      linarith
    · show (y : Fin 3 → ℝ) 2 = 0
      linarith
    · show (y : Fin 3 → ℝ) 0 = (x : Fin 3 → ℝ) 0
      linarith
    · show (y : Fin 3 → ℝ) 1 = (x : Fin 3 → ℝ) 2
      linarith
  · rintro (h | h)
    · simp at h
    · obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
      fin_cases k <;> fin_cases l <;>
        first
          | (exfalso; simp [squareSide] at hs; done)
          | (simp at hp hq h1 h2; constructor <;> linarith)

/-- The symmetric statement for a point of the upper and a point of the lower triangle. -/
theorem square10 (x y : idealTriangle) :
    squareMap 1 (toSimplex x) = squareMap 0 (toSimplex y) ↔
      (⟨1, x⟩ : (_ : Fin 2) × idealTriangle) = ⟨0, y⟩ ∨ SideGlued squareSide ⟨1, x⟩ ⟨0, y⟩ := by
  rw [eq_comm, square01]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- The triangle above the diagonal is embedded. -/
theorem square11 (x y : idealTriangle) :
    squareMap 1 (toSimplex x) = squareMap 1 (toSimplex y) ↔
      (⟨1, x⟩ : (_ : Fin 2) × idealTriangle) = ⟨1, y⟩ ∨ SideGlued squareSide ⟨1, x⟩ ⟨1, y⟩ := by
  obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
  obtain ⟨c0, c1, c2, cs, d0, d1, d2⟩ := idealTriangle_facts y
  rw [squareMap_eq_iff_real, (squareMap_one _).1, (squareMap_one _).2, (squareMap_one _).1,
    (squareMap_one _).2]
  simp only [toSimplex_apply]
  constructor
  · rintro ⟨h1, h2⟩
    left
    rw [idealTriangle_ext (x := x) (y := y) (by linarith) (by linarith) (by linarith)]
  · rintro (h | h)
    · rw [Sigma.mk.injEq] at h
      rw [eq_of_heq h.2]
      exact ⟨rfl, rfl⟩
    · obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
      exfalso
      fin_cases k <;> fin_cases l <;> simp [squareSide] at hs hne

/-- Two points of the triangles have the same image in the square exactly when they are equal or
glued along the diagonal. -/
theorem squareMap_eq_iff (p q : (_ : Fin 2) × idealTriangle) :
    squareMap p.1 (toSimplex p.2) = squareMap q.1 (toSimplex q.2) ↔
      p = q ∨ SideGlued squareSide p q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨f', y⟩ := q
  fin_cases f <;> fin_cases f'
  · exact square00 x y
  · exact square01 x y
  · exact square10 x y
  · exact square11 x y

/-- Each of the five edges of the cut square is a side of a triangle. -/
theorem squareSide_surjective (e : Fin 5) : ∃ f k, squareSide f k = e := by
  fin_cases e
  · exact ⟨1, 0, rfl⟩
  · exact ⟨0, 0, rfl⟩
  · exact ⟨0, 1, rfl⟩
  · exact ⟨1, 1, rfl⟩
  · exact ⟨1, 2, rfl⟩

/-- No edge of the cut square is a side three times. -/
theorem squareSide_le_two (p q r : Fin 2 × Fin 3) (h : squareSide p.1 p.2 = squareSide q.1 q.2)
    (h' : squareSide q.1 q.2 = squareSide r.1 r.2) : p = q ∨ q = r ∨ p = r := by
  revert p q r
  decide

/-- The unit square minus its corners, cut into two ideal triangles by the diagonal from `(0, 0)`
to `(1, 1)`. -/
noncomputable def square : IdealTriangulation (squareCornersᶜ : Set (unitInterval × unitInterval))
    (Fin 2) (Fin 5) :=
  ofClosed squareCorners squareSide squareSide_surjective squareSide_le_two squareMap
    continuous_squareMap (fun y _ => squareMap_cover y) squareMap_mem_corners squareMap_eq_iff

/-- The coordinates of the points of the two faces of the cut square. -/
theorem square_faceMap_coords (x : idealTriangle) :
    ((square.faceMap 0 x : unitInterval × unitInterval).1 : ℝ) =
        (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 ∧
      ((square.faceMap 0 x : unitInterval × unitInterval).2 : ℝ) = (x : Fin 3 → ℝ) 2 ∧
      ((square.faceMap 1 x : unitInterval × unitInterval).1 : ℝ) = (x : Fin 3 → ℝ) 1 ∧
      ((square.faceMap 1 x : unitInterval × unitInterval).2 : ℝ) =
        (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 :=
  ⟨(squareMap_zero _).1, (squareMap_zero _).2, (squareMap_one _).1, (squareMap_one _).2⟩

/-- The condition cutting out the edge `e` of the cut square: the diagonal `u = v`, the bottom
`v = 0`, the right side `u = 1`, the top `v = 1` and the left side `u = 0`. -/
def squareEdgeCond (e : Fin 5) (u v : ℝ) : Prop :=
  ![u = v, v = 0, u = 1, v = 1, u = 0] e

/-- Two points of the square with the same real coordinates are equal. -/
theorem square_ext_real {p q : (squareCornersᶜ : Set (unitInterval × unitInterval))}
    (h1 : ((p : unitInterval × unitInterval).1 : ℝ) = ((q : unitInterval × unitInterval).1 : ℝ))
    (h2 : ((p : unitInterval × unitInterval).2 : ℝ) = ((q : unitInterval × unitInterval).2 : ℝ)) :
    p = q :=
  Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

/-- The edges of the cut square: the diagonal and the four sides. -/
theorem square_edgeSet (e : Fin 5) :
    square.edgeSet e = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
      squareEdgeCond e ((p : unitInterval × unitInterval).1 : ℝ)
        ((p : unitInterval × unitInterval).2 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨f, k, x, hk, hx, rfl⟩
    obtain ⟨a0, a1, a2, as, -⟩ := idealTriangle_facts x
    have h := square_faceMap_coords x
    have hs : square.side f k = squareSide f k := rfl
    rw [hs] at hk
    subst hk
    simp only [Set.mem_ofPred_eq]
    fin_cases f <;> fin_cases k
    · have hx' : (x : Fin 3 → ℝ) 2 = 0 := hx
      change ((square.faceMap 0 x : unitInterval × unitInterval).2 : ℝ) = 0
      rw [h.2.1, hx']
    · have hx' : (x : Fin 3 → ℝ) 0 = 0 := hx
      change ((square.faceMap 0 x : unitInterval × unitInterval).1 : ℝ) = 1
      rw [h.1]
      linarith
    · have hx' : (x : Fin 3 → ℝ) 1 = 0 := hx
      change ((square.faceMap 0 x : unitInterval × unitInterval).1 : ℝ) =
        ((square.faceMap 0 x : unitInterval × unitInterval).2 : ℝ)
      rw [h.1, h.2.1, hx', zero_add]
    · have hx' : (x : Fin 3 → ℝ) 2 = 0 := hx
      change ((square.faceMap 1 x : unitInterval × unitInterval).1 : ℝ) =
        ((square.faceMap 1 x : unitInterval × unitInterval).2 : ℝ)
      rw [h.2.2.1, h.2.2.2, hx', add_zero]
    · have hx' : (x : Fin 3 → ℝ) 0 = 0 := hx
      change ((square.faceMap 1 x : unitInterval × unitInterval).2 : ℝ) = 1
      rw [h.2.2.2]
      linarith
    · have hx' : (x : Fin 3 → ℝ) 1 = 0 := hx
      change ((square.faceMap 1 x : unitInterval × unitInterval).1 : ℝ) = 0
      rw [h.2.2.1, hx']
  · intro hp
    obtain ⟨⟨⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩⟩, hc⟩ := p
    simp only [Set.mem_ofPred_eq] at hp
    have hcor : ¬ ((u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)) := hc
    -- the point of the triangle with prescribed coordinates
    have key : ∀ (f : Fin 2) (k : Fin 3) (y : Fin 3 → ℝ), squareSide f k = e →
        (∀ i, 0 ≤ y i) → y 0 + y 1 + y 2 = 1 → (∀ i, y i ≠ 1) → y (k + 2) = 0 →
        (f = 0 → y 1 + y 2 = u ∧ y 2 = v) → (f = 1 → y 1 = u ∧ y 1 + y 2 = v) →
        (⟨(⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩), hc⟩ :
          (squareCornersᶜ : Set (unitInterval × unitInterval))) ∈ square.edgeSet e := by
      intro f k y hk h0 hs h1 hy hf0 hf1
      have hy' : y ∈ idealTriangle := mem_idealTriangle_iff.2 ⟨h0, hs, h1⟩
      refine ⟨f, k, ⟨y, hy'⟩, hk, hy, ?_⟩
      have h := square_faceMap_coords ⟨y, hy'⟩
      fin_cases f
      · exact square_ext_real (h.1.trans (hf0 rfl).1) (h.2.1.trans (hf0 rfl).2)
      · exact square_ext_real (h.2.2.1.trans (hf1 rfl).1) (h.2.2.2.trans (hf1 rfl).2)
    fin_cases e
    · have huv : u = v := hp
      subst huv
      refine key 0 2 ![1 - u, 0, u] rfl ?_ ?_ ?_ rfl ?_ ?_
      · intro i; fin_cases i <;> simp <;> linarith
      · simp
      · intro i; fin_cases i
        · simp; intro h; exact hcor ⟨Or.inl h, Or.inl h⟩
        · simp
        · simp; intro h; exact hcor ⟨Or.inr h, Or.inr h⟩
      · intro _; simp
      · intro h; exact absurd h (by decide)
    · have hv : v = 0 := hp
      subst hv
      refine key 0 0 ![1 - u, u, 0] rfl ?_ ?_ ?_ rfl ?_ ?_
      · intro i; fin_cases i <;> simp <;> linarith
      · simp
      · intro i; fin_cases i
        · simp; intro h; exact hcor ⟨Or.inl h, Or.inl rfl⟩
        · simp; intro h; exact hcor ⟨Or.inr h, Or.inl rfl⟩
        · simp
      · intro _; simp
      · intro h; exact absurd h (by decide)
    · have hu : u = 1 := hp
      subst hu
      refine key 0 1 ![0, 1 - v, v] rfl ?_ ?_ ?_ rfl ?_ ?_
      · intro i; fin_cases i <;> simp <;> linarith
      · simp
      · intro i; fin_cases i
        · simp
        · simp; intro h; exact hcor ⟨Or.inr rfl, Or.inl h⟩
        · simp; intro h; exact hcor ⟨Or.inr rfl, Or.inr h⟩
      · intro _; simp
      · intro h; exact absurd h (by decide)
    · have hv : v = 1 := hp
      subst hv
      refine key 1 1 ![0, u, 1 - u] rfl ?_ ?_ ?_ rfl ?_ ?_
      · intro i; fin_cases i <;> simp <;> linarith
      · simp
      · intro i; fin_cases i
        · simp
        · simp; intro h; exact hcor ⟨Or.inr h, Or.inr rfl⟩
        · simp; intro h; exact hcor ⟨Or.inl h, Or.inr rfl⟩
      · intro h; exact absurd h (by decide)
      · intro _; simp
    · have hu : u = 0 := hp
      subst hu
      refine key 1 2 ![1 - v, 0, v] rfl ?_ ?_ ?_ rfl ?_ ?_
      · intro i; fin_cases i <;> simp <;> linarith
      · simp
      · intro i; fin_cases i
        · simp; intro h; exact hcor ⟨Or.inl rfl, Or.inl h⟩
        · simp
        · simp; intro h; exact hcor ⟨Or.inl rfl, Or.inr h⟩
      · intro h; exact absurd h (by decide)
      · intro _; simp

/-- The condition cutting out the edge `e` of the square cut along the other diagonal
`u + v = 1`. -/
def squareFlipEdgeCond (e : Fin 5) (u v : ℝ) : Prop :=
  ![u + v = 1, v = 0, u = 1, v = 1, u = 0] e

/-- The quarter turn of the unit square about its centre, `(u, v) ↦ (1 - v, u)`. -/
def squareTurn : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval :=
  (Homeomorph.prodComm _ _).trans
    (Homeomorph.prodCongr unitInterval.symmHomeomorph (Homeomorph.refl _))

/-- The coordinates of the image of a point under the quarter turn. -/
theorem squareTurn_coords (p : unitInterval × unitInterval) :
    ((squareTurn p).1 : ℝ) = 1 - p.2 ∧ ((squareTurn p).2 : ℝ) = p.1 :=
  ⟨rfl, rfl⟩

/-- The quarter turn permutes the corners of the square. -/
theorem squareTurn_mem_corners (p : unitInterval × unitInterval) :
    p ∈ squareCornersᶜ ↔ squareTurn p ∈ squareCornersᶜ := by
  obtain ⟨h1, h2⟩ := squareTurn_coords p
  simp only [Set.mem_compl_iff, squareCorners, Set.mem_ofPred_eq, h1, h2]
  constructor
  · rintro h ⟨h3 | h3, h4⟩
    · exact h ⟨h4, Or.inr (by linarith)⟩
    · exact h ⟨h4, Or.inl (by linarith)⟩
  · rintro h ⟨h3, h4 | h4⟩
    · exact h ⟨Or.inr (by linarith), h3⟩
    · exact h ⟨Or.inl (by linarith), h3⟩

/-- The quarter turn of the square without its corners. -/
def squareRot : (squareCornersᶜ : Set (unitInterval × unitInterval)) ≃ₜ
    (squareCornersᶜ : Set (unitInterval × unitInterval)) :=
  squareTurn.subtype squareTurn_mem_corners

/-- The coordinates of the image of a point under the quarter turn. -/
theorem squareRot_coords (p : (squareCornersᶜ : Set (unitInterval × unitInterval))) :
    ((squareRot p : unitInterval × unitInterval).1 : ℝ) = 1 - (p : unitInterval × unitInterval).2 ∧
      ((squareRot p : unitInterval × unitInterval).2 : ℝ) = (p : unitInterval × unitInterval).1 :=
  ⟨rfl, rfl⟩

/-- The renaming of the edges of the cut square which follows the quarter turn: the diagonal
keeps its label, the bottom becomes the right side, the right side the top, the top the left side
and the left side the bottom. -/
def squareFlipLabel : Fin 5 ≃ Fin 5 where
  toFun := ![0, 2, 3, 4, 1]
  invFun := ![0, 4, 1, 2, 3]
  left_inv := by decide
  right_inv := by decide

/-- The unit square minus its corners, cut into two ideal triangles by the diagonal from `(1, 0)`
to `(0, 1)`: the quarter turn of the square cut by the other diagonal, with the four sides of
the square keeping their labels. -/
noncomputable def squareFlip :
    IdealTriangulation (squareCornersᶜ : Set (unitInterval × unitInterval)) (Fin 2) (Fin 5) :=
  (square.relabel squareFlipLabel).congr squareRot

/-- The sides of the two faces of the square cut by the other diagonal. -/
theorem squareFlip_side : squareFlip.side = ![![2, 3, 0], ![0, 4, 1]] := by
  funext f k
  change squareFlipLabel (squareSide f k) = _
  revert f k
  decide

/-- The face maps of the square cut by the other diagonal. -/
theorem squareFlip_faceMap (f : Fin 2) (x : idealTriangle) :
    squareFlip.faceMap f x = squareRot (square.faceMap f x) :=
  rfl

/-- The edges of the square cut by the other diagonal: that diagonal and the four sides. -/
theorem squareFlip_edgeSet (e : Fin 5) :
    squareFlip.edgeSet e = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
      squareFlipEdgeCond e ((p : unitInterval × unitInterval).1 : ℝ)
        ((p : unitInterval × unitInterval).2 : ℝ)} := by
  have hσ : squareFlipLabel (squareFlipLabel.symm e) = e := Equiv.apply_symm_apply _ _
  have h1 : squareFlip.edgeSet e = squareRot '' square.edgeSet (squareFlipLabel.symm e) := by
    change ((square.relabel squareFlipLabel).congr squareRot).edgeSet e = _
    rw [congr_edgeSet, ← relabel_edgeSet square squareFlipLabel, hσ]
  have key : ∀ a b : ℝ, squareEdgeCond (squareFlipLabel.symm e) a b ↔
      squareFlipEdgeCond e (1 - b) a := by
    intro a b
    fin_cases e
    · change a = b ↔ 1 - b + a = 1
      constructor <;> intro h <;> linarith
    · change a = 0 ↔ a = 0
      rfl
    · change b = 0 ↔ 1 - b = 1
      constructor <;> intro h <;> linarith
    · change a = 1 ↔ a = 1
      rfl
    · change b = 1 ↔ 1 - b = 0
      constructor <;> intro h <;> linarith
  rw [h1, square_edgeSet]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [(squareRot_coords q).1, (squareRot_coords q).2]
    exact (key _ _).1 hq
  · intro hp
    refine ⟨squareRot.symm p, ?_, squareRot.apply_symm_apply p⟩
    have h := squareRot_coords (squareRot.symm p)
    rw [squareRot.apply_symm_apply] at h
    rw [h.1, h.2] at hp
    have h2 := (key _ _).2 hp
    convert h2 using 1

/-- The unit square minus its corners, cut into two ideal triangles by the diagonal from `(0, 0)`
to `(1, 1)`, with the two faces interchanged: the quarter turn of the square cut by the other
diagonal, that is the half turn of the first cut square, with the four sides of the square
keeping their labels.  The face `0` is now the triangle above the diagonal. -/
noncomputable def squareHalfTurn :
    IdealTriangulation (squareCornersᶜ : Set (unitInterval × unitInterval)) (Fin 2) (Fin 5) :=
  (squareFlip.relabel squareFlipLabel).congr squareRot

/-- The sides of the two faces of the half-turned square. -/
theorem squareHalfTurn_side : squareHalfTurn.side = ![![3, 4, 0], ![0, 1, 2]] := by
  funext f k
  change squareFlipLabel (squareFlipLabel (squareSide f k)) = _
  revert f k
  decide

/-- The edges of the half-turned square are the edges of the first cut square: the diagonal from
`(0, 0)` to `(1, 1)` and the four sides. -/
theorem squareHalfTurn_edgeSet (e : Fin 5) : squareHalfTurn.edgeSet e = square.edgeSet e := by
  have hσ : squareFlipLabel (squareFlipLabel.symm e) = e := Equiv.apply_symm_apply _ _
  have h1 : squareHalfTurn.edgeSet e =
      squareRot '' squareFlip.edgeSet (squareFlipLabel.symm e) := by
    change ((squareFlip.relabel squareFlipLabel).congr squareRot).edgeSet e = _
    rw [congr_edgeSet, ← relabel_edgeSet squareFlip squareFlipLabel, hσ]
  have key : ∀ a b : ℝ, squareFlipEdgeCond (squareFlipLabel.symm e) a b ↔
      squareEdgeCond e (1 - b) a := by
    intro a b
    fin_cases e
    · change a + b = 1 ↔ 1 - b = a
      constructor <;> intro h <;> linarith
    · change a = 0 ↔ a = 0
      rfl
    · change b = 0 ↔ 1 - b = 1
      constructor <;> intro h <;> linarith
    · change a = 1 ↔ a = 1
      rfl
    · change b = 1 ↔ 1 - b = 0
      constructor <;> intro h <;> linarith
  rw [h1, squareFlip_edgeSet, square_edgeSet]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [(squareRot_coords q).1, (squareRot_coords q).2]
    exact (key _ _).1 hq
  · intro hp
    refine ⟨squareRot.symm p, ?_, squareRot.apply_symm_apply p⟩
    have h := squareRot_coords (squareRot.symm p)
    rw [squareRot.apply_symm_apply] at h
    rw [h.1, h.2] at hp
    have h2 := (key _ _).2 hp
    convert h2 using 1

/-! ### Sliding the square along the vertical direction -/

/-- The slide of the unit interval at the time `t ≥ 0`: `v ↦ v / (1 + t (1 - v))`, a bijection of
the interval which fixes its ends, the identity at `t = 0`. -/
noncomputable def slide (t v : ℝ) : ℝ :=
  v / (1 + t * (1 - v))

/-- The inverse of the slide at the time `t`: `w ↦ w (1 + t) / (1 + t w)`. -/
noncomputable def unslide (t w : ℝ) : ℝ :=
  w * (1 + t) / (1 + t * w)

/-- The denominator of the slide is positive. -/
theorem slide_den_pos {t v : ℝ} (ht : 0 ≤ t) (hv : v ∈ unitInterval) : 0 < 1 + t * (1 - v) := by
  have := mul_nonneg ht (sub_nonneg.2 hv.2)
  linarith

/-- The denominator of the inverse slide is positive. -/
theorem unslide_den_pos {t w : ℝ} (ht : 0 ≤ t) (hw : w ∈ unitInterval) : 0 < 1 + t * w := by
  have := mul_nonneg ht hw.1
  linarith

/-- The slide maps the unit interval into itself. -/
theorem slide_mem {t v : ℝ} (ht : 0 ≤ t) (hv : v ∈ unitInterval) : slide t v ∈ unitInterval := by
  have hd := slide_den_pos ht hv
  have := mul_nonneg ht (sub_nonneg.2 hv.2)
  exact ⟨div_nonneg hv.1 hd.le, (div_le_one hd).2 (by linarith [hv.2])⟩

/-- The inverse slide maps the unit interval into itself. -/
theorem unslide_mem {t w : ℝ} (ht : 0 ≤ t) (hw : w ∈ unitInterval) :
    unslide t w ∈ unitInterval := by
  have hd := unslide_den_pos ht hw
  refine ⟨div_nonneg (mul_nonneg hw.1 (by linarith)) hd.le, (div_le_one hd).2 ?_⟩
  nlinarith [hw.2]

/-- The inverse slide undoes the slide. -/
theorem unslide_slide {t v : ℝ} (ht : 0 ≤ t) (hv : v ∈ unitInterval) :
    unslide t (slide t v) = v := by
  have hd := slide_den_pos ht hv
  have hd2 := unslide_den_pos ht (slide_mem ht hv)
  have hy : slide t v * (1 + t * (1 - v)) = v := div_mul_cancel₀ _ hd.ne'
  unfold unslide
  rw [div_eq_iff hd2.ne']
  linear_combination hy

/-- The slide undoes the inverse slide. -/
theorem slide_unslide {t w : ℝ} (ht : 0 ≤ t) (hw : w ∈ unitInterval) :
    slide t (unslide t w) = w := by
  have hd := unslide_den_pos ht hw
  have hd2 := slide_den_pos ht (unslide_mem ht hw)
  have hx : unslide t w * (1 + t * w) = w * (1 + t) := div_mul_cancel₀ _ hd.ne'
  unfold slide
  rw [div_eq_iff hd2.ne']
  linear_combination hx

/-- The slide at the time `0` is the identity. -/
theorem slide_zero_left (v : ℝ) : slide 0 v = v := by
  simp [slide]

/-- The slide fixes the end `0` of the interval and moves no other point to it. -/
theorem slide_eq_zero_iff {t v : ℝ} (ht : 0 ≤ t) (hv : v ∈ unitInterval) :
    slide t v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [← unslide_slide ht hv, h]
    simp [unslide]
  · rintro rfl
    simp [slide]

/-- The slide fixes the end `1` of the interval and moves no other point to it. -/
theorem slide_eq_one_iff {t v : ℝ} (ht : 0 ≤ t) (hv : v ∈ unitInterval) :
    slide t v = 1 ↔ v = 1 := by
  constructor
  · intro h
    rw [← unslide_slide ht hv, h]
    have : (1 : ℝ) + t ≠ 0 := by linarith
    simp [unslide, this]
  · rintro rfl
    simp [slide]

/-- The inverse slide fixes the end `0` of the interval and moves no other point to it. -/
theorem unslide_eq_zero_iff {t w : ℝ} (ht : 0 ≤ t) (hw : w ∈ unitInterval) :
    unslide t w = 0 ↔ w = 0 := by
  rw [← slide_eq_zero_iff ht (unslide_mem ht hw), slide_unslide ht hw]

/-- The inverse slide fixes the end `1` of the interval and moves no other point to it. -/
theorem unslide_eq_one_iff {t w : ℝ} (ht : 0 ≤ t) (hw : w ∈ unitInterval) :
    unslide t w = 1 ↔ w = 1 := by
  rw [← slide_eq_one_iff ht (unslide_mem ht hw), slide_unslide ht hw]

/-- The slide of the square without its corners at the time `t`:
`(u, v) ↦ (u, v / (1 + t (1 - v)))`.  It maps each of the four sides of the square onto itself. -/
noncomputable def squareSlide (t : unitInterval) :
    (squareCornersᶜ : Set (unitInterval × unitInterval)) ≃ₜ
      (squareCornersᶜ : Set (unitInterval × unitInterval)) where
  toFun p := ⟨((p : unitInterval × unitInterval).1,
    ⟨slide t (p : unitInterval × unitInterval).2,
      slide_mem t.2.1 (p : unitInterval × unitInterval).2.2⟩),
    fun hc => p.2 ⟨hc.1, hc.2.imp (slide_eq_zero_iff t.2.1 (p : unitInterval × unitInterval).2.2).1
      (slide_eq_one_iff t.2.1 (p : unitInterval × unitInterval).2.2).1⟩⟩
  invFun p := ⟨((p : unitInterval × unitInterval).1,
    ⟨unslide t (p : unitInterval × unitInterval).2,
      unslide_mem t.2.1 (p : unitInterval × unitInterval).2.2⟩),
    fun hc => p.2 ⟨hc.1, hc.2.imp
      (unslide_eq_zero_iff t.2.1 (p : unitInterval × unitInterval).2.2).1
      (unslide_eq_one_iff t.2.1 (p : unitInterval × unitInterval).2.2).1⟩⟩
  left_inv p := square_ext_real rfl (unslide_slide t.2.1 (p : unitInterval × unitInterval).2.2)
  right_inv p := square_ext_real rfl (slide_unslide t.2.1 (p : unitInterval × unitInterval).2.2)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)) _
    refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
    exact (slide_den_pos t.2.1 (p : unitInterval × unitInterval).2.2).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)) _
    refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
    exact (unslide_den_pos t.2.1 (p : unitInterval × unitInterval).2.2).ne'

/-- The coordinates of the image of a point under the slide. -/
theorem squareSlide_coords (t : unitInterval)
    (p : (squareCornersᶜ : Set (unitInterval × unitInterval))) :
    ((squareSlide t p : unitInterval × unitInterval).1 : ℝ) = (p : unitInterval × unitInterval).1 ∧
      ((squareSlide t p : unitInterval × unitInterval).2 : ℝ) =
        (p : unitInterval × unitInterval).2 / (1 + t * (1 - (p : unitInterval × unitInterval).2)) :=
  ⟨rfl, rfl⟩

/-- The slides depend continuously on the time. -/
theorem continuous_squareSlide :
    Continuous fun q : unitInterval × (squareCornersᶜ : Set (unitInterval × unitInterval)) =>
      squareSlide q.1 q.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)) _
  refine Continuous.div (by fun_prop) (by fun_prop) fun q => ?_
  exact (slide_den_pos q.1.2.1 (q.2 : unitInterval × unitInterval).2.2).ne'

/-- The slide at the time `0` is the identity. -/
theorem squareSlide_zero (p : (squareCornersᶜ : Set (unitInterval × unitInterval))) :
    squareSlide 0 p = p :=
  square_ext_real rfl (slide_zero_left _)

/-- The square cut by the arc `v (2 - u) = u` from `(0, 0)` to `(1, 1)`: the image of the square
cut by the diagonal under the slide at the time `1`. -/
noncomputable def squareCurved :
    IdealTriangulation (squareCornersᶜ : Set (unitInterval × unitInterval)) (Fin 2) (Fin 5) :=
  square.congr (squareSlide 1)

/-- The edge `0` of the curved cut of the square is the arc `v (2 - u) = u`. -/
theorem squareCurved_edgeSet_zero :
    squareCurved.edgeSet 0 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
      ((p : unitInterval × unitInterval).2 : ℝ) * (2 - ((p : unitInterval × unitInterval).1 : ℝ)) =
        ((p : unitInterval × unitInterval).1 : ℝ)} := by
  have h1 : squareCurved.edgeSet 0 = squareSlide 1 '' square.edgeSet 0 := congr_edgeSet _ _ _
  rw [h1, square_edgeSet]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  have hkey : ∀ q : (squareCornersᶜ : Set (unitInterval × unitInterval)),
      ((squareSlide 1 q : unitInterval × unitInterval).2 : ℝ) *
        (2 - ((squareSlide 1 q : unitInterval × unitInterval).1 : ℝ)) =
        ((squareSlide 1 q : unitInterval × unitInterval).1 : ℝ) ↔
      ((q : unitInterval × unitInterval).1 : ℝ) = ((q : unitInterval × unitInterval).2 : ℝ) := by
    intro q
    obtain ⟨hu, hv⟩ := squareSlide_coords 1 q
    have hd := slide_den_pos (t := 1) zero_le_one (q : unitInterval × unitInterval).2.2
    have h1' : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [hu, hv, h1', div_mul_eq_mul_div, div_eq_iff hd.ne']
    have hu1 := (q : unitInterval × unitInterval).1.2.2
    have hv1 := (q : unitInterval × unitInterval).2.2.2
    have hu0 := (q : unitInterval × unitInterval).1.2.1
    have hv0 := (q : unitInterval × unitInterval).2.2.1
    constructor
    · intro h
      have h2 : (((q : unitInterval × unitInterval).2 : ℝ) -
          ((q : unitInterval × unitInterval).1 : ℝ)) * 2 = 0 := by linarith
      have := mul_eq_zero.1 h2
      rcases this with h3 | h3
      · linarith
      · norm_num at h3
    · intro h
      rw [h]
      ring
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hkey q).2 hq
  · intro hp
    refine ⟨(squareSlide 1).symm p, ?_, (squareSlide 1).apply_symm_apply p⟩
    have := hkey ((squareSlide 1).symm p)
    rw [(squareSlide 1).apply_symm_apply] at this
    exact this.1 hp

end IdealTriangulation

end Surface
