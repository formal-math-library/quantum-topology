/-
Tests of diagonal flips of a triangulated polygon.
-/
import Canon.Lemmas.Links2.PolygonFlip
import Canon.Published2.PolygonFlip.Basic

/-!
# Tests of diagonal flips

Examples in a square and in a hexagon, and the first properties: a flip exchanges one diagonal for
the other diagonal of the quadrilateral around it, it can be undone, and it replaces two triangles
by two others.
-/

namespace Published2.PolygonFlip.Test

variable {n : ℕ} {T T' : PolygonTriangulation n} {d : PolygonDiagonal n}

/-! ### Examples -/

/-- The diagonals with the given ends. -/
def cuts (l : List (Fin (n + 3) × Fin (n + 3))) : Finset (PolygonDiagonal n) :=
  {d | d.1 ∈ l}

/-- The square with vertices `0, 1, 2, 3`, cut by the diagonal `02`. -/
def square : PolygonTriangulation 1 where
  diagonals := cuts [(0, 2)]
  noncrossing := by decide
  maximal := by decide

/-- The square, cut by the diagonal `13`. -/
def square' : PolygonTriangulation 1 where
  diagonals := cuts [(1, 3)]
  noncrossing := by decide
  maximal := by decide

/-- The flip of the diagonal `02` of a square gives the diagonal `13`. -/
theorem flip_square : flip square ⟨(0, 2), by decide⟩ = square' :=
  ext_diagonals (by decide)

/-- There is nothing to flip at `13` if the square is cut by `02`. -/
theorem flip_square_other : flip square ⟨(1, 3), by decide⟩ = square :=
  ext_diagonals (by decide)

/-- The square cut by `02` is not a flip of itself. -/
theorem not_isFlip_square : ¬IsFlip square square :=
  not_isFlip_self square

/-- The triangles of the square cut by `02`. -/
theorem triangles_square : triangles square = {{0, 1, 2}, {0, 2, 3}} := by
  decide

/-- The hexagon, cut by the three diagonals at the vertex `0`. -/
def fan : PolygonTriangulation 3 where
  diagonals := cuts [(0, 2), (0, 3), (0, 4)]
  noncrossing := by decide
  maximal := by decide

/-- The hexagon, cut by the sides of the triangle `024`. -/
def inner : PolygonTriangulation 3 where
  diagonals := cuts [(0, 2), (2, 4), (0, 4)]
  noncrossing := by decide
  maximal := by decide

/-- The hexagon, cut by the sides of the triangle `135`. -/
def inner' : PolygonTriangulation 3 where
  diagonals := cuts [(1, 3), (3, 5), (1, 5)]
  noncrossing := by decide
  maximal := by decide

/-- The flip at `03` of the hexagon cut from `0` gives the triangle `024` with its three
neighbours. -/
theorem flip_fan : flip fan ⟨(0, 3), by decide⟩ = inner :=
  ext_diagonals (by decide)

/-- The two triangulations of the hexagon with an inner triangle do not differ by a flip. -/
theorem not_isFlip_inner : ¬IsFlip inner inner' := by
  rintro ⟨d, hd, h⟩
  exact (by decide : ∀ d ∈ inner.diagonals, (flip inner d).diagonals ≠ inner'.diagonals) d hd
    (congrArg PolygonTriangulation.diagonals h)

/-- The four triangles of the hexagon with the inner triangle `024`. -/
theorem triangles_inner : triangles inner = {{0, 2, 4}, {0, 1, 2}, {2, 3, 4}, {0, 4, 5}} := by
  decide

/-! ### Properties -/

/-- Two triangulations differ by a flip exactly when one diagonal is exchanged for another one. -/
theorem isFlip_iff_exchange : IsFlip T T' ↔
    ∃ d ∈ T.diagonals, ∃ e ∉ T.diagonals, T'.diagonals = insert e (T.diagonals.erase d) :=
  isFlip_iff

/-- A flip can be undone by a flip. -/
theorem isFlip_symm (h : IsFlip T T') : IsFlip T' T :=
  h.symm

/-- A flip changes the triangulation. -/
theorem isFlip_irrefl (T : PolygonTriangulation n) : ¬IsFlip T T :=
  not_isFlip_self T

/-- The diagonal put in by a flip joins the other two corners of the quadrilateral around the
diagonal taken away. -/
theorem flip_quadrilateral (hd : d ∈ T.diagonals) : ∃ o : PolygonDiagonal n,
    (flip T d).diagonals = insert o (T.diagonals.erase d) ∧
      s(o.1.1, o.1.2) = s(T.quadrilateral d 1, T.quadrilateral d 3) := by
  obtain ⟨p, q, r, s, -, o, ho, -, ⟨-, h, hq⟩ | ⟨-, h, hq⟩⟩ := exists_quadrilateral_eq hd <;>
    refine ⟨o, ho, ?_⟩ <;> rw [h, hq]
  exacts [rfl, Sym2.eq_swap]

/-- In terms of triangles, a flip replaces two of the four triangles with corners in the
quadrilateral around the diagonal by the other two. -/
theorem triangles_flip_eq (hd : d ∈ T.diagonals) : triangles (flip T d) =
    symmDiff (triangles T) ((Finset.univ.image (T.quadrilateral d)).powersetCard 3) :=
  triangles_flip hd

/-- Different triangulations that have all but two triangles in common differ by a flip. -/
theorem isFlip_of_triangles {t t' : Finset (Fin (n + 3))} (h : triangles T \ {t, t'} ⊆ triangles T')
    (hne : T ≠ T') : IsFlip T T' :=
  isFlip_of_sdiff_subset h hne

/-- The triangles determine the triangulation. -/
theorem eq_of_triangles_eq (h : triangles T = triangles T') : T = T' :=
  triangles_injective h

end Published2.PolygonFlip.Test
