/-
Tests for the coordinates of normal and octagonal almost normal surfaces.
-/
import Canon.Lemmas.Links3.NormalSurface.EulerCharacteristic
import Canon.Lemmas.Links3.NormalSurface.OneTetrahedron
import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates
import Canon.Lemmas.NormalSurface.Gluing.CoordinateEquations
import Canon.Lemmas.NormalSurface.Gluing.CoordinatesUnique
import Canon.Lemmas.NormalSurface.Gluing.PieceSurfaces
import Canon.Lemmas.NormalSurface.Gluing.PieceTypes
import Canon.Lemmas.NormalSurface.Gluing.Realisation
import Canon.Published3.NormalSurface.PieceCoordinates

/-!
# Tests for the coordinates of surfaces

* The arcs around two corners of a face end in the points of the surface on the edge between them.
  The arcs on the two sides of a face are equally many.
* A surface is octagonal almost normal exactly when its coordinates are octagonal.  Octagonal
  coordinates that fit together along the faces are those of such a surface.
* The Euler characteristic is additive.  It is the usual one for closed normal surfaces.
* In the 3-sphere an octagon is an almost normal sphere, two triangles link a vertex and one square
  is a torus; in a lens space one square is a Klein bottle.
-/

namespace Published3.NormalSurfaceSanity

open Finset TuraevViro _root_.Published3.NormalSurface

theorem arcCount_eq_arcSum {τ : Type} (x : τ × Fin 10 → ℕ) (t : τ) {a b : Fin 4} (h : b ≠ a) :
    arcCount x t a b = TetrahedralGluing.arcSum x (t, a) b := by
  have : ∀ (a b : Fin 4) (k : Fin 10), b ≠ a →
      _root_.NormalSurface.arcNumber k a b = if k ∈ arcTypes a b then 1 else 0 := by
    decide +kernel
  simp only [TetrahedralGluing.arcSum, this _ _ _ h, ite_mul, one_mul, zero_mul, sum_ite_mem,
    univ_inter]
  rfl

/-- Property. The surface with the coordinates `x` meets an edge of a face in as many points as it
has arcs that cut off one of the two ends of the edge. -/
theorem encard_inter_edge {τ : Type} (g : TetrahedralGluing τ) {S : Set g.space}
    {x : τ × Fin 10 → ℕ} (h : g.HasPieceCoordinates S x) (t : τ) {a b c : Fin 4} (hab : b ≠ a)
    (hac : c ≠ a) (hbc : b ≠ c) :
    (g.tetrahedronPart t S ∩ {y | ∀ i, i ≠ b → i ≠ c → (y : Fin 4 → ℝ) i = 0}).encard =
      (arcCount x t a b + arcCount x t a c : ℕ) := by
  rw [arcCount_eq_arcSum x t hab, arcCount_eq_arcSum x t hac]
  exact g.encard_tetrahedronPart_inter_edgeOf h t hab.symm hac.symm hbc

/-- Property. On the two sides of a face the surface has equally many arcs of each type. -/
theorem arcCount_partner {τ : Type} (g : TetrahedralGluing τ) {S : Set g.space}
    {x : τ × Fin 10 → ℕ} (h : g.HasPieceCoordinates S x) (t : τ) {a b : Fin 4} (hab : b ≠ a) :
    arcCount x t a b =
      arcCount x (g.partner (t, a)).1 (g.partner (t, a)).2 (g.vertexMap (t, a) b) := by
  rw [arcCount_eq_arcSum x t hab, arcCount_eq_arcSum]
  · exact g.arcSum_eq_of_hasPieceCoordinates h (t, a) b
  · rw [← g.vertexMap_self (t, a)]
    exact (g.vertexMap (t, a)).injective.ne hab

/-- Value. A triangle, a square and an octagon have three, four and eight arcs. -/
theorem sum_arcCount : (fun k => ∑ a, ∑ b with b ≠ a,
    arcCount (fun p : Unit × Fin 10 => if p.2 = k then 1 else 0) () a b) =
      ![3, 3, 3, 3, 4, 4, 4, 8, 8, 8] := by
  decide +kernel

/-- Property. A surface with the coordinates `x` is almost normal with one octagon exactly when `x`
is octagonal. -/
theorem isOctagonal_iff {n : ℕ} (g : TetrahedralGluing (Fin n)) {S : Set g.space}
    {x : Fin n × Fin 10 → ℕ} (h : g.HasPieceCoordinates S x) :
    IsOctagonal x ↔ g.IsOctagonalAlmostNormalSurface S := by
  have h7 : ∀ t, ∑ k with 7 ≤ k, x (t, k) = ∑ k : Fin 3, x (t, k.natAdd 7) := fun t => by
    rw [show ({k | 7 ≤ k} : Finset (Fin 10)) = {7, 8, 9} by decide, Fin.sum_univ_three]
    simp [add_assoc]
  constructor
  · rintro ⟨h1, -⟩
    refine h.isOctagonalAlmostNormalSurface (h1 ▸ sum_congr rfl fun t _ => ?_)
    rw [h7, Fin.sum_univ_three]
    rfl
  · intro hS
    obtain ⟨y, hy, h1⟩ :=
      TetrahedralGluing.IsOctagonalAlmostNormalSurface.exists_hasPieceCoordinates g hS
    obtain rfl := TetrahedralGluing.HasPieceCoordinates.unique g hy h
    refine ⟨(sum_congr rfl fun t _ => h7 t).trans h1, fun t k l hk hl hxk hxl => ?_⟩
    by_contra hkl
    have := TetrahedralGluing.HasPieceCoordinates.isCompatible g h (fun t => h1 ▸ single_le_sum
      (f := fun t => ∑ k : Fin 3, y (t, k.natAdd 7)) (fun _ _ => Nat.zero_le _) (mem_univ t))
      t k l hk hl hkl
    tauto

/-- Property. Coordinates that fit together along the faces, with equally many arcs of each type on
the two sides, belong to an almost normal surface with one octagon exactly when they are
octagonal. -/
theorem isOctagonal_iff_exists {n : ℕ} (g : TetrahedralGluing (Fin n)) {x : Fin n × Fin 10 → ℕ}
    (hx : ∀ f b, b ≠ f.2 →
      arcCount x f.1 f.2 b = arcCount x (g.partner f).1 (g.partner f).2 (g.vertexMap f b)) :
    IsOctagonal x ↔ ∃ S, g.IsOctagonalAlmostNormalSurface S ∧ g.HasPieceCoordinates S x := by
  refine ⟨fun h => ?_, fun ⟨S, hS, h⟩ => (isOctagonal_iff g h).mpr hS⟩
  obtain ⟨S, hS⟩ : ∃ S, g.HasPieceCoordinates S x := by
    refine g.exists_hasPieceCoordinates_of_solves (fun f b => ?_) (fun t k l hk hl hkl => ?_)
      fun t => ?_
    · by_cases hb : b = f.2
      · have : ∀ k a, _root_.NormalSurface.arcNumber k a a = 0 := by decide
        simp [TetrahedralGluing.arcSum, hb, g.vertexMap_self, this]
      · rw [← arcCount_eq_arcSum x f.1 hb, hx f b hb, arcCount_eq_arcSum]
        rw [← g.vertexMap_self f]
        exact (g.vertexMap f).injective.ne hb
    · by_contra! h'
      exact hkl (h.2 t k l hk hl h'.1 h'.2)
    · refine le_trans ?_ (h.1 ▸ single_le_sum (f := fun t => ∑ k with 7 ≤ k, x (t, k))
        (fun _ _ => Nat.zero_le _) (mem_univ t))
      rw [show ({k | 7 ≤ k} : Finset (Fin 10)) = {7, 8, 9} by decide, Fin.sum_univ_three]
      simp [add_assoc]
  exact ⟨S, (isOctagonal_iff g hS).mp h, hS⟩

/-- Property. For a closed normal surface given by its triangles and quadrilaterals these are the
arcs of `TuraevViro.GluedTetrahedra.faceArcs`. -/
theorem arcCount_eq {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (N : T.NormalSurface)
    (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    arcCount (fun p => Fin.append (Fin.append (N.tri p.1) (N.quad p.1)) (0 : Fin 3 → ℕ) p.2) t a b =
      GluedTetrahedra.faceArcs N.tri N.quad t a b :=
  arcCount_pieceCoordinates N t h

/-- Property. The Euler characteristic of a sum of surfaces is the sum of their Euler
characteristics. -/
theorem eulerCharacteristic_add {τ : Type*} [Fintype τ] (g : TetrahedralGluing τ)
    (x y : τ × Fin 10 → ℕ) :
    eulerCharacteristic g (x + y) = eulerCharacteristic g x + eulerCharacteristic g y := by
  simp only [eulerCharacteristic, arcCount, Pi.add_apply, mul_add, sum_add_distrib, Nat.cast_add,
    add_div]
  ring

/-- Property. For a closed normal surface given by its triangles and quadrilaterals it is the Euler
characteristic of `TuraevViro.GluedTetrahedra.NormalSurface`. -/
theorem eulerCharacteristic_eq {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {g : TetrahedralGluing T.Tet} (hg : ∀ f, g.partner (T.side (f, false)) = T.side (f, true) ∧
      g.vertexMap (T.side (f, false)) = T.perm f) (N : T.NormalSurface) :
    eulerCharacteristic g
        (fun p => Fin.append (Fin.append (N.tri p.1) (N.quad p.1)) (0 : Fin 3 → ℕ) p.2) =
      N.eulerChar :=
  eulerCharacteristic_pieceCoordinates hg N

/-- Value. In the 3-sphere with three edges one octagon is a 2-sphere: it has five points on the
edges and four arcs. -/
theorem eulerCharacteristic_octagon :
    eulerCharacteristic foldedSphere (Pi.single ((), 7) 1) = 2 := by
  simp only [eulerCharacteristic, valency, card_edge_folded]
  decide +kernel

/-- Value. The link of a vertex of the 3-sphere is a 2-sphere of two triangles. -/
theorem eulerCharacteristic_link :
    eulerCharacteristic foldedSphere (Pi.single ((), 0) 1 + Pi.single ((), 1) 1) = 2 := by
  simp only [eulerCharacteristic, valency, card_edge_folded]
  decide +kernel

/-- Value. One square in the 3-sphere is a torus. -/
theorem eulerCharacteristic_torus :
    eulerCharacteristic foldedSphere (Pi.single ((), 4) 1) = 0 := by
  simp only [eulerCharacteristic, valency, card_edge_folded]
  decide +kernel

/-- Value. One square in the lens space `L(4, 1)` is a Klein bottle. -/
theorem eulerCharacteristic_kleinBottle :
    eulerCharacteristic turnedTetrahedron (Pi.single ((), 5) 1) = 0 := by
  simp only [eulerCharacteristic, valency, card_edge_turned]
  decide +kernel

/-- Example. One octagon and a triangle at each vertex are octagonal coordinates. -/
theorem isOctagonal_octagon :
    IsOctagonal fun p : Unit × Fin 10 => ![1, 1, 1, 1, 0, 0, 0, 1, 0, 0] p.2 := by
  unfold IsOctagonal
  decide +kernel

/-- Non-example. Without an octagon, with two octagons, or with a square that crosses the octagon,
the coordinates are not octagonal. -/
theorem not_isOctagonal :
    ¬IsOctagonal (fun p : Unit × Fin 10 => ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0] p.2) ∧
      ¬IsOctagonal (fun p : Unit × Fin 10 => ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0] p.2) ∧
        ¬IsOctagonal (fun p : Unit × Fin 10 => ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0] p.2) := by
  unfold IsOctagonal
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Non-example. Squares of two types cross each other, also in a tetrahedron without an octagon. -/
theorem not_isOctagonal_squares : ¬IsOctagonal fun p : Fin 2 × Fin 10 =>
    ![![0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0]] p.1 p.2 := by
  unfold IsOctagonal
  decide +kernel

end Published3.NormalSurfaceSanity
