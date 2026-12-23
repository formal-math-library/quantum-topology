/-
Tests for the graph connection in lambda lengths.
-/
import Canon.FockGoncharov.CanonicalX
import Canon.FockGoncharov.RibbonGraph.Sanity
import Canon.Published2.DecoratedTransport
import Canon.Published2.Penner.HLength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the graph connection in lambda lengths

* The entry of the matrix of a corner is the h-length of the corner.
* The three statements of the source: the monodromy around a hexagon is the identity, the one around
  a 2-gon is `-1`, and the one around a hole fixes the vector `(0, 1)`.  The last is the unipotent
  matrix with the horocycle length of the hole.
* The transport from one side of an edge at a vertex to the far side of another edge, in both ways
  around the hexagon.
* For three vectors in a plane, with the areas of pairs of them as lambda lengths, the matrices are
  the changes of the frames adapted to the sides of the triangle.
* The values for the torus with one hole: the matrices for the lambda lengths `2, 3, 5`, and the
  trace along a simple closed curve.
-/

namespace Published2.DecoratedTransport.Tests

open CategoryTheory FockGoncharov FockGoncharov.RibbonGraphSanity
open scoped MatrixGroups

variable {E K : Type*} [Field K] (Γ : TrivalentRibbonGraph E) (a : E → Kˣ)

section HLength

theorem corner_left (d : E × Bool) : corner Γ a (Γ.left d) =
    !![1, 0; (a (Γ.right d).1 : K) / (a d.1 * a (Γ.left d).1), 1] := by
  rw [corner, rot_left]
  rfl

/-- Link: the entry of the matrix of a corner is the h-length of the corner at `u` of an ideal
triangle `u v w` with these lambda lengths. -/
theorem corner_eq_hLength (d : E × Bool) {u v w : Fin 2 → K}
    (h₁ : a (Γ.rot d).1 = Matrix.det (.of ![u, v])) (h₂ : a d.1 = Matrix.det (.of ![u, w]))
    (h₃ : a (Γ.rot (Γ.rot d)).1 = Matrix.det (.of ![v, w])) :
    corner Γ a d = !![1, 0; Penner.hLength u v w, 1] := by
  rw [corner, Penner.hLength, h₁, h₂, h₃]

/-- Property: the product of the h-lengths of the two corners at a side of a triangle is the inverse
of the square of the lambda length of the side. -/
theorem corner_mul_corner (d : E × Bool) :
    corner Γ a d 1 0 * corner Γ a (Γ.rot d) 1 0 = ((a (Γ.rot d).1 : K) ^ 2)⁻¹ := by
  have h1 := (a d.1).ne_zero
  have h2 := (a (Γ.rot d).1).ne_zero
  have h3 := (a (Γ.rot (Γ.rot d)).1).ne_zero
  simp only [corner, Γ.rot_rot_rot]
  simp
  field_simp

/-- Link: the horocycle length of a hole is the sum of the h-lengths of the corners at the hole. -/
theorem horocycleLength_eq [Fintype E] [DecidableEq E] (p : Γ.Hole) :
    horocycleLength Γ (fun e => (a e : K)) p = ∑ d with Γ.hole d = p, corner Γ a d 1 0 := by
  rw [Finset.sum_filter, ← Equiv.sum_comp Γ.left]
  simp only [corner_left, hole_left]
  rfl

/-- Link: the h-length is the term of a corner in the transport along the curves of a lamination. -/
theorem cornerTerm_eq (d : E × Bool) (j : ℤ) :
    XTropicalPoint.cornerTerm Γ (fun e => (a e : K)) (d, j) =
      corner Γ a (if j < 0 then Γ.left d else otherEnd d) 1 0 := by
  split_ifs with h
  · simp [XTropicalPoint.cornerTerm, corner_left, h]
  · have h1 : Γ.rot (Γ.rot (otherEnd d)) = Γ.left d :=
      Γ.rot.injective ((Γ.rot_rot_rot _).trans (rot_left Γ d).symm)
    simp only [XTropicalPoint.cornerTerm, corner, h, if_false, h1, mul_comm]
    rfl

/-- Link: the matrix of a corner is the one that the canonical map `I_X` takes. -/
theorem corner_eq_aCorner (d : E × Bool) :
    corner Γ a d = XTropicalPoint.aCorner (corner Γ a d 1 0) :=
  rfl

/-- Link: up to a sign in one row, the matrix of an edge is the one that the canonical map `I_X`
takes. -/
theorem crossing_eq (k : E) :
    crossing a k = !![-1, 0; 0, 1] * XTropicalPoint.aCross (fun e => (a e : K)) k := by
  simp [crossing, XTropicalPoint.aCross]

end HLength

section Sides

/-- The left side of the edge of the edge end `d`, as a vertex of the graph of the hexagons. -/
def side (d : E × Bool) : Quiver.FreeGroupoid (HexagonGraph Γ) :=
  (Quiver.FreeGroupoid.of (HexagonGraph Γ)).obj d

/-- The side of a hexagon at a corner, as a path. -/
def cornerPath (d : E × Bool) : side Γ d ⟶ side Γ (otherEnd (Γ.rot d)) :=
  (Quiver.FreeGroupoid.of (HexagonGraph Γ)).map (.inl ⟨rfl⟩)

/-- The side of a hexagon across an edge, as a path. -/
def crossingPath (d : E × Bool) : side Γ (otherEnd d) ⟶ side Γ d :=
  (Quiver.FreeGroupoid.of (HexagonGraph Γ)).map (.inr ⟨rfl⟩)

/-- The matrix of the transport along a path. -/
def transport {x y : Quiver.FreeGroupoid (HexagonGraph Γ)} (p : x ⟶ y) : SL(2, K) :=
  (connection Γ a).map p

theorem transport_comp {x y z : Quiver.FreeGroupoid (HexagonGraph Γ)} (p : x ⟶ y) (q : y ⟶ z) :
    transport Γ a (p ≫ q) = transport Γ a q * transport Γ a p :=
  (connection Γ a).map_comp p q

theorem transport_inv {x y : Quiver.FreeGroupoid (HexagonGraph Γ)} (p : x ⟶ y) :
    transport Γ a (Groupoid.inv p) = (transport Γ a p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← transport_comp, Groupoid.inv_comp]
  exact (connection Γ a).map_id _

/-- Value: a side at a corner carries the matrix of the corner. -/
theorem coe_transport_cornerPath (d : E × Bool) :
    (transport Γ a (cornerPath Γ d) : Matrix (Fin 2) (Fin 2) K) =
      corner Γ a d :=
  Matrix.mul_one _

/-- Value: a side across an edge carries the matrix of the edge. -/
theorem coe_transport_crossingPath (d : E × Bool) :
    (transport Γ a (crossingPath Γ d) : Matrix (Fin 2) (Fin 2) K) =
      crossing a d.1 :=
  Matrix.mul_one _

/-- Property: the monodromy around a hexagon is the identity.  For the edges `j`, `i`, `k` of the
edge ends `d`, `Γ.rot d` and `Γ.rot (Γ.rot d)` this is the relation
`d_j u_jki d_k u_kij d_i u_ijk = 1` of the source.  The path is closed, as `Γ.rot` has order
three. -/
theorem transport_hexagon (d : E × Bool) :
    transport Γ a (cornerPath Γ d ≫ crossingPath Γ (Γ.rot d) ≫ cornerPath Γ (Γ.rot d) ≫
      crossingPath Γ (Γ.rot (Γ.rot d)) ≫ cornerPath Γ (Γ.rot (Γ.rot d)) ≫
        crossingPath Γ (Γ.rot (Γ.rot (Γ.rot d)))) = 1 := by
  refine Subtype.ext ?_
  simp only [transport_comp, Matrix.SpecialLinearGroup.coe_mul, coe_transport_cornerPath,
    coe_transport_crossingPath, Matrix.SpecialLinearGroup.coe_one, corner, crossing, Γ.rot_rot_rot]
  have h1 := (a d.1).ne_zero
  have h2 := (a (Γ.rot d).1).ne_zero
  have h3 := (a (Γ.rot (Γ.rot d)).1).ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- Property: the monodromy around a 2-gon is `-1`. -/
theorem transport_twoGon (d : E × Bool) :
    transport Γ a (crossingPath Γ (otherEnd d) ≫ crossingPath Γ d) = -1 := by
  refine Subtype.ext ?_
  have h1 := (a d.1).ne_zero
  simp only [transport_comp, Matrix.SpecialLinearGroup.coe_mul, coe_transport_crossingPath,
    crossing, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
  simp only [show ∀ d : E × Bool, (otherEnd d).1 = d.1 from fun _ => rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Value: on the way from the edge `i` over the edge `j` to the edge `k`, for the edges `i`, `j`,
`k` of `d`, `Γ.rot d` and `Γ.rot (Γ.rot d)`, the transport is
`-((A_k / A_i, A_j), (0, A_i / A_k))`. -/
theorem coe_transport_corner_crossing_corner (d : E × Bool) :
    (transport Γ a (cornerPath Γ d ≫ crossingPath Γ (Γ.rot d) ≫ cornerPath Γ (Γ.rot d)) :
      Matrix (Fin 2) (Fin 2) K) = -!![(a (Γ.rot (Γ.rot d)).1 / a d.1 : K), a (Γ.rot d).1;
        0, a d.1 / a (Γ.rot (Γ.rot d)).1] := by
  have h1 := (a d.1).ne_zero
  have h2 := (a (Γ.rot d).1).ne_zero
  have h3 := (a (Γ.rot (Γ.rot d)).1).ne_zero
  simp only [transport_comp, Matrix.SpecialLinearGroup.coe_mul, coe_transport_cornerPath,
    coe_transport_crossingPath, corner, crossing, Γ.rot_rot_rot]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  ring

/-- Property: the other way around the hexagon, over one corner backwards, has the same
transport. -/
theorem transport_inv_crossing_corner_crossing (d : E × Bool) :
    transport Γ a (Groupoid.inv (crossingPath Γ (Γ.rot (Γ.rot d)) ≫
      cornerPath Γ (Γ.rot (Γ.rot d)) ≫ crossingPath Γ (Γ.rot (Γ.rot (Γ.rot d))))) =
        transport Γ a (cornerPath Γ d ≫ crossingPath Γ (Γ.rot d) ≫ cornerPath Γ (Γ.rot d)) := by
  rw [transport_inv, inv_eq_iff_mul_eq_one, ← transport_comp]
  simpa using transport_hexagon Γ a d

/-- The path along the left side of the edges around a hole that passes `n` corners, from the edge
end `d` on. -/
def facePath : (n : ℕ) → (d : E × Bool) →
    (side Γ d ⟶ side Γ ((fun d => otherEnd (Γ.rot d))^[n] d))
  | 0, _ => 𝟙 _
  | n + 1, d => cornerPath Γ d ≫ facePath n (otherEnd (Γ.rot d))

/-- The transport along the left side of the edges around a hole. -/
theorem coe_transport_facePath (n : ℕ) (d : E × Bool) :
    (transport Γ a (facePath Γ n d) : Matrix (Fin 2) (Fin 2) K) = !![1, 0; ∑ i ∈ Finset.range n,
      corner Γ a ((fun d => otherEnd (Γ.rot d))^[i] d) 1 0, 1] := by
  induction n generalizing d with
  | zero =>
    refine (congrArg Subtype.val ((connection Γ a).map_id _)).trans ?_
    exact (Matrix.one_fin_two).trans (by simp)
  | succ n ih =>
    refine (congrArg Subtype.val (transport_comp Γ a _ _)).trans ?_
    refine (congrArg₂ (· * ·) (ih _) (coe_transport_cornerPath Γ a d)).trans ?_
    rw [Finset.sum_range_succ']
    simp [corner]

/-- Property: the monodromy around a hole fixes the vector `(0, 1)`. -/
theorem transport_facePath_mulVec (n : ℕ) (d : E × Bool) :
    (transport Γ a (facePath Γ n d) : Matrix (Fin 2) (Fin 2) K).mulVec ![0, 1] = ![0, 1] := by
  rw [coe_transport_facePath]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Property: the monodromy around a hole is unipotent, and its entry is the horocycle length. -/
theorem exists_transport_facePath [Fintype E] [DecidableEq E] (d : E × Bool) :
    ∃ n > 0, (fun d => otherEnd (Γ.rot d))^[n] d = d ∧
      (transport Γ a (facePath Γ n d) : Matrix (Fin 2) (Fin 2) K) =
        !![1, 0; horocycleLength Γ (fun e => (a e : K)) (Γ.hole d), 1] := by
  obtain ⟨n, h0, hn, hne, h⟩ := exists_facePath Γ d
  have hlt : ∀ i j, i < j → j < n → (Γ.left ^ i) d ≠ (Γ.left ^ j) d := fun i j hij hj e =>
    hne (j - i) (by omega) (by omega) ((Γ.left ^ i).injective (by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, e]))
  have hl (x : E × Bool) : Γ.left (otherEnd (Γ.rot x)) = x := by
    simp [TrivalentRibbonGraph.left, otherEnd_otherEnd]
  have hq (i : ℕ) (hi : i ≤ n) : (fun d => otherEnd (Γ.rot d))^[i] d = (Γ.left ^ (n - i)) d := by
    induction i with
    | zero => exact hn.symm
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      refine Γ.left.injective ((hl _).trans ?_)
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show n - (i + 1) + 1 = n - i by omega]
  refine ⟨n, h0, (hq n le_rfl).trans (by simp), (coe_transport_facePath Γ a n d).trans ?_⟩
  have hs : Finset.univ.filter (fun x => Γ.hole x = Γ.hole d) =
      (Finset.range n).image fun i => (Γ.left ^ i) d := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, h,
      eq_comm]
  rw [horocycleLength_eq, hs, Finset.sum_image]
  · congr 4
    have h1 := (Finset.sum_range_succ (fun i => corner Γ a ((Γ.left ^ i) d) 1 0)
      n).symm.trans (Finset.sum_range_succ' _ n)
    rw [hn, pow_zero, Equiv.Perm.one_apply] at h1
    rw [add_right_cancel h1, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [hq _ (by omega), show n - (n - 1 - i) = i + 1 by omega]
  · intro i hi j hj e
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd e (hlt i j hij (Finset.mem_range.1 hj))
    · exact hij
    · exact absurd e.symm (hlt j i hij (Finset.mem_range.1 hi))

end Sides

section Orientation

/-- The graph on the surface with the opposite orientation. -/
def opposite : TrivalentRibbonGraph E where
  rot := Γ.rot⁻¹
  rot_rot_rot d := by
    simpa using (Γ.rot_rot_rot (Γ.rot⁻¹ (Γ.rot⁻¹ (Γ.rot⁻¹ d)))).symm
  rot_ne d h := Γ.rot_ne d (Equiv.Perm.inv_eq_iff_eq.1 h).symm

/-- Convention: for the opposite orientation the sides of the hexagons run in the other direction.
Up to the conjugation with `diag(1, -1)`, they have the same transport. -/
theorem coe_transport_opposite (d : E × Bool) :
    (transport (opposite Γ) a (cornerPath (opposite Γ) (Γ.rot d)) : Matrix (Fin 2) (Fin 2) K) =
        !![1, 0; 0, -1] * (transport Γ a (Groupoid.inv (cornerPath Γ d))).1 * !![1, 0; 0, -1] ∧
      (transport (opposite Γ) a (crossingPath (opposite Γ) d) : Matrix (Fin 2) (Fin 2) K) =
        !![1, 0; 0, -1] * (transport Γ a (Groupoid.inv (crossingPath Γ d))).1 *
          !![1, 0; 0, -1] := by
  have h : Γ.rot⁻¹ d = Γ.rot (Γ.rot d) := Equiv.Perm.inv_eq_iff_eq.2 (Γ.rot_rot_rot d).symm
  rw [transport_inv, transport_inv, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.SpecialLinearGroup.coe_inv, coe_transport_cornerPath, coe_transport_cornerPath,
    coe_transport_crossingPath, coe_transport_crossingPath]
  constructor
  · simp [corner, opposite, h, Matrix.adjugate_fin_two_of, mul_comm]
  · simp [crossing, Matrix.adjugate_fin_two_of]

end Orientation

section Frame

/-- The area of the parallelogram of two vectors in the plane. -/
def area (p q : Fin 2 → K) : K :=
  p 0 * q 1 - p 1 * q 0

/-- The frame adapted to the side of a triangle with the decorations `p`, on the left, and `q`: the
vector `p` and the multiple of `q` that spans the area `1` with it. -/
def frame (p q : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K :=
  !![p 0, p 1; q 0 / area p q, q 1 / area p q]

variable {Γ a} {d : E × Bool} {p q r : Fin 2 → K}

/-- Property: when the lambda lengths of the sides of a triangle are the areas spanned by the
decorations `p`, `r`, `q` of its vertices, the corner at `p` changes the frames of its two sides. -/
theorem corner_mul_frame (h1 : a (Γ.rot d).1 = area p r)
    (h2 : a d.1 = area p q) (h3 : a (Γ.rot (Γ.rot d)).1 = area r q) :
    corner Γ a d * frame p q = frame p r := by
  have e1 := h1 ▸ (a (Γ.rot d).1).ne_zero
  have e2 := h2 ▸ (a d.1).ne_zero
  simp only [corner, frame, h1, h2, h3, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> simp only [area] <;> ring

/-- Property: the passage across a side exchanges its two decorations. -/
theorem crossing_mul_frame {k : E} (h : a k = area p r) :
    crossing a k * frame r p = frame p r := by
  have e1 := h ▸ (a k).ne_zero
  have e2 : area r p = -area p r := by simp only [area]; ring
  simp only [crossing, frame, h, e2, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

end Frame

section Values

/-- The trivalent graph with two vertices on the torus with one hole. -/
def torus : TrivalentRibbonGraph (Fin 3) :=
  ⟨(finRotate 3).prodCongr (.refl Bool), by decide, by decide⟩

/-- Value: for the lambda lengths `2, 3, 5`, the corner between the first two edges has the
h-length `5 / 6`, so that its matrix carries `(1, 0)` to `(1, 5 / 6)`. -/
theorem corner_value {a : Fin 3 → ℚˣ} (h0 : (a 0 : ℚ) = 2) (h1 : (a 1 : ℚ) = 3)
    (h2 : (a 2 : ℚ) = 5) : (corner torus a (0, false)).mulVec ![1, 0] = ![1, 5 / 6] := by
  ext i
  fin_cases i <;> simp [corner, torus, Matrix.mulVec, dotProduct, h0, h1, h2]
  norm_num

/-- Value: the passage across an edge with the lambda length `2` carries `(1, 0)` to `(0, 1 / 2)`
and this vector to `(-1, 0)`. -/
theorem crossing_value {a : Unit → ℚˣ} (h : (a () : ℚ) = 2) :
    (crossing a ()).mulVec ![1, 0] = ![0, 1 / 2] ∧
      (crossing a ()).mulVec ![0, 1 / 2] = ![-1, 0] := by
  constructor <;> ext i <;> fin_cases i <;> simp [crossing, Matrix.mulVec, dotProduct, h]

/-- A simple closed curve on the torus with one hole that meets two of the three edges. -/
def torusLoop : side torus (0, false) ⟶ side torus (0, false) :=
  cornerPath torus (0, false) ≫ cornerPath torus (1, true) ≫ crossingPath torus (2, true) ≫
    cornerPath torus (2, true)

/-- Value: for the lambda lengths `b 0`, `b 1`, `b 2`, the transport along this curve has the trace
`-(b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) / (b 0 * b 1)`. -/
theorem trace_transport_torusLoop (b : Fin 3 → ℚˣ) :
    (transport torus b torusLoop : Matrix (Fin 2) (Fin 2) ℚ).trace =
      -((b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) / (b 0 * b 1) : ℚ) := by
  have h0 := (b 0).ne_zero
  have h1 := (b 1).ne_zero
  have h2 := (b 2).ne_zero
  have e : transport torus b torusLoop = transport torus b (cornerPath torus (2, true)) *
      transport torus b (crossingPath torus (2, true)) *
        transport torus b (cornerPath torus (1, true)) *
          transport torus b (cornerPath torus (0, false)) :=
    (transport_comp torus b _ _).trans (congrArg (· * _) ((transport_comp torus b _ _).trans
      (congrArg (· * _) (transport_comp torus b _ _))))
  rw [e]
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_transport_cornerPath,
    coe_transport_crossingPath]
  simp [corner, crossing, torus, Matrix.trace_fin_two]
  field_simp
  ring

end Values

end Published2.DecoratedTransport.Tests
