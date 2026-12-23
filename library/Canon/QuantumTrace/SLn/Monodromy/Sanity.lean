/-
Tests for the Fock–Goncharov monodromy.
-/
import Canon.QuantumTrace.SLn.Monodromy
import Canon.QuantumTrace.SLn.DoublePointSign
import Canon.Skein.SLn.Web.Sanity
import Canon.Lemmas.QuantumTrace.SLn.Classical.LocalSystem
import Canon.Lemmas.QuantumTrace.SLn.Classical.TightParity
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalProjection
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalWebs
import Canon.Lemmas.QuantumTrace.SLn.FramedHolonomy
import Canon.Lemmas.QuantumTrace.SLn.SnakeLaws
import Canon.Lemmas.QuantumTrace.SLn.Tighten.Clause
import Canon.Lemmas.QuantumTrace.SLn.Tighten.TightOfTransverse
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for the monodromy and the classical torus

* The snake matrices and the monodromy have determinant `1`, the monodromy is multiplicative and
  its trace does not depend on where the itinerary starts.
* For `n = 2` it is the classical shear formula: a crossing is `diag(z, z⁻¹)`, a left turn adds
  above the diagonal and a right turn below, and the trace of left-right is the three term sum.
* For `n = 3` and `n = 4` the entries fix the placing of the coordinates.
* Douglas' laws hold: a reversed crossing reads `Z j` as `Z (n - j)`, the two U-turn matrices
  differ by `(-1) ^ (n - 1)`, an excursion across an edge and back contributes its U-turn only,
  and in one face two turns joined by a U-turn are the third turn, exactly so for left turns and
  the clockwise one; a kink multiplies by that sign.
* A smooth transverse curve with neither kinks nor U-turns is tight.
* The monodromy is the holonomy of an `SLₙ` local system on the surface, for even `n` up to sign,
  and in `PGLₙ` that of the framed local system with the coordinates `x ^ n`, read clockwise.
* The trace is a function of the curve: freely homotopic tight curves give the same trace, up to
  the signs of their double points.
* A tight curve has embedded pieces in the faces, each from one side to another, and passes glued
  sides only; it determines its itinerary.  It is not contractible, homotopic ones cross the edges
  equally often, and every generic curve is contractible or homotopic to a tight one.
* A generic curve may cross itself and touch the boundary, but not with a triple point, a tangency
  of either sense or zero velocity, and it has all derivatives.
* A circle with upward framing is a vertical knot over its projection, whatever the height; with
  downward framing, over another curve, over itself run backwards, or without points it is not; the
  curve is no further datum, being fixed by the knot up to its parametrisation.  A curve that
  crosses itself, the figure eight, carries a vertical knot too.
* `FockGoncharovTorus.eval` takes the generator of `v` to `x v` and products to products.
-/

noncomputable section

namespace Surface

namespace MonodromySanity

open IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)
  {A : Type*} [CommRing A] {n : ℕ}

/-! ### Laws -/

/-- The elementary edge matrix has determinant `1`. -/
theorem det_edgeSnake (j : ℕ) (hj : j ≤ n) (z : Aˣ) : (edgeSnake (n := n) j z).det = 1 :=
  Skein.SnakePaths.det_edgeSnake j hj z

/-- The left elementary matrix has determinant `1`. -/
theorem det_leftSnake (j : ℕ) (hj : j ≤ n) (z : Aˣ) : (leftSnake (n := n) j z).det = 1 :=
  Skein.SnakePaths.det_leftSnake j hj z

/-- The right elementary matrix has determinant `1`. -/
theorem det_rightSnake (j : ℕ) (hj : j ≤ n) (z : Aˣ) : (rightSnake (n := n) j z).det = 1 :=
  Skein.SnakePaths.det_rightSnake j hj z

/-- Crossing matrices have determinant `1`. -/
theorem det_crossingMatrix (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) :
    (lam.crossingMatrix x f a).det = 1 :=
  Skein.SnakePaths.det_crossingMatrix x f a

/-- Turn matrices have determinant `1`. -/
theorem det_turnMatrix (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) (left : Bool) :
    (lam.turnMatrix x f a left).det = 1 :=
  Skein.SnakePaths.det_turnMatrix x f a left

/-- The U-turn matrices for `n = 2, 3, 4`: `1` in the lower left corner, then alternating signs. -/
theorem uTurnMatrix_values :
    (uTurnMatrix 2 : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] ∧
    (uTurnMatrix 3 : Matrix (Fin 3) (Fin 3) ℤ) = !![0, 0, 1; 0, -1, 0; 1, 0, 0] ∧
    (uTurnMatrix 4 : Matrix (Fin 4) (Fin 4) ℤ) =
      !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0] := by
  decide

/-- The monodromy of any route lies in `SLₙ`, the U-turns and signs included. -/
theorem det_monodromy (x : lam.smallVertices n → Aˣ) (l : List (F × Fin 3 × Option Bool × ℤ)) :
    (lam.monodromy n x l).det = 1 := by
  rw [monodromy, ← Matrix.coe_detMonoidHom, map_list_prod]
  refine List.prod_eq_one fun y hy => ?_
  simp only [List.map_map, List.mem_map, Function.comp] at hy
  obtain ⟨⟨f, a, turn, t⟩, -, rfl⟩ := hy
  rw [Matrix.coe_detMonoidHom, Matrix.det_mul, det_crossingMatrix, one_mul, passageMatrix,
    Matrix.det_smul, Fintype.card_fin, Skein.SnakePaths.neg_one_zpow_pow, one_mul]
  rcases turn with _ | left
  · exact Skein.SnakePaths.det_uTurnMatrix
  · exact det_turnMatrix lam x f a left

/-- The monodromy of the empty itinerary is `1`. -/
theorem monodromy_nil (x : lam.smallVertices n → Aˣ) : lam.monodromy n x [] = 1 := rfl

/-- The monodromy multiplies in the order of the curve. -/
theorem monodromy_append (x : lam.smallVertices n → Aˣ)
    (l l' : List (F × Fin 3 × Option Bool × ℤ)) :
    lam.monodromy n x (l ++ l') = lam.monodromy n x l * lam.monodromy n x l' := by
  simp only [monodromy, List.map_append, List.prod_append]

/-- The trace does not depend on where the closed route starts. -/
theorem trace_monodromy_rotate (x : lam.smallVertices n → Aˣ)
    (l l' : List (F × Fin 3 × Option Bool × ℤ)) :
    (lam.monodromy n x (l ++ l')).trace = (lam.monodromy n x (l' ++ l)).trace := by
  rw [monodromy_append, monodromy_append, Matrix.trace_mul_comm]

/-- A step is the crossing followed by the passage: for a U-turn the clockwise one gives `U`, the
counterclockwise one, `t = -1`, its transpose. -/
theorem monodromy_uTurn (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) :
    lam.monodromy n x [(f, a, none, 0)] = lam.crossingMatrix x f a * uTurnMatrix n ∧
      lam.monodromy n x [(f, a, none, -1)] =
        lam.crossingMatrix x f a * (uTurnMatrix n).transpose := by
  constructor
  · simp [monodromy, passageMatrix]
  · simp [monodromy, passageMatrix, Skein.SnakePaths.transpose_uTurnMatrix]

/-- One more full turn multiplies a passage of any kind by `(-1) ^ (n - 1)`. -/
theorem monodromy_kink (x : lam.smallVertices n → Aˣ) (f : F) (a : Fin 3) (turn : Option Bool)
    (t : ℤ) :
    lam.monodromy n x [(f, a, turn, t + 1)] =
      (-1 : A) ^ (n - 1) • lam.monodromy n x [(f, a, turn, t)] := by
  simp only [monodromy, passageMatrix, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_add, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, Matrix.mul_smul, smul_smul]
  rw [mul_comm (_ : A)]

/-! ### Values -/

/-- At the coordinates of a small vertex the value is that of the vertex. -/
theorem coordinateAt_eq (x : lam.smallVertices n → Aˣ) (f : F) (b : SmallVertex n)
    {c : Fin 3 → ℕ} (h : ∀ k, c k = b.1 k) :
    lam.coordinateAt x f c = x (lam.smallVertex f b) := by
  have hc : c = fun k => (b.1 k : ℕ) := funext h
  subst hc
  exact dif_pos ⟨fun k => (b.1 k).isLt, b.2⟩

/-- The small vertex of a side for `n = 2`: the middle of the side `a`. -/
def midpointVertex (a : Fin 3) : SmallVertex 2 :=
  ⟨fun k => if k = a + 2 then 0 else 1, by revert a; decide⟩

/-- For `n = 2` the only coordinate of the side `a` is the middle one. -/
theorem coordinateAt_midpoint (x : lam.smallVertices 2 → Aˣ) (f : F) (a : Fin 3) :
    lam.coordinateAt x f (fun k => if k = a then 1 else if k = a + 1 then 1 else 0) =
      x (lam.smallVertex f (midpointVertex a)) :=
  coordinateAt_eq lam x f _ (by revert a; decide)

/-- For `n = 2` a left step is the shear `diag(z, z⁻¹)` followed by an upper triangular turn. -/
theorem monodromy_two_left (x : lam.smallVertices 2 → Aˣ) (f : F) (a : Fin 3) :
    lam.monodromy 2 x [(f, a, some true, 0)] =
      !![(x (lam.smallVertex f (midpointVertex a)) : A),
          (x (lam.smallVertex f (midpointVertex a)) : A);
        0, ((x (lam.smallVertex f (midpointVertex a)))⁻¹ : Aˣ)] := by
  have hr : List.range 1 = [0] := rfl
  simp only [monodromy, passageMatrix, Option.elim_some, mul_zero, zpow_zero, Units.val_one,
    one_smul, crossingMatrix, turnMatrix, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, hr, List.reverse_singleton, Nat.add_one_sub_one, zero_add,
    Nat.sub_zero, coordinateAt_midpoint, cond_true]
  generalize x (lam.smallVertex f (midpointVertex a)) = z
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [edgeSnake, leftSnake, Matrix.mul_apply, Fin.sum_univ_two, pow_two]

/-- For `n = 2` a right step is the shear followed by a lower triangular turn. -/
theorem monodromy_two_right (x : lam.smallVertices 2 → Aˣ) (f : F) (a : Fin 3) :
    lam.monodromy 2 x [(f, a, some false, 0)] =
      !![(x (lam.smallVertex f (midpointVertex a)) : A), 0;
        ((x (lam.smallVertex f (midpointVertex a)))⁻¹ : Aˣ),
          ((x (lam.smallVertex f (midpointVertex a)))⁻¹ : Aˣ)] := by
  have hr : List.range 1 = [0] := rfl
  simp only [monodromy, passageMatrix, Option.elim_some, mul_zero, zpow_zero, Units.val_one,
    one_smul, crossingMatrix, turnMatrix, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, hr, List.reverse_singleton, Nat.add_one_sub_one, zero_add,
    Nat.sub_zero, coordinateAt_midpoint, cond_false]
  generalize x (lam.smallVertex f (midpointVertex a)) = z
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [edgeSnake, rightSnake, Matrix.mul_apply, Fin.sum_univ_two, pow_two]

/-- The trace of a left turn followed by a right turn is `zw + zw⁻¹ + z⁻¹w⁻¹`. -/
theorem trace_monodromy_two_left_right (x : lam.smallVertices 2 → Aˣ) (f g : F) (a b : Fin 3) :
    let z := x (lam.smallVertex f (midpointVertex a))
    let w := x (lam.smallVertex g (midpointVertex b))
    (lam.monodromy 2 x [(f, a, some true, 0), (g, b, some false, 0)]).trace =
      (z : A) * w + z * (w⁻¹ : Aˣ) + (z⁻¹ : Aˣ) * (w⁻¹ : Aˣ) := by
  intro z w
  rw [show [(f, a, some true, (0 : ℤ)), (g, b, some false, 0)] =
      [(f, a, some true, 0)] ++ [(g, b, some false, 0)] from rfl, monodromy_append,
        monodromy_two_left, monodromy_two_right]
  simp [Matrix.trace_fin_two, z, w]

/-- **Reversing a crossing**: the matrix of crossing into the other face is built from the same
coordinates, `Z j` replaced by `Z (n - j)`. -/
theorem crossingMatrix_reversed [Fintype F] (x : lam.smallVertices n → Aˣ) {f g : F} {e a : Fin 3}
    (hside : lam.side f e = lam.side g a) (hne : (f, e) ≠ (g, a)) :
    lam.crossingMatrix x f e = ((List.range (n - 1)).map fun j =>
      edgeSnake (j + 1) (lam.coordinateAt x g fun k =>
        if k = a then n - (j + 1) else if k = a + 1 then j + 1 else 0)).prod :=
  Skein.SnakePaths.crossingMatrix_reverse x hside hne

/-- **Reversing a crossing in a route**: crossing into the other face reads the coordinates
`Z j` of the edge as `Z (n - j)`. -/
theorem monodromy_reversed [Fintype F] (x : lam.smallVertices n → Aˣ) {f g : F} {e a : Fin 3}
    (hside : lam.side f e = lam.side g a) (hne : (f, e) ≠ (g, a)) (left : Bool) :
    lam.monodromy n x [(f, e, some left, 0)] = ((List.range (n - 1)).map fun j =>
      edgeSnake (j + 1) (lam.coordinateAt x g fun k =>
        if k = a then n - (j + 1) else if k = a + 1 then j + 1 else 0)).prod *
      lam.turnMatrix x f e left :=
  Skein.SnakePaths.monodromy_singleton_reverse x hside hne left

/-- Along left and right turns the trace is positive at the coordinates `1`, so no sign enters. -/
theorem trace_monodromy_pos (hn : 0 < n) (l : List (F × Fin 3 × Bool)) :
    0 < (lam.monodromy n (fun _ => (1 : ℤˣ))
      (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace :=
  IdealTriangulation.trace_monodromy_one_pos lam hn l

/-- The two U-turn matrices of the source, transposes of each other, differ by `(-1) ^ (n - 1)`. -/
theorem uTurn_transpose : (Skein.SnakePaths.uTurn n : Matrix (Fin n) (Fin n) A).transpose =
    (-1 : A) ^ (n - 1) • Skein.SnakePaths.uTurn n :=
  Skein.SnakePaths.transpose_uTurn

/-- **Douglas' hexagon relation in a route**: a left turn, a clockwise U-turn across the edge and
a left turn back in the face have exactly the monodromy of the right turn, without sign. -/
theorem monodromy_left_uTurn_left [Fintype F] (x : lam.smallVertices n → Aˣ) {f g : F}
    {a b : Fin 3} (hside : lam.side f (a + 2) = lam.side g b) (hne : (f, a + 2) ≠ (g, b)) :
    lam.monodromy n x [(f, a, some true, 0), (g, b, none, 0), (f, a + 2, some true, 0)] =
      lam.monodromy n x [(f, a, some false, 0)] :=
  Skein.SnakePaths.monodromy_left_uTurn_left x hside hne

/-- **The 2-gon and the hexagon relations**: crossing an edge and turning back over it is the
U-turn alone, as is a turn followed by a U-turn and the turn back; two left turns of one face
joined by a U-turn are its right turn up to the sign of a kink. -/
theorem monodromy_uTurn_laws [Fintype F] (x : lam.smallVertices n → Aˣ) {f g : F} {e a : Fin 3}
    (hside : lam.side f e = lam.side g a) (hne : (f, e) ≠ (g, a)) :
    lam.crossingMatrix x g a * Skein.SnakePaths.uTurn n * lam.crossingMatrix x f e =
        Skein.SnakePaths.uTurn n ∧
      lam.turnMatrix x f e true * Skein.SnakePaths.uTurn n * lam.turnMatrix x f (e + 2) false =
        Skein.SnakePaths.uTurn n ∧
      lam.turnMatrix x f e true * Skein.SnakePaths.uTurn n * lam.turnMatrix x f (e + 2) true =
        (-1 : A) ^ (n - 1) • lam.turnMatrix x f e false :=
  ⟨Skein.SnakePaths.crossingMatrix_mul_uTurn_mul_crossingMatrix x hside hne,
    Skein.SnakePaths.turnMatrix_mul_uTurn_mul_turnMatrix_back x f e,
    Skein.SnakePaths.turnMatrix_mul_uTurn_mul_turnMatrix x f e⟩

/-- The small vertex with the three coordinates `p, q, r`. -/
def vertexOf (p q r : ℕ) (h : p + q + r = 4 := by decide) (hp : p < 4 := by decide)
    (hq : q < 4 := by decide) (hr : r < 4 := by decide) : SmallVertex 4 :=
  ⟨![⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩], h⟩

section Field

variable {K : Type*} [Field K] (x : lam.smallVertices 4 → Kˣ) (f : F)

/-- The elementary edge matrices for `n = 4`, as literal matrices. -/
theorem edgeSnake_four (z : Kˣ) :
    edgeSnake (n := 4) 1 z = Matrix.diagonal ![(z : K) ^ 3, (z : K)⁻¹, (z : K)⁻¹, (z : K)⁻¹] ∧
    edgeSnake (n := 4) 2 z =
      Matrix.diagonal ![(z : K) ^ 2, (z : K) ^ 2, ((z : K) ^ 2)⁻¹, ((z : K) ^ 2)⁻¹] ∧
    edgeSnake (n := 4) 3 z = Matrix.diagonal ![(z : K), (z : K), (z : K), ((z : K) ^ 3)⁻¹] := by
  have hz := z.ne_zero
  refine ⟨?_, ?_, ?_⟩ <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [edgeSnake, Units.val_pow_eq_pow_val] <;> field_simp

/-- The left elementary matrices for `n = 4`, as literal matrices. -/
theorem leftSnake_four (z : Kˣ) :
    leftSnake (n := 4) 0 z = (!![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix _ _ K) ∧
    leftSnake (n := 4) 1 z =
      !![(z : K) ^ 3, 0, 0, 0; 0, (z : K)⁻¹, (z : K)⁻¹, 0; 0, 0, (z : K)⁻¹, 0;
        0, 0, 0, (z : K)⁻¹] ∧
    leftSnake (n := 4) 2 z =
      !![(z : K) ^ 2, 0, 0, 0; 0, (z : K) ^ 2, 0, 0; 0, 0, ((z : K) ^ 2)⁻¹, ((z : K) ^ 2)⁻¹;
        0, 0, 0, ((z : K) ^ 2)⁻¹] := by
  have hz := z.ne_zero
  refine ⟨?_, ?_, ?_⟩ <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [leftSnake, Units.val_pow_eq_pow_val] <;> field_simp

/-- The right elementary matrices for `n = 4`, as literal matrices. -/
theorem rightSnake_four (z : Kˣ) :
    rightSnake (n := 4) 0 z = (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1] : Matrix _ _ K) ∧
    rightSnake (n := 4) 1 z =
      !![(z : K), 0, 0, 0; 0, (z : K), 0, 0; 0, (z : K), (z : K), 0; 0, 0, 0, ((z : K) ^ 3)⁻¹] ∧
    rightSnake (n := 4) 2 z =
      !![(z : K) ^ 2, 0, 0, 0; (z : K) ^ 2, (z : K) ^ 2, 0, 0; 0, 0, ((z : K) ^ 2)⁻¹, 0;
        0, 0, 0, ((z : K) ^ 2)⁻¹] := by
  have hz := z.ne_zero
  refine ⟨?_, ?_, ?_⟩ <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [rightSnake, Units.val_pow_eq_pow_val] <;> field_simp

/-- An off-diagonal entry for a left turn entered through the side `1`, `n = 4`: it fixes the
order of the elementary matrices and which coordinate sits at the vertex of the turn. -/
theorem monodromy_four_left_entry :
    let z₁ : K := x (lam.smallVertex f (vertexOf 0 1 3))
    let z₂ : K := x (lam.smallVertex f (vertexOf 0 2 2))
    let z₃ : K := x (lam.smallVertex f (vertexOf 0 3 1))
    let u : K := x (lam.smallVertex f (vertexOf 1 1 2))
    let v : K := x (lam.smallVertex f (vertexOf 1 2 1))
    let w : K := x (lam.smallVertex f (vertexOf 2 1 1))
    lam.monodromy 4 x [(f, 1, some true, 0)] 0 1 =
      z₁ ^ 3 * z₂ ^ 2 * z₃ *
        (u⁻¹ * v ^ 2 * w⁻¹ + u ^ 3 * v ^ 2 * w⁻¹ + u ^ 3 * v ^ 2 * w ^ 3) := by
  intro z₁ z₂ z₃ u v w
  have h3 : List.range 3 = [0, 1, 2] := rfl
  have h2 : List.range 2 = [0, 1] := rfl
  have h1 : List.range 1 = [0] := rfl
  have e1 : lam.coordinateAt x f (fun k => if k = 1 then 1 else if k = 2 then 3 else 0) =
      x (lam.smallVertex f (vertexOf 0 1 3)) := coordinateAt_eq lam x f _ (by decide)
  have e2 : lam.coordinateAt x f (fun k => if k = 1 then 2 else if k = 2 then 2 else 0) =
      x (lam.smallVertex f (vertexOf 0 2 2)) := coordinateAt_eq lam x f _ (by decide)
  have e3 : lam.coordinateAt x f (fun k => if k = 1 then 3 else if k = 2 then 1 else 0) =
      x (lam.smallVertex f (vertexOf 0 3 1)) := coordinateAt_eq lam x f _ (by decide)
  have t1 : lam.coordinateAt x f (fun k => if k = 0 then 1 else if k = 1 then 1 else 2) =
      x (lam.smallVertex f (vertexOf 1 1 2)) := coordinateAt_eq lam x f _ (by decide)
  have t2 : lam.coordinateAt x f (fun k => if k = 0 then 1 else if k = 1 then 2 else 1) =
      x (lam.smallVertex f (vertexOf 1 2 1)) := coordinateAt_eq lam x f _ (by decide)
  have t3 : lam.coordinateAt x f (fun k => if k = 0 then 2 else if k = 1 then 1 else 1) =
      x (lam.smallVertex f (vertexOf 2 1 1)) := coordinateAt_eq lam x f _ (by decide)
  simp only [monodromy, passageMatrix, Option.elim_some, mul_zero, zpow_zero, Units.val_one,
    one_smul, crossingMatrix, turnMatrix, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, show (4 : ℕ) - 1 = 3 from rfl, h3, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, h2, h1, Nat.reduceAdd, Nat.reduceSub,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, cond_true,
    e1, e2, e3, t1, t2, t3, (edgeSnake_four _).1, (edgeSnake_four _).2.1,
    (edgeSnake_four _).2.2, (leftSnake_four _).1, (leftSnake_four _).2.1,
    (leftSnake_four _).2.2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul]
  simp [z₁, z₂, z₃, u, v, w]
  ring

/-- An off-diagonal entry for a right turn entered through the side `1`, `n = 4`. -/
theorem monodromy_four_right_entry :
    let z₁ : K := x (lam.smallVertex f (vertexOf 0 1 3))
    let z₂ : K := x (lam.smallVertex f (vertexOf 0 2 2))
    let z₃ : K := x (lam.smallVertex f (vertexOf 0 3 1))
    let u : K := x (lam.smallVertex f (vertexOf 1 1 2))
    let v : K := x (lam.smallVertex f (vertexOf 1 2 1))
    let w : K := x (lam.smallVertex f (vertexOf 2 1 1))
    lam.monodromy 4 x [(f, 1, some false, 0)] 3 2 =
      z₁⁻¹ * (z₂ ^ 2)⁻¹ * (z₃ ^ 3)⁻¹ *
        (v * (u ^ 2)⁻¹ * w + (v ^ 3)⁻¹ * (u ^ 2)⁻¹ * w + (v ^ 3)⁻¹ * (u ^ 2)⁻¹ * (w ^ 3)⁻¹) := by
  intro z₁ z₂ z₃ u v w
  have h3 : List.range 3 = [0, 1, 2] := rfl
  have h2 : List.range 2 = [0, 1] := rfl
  have h1 : List.range 1 = [0] := rfl
  have e1 : lam.coordinateAt x f (fun k => if k = 1 then 1 else if k = 2 then 3 else 0) =
      x (lam.smallVertex f (vertexOf 0 1 3)) := coordinateAt_eq lam x f _ (by decide)
  have e2 : lam.coordinateAt x f (fun k => if k = 1 then 2 else if k = 2 then 2 else 0) =
      x (lam.smallVertex f (vertexOf 0 2 2)) := coordinateAt_eq lam x f _ (by decide)
  have e3 : lam.coordinateAt x f (fun k => if k = 1 then 3 else if k = 2 then 1 else 0) =
      x (lam.smallVertex f (vertexOf 0 3 1)) := coordinateAt_eq lam x f _ (by decide)
  have t1 : lam.coordinateAt x f (fun k => if k = 0 then 1 else if k = 2 then 1 else 2) =
      x (lam.smallVertex f (vertexOf 1 2 1)) := coordinateAt_eq lam x f _ (by decide)
  have t2 : lam.coordinateAt x f (fun k => if k = 0 then 1 else if k = 2 then 2 else 1) =
      x (lam.smallVertex f (vertexOf 1 1 2)) := coordinateAt_eq lam x f _ (by decide)
  have t3 : lam.coordinateAt x f (fun k => if k = 0 then 2 else if k = 2 then 1 else 1) =
      x (lam.smallVertex f (vertexOf 2 1 1)) := coordinateAt_eq lam x f _ (by decide)
  simp only [monodromy, passageMatrix, Option.elim_some, mul_zero, zpow_zero, Units.val_one,
    one_smul, crossingMatrix, turnMatrix, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, show (4 : ℕ) - 1 = 3 from rfl, h3, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, h2, h1, Nat.reduceAdd, Nat.reduceSub,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, cond_false,
    e1, e2, e3, t1, t2, t3, (edgeSnake_four _).1, (edgeSnake_four _).2.1,
    (edgeSnake_four _).2.2, (rightSnake_four _).1, (rightSnake_four _).2.1,
    (rightSnake_four _).2.2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul]
  simp [z₁, z₂, z₃, u, v, w]
  ring

end Field

/-! ### Checks by computation -/

/-- The unit `3` of `ZMod 7`, of order `6`. -/
abbrev three : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

/-- The exits of the two turns. -/
theorem exitSide_values :
    exitSide 0 true = 2 ∧ exitSide 0 false = 1 ∧ exitSide 2 true = 1 ∧ exitSide 2 false = 0 := by
  decide

/-- The elementary matrices at the root `3` modulo `7`, entry by entry. -/
theorem snake_values :
    edgeSnake (n := 4) 1 three = !![6, 0, 0, 0; 0, 5, 0, 0; 0, 0, 5, 0; 0, 0, 0, 5] ∧
    leftSnake (n := 4) 1 three = !![6, 0, 0, 0; 0, 5, 5, 0; 0, 0, 5, 0; 0, 0, 0, 5] ∧
    rightSnake (n := 4) 1 three = !![3, 0, 0, 0; 0, 3, 0, 0; 0, 3, 3, 0; 0, 0, 0, 6] := by
  decide

/-! ### Tight curves -/

open Set

/-- The labelling of a triangle rolled up into a cone: the sides `0` and `2` are glued, the side
`1` stays on the boundary. -/
def coneSide : Unit → Fin 3 → Fin 2 := fun _ => ![0, 1, 0]

/-- The cone, triangulated by its one face. -/
def cone : IdealTriangulation (IdealRealization coneSide) Unit (Fin 2) :=
  ofSide coneSide (by decide) (by unfold SideLeTwo; decide)

/-- The monodromy of one step of the cone at the root `3` modulo `7`, entry by entry. -/
theorem monodromy_cone_values :
    cone.monodromy 4 (fun _ => three) [((), 0, some true, 0)] =
      !![2, 0, 0, 2; 0, 2, 6, 4; 0, 0, 1, 1; 0, 0, 0, 2] ∧
    cone.monodromy 4 (fun _ => three) [((), 0, some false, 0)] =
      !![4, 0, 0, 0; 1, 1, 0, 0; 2, 6, 4, 0; 4, 0, 0, 4] := by
  decide +kernel

/-- The monodromy of one U-turn step of the cone at the root `3` modulo `7`, clockwise without
kink and with one full turn more. -/
theorem monodromy_cone_uTurn_values :
    cone.monodromy 4 (fun _ => three) [((), 0, none, 0)] =
      !![0, 0, 0, 6; 0, 0, 2, 0; 0, 3, 0, 0; 1, 0, 0, 0] ∧
    cone.monodromy 4 (fun _ => three) [((), 0, none, 1)] =
      !![0, 0, 0, 1; 0, 0, 5, 0; 0, 4, 0, 0; 6, 0, 0, 0] := by
  decide +kernel

/-- The point with the coordinates `1/2, (1 - s)/2, s/2`: these run from the middle of the side
`0` to the middle of the side `2` around the vertex `0`. -/
def arcPoint (s : Icc (0 : ℝ) 1) : idealTriangle :=
  ⟨![1 / 2, (1 - s) / 2, s / 2], by
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_⟩
    · have := s.2.1
      have := s.2.2
      fin_cases k <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
      ring
    · have := s.2.1
      have := s.2.2
      fin_cases k <;> simp <;> intro h <;> linarith⟩

/-- The arc around the vertex `0` run through at the speed given by `g`. -/
def arcAlong (g : ℝ → ℝ) (r : ℝ) : idealTriangle :=
  arcPoint (projIcc 0 1 zero_le_one (g r))

theorem continuous_arcAlong {g : ℝ → ℝ} (hg : Continuous g) : Continuous (arcAlong g) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  fin_cases k <;> simp <;> fun_prop

/-- The arc closes up in the cone. -/
theorem cone_arcAlong_eq {g : ℝ → ℝ} (h0 : g 0 = 0) (h1 : g 1 = 1) :
    cone.faceMap () (arcAlong g 0) = cone.faceMap () (arcAlong g 1) := by
  refine cone.faceMap_eq_faceMap_iff.2 (Or.inr ⟨0, 2, by simp, rfl, ?_, ?_, ?_, ?_⟩) <;>
    simp [arcAlong, arcPoint, h0, h1]

/-- The closed curve in the cone along the arc. -/
def coneLoop {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    C(AddCircle (1 : ℝ), IdealRealization coneSide) :=
  ⟨AddCircle.liftIco 1 0 fun r => cone.faceMap () (arcAlong g r),
    AddCircle.liftIco_continuous (by rw [zero_add]; exact cone_arcAlong_eq h0 h1)
      ((cone.continuous_faceMap ()).comp (continuous_arcAlong hg)).continuousOn⟩

/-- The curve is the image of the arc over the period. -/
theorem coneLoop_apply {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) (h1 : g 1 = 1) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    coneLoop hg h0 h1 (r : AddCircle (1 : ℝ)) = cone.faceMap () (arcAlong g r) := by
  show AddCircle.liftIco 1 0 (fun r => cone.faceMap () (arcAlong g r)) (r : AddCircle (1 : ℝ)) = _
  rcases hr.2.lt_or_eq with h | rfl
  · exact AddCircle.liftIco_coe_apply (show r ∈ Ico (0 : ℝ) (0 + 1) from ⟨hr.1, by linarith⟩)
  · rw [AddCircle.coe_period, ← QuotientAddGroup.mk_zero, ← cone_arcAlong_eq h0 h1]
    exact AddCircle.liftIco_coe_apply
      (show (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) from ⟨le_rfl, by norm_num⟩)

/-- A loop of the cone around its puncture: one left turn from the side `0` to the glued side `2`
is tight, with the itinerary of this one step. -/
theorem isTightLoop_coneLoop :
    cone.IsTightLoop (coneLoop continuous_id rfl rfl) [((), 0, true)] := by
  refine ⟨List.cons_ne_nil _ _, fun i => i, fun _ => arcAlong id, by simp, fun i hi => ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  refine ⟨by simp, (continuous_arcAlong continuous_id).continuousOn, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro r hr r' hr' h
    simp only [Nat.cast_zero, zero_add, Nat.cast_one] at hr hr'
    have := congrArg (fun p : idealTriangle => (p : Fin 3 → ℝ) 2) h
    simpa [arcAlong, arcPoint, projIcc_of_mem _ hr, projIcc_of_mem _ hr'] using this
  · intro r hr k
    simp only [Nat.cast_zero, zero_add, Nat.cast_one] at hr
    have h' : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
    have := hr.1
    have := hr.2
    fin_cases k <;> simp [arcAlong, arcPoint, projIcc_of_mem _ h'] <;> linarith
  · simp [arcAlong, arcPoint]
  · simp [arcAlong, arcPoint, exitSide]
  · intro r hr
    simp only [Nat.cast_zero, zero_add, Nat.cast_one] at hr
    exact (coneLoop_apply _ _ _ hr).symm
  · simp [exitSide]

/-- The piece of a tight curve that starts with an arc in a face is this arc: both end where the
curve meets an edge again. -/
theorem piece_eq {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)
    {f g : F} {γ η : ℝ → idealTriangle} {u v w : ℝ} (huv : u < v) (huw : u < w)
    (hγ : ContinuousOn γ (Icc u v)) (hη : ContinuousOn η (Icc u w))
    (hγp : ∀ r ∈ Ioo u v, ∀ k, 0 < (γ r : Fin 3 → ℝ) k)
    (hηp : ∀ r ∈ Ioo u w, ∀ k, 0 < (η r : Fin 3 → ℝ) k)
    (hγv : ∃ k, (γ v : Fin 3 → ℝ) k = 0) (hηw : ∃ k, (η w : Fin 3 → ℝ) k = 0)
    (h : ∀ r ∈ Icc u v ∩ Icc u w, lam.faceMap g (η r) = lam.faceMap f (γ r)) :
    w = v ∧ EqOn η γ (Icc u v) := by
  obtain ⟨k, hk⟩ := hγv
  obtain ⟨k', hk'⟩ := hηw
  obtain rfl : w = v := by
    rcases lt_trichotomy w v with hlt | rfl | hlt
    · have hp := hγp w ⟨huw, hlt⟩
      have e := (lam.eq_of_faceMap_eq_of_pos hp
        (h w ⟨⟨huw.le, hlt.le⟩, right_mem_Icc.2 huw.le⟩).symm).2
      exact absurd (e ▸ hk') (hp k').ne'
    · rfl
    · have hp := hηp v ⟨huv, hlt⟩
      have e := (lam.eq_of_faceMap_eq_of_pos hp
        (h v ⟨right_mem_Icc.2 huv.le, ⟨huv.le, hlt.le⟩⟩)).2
      exact absurd (e ▸ hk) (hp k).ne'
  have he : EqOn η γ (Ioo u w) := fun r hr => (lam.eq_of_faceMap_eq_of_pos (hηp r hr)
    (h r ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hr⟩)).2
  exact ⟨rfl, he.of_subset_closure hη hγ Ioo_subset_Icc_self (by rw [closure_Ioo huv.ne])⟩

/-- The curve determines its itinerary: the loop round the cone has only that of the one left turn
from the side `0` to the side `2`. -/
theorem isTightLoop_coneLoop_iff (l : List (Unit × Fin 3 × Bool)) :
    cone.IsTightLoop (coneLoop continuous_id rfl rfl) l ↔ l = [((), 0, true)] := by
  refine ⟨?_, fun h => h ▸ isTightLoop_coneLoop⟩
  rintro ⟨hl, t, η, hlen, h⟩
  have hl' := List.length_pos_of_ne_nil hl
  have hval : ∀ (k : ℤ) (u : ℝ), u - k ∈ Icc (0 : ℝ) 1 →
      coneLoop continuous_id rfl rfl (u : AddCircle (1 : ℝ)) =
        cone.faceMap () (arcAlong id (u - k)) := fun k u hu => by
    rw [← coneLoop_apply continuous_id rfl rfl hu, AddCircle.coe_sub]
    exact congrArg _ (sub_eq_self.2 ((AddCircle.coe_eq_zero_iff _).2 ⟨k, by simp⟩)).symm
  have hpos : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ k, 0 < (arcAlong id u : Fin 3 → ℝ) k := fun u hu k => by
    have := hu.1
    have := hu.2
    fin_cases k <;> simp [arcAlong, arcPoint, projIcc_of_mem _ (Ioo_subset_Icc_self hu)] <;>
      linarith
  obtain ⟨ht, hc, -, hp, hin, hout, hα, -⟩ := h 0 hl'
  -- the curve is cut at an integer, where it meets the glued sides
  have h0 : t 0 - ⌊t 0⌋ = 0 := by
    by_contra hne
    have hu : t 0 - ⌊t 0⌋ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hne), Int.fract_lt_one _⟩
    have e := (cone.eq_of_faceMap_eq_of_pos (hpos _ hu)
      ((hval _ _ (Ioo_subset_Icc_self hu)).symm.trans (hα _ (left_mem_Icc.2 ht.le)).symm)).2
    exact (hpos _ hu _).ne' (e ▸ hin)
  obtain ⟨h1, he⟩ := piece_eq cone (f := ()) (γ := fun r => arcAlong id (r - ⌊t 0⌋))
    (v := t 0 + 1) (by linarith) ht
    ((continuous_arcAlong continuous_id).comp (by fun_prop)).continuousOn hc
    (fun r hr => hpos _ ⟨by linarith [hr.1], by linarith [hr.2]⟩) hp
    ⟨1, by rw [add_sub_right_comm, h0]; simp [arcAlong, arcPoint]⟩ ⟨_, hout⟩
    fun r hr => (hα r hr.2).trans (hval _ _ ⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩)
  -- so there is one piece only, and it runs from the side `0` to the side `2`
  have hlt : ∀ m, 1 < m → m ≤ l.length → t 1 < t m := fun m hm =>
    Nat.le_induction (fun h2 => (h 1 h2).1)
      (fun k _ ih hle => (ih (by omega)).trans (h k hle).1) m hm
  obtain ⟨⟨⟨⟩, a, left⟩, rfl⟩ := List.length_eq_one_iff.1 (le_antisymm
    (not_lt.1 fun h2 => (hlt _ h2 le_rfl).ne (h1.trans hlen.symm)) hl')
  have hs := he (left_mem_Icc.2 (by linarith))
  have hr := he (right_mem_Icc.2 (by linarith))
  simp only [zero_add, List.getElem_cons_zero, h1] at hin hout
  rw [hs] at hin
  rw [hr] at hout
  simp only [add_sub_right_comm, h0] at hin hout
  fin_cases a <;> cases left <;> simp [arcAlong, arcPoint, exitSide] at hin hout ⊢

open scoped Manifold ContDiff in
/-- Tight curves stand for all closed curves: on a smoothly triangulated surface a generically
immersed curve is contractible or freely homotopic to a generically immersed tight curve, and the
second case excludes the first. -/
theorem generic_tight_alternative {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F]
    {lam : IdealTriangulation S F E} {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {α : C(AddCircle (1 : ℝ), S)} (hα : IsGenericLoop (𝓡∂ 2) α) :
    (α.Nullhomotopic ∨ ∃ β : C(AddCircle (1 : ℝ), S), α.Homotopic β ∧
      IsGenericLoop (𝓡∂ 2) β ∧ ∃ l, lam.IsTightLoop β l) ∧
    ∀ (β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)), α.Homotopic β →
      IsGenericLoop (𝓡∂ 2) β → lam.IsTightLoop β l → ¬ α.Nullhomotopic :=
  ⟨h.nullhomotopic_or_exists_isTightLoop hα, fun _ _ hh hβ hl ⟨c, hc⟩ =>
    h.not_nullhomotopic_of_isTightLoop hβ hl ⟨c, hh.symm.trans hc⟩⟩

open scoped Manifold ContDiff in
/-- The source's curves: a generically immersed curve that meets an edge, crosses the edges
transversally, never returns through the side by which it entered a face and has no kink inside
a face is tight. -/
theorem isTightLoop_of_transverse {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F]
    {lam : IdealTriangulation S F E} {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {α : C(AddCircle (1 : ℝ), S)} (hα : IsGenericLoop (𝓡∂ 2) α)
    (htr : lam.IsEdgeTransverse fun s : ℝ => α (s : AddCircle (1 : ℝ)))
    (hm : ∃ (s : ℝ) (e : E), α (s : AddCircle (1 : ℝ)) ∈ lam.edgeSet e)
    (hret : lam.HasNoReturn fun s : ℝ => α (s : AddCircle (1 : ℝ)))
    (hkink : ∀ u v : ℝ, u < v → v < u + 1 →
      (∀ s ∈ Set.Ioo u v, ∀ e, α (s : AddCircle (1 : ℝ)) ∉ lam.edgeSet e) →
        α (u : AddCircle (1 : ℝ)) ≠ α (v : AddCircle (1 : ℝ))) :
    ∃ l, lam.IsTightLoop α l :=
  h.exists_isTightLoop_of_isEdgeTransverse hα.1 htr hm hret hkink

open scoped Manifold ContDiff in
open Skein.SnakePaths in
/-- Tight curves are in minimal position: freely homotopic ones cross the edges equally often. -/
theorem isTightLoop_length_eq {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F]
    {lam : IdealTriangulation S F E} {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {β β' : C(AddCircle (1 : ℝ), S)}
    (hβ : IsGenericLoop (𝓡∂ 2) β) (hβ' : IsGenericLoop (𝓡∂ 2) β')
    {l l' : List (F × Fin 3 × Bool)} (hl : lam.IsTightLoop β l) (hl' : lam.IsTightLoop β' l')
    (hh : β.Homotopic β') : l.length = l'.length := by
  classical
  have hM : IsPairing lam.IsMate := ⟨IsMate.symm, fun hh => hh.1, IsMate.unique⟩
  obtain ⟨lab, hlab, hwords⟩ := lam.exists_isSideLabel_crossingWord
  obtain ⟨L, t, f, a, b, y, hlift, -, hsteps, hchain, -, hentry, -, -⟩ :=
    h.exists_tightRoute hβ hl (n := 1) (fun _ => (1 : ℤˣ)) (fun _ _ => 1) fun v => by simp
  obtain ⟨L', t', f', a', b', y', hlift', -, hsteps', hchain', -, hentry', -, -⟩ :=
    h.exists_tightRoute hβ' hl' (n := 1) (fun _ => (1 : ℤˣ)) (fun _ _ => 1) fun v => by simp
  have hne : ∀ {L : List (PlacedStep F)} {l : List (F × Fin 3 × Bool)},
      L.map Prod.fst = l.map (fun s => (s.1, s.2.1, exitSide s.2.1 s.2.2)) →
        ∀ s ∈ L, s.1.2.1 ≠ s.1.2.2 := fun {L l} hL s hs => by
    obtain ⟨⟨g, c, left⟩, -, hgc⟩ := List.mem_map.1 (hL ▸ List.mem_map_of_mem (f := Prod.fst) hs)
    rw [← hgc]
    exact (by decide : ∀ (c : Fin 3) (left : Bool), c ≠ exitSide c left) c left
  have hconj := (hwords hlift).1 hlift' (AddCircle.loopHomotopic_of_homotopic hh)
  rw [← hentry, ← hentry'] at hconj
  obtain ⟨k, hk⟩ := (isCyclicallyReduced_entryWord hM hlab L hchain (hne
    hsteps)).isRotated_of_isConj
    (isCyclicallyReduced_entryWord hM hlab L' hchain' (hne hsteps')) hconj
  have hlen := congrArg List.length hk
  have h1 := congrArg List.length hsteps
  have h2 := congrArg List.length hsteps'
  simp [entryWord] at hlen h1 h2
  omega

open scoped Manifold ContDiff in
open Skein.SnakePaths in
/-- **The trace is a function of the curve**: tight curves that are freely homotopic have, on every
assignment of roots, monodromies with the same trace up to the signs of their double points, so
for odd `n` the same trace. -/
theorem trace_monodromy_of_homotopic {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F]
    {lam : IdealTriangulation S F E} {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {β β' : C(AddCircle (1 : ℝ), S)}
    (hβ : IsGenericLoop (𝓡∂ 2) β) (hβ' : IsGenericLoop (𝓡∂ 2) β')
    {l l' : List (F × Fin 3 × Bool)} (hl : lam.IsTightLoop β l) (hl' : lam.IsTightLoop β' l')
    (hh : β.Homotopic β') {A : Type*} [CommRing A] {n : ℕ} (x : lam.smallVertices n → Aˣ) :
    (((doublePointSign n β : ℤˣ) : ℤ) : A) *
        (lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace =
      (((doublePointSign n β' : ℤˣ) : ℤ) : A) *
        (lam.monodromy n x (l'.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace := by
  classical
  have hsurj : ∀ v : lam.smallVertices n,
      ∃ p : F × SmallVertex n, lam.smallVertex p.1 p.2 = v := fun v => by
    obtain ⟨⟨f, b⟩, hb⟩ := v.2
    exact ⟨(f, b), Subtype.ext hb⟩
  choose p hp using hsurj
  let yF : F → SmallVertex n → Aˣ := fun f b =>
    if p (lam.smallVertex f b) = (f, b) then x (lam.smallVertex f b) else 1
  have hy : ∀ v, x v = ∏ q ∈ Finset.univ.filter (fun q : F × SmallVertex n =>
      lam.smallVertex q.1 q.2 = v), yF q.1 q.2 := fun v => by
    rw [Finset.prod_eq_single (p v)]
    · simp [yF, hp]
    · intro q hq hqp
      obtain rfl := (Finset.mem_filter.1 hq).2
      exact if_neg fun e => hqp e.symm
    · simp [hp]
  have hM : IsPairing lam.IsMate := ⟨IsMate.symm, fun hh => hh.1, IsMate.unique⟩
  obtain ⟨lab, hlab, hwords⟩ := lam.exists_isSideLabel_crossingWord
  obtain ⟨L, t, f, a, b, y, hlift, -, hsteps, hchain, hnd, hentry, -, hv⟩ :=
    h.exists_tightRoute hβ hl x yF hy
  obtain ⟨L', t', f', a', b', y', hlift', -, hsteps', hchain', hnd', hentry', -, hv'⟩ :=
    h.exists_tightRoute hβ' hl' x yF hy
  have hL : L ≠ [] := fun e => hl.1 (List.map_eq_nil_iff.1 (e ▸ hsteps).symm)
  have hL' : L' ≠ [] := fun e => hl'.1 (List.map_eq_nil_iff.1 (e ▸ hsteps').symm)
  have hne : ∀ s ∈ L', s.1.2.1 ≠ s.1.2.2 := fun s hs => by
    obtain ⟨⟨g, c, left⟩, -, hgc⟩ :=
      List.mem_map.1 (hsteps' ▸ List.mem_map_of_mem (f := Prod.fst) hs)
    rw [← hgc]
    exact (by decide : ∀ (c : Fin 3) (left : Bool), c ≠ exitSide c left) c left
  have hv₂ := routeValue_eq_of_isConj yF hM hlab hL hchain hnd hL' hchain' hnd' hne (by
    rw [hentry, hentry']
    exact (hwords hlift).1 hlift' (AddCircle.loopHomotopic_of_homotopic hh))
  rw [hv, hv'] at hv₂
  simpa [doublePointSign, doublePoints] using hv₂

/-- **The monodromy is that of a local system**: for all roots the surface carries one `SLₙ` local
system, given by its transport `τ` along paths, whose holonomy round any closed curve is conjugate
to the monodromy along any tight curve homotopic to it, for even `n` up to sign. -/
theorem exists_pathTransport_monodromy [Fintype F] (x : lam.smallVertices n → Aˣ) :
    ∃ τ : PathTransport S (Matrix.SpecialLinearGroup (Fin n) A),
      ∀ (α β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)), α.Homotopic β →
        lam.IsTightLoop β l →
        ∃ (g : Matrix.SpecialLinearGroup (Fin n) A) (ε : ℤˣ), (Odd n → ε = 1) ∧
          lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0)) =
            ((ε : ℤ) : A) • ((g * τ.toFun ((Path.segment (0 : ℝ) 1).map
              (α.continuous.comp (AddCircle.continuous_mk' 1))) * g⁻¹ :
                Matrix.SpecialLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A) :=
  lam.exists_pathTransport_monodromy x

open FockGoncharov in
open scoped MatrixGroups in
/-- **The monodromy is that of the framed local system with the given coordinates**: if the framed
local system `L` has the Fock–Goncharov coordinates `X` and `x ^ n` is the inverse of `X` at every
small vertex, as `X` is read counterclockwise, then the monodromy along any tight closed curve is
invertible, and its class in `PGLₙ` is conjugate to the holonomy of `L` round every curve homotopic
to it, the inverse of a transport as transports compose from right to left. -/
theorem exists_monodromy_isConj_transport {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    {M : Type*} [TopologicalSpace M] [T2Space M] {P : Finset M}
    {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}
    {L : FramedLocalSystem K m P} {X : ChartIndex F E m → K} (hL : HasCoordinates T σ L X)
    {x : T.smallVertices m → Kˣ}
    (hface : ∀ f a (b : SmallVertex m), (∀ i, (b.1 i : ℕ) = a.1 i) →
      (x (T.smallVertex f b) : K) ^ m * X (.inl (f, a)) = 1)
    (hedge : ∀ e (a : Finset.Ioo 0 m) (b : SmallVertex m), (b.1 (σ e).2 : ℕ) = a →
      (b.1 ((σ e).2 + 2) : ℕ) = 0 → (x (T.smallVertex (σ e).1 b) : K) ^ m * X (.inr (e, a)) = 1)
    {α β : C(AddCircle (1 : ℝ), ↥((P : Set M)ᶜ))} (hαβ : α.Homotopic β)
    {l : List (F × Fin 3 × Bool)} (hβ : T.IsTightLoop β l) (p : Path (α 0) (α 0))
    (hp : ∀ t : unitInterval, p t = α ((t : ℝ) : AddCircle (1 : ℝ))) :
    ∃ u : GL (Fin m) K, (u : Matrix (Fin m) (Fin m) K) =
        T.monodromy m x (l.map fun s => (s.1, s.2.1, some s.2.2, 0)) ∧
      IsConj (transport L.localSystem p)⁻¹ (Matrix.ProjGenLinGroup.mk u) :=
  FockGoncharov.exists_monodromy_isConj_transport hm hL ⟨hface, hedge⟩ hαβ hβ p hp

/-- The wrong turn is not the itinerary of any tight curve of the cone: the side `1` by which a
right turn would leave is glued to nothing. -/
theorem not_isTightLoop_right (α : C(AddCircle (1 : ℝ), IdealRealization coneSide)) :
    ¬ cone.IsTightLoop α [((), 0, false)] := by
  rintro ⟨-, t, η, -, h⟩
  have hs := (h 0 Nat.one_pos).2.2.2.2.2.2.2.1
  exact absurd hs (by simp [exitSide, cone, ofSide, coneSide])

/-- There is no tight curve in a surface without glued sides. -/
theorem not_isTightLoop_of_injective {S : Type*} [TopologicalSpace S] {F E : Type*}
    (lam : IdealTriangulation S F E)
    (hinj : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (α : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)) : ¬ lam.IsTightLoop α l := by
  rintro ⟨hl, t, η, -, h⟩
  obtain ⟨-, -, -, -, -, -, -, hs, hne⟩ := h 0 (List.length_pos_of_ne_nil hl)
  exact hne (hinj hs)

/-- A curve that passes twice through an interior point of a face is not tight with an itinerary
of one step: a piece has no kinks. -/
theorem not_isTightLoop_single {S : Type*} [TopologicalSpace S] {F E : Type*}
    (lam : IdealTriangulation S F E) (α : C(AddCircle (1 : ℝ), S)) (s : F × Fin 3 × Bool)
    {f : F} {p : idealTriangle} (hp : ∀ k, 0 < (p : Fin 3 → ℝ) k) {a b : AddCircle (1 : ℝ)}
    (hab : a ≠ b) (ha : α a = lam.faceMap f p) (hb : α b = lam.faceMap f p) :
    ¬ lam.IsTightLoop α [s] := by
  rintro ⟨-, t, η, hlen, h⟩
  obtain ⟨-, -, hinj, -, -, -, hα, -, -⟩ := h 0 Nat.one_pos
  have key : ∀ c : AddCircle (1 : ℝ), α c = lam.faceMap f p →
      ∃ r ∈ Icc (t 0) (t 1), (r : AddCircle (1 : ℝ)) = c ∧ η 0 r = p := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ : c ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico (t 0) (t 0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]; exact mem_univ c
    have hr' : r ∈ Icc (t 0) (t 1) :=
      ⟨hr.1, by simp only [List.length_singleton] at hlen; linarith [hr.2]⟩
    refine ⟨r, hr', rfl, ?_⟩
    exact ((lam.eq_of_faceMap_eq_of_pos hp (hc.symm.trans (hα r hr').symm)).2).symm
  obtain ⟨r, hr, rfl, hrp⟩ := key a ha
  obtain ⟨r', hr', rfl, hrp'⟩ := key b hb
  exact hab (congrArg _ (hinj hr hr' (hrp.trans hrp'.symm)))

/-- The arc run forwards, back and forwards again gives a loop of the cone that is not tight. -/
theorem not_isTightLoop_wiggle :
    ¬ cone.IsTightLoop (coneLoop (g := fun r : ℝ => r + 8 / 3 * r * (1 - r) * (1 - 2 * r))
      (by fun_prop) (by norm_num) (by norm_num)) [((), 0, true)] := by
  refine not_isTightLoop_single (f := ()) (p := arcPoint ⟨1 / 2, by norm_num, by norm_num⟩)
    cone _ _ (fun k => by fin_cases k <;> norm_num [arcPoint])
    (a := ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) (b := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) ?_ ?_ ?_
  · rw [Ne, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  · rw [coneLoop_apply _ _ _ (by norm_num)]
    norm_num [arcAlong, projIcc_of_mem]
  · rw [coneLoop_apply _ _ _ (by norm_num)]
    norm_num [arcAlong, projIcc_of_mem]

/-- A constant curve at an interior point is not tight with one step. -/
theorem not_isTightLoop_const (s : Unit × Fin 3 × Bool) :
    ¬ cone.IsTightLoop (ContinuousMap.const _ (cone.faceMap () (arcPoint ⟨1 / 2, by norm_num,
      by norm_num⟩))) [s] :=
  not_isTightLoop_single cone _ _ (fun k => by fin_cases k <;> norm_num [arcPoint])
    (a := ((0 : ℝ) : AddCircle (1 : ℝ))) (b := ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
    (by rw [Ne, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by norm_num) (by norm_num)]
        norm_num) rfl rfl

/-- A curve that turns round inside the face and comes back out through the side by which it
entered is not tight with any one step. -/
theorem not_isTightLoop_uTurn (s : Unit × Fin 3 × Bool) {α : C(AddCircle (1 : ℝ), IdealRealization
    coneSide)}
    (hα : ∀ r ∈ Icc (0 : ℝ) 1,
      α (r : AddCircle (1 : ℝ)) = cone.faceMap () (arcAlong (fun r => r * (1 - r)) r)) :
    ¬ cone.IsTightLoop α [s] := by
  refine not_isTightLoop_single (f := ()) (p := arcPoint ⟨3 / 16, by norm_num, by norm_num⟩)
    cone _ _ (fun k => by fin_cases k <;> norm_num [arcPoint])
    (a := ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) (b := ((3 / 4 : ℝ) : AddCircle (1 : ℝ))) ?_ ?_ ?_
  · rw [Ne, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  · rw [hα _ (by norm_num)]
    norm_num [arcAlong, projIcc_of_mem]
  · rw [hα _ (by norm_num)]
    norm_num [arcAlong, projIcc_of_mem]

/-- The U-turn in the cone. -/
def uTurnLoop : C(AddCircle (1 : ℝ), IdealRealization coneSide) :=
  ⟨AddCircle.liftIco 1 0 fun r => cone.faceMap () (arcAlong (fun r => r * (1 - r)) r),
    AddCircle.liftIco_continuous (by norm_num [arcAlong])
      ((cone.continuous_faceMap ()).comp (continuous_arcAlong (by fun_prop))).continuousOn⟩

/-- It is a closed curve that is not tight. -/
theorem not_isTightLoop_uTurnLoop (s : Unit × Fin 3 × Bool) :
    ¬ cone.IsTightLoop uTurnLoop [s] := by
  refine not_isTightLoop_uTurn s fun r hr => ?_
  show AddCircle.liftIco 1 0 (fun r => cone.faceMap () (arcAlong (fun r => r * (1 - r)) r))
    (r : AddCircle (1 : ℝ)) = _
  rcases hr.2.lt_or_eq with h | rfl
  · exact AddCircle.liftIco_coe_apply (show r ∈ Ico (0 : ℝ) (0 + 1) from ⟨hr.1, by linarith⟩)
  · rw [AddCircle.coe_period, ← QuotientAddGroup.mk_zero]
    refine (AddCircle.liftIco_coe_apply
      (show (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) from ⟨le_rfl, by norm_num⟩)).trans ?_
    norm_num [arcAlong]

/-- The point of a curve across the triangle from the middle of the side `0` to the middle of the
side `2` that touches the side `1` at its middle, at the parameter `1/2`. -/
def scrapePoint (s : Icc (0 : ℝ) 1) : idealTriangle :=
  ⟨![2 * (s - 1 / 2) ^ 2, (1 - 2 * (s - 1 / 2) ^ 2) * (1 - s),
      (1 - 2 * (s - 1 / 2) ^ 2) * s], by
    have h0 := s.2.1
    have h1 := s.2.2
    have ha : 0 ≤ 1 - 2 * ((s : ℝ) - 1 / 2) ^ 2 := by nlinarith
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_⟩
    · fin_cases k <;> simp <;> first
        | positivity
        | exact mul_nonneg (by simpa using ha) (by linarith)
    · simp [Fin.sum_univ_three]
      ring
    · fin_cases k <;> simp <;> intro h <;> nlinarith⟩

/-- The curve through these points. -/
def scrapeAlong (r : ℝ) : idealTriangle := scrapePoint (projIcc 0 1 zero_le_one r)

theorem continuous_scrapeAlong : Continuous scrapeAlong := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  fin_cases k <;> simp <;> fun_prop

theorem cone_scrapeAlong_eq :
    cone.faceMap () (scrapeAlong 0) = cone.faceMap () (scrapeAlong 1) := by
  refine cone.faceMap_eq_faceMap_iff.2 (Or.inr ⟨0, 2, by simp, rfl, ?_, ?_, ?_, ?_⟩) <;>
    simp [scrapeAlong, scrapePoint] <;> norm_num

/-- The closed curve in the cone that touches the boundary side on its way. -/
def scrapeLoop : C(AddCircle (1 : ℝ), IdealRealization coneSide) :=
  ⟨AddCircle.liftIco 1 0 fun r => cone.faceMap () (scrapeAlong r),
    AddCircle.liftIco_continuous (by rw [zero_add]; exact cone_scrapeAlong_eq)
      ((cone.continuous_faceMap ()).comp continuous_scrapeAlong).continuousOn⟩

theorem scrapeAlong_half :
    (scrapeAlong (1 / 2) : Fin 3 → ℝ) = ![0, 1 / 2, 1 / 2] := by
  rw [scrapeAlong, projIcc_of_mem _ (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)]
  simp [scrapePoint]
  norm_num

/-- A curve that touches another side inside its piece is not tight: the pieces run inside the
triangle except for their ends. -/
theorem not_isTightLoop_scrapeLoop : ¬ cone.IsTightLoop scrapeLoop [((), 0, true)] := by
  rintro ⟨-, t, η, hlen, h⟩
  obtain ⟨-, -, -, hpos, hin, -, hα, -, -⟩ := h 0 Nat.one_pos
  simp only [List.length_singleton] at hlen
  obtain ⟨r, hr, hrc⟩ : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∈
      ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico (t 0) (t 0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq]; exact mem_univ _
  have he : cone.faceMap () (η 0 r) = cone.faceMap () (scrapeAlong (1 / 2)) := by
    refine (hα r ⟨hr.1, by linarith [hr.2]⟩).trans ?_
    rw [hrc]
    show AddCircle.liftIco 1 0 (fun r => cone.faceMap () (scrapeAlong r)) _ = _
    exact AddCircle.liftIco_coe_apply
      (show (1 / 2 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) from ⟨by norm_num, by norm_num⟩)
  rcases hr.1.eq_or_lt with rfl | hlt
  · rcases cone.faceMap_eq_faceMap_iff.1 he with ⟨-, e⟩ | ⟨i, j, hne, hij, h1, h2, -⟩
    · rw [show η 0 (t 0) = scrapeAlong (1 / 2) from e, scrapeAlong_half] at hin
      simp at hin
    · simp only [scrapeAlong_half] at h2
      fin_cases i <;> fin_cases j <;> simp [cone, ofSide, coneSide] at hne hij h1 h2 ⊢
  · have h0 := hpos r ⟨hlt, by linarith [hr.2]⟩ 0
    rw [(cone.eq_of_faceMap_eq_of_pos (hpos r ⟨hlt, by linarith [hr.2]⟩) he).2,
      scrapeAlong_half] at h0
    simp at h0

/-- The loop of the cone does not have the itinerary of its reverse: a piece starts on the side
by which the step enters. -/
theorem not_isTightLoop_backwards :
    ¬ cone.IsTightLoop (coneLoop continuous_id rfl rfl) [((), 2, false)] := by
  simp [isTightLoop_coneLoop_iff]

open Real in
/-- The point of a closed curve in the triangle that runs from one point of the side `0` to another
and back again. -/
def bouncePoint (r : ℝ) : idealTriangle :=
  ⟨![1 / 2 + cos (2 * π * r) / 4 - sin (2 * π * r) ^ 2 / 8,
      1 / 2 - cos (2 * π * r) / 4 - sin (2 * π * r) ^ 2 / 8, sin (2 * π * r) ^ 2 / 4], by
    have h1 := neg_one_le_cos (2 * π * r)
    have h2 := cos_le_one (2 * π * r)
    have h3 := sin_sq_le_one (2 * π * r)
    have h4 := sq_nonneg (sin (2 * π * r))
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_⟩
    · fin_cases k <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
      ring
    · fin_cases k <;> simp <;> intro h <;> linarith⟩

open Real in
theorem continuous_bouncePoint : Continuous bouncePoint := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  fin_cases k <;> simp <;> fun_prop

open Real in
theorem periodic_bouncePoint : Function.Periodic bouncePoint 1 := fun r => by
  refine Subtype.ext ?_
  simp only [bouncePoint, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

/-- The closed curve in the cone that runs from the side `0` back to the side `0`, twice. -/
def bounceLoop : C(AddCircle (1 : ℝ), IdealRealization coneSide) :=
  ⟨(periodic_bouncePoint.comp (cone.faceMap ())).lift,
    continuous_quot_lift _ ((cone.continuous_faceMap ()).comp continuous_bouncePoint)⟩

open Real in
theorem bouncePoint_pos {r : ℝ} (h : sin (2 * π * r) ≠ 0) (k : Fin 3) :
    0 < (bouncePoint r : Fin 3 → ℝ) k := by
  have h1 := neg_one_le_cos (2 * π * r)
  have h2 := cos_le_one (2 * π * r)
  have h3 := sin_sq_le_one (2 * π * r)
  have h4 := sq_pos_of_ne_zero h
  fin_cases k <;> simp [bouncePoint] <;> linarith

open Real in
/-- A curve that runs back to the side by which it entered is not tight: it leaves a face through
another side. -/
theorem not_isTightLoop_bounceLoop (l : List (Unit × Fin 3 × Bool)) :
    ¬ cone.IsTightLoop bounceLoop l := by
  rintro ⟨hl, t, η, -, h⟩
  obtain ⟨ht, hc, -, hp, hin, hout, hα, -⟩ := h 0 (List.length_pos_of_ne_nil hl)
  have hval : ∀ r : ℝ, bounceLoop (r : AddCircle (1 : ℝ)) = cone.faceMap () (bouncePoint r) :=
    (periodic_bouncePoint.comp (cone.faceMap ())).lift_coe
  have hs : sin (2 * π * t 0) = 0 := by
    by_contra hne
    have e := (cone.eq_of_faceMap_eq_of_pos (bouncePoint_pos hne) ((hval _).symm.trans
      (hα _ (left_mem_Icc.2 ht.le)).symm)).2
    exact (bouncePoint_pos hne _).ne' (e ▸ hin)
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
  have hk' : (k : ℝ) = 2 * t 0 := mul_right_cancel₀ pi_ne_zero (by linarith)
  have hs' : sin (2 * π * (t 0 + 1 / 2)) = 0 := by
    rw [show 2 * π * (t 0 + 1 / 2) = 2 * π * t 0 + π by ring, sin_add_pi, hs, neg_zero]
  have hz : ∀ r, sin (2 * π * r) = 0 → ∀ i, (bouncePoint r : Fin 3 → ℝ) i = 0 → i = 2 := by
    intro r hr i hi
    have h1 := neg_one_le_cos (2 * π * r)
    have h2 := cos_le_one (2 * π * r)
    fin_cases i <;> simp [bouncePoint, hr] at hi ⊢ <;> linarith
  obtain ⟨h1, he⟩ := piece_eq cone (f := ()) (γ := bouncePoint) (v := t 0 + 1 / 2)
    (by linarith) ht continuous_bouncePoint.continuousOn hc
    (fun r hr => bouncePoint_pos fun h0 => by
      obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 h0
      have hm' : (m : ℝ) = 2 * r := mul_right_cancel₀ pi_ne_zero (by linarith)
      have l1 : k < m := by exact_mod_cast (show (k : ℝ) < m by linarith [hr.1])
      have l2 : m < k + 1 := by
        exact_mod_cast (show (m : ℝ) < ((k + 1 : ℤ) : ℝ) by push_cast; linarith [hr.2])
      omega) hp ⟨2, by simp only [bouncePoint, hs']; simp⟩ ⟨_, hout⟩
    fun r hr => (hα r hr.2).trans (hval r)
  rw [he (left_mem_Icc.2 (by linarith))] at hin
  rw [zero_add, h1, he (right_mem_Icc.2 (by linarith))] at hout
  have e1 := hz _ hs _ hin
  have e2 := hz _ hs' _ hout
  generalize (l[0]'(List.length_pos_of_ne_nil hl)).2.1 = a at e1 e2
  generalize (l[0]'(List.length_pos_of_ne_nil hl)).2.2 = left at e2
  revert a left
  decide

/-- The labelling of two triangles glued along two pairs of sides to an annulus with two marked
boundary sides: the side `2` of each is glued to the side `0` of the other. -/
def annulusSide : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 2], ![2, 3, 0]]

/-- The annulus, triangulated by its two faces. -/
def annulus : IdealTriangulation (IdealRealization annulusSide) (Fin 2) (Fin 4) :=
  ofSide annulusSide (by decide) (by unfold SideLeTwo; decide)

/-- The arc in the first face on `[0, 1/2]` and in the second on `[1/2, 1]`. -/
def annulusArcs (r : ℝ) : IdealRealization annulusSide :=
  if r ≤ 1 / 2 then annulus.faceMap 0 (arcAlong (fun r => 2 * r) r)
  else annulus.faceMap 1 (arcAlong (fun r => 2 * r - 1) r)

/-- The arcs join up over the glued sides. -/
theorem annulus_arcs_join :
    annulus.faceMap 0 (arcAlong (fun r => 2 * r) (1 / 2)) =
        annulus.faceMap 1 (arcAlong (fun r => 2 * r - 1) (1 / 2)) ∧
      annulus.faceMap 1 (arcAlong (fun r => 2 * r - 1) 1) =
        annulus.faceMap 0 (arcAlong (fun r => 2 * r) 0) := by
  constructor
  · refine annulus.faceMap_eq_faceMap_iff.2 (Or.inr ⟨2, 0, by simp, rfl, ?_, ?_, ?_, ?_⟩) <;>
      simp [arcAlong, arcPoint]
  · refine annulus.faceMap_eq_faceMap_iff.2 (Or.inr ⟨2, 0, by simp, rfl, ?_, ?_, ?_, ?_⟩) <;>
      simp [arcAlong, arcPoint, show (2 : ℝ) - 1 = 1 by norm_num]

/-- The curve round the annulus through both faces. -/
def annulusLoop : C(AddCircle (1 : ℝ), IdealRealization annulusSide) :=
  ⟨AddCircle.liftIco 1 0 annulusArcs, AddCircle.liftIco_continuous (by
      rw [zero_add, annulusArcs, annulusArcs, if_pos (by norm_num), if_neg (by norm_num)]
      exact annulus_arcs_join.2.symm)
    (Continuous.continuousOn (Continuous.if_le
      ((annulus.continuous_faceMap 0).comp (continuous_arcAlong (by fun_prop)))
      ((annulus.continuous_faceMap 1).comp (continuous_arcAlong (by fun_prop)))
      continuous_id continuous_const fun r hr => by
        obtain rfl : r = 1 / 2 := hr
        exact annulus_arcs_join.1))⟩

/-- Two left turns, one in each face, each leaving through the side glued to the side by which
the next enters, make a tight loop of two different steps. -/
theorem isTightLoop_annulusLoop :
    annulus.IsTightLoop annulusLoop [(0, 0, true), (1, 0, true)] := by
  have happ : ∀ r ∈ Icc (0 : ℝ) 1, annulusLoop (r : AddCircle (1 : ℝ)) = annulusArcs r := by
    intro r hr
    show AddCircle.liftIco 1 0 annulusArcs (r : AddCircle (1 : ℝ)) = _
    rcases hr.2.lt_or_eq with h | rfl
    · exact AddCircle.liftIco_coe_apply (show r ∈ Ico (0 : ℝ) (0 + 1) from ⟨hr.1, by linarith⟩)
    · rw [AddCircle.coe_period, ← QuotientAddGroup.mk_zero]
      refine (AddCircle.liftIco_coe_apply
        (show (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) from ⟨le_rfl, by norm_num⟩)).trans ?_
      rw [annulusArcs, annulusArcs, if_pos (by norm_num), if_neg (by norm_num)]
      exact annulus_arcs_join.2.symm
  refine ⟨List.cons_ne_nil _ _, fun i => (i : ℝ) / 2,
    fun i => arcAlong fun r => 2 * r - (i : ℝ), by norm_num, fun i hi => ?_⟩
  have hlt : i < 2 := by simpa using hi
  have hI : ∀ r ∈ Icc ((i : ℝ) / 2) (((i + 1 : ℕ) : ℝ) / 2), 2 * r - (i : ℝ) ∈ Icc (0 : ℝ) 1 :=
    fun r hr => by
      have := hr.1
      have h2 := hr.2
      push_cast at h2
      constructor <;> linarith
  refine ⟨by push_cast; linarith, (continuous_arcAlong (by fun_prop)).continuousOn, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro r hr r' hr' h
    have := congrArg (fun p : idealTriangle => (p : Fin 3 → ℝ) 2) h
    simp [arcAlong, arcPoint, projIcc_of_mem _ (hI r hr), projIcc_of_mem _ (hI r' hr')] at this
    linarith
  · intro r hr k
    have h' := hI r (Ioo_subset_Icc_self hr)
    have h1 := hr.1
    have h2 := hr.2
    push_cast at h2
    fin_cases k <;> simp [arcAlong, arcPoint, projIcc_of_mem _ h'] <;> linarith
  · rcases i with _ | _ | i
    · norm_num [arcAlong, arcPoint]
      simp
    · norm_num [arcAlong, arcPoint]
      simp
    · omega
  · rcases i with _ | _ | i
    · norm_num [arcAlong, arcPoint, exitSide]
      simp
    · norm_num [arcAlong, arcPoint, exitSide]
      simp
    · omega
  · intro r hr
    rcases i with _ | _ | i
    · norm_num at hr
      rw [happ r ⟨hr.1, by linarith [hr.2]⟩, annulusArcs, if_pos hr.2]
      simp
    · norm_num at hr
      rw [happ r ⟨by linarith [hr.1], hr.2⟩]
      rcases hr.1.eq_or_lt with rfl | h
      · rw [annulusArcs, if_pos le_rfl]
        simpa using annulus_arcs_join.1.symm
      · rw [annulusArcs, if_neg (not_le.2 h)]
        simp
    · omega
  · rcases i with _ | _ | i
    · rfl
    · rfl
    · omega
  · rcases i with _ | _ | i <;> simp [exitSide] at hlt ⊢

/-- The same curve does not have the itinerary that stays in the first face. -/
theorem not_isTightLoop_same (α : C(AddCircle (1 : ℝ), IdealRealization annulusSide)) :
    ¬ annulus.IsTightLoop α [(0, 0, true)] := by
  rintro ⟨-, t, η, -, h⟩
  exact absurd (h 0 Nat.one_pos).2.2.2.2.2.2.2.1 (by simp [exitSide, annulus, ofSide, annulusSide])


/-! ### Generically immersed curves -/

open scoped Manifold ContDiff
open Real

/-- A continuous function of period `1` as a closed curve. -/
def periodicLoop {γ : ℝ → ℂ} (hγ : Continuous γ) (h : Function.Periodic γ 1) :
    C(AddCircle (1 : ℝ), ℂ) :=
  ⟨h.lift, continuous_quot_lift _ hγ⟩

theorem periodicLoop_coe {γ : ℝ → ℂ} (hγ : Continuous γ) (h : Function.Periodic γ 1) (t : ℝ) :
    periodicLoop hγ h (t : AddCircle (1 : ℝ)) = γ t :=
  h.lift_coe t

/-- The velocity of a periodic function as a closed curve is its derivative. -/
theorem loopVelocity_periodicLoop {γ : ℝ → ℂ} (hγ : Continuous γ) (h : Function.Periodic γ 1)
    {t : ℝ} {v : ℂ} (hv : HasDerivAt γ v t) :
    loopVelocity 𝓘(ℝ, ℂ) (periodicLoop hγ h) t = v := by
  simp only [loopVelocity, periodicLoop_coe, mfderiv_eq_fderiv]
  rw [hv.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ v

/-- Being generically immersed does not depend on where the curve starts. -/
theorem isGenericLoop_shift {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {α : C(AddCircle (1 : ℝ), M)} (h : IsGenericLoop I α) (c : ℝ) :
    IsGenericLoop I (α.comp ⟨fun a => a + (c : AddCircle (1 : ℝ)), by fun_prop⟩) := by
  obtain ⟨hs, hv, h3, h4⟩ := h
  have hcomp : (fun s : ℝ => α ((s : AddCircle (1 : ℝ)) + (c : AddCircle (1 : ℝ)))) =
      (fun s : ℝ => α (s : AddCircle (1 : ℝ))) ∘ fun s => s + c := by
    funext s
    simp
  have hvel : ∀ t : ℝ, loopVelocity I
      (α.comp ⟨fun a => a + (c : AddCircle (1 : ℝ)), by fun_prop⟩) t =
        loopVelocity I α (t + c) := by
    intro t
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ => α (s : AddCircle (1 : ℝ))) (t + c) :=
      (hs.mdifferentiable (by simp)) _
    simp only [loopVelocity, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [hcomp, mfderiv_comp t hd (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))]
    simp [mfderiv_eq_fderiv]
    rfl
  refine ⟨?_, fun t => ?_, fun a b d hab hbd => ?_, fun s t hne he => ?_⟩
  · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hcomp]
    exact hs.comp (contMDiff_iff_contDiff.2 (by fun_prop))
  · rw [hvel]; exact hv _
  · simpa using h3 _ _ _ hab hbd
  · rw [hvel, hvel]
    refine h4 _ _ ?_ ?_
    · simpa [AddCircle.coe_add] using hne
    · simpa [AddCircle.coe_add] using he

/-- The figure eight `t ↦ (sin 2πt, sin 4πt)`. -/
def figureEight (t : ℝ) : ℂ := ⟨sin (2 * π * t), sin (2 * (2 * π * t))⟩

theorem figureEight_eq : figureEight =
    fun t => (sin (2 * π * t) : ℂ) + (sin (2 * (2 * π * t)) : ℂ) * Complex.I := by
  funext t
  apply Complex.ext <;> simp [figureEight, -Complex.ofReal_sin]

theorem periodic_figureEight : Function.Periodic figureEight 1 := by
  intro t
  simp only [figureEight]
  congr 1
  · rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, sin_add_two_pi]
  · rw [show 2 * (2 * π * (t + 1)) = 2 * (2 * π * t) + 2 * π + 2 * π by ring, sin_add_two_pi,
      sin_add_two_pi]

theorem continuous_figureEight : Continuous figureEight := by
  rw [figureEight_eq]
  fun_prop

/-- The velocity of the figure eight. -/
theorem loopVelocity_figureEight (t : ℝ) :
    loopVelocity 𝓘(ℝ, ℂ) (periodicLoop continuous_figureEight periodic_figureEight) t =
      ((2 * π * cos (2 * π * t) : ℝ) : ℂ) +
        ((4 * π * cos (2 * (2 * π * t)) : ℝ) : ℂ) * Complex.I := by
  refine loopVelocity_periodicLoop _ _ ?_
  rw [figureEight_eq]
  have h1 : HasDerivAt (fun r : ℝ => sin (2 * π * r)) (2 * π * cos (2 * π * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 * π)).sin
  have h2 : HasDerivAt (fun r : ℝ => sin (2 * (2 * π * r))) (4 * π * cos (2 * (2 * π * t))) t := by
    have := (((hasDerivAt_id t).const_mul (2 * π)).const_mul 2).sin
    simp only [id_eq, mul_one] at this
    convert this using 1
    ring
  exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const _)

/-- The two times that the figure eight gives the same point are `0` and `1/2`. -/
theorem figureEight_eq_iff {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : figureEight s = figureEight t) :
    s = t ∨ ((s = 0 ∨ s = 1 / 2) ∧ (t = 0 ∨ t = 1 / 2)) := by
  have h1 : sin (2 * π * s) = sin (2 * π * t) := by
    simpa [figureEight] using congrArg Complex.re h
  have h2 : sin (2 * (2 * π * s)) = sin (2 * (2 * π * t)) := by
    simpa [figureEight] using congrArg Complex.im h
  rw [sin_two_mul, sin_two_mul, h1] at h2
  by_cases h0 : sin (2 * π * t) = 0
  · right
    have key : ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → sin (2 * π * r) = 0 → r = 0 ∨ r = 1 / 2 := by
      intro r hr hz
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hz
      have hk' : (k : ℝ) = 2 * r := by
        have := pi_pos
        nlinarith
      have l : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by linarith [hr.1])
      have u : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by linarith [hr.2])
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · left
        simp at hk'
        linarith
      · right
        push_cast at hk'
        linarith
    exact ⟨key hs (h1.trans h0), key ht h0⟩
  · left
    have hc : cos (2 * π * s) = cos (2 * π * t) :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero h0) h2
    obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc h1))
    have hk' : (k : ℝ) = s - t := by
      have := pi_pos
      nlinarith
    have l : (-1 : ℤ) < k := by
      exact_mod_cast (show ((-1 : ℤ) : ℝ) < k by push_cast; linarith [hs.1, ht.2])
    have u : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hs.2, ht.1])
    obtain rfl : k = 0 := by omega
    simp at hk'
    linarith

/-- The figure eight is generically immersed: one crossing is allowed. -/
theorem isGenericLoop_figureEight :
    IsGenericLoop 𝓘(ℝ, ℂ) (periodicLoop continuous_figureEight periodic_figureEight) := by
  set α := periodicLoop continuous_figureEight periodic_figureEight with hα
  have hrep : ∀ a : AddCircle (1 : ℝ), ∃ r ∈ Ico (0 : ℝ) 1,
      (r : AddCircle (1 : ℝ)) = a ∧ α a = figureEight r := by
    intro a
    obtain ⟨r, hr, rfl⟩ : a ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico (0 : ℝ) (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]; exact mem_univ a
    exact ⟨r, by simpa using hr, rfl, periodicLoop_coe _ _ r⟩
  refine ⟨?_, fun t => ?_, fun a b c hab hbc => ?_, fun s t hne h => ?_⟩
  · simp only [hα, periodicLoop_coe, figureEight_eq]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_sin.comp (by fun_prop))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_sin.comp (by fun_prop))).mul
        contDiff_const)).contMDiff
  · rw [hα, loopVelocity_figureEight]
    intro h0
    have hre : 2 * π * cos (2 * π * t) = 0 := by
      have := congrArg Complex.re h0
      simpa [-Complex.ofReal_mul, -Complex.ofReal_cos] using this
    have him : 4 * π * cos (2 * (2 * π * t)) = 0 := by
      have := congrArg Complex.im h0
      simpa [-Complex.ofReal_mul, -Complex.ofReal_cos] using this
    have hc : cos (2 * π * t) = 0 := by
      rcases mul_eq_zero.1 hre with h | h
      · linarith [pi_pos]
      · exact h
    rw [cos_two_mul, hc] at him
    nlinarith [pi_pos]
  · obtain ⟨p, hp, rfl, ep⟩ := hrep a
    obtain ⟨q, hq, rfl, eq⟩ := hrep b
    obtain ⟨r, hr, rfl, er⟩ := hrep c
    have := figureEight_eq_iff hp hq (ep.symm.trans (hab.trans eq))
    have := figureEight_eq_iff hq hr (eq.symm.trans (hbc.trans er))
    grind
  · obtain ⟨p, hp, hps, ep⟩ := hrep (s : AddCircle (1 : ℝ))
    obtain ⟨q, hq, hqt, eq⟩ := hrep (t : AddCircle (1 : ℝ))
    have hv : ∀ {u r : ℝ}, (r : AddCircle (1 : ℝ)) = u →
        loopVelocity 𝓘(ℝ, ℂ) α u = loopVelocity 𝓘(ℝ, ℂ) α r := by
      intro u r hur
      obtain ⟨k, hk⟩ := AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := u - r) |>.1
        (by rw [AddCircle.coe_sub, hur, sub_self])
      rw [hα, loopVelocity_figureEight, loopVelocity_figureEight]
      have : 2 * π * u = 2 * π * r + (k : ℝ) * (2 * π) := by
        rw [zsmul_one] at hk; rw [hk]; ring
      rw [this, mul_add 2, mul_left_comm 2 (k : ℝ) (2 * π),
        show (k : ℝ) * (2 * (2 * π)) = ((2 * k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        cos_add_int_mul_two_pi, cos_add_int_mul_two_pi]
    have hpq := figureEight_eq_iff hp hq (ep.symm.trans (h.trans eq))
    have hne' : p ≠ q := fun e => hne (hps.symm.trans ((congrArg _ e).trans hqt))
    rw [hv hps, hv hqt, hα, loopVelocity_figureEight, loopVelocity_figureEight,
      LinearIndependent.pair_iff]
    intro a b hab
    have e₁ : 2 * π * (0 : ℝ) = 0 := by ring
    have e₂ : 2 * π * (1 / 2 : ℝ) = π := by ring
    have c₁ : cos (2 * π) = 1 := cos_two_pi
    rcases hpq.resolve_left hne' with ⟨rfl | rfl, rfl | rfl⟩ <;>
      first
      | exact absurd rfl hne'
      | (rw [e₁, e₂] at hab
         simp [Complex.ext_iff, c₁, -Complex.ofReal_mul, -Complex.ofReal_cos] at hab
         obtain ⟨hr, hi⟩ := hab
         constructor <;> nlinarith [pi_pos])

/-- The round circle `t ↦ exp (2πit)`. -/
def roundCircle (t : ℝ) : ℂ := Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I * (t : ℂ))

theorem periodic_roundCircle : Function.Periodic roundCircle 1 := fun t => by
  simp only [roundCircle]
  push_cast
  rw [show 2 * (π : ℂ) * Complex.I * ((t : ℂ) + 1) =
    2 * (π : ℂ) * Complex.I * (t : ℂ) + 2 * π * Complex.I by ring, Complex.exp_periodic]

/-- The round circle is generically immersed. -/
theorem isGenericLoop_roundCircle :
    IsGenericLoop 𝓘(ℝ, ℂ) (periodicLoop (γ := roundCircle) (by unfold roundCircle; fun_prop)
      periodic_roundCircle) := by
  have hinj : Function.Injective (periodicLoop (γ := roundCircle)
      (by unfold roundCircle; fun_prop) periodic_roundCircle) := fun a b h => by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [periodicLoop_coe, periodicLoop_coe, roundCircle, roundCircle] at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hk' : u = v + k := by
      have := congrArg Complex.im hk
      simp at this
      nlinarith [pi_pos]
    rw [hk', QuotientAddGroup.mk_add]
    exact add_eq_left.2 ((AddCircle.coe_eq_zero_iff _).2 ⟨k, by simp⟩)
  refine ⟨?_, fun t => ?_, fun a b c hab _ => Or.inl (hinj hab),
    fun s t hne h => absurd (hinj h) hne⟩
  · simp only [periodicLoop_coe]
    exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).contMDiff
  · have := (((hasDerivAt_id t).ofReal_comp).const_mul (((2 * π : ℝ) : ℂ) * Complex.I)).cexp
    simp only [id_eq, Complex.ofReal_one, mul_one] at this
    rw [loopVelocity_periodicLoop (γ := roundCircle) _ _ this]
    simp [pi_ne_zero]

/-- A constant curve is not generically immersed: it has no velocity. -/
theorem not_isGenericLoop_const (c : ℂ) :
    ¬ IsGenericLoop 𝓘(ℝ, ℂ) (ContinuousMap.const (AddCircle (1 : ℝ)) c) := by
  rintro ⟨-, hv, -, -⟩
  refine hv 0 ?_
  simp [loopVelocity]
  rfl

/-- The change of parameter `t ↦ 2πt - sin 2πt` of the round circle: it is increasing and its
speed vanishes at the integers. -/
def slowAngle (t : ℝ) : ℝ := 2 * π * t - sin (2 * π * t)

theorem strictMono_slowAngle : StrictMono slowAngle := by
  intro a b h
  have hy : 0 < π * (b - a) := mul_pos pi_pos (sub_pos.2 h)
  have h3 : |sin (π * (b - a))| < π * (b - a) := by
    simpa [abs_of_pos hy] using abs_sin_lt_abs hy.ne'
  have h4 : sin (2 * π * b) - sin (2 * π * a) =
      2 * sin (π * (b - a)) * cos (π * (b + a)) := by
    rw [sin_sub_sin]
    ring_nf
  have h5 : |sin (π * (b - a)) * cos (π * (b + a))| ≤ |sin (π * (b - a))| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  simp only [slowAngle]
  nlinarith [le_abs_self (sin (π * (b - a)) * cos (π * (b + a)))]

/-- The round circle run through with a stop. -/
def slowCircle (t : ℝ) : ℂ := Complex.exp ((slowAngle t : ℂ) * Complex.I)

theorem periodic_slowCircle : Function.Periodic slowCircle 1 := fun t => by
  have : slowAngle (t + 1) = slowAngle t + 2 * π := by
    simp only [slowAngle, mul_add, mul_one, sin_add_two_pi]
    ring
  simp only [slowCircle, this]
  push_cast
  rw [add_mul, Complex.exp_periodic]

theorem contDiff_slowCircle : ContDiff ℝ ∞ slowCircle := by
  have hg : ContDiff ℝ ∞ slowAngle := by unfold slowAngle; fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const).cexp

/-- The circle with a stop, as a closed curve. -/
def slowLoop : C(AddCircle (1 : ℝ), ℂ) :=
  periodicLoop contDiff_slowCircle.continuous periodic_slowCircle

/-- Only the clause on the velocity fails for the circle with a stop. -/
theorem slowLoop_clauses :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun s : ℝ => slowLoop (s : AddCircle (1 : ℝ))) ∧
      Function.Injective slowLoop ∧ loopVelocity 𝓘(ℝ, ℂ) slowLoop 0 = 0 := by
  refine ⟨?_, fun a b h => ?_, ?_⟩
  · simp only [slowLoop, periodicLoop_coe]
    exact contDiff_slowCircle.contMDiff
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [slowLoop, periodicLoop_coe, periodicLoop_coe, slowCircle, slowCircle] at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hang : slowAngle u = slowAngle (v + k) := by
      have := congrArg Complex.im hk
      simp at this
      simp only [slowAngle, mul_add] at this ⊢
      rw [show 2 * π * (k : ℝ) = (k : ℝ) * (2 * π) by ring, sin_add_int_mul_two_pi]
      linarith
    rw [strictMono_slowAngle.injective hang, QuotientAddGroup.mk_add]
    exact add_eq_left.2 ((AddCircle.coe_eq_zero_iff _).2 ⟨k, by simp⟩)
  · have hg : HasDerivAt slowAngle 0 0 := by
      have h1 : HasDerivAt (fun t => 2 * π * t) (2 * π) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * π)
      refine ((h1.sub h1.sin).congr_deriv (by simp)).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun t => rfl
    have := ((hg.ofReal_comp).mul_const Complex.I).cexp
    simp at this
    exact loopVelocity_periodicLoop _ periodic_slowCircle this

/-- A closed curve that stops is not generically immersed, even if it is injective and smooth. -/
theorem not_isGenericLoop_slowLoop : ¬ IsGenericLoop 𝓘(ℝ, ℂ) slowLoop :=
  fun h => h.2.1 0 slowLoop_clauses.2.2

/-- The circle run through twice, `t ↦ exp (4πit)`. -/
def doubleCircle (t : ℝ) : ℂ := Complex.exp (((4 * π : ℝ) : ℂ) * Complex.I * (t : ℂ))

theorem periodic_doubleCircle : Function.Periodic doubleCircle (1 / 2) := by
  intro t
  simp only [doubleCircle]
  push_cast
  rw [show 4 * (π : ℂ) * Complex.I * ((t : ℂ) + 1 / 2) =
    4 * (π : ℂ) * Complex.I * (t : ℂ) + 2 * π * Complex.I by ring, Complex.exp_periodic]

theorem periodic_doubleCircle_one : Function.Periodic doubleCircle 1 := by
  have := periodic_doubleCircle.nat_mul 2
  norm_num at this
  exact this

/-- A circle run through twice is not generically immersed: its double points are not
transverse. -/
theorem not_isGenericLoop_doubleCircle :
    ¬ IsGenericLoop 𝓘(ℝ, ℂ) (periodicLoop (γ := doubleCircle)
      (by unfold doubleCircle; fun_prop) periodic_doubleCircle_one) := by
  intro hg
  have hd : ∀ t, HasDerivAt doubleCircle
      (doubleCircle t * (((4 * π : ℝ) : ℂ) * Complex.I)) t := fun t => by
    have := (((hasDerivAt_id t).ofReal_comp).const_mul (((4 * π : ℝ) : ℂ) * Complex.I)).cexp
    simp only [id_eq, Complex.ofReal_one, mul_one] at this
    exact this
  have hne : ((0 : ℝ) : AddCircle (1 : ℝ)) ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [Ne, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have he : doubleCircle (1 / 2) = doubleCircle 0 := by
    simpa using periodic_doubleCircle 0
  have := hg.2.2.2 0 (1 / 2) hne (by rw [periodicLoop_coe, periodicLoop_coe, he])
  rw [loopVelocity_periodicLoop _ _ (hd 0), loopVelocity_periodicLoop _ _ (hd (1 / 2)), he,
    LinearIndependent.pair_iff] at this
  exact one_ne_zero ((this 1 (-1) (by simp)).1)

/-- A rose with three petals, which passes three times through the origin. -/
def rose (t : ℝ) : ℂ :=
  (sin (3 * (π * t)) : ℂ) * Complex.exp (((π * t : ℝ) : ℂ) * Complex.I)

theorem periodic_rose : Function.Periodic rose 1 := fun t => by
  simp only [rose]
  rw [show 3 * (π * (t + 1)) = 3 * (π * t) + π + 2 * π by ring, sin_add_two_pi, sin_add_pi]
  push_cast
  rw [show (π : ℂ) * ((t : ℂ) + 1) * Complex.I = (π : ℂ) * t * Complex.I + π * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem continuous_rose : Continuous rose := by
  unfold rose
  fun_prop

theorem rose_eq : rose = fun t => ((sin (3 * (π * t)) * cos (π * t) : ℝ) : ℂ) +
    ((sin (3 * (π * t)) * sin (π * t) : ℝ) : ℂ) * Complex.I := by
  funext t
  rw [rose, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin (π * t)]
  push_cast
  ring

/-- The velocity of the rose. -/
theorem loopVelocity_rose (t : ℝ) :
    loopVelocity 𝓘(ℝ, ℂ) (periodicLoop continuous_rose periodic_rose) t =
      ((3 * π * cos (3 * (π * t)) * cos (π * t) - π * sin (3 * (π * t)) * sin (π * t) : ℝ) : ℂ) +
        ((3 * π * cos (3 * (π * t)) * sin (π * t) + π * sin (3 * (π * t)) * cos (π * t) : ℝ) : ℂ) *
          Complex.I := by
  refine loopVelocity_periodicLoop _ _ ?_
  rw [rose_eq]
  have h1 : HasDerivAt (fun r : ℝ => π * r) π t := by simpa using (hasDerivAt_id t).const_mul π
  have h3 := (h1.const_mul 3).sin
  refine (((h3.mul h1.cos).congr_deriv ?_).ofReal_comp).add
    ((((h3.mul h1.sin).congr_deriv ?_).ofReal_comp).mul_const _)
  · ring
  · ring

/-- The rose is smooth, its velocity vanishes nowhere and it crosses itself transversely: only
its triple point keeps it from being generically immersed. -/
theorem rose_smooth_immersed_transverse :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
        (fun s : ℝ => periodicLoop continuous_rose periodic_rose (s : AddCircle (1 : ℝ))) ∧
      (∀ t, loopVelocity 𝓘(ℝ, ℂ) (periodicLoop continuous_rose periodic_rose) t ≠ 0) ∧
      ∀ s t : ℝ, (s : AddCircle (1 : ℝ)) ≠ (t : AddCircle (1 : ℝ)) →
        periodicLoop continuous_rose periodic_rose (s : AddCircle (1 : ℝ)) =
            periodicLoop continuous_rose periodic_rose (t : AddCircle (1 : ℝ)) →
          LinearIndependent ℝ
            ![loopVelocity 𝓘(ℝ, ℂ) (periodicLoop continuous_rose periodic_rose) s,
              loopVelocity 𝓘(ℝ, ℂ) (periodicLoop continuous_rose periodic_rose) t] := by
  refine ⟨?_, fun t h0 => ?_, fun s t hne h => ?_⟩
  · simp only [periodicLoop_coe, rose_eq]
    exact ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_sin.comp (by fun_prop)).mul (contDiff_cos.comp (by fun_prop)))).add
        ((Complex.ofRealCLM.contDiff.comp
          ((contDiff_sin.comp (by fun_prop)).mul (contDiff_sin.comp (by fun_prop)))).mul
            contDiff_const)).contMDiff
  · rw [loopVelocity_rose] at h0
    simp [Complex.ext_iff, -Complex.ofReal_mul, -Complex.ofReal_cos, -Complex.ofReal_sin,
      -Complex.ofReal_sub, -Complex.ofReal_add] at h0
    obtain ⟨hr, hi⟩ := h0
    have e1 : 3 * π * cos (3 * (π * t)) = 0 := by
      linear_combination cos (π * t) * hr + sin (π * t) * hi -
        3 * π * cos (3 * (π * t)) * sin_sq_add_cos_sq (π * t)
    have e2 : π * sin (3 * (π * t)) = 0 := by
      linear_combination cos (π * t) * hi - sin (π * t) * hr -
        π * sin (3 * (π * t)) * sin_sq_add_cos_sq (π * t)
    rcases mul_eq_zero.1 e1 with h | h
    · linarith [pi_pos]
    rcases mul_eq_zero.1 e2 with h' | h'
    · linarith [pi_pos]
    have := sin_sq_add_cos_sq (3 * (π * t))
    rw [h, h'] at this
    norm_num at this
  · have hd : sin (π * s - π * t) ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h0
      refine hne (sub_eq_zero.1 ?_)
      rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨k, ?_⟩
      rw [zsmul_one]
      exact mul_right_cancel₀ pi_ne_zero (by linear_combination hk)
    rw [periodicLoop_coe, periodicLoop_coe, rose_eq] at h
    simp [Complex.ext_iff, -Complex.ofReal_mul, -Complex.ofReal_cos, -Complex.ofReal_sin] at h
    obtain ⟨hre, him⟩ := h
    have zs : sin (3 * (π * s)) = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hd
      rw [sin_sub]
      linear_combination (-sin (π * t)) * hre + cos (π * t) * him
    have zt : sin (3 * (π * t)) = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hd
      rw [sin_sub]
      linear_combination (-sin (π * s)) * hre + cos (π * s) * him
    have cs : cos (3 * (π * s)) ≠ 0 := fun h0 => by
      have := sin_sq_add_cos_sq (3 * (π * s))
      rw [zs, h0] at this
      norm_num at this
    have ct : cos (3 * (π * t)) ≠ 0 := fun h0 => by
      have := sin_sq_add_cos_sq (3 * (π * t))
      rw [zt, h0] at this
      norm_num at this
    rw [loopVelocity_rose, loopVelocity_rose, zs, zt, LinearIndependent.pair_iff]
    intro a b hab
    simp [Complex.ext_iff, -Complex.ofReal_mul, -Complex.ofReal_cos, -Complex.ofReal_sin] at hab
    obtain ⟨hr, hi⟩ := hab
    constructor
    · have : a * (3 * π * cos (3 * (π * s))) * sin (π * s - π * t) = 0 := by
        rw [sin_sub]
        linear_combination (-sin (π * t)) * hr + cos (π * t) * hi
      simpa [hd, cs, pi_ne_zero] using this
    · have : b * (3 * π * cos (3 * (π * t))) * sin (π * s - π * t) = 0 := by
        rw [sin_sub]
        linear_combination sin (π * s) * hr - cos (π * s) * hi
      simpa [hd, ct, pi_ne_zero] using this

/-- A curve with a triple point is not generically immersed. -/
theorem not_isGenericLoop_rose :
    ¬ IsGenericLoop 𝓘(ℝ, ℂ) (periodicLoop (γ := rose) (by unfold rose; fun_prop) periodic_rose) :=
      by
  intro hg
  have z : rose 0 = 0 ∧ rose (1 / 3) = 0 ∧ rose (2 / 3) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [rose]
    · simp
    · rw [show 3 * (π * (1 / 3)) = π by ring, sin_pi]; simp
    · rw [show 3 * (π * (2 / 3)) = 2 * π by ring, sin_two_pi]; simp
  rcases hg.2.2.1 ((0 : ℝ) : AddCircle (1 : ℝ)) ((1 / 3 : ℝ) : AddCircle (1 : ℝ))
    ((2 / 3 : ℝ) : AddCircle (1 : ℝ)) (by simp only [periodicLoop_coe, z]) (by simp only
      [periodicLoop_coe, z])
    with e | e | e <;>
  · rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by norm_num) (by norm_num)] at e
    norm_num at e

/-- A closed curve pinched to a tacnode: it runs twice through `0`, to the right and to the left,
with the horizontal axis as tangent. -/
def pinched (t : ℝ) : ℂ :=
  (sin (2 * π * t) : ℝ) + ((sin (2 * π * t) ^ 2 * cos (2 * π * t) : ℝ) : ℂ) * Complex.I

theorem periodic_pinched : Function.Periodic pinched 1 := fun t => by
  simp only [pinched, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]

theorem continuous_pinched : Continuous pinched := by
  unfold pinched
  fun_prop

theorem hasDerivAt_pinched (t : ℝ) : HasDerivAt pinched
    ((2 * π * cos (2 * π * t) : ℝ) + ((2 * π * (2 * sin (2 * π * t) * cos (2 * π * t) ^ 2 -
      sin (2 * π * t) ^ 3) : ℝ) : ℂ) * Complex.I) t := by
  have h := (hasDerivAt_id' t).const_mul (2 * π)
  exact (h.sin.congr_deriv (by ring)).ofReal_comp.add
    ((((h.sin.pow 2).mul h.cos).congr_deriv (by simp; ring)).ofReal_comp.mul_const Complex.I)

/-- A curve whose two branches touch in opposite directions is not generically immersed. -/
theorem not_isGenericLoop_pinched :
    ¬ IsGenericLoop 𝓘(ℝ, ℂ) (periodicLoop continuous_pinched periodic_pinched) := by
  intro hg
  have hne : ((0 : ℝ) : AddCircle (1 : ℝ)) ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [Ne, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hpi : 2 * π * (1 / 2) = π := by ring
  have := hg.2.2.2 0 (1 / 2) hne (by simp only [periodicLoop_coe, pinched, hpi]; simp)
  rw [loopVelocity_periodicLoop _ _ (hasDerivAt_pinched 0),
    loopVelocity_periodicLoop _ _ (hasDerivAt_pinched (1 / 2)), LinearIndependent.pair_iff] at this
  exact one_ne_zero (this 1 1 (by rw [hpi]; simp)).1

theorem hasDerivAt_mul_abs_self (x : ℝ) : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hasDerivAt_iff_tendsto_slope]
    refine Filter.Tendsto.congr' (eventually_nhdsWithin_of_forall fun y hy => ?_)
      ((continuous_abs.tendsto' 0 (2 * |0|) (by simp)).mono_left nhdsWithin_le_nhds)
    have hy' : y ≠ 0 := hy
    simp [slope_def_field, hy']
  · refine ((hasDerivAt_id' x).mul (hasDerivAt_abs hx)).congr_deriv ?_
    rw [self_mul_sign]
    ring

/-- The distance `2 + s |s|` from `0` of the points of an oval, `s` the sine of the angle: its
second derivative jumps where `s` changes its sign. -/
def ovalRadius (t : ℝ) : ℝ := 2 + sin (2 * π * t) * |sin (2 * π * t)|

theorem one_le_ovalRadius (t : ℝ) : 1 ≤ ovalRadius t := by
  have := neg_abs_le (sin (2 * π * t) * |sin (2 * π * t)|)
  rw [abs_mul, abs_abs] at this
  have := mul_le_one₀ (abs_sin_le_one (2 * π * t)) (abs_nonneg _) (abs_sin_le_one (2 * π * t))
  rw [ovalRadius]
  linarith

theorem hasDerivAt_ovalRadius (t : ℝ) :
    HasDerivAt ovalRadius (2 * |sin (2 * π * t)| * (2 * π * cos (2 * π * t))) t :=
  (((hasDerivAt_mul_abs_self _).comp t
    (((hasDerivAt_id' t).const_mul (2 * π)).sin)).const_add 2).congr_deriv (by ring)

/-- An oval with a continuous tangent, whose curvature jumps. -/
def oval (t : ℝ) : ℂ := ovalRadius t * roundCircle t

theorem periodic_oval : Function.Periodic oval 1 := fun t => by
  rw [oval, oval, periodic_roundCircle, ovalRadius, ovalRadius, mul_add, mul_one, sin_add_two_pi]

theorem continuous_oval : Continuous oval := by
  unfold oval ovalRadius roundCircle
  fun_prop

/-- A closed curve must be smooth to be generically immersed: the oval has a tangent everywhere
but is not. -/
theorem not_isGenericLoop_oval :
    ¬ IsGenericLoop 𝓘(ℝ, ℂ) (periodicLoop continuous_oval periodic_oval) := by
  rintro ⟨hs, -⟩
  simp only [periodicLoop_coe] at hs
  have hr : (fun t => ‖oval t‖) = ovalRadius := funext fun t => by
    rw [oval, norm_mul, roundCircle, show ((2 * π : ℝ) : ℂ) * Complex.I * (t : ℂ) =
      ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, norm_of_nonneg (zero_le_one.trans (one_le_ovalRadius t))]
  have h2 : ContDiff ℝ 2 ovalRadius := hr ▸ (hs.contDiff.of_le (by norm_cast)).norm ℝ
    fun t h0 => by
      have := one_le_ovalRadius t
      rw [← hr] at this
      simp [h0] at this
      norm_num at this
  have h3 := h2.differentiable_deriv_two 0
  rw [funext fun t => (hasDerivAt_ovalRadius t).deriv] at h3
  -- the derivative is even, so that its derivative at `0` vanishes, as that of its absolute value
  have hd := h3.hasDerivAt
  have he := deriv_comp_neg (fun t => 2 * |sin (2 * π * t)| * (2 * π * cos (2 * π * t))) 0
  simp only [mul_neg, sin_neg, cos_neg, abs_neg, neg_zero] at he
  rw [self_eq_neg.1 he, hasDerivAt_iff_isLittleO] at hd
  have hd' : HasDerivAt (fun t => 2 * sin (2 * π * t) * (2 * π * cos (2 * π * t))) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    exact (hd.norm_left.congr_left fun t => by simp).of_norm_left
  have h := (hasDerivAt_id' (0 : ℝ)).const_mul (2 * π)
  have := hd'.unique ((h.sin.const_mul 2).mul (h.cos.const_mul (2 * π)))
  simp [pi_ne_zero] at this

/-- A circle of the half-plane that touches the boundary line. -/
def touchingPoint (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[1 - cos (2 * π * t), sin (2 * π * t)], by
    show 0 ≤ 1 - cos (2 * π * t)
    linarith [cos_le_one (2 * π * t)]⟩

theorem periodic_touchingPoint : Function.Periodic touchingPoint 1 := fun t => by
  refine Subtype.ext ?_
  simp only [touchingPoint]
  rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, cos_add_two_pi, sin_add_two_pi]

theorem contMDiff_touchingPoint : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ touchingPoint := by
  have hg : ContDiff ℝ ∞ (fun t => (touchingPoint t).1) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.sub (contDiff_cos.comp (by fun_prop))
    · exact contDiff_sin.comp (by fun_prop)
  have he : touchingPoint = (𝓡∂ 2).symm ∘ fun t => (touchingPoint t).1 :=
    funext fun t => ((𝓡∂ 2).left_inv (touchingPoint t)).symm
  rw [he]
  exact ((𝓡∂ 2).contMDiffOn_symm).comp_contMDiff hg.contMDiff fun t => ⟨touchingPoint t, rfl⟩

/-- The circle touching the boundary, as a closed curve. -/
def touchingLoop : C(AddCircle (1 : ℝ), EuclideanHalfSpace 2) :=
  ⟨periodic_touchingPoint.lift, continuous_quot_lift _ contMDiff_touchingPoint.continuous⟩

/-- The circle touching the boundary is a smoothly embedded circle that leaves the interior. -/
theorem touchingLoop_clauses :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s : ℝ => touchingLoop (s : AddCircle (1 : ℝ))) ∧
    (∀ t, loopVelocity (𝓡∂ 2) touchingLoop t ≠ 0) ∧ Function.Injective touchingLoop ∧
    touchingLoop ((0 : ℝ) : AddCircle (1 : ℝ)) ∉ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := by
  have he : (fun s : ℝ => touchingLoop (s : AddCircle (1 : ℝ))) = touchingPoint :=
    funext periodic_touchingPoint.lift_coe
  refine ⟨he ▸ contMDiff_touchingPoint, fun t h0 => ?_, fun a b h => ?_, ?_⟩
  · have hd : HasDerivAt (fun r => (touchingPoint r).1 0) (sin (2 * π * t) * (2 * π)) t := by
      have := (((hasDerivAt_id t).const_mul (2 * π)).cos.neg).const_add 1
      simpa [touchingPoint, sub_eq_add_neg] using this
    have hd' : HasDerivAt (fun r => (touchingPoint r).1 1) (cos (2 * π * t) * (2 * π)) t := by
      have := ((hasDerivAt_id t).const_mul (2 * π)).sin
      simpa [touchingPoint] using this
    have hI : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) touchingPoint t :=
      contMDiff_touchingPoint.mdifferentiableAt (by norm_num)
    have hz : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 2) ∘ touchingPoint) t (1 : ℝ) =
      0 := by
      rw [mfderiv_comp t ((𝓡∂ 2).contMDiff (n := ∞) |>.mdifferentiableAt (by norm_num)) hI]
      change mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (touchingPoint t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) touchingPoint t (1 : ℝ)) = 0
      have h0' : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) touchingPoint t (1 : ℝ) = 0 := by
        rw [← he]; exact h0
      rw [h0', map_zero]
    rw [mfderiv_eq_fderiv] at hz
    have hg : DifferentiableAt ℝ ((𝓡∂ 2) ∘ touchingPoint) t :=
      mdifferentiableAt_iff_differentiableAt.1 (((𝓡∂ 2).contMDiff (n := ∞) |>.mdifferentiableAt
        (by norm_num)).comp t hI)
    have hi : ∀ i : Fin 2, deriv (fun r => (touchingPoint r).1 i) t = 0 := by
      intro i
      have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
        hg.hasFDerivAt.hasDerivAt)
      refine this.deriv.trans ?_
      exact (congrArg _ hz).trans (map_zero _)
    have s0 := hd.deriv.symm.trans (hi 0)
    have c0 := hd'.deriv.symm.trans (hi 1)
    simp [pi_ne_zero] at s0 c0
    nlinarith [sin_sq_add_cos_sq (2 * π * t)]
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
    have h' : touchingPoint u = touchingPoint v := by
      rw [← congrFun he u, ← congrFun he v]; exact h
    have hc := congrArg (fun p : EuclideanHalfSpace 2 => p.1 0) h'
    have hs := congrArg (fun p : EuclideanHalfSpace 2 => p.1 1) h'
    simp [touchingPoint] at hc hs
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    have huv : u = v + k := by nlinarith [pi_pos]
    rw [huv, QuotientAddGroup.mk_add]
    exact add_eq_left.2 ((AddCircle.coe_eq_zero_iff _).2 ⟨k, by simp⟩)
  · rw [show touchingLoop ((0 : ℝ) : AddCircle (1 : ℝ)) = touchingPoint 0 from congrFun he 0]
    intro hm
    have hr : (touchingPoint 0).1 ∈ interior (Set.range (𝓡∂ 2)) := by
      simpa [ModelWithCorners.interior, ModelWithCorners.IsInteriorPoint, chartAt_self_eq] using hm
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hr
    simp [touchingPoint] at hr

/-- A circle touching the boundary is generically immersed: it has no double points. -/
theorem isGenericLoop_touchingLoop : IsGenericLoop (𝓡∂ 2) touchingLoop :=
  have ⟨hs, hv, hinj, _⟩ := touchingLoop_clauses
  ⟨hs, hv, fun _ _ _ h _ => Or.inl (hinj h), fun _ _ hne h => absurd (hinj h) hne⟩

end MonodromySanity

end Surface

namespace Skein

namespace MonodromySanity

open Surface

variable {R : Type*} [CommRing R] {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
  {A : Type*} [CommRing A] [Algebra R A] {lam : IdealTriangulation S F E} {n : ℕ}

/-- A monomial goes to the product of the powers of the values. -/
theorem eval_e (x : lam.smallVertices n → Aˣ) (k : lam.smallVertices n → ℤ) :
    FockGoncharovTorus.eval x (QuantumTorus.e (1 : Rˣ) (lam.nForm n) k) =
      ((∏ v, x v ^ k v : Aˣ) : A) :=
  QuantumTorus.lift_e _ _ _ k

/-- At `1` the torus is commutative, as is the algebra of the values. -/
theorem eval_comm (x : lam.smallVertices n → Aˣ)
    (y z : FockGoncharovTorus R 1 lam n) :
    FockGoncharovTorus.eval x (y * z) = FockGoncharovTorus.eval x (z * y) := by
  rw [map_mul, map_mul, mul_comm]

/-- The monomials at `1` multiply by adding exponents. -/
theorem e_mul_e_one (k k' : lam.smallVertices n → ℤ) :
    QuantumTorus.e (1 : Rˣ) (lam.nForm n) k * QuantumTorus.e (1 : Rˣ) (lam.nForm n) k' =
      QuantumTorus.e (1 : Rˣ) (lam.nForm n) (k + k') := by
  rw [QuantumTorus.e_mul_e, one_zpow, Units.val_one, one_smul]

open Classical in
/-- The generator of a small vertex goes to its value. -/
theorem eval_generator (x : lam.smallVertices n → Aˣ) (v : lam.smallVertices n) :
    FockGoncharovTorus.eval x (QuantumTorus.e (1 : Rˣ) (lam.nForm n) (Pi.single v 1)) = x v := by
  rw [eval_e, Finset.prod_eq_single v (fun w _ hw => by rw [Pi.single_eq_of_ne hw, zpow_zero])
    (fun h => absurd (Finset.mem_univ v) h), Pi.single_eq_same, zpow_one]

open Classical in
/-- Different points of the torus separate monomials: at `x v = 2` and `1` elsewhere the monomial
`x^k` has the value `2 ^ k v`, so evaluation is not constant. -/
theorem eval_separates (v : lam.smallVertices n) (k : lam.smallVertices n → ℤ) :
    FockGoncharovTorus.eval (R := ℚ) (Function.update (fun _ => (1 : ℚˣ)) v (Units.mk0 2
      two_ne_zero))
      (QuantumTorus.e (1 : ℚˣ) (lam.nForm n) k) = (2 : ℚ) ^ k v := by
  rw [eval_e, Finset.prod_eq_single v
    (fun w _ hw => by rw [Function.update_of_ne hw, one_zpow])
    (fun h => absurd (Finset.mem_univ v) h), Function.update_self, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]

/-- On the cone with `n = 2`, at the point with all coordinates `2`, the monomial with all the
exponents `1` has the value `2` to the number of small vertices, not its inverse. -/
theorem eval_cone_monomial :
    FockGoncharovTorus.eval (R := ℚ)
        (fun _ : Surface.MonodromySanity.cone.smallVertices 2 => Units.mk0 (2 : ℚ) two_ne_zero)
        (QuantumTorus.e (1 : ℚˣ) (Surface.MonodromySanity.cone.nForm 2) fun _ => 1) =
      2 ^ Fintype.card (Surface.MonodromySanity.cone.smallVertices 2) := by
  rw [eval_e, Finset.prod_const, Finset.card_univ, zpow_one, Units.val_pow_eq_pow_val,
    Units.val_mk0]

/-! ### Vertically framed knots -/

open scoped Manifold ContDiff
open Set WebPicture SLnWebSanity Real Bundle

/-- The projection of the circle of the web tests. -/
def circleLoop : C(AddCircle (1 : ℝ), EuclideanHalfSpace 2) :=
  ⟨Function.Periodic.lift (f := fun t : ℝ => (circleCurve t).proj.1) (c := 1) (fun t => by
      have := congrArg (fun z => z.proj.1) (((isWebParam_circle 2).1 0).2.1 t)
      exact this),
    continuous_quot_lift _ (by
      have := ((isWebParam_circle 2).1 0).1.1
      exact continuous_fst.comp (contMDiffOn_univ.1 this).continuous)⟩

/-- The circle with upward framing is a vertical knot over its projection. -/
theorem isVerticalKnot_circleWeb (n : ℕ) : (circleWeb n).IsVerticalKnot circleLoop :=
  ⟨circleCurve, isWebParam_circle n, rfl, rfl, fun _ => rfl,
    fun _ => ⟨rfl, 1, one_pos, rfl⟩⟩

/-- A vertical knot has a point over every point of its curve and no others. -/
theorem fst_image_carrier {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {W : FramedWeb I M n}
    {α : C(AddCircle (1 : ℝ), M)} (h : W.IsVerticalKnot α) :
    Prod.fst '' W.carrier = Set.range α := by
  obtain ⟨c, -, hf, -, -, hc⟩ := h
  ext q
  constructor
  · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩
    rw [hf] at hx
    rcases hx with hx | hx
    · obtain ⟨_, hx⟩ := mem_iUnion.1 hx
      obtain ⟨t, -, a, b, d, -, -, rfl⟩ := hx
      exact ⟨(t : AddCircle (1 : ℝ)), (hc t).1.symm⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hx
      exact j.elim0
  · rintro ⟨a, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨(c t).proj, ⟨⟨(c t).proj, (1 : ℝ) • curveVelocity c univ t,
      (1 : ℝ) • (c t).2 + (0 : ℝ) • curveVelocity c univ t⟩, ?_, rfl⟩, (hc t).1⟩
    rw [hf]
    exact Or.inl (mem_iUnion.2 ⟨0, t, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩)

/-- The curve is no further datum: two curves under one knot differ by a periodic change of
parameter that keeps the orientation, so that they have the same points and the same sense. -/
theorem curve_unique {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] {n : ℕ}
    {W : FramedWeb (𝓡∂ 2) M n} {α β : C(AddCircle (1 : ℝ), M)} (hα : W.IsVerticalKnot α)
    (hβ : W.IsVerticalKnot β) :
    range β = range α ∧ ∃ φ : ℝ → ℝ, (∀ t, φ (t + 1) = φ t + 1) ∧ StrictMono φ ∧
      ∀ t : ℝ, β (φ t : AddCircle (1 : ℝ)) = α (t : AddCircle (1 : ℝ)) := by
  obtain ⟨φ, -, hper, hd, he⟩ := hα.exists_reparametrisation hβ
  exact ⟨(fst_image_carrier hβ).symm.trans (fst_image_carrier hα),
    φ, hper, strictMono_of_deriv_pos hd, he⟩

/-- For `n ≥ 2` a web with the framed points of a circle has no vertices: two edges would leave such
a vertex in one direction. -/
theorem vertices_eq_empty {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} (hn : 2 ≤ n) {W : FramedWeb I M n}
    {c : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)}
    (hc : IsWebParam n (fun _ : Fin 1 => c) (Fin.elim0 : Fin 0 → _))
    (hf : W.frames = webFrames (fun _ : Fin 1 => c) (Fin.elim0 : Fin 0 → _)) : W.vertices = ∅ := by
  obtain ⟨nC, nE, d, e, s, hp, hf', hv, -⟩ := W.exists_param
  rw [hv]
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro p ⟨hint, x, hx⟩
  obtain ⟨hcard, hy⟩ := hp.2.2.2.2.2.2.2 x (by rw [hx]; exact hint)
  obtain ⟨y, hyx, hne⟩ := exists_ne_of_one_lt_ncard (by rw [hcard]; omega) x
  -- at an end the circle has the direction of the edge
  have hdir : ∀ z : Fin nE × Bool, ∃ t : ℝ, ∃ a : ℝ, 0 < a ∧ (endFrame e z).proj = (c t).proj ∧
      @Eq (E' × ℝ) (endVelocity e z) (a • curveVelocity c univ t) := by
    rintro ⟨j, b⟩
    have hz : (⟨(e j (endTime b)).proj, (1 : ℝ) • curveVelocity (e j) (Icc 0 1) (endTime b),
        (1 : ℝ) • (e j (endTime b)).2 + (0 : ℝ) • curveVelocity (e j) (Icc 0 1) (endTime b)⟩ :
          TangentPair (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)) ∈ W.frames := by
      rw [hf']
      exact Or.inr (mem_iUnion.2 ⟨j, endTime b, by cases b <;> simp [endTime], 1, 1, 0, one_pos,
        one_pos, rfl⟩)
    rw [hf] at hz
    rcases hz with hz | hz
    · obtain ⟨_, t, -, a, b', r, ha, -, he⟩ := mem_iUnion.1 hz
      refine ⟨t, a, ha, (Sigma.mk.inj_iff.1 he).1, ?_⟩
      have h2 := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
      exact (one_smul ℝ (show E' × ℝ from curveVelocity (e j) (Icc 0 1) (endTime b))).symm.trans h2
    · obtain ⟨i, -⟩ := mem_iUnion.1 hz
      exact i.elim0
  obtain ⟨t, a, ha, ht, hv⟩ := hdir x
  obtain ⟨t', a', ha', ht', hv'⟩ := hdir y
  obtain ⟨k, rfl⟩ := (hc.2.2.1 0 0 t t' (ht.symm.trans (hyx.symm.trans ht'))).2
  have hper : ∀ u, c (u + k) = c u := fun u => by
    simpa using Function.Periodic.int_mul (f := c) (hc.1 0).2.1 k u
  have hvel : @Eq (E' × ℝ) (curveVelocity c univ (t + k)) (curveVelocity c univ t) := by
    have hd : MDifferentiable 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) fun t => (c t).proj :=
      (contMDiffOn_univ.1 (hc.1 0).1.1).mdifferentiable (by simp)
    have hk : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + k) t (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).add_const (k : ℝ)).hasMFDerivAt
    have h1 := (hd (t + k)).hasMFDerivAt.comp t hk
    rw [show (fun t => (c t).proj) ∘ (fun r : ℝ => r + k) = fun t => (c t).proj from
      funext fun r => congrArg TotalSpace.proj (hper r)] at h1
    unfold curveVelocity
    rw [mfderivWithin_univ]
    exact (congrArg (fun L : ℝ →L[ℝ] E' × ℝ => L 1) h1.mfderiv).symm
  have hs : ∀ V : E' × ℝ, a' • V = (a' / a) • a • V := fun V => by
    rw [smul_smul, div_mul_cancel₀ _ ha.ne']
  refine (hy y hyx).2.2.resolve_left hne (a' / a) 0 (div_pos ha' ha) ?_
  rw [hv, zero_smul, add_zero]
  exact hv'.trans ((congrArg (fun V : E' × ℝ => a' • V) hvel).trans (hs _))

/-- A vertical knot is a closed web. -/
theorem isClosed_of_isVerticalKnot {n : ℕ} {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {α : C(AddCircle (1 : ℝ), EuclideanHalfSpace 2)} (h : W.IsVerticalKnot α) : W.IsClosed :=
  h.choose_spec.2.2.2.1

/-- The circle is a knot in vertical position: its projection is generically immersed. -/
theorem isGenericLoop_circleLoop :
    IsGenericLoop (𝓡∂ 2) circleLoop ∧ (circleWeb 2).IsVerticalKnot circleLoop := by
  have hW := isVerticalKnot_circleWeb 2
  have hinj : Function.Injective circleLoop := fun a b h => by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨k, hk⟩ := ((isWebParam_circle 2).2.2.1 0 0 u v (Prod.ext h rfl)).2
    rw [hk, QuotientAddGroup.mk_add]
    exact (add_eq_left.2 ((AddCircle.coe_eq_zero_iff _).2 ⟨k, by simp⟩)).symm
  obtain ⟨hs, hv, -⟩ := hW.exists_heights
  refine ⟨⟨hs, fun t h0 => hv t ?_, fun a b c hab _ => Or.inl (hinj hab),
    fun s t hne h => absurd (hinj h) hne⟩, hW⟩
  exact ContinuousLinearMap.ext_ring h0

/-- **The curve may cross itself**: the figure eight carries a vertically framed knot, which passes
the crossing at two different heights. -/
theorem exists_isVerticalKnot_figureEight (n : ℕ) : ∃ W : FramedWeb 𝓘(ℝ, ℂ) ℂ n,
    W.IsVerticalKnot (Surface.MonodromySanity.periodicLoop
      Surface.MonodromySanity.continuous_figureEight
      Surface.MonodromySanity.periodic_figureEight) := by
  have hα := Surface.MonodromySanity.isGenericLoop_figureEight
  have hp := isWebParam_verticalCurve (n := n) (h := fun t : ℝ => cos (2 * π * t)) hα.1
    (by fun_prop) (fun t => by simp) (fun t => by simp only [mul_add, mul_one, cos_add_two_pi])
    (fun t h0 => hα.2.1 t (by rw [Surface.loopVelocity, h0]; rfl))
    (fun _ => BoundarylessManifold.isInteriorPoint) (fun s t he hc => ?_)
  · obtain ⟨W, hf, hv, hs⟩ := exists_framedWeb_verticalCurve hp
    exact ⟨W, FramedWeb.isVerticalKnot_of_verticalCurve (fun _ => rfl) hp hf hv hs⟩
  · simp only [Surface.MonodromySanity.periodicLoop_coe, Surface.MonodromySanity.figureEight] at he
    obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Angle.cos_sin_inj hc (Complex.ext_iff.1 he).1)
    exact ⟨-k, by push_cast; nlinarith [pi_pos]⟩

/-- The curve under a vertical knot stays in the interior. -/
theorem mem_interior_of_isVerticalKnot {n : ℕ}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {α : C(AddCircle (1 : ℝ), EuclideanHalfSpace 2)} (h : W.IsVerticalKnot α) (t : ℝ) :
    α (t : AddCircle (1 : ℝ)) ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := by
  obtain ⟨c, hp, -, -, -, hc⟩ := h
  exact (hc t).1 ▸ (hp.1 0).2.2 t

/-- The circle run the other way. -/
def reversedLoop : C(AddCircle (1 : ℝ), EuclideanHalfSpace 2) :=
  circleLoop.comp ⟨fun a => -a, continuous_neg⟩

/-- The circle is not a vertical knot over itself run backwards: the knot is oriented as its
curve. -/
theorem not_isVerticalKnot_reversed (n : ℕ) : ¬ (circleWeb n).IsVerticalKnot reversedLoop := by
  rintro ⟨c, hp, hf, -, -, hc⟩
  have hx : (⟨(circleCurve 0).proj, (1 : ℝ) • curveVelocity circleCurve univ 0,
      (1 : ℝ) • (circleCurve 0).2 + (0 : ℝ) • curveVelocity circleCurve univ 0⟩ :
        TangentPair J₃ M₃) ∈ (circleWeb n).frames :=
    Or.inl (mem_iUnion.2 ⟨0, 0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩)
  rw [hf] at hx
  rcases hx with hx | hx
  swap
  · obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact j.elim0
  obtain ⟨_, t, -, a, b, d, ha, hb, e⟩ := mem_iUnion.1 hx
  have hq : ∀ u : ℝ, (c u).proj.1 = (circleCurve (-u)).proj.1 := fun u => (hc u).1
  have hpt : (circleCurve 0).proj.1 = (circleCurve (-t)).proj.1 :=
    (congrArg Prod.fst (Sigma.mk.inj_iff.1 e).1).trans (hq t)
  obtain ⟨k, hk⟩ := ((isWebParam_circle n).2.2.1 0 0 0 (-t) (Prod.ext hpt rfl)).2
  rw [zero_add] at hk
  let ht : ℝ → ℝ := fun u => (c u).proj.2
  have hht : Differentiable ℝ ht := fun u => by
    have := ((hp.1 0).1.1 u (mem_univ u)).contMDiffAt Filter.univ_mem
    exact ((contMDiffAt_snd.comp u this).contDiffAt).differentiableAt (by simp)
  have hv : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity c univ t)
      (curveVelocity (halfCurve (fun u => 2 + cos (2 * π * -u)) (fun u => sin (2 * π * -u)) ht)
        univ t) :=
    curveVelocity_congr (mem_univ t) fun u _ => Prod.ext (hq u) rfl
  have hn : HasDerivAt (fun u : ℝ => 2 * π * -u) (-(2 * π)) t := by
    simpa using ((hasDerivAt_id' t).neg).const_mul (2 * π)
  have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * π)
  have hu := curveVelocity_halfCurve (s := univ) (h := fun _ => (0 : ℝ)) uniqueDiffWithinAt_univ
    (mem_univ (0 : ℝ)) (hl.cos.const_add 2).hasDerivWithinAt hl.sin.hasDerivWithinAt
    (hasDerivWithinAt_const (0 : ℝ) univ 0) fun u _ => (circle_x_pos u).le
  have hv' := curveVelocity_halfCurve (s := univ) (h := ht) uniqueDiffWithinAt_univ (mem_univ t)
    (hn.cos.const_add 2).hasDerivWithinAt hn.sin.hasDerivWithinAt
    (hht t).hasDerivAt.hasDerivWithinAt fun u _ => (circle_x_pos (-u)).le
  let U : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity circleCurve univ 0
  let V : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity c univ t
  have hUV : (1 : ℝ) • U = a • V := (Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 e).2 :
    ((1 : ℝ) • U, (1 : ℝ) • (show EuclideanSpace ℝ (Fin 2) × ℝ from (circleCurve 0).2) +
        (0 : ℝ) • U) =
      (a • V, b • (show EuclideanSpace ℝ (Fin 2) × ℝ from (c t).2) + d • V))).1
  have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => z.1 1) hUV
  rw [show U = _ from hu, show V = _ from hv.trans hv'] at e1
  rw [hk, show 2 * π * (k : ℝ) = (k : ℝ) * (2 * π) by ring, cos_int_mul_two_pi] at e1
  simp at e1
  nlinarith [pi_pos, mul_pos ha pi_pos]

/-- The empty web is not a vertical knot. -/
theorem not_isVerticalKnot_empty (n : ℕ) (α : C(AddCircle (1 : ℝ), EuclideanHalfSpace 2)) :
    ¬ (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n).IsVerticalKnot α := fun h => by
  obtain ⟨p, ⟨x, hx, -⟩, -⟩ := (fst_image_carrier h).ge (mem_range_self (0 : AddCircle (1 : ℝ)))
  exact hx

/-- The circle is not a vertical knot over a constant curve. -/
theorem not_isVerticalKnot_const (n : ℕ) (q : EuclideanHalfSpace 2) :
    ¬ (circleWeb n).IsVerticalKnot (ContinuousMap.const (AddCircle (1 : ℝ)) q) := fun h => by
  have e := (fst_image_carrier (isVerticalKnot_circleWeb n)).symm.trans (fst_image_carrier h)
  have h₀ : circleLoop ((0 : ℝ) : AddCircle (1 : ℝ)) = q := by
    obtain ⟨a, ha⟩ := e.le (mem_range_self ((0 : ℝ) : AddCircle (1 : ℝ))); exact ha.symm
  have h₁ : circleLoop ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = q := by
    obtain ⟨a, ha⟩ := e.le (mem_range_self ((1 / 2 : ℝ) : AddCircle (1 : ℝ))); exact ha.symm
  have h2 := congrArg (fun p : EuclideanHalfSpace 2 => p.1 0) (h₀.trans h₁.symm)
  change (halfPoint (2 + cos (2 * π * 0)) _).1 0 = (halfPoint (2 + cos (2 * π * (1 / 2))) _).1 0
    at h2
  rw [coe_halfPoint (circle_x_pos 0).le, coe_halfPoint (circle_x_pos (1 / 2)).le] at h2
  rw [show 2 * π * (1 / 2) = π by ring, mul_zero, cos_zero, cos_pi] at h2
  norm_num at h2

/-- The circle with the framing pointing down. -/
def downCircle : ℝ → TangentBundle J₃ M₃ := fun t =>
  ⟨(circleCurve t).proj, ((0 : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ))⟩

/-- The velocity of the circle is never vertical. -/
theorem fst_velocity_circle_ne_zero (t : ℝ) :
    (curveVelocity circleCurve univ t : EuclideanSpace ℝ (Fin 2) × ℝ).1 ≠ 0 := by
  have hl : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π)
  have h := curveVelocity_halfCurve (s := univ) (h := fun _ => (0 : ℝ)) uniqueDiffWithinAt_univ
    (mem_univ t) (hl.cos.const_add 2).hasDerivWithinAt hl.sin.hasDerivWithinAt
    (hasDerivWithinAt_const t univ 0) fun u _ => (circle_x_pos u).le
  rw [circleCurve, h]
  intro h0
  have h₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h0
  have h₂ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h0
  simp [pi_ne_zero] at h₁ h₂
  nlinarith [sin_sq_add_cos_sq (2 * π * t)]

/-- A downward framing is independent of a velocity with non-zero horizontal part. -/
theorem independent_down (v : EuclideanSpace ℝ (Fin 2) × ℝ) (hv : v.1 ≠ 0) :
    LinearIndependent ℝ ![v, ((0 : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ))] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h₁ := congrArg Prod.fst hab
  simp [smul_eq_zero, hv] at h₁
  subst h₁
  simpa using congrArg Prod.snd hab

theorem isWebParam_downCircle (n : ℕ) :
    IsWebParam n (fun _ : Fin 1 => downCircle) (Fin.elim0 : Fin 0 → ℝ → TangentBundle J₃ M₃) := by
  obtain ⟨hc, -, hinj, -⟩ := isWebParam_circle n
  refine ⟨fun i => ⟨⟨(hc 0).1.1, fun t ht => ?_, fun t _ => ?_⟩, fun t => ?_, (hc 0).2.2⟩,
    fun j => j.elim0, hinj, fun i j => j.elim0, fun j => j.elim0,
    fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0⟩
  · rw [FiberBundle.continuousWithinAt_totalSpace]
    refine ⟨((hc 0).1.1 t ht).continuousWithinAt, ?_⟩
    exact (continuousWithinAt_const (b := ((0 : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ)))).congr
      (fun u _ => trivialization_halfPlane _ _) (trivialization_halfPlane _ _)
  · change LinearIndependent ℝ ![(curveVelocity circleCurve univ t :
      EuclideanSpace ℝ (Fin 2) × ℝ), ((0 : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ))]
    exact independent_down _ (fst_velocity_circle_ne_zero t)
  · have := congrArg (fun z : TangentBundle J₃ M₃ => z.proj) ((hc 0).2.1 t)
    exact congrArg (fun p : M₃ =>
      (⟨p, ((0 : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ))⟩ : TangentBundle J₃ M₃)) this

/-- The circle web with downward framing. -/
def downCircleWeb (n : ℕ) : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n where
  frames := webFrames (fun _ : Fin 1 => downCircle) (Fin.elim0 : Fin 0 → _)
  vertices := ∅
  states := fun _ => ∅
  exists_param := ⟨_, _, _, _, Fin.elim0, isWebParam_downCircle n, rfl,
    (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm,
    funext fun _ => (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm⟩

/-- With downward framing the circle is not a vertically framed knot over its projection. -/
theorem not_isVerticalKnot_downCircleWeb (n : ℕ) :
    ¬ (downCircleWeb n).IsVerticalKnot circleLoop := by
  rintro ⟨c, -, hf, -, -, hc⟩
  have hx : (⟨(downCircle 0).proj, (1 : ℝ) • curveVelocity downCircle univ 0,
      (1 : ℝ) • (downCircle 0).2 + (0 : ℝ) • curveVelocity downCircle univ 0⟩ :
        TangentPair J₃ M₃) ∈ (downCircleWeb n).frames :=
    Or.inl (mem_iUnion.2 ⟨0, 0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩)
  rw [hf] at hx
  rcases hx with hx | hx
  · obtain ⟨_, t, -, a, b, d, ha, hb, e⟩ := mem_iUnion.1 hx
    obtain ⟨-, r, hr, hr'⟩ := hc t
    have e2 := (Sigma.mk.inj_iff.1 e).2
    have hp := (Sigma.mk.inj_iff.1 e).1
    let u : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity circleCurve univ 0
    let v : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity c univ t
    let g : EuclideanSpace ℝ (Fin 2) × ℝ := (c t).2
    have e3 : ((1 : ℝ) • u,
        (1 : ℝ) • (((0 : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ))) + (0 : ℝ) • u) =
        (a • v, b • g + d • v) := eq_of_heq e2
    rw [show g = (0, r) from hr'] at e3
    obtain ⟨ev, ef⟩ := Prod.ext_iff.1 e3
    have hu : u.1 ≠ 0 := fst_velocity_circle_ne_zero 0
    change (1 : ℝ) • u = a • v at ev
    rw [one_smul] at ev
    rw [ev] at hu
    change (1 : ℝ) • (((0 : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ))) + (0 : ℝ) • u =
      b • (((0 : EuclideanSpace ℝ (Fin 2)), r)) + d • v at ef
    simp only [one_smul, zero_smul, add_zero, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_zero, zero_add, smul_eq_mul] at ef
    obtain ⟨h1, h2⟩ := ef
    rcases smul_eq_zero.1 h1.symm with h | h
    · subst h
      nlinarith [mul_pos hb hr]
    · exact hu (by simp [h])
  · obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact j.elim0

/-- The circle with a framing that points upwards and sideways at once. -/
def tiltedCircle :
    ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) := fun t =>
  ⟨(halfPoint (2 + cos (2 * π * t)) (sin (2 * π * t)), 0),
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), (1 : ℝ))⟩

/-- The velocity of the circle at the time `0`: horizontal, along the second axis. -/
theorem velocity_circle_zero :
    (curveVelocity circleCurve univ (0 : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ).1 0 = 0 ∧
      (curveVelocity circleCurve univ (0 : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ).1 1 = 2 * π := by
  have hl : HasDerivAt (fun u => 2 * π * u) (2 * π) (0 : ℝ) := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * π)
  have h := curveVelocity_halfCurve (s := univ) (h := fun _ => (0 : ℝ)) uniqueDiffWithinAt_univ
    (mem_univ (0 : ℝ)) (hl.cos.const_add 2).hasDerivWithinAt hl.sin.hasDerivWithinAt
    (hasDerivWithinAt_const (0 : ℝ) univ 0) fun u _ => (circle_x_pos u).le
  rw [circleCurve, h]
  simp

/-- The velocity of the circle has no vertical part. -/
theorem snd_velocity_circle (t : ℝ) :
    (curveVelocity circleCurve univ t : EuclideanSpace ℝ (Fin 2) × ℝ).2 = 0 := by
  have hl : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π)
  have h := curveVelocity_halfCurve (s := univ) (h := fun _ => (0 : ℝ)) uniqueDiffWithinAt_univ
    (mem_univ t) (hl.cos.const_add 2).hasDerivWithinAt hl.sin.hasDerivWithinAt
    (hasDerivWithinAt_const t univ 0) fun u _ => (circle_x_pos u).le
  rw [circleCurve, h]

theorem isWebParam_tiltedCircle (n : ℕ) :
    IsWebParam n (fun _ : Fin 1 => tiltedCircle)
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle J₃ M₃) := by
  obtain ⟨hc, -, hinj, -⟩ := isWebParam_circle n
  refine ⟨fun i => ⟨⟨(hc 0).1.1, fun t ht => ?_, fun t _ => ?_⟩, fun t => ?_, (hc 0).2.2⟩,
    fun j => j.elim0, hinj, fun i j => j.elim0, fun j => j.elim0,
    fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0⟩
  · rw [FiberBundle.continuousWithinAt_totalSpace]
    refine ⟨((hc 0).1.1 t ht).continuousWithinAt, ?_⟩
    exact (continuousWithinAt_const
      (b := (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), (1 : ℝ)))).congr
      (fun u _ => trivialization_halfPlane _ _) (trivialization_halfPlane _ _)
  · change LinearIndependent ℝ ![(curveVelocity circleCurve univ t :
      EuclideanSpace ℝ (Fin 2) × ℝ), (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), (1 : ℝ))]
    let V : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity circleCurve univ t
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    change a • V + b • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), (1 : ℝ)) = 0 at hab
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      Prod.fst_zero, Prod.snd_zero, show V.2 = 0 from snd_velocity_circle t, mul_zero,
      zero_add] at h1 h2
    subst h2
    rw [zero_smul, add_zero, smul_eq_zero] at h1
    exact ⟨h1.resolve_right (fst_velocity_circle_ne_zero t), rfl⟩
  · have := congrArg (fun z : TangentBundle J₃ M₃ => z.proj) ((hc 0).2.1 t)
    exact congrArg (fun p : M₃ =>
      (⟨p, (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), (1 : ℝ))⟩ : TangentBundle J₃ M₃)) this

/-- The circle web with the tilted framing. -/
def tiltedCircleWeb : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 where
  frames := webFrames (fun _ : Fin 1 => tiltedCircle) (Fin.elim0 : Fin 0 → _)
  vertices := ∅
  states := fun _ => ∅
  exists_param := ⟨_, _, _, _, Fin.elim0, isWebParam_tiltedCircle 2, rfl,
    (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm,
    funext fun _ => (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm⟩

/-- A framing that points upwards but is not vertical, not parallel to the axis, is no blackboard
framing: the tilted circle is a vertical knot over no curve. -/
theorem not_isVerticalKnot_tiltedCircleWeb :
    ∀ α : C(AddCircle (1 : ℝ), EuclideanHalfSpace 2), ¬ tiltedCircleWeb.IsVerticalKnot α := by
  rintro α ⟨c, -, hf, -, -, hc⟩
  have hx : (⟨(tiltedCircle 0).proj, (1 : ℝ) • curveVelocity tiltedCircle univ 0,
      (1 : ℝ) • (tiltedCircle 0).2 + (0 : ℝ) • curveVelocity tiltedCircle univ 0⟩ :
        TangentPair J₃ M₃) ∈ tiltedCircleWeb.frames :=
    Or.inl (mem_iUnion.2 ⟨0, 0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩)
  rw [hf] at hx
  rcases hx with hx | hx
  · obtain ⟨_, t, -, a, b, d, ha, hb, e⟩ := mem_iUnion.1 hx
    obtain ⟨-, r, hr, hr'⟩ := hc t
    let u : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity circleCurve univ 0
    let v : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity c univ t
    let g : EuclideanSpace ℝ (Fin 2) × ℝ := (c t).2
    have e3 : ((1 : ℝ) • u, (1 : ℝ) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), (1 : ℝ)) +
        (0 : ℝ) • u) = (a • v, b • g + d • v) := eq_of_heq (Sigma.mk.inj_iff.1 e).2
    rw [show g = (0, r) from hr'] at e3
    obtain ⟨ev, ef⟩ := Prod.ext_iff.1 e3
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0) ev
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0) ef
    simp only [Prod.smul_fst, Prod.fst_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      show u.1 0 = 0 from velocity_circle_zero.1, mul_zero, PiLp.single_apply, PiLp.zero_apply,
      if_true, mul_one, add_zero, zero_add] at h0 h1
    rw [(mul_eq_zero.1 h0.symm).resolve_left ha.ne', mul_zero] at h1
    exact one_ne_zero h1
  · obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact j.elim0

end MonodromySanity

end Skein

end
