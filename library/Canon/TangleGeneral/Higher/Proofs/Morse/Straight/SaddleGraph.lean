import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Lift
import Canon.TangleGeneral.Higher.Proofs.Morse.Member

/-!
# Small saddles as graphs over planes through the axes of the rows

Near its centre each member of a family with one Morse point of index `j` is a graph over a
horizontal plane which contains the axes of the rows, with no displacement along this plane.  Such
a graph continues over the whole plane with a height which is critical at the centre and whose
Hessians are positive on the vectors with vanishing rows and negative on their complement for the
Hessian at the centre.  The graph lifts to a family on balls when there its points are those of
the family, and near the centres the family has no others.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph k n j l`: the graphs over the whole planes.
* `TangleGeneral.Higher.SaddleGraph.others`, `negatives`: the two complementary subspaces.
* `TangleGeneral.Higher.SaddleGraph.IsLift Γ σ ρ near`: lifts to a family.

## Main results

* `TangleGeneral.Higher.sum_mul_eq_zero_of_leftInverse_eq_zero`: residues are orthogonal.
* `TangleGeneral.Higher.SaddleGraph.rest_eq_zero_of_neg`: the rows of the graph are exact.
* `TangleGeneral.Higher.SaddleGraph.IsLift.centre_mem`: the centres are points.
-/

open Set Function HigherBord
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- A vector without coordinates along an injective frame is orthogonal to its values. -/
theorem sum_mul_eq_zero_of_leftInverse_eq_zero {m N : ℕ}
    {L : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)} (hL : Injective L) {w : Fin N → ℝ}
    (hw : leftInverse L w = 0) (v : Fin m → ℝ) : ∑ i, L v i * w i = 0 := by
  have h0 : pairing L w = 0 := by
    have h := pairing_sub_leftInverse hL w
    rwa [hw, map_zero, sub_zero] at h
  have hv : ∀ i, L v i = ∑ a, v a * L (Pi.single a 1) i := fun i ↦ by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp
  have h := congrArg (fun p ↦ ∑ a, v a * p a) h0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, pairing, ContinuousLinearMap.coe_pi',
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum] at h
  simp only [hv, Finset.sum_mul]
  rw [Finset.sum_comm]
  simpa only [mul_assoc] using h

variable (k n j l : ℕ)

/-- **Graphs of small saddles of index `j`** over planes through the axes of the rows. -/
structure SaddleGraph where
  /-- The centres. -/
  centre : ExtSimplex l → Fin (k + (n + 1)) → ℝ
  /-- Frames of the planes. -/
  frame : ExtSimplex l → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)
  /-- The displacements from the planes at given coordinates. -/
  rest : (Fin (n + 1) → ℝ) → ExtSimplex l → Fin (k + (n + 1)) → ℝ
  /-- The centres move smoothly. -/
  smooth_centre : ∀ i, ExtSimplex.IsSmooth fun s ↦ centre s i
  /-- So do the frames. -/
  smooth_frame : ExtSimplex.IsSmooth frame
  /-- They are frames. -/
  injective_frame : ∀ s, Injective (frame s)
  /-- The planes are horizontal. -/
  frame_last : ∀ s v, frame s v (Fin.last (k + n)) = 0
  /-- Below the top index they contain the axes of the rows. -/
  exists_row_axis : ∀ s, j ≤ n → ∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j →
    ∃ v, frame s v = Pi.single r.castSucc 1
  /-- The graph is smooth. -/
  contDiff_rest : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
    rest q.1 (toSimplex q.2)
  /-- It has no displacement along the plane. -/
  leftInverse_rest : ∀ s v, leftInverse (frame s) (rest v s) = 0
  /-- It passes through the centres. -/
  rest_zero : ∀ s, rest 0 s = 0
  /-- Its height is critical there. -/
  fderiv_last_zero : ∀ s, fderiv ℝ (fun v ↦ rest v s (Fin.last (k + n))) 0 = 0
  /-- Its Hessians are positive where the rows vanish. -/
  hessian_pos : ∀ s v z, z ≠ 0 →
    (∀ r, morseWeight k n j r < 0 → frame s z r.castSucc = 0) →
      0 < fderiv ℝ (fderiv ℝ fun w ↦ rest w s (Fin.last (k + n))) v z z
  /-- They are negative on the complement for the Hessian at the centre. -/
  hessian_neg : ∀ s v z, z ≠ 0 →
    (∀ y, (∀ r, morseWeight k n j r < 0 → frame s y r.castSucc = 0) →
      fderiv ℝ (fderiv ℝ fun w ↦ rest w s (Fin.last (k + n))) 0 z y = 0) →
      fderiv ℝ (fderiv ℝ fun w ↦ rest w s (Fin.last (k + n))) v z z < 0

variable {k n j l}

namespace SaddleGraph

variable (Γ : SaddleGraph k n j l)

/-- The point with given coordinates. -/
def point (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) : Fin (k + (n + 1)) → ℝ :=
  Γ.centre s + Γ.frame s v + Γ.rest v s

/-- The coordinates of a position from the centre. -/
def coord (w : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l) : Fin (n + 1) → ℝ :=
  leftInverse (Γ.frame s) (w - Γ.centre s)

/-- The height over the plane. -/
def height (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) : ℝ :=
  Γ.rest v s (Fin.last (k + n))

/-- The Hessian of the height. -/
def hessian (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (Γ.height s)) v

/-- The vectors of the plane with vanishing rows. -/
def others (s : ExtSimplex l) : Submodule ℝ (Fin (n + 1) → ℝ) where
  carrier := {z | ∀ r, morseWeight k n j r < 0 → Γ.frame s z r.castSucc = 0}
  add_mem' ha hb r hr := by simp [ha r hr, hb r hr]
  zero_mem' r _ := by simp
  smul_mem' a z hz r hr := by simp [hz r hr]

/-- Their complement for the Hessian at the centre. -/
def negatives (s : ExtSimplex l) : Submodule ℝ (Fin (n + 1) → ℝ) where
  carrier := {z | ∀ y ∈ Γ.others s, Γ.hessian s 0 z y = 0}
  add_mem' ha hb y hy := by rw [map_add, add_apply, ha y hy, hb y hy, add_zero]
  zero_mem' y _ := by simp
  smul_mem' a z hz y hy := by rw [map_smul, smul_apply, hz y hy, smul_zero]

/-- The coordinates of a point. -/
theorem coord_point (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    Γ.coord (Γ.point v s) s = v := by
  rw [coord, point, add_assoc, add_sub_cancel_left, map_add, Γ.leftInverse_rest s v, add_zero,
    leftInverse_apply (Γ.injective_frame s)]

/-- The centre is the point at the origin. -/
@[simp]
theorem point_zero (s : ExtSimplex l) : Γ.point 0 s = Γ.centre s := by
  simp [point, Γ.rest_zero]

/-- The last time of a point. -/
theorem point_last (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    Γ.point v s (Fin.last (k + n)) = Γ.centre s (Fin.last (k + n)) + Γ.height s v := by
  simp [point, height, Γ.frame_last]

/-- **The rows of the graph are exact**: below the top index it displaces none of them. -/
theorem rest_eq_zero_of_neg (v : Fin (n + 1) → ℝ) (s : ExtSimplex l)
    (hj : j ≤ n) {r : Fin (k + n)} (hr : k + n ≤ (r : ℕ) + j) :
    Γ.rest v s r.castSucc = 0 := by
  obtain ⟨z, hz⟩ := Γ.exists_row_axis s hj r hr
  simpa [hz, Pi.single_apply] using sum_mul_eq_zero_of_leftInverse_eq_zero (Γ.injective_frame s)
    (Γ.leftInverse_rest s v) z

/-- **Lifts to a family**: over the balls the points of the graph are points of the family, and
those of the family near the centres are such points. -/
structure IsLift {K : Fin (k + (n + 1)) → ℕ} (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (ρ : ExtSimplex l → ℝ) (near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)) : Prop where
  /-- The radii vary continuously. -/
  continuous_radius : Continuous ρ
  /-- They are positive. -/
  radius_pos : ∀ s, 0 < ρ s
  /-- Over the balls the points are points of the family. -/
  point_mem : ∀ s v, ‖v‖ < ρ s → ((0 : Fin 0 → ℝ), Γ.point v s, s) ∈ σ.M
  /-- The neighbourhood is open. -/
  isOpen_near : IsOpen near
  /-- It holds the centres. -/
  centre_mem_near : ∀ s, (Γ.centre s, s) ∈ near
  /-- There the points of the family are those over the balls. -/
  eq_point : ∀ y s, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M → (y, s) ∈ near →
    ‖Γ.coord y s‖ < ρ s ∧ y = Γ.point (Γ.coord y s) s

/-- The centres are points of a family to which the graph lifts. -/
theorem IsLift.centre_mem {K : Fin (k + (n + 1)) → ℕ}
    {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {ρ : ExtSimplex l → ℝ}
    {near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)} (h : Γ.IsLift σ ρ near)
    (s : ExtSimplex l) : ((0 : Fin 0 → ℝ), Γ.centre s, s) ∈ σ.M := by
  simpa using h.point_mem s 0 (by simpa using h.radius_pos s)

end SaddleGraph

end TangleGeneral.Higher
