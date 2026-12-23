/-
Normal forms of the germs of a shadow in the model of a four-ball.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Cones
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Moves

/-!
# Germs of shadows in four-space

The coordinates are `(a, b, h, w) = (y 0, y 1, y 2, y 3)`.  A graph in the plane of `(a, b)` is
near a point a line, a half line or three half lines; a shadow is near its points made of the
plane `h = w = 0`, of wings over such graphs in the direction of `h` and of their collars in the
direction of `w`.  Each of these germs is carried onto the cone of a model in a hyperplane.

## Main results

* `HandleCalculus.Shadow.hasGerm_sheet_line`, `hasGerm_sheet_half`, `hasGerm_sheet_triple`: a graph
  times a line.
* `HandleCalculus.Shadow.HasGerm.corner`: a collar turning into a wing.
* `HandleCalculus.Shadow.hasGerm_plane`, `hasGerm_halfPlane`, `hasGerm_wing`, `hasGerm_rim`,
  `hasGerm_crossing`, `hasGerm_node`, `hasGerm_switch`: the germs on the plane.
* `HandleCalculus.Shadow.hasGerm_notch`, `hasGerm_quarter`: the corners of a cut off sheet.
-/

noncomputable section

open Set Function Topology Canon Canon.Ends

namespace HandleCalculus.Shadow

/-- The line `b = 0`. -/
def lineGraph : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- The half line `b = 0`, `a ≥ 0`. -/
def halfGraph : Set (ℝ × ℝ) := {p | p.2 = 0 ∧ 0 ≤ p.1}

/-- Three half lines, two of them making up the line. -/
def tripleGraph : Set (ℝ × ℝ) := {p | p.2 = 0 ∨ (p.1 = 0 ∧ 0 ≤ p.2)}

/-- The graph in the plane of the first two coordinates, times the line of the fourth. -/
def sheet (G : Set (ℝ × ℝ)) : Set (Fin 4 → ℝ) := {y | (y 0, y 1) ∈ G ∧ y 2 = 0}

/-- A PL homeomorphism fixing the origin which carries one set onto another carries germs. -/
theorem hasGerm_of_aut {X : Set (Fin 4 → ℝ)} {C : Set (Fin 3 → ℝ)}
    {e : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ)} (he : IsPLAut e) (h0 : e 0 = 0)
    (h : ∀ y, y ∈ X ↔ e y ∈ flat C) : HasGerm X 0 C :=
  ⟨e, he, h0, Filter.Eventually.of_forall h⟩

/-- A set which a PL homeomorphism fixing the origin carries onto another has its germ. -/
theorem HasGerm.of_aut {X Y : Set (Fin 4 → ℝ)} {C : Set (Fin 3 → ℝ)} (h : HasGerm Y 0 C)
    {e : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ)} (he : IsPLAut e) (h0 : e 0 = 0)
    (hX : ∀ y, y ∈ X ↔ e y ∈ Y) : HasGerm X 0 C :=
  HasGerm.comap he (by rwa [h0]) (Filter.Eventually.of_forall hX)

/-- A line times a line is a plane. -/
theorem hasGerm_sheet_line : HasGerm (sheet lineGraph) 0 discCone :=
  hasGerm_of_aut (isPLAut_permCoord (Equiv.swap 1 3)) (by ext; simp) fun y => by
    simp [sheet, lineGraph, flat, discCone, Equiv.swap_apply_def]

/-- A half line times a line is a half plane. -/
theorem hasGerm_sheet_half : HasGerm (sheet halfGraph) 0 halfDiscCone :=
  hasGerm_of_aut (isPLAut_permCoord (Equiv.swap 1 3)) (by ext; simp) fun y => by
    simp [sheet, halfGraph, flat, halfDiscCone, Equiv.swap_apply_def]
    grind

/-- Three half lines times a line are three half planes. -/
theorem hasGerm_sheet_triple : HasGerm (sheet tripleGraph) 0 tripleLineCone := by
  let σ : Equiv.Perm (Fin 4) :=
    ((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans (Equiv.swap 2 3)
  refine hasGerm_of_aut ((isPLAut_shearCoord 1 (by simp) ((isPiecewiseAffineOn_coord 0).min
    (isPiecewiseAffineOn_const 0 _))).trans (isPLAut_permCoord σ)) ?_ fun y => ?_
  · ext i; fin_cases i <;> simp
  · simp [sheet, tripleGraph, flat, tripleLineCone, σ, Equiv.swap_apply_def]
    grind

/-- A collar over a graph turning down into a wing is, straightened, the graph times a line. -/
theorem HasGerm.corner {G : Set (ℝ × ℝ)} {C : Set (Fin 3 → ℝ)} (h : HasGerm (sheet G) 0 C) :
    HasGerm {y | (y 0, y 1) ∈ G ∧ ((y 3 = 0 ∧ y 2 ≤ 0) ∨ (y 2 = 0 ∧ 0 ≤ y 3))} 0 C := by
  refine h.of_aut (((isPLAut_shearCoord 2 (f := fun y => y 3) (by simp)
    (isPiecewiseAffineOn_coord 3)).trans (isPLAut_shearCoord 3
      (f := fun y => -1 * max (y 2) 0) (by simp)
      (isPiecewiseAffineOn_const_mul (-1) ((isPiecewiseAffineOn_coord 2).max
        (isPiecewiseAffineOn_const 0 _))))).trans
    (isPLAut_permCoord (Equiv.swap 2 3))) (by ext i; fin_cases i <;> simp) fun y => ?_
  simp [sheet, Equiv.swap_apply_def]
  grind

/-- A collar over a graph turning up into a wing is, straightened, the graph times a line. -/
theorem HasGerm.cornerUp {G : Set (ℝ × ℝ)} {C : Set (Fin 3 → ℝ)} (h : HasGerm (sheet G) 0 C) :
    HasGerm {y | (y 0, y 1) ∈ G ∧ ((y 3 = 0 ∧ 0 ≤ y 2) ∨ (y 2 = 0 ∧ 0 ≤ y 3))} 0 C :=
  h.corner.of_aut (isPLAut_scaleCoord 2 (-1) (by norm_num)) (by ext i; fin_cases i <;> simp)
    fun y => by simp

/-- A wing in the direction of the height is the graph times a line. -/
theorem HasGerm.wall {G : Set (ℝ × ℝ)} {C : Set (Fin 3 → ℝ)} (h : HasGerm (sheet G) 0 C) :
    HasGerm {y | (y 0, y 1) ∈ G ∧ y 3 = 0} 0 C :=
  h.of_aut (isPLAut_permCoord (Equiv.swap 2 3)) (by ext; simp) fun y => by
    simp [sheet, Equiv.swap_apply_def]

/-- The plane. -/
theorem hasGerm_plane : HasGerm {y | y 2 = 0 ∧ y 3 = 0} 0 discCone :=
  hasGerm_of_aut (e := Equiv.refl _) IsPLAut.refl rfl
    fun y => by simp [flat, discCone, and_comm]

/-- The half plane. -/
theorem hasGerm_halfPlane : HasGerm {y | y 2 = 0 ∧ y 3 = 0 ∧ 0 ≤ y 0} 0 halfDiscCone :=
  hasGerm_of_aut (e := Equiv.refl _) IsPLAut.refl rfl
    fun y => by simp [flat, halfDiscCone]; grind

/-- A wing on the plane along a line. -/
theorem hasGerm_wing :
    HasGerm {y | y 3 = 0 ∧ (y 2 = 0 ∨ (y 1 = 0 ∧ 0 ≤ y 2))} 0 tripleLineCone :=
  hasGerm_of_aut (isPLAut_shearCoord 2 (f := fun y => min (y 1) 0) (by simp)
    ((isPiecewiseAffineOn_coord 1).min (isPiecewiseAffineOn_const 0 _)))
    (by ext i; fin_cases i <;> simp) fun y => by
      simp [flat, tripleLineCone]
      grind

/-- A wing ending on the rim of the half plane. -/
theorem hasGerm_rim :
    HasGerm {y | y 3 = 0 ∧ 0 ≤ y 0 ∧ (y 2 = 0 ∨ (y 1 = 0 ∧ 0 ≤ y 2))} 0 tripleLineEndCone :=
  hasGerm_of_aut (isPLAut_shearCoord 2 (f := fun y => min (y 1) 0) (by simp)
    ((isPiecewiseAffineOn_coord 1).min (isPiecewiseAffineOn_const 0 _)))
    (by ext i; fin_cases i <;> simp) fun y => by
      simp [flat, tripleLineEndCone, tripleLineCone]
      grind

/-- Two wings on the two sides of the plane along crossing lines. -/
theorem hasGerm_crossing : HasGerm
    {y | y 3 = 0 ∧ (y 2 = 0 ∨ (y 1 = 0 ∧ 0 ≤ y 2) ∨ (y 0 = 0 ∧ y 2 ≤ 0))} 0 vertexConeCone := by
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
  refine hasGerm_of_aut (((((isPLAut_shearCoord 2 (f := fun y => |y 0| - |y 1|) (by simp)
    (isPiecewiseAffineOn_sub (isPiecewiseAffineOn_absCoord 0)
      (isPiecewiseAffineOn_absCoord 1))).trans
    (isPLAut_shearCoord 0 (f := fun y => y 1) (by simp) (isPiecewiseAffineOn_coord 1))).trans
    (isPLAut_scaleCoord 1 (-2) (by norm_num))).trans
    (isPLAut_shearCoord 1 (f := fun y => y 0) (by simp) (isPiecewiseAffineOn_coord 0))).trans
    (isPLAut_permCoord σ)) (by ext i; fin_cases i <;> simp) fun y => ?_
  simp [flat, vertexConeCone, σ, Equiv.swap_apply_def]
  grind

/-- A wing over three half lines. -/
theorem hasGerm_node : HasGerm
    {y | y 3 = 0 ∧ (y 2 = 0 ∨ ((y 0, y 1) ∈ tripleGraph ∧ 0 ≤ y 2))} 0 vertexConeCone := by
  refine hasGerm_crossing.of_aut ((((isPLAut_shearCoord 1 (f := fun y => -1 * y 2) (by simp)
    (isPiecewiseAffineOn_const_mul (-1) (isPiecewiseAffineOn_coord 2))).trans
    (isPLAut_shearCoord 2 (f := fun y => min (y 1) 0) (by simp)
      ((isPiecewiseAffineOn_coord 1).min (isPiecewiseAffineOn_const 0 _)))).trans
    (isPLAut_shearCoord 1 (f := fun y => -1 * min (y 2) 0) (by simp)
      (isPiecewiseAffineOn_const_mul (-1) ((isPiecewiseAffineOn_coord 2).min
        (isPiecewiseAffineOn_const 0 _))))).trans
    (isPLAut_permCoord (Equiv.swap 0 1))) (by ext i; fin_cases i <;> simp) fun y => ?_
  simp [tripleGraph, Equiv.swap_apply_def]
  grind

/-- The germ at a change of side of a wing, for slope one. -/
theorem hasGerm_switch_one : HasGerm
    {y | (y 2 = 0 ∧ y 3 = 0) ∨ (y 1 = 0 ∧ ((y 3 = 0 ∧ ((0 ≤ y 2 ∧ y 2 ≤ y 0) ∨
      (y 0 ≤ y 2 ∧ y 2 ≤ 0))) ∨ (y 2 = y 0 ∧ 0 ≤ y 3)))} 0 tripleLineCone := by
  refine hasGerm_wing.of_aut (((isPLAut_shearCoord 3 (f := fun y => |y 2|) (by simp)
    (isPiecewiseAffineOn_absCoord 2)).trans
    (isPLAut_shearCoord 2
      (f := fun y => -1 * max (-1 * max (y 3) 0) (min (y 0) (max (y 3) 0))) (by simp)
      (isPiecewiseAffineOn_const_mul (-1) ((isPiecewiseAffineOn_const_mul (-1)
        ((isPiecewiseAffineOn_coord 3).max (isPiecewiseAffineOn_const 0 _))).max
        ((isPiecewiseAffineOn_coord 0).min
          ((isPiecewiseAffineOn_coord 3).max (isPiecewiseAffineOn_const 0 _))))))).trans
    (isPLAut_permCoord (Equiv.swap 2 3))) (by ext i; fin_cases i <;> simp) fun y => ?_
  simp [Equiv.swap_apply_def]
  grind

/-- The germ at a change of side of a wing. -/
theorem hasGerm_switch {k : ℝ} (hk : k ≠ 0) : HasGerm
    {y | (y 2 = 0 ∧ y 3 = 0) ∨ (y 1 = 0 ∧ ((y 3 = 0 ∧ ((0 ≤ y 2 ∧ y 2 ≤ k * y 0) ∨
      (k * y 0 ≤ y 2 ∧ y 2 ≤ 0))) ∨ (y 2 = k * y 0 ∧ 0 ≤ y 3)))} 0 tripleLineCone :=
  hasGerm_switch_one.of_aut (isPLAut_scaleCoord 0 k hk) (by ext i; fin_cases i <;> simp)
    fun y => by simp

/-- A sheet from which a quadrant is cut. -/
theorem hasGerm_notch :
    HasGerm {y | y 1 = 0 ∧ y 2 = 0 ∧ (y 0 ≤ 0 ∨ y 3 ≤ 0)} 0 halfDiscCone := by
  refine hasGerm_sheet_half.of_aut ((((isPLAut_shearCoord 0 (f := fun y => -1 * y 3) (by simp)
    (isPiecewiseAffineOn_const_mul (-1) (isPiecewiseAffineOn_coord 3))).trans
    (isPLAut_shearCoord 3 (f := fun y => min (y 0) 0) (by simp)
      ((isPiecewiseAffineOn_coord 0).min (isPiecewiseAffineOn_const 0 _)))).trans
    (isPLAut_scaleCoord 3 (-1) (by norm_num))).trans (isPLAut_permCoord (Equiv.swap 0 3)))
    (by ext i; fin_cases i <;> simp) fun y => ?_
  simp [sheet, halfGraph, Equiv.swap_apply_def]
  grind

/-- A quadrant of a sheet. -/
theorem hasGerm_quarter :
    HasGerm {y | y 1 = 0 ∧ y 2 = 0 ∧ 0 ≤ y 0 ∧ y 3 ≤ 0} 0 halfDiscCone := by
  refine hasGerm_sheet_half.of_aut ((((isPLAut_scaleCoord 3 (-1) (by norm_num)).trans
    (isPLAut_shearCoord 0 (f := fun y => -1 * y 3) (by simp)
      (isPiecewiseAffineOn_const_mul (-1) (isPiecewiseAffineOn_coord 3)))).trans
    (isPLAut_shearCoord 3 (f := fun y => min (y 0) 0) (by simp)
      ((isPiecewiseAffineOn_coord 0).min (isPiecewiseAffineOn_const 0 _)))).trans
      (isPLAut_permCoord (Equiv.swap 0 3))) (by ext i; fin_cases i <;> simp) fun y => ?_
  simp [sheet, halfGraph, Equiv.swap_apply_def]
  grind

/-- A half of a sheet, cut along the fourth coordinate. -/
theorem hasGerm_cutSheet : HasGerm {y | y 1 = 0 ∧ y 2 = 0 ∧ y 3 ≤ 0} 0 halfDiscCone := by
  refine hasGerm_sheet_half.of_aut ((isPLAut_scaleCoord 3 (-1) (by norm_num)).trans
    (isPLAut_permCoord (Equiv.swap 0 3))) (by ext i; fin_cases i <;> simp) fun y => ?_
  simp [sheet, halfGraph, Equiv.swap_apply_def]
  grind

/-- A quadrant of the plane. -/
theorem hasGerm_plateCorner :
    HasGerm {y | y 2 = 0 ∧ y 3 = 0 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1} 0 halfDiscCone := by
  refine hasGerm_halfPlane.of_aut (((isPLAut_shearCoord 0 (f := fun y => -1 * y 1) (by simp)
    (isPiecewiseAffineOn_const_mul (-1) (isPiecewiseAffineOn_coord 1))).trans
    (isPLAut_shearCoord 1 (f := fun y => min (y 0) 0) (by simp)
      ((isPiecewiseAffineOn_coord 0).min (isPiecewiseAffineOn_const 0 _)))).trans
    (isPLAut_permCoord (Equiv.swap 0 1))) (by ext i; fin_cases i <;> simp) fun y => ?_
  simp [Equiv.swap_apply_def]
  grind

end HandleCalculus.Shadow
