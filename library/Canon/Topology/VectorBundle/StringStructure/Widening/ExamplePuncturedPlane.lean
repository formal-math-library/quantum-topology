import Canon.Topology.VectorBundle.StringStructure
import Canon.Topology.VectorBundle.StringStructure.Sanity

namespace SpinPuncturedPlane

open Manifold InnerProductSpace CliffordAlgebra

/-- The Euclidean plane `ℝ²`.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The punctured plane `ℝ² ∖ {0}`, an open subset of the plane, hence a manifold with the
restricted identity chart.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
def punctured : TopologicalSpace.Opens Plane := ⟨{p | p ≠ 0}, isOpen_ne⟩

/-- The element `-1` of `Spin(ℝ²)`, the non-trivial element of the kernel of `Spin(2) → SO(2)`.
See more: Schwede, Global homotopy theory, p. 139, prose (within Example 2.3.10).

Catalogue: qt-def-spin-structure. -/
noncomputable def negOne : spin Plane :=
  ⟨-1, Subgroup.subset_closure (Or.inl (by simp only [Units.val_neg, Units.val_one]))⟩

/-- `-1` squares to `1` in `Spin(ℝ²)`.
See more: Schwede, Global homotopy theory, p. 139, prose (within Example 2.3.10).

Catalogue: qt-def-spin-structure. -/
theorem negOne_mul_self : negOne * negOne = 1 :=
  Subtype.ext (Units.ext (by simp [negOne]))

/-- `-1 ≠ 1` in `Spin(ℝ²)`: the Clifford algebra of the plane is not the zero ring.
See more: Schwede, Global homotopy theory, p. 139, prose (within Example 2.3.10).

Catalogue: qt-def-spin-structure. -/
theorem negOne_ne_one : negOne ≠ 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  intro h
  have h1 : ((-1 : ℝ) • (1 : CliffordAlgebra (negNormSq Plane))) =
      (1 : ℝ) • (1 : CliffordAlgebra (negNormSq Plane)) := by
    have := congrArg (fun u : spin Plane => ((u : (CliffordAlgebra (negNormSq Plane))ˣ) :
      CliffordAlgebra (negNormSq Plane))) h
    simpa [negOne] using this
  have h2 := smul_left_injective ℝ
    (one_ne_zero : (1 : CliffordAlgebra (negNormSq Plane)) ≠ 0) h1
  norm_num at h2

/-- `spinAd (-1)` is the identity: `-1` lies in the kernel of the double cover `Spin(2) → SO(2)`.
See more: Lurie, A survey of elliptic cohomology, p. 36, prose.

Catalogue: qt-def-spin-structure. -/
theorem spinAd_negOne : spinAd negOne = LinearMap.id :=
  spinAd_of_val_eq_neg_one negOne (by rw [negOne, Units.val_neg, Units.val_one])

open Topology Filter

/-- The `i`-th coordinate of a point of the punctured plane.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
noncomputable def coord (i : Fin 2) (y : punctured) : ℝ := (y : Plane) i

/-- The coordinates of the punctured plane are continuous.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
theorem continuous_coord (i : Fin 2) : Continuous (coord i) := by
  unfold coord
  fun_prop

/-- The plane slit along the closed positive first half axis, within the punctured plane: the
points with second coordinate non-zero or first coordinate negative.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
def slitPos : Set punctured := {y | coord 1 y ≠ 0 ∨ coord 0 y < 0}

/-- The plane slit along the closed negative first half axis, within the punctured plane: the
points with second coordinate non-zero or first coordinate positive.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
def slitNeg : Set punctured := {y | coord 1 y ≠ 0 ∨ 0 < coord 0 y}

/-- The open set of the cover attached to a point `a`: the plane slit along the negative half
axis if `a` has positive first coordinate, the plane slit along the positive half axis otherwise.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
def sheet (a : punctured) : Set punctured := if 0 < coord 0 a then slitNeg else slitPos

/-- Each set of the cover is open.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
theorem isOpen_sheet (a : punctured) : IsOpen (sheet a) := by
  unfold sheet slitNeg slitPos
  split_ifs
  · exact (isOpen_ne_fun (continuous_coord 1) continuous_const).union
      (isOpen_lt continuous_const (continuous_coord 0))
  · exact (isOpen_ne_fun (continuous_coord 1) continuous_const).union
      (isOpen_lt (continuous_coord 0) continuous_const)

/-- Each point lies in its own set of the cover.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
theorem mem_sheet (a : punctured) : a ∈ sheet a := by
  unfold sheet
  split_ifs with h
  · exact Or.inr h
  · rcases lt_or_eq_of_le (not_lt.1 h) with h0 | h0
    · exact Or.inr h0
    · refine Or.inl fun h1 => a.2 ?_
      ext i
      fin_cases i
      · exact h0
      · exact h1

/-- On the overlap of the two slit planes the second coordinate is non-zero.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
theorem coord_one_ne_zero {y : punctured} (hn : y ∈ slitNeg) (hp : y ∈ slitPos) :
    coord 1 y ≠ 0 := by
  rcases hn with hn | hn
  · exact hn
  · rcases hp with hp | hp
    · exact hp
    · exact absurd hn (not_lt.2 hp.le)

/-- The sign of the second coordinate as an element of `Spin(ℝ²)`: `1` on the upper half plane,
`-1` elsewhere (only its values off the first axis are used).
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
noncomputable def halfSign (y : punctured) : spin Plane := if 0 < coord 1 y then 1 else negOne

/-- `halfSign` squares to `1`.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
theorem halfSign_mul_self (y : punctured) : halfSign y * halfSign y = 1 := by
  unfold halfSign
  split_ifs
  · exact mul_one 1
  · exact negOne_mul_self

/-- `halfSign` is continuous off the first axis (it is locally constant there).
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
theorem continuousOn_halfSign : ContinuousOn halfSign {y | coord 1 y ≠ 0} := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  rcases Ne.lt_or_gt hy with h | h
  · have he : halfSign =ᶠ[𝓝 y] fun _ => negOne := by
      filter_upwards [((continuous_coord 1).isOpen_preimage _ isOpen_Iio).mem_nhds h] with z hz
      have hz' : coord 1 z < 0 := hz
      simp [halfSign, not_lt.2 hz'.le]
    exact continuousAt_const.congr he.symm
  · have he : halfSign =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [((continuous_coord 1).isOpen_preimage _ isOpen_Ioi).mem_nhds h] with z hz
      have hz' : 0 < coord 1 z := hz
      simp [halfSign, hz']
    exact continuousAt_const.congr he.symm

/-- The transition of the cover from the set of `a` to the set of `b` at `y`: `1` if both are
the same slit plane, `halfSign y` if they are the two different ones.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
noncomputable def transitionFn (a b y : punctured) : spin Plane :=
  if (0 < coord 0 a ↔ 0 < coord 0 b) then 1 else halfSign y

/-- The `Spin(2)`-valued Čech cocycle on the punctured plane for the cover by the two slit planes,
with transition `1` on the upper and `-1` on the lower half plane.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
noncomputable def cocycle : Bundle.GCocycle (spin Plane) punctured where
  U := sheet
  isOpen_U := isOpen_sheet
  mem_U := mem_sheet
  transition := transitionFn
  continuousOn_transition a b := by
    unfold transitionFn
    split_ifs with h
    · exact continuousOn_const
    · refine continuousOn_halfSign.mono ?_
      rintro y ⟨ha, hb⟩
      unfold sheet at ha hb
      by_cases h0 : 0 < coord 0 a <;> by_cases h1 : 0 < coord 0 b
      · exact absurd (iff_of_true h0 h1) h
      · rw [if_pos h0] at ha
        rw [if_neg h1] at hb
        exact coord_one_ne_zero ha hb
      · rw [if_neg h0] at ha
        rw [if_pos h1] at hb
        exact coord_one_ne_zero hb ha
      · exact absurd (iff_of_false h0 h1) h
  transition_self a y _ := by simp [transitionFn]
  transition_comp a b c y _ _ _ := by
    unfold transitionFn
    by_cases ha : 0 < coord 0 a <;> by_cases hb : 0 < coord 0 b <;>
      by_cases hc : 0 < coord 0 c <;> simp [ha, hb, hc, halfSign_mul_self]

/-- Every chart of the punctured plane (the restricted identity) has the whole space as source.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
theorem chartAt_source (p : punctured) : (chartAt Plane p).source = Set.univ := by
  show ((chartAt Plane (p : Plane)).subtypeRestr ⟨p⟩).source = _
  rw [OpenPartialHomeomorph.subtypeRestr_source, chartAt_self_eq]
  simp

/-- The tangent coordinate change from a chart to itself is the identity matrix.
See more: Lurie, A survey of elliptic cohomology, p. 38, prose.

Catalogue: qt-def-spin-structure. -/
theorem tangentCoordMatrix_self (c : atlas Plane punctured) (y : punctured)
    (hy : y ∈ c.1.source) : tangentCoordMatrix 𝓘(ℝ, Plane) punctured c c y = 1 := by
  ext r s
  simp only [tangentCoordMatrix, Matrix.of_apply,
    (tangentBundleCore 𝓘(ℝ, Plane) punctured).coordChange_self c y hy]
  simp [Matrix.one_apply]

/-- The point `(1, 0)`.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
noncomputable def right : punctured :=
  ⟨!₂[1, 0], fun h => by simpa using congrArg (fun p : Plane => p 0) h⟩

/-- The point `(-1, 0)`.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
noncomputable def left : punctured :=
  ⟨!₂[-1, 0], fun h => by simpa using congrArg (fun p : Plane => p 0) h⟩

/-- The point `(0, 1)`.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
noncomputable def up : punctured :=
  ⟨!₂[0, 1], fun h => by simpa using congrArg (fun p : Plane => p 1) h⟩

/-- The point `(0, -1)`.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
noncomputable def down : punctured :=
  ⟨!₂[0, -1], fun h => by simpa using congrArg (fun p : Plane => p 1) h⟩

/-- The chart used over every set of the cover: the chart at `(1, 0)`, the restricted identity.
See more: Lurie, A survey of elliptic cohomology, p. 38, prose.

Catalogue: qt-def-spin-structure. -/
noncomputable def baseChart : atlas Plane punctured := ⟨chartAt Plane right, chart_mem_atlas _ _⟩

/-- The cocycle of the non-trivial spin structure on the punctured plane covers the identity: in
the chart `baseChart` and the constant frame, `spinAd` of each transition is the tangent
coordinate change. -/
theorem spinAd_cocycle (a b y : punctured) :
    Matrix.toEuclideanLin (tangentCoordMatrix 𝓘(ℝ, Plane) punctured baseChart baseChart y) =
      spinAd (cocycle.transition a b y) := by
  have hy : y ∈ baseChart.1.source := by
    show y ∈ (chartAt Plane right).source
    rw [chartAt_source]
    trivial
  rw [tangentCoordMatrix_self _ _ hy, Matrix.toLpLin_one]
  show _ = spinAd (transitionFn a b y)
  unfold transitionFn halfSign
  split_ifs
  · exact spinAd_one.symm
  · exact spinAd_one.symm
  · exact spinAd_negOne.symm

/-- The points `(0, 1)` and `(0, -1)` lie in both sets of the cover attached to `(1, 0)` and to
`(-1, 0)`, and these two sets are the two different slit planes.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.

Catalogue: qt-def-spin-structure. -/
theorem up_down_mem_overlap :
    let c := cocycle
    (up ∈ c.U right ∧ up ∈ c.U left ∧ down ∈ c.U right ∧ down ∈ c.U left) ∧
      c.U right = slitNeg ∧ c.U left = slitPos ∧ slitNeg ≠ slitPos := by
  intro c
  have hr : c.U right = slitNeg := by
    show sheet right = slitNeg
    simp [sheet, coord, right]
  have hl : c.U left = slitPos := by
    show sheet left = slitPos
    simp [sheet, coord, left]
  refine ⟨?_, hr, hl, fun h => ?_⟩
  · rw [hr, hl]
    simp [slitNeg, slitPos, coord, up, down]
  · have hm : right ∈ slitNeg := by simp [slitNeg, coord, right]
    rw [h] at hm
    simp [slitPos, coord, right] at hm
    norm_num at hm

/-- The transitions of `cocycle` from the set of `(1, 0)` to the set of `(-1, 0)`: `1` at
`(0, 1)` and `-1` at `(0, -1)`, and these two values differ. Going once round the origin
(from the right sheet to the left one through the upper half plane and back through the lower
one) the transitions multiply to `-1 ≠ 1`: the spin frame changes sign round the loop.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §2.2.1,
p. 14, prose (pdf p. 26).
Catalogue: qt-def-spin-structure. -/
theorem cocycle_transitions :
    let c := cocycle
    c.transition right left up = 1 ∧ c.transition right left down = negOne ∧
      c.transition left right down * c.transition right left up = negOne ∧ negOne ≠ 1 := by
  intro c
  have h1 : c.transition right left up = 1 := by
    show transitionFn right left up = 1
    simp [transitionFn, halfSign, coord, right, left, up]
  have h2 : c.transition right left down = negOne := by
    show transitionFn right left down = negOne
    simp [transitionFn, halfSign, coord, right, left, down]
    norm_num
  have h3 : c.transition left right down = negOne := by
    show transitionFn left right down = negOne
    simp [transitionFn, halfSign, coord, right, left, down]
    norm_num
  refine ⟨h1, h2, ?_, negOne_ne_one⟩
  rw [h3, h1, mul_one]

end SpinPuncturedPlane
