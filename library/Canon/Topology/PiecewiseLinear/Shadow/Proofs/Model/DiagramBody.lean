/-
The collapse of the body over a diagram onto the rectangle and the walls.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CollarStep
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Diagram
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.HeightCollapse

/-!
# The body over a diagram

In sheared coordinates the cube of `ℝ³` is the region between two piecewise affine heights over
the square.  It collapses vertically onto the square and the walls of a diagram: over the edges
first, then over their ends; and the square collapses onto the rectangle of the diagram.

* `HandleCalculus.Shadow.column`: columns over sets in the plane.
* `HandleCalculus.Shadow.IsDiagram.collapse_upperBody`: one side of the plane.
* `HandleCalculus.Shadow.IsDiagram.collapse_body`: the collapse.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines

namespace HandleCalculus.Shadow

variable {σ ρ : ℝ} {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)} {g : ℝ × ℝ → ℝ}

/-- The point under a point in the plane of the first two coordinates. -/
def ground (z : Fin 3 → ℝ) : Fin 3 → ℝ := update z 2 0

/-- The square in the plane of the first two coordinates. -/
def square : Set (Fin 3 → ℝ) := Icc ![-1, -1, 0] ![1, 1, 0]

/-- The rectangle of a diagram, in `ℝ³`. -/
def plateBase (σ ρ : ℝ) : Set (Fin 3 → ℝ) := {q | |q 0| ≤ σ ∧ |q 1| ≤ ρ ∧ q 2 = 0}

/-- The walls between the plane and the edges of a diagram, in `ℝ³`. -/
def wallSet (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) : Set (Fin 3 → ℝ) :=
  {q | ∃ e ∈ S, ∃ r : ℝ, ((q 0, q 1), r) ∈ liftedEdge e ∧ IsBetweenZero r (q 2)}

/-- The cube of `ℝ³` in the coordinates sheared by `g`. -/
def body (g : ℝ × ℝ → ℝ) : Set (Fin 3 → ℝ) :=
  {q | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ |q 2 + g (q 0, q 1)| ≤ 1}

/-- The column over `X` on the side `c` of the plane between two heights. -/
def column (X : Set (Fin 3 → ℝ)) (c : ℝ) (lo hi : (Fin 3 → ℝ) → ℝ) : Set (Fin 3 → ℝ) :=
  {z | ground z ∈ X ∧ c * z 2 ∈ Icc (lo (ground z)) (hi (ground z))}

/-- The points of the square. -/
theorem mem_square_iff {q : Fin 3 → ℝ} : q ∈ square ↔ |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ q 2 = 0 := by
  simp only [square, mem_Icc, Pi.le_def, Fin.forall_fin_succ, abs_le]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, IsEmpty.forall_iff, and_true]
  exact ⟨fun ⟨⟨a, b, c⟩, d, e, f⟩ => ⟨⟨a, d⟩, ⟨b, e⟩, le_antisymm f c⟩,
    fun ⟨⟨a, d⟩, ⟨b, e⟩, f⟩ => ⟨⟨a, b, f.ge⟩, d, e, f.le⟩⟩

/-- The ground of a point has the same first two coordinates and height zero. -/
theorem ground_apply (z : Fin 3 → ℝ) :
    ground z 0 = z 0 ∧ ground z 1 = z 1 ∧ ground z 2 = 0 := by
  simp [ground]

/-- A point of height zero is its own ground. -/
theorem ground_eq_self {z : Fin 3 → ℝ} (h : z 2 = 0) : ground z = z := by
  rw [ground, ← h, update_eq_self]

/-- The coordinates are piecewise affine. -/
theorem isPiecewiseAffineOn_proj {n : ℕ} (i : Fin n) (s : Set (Fin n → ℝ)) :
    IsPiecewiseAffineOn (fun y : Fin n → ℝ => y i) s :=
  isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toContinuousAffineMap s

/-- A piecewise affine function of the plane, as one of the first two coordinates. -/
theorem isPiecewiseAffineOn_planar {f : ℝ × ℝ → ℝ} (hf : IsPiecewiseAffineOn f univ)
    (s : Set (Fin 3 → ℝ)) : IsPiecewiseAffineOn (fun q : Fin 3 → ℝ => f (q 0, q 1)) s :=
  hf.comp ((isPiecewiseAffineOn_proj 0 s).prodMk (isPiecewiseAffineOn_proj 1 s))
    (mapsTo_univ _ _)

/-- Columns as regions over sets in the plane. -/
theorem column_eq {X : Set (Fin 3 → ℝ)} (hX : ∀ x ∈ X, x 2 = 0) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (lo hi : (Fin 3 → ℝ) → ℝ) (P : (Fin 3 → ℝ) → ℝ → Prop) :
    {z | ∃ x ∈ X, ∃ t ∈ Icc (lo x) (hi x), P x t ∧ z = x + t • (Pi.single 2 c : Fin 3 → ℝ)} =
      {z ∈ column X c lo hi | P (ground z) (c * z 2)} := by
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  ext z
  constructor
  · rintro ⟨x, hx, t, ht, hP, rfl⟩
    have hg : ground (x + t • (Pi.single 2 c : Fin 3 → ℝ)) = x := by
      funext k
      rw [ground, update_apply]
      split_ifs with hk
      · rw [hk, hX x hx]
      · simp [hk]
    have ht' : c * (x + t • (Pi.single 2 c : Fin 3 → ℝ)) 2 = t := by
      simp [hX x hx]
      linear_combination t * hcc
    simp only [column, mem_ofPred_eq, hg, ht']
    exact ⟨⟨hx, ht⟩, hP⟩
  · rintro ⟨⟨hg, ht⟩, hP⟩
    refine ⟨ground z, hg, c * z 2, ht, hP, ?_⟩
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ground, update_apply]
    by_cases hk : k = 2
    · subst hk
      simp only [if_true, Pi.single_eq_same]
      linear_combination (-z 2) * hcc
    · simp [hk]

/-- A column collapses onto its bottom and the columns over a polyhedron in its base. -/
theorem collapse_column {X Y : Set (Fin 3 → ℝ)} (hX : IsCompactPolyhedron X)
    (hY : IsCompactPolyhedron Y) (hYX : Y ⊆ X) (hX2 : ∀ x ∈ X, x 2 = 0) {c : ℝ}
    (hc : c = 1 ∨ c = -1) {lo hi : (Fin 3 → ℝ) → ℝ} (hlo : IsPiecewiseAffineOn lo X)
    (hhi : IsPiecewiseAffineOn hi X) (hle : ∀ x ∈ X, lo x ≤ hi x) :
    PolyhedronCollapses (column X c lo hi)
      {z ∈ column X c lo hi | c * z 2 = lo (ground z) ∨ ground z ∈ Y} := by
  have h := collapse_heights hX hY hYX (Pi.single 2 c : Fin 3 → ℝ) hlo hhi hle
    fun x hx x' hx' t e => by
      have e' := congrFun e 2
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, hX2 x hx,
        hX2 x' hx', zero_add] at e'
      exact (mul_eq_zero.1 e').resolve_right fun h => by rcases hc with rfl | rfl <;> linarith
  have h' := column_eq hX2 hc lo hi (fun _ _ => True)
  simp only [true_and, and_true] at h'
  rw [column_eq hX2 hc lo hi fun x t => t = lo x ∨ x ∈ Y, h'] at h
  exact h

/-- A column is a compact polyhedron. -/
theorem isCompactPolyhedron_column {X : Set (Fin 3 → ℝ)} (hX : IsCompactPolyhedron X)
    (hX2 : ∀ x ∈ X, x 2 = 0) {c : ℝ} (hc : c = 1 ∨ c = -1) {lo hi : (Fin 3 → ℝ) → ℝ}
    (hlo : IsPiecewiseAffineOn lo X) (hhi : IsPiecewiseAffineOn hi X)
    (hle : ∀ x ∈ X, lo x ≤ hi x) : IsCompactPolyhedron (column X c lo hi) :=
  (isCompactPolyhedron_of_collapse
    (collapse_column hX isCompactPolyhedron_empty (empty_subset X) hX2 hc hlo hhi hle)).1

/-- The plane as the first two coordinates of space. -/
def planeEmbed : (ℝ × ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
  (LinearMap.pi ![LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ, 0]).toAffineMap

/-- The coordinates of a point of the plane in space. -/
theorem planeEmbed_apply (q : ℝ × ℝ) : planeEmbed q = ![q.1, q.2, 0] := by
  ext k
  fin_cases k <;> simp [planeEmbed]

/-- The edge under an edge of a diagram. -/
def groundEdge (e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) : Set (Fin 3 → ℝ) :=
  planeEmbed '' segment ℝ e.1.1.1 e.1.2.1

/-- The points under an edge. -/
theorem mem_groundEdge {e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool} {q : Fin 3 → ℝ} :
    q ∈ groundEdge e ↔ q 2 = 0 ∧ (q 0, q 1) ∈ segment ℝ e.1.1.1 e.1.2.1 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [planeEmbed_apply] using hp
  · rintro ⟨h2, hp⟩
    refine ⟨_, hp, ?_⟩
    rw [planeEmbed_apply]
    ext k
    fin_cases k <;> simp [h2]

/-- The edge under an edge is a compact polyhedron. -/
theorem isCompactPolyhedron_groundEdge (e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) :
    IsCompactPolyhedron (groundEdge e) := by
  rw [groundEdge, ← convexHull_pair, AffineMap.image_convexHull]
  exact isCompactPolyhedron_convexHull (((finite_singleton _).insert _).image _)

/-- A point is a compact polyhedron. -/
theorem isCompactPolyhedron_point (q : Fin 3 → ℝ) :
    IsCompactPolyhedron ({q} : Set (Fin 3 → ℝ)) := by
  simpa using isCompactPolyhedron_convexHull (finite_singleton q)

/-- The two points under the ends of an edge. -/
def groundEnds (e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) : Finset (Fin 3 → ℝ) :=
  {planeEmbed e.1.1.1, planeEmbed e.1.2.1}

/-- The height of the line of an edge over a point of the plane. -/
def lineHeight (e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) (q : ℝ × ℝ) : ℝ :=
  e.1.1.2 + (e.1.2.2 - e.1.1.2) /
    ((e.1.2.1.1 - e.1.1.1.1) * (e.1.2.1.1 - e.1.1.1.1) +
      (e.1.2.1.2 - e.1.1.1.2) * (e.1.2.1.2 - e.1.1.1.2)) *
    ((e.1.2.1.1 - e.1.1.1.1) * (q.1 - e.1.1.1.1) + (e.1.2.1.2 - e.1.1.1.2) * (q.2 - e.1.1.1.2))

/-- The height of a line is piecewise affine. -/
theorem isPiecewiseAffineOn_lineHeight (e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) :
    IsPiecewiseAffineOn (lineHeight e) univ :=
  isPiecewiseAffineOn_add (isPiecewiseAffineOn_const _ _) (isPiecewiseAffineOn_const_mul _
    (isPiecewiseAffineOn_add
      (isPiecewiseAffineOn_const_mul _
        (isPiecewiseAffineOn_sub isPiecewiseAffineOn_fst (isPiecewiseAffineOn_const _ _)))
      (isPiecewiseAffineOn_const_mul _
        (isPiecewiseAffineOn_sub isPiecewiseAffineOn_snd (isPiecewiseAffineOn_const _ _)))))

/-- A point of an edge has the height of its line. -/
theorem IsDiagram.lineHeight_eq (h : IsDiagram σ ρ S)
    {e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool} (he : e ∈ S) {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ liftedEdge e) : lineHeight e p.1 = p.2 := by
  obtain ⟨t, -, rfl⟩ := mem_liftedEdge_iff.1 hp
  set u := e.1.2.1.1 - e.1.1.1.1 with hu
  set v := e.1.2.1.2 - e.1.1.1.2 with hv
  have hne : u * u + v * v ≠ 0 := fun h0 => h.fst_ne e he <| by
    obtain ⟨a, b⟩ := mul_self_add_mul_self_eq_zero.1 h0
    exact Prod.ext (sub_eq_zero.1 a).symm (sub_eq_zero.1 b).symm
  simp only [lineHeight, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul, add_sub_cancel_left, ← hu, ← hv]
  rw [show u * (t * u) + v * (t * v) = (u * u + v * v) * t by ring, ← mul_assoc,
    div_mul_cancel₀ _ hne]
  ring

/-- The projection of a diagram lies in its rectangle. -/
theorem IsDiagram.abs_le_of_mem (h : IsDiagram σ ρ S) {e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool}
    (he : e ∈ S) {q : ℝ × ℝ} (hq : q ∈ segment ℝ e.1.1.1 e.1.2.1) : |q.1| ≤ σ ∧ |q.2| ≤ ρ := by
  obtain ⟨p, hp, rfl⟩ := mem_planeSegment_iff.1 hq
  rcases (h.shape he hp).1 with ⟨a, b, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
  · exact ⟨a.le, le_of_eq (by rw [b, abs_neg, abs_of_pos h.ρ_pos])⟩
  · exact ⟨a.1.le, a.2.le⟩
  · exact ⟨a.1.le, a.2.le⟩

/-- The height of the top over a point, on the side `c`. -/
def bodyTop (g : ℝ × ℝ → ℝ) (c : ℝ) (x : Fin 3 → ℝ) : ℝ := 1 - c * g (x 0, x 1)

/-- The height of a wall over a point, on the side `c`. -/
def wallTop (e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) (c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  max (c * lineHeight e (x 0, x 1)) 0

/-- The walls on the side `c`. -/
def sideWalls (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) (c : ℝ) :
    Set (Fin 3 → ℝ) :=
  ⋃ e ∈ S, column (groundEdge e) c (fun _ => 0) (wallTop e c)

/-- The top is piecewise affine. -/
theorem isPiecewiseAffineOn_bodyTop (hg : IsPiecewiseAffineOn g univ) (c : ℝ)
    (s : Set (Fin 3 → ℝ)) : IsPiecewiseAffineOn (bodyTop g c) s :=
  isPiecewiseAffineOn_sub (isPiecewiseAffineOn_const _ _)
    (isPiecewiseAffineOn_const_mul c (isPiecewiseAffineOn_planar hg s))

/-- The height of a wall is piecewise affine. -/
theorem isPiecewiseAffineOn_wallTop (e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool) (c : ℝ)
    (s : Set (Fin 3 → ℝ)) : IsPiecewiseAffineOn (wallTop e c) s :=
  (isPiecewiseAffineOn_const_mul c
    (isPiecewiseAffineOn_planar (isPiecewiseAffineOn_lineHeight e) s)).max
      (isPiecewiseAffineOn_const _ _)

/-- The points under the edges lie in the square. -/
theorem IsDiagram.groundEdge_subset (h : IsDiagram σ ρ S) (hσ : σ ≤ 1) (hρ : ρ ≤ 1)
    {e : (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool} (he : e ∈ S) : groundEdge e ⊆ square := by
  intro q hq
  obtain ⟨h2, hs⟩ := mem_groundEdge.1 hq
  obtain ⟨h0, h1⟩ := h.abs_le_of_mem he hs
  exact mem_square_iff.2 ⟨h0.trans hσ, h1.trans hρ, h2⟩

/-- The walls are compact polyhedra. -/
theorem isCompactPolyhedron_sideWalls {c : ℝ} (hc : c = 1 ∨ c = -1) :
    IsCompactPolyhedron (sideWalls S c) :=
  isCompactPolyhedron_biUnion S fun e _ => isCompactPolyhedron_column
    (isCompactPolyhedron_groundEdge e) (fun _ hx => (mem_groundEdge.1 hx).1) hc
    (isPiecewiseAffineOn_const _ _) (isPiecewiseAffineOn_wallTop e c _) fun _ _ => le_max_right _ _

/-- **One side.** The body on one side of the plane collapses onto the square and the walls
there. -/
theorem IsDiagram.collapse_upperBody (h : IsDiagram σ ρ S) (hσ : σ ≤ 1) (hρ : ρ ≤ 1)
    (hg : IsPiecewiseAffineOn g univ)
    (hg1 : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → |q.2| ≤ 1 → |g q| < 1)
    (hS : ∀ e ∈ S, ∀ p ∈ liftedEdge e, |p.2 + g p.1| < 1) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    PolyhedronCollapses (column square c (fun _ => 0) (bodyTop g c))
      (square ∪ sideWalls S c) := by
  classical
  have hsq : ∀ x ∈ square, x 2 = 0 := fun x hx => (mem_square_iff.1 hx).2.2
  have hsqP : IsCompactPolyhedron square := isCompactPolyhedron_Icc _ _
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have htop : ∀ x ∈ square, 0 ≤ bodyTop g c x := fun x hx => by
    obtain ⟨h0, h1, -⟩ := mem_square_iff.1 hx
    have := abs_lt.1 (hg1 (x 0, x 1) h0 h1)
    rcases hc with rfl | rfl <;> simp only [bodyTop] <;> linarith
  have hgr := fun e (he : e ∈ S) => h.groundEdge_subset hσ hρ he
  have hwle : ∀ e ∈ S, ∀ x ∈ groundEdge e, wallTop e c x ≤ bodyTop g c x := fun e he x hx => by
    obtain ⟨p, hp, hpq⟩ := mem_planeSegment_iff.1 (mem_groundEdge.1 hx).2
    have h1 := abs_lt.1 (hS e he p hp)
    rw [hpq] at h1
    refine max_le ?_ (htop x (hgr e he hx))
    rw [← hpq, h.lineHeight_eq he hp, bodyTop]
    rcases hc with rfl | rfl <;> linarith
  -- the columns over the edges
  let Y : Set (Fin 3 → ℝ) := ⋃ e ∈ S, groundEdge e
  have hY : IsCompactPolyhedron Y :=
    isCompactPolyhedron_biUnion S fun e _ => isCompactPolyhedron_groundEdge e
  have h1 := collapse_column hsqP hY (iUnion₂_subset hgr) hsq hc (isPiecewiseAffineOn_const 0 _)
    (isPiecewiseAffineOn_bodyTop hg c _) htop
  let V : Finset (Fin 3 → ℝ) := S.biUnion groundEnds
  have hends : ∀ e, ↑(groundEnds e) ⊆ groundEdge e := fun e q hq => by
    simp only [groundEnds, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact mem_image_of_mem _ (left_mem_segment ℝ _ _)
    · exact mem_image_of_mem _ (right_mem_segment ℝ _ _)
  have hV : ∀ q ∈ V, q ∈ square := fun q hq => by
    obtain ⟨e, he, hqe⟩ := Finset.mem_biUnion.1 hq
    exact hgr e he (hends e hqe)
  let N : (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun q => column {q} c (fun _ => 0) (bodyTop g c)
  let Z : Set (Fin 3 → ℝ) := square ∪ sideWalls S c ∪ ⋃ q ∈ V, N q
  have hN : ∀ q ∈ V, IsCompactPolyhedron (N q) := fun q hq => isCompactPolyhedron_column
    (isCompactPolyhedron_point q) (fun x hx => (mem_singleton_iff.1 hx).symm ▸ hsq q (hV q hq)) hc
    (isPiecewiseAffineOn_const _ _) (isPiecewiseAffineOn_bodyTop hg c _)
    fun x hx => (mem_singleton_iff.1 hx).symm ▸ htop q (hV q hq)
  have hZ : IsCompactPolyhedron Z := isCompactPolyhedron_union
    (isCompactPolyhedron_union hsqP (isCompactPolyhedron_sideWalls hc))
    (isCompactPolyhedron_biUnion V hN)
  let U := fun e => column (groundEdge e) c (wallTop e c) (bodyTop g c)
  let R := fun e => {z ∈ U e | c * z 2 = wallTop e c (ground z) ∨
    ground z ∈ (groundEnds e : Set (Fin 3 → ℝ))}
  have hzero : ∀ {z : Fin 3 → ℝ}, c * z 2 = 0 → ground z = z := fun hz =>
    ground_eq_self ((mul_eq_zero.1 hz).resolve_left hc0)
  have hsqc : ∀ {z : Fin 3 → ℝ}, z ∈ square → c * z 2 = 0 ∧ ground z = z := fun {z} hz =>
    ⟨by rw [hsq z hz, mul_zero], ground_eq_self (hsq z hz)⟩
  have h2 : PolyhedronCollapses (Z ∪ ⋃ e ∈ S, U e) Z := by
    refine collapse_pieces S U R hZ (fun e he => ?_) (fun e he z hz => ?_) (fun e he z hz => ?_)
      fun e he e' he' hne z hz => ?_
    · exact collapse_column (isCompactPolyhedron_groundEdge e)
        (by
          rw [show (groundEnds e : Set (Fin 3 → ℝ)) = {planeEmbed e.1.1.1} ∪ {planeEmbed e.1.2.1}
            by rw [groundEnds, Finset.coe_insert, Finset.coe_singleton, Set.insert_eq]]
          exact isCompactPolyhedron_union (isCompactPolyhedron_point _)
            (isCompactPolyhedron_point _))
        (hends e) (fun x hx => (mem_groundEdge.1 hx).1) hc (isPiecewiseAffineOn_wallTop e c _)
        (isPiecewiseAffineOn_bodyTop hg c _) (hwle e he)
    · obtain ⟨⟨hze, htz⟩, hb | hend⟩ := hz
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, he, hze, hb ▸ le_max_right _ _, hb.le⟩))
      · exact Or.inr (mem_iUnion₂.2 ⟨ground z, Finset.mem_biUnion.2 ⟨e, he, hend⟩, rfl,
          (le_max_right _ _).trans htz.1, htz.2⟩)
    · obtain ⟨⟨hze, htz⟩, hz'⟩ := hz
      refine ⟨⟨hze, htz⟩, ?_⟩
      have hother : ∀ e' ∈ S, ground z ∈ groundEdge e' → e ≠ e' → ground z ∈ groundEnds e :=
        fun e' he' hze' hne => by
          obtain ⟨h1, -⟩ := h.meet e he e' he' hne
            ⟨(mem_groundEdge.1 hze).2, (mem_groundEdge.1 hze').2⟩
          obtain ⟨p, hp, hpe⟩ := hze
          rw [← hpe, planeEmbed_apply] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_insert_iff,
            mem_singleton_iff] at h1
          rw [← hpe]
          simp only [groundEnds, Finset.mem_insert, Finset.mem_singleton]
          exact h1.imp (congrArg _) (congrArg _)
      rcases hz' with (hzP | hzW) | hzN
      · exact Or.inl (le_antisymm ((hsqc hzP).1.trans_le (le_max_right _ _)) htz.1)
      · obtain ⟨e', he', hze', ht'⟩ := mem_iUnion₂.1 hzW
        by_cases hee : e = e'
        · subst hee
          exact Or.inl (le_antisymm ht'.2 htz.1)
        · exact Or.inr (hother e' he' hze' hee)
      · obtain ⟨q, hq, hzq, -⟩ := mem_iUnion₂.1 hzN
        obtain ⟨e', he', hqe'⟩ := Finset.mem_biUnion.1 hq
        rw [mem_singleton_iff.1 hzq]
        by_cases hee : e = e'
        · exact Or.inr (hee ▸ hqe')
        · exact Or.inr (mem_singleton_iff.1 hzq ▸
            hother e' he' (hends e' ((mem_singleton_iff.1 hzq).symm ▸ hqe')) hee)
    · obtain ⟨⟨hze, htz⟩, hze', -⟩ := hz
      refine ⟨⟨hze, htz⟩, Or.inr ?_⟩
      obtain ⟨h1, -⟩ := h.meet e he e' he' hne
        ⟨(mem_groundEdge.1 hze).2, (mem_groundEdge.1 hze').2⟩
      obtain ⟨p, hp, hpe⟩ := hze
      rw [← hpe, planeEmbed_apply] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_insert_iff, mem_singleton_iff] at h1
      rw [← hpe]
      simp only [groundEnds, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff]
      exact h1.imp (congrArg _) (congrArg _)
  -- the columns over the ends
  let M : (Fin 3 → ℝ) → ℝ := fun q =>
    (insert 0 ((S.filter fun e => q ∈ groundEdge e).image fun e => wallTop e c q)).max'
      (Finset.insert_nonempty _ _)
  have hM0 : ∀ q, 0 ≤ M q := fun q => Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hMw : ∀ q, ∀ e ∈ S, q ∈ groundEdge e → wallTop e c q ≤ M q := fun q e he hq =>
    Finset.le_max' (insert 0 ((S.filter fun e => q ∈ groundEdge e).image fun e => wallTop e c q))
      _ (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, hq⟩, rfl⟩))
  have hMeq : ∀ q, M q = 0 ∨ ∃ e ∈ S, q ∈ groundEdge e ∧ M q = wallTop e c q := fun q => by
    rcases Finset.mem_insert.1 (Finset.max'_mem
      (insert 0 ((S.filter fun e => q ∈ groundEdge e).image fun e => wallTop e c q))
      (Finset.insert_nonempty _ _)) with h' | h'
    · exact Or.inl h'
    · obtain ⟨e, he, heq⟩ := Finset.mem_image.1 h'
      obtain ⟨he, hq⟩ := Finset.mem_filter.1 he
      exact Or.inr ⟨e, he, hq, heq.symm⟩
  have hMtop : ∀ q ∈ V, M q ≤ bodyTop g c q := fun q hq => by
    rcases hMeq q with h' | ⟨e, he, hqe, h'⟩ <;> rw [h']
    · exact htop q (hV q hq)
    · exact hwle e he q hqe
  have hlow : ∀ {z : Fin 3 → ℝ}, ground z ∈ square → 0 ≤ c * z 2 → c * z 2 ≤ M (ground z) →
      z ∈ square ∪ sideWalls S c := fun {z} hz h0 hle => by
    rcases hMeq (ground z) with h' | ⟨e, he, hqe, h'⟩
    · rw [h'] at hle
      exact Or.inl (hzero (le_antisymm hle h0) ▸ hz)
    · exact Or.inr (mem_iUnion₂.2 ⟨e, he, hqe, h0, h' ▸ hle⟩)
  have h3 : PolyhedronCollapses
      (square ∪ sideWalls S c ∪ ⋃ q ∈ V, column {q} c (fun _ => M q) (bodyTop g c))
      (square ∪ sideWalls S c) := by
    refine collapse_pieces V _
      (fun q => {z ∈ column {q} c (fun _ => M q) (bodyTop g c) | c * z 2 = M q})
      (isCompactPolyhedron_union hsqP (isCompactPolyhedron_sideWalls hc)) (fun q hq => ?_)
      (fun q hq z hz => ?_) (fun q hq z hz => ?_) fun q hq q' hq' hne z hz => ?_
    · have := collapse_column (isCompactPolyhedron_point q) isCompactPolyhedron_empty
        (empty_subset _) (fun x hx => (mem_singleton_iff.1 hx).symm ▸ hsq q (hV q hq)) hc
        (isPiecewiseAffineOn_const (M q) _) (isPiecewiseAffineOn_bodyTop hg c _)
        fun x hx => (mem_singleton_iff.1 hx).symm ▸ hMtop q hq
      simpa using this
    · obtain ⟨⟨hzq, htz⟩, hb⟩ := hz
      rw [mem_singleton_iff] at hzq
      exact hlow (hzq ▸ hV q hq) (hb ▸ hM0 q) (hzq.symm ▸ hb.le)
    · obtain ⟨⟨hzq, htz⟩, hz'⟩ := hz
      refine ⟨⟨hzq, htz⟩, le_antisymm ?_ htz.1⟩
      rw [mem_singleton_iff] at hzq
      rcases hz' with hzP | hzW
      · exact (hsqc hzP).1.trans_le (hM0 q)
      · obtain ⟨e, he, hze, ht⟩ := mem_iUnion₂.1 hzW
        exact ht.2.trans (hzq ▸ hMw _ e he hze)
    · exact absurd ((mem_singleton_iff.1 hz.1.1).symm.trans (mem_singleton_iff.1 hz.2.1)) hne
  have e1 : {z ∈ column square c (fun _ => 0) (bodyTop g c) |
      c * z 2 = 0 ∨ ground z ∈ Y} = Z ∪ ⋃ e ∈ S, U e := by
    ext z
    constructor
    · rintro ⟨⟨hzs, htz⟩, hb | hzY⟩
      · exact Or.inl (Or.inl (Or.inl (hzero hb ▸ hzs)))
      · obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hzY
        rcases le_total (c * z 2) (wallTop e c (ground z)) with hle | hle
        · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, he, hze, htz.1, hle⟩)))
        · exact Or.inr (mem_iUnion₂.2 ⟨e, he, hze, hle, htz.2⟩)
    · rintro (((hzP | hzW) | hzN) | hzU)
      · obtain ⟨h0, hg'⟩ := hsqc hzP
        refine ⟨⟨by rwa [hg'], h0.ge, ?_⟩, Or.inl h0⟩
        rw [h0, hg']
        exact htop z hzP
      · obtain ⟨e, he, hze, ht⟩ := mem_iUnion₂.1 hzW
        exact ⟨⟨hgr e he hze, ht.1, ht.2.trans (hwle e he _ hze)⟩,
          Or.inr (mem_iUnion₂.2 ⟨e, he, hze⟩)⟩
      · obtain ⟨q, hq, hzq, ht⟩ := mem_iUnion₂.1 hzN
        obtain ⟨e, he, hqe⟩ := Finset.mem_biUnion.1 hq
        rw [mem_singleton_iff] at hzq
        have hze : ground z ∈ groundEdge e := hzq ▸ hends e hqe
        exact ⟨⟨hgr e he hze, ht⟩, Or.inr (mem_iUnion₂.2 ⟨e, he, hze⟩)⟩
      · obtain ⟨e, he, hze, ht⟩ := mem_iUnion₂.1 hzU
        exact ⟨⟨hgr e he hze, (le_max_right _ _).trans ht.1, ht.2⟩,
          Or.inr (mem_iUnion₂.2 ⟨e, he, hze⟩)⟩
  have e2 : Z = square ∪ sideWalls S c ∪
      ⋃ q ∈ V, column {q} c (fun _ => M q) (bodyTop g c) := by
    ext z
    constructor
    · rintro (hz | hzN)
      · exact Or.inl hz
      · obtain ⟨q, hq, hzq, ht⟩ := mem_iUnion₂.1 hzN
        rcases le_total (c * z 2) (M q) with hle | hle
        · rw [mem_singleton_iff] at hzq
          exact Or.inl (hlow (hzq ▸ hV q hq) ht.1 (hzq.symm ▸ hle))
        · exact Or.inr (mem_iUnion₂.2 ⟨q, hq, hzq, hle, ht.2⟩)
    · rintro (hz | hzN)
      · exact Or.inl hz
      · obtain ⟨q, hq, hzq, ht⟩ := mem_iUnion₂.1 hzN
        exact Or.inr (mem_iUnion₂.2 ⟨q, hq, hzq, (hM0 q).trans ht.1, ht.2⟩)
  rw [e1] at h1
  rw [e2] at h2
  rw [e2] at h1
  exact polyhedronCollapses_trans h1 (polyhedronCollapses_trans h2 h3)

/-- The walls on both sides are all the walls. -/
theorem IsDiagram.sideWalls_union (h : IsDiagram σ ρ S) :
    sideWalls S 1 ∪ sideWalls S (-1) = wallSet S := by
  ext z
  obtain ⟨g0, g1, g2⟩ := ground_apply z
  have key : ∀ c : ℝ, ∀ e ∈ S, ∀ p ∈ liftedEdge e, p.1 = (z 0, z 1) →
      wallTop e c (ground z) = max (c * p.2) 0 := fun c e he p hp hpz => by
    rw [wallTop, g0, g1, ← hpz, h.lineHeight_eq he hp]
  simp only [sideWalls, mem_union, mem_iUnion, exists_prop, column, mem_ofPred_eq, wallSet,
    mem_groundEdge, g0, g1, g2, true_and, mem_Icc]
  constructor
  · rintro (⟨e, he, hseg, h0, h1⟩ | ⟨e, he, hseg, h0, h1⟩) <;>
      obtain ⟨p, hp, hpz⟩ := mem_planeSegment_iff.1 hseg <;>
      rw [key _ e he p hp hpz] at h1 <;>
      refine ⟨e, he, p.2, hpz ▸ hp, ?_⟩ <;>
      rcases le_total 0 p.2 with hr | hr
    · exact Or.inl ⟨by linarith, by rw [max_eq_left (by linarith)] at h1; linarith⟩
    · exact Or.inr ⟨hr.trans (by linarith), by rw [max_eq_right (by linarith)] at h1; linarith⟩
    · exact Or.inl ⟨by rw [max_eq_right (by linarith)] at h1; linarith, by linarith⟩
    · exact Or.inr ⟨by rw [max_eq_left (by linarith)] at h1; linarith, by linarith⟩
  · rintro ⟨e, he, r, hr, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · refine Or.inl ⟨e, he, mem_planeSegment_iff.2 ⟨_, hr, rfl⟩, by linarith, ?_⟩
      rw [key 1 e he _ hr rfl, max_eq_left (show (0 : ℝ) ≤ 1 * r by linarith)]
      linarith
    · refine Or.inr ⟨e, he, mem_planeSegment_iff.2 ⟨_, hr, rfl⟩, by linarith, ?_⟩
      rw [key (-1) e he _ hr rfl, max_eq_left (show (0 : ℝ) ≤ -1 * r by linarith)]
      linarith

/-- The square collapses onto the rectangle. -/
theorem collapse_square {σ ρ : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    PolyhedronCollapses square (plateBase σ ρ) := by
  have down : ∀ (lo hi : Fin 3 → ℝ) (i : Fin 3) (v : ℝ), v ∈ Icc (lo i) (hi i) →
      PolyhedronCollapses (Icc lo hi) (Icc lo (update hi i v)) := fun lo hi i v hv => by
    convert collapse_box_le hv using 1
    ext p
    simp only [mem_Icc, Pi.le_def, update_apply, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun k => ?_⟩, by simpa using h2 i⟩
      have := h2 k
      split_ifs at this with hk
      · exact this.trans (hk ▸ hv.2)
      · exact this
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun k => by split_ifs with hk; exacts [hk ▸ h3, h2 k]⟩
  have up : ∀ (lo hi : Fin 3 → ℝ) (i : Fin 3) (v : ℝ), v ∈ Icc (lo i) (hi i) →
      PolyhedronCollapses (Icc lo hi) (Icc (update lo i v) hi) := fun lo hi i v hv => by
    convert collapse_box_ge hv using 1
    ext p
    simp only [mem_Icc, Pi.le_def, update_apply, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun k => ?_, h2⟩, by simpa using h1 i⟩
      have := h1 k
      split_ifs at this with hk
      · exact (hk ▸ hv.1).trans this
      · exact this
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun k => by split_ifs with hk; exacts [hk ▸ h3, h1 k], h2⟩
  have e : plateBase σ ρ = Icc ![-σ, -ρ, 0] ![σ, ρ, 0] := by
    ext q
    simp only [plateBase, mem_Icc, Pi.le_def, Fin.forall_fin_succ, mem_ofPred_eq, abs_le]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, IsEmpty.forall_iff, and_true]
    exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩, f⟩ => ⟨⟨a, c, f.ge⟩, b, d, f.le⟩,
      fun ⟨⟨a, c, f⟩, b, d, f'⟩ => ⟨⟨a, b⟩, ⟨c, d⟩, le_antisymm f' f⟩⟩
  have h1 := down ![-1, -1, 0] ![1, 1, 0] 0 σ (by simp; constructor <;> linarith)
  have h2 := up ![-1, -1, 0] (update ![1, 1, 0] 0 σ) 0 (-σ) (by simp; constructor <;> linarith)
  have h3 := down (update ![-1, -1, 0] 0 (-σ)) (update ![1, 1, 0] 0 σ) 1 ρ
    (by simp; constructor <;> linarith)
  have h4 := up (update ![-1, -1, 0] 0 (-σ)) (update (update ![1, 1, 0] 0 σ) 1 ρ) 1 (-ρ)
    (by simp; constructor <;> linarith)
  have hl : update (update ![(-1 : ℝ), -1, 0] 0 (-σ)) 1 (-ρ) = ![-σ, -ρ, 0] := by
    ext k; fin_cases k <;> simp
  have hh : update (update ![(1 : ℝ), 1, 0] 0 σ) 1 ρ = ![σ, ρ, 0] := by
    ext k; fin_cases k <;> simp
  rw [hl, hh, ← e] at h4
  rw [hh] at h3
  exact polyhedronCollapses_trans h1
    (polyhedronCollapses_trans h2 (polyhedronCollapses_trans h3 h4))

/-- **The body over a diagram** collapses onto the rectangle and the walls. -/
theorem IsDiagram.collapse_body (h : IsDiagram σ ρ S) (hσ : σ ≤ 1) (hρ : ρ ≤ 1)
    (hg : IsPiecewiseAffineOn g univ)
    (hg1 : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → |q.2| ≤ 1 → |g q| < 1)
    (hS : ∀ e ∈ S, ∀ p ∈ liftedEdge e, |p.2 + g p.1| < 1) :
    PolyhedronCollapses (body g) (plateBase σ ρ ∪ wallSet S) := by
  have hp : ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) := Or.inl rfl
  have hm : ((-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) := Or.inr rfl
  have hu := h.collapse_upperBody hσ hρ hg hg1 hS hp
  have hl := h.collapse_upperBody hσ hρ hg hg1 hS hm
  have hsq : ∀ {z : Fin 3 → ℝ}, z 2 = 0 → ground z ∈ square → z ∈ square :=
    fun h0 hz => ground_eq_self h0 ▸ hz
  have hside : ∀ {c : ℝ} {z : Fin 3 → ℝ}, z ∈ sideWalls S c → 0 ≤ c * z 2 := fun hz => by
    obtain ⟨e, -, -, ht⟩ := mem_iUnion₂.1 hz
    exact ht.1
  have h1 := collapse_union hu (isCompactPolyhedron_of_collapse hl).1 fun z ⟨hz, hz'⟩ => by
    have h0 := hz.2.1
    have h0' := hz'.2.1
    exact Or.inl (hsq (by simp only at h0 h0'; linarith) hz.1)
  have h2 := collapse_union hl (isCompactPolyhedron_of_collapse hu).2 fun z ⟨hz, hz'⟩ => by
    rcases hz' with hz' | hz'
    · exact Or.inl hz'
    · have h0 := hz.2.1
      have h0' := hside hz'
      exact Or.inl (hsq (by simp only at h0; linarith) hz.1)
  rw [union_comm] at h2
  have e3 : square ∪ sideWalls S (-1) ∪ (square ∪ sideWalls S 1) = square ∪ wallSet S := by
    rw [union_union_union_comm, union_self, union_comm (sideWalls S (-1)), h.sideWalls_union]
  rw [e3] at h2
  have e4 : body g = column square 1 (fun _ => 0) (bodyTop g 1) ∪
      column square (-1) (fun _ => 0) (bodyTop g (-1)) := by
    ext z
    obtain ⟨g0, g1, g2⟩ := ground_apply z
    simp only [body, column, mem_union, mem_ofPred_eq, mem_square_iff, g0, g1, g2, and_true,
      mem_Icc, bodyTop, abs_le]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      rcases le_total 0 (z 2) with hz | hz
      · exact Or.inl ⟨⟨h0, h1⟩, by linarith, by linarith⟩
      · exact Or.inr ⟨⟨h0, h1⟩, by linarith, by linarith⟩
    · rintro (⟨⟨h0, h1⟩, h2, h3⟩ | ⟨⟨h0, h1⟩, h2, h3⟩) <;>
        have h4 := abs_lt.1 (hg1 (z 0, z 1) (abs_le.2 h0) (abs_le.2 h1)) <;>
        exact ⟨h0, h1, by linarith, by linarith⟩
  rw [e4]
  refine polyhedronCollapses_trans (polyhedronCollapses_trans h1 h2) ?_
  have hW : IsCompactPolyhedron (wallSet S) := h.sideWalls_union ▸
    isCompactPolyhedron_union (isCompactPolyhedron_sideWalls hp) (isCompactPolyhedron_sideWalls hm)
  refine collapse_union (collapse_square h.σ_pos.le hσ h.ρ_pos.le hρ) hW ?_
  rintro z ⟨hz, e, he, r, hr, -⟩
  obtain ⟨h0, h1⟩ := h.abs_le_of_mem he (mem_planeSegment_iff.2 ⟨_, hr, rfl⟩)
  exact ⟨h0, h1, (mem_square_iff.1 hz).2.2⟩

end HandleCalculus.Shadow
