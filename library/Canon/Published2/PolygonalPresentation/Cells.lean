import Canon.Lemmas.Links2.PolygonalPresentation
import Canon.Lemmas.Topology.CubeDisc
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cell complex of a surface glued from polygons

The realisation of a polygonal presentation is a CW complex: its vertices are the images of the
corners of the polygons, it has an edge for each letter that labels a side, and its faces are the
polygons.

## Main definitions

* `Published2.PolygonalPresentation.cwComplex`: the CW complex.
-/

open Canon.CubeBall Metric Set Topology

noncomputable section

namespace Published2.PolygonalPresentation

universe u

variable {ι L : Type u} (P : PolygonalPresentation ι L)

/-- The vertices are the images of the corners, where the sides begin, the edges are the letters
that occur, and the faces are the polygons. -/
def CellIndex : ℕ → Type u
  | 0 => {x : P.Realisation // ∃ s : P.Side, x = Quot.mk _ (s.point 0)}
  | 1 => {a : L // ∃ s : P.Side, s.label.1 = a}
  | 2 => ι
  | _ + 3 => PEmpty

variable {P}

/-- The edge of a letter is run from `-1` to `1` like the sides with this letter. -/
def edgeMap (a : P.CellIndex 1) (y : Fin 1 → ℝ) : P.Realisation :=
  have h : ∃ s : P.Side, s.label.1 = a.1 := a.2
  Quot.mk _ (h.choose.along ((y 0 + 1) / 2))

open Classical in
/-- The face of a polygon is the polygon, the closed disc, parametrised by the square along the
rays. The value at points outside the square does not matter. -/
def faceMap (i : P.CellIndex 2) (y : Fin 2 → ℝ) : P.Realisation :=
  Quot.mk _ ⟨i, if h : cubeToDisc y ∈ closedBall 0 1 then ⟨cubeToDisc y, h⟩ else ⟨0, by simp⟩⟩

/-- The time of a point inside an edge. -/
theorem time_mem_Ioo {y : Fin 1 → ℝ} (hy : y ∈ ball 0 1) : (y 0 + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos, Fin.forall_fin_one, Real.norm_eq_abs,
    abs_lt] at hy
  constructor <;> linarith [hy.1, hy.2]

/-- The time of a point of a closed edge. -/
theorem time_mem_Icc {y : Fin 1 → ℝ} (hy : y ∈ closedBall 0 1) :
    (y 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs, abs_le] at hy
  constructor <;> linarith [hy.1, hy.2]

/-- The edge of a letter is run like each side with this letter. -/
theorem edgeMap_eq {a : P.CellIndex 1} {s : P.Side} (h : s.label.1 = a.1) {y : Fin 1 → ℝ}
    (hy : y ∈ closedBall 0 1) : edgeMap a y = Quot.mk _ (s.along ((y 0 + 1) / 2)) :=
  Quot.sound (glue_iff.2 ⟨_, s, a.2.choose_spec.trans h.symm, _, time_mem_Icc hy, rfl, rfl⟩)

/-- The face of a polygon at a point of the square. -/
theorem faceMap_eq {i : P.CellIndex 2} {y : Fin 2 → ℝ} (hy : y ∈ closedBall 0 1) :
    faceMap i y = Quot.mk _ ⟨i, cubeToDisc y, by
      rwa [mem_closedBall_zero_iff, norm_cubeToDisc, ← mem_closedBall_zero_iff]⟩ := by
  rw [faceMap, dif_pos]

/-- A point inside an edge is no other point of this edge. -/
theorem eq_of_edgeMap_eq {a : P.CellIndex 1} {x y : Fin 1 → ℝ} (hx : x ∈ ball 0 1)
    (hy : y ∈ closedBall 0 1) (h : edgeMap a x = edgeMap a y) : x = y := by
  obtain ⟨r, -, hr⟩ := (mk_along_eq_mk_iff (time_mem_Ioo hx)).1 h
  obtain ⟨-, hxy⟩ := eq_of_along_eq (time_mem_Ioo hx) (time_mem_Icc hy) hr.symm
  funext j
  rw [Fin.fin_one_eq_zero j]
  linarith

/-- A point inside a face is no other point of this face. -/
theorem eq_of_faceMap_eq {i : P.CellIndex 2} {x y : Fin 2 → ℝ} (hx : x ∈ ball 0 1)
    (hy : y ∈ closedBall 0 1) (h : faceMap i x = faceMap i y) : x = y := by
  rw [faceMap_eq (ball_subset_closedBall hx), faceMap_eq hy] at h
  have h' := (mk_eq_mk_iff_of_norm_lt (by
    rwa [norm_cubeToDisc, ← mem_ball_zero_iff])).1 h
  exact cubeToDisc.injective (congrArg (fun p => (p.2 : ℂ)) h')

/-- The characteristic maps of the cells. -/
def cellMap : (n : ℕ) → P.CellIndex n → PartialEquiv (Fin n → ℝ) P.Realisation
  | 0, v =>
    { toFun := fun _ => v.1
      invFun := fun _ => 0
      source := ball 0 1
      target := {v.1}
      map_source' := fun _ _ => rfl
      map_target' := fun _ _ => mem_ball_self one_pos
      left_inv' := fun _ _ => Subsingleton.elim _ _
      right_inv' := fun _ h => h.symm }
  | 1, a => InjOn.toPartialEquiv (edgeMap a) (ball 0 1) fun _ hx _ hy =>
      eq_of_edgeMap_eq hx (ball_subset_closedBall hy)
  | 2, i => InjOn.toPartialEquiv (faceMap i) (ball 0 1) fun _ hx _ hy =>
      eq_of_faceMap_eq hx (ball_subset_closedBall hy)
  | _ + 3, e => e.elim

/-- The open cells. -/
theorem source_cellMap : ∀ n (e : P.CellIndex n), (cellMap n e).source = ball 0 1
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, e => e.elim

/-- The characteristic maps are continuous on the closed cells. -/
theorem continuousOn_cellMap :
    ∀ n (e : P.CellIndex n), ContinuousOn (cellMap n e) (closedBall 0 1)
  | 0, v => continuousOn_const (c := v.1)
  | 1, a => ((continuous_quot_mk.comp (continuous_along _)).comp
      (show Continuous fun y : Fin 1 → ℝ => (y 0 + 1) / 2 by fun_prop)).continuousOn
  | 2, i => by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ?_ fun y => (faceMap_eq y.2).symm
    exact continuous_quot_mk.comp
      ((continuous_sigmaMk (σ := fun _ : ι => closedBall (0 : ℂ) 1)).comp
        (Continuous.subtype_mk (cubeToDisc.continuous.comp continuous_subtype_val) _))
  | _ + 3, e => e.elim

/-- The inverses of the characteristic maps are continuous on the open cells. -/
theorem continuousOn_cellMap_symm :
    ∀ n (e : P.CellIndex n), ContinuousOn (cellMap n e).symm (cellMap n e).target
  | 0, _ => continuousOn_const (c := (0 : Fin 0 → ℝ))
  | 1, a => by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨edgeMap a '' (closedBall 0 1 ∩ C), ?_, ?_⟩
    · let t (y : Fin 1 → ℝ) : ℝ := (y 0 + 1) / 2
      have hS : IsClosed (t '' (closedBall 0 1 ∩ C)) :=
        (((isCompact_closedBall _ _).inter_right hC).image (by fun_prop)).isClosed
      have := isClosed_image_along a.2.choose hS (by
        rintro _ ⟨y, hy, rfl⟩
        exact time_mem_Icc hy.1)
      rwa [image_image] at this
    · ext x
      constructor
      · rintro ⟨hx, hxt⟩
        exact ⟨⟨_, ⟨ball_subset_closedBall ((cellMap 1 a).map_target hxt), hx⟩,
          (cellMap 1 a).right_inv hxt⟩, hxt⟩
      · rintro ⟨⟨y, ⟨hy, hyC⟩, rfl⟩, hxt⟩
        refine ⟨?_, hxt⟩
        rwa [mem_preimage, eq_of_edgeMap_eq ((cellMap 1 a).map_target hxt) hy
          ((cellMap 1 a).right_inv hxt)]
  | 2, i => by
    refine continuousOn_iff'.2 fun U hU => ⟨faceMap i '' (ball 0 1 ∩ U), ?_, ?_⟩
    · let V : Set (closedBall (0 : ℂ) 1) := {z | cubeToDisc.symm z ∈ ball 0 1 ∩ U}
      have hV := isOpen_image_polygon (P := P) i (U := V)
        ((isOpen_ball.inter hU).preimage (cubeToDisc.symm.continuous.comp continuous_subtype_val))
        fun z hz => by
          have := mem_ball_zero_iff.1 hz.1
          rwa [← norm_cubeToDisc, cubeToDisc.apply_symm_apply] at this
      refine (congrArg IsOpen (Set.ext fun x => ⟨?_, ?_⟩)).mpr hV
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, by simpa [V] using hy, (faceMap_eq (ball_subset_closedBall hy.1)).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hz, (faceMap_eq (ball_subset_closedBall hz.1)).trans
          (congrArg (fun w : closedBall (0 : ℂ) 1 => Quot.mk P.Glue ⟨i, w⟩)
            (Subtype.ext (cubeToDisc.apply_symm_apply _)))⟩
    · ext x
      constructor
      · rintro ⟨hx, hxt⟩
        exact ⟨⟨_, ⟨(cellMap 2 i).map_target hxt, hx⟩, (cellMap 2 i).right_inv hxt⟩, hxt⟩
      · rintro ⟨⟨y, ⟨hy, hyU⟩, rfl⟩, hxt⟩
        refine ⟨?_, hxt⟩
        rwa [mem_preimage, eq_of_faceMap_eq ((cellMap 2 i).map_target hxt)
          (ball_subset_closedBall hy) ((cellMap 2 i).right_inv hxt)]
  | _ + 3, e => e.elim

/-- A point inside a face is not on the boundary of a polygon. -/
theorem faceMap_ne {i : P.CellIndex 2} {y : Fin 2 → ℝ} (hy : y ∈ ball 0 1)
    {x : Σ _ : ι, closedBall (0 : ℂ) 1} (hx : ‖(x.2 : ℂ)‖ = 1) : faceMap i y ≠ Quot.mk _ x := by
  intro h
  rw [faceMap_eq (ball_subset_closedBall hy)] at h
  have hy' : ‖cubeToDisc y‖ < 1 := by rwa [norm_cubeToDisc, ← mem_ball_zero_iff]
  have h' := congrArg (fun p => ‖(p.2 : ℂ)‖) ((mk_eq_mk_iff_of_norm_lt hy').1 h)
  exact hy'.ne (h'.trans hx)

/-- The open cells are disjoint. -/
theorem disjoint_cellMap {n m : ℕ} (e : P.CellIndex n) (f : P.CellIndex m) (hnm : n ≤ m)
    (h : (⟨n, e⟩ : Σ n, P.CellIndex n) ≠ ⟨m, f⟩) :
    Disjoint (cellMap n e '' ball 0 1) (cellMap m f '' ball 0 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
  match n, m, e, f, y, hy, z, hz, hzy with
  | 0, 0, v, w, _, _, _, _, hzy =>
    obtain rfl : v = w := Subtype.ext (hzy : w.1 = v.1).symm
    exact h rfl
  | 0, 1, ⟨_, s, rfl⟩, a, _, _, z, hz, hzy => exact mk_along_ne_mk_point (time_mem_Ioo hz) hzy
  | 0, 2, ⟨_, s, rfl⟩, i, _, _, z, hz, hzy => exact faceMap_ne hz (Circle.norm_coe _) hzy
  | 1, 1, a, b, y, hy, z, hz, hzy =>
    obtain ⟨r, hr, hry⟩ := (mk_along_eq_mk_iff (time_mem_Ioo hz)).1 hzy
    obtain ⟨har, -⟩ := eq_of_along_eq (time_mem_Ioo hy)
      (Ioo_subset_Icc_self (time_mem_Ioo hz)) hry
    obtain rfl : a = b := Subtype.ext (a.2.choose_spec.symm.trans
      ((congrArg (fun s : P.Side => s.label.1) har).trans (hr.trans b.2.choose_spec)))
    exact h rfl
  | 1, 2, a, i, y, hy, z, hz, hzy => exact faceMap_ne hz (norm_along _ _) hzy
  | 2, 2, i, j, y, hy, z, hz, hzy =>
    have hzy' : faceMap j z = faceMap i y := hzy
    rw [faceMap_eq (ball_subset_closedBall hz), faceMap_eq (ball_subset_closedBall hy)] at hzy'
    obtain rfl : j = i := congrArg Sigma.fst ((mk_eq_mk_iff_of_norm_lt (by
      rwa [norm_cubeToDisc, ← mem_ball_zero_iff])).1 hzy')
    exact h rfl
  | _ + 3, _, e, _, _, _, _, _, _ => exact e.elim
  | _, _ + 3, _, f, _, _, _, _, _ => exact f.elim

/-- The boundary of a cell lies in finitely many cells of smaller dimension. -/
theorem exists_mapsTo_cellMap : ∀ n (e : P.CellIndex n), ∃ I : ∀ m, Finset (P.CellIndex m),
    MapsTo (cellMap n e) (sphere 0 1) (⋃ (m < n) (f ∈ I m), cellMap m f '' closedBall 0 1)
  | 0, _ => ⟨fun _ => ∅, fun y hy => by
      rw [mem_sphere_zero_iff_norm, Subsingleton.elim y 0, norm_zero] at hy
      exact absurd hy zero_ne_one⟩
  | 1, a => by
    choose r hr using fun b : Bool =>
      exists_along_eq_point a.2.choose (t := cond b 1 0) (by cases b <;> simp)
    let I : ∀ m, Finset (P.CellIndex m)
      | 0 => (finite_range fun b => (⟨_, r b, rfl⟩ : P.CellIndex 0)).toFinset
      | _ + 1 => ∅
    refine ⟨I, fun y hy => ?_⟩
    have h : |y 0| = 1 := by
      rw [mem_sphere_zero_iff_norm] at hy
      refine le_antisymm (hy ▸ norm_le_pi_norm y 0) (hy ▸ ?_)
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => ?_
      rw [Fin.fin_one_eq_zero j, Real.norm_eq_abs]
    obtain ⟨b, hb⟩ : ∃ b : Bool, (y 0 + 1) / 2 = cond b 1 0 := by
      rcases eq_or_eq_neg_of_abs_eq h with h | h
      exacts [⟨true, by norm_num [h]⟩, ⟨false, by norm_num [h]⟩]
    refine mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion₂.2 ⟨⟨_, r b, rfl⟩, ?_, 0, by simp, ?_⟩⟩
    · exact (Finite.mem_toFinset _).2 ⟨b, rfl⟩
    · exact congrArg (Quot.mk _) ((hr b).symm.trans (congrArg _ hb.symm))
  | 2, i => by
    let I : ∀ m, Finset (P.CellIndex m)
      | 1 => (finite_range fun k : Fin (P.word i).length =>
          (⟨_, ⟨i, k⟩, rfl⟩ : P.CellIndex 1)).toFinset
      | 0 | _ + 2 => ∅
    refine ⟨I, fun y hy => ?_⟩
    rw [mem_sphere_zero_iff_norm, ← norm_cubeToDisc] at hy
    have hy' : y ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff, ← norm_cubeToDisc]
      exact hy.le
    obtain ⟨⟨j, k⟩, t, ht, h⟩ := exists_along_eq (P := P) (x := ⟨i, cubeToDisc y, _⟩) hy
    obtain rfl : i = j := congrArg Sigma.fst h
    have hz : (fun _ => 2 * t - 1 : Fin 1 → ℝ) ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    refine mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion₂.2 ⟨⟨_, ⟨i, k⟩, rfl⟩, ?_, _, hz, ?_⟩⟩
    · exact (Finite.mem_toFinset _).2 ⟨k, rfl⟩
    · exact (edgeMap_eq (s := ⟨i, k⟩) rfl hz).trans ((faceMap_eq hy').trans
        (congrArg (Quot.mk _) (h.trans (congrArg (Side.along _) (by ring))))).symm
  | _ + 3, e => e.elim

/-- The points of a polygon lie in its closed face. -/
theorem mk_mem_image_cellMap (i : P.CellIndex 2) (z : closedBall (0 : ℂ) 1) :
    Quot.mk P.Glue ⟨i, z⟩ ∈ cellMap 2 i '' closedBall 0 1 := by
  have hz : cubeToDisc.symm (z : ℂ) ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, ← norm_cubeToDisc, cubeToDisc.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 z.2
  exact ⟨_, hz, (faceMap_eq hz).trans
    (congrArg (fun w : closedBall (0 : ℂ) 1 => Quot.mk P.Glue ⟨i, w⟩)
      (Subtype.ext (cubeToDisc.apply_symm_apply _)))⟩

variable (P)

/-- **The realisation of a polygonal presentation as a CW complex.** Its vertices are the images of
the corners of the polygons, it has an edge for each letter that occurs, and its faces are the
polygons. The characteristic map of an edge runs through the sides with its letter, in the direction
of the letter, and the one of a face is the polygon.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.15.
See more: Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358
Original citation: Lee, Introduction to Topological Manifolds.
See more: standard notion (Gallier, The Classification Theorem for Compact Surfaces, arXiv:0805.0562, Section
5.1)
Convention: a point of the plane is a complex number; characteristic maps start from cubes, as in Mathlib. -/
instance cwComplex : CWComplex (univ : Set P.Realisation) where
  cell := P.CellIndex
  map := cellMap
  source_eq := source_cellMap
  continuousOn := continuousOn_cellMap
  continuousOn_symm := continuousOn_cellMap_symm
  pairwiseDisjoint' := by
    rintro ⟨n, e⟩ - ⟨m, f⟩ - h
    rcases le_total n m with hnm | hnm
    exacts [disjoint_cellMap e f hnm h, (disjoint_cellMap f e hnm h.symm).symm]
  mapsTo' := exists_mapsTo_cellMap
  closed' A _ h := isClosed_of_forall_polygon fun i => by
    have hi := (h 2 i).preimage (continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun _ : ι => closedBall (0 : ℂ) 1) (i := i)))
    refine (congrArg IsClosed (Set.ext fun z => ?_)).mpr hi
    exact ⟨fun hz => ⟨hz, mk_mem_image_cellMap i z⟩, fun hz => hz.1⟩
  union' := eq_univ_of_forall <| by
    rintro ⟨i, z⟩
    exact mem_iUnion₂.2 ⟨2, i, mk_mem_image_cellMap i z⟩

end Published2.PolygonalPresentation

end
