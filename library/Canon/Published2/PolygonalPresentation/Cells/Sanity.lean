import Canon.Published2.PolygonalPresentation.Cells
import Canon.Published3.Surface.PolygonScheme

/-!
# Tests for the cell complex of a surface glued from polygons

* The characteristic map of an edge is the same on all sides with its letter, and the one of a face
  is the polygon.
* The vertices and the edges cover the image of the boundaries of the polygons, and there are no
  cells of dimension three or more.
* A polygon with its sides identified in pairs is the case of one polygon.
* The torus has one vertex, two edges and one face.
-/

namespace Published2.PolygonalPresentation.Tests

open Canon.CubeBall Metric Set Topology

section General

variable {ι L : Type} (P : PolygonalPresentation ι L)

/-- **An edge is run like each side with its letter**, in the direction of the letter. -/
theorem map_edge (s : P.Side) {y : Fin 1 → ℝ} (hy : y ∈ closedBall 0 1) :
    RelCWComplex.map (C := (univ : Set P.Realisation)) 1
        (⟨s.label.1, s, rfl⟩ : {a : L // ∃ s : P.Side, s.label.1 = a}) y =
      Quot.mk _ (s.point (if s.label.2 then (1 + y 0) / 2 else (1 - y 0) / 2)) := by
  refine (edgeMap_eq rfl hy).trans (congrArg (fun t => Quot.mk _ (s.point t)) ?_)
  split_ifs <;> ring

/-- **A face is a polygon.** -/
theorem map_face (i : ι) {y : Fin 2 → ℝ} (hy : y ∈ closedBall 0 1) :
    ∃ z : closedBall (0 : ℂ) 1, (z : ℂ) = cubeToDisc y ∧
      RelCWComplex.map (C := (univ : Set P.Realisation)) 2 i y = Quot.mk _ ⟨i, z⟩ :=
  ⟨_, rfl, faceMap_eq hy⟩

/-- **The image of the boundaries of the polygons** is the union of the vertices and the edges. -/
theorem iUnion_closedCell_le_one :
    ⋃ (n ≤ 1) (e : RelCWComplex.cell (univ : Set P.Realisation) n), RelCWComplex.closedCell n e =
      {x | ∃ z : Σ _ : ι, closedBall (0 : ℂ) 1, ‖(z.2 : ℂ)‖ = 1 ∧ x = Quot.mk _ z} := by
  refine Subset.antisymm ?_ ?_
  · refine iUnion₂_subset fun n hn => iUnion_subset fun e => ?_
    rintro _ ⟨y, -, rfl⟩
    match n, hn, e with
    | 0, _, ⟨_, s, rfl⟩ => exact ⟨_, Circle.norm_coe _, rfl⟩
    | 1, _, a => exact ⟨_, norm_along _ _, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, t, ht, h⟩ := exists_along_eq (P := P) hz
    have hy : (fun _ => 2 * t - 1 : Fin 1 → ℝ) ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    exact mem_iUnion₂.2 ⟨1, le_rfl, mem_iUnion.2 ⟨⟨_, s, rfl⟩, _, hy, (edgeMap_eq rfl hy).trans
      (congrArg (Quot.mk _) ((congrArg s.along (by ring)).trans h.symm))⟩⟩

/-- There are no cells of dimension three or more. -/
theorem isEmpty_cell (n : ℕ) : IsEmpty (RelCWComplex.cell (univ : Set P.Realisation) (n + 3)) :=
  inferInstanceAs (IsEmpty PEmpty)

end General

/-- **The realisation is the surface of the polygon** if there is one polygon with its sides
identified in pairs. -/
theorem nonempty_homeomorph_surface {A : Type} [DecidableEq A] (S : Published3.PolygonScheme A)
    (P : PolygonalPresentation Unit A) (h : P.word () = S.word) :
    Nonempty (P.Realisation ≃ₜ S.Surface) := by
  obtain ⟨w, hw⟩ := P
  obtain rfl : w = fun _ => S.word := funext fun _ => h
  let P : PolygonalPresentation Unit A := ⟨fun _ => S.word, hw⟩
  have hS (r : Fin S.word.length) (t : unitInterval) :
      (⟨(), S.sidePoint r t⟩ : Σ _ : Unit, closedBall (0 : ℂ) 1) =
        Side.along (P := P) ⟨(), r⟩ t := by
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext
      (congrArg (fun u : ℝ => (Circle.exp u : ℂ)) (mul_div_assoc _ _ _))))
  have hglue (z w : closedBall (0 : ℂ) 1) : S.Glued z w ↔ P.Glue ⟨(), z⟩ ⟨(), w⟩ := by
    rw [glue_iff]
    constructor
    · rintro ⟨r, s, t, hrs, rfl, rfl⟩
      exact ⟨⟨(), r⟩, ⟨(), s⟩, hrs, t, t.2, hS r t, hS s t⟩
    · rintro ⟨⟨⟨⟩, r⟩, ⟨⟨⟩, s⟩, hrs, t, ht, hx, hy⟩
      refine ⟨r, s, ⟨t, ht⟩, hrs, ?_, ?_⟩
      · exact eq_of_heq (Sigma.mk.inj (hx.trans (hS r ⟨t, ht⟩).symm)).2
      · exact eq_of_heq (Sigma.mk.inj (hy.trans (hS s ⟨t, ht⟩).symm)).2
  exact ⟨{
    toFun := Quot.map Sigma.snd fun x y hxy => (hglue x.2 y.2).2 hxy
    invFun := Quot.map (fun z => ⟨(), z⟩) fun z w hzw => (hglue z w).1 hzw
    left_inv := by rintro ⟨⟨⟩, x⟩; rfl
    right_inv := by rintro ⟨x⟩; rfl
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_sigma fun _ => continuous_id))
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun _ : Unit => closedBall (0 : ℂ) 1))) }⟩

/-- **The torus has one vertex, two edges and one face.** -/
theorem card_cell_torus (P : PolygonalPresentation Unit (Fin 2))
    (hP : P.word () = [(0, true), (1, true), (0, false), (1, false)]) :
    Nat.card (RelCWComplex.cell (univ : Set P.Realisation) 0) = 1 ∧
      Nat.card (RelCWComplex.cell (univ : Set P.Realisation) 1) = 2 ∧
        Nat.card (RelCWComplex.cell (univ : Set P.Realisation) 2) = 1 := by
  obtain ⟨w, hw⟩ := P
  obtain rfl : w = fun _ => [(0, true), (1, true), (0, false), (1, false)] := funext fun _ => hP
  let P : PolygonalPresentation Unit (Fin 2) := ⟨_, hw⟩
  refine ⟨?_, ?_, Nat.card_unique (α := Unit)⟩
  · let c (k : Fin 4) : P.Realisation := Quot.mk _ (Side.point (P := P) ⟨(), k⟩ 0)
    have hend (k l : Fin 4) (m : ℤ) (h : ((k : ℕ) : ℝ) + 1 = (l : ℕ) + m * 4) :
        Quot.mk P.Glue (Side.point (P := P) ⟨(), k⟩ 1) = c l := by
      refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
      rw [coe_point, coe_point]
      exact (Surface.rim_eq_rim_iff (n := 4) (by norm_num)).2 ⟨m, by rw [h]; simp⟩
    have h0 : c 0 = c 3 := by
      have := Quot.sound (Glue.inverse (P := P) ⟨(), (0 : Fin 4)⟩ ⟨(), (2 : Fin 4)⟩ rfl 0 (by simp))
      rw [sub_zero] at this
      exact this.trans (hend 2 3 0 (by norm_num))
    have h1 : c 1 = c 2 := by
      have := Quot.sound (Glue.inverse (P := P) ⟨(), (0 : Fin 4)⟩ ⟨(), (2 : Fin 4)⟩ rfl 1 (by simp))
      rw [sub_self] at this
      exact (hend 0 1 0 (by simp)).symm.trans this
    have h2 : c 1 = c 0 := by
      have := Quot.sound (Glue.inverse (P := P) ⟨(), (1 : Fin 4)⟩ ⟨(), (3 : Fin 4)⟩ rfl 0 (by simp))
      rw [sub_zero] at this
      exact this.trans (hend 3 0 1 (by norm_num))
    have hc (k : Fin 4) : c k = c 0 := by
      fin_cases k
      exacts [rfl, h2, h1.symm.trans h2, h0.symm]
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨⟨_, ⟨(), (0 : Fin 4)⟩, rfl⟩⟩⟩
    rintro ⟨_, ⟨⟨⟩, k⟩, rfl⟩ ⟨_, ⟨⟨⟩, l⟩, rfl⟩
    exact Subtype.ext ((hc k).trans (hc l).symm)
  · have h : {a : Fin 2 | ∃ s : P.Side, s.label.1 = a} = univ := by
      refine eq_univ_of_forall fun a => ?_
      fin_cases a
      exacts [⟨⟨(), (0 : Fin 4)⟩, rfl⟩, ⟨⟨(), (1 : Fin 4)⟩, rfl⟩]
    exact (Nat.card_congr (Equiv.setCongr h)).trans (by simp)

end Published2.PolygonalPresentation.Tests
