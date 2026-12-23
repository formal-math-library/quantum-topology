/-
Tests for the complex of minimal cut systems and for the cells of Hatcher and Thurston.
-/
import Canon.Lemmas.DAHA.GenusTwo.StandardCurves
import Canon.Lemmas.FurtherNotions.CutComplex.ESurfaces
import Canon.Lemmas.FurtherNotions.CutComplex.Exchange
import Canon.Lemmas.FurtherNotions.CutComplex.Homeomorph
import Canon.Lemmas.FurtherNotions.CutComplex.MinimalSystems
import Canon.Lemmas.Skein.AnnulusStandard
import Canon.Lemmas.Surface.CutSystemCells
import Canon.Surface.CutSystem.FullComplex.Sanity
import Canon.Surface.CutSystem.MoveGraph
import Canon.Surface.CutSystem.Sanity

/-!
# Tests for the complex of minimal cut systems and for the cells of Hatcher and Thurston

* The vertices are, one for one, the minimal cut systems of any e-surface with the underlying
  surface, and have as many curves as the genus.  All these e-surfaces give the same two-cells and,
  if there is boundary, the same edges.  Every edge exchanges a curve for one that meets it once.
* A sphere with holes, such as the annulus, has one vertex, the system without curves.  On a torus
  with one boundary circle three slopes are joined in pairs and bound a two-cell.  On a torus with
  any number of boundary circles some vertices are not joined.
* On the closed torus two slopes are joined when their determinant is one or minus one, and the
  triangles of the Farey graph are two-cells.  Systems that differ in two curves are not joined.
* On closed surfaces of every genus the triangles, squares and hexagons of Harer's three relations
  are two-cells, and homeomorphisms preserve two-cells.
* In every genus the closed paths of three moves bound cells of Hatcher and Thurston, and in genus
  one these are all their cells.  A path of four moves bounds none there.
* In genus two a square and a hexagon are two-cells.  The square and a pentagon bound cells of
  Hatcher and Thurston; a side gone back and forth twice does not.
* A cell has three to five sides.  It may be begun at another vertex, run backwards, and moved by
  homeomorphisms.
* Closed paths of six moves in the shape of Harer's third relation are null-homotopic across two
  squares, a triangle and a pentagon, as is one such path in genus two; cells along them too leave
  homotopy as it is.
* The graph of the minimal cut systems of an e-surface, `FurtherTheory.CutGraph.minimalGraph`, maps
  onto this one if the surface is closed, and on the torus the two have the same edges.  In every
  genus they do by `FurtherNotions.CutComplex.isSBarMove_minimalEquiv_iff`.
-/

namespace Surface.CutSystemSanity

open Topology Set Function

noncomputable section

/-! ### Edges and cells in every genus -/

section Cells

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : ℕ}

/-- Property. A simple move leads from a cut system to a different one, and back. -/
theorem moveGraph_adj {s t : CutSystem X g} :
    (CutSystem.moveGraph X g).Adj s t ↔ s ≠ t ∧ t.IsSimpleMove s :=
  ⟨fun h => ⟨fun e => CutSystem.not_isSimpleMove_self t (e ▸ h), h.symm⟩, fun h => h.2.symm⟩

/-- Non-example. Neither a constant path nor a retraced edge is a cell. -/
theorem short_not_mem_cells (s t : CutSystem X g) :
    ∀ p ∈ CutSystem.cells X g s, p.support ≠ [s] ∧ p.support ≠ [s, t, s] := by
  rintro p (⟨u, v, -, hp⟩ | ⟨u, v, w, -, hp⟩ | ⟨w, -, -, hp⟩) <;> simp [hp]

/-- Property. The path round a pentagon with different consecutive vertices is a cell. -/
theorem isPentagon_mem_cells {s : Fin 5 → CutSystem X g} (h : CutSystem.IsPentagon s)
    (hne : ∀ i, s i ≠ s (i + 1)) :
    ∃ p : SimpleGraph.Walk _ (s 0) (s 0),
      p.support = List.ofFn s ++ [s 0] ∧ p ∈ CutSystem.cells X g (s 0) := by
  have e : ∀ i, (s i).IsSimpleMove (s (i + 1)) := fun i => isPentagon_adj h i (hne i)
  refine ⟨.cons (e 0) (.cons (e 1) (.cons (e 2) (.cons (e 3) (.cons (e 4) .nil)))), ?_, ?_⟩
  · simp [List.ofFn_succ]
  · exact Or.inr (Or.inr ⟨s, h, rfl, by simp [List.ofFn_succ]⟩)

/-- Value. In every genus each closed path of three moves bounds a cell. -/
theorem mem_cells_of_length_eq_three (s : CutSystem X g) :
    {p | p.length = 3} ⊆ CutSystem.cells X g s := by
  intro p hp
  match p, hp with
  | .cons h₁ (.cons h₂ (.cons h₃ .nil)), _ =>
    exact Or.inl ⟨_, _, isTriangle_of_adj h₁ h₂ h₃, rfl⟩

/-- Value. In genus one the cells are the closed paths of three moves and nothing else: on the
torus this is the filled Farey graph. -/
theorem cells_genus_one (s : CutSystem X 1) :
    CutSystem.cells X 1 s = {p | p.length = 3} :=
  Subset.antisymm (fun _ => CutSystem.length_eq_three_of_mem_cells) (mem_cells_of_length_eq_three s)

/-- Property. The boundary of a cell has three, four or five sides, and each side exchanges one
curve for a curve crossing it once, keeping the others. -/
theorem cells_sides {s : CutSystem X g} {p} (hp : p ∈ CutSystem.cells X g s) :
    (p.length = 3 ∨ p.length = 4 ∨ p.length = 5) ∧ ∀ d ∈ p.darts,
      ∃ a ∈ d.fst.curves, ∃ b ∈ d.snd.curves,
        a.intersection b = 1 ∧ d.fst.curves \ {a} = d.snd.curves \ {b} := by
  refine ⟨?_, fun d _ => ?_⟩
  · rcases hp with ⟨t, u, -, h⟩ | ⟨t, u, v, -, h⟩ | ⟨w, -, -, h⟩
    all_goals have := congrArg List.length h; simp [SimpleGraph.Walk.length_support] at this
    · exact Or.inl this
    · exact Or.inr (Or.inl this)
    · exact Or.inr (Or.inr this)
  · obtain ⟨A, a, b, ha, hb, -, hs, ht, h1⟩ := d.adj
    refine ⟨a, hs ▸ mem_insert a A, b, ht ▸ mem_insert b A, h1, ?_⟩
    rw [hs, ht, insert_sdiff_self_of_notMem ha, insert_sdiff_self_of_notMem hb]

/-- Property. The boundary of a cell, begun at its next vertex, bounds a cell. -/
theorem cells_turn {s t : CutSystem X g} {h} {q : SimpleGraph.Walk _ t s}
    (hp : .cons h q ∈ CutSystem.cells X g s) :
    q.concat h ∈ CutSystem.cells X g t := by
  rcases hp with ⟨a, b, hT, e⟩ | ⟨a, b, c, hS, e⟩ | ⟨w, hP, hw, e⟩
  · rw [SimpleGraph.Walk.support_cons, List.cons.injEq] at e
    have ht := q.cons_tail_support.symm
    rw [e.2, List.cons.injEq] at ht
    obtain rfl := ht.1
    exact Or.inl ⟨b, s, (isTriangle_symm hT).1, by simp [SimpleGraph.Walk.support_concat, e.2]⟩
  · rw [SimpleGraph.Walk.support_cons, List.cons.injEq] at e
    have ht := q.cons_tail_support.symm
    rw [e.2, List.cons.injEq] at ht
    obtain rfl := ht.1
    exact Or.inr (Or.inl ⟨b, c, s, (isSquare_adj hS).1, by
      simp [SimpleGraph.Walk.support_concat, e.2]⟩)
  · rw [SimpleGraph.Walk.support_cons] at e
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
      List.cons.injEq] at e
    have ht := q.cons_tail_support.symm
    rw [e.2, List.cons.injEq] at ht
    refine Or.inr (Or.inr ⟨fun i => w (i + 1), isPentagon_rotate hP, ht.1, ?_⟩)
    simp [SimpleGraph.Walk.support_concat, e.2, List.ofFn_succ, hw, ← ht.1]

/-- Property. The boundary of a cell, run backwards, bounds a cell. -/
theorem cells_reverse {s : CutSystem X g} {p} (hp : p ∈ CutSystem.cells X g s) :
    p.reverse ∈ CutSystem.cells X g s := by
  rcases hp with ⟨t, u, hT, e⟩ | ⟨t, u, v, hS, e⟩ | ⟨w, hP, hw, e⟩
  · have h' := (isTriangle_symm (isTriangle_symm (isTriangle_symm hT).2).1).1
    exact Or.inl ⟨u, t, h', by simp [SimpleGraph.Walk.support_reverse, e]⟩
  · obtain ⟨A, x, x', y, y', hA, hs, ht, hu, hv, ix, iy, i1, i2, i3, i4⟩ := hS
    exact Or.inr (Or.inl ⟨v, u, t, ⟨A, y, y', x, x', hA, hs.trans (insert_comm _ _ _),
      hv.trans (insert_comm _ _ _), hu.trans (insert_comm _ _ _), ht.trans (insert_comm _ _ _),
      iy, ix, (intersection_comm _ _).trans i1, (intersection_comm _ _).trans i3,
      (intersection_comm _ _).trans i2, (intersection_comm _ _).trans i4⟩,
      by simp [SimpleGraph.Walk.support_reverse, e]⟩)
  · refine Or.inr (Or.inr ⟨fun i => w (-i), isPentagon_reverse hP, by simpa using hw, ?_⟩)
    simp [SimpleGraph.Walk.support_reverse, e, List.ofFn_succ, hw]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Property. A homeomorphism carries cells to cells. -/
theorem cells_map (h : X ≃ₜ Y) {s : CutSystem X g} {p} (hp : p ∈ CutSystem.cells X g s) :
    p.map ⟨fun u => u.map h, fun hm => isSimpleMove_map h hm⟩ ∈
      CutSystem.cells Y g (s.map h) := by
  have hi := CurveClass.map_injective h
  have hc : ∀ (u : CutSystem X g) {B : Set (CurveClass X)}, u.curves = B →
      (u.map h).curves = CurveClass.map h '' B := fun u B e => e ▸ rfl
  rcases hp with ⟨t, u, ⟨A, x, y, z, hA, hs, ht, hu, i1, i2, i3⟩, e⟩ |
      ⟨t, u, v, ⟨A, x, x', y, y', hA, hs, ht, hu, hv, i⟩, e⟩ |
      ⟨w, ⟨A, x, hA, h0, h1, h2, h3, h4, i1, i2⟩, hw, e⟩
  · refine Or.inl ⟨t.map h, u.map h, ⟨CurveClass.map h '' A, CurveClass.map h x,
      CurveClass.map h y, CurveClass.map h z, by rwa [ncard_image_of_injective _ hi],
      (hc s hs).trans (image_insert_eq ..), (hc t ht).trans (image_insert_eq ..),
      (hc u hu).trans (image_insert_eq ..), ?_, ?_, ?_⟩, by
        rw [SimpleGraph.Walk.support_map, e]; rfl⟩ <;>
    simpa [intersection_map]
  · refine Or.inr (Or.inl ⟨t.map h, u.map h, v.map h, ⟨CurveClass.map h '' A,
      CurveClass.map h x, CurveClass.map h x', CurveClass.map h y, CurveClass.map h y',
      by rwa [ncard_image_of_injective _ hi], ?_, ?_, ?_, ?_, ?_⟩,
      by rw [SimpleGraph.Walk.support_map, e]; rfl⟩)
    · simp [hc s hs, image_insert_eq]
    · simp [hc t ht, image_insert_eq]
    · simp [hc u hu, image_insert_eq]
    · simp [hc v hv, image_insert_eq]
    · simpa [intersection_map] using i
  · refine Or.inr (Or.inr ⟨fun k => (w k).map h, ⟨CurveClass.map h '' A,
      fun k => CurveClass.map h (x k), by rwa [ncard_image_of_injective _ hi],
      ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [hw], by
        rw [SimpleGraph.Walk.support_map, e, List.map_append, List.map_ofFn]; rfl⟩)
    · simp [hc _ h0, image_insert_eq]
    · simp [hc _ h1, image_insert_eq]
    · simp [hc _ h2, image_insert_eq]
    · simp [hc _ h3, image_insert_eq]
    · simp [hc _ h4, image_insert_eq]
    · exact ⟨fun j => (intersection_map ..).trans (i1 j),
        fun j => (intersection_map ..).trans (i2 j)⟩

end Cells

/-! ### Any e-surface with the underlying surface -/

section ESurfaces

open FurtherNotions.CutComplex ESurfaceCutSystemSanity
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [ChartedSpace H X]
  [IsManifold I ∞ X] [ChartedSpace H' X'] [IsManifold I' ∞ X'] {g n : ℕ}

/-- A cut system has the classes of the cuts of any family that represents it. -/
theorem isMinimalWith_mk_iff {Y : ESurface I X} {C : Set (Set X)} (hC : Y.IsCutSystem C)
    {A : Set (CurveClass X)} : IsMinimalWith A (ESurface.CutSystem.mk C hC) ↔
      (ESurface.CutSystem.mk C hC).IsMinimal ∧ A = classes C := by
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨C, hC, rfl, ?_⟩⟩
  · rintro ⟨D, hD, h, rfl⟩
    rw [← classes_eq_of_mk_eq h]
    simp [classes, eq_comm]
  · simp [h, classes, eq_comm]

/-- A homeomorphism of the surfaces maps minimal cut systems to minimal cut systems. -/
theorem isMinimalWith_map (f : X ≃ₜ X') {Y : ESurface I X} (Y' : ESurface I' X')
    {A : Set (CurveClass X)} {t : Y.CutSystem} (h : IsMinimalWith A t) :
    IsMinimalWith (CurveClass.map f '' A) (mapSystem f Y Y' t) := by
  induction t using Quotient.inductionOn with
  | h C =>
    obtain ⟨C, hC⟩ := C
    obtain ⟨hmin, rfl⟩ := (isMinimalWith_mk_iff hC).1 h
    refine (isMinimalWith_mk_iff (isCutSystem_map Y' hC)).2 ⟨?_, ?_⟩
    · rw [isMinimal_mk_iff] at hmin ⊢
      rintro _ ⟨⟨c, hc, rfl⟩, h'⟩
      refine hmin c ⟨hc, ?_⟩
      have := isCutSystem_map (f := f.symm) Y h'
      rw [← mapFamily_sdiff] at this
      simpa [mapFamily, image_image] using this
    · ext a
      constructor
      · rintro ⟨_, ⟨c, hc, hs, rfl⟩, rfl⟩
        exact ⟨f '' c, mem_mapFamily.2 hc, hs.image f.isEmbedding, rfl⟩
      · rintro ⟨_, ⟨c, hc, rfl⟩, hs, rfl⟩
        exact ⟨_, ⟨c, hc, hC.isSimpleClosedCurve c hc, rfl⟩, rfl⟩

/-- The underlying surface of a minimal cut system. -/
theorem isOfType_of_minimalSystem {X : Type*} [TopologicalSpace X] {g : ℕ} :
    ∀ {n : ℕ} (_ : MinimalSystem X g n), IsOfType X g n 0
  | 0, s => CutSystem.isOfType s
  | _ + 1, s => s.2.1

/-- Any two e-surfaces with one underlying surface have minimal cut systems of the same classes. -/
theorem isMinimalWith_refl_map [cs : ChartedSpace H' X] [hm : IsManifold I' ∞ X] {Y : ESurface I X}
    (Y' : ESurface I' X) {A : Set (CurveClass X)} {t : Y.CutSystem} (h : IsMinimalWith A t) :
    IsMinimalWith A (mapSystem (.refl X) Y Y' t) := by
  have h1 := isMinimalWith_map (.refl X) Y' h
  rwa [show CurveClass.map (Homeomorph.refl X) = id from funext CurveClass.map_refl, image_id] at h1

/-- Property. The vertices are the minimal cut systems of any e-surface with the underlying
surface. -/
theorem exists_classes_eq_iff (Y : ESurface I X) (hX : IsOfType X g n 0) {A : Set (CurveClass X)} :
    (∃ s : MinimalSystem X g n, s.classes = A) ↔ ∃ t : Y.CutSystem, IsMinimalWith A t := by
  cases n with
  | zero =>
    have h := Set.ext_iff.1 (range_curves Y hX) A
    refine h.trans ⟨fun ⟨C, hC, hmin, e⟩ => ⟨_, (isMinimalWith_mk_iff hC).2 ⟨hmin, e.symm⟩⟩, ?_⟩
    rintro ⟨t, ht⟩
    induction t using Quotient.inductionOn with
    | h C =>
      obtain ⟨hmin, h⟩ := (isMinimalWith_mk_iff C.2).1 ht
      exact ⟨C.1, C.2, hmin, h.symm⟩
  | succ n =>
    constructor
    · rintro ⟨⟨A, -, cs, hm, Y', t, ht⟩, rfl⟩
      exact ⟨_, isMinimalWith_refl_map Y ht⟩
    · rintro ⟨t, ht⟩
      obtain ⟨cs, hm, ⟨Y'⟩⟩ := exists_eSurface_halfPlane hX
      exact ⟨⟨A, hX, cs, hm, Y', _, isMinimalWith_refl_map Y' ht⟩, rfl⟩

/-- Property. Each e-surface with the underlying surface has just one minimal cut system with the
curves of a given vertex. -/
theorem existsUnique_isMinimalWith (Y : ESurface I X) (s : MinimalSystem X g n) :
    ∃! t : Y.CutSystem, IsMinimalWith s.classes t := by
  have hX := isOfType_of_minimalSystem s
  refine existsUnique_of_exists_of_unique ((exists_classes_eq_iff Y hX).1 ⟨s, rfl⟩) ?_
  rintro t u ⟨ht, C, hC, rfl, h⟩ ⟨hu, D, hD, rfl, h'⟩
  refine mk_eq_mk_of_isMinimal hX hC hD ht hu fun c hc => ?_
  obtain ⟨d, hd, hds, e⟩ := (h.symm.trans h').le ⟨c, hc, hC.isSimpleClosedCurve c hc, rfl⟩
  exact ⟨d, hd, CurveClass.mk_eq_mk_iff.1 e⟩

/-- Property. The two-cells do not depend on the e-surface: each one with the underlying surface
has the same contractible paths. -/
theorem mem_moveGraph_cells_iff (Y : ESurface I X) {s : MinimalSystem X g n}
    {p : (CutSystem.moveGraph X g n).Walk s s} :
    p ∈ (CutSystem.moveGraph X g n).cells s ↔ ∃ (t : Y.CutSystem) (q : (fullComplex Y).Walk t t),
      List.Forall₂ (fun s => IsMinimalWith s.classes) p.support q.support ∧
        SimpleGraph.WalkHomotopic (fullComplex Y).cells q .nil := by
  constructor
  · rintro ⟨cs, hm, Y', t, q, hq, hn⟩
    refine ⟨_, q.map (mapHom (.refl X) Y' Y), ?_, contractible_map Y' Y hn⟩
    rw [SimpleGraph.Walk.support_map, List.forall₂_map_right_iff]
    exact hq.imp fun _ _ h => isMinimalWith_refl_map Y h
  · rintro ⟨t, q, hq, hn⟩
    obtain ⟨cs, hm, ⟨Y'⟩⟩ := exists_eSurface_halfPlane (isOfType_of_minimalSystem s)
    refine ⟨cs, hm, Y', _, q.map (mapHom (.refl X) Y Y'), ?_, contractible_map Y Y' hn⟩
    rw [SimpleGraph.Walk.support_map, List.forall₂_map_right_iff]
    exact hq.imp fun _ _ h => isMinimalWith_refl_map Y' h

/-- Property. On a surface with boundary the edges are the moves between the minimal cut systems of
any e-surface with the underlying surface. -/
theorem boundary_adj_iff (Y : ESurface I X) {s t : MinimalSystem X g (n + 1)} :
    (CutSystem.moveGraph X g (n + 1)).Adj s t ↔ s ≠ t ∧ ∃ u v : Y.CutSystem,
      IsMinimalWith s.classes u ∧ IsMinimalWith t.classes v ∧ (fullComplex Y).Adj u v := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (⟨cs, hm, Y', u, v, hu, hv, h⟩ | ⟨cs, hm, Y', u, v, hu, hv, h⟩)
    · exact ⟨_, _, isMinimalWith_refl_map Y hu, isMinimalWith_refl_map Y hv,
        (mapHom (.refl X) Y' Y).map_adj h⟩
    · exact ⟨_, _, isMinimalWith_refl_map Y hv, isMinimalWith_refl_map Y hu,
        (mapHom (.refl X) Y' Y).map_adj h.symm⟩
  · rintro ⟨u, v, hu, hv, h⟩
    obtain ⟨cs, hm, ⟨Y'⟩⟩ := exists_eSurface_halfPlane (isOfType_of_minimalSystem s)
    exact Or.inl ⟨cs, hm, Y', _, _, isMinimalWith_refl_map Y' hu, isMinimalWith_refl_map Y' hv,
      (mapHom (.refl X) Y Y').map_adj h⟩

/-- The cut systems of an edge between minimal ones exchange a cut for a curve crossing it once. -/
theorem exists_exchange_of_adj {Y : ESurface I X} {A B : Set (CurveClass X)} {u v : Y.CutSystem}
    (hu : IsMinimalWith A u) (hv : IsMinimalWith B v) (h : (fullComplex Y).Adj u v) :
    ∃ (C : Set (Set X)) (c c' : Set X), Y.IsCutSystem C ∧ Y.IsCutSystem (insert c' (C \ {c})) ∧
      c ∈ C ∧ CrossOnce c c' ∧ A = classes C ∧ B = classes (insert c' (C \ {c})) := by
  have key : ∀ {A : Set (CurveClass X)} {s t : Y.CutSystem}, IsMinimalWith A s →
      ¬ FurtherNotions.CutComplexSanity.IsRemoval s t := by
    rintro A s t hs ⟨C, hC, c, hc, rfl, -⟩
    exact (isMinimal_mk_iff hC).1 hs.1 c hc
  obtain ⟨C, hC, c, c', hC', hc, hx, rfl, rfl⟩ :=
    ((FurtherNotions.CutComplexSanity.adj_iff.1 h).resolve_left (key hu)).resolve_left (key hv)
  exact ⟨C, c, c', hC, hC', hc, hx, ((isMinimalWith_mk_iff hC).1 hu).2,
    ((isMinimalWith_mk_iff hC').1 hv).2⟩

/-- Property. On every surface an edge exchanges one curve for a curve that meets it once: what a
simple move does on a closed surface. -/
theorem exists_insert_of_adj {X : Type*} [TopologicalSpace X] {g : ℕ} :
    ∀ {n : ℕ} {s t : MinimalSystem X g n}, (CutSystem.moveGraph X g n).Adj s t →
      ∃ (A : Set (CurveClass X)) (a b : CurveClass X), a ∉ A ∧ b ∉ A ∧ a ≠ b ∧
        s.classes = insert a A ∧ t.classes = insert b A ∧ a.intersection b = 1
  | 0, _, _, h => h
  | n + 1, s, t, h => by
    obtain ⟨cs, hm, ⟨Y⟩⟩ := exists_eSurface_halfPlane (isOfType_of_minimalSystem s)
    obtain ⟨-, u, v, hu, hv, h⟩ := (boundary_adj_iff Y).1 h
    obtain ⟨C, c, c', hC, hC', hc, hx, hs, ht⟩ := exists_exchange_of_adj hu hv h
    have := Y.t2Space
    have hcs := hC.isSimpleClosedCurve c hc
    have hcs' := hC'.isSimpleClosedCurve c' (mem_insert _ _)
    obtain ⟨A, hA, hAc⟩ := exists_annulus Y hcs' (hC'.disjoint_boundary c' (mem_insert _ _))
    have h1 : (CurveClass.mk c hcs).intersection (CurveClass.mk c' hcs') = 1 := by
      refine le_antisymm (geometricIntersection_le_one_of_crossOnce hx) ?_
      have := FurtherTheory.CurveSurgery.one_le_geometricIntersection_of_crossOnce hA hcs (hAc ▸ hx)
      rwa [hAc] at this
    have hd : ∀ {x y : Set X} (hx : IsSimpleClosedCurve x) (hy : IsSimpleClosedCurve y),
        Disjoint x y → (CurveClass.mk x hx).intersection (CurveClass.mk y hy) = 0 :=
      fun _ _ h => geometricIntersection_eq_zero_of_disjoint_self h
    have hne : c' ∉ C \ {c} := fun hm =>
      not_crossOnce_of_disjoint
        (hC.pairwise_disjoint hc hm.1 fun e => hm.2 e.symm) hx
    refine ⟨classes (C \ {c}), CurveClass.mk c hcs, CurveClass.mk c' hcs', ?_, ?_, ?_, ?_, ?_, h1⟩
    · rintro ⟨d, hd', hds, e⟩
      rw [← e, hd hds hcs' (hC'.pairwise_disjoint (mem_insert_of_mem _ hd') (mem_insert _ _)
        fun e => hne (e ▸ hd'))] at h1
      exact zero_ne_one h1
    · rintro ⟨d, hd', hds, e⟩
      rw [← e, hd hcs hds (hC.pairwise_disjoint hc hd'.1 fun e => hd'.2 e.symm)] at h1
      exact zero_ne_one h1
    · exact fun e => FurtherTheory.CurveSurgery.not_isotopic_of_crossOnce hA (hAc ▸ hx)
        (hAc ▸ CurveClass.mk_eq_mk_iff.1 e.symm)
    · rw [hs, ← classes_insert hcs, insert_sdiff_singleton, insert_eq_of_mem hc]
    · rw [ht, classes_insert hcs']

/-- A minimal cut system is determined by its curves. -/
theorem classes_injective {X : Type*} [TopologicalSpace X] {g : ℕ} :
    ∀ {n : ℕ}, Injective (MinimalSystem.classes : MinimalSystem X g n → Set (CurveClass X))
  | 0 => fun _ _ h => CutSystem.ext h
  | _ + 1 => fun _ _ h => Subtype.ext h

/-- Value. A vertex has as many curves as the genus. -/
theorem ncard_classes {X : Type*} [TopologicalSpace X] {g : ℕ} :
    ∀ {n : ℕ} (s : MinimalSystem X g n), s.classes.ncard = g
  | 0, s => CutSystem.ncard_curves s
  | _ + 1, ⟨A, hX, _, _, Y, t, ht⟩ => by
    change A.ncard = g
    obtain ⟨hmin, C, hC, rfl, -⟩ := id ht
    obtain ⟨c, rfl, hd, hconn⟩ := exists_eq_range_of_isMinimal hX hC hmin
    have hc := fun i => hC.isSimpleClosedCurve _ (mem_range_self i)
    have hi := curveClass_injective hX hc
      (fun i x hx => isPlanarAt_of_mem_cut hC (mem_range_self i) hx) hd hconn
    rw [((isMinimalWith_mk_iff hC).1 ht).2, classes_range hc, ← image_univ,
      ncard_image_of_injective _ hi, ncard_univ, Nat.card_fin]

/-- Property. A surface has vertices for its own genus and number of boundary circles only. -/
theorem minimalSystem_type {X : Type*} [TopologicalSpace X] {g g' n n' : ℕ}
    (s : MinimalSystem X g n) (t : MinimalSystem X g' n') : g = g' ∧ n = n' :=
  have hs := isOfType_of_minimalSystem s
  have ht := isOfType_of_minimalSystem t
  ⟨hs.genus_unique ht, hs.boundaryCount_unique ht⟩

/-! ### Surfaces with boundary -/

/-- Value. A sphere with holes has one vertex, the system without curves. -/
theorem planar_existsUnique {X : Type*} [TopologicalSpace X] {n : ℕ} (hX : IsOfType X 0 n 0) :
    ∃ s : MinimalSystem X 0 n, s.classes = ∅ ∧ ∀ t, t = s := by
  obtain ⟨_, _, ⟨Y⟩⟩ := exists_eSurface_halfPlane hX
  have h0 := isCutSystem_empty Y hX
  have h : ∀ A, (∃ s : MinimalSystem X 0 n, s.classes = A) ↔ A = ∅ := fun A => by
    rw [exists_classes_eq_iff Y hX]
    constructor
    · rintro ⟨t, ht⟩
      obtain rfl := (isMinimal_iff_of_isCutSystem_empty h0).1 ht.1
      rw [((isMinimalWith_mk_iff h0).1 ht).2]
      simp [classes]
    · rintro rfl
      exact ⟨_, (isMinimalWith_mk_iff h0).2
        ⟨(isMinimal_iff_of_isCutSystem_empty h0).2 rfl, by simp [classes]⟩⟩
  obtain ⟨s, hs⟩ := (h ∅).2 rfl
  exact ⟨s, hs, fun t => classes_injective (((h _).1 ⟨t, rfl⟩).trans hs.symm)⟩

/-- Example. The annulus has two boundary circles and one vertex, the system without curves. -/
theorem annulus_existsUnique :
    ∃ s : MinimalSystem (Circle × unitInterval) 0 2, s.classes = ∅ ∧ ∀ t, t = s :=
  planar_existsUnique isOfType_cylinder

/-- A cut system of one cut is minimal if another cut crosses it once. -/
theorem isMinimalWith_singleton {Y : ESurface I X} {a b : Set X} (ha : Y.IsCutSystem {a})
    (hb : Y.IsCutSystem {b}) (hab : CrossOnce a b) :
    IsMinimalWith {CurveClass.mk a (ha.isSimpleClosedCurve a rfl)}
      (ESurface.CutSystem.mk {a} ha) := by
  refine (isMinimalWith_mk_iff ha).2 ⟨(isMinimal_mk_iff ha).2 ?_, ?_⟩
  · rintro _ ⟨rfl, h0⟩
    rw [sdiff_self] at h0
    exact not_crossOnce h0 (ha.isSimpleClosedCurve _ rfl) (hb.isSimpleClosedCurve b rfl) hab
  · ext x
    simp [classes, ha.isSimpleClosedCurve a rfl, eq_comm]

/-- Property. On a surface with boundary two cut systems of one cut are joined if the two cuts cross
once. -/
theorem boundary_adj_singleton (Y : ESurface I X) {a b : Set X} (ha : Y.IsCutSystem {a})
    (hb : Y.IsCutSystem {b}) (hab : CrossOnce a b) {s t : MinimalSystem X g (n + 1)}
    (hs : s.classes = {CurveClass.mk a (ha.isSimpleClosedCurve a rfl)})
    (ht : t.classes = {CurveClass.mk b (hb.isSimpleClosedCurve b rfl)}) :
    (CutSystem.moveGraph X g (n + 1)).Adj s t := by
  have h := FurtherNotions.CutComplexSanity.adj_singleton ha hb hab
  refine (boundary_adj_iff Y).2 ⟨fun e => h.ne ?_, _, _, hs ▸ isMinimalWith_singleton ha hb hab,
    ht ▸ isMinimalWith_singleton hb ha hab.symm, h⟩
  have h1 := CurveClass.mk_eq_mk_iff.1
    (singleton_injective (hs.symm.trans ((congrArg _ e).trans ht)))
  exact Quotient.sound (show IsotopicWithCompactSupport _ _ by simpa using h1)

/-- Example. On a torus with one boundary circle there are three vertices joined in pairs, and the
path round them bounds a two-cell. -/
theorem exists_boundary_triangle : ∃ (F : Type) (_ : TopologicalSpace F)
    (s t u : MinimalSystem F 1 1) (p : (CutSystem.moveGraph F 1 1).Walk s s),
      p.support = [s, t, u, s] ∧ p ∈ (CutSystem.moveGraph F 1 1).cells s := by
  obtain ⟨F, _, _, _, Y, a, b, c, hF, ha, hb, hc, hab, hbc, hca⟩ := exists_triple 1
  have va := isMinimalWith_singleton ha hb hab
  have vb := isMinimalWith_singleton hb hc hbc
  have vc := isMinimalWith_singleton hc ha hca
  obtain ⟨s, hs⟩ := (exists_classes_eq_iff Y hF).2 ⟨_, va⟩
  obtain ⟨t, ht⟩ := (exists_classes_eq_iff Y hF).2 ⟨_, vb⟩
  obtain ⟨u, hu⟩ := (exists_classes_eq_iff Y hF).2 ⟨_, vc⟩
  refine ⟨F, _, s, t, u, .cons (boundary_adj_singleton Y ha hb hab hs ht)
    (.cons (boundary_adj_singleton Y hb hc hbc ht hu)
      (.cons (boundary_adj_singleton Y hc ha hca hu hs) .nil)), rfl, ?_⟩
  obtain ⟨q, hq, h⟩ :=
    Supplements.CutComplexSanity.oneHole_triangle_mem_cells hF ha hb hc hab hbc hca
  exact (mem_moveGraph_cells_iff Y).2 ⟨_, q.mapLe (Supplements.CutComplex.cutComplex_le Y),
    (SimpleGraph.Walk.support_mapLe_eq_support _ q).trans hq ▸ .cons (hs ▸ va) (.cons (ht ▸ vb)
      (.cons (hu ▸ vc) (.cons (hs ▸ va) .nil))), .of_mem (Or.inl ⟨q, h, rfl⟩)⟩

/-- Non-example. On a torus with boundary circles there are two vertices that are not joined. -/
theorem exists_boundary_not_adj (n : ℕ) : ∃ (F : Type) (_ : TopologicalSpace F)
    (s t : MinimalSystem F 1 (n + 1)), s ≠ t ∧ ¬ (CutSystem.moveGraph F 1 (n + 1)).Adj s t := by
  obtain ⟨F, _, _, _, Y, a, b, hF, h0, ha, hb, hne, hx⟩ := exists_not_crossOnce (n + 1)
  have key : ∀ {a : Set F} (ha : Y.IsCutSystem {a}), ∃ s : MinimalSystem F 1 (n + 1),
      s.classes = {CurveClass.mk a (ha.isSimpleClosedCurve a rfl)} := fun {a} ha =>
    (exists_classes_eq_iff Y hF).2 ⟨_, (isMinimalWith_mk_iff ha).2 ⟨(isMinimal_mk_iff ha).2 (by
      rintro _ ⟨rfl, h⟩
      exact h0 (by simpa using h)), by
        ext
        simp [classes, ha.isSimpleClosedCurve a rfl, eq_comm]⟩⟩
  obtain ⟨s, hs⟩ := key ha
  obtain ⟨t, ht⟩ := key hb
  refine ⟨F, _, s, t, ?_, fun h => ?_⟩
  · rintro rfl
    exact hne (CurveClass.mk_eq_mk_iff.1 (singleton_injective (hs.symm.trans ht)))
  · obtain ⟨-, u, v, hu, hv, h⟩ := (boundary_adj_iff Y).1 h
    obtain ⟨C, c, c', hC, hC', hc, hcc, hs', ht'⟩ := exists_exchange_of_adj hu hv h
    have h1 : CurveClass.mk c (hC.isSimpleClosedCurve c hc) ∈ s.classes := hs' ▸ ⟨c, hc, _, rfl⟩
    have h2 : CurveClass.mk c' (hC'.isSimpleClosedCurve c' (mem_insert _ _)) ∈ t.classes :=
      ht' ▸ ⟨c', mem_insert _ _, _, rfl⟩
    rw [hs] at h1
    rw [ht] at h2
    exact hx c c' (CurveClass.mk_eq_mk_iff.1 h1).symm (CurveClass.mk_eq_mk_iff.1 h2).symm hcc

end ESurfaces

/-! ### Two-cells from the relations among all cut systems -/

section Relations

open FurtherNotions.CutComplex
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] {g : ℕ}

/-- Property. A homeomorphism of the surface carries two-cells to two-cells. -/
theorem moveGraph_cells_map (h : X ≃ₜ X) {s : CutSystem X g}
    {p : (CutSystem.moveGraph X g).Walk s s} (hp : p ∈ (CutSystem.moveGraph X g).cells s) :
    p.map (⟨fun u => u.map h, fun hm => isSimpleMove_map h hm⟩ :
      (CutSystem.moveGraph X g).toSimpleGraph →g (CutSystem.moveGraph X g).toSimpleGraph) ∈
        (CutSystem.moveGraph X g).cells (s.map h) := by
  obtain ⟨_, _, Y, t, q, hq, hn⟩ := hp
  refine ⟨_, _, Y, _, q.map (mapHom h Y Y), ?_, contractible_map Y Y hn⟩
  refine (SimpleGraph.Walk.support_map _ p).symm ▸ (SimpleGraph.Walk.support_map _ q).symm ▸ ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hq.imp fun _ _ h' => isMinimalWith_map h Y h'

/-- Value, the filled Farey graph. Three curves of a closed torus that cross each other once bound
a two-cell. -/
theorem torus_triangle_mem_moveGraph_cells (hX : IsOfType X 1 0 0) {a b c : Set X}
    (ha : IsSimpleClosedCurve a) (ha' : IsConnected aᶜ) (hb : IsSimpleClosedCurve b)
    (hb' : IsConnected bᶜ) (hc : IsSimpleClosedCurve c) (hc' : IsConnected cᶜ)
    (hab : CrossOnce a b) (hbc : CrossOnce b c) (hca : CrossOnce c a) :
    ∃ p : (CutSystem.moveGraph X 1).Walk (single hX a ha ha') (single hX a ha ha'),
      p.support = [single hX a ha ha', single hX b hb hb', single hX c hc hc',
        single hX a ha ha'] ∧ p ∈ (CutSystem.moveGraph X 1).cells (single hX a ha ha') := by
  have hadj : ∀ {x y : Set X} (hx : IsSimpleClosedCurve x) (hx' : IsConnected xᶜ)
      (hy : IsSimpleClosedCurve y) (hy' : IsConnected yᶜ), CrossOnce x y →
      (CutSystem.moveGraph X 1).Adj (single hX x hx hx') (single hX y hy hy') := by
    intro x y hx hx' hy hy' h
    obtain ⟨h1, hne⟩ :=
      FurtherTheory.CurveSurgery.geometricIntersection_eq_one_of_crossOnce hX hx hy h
    exact ⟨∅, CurveClass.mk x hx, CurveClass.mk y hy, notMem_empty _, notMem_empty _, hne,
      (LawfulSingleton.insert_empty_eq _).symm, (LawfulSingleton.insert_empty_eq _).symm, h1⟩
  refine ⟨.cons (hadj ha ha' hb hb' hab) (.cons (hadj hb hb' hc hc' hbc)
    (.cons (hadj hc hc' ha ha' hca) .nil)), rfl, ?_⟩
  obtain ⟨_, _, ⟨Y⟩⟩ := exists_eSurface hX
  have hY : ∀ {x : Set X}, IsSimpleClosedCurve x → IsConnected xᶜ → Y.IsCutSystem {x} := by
    intro x h h'
    have := isCutSystem_range Y hX (c := fun _ : Fin 1 => x) (fun _ => h) Subsingleton.pairwise
      (by rwa [iUnion_const])
    rwa [range_const] at this
  have hcuts : ∀ {x y : Set X} (h : IsSimpleClosedCurve x) (h' : IsConnected xᶜ),
      IsSimpleClosedCurve y → IsConnected yᶜ → CrossOnce x y →
      IsMinimalWith (single hX x h h').curves (ESurface.CutSystem.mk {x} (hY h h')) :=
    fun h h' k k' hx => isMinimalWith_singleton (hY h h') (hY k k') hx
  obtain ⟨q, hq, hn⟩ := FurtherNotions.CutComplexSanity.torus_triangle_contractible hX (hY ha ha')
    (hY hb hb') (hY hc hc') hab hbc hca
  exact (mem_moveGraph_cells_iff Y).2 ⟨_, q, hq ▸ .cons (hcuts ha ha' hb hb' hab)
    (.cons (hcuts hb hb' hc hc' hbc) (.cons (hcuts hc hc' ha ha' hca)
      (.cons (hcuts ha ha' hb hb' hab) .nil))), hn⟩

/-- Curves that make up a cut system of a surface of genus `g`. -/
structure IsCutSet (g : ℕ) (C : Set (Set X)) : Prop where
  finite : C.Finite
  ncard_eq : C.ncard = g
  isSimpleClosedCurve : ∀ c ∈ C, IsSimpleClosedCurve c
  disjoint : C.Pairwise Disjoint
  isConnected_compl : IsConnected (⋃₀ C)ᶜ

namespace IsCutSet

variable {B C D : Set (Set X)} {a b : Set X}

/-- The curves in some order. -/
theorem exists_range (h : IsCutSet g C) : ∃ c : Fin g → Set X, range c = C ∧
    (∀ i, IsSimpleClosedCurve (c i)) ∧ Pairwise (Disjoint on c) ∧ IsConnected (⋃ i, c i)ᶜ := by
  have := h.finite.to_subtype
  let e : C ≃ Fin g := Finite.equivFinOfCardEq h.ncard_eq
  have hr : range (fun i => (e.symm i : Set X)) = C := by
    rw [show (fun i => (e.symm i : Set X)) = Subtype.val ∘ e.symm from rfl,
      e.symm.surjective.range_comp, Subtype.range_coe]
  refine ⟨fun i => e.symm i, hr, fun i => h.isSimpleClosedCurve _ (e.symm i).2,
    fun i j hij => h.disjoint (e.symm i).2 (e.symm j).2
      (Subtype.val_injective.ne (e.symm.injective.ne hij)), ?_⟩
  rw [← sUnion_range, hr]
  exact h.isConnected_compl

/-- They are a cut system of every e-surface with this underlying surface. -/
theorem isCutSystem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I ∞ X]
    (h : IsCutSet g C) (hX : IsOfType X g 0 0) (Y : ESurface I X) : Y.IsCutSystem C := by
  obtain ⟨c, rfl, hc, hd, hconn⟩ := h.exists_range
  exact isCutSystem_range Y hX hc hd hconn

/-- The cut system of such curves. -/
def system (h : IsCutSet g C) (hX : IsOfType X g 0 0) : CutSystem X g where
  curves := classes C
  isOfType := hX
  ncard_curves := by
    obtain ⟨c, rfl, hc, hd, hconn⟩ := h.exists_range
    rw [classes_range hc]
    exact (ofCurves hX c hc hd hconn).ncard_curves
  exists_curves := by
    obtain ⟨c, rfl, hc, hd, hconn⟩ := h.exists_range
    exact ⟨c, hc, hd, hconn, classes_range hc⟩

/-- It has the same curves in an e-surface. -/
theorem hasClasses {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I ∞ X]
    (h : IsCutSet g C) (hX : IsOfType X g 0 0) (Y : ESurface I X) :
    IsMinimalWith (h.system hX).curves (ESurface.CutSystem.mk C (h.isCutSystem hX Y)) := by
  obtain ⟨c, rfl, -⟩ := id h.exists_range
  exact (isMinimalWith_mk_iff _).2 ⟨isMinimal_range hX _, rfl⟩

/-- Different curves are not isotopic. -/
theorem eq_of_mk_eq (h : IsCutSet g C) (hX : IsOfType X g 0 0) (ha : a ∈ C) (hb : b ∈ C)
    {ha' : IsSimpleClosedCurve a} {hb' : IsSimpleClosedCurve b}
    (e : CurveClass.mk a ha' = CurveClass.mk b hb') : a = b := by
  obtain ⟨c, rfl, hc, hd, hconn⟩ := h.exists_range
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact congrArg c
    (FurtherTheory.CurveSurgery.curveClass_injective hX hc hd hconn.isPreconnected e)

/-- Some of the curves have as many isotopy classes. -/
theorem ncard_classes (h : IsCutSet g C) (hX : IsOfType X g 0 0) (hB : B ⊆ C) :
    (classes B).ncard = B.ncard :=
  .symm <| ncard_congr (fun c hc => CurveClass.mk c (h.isSimpleClosedCurve c (hB hc)))
    (fun c hc => ⟨c, hc, _, rfl⟩) (fun _ _ hc hd e => h.eq_of_mk_eq hX (hB hc) (hB hd) e)
    fun _ ⟨c, hc, _, e⟩ => ⟨c, hc, e⟩

/-- A curve that crosses one of them once is none of the others. -/
theorem notMem (h : IsCutSet g (insert b B)) (hab : CrossOnce a b) : a ∉ B := fun ha =>
  not_crossOnce_of_disjoint (h.disjoint (mem_insert_of_mem b ha) (mem_insert b B)
    fun e => not_crossOnce_self a (e ▸ hab)) hab

/-- Property. To exchange a curve of a cut system for one that crosses it once is to go along an
edge. -/
theorem adj (h : IsCutSet g C) (h' : IsCutSet g D) (hX : IsOfType X g 0 0) (hab : CrossOnce a b)
    (hC : C = insert a B) (hD : D = insert b B) :
    (CutSystem.moveGraph X g).Adj (h.system hX) (h'.system hX) := by
  subst hC hD
  obtain ⟨h1, hne⟩ := FurtherTheory.CurveSurgery.geometricIntersection_eq_one_of_crossOnce hX
    (h.isSimpleClosedCurve a (mem_insert a B)) (h'.isSimpleClosedCurve b (mem_insert b B)) hab
  refine ⟨classes B, _, _, ?_, ?_, hne, classes_insert _ B, classes_insert _ B, h1⟩
  · rintro ⟨c, hc, _, e⟩
    exact h'.notMem hab (h.eq_of_mk_eq hX (mem_insert_of_mem a hc) (mem_insert a B) e ▸ hc)
  · rintro ⟨c, hc, _, e⟩
    exact h.notMem hab.symm (h'.eq_of_mk_eq hX (mem_insert_of_mem b hc) (mem_insert b B) e ▸ hc)

/-- Property. Any curve that crosses one curve of a cut system once and misses the others may take
its place. -/
theorem exchange (h : IsCutSet g C) (hX : IsOfType X g 0 0) (hb : IsSimpleClosedCurve b)
    (hab : CrossOnce a b) (hm : ∀ c ∈ B, Disjoint b c) (hC : C = insert a B)
    (hD : D = insert b B) : IsCutSet g D := by
  subst hC hD
  have := hX.t2Space
  have ha : a ∉ B := fun h => not_crossOnce_of_disjoint (hm a h).symm hab
  have hB : B.Finite := h.finite.subset (subset_insert a B)
  refine ⟨hB.insert b, ?_, ?_, ?_, ?_⟩
  · rw [ncard_insert_of_notMem (notMem_of_disjoint hb hm) hB, ← ncard_insert_of_notMem ha hB,
      h.ncard_eq]
  · exact forall_mem_insert.2 ⟨hb, fun c hc => h.isSimpleClosedCurve c (mem_insert_of_mem a hc)⟩
  · exact (h.disjoint.mono (subset_insert a B)).insert fun c hc _ => ⟨hm c hc, (hm c hc).symm⟩
  · have h1 := h.isConnected_compl
    rw [sUnion_insert, union_comm] at h1 ⊢
    refine isConnected_compl_exchange hX.isPlanarAt_of_closed ?_
      (h.isSimpleClosedCurve a (mem_insert a B)) hb (disjoint_sUnion_left.2 fun c hc =>
        h.disjoint (mem_insert_of_mem a hc) (mem_insert a B) fun e => ha (e ▸ hc))
      (disjoint_sUnion_left.2 fun c hc => (hm c hc).symm) hab h1.isPreconnected
    rw [sUnion_eq_biUnion]
    exact hB.isClosed_biUnion fun c hc =>
      (h.isSimpleClosedCurve c (mem_insert_of_mem a hc)).isCompact.isClosed

end IsCutSet

/-- Value, Harer's first relation. In every genus three curves in a torus with one hole that cross
each other once are exchanged in turn along the boundary of a two-cell. -/
theorem triangle_mem_moveGraph_cells (hX : IsOfType X g 0 0) {a b c U : Set X} {D : Set (Set X)}
    (ha : IsCutSet g (insert a D)) (hb : IsCutSet g (insert b D)) (hc : IsCutSet g (insert c D))
    (hab : CrossOnce a b) (hbc : CrossOnce b c) (hca : CrossOnce c a) (hU : IsOpen U)
    (hT : IsOfType U 1 0 1) (hf : IsSimpleClosedCurve (frontier U)) (hsub : a ∪ b ∪ c ⊆ U)
    (hD : ∀ d ∈ D, Disjoint (closure U) d) :
    ∃ p : (CutSystem.moveGraph X g).Walk (ha.system hX) (ha.system hX),
      p.support = [ha.system hX, hb.system hX, hc.system hX, ha.system hX] ∧
        p ∈ (CutSystem.moveGraph X g).cells _ := by
  refine ⟨.cons (ha.adj hb hX hab rfl rfl) (.cons (hb.adj hc hX hbc rfl rfl)
    (.cons (hc.adj ha hX hca rfl rfl) .nil)), rfl, ?_⟩
  obtain ⟨_, _, ⟨Y⟩⟩ := exists_eSurface hX
  obtain ⟨q, hq, hn⟩ := FurtherNotions.CutComplexSanity.triangle_contractible hX
    (ha.isCutSystem hX Y) (hb.isCutSystem hX Y) (hc.isCutSystem hX Y) hab hbc hca hU hT hf hsub (by
      rw [FurtherNotions.CutComplexSanity.boundary_eq_empty Y hX, empty_union]
      exact disjoint_sUnion_right.2 hD)
  exact (mem_moveGraph_cells_iff Y).2 ⟨_, q, hq ▸ .cons (ha.hasClasses hX Y)
    (.cons (hb.hasClasses hX Y) (.cons (hc.hasClasses hX Y) (.cons (ha.hasClasses hX Y) .nil))), hn⟩

/-- Value, Harer's second relation. In every genus two exchanges of curves that do not meet may be
made in either order: the closed path of the four moves is a two-cell, and one of Hatcher and
Thurston too. -/
theorem square_mem_moveGraph_cells (hX : IsOfType X g 0 0) {a a' b b' : Set X} {D : Set (Set X)}
    (h₀ : IsCutSet g (insert a (insert b D))) (h₁ : IsCutSet g (insert a' (insert b D)))
    (h₂ : IsCutSet g (insert a' (insert b' D))) (h₃ : IsCutSet g (insert a (insert b' D)))
    (ha : CrossOnce a a') (hb : CrossOnce b b') :
    ∃ p : (CutSystem.moveGraph X g).Walk (h₀.system hX) (h₀.system hX),
      p.support = [h₀.system hX, h₁.system hX, h₂.system hX, h₃.system hX, h₀.system hX] ∧
        p ∈ (CutSystem.moveGraph X g).cells _ ∧ p ∈ CutSystem.cells X g _ := by
  refine ⟨.cons (h₀.adj h₁ hX ha rfl rfl) (.cons (h₁.adj h₂ hX hb (insert_comm ..) (insert_comm ..))
    (.cons (h₂.adj h₃ hX ha.symm rfl rfl) (.cons (h₃.adj h₀ hX hb.symm (insert_comm ..)
      (insert_comm ..)) .nil))), rfl, ?_, ?_⟩
  · obtain ⟨_, _, ⟨Y⟩⟩ := exists_eSurface hX
    obtain ⟨q, hq, hn⟩ := FurtherNotions.CutComplexSanity.square_contractible hX (h₀.isCutSystem hX Y)
      (h₁.isCutSystem hX Y) (h₂.isCutSystem hX Y) (h₃.isCutSystem hX Y) ha hb
    have k₀ := h₀.hasClasses hX Y
    exact (mem_moveGraph_cells_iff Y).2 ⟨_, q, hq ▸ .cons k₀ (.cons (h₁.hasClasses hX Y)
      (.cons (h₂.hasClasses hX Y) (.cons (h₃.hasClasses hX Y) (.cons k₀ .nil)))), hn⟩
  · have i0 : ∀ {x y : Set X} (hx : IsSimpleClosedCurve x) (hy : IsSimpleClosedCurve y),
        Disjoint x y → (CurveClass.mk x hx).intersection (CurveClass.mk y hy) = 0 :=
      fun _ _ h => geometricIntersection_eq_zero_of_disjoint_self h
    have i1 : ∀ {x y : Set X} (hx : IsSimpleClosedCurve x) (hy : IsSimpleClosedCurve y),
        CrossOnce x y → (CurveClass.mk x hx).intersection (CurveClass.mk y hy) = 1 := fun hx hy h =>
      (FurtherTheory.CurveSurgery.geometricIntersection_eq_one_of_crossOnce hX hx hy h).1
    have na := h₁.notMem ha
    have nb : b ∉ insert a D := IsCutSet.notMem (insert_comm a b' D ▸ h₃) hb
    have hD : (classes D).ncard + 2 = g := by
      have hf := h₀.finite.subset (subset_insert a _)
      rw [h₀.ncard_classes hX ((subset_insert b D).trans (subset_insert a _)), ← h₀.ncard_eq,
        ncard_insert_of_notMem na hf, ncard_insert_of_notMem (fun h => nb (mem_insert_of_mem a h))
          (hf.subset (subset_insert b D))]
    have cl : ∀ {x y : Set X} (hx : IsSimpleClosedCurve x) (hy : IsSimpleClosedCurve y),
        classes (insert x (insert y D)) = insert (.mk x hx) (insert (.mk y hy) (classes D)) :=
      fun hx hy => (classes_insert hx _).trans (congrArg _ (classes_insert hy D))
    have sa := h₀.isSimpleClosedCurve a (by simp)
    have sb := h₀.isSimpleClosedCurve b (by simp)
    have sa' := h₂.isSimpleClosedCurve a' (by simp)
    have sb' := h₂.isSimpleClosedCurve b' (by simp)
    exact Or.inr (Or.inl ⟨h₁.system hX, h₂.system hX, h₃.system hX, ⟨classes D, .mk a sa,
      .mk a' sa', .mk b sb, .mk b' sb', hD, cl _ _, cl _ _, cl _ _, cl _ _, i1 _ _ ha, i1 _ _ hb,
      i0 _ _ (h₀.disjoint (by simp) (by simp) fun e => na (Or.inl e)),
      i0 _ _ (h₃.disjoint (by simp) (by simp) fun e => h₂.notMem ha (Or.inl e)),
      i0 _ _ (h₁.disjoint (by simp) (by simp) fun e => h₀.notMem ha.symm (Or.inl e)),
      i0 _ _ (h₂.disjoint (by simp) (by simp) fun e => h₃.notMem ha.symm (Or.inl e))⟩, rfl⟩)

/-- Value, Harer's third relation. In every genus six exchanges lead through three disjoint curves
`a 0`, `a 1`, `a 2`, two at a time, by way of curves `a' i` that cross two of them once.  Their
closed path is a two-cell. -/
theorem hexagon_mem_moveGraph_cells (hX : IsOfType X g 0 0) {a a' : Fin 3 → Set X}
    {D : Set (Set X)} (h : ∀ i, IsCutSet g (insert (a i) (insert (a (i + 1)) D)))
    (h' : ∀ i, IsCutSet g (insert (a' i) (insert (a i) D)))
    (hx : ∀ i j, i ≠ j → CrossOnce (a' i) (a j)) :
    ∃ p : (CutSystem.moveGraph X g).Walk ((h 0).system hX) ((h 0).system hX),
      p.support = [(h 0).system hX, (h' 1).system hX, (h 1).system hX, (h' 2).system hX,
        (h 2).system hX, (h' 0).system hX, (h 0).system hX] ∧
        p ∈ (CutSystem.moveGraph X g).cells _ := by
  have m := fun i => (h i).adj (h' (i + 1)) hX (hx (i + 1) i (by simp)).symm rfl rfl
  have m' := fun i => (h' i).adj (h i) hX (hx i (i + 1) (by simp)) rfl (insert_comm ..)
  refine ⟨.cons (m 0) (.cons (m' 1) (.cons (m 1) (.cons (m' 2) (.cons (m 2) (.cons (m' 0)
    .nil))))), rfl, ?_⟩
  obtain ⟨_, _, ⟨Y⟩⟩ := exists_eSurface hX
  obtain ⟨q, hq, hn⟩ := FurtherNotions.CutComplexSanity.hexagon_contractible hX
    (fun i => (h i).isCutSystem hX Y) (fun i => (h' i).isCutSystem hX Y) hx
  have k := fun i => (h i).hasClasses hX Y
  have k' := fun i => (h' i).hasClasses hX Y
  exact (mem_moveGraph_cells_iff Y).2 ⟨_, q, hq ▸ .cons (k 0) (.cons (k' 1) (.cons (k 1)
    (.cons (k' 2) (.cons (k 2) (.cons (k' 0) (.cons (k 0) .nil)))))), hn⟩

end Relations

/-! ### The torus -/

section Torus

/-- Non-example. The slopes `0` and `2` are not adjacent. -/
theorem torus_not_adj :
    ¬ (CutSystem.moveGraph (Circle × Circle) 1).Adj (slopeSystem 0) (slopeSystem 2) :=
  torus_not_isSimpleMove.2

/-- Example. The path round the triangle is a cell. -/
theorem torus_triangle_mem_cells :
    ∃ p : SimpleGraph.Walk _ (slopeSystem 0) (slopeSystem 0),
      p.support = [slopeSystem 0, longSystem, slopeSystem 1, slopeSystem 0] ∧
        p ∈ CutSystem.cells (Circle × Circle) 1 (slopeSystem 0) := by
  have h12 : longSystem.IsSimpleMove (slopeSystem 1) :=
    ⟨∅, longClass, slopeClass 1, notMem_empty _, notMem_empty _,
      (longClass_ne_slopeClass 1).symm, (LawfulSingleton.insert_empty_eq _).symm,
      (LawfulSingleton.insert_empty_eq _).symm, intersection_long_slope 1⟩
  have hne : slopeClass 1 ≠ slopeClass 0 := fun h => by
    have h1 := intersection_slope_slope 1 0
    rw [← h, intersection_slope_slope] at h1
    simp at h1
  have h20 : (slopeSystem 1).IsSimpleMove (slopeSystem 0) :=
    ⟨∅, slopeClass 1, slopeClass 0, notMem_empty _, notMem_empty _, hne,
      (LawfulSingleton.insert_empty_eq _).symm, (LawfulSingleton.insert_empty_eq _).symm,
      by rw [intersection_slope_slope]; rfl⟩
  exact ⟨.cons torus_isSimpleMove (.cons h12 (.cons h20 .nil)), rfl,
    Or.inl ⟨_, _, torus_isTriangle, rfl⟩⟩

/-- Non-example. The slopes `0`, `∞`, `2`, `1` follow one another, and the last the first, by
simple moves, but no path round these four is a cell: on the torus a cell has three moves. -/
theorem torus_four_moves_not_mem_cells :
    ((slopeSystem 0).IsSimpleMove longSystem ∧ longSystem.IsSimpleMove (slopeSystem 2) ∧
      (slopeSystem 2).IsSimpleMove (slopeSystem 1) ∧
      (slopeSystem 1).IsSimpleMove (slopeSystem 0)) ∧
    ∀ p : SimpleGraph.Walk _ (slopeSystem 0) (slopeSystem 0),
      p.support = [slopeSystem 0, longSystem, slopeSystem 2, slopeSystem 1, slopeSystem 0] →
        p ∉ CutSystem.cells (Circle × Circle) 1 (slopeSystem 0) := by
  have move : ∀ (a b : CurveClass (Circle × Circle)) (s t : CutSystem (Circle × Circle) 1),
      s.curves = {a} → t.curves = {b} → a ≠ b → a.intersection b = 1 → s.IsSimpleMove t :=
    fun a b s t hs ht hne h => ⟨∅, a, b, notMem_empty a, notMem_empty b, hne,
      hs.trans (LawfulSingleton.insert_empty_eq a).symm,
      ht.trans (LawfulSingleton.insert_empty_eq b).symm, h⟩
  have succ : ∀ n : ℤ, slopeClass (n + 1) ≠ slopeClass n := fun n h => by
    have h1 := intersection_slope_slope (n + 1) n
    rw [h, intersection_slope_slope] at h1
    simp at h1
  refine ⟨⟨torus_isSimpleMove, ?_, ?_, ?_⟩, fun p hp hcell => ?_⟩
  · exact move _ _ _ _ rfl rfl (longClass_ne_slopeClass 2).symm (intersection_long_slope 2)
  · exact move (slopeClass 2) (slopeClass 1) _ _ rfl rfl (succ 1)
      (by rw [intersection_slope_slope]; rfl)
  · exact move (slopeClass 1) (slopeClass 0) _ _ rfl rfl (succ 0)
      (by rw [intersection_slope_slope]; rfl)
  · have h3 : p.length = 3 := CutSystem.length_eq_three_of_mem_cells hcell
    have h4 := p.length_support
    simp [hp, h3] at h4

/-- Property. In the complex of cut systems of the torus the boundary of a triangle is contractible,
though as a closed walk of the graph alone it is not the constant one. -/
theorem torus_triangle_contractible :
    ∃ p : SimpleGraph.Walk _ (slopeSystem 0) (slopeSystem 0),
      p.length = 3 ∧ SimpleGraph.WalkHomotopic (CutSystem.cells (Circle × Circle) 1) p .nil := by
  obtain ⟨p, hp, hmem⟩ := torus_triangle_mem_cells
  refine ⟨p, Surface.CutSystem.length_eq_three_of_mem_cells hmem, ?_⟩
  simpa using SimpleGraph.WalkHomotopic.cell .nil hmem .nil

/-- Value. Two slope systems are joined exactly when their determinant is one or minus one. -/
theorem fareySystem_adj {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s) :
    (CutSystem.moveGraph (Circle × Circle) 1).Adj (fareySystem p q hpq) (fareySystem r s hrs) ↔
      (p * s - q * r).natAbs = 1 := by
  have hi : (CurveClass.mk _ (isSimpleClosedCurve_slope hpq)).intersection
      (CurveClass.mk _ (isSimpleClosedCurve_slope hrs)) =
      ((p * s - q * r).natAbs : ℕ∞) := by
    rw [CurveClass.intersection_mk, geometricIntersection_torus_slope hpq hrs]
  constructor
  · rintro ⟨A, a, b, -, -, -, hs, ht, h1⟩
    obtain rfl : a = _ := (hs ▸ mem_insert a A : a ∈ (fareySystem p q hpq).curves)
    obtain rfl : b = _ := (ht ▸ mem_insert b A : b ∈ (fareySystem r s hrs).curves)
    rw [hi] at h1
    exact_mod_cast h1
  · intro h
    refine ⟨∅, _, _, notMem_empty _, notMem_empty _, fun e => ?_,
      (LawfulSingleton.insert_empty_eq _).symm, (LawfulSingleton.insert_empty_eq _).symm,
      hi.trans (by simp [h])⟩
    have h0 : geometricIntersection (range fun z : Circle => (z ^ p, z ^ q))
        (range fun z : Circle => (z ^ p, z ^ q)) = 0 := by
      rw [geometricIntersection_torus_slope hpq hpq]
      simp [mul_comm]
    have h1 := hi
    rw [← e, CurveClass.intersection_mk, h0, h] at h1
    simp at h1

/-- Value, the filled Farey graph. Slopes of determinant one are joined, and three of which each
two have determinant one bound a cell. -/
theorem fareySystem_triangle {p q r s u v : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (huv : IsCoprime u v) (h₁ : (p * s - q * r).natAbs = 1) (h₂ : (r * v - s * u).natAbs = 1)
    (h₃ : (u * q - v * p).natAbs = 1) :
    SimpleGraph.Walk.cons ((fareySystem_adj hpq hrs).2 h₁)
      (.cons ((fareySystem_adj hrs huv).2 h₂) (.cons ((fareySystem_adj huv hpq).2 h₃) .nil)) ∈
      CutSystem.cells (Circle × Circle) 1 (fareySystem p q hpq) :=
  mem_cells_of_length_eq_three _ rfl

end Torus

/-! ### The surface of genus two -/

section GenusTwo

open GenusTwo

/-- Non-example. Systems that differ in both curves are not adjacent. -/
theorem genusTwo_not_adj : ¬ (CutSystem.moveGraph (standard 2) 2).Adj sysLR sysHH :=
  genusTwo_not_isSimpleMove

/-- Example. The path round the square is a cell. -/
theorem genusTwo_square_mem_cells :
    ∃ p : SimpleGraph.Walk _ sysLR sysLR, p.support = [sysLR, sysHR, sysHH, sysLH, sysLR] ∧
      p ∈ CutSystem.cells (standard 2) 2 sysLR := by
  have move : ∀ {a b c : CurveClass (standard 2)} {s t : CutSystem (standard 2) 2},
      s.curves = insert a {c} → t.curves = insert b {c} → a ≠ c → b ≠ c → a ≠ b →
      a.intersection b = 1 → s.IsSimpleMove t :=
    fun hs ht hac hbc hab h1 => ⟨{_}, _, _, hac, hbc, hab, hs, ht, h1⟩
  have h1 : sysLR.IsSimpleMove sysHR :=
    move rfl rfl left_ne_right hole_ne_right section_ne_hole.1 left_hole
  have h2 : sysHR.IsSimpleMove sysHH :=
    move (pair_comm _ _) (pair_comm _ _) hole_ne_right.symm hole_ne_hole.symm
      section_ne_hole.2 right_hole
  have h3 : sysHH.IsSimpleMove sysLH :=
    move rfl rfl hole_ne_hole left_ne_hole section_ne_hole.1.symm hole_left
  have h4 : sysLH.IsSimpleMove sysLR :=
    move (pair_comm _ _) (pair_comm _ _) left_ne_hole.symm left_ne_right.symm
      section_ne_hole.2.symm hole_right'
  exact ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), rfl,
    Or.inr (Or.inl ⟨_, _, _, genusTwo_isSquare, rfl⟩)⟩

/-- The left and the right section. -/
theorem isCutSet_sections : IsCutSet 2 (insert leftSection (insert rightSection ∅)) := by
  have hne : leftSection ≠ rightSection := fun e =>
    left_ne_right (by simp only [leftClass, rightClass, e])
  have hU : IsConnected (leftSection ∪ rightSection)ᶜ := isConnected_compl_handles
    (union_subset (fun _ h => Or.inl (Or.inl (Or.inl h))) fun _ h => Or.inl (Or.inl (Or.inr h)))
    ((isClosed_axisSection _ _).union (isClosed_axisSection _ _))
  rw [insert_empty_eq]
  refine ⟨toFinite _, ncard_pair hne, ?_, pairwise_pair.2 fun _ =>
    ⟨disjoint_left_right, disjoint_left_right.symm⟩, by rwa [sUnion_pair]⟩
  rintro c (rfl | rfl)
  exacts [isSimpleClosedCurve_leftSection, isSimpleClosedCurve_rightSection]

/-- The classes of two curves. -/
theorem classes_pair {X : Type*} [TopologicalSpace X] {a b : Set X} (ha : IsSimpleClosedCurve a)
    (hb : IsSimpleClosedCurve b) : classes (insert a (insert b ∅)) = {.mk a ha, .mk b hb} := by
  rw [classes_insert ha, classes_insert hb, show classes ∅ = ∅ by simp [classes], insert_empty_eq]

/-- Example. The path round the square is a two-cell of the complex too. -/
theorem genusTwo_square_mem_moveGraph_cells :
    ∃ p : (CutSystem.moveGraph (standard 2) 2).Walk sysLR sysLR,
      p.support = [sysLR, sysHR, sysHH, sysLH, sysLR] ∧
        p ∈ (CutSystem.moveGraph (standard 2) 2).cells sysLR := by
  have hX := isOfType_standard_two
  have sL := isSimpleClosedCurve_leftSection
  have sR := isSimpleClosedCurve_rightSection
  have s := isSimpleClosedCurve_range_holeLoop
  have hl : CrossOnce leftSection (range (holeLoop 2 0)) :=
    (GenusTwoDAHA.StandardSurface.crossOnce_seam_oval 1 2 (by decide)).symm
  have hr : CrossOnce rightSection (range (holeLoop 2 1)) :=
    (GenusTwoDAHA.StandardSurface.crossOnce_seam_oval 2 1 (by decide)).symm
  have h₀ := isCutSet_sections
  have h₁ := h₀.exchange hX (s 0) hl (by simpa using disjoint_hole_right) rfl rfl
  have h₂ := h₁.exchange hX (B := insert (range (holeLoop 2 0)) ∅) (s 1) hr
    (by simpa using disjoint_range_holeLoop (by decide)) (insert_comm ..) (insert_comm ..)
  have h₃ := h₀.exchange hX (B := insert leftSection ∅) (s 1) hr
    (by simpa using disjoint_left_hole.symm) (insert_comm ..) (insert_comm ..)
  have h := square_mem_moveGraph_cells hX h₀ h₁ h₂ h₃ hl hr
  rw [show h₀.system hX = sysLR from CutSystem.ext (classes_pair sL sR),
    show h₁.system hX = sysHR from CutSystem.ext (classes_pair (s 0) sR),
    show h₂.system hX = sysHH from CutSystem.ext (classes_pair (s 0) (s 1)),
    show h₃.system hX = sysLH from CutSystem.ext (classes_pair sL (s 1))] at h
  obtain ⟨p, hs, hp, -⟩ := h
  exact ⟨p, hs, hp⟩

/-- Example. The three sections of genus two, taken two at a time, are joined by way of the two
holes and the outer curve.  The closed path of these six moves is a two-cell. -/
theorem genusTwo_hexagon_mem_moveGraph_cells :
    ∃ p : (CutSystem.moveGraph (standard 2) 2).Walk sysLR sysLR,
      p.support.map CutSystem.curves = [{leftClass, rightClass}, {holeClass 0, rightClass},
        {rightClass, middleClass}, {.mk _ isSimpleClosedCurve_range_outerLoop, middleClass},
        {middleClass, leftClass}, {holeClass 1, leftClass}, {leftClass, rightClass}] ∧
        p ∈ (CutSystem.moveGraph (standard 2) 2).cells sysLR := by
  open GenusTwoDAHA.StandardSurface in
  have hX := isOfType_standard_two
  let a : Fin 3 → Set (standard 2) := ![leftSection, rightSection, axisSection (-1 / 3) (1 / 3)]
  let a' : Fin 3 → Set (standard 2) :=
    ![range (holeLoop 2 1), range (holeLoop 2 0), range outerLoop]
  have e : ∀ i : Fin 3, a i = standardLoops (.B i.rev) ∧ a' i = standardLoops (.A i.rev) := by
    intro i
    fin_cases i <;> exact ⟨rfl, rfl⟩
  have ha : ∀ i, IsSimpleClosedCurve (a i) := by
    intro i
    fin_cases i
    exacts [isSimpleClosedCurve_leftSection, isSimpleClosedCurve_rightSection,
      isSimpleClosedCurve_middleSection]
  have ha' : ∀ i, IsSimpleClosedCurve (a' i) := by
    intro i
    fin_cases i
    exacts [isSimpleClosedCurve_range_holeLoop 1, isSimpleClosedCurve_range_holeLoop 0,
      isSimpleClosedCurve_range_outerLoop]
  have hx : ∀ i j, i ≠ j → CrossOnce (a' i) (a j) := fun i j hij => by
    rw [(e i).2, (e j).1]
    exact crossOnce_seam_oval _ _ (Fin.rev_injective.ne hij)
  have step : ∀ i, IsCutSet 2 (insert (a i) (insert (a (i + 1)) ∅)) →
      IsCutSet 2 (insert (a' (i + 1)) (insert (a (i + 1)) ∅)) ∧
        IsCutSet 2 (insert (a (i + 1)) (insert (a (i + 1 + 1)) ∅)) := by
    intro i h
    have h' := h.exchange hX (ha' (i + 1)) (hx (i + 1) i (by simp)).symm (by
      rw [(e (i + 1)).1, (e (i + 1)).2]
      simpa using disjoint_seam_oval (i + 1).rev) rfl rfl
    refine ⟨h', h'.exchange hX (ha (i + 1 + 1)) (hx (i + 1) (i + 1 + 1) (by simp)) ?_ rfl
      (insert_comm ..)⟩
    rw [(e (i + 1)).1, (e (i + 1 + 1)).1]
    simpa using pairwise_disjoint_oval (Fin.rev_injective.ne (by simp : i + 1 + 1 ≠ i + 1))
  obtain ⟨h₁', h₁⟩ := step 0 isCutSet_sections
  obtain ⟨h₂', h₂⟩ := step 1 h₁
  have h₀' := (step 2 h₂).1
  obtain ⟨p, hs, hp⟩ := hexagon_mem_moveGraph_cells hX (a := a) (a' := a') (D := ∅) (by
    intro i
    fin_cases i
    exacts [isCutSet_sections, h₁, h₂]) (by
    intro i
    fin_cases i
    exacts [h₀', h₁', h₂']) hx
  have h0 := classes_pair (ha 0) (ha 1)
  have key : ∀ s : CutSystem (standard 2) 2, s = sysLR →
      ∀ p : (CutSystem.moveGraph (standard 2) 2).Walk s s, p ∈ (CutSystem.moveGraph _ 2).cells s →
        ∃ q : (CutSystem.moveGraph (standard 2) 2).Walk sysLR sysLR, q.support = p.support ∧
          q ∈ (CutSystem.moveGraph _ 2).cells sysLR := by
    rintro _ rfl p hp
    exact ⟨p, rfl, hp⟩
  obtain ⟨q, hq, hq'⟩ := key _ (CutSystem.ext h0) p hp
  refine ⟨q, (congrArg (List.map CutSystem.curves) (hq.trans hs)).trans ?_, hq'⟩
  exact congrArg₂ _ h0 <| congrArg₂ _ (classes_pair (ha' 1) (ha 1)) <|
    congrArg₂ _ (classes_pair (ha 1) (ha 2)) <| congrArg₂ _ (classes_pair (ha' 2) (ha 2)) <|
    congrArg₂ _ (classes_pair (ha 2) (ha 0)) <| congrArg₂ _ (classes_pair (ha' 0) (ha 0)) <|
    congrArg₂ _ h0 rfl

/-- Example. The path round the pentagon is a cell. -/
theorem genusTwo_pentagon_mem_cells :
    ∃ p : SimpleGraph.Walk _ sysLM sysLM,
      p.support = [sysLM, sysLH, sysHH, sysHX, sysMX, sysLM] ∧
        p ∈ CutSystem.cells (standard 2) 2 sysLM := by
  have hne : ∀ {a b : CutSystem (standard 2) 2} (c : CurveClass (standard 2)),
      c ∈ a.curves → c ∉ b.curves → a ≠ b := fun c ha hb e => hb (e ▸ ha)
  obtain ⟨p, hp, hmem⟩ := isPentagon_mem_cells genusTwo_isPentagon fun i => by
    fin_cases i
    · exact hne middleClass (Or.inr rfl) (by
        rintro (h | h)
        exacts [left_ne_middle h.symm, middle_ne_hole.2 h])
    · exact hne leftClass (Or.inl rfl) (by
        rintro (h | h)
        exacts [section_ne_hole.1 h, left_ne_hole h])
    · exact hne (holeClass 1) (Or.inr rfl) (by
        rintro (h | h)
        exacts [hole_ne_hole h.symm, right_hole_ne_fifth h])
    · exact hne (holeClass 0) (Or.inl rfl) (by
        rintro (h | h)
        exacts [middle_ne_hole.1 h.symm, hole_ne_fifth h])
    · exact hne fifthClass (Or.inr rfl) (by
        rintro (h | h)
        exacts [left_ne_fifth h.symm, middle_ne_fifth h.symm])
  exact ⟨p, hp.trans (by simp [List.ofFn_succ]), hmem⟩

/-- Non-example. A side of the square gone back and forth twice, though four moves at one of its
vertices, is no cell. -/
theorem genusTwo_backtrack_not_mem_cells :
    ∀ p ∈ CutSystem.cells (standard 2) 2 sysLR,
      p.support ≠ [sysLR, sysHR, sysLR, sysHR, sysLR] := by
  rintro p (⟨t, u, -, e⟩ | ⟨t, u, v, ⟨A, x, x', y, y', hA, hs, ht, hu, -, hx, -⟩, e⟩ |
    ⟨w, -, -, e⟩) hp <;> rw [hp] at e
  · simpa using congrArg List.length e
  · simp only [List.cons.injEq] at e
    obtain ⟨-, rfl, rfl, rfl, -⟩ := e
    obtain rfl : A = ∅ :=
      (ncard_eq_zero (sysLR.finite_curves.subset fun a ha => hs ▸ Or.inr (Or.inr ha))).1 (by omega)
    have hxy : x ≠ y := fun e => by
      have := sysLR.ncard_curves
      rw [hs, e, insert_eq_of_mem (mem_insert _ _), insert_empty_eq, ncard_singleton] at this
      omega
    rcases mem_pair rfl (hu ▸ mem_insert x' _ : x' ∈ sysLR.curves) with rfl | rfl
    · rcases mem_pair rfl (ht ▸ mem_insert leftClass _ : leftClass ∈ sysHR.curves) with e | e
      exacts [section_ne_hole.1 e, left_ne_right e]
    · rcases mem_pair rfl (hs ▸ mem_insert x _ : x ∈ sysLR.curves) with rfl | rfl
      · exact zero_ne_one (left_right_zero.symm.trans hx)
      · rcases mem_pair rfl (hs ▸ mem_insert_of_mem _ (mem_insert y _) : y ∈ sysLR.curves)
          with rfl | rfl
        · rcases mem_pair rfl (ht ▸ mem_insert_of_mem _ (mem_insert leftClass _) :
            leftClass ∈ sysHR.curves) with e | e
          exacts [section_ne_hole.1 e, left_ne_right e]
        · exact hxy rfl
  · simpa using congrArg List.length e

end GenusTwo

/-! ### Hexagons -/

section Hexagon

variable {X : Type*} [TopologicalSpace X] {g : ℕ}

/-- Property. Six moves round `⟨A, a, c⟩`, `⟨A, a, b⟩`, `⟨A, c, b⟩` by way of `d`, `e`, `f`, in
the shape of Harer's third relation, are null-homotopic: two squares, a triangle and a pentagon
through `⟨A, e, d⟩` and `⟨A, e, f⟩` fill them.  Here `a`, `b`, `c` are disjoint, `d`, `e`, `f`
each cross two of them once and miss the third, `d` and `f` cross once and `e` misses both. -/
theorem hexagon_null {S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : CutSystem X g} {A : Set (CurveClass X)}
    {a b c d e f : CurveClass X} (hA : A.ncard + 2 = g)
    (k₁ : S₁.curves = insert a (insert c A)) (k₂ : S₂.curves = insert a (insert d A))
    (k₃ : S₃.curves = insert a (insert b A)) (k₄ : S₄.curves = insert e (insert b A))
    (k₅ : S₅.curves = insert c (insert b A)) (k₆ : S₆.curves = insert c (insert f A))
    (k₇ : S₇.curves = insert e (insert d A)) (k₈ : S₈.curves = insert e (insert f A))
    (ae : a.intersection e = 1) (ec : e.intersection c = 1) (cd : c.intersection d = 1)
    (df : d.intersection f = 1) (fa : f.intersection a = 1) (db : d.intersection b = 1)
    (fb : f.intersection b = 1) (ab : a.intersection b = 0) (ac : a.intersection c = 0)
    (cb : c.intersection b = 0) (ad : a.intersection d = 0) (eb : e.intersection b = 0)
    (ed : e.intersection d = 0) (ef : e.intersection f = 0) (cf : c.intersection f = 0)
    (h₁ : S₁.IsSimpleMove S₂) (h₂ : S₂.IsSimpleMove S₃)
    (h₃ : S₃.IsSimpleMove S₄) (h₄ : S₄.IsSimpleMove S₅)
    (h₅ : S₅.IsSimpleMove S₆) (h₆ : S₆.IsSimpleMove S₁) :
    SimpleGraph.WalkHomotopic (CutSystem.cells X g)
      (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ (.cons h₆ .nil)))))) .nil := by
  -- a side is an edge as soon as the exchanged curve is new
  have edge : ∀ {s t : CutSystem X g} {B : Set (CurveClass X)} {x y z : CurveClass X},
      B.ncard < g → s.curves = insert x B → t.curves = insert y B → x.intersection y = 1 →
      x.intersection z ≠ y.intersection z → s.IsSimpleMove t := by
    intro s t B x y z hB hs ht h1 hz
    refine adj_of_insert hB hs ht h1 fun est => ?_
    have hx : x ∉ B := fun h => by
      have := s.ncard_curves
      rw [hs, insert_eq_of_mem h] at this
      omega
    exact hz (congrArg (·.intersection z) ((ht ▸ est ▸ hs ▸ mem_insert x B :
      x ∈ insert y B).resolve_right hx))
  have g₂₇ : S₂.IsSimpleMove S₇ :=
    edge (z := c) (ncard_insert_lt hA k₂) k₂ k₇ ae (by simp [ac, ec])
  have g₇₄ : S₇.IsSimpleMove S₄ :=
    edge (z := c) (ncard_insert_lt hA (k₇.trans (insert_comm _ _ _)))
      (k₇.trans (insert_comm _ _ _)) (k₄.trans (insert_comm _ _ _)) db
      (by simp [intersection_comm d c, intersection_comm b c, cd, cb])
  have g₇₈ : S₇.IsSimpleMove S₈ :=
    edge (z := c) (ncard_insert_lt hA (k₇.trans (insert_comm _ _ _)))
      (k₇.trans (insert_comm _ _ _)) (k₈.trans (insert_comm _ _ _)) df
      (by simp [intersection_comm d c, intersection_comm f c, cd, cf])
  have g₈₄ : S₈.IsSimpleMove S₄ :=
    edge (z := a) (ncard_insert_lt hA (k₈.trans (insert_comm _ _ _)))
      (k₈.trans (insert_comm _ _ _)) (k₄.trans (insert_comm _ _ _)) fb
      (by simp [intersection_comm b a, fa, ab])
  have g₆₈ : S₆.IsSimpleMove S₈ :=
    edge (z := a) (ncard_insert_lt hA k₆) k₆ k₈ ((intersection_comm _ _).trans ec)
      (by simp [intersection_comm c a, intersection_comm e a, ac, ae])
  have square₁ : SimpleGraph.WalkHomotopic (CutSystem.cells X g)
      (.cons g₂₇ (.cons g₇₄ .nil)) (.cons h₂ (.cons h₃ .nil)) :=
    .of_append_reverse_nil <| .of_mem <| Or.inr <| Or.inl ⟨S₇, S₄, S₃,
      ⟨A, a, e, d, b, hA, k₂, k₇, k₄, k₃, ae, db, ad, ab, ed, eb⟩, rfl⟩
  have triangle : SimpleGraph.WalkHomotopic (CutSystem.cells X g)
      (.cons g₇₈ (.cons g₈₄ .nil)) (.cons g₇₄ .nil) :=
    .of_append_reverse_nil <| .of_mem <| Or.inl ⟨S₈, S₄,
      isTriangle_of_adj g₇₈ g₈₄ g₇₄.symm, rfl⟩
  have pentagon : SimpleGraph.WalkHomotopic (CutSystem.cells X g)
      (.cons h₁ (.cons g₂₇ (.cons g₇₈ .nil))) (.cons h₆.symm (.cons g₆₈ .nil)) := by
    refine .of_append_reverse_nil <| .of_mem <| Or.inr <| Or.inr
      ⟨![S₁, S₂, S₇, S₈, S₆], ⟨A, ![a, e, c, d, f], hA, k₁, k₂, k₇, k₈, k₆, ?_, ?_⟩, rfl,
        by simp [List.ofFn_succ]⟩
    · intro j
      fin_cases j
      exacts [ae, ec, cd, df, fa]
    · intro j
      fin_cases j
      exacts [ac, ed, cf, (intersection_comm d a).trans ad, (intersection_comm f e).trans ef]
  have square₂ : SimpleGraph.WalkHomotopic (CutSystem.cells X g)
      (.cons g₆₈ (.cons g₈₄ .nil)) (.cons h₅.symm (.cons h₄.symm .nil)) :=
    .of_append_reverse_nil <| .of_mem <| Or.inr <| Or.inl ⟨S₈, S₄, S₅,
      ⟨A, c, e, f, b, hA, k₆, k₈, k₄, k₅, (intersection_comm c e).trans ec, fb, cf, cb, ef, eb⟩,
      rfl⟩
  refine (((square₁.symm.trans (triangle.symm.cons g₂₇)).append_right
    (.cons h₄ (.cons h₅ (.cons h₆ .nil)))).cons h₁).trans ?_
  refine ((pentagon.append_right (.cons g₈₄ .nil)).trans
    (square₂.cons h₆.symm)).append_right _ |>.trans ?_
  exact SimpleGraph.WalkHomotopic.reverse_append_nil (F := CutSystem.cells X g)
    (.cons h₄ (.cons h₅ (.cons h₆ .nil)))

/-- The vertices of a closed path of six moves in the shape of Harer's third relation: one to which
`hexagon_null` applies. -/
def IsHexagon (l : List (CutSystem X g)) : Prop :=
  ∃ (S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ : CutSystem X g) (A : Set (CurveClass X))
    (a b c d e f : CurveClass X), l = [S₁, S₂, S₃, S₄, S₅, S₆, S₁] ∧ A.ncard + 2 = g ∧
    S₁.curves = insert a (insert c A) ∧ S₂.curves = insert a (insert d A) ∧
    S₃.curves = insert a (insert b A) ∧ S₄.curves = insert e (insert b A) ∧
    S₅.curves = insert c (insert b A) ∧ S₆.curves = insert c (insert f A) ∧
    S₇.curves = insert e (insert d A) ∧ S₈.curves = insert e (insert f A) ∧
    (∀ u ∈ [(a, e), (e, c), (c, d), (d, f), (f, a), (d, b), (f, b)], u.1.intersection u.2 = 1) ∧
    ∀ u ∈ [(a, b), (a, c), (c, b), (a, d), (e, b), (e, d), (e, f), (c, f)],
      u.1.intersection u.2 = 0

/-- Property. Attaching cells along these hexagons too makes no more paths homotopic. -/
theorem walkHomotopic_union_hexagons {s t : CutSystem X g} {p q : SimpleGraph.Walk _ s t} :
    SimpleGraph.WalkHomotopic (fun u => CutSystem.cells X g u ∪ {k | IsHexagon k.support}) p q ↔
      SimpleGraph.WalkHomotopic (CutSystem.cells X g) p q := by
  refine ⟨fun h => ?_, fun h => h.mono fun u => subset_union_left⟩
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | backtrack p h q => exact .backtrack p h q
  | cell p hk q =>
    rcases hk with hk | ⟨S₁, S₂, S₃, S₄, S₅, S₆, S₇, S₈, A, a, b, c, d, e, f, hs, hA, k₁, k₂,
      k₃, k₄, k₅, k₆, k₇, k₈, h1, h0⟩
    · exact .cell p hk q
    rename_i k
    obtain rfl := (List.cons.inj (k.cons_tail_support.trans hs)).1
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at h1 h0
    obtain ⟨ae, ec, cd, df, fa, db, fb⟩ := h1
    obtain ⟨ab, ac, cb, ad, eb, ed, ef, cf⟩ := h0
    have hc := k.isChain_adj_support
    rw [hs] at hc
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
    obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := hc
    have hk : k = .cons g₁ (.cons g₂ (.cons g₃ (.cons g₄ (.cons g₅ (.cons g₆ .nil))))) :=
      SimpleGraph.Walk.ext_support (by simp [hs])
    have hn := hexagon_null hA k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ ae ec cd df fa db fb ab ac cb ad eb ed
      ef cf g₁ g₂ g₃ g₄ g₅ g₆
    rw [← hk] at hn
    simpa using SimpleGraph.WalkHomotopic.append_left p (hn.append_right q)

end Hexagon

section GenusTwoHexagon

open GenusTwo

/-- Example. The three sections of genus two in pairs, joined through the right hole, the left
hole and the fifth curve, form such a hexagon, and it is null-homotopic in the complex. -/
theorem genusTwo_hexagon_null :
    ∃ p : SimpleGraph.Walk _ sysLM sysLM,
      p.support = [sysLM, sysLH, sysLR, sysHR, sysMR, sysMX, sysLM] ∧
        SimpleGraph.WalkHomotopic (CutSystem.cells (standard 2) 2) p .nil := by
  have hR : sysMR.curves = insert middleClass (insert rightClass ∅) :=
    sysMR_curves.trans (insert_insert_empty _ _)
  have move : ∀ {s t : CutSystem (standard 2) 2} {a b c z : CurveClass (standard 2)},
      s.curves = {a, c} → t.curves = {b, c} → a.intersection b = 1 →
      a.intersection z ≠ b.intersection z → s.IsSimpleMove t := by
    intro s t a b c z hs ht h1 hz
    refine adj_of_insert (A := {c}) (by simp) hs ht h1 fun est => ?_
    rcases mem_pair ht (est ▸ hs ▸ mem_insert a {c} : a ∈ t.curves) with rfl | rfl
    · exact hz rfl
    · have := s.ncard_curves
      simp [hs] at this
  have h₁ : sysLM.IsSimpleMove sysLH :=
    move (a := middleClass) (b := holeClass 1) (z := rightClass) (pair_comm _ _) (pair_comm _ _)
      middle_hole
      (by simp [middle_right_zero, hole_right'])
  have h₂ : sysLH.IsSimpleMove sysLR :=
    move (a := holeClass 1) (b := rightClass) (z := middleClass) (pair_comm _ _) (pair_comm _ _)
      hole_right'
      (by simp [intersection_comm _ middleClass, middle_right_zero, middle_hole])
  have h₃ : sysLR.IsSimpleMove sysHR :=
    move (a := leftClass) (b := holeClass 0) (z := middleClass) rfl rfl left_hole
      (by simp [left_middle_zero, hole_middle])
  have h₄ : sysHR.IsSimpleMove sysMR :=
    move (a := holeClass 0) (b := middleClass) (z := leftClass) rfl sysMR_curves hole_middle
      (by simp [hole_left, intersection_comm middleClass leftClass, left_middle_zero])
  have h₅ : sysMR.IsSimpleMove sysMX :=
    move (a := rightClass) (b := fifthClass) (z := leftClass)
      (sysMR_curves.trans (pair_comm _ _)) (pair_comm _ _)
      ((intersection_comm _ _).trans fifth_right)
      (by simp [intersection_comm rightClass leftClass, left_right_zero, fifth_left])
  have h₆ : sysMX.IsSimpleMove sysLM :=
    move (a := fifthClass) (b := leftClass) (z := holeClass 0) (pair_comm _ _) rfl
      fifth_left (by simp [fifth_hole_zero, left_hole])
  exact ⟨.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ (.cons h₆ .nil))))), rfl,
    hexagon_null (A := ∅) (S₁ := sysLM) (S₂ := sysLH) (S₃ := sysLR) (S₄ := sysHR)
      (S₅ := sysMR) (S₆ := sysMX) (S₇ := sysHH) (S₈ := sysHX) (by simp) (insert_insert_empty _ _)
      (insert_insert_empty _ _) (insert_insert_empty _ _) (insert_insert_empty _ _)
      hR (insert_insert_empty _ _) (insert_insert_empty _ _)
      (insert_insert_empty _ _) left_hole hole_middle middle_hole hole_fifth fifth_left
      hole_right' fifth_right left_right_zero left_middle_zero middle_right_zero
      ((intersection_comm _ _).trans hole_zero_left) hole_right_zero hole_hole_zero
      hole_fifth_zero middle_fifth_zero _ _ _ _ _ _⟩

end GenusTwoHexagon

/-! ### Against the graph of minimal cut systems of an e-surface -/

section EGraph

open FurtherTheory Canon.CutGraphExamples
open scoped Manifold ContDiff

/-- Property. Whatever curves of the torus are taken, an edge of the e-surface's graph is an edge
of the graph of cut systems. -/
theorem torus_adj_of_minimalGraph {a b : Set (Circle × Circle)} (ha : IsSimpleClosedCurve a)
    (ha' : IsConnected aᶜ) (hb : IsSimpleClosedCurve b) (hb' : IsConnected bᶜ)
    (h : (CutGraph.minimalGraph Canon.CutGraphExamples.torus).Adj (curveVertex ha ha')
      (curveVertex hb hb')) :
    (CutSystem.moveGraph (Circle × Circle) 1).Adj (single isOfType_torus a ha ha')
      (single isOfType_torus b hb hb') := by
  obtain ⟨a', b', hia, hib, hx⟩ := (CutGraphSanity.isSBarMove_singleton_iff _ _).1
    ((CutGraphSanity.minimalGraph_adj_iff _ _).1 h).2
  obtain ⟨k, hk⟩ := hia.symm.exists_homeomorph
  obtain ⟨l, hl⟩ := hib.symm.exists_homeomorph
  have hsa : IsSimpleClosedCurve a' := hk ▸ ha.image k.isEmbedding
  obtain ⟨h0, h1⟩ := torus_crossOnce hsa (hl ▸ hb.image l.isEmbedding) hx
  rw [geometricIntersection_congr_left hia, geometricIntersection_congr_right _ hia] at h0
  rw [geometricIntersection_congr_left hia, geometricIntersection_congr_right _ hib] at h1
  refine ⟨∅, CurveClass.mk a ha, CurveClass.mk b hb, notMem_empty _, notMem_empty _, fun e => ?_,
    (LawfulSingleton.insert_empty_eq _).symm, (LawfulSingleton.insert_empty_eq _).symm, h1⟩
  have := congrArg (fun x => (CurveClass.mk a ha).intersection x) e
  simp only [CurveClass.intersection_mk, h0, h1] at this
  exact zero_ne_one this

/-- Value. On all slopes of the torus the two graphs have the same edges. -/
theorem fareySystem_adj_iff_minimalGraph {p q r s : ℤ} (hpq : IsCoprime p q)
    (hrs : IsCoprime r s) :
    (CutSystem.moveGraph (Circle × Circle) 1).Adj (fareySystem p q hpq) (fareySystem r s hrs) ↔
      (CutGraph.minimalGraph Canon.CutGraphExamples.torus).Adj
        (slopeVertex hpq) (slopeVertex hrs) :=
  (fareySystem_adj hpq hrs).trans (CutGraphSanity.torus_adj_iff hpq hrs).symm

end EGraph

section Closed

open FurtherTheory ESurfaceCutSystemSanity
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {g : ℕ}

/-- Property. On a closed surface the graph of minimal cut systems of an e-surface maps to the
graph of cut systems, a system going to the classes of its cuts: generalised S̄-moves are simple
moves. -/
def minimalHom (X : ESurface I S) (hS : IsOfType S g 0 0) :
    CutGraph.minimalGraph X →g CutSystem.moveGraph S g where
  toFun s := (exists_ofMinimal X hS s).choose
  map_rel' := by
    intro s t h
    have hs := (exists_ofMinimal X hS s).choose_spec
    have ht := (exists_ofMinimal X hS t).choose_spec
    obtain ⟨C, hC, c, c', hC', hc, hx, hs', ht'⟩ :=
      ((CutGraphSanity.minimalGraph_adj_iff s t).1 h).2
    have hcs := hC.isSimpleClosedCurve c hc
    have hcs' := hC'.isSimpleClosedCurve c' (mem_insert _ _)
    obtain ⟨h1, h2⟩ := CurveSurgery.geometricIntersection_eq_one_of_crossOnce hS hcs hcs' hx
    refine ⟨classes (C \ {c}), CurveClass.mk c hcs, CurveClass.mk c' hcs', ?_, ?_, h2, ?_, ?_, h1⟩
    · rintro ⟨d, hd, hds, e⟩
      exact hd.2 (eq_of_mk_eq X hS hC (hs' ▸ s.2) hd.1 hc e)
    · rintro ⟨d, hd, hds, e⟩
      obtain rfl := eq_of_mk_eq X hS hC' (ht' ▸ t.2) (mem_insert_of_mem _ hd) (mem_insert _ _) e
      obtain ⟨φ, -, h0, -⟩ := hx
      exact disjoint_left.1 (hC.pairwise_disjoint hc hd.1 fun e => hd.2 e.symm)
        (h0.ge rfl).1 (h0.ge rfl).2
    · rw [hs C hC hs', ← classes_insert hcs, insert_sdiff_singleton, insert_eq_of_mem hc]
    · rw [ht _ hC' ht', classes_insert hcs']

/-- Property. That map sends a minimal system to the set of the classes of its cuts, and every cut
system arises. -/
theorem minimalHom_surjective (X : ESurface I S) (hS : IsOfType S g 0 0) :
    (∀ C hC hmin, (minimalHom X hS ⟨ESurface.CutSystem.mk C hC, hmin⟩).curves = classes C) ∧
      Surjective (minimalHom X hS) := by
  have h : ∀ C hC hmin, (minimalHom X hS ⟨ESurface.CutSystem.mk C hC, hmin⟩).curves = classes C :=
    fun C hC hmin => (exists_ofMinimal X hS ⟨_, hmin⟩).choose_spec C hC rfl
  refine ⟨h, fun s => ?_⟩
  obtain ⟨C, hC, hmin, hs⟩ := (range_curves X hS).le ⟨s, rfl⟩
  exact ⟨⟨_, hmin⟩, CutSystem.ext ((h C hC hmin).trans hs)⟩

end Closed

end

end Surface.CutSystemSanity
