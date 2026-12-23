import Canon.Lemmas.Skein.MarkedAnnulus
import Canon.Skein.BoundaryCurve
import Canon.Skein.SimpleMulticurveClass.Sanity

/-!
# Tests for boundary curves and boundary arcs

A boundary curve of a surface with marked points is a simple curve which is homotopic, through
curves, to a curve lying in the boundary of the surface. A boundary arc is a simple arc which
is homotopic to an arc lying in the boundary.

General properties: a boundary arc is a boundary curve which is an arc; a simple curve in the
boundary is a boundary curve; among simple curves both notions are invariant under homotopy; a
boundary curve does not cross itself, is not an unknot and is not a contractible arc; the two
ends of a boundary arc are marked points on the boundary; a loop which is a boundary curve is
homotopic to a loop in the boundary, which meets no marked point; a surface without boundary
has no boundary curve.

The examples are curves of the square with its four corners marked and of the annulus
`[0, 1] × S¹`. In the square the bottom side is a boundary arc, and so is the parabola over it,
which leaves the boundary. The diagonal is a simple arc and is not a boundary curve; a graph
over the bottom side from a corner to a corner is a boundary arc exactly when the two corners
have the same height. In the annulus without marked points the boundary circle and the core
circle are boundary curves and are not boundary arcs; the boundary circle run through twice
lies in the boundary and is not a boundary curve. In the annulus with one marked point an arc
with a curl is homotopic to the boundary circle and is not a boundary arc.
-/

namespace Skein.BoundaryCurveSanity

open Set
open scoped Manifold ContDiff
open HomotopicMulticurves SimpleMulticurveClassSanity HomotopicMulticurvesSanity

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-! ### Boundary curves -/

/-- **A simple curve in the boundary** is a boundary curve. -/
theorem isBoundaryParallel_of_range_subset {c : MarkedCurve I S M}
    (hs : IsSimpleMulticurve ({c} : Multiset (MarkedCurve I S M)))
    (hb : range c.toFun ⊆ I.boundary S) : c.IsBoundaryParallel :=
  ⟨hs, c, hb, homotopic_refl c⟩

/-- **Invariance under homotopy.** A simple curve which is homotopic to a boundary curve is a
boundary curve. -/
theorem isBoundaryParallel_of_homotopic {c c' : MarkedCurve I S M} (h : c.IsBoundaryParallel)
    (hs : IsSimpleMulticurve ({c'} : Multiset (MarkedCurve I S M))) (hcc : c.Homotopic c') :
    c'.IsBoundaryParallel := by
  obtain ⟨-, d, hb, hcd⟩ := h
  exact ⟨hs, d, hb, homotopic_trans (homotopic_symm hcc) hcd⟩

/-- **A boundary curve does not cross itself**: it is injective on the parameters strictly
between `0` and `1`. -/
theorem injOn_Ioo_of_isBoundaryParallel {c : MarkedCurve I S M} (h : c.IsBoundaryParallel) :
    InjOn c.toFun (Ioo 0 1) :=
  injOn_toFun_of_isSimpleMulticurve h.1 (Multiset.mem_singleton_self c)

/-- **A boundary curve is not contractible**: it is neither an unknot nor a contractible
arc. -/
theorem not_isUnknot_of_isBoundaryParallel {c : MarkedCurve I S M} (h : c.IsBoundaryParallel) :
    ¬c.IsUnknot ∧ ¬c.IsContractibleArc :=
  h.1.2.2 c (Multiset.mem_singleton_self c)

/-- **A boundary curve which is a loop** is homotopic to a loop in the boundary, and this loop
meets no marked point. -/
theorem exists_loop_of_isBoundaryParallel {c : MarkedCurve I S M} (hc : c.loop = true)
    (h : c.IsBoundaryParallel) :
    ∃ d : MarkedCurve I S M, d.loop = true ∧ c.Homotopic d ∧ range d.toFun ⊆ I.boundary S ∧
      ∀ t, d.toFun t ∉ M := by
  obtain ⟨-, d, hb, hcd⟩ := h
  have hd : d.loop = true := (loop_eq_of_homotopic hcd).symm.trans hc
  exact ⟨d, hd, hcd, hb, fun t => curve_notMem_marked d t (Or.inl hd)⟩

/-- **No boundary, no boundary curve.** A surface without boundary has no boundary curve. -/
theorem not_isBoundaryParallel_of_boundaryless [BoundarylessManifold I S]
    (c : MarkedCurve I S M) : ¬c.IsBoundaryParallel := by
  rintro ⟨-, d, hb, -⟩
  have h := hb (mem_range_self 0)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h

/-! ### Boundary arcs -/

/-- **A boundary arc is a boundary curve which is an arc.** -/
theorem isBoundaryParallelArc_iff (c : MarkedCurve I S M) :
    c.IsBoundaryParallelArc ↔ c.loop = false ∧ c.IsBoundaryParallel := by
  constructor
  · rintro ⟨hc, hs, d, -, hb, hcd⟩
    exact ⟨hc, hs, d, hb, hcd⟩
  · rintro ⟨hc, hs, d, hb, hcd⟩
    exact ⟨hc, hs, d, (loop_eq_of_homotopic hcd).symm.trans hc, hb, hcd⟩

/-- **A loop is not a boundary arc.** -/
theorem not_isBoundaryParallelArc_of_loop {c : MarkedCurve I S M} (hc : c.loop = true) :
    ¬c.IsBoundaryParallelArc := fun h => by
  have h1 : c.loop = false := h.1
  rw [hc] at h1
  exact Bool.noConfusion h1

/-- **A simple arc in the boundary** is a boundary arc. -/
theorem isBoundaryParallelArc_of_range_subset {c : MarkedCurve I S M} (hc : c.loop = false)
    (hs : IsSimpleMulticurve ({c} : Multiset (MarkedCurve I S M)))
    (hb : range c.toFun ⊆ I.boundary S) : c.IsBoundaryParallelArc :=
  ⟨hc, hs, c, hc, hb, homotopic_refl c⟩

/-- **Invariance under homotopy.** A simple curve which is homotopic to a boundary arc is a
boundary arc. -/
theorem isBoundaryParallelArc_of_homotopic {c c' : MarkedCurve I S M}
    (h : c.IsBoundaryParallelArc)
    (hs : IsSimpleMulticurve ({c'} : Multiset (MarkedCurve I S M))) (hcc : c.Homotopic c') :
    c'.IsBoundaryParallelArc := by
  obtain ⟨hc, -, d, hd, hb, hcd⟩ := h
  exact ⟨(loop_eq_of_homotopic hcc).symm.trans hc, hs, d, hd, hb,
    homotopic_trans (homotopic_symm hcc) hcd⟩

/-- **The ends of a boundary arc** are marked points on the boundary of the surface. -/
theorem ends_mem_boundary_of_isBoundaryParallelArc {c : MarkedCurve I S M}
    (h : c.IsBoundaryParallelArc) :
    (c.toFun 0 ∈ M ∧ c.toFun 0 ∈ I.boundary S) ∧ (c.toFun 1 ∈ M ∧ c.toFun 1 ∈ I.boundary S) := by
  obtain ⟨hc, -, d, -, hb, hcd⟩ := h
  have hm := curve_mem_marked c hc
  have he := ends_eq_of_homotopic hcd hc
  have hsub : ({d.toFun 0, d.toFun 1} : Set S) ⊆ I.boundary S := by
    rintro p (rfl | rfl)
    · exact hb (mem_range_self 0)
    · exact hb (mem_range_self 1)
  exact ⟨⟨hm.1, hsub (he ▸ Or.inl rfl)⟩, hm.2, hsub (he ▸ Or.inr rfl)⟩

/-- **A boundary arc does not cross itself**: it is injective on the parameters strictly
between `0` and `1`. -/
theorem injOn_Ioo_of_isBoundaryParallelArc {c : MarkedCurve I S M}
    (h : c.IsBoundaryParallelArc) : InjOn c.toFun (Ioo 0 1) :=
  injOn_toFun_of_isSimpleMulticurve h.2.1 (Multiset.mem_singleton_self c)

/-- **A boundary arc is not a contractible arc.** -/
theorem not_isContractibleArc_of_isBoundaryParallelArc {c : MarkedCurve I S M}
    (h : c.IsBoundaryParallelArc) : ¬c.IsContractibleArc :=
  (h.2.1.2.2 c (Multiset.mem_singleton_self c)).2

/-- **No boundary, no boundary arc.** A surface without boundary has no boundary arc. -/
theorem not_isBoundaryParallelArc_of_boundaryless [BoundarylessManifold I S]
    (c : MarkedCurve I S M) : ¬c.IsBoundaryParallelArc := fun h =>
  not_isBoundaryParallel_of_boundaryless c ((isBoundaryParallelArc_iff c).1 h).2

end General

/-! ### The square with its four corners marked -/

section Square

open MarkedSquare hiding diagonal

attribute [local instance] factZeroLtOne connectedSpaceIcc fact_finrank

/-- A graph over the bottom side is simple: it does not meet itself. -/
theorem isSimpleMulticurve_graphArc {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hI : MapsTo g (Icc 0 1) (Icc 0 1)) (h0 : g 0 = 0 ∨ g 0 = 1) (h1 : g 1 = 0 ∨ g 1 = 1) :
    IsSimpleMulticurve ({graphArc g hg hI h0 h1} : Multiset SquareCurve) :=
  isSimpleMulticurve_singleton_of_injOn rfl (graphArc_injOn hg hI h0 h1)

/-- **Example: a side of the square.** The bottom side of the square with its four corners
marked is a boundary arc. -/
theorem isBoundaryParallelArc_bottomSide : bottomSide.IsBoundaryParallelArc :=
  isBoundaryParallelArc_of_range_subset rfl (isSimpleMulticurve_graphArc _ _ _ _)
    range_bottomSide_subset_boundary

/-- **Example: a side of the square** is a boundary curve. -/
theorem isBoundaryParallel_bottomSide : bottomSide.IsBoundaryParallel :=
  ((isBoundaryParallelArc_iff _).1 isBoundaryParallelArc_bottomSide).2

/-- **Example: an arc off the boundary.** The parabola `t ↦ (t, t (1 - t))` over the bottom
side of the square does not lie in the boundary, and it is a boundary arc and a boundary curve:
it is homotopic to the bottom side. -/
theorem isBoundaryParallelArc_parabola :
    ¬range parabola.toFun ⊆ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary Square ∧
      parabola.IsBoundaryParallelArc ∧ parabola.IsBoundaryParallel :=
  have h : parabola.IsBoundaryParallelArc :=
    isBoundaryParallelArc_of_homotopic isBoundaryParallelArc_bottomSide
      (isSimpleMulticurve_graphArc _ _ _ _) (homotopic_symm parabola_homotopic_bottomSide)
  ⟨fun h => parabola_half_notMem_boundary (h (mem_range_self _)), h,
    ((isBoundaryParallelArc_iff _).1 h).2⟩

/-- **No boundary arc between opposite corners.** A boundary arc of the square does not join
two opposite corners. -/
theorem not_opposite_of_isBoundaryParallelArc {c : SquareCurve} (h : c.IsBoundaryParallelArc) :
    ¬(((c.toFun 0).1 : ℝ) + (c.toFun 1).1 = 1 ∧ ((c.toFun 0).2 : ℝ) + (c.toFun 1).2 = 1) := by
  rintro ⟨hx, hy⟩
  obtain ⟨hc, -, d, hd, hb, hcd⟩ := h
  refine not_range_subset_boundary_of_opposite hd ?_ ?_ hb
  all_goals
    rcases Set.pair_eq_pair_iff.1 (ends_eq_of_homotopic hcd hc) with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      rw [← e0, ← e1] <;> linarith

/-- **Non-example: the MarkedSquare.diagonal.** The MarkedSquare.diagonal of the square is a simple arc, and it is
neither a boundary curve nor a boundary arc: it joins two opposite corners. -/
theorem not_isBoundaryParallel_diagonal :
    IsSimpleMulticurve ({MarkedSquare.diagonal} : Multiset SquareCurve) ∧
      ¬MarkedSquare.diagonal.IsBoundaryParallel ∧ ¬MarkedSquare.diagonal.IsBoundaryParallelArc :=
  have h : ¬MarkedSquare.diagonal.IsBoundaryParallelArc := fun h =>
    not_opposite_of_isBoundaryParallelArc h diagonal_ends
  ⟨isSimpleMulticurve_graphArc _ _ _ _,
    fun hb => h ((isBoundaryParallelArc_iff _).2 ⟨rfl, hb⟩), h⟩

/-- **Graphs over the bottom side.** The graph of a function over the bottom side of the
square, from a corner on the left side to a corner on the right side, is a boundary arc exactly
when the two corners have the same height. -/
theorem isBoundaryParallelArc_graphArc_iff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hI : MapsTo g (Icc 0 1) (Icc 0 1)) (h0 : g 0 = 0 ∨ g 0 = 1) (h1 : g 1 = 0 ∨ g 1 = 1) :
    (graphArc g hg hI h0 h1).IsBoundaryParallelArc ↔ g 0 = g 1 := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  constructor
  · intro h
    have hn := not_opposite_of_isBoundaryParallelArc h
    rw [graphArc_fst _ _ _ _ m0, graphArc_fst _ _ _ _ m1, graphArc_snd _ _ _ _ m0,
      graphArc_snd _ _ _ _ m1] at hn
    rcases h0 with a | a <;> rcases h1 with b | b <;> rw [a, b] at hn ⊢ <;>
      first | rfl | exact absurd ⟨by norm_num, by norm_num⟩ hn
  · intro e
    have hI' : MapsTo (fun _ : ℝ => g 0) (Icc 0 1) (Icc 0 1) := fun _ _ => hI m0
    exact ⟨rfl, isSimpleMulticurve_graphArc _ _ _ _,
      graphArc (fun _ => g 0) contDiff_const hI' h0 h0, rfl,
      range_graphArc_subset_boundary _ _ _ _ fun _ _ => rfl,
      graphArc_homotopic _ _ _ _ _ _ _ _ rfl e.symm⟩

end Square

/-! ### The annulus -/

section Annulus

open MarkedSquare MarkedAnnulus

attribute [local instance] factZeroLtOne connectedSpaceIcc fact_finrank
  finrank_real_complex_fact'

/-- A circle of the annulus, run through once, is simple: it has no double point and it bounds
no disc. -/
theorem isSimpleMulticurve_circleLoop (r : Icc (0 : ℝ) 1) :
    IsSimpleMulticurve ({circleLoop r 1 one_ne_zero} : Multiset AnnulusCurve) := by
  rw [isSimpleMulticurve_iff]
  refine ⟨Multiset.nodup_singleton _, fun e he f hf t ht u hu heq hne => ?_, fun e he => ?_⟩
  · rw [Multiset.mem_singleton] at he hf
    subst he hf
    exact absurd (circleLoop_one_injOn r ht hu heq) (Or.resolve_left hne fun h' => h' rfl)
  · rw [Multiset.mem_singleton] at he
    subst he
    exact ⟨not_isUnknot_circleLoop r 1 one_ne_zero, fun h => Bool.noConfusion h.1⟩

/-- **Example: a boundary circle.** The boundary circle of the annulus, run through once, is a
boundary curve, and it is not a boundary arc. -/
theorem isBoundaryParallel_boundaryLoop :
    boundaryLoop.IsBoundaryParallel ∧ ¬boundaryLoop.IsBoundaryParallelArc :=
  ⟨isBoundaryParallel_of_range_subset (isSimpleMulticurve_circleLoop _)
      (range_circleLoop_subset_boundary _ _),
    not_isBoundaryParallelArc_of_loop rfl⟩

/-- **Example: a loop off the boundary.** The core circle of the annulus does not meet the
boundary, and it is a boundary curve: it is homotopic to the boundary circle. -/
theorem isBoundaryParallel_coreLoop :
    (∀ t, coreLoop.toFun t ∉ ((𝓡∂ 1).prod (𝓡 1)).boundary Annulus) ∧
      coreLoop.IsBoundaryParallel :=
  ⟨coreLoop_notMem_boundary, isSimpleMulticurve_circleLoop _, boundaryLoop,
    range_circleLoop_subset_boundary _ _, circleLoop_homotopic _ _ _ _⟩

/-- **Non-example: a loop in the boundary which is not simple.** The boundary circle of the
annulus, run through twice, lies in the boundary and is not a boundary curve. -/
theorem not_isBoundaryParallel_doubleLoop :
    range doubleLoop.toFun ⊆ ((𝓡∂ 1).prod (𝓡 1)).boundary Annulus ∧
      ¬doubleLoop.IsBoundaryParallel := by
  refine ⟨range_circleLoop_subset_boundary _ _, fun h => ?_⟩
  have e : doubleLoop.toFun (3 / 4) = doubleLoop.toFun (1 / 4) := by
    rw [doubleLoop, circleLoop_apply, circleLoop_apply]
    refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨1, ?_⟩)
    push_cast
    ring
  have := injOn_Ioo_of_isBoundaryParallel h ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ e
  norm_num at this

/-- **Non-example: an arc with a curl.** In the annulus with one marked point on a boundary
circle, the arc `curlArc` is homotopic to an arc in the boundary, the boundary circle run
through once from the marked point to itself, and it is neither a boundary arc nor a boundary
curve: it crosses itself. -/
theorem not_isBoundaryParallelArc_curlArc :
    (range circleArc.toFun ⊆ ((𝓡∂ 1).prod (𝓡 1)).boundary Annulus ∧
        curlArc.Homotopic circleArc) ∧
      ¬curlArc.IsBoundaryParallelArc ∧ ¬curlArc.IsBoundaryParallel := by
  have h : ¬curlArc.IsBoundaryParallel := fun h => by
    have := injOn_Ioo_of_isBoundaryParallel h
      (show (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (show (7 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (windArc_double _ _ _ _)
    norm_num at this
  exact ⟨⟨range_circleArc_subset_boundary, curlArc_homotopic_circleArc⟩,
    fun ha => h ((isBoundaryParallelArc_iff _).1 ha).2, h⟩

end Annulus

end Skein.BoundaryCurveSanity
