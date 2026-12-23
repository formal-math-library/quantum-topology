import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces

/-!
# Closed graphs from arcs and squares in charts

Arcs with framings and squares, each given in coordinates of space carried into a manifold,
form a closed ribbon graph when they are apart but for the ends of the arcs, which are matched
with the places of the squares, point, colour, direction and framing. Its picture consists of the
pictures of the arcs and the squares.

## Main definitions

* `Canon.Skein.ChartPieces`, `Canon.Skein.ChartPieces.graph`.

## Main statements

* `Canon.Skein.ChartPieces.ofGraph_graph`: the picture of the graph.
* `Canon.Skein.ChartPieces.image_graph`: what the graph covers.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

universe u v w

variable (κ : Type u) (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v) (M : Type w)

/-- A framed arc and a chart in which it is given. -/
structure ChartArc where
  /-- The chart. -/
  chart : EuclideanSpace ℝ (Fin 3) → M
  /-- The core. -/
  core : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The framing vectors. -/
  normal : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The colour. -/
  colour : κ

/-- A labelled square and a chart in which it is given. -/
structure ChartSquare where
  /-- The chart. -/
  chart : EuclideanSpace ℝ (Fin 3) → M
  /-- The square. -/
  square : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  /-- What the square carries. -/
  label : CouponLabel κ Coupon

/-- Arcs and squares in charts, with the places at which the ends of the arcs are to lie. -/
structure ChartPieces where
  /-- The number of arcs. -/
  numArcs : ℕ
  /-- The number of squares. -/
  numSquares : ℕ
  /-- The arcs. -/
  arc : Fin numArcs → ChartArc κ M
  /-- The squares. -/
  sq : Fin numSquares → ChartSquare κ Coupon M
  /-- The place of each end. -/
  port : Fin numArcs × Fin 2 ≃ Σ c, (sq c).label.Port

variable {κ Coupon M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

namespace ChartArc

variable (A : ChartArc κ M)

/-- The arc in the manifold. -/
def band (t : ℝ) : TangentBundle I M := tangentMap (𝓡 3) I A.chart ⟨A.core t, A.normal t⟩

/-- The decorated points of the arc in space. -/
def picture (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v) : SpacePicture κ Coupon :=
  ({d | ∃ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      d = (⟨A.core t, A.normal t⟩, ⟨A.core t, r • deriv A.core t⟩, A.colour)}, ∅)

/-- The arc is smooth and embedded, framed transversally, in a chart that is an embedding. -/
structure IsFramed [IsManifold I ∞ M] : Prop where
  smooth_chart : ContMDiff (𝓡 3) I ∞ A.chart
  injective_chart : Injective A.chart
  immersed_chart : ∀ p, Injective (mfderiv (𝓡 3) I A.chart p)
  smooth_core : ContDiff ℝ ∞ A.core
  smooth_normal : ContDiff ℝ ∞ A.normal
  injOn_core : InjOn A.core (Icc 0 1)
  independent : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv A.core t, A.normal t]

variable {A I} [IsManifold I ∞ M]

/-- The velocity of the arc in the manifold. -/
lemma IsFramed.velocity_eq (hA : A.IsFramed I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) I (fun u => (A.band I u).proj) (Icc 0 1) t (1 : ℝ) : E) =
      mfderiv (𝓡 3) I A.chart (A.core t) (deriv A.core t) := by
  show (mfderivWithin 𝓘(ℝ) I (A.chart ∘ A.core) (Icc 0 1) t (1 : ℝ) : E) = _
  rw [EmbeddedRibbonGraph.mfderivWithin_comp_curve (hA.smooth_chart.mdifferentiable (by simp))
      (hA.smooth_core.contMDiff.mdifferentiable (by simp) t).mdifferentiableWithinAt
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht),
    mfderivWithin_eq_fderivWithin]
  refine congrArg _ ?_
  exact (fderivWithin_derivWithin (𝕜 := ℝ) (f := A.core) (s := Icc 0 1) (x := t)).trans
    ((hA.smooth_core.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))

end ChartArc

variable (P : ChartPieces κ Coupon M)

namespace ChartPieces

/-- The arcs and squares in the manifold. -/
def pieces : RibbonPieces κ Coupon I M where
  numLoops := 0
  numEdges := P.numArcs
  numCoupons := P.numSquares
  loop i := i.elim0
  edge i := (P.arc i).band I
  coupon c := (P.sq c).chart ∘ (P.sq c).square
  loopColour i := i.elim0
  edgeColour i := (P.arc i).colour
  label c := (P.sq c).label

/-- The arcs and squares meet as those of a closed ribbon graph. -/
structure Meets [IsManifold I ∞ M] : Prop where
  isFramed : ∀ i, (P.arc i).IsFramed I
  smooth_square : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ((P.sq c).chart ∘ (P.sq c).square)
  immersed_square : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
    Injective (differential 𝓘(ℝ, ℝ × ℝ) I ((P.sq c).chart ∘ (P.sq c).square) p)
  injOn_square : ∀ c, InjOn ((P.sq c).chart ∘ (P.sq c).square) (Icc 0 1)
  arc_ne_arc : ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (P.arc i).chart ((P.arc i).core s) ≠ (P.arc j).chart ((P.arc j).core t)
  square_ne_square : ∀ c c', c ≠ c' → ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
    (P.sq c).chart ((P.sq c).square p) ≠ (P.sq c').chart ((P.sq c').square q)
  arc_ne_square : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
    (P.arc i).chart ((P.arc i).core t) ≠ (P.sq c).chart ((P.sq c).square p)
  end_eq : ∀ i (b : Fin 2), (P.arc i).chart ((P.arc i).core ((b : ℕ) : ℝ)) =
    (P.sq (P.port (i, b)).1).chart ((P.sq (P.port (i, b)).1).square
      ((P.sq (P.port (i, b)).1).label.portPoint (P.port (i, b)).2))
  colour_eq : ∀ i b, (P.arc i).colour =
    ((P.sq (P.port (i, b)).1).label.portEnd (P.port (i, b)).2).1
  arrives_eq : ∀ i b, decide (b = 1) =
    (P.sq (P.port (i, b)).1).label.arrives (P.port (i, b)).2
  tangent_eq : ∀ i b, ∃ a e : ℝ,
    0 < (if ((P.sq (P.port (i, b)).1).label.portEnd (P.port (i, b)).2).2 then a else -a) ∧
      a * e < 0 ∧
      (mfderiv (𝓡 3) I (P.arc i).chart ((P.arc i).core ((b : ℕ) : ℝ))
          (deriv (P.arc i).core ((b : ℕ) : ℝ)) : E) =
        a • differential 𝓘(ℝ, ℝ × ℝ) I ((P.sq (P.port (i, b)).1).chart ∘
            (P.sq (P.port (i, b)).1).square)
          ((P.sq (P.port (i, b)).1).label.portPoint (P.port (i, b)).2) (0, 1) ∧
      (mfderiv (𝓡 3) I (P.arc i).chart ((P.arc i).core ((b : ℕ) : ℝ))
          ((P.arc i).normal ((b : ℕ) : ℝ)) : E) =
        e • differential 𝓘(ℝ, ℝ × ℝ) I ((P.sq (P.port (i, b)).1).chart ∘
            (P.sq (P.port (i, b)).1).square)
          ((P.sq (P.port (i, b)).1).label.portPoint (P.port (i, b)).2) (1, 0)

variable {P I} [IsManifold I ∞ M]

/-- Each end lies at its place. -/
lemma Meets.endPoint_eq (h : P.Meets I) (q : Fin P.numArcs × Fin 2) :
    (P.pieces I).endPoint q = (P.pieces I).portAt (P.port q) :=
  h.end_eq q.1 q.2

/-- Different places are different points. -/
lemma Meets.portAt_injective (h : P.Meets I) : Injective (P.pieces I).portAt := by
  rintro ⟨c, p⟩ ⟨c', p'⟩ he
  obtain rfl : c = c' := by_contra fun hne => h.square_ne_square c c' hne _
    ((P.sq c).label.portPoint_mem p) _ ((P.sq c').label.portPoint_mem p') he
  exact congrArg (Sigma.mk c) ((P.sq c).label.portPoint_injective (h.injOn_square c
    ((P.sq c).label.portPoint_mem p) ((P.sq c).label.portPoint_mem p') he))

/-- The pieces are those of a ribbon graph. -/
theorem Meets.isValid (h : P.Meets I) : (P.pieces I).IsValid where
  isFramedLinkBand := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  smooth_edge i := by
    have hA := h.isFramed i
    exact ((hA.smooth_chart.contMDiff_tangentMap (by simp)).comp
      ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
        (hA.smooth_core.prodMk hA.smooth_normal).contMDiff)).contMDiffOn
  independent_edge i t ht := by
    have hA := h.isFramed i
    have hli := (hA.independent t ht).map'
      (mfderiv (𝓡 3) I (P.arc i).chart ((P.arc i).core t)).toLinearMap
      (LinearMap.ker_eq_bot.2 (hA.immersed_chart _))
    show LinearIndependent ℝ (M := E)
      ![(mfderivWithin 𝓘(ℝ) I (fun u => ((P.arc i).band I u).proj) (Icc 0 1) t (1 : ℝ) : E),
        ((P.arc i).band I t).2]
    rw [hA.velocity_eq ht]
    have e : (![(mfderiv (𝓡 3) I (P.arc i).chart ((P.arc i).core t) (deriv (P.arc i).core t) : E),
        ((P.arc i).band I t).2] : Fin 2 → E) =
        (mfderiv (𝓡 3) I (P.arc i).chart ((P.arc i).core t)).toLinearMap ∘
          ![deriv (P.arc i).core t, (P.arc i).normal t] := by
      funext j; fin_cases j <;> rfl
    exact e.symm ▸ hli
  smooth_coupon := h.smooth_square
  immersed_coupon := h.immersed_square
  injOn_edge := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht he
    obtain rfl : i = j := by_contra fun hne => h.arc_ne_arc i j hne s hs t ht he
    exact congrArg (Prod.mk i)
      ((h.isFramed i).injOn_core hs ht ((h.isFramed i).injective_chart he))
  injOn_coupon := by
    rintro ⟨c, p⟩ hp ⟨c', q⟩ hq he
    obtain rfl : c = c' := by_contra fun hne => h.square_ne_square c c' hne p hp q hq he
    exact congrArg (Prod.mk c) (h.injOn_square c hp hq he)
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon i t ht c := by
    rintro ⟨p, hp, he⟩
    exact h.arc_ne_square i t ht c p hp he.symm
  free_notMem q hq := absurd ⟨_, h.endPoint_eq q⟩ hq
  port_used x := ⟨P.port.symm x,
    (h.endPoint_eq (P.port.symm x)).trans (congrArg _ (P.port.apply_symm_apply x))⟩
  attached i b c p he := by
    have hx : (⟨c, p⟩ : Σ c, (P.sq c).label.Port) = P.port (i, b) :=
      h.portAt_injective (he.symm.trans (h.endPoint_eq (i, b)))
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 hx
    obtain rfl := eq_of_heq hp
    obtain ⟨a, e, ha, hae, hv, hn⟩ := h.tangent_eq i b
    refine ⟨h.colour_eq i b, h.arrives_eq i b, a, e, ha, hae, ?_, hn⟩
    exact ((h.isFramed i).velocity_eq (arcEnd_mem_Icc b)).trans hv

/-- The closed graph of the arcs and squares. -/
def graph (h : P.Meets I) : ClosedEmbeddedRibbonGraph κ Coupon I M :=
  h.isValid.toClosed fun q => ⟨P.port q, h.endPoint_eq q⟩

/-- The picture of the graph consists of those of its arcs and of its squares. -/
theorem ofGraph_graph (h : P.Meets I) :
    RibbonPicture.ofGraph (P.graph h).1 =
      (⋃ i, (((P.arc i).picture Coupon).map (P.arc i).chart : RibbonPicture κ Coupon I M).ribbons,
        range fun c => (fun p : Icc (0 : ℝ × ℝ) 1 => (P.sq c).chart ((P.sq c).square p),
          (P.sq c).label)) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, fun hd => ?_⟩) rfl
  · rintro ⟨e, t, ht, r, hr, rfl⟩
    rcases e with i | i
    · exact i.elim0
    refine mem_iUnion.2 ⟨i, _, ⟨t, ht, r, hr, rfl⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    show mfderiv (𝓡 3) I (P.arc i).chart ((P.arc i).core t) (r • deriv (P.arc i).core t) =
      r • (mfderivWithin 𝓘(ℝ) I (fun u => ((P.arc i).band I u).proj) (Icc 0 1) t (1 : ℝ) : E)
    rw [(h.isFramed i).velocity_eq ht]
    exact map_smul _ _ _
  · obtain ⟨i, _, ⟨t, ht, r, hr, rfl⟩, rfl⟩ := mem_iUnion.1 hd
    refine ⟨Sum.inr i, t, ht, r, hr,
      Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)⟩
    show mfderiv (𝓡 3) I (P.arc i).chart ((P.arc i).core t) (r • deriv (P.arc i).core t) =
      r • (mfderivWithin 𝓘(ℝ) I (fun u => ((P.arc i).band I u).proj) (Icc 0 1) t (1 : ℝ) : E)
    rw [(h.isFramed i).velocity_eq ht]
    exact map_smul _ _ _

/-- The graph covers its arcs and squares. -/
theorem image_graph (h : P.Meets I) :
    (P.graph h).1.image =
      (⋃ i, (fun t => (P.arc i).chart ((P.arc i).core t)) '' Icc (0 : ℝ) 1) ∪
        ⋃ c, (fun p => (P.sq c).chart ((P.sq c).square p)) '' Icc (0 : ℝ × ℝ) 1 := by
  refine congrArg (· ∪ _) (Set.ext fun x => ?_)
  simp only [mem_iUnion]
  refine ⟨?_, fun ⟨i, hi⟩ => ⟨Sum.inr i, hi⟩⟩
  rintro ⟨i | i, hi⟩
  · exact i.elim0
  · exact ⟨i, hi⟩

end ChartPieces

end Canon.Skein

end
