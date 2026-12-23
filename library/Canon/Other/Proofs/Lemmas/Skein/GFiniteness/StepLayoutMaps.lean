import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Recolour
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepArcs
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Union

/-!
# Colourings, sums and renumberings of layouts

A layout can change its colours; two layouts apart from each
other make one whose graph is the union of theirs, and layouts with the same pieces up to numbering
have graphs with the same pieces.

## Main definitions

* `Canon.Skein.StepLayout.mapColour`, `Canon.Skein.StepLayout.sum`.

## Main statements

* `Canon.Skein.StepLayout.hasPieces_sum`,
  `Canon.Skein.StepLayout.hasPieces_of_equiv`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)

universe u v u' v' w

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} {M : Type w}

/-- The strand with its colour changed. -/
def StepStrand.mapColour (S : StepStrand κ) (f : κ → κ') : StepStrand κ' :=
  { S with colour := f S.colour }

/-- The square with its label changed. -/
def FlatSquare.mapColour (Q : FlatSquare κ Coupon) (f : κ → κ')
    (box : Coupon' (Q.label.bottom.map (Prod.map f id)) (Q.label.top.map (Prod.map f id))) :
    FlatSquare κ' Coupon' :=
  { Q with label := Q.label.mapLabel f box }

namespace StepLayout

/-- The layout with the colours changed by `f` and the squares labelled by `g`. -/
def mapColour (L : StepLayout κ Coupon M) (f : κ → κ')
    (g : ∀ c, Coupon' ((L.square c).label.bottom.map (Prod.map f id))
      ((L.square c).label.top.map (Prod.map f id))) : StepLayout κ' Coupon' M where
  numStrands := L.numStrands
  numSquares := L.numSquares
  strandChart := L.strandChart
  strand i := (L.strand i).mapColour f
  squareChart := L.squareChart
  square c := (L.square c).mapColour f (g c)
  attach := L.attach.trans (Equiv.sigmaCongrRight fun c => (L.square c).label.portEquiv f (g c))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : StepLayout κ Coupon M} (f : κ → κ')
  (g : ∀ c, Coupon' ((L.square c).label.bottom.map (Prod.map f id))
    ((L.square c).label.top.map (Prod.map f id)))

section Sum

variable (L L' : StepLayout κ Coupon M)

/-- Two layouts taken together, the pieces of the first numbered first. -/
def sum : StepLayout κ Coupon M where
  numStrands := L.numStrands + L'.numStrands
  numSquares := L.numSquares + L'.numSquares
  strandChart i := Sum.elim L.strandChart L'.strandChart (finSumFinEquiv.symm i)
  strand i := Sum.elim L.strand L'.strand (finSumFinEquiv.symm i)
  squareChart c := Sum.elim L.squareChart L'.squareChart (finSumFinEquiv.symm c)
  square c := Sum.elim L.square L'.square (finSumFinEquiv.symm c)
  attach := ((finSumFinEquiv.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.sumProdDistrib _ _ _).trans (L.attach.sumCongr L'.attach))).trans
    ((Equiv.sigmaCongrLeft (β := fun d => (Sum.elim L.square L'.square d).label.Port)
      finSumFinEquiv.symm).trans (Equiv.sumSigmaDistrib _)).symm

variable {L L'}

omit [TopologicalSpace M] in
/-- Where an end of a layout taken together with another lies. -/
lemma attach_sum {i : Fin (L.numStrands + L'.numStrands)} {s : Bool}
    {c : Fin (L.numSquares + L'.numSquares)}
    {p : (Sum.elim L.square L'.square (finSumFinEquiv.symm c)).label.Port}
    (h : (L.sum L').attach (i, s) = ⟨c, p⟩) :
    Sum.map L.attach L'.attach (Equiv.sumProdDistrib _ _ _ (finSumFinEquiv.symm i, s)) =
      Equiv.sumSigmaDistrib (fun d => (Sum.elim L.square L'.square d).label.Port)
        ⟨finSumFinEquiv.symm c, p⟩ :=
  (((Equiv.sigmaCongrLeft (β := fun d => (Sum.elim L.square L'.square d).label.Port)
    finSumFinEquiv.symm).trans (Equiv.sumSigmaDistrib _)).apply_symm_apply _).symm.trans
      (congrArg ((Equiv.sigmaCongrLeft (β := fun d => (Sum.elim L.square L'.square d).label.Port)
        finSumFinEquiv.symm).trans (Equiv.sumSigmaDistrib _)) h)

omit g in
/-- Two layouts apart from each other make a layout. -/
theorem isLaidOut_sum (hL : L.IsLaidOut I) (hL' : L'.IsLaidOut I)
    (h : Disjoint (graph hL).1.image (graph hL').1.image) : (L.sum L').IsLaidOut I := by
  rw [image_graph, image_graph] at h
  set A := (⋃ i, (fun y => L.strandChart i ((L.strand i).point y)) ''
      Icc (L.strand i).lo (L.strand i).hi) ∪
    ⋃ c, (fun p => L.squareChart c ((L.square c).map p)) '' Icc (0 : ℝ × ℝ) 1 with hA
  set A' := (⋃ i, (fun y => L'.strandChart i ((L'.strand i).point y)) ''
      Icc (L'.strand i).lo (L'.strand i).hi) ∪
    ⋃ c, (fun p => L'.squareChart c ((L'.square c).map p)) '' Icc (0 : ℝ × ℝ) 1 with hA'
  have hs : ∀ i, ∀ y ∈ Icc (L.strand i).lo (L.strand i).hi,
      L.strandChart i ((L.strand i).point y) ∈ A :=
    fun i y hy => mem_union_left _ (mem_iUnion.2 ⟨i, y, hy, rfl⟩)
  have hs' : ∀ i, ∀ y ∈ Icc (L'.strand i).lo (L'.strand i).hi,
      L'.strandChart i ((L'.strand i).point y) ∈ A' :=
    fun i y hy => mem_union_left _ (mem_iUnion.2 ⟨i, y, hy, rfl⟩)
  have hq : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, L.squareChart c ((L.square c).map p) ∈ A :=
    fun c p hp => mem_union_right _ (mem_iUnion.2 ⟨c, p, hp, rfl⟩)
  have hq' : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, L'.squareChart c ((L'.square c).map p) ∈ A' :=
    fun c p hp => mem_union_right _ (mem_iUnion.2 ⟨c, p, hp, rfl⟩)
  have key : ∀ i s, ((L.sum L').attach (i, s)).2.isLeft = s ∧
      ((L.sum L').square ((L.sum L').attach (i, s)).1).label.portEnd
          ((L.sum L').attach (i, s)).2 = ((L.sum L').strand i).tip ∧
      ∃ (corner : Space) (r h : ℝ), 0 < r ∧ 0 < h ∧
        (∀ᶠ x in 𝓝[Icc (0 : ℝ × ℝ) 1]
            (((L.sum L').square ((L.sum L').attach (i, s)).1).label.portPoint
              ((L.sum L').attach (i, s)).2),
          (L.sum L').squareChart ((L.sum L').attach (i, s)).1
              (((L.sum L').square ((L.sum L').attach (i, s)).1).map x) =
            (L.sum L').strandChart i (flatCoupon corner r h x)) ∧
        flatCoupon corner r h (((L.sum L').square ((L.sum L').attach (i, s)).1).label.portPoint
            ((L.sum L').attach (i, s)).2) =
          ((L.sum L').strand i).point (((L.sum L').strand i).endHeight s) := by
    intro i s
    rcases hx : (L.sum L').attach (i, s) with ⟨c, p⟩
    have he := attach_sum hx
    dsimp only [StepLayout.sum] at p ⊢
    clear hx
    revert p
    generalize finSumFinEquiv.symm i = i', finSumFinEquiv.symm c = c'
    rcases i' with i | i <;> rcases c' with c | c <;> intro p he
    · have he' : L.attach (i, s) = ⟨c, p⟩ := Sum.inl_injective he
      have h₁ := hL.isLeft_attach i s
      have h₂ := hL.portEnd_attach i s
      have h₃ := hL.flat_attach i s
      rw [he'] at h₁ h₂ h₃
      exact ⟨h₁, h₂, h₃⟩
    · exact absurd he Sum.inl_ne_inr
    · exact absurd he Sum.inr_ne_inl
    · have he' : L'.attach (i, s) = ⟨c, p⟩ := Sum.inr_injective he
      have h₁ := hL'.isLeft_attach i s
      have h₂ := hL'.portEnd_attach i s
      have h₃ := hL'.flat_attach i s
      rw [he'] at h₁ h₂ h₃
      exact ⟨h₁, h₂, h₃⟩
  refine {
    smooth_strandChart := fun i => ?_
    injective_strandChart := fun i => ?_
    immersed_strandChart := fun i => ?_
    smooth_squareChart := fun c => ?_
    injective_squareChart := fun c => ?_
    immersed_squareChart := fun c => ?_
    strand_ne_strand := fun i j hij => ?_
    square_ne_square := fun c c' hc => ?_
    strand_ne_square := fun i => ?_
    isLeft_attach := fun i s => (key i s).1
    portEnd_attach := fun i s => (key i s).2.1
    flat_attach := fun i s => (key i s).2.2 } <;>
    dsimp only [StepLayout.sum]
  iterate 3
    · rcases finSumFinEquiv.symm i with i | i
      · first | exact hL.smooth_strandChart i | exact hL.injective_strandChart i |
          exact hL.immersed_strandChart i
      · first | exact hL'.smooth_strandChart i | exact hL'.injective_strandChart i |
          exact hL'.immersed_strandChart i
  iterate 3
    · rcases finSumFinEquiv.symm c with c | c
      · first | exact hL.smooth_squareChart c | exact hL.injective_squareChart c |
          exact hL.immersed_squareChart c
      · first | exact hL'.smooth_squareChart c | exact hL'.injective_squareChart c |
          exact hL'.immersed_squareChart c
  · have hij' := finSumFinEquiv.symm.injective.ne hij
    generalize finSumFinEquiv.symm i = i', finSumFinEquiv.symm j = j' at hij' ⊢
    rcases i' with i | i <;> rcases j' with j | j <;> intro y hy z hz
    exacts [hL.strand_ne_strand i j (fun e => hij' (congrArg _ e)) y hy z hz,
      h.ne_of_mem (hs i y hy) (hs' j z hz), (h.ne_of_mem (hs j z hz) (hs' i y hy)).symm,
      hL'.strand_ne_strand i j (fun e => hij' (congrArg _ e)) y hy z hz]
  · have hc' := finSumFinEquiv.symm.injective.ne hc
    generalize finSumFinEquiv.symm c = d, finSumFinEquiv.symm c' = d' at hc' ⊢
    rcases d with c | c <;> rcases d' with c' | c' <;> intro p hp q hq₂
    exacts [hL.square_ne_square c c' (fun e => hc' (congrArg _ e)) p hp q hq₂,
      h.ne_of_mem (hq c p hp) (hq' c' q hq₂), (h.ne_of_mem (hq c' q hq₂) (hq' c p hp)).symm,
      hL'.square_ne_square c c' (fun e => hc' (congrArg _ e)) p hp q hq₂]
  · generalize finSumFinEquiv.symm i = i'
    intro y hy c
    generalize finSumFinEquiv.symm c = d
    rcases i' with i | i <;> rcases d with c | c <;> intro p hp
    exacts [hL.strand_ne_square i y hy c p hp,
      h.ne_of_mem (hs i y (Ioo_subset_Icc_self hy)) (hq' c p hp),
      (h.ne_of_mem (hq c p hp) (hs' i y (Ioo_subset_Icc_self hy))).symm,
      hL'.strand_ne_square i y hy c p hp]

omit g in
/-- The graph of two layouts taken together has the pieces of the union of their graphs. -/
theorem hasPieces_sum (hL : L.IsLaidOut I) (hL' : L'.IsLaidOut I)
    (h : Disjoint (graph hL).1.image (graph hL').1.image) :
    (graph (isLaidOut_sum hL hL' h)).1.HasPieces ((graph hL).union (graph hL') h).1
      ((graph hL).union (graph hL') h).1.loop ((graph hL).union (graph hL') h).1.edge
      ((graph hL).union (graph hL') h).1.coupon := by
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun i => i.elim0,
    fun (i : Fin (L.numStrands + L'.numStrands)) => ?_,
    fun (c : Fin (L.numSquares + L'.numSquares)) => ?_, fun i => i.elim0,
    fun (i : Fin (L.numStrands + L'.numStrands)) t _ => ?_,
    fun (c : Fin (L.numSquares + L'.numSquares)) p _ => ?_⟩
  · show (Sum.elim L.strand L'.strand (finSumFinEquiv.symm i)).colour =
      Sum.elim (fun j => (L.strand j).colour) (fun j => (L'.strand j).colour)
        (finSumFinEquiv.symm i)
    rcases finSumFinEquiv.symm i with j | j <;> rfl
  · show (Sum.elim L.square L'.square (finSumFinEquiv.symm c)).label =
      Sum.elim (fun j => (L.square j).label) (fun j => (L'.square j).label)
        (finSumFinEquiv.symm c)
    rcases finSumFinEquiv.symm c with j | j <;> rfl
  · show ((Sum.elim L.strand L'.strand (finSumFinEquiv.symm i)).arc
        (Sum.elim L.strandChart L'.strandChart (finSumFinEquiv.symm i))).band I t =
      Sum.elim (fun j => ((L.strand j).arc (L.strandChart j)).band I)
        (fun j => ((L'.strand j).arc (L'.strandChart j)).band I) (finSumFinEquiv.symm i) t
    rcases finSumFinEquiv.symm i with j | j <;> rfl
  · show Sum.elim L.squareChart L'.squareChart (finSumFinEquiv.symm c)
        ((Sum.elim L.square L'.square (finSumFinEquiv.symm c)).map p) =
      Sum.elim (fun j => L.squareChart j ∘ (L.square j).map)
        (fun j => L'.squareChart j ∘ (L'.square j).map) (finSumFinEquiv.symm c) p
    rcases finSumFinEquiv.symm c with j | j <;> rfl

end Sum

omit g in
/-- Layouts with the same pieces, up to numbering, have graphs with the same pieces: strands with
the same bands in the manifold, and squares with the same maps and labels. -/
theorem hasPieces_of_equiv {L' : StepLayout κ Coupon M} (hL : L.IsLaidOut I) (hL' : L'.IsLaidOut I)
    (eS : Fin L.numStrands ≃ Fin L'.numStrands) (eQ : Fin L.numSquares ≃ Fin L'.numSquares)
    (hcol : ∀ i, (L'.strand (eS i)).colour = (L.strand i).colour)
    (hband : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ((L'.strand (eS i)).arc (L'.strandChart (eS i))).band I t =
        ((L.strand i).arc (L.strandChart i)).band I t)
    (hlab : ∀ c, (L'.square (eQ c)).label = (L.square c).label)
    (hsq : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, L'.squareChart (eQ c) ((L'.square (eQ c)).map p) =
      L.squareChart c ((L.square c).map p)) :
    (graph hL').1.HasPieces (graph hL).1 (graph hL).1.loop (graph hL).1.edge
      (graph hL).1.coupon :=
  ⟨Equiv.refl _, eS, eQ, fun i => i.elim0, hcol, hlab, fun i => i.elim0, hband, hsq⟩

/-- A layout with the charts and shapes of another and the mapped colours has the pieces of a
colouring of that one's graph. -/
theorem exists_hasPieces_recolour {L' : StepLayout κ' Coupon' M} (hL : L.IsLaidOut I)
    (hL' : L'.IsLaidOut I) (eS : Fin L.numStrands ≃ Fin L'.numStrands)
    (eQ : Fin L.numSquares ≃ Fin L'.numSquares)
    (hS : ∀ i, L'.strandChart (eS i) = L.strandChart i ∧
      L'.strand (eS i) = (L.strand i).mapColour f)
    (hQ : ∀ c, L'.squareChart (eQ c) = L.squareChart c ∧
      (L'.square (eQ c)).map = (L.square c).map ∧
      (L'.square (eQ c)).label.bottom = (L.square c).label.bottom.map (Prod.map f id) ∧
      (L'.square (eQ c)).label.top = (L.square c).label.top.map (Prod.map f id)) :
    ∃ g, (graph hL').1.HasPieces ((graph hL).recolour f g).1
      ((graph hL).recolour f g).1.loop ((graph hL).recolour f g).1.edge
      ((graph hL).recolour f g).1.coupon := by
  have hex : ∀ c, ∃ box : Coupon' ((L.square c).label.bottom.map (Prod.map f id))
      ((L.square c).label.top.map (Prod.map f id)),
      (L.square c).label.mapLabel f box = (L'.square (eQ c)).label := fun c => by
    obtain ⟨-, -, hb, ht⟩ := hQ c
    generalize (L'.square (eQ c)).label = a at hb ht
    obtain ⟨s, t, x⟩ := a
    subst hb ht
    exact ⟨x, rfl⟩
  choose g' hg using hex
  refine ⟨g', Equiv.refl _, eS, eQ, fun i => i.elim0,
    fun i => congrArg StepStrand.colour (hS i).2, fun c => (hg c).symm, fun i => i.elim0,
    fun i t _ => ?_, fun c p _ => ?_⟩
  · show ((L'.strand (eS i)).arc (L'.strandChart (eS i))).band I t =
      ((L.strand i).arc (L.strandChart i)).band I t
    rw [(hS i).1, (hS i).2]
    rfl
  · show L'.squareChart (eQ c) ((L'.square (eQ c)).map p) = L.squareChart c ((L.square c).map p)
    exact congr (hQ c).1 (congrFun (hQ c).2.1 p)

end StepLayout

end Canon.Skein

end
