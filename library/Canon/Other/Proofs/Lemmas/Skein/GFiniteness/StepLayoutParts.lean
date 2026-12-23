import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutMaps
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture

/-!
# Layouts of indexed pieces and their parts

Strands and squares indexed by any finite types with a place for each end make a layout, the
places being used once as soon as each is used. A set of squares closed under the strands gives a
part of a layout, and the graph of the layout is, up to numbering, the union of those of the two
parts.

## Main definitions

* `Canon.Skein.StepLayout.ofPlaces`, `Canon.Skein.StepLayout.part`.

## Main statements

* `Canon.Skein.bijective_place`: places of apart strands are used once.
* `Canon.Skein.StepLayout.hasPieces_part`: a graph as the union of its parts.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {M : Type w}
  {ι κι : Type*}

/-- The upper end of a strand is higher than the lower one. -/
lemma StepStrand.point_endHeight_injective (S : StepStrand κ) :
    Injective fun s => S.point (S.endHeight s) := by
  have h := S.lo_lt_hi
  intro s s' he
  have he' : S.endHeight s = S.endHeight s' := congrArg (fun p : Space => p 1) he
  cases s <;> cases s' <;> simp only [StepStrand.endHeight, cond_true, cond_false] at he' <;>
    first | rfl | (exfalso; linarith)

/-- When each end lies at its place and the strands are apart, places are used once. -/
theorem bijective_place {χ : ι → Space → M} {S : ι → StepStrand κ} {χ' : κι → Space → M}
    {Q : κι → FlatSquare κ Coupon} {place : ι × Bool → Σ c, (Q c).label.Port}
    (hinj : ∀ i, Injective (χ i))
    (hend : ∀ q, χ q.1 ((S q.1).point ((S q.1).endHeight q.2)) =
      χ' (place q).1 ((Q (place q).1).map ((Q (place q).1).label.portPoint (place q).2)))
    (hne : ∀ i j, i ≠ j → ∀ y ∈ Icc (S i).lo (S i).hi, ∀ z ∈ Icc (S j).lo (S j).hi,
      χ i ((S i).point y) ≠ χ j ((S j).point z))
    (hsurj : Surjective place) : Bijective place := by
  refine ⟨?_, hsurj⟩
  rintro ⟨i, s⟩ ⟨j, s'⟩ h
  have he : χ i ((S i).point ((S i).endHeight s)) = χ j ((S j).point ((S j).endHeight s')) :=
    (hend (i, s)).trans ((congrArg (fun x : Σ c, (Q c).label.Port =>
      χ' x.1 ((Q x.1).map ((Q x.1).label.portPoint x.2))) h).trans (hend (j, s')).symm)
  have hmem : ∀ (k : ι) (b : Bool), (S k).endHeight b ∈ Icc (S k).lo (S k).hi := fun k b => by
    cases b <;> simp [StepStrand.endHeight, (S k).lo_lt_hi.le]
  obtain rfl : i = j := by_contra fun hij => hne i j hij _ (hmem i s) _ (hmem j s') he
  exact congrArg (Prod.mk i) ((S i).point_endHeight_injective (hinj i he))

variable [Finite ι] [Finite κι]

namespace StepLayout

/-- The layout of indexed strands and squares with their places. -/
def ofPlaces (χ : ι → Space → M) (S : ι → StepStrand κ) (χ' : κι → Space → M)
    (Q : κι → FlatSquare κ Coupon) (place : ι × Bool → Σ c, (Q c).label.Port)
    (h : Bijective place) : StepLayout κ Coupon M where
  numStrands := Nat.card ι
  numSquares := Nat.card κι
  strandChart i := χ ((Finite.equivFin ι).symm i)
  strand i := S ((Finite.equivFin ι).symm i)
  squareChart c := χ' ((Finite.equivFin κι).symm c)
  square c := Q ((Finite.equivFin κι).symm c)
  attach := (((Finite.equivFin ι).symm.prodCongr (Equiv.refl Bool)).trans
    (Equiv.ofBijective place h)).trans
      (Equiv.sigmaCongrLeft (β := fun c => (Q c).label.Port) (Finite.equivFin κι).symm).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {χ : ι → Space → M} {S : ι → StepStrand κ} {χ' : κι → Space → M}
  {Q : κι → FlatSquare κ Coupon} {place : ι × Bool → Σ c, (Q c).label.Port}

/-- The picture of a layout of indexed pieces is theirs. -/
theorem layoutPicture_ofPlaces (h : Bijective place) :
    (layoutPicture (ofPlaces χ S χ' Q place h).strandChart (ofPlaces χ S χ' Q place h).strand
        (ofPlaces χ S χ' Q place h).squareChart (ofPlaces χ S χ' Q place h).square :
      RibbonPicture κ Coupon I M) = layoutPicture χ S χ' Q :=
  Prod.ext ((Finite.equivFin ι).symm.surjective.iUnion_comp fun i =>
      (((S i).picture : SpacePicture κ Coupon).map (χ i) : RibbonPicture κ Coupon I M).ribbons)
    ((Finite.equivFin κι).symm.surjective.range_comp fun c =>
      ((fun p : Icc (0 : ℝ × ℝ) 1 => χ' c ((Q c).map p), (Q c).label) :
        (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel κ Coupon))

omit [TopologicalSpace M] in
/-- Where an end of a layout of indexed pieces lies. -/
lemma attach_ofPlaces (h : Bijective place) (i : Fin (Nat.card ι)) (s : Bool) :
    (Equiv.sigmaCongrLeft (β := fun c => (Q c).label.Port) (Finite.equivFin κι).symm)
        ((ofPlaces χ S χ' Q place h).attach (i, s)) =
      place ((Finite.equivFin ι).symm i, s) :=
  (Equiv.sigmaCongrLeft (β := fun c => (Q c).label.Port) _).apply_symm_apply _

variable [IsManifold I ∞ M]

/-- Indexed pieces make a layout when their charts are embeddings, they are apart, and each end
lies at its place on the side it is to lie on, the square being flat there in the chart of the
strand. -/
theorem isLaidOut_ofPlaces (h : Bijective place)
    (hχ : ∀ i, ContMDiff (𝓡 3) I ∞ (χ i) ∧ Injective (χ i) ∧
      ∀ p, Injective (mfderiv (𝓡 3) I (χ i) p))
    (hχ' : ∀ c, ContMDiff (𝓡 3) I ∞ (χ' c) ∧ Injective (χ' c) ∧
      ∀ p, Injective (mfderiv (𝓡 3) I (χ' c) p))
    (hSS : ∀ i j, i ≠ j → ∀ y ∈ Icc (S i).lo (S i).hi, ∀ z ∈ Icc (S j).lo (S j).hi,
      χ i ((S i).point y) ≠ χ j ((S j).point z))
    (hQQ : ∀ c c', c ≠ c' → ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      χ' c ((Q c).map p) ≠ χ' c' ((Q c').map q))
    (hSQ : ∀ i, ∀ y ∈ Ioo (S i).lo (S i).hi, ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      χ i ((S i).point y) ≠ χ' c ((Q c).map p))
    (hend : ∀ i s, (place (i, s)).2.isLeft = s ∧
      (Q (place (i, s)).1).label.portEnd (place (i, s)).2 = (S i).tip ∧
      ∃ (corner : Space) (r t : ℝ), 0 < r ∧ 0 < t ∧
        (∀ᶠ x in 𝓝[Icc (0 : ℝ × ℝ) 1] ((Q (place (i, s)).1).label.portPoint (place (i, s)).2),
          χ' (place (i, s)).1 ((Q (place (i, s)).1).map x) = χ i (flatCoupon corner r t x)) ∧
        flatCoupon corner r t ((Q (place (i, s)).1).label.portPoint (place (i, s)).2) =
          (S i).point ((S i).endHeight s)) :
    (ofPlaces χ S χ' Q place h).IsLaidOut I := by
  have key : ∀ (i : Fin (Nat.card ι)) (s : Bool)
      (x : Σ c, ((ofPlaces χ S χ' Q place h).square c).label.Port),
      (ofPlaces χ S χ' Q place h).attach (i, s) = x →
      x.2.isLeft = s ∧ ((ofPlaces χ S χ' Q place h).square x.1).label.portEnd x.2 =
        (S ((Finite.equivFin ι).symm i)).tip ∧
      ∃ (corner : Space) (r t : ℝ), 0 < r ∧ 0 < t ∧
        (∀ᶠ z in 𝓝[Icc (0 : ℝ × ℝ) 1]
            (((ofPlaces χ S χ' Q place h).square x.1).label.portPoint x.2),
          (ofPlaces χ S χ' Q place h).squareChart x.1
              (((ofPlaces χ S χ' Q place h).square x.1).map z) =
            χ ((Finite.equivFin ι).symm i) (flatCoupon corner r t z)) ∧
        flatCoupon corner r t (((ofPlaces χ S χ' Q place h).square x.1).label.portPoint x.2) =
          (S ((Finite.equivFin ι).symm i)).point
            ((S ((Finite.equivFin ι).symm i)).endHeight s) := by
    rintro i s ⟨c, p⟩ hx
    have e := attach_ofPlaces (χ := χ) (S := S) (χ' := χ') h i s
    rw [hx] at e
    obtain ⟨h₁, h₂, h₃⟩ := hend ((Finite.equivFin ι).symm i) s
    rw [← e] at h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  exact {
    smooth_strandChart := fun _ => (hχ _).1
    injective_strandChart := fun _ => (hχ _).2.1
    immersed_strandChart := fun _ => (hχ _).2.2
    smooth_squareChart := fun _ => (hχ' _).1
    injective_squareChart := fun _ => (hχ' _).2.1
    immersed_squareChart := fun _ => (hχ' _).2.2
    strand_ne_strand := fun _ _ hij => hSS _ _ ((Finite.equivFin ι).symm.injective.ne hij)
    square_ne_square := fun _ _ hc => hQQ _ _ ((Finite.equivFin κι).symm.injective.ne hc)
    strand_ne_square := fun _ y hy _ p hp => hSQ _ y hy _ p hp
    isLeft_attach := fun i s => (key i s _ rfl).1
    portEnd_attach := fun i s => (key i s _ rfl).2.1
    flat_attach := fun i s => (key i s _ rfl).2.2 }

section Part

variable (L : StepLayout κ Coupon M) (P : Fin L.numSquares → Prop)
  (hP : ∀ i, P (L.attach (i, false)).1 ↔ P (L.attach (i, true)).1)

/-- The places of the ends of the strands of a part. -/
def partPlace (q : {i // P (L.attach (i, false)).1} × Bool) :
    Σ c : {c // P c}, (L.square c.1).label.Port :=
  ⟨⟨(L.attach (q.1.1, q.2)).1, by
      cases q.2
      exacts [q.1.2, (hP q.1.1).1 q.1.2]⟩, (L.attach (q.1.1, q.2)).2⟩

omit [TopologicalSpace M] in
/-- The places of a part are used once. -/
lemma bijective_partPlace : Bijective (L.partPlace P hP) := by
  refine ⟨fun q q' e => ?_, ?_⟩
  · have e' : L.attach (q.1.1, q.2) = L.attach (q'.1.1, q'.2) :=
      congrArg (fun z : Σ c : {c // P c}, (L.square c.1).label.Port =>
        (⟨z.1.1, z.2⟩ : Σ c, (L.square c).label.Port)) e
    have h := L.attach.injective e'
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  · rintro ⟨⟨c, hc⟩, p⟩
    obtain ⟨⟨i, s⟩, hi⟩ := L.attach.surjective ⟨c, p⟩
    have hpi : P (L.attach (i, false)).1 := by
      cases s
      · rw [hi]; exact hc
      · refine (hP i).2 ?_
        rw [hi]; exact hc
    refine ⟨(⟨i, hpi⟩, s), ?_⟩
    have key : ∀ x : Σ c, (L.square c).label.Port, x = ⟨c, p⟩ → ∀ hx : P x.1,
        (⟨⟨x.1, hx⟩, x.2⟩ : Σ c : {c // P c}, (L.square c.1).label.Port) = ⟨⟨c, hc⟩, p⟩ := by
      rintro _ rfl hx
      rfl
    exact key _ hi _

/-- The part of a layout on a set of squares closed under its strands. -/
def part : StepLayout κ Coupon M :=
  ofPlaces (fun i : {i // P (L.attach (i, false)).1} => L.strandChart i) (fun i => L.strand i)
    (fun c : {c // P c} => L.squareChart c) (fun c => L.square c) (L.partPlace P hP)
    (L.bijective_partPlace P hP)

variable {L P hP}

/-- A part of a layout is one. -/
theorem isLaidOut_part (hL : L.IsLaidOut I) : (L.part P hP).IsLaidOut I :=
  isLaidOut_ofPlaces _
    (fun i => ⟨hL.smooth_strandChart i, hL.injective_strandChart i, hL.immersed_strandChart i⟩)
    (fun c => ⟨hL.smooth_squareChart c, hL.injective_squareChart c, hL.immersed_squareChart c⟩)
    (fun i j hij => hL.strand_ne_strand i j fun e => hij (Subtype.ext e))
    (fun c c' hc => hL.square_ne_square c c' fun e => hc (Subtype.ext e))
    (fun i y hy c => hL.strand_ne_square i y hy c)
    fun i s => ⟨hL.isLeft_attach i s, hL.portEnd_attach i s, hL.flat_attach i s⟩

/-- The two parts of a layout do not meet. -/
theorem disjoint_image_part (hL : L.IsLaidOut I) :
    Disjoint (graph (isLaidOut_part (hP := hP) hL)).1.image
      (graph (isLaidOut_part (P := fun c => ¬P c) (hP := fun i => not_congr (hP i)) hL)).1.image :=
    by
  have hend : ∀ i, ∀ y ∈ Icc (L.strand i).lo (L.strand i).hi, ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      L.strandChart i ((L.strand i).point y) = L.squareChart c ((L.square c).map p) →
        ∃ s, c = (L.attach (i, s)).1 := by
    intro i y hy c p hp he
    obtain ⟨s, rfl⟩ : ∃ s, (L.strand i).endHeight s = y := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy with h | h | h
      exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩, absurd he (hL.strand_ne_square i y h c p hp)]
    obtain ⟨corner, r, t, -, -, hev, hpt⟩ := hL.flat_attach i s
    refine ⟨s, by_contra fun hne => hL.square_ne_square c _ hne p hp _
      (CouponLabel.portPoint_mem _ (L.attach (i, s)).2) ?_⟩
    rw [← he, ← hpt]
    exact (hev.self_of_nhdsWithin (CouponLabel.portPoint_mem _ _)).symm
  have hmem : ∀ i s, P (L.attach (i, s)).1 ↔ P (L.attach (i, false)).1 := fun i s => by
    cases s
    exacts [Iff.rfl, (hP i).symm]
  rw [image_graph, image_graph]
  refine disjoint_left.2 fun x hx hx' => ?_
  simp only [mem_union, mem_iUnion, mem_image] at hx hx'
  rcases hx with ⟨i, y, hy, rfl⟩ | ⟨c, p, hp, rfl⟩ <;>
    rcases hx' with ⟨j, z, hz, he⟩ | ⟨d, q, hq, he⟩
  · exact hL.strand_ne_strand _ _ (fun e => ((Finite.equivFin _).symm j).2
      (e ▸ ((Finite.equivFin _).symm i).2)) y hy z hz he.symm
  · obtain ⟨s, hs⟩ := hend _ y hy _ q hq he.symm
    exact ((Finite.equivFin _).symm d).2 (hs ▸ (hmem _ s).2 ((Finite.equivFin _).symm i).2)
  · obtain ⟨s, hs⟩ := hend _ z hz _ p hp he
    exact ((Finite.equivFin _).symm j).2 ((hmem _ s).1 (hs ▸ ((Finite.equivFin _).symm c).2))
  · exact hL.square_ne_square _ _ (fun e => ((Finite.equivFin _).symm d).2
      (e ▸ ((Finite.equivFin _).symm c).2)) p hp q hq he.symm

/-- Numbering the two kinds of indices one after the other. -/
private def compl {n : ℕ} (p : Fin n → Prop) :
    Fin (Nat.card {i // p i} + Nat.card {i // ¬p i}) ≃ Fin n :=
  open scoped Classical in
  finSumFinEquiv.symm.trans (((Finite.equivFin _).symm.sumCongr (Finite.equivFin _).symm).trans
    (Equiv.sumCompl p))

/-- The numbering of the first kind. -/
private lemma compl_inl {n : ℕ} (p : Fin n → Prop) (i : Fin (Nat.card {i // p i})) :
    compl p (finSumFinEquiv (Sum.inl i)) = ((Finite.equivFin _).symm i).1 := by
  simp only [compl, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_apply_inl]

/-- The numbering of the second kind. -/
private lemma compl_inr {n : ℕ} (p : Fin n → Prop) (i : Fin (Nat.card {i // ¬p i})) :
    compl p (finSumFinEquiv (Sum.inr i)) = ((Finite.equivFin _).symm i).1 := by
  simp only [compl, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.sumCompl_apply_inr]

/-- The graph of a layout has the pieces of the union of those of its two parts. -/
theorem hasPieces_part (hL : L.IsLaidOut I) :
    (graph hL).1.HasPieces
      ((graph (isLaidOut_part (hP := hP) hL)).union
        (graph (isLaidOut_part (P := fun c => ¬P c) (hP := fun i => not_congr (hP i)) hL))
        (disjoint_image_part hL)).1
      ((graph (isLaidOut_part (hP := hP) hL)).union
        (graph (isLaidOut_part (P := fun c => ¬P c) (hP := fun i => not_congr (hP i)) hL))
        (disjoint_image_part hL)).1.loop
      ((graph (isLaidOut_part (hP := hP) hL)).union
        (graph (isLaidOut_part (P := fun c => ¬P c) (hP := fun i => not_congr (hP i)) hL))
        (disjoint_image_part hL)).1.edge
      ((graph (isLaidOut_part (hP := hP) hL)).union
        (graph (isLaidOut_part (P := fun c => ¬P c) (hP := fun i => not_congr (hP i)) hL))
        (disjoint_image_part hL)).1.coupon := by
  refine (hasPieces_sum _ _ (disjoint_image_part hL)).trans ?_
  refine hasPieces_of_equiv (isLaidOut_sum _ _ (disjoint_image_part hL)) hL
    (compl fun i => P (L.attach (i, false)).1) (compl P) ?_ ?_ ?_ ?_
  all_goals
    intro i
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i <;> simp only [StepLayout.sum, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr]
    all_goals first
      | (erw [compl_inl]; rfl) | (erw [compl_inr]; rfl)
      | (intro t ht; erw [compl_inl]; rfl) | (intro t ht; erw [compl_inr]; rfl)

end Part

end StepLayout

end Canon.Skein

end
