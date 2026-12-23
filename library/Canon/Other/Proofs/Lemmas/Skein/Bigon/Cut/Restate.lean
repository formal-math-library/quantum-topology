import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.CoordBand
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# New signs at the right edge of the bigon

The ends of a tangle over the right edge of the bigon have different heights, so they and their
signs are recorded by their heights. An isotopy keeps their order, and giving them new signs
commutes with isotopy.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Bigon

variable {α β : StatedTangle bigon.punctured}

/-- Two points on one edge have the same first strip coordinate. -/
lemma stripInv_eq_of_sameBoundaryEdge {x y : bigon.punctured} (h : SameBoundaryEdge x y) :
    (stripInv x).1 = (stripInv y).1 := by
  have hx : (𝓡∂ 2).IsBoundaryPoint x :=
    (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩ : x ∈ (𝓡∂ 2).boundary bigon.punctured)
  have hy : (𝓡∂ 2).IsBoundaryPoint y :=
    connectedComponentIn_subset ((𝓡∂ 2).boundary bigon.punctured) x h
  refine eq_of_sameBoundaryEdge_stripPoint (y := (stripInv x).2) (y' := (stripInv y).2)
    (isBoundaryPoint_iff (q := (x, (0 : ℝ))).1 hx) (isBoundaryPoint_iff (q := (y, (0 : ℝ))).1 hy) ?_
  rwa [stripPoint_stripInv, stripPoint_stripInv]

/-- Two points on the right edge lie on one edge. -/
lemma sameBoundaryEdge_of_right {x y : bigon.punctured} (hx : (stripInv x).1 = 1)
    (hy : (stripInv y).1 = 1) : SameBoundaryEdge x y :=
  sameBoundaryEdge_of_eq (p := (x, (0 : ℝ))) (q := (y, (0 : ℝ))) (.inr hx) (hx.trans hy.symm)

/-- An end on the right edge is determined by its height. -/
lemma end_eq_of_height (α : StatedTangle bigon.punctured) {p q : α.End}
    (hp : (stripInv (α.endPoint p).proj.1).1 = 1) (hq : (stripInv (α.endPoint q).proj.1).1 = 1)
    (h : (α.endPoint p).height = (α.endPoint q).height) : p = q :=
  not_not.1 fun hne => α.isTangleBand.heights_ne p q hne (sameBoundaryEdge_of_right hp hq) h

open scoped Classical in
/-- The heights of the ends on the right edge. -/
def rightHeights (α : StatedTangle bigon.punctured) : Finset ℝ :=
  ({p : α.End | (stripInv (α.endPoint p).proj.1).1 = 1} : Finset α.End).image
    fun p => (α.endPoint p).height

lemma mem_rightHeights {h : ℝ} : h ∈ rightHeights α ↔
    ∃ p : α.End, (stripInv (α.endPoint p).proj.1).1 = 1 ∧ (α.endPoint p).height = h := by
  simp [rightHeights]

lemma mem_rightHeights_iff_statedEnds {h : ℝ} : h ∈ rightHeights α ↔
    ∃ q ∈ α.statedEnds, (stripInv q.1.1).1 = 1 ∧ q.1.2 = h := by
  rw [mem_rightHeights]
  simp only [StatedTangle.statedEnds, exists_range_iff]
  rfl

/-- The heights of the ends on the right edge, from the top. -/
def rightList (α : StatedTangle bigon.punctured) : List ℝ :=
  (rightHeights α).sort (· ≥ ·)

lemma mem_rightList {h : ℝ} : h ∈ rightList α ↔ h ∈ rightHeights α := Finset.mem_sort _

lemma nodup_rightList : (rightList α).Nodup := Finset.sort_nodup _ _

lemma pairwise_rightList : (rightList α).Pairwise (· > ·) :=
  (Finset.pairwise_sort _ _).imp₂ (fun _ _ h hne => lt_of_le_of_ne h hne.symm) nodup_rightList

lemma rightList_eq {L : List ℝ} (hL : L.Pairwise (· > ·))
    (hm : ∀ h, h ∈ L ↔ h ∈ rightHeights α) : rightList α = L :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => absurd h' (not_lt.2 h.le)) pairwise_rightList hL
    ((List.perm_ext_iff_of_nodup nodup_rightList (hL.imp fun h => h.ne')).2 fun h => by
      rw [mem_rightList, hm])

open scoped Classical in
/-- The sign of the end on the right edge at a height. -/
def rightSign (α : StatedTangle bigon.punctured) (h : ℝ) : ℤˣ :=
  if ∃ p : α.End, (stripInv (α.endPoint p).proj.1).1 = 1 ∧ (α.endPoint p).height = h ∧
    α.state p = 1 then 1 else -1

lemma rightSign_height (α : StatedTangle bigon.punctured) {p : α.End}
    (hp : (stripInv (α.endPoint p).proj.1).1 = 1) :
    rightSign α (α.endPoint p).height = α.state p := by
  classical
  rcases Int.units_eq_one_or (α.state p) with h | h
  · rw [rightSign, if_pos ⟨p, hp, rfl, h⟩, h]
  · rw [rightSign, if_neg ?_, h]
    rintro ⟨q, hq, hh, h'⟩
    rw [end_eq_of_height α hq hp hh, h] at h'
    exact absurd h' (by decide)

lemma rightSign_eq {q : (bigon.punctured × ℝ) × ℤˣ} (hq : q ∈ α.statedEnds)
    (hr : (stripInv q.1.1).1 = 1) : rightSign α q.1.2 = q.2 := by
  obtain ⟨p, rfl⟩ := hq
  exact rightSign_height α hr

/-- The tangle with the sign `g h` at the end on the right edge at the height `h`. -/
def restate (α : StatedTangle bigon.punctured) (g : ℝ → ℤˣ) : StatedTangle bigon.punctured :=
  ⟨α.toTangle, fun p =>
    if (stripInv (α.endPoint p).proj.1).1 = 1 then g (α.endPoint p).height else α.state p⟩

lemma restate_congr {g g' : ℝ → ℤˣ} (h : ∀ k ∈ rightHeights α, g' k = g k) :
    restate α g = restate α g' := by
  refine congrArg (StatedTangle.mk α.toTangle) (funext fun p => ?_)
  split_ifs with hp
  exacts [(h _ (mem_rightHeights.2 ⟨p, hp, rfl⟩)).symm, rfl]

/-- The effect of new signs at the right edge on a signed point. -/
def restateEnd (g : ℝ → ℤˣ) (q : (bigon.punctured × ℝ) × ℤˣ) : (bigon.punctured × ℝ) × ℤˣ :=
  (q.1, if (stripInv q.1.1).1 = 1 then g q.1.2 else q.2)

lemma statedEnds_restate (α : StatedTangle bigon.punctured) (g : ℝ → ℤˣ) :
    (restate α g).statedEnds = restateEnd g '' α.statedEnds := by
  simp only [StatedTangle.statedEnds, ← range_comp]
  rfl

/-- New signs keep agreement in a column. -/
lemma agrees_restate {π : EuclideanSpace ℝ (Fin 3) → bigon.punctured}
    {box : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ} {K : Set (FramedPoint bigon.punctured)}
    {E : Set ((bigon.punctured × ℝ) × ℤˣ)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} (h : AgreesInColumn π box c r K E S e α)
    (g : ℝ → ℤˣ) :
    AgreesInColumn π box c r K (restateEnd g '' E) S
      ((fun q => (q.1, (restateEnd g (column π c r q.1, q.2)).2)) '' e) (restate α g) := by
  refine ⟨h.1, ?_⟩
  rw [statedEnds_restate, h.2, image_union, columnEnds, columnEnds, image_image, image_image]
  rfl

/-- An isotopy moves the heights at the right edge by a map keeping their order, and the tangles
with corresponding new signs are isotopic. -/
theorem exists_height_map (h : α.IsotopyStep β) :
    ∃ φ : ℝ → ℝ, rightList β = (rightList α).map φ ∧
      (∀ k ∈ rightList α, rightSign β (φ k) = rightSign α k) ∧
      ∀ g g' : ℝ → ℤˣ, (∀ k ∈ rightList α, g' (φ k) = g k) →
        (restate α g).IsIsotopic (restate β g') := by
  classical
  obtain ⟨e, w, hvia, hs⟩ := h
  obtain ⟨e', r', Φ, Ψ, -, hΨ, hband, -, h0, -, h1⟩ := id hvia
  let E : α.End → β.End := fun p => (e p.1, xor (w p.1) p.2)
  let c : α.End → ℝ → bigon.punctured × ℝ := fun p s => (Ψ p.1 (s, endTime p.2)).proj
  have hc : ∀ p, ContinuousOn (c p) (Icc 0 1) := fun p =>
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ) _).comp_continuousOn
      ((hΨ p.1).continuousOn.comp (by fun_prop) fun s _ => ⟨trivial, endTime_mem p.2⟩)
  have e0 : ∀ p, c p 0 = (α.endPoint p).proj := fun p =>
    congrArg (·.proj) (h0 p.1 _ (endTime_mem p.2))
  have e1 : ∀ p, c p 1 = (β.endPoint (E p)).proj := fun p => by
    refine congrArg (·.proj) ((h1 p.1 _ (endTime_mem p.2)).trans ?_)
    show _ = β.endPoint (e p.1, xor (w p.1) p.2)
    cases w p.1 <;> cases p.2 <;> simp [Tangle.endPoint, endTime]
  have hedge : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, (stripInv (c p s).1).1 = (stripInv (c p 0).1).1 := by
    intro p s hs'
    refine stripInv_eq_of_sameBoundaryEdge ?_
    refine ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image (fun t => (c p t).1)
      (continuous_fst.comp_continuousOn (hc p))).subset_connectedComponentIn
      (mem_image_of_mem _ hs') (F := (𝓡∂ 2).boundary bigon.punctured)
      (image_subset_iff.2 fun t _ => (hband t).end_boundary p.1 p.2)
      (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
  have hright : ∀ p, (stripInv (β.endPoint (E p)).proj.1).1 =
      (stripInv (α.endPoint p).proj.1).1 := fun p => by
    rw [← e1, ← e0]
    exact hedge p 1 (right_mem_Icc.2 zero_le_one)
  have hsurj : Surjective E := fun q => ⟨(e.symm q.1, xor (w (e.symm q.1)) q.2), by
    simp [E]⟩
  have hmono : ∀ p q, (stripInv (α.endPoint p).proj.1).1 = 1 →
      (stripInv (α.endPoint q).proj.1).1 = 1 → (α.endPoint p).height < (α.endPoint q).height →
      (β.endPoint (E p)).height < (β.endPoint (E q)).height := by
    intro p q hp hq hlt
    by_contra hge
    have hd : ContinuousOn (fun s => (c q s).2 - (c p s).2) (Icc 0 1) :=
      (continuous_snd.comp_continuousOn (hc q)).sub (continuous_snd.comp_continuousOn (hc p))
    obtain ⟨s, hs', hz⟩ := intermediate_value_Icc' zero_le_one hd
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [e1, e1]; exact sub_nonpos.2 (not_lt.1 hge),
        by rw [e0, e0]; exact (sub_pos.2 hlt).le⟩)
    refine (hband s).heights_ne q p (by rintro rfl; exact lt_irrefl _ hlt) ?_ (sub_eq_zero.1 hz)
    refine sameBoundaryEdge_of_right ?_ ?_
    · exact (hedge q s hs').trans (by rwa [e0])
    · exact (hedge p s hs').trans (by rwa [e0])
  let φ : ℝ → ℝ := fun k =>
    if hk : ∃ p : α.End, (stripInv (α.endPoint p).proj.1).1 = 1 ∧ (α.endPoint p).height = k then
      (β.endPoint (E hk.choose)).height else k
  have hφ : ∀ p, (stripInv (α.endPoint p).proj.1).1 = 1 →
      φ (α.endPoint p).height = (β.endPoint (E p)).height := fun p hp => by
    have hk : ∃ q : α.End, (stripInv (α.endPoint q).proj.1).1 = 1 ∧
        (α.endPoint q).height = (α.endPoint p).height := ⟨p, hp, rfl⟩
    simp only [φ, dif_pos hk, end_eq_of_height α hk.choose_spec.1 hp hk.choose_spec.2]
  refine ⟨φ, rightList_eq (List.pairwise_map.2 (pairwise_rightList.imp_of_mem ?_)) fun k => ?_,
    fun k hk => ?_, fun g g' hg => .rel _ _ ⟨e, w, hvia, fun i b => ?_⟩⟩
  · intro a b ha hb hab
    obtain ⟨p, hp, rfl⟩ := mem_rightHeights.1 (mem_rightList.1 ha)
    obtain ⟨q, hq, rfl⟩ := mem_rightHeights.1 (mem_rightList.1 hb)
    rw [hφ p hp, hφ q hq]
    exact hmono q p hq hp hab
  · simp only [List.mem_map, mem_rightList, mem_rightHeights]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨E p, (hright p).trans hp, (hφ p hp).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, rfl⟩ := hsurj q
      exact ⟨_, ⟨p, (hright p).symm.trans hq, rfl⟩, hφ p ((hright p).symm.trans hq)⟩
  · obtain ⟨p, hp, rfl⟩ := mem_rightHeights.1 (mem_rightList.1 hk)
    rw [hφ p hp, rightSign_height β ((hright p).trans hp), rightSign_height α hp]
    exact hs p.1 p.2
  · show (if (stripInv (β.endPoint (E (i, b))).proj.1).1 = 1 then
        g' (β.endPoint (E (i, b))).height else β.state (E (i, b))) =
      if (stripInv (α.endPoint (i, b)).proj.1).1 = 1 then g (α.endPoint (i, b)).height
        else α.state (i, b)
    by_cases hp : (stripInv (α.endPoint (i, b)).proj.1).1 = 1
    · rw [if_pos ((hright _).trans hp), if_pos hp, ← hφ _ hp]
      exact hg _ (mem_rightList.2 (mem_rightHeights.2 ⟨_, hp, rfl⟩))
    · rw [if_neg (fun h' => hp ((hright _).symm.trans h')), if_neg hp]
      exact hs i b

end Canon.Skein.Bigon

end
