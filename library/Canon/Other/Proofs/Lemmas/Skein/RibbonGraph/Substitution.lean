import Canon.Other.Proofs.Knot.Surface.BandLink
import Canon.Other.Proofs.Knot.Tangle.MapColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MapEnds
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Recolour
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# Substitution of colours in ribbon graphs and their drawings

A map of colours with a map of coupons, defined for all ends, turns isotopic closed ribbon graphs
into isotopic ones, and a drawing of a sliced diagram into a drawing of the diagram with the new
colours. More generally a map of ends that commutes with turning round gives, from a picture of a
word of slices, one of the word with the new ends.

## Main definitions

* `Canon.ClosedEmbeddedRibbonGraph.substitute`
* `Canon.Skein.RibbonPicture.mapEnds`, `Canon.Skein.RibbonPicture.mapColours`

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.IsIsotopic.substitute`
* `Canon.Skein.IsWordPicture.mapEnds`, `Canon.Skein.IsDrawing.mapColours`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

universe u u' v v' w

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} (f : κ → κ')
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f id)) (t.map (Prod.map f id)))

/-- A label with new colours and coupons. -/
abbrev CouponLabel.mapColours (a : CouponLabel κ Coupon) : CouponLabel κ' Coupon' :=
  a.mapLabel f (g a.box)

namespace ClosedEmbeddedRibbonGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The graph with the colours and coupons replaced by their images. -/
def substitute (G : ClosedEmbeddedRibbonGraph κ Coupon I M) :
    ClosedEmbeddedRibbonGraph κ' Coupon' I M :=
  G.recolour f fun c => g (G.1.label c).box

variable {f g}

/-- Substitution keeps the pieces. -/
theorem hasPieces_substitute {S T : ClosedEmbeddedRibbonGraph κ Coupon I M}
    {loop : Fin T.1.numLoops → ℝ → TangentBundle I M}
    {edge : Fin T.1.numEdges → ℝ → TangentBundle I M} {coupon : Fin T.1.numCoupons → ℝ × ℝ → M}
    (h : S.1.HasPieces T.1 loop edge coupon) :
    (S.substitute f g).1.HasPieces (T.substitute f g).1 loop edge coupon := by
  obtain ⟨eL, eE, eC, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨eL, eE, eC, fun i => congrArg f (h₁ i), fun i => congrArg f (h₂ i),
    fun c => congrArg (CouponLabel.mapColours f g) (h₃ c), h₄, h₅, h₆⟩

/-- Substitution takes isotopic graphs to isotopic graphs. -/
theorem IsIsotopic.substitute {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (h : T.IsIsotopic T') : (T.substitute f g).IsIsotopic (T'.substitute f g) := by
  induction h with
  | rel T T' h =>
    obtain ⟨loop, edge, coupon, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
    refine Relation.EqvGen.rel _ _ ⟨loop, edge, coupon, h₁, h₂, h₃, fun s => ?_, h₅, h₆, h₇,
      hasPieces_substitute h₈⟩
    obtain ⟨S, hS⟩ := h₄ s
    exact ⟨_, hasPieces_substitute hS⟩
  | refl T => exact Relation.EqvGen.refl _
  | symm T T' _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans T T' T'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

end ClosedEmbeddedRibbonGraph

namespace Skein

open SlicedTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  (T : TangleEnd κ → TangleEnd κ')
  (gT : ∀ {s t : List (TangleEnd κ)}, Coupon s t → Coupon' (s.map T) (t.map T))

/-- A point of a ribbon after `T`: it takes the colour that `T` gives to the upward end of its
colour and is turned round, framing and direction negated, when `T` makes that end downward. -/
def RibbonPoint.mapEnd (d : RibbonPoint κ I M) : RibbonPoint κ' I M :=
  bif (T (d.colour, true)).2 then (d.framed, d.direction, (T (d.colour, true)).1)
  else (negVector I d.framed, negVector I d.direction, (T (d.colour, true)).1)

theorem RibbonPoint.proj_mapEnd (d : RibbonPoint κ I M) :
    (d.mapEnd T).framed.proj = d.framed.proj := by
  unfold RibbonPoint.mapEnd
  cases (T (d.colour, true)).2 <;> rfl

theorem RibbonPoint.colour_mapEnd (d : RibbonPoint κ I M) :
    (d.mapEnd T).colour = (T (d.colour, true)).1 := by
  unfold RibbonPoint.mapEnd
  cases (T (d.colour, true)).2 <;> rfl

namespace RibbonPicture

/-- The picture with new ends and coupons. -/
def mapEnds (P : RibbonPicture κ Coupon I M) : RibbonPicture κ' Coupon' I M :=
  (RibbonPoint.mapEnd T '' P.ribbons, (fun c => (c.1, ⟨_, _, gT c.2.box⟩)) '' P.coupons)

/-- The picture with new colours and coupons. -/
def mapColours (P : RibbonPicture κ Coupon I M) : RibbonPicture κ' Coupon' I M :=
  P.mapEnds (Prod.map f _root_.id) g

theorem ribbonSet_mapEnds (P : RibbonPicture κ Coupon I M) :
    (P.mapEnds T gT).ribbonSet = P.ribbonSet :=
  (image_image _ _ _).trans (image_congr fun d _ => d.proj_mapEnd T)

theorem points_mapEnds (P : RibbonPicture κ Coupon I M) :
    (P.mapEnds T gT).points = P.points := by
  simp only [points, ribbonSet_mapEnds]
  simp only [mapEnds, coupons, biUnion_image]

theorem restrict_mapEnds (P : RibbonPicture κ Coupon I M) (U : Set M) :
    (P.mapEnds T gT).restrict U = (P.restrict U).mapEnds T gT := by
  refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun c => ?_)
  · constructor
    · rintro ⟨⟨d, hd, rfl⟩, hU⟩
      exact ⟨d, ⟨hd, d.proj_mapEnd T ▸ hU⟩, rfl⟩
    · rintro ⟨d, ⟨hd, hU⟩, rfl⟩
      exact ⟨⟨d, hd, rfl⟩, (d.proj_mapEnd T).symm ▸ hU⟩
  · constructor
    · rintro ⟨⟨c, hc, rfl⟩, hU⟩
      exact ⟨c, ⟨hc, hU⟩, rfl⟩
    · rintro ⟨c, ⟨hc, hU⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, hU⟩

variable [IsManifold I ∞ M]

theorem ofGraph_substitute (G : ClosedEmbeddedRibbonGraph κ Coupon I M) :
    ofGraph (G.substitute f g).1 = (ofGraph G.1).mapColours f g := by
  refine Prod.ext (Set.ext fun d => ?_) ?_
  · constructor
    · rintro ⟨e, t, ht, r, hr, rfl⟩
      refine ⟨_, ⟨e, t, ht, r, hr, rfl⟩, ?_⟩
      rcases e with e | e <;> rfl
    · rintro ⟨_, ⟨e, t, ht, r, hr, rfl⟩, rfl⟩
      refine ⟨e, t, ht, r, hr, ?_⟩
      rcases e with e | e <;> rfl
  · show range _ = _ '' range _
    exact range_comp (fun c : (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel κ Coupon =>
      (c.1, c.2.mapColours f g)) fun c => (fun p : Icc (0 : ℝ × ℝ) 1 => G.1.coupon c p, G.1.label c)

variable {f g} in
theorem IsOfArcs.mapColours {P : RibbonPicture κ Coupon I M} (h : P.IsOfArcs) :
    (P.mapColours f g).IsOfArcs := by
  obtain ⟨n, b, x, h₁, h₂, h₃⟩ := h
  refine ⟨n, b, fun i => f (x i), h₁, h₂, ?_⟩
  show _ '' P.ribbons = _
  rw [h₃, image_iUnion]
  refine iUnion_congr fun i => Set.ext fun d => ?_
  constructor
  · rintro ⟨_, ⟨t, ht, r, hr, rfl⟩, rfl⟩
    exact ⟨t, ht, r, hr, rfl⟩
  · rintro ⟨t, ht, r, hr, rfl⟩
    exact ⟨_, ⟨t, ht, r, hr, rfl⟩, rfl⟩

end RibbonPicture

/-- The coordinates of the opposite vector. -/
lemma coord_neg (i : Fin 3) (v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    coord i (negVector (𝓡 3) v) = -coord i v :=
  map_neg (EuclideanSpace.proj i) v.2

variable {T gT}
variable (hT : ∀ a, T a.flip = (T a).flip)
include hT

/-- Strands of a picture, numbered again by `σ`, are strands of the picture with new ends. -/
theorem IsStrands.mapEnds {P : SpacePicture κ Coupon} {n m : ℕ} {e : Fin n → TangleEnd κ}
    {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsStrands P e lo hi γ)
    (σ : Fin m ≃ Fin n) {e' : Fin m → TangleEnd κ'} {lo' hi' : Fin m → ℝ}
    (he : ∀ i, e' i = T (e (σ i))) (hlo : ∀ i, lo' i = lo (σ i))
    (hhi : ∀ i, hi' i = hi (σ i)) :
    IsStrands (P.mapEnds T gT) e' lo' hi' fun i => γ (σ i) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun i => by rw [hlo, hhi]; exact h₁ _, fun i => by rw [hlo, hhi]; exact h₂ _, ?_, ?_⟩
  · rw [RibbonPicture.ribbonSet_mapEnds, h₃]
    simp only [hlo, hhi]
    exact (σ.surjective.iUnion_comp fun i => γ i '' Icc (lo i) (hi i)).symm
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨hl, hdir⟩ := h₄ d hd
    refine ⟨?_, fun i y hy hp => ?_⟩
    · unfold RibbonPoint.mapEnd
      cases (T (d.colour, true)).2
      · obtain ⟨h0, h1⟩ := hl
        simp only [IsFramedLeft, RibbonPoint.framed, RibbonPoint.direction, cond_false, coord_neg,
          neg_mul_neg, neg_eq_zero]
        exact ⟨h0, h1⟩
      · exact hl
    rw [hlo, hhi] at hy
    obtain ⟨hc, hd'⟩ := hdir (σ i) y hy (by rwa [d.proj_mapEnd T] at hp)
    rw [he]
    generalize e (σ i) = a at hc hd'
    obtain ⟨c, b⟩ := a
    dsimp only at hc hd'
    subst hc
    rw [d.colour_mapEnd T]
    have hdown : T (d.colour, false) = (T (d.colour, true)).flip := hT (d.colour, true)
    cases b
    · rw [hdown]
      refine ⟨rfl, ?_⟩
      unfold RibbonPoint.mapEnd
      cases hk : (T (d.colour, true)).2
      · simpa [RibbonPoint.direction, coord_neg, TangleEnd.flip, hk] using hd'
      · simpa [RibbonPoint.direction, coord_neg, TangleEnd.flip, hk] using hd'
    · refine ⟨rfl, ?_⟩
      unfold RibbonPoint.mapEnd
      cases hk : (T (d.colour, true)).2
      · simpa [RibbonPoint.direction, coord_neg, hk] using hd'
      · simpa [RibbonPoint.direction, coord_neg, hk] using hd'

theorem IsVertical.mapEnds {P : SpacePicture κ Coupon} {s : List (TangleEnd κ)} {a b : ℝ}
    (h : IsVertical P s a b) : IsVertical (P.mapEnds T gT) (s.map T) a b := by
  obtain ⟨hc, γ, hγ, hord⟩ := h
  refine ⟨by simp [RibbonPicture.mapEnds, RibbonPicture.coupons] at hc ⊢; exact hc,
    fun i => γ (finCongr (List.length_map _) i), hγ.mapEnds hT (finCongr (List.length_map _))
      (fun i => by simp) (fun _ => rfl) fun _ => rfl, fun i j hij => hord _ _ hij⟩

theorem IsElementary.mapEnds {P : SpacePicture κ Coupon} {a b : ℝ}
    {x : Generator κ Coupon} (h : IsElementary P a b x) :
    IsElementary (P.mapEnds T gT) a b (x.mapEnds T gT) := by
  cases x with
  | crossing x y o =>
    obtain ⟨hc, γ, m, hm, hγ, hrest⟩ := h
    refine ⟨by simp [RibbonPicture.mapEnds, RibbonPicture.coupons] at hc ⊢; exact hc, γ, m, hm,
      hγ.mapEnds hT (Equiv.refl _) (fun i => ?_) (fun _ => rfl) fun _ => rfl, hrest⟩
    fin_cases i <;> rfl
  | cup x =>
    obtain ⟨hc, γ, m, hm, hγ, hrest⟩ := h
    refine ⟨by simp [RibbonPicture.mapEnds, RibbonPicture.coupons] at hc ⊢; exact hc, γ, m, hm,
      hγ.mapEnds hT (Equiv.refl _) (fun i => ?_) (fun _ => rfl) fun _ => rfl, hrest⟩
    fin_cases i
    exacts [rfl, (hT x).symm]
  | cap x =>
    obtain ⟨hc, γ, m, hm, hγ, hrest⟩ := h
    refine ⟨by simp [RibbonPicture.mapEnds, RibbonPicture.coupons] at hc ⊢; exact hc, γ, m, hm,
      hγ.mapEnds hT (Equiv.refl _) (fun i => ?_) (fun _ => rfl) fun _ => rfl, hrest⟩
    fin_cases i
    exacts [rfl, (hT x).symm]
  | @coupon s t box =>
    obtain ⟨c, r, k, γ, hr, hk, ha, hb, hcp, hγ, hbot, htop, hob, hot⟩ := h
    have hs : (s.map T).length = s.length := List.length_map _
    have ht : (t.map T).length = t.length := List.length_map _
    let σ := finCongr (congrArg₂ (· + ·) hs ht)
    have σl : ∀ i, σ (Fin.castAdd _ i) = Fin.castAdd _ (finCongr hs i) := fun i => Fin.ext rfl
    have σr : ∀ j, σ (Fin.natAdd _ j) = Fin.natAdd _ (finCongr ht j) := fun j =>
      Fin.ext (by simp [σ])
    refine ⟨c, r, k, fun i => γ (σ i), hr, hk, ha, hb, ?_, hγ.mapEnds hT σ ?_ ?_ ?_, fun i => ?_,
      fun j => ?_, fun i i' hi y hy => ?_, fun j j' hj y hy => ?_⟩
    · simp only [RibbonPicture.mapEnds, RibbonPicture.coupons] at hcp ⊢
      rw [hcp, image_singleton]
    · refine Fin.addCases (fun i => ?_) fun j => ?_
      · rw [σl, Fin.append_left, Fin.append_left]; simp
      · rw [σr, Fin.append_right, Fin.append_right]; simp
    · refine Fin.addCases (fun i => ?_) fun j => ?_
      · rw [σl, Fin.append_left, Fin.append_left]
      · rw [σr, Fin.append_right, Fin.append_right]
    · refine Fin.addCases (fun i => ?_) fun j => ?_
      · rw [σl, Fin.append_left, Fin.append_left]
      · rw [σr, Fin.append_right, Fin.append_right]
    · simp only [σl, hbot]
      simp [CouponLabel.portPoint]
    · simp only [σr, htop]
      simp [CouponLabel.portPoint]
    · simp only [σl]
      exact hob _ _ hi y hy
    · simp only [σr]
      exact hot _ _ hj y hy

theorem IsSlice.mapEnds {P : SpacePicture κ Coupon} {x : Slice κ Coupon} {a b : ℝ}
    (h : IsSlice P x a b) : IsSlice (P.mapEnds T gT) (x.mapEnds T gT) a b := by
  obtain ⟨p, q, h₁, h₂, h₃, h₄, hl, hg, hr⟩ := h
  refine ⟨p, q, h₁, h₂, h₃, by rwa [RibbonPicture.points_mapEnds], ?_, ?_, ?_⟩ <;>
    rw [RibbonPicture.restrict_mapEnds]
  exacts [hl.mapEnds hT, hg.mapEnds hT, hr.mapEnds hT]

theorem IsWordPicture.mapEnds {P : SpacePicture κ Coupon} :
    ∀ {w : List (Slice κ Coupon)} {s : List (TangleEnd κ)} {a b : ℝ},
      IsWordPicture P w s a b →
        IsWordPicture (P.mapEnds T gT) (w.map (Slice.mapEnds T gT)) (s.map T) a b
  | [], _, _, _, h => by
    show IsVertical _ _ _ _
    rw [RibbonPicture.restrict_mapEnds]
    exact IsVertical.mapEnds hT h
  | x :: w, _, _, _, ⟨c, hc, hx, hw⟩ => by
    refine ⟨c, hc, hx.mapEnds hT, ?_⟩
    rw [Slice.tgt_mapEnds T gT hT]
    exact IsWordPicture.mapEnds hw

omit hT
variable {f g}

/-- Changing colours is changing ends by `Prod.map f id`. -/
theorem _root_.Canon.SlicedTangle.Slice.mapColours_eq_mapEnds (x : Slice κ Coupon) :
    x.mapColours f g = x.mapEnds (Prod.map f _root_.id) g := by
  obtain ⟨l, c, r⟩ := x
  cases c <;> rfl

/-- A drawing with new colours draws the diagram with new colours. -/
theorem IsDrawing.mapColours {P : SpacePicture κ Coupon} {s t : List (TangleEnd κ)}
    {d : SlicedTangle κ Coupon s t} (h : IsDrawing P d) :
    IsDrawing (P.mapColours f g) (d.mapColours f g) :=
  ⟨by rw [RibbonPicture.mapColours, RibbonPicture.points_mapEnds]; exact h.1, by
      show IsWordPicture _ (d.slices.map _) _ _ _
      rw [funext Slice.mapColours_eq_mapEnds]
      exact h.2.1.mapEnds (T := Prod.map f _root_.id) (gT := g) fun _ => rfl,
    h.2.2.mapColours⟩

end Skein

end Canon

end
