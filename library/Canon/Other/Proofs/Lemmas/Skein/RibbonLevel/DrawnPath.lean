import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingLevel
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnChart

/-!
# Paths of levels on a chart

A path of levels follows strands of a chart when each point stays at the place of one strand and
the framings point to the side of a drawing. While the strands keep their order it has no word;
two neighbours that change places give one crossing.

## Main definitions

* `Canon.Skein.RibbonLevel.Chart.Follows`: a path of levels on the strands of a list.

## Main statements

* `Canon.Skein.RibbonLevel.Chart.Follows.wordIsotopic_nil`,
  `Canon.Skein.RibbonLevel.Chart.Follows.wordIsotopic_crossing`
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel.Chart

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  {C : Chart κ}

variable (C) in
/-- At every time in `[p, q]` the point `i` of the path is at the place of the strand `f i`, the
strands of `l` being met once each, and the path consists of levels framed as in a drawing. -/
structure Follows (f : ι → Fin C.size) (e : ι → TangleEnd κ) (γ : ℝ → Level ι) (p q : ℝ)
    (l : List (Fin C.size)) : Prop where
  injective : Function.Injective f
  range_eq : ∀ x, x ∈ l ↔ ∃ i, f i = x
  nodup : l.Nodup
  end_eq : ∀ i, e i = C.strandEnd (f i)
  continuousOn : ContinuousOn γ (Icc p q)
  isLevel : ∀ s ∈ Icc p q, IsLevel (γ s)
  isLeft : ∀ s ∈ Icc p q, IsLeft e (γ s)
  place : ∀ s ∈ Icc p q, ∀ i,
    (γ s i).1 = (C.place (f i) s 0, C.place (f i) s 2)

variable {f : ι → Fin C.size} {e : ι → TangleEnd κ} {γ : ℝ → Level ι} {p q : ℝ}
  {l : List (Fin C.size)}

variable [Fintype ι] (h : C.Follows f e γ p q l)
include h

/-- Where strands of the list are in order, their points are listed in that order. -/
theorem Follows.map_listing {s : ℝ} (hs : s ∈ Icc p q) (ho : C.IsOrdered s l) :
    (listing (γ s)).map f = l := by
  refine List.Perm.eq_of_pairwise (le := fun x y => C.place x s 0 < C.place y s 0 ∨ x = y)
    (fun x y _ _ hxy hyx => ?_) ?_ (ho.imp fun h => .inl h)
    ((List.perm_ext_iff_of_nodup ((nodup_listing _).map h.injective) h.nodup).2 fun x => ?_)
  · rcases hxy with hxy | hxy
    · rcases hyx with hyx | hyx
      exacts [absurd hxy hyx.not_gt, hyx.symm]
    · exact hxy
  · refine List.pairwise_map.2 ((pairwise_listing (γ s)).imp fun {i j} hij => ?_)
    by_cases hne : f i = f j
    · exact .inr hne
    simp only [leftOf, decide_eq_true_eq, h.place s hs] at hij
    rcases hij with hij | ⟨hij, -⟩
    · exact .inl hij
    · exfalso
      have hmem : ∀ k, f k ∈ l := fun k => (h.range_eq _).2 ⟨k, rfl⟩
      obtain ⟨a, ha, ea⟩ := List.getElem_of_mem (hmem i)
      obtain ⟨b, hb, eb⟩ := List.getElem_of_mem (hmem j)
      rcases lt_trichotomy a b with hab | hab | hab
      · have := List.pairwise_iff_getElem.1 ho a b ha hb hab
        rw [ea, eb, hij] at this
        exact lt_irrefl _ this
      · subst hab; exact hne (ea.symm.trans eb)
      · have := List.pairwise_iff_getElem.1 ho b a hb ha hab
        rw [ea, eb, hij] at this
        exact lt_irrefl _ this
  · simp [h.range_eq, mem_listing]

/-- The ends of a level whose strands are in order. -/
theorem Follows.levelEnds_eq {s : ℝ} (hs : s ∈ Icc p q) (ho : C.IsOrdered s l) :
    levelEnds e (γ s) = l.map C.strandEnd := by
  rw [levelEnds, ← h.map_listing hs ho, List.map_map]
  exact List.map_congr_left fun i _ => h.end_eq i

/-- Strands in one order give no word. -/
theorem Follows.wordIsotopic_nil (hpq : p ≤ q) (ho : ∀ s ∈ Icc p q, C.IsOrdered s l) :
    WordIsotopic (l.map C.strandEnd) (l.map C.strandEnd)
      (levelWord (Coupon := Coupon) e γ p q) [] := by
  have key := (isLevelWord_levelWord (Coupon := Coupon) (e := e) hpq h.continuousOn
    h.isLevel).wordIsotopic_nil h.continuousOn (fun s hs => List.map_injective_iff.2 h.injective
      ((h.map_listing hs (ho s hs)).trans
        (h.map_listing (left_mem_Icc.2 hpq) (ho p (left_mem_Icc.2 hpq))).symm))
    fun i s hs => frameArg_ne_pi (h.isLeft s hs i)
  rwa [h.levelEnds_eq (left_mem_Icc.2 hpq) (ho p (left_mem_Icc.2 hpq)),
    h.levelEnds_eq (right_mem_Icc.2 hpq) (ho q (right_mem_Icc.2 hpq))] at key

/-- Two neighbours that change places, nearer the viewer as `o` says whenever they are over one
point, give no word or one crossing. -/
theorem Follows.wordIsotopic_crossing (hpq : p ≤ q) {A B : List (Fin C.size)} {a b : Fin C.size}
    {o : Bool} (hl : l = A ++ a :: b :: B)
    (hc : ∀ x ∈ l, ContinuousOn (C.place x) (Icc p q))
    (hA : ∀ s ∈ Icc p q, C.IsOrdered s (A ++ a :: B) ∧ C.IsOrdered s (A ++ b :: B))
    (hz : ∀ s ∈ Icc p q, C.place a s 0 = C.place b s 0 →
      bif o then C.place b s 2 < C.place a s 2 else C.place a s 2 < C.place b s 2)
    (hp : C.place a p 0 < C.place b p 0) :
    (C.place a q 0 < C.place b q 0 →
      WordIsotopic (l.map C.strandEnd) (l.map C.strandEnd)
        (levelWord (Coupon := Coupon) e γ p q) []) ∧
    (C.place b q 0 < C.place a q 0 →
      WordIsotopic (l.map C.strandEnd) ((A ++ b :: a :: B).map C.strandEnd)
        (levelWord (Coupon := Coupon) e γ p q)
        [⟨A.map C.strandEnd, .crossing (C.strandEnd a) (C.strandEnd b) o,
          B.map C.strandEnd⟩]) := by
  subst hl
  have key : ∀ L : List (Fin C.size), (∀ x ∈ L, ∃ i, f i = x) → ∃ L' : List ι, L'.map f = L := by
    intro L hL
    induction L with
    | nil => exact ⟨[], rfl⟩
    | cons x L ih =>
      obtain ⟨i, rfl⟩ := hL x List.mem_cons_self
      obtain ⟨L', rfl⟩ := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
      exact ⟨i :: L', rfl⟩
  obtain ⟨A', rfl⟩ := key A fun x hx => (h.range_eq x).1 (List.mem_append_left _ hx)
  obtain ⟨i, rfl⟩ := (h.range_eq a).1 (by simp)
  obtain ⟨j, rfl⟩ := (h.range_eq b).1 (by simp)
  obtain ⟨B', rfl⟩ := key B fun x hx => (h.range_eq x).1 (by simp [hx])
  have hm : A'.map f ++ f i :: f j :: B'.map f = (A' ++ i :: j :: B').map f := by simp
  have hd₁ : (A' ++ i :: j :: B').Nodup := List.Nodup.of_map f (hm ▸ h.nodup)
  have hperm : (A' ++ i :: j :: B').Perm (A' ++ j :: i :: B') :=
    (List.Perm.swap j i B').append_left A'
  have hall : ∀ k, k ∈ A' ++ i :: j :: B' := fun k => by
    have := (h.range_eq (f k)).2 ⟨k, rfl⟩
    rwa [hm, List.mem_map_of_injective h.injective] at this
  have lf : ∀ s ∈ Icc p q, ∀ k m, C.place (f k) s 0 < C.place (f m) s 0 →
      leftOf (γ s) k m = true := fun s hs k m hkm => by
    simp [leftOf, h.place s hs, hkm]
  have hlist : ∀ s ∈ Icc p q, (leftOf (γ s) i j = true →
      listing (γ s) = A' ++ i :: j :: B') ∧ (leftOf (γ s) j i = true →
        listing (γ s) = A' ++ j :: i :: B') := fun s hs => by
    obtain ⟨o₁, o₂⟩ := hA s hs
    simp only [IsOrdered, List.pairwise_append, List.pairwise_cons, List.mem_map, List.mem_cons,
      List.pairwise_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at o₁ o₂
    constructor <;> intro hij <;> refine listing_eq _ (h.isLevel s hs) ?_ ?_ ?_
    · exact hd₁
    · exact hall
    · simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons]
      refine ⟨o₁.1.imp (lf s hs _ _), ⟨?_, fun x hx => lf s hs _ _ (o₂.2.1.1 x hx),
        o₁.2.1.2.imp (lf s hs _ _)⟩, fun x hx y hy => ?_⟩
      · rintro x (rfl | hx)
        exacts [hij, lf s hs _ _ (o₁.2.1.1 x hx)]
      · rcases hy with rfl | rfl | hy
        exacts [lf s hs _ _ (o₁.2.2 x hx _ (.inl rfl)), lf s hs _ _ (o₂.2.2 x hx _ (.inl rfl)),
          lf s hs _ _ (o₁.2.2 x hx _ (.inr ⟨y, hy, rfl⟩))]
    · exact hperm.nodup_iff.1 hd₁
    · exact fun k => hperm.mem_iff.1 (hall k)
    · simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons]
      refine ⟨o₁.1.imp (lf s hs _ _), ⟨?_, fun x hx => lf s hs _ _ (o₁.2.1.1 x hx),
        o₁.2.1.2.imp (lf s hs _ _)⟩, fun x hx y hy => ?_⟩
      · rintro x (rfl | hx)
        exacts [hij, lf s hs _ _ (o₂.2.1.1 x hx)]
      · rcases hy with rfl | rfl | hy
        exacts [lf s hs _ _ (o₂.2.2 x hx _ (.inl rfl)), lf s hs _ _ (o₁.2.2 x hx _ (.inl rfl)),
          lf s hs _ _ (o₁.2.2 x hx _ (.inr ⟨y, hy, rfl⟩))]
  have hor : ∀ s, leftOf (γ s) i j = true ∨ leftOf (γ s) j i = true := fun s => by
    simp only [leftOf, decide_eq_true_eq]
    rcases lt_trichotomy (γ s i).1.1 (γ s j).1.1 with h' | h' | h'
    · exact .inl (.inl h')
    · rcases le_total (γ s i).1.2 (γ s j).1.2 with hz' | hz'
      exacts [.inl (.inr ⟨h', hz'⟩), .inr (.inr ⟨h'.symm, hz'⟩)]
    · exact .inr (.inl h')
  have hxc : ∀ k, ContinuousOn (fun t => (γ t k).1.1) (Icc p q) := fun k => by
    refine ContinuousOn.congr ?_ fun t ht => by rw [h.place t ht k]
    exact (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp_continuousOn
      (hc (f k) ((h.range_eq _).2 ⟨k, rfl⟩))
  have hl₁ := (hlist p (left_mem_Icc.2 hpq)).1 (lf p (left_mem_Icc.2 hpq) i j hp)
  have hzo : ∀ t ∈ Icc p q, (γ t i).1.1 = (γ t j).1.1 →
      decide ((γ t j).1.2 < (γ t i).1.2) = o := fun t ht he => by
    simp only [h.place t ht] at he ⊢
    have := hz t ht he
    cases o <;> simp only [cond_true, cond_false] at this <;> simp [this, this.le]
  obtain ⟨k₁, k₂⟩ := (isLevelWord_levelWord (Coupon := Coupon) (e := e) hpq h.continuousOn
    h.isLevel).wordIsotopic_crossing (o := o) (hxc i) (hxc j) h.isLeft
    (fun s hs => (hor s).imp (hlist s hs).1 (hlist s hs).2) hzo hl₁
  · have hend : ∀ L : List ι, L.map e = (L.map f).map C.strandEnd := fun L => by
      rw [List.map_map]; exact List.map_congr_left fun k _ => h.end_eq k
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have := k₁ ((hlist q (right_mem_Icc.2 hpq)).1 (lf q (right_mem_Icc.2 hpq) i j hq))
      simpa [hend, List.map_map] using this
    · have := k₂ ((hlist q (right_mem_Icc.2 hpq)).2 (lf q (right_mem_Icc.2 hpq) j i hq))
      simpa [hend, List.map_map, h.end_eq] using this

end Canon.Skein.RibbonLevel.Chart

end
