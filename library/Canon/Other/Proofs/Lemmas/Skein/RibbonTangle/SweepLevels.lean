import Canon.Other.Proofs.Skein.RibbonDrawing
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The ends of a picture along a line of constant height

Along a horizontal line a picture shows a list of ends, read from left to right, and it determines
this list. Strands that run through a slab without meeting give a picture of vertical strands,
and what lies strictly between two graphs over a slab can be fenced off by two walls.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The point has the colour and the direction of the end. -/
def IsEnd (d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (e : TangleEnd κ) : Prop :=
  d.colour = e.1 ∧ bif e.2 then 0 < coord 1 d.direction else coord 1 d.direction < 0

/-- A point is at most one end. -/
lemma IsEnd.unique {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {e e' : TangleEnd κ}
    (h : IsEnd d e) (h' : IsEnd d e') : e = e' := by
  obtain ⟨x, s⟩ := e
  obtain ⟨x', s'⟩ := e'
  obtain ⟨hc, hd⟩ := h
  obtain ⟨hc', hd'⟩ := h'
  refine Prod.ext (hc.symm.trans hc') ?_
  cases s <;> cases s' <;> simp only [cond_true, cond_false] at hd hd' <;>
    first | rfl | exact absurd (hd.trans hd') (lt_irrefl _)

/-- The points of the set `A` are, from left to right, decorated with the ends `s` by the
picture. -/
def HasEnds (P : SpacePicture κ Coupon) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (s : List (TangleEnd κ)) : Prop :=
  ∃ l : List (TangleEnd κ × EuclideanSpace ℝ (Fin 3)), l.map Prod.fst = s ∧
    l.Pairwise (fun p q => p.2 0 < q.2 0) ∧ (∀ w, w ∈ A ↔ w ∈ l.map Prod.snd) ∧ A ⊆ P.ribbonSet ∧
    ∀ p ∈ l, ∀ d ∈ P.ribbons, d.framed.proj = p.2 → IsEnd d p.1

/-- The ends along a line are determined by the picture. -/
lemma HasEnds.unique {P : SpacePicture κ Coupon} {A : Set (EuclideanSpace ℝ (Fin 3))}
    {s s' : List (TangleEnd κ)} (h : HasEnds P A s) (h' : HasEnds P A s') : s = s' := by
  obtain ⟨l, rfl, hp, hm, hA, he⟩ := h
  obtain ⟨l', rfl, hp', hm', -, he'⟩ := h'
  have key : l.map Prod.snd = l'.map Prod.snd := by
    have hq : (l.map Prod.snd).Pairwise fun a b : EuclideanSpace ℝ (Fin 3) => a 0 < b 0 :=
      List.pairwise_map.2 hp
    have hq' : (l'.map Prod.snd).Pairwise fun a b : EuclideanSpace ℝ (Fin 3) => a 0 < b 0 :=
      List.pairwise_map.2 hp'
    refine List.Perm.eq_of_pairwise
      (le := fun a b : EuclideanSpace ℝ (Fin 3) => a 0 < b 0)
      (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
      hq hq' ?_
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun w => (hm w).symm.trans (hm' w)
    · exact hq.imp fun {a b} h => ne_of_apply_ne (· 0) h.ne
    · exact hq'.imp fun {a b} h => ne_of_apply_ne (· 0) h.ne
  have hlen : l.length = l'.length := by simpa using congrArg List.length key
  refine List.ext_getElem (by simpa using hlen) fun n hn hn' => ?_
  simp only [List.length_map] at hn hn'
  have e : l[n].2 = l'[n].2 := by
    simpa [hn, hn'] using congrArg (·[n]?) key
  have hw : l[n].2 ∈ A := (hm _).2 (List.mem_map.2 ⟨_, List.getElem_mem hn, rfl⟩)
  obtain ⟨d, hd, hdw⟩ := hA hw
  simp only [List.getElem_map]
  exact (he _ (List.getElem_mem hn) d hd hdw).unique
    (he' _ (List.getElem_mem hn') d hd (hdw.trans e))

/-- Lists of ends on sets of which one is to the left of the other are appended. -/
lemma HasEnds.append {P : SpacePicture κ Coupon} {A B : Set (EuclideanSpace ℝ (Fin 3))}
    {s t : List (TangleEnd κ)} (h : HasEnds P A s) (h' : HasEnds P B t)
    (hlt : ∀ a ∈ A, ∀ b ∈ B, a 0 < b 0) : HasEnds P (A ∪ B) (s ++ t) := by
  obtain ⟨l, rfl, hp, hm, hA, he⟩ := h
  obtain ⟨l', rfl, hp', hm', hB, he'⟩ := h'
  refine ⟨l ++ l', List.map_append, List.pairwise_append.2 ⟨hp, hp', fun a ha b hb => ?_⟩,
    fun w => ?_, union_subset hA hB, fun p hp => ?_⟩
  · exact hlt _ ((hm _).2 (List.mem_map.2 ⟨a, ha, rfl⟩)) _
      ((hm' _).2 (List.mem_map.2 ⟨b, hb, rfl⟩))
  · rw [List.map_append, List.mem_append, ← hm, ← hm', mem_union]
  · rcases List.mem_append.1 hp with hp | hp
    exacts [he p hp, he' p hp]

/-- A picture in a region covers what the picture covers there. -/
lemma restrict_ribbonSet {P : SpacePicture κ Coupon} (U : Set (EuclideanSpace ℝ (Fin 3))) :
    (P.restrict U).ribbonSet = P.ribbonSet ∩ U := by
  ext z
  exact ⟨fun ⟨d, ⟨hd, hdU⟩, e⟩ => e ▸ ⟨⟨d, hd, rfl⟩, hdU⟩,
    fun ⟨⟨d, hd, e⟩, hzU⟩ => ⟨d, ⟨hd, by rw [show d.framed.proj = z from e]; exact hzU⟩, e⟩⟩

/-- A finite set on which a real function is injective is listed increasingly by it. -/
lemma exists_increasing {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) →
      ∃ l : List α, l.Pairwise (fun x y => f x < f y) ∧ ∀ x, x ∈ l ↔ x ∈ S := by
  classical
  induction S using Finset.induction_on_min_value f with
  | empty => exact fun _ => ⟨[], List.Pairwise.nil, by simp⟩
  | insert a S ha hmin ih =>
    intro hinj
    obtain ⟨l, hl, hmem⟩ := ih fun x hx y hy =>
      hinj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    refine ⟨a :: l, List.pairwise_cons.2 ⟨fun y hy => ?_, hl⟩, fun x => by simp [hmem]⟩
    have hy' := (hmem y).1 hy
    exact (hmin y hy').lt_of_ne fun e => ha (hinj a (Finset.mem_insert_self a S) y
      (Finset.mem_insert_of_mem hy') e ▸ hy')

/-- Two functions that differ on an interval are in one order on it. -/
lemma lt_of_forall_ne {f g : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hne : ∀ y ∈ Icc a b, f y ≠ g y) {y₀ : ℝ}
    (h₀ : y₀ ∈ Icc a b) (hlt : f y₀ < g y₀) {y : ℝ} (hy : y ∈ Icc a b) : f y < g y := by
  by_contra hle
  obtain ⟨z, hz, he⟩ := isPreconnected_Icc.intermediate_value₂ h₀ hy hf hg hlt.le (not_lt.1 hle)
  exact hne z hz he

/-- What lies strictly between two graphs over an interval lies strictly between two walls
strictly between them. -/
lemma exists_walls {K : Set (ℝ × ℝ)} (hK : IsCompact K) {l r : ℝ → ℝ} {a b : ℝ}
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hlr : ∀ y ∈ Icc a b, l y < r y)
    (hin : ∀ z ∈ K, z.2 ∈ Icc a b ∧ l z.2 < z.1 ∧ z.1 < r z.2) :
    ∃ p q : ℝ → ℝ, ContinuousOn p (Icc a b) ∧ ContinuousOn q (Icc a b) ∧
      (∀ y ∈ Icc a b, l y < p y ∧ p y < q y ∧ q y < r y) ∧
      ∀ z ∈ K, p z.2 < z.1 ∧ z.1 < q z.2 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun y => (2 * l y + r y) / 3, fun y => (l y + 2 * r y) / 3,
      ((continuousOn_const.mul hl).add hr).div_const _,
      (hl.add (continuousOn_const.mul hr)).div_const _, fun y hy => ?_, fun z hz => hz.elim⟩
    have := hlr y hy
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have c1 : ContinuousOn (fun z : ℝ × ℝ => l z.2) K :=
    hl.comp continuous_snd.continuousOn fun z hz => (hin z hz).1
  have c2 : ContinuousOn (fun z : ℝ × ℝ => r z.2) K :=
    hr.comp continuous_snd.continuousOn fun z hz => (hin z hz).1
  have hcont : ContinuousOn
      (fun z : ℝ × ℝ => min (z.1 - l z.2) (r z.2 - z.1) / (r z.2 - l z.2)) K :=
    (continuous_min.comp_continuousOn
      ((continuous_fst.continuousOn.sub c1).prodMk (c2.sub continuous_fst.continuousOn))).div
      (c2.sub c1) fun z hz => (sub_pos.2 (hlr _ (hin z hz).1)).ne'
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne hcont
  set m : ℝ := min (w.1 - l w.2) (r w.2 - w.1) / (r w.2 - l w.2)
  have hm : 0 < m := div_pos (lt_min (sub_pos.2 (hin w hw).2.1) (sub_pos.2 (hin w hw).2.2))
    (sub_pos.2 (hlr _ (hin w hw).1))
  set e : ℝ := min m (1 / 2) / 2
  have he0 : 0 < e := by
    have := lt_min hm one_half_pos
    positivity
  have hem : e < m := by
    have := min_le_left m (1 / 2)
    simp only [e]
    linarith
  have he1 : 2 * e < 1 := by
    have := min_le_right m (1 / 2)
    simp only [e]
    linarith
  refine ⟨fun y => l y + e * (r y - l y), fun y => r y - e * (r y - l y),
    hl.add (continuousOn_const.mul (hr.sub hl)), hr.sub (continuousOn_const.mul (hr.sub hl)),
    fun y hy => ?_, fun z hz => ?_⟩
  · have hd := sub_pos.2 (hlr y hy)
    have := mul_pos he0 hd
    have : e * 2 * (r y - l y) < 1 * (r y - l y) := mul_lt_mul_of_pos_right (by linarith) hd
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have hd := sub_pos.2 (hlr _ (hin z hz).1)
    have h1 : m ≤ min (z.1 - l z.2) (r z.2 - z.1) / (r z.2 - l z.2) := hmin hz
    rw [le_div_iff₀ hd, le_min_iff] at h1
    have := mul_lt_mul_of_pos_right hem hd
    constructor <;> linarith [h1.1, h1.2]

/-- Strands given by an increasing list of functions make a picture of vertical strands. -/
lemma isVertical_of_list {P : SpacePicture κ Coupon} {a b : ℝ}
    (l : List (TangleEnd κ × (ℝ → EuclideanSpace ℝ (Fin 3)))) (hc : P.coupons = ∅)
    (hcont : ∀ f ∈ l, ContinuousOn f.2 (Icc a b)) (hh : ∀ f ∈ l, ∀ y ∈ Icc a b, f.2 y 1 = y)
    (hcov : P.ribbonSet = ⋃ f ∈ l, f.2 '' Icc a b) (hfr : ∀ d ∈ P.ribbons, IsFramedLeft d)
    (hlab : ∀ f ∈ l, ∀ d ∈ P.ribbons, ∀ y ∈ Ioo a b, d.framed.proj = f.2 y → IsEnd d f.1)
    (hord : l.Pairwise fun f g => ∀ y ∈ Icc a b, f.2 y 0 < g.2 y 0) :
    IsVertical P (l.map Prod.fst) a b := by
  refine ⟨hc, fun i => (l[(i : ℕ)]'(by simpa using i.isLt)).2,
    ⟨fun i => hcont _ (List.getElem_mem _), fun i => hh _ (List.getElem_mem _), ?_, ?_⟩, ?_⟩
  · rw [hcov]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨f, hf, hz⟩
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
      exact ⟨⟨n, by simpa using hn⟩, hz⟩
    · rintro ⟨i, hz⟩
      exact ⟨_, List.getElem_mem _, hz⟩
  · refine fun d hd => ⟨hfr d hd, fun i y hy e => ?_⟩
    have := hlab _ (List.getElem_mem _) d hd y hy e
    simpa [IsEnd] using this
  · intro i j hij
    exact List.pairwise_iff_getElem.1 hord i j (by simpa using i.isLt) (by simpa using j.isLt) hij

/-- An increasing list of functions gives the ends of its values. -/
lemma hasEnds_of_list {P : SpacePicture κ Coupon} {A : Set (EuclideanSpace ℝ (Fin 3))} {y : ℝ}
    (l : List (TangleEnd κ × (ℝ → EuclideanSpace ℝ (Fin 3))))
    (hA : ∀ w, w ∈ A ↔ ∃ f ∈ l, f.2 y = w) (hsub : A ⊆ P.ribbonSet)
    (hlab : ∀ f ∈ l, ∀ d ∈ P.ribbons, d.framed.proj = f.2 y → IsEnd d f.1)
    (hord : l.Pairwise fun f g => f.2 y 0 < g.2 y 0) : HasEnds P A (l.map Prod.fst) :=
  ⟨l.map fun f => (f.1, f.2 y), by simp [Function.comp_def],
    List.pairwise_map.2 hord, fun w => by simp [hA w, Function.comp_def], hsub, fun p hp => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hp
      exact hlab f hf⟩

end Canon.Skein.RibbonTangle

end
