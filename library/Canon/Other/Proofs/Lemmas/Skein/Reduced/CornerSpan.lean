import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerEdge
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerInverse
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerStep

/-!
# Words in corner arcs with signs `-` times tangles with signs `+`

The highest end with a sign `-` on an edge is brought to the top of that edge, and then the corner
arc with signs `+` where the edge begins turns it into a sign `+`. As this corner arc has the one
with signs `-` as left inverse, products of such corner arcs and a tangle with all signs `+` span
the reduced stated skein algebra, when every boundary circle has a marked point and no corner arc
is trivial.

## Main definitions

* `Canon.Skein.minusCornerClasses`
* `Canon.Skein.cornerWordSpan`

## Main results

* `Canon.Skein.mk_mem_cornerWordSpan`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable (S : MarkedSurface) {R : Type*} [CommRing R] (u : Rˣ)

/-- The classes of the corner arcs with both signs `-` and higher end after the marked point. -/
def minusCornerClasses : Set (ReducedStatedSkeinAlgebra S u) :=
  {x | ∃ (p : S.carrier) (ψ : EuclideanHalfSpace 2 → S.carrier) (hψ : IsCornerChart S p ψ),
    x = ReducedStatedSkeinAlgebra.mk S u (hψ.chordArc 0 (hb := 1 / 4) (ha := 3 / 4)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (-1) (-1))}

/-- The span of the products of corner arcs with signs `-` and a tangle with all signs `+`. -/
def cornerWordSpan : Submodule R (ReducedStatedSkeinAlgebra S u) :=
  Submodule.span R {x | ∃ (l : List (ReducedStatedSkeinAlgebra S u))
    (β : StatedTangle S.punctured), (∀ d ∈ l, d ∈ minusCornerClasses S u) ∧ β.IsPlus ∧
      x = l.prod * ReducedStatedSkeinAlgebra.mk S u β}

variable {S u}

/-- The words stay words when multiplied by a letter from the left. -/
lemma mul_mem_cornerWordSpan {d x : ReducedStatedSkeinAlgebra S u}
    (hd : d ∈ minusCornerClasses S u) (hx : x ∈ cornerWordSpan S u) :
    d * x ∈ cornerWordSpan S u := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, β, hl, hβ, rfl⟩
    exact Submodule.subset_span ⟨d :: l, β, by simpa [hd] using hl, hβ, by
      rw [List.prod_cons, mul_assoc]⟩
  · rw [mul_zero]; exact zero_mem _
  · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
  · intro r a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

/-- The signs `-` weighted with the numbers of ends above them. -/
private def minusRank (α : StatedTangle S.punctured) : ℕ :=
  ∑ r, if α.state r = -1 then α.toTangle.rank r else 0

/-- Exchanging a sign `-` with a higher `+` lowers the weighted count. -/
private lemma minusRank_swap_lt (α : StatedTangle S.punctured) {p q : α.End}
    (hpq : α.toTangle.IsAbove p q) (hp : α.state p = -1) (hq : α.state q = 1) :
    minusRank ⟨α.toTangle, α.state ∘ Equiv.swap p q⟩ < minusRank α ∧
      (⟨α.toTangle, α.state ∘ Equiv.swap p q⟩ : StatedTangle S.punctured).minusCount =
        α.minusCount := by
  classical
  constructor
  · refine lt_of_eq_of_lt (b := ∑ r, if α.state r = -1 then
        α.toTangle.rank (Equiv.swap p q r) else 0) ?_ ?_
    · exact Fintype.sum_equiv (Equiv.swap p q) _ _ fun r => by simp
    refine Finset.sum_lt_sum (fun r _ => ?_) ⟨p, Finset.mem_univ _, ?_⟩
    · split_ifs with h
      · rcases eq_or_ne r p with rfl | hrp
        · rw [Equiv.swap_apply_left]; exact (Tangle.rank_lt hpq).le
        rw [Equiv.swap_apply_of_ne_of_ne hrp fun e =>
            by rw [e, hq] at h; exact absurd h (by decide)]
      · exact le_rfl
    · rw [if_pos hp, if_pos hp, Equiv.swap_apply_left]
      exact Tangle.rank_lt hpq
  · simp only [StatedTangle.minusCount, Finset.card_filter]
    exact Fintype.sum_equiv (Equiv.swap p q) _ _ fun r => by simp

/-- Every stated tangle is a combination of words in corner arcs with signs `-` times tangles
with all signs `+`, when every boundary circle has a marked point and no corner arc is trivial. -/
theorem mk_mem_cornerWordSpan
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (hproper : ∀ {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
      (hψ : IsCornerChart S p ψ), IsBadArc S (hψ.cornerArc (-1) 1))
    (α : StatedTangle S.punctured) :
    ReducedStatedSkeinAlgebra.mk S u α ∈ cornerWordSpan S u := by
  classical
  induction hn : α.minusCount using Nat.strong_induction_on generalizing α with
  | _ n ih =>
  induction hm : minusRank α using Nat.strong_induction_on generalizing α with
  | _ m ih' =>
  rcases Nat.eq_zero_or_pos α.minusCount with h0 | hpos
  · exact Submodule.subset_span ⟨[], α, by simp, StatedTangle.minusCount_eq_zero_iff.1 h0,
      by simp⟩
  obtain ⟨x, hx⟩ : ∃ x, α.state x = -1 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
    exact ⟨x, (Finset.mem_filter.1 hx).2⟩
  -- the highest end with sign `-` on the edge of `x`
  obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun r => α.state r = -1 ∧ (r = x ∨ α.toTangle.IsAbove x r))
    (fun r => α.toTangle.rank r) ⟨x, by simp [hx]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hqmin
  by_cases htop : ∀ r, ¬α.toTangle.IsAbove q r
  · -- a corner arc turns the sign of the top end of the edge
    obtain ⟨p, ψ, hψ, he⟩ := exists_cornerChart_sameBoundaryEdge
      (α.isTangleBand.end_boundary q.1 q.2) (hb _
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary q.1 q.2)))
    have hedge : SameBoundaryEdge ((hψ.cornerArc 1 1).endPoint ((0 : Fin 1), false)).proj.1
        (α.endPoint q).proj.1 := by
      refine SameBoundaryEdge.trans ?_ he
      rw [show ((hψ.cornerArc 1 1).endPoint ((0 : Fin 1), false)).proj.1 =
        hψ.wedgePoint 1 (-Real.log 2) from Subtype.ext ?_]
      · rw [← hψ.exists_offEdgeChart_edgePoint, ← hψ.exists_offEdgeChart_edgePoint]
        exact hψ.isPositiveHalfPlaneChart_offEdgeChart.sameBoundaryEdge_edgePoint _ _
      · rw [(hψ.val_wedgePoint_edge _).1]
        refine (congrArg Prod.fst (hψ.val_endPoint_cornerArc 1 1 ((0 : Fin 1), false))).trans ?_
        refine congrArg ψ ?_
        refine Subtype.ext ?_
        rw [edgePoint_val, val_halfPlanePoint (by simp)]
        ext i
        fin_cases i <;> simp [Real.exp_neg, Real.exp_log two_pos]
    obtain ⟨β, c, hlt, heq⟩ := hψ.exists_mk_cornerArc_mul (u := u) (hproper hψ) α q hq.1 hedge htop
    have hd : ReducedStatedSkeinAlgebra.mk S u α =
        ReducedStatedSkeinAlgebra.mk S u (hψ.chordArc 0 (hb := 1 / 4) (ha := 3 / 4)
          ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (-1) (-1)) *
        (c • ReducedStatedSkeinAlgebra.mk S u β) := by
      rw [← heq, ← mul_assoc, hψ.mk_chordArc_mul_cornerArc (hproper hψ) 0, one_mul]
      all_goals norm_num
    rw [hd]
    exact mul_mem_cornerWordSpan ⟨p, ψ, hψ, rfl⟩
      (Submodule.smul_mem _ c (ih _ (hn ▸ hlt) β rfl))
  -- the sign moves up
  push Not at htop
  obtain ⟨r₀, hr₀⟩ := htop
  obtain ⟨r, hr, hrmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun r => α.toTangle.IsAbove q r) (fun r => α.toTangle.rank r)
    ⟨r₀, by simp [hr₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hrmax
  have hgap : ∀ s, α.toTangle.IsAbove q s → ¬α.toTangle.IsAbove s r := fun s hs hs' =>
    (hrmax s hs).not_gt (Tangle.rank_lt hs')
  have hsr : α.state r = 1 := (Int.units_eq_one_or _).resolve_right fun h =>
    (hqmin r ⟨h, .inr (hq.2.elim (fun e => e ▸ hr) fun e => e.trans hr)⟩).not_gt
      (Tangle.rank_lt hr)
  set α' : StatedTangle S.punctured := ⟨α.toTangle, α.state ∘ Equiv.swap q r⟩ with hα'
  obtain ⟨hrank, hcount⟩ := minusRank_swap_lt α hr hq.1 hsr
  obtain ⟨β, hβ, hmk⟩ := α'.exists_mk_swap_minusCount S.puncturedOrientation u q r hr
    (by simp [α', hsr]) (by simp [α', hq.1]) hgap
  have e := congrArg (ReducedStatedSkeinAlgebra.quotientMap S u) hmk
  rw [map_add, map_smul, map_smul] at e
  change ReducedStatedSkeinAlgebra.mk S u α' = (u : R) ^ 4 •
    ReducedStatedSkeinAlgebra.mk S u _ + (↑u⁻¹ : R) • ReducedStatedSkeinAlgebra.mk S u β at e
  rw [show (⟨α'.toTangle, α'.state ∘ Equiv.swap q r⟩ : StatedTangle S.punctured) = α by
    refine congrArg (StatedTangle.mk α.toTangle) (funext fun z => ?_)
    simp [α']] at e
  have hα : ReducedStatedSkeinAlgebra.mk S u α = (↑(u ^ 4)⁻¹ : R) •
      (ReducedStatedSkeinAlgebra.mk S u α' - (↑u⁻¹ : R) • ReducedStatedSkeinAlgebra.mk S u β) := by
    rw [e, add_sub_cancel_right, smul_smul, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_smul]
  rw [hα]
  exact Submodule.smul_mem _ _ (sub_mem (ih' _ (hm ▸ hrank) α' (hcount.trans hn) rfl)
    (Submodule.smul_mem _ _ (ih _ (show β.minusCount < n by
      rw [hα', hcount] at hβ; omega) β rfl)))

end Canon.Skein

end
