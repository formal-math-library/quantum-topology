import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRealisation

/-!
# A span closed up by two coupons

A span between two rows of ends is part of a closed graph: vertical strands run to the right of
it, and a coupon below and a coupon above join them with its ends.

## Main results

* `Canon.Skein.RibbonLevel.IsSpan.exists_closed_beside`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.Skein.RibbonLevel

open RibbonExamples (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {A : RibbonArrangement κ Coupon (𝓡 3) Space} {s t : List (TangleEnd κ)}
  {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} {a b : ℝ}

/-- Places of one list and of a second, as places of both together. -/
private def joinPlaces (s s' : List (TangleEnd κ)) (x : Fin s.length → ℝ)
    (y : Fin s'.length → ℝ) (i : Fin (s ++ s').length) : ℝ :=
  if h : (i : ℕ) < s.length then x ⟨i, h⟩
  else y ⟨i - s.length, by
    have : (i : ℕ) < s.length + s'.length := List.length_append ▸ i.isLt
    omega⟩

private lemma joinPlaces_spec {s s' : List (TangleEnd κ)} {x : Fin s.length → ℝ}
    {y : Fin s'.length → ℝ} {α : ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hxα : ∀ i, -1 < x i ∧ x i < α) (hyα : ∀ i, α < y i ∧ y i < 1) (hα : α ∈ Ioo (-1 : ℝ) 1) :
    StrictMono (joinPlaces s s' x y) ∧ (∀ i, joinPlaces s s' x y i ∈ Ioo (-1 : ℝ) 1) ∧
      joinPlaces s s' x y ∘ firstIndex s s' = x ∧ joinPlaces s s' x y ∘ secondIndex s s' = y := by
  refine ⟨fun i j hij => ?_, fun i => ?_, funext fun i => by simp [joinPlaces, firstIndex],
    funext fun i => by simp [joinPlaces, secondIndex]⟩
  · have : (i : ℕ) < j := hij
    unfold joinPlaces
    split_ifs with hi hj
    · exact hx hij
    · exact (hxα _).2.trans (hyα _).1
    · omega
    · exact hy (show (i : ℕ) - s.length < j - s.length by omega)
  · unfold joinPlaces
    split_ifs with hi
    exacts [⟨(hxα _).1, (hxα _).2.trans hα.2⟩, ⟨hα.1.trans (hyα _).1, (hyα _).2⟩]

/-- **A span is the left part of a closed graph**: vertical strands pass to its right and a
coupon below and one above join them with its ends. -/
theorem IsSpan.exists_closed_beside (hA : IsSpan A s t x x' a b) (hab : a < b)
    (hx : StrictMono x) (hxm : ∀ i, |x i| < 1) (hx' : StrictMono x') (hxm' : ∀ i, |x' i| < 1)
    {s' : List (TangleEnd κ)} (boxA : Coupon [] (s ++ s')) (boxB : Coupon (t ++ s') []) :
    ∃ (W : RibbonTangle.Tangle κ Coupon) (α : ℝ), W.numEnds = 0 ∧
      (∀ z ∈ A.picture.points, z 0 < α) ∧
      (RibbonPicture.ofGraph W).restrict {z | z 1 ∈ Icc a b ∧ z 0 < α} = A.picture ∧
      ∀ c, W.label c = ⟨_, _, boxA⟩ ∨ W.label c = ⟨_, _, boxB⟩ ∨
        ∃ q ∈ A.picture.coupons, q.2 = W.label c := by
  obtain ⟨α, hα, hxα, hx'α, hAα⟩ : ∃ α ∈ Ioo (-1 : ℝ) 1, (∀ i, x i < α) ∧ (∀ i, x' i < α) ∧
      ∀ z ∈ A.picture.points, z 0 < α := by
    obtain ⟨G, hG, -⟩ := hA.joinable.exists_graph hA.paired
    have hc : IsCompact ((fun z : Space => z 0) '' A.picture.points ∪ range x ∪ range x' ∪ {0}) :=
      ((((hG ▸ RibbonPicture.points_ofGraph G ▸ G.isCompact_image :
        IsCompact A.picture.points).image (by fun_prop)).union (finite_range x).isCompact).union
          (finite_range x').isCompact).union isCompact_singleton
    obtain ⟨β, hβ, hmax⟩ := hc.exists_isGreatest ⟨0, .inr rfl⟩
    have hβ1 : |β| < 1 := by
      rcases hβ with ((⟨z, hz, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | rfl
      exacts [(hA.points_mem hz).1, hxm i, hxm' i, by simp]
    exact ⟨(β + 1) / 2, ⟨by linarith [(abs_lt.1 hβ1).1], by linarith [(abs_lt.1 hβ1).2]⟩,
      fun i => lt_of_le_of_lt (hmax (.inl (.inl (.inr ⟨i, rfl⟩)))) (by linarith [(abs_lt.1 hβ1).2]),
      fun i => lt_of_le_of_lt (hmax (.inl (.inr ⟨i, rfl⟩))) (by linarith [(abs_lt.1 hβ1).2]),
      fun z hz => lt_of_le_of_lt (hmax (.inl (.inl (.inl ⟨z, hz, rfl⟩))))
        (by linarith [(abs_lt.1 hβ1).2])⟩
  obtain ⟨hα0, hα1⟩ := hα
  set y : Fin s'.length → ℝ := fun i => α + (1 - α) * ((i : ℕ) + 1) / (s'.length + 1) with hy_def
  have hy : StrictMono y := fun i j hij => by
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    simp only [y]
    gcongr
  have hyα : ∀ i, α < y i ∧ y i < 1 := fun i => by
    have h1 : ((i : ℕ) : ℝ) + 1 < (s'.length : ℝ) + 1 := by
      have : ((i : ℕ) : ℝ) < (s'.length : ℝ) := by exact_mod_cast i.isLt
      linarith
    have h2 : (1 - α) * (((i : ℕ) : ℝ) + 1) / (s'.length + 1) < 1 - α := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have h3 : 0 < (1 - α) * (((i : ℕ) : ℝ) + 1) / (s'.length + 1) := by
      have : 0 < 1 - α := by linarith
      positivity
    simp only [y]
    constructor <;> linarith
  obtain ⟨hP, hPm, hP1, hP2⟩ := joinPlaces_spec (s := s) hx hy
    (fun i => ⟨(abs_lt.1 (hxm i)).1, hxα i⟩) hyα ⟨hα0, hα1⟩
  obtain ⟨hR, hRm, hR1, hR2⟩ := joinPlaces_spec (s := t) hx' hy
    (fun i => ⟨(abs_lt.1 (hxm' i)).1, hx'α i⟩) hyα ⟨hα0, hα1⟩
  set P := joinPlaces s s' x y
  set R := joinPlaces t s' x' y
  obtain ⟨L, hL, hLp⟩ := exists_span_straight (Coupon := Coupon) s' hab hy
    fun i => abs_lt.2 ⟨hα0.trans (hyα i).1, (hyα i).2⟩
  have hLα : ∀ z ∈ L.picture.points, α < z 0 := by
    rintro z (⟨d, hd, rfl⟩ | hz)
    · rw [hLp] at hd
      obtain ⟨i, w, -, r, -, rfl⟩ := hd
      simpa [RibbonPoint.framed] using (hyα i).1
    · rw [hLp] at hz
      simp [RibbonPicture.coupons] at hz
  have hM : IsSpan (A.sum L) (s ++ s') (t ++ s') P R a b :=
    (show IsSpan A s t (P ∘ firstIndex s s') (R ∘ firstIndex t s') a b by
      rw [hP1, hR1]; exact hA).beside (by rw [hP2, hR2]; exact hL)
      (disjoint_left.2 fun z hz hz' => lt_asymm (hAα z hz) (hLα z hz'))
  obtain ⟨Ab, hAb, hAbe, -⟩ := exists_span_elementary (Coupon := Coupon) (a := a - 1) (b := a)
    (α := -1) (α' := 1) (β := -1) (β' := 1) (.coupon boxA) (P := fun i => i.elim0) (R := P)
    (by linarith) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ (by norm_num) (fun i => i.elim0) hP
    (fun i => i.elim0) hPm
  obtain ⟨At, hAt, hAte, -⟩ := exists_span_elementary (Coupon := Coupon) (a := b) (b := b + 1)
    (α := -1) (α' := 1) (β := -1) (β' := 1) (.coupon boxB) (P := R) (R := fun i => i.elim0)
    (by linarith) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ (by norm_num) hR (fun i => i.elim0)
    hRm fun i => i.elim0
  have hbm := hAb.sum hM hP.injective (by linarith) hab
  have hW := hbm.sum hAt hR.injective (by linarith) (by linarith)
  obtain ⟨W, hWp, hfree⟩ := hW.joinable.exists_graph hW.paired
  obtain ⟨-, h2⟩ := hAb.restrict_picture_sum hM
  obtain ⟨h3, -⟩ := hbm.restrict_picture_sum hAt
  have hmid : (RibbonPicture.ofGraph W).restrict {z : Space | z 1 ∈ Icc a b} =
      A.picture.union L.picture := by
    have hs : {z : Space | z 1 ∈ Icc a b} ⊆ {z | z 1 ∈ Icc (a - 1) b} :=
      fun z hz => ⟨by linarith [hz.1], hz.2⟩
    rw [hWp, ← RibbonPicture.restrict_restrict _ hs, h3, RibbonPicture.restrict_restrict _ hs, h2,
      RibbonPicture.restrict_eq_self (U := {z : Space | z 1 ∈ Icc a b})
        fun z hz => (hM.points_mem hz).2.1, RibbonArrangement.picture_sum]
  refine ⟨W, α, ?_, hAα, ?_, fun c => ?_⟩
  · by_contra hne
    have hk : (0 : ℕ) < W.numEnds := Nat.pos_of_ne_zero hne
    have he := W.endpoint.apply_symm_apply (.inr ⟨0, hk⟩)
    set ib := W.endpoint.symm (.inr ⟨0, hk⟩)
    have hout := hfree ib.1 ib.2 _ he
    have hmem : ((ib.2 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc ib.2
    obtain hl | hl := (congrArg RibbonPicture.ribbons hWp).subset
      (show ((W.band (.inr ib.1) ((ib.2 : ℕ) : ℝ), ⟨W.curve (.inr ib.1) ((ib.2 : ℕ) : ℝ),
        (1 : ℝ) • W.velocity (.inr ib.1) ((ib.2 : ℕ) : ℝ)⟩, W.strandColour (.inr ib.1)) :
          RibbonPoint κ (𝓡 3) Space) ∈ _ from ⟨.inr ib.1, _, hmem, 1, one_pos, rfl⟩)
    · obtain ⟨i, -⟩ := mem_iUnion.1 hl
      exact hW.no_loop.elim i
    obtain ⟨k, u, hu, r, -, hd⟩ := mem_iUnion.1 hl
    have hp : (W.edge ib.1 ((ib.2 : ℕ) : ℝ)).proj = (((Ab.sum (A.sum L)).sum At).arc k u).proj :=
      congrArg (fun d => (RibbonPoint.framed d).proj) hd
    obtain ⟨-, hy1, -⟩ := hW.arc_mem k u hu
    rw [hp] at hout
    rcases hy1.1.eq_or_lt with h | h
    · obtain ⟨i, -⟩ := hW.bottom k u hu h.symm
      exact i.elim0
    · rcases hy1.2.eq_or_lt with h' | h'
      · obtain ⟨i, -⟩ := hW.top k u hu h'
        exact i.elim0
      · exact hout ⟨h, h'⟩
  · have hs : {z : Space | z 1 ∈ Icc a b ∧ z 0 < α} ⊆ {z | z 1 ∈ Icc a b} := fun z hz => hz.1
    rw [← RibbonPicture.restrict_restrict _ hs, hmid, RibbonPicture.restrict_union,
      RibbonPicture.restrict_eq_self (P := A.picture)
        (U := {z : Space | z 1 ∈ Icc a b ∧ z 0 < α}) fun z hz =>
        ⟨(hA.points_mem hz).2.1, hAα z hz⟩,
      RibbonPicture.restrict_eq_empty (P := L.picture)
        (U := {z : Space | z 1 ∈ Icc a b ∧ z 0 < α})
        (disjoint_left.2 fun z hz h => lt_asymm h.2 (hLα z hz)),
      (RibbonPicture.union_empty _).1]
  · obtain ⟨k, hk⟩ := (congrArg RibbonPicture.coupons hWp).subset
      (show ((fun p : Icc (0 : ℝ × ℝ) 1 => W.coupon c p), W.label c) ∈
        (RibbonPicture.ofGraph W).coupons from ⟨c, rfl⟩)
    have hlab : ((Ab.sum (A.sum L)).sum At).label k = W.label c := congrArg Prod.snd hk
    rcases k with (k | k | k) | k
    · obtain ⟨_, _, _, _, -, -, -, -, hK, -⟩ := hAbe
      exact .inl (hlab.symm.trans (congrArg Prod.snd (show _ = _ from hK.subset ⟨k, rfl⟩)))
    · exact .inr (.inr ⟨_, ⟨k, rfl⟩, hlab⟩)
    · have := (congrArg RibbonPicture.coupons hLp).subset ⟨k, rfl⟩
      exact this.elim
    · obtain ⟨_, _, _, _, -, -, -, -, hK, -⟩ := hAte
      exact .inr (.inl
        (hlab.symm.trans (congrArg Prod.snd (show _ = _ from hK.subset ⟨k, rfl⟩))))

end Canon.Skein.RibbonLevel

end
