import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LegSpread
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalLinks

/-!
# The position of petals over the holes

Over short intervals about the centres of the holes a net of petals consists of straight lines at
the tops of its caps, as many as the petals round the hole, and nearby a link of the handlebody
passes under the centres of the holes only well below them.

## Main definitions

* `Canon.BHMVPlanar.lineHeight`: the height of a petal over the centre of its hole.

## Main results

* `Canon.BHMVPlanar.exists_petalNet_straight`
* `Canon.BHMVPlanar.exists_low_margin`
-/

noncomputable section

open Set Function Real Bundle
open Canon.PlanarMatching (petalSize petalPlace)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.Encircling (planarLift capCurve capTurn capTurn_spec capHeight_middle capDepth)
open Skein.LineKink (Space framed)

variable {g : ℕ}

/-- The height of a petal over the centre of its hole. -/
def lineHeight (a : Fin g → ℕ) (j : Fin g) (i : Fin (a j)) : ℝ :=
  petalProfile (petalSize a)
    (capDepth (petalPlace a j false i) (petalPlace a j true i.rev) + 3)

private lemma capDepth_petal (a : Fin g → ℕ) (j : Fin g) (i : Fin (a j)) :
    capDepth (petalPlace a j false i) (petalPlace a j true i.rev) =
      5 * ((petalPlace a j true i.rev : ℕ) - (petalPlace a j false i : ℕ) : ℝ) ∧
    (1 : ℝ) ≤ (petalPlace a j true i.rev : ℕ) - (petalPlace a j false i : ℕ) := by
  have h := Fin.lt_def.1 (PlanarMatching.petalPlace_lt a (j := j) (s := false) (s' := true)
    (i := i) (i' := i.rev) (.inr ⟨rfl, .inl rfl⟩))
  have h' : ((petalPlace a j false i : ℕ) : ℝ) + 1 ≤ (petalPlace a j true i.rev : ℕ) := by
    exact_mod_cast h
  exact ⟨by rw [capDepth, abs_of_nonpos (by linarith)]; ring, by linarith⟩

lemma lineHeight_mem (a : Fin g → ℕ) (j : Fin g) (i : Fin (a j)) :
    lineHeight a j i ∈ Ioo (1 : ℝ) (3 / 2) := by
  obtain ⟨e, h⟩ := capDepth_petal a j i
  obtain ⟨-, -, -, -, -, p7, -, pN, -⟩ := petalProfile_spec (petalSize a)
  have hm := strictMono_petalProfile (petalSize a)
  have : ((petalPlace a j true i.rev : ℕ) : ℝ) + 1 ≤ petalSize a := by
    exact_mod_cast (petalPlace a j true i.rev).isLt
  have : (0 : ℝ) ≤ (petalPlace a j false i : ℕ) := Nat.cast_nonneg _
  rw [lineHeight, e]
  constructor
  · refine lt_of_lt_of_le (show (1 : ℝ) < petalProfile (petalSize a) 7 by rw [p7]; norm_num)
      (hm.monotone (by linarith))
  · exact lt_of_lt_of_eq (hm (by linarith)) pN

/-- The petals round a hole are lower the nearer to it. -/
lemma strictAnti_lineHeight (a : Fin g → ℕ) (j : Fin g) : StrictAnti (lineHeight a j) := by
  intro i i' h
  simp only [lineHeight, (capDepth_petal a j _).1]
  refine strictMono_petalProfile _ ?_
  have h₁ : ((petalPlace a j false i : ℕ) : ℝ) < (petalPlace a j false i' : ℕ) := by
    exact_mod_cast Fin.lt_def.1 (PlanarMatching.petalPlace_lt a (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩))
  have h₂ : ((petalPlace a j true i'.rev : ℕ) : ℝ) < (petalPlace a j true i.rev : ℕ) := by
    exact_mod_cast Fin.lt_def.1
      (PlanarMatching.petalPlace_lt a (.inr ⟨rfl, .inr ⟨rfl, Fin.rev_lt_rev.2 h⟩⟩))
  linarith

lemma legX_add_legX (a : Fin g → ℕ) (j : Fin g) (i : Fin (a j)) :
    legX a j false i + legX a j true i.rev = 2 * petalCentre j := by
  have : ((i.rev : ℕ) : ℝ) + 1 + ((i : ℕ) + 1) = a j + 1 := by
    have := i.isLt
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [legX, legPos]
  field_simp
  linear_combination (12 : ℝ) * this

/-- Every point of a net lies between the first hole and the edge. -/
lemma mem_petalNet_box {a : Fin g → ℕ} {D : PlanarMatching 0 (petalSize a)} {p : ℝ × ℝ}
    (hp : p ∈ petalNet a D) :
    p.1 ∈ Icc (17 / 10 : ℝ) (3 * g + 13 / 10) ∧ |p.2| ≤ 3 / 2 := by
  obtain ⟨-, h2, h3, -⟩ := mem_petalNet_bounds hp
  refine ⟨⟨?_, by linarith⟩, h3⟩
  have hrow : ∀ r, 17 / 10 ≤ petalRow a r := fun r => by
    obtain ⟨k, b, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
    rw [petalRow_place]
    obtain ⟨⟨l₁, -⟩, ⟨r₁, -⟩⟩ := legX_mem a k i
    have : (3 : ℝ) ≤ petalCentre k := by
      simp only [petalCentre]; linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ k)]
    cases b <;> linarith
  obtain ⟨q, hq | hq, rfl⟩ := hp <;>
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨s0, s1⟩ := (capTurn_spec t).1
    show 17 / 10 ≤ petalRow a i + (_ - petalRow a i) * capTurn t
    nlinarith [hrow i, hrow (PlanarMatching.rowMap D i),
      hrow (PlanarMatching.rowMap (PlanarMatching.petalNest a) i)]

/-- Over short intervals about the centres every net consists above the axis of straight lines. -/
theorem exists_petalNet_straight (g : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ 1 / 2 - capTurn (13 / 27) ∧ ∀ (a : Fin g → ℕ)
        (D : PlanarMatching 0 (petalSize a))
      (j : Fin g) (p : ℝ × ℝ), |p.1 - petalCentre j| ≤ ε → 0 ≤ p.2 →
        (p ∈ petalNet a D ↔ ∃ i, p.2 = lineHeight a j i) := by
  set k := 1 / 2 - capTurn (13 / 27) with hkdef
  have hk : 0 < k := by
    have := smoothTransition_lt_half (show (1 / 3 : ℝ) < 1 / 2 by norm_num)
    rw [hkdef, capTurn, show (9 : ℝ) * (13 / 27) - 4 = 1 / 3 by norm_num]
    linarith
  have hk' : capTurn (14 / 27) = 1 / 2 + k := by
    rw [hkdef, show (14 / 27 : ℝ) = 1 - 13 / 27 by norm_num, (capTurn_spec _).2.2.2]
    ring
  have hmono : Monotone capTurn := fun s t h => smoothTransition.monotone (by linarith)
  refine ⟨min k (1 / 4), lt_min hk (by norm_num), min_le_right _ _, min_le_left _ _,
    fun a D j p hx hy => ?_⟩
  have hxk := hx.trans (min_le_left _ _)
  have hx4 := hx.trans (min_le_right _ _)
  rw [petalNet_eq]
  constructor
  · rintro (hp | hp)
    · linarith [((isPlanarTangle_petalBottom a D).level_mem hp).2]
    obtain ⟨l, i, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨⟨f₁, f₂⟩, -⟩ := legX_mem a l i
    obtain ⟨-, r₁, r₂⟩ := legX_mem a l i.rev
    have hb : |p.1 - petalCentre l| < 6 / 5 := by
      rcases hp with (⟨e, -⟩ | hp) | ⟨e, -⟩
      · rw [e, abs_lt]; constructor <;> linarith
      · obtain ⟨⟨h₁, h₂⟩, -⟩ := petalCap_cases hp
        rw [abs_lt]; constructor <;> linarith
      · rw [e, abs_lt]; constructor <;> linarith
    obtain rfl : l = j := eq_of_abs_sub_petalCentre_lt (hb.trans (by norm_num))
      (hx4.trans_lt (by norm_num))
    obtain ⟨x₁, x₂⟩ := abs_le.1 hxk
    obtain ⟨y₁, y₂⟩ := abs_le.1 hx4
    rcases hp with (⟨e, -⟩ | ⟨_, ⟨t, -, rfl⟩, rfl⟩) | ⟨e, -⟩
    · linarith
    · simp only [profileMap, capCurve, petalRow_place] at x₁ x₂ ⊢
      have hs := legX_add_legX a l i
      refine ⟨i, ?_⟩
      have h₁ : 13 / 27 ≤ t := by
        by_contra hlt
        have := hmono (not_le.1 hlt).le
        nlinarith
      have h₂ : t ≤ 14 / 27 := by
        by_contra hlt
        have := hmono (not_le.1 hlt).le
        nlinarith
      rw [capHeight_middle _ h₁ h₂, lineHeight, one_mul]
    · linarith
  · rintro ⟨i, hi⟩
    obtain ⟨⟨f₁, f₂⟩, -⟩ := legX_mem a j i
    obtain ⟨-, r₁, r₂⟩ := legX_mem a j i.rev
    have hs := legX_add_legX a j i
    set d := legX a j true i.rev - legX a j false i with hd
    have hd2 : 2 ≤ d := by linarith
    obtain ⟨x₁, x₂⟩ := abs_le.1 hxk
    obtain ⟨t, ⟨t₁, t₂⟩, ht⟩ := intermediate_value_Icc (show (13 / 27 : ℝ) ≤ 14 / 27 by norm_num)
      (show ContinuousOn capTurn _ by unfold capTurn; fun_prop)
      (show 1 / 2 + (p.1 - petalCentre j) / d ∈ Icc (capTurn (13 / 27)) (capTurn (14 / 27)) by
        rw [hk', show capTurn (13 / 27) = 1 / 2 - k by rw [hkdef]; ring]
        have e₁ : -k ≤ (p.1 - petalCentre j) / d := by rw [le_div_iff₀ (by linarith)]; nlinarith
        have e₂ : (p.1 - petalCentre j) / d ≤ k := by rw [div_le_iff₀ (by linarith)]; nlinarith
        exact ⟨by linarith, by linarith⟩)
    refine .inr (mem_iUnion₂.2 ⟨j, i, .inl (.inr ⟨_, ⟨t, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩)⟩)
    simp only [profileMap, capCurve, petalRow_place, capHeight_middle _ t₁ t₂, one_mul]
    refine Prod.ext ?_ hi.symm
    rw [ht, ← hd]
    field_simp
    linarith

/-- Beside a short interval about the centre of its hole either half of a petal leads from the line
down to its leg off all such intervals. -/
theorem exists_petalHalf (a : Fin g → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hk : ε ≤ 1 / 2 - capTurn (13 / 27)) (j : Fin g) (i : Fin (a j)) (s : Bool) :
    ∃ C : Set (ℝ × ℝ), IsPreconnected C ∧ C ⊆ petalStrand a j i ∧
      ((if s then petalCentre j + ε else petalCentre j - ε), lineHeight a j i) ∈ C ∧
      (petalRow a (petalPlace a j s (if s then i.rev else i)), -(4 / 5)) ∈ C ∧
      ∀ p ∈ C, p = ((if s then petalCentre j + ε else petalCentre j - ε), lineHeight a j i) ∨
        ∀ k : Fin g, ε < |p.1 - petalCentre k| := by
  obtain ⟨⟨f₁, f₂⟩, -⟩ := legX_mem a j i
  obtain ⟨-, r₁, r₂⟩ := legX_mem a j i.rev
  have hs := legX_add_legX a j i
  set X₀ := legX a j false i
  set X₁ := legX a j true i.rev
  have hd : 2 ≤ X₁ - X₀ := by linarith
  set e : ℝ := if s then petalCentre j + ε else petalCentre j - ε with he
  obtain ⟨te, ⟨te₁, te₂⟩, hte⟩ := intermediate_value_Icc
    (show (13 / 27 : ℝ) ≤ 14 / 27 by norm_num)
    (show ContinuousOn capTurn _ by unfold capTurn; fun_prop)
    (show (e - X₀) / (X₁ - X₀) ∈ Icc (capTurn (13 / 27)) (capTurn (14 / 27)) by
      rw [show (14 / 27 : ℝ) = 1 - 13 / 27 by norm_num, (capTurn_spec _).2.2.2, mem_Icc,
        le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
      cases s <;> simp only [he, Bool.false_eq_true, if_false, if_true] <;>
        constructor <;> nlinarith)
  set I : Set ℝ := if s then Icc te (5 / 6) else Icc (1 / 6) te with hI
  have hIs : I ⊆ Icc (1 / 6) (5 / 6) := by
    cases s <;> simp only [hI, Bool.false_eq_true, if_false, if_true] <;>
      exact Icc_subset_Icc (by linarith) (by linarith)
  set Γ := fun t => profileMap (petalSize a)
    (capCurve (petalRow a) 1 (petalPlace a j false i) (petalPlace a j true i.rev) t)
  have hΓ1 : ∀ t, (Γ t).1 = X₀ + (X₁ - X₀) * capTurn t := fun t => by
    simp [Γ, profileMap, capCurve, X₀, X₁]
  have hΓe : Γ te = (e, lineHeight a j i) := by
    refine Prod.ext ?_ ?_
    · rw [hΓ1, hte]; field_simp; ring
    · simp [Γ, profileMap, capCurve, capHeight_middle _ te₁ te₂, lineHeight]
  have hΓc : Continuous Γ := (contDiff_profileMap _).continuous.comp
    (Skein.Encircling.contDiff_capCurve _ _ _ _).continuous
  have hΓ5 : ∀ {t}, (t = (1 / 6 : ℝ) → Γ t = (X₀, 4 / 5)) ∧ (t = 5 / 6 → Γ t = (X₁, 4 / 5)) := by
    obtain ⟨-, -, -, p1, -⟩ := petalProfile_spec (petalSize a)
    refine fun {t} => ⟨fun e => ?_, fun e => ?_⟩ <;> subst e <;> simp only [Γ, profileMap]
    · rw [(Skein.Encircling.capCurve_cut _ _ _ _ (by norm_num)).1]; norm_num [p1, X₀]
    · rw [show (5 / 6 : ℝ) = 1 - 1 / 6 by norm_num,
        (Skein.Encircling.capCurve_cut _ _ _ _ (by norm_num)).2]
      norm_num [p1, X₁]
  set R : ℝ := if s then X₁ else X₀ with hR
  set tR : ℝ := if s then 5 / 6 else 1 / 6 with htR
  have hmem : tR ∈ I ∧ te ∈ I ∧ Γ tR = (R, 4 / 5) := by
    cases s <;> simp only [htR, hI, hR, Bool.false_eq_true, if_false, if_true, mem_Icc] <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      first | exact hΓ5.1 rfl | exact hΓ5.2 rfl | linarith
  refine ⟨Γ '' I ∪ (fun y => (R, y)) '' Icc (-(4 / 5)) (4 / 5),
    IsPreconnected.union (R, 4 / 5) ⟨tR, hmem.1, hmem.2.2⟩ ⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩
      ((show IsPreconnected I by cases s <;> exact isPreconnected_Icc).image Γ hΓc.continuousOn)
      (isPreconnected_Icc.image _ (Continuous.prodMk_right R).continuousOn),
    union_subset ?_ ?_, .inl ⟨te, hmem.2.1, hΓe⟩, .inr ⟨_, ⟨le_rfl, by norm_num⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact .inl (.inr ⟨_, ⟨t, hIs ht, rfl⟩, rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩
    cases s
    exacts [.inl (.inl ⟨rfl, hy⟩), .inr ⟨rfl, hy⟩]
  · cases s <;> simp [hR, X₀, X₁]
  · have hoff : ∀ x : ℝ, ε < |x - petalCentre j| → |x - petalCentre j| < 6 / 5 →
        ∀ k : Fin g, ε < |x - petalCentre k| := fun x h h' k => by
      by_contra hk'
      obtain rfl : k = j := eq_of_abs_sub_petalCentre_lt
        ((not_lt.1 hk').trans_lt (by linarith)) (h'.trans (by norm_num))
      exact hk' h
    rintro p (⟨t, ht, rfl⟩ | ⟨y, -, rfl⟩)
    · by_cases htt : t = te
      · exact .inl (htt ▸ hΓe)
      refine .inr (hoff _ ?_ ?_)
      · have hX : X₀ + (X₁ - X₀) * capTurn te = e := by rw [← hΓ1, hΓe]
        have hst : ∀ {u v}, u < v → u ≤ 14 / 27 → 13 / 27 ≤ v → capTurn u < capTurn v := by
          intro u v huv hu hv
          have hs := smoothTransition_strictMonoOn
          rcases lt_or_ge (9 * u - 4) 0 with h | h
          · rw [capTurn, smoothTransition.zero_of_nonpos h.le]
            exact smoothTransition.pos_of_pos (by linarith)
          rcases lt_or_ge 1 (9 * v - 4) with h' | h'
          · rw [capTurn, capTurn, smoothTransition.one_of_one_le h'.le]
            exact smoothTransition.lt_one_of_lt_one (by linarith)
          exact hs ⟨h, by linarith⟩ ⟨by linarith, h'⟩ (by linarith)
        rw [hΓ1]
        cases s
        · simp only [hI, he, Bool.false_eq_true, if_false] at ht hX
          have hlt := lt_of_le_of_ne ht.2 htt
          exact lt_abs.2 (.inr (by nlinarith [hst hlt (by linarith) te₁]))
        · simp only [hI, he, if_true] at ht hX
          have hlt := lt_of_le_of_ne ht.1 (Ne.symm htt)
          exact lt_abs.2 (.inl (by nlinarith [hst hlt te₂ (by linarith)]))
      · obtain ⟨⟨h₁, h₂⟩, -⟩ := petalCap_cases (show Γ t ∈ petalCap a j i from
          ⟨_, ⟨t, hIs ht, rfl⟩, rfl⟩)
        rw [abs_lt]; constructor <;> linarith
    · refine .inr (hoff _ ?_ ?_) <;> cases s <;> simp only [hR, Bool.false_eq_true, if_false,
        if_true]
      exacts [lt_abs.2 (.inr (by linarith)), lt_abs.2 (.inl (by linarith)),
        abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩]

/-- A link of the handlebody passes under the centres of the holes well below them. -/
theorem exists_low_margin (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ (inSpace L).image, ∀ j : Fin g,
      |x 0 - petalCentre j| ≤ m → x 1 ≤ 0 → x 1 < -1 - m := by
  have h : ∀ j : Fin g, ∃ m : ℝ, 0 < m ∧ ∀ x ∈ (inSpace L).image,
      |x 0 - petalCentre j| ≤ m → x 1 ≤ 0 → x 1 < -1 - m := fun j => by
    have hK : IsCompact ((inSpace L).image ∩ {x : Space | x 1 ≤ 0}) :=
      (FramedLink.isCompact_image _).inter_right
        (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const)
    obtain ⟨m, hm, hle⟩ := hK.exists_forall_le'
      (f := fun x : Space => max |x 0 - petalCentre j| (-1 - x 1)) (a := 0) (by fun_prop)
      fun x ⟨hx, hy⟩ => by
        have hreg := (mem_planarRegion.1
          (mem_union_singleton.1 (image_inSpace_subset L hx)).1).2 j
        rcases lt_or_ge 0 |x 0 - petalCentre j| with e | e
        · exact lt_max_of_lt_left e
        · refine lt_max_of_lt_right ?_
          have e' : x 0 - petalCentre j = 0 := abs_nonpos_iff.1 e
          simp only [petalCentre] at e'
          simp only at hreg
          rw [e'] at hreg
          simp only [mem_ofPred_eq] at hy
          nlinarith
    refine ⟨m / 2, half_pos hm, fun x hx hd hy => ?_⟩
    rcases le_max_iff.1 (hle x ⟨hx, hy⟩) with e | e <;> linarith
  choose m hm hmj using h
  obtain ⟨μ, hμ, hμle⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ j, μ ≤ m j := by
    rcases isEmpty_or_nonempty (Fin g) with h | h
    · exact ⟨1, one_pos, fun j => h.elim j⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min m
      exact ⟨m j, hm j, hj⟩
  exact ⟨μ, hμ, fun x hx j hd hy =>
    (hmj j x hx (hd.trans (hμle j)) hy).trans_le (by linarith [hμle j])⟩

end Canon.BHMVPlanar

end
