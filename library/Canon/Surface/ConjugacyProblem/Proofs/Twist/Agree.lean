/-
Twists of crossing lines depend on the classes of their curves up to a constant.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Additive

/-!
# Agreement of twists

Twists of lines over one curve are at most one, and reversing the translation changes the sign of
a twist up to one.  With additivity this gives, for arbitrary lines across a line, that twists
depend on the free homotopy classes of the curves up to a constant and are additive up to one.

## Main results

* `NormalSurfaces.Conjugacy.IsDistinctFamily.natAbs_lineTwist_le_one`: lines over one curve.
* `NormalSurfaces.Conjugacy.natAbs_lineTwist_inv_add`: the reversed translation.
* `NormalSurfaces.Conjugacy.natAbs_lineTwist_sub_le`: agreement.
* `NormalSurfaces.Conjugacy.natAbs_lineTwist_sub_add_le`: additivity.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Conjugacy

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] {p : E → M.carrier}
  {g h x : Canon.deckTransformations p}

/-- A direction of a line is reversed to a direction. -/
theorem dir_inv {W : Line p} (hx : x = W.elt ∨ x = W.elt⁻¹) : x⁻¹ = W.elt ∨ x⁻¹ = W.elt⁻¹ :=
  hx.symm.imp (fun e => by rw [e, inv_inv]) fun e => by rw [e]

/-- Crossing is transported to a line with the same ends and direction. -/
theorem Crosses.congr {S S' : Set E}
    (hS : ∀ g k : Canon.deckTransformations p, SameEnds S' g k ↔ SameEnds S g k)
    (hh : h = g ∨ h = g⁻¹) (hc : Crosses S g) : Crosses S' h := by
  have key : ∀ x, Crosses S x → Crosses S' x := fun x hx =>
    ⟨(hS _ _).2 hx.1, (hS _ _).2 hx.2.1, fun h => hx.2.2 ((hS _ _).1 h)⟩
  rcases hh with rfl | rfl
  exacts [key _ hc, key _ hc.inv]

/-- A direction of a line is one of each line with the same transformation up to inversion. -/
theorem dir_congr {W Y : Line p} (hW : W.elt = Y.elt ∨ W.elt = Y.elt⁻¹)
    (hx : x = Y.elt ∨ x = Y.elt⁻¹) : x = W.elt ∨ x = W.elt⁻¹ := by
  rcases hW with ed | ed <;> rw [ed]
  · exact hx
  · rw [inv_inv]
    exact hx.symm

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {L X Y Z : Line p}
  {k : Canon.deckTransformations p} {ι : Type} {e : ι → SimpleClosedCurve (𝓡 2) M.carrier}
  {iL iX iY : ι} (hp : IsCoveringMap p) (hps : Surjective p)

include hp hps

/-- **Lines over one curve have twist at most one.** -/
theorem IsDistinctFamily.natAbs_lineTwist_le_one (he : IsDistinctFamily e)
    (hL : L.curve = e iL) (hXe : X.curve = e iX) (hYe : Y.curve = e iX)
    (hXc : Crosses L.range X.elt) (hYc : Crosses L.range Y.elt)
    (hh : h = Y.elt ∨ h = Y.elt⁻¹) : (lineTwist L.elt X.range h).natAbs ≤ 1 := by
  obtain ⟨hi, hX, hXL⟩ := he.across hp hps hL hXe (.inl rfl) hXc
  obtain ⟨-, hY, hYL⟩ := he.across hp hps hL hYe (.inl rfl) hYc
  obtain ⟨o⟩ := M.nonempty_orientation
  have hpos : ∀ {x}, (x = Y.elt ∨ x = Y.elt⁻¹) → ∀ m : ℤ,
      ¬ SameEnds (L.elt ^ m • X.range) x L.elt⁻¹ ↔ m ≤ endPos L.elt X.range x := fun hx =>
    (hY.endsBeyond hp hps hYL hx).not_behind_iff hp hps hX hXL
      ⟨hX.transverse, hX.minimal, hX.minimal', hX.not_null, hX.not_null'⟩
  have hp₁ := hpos hh
  have hp₂ := hpos (dir_inv hh)
  -- a translate between the two positions is the other line
  have hsep : ∀ m : ℤ, ¬(m ≤ endPos L.elt X.range h ↔ m ≤ endPos L.elt X.range h⁻¹) →
      L.elt ^ m • X.range = Y.range := by
    intro m hm
    by_contra hne
    refine hm ?_
    rw [← hp₁, ← hp₂]
    have hmove := (he.isGeneralPair hp hps hL (X := L.elt ^ m • X) (Y := Y) hXe hYe hi hi).move
      (by rwa [Line.smul_range])
    obtain ⟨σ, hσ⟩ := exists_isSide o hp (L.elt ^ m • X)
    have hc : ¬ Crosses (L.elt ^ m • X).range Y.elt := (L.elt ^ m • X).not_crosses_of_disjoint hp hσ
      (disjoint_left.2 fun z hz hz' => hne (by
        rw [← Line.smul_range]
        exact (Line.range_eq_of_mem hp (L := L.elt ^ m • X) (L' := Y) (hYe.trans hXe.symm)
          hz' hz).symm))
    obtain ⟨c, hc₁⟩ := hσ.exists_eventually (g := Y.elt) (fun j hj => (hmove j hj).2)
      ((L.elt ^ m • X).smul_lift_zero_mem hp)
    obtain ⟨c', hc₂⟩ := hσ.exists_eventually (g := Y.elt⁻¹)
      (fun j hj => by rw [inv_zpow']; exact (hmove (-j) (by omega)).2)
      ((L.elt ^ m • X).smul_lift_zero_mem hp)
    have hs : SameEnds (L.elt ^ m • X).range Y.elt Y.elt⁻¹ := by
      by_contra hs
      exact hc ⟨(hσ.sameEnds_iff hc₁ hc₁).2 rfl, (hσ.sameEnds_iff hc₂ hc₂).2 rfl, hs⟩
    rw [← Line.smul_range]
    rcases hh with rfl | rfl
    · exact not_congr ⟨fun h => hs.symm.trans h, fun h => hs.trans h⟩
    · rw [inv_inv]
      exact not_congr ⟨fun h => hs.trans h, fun h => hs.symm.trans h⟩
  obtain ⟨z, ⟨s, rfl⟩, hzX⟩ := hXL
  have heq : ∀ m n : ℤ, L.elt ^ m • X.range = L.elt ^ n • X.range → m = n := fun m n hmn => by
    by_contra hne
    refine hX.symm.zpow_notMem o hp hps hzX (m - n) (sub_ne_zero.2 hne) ?_
    have h0 : L.elt ^ m • X.lift 0 ∈ L.elt ^ n • X.range :=
      hmn ▸ smul_mem_smul_set (mem_range_self 0)
    rwa [mem_smul_set_iff_inv_smul_mem, smul_smul, ← zpow_neg, ← zpow_add,
      neg_add_eq_sub] at h0
  by_contra hlt
  simp only [lineTwist] at hlt
  have h₁ := hsep (min (endPos L.elt X.range h) (endPos L.elt X.range h⁻¹) + 1) (by omega)
  have h₂ := hsep (min (endPos L.elt X.range h) (endPos L.elt X.range h⁻¹) + 2) (by omega)
  have := heq _ _ (h₁.trans h₂.symm)
  omega

/-- Reversing the translation reverses positions up to one. -/
theorem IsDistinctFamily.endPos_inv (he : IsDistinctFamily e) (hL : L.curve = e iL)
    (hXe : X.curve = e iX) (hYe : Y.curve = e iY) (hXc : Crosses L.range X.elt)
    (hYc : Crosses L.range Y.elt) (hh : h = Y.elt ∨ h = Y.elt⁻¹) :
    -endPos L.elt X.range h - 1 ≤ endPos L.elt⁻¹ X.range h ∧
      endPos L.elt⁻¹ X.range h ≤ -endPos L.elt X.range h := by
  obtain ⟨hXi, hX, hXL⟩ := he.across hp hps hL hXe (.inl rfl) hXc
  obtain ⟨hYi, hY, hYL⟩ := he.across hp hps hL hYe (.inl rfl) hYc
  obtain ⟨o⟩ := M.nonempty_orientation
  set K := endPos L.elt X.range h with hK
  have hpos := (hY.endsBeyond hp hps hYL hh).not_behind_iff hp hps hX hXL
    (X := X) ⟨hX.transverse, hX.minimal, hX.minimal', hX.not_null, hX.not_null'⟩
  have hposY := (hY.endsBeyond hp hps hYL hh).not_behind_iff hp hps hY hYL
    (X := Y) ⟨hY.transverse, hY.minimal, hY.minimal', hY.not_null, hY.not_null'⟩
  -- in front exactly of the translates beyond the position, up to the one at the position
  have hfront : ∀ m : ℤ, (K < m → ¬ SameEnds (L.elt ^ m • X.range) h L.elt) ∧
      (m < K → SameEnds (L.elt ^ m • X.range) h L.elt) := by
    intro m
    have hZ : InPosition (L.elt ^ m • X) L :=
      ⟨hX.symm.transverse, hX.symm.minimal, hX.symm.minimal', hX.symm.not_null,
        hX.symm.not_null'⟩
    have hZL : ((L.elt ^ m • X).range ∩ L.range).Nonempty := by
      obtain ⟨z, hzL, hzX⟩ := hXL
      exact ⟨L.elt ^ m • z, by rw [Line.smul_range]; exact smul_mem_smul_set hzX,
        by rw [← L.zpow_smul_range m]; exact smul_mem_smul_set hzL⟩
    have hcross := (hZ.crosses_iff o hp hps).2 hZL
    rw [← Line.smul_range]
    refine ⟨fun hlt hs => hcross.2.2 (hs.symm.trans ?_), fun hlt => ?_⟩
    · rw [Line.smul_range]
      exact not_not.1 ((hpos m).not.2 (by omega))
    by_cases hr : (L.elt ^ m • X).range = Y.range
    · refine absurd ((hpos (m + 1)).2 (by omega)) (not_not.2 ?_)
      rw [add_comm, zpow_add, mul_smul, ← Line.smul_range, hr]
      exact not_not.1 ((hposY 1).not.2 (by have := hY.endPos_self_le hp hps hYL hh; omega))
    obtain ⟨σ, hσ⟩ := exists_isSide o hp (L.elt ^ m • X)
    obtain ⟨z, hzX, t, rfl⟩ := hZL
    obtain ⟨b, -, -, hb, hb'⟩ := hZ.exists_eventually o hp hps hσ hzX
    have hmove := (he.isGeneralPair hp hps hL (X := L.elt ^ m • X) (Y := Y) hXe hYe hXi hYi).move hr
    obtain ⟨c, hc⟩ := hσ.exists_eventually (g := h) (fun j hj => by
      rcases hh with rfl | rfl
      · exact (hmove j hj).2
      · rw [inv_zpow']
        exact (hmove (-j) (by omega)).2) ((L.elt ^ m • X).smul_lift_zero_mem hp)
    refine (hσ.sameEnds_iff hc hb).2 ?_
    have : c ≠ !b := fun e => ((hpos m).2 hlt.le)
      (by rw [← Line.smul_range]; exact (hσ.sameEnds_iff hc hb').2 e)
    revert this
    cases b <;> cases c <;> simp
  have hswap : ∀ m : ℤ, L.elt⁻¹ ^ m • X.range = L.elt ^ (-m) • X.range := fun m => by
    rw [inv_zpow']
  by_cases hK' : ¬ SameEnds (L.elt ^ K • X.range) h L.elt
  · rw [endPos_eq (γ := L.elt⁻¹) (n := -K) fun m => ?_]
    · omega
    rw [inv_inv, hswap]
    rcases lt_trichotomy (-m) K with hm | hm | hm
    · exact iff_of_false (not_not.2 ((hfront _).2 hm)) (by omega)
    · rw [hm]
      exact iff_of_true hK' (by omega)
    · exact iff_of_true ((hfront _).1 hm) (by omega)
  · rw [endPos_eq (γ := L.elt⁻¹) (n := -K - 1) fun m => ?_]
    · omega
    rw [inv_inv, hswap]
    rcases lt_trichotomy (-m) K with hm | hm | hm
    · exact iff_of_false (not_not.2 ((hfront _).2 hm)) (by omega)
    · rw [hm]
      exact iff_of_false hK' (by omega)
    · exact iff_of_true ((hfront _).1 hm) (by omega)

/-- Reversing the translation reverses twists up to one, over a distinct family. -/
theorem IsDistinctFamily.natAbs_lineTwist_inv_add (he : IsDistinctFamily e) (hL : L.curve = e iL)
    (hXe : X.curve = e iX) (hYe : Y.curve = e iY) (hXc : Crosses L.range X.elt)
    (hYc : Crosses L.range Y.elt) (hh : h = Y.elt ∨ h = Y.elt⁻¹) :
    (lineTwist L.elt⁻¹ X.range h + lineTwist L.elt X.range h).natAbs ≤ 1 := by
  have h₁ := he.endPos_inv hp hps hL hXe hYe hXc hYc hh
  have h₂ := he.endPos_inv hp hps hL hXe hYe hXc hYc (dir_inv hh)
  simp only [lineTwist]
  omega

/-- Reversing the translation reverses twists up to one. -/
theorem natAbs_lineTwist_inv_add (hLn : ∀ z, ¬ LoopHomotopic L.curve.toFun fun _ => z)
    (hXn : ∀ z, ¬ LoopHomotopic X.curve.toFun fun _ => z)
    (hYn : ∀ z, ¬ LoopHomotopic Y.curve.toFun fun _ => z) (hXc : Crosses L.range X.elt)
    (hYc : Crosses L.range Y.elt) (hh : h = Y.elt ∨ h = Y.elt⁻¹) :
    (lineTwist L.elt⁻¹ X.range h + lineTwist L.elt X.range h).natAbs ≤ 1 := by
  obtain ⟨ι, e, r, W, he, -, hW⟩ := exists_lines_in_family hp hps ![L, X, Y] (fun i => by
    fin_cases i
    exacts [hLn, hXn, hYn])
  obtain ⟨hLe, -, hγ, hLs⟩ := hW 0
  obtain ⟨hXe, -, hXd, hXs⟩ := hW 1
  obtain ⟨hYe, -, hYd, hYs⟩ := hW 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hγ hLs hXd hXs hYd hYs
  have hYdir : h = (W 2).elt ∨ h = (W 2).elt⁻¹ := by
    rcases hYd with ed | ed <;> rw [ed]
    · exact hh
    · rw [inv_inv]
      exact hh.symm
  have key := he.natAbs_lineTwist_inv_add hp hps hLe hXe hYe (hXc.congr hLs hXd)
    (hYc.congr hLs hYd) hYdir
  rw [lineTwist_congr hXs, lineTwist_congr hXs] at key
  rcases hγ with ed | ed <;> rw [ed] at key
  · exact key
  · rw [inv_inv] at key
    omega

/-- **Twists depend on the classes of the curves only**, up to a constant. -/
theorem natAbs_lineTwist_sub_le {X' Y' : Line p} {h' : Canon.deckTransformations p}
    (hLn : ∀ z, ¬ LoopHomotopic L.curve.toFun fun _ => z)
    (hXn : ∀ z, ¬ LoopHomotopic X.curve.toFun fun _ => z)
    (hYn : ∀ z, ¬ LoopHomotopic Y.curve.toFun fun _ => z)
    (hXX : X'.curve.IsHomotopicTo X.curve) (hYY : Y'.curve.IsHomotopicTo Y.curve)
    (hXc : Crosses L.range X.elt) (hX'c : Crosses L.range X'.elt) (hYc : Crosses L.range Y.elt)
    (hY'c : Crosses L.range Y'.elt) (hh : h = Y.elt ∨ h = Y.elt⁻¹)
    (hh' : h' = Y'.elt ∨ h' = Y'.elt⁻¹) (hhh : SameEnds L.range h h') :
    (lineTwist L.elt X.range h - lineTwist L.elt X'.range h').natAbs ≤ 8 := by
  obtain ⟨ι, e, r, W, he, hr, hW⟩ := exists_lines_in_family hp hps ![L, X, X', Y, Y'] (fun i => by
    fin_cases i
    exacts [hLn, hXn, hXX.not_null hXn, hYn, hYY.not_null hYn])
  obtain ⟨hLe, -, hγ, hLs⟩ := hW 0
  obtain ⟨hXe, -, hXd, hXs⟩ := hW 1
  obtain ⟨hX'e, -, hX'd, hX's⟩ := hW 2
  obtain ⟨hYe, -, hYd, -⟩ := hW 3
  obtain ⟨hY'e, -, hY'd, -⟩ := hW 4
  have h12 : r 2 = r 1 := hr 2 1 hXX
  have h34 : r 4 = r 3 := hr 4 3 hYY
  rw [h12] at hX'e
  rw [h34] at hY'e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have hXc' := hXc.congr hLs hXd
  have hX'c' := hX'c.congr hLs hX'd
  have hYc' := hYc.congr hLs hYd
  have hY'c' := hY'c.congr hLs hY'd
  have hhs : SameEnds (W 0).range h h' := (hLs _ _).2 hhh
  obtain ⟨-, hX'p, hX'L⟩ := he.across hp hps hLe hX'e (.inl rfl) hX'c'
  obtain ⟨f, hf, hfh⟩ := hX'p.exists_sameEnds hp hps hX'L hhs.refl_left
  have a₁ := he.natAbs_lineTwist_add hp hps hLe hXe hX'e hYe hXc' hX'c' hYc' hf
    (dir_congr hYd hh) hfh
  have a₂ := he.natAbs_lineTwist_add hp hps hLe hX'e hY'e hYe hX'c' hY'c' hYc'
    (dir_congr hY'd hh') (dir_congr hYd hh) hhs.symm
  have b₁ := he.natAbs_lineTwist_le_one hp hps hLe hXe hX'e hXc' hX'c' hf
  have b₂ := he.natAbs_lineTwist_le_one hp hps hLe hY'e hYe hY'c' hYc' (dir_congr hYd hh)
  simp only [lineTwist_congr hXs, lineTwist_congr hX's] at a₁ a₂
  rcases hγ with ed | ed <;> rw [ed] at a₁ a₂
  · rw [lineTwist_congr hXs, ed] at b₁
    rw [ed] at b₂
    omega
  · have i₁ := natAbs_lineTwist_inv_add hp hps hLn hXn hYn hXc hYc hh
    have i₂ := natAbs_lineTwist_inv_add hp hps hLn (hXX.not_null hXn) (hYY.not_null hYn) hX'c
      hY'c hh'
    rw [lineTwist_congr hXs, ed] at b₁
    rw [ed] at b₂
    omega

/-- **Additivity** for arbitrary lines across a line. -/
theorem natAbs_lineTwist_sub_add_le (hLn : ∀ z, ¬ LoopHomotopic L.curve.toFun fun _ => z)
    (hXn : ∀ z, ¬ LoopHomotopic X.curve.toFun fun _ => z)
    (hYn : ∀ z, ¬ LoopHomotopic Y.curve.toFun fun _ => z)
    (hZn : ∀ z, ¬ LoopHomotopic Z.curve.toFun fun _ => z) (hXc : Crosses L.range X.elt)
    (hYc : Crosses L.range Y.elt) (hZc : Crosses L.range Z.elt)
    (hh : h = Y.elt ∨ h = Y.elt⁻¹) (hk : k = Z.elt ∨ k = Z.elt⁻¹) (hhk : SameEnds L.range h k) :
    (lineTwist L.elt X.range k -
      (lineTwist L.elt X.range h + lineTwist L.elt Y.range k)).natAbs ≤ 5 := by
  obtain ⟨ι, e, r, W, he, -, hW⟩ := exists_lines_in_family hp hps ![L, X, Y, Z] (fun i => by
    fin_cases i
    exacts [hLn, hXn, hYn, hZn])
  obtain ⟨hLe, -, hγ, hLs⟩ := hW 0
  obtain ⟨hXe, -, hXd, hXs⟩ := hW 1
  obtain ⟨hYe, -, hYd, hYs⟩ := hW 2
  obtain ⟨hZe, -, hZd, -⟩ := hW 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  have a := he.natAbs_lineTwist_add hp hps hLe hXe hYe hZe (hXc.congr hLs hXd)
    (hYc.congr hLs hYd) (hZc.congr hLs hZd) (dir_congr hYd hh) (dir_congr hZd hk)
    ((hLs _ _).2 hhk)
  rw [lineTwist_congr hXs, lineTwist_congr hXs, lineTwist_congr hYs] at a
  rcases hγ with ed | ed <;> rw [ed] at a
  · omega
  · have i₁ := natAbs_lineTwist_inv_add hp hps hLn hXn hZn hXc hZc hk
    have i₂ := natAbs_lineTwist_inv_add hp hps hLn hXn hYn hXc hYc hh
    have i₃ := natAbs_lineTwist_inv_add hp hps hLn hYn hZn hYc hZc hk
    omega

end NormalSurfaces.Conjugacy

end
