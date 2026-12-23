import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Slices
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Finger

/-!
# State sums at a finger across a cut

Of two tangles that differ by a finger across the zero line of a band along a cut, the one whose
finger crosses has two more points over the cuts. Its state sum of classes is the sum over the
signs there of the values of the two arms in one slot and the cap in the other, that of the other
tangle is the value of the finger that turns back.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein.Splitting

open SurfaceGluing Bigon

variable {S : MarkedSurface} {G : SurfaceGluing S} {R : Type*} [CommRing R] {u : Rˣ}
  {b : LevelBand S.punctured} {W : CutWindow G b} {w ρ κ : ℝ} {p : ℂ} {δ : ℤˣ} {s : Bool}
  {K : Set (FramedPoint S.punctured)} {α β : StatedTangle S.punctured}
  {βα ββ : ∀ k, Tangle (G.piece k).punctured}

/-- The side to which the arms of a finger go. -/
lemma exists_sideSign (δ : ℤˣ) : ∃ s : Bool, sideSign s = ((δ : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or δ with rfl | rfl
  · exact ⟨true, by simp [sideSign]⟩
  · exact ⟨false, by simp [sideSign]⟩

namespace CutWindow

/-- With a ratio below a quarter the heights on a side are middle heights. -/
lemma sideLow_mem_middle (hκ : κ ∈ Ioo (0 : ℝ) (1 / 4)) :
    W.sideLow κ s ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ W.sideTop κ s ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  rcases mul_self_eq_one_iff.1 (W.sideSign_mul_sign_sq (s := s)) with he | he <;>
    simp only [sideLow, sideTop, he] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [hκ.1, hκ.2]

/-- A point on the zero line of the window lies over a cut and inside the window. -/
lemma thick_bandPoint_notMem (hcut : ∀ t, b.toFun (0, t) ∉ G.offCut) (hK : W.Avoids K) {y z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    (b.thick (W.bandPoint s (0, y, z))).1 ∉ G.offCut ∧
      ¬∃ q ∈ K, q.proj = b.thick (W.bandPoint s (0, y, z)) := by
  have h0 : W.bandPoint s (0, y, z) = ((0 : ℝ), (W.bandPoint s (0, y, z)).2) :=
    Prod.ext (by simp [bandPoint]) rfl
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact hcut _
  · rintro ⟨q, hq, e⟩
    refine hK q hq ?_ ?_
    · rw [e, h0]
      exact ⟨_, ⟨⟨by linarith [W.width_pos], W.width_pos.le⟩, trivial⟩, rfl⟩
    · rw [show q.height = q.proj.2 from rfl, e]
      show W.center + W.size * (z - 1 / 2) ∈ Ioo _ _
      constructor <;> nlinarith [mul_pos W.size_pos hz.1, mul_pos W.size_pos (sub_pos.2 hz.2)]

open scoped Classical in
/-- The state sum of a tangle with a finger that crosses: over the signs outside and those of the
two points of the finger on the cut, the value of the arms and the cap. -/
theorem classSum_eq_sum_crossingFinger (hW : W.IsFingerWindow w ρ κ p)
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hoff : ∀ q : ℝ × ℝ, q.1 ≠ 0 → b.toFun q ∈ G.offCut)
    (hcut : ∀ t, b.toFun (0, t) ∉ G.offCut) (hs : sideSign s = (δ : ℤ)) (hK : W.Avoids K)
    (h : G.IsPreimage α.toTangle βα)
    (hα : α.support = K ∪ b.point '' fingerPart w ρ p δ (-(1 / 2)))
    {C : Finset (S.punctured × ℝ)} (hC : ∀ y, y ∈ C ↔ (∃ q ∈ K, q.proj = y) ∧ y.1 ∉ G.offCut) :
    (G.classSum u α βα : ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u) =
      ∑ f : C → ℤˣ, ∑ a : ℤˣ, ∑ a' : ℤˣ,
        (W.pair hK (endSign α (extend Subtype.val f 1))).value u (Splitting.sides s
          (Part.of (fun i : Fin 0 => i.elim0) (fingerArms (W.sideLow κ s) (W.sideTop κ s))
            ![a, a'] ![1, 1])
          (Part.of (fun i : Fin 0 => i.elim0)
            (fun _ : Fin 1 => fingerCap (W.sideTop κ s) (W.sideLow κ s))
            (fun _ => a') fun _ => a)) := by
  rw [fingerPart_eq] at hα
  obtain ⟨hl, ht, hne⟩ := W.sideLow_mem (s := s) hκ
  set y := b.thick (W.bandPoint s (0, -(1 / 4), W.sideLow κ s))
  set y' := b.thick (W.bandPoint s (0, 1 / 4, W.sideTop κ s))
  obtain ⟨hy, hyK⟩ := thick_bandPoint_notMem (y := -(1 / 4)) (s := s) hcut hK hl
  obtain ⟨hy', hyK'⟩ := thick_bandPoint_notMem (y := 1 / 4) (s := s) hcut hK ht
  have hyy : y ≠ y' := fun e => hne (by
    have e2 : W.center + W.size * (W.sideLow κ s - 1 / 2) =
        W.center + W.size * (W.sideTop κ s - 1 / 2) := congrArg Prod.snd e
    exact sub_left_injective (mul_left_cancel₀ W.size_pos.ne' (add_left_cancel e2)))
  have hset := sideSet_fingerArms hW hs
  rw [classSum_eq_sum_sum_value W hK h hα hC hyy (fun h' => hyK ((hC y).1 h').1)
    (fun h' => hyK' ((hC y').1 h').1) fun z => ?_]
  · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun a' _ => ?_
    rw [sideSigned_crossingFinger hW hκ hs (a := a) (a' := a') (update_self ..)
      (by rw [update_of_ne hyy.symm, update_self])]
  constructor
  · have hmem : ∀ i : Fin 2, W.bandPoint s ((fingerArms (W.sideLow κ s) (W.sideTop κ s) i).coord 0)
        ∈ fingerPlaces w ρ p δ (-(1 / 2)) := fun i =>
      (hset.symm.subset (mem_coordSet_arcs.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩)).2
    rintro (rfl | rfl)
    · exact ⟨⟨_, by simpa [fingerArms_coord] using hmem 0, rfl⟩, hy⟩
    · exact ⟨⟨_, by simpa [fingerArms_coord] using hmem 1, rfl⟩, hy'⟩
  · rintro ⟨⟨a, ha, rfl⟩, hz⟩
    have h0 : a.1 = 0 := by_contra fun h0 => hz (hoff (a.1, a.2.re) h0)
    obtain ⟨v, v', rfl⟩ := W.exists_bandPoint_eq h0 s
    obtain ⟨i, t, -, e⟩ := mem_coordSet_arcs.1 (hset.subset
      (show ((0 : ℝ), v, v') ∈ W.sideSet _ s from ⟨le_rfl, ha⟩))
    rw [fingerArms_coord] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, e2, e3⟩ := e
    fin_cases i
    · refine .inl ?_
      rw [← e2, ← e3]; rfl
    · refine .inr ?_
      rw [← e2, ← e3]; rfl

open scoped Classical in
/-- The state sum of a tangle with a finger that stops short of the cut: over the signs outside,
the value of the turn. -/
theorem classSum_eq_sum_shortFinger (hW : W.IsFingerWindow w ρ κ p)
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hoff : ∀ q : ℝ × ℝ, q.1 ≠ 0 → b.toFun q ∈ G.offCut)
    (hs : sideSign s = (δ : ℤ)) (hK : W.Avoids K) (h : G.IsPreimage β.toTangle ββ)
    (hβ : β.support = K ∪ b.point '' fingerPart w ρ p δ (1 / 2))
    {C : Finset (S.punctured × ℝ)} (hC : ∀ y, y ∈ C ↔ (∃ q ∈ K, q.proj = y) ∧ y.1 ∉ G.offCut) :
    (G.classSum u β ββ : ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u) =
      ∑ f : C → ℤˣ, (W.pair hK (endSign β (extend Subtype.val f 1))).value u
        (Splitting.sides s (bendPart (W.sideLow κ s) (W.sideTop κ s)) emptyPart) := by
  rw [fingerPart_eq] at hβ
  rw [classSum_eq_sum_value W hK h hβ hC fun a ha => ?_]
  · exact Finset.sum_congr rfl fun f _ => by rw [sideSigned_shortFinger hW hκ hs]
  obtain ⟨v, -, rfl⟩ := ha
  refine hoff _ (mul_ne_zero (mul_ne_zero ?_ (hW.width_eq ▸ W.width_pos.ne')) ?_)
  · exact_mod_cast δ.ne_zero
  · positivity

open scoped Classical in
/-- The state sums of the two members of a finger pair are equal. -/
theorem classSum_eq_of_finger (B : BandSides G b)
    (hoff : ∀ q : ℝ × ℝ, q.1 ≠ 0 → b.toFun q ∈ G.offCut)
    (hcut : ∀ t, b.toFun (0, t) ∉ G.offCut) {N : ℕ} {τ : Fin N → ℂ} (hwin : IsWindow ρ p τ)
    (hpair : IsSlicePair b w (straightPart w τ ∪ fingerPart w ρ p δ (-(1 / 2)))
      (straightPart w τ ∪ fingerPart w ρ p δ (1 / 2)) α β)
    (hα : G.IsPreimage α.toTangle βα) (hβ : G.IsPreimage β.toTangle ββ) :
    (G.classSum u α βα : ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u) =
      G.classSum u β ββ := by
  obtain ⟨W, κ, rfl, rfl, hplace, hunit, hcenter, hκ, hsize, hτ⟩ :=
    exists_sliceWindow B hpair.width_pos hwin
  have hρ := hwin.radius_pos
  have hκ0 : 0 < κ := by linarith [hκ.1]
  have hW : W.IsFingerWindow W.width ρ κ p :=
    ⟨rfl, hunit, hplace, hcenter, (eq_div_iff hκ0.ne').2 (by linarith), hρ, hκ0⟩
  have hκ' : κ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hκ0, by linarith [hκ.2]⟩
  obtain ⟨s, hs⟩ := exists_sideSign δ
  set K := sliceRest b W.width τ α with hKdef
  have hsα : α.support = K ∪ b.point '' fingerPart W.width ρ p δ (-(1 / 2)) :=
    support_eq_sliceRest hpair.left
  have hsβ : β.support = K ∪ b.point '' fingerPart W.width ρ p δ (1 / 2) := by
    rw [hKdef, sliceRest, hpair.outside]
    exact support_eq_sliceRest hpair.right
  have hK : W.Avoids K := W.avoids_sliceRest hτ α
  obtain ⟨C, hC⟩ := exists_outerSet hα (K := K) (hsα ▸ subset_union_left)
  rw [classSum_eq_sum_crossingFinger hW hκ' hoff hcut hs hK hα hsα hC,
    classSum_eq_sum_shortFinger hW hκ' hoff hs hK hβ hsβ hC]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← endSign_congr hpair.ends (extend Subtype.val f 1)]
  obtain ⟨hl, ht, hne⟩ := W.sideLow_mem (s := s) hκ'
  have hfin := (W.exists_isFilled_signLift (u := u) hK hα
    (hsα.trans (by rw [fingerPart_eq])) (extend Subtype.val f 1)).1
  rw [sideSigned_crossingFinger hW hκ' hs rfl rfl] at hfin
  obtain ⟨T, hT⟩ := hfin
  obtain ⟨hl', ht'⟩ := W.sideLow_mem_middle (s := s) ⟨hκ0, hκ.2⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun a _ => ?_).trans
      (SlotPair.sum_finger hl' ht' hne (a₀ := _) (b₀ := _) (by
        simpa only [armPart, capPart, if_pos hlt, if_neg (not_lt.2 hlt.le)] using hT)).2
    simp only [armPart, capPart, if_pos hlt, if_neg (not_lt.2 hlt.le)]
  · refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_).trans
      (SlotPair.sum_finger hl' ht' hne (a₀ := _) (b₀ := _) (by
        simpa only [armPart, capPart, if_pos hlt, if_neg (not_lt.2 hlt.le)] using hT)).2
    simp only [armPart, capPart, if_pos hlt, if_neg (not_lt.2 hlt.le)]

end CutWindow

end Canon.Skein.Splitting

end
