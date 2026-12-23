/-
The pushes act freely beside the first twist, and as on the closed surface beside turned pushes.
-/
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.GroupTheory.SurfaceGroupPairs
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Pair.PushLift

/-!
# Separation of the pushes

A lift of a push fixes the rim and, the rim filled, is the conjugation by the loop of the push.
So a push times a power of the first twist that goes to `1` is trivial.  If the product of a push,
a turned push and such a power goes to `1`, the loop of the second push is trivial on the closed
surface; exchanging the two factors, so is that of the first.

## Main results

* `Surface.Wajnryb.TwistMarking.eq_one_of_push`
* `Surface.Wajnryb.TwistMarking.closeHom_eq_one_of_push`
-/

open Canon.CharacterVariety.HandlebodyDensity
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace Surface.Wajnryb

/-- Only the identity commutes with the loops of two rims. -/
theorem eq_one_of_commute_rims {g i j : ℕ} (hg : 2 ≤ g) (hi : i < g) (hj : j < g) (hij : i ≠ j)
    {c : SurfaceGroup g} (hci : Commute c ((universalTuple g).x i))
    (hcj : Commute c ((universalTuple g).x j)) : c = 1 := by
  obtain ⟨a, ha : _ = c⟩ := mem_zpowers_of_commute_rim hg hi hci
  obtain ⟨b, hb : _ = c⟩ := mem_zpowers_of_commute_rim hg hj hcj
  obtain ⟨χ, hχ⟩ := exists_loopCharacter hi
  have e := congrArg χ (ha.trans hb.symm)
  rw [map_zpow, map_zpow, hχ i hi, hχ j hj, if_pos rfl, if_neg hij.symm, one_zpow] at e
  have ha0 : a = 0 := by simpa using congrArg Multiplicative.toAdd e
  simp only at ha
  rw [← ha, ha0, zpow_zero]

variable {h : ℕ}

/-- The loop round the point is not trivial. -/
theorem puncturedRelator_ne_one (hh : 2 ≤ h) : puncturedRelator h ≠ 1 := fun hR => by
  obtain ⟨ξ, hξ, -, e⟩ := exists_separatingMap hh
  obtain ⟨χ, hker, h0, h1⟩ := exists_arcCharacter hh
  rw [hR, hξ.map_one, zero_add] at e
  have e' := Finsupp.single_left_injective (one_ne_zero (α := ℤ)) e
  have hm : (puncturedTuple h).y 0 * (puncturedTuple h).s 1 * ((puncturedTuple h).x 0)⁻¹ ∈
      (closeHom h).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, e', mul_inv_cancel]
  have := MonoidHom.mem_ker.1 (hker hm)
  rw [map_mul, h1, map_inv, h0, inv_one, mul_one] at this
  simp at this

/-- What commutes with a conjugate of the loop round the point is trivial on the closed
surface. -/
theorem closeHom_eq_one_of_commute (hh : 2 ≤ h) {c d : PuncturedGroup h}
    (hd : Commute d (c * (puncturedRelator h)⁻¹ * c⁻¹)) : closeHom h d = 1 := by
  have : IsMulTorsionFree (SurfaceGroup h) :=
    Canon.isMulTorsionFree_of_residuallyFree fun w hw =>
      Canon.SurfaceWord.exists_hom_freeGroup_orientableWord h hw
  obtain ⟨p, ⟨a, ha⟩, ⟨m, hm⟩⟩ := Canon.inCyclic_of_commute_of_isFreeGroup hd
  simp only at ha hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zpow_zero, eq_comm, conj_eq_one_iff, inv_eq_one] at hm
    exact puncturedRelator_ne_one hh hm
  have hp : closeHom h p ^ m = 1 := by
    rw [← map_zpow, hm, map_mul, map_mul, map_inv, map_inv, closeHom_puncturedRelator, inv_one,
      mul_one, mul_inv_cancel]
  rw [← ha, map_zpow, (IsMulTorsionFree.zpow_eq_one_iff_left hm0).1 hp, one_zpow]

namespace TwistMarking

variable {G M : Type*} [Group G] [Group M] {x : ℕ → G} {φ : G →* M}
  (Mk : TwistMarking (h + 1) x φ)

/-- A lift of a push acts on the closed surface as the loop of the push. -/
theorem pushed_snd {p : (G × CutTriple h) × PuncturedGroup h} (hp : p ∈ Mk.pushed) :
    p.1.2.2.2 = MulAut.conj (closeHom h p.2) := by
  obtain ⟨⟨hs, -⟩, -, h3⟩ := hp
  refine MulEquiv.ext fun y => ?_
  obtain ⟨z, rfl⟩ := collapseHom_surjective y
  rw [hs.1.2, MulAut.conj_apply]
  show closeHom h (fillHom h (p.1.2.2.1 z)) = closeHom h p.2 * closeHom h (fillHom h z) * _
  rw [h3, map_mul, map_mul, map_inv]

/-- The twist along the first curve, to any power, lifts fixing the cut surface. -/
theorem exists_rim_lift (k : ℤ) : ∃ t : CutTriple h, (x 1 ^ k, t) ∈ Mk.lifts ∧ t.2.1 = 1 ∧
    t.2.2 = 1 ∧ (∀ j, t.1 ((universalTuple (h + 1)).x j) = (universalTuple (h + 1)).x j) ∧
      t.1 ((universalTuple (h + 1)).s 0) =
        (universalTuple (h + 1)).s 0 * (universalTuple (h + 1)).x 0 ^ k := by
  set U := universalTuple (h + 1)
  have hv : (Circle.rim 0).Valid (h + 1) := Nat.succ_pos h
  refine ⟨rimTriple h ^ k, ?_, ?_⟩
  · simpa [Prod.pow_def] using zpow_mem Mk.rimTriple_mem_lifts.1 k
  have e := fun j => surfaceAut_apply hv 1 j
  set A := (rimTriple h).1
  have hx : ∀ j, A (U.x j) = U.x j := fun j => by
    show Circle.surfaceAut hv 1 _ = _
    rw [(e j).1]; rfl
  have hs : A (U.s 0) = U.s 0 * U.x 0 := by
    show Circle.surfaceAut hv 1 _ = _
    rw [(e 0).2]; simp [Circle.act, Circle.center, U]
  refine ⟨by simp [rimTriple], by simp [rimTriple], ?_⟩
  rw [Prod.pow_fst]
  induction k with
  | zero => simp
  | succ n ih =>
    refine ⟨fun j => ?_, ?_⟩
    · rw [zpow_add_one, MulAut.mul_apply, hx, ih.1]
    · rw [zpow_add_one, MulAut.mul_apply, hs, map_mul, ih.1, ih.2, mul_assoc, zpow_add_one]
  | pred n ih =>
    refine ⟨fun j => ?_, ?_⟩
    · rw [zpow_sub_one, MulAut.mul_apply, MulAut.inv_def,
        show A.symm (U.x j) = U.x j from (MulEquiv.symm_apply_eq _).2 (hx j).symm, ih.1]
    · rw [zpow_sub_one, MulAut.mul_apply, MulAut.inv_def,
        show A.symm (U.s 0) = U.s 0 * (U.x 0)⁻¹ from (MulEquiv.symm_apply_eq _).2 (by
          rw [map_mul, hs, map_inv, hx, mul_inv_cancel_right]),
        map_mul, map_inv, ih.1, ih.2, mul_assoc, zpow_sub_one]

variable {b : PuncturedGroup h →* G} (hb : (puncturedTuple h).map b = pushTuple x h)
include Mk hb

/-- The lift of a push, with its word. -/
theorem exists_word_lift (hh : 2 ≤ h) (v : PuncturedGroup h) :
    ∃ t : CutTriple h, ((b v, t), v) ∈ Mk.pushed := by
  obtain ⟨L, hL, hLb, -⟩ := Mk.exists_pushLift hh
  refine ⟨(L v).2, ?_⟩
  rw [show b v = (L v).1 from DFunLike.congr_fun (puncturedHom_ext (hb.trans hLb.symm)) v]
  exact hL v

/-- **The pushes act freely with the first twist.** -/
theorem eq_one_of_push (hh : 2 ≤ h) {v : PuncturedGroup h} {k : ℤ}
    (h1 : φ (b v * x 1 ^ k) = 1) : v = 1 ∧ k = 0 := by
  obtain ⟨t, hp⟩ := Mk.exists_word_lift hb hh v
  obtain ⟨s, hs, hs1, -, -⟩ := Mk.exists_rim_lift k
  obtain ⟨e, n, hen, -⟩ := Mk.exists_eq_conjTriple (by omega) (mul_mem hp.1 hs) h1
  set q := e * rimLoop h ^ n with hq
  have hact : ∀ z, t.2.1 z = q * z * q⁻¹ := fun z => by
    have this : (t.2.1 * s.2.1) z = MulAut.conj q z := DFunLike.congr_fun hen z
    simpa [hs1] using this
  -- the conjugating element is a power of the rim
  have hqr : Commute q (rimLoop h) :=
    mul_inv_eq_iff_eq_mul.1 ((hact (rimLoop h)).symm.trans hp.2.1)
  obtain ⟨a, ha⟩ := mem_zpowers_of_commute_rim (g := h + 1) (k := 0) (by omega) (by omega)
    (c := cutHom h q) (by simpa using hqr.map (cutHom h))
  have hqa : q = rimLoop h ^ a := cutHom_injective (by rw [map_zpow, cutHom_rimLoop]; exact ha.symm)
  have hv : v = 1 := by
    have hcent : ∀ w, Commute v w := fun w => by
      have e1 := hp.2.2 (cutTail h w)
      simp only [hact, hqa, map_mul, map_inv, map_zpow, fillHom_rimLoop, one_zpow, inv_one,
        one_mul, mul_one, fillHom_cutTail] at e1
      exact mul_inv_eq_iff_eq_mul.1 e1.symm
    have hx : ∀ j, j < h → Commute (cutHom h (cutTail h v)) ((universalTuple (h + 1)).x (j + 1)) :=
      fun j hj => by
        rw [← (cutHom_cutTail_tuple hj).1]
        exact ((hcent _).map (cutTail h)).map (cutHom h)
    have hinj : Function.Injective (cutTail h) := Function.LeftInverse.injective fillHom_cutTail
    apply hinj
    apply cutHom_injective
    rw [map_one, map_one]
    exact eq_one_of_commute_rims (g := h + 1) (i := 1) (j := 2) (by omega) (by omega) (by omega)
      (by omega) (hx 0 (by omega)) (hx 1 (by omega))
  refine ⟨hv, ?_⟩
  subst hv
  rw [map_one, one_mul] at h1
  obtain ⟨r, hr, -, -, hrx, hrs⟩ := Mk.exists_rim_lift k
  obtain ⟨c, hc⟩ := Mk.exists_eq_conj hr h1
  have hc1 : c = 1 := eq_one_of_commute_rims (g := h + 1) (i := 0) (j := 1) (by omega)
    (by omega) (by omega) (by omega)
    (mul_inv_eq_iff_eq_mul.1 (by simpa [hc] using hrx 0))
    (mul_inv_eq_iff_eq_mul.1 (by simpa [hc] using hrx 1))
  rw [hc, hc1, map_one, MulAut.one_apply, left_eq_mul] at hrs
  exact zpow_rim_eq_one hrs

omit hb in
/-- The turn and its inverse carry the rim, filled, to a conjugate of the inverse of the loop
round the point, and are trivial on the closed surface. -/
theorem exists_turn_lifts (hh : 1 ≤ h) :
    ∃ T : CutTriple h, (flipWord x, T) ∈ Mk.lifts ∧ T.2.2 = 1 ∧
      (∃ c, fillHom h (T.2.1 (rimLoop h)) = c * (puncturedRelator h)⁻¹ * c⁻¹) ∧
      ∃ c, fillHom h (T.2.1⁻¹ (rimLoop h)) = c * (puncturedRelator h)⁻¹ * c⁻¹ := by
  obtain ⟨T, hT, h1, h2, ha, hp, -⟩ := exists_turnTriple (h := h) hh
  obtain ⟨m, hm⟩ := Mk.twist 1 (show 0 < h + 1 by omega) (by omega)
  obtain ⟨m', hm'⟩ := Mk.twist 2 (show 0 < h + 1 by omega) (by omega)
  refine ⟨T, Mk.mem_lifts hT ?_, h2, ⟨fillHom h (cutTail h ((puncturedTuple h).s 0))⁻¹, ?_⟩, ?_⟩
  · rw [h1]
    refine ⟨mul_mem (mul_mem (mul_mem m' m) m) m', ?_⟩
    rw [flipWord, map_mul, map_mul, map_mul, ← hm, ← hm', ← map_mul, ← map_mul, ← map_mul]
    rfl
  · rw [ha]
    simp only [map_mul, map_inv, fillHom_partnerLoop, inv_inv]
  · set S := partnerLoop h * cutTail h ((puncturedTuple h).s 0)
    refine ⟨fillHom h (T.2.1⁻¹ S)⁻¹, ?_⟩
    have e : T.2.1⁻¹ (rimLoop h) = (T.2.1⁻¹ S)⁻¹ * (partnerLoop h)⁻¹ * T.2.1⁻¹ S := by
      apply T.2.1.injective
      rw [MulAut.apply_inv_self, map_mul, map_mul, map_inv, map_inv, MulAut.apply_inv_self, hp]
      group
    rw [e]
    simp only [map_mul, map_inv, fillHom_partnerLoop, inv_inv]

/-- If a push times a push moved by `w` and a power of the first twist goes to `1`, and `w` moves
the rim, filled, to the loop round the point, then the second push is trivial on the closed
surface. -/
theorem closeHom_snd_eq_one (hh : 2 ≤ h) {w : G} {T : CutTriple h} (hT : (w, T) ∈ Mk.lifts)
    (hT2 : T.2.2 = 1)
    (hA : ∃ c, fillHom h (T.2.1 (rimLoop h)) = c * (puncturedRelator h)⁻¹ * c⁻¹)
    {v v' : PuncturedGroup h} {k : ℤ} (h1 : φ (b v * (w * b v' * w⁻¹) * x 1 ^ k) = 1) :
    closeHom h v' = 1 := by
  obtain ⟨t, hp⟩ := Mk.exists_word_lift hb hh v
  obtain ⟨t', hp'⟩ := Mk.exists_word_lift hb hh v'
  obtain ⟨s, hs, hs1, hs2, -⟩ := Mk.exists_rim_lift k
  obtain ⟨e, n, hen, hen'⟩ := Mk.exists_eq_conjTriple (by omega)
    (mul_mem (mul_mem hp.1 (mul_mem (mul_mem hT hp'.1) (inv_mem hT))) hs) h1
  set A := T.2.1 (rimLoop h)
  have hfix : T.2.1 (t'.2.1 (T.2.1.symm A)) = A := by
    rw [show T.2.1.symm A = rimLoop h from T.2.1.symm_apply_apply _, hp'.2.1]
  have hact : t.2.1 A = e * rimLoop h ^ n * A * (e * rimLoop h ^ n)⁻¹ := by
    have this : (t.2.1 * (T.2.1 * t'.2.1 * T.2.1⁻¹) * s.2.1) A =
        MulAut.conj (e * rimLoop h ^ n) A := DFunLike.congr_fun hen A
    simpa [hs1, MulAut.inv_def, hfix, -map_mul, -map_zpow] using this
  have e1 := hp.2.2 A
  rw [hact] at e1
  simp only [map_mul, map_inv, map_zpow, fillHom_rimLoop, one_zpow, mul_one] at e1
  obtain ⟨c, hc⟩ := hA
  have hd : Commute (v⁻¹ * fillHom h e) (c * (puncturedRelator h)⁻¹ * c⁻¹) := by
    rw [← hc]
    calc v⁻¹ * fillHom h e * fillHom h A
        = v⁻¹ * (fillHom h e * fillHom h A * (fillHom h e)⁻¹) * fillHom h e := by group
      _ = fillHom h A * (v⁻¹ * fillHom h e) := by rw [e1]; group
  have hve : closeHom h v = collapseHom h e := by
    have := closeHom_eq_one_of_commute hh hd
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  have h3 : MulAut.conj (closeHom h v) * MulAut.conj (closeHom h v') =
      MulAut.conj (collapseHom h e) := by
    rw [← hen']
    have p1 : t.2.2 = MulAut.conj (closeHom h v) := Mk.pushed_snd hp
    have p2 : t'.2.2 = MulAut.conj (closeHom h v') := Mk.pushed_snd hp'
    show _ = t.2.2 * (T.2.2 * t'.2.2 * T.2.2⁻¹) * s.2.2
    simp [p1, p2, hT2, hs2]
  rw [hve, mul_eq_left] at h3
  refine eq_one_of_commute_rims hh (i := 0) (j := 1) (by omega) (by omega) (by omega) ?_ ?_ <;>
    exact mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun h3 _)

/-- **The pushes beside turned pushes act as on the closed surface.** -/
theorem closeHom_eq_one_of_push (hh : 2 ≤ h) {v v' : PuncturedGroup h} {k : ℤ}
    (hx1 : Commute (flipWord x) (x 1)) (hxb : ∀ u, Commute (x 1) (b u))
    (h1 : φ (b v * (flipWord x * b v' * (flipWord x)⁻¹) * x 1 ^ k) = 1) :
    closeHom h v = 1 := by
  obtain ⟨T, hT, hT2, -, hA⟩ := Mk.exists_turn_lifts (by omega)
  refine Mk.closeHom_snd_eq_one hb hh (w := (flipWord x)⁻¹) (T := T⁻¹) (inv_mem hT)
    (show T.2.2⁻¹ = 1 by rw [hT2, inv_one]) hA
    (v := v') (v' := v) (k := k) ?_
  set f := flipWord x
  show φ (b v' * (f⁻¹ * b v * f⁻¹⁻¹) * x 1 ^ k) = 1
  have c1 : Commute f⁻¹ (x 1 ^ k) := (hx1.inv_left).zpow_right k
  have c2 : Commute (b v') (x 1 ^ k) := (hxb v').symm.zpow_right k
  have e : b v' * (f⁻¹ * b v * f⁻¹⁻¹) * x 1 ^ k =
      b v' * f⁻¹ * (b v * (f * b v' * f⁻¹) * x 1 ^ k) * (b v' * f⁻¹)⁻¹ := by
    symm
    calc _ = b v' * f⁻¹ * b v * f * b v' * (f⁻¹ * x 1 ^ k) * f * (b v')⁻¹ := by group
      _ = b v' * f⁻¹ * b v * f * (b v' * x 1 ^ k) * (b v')⁻¹ := by rw [c1.eq]; group
      _ = _ := by rw [c2.eq]; group
  rw [e, map_mul, map_mul, h1, mul_one, ← map_mul, mul_inv_cancel, map_one]

end TwistMarking

end Surface.Wajnryb
