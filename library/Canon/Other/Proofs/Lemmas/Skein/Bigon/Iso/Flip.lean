import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.Restate
import Canon.Other.Proofs.Lemmas.Skein.Bigon.HalfTurn
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndRemoval

/-!
# Trading an end on the right edge for the four arcs

An arc stacked on a tangle of the bigon has its right end just above the top right end of the
tangle. The rule exchanging their two signs costs a tangle with one end fewer on the right edge,
and the relations of the four arcs solve these equations for the tangle itself. So the tangle is a
polynomial in the four arcs as soon as all tangles with fewer ends on the right edge are.

## Main results

* `Canon.Skein.BigonSkeinAlgebra.mk_mem_range_of_fewer`
* `Canon.Skein.BigonSkeinAlgebra.surjective_fromEntries_of_base`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

namespace BigonSkeinAlgebra

open Bigon StatedSkeinAlgebra
open CoordinateSL2 (Rel)

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- A single arc at its two ends: its sign and the first strip coordinate. -/
lemma stripInv_parallelTangle_one (ν μ : Fin 1 → ℤˣ) (b : Bool) :
    (stripInv ((parallelTangle ν μ).endPoint ((0 : Fin 1), b)).proj.1).1 = endTime b := by
  have hy := sq_arcPos_lt 1 0
  show (stripInv (chord (arcPos 1 0) hy (endTime b))).1 = _
  have hw := halfWidth_pos hy
  simp only [stripInv, chord, val_chordPoint hy (Bigon.endTime_mem b), chordCoord,
    planePoint_zero, planePoint_one]
  rw [show √(1 - arcPos 1 0 ^ 2) = halfWidth (arcPos 1 0) from rfl,
    mul_div_cancel_right₀ _ hw.ne']
  ring

/-- The ends on the edge of a right boundary point are those at the right side of the strip. -/
lemma endsOn_right (T : Tangle bigon.punctured) {x : bigon.punctured}
    (hx : (stripInv x).1 = 1) :
    T.endsOn x = Nat.card {p : T.End // (stripInv (T.endPoint p).proj.1).1 = 1} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun h => (stripInv_eq_of_sameBoundaryEdge h).symm.trans hx, sameBoundaryEdge_of_right hx⟩)

/-- The relations of the four arcs solve the two exchange equations. -/
lemma mem_range_of_flip {x y : BigonSkeinAlgebra u}
    (h : ∀ μ : ℤˣ, arc u μ (-1) * x - ((u ^ 4 : Rˣ) : R) • (arc u μ 1 * y) ∈
      (fromEntries u).range) :
    x ∈ (fromEntries u).range ∧ y ∈ (fromEntries u).range := by
  have harc : ∀ ν μ, arc u ν μ ∈ (fromEntries u).range := fun ν μ =>
    ⟨_, fromEntries_standardEntry ν μ⟩
  set q : Rˣ := u ^ 4
  have ca := arc_rel (u := u) Rel.c_a
  have db := arc_rel (u := u) Rel.d_b
  have cb := arc_rel (u := u) Rel.c_b
  have ad := arc_rel (u := u) Rel.a_d
  have da := arc_rel (u := u) Rel.d_a
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := q.mul_inv
  have hq4 : ((u ^ 4 : Rˣ) : R) = (q : R) := rfl
  have hq4' : (((u ^ 4)⁻¹ : Rˣ) : R) = (↑q⁻¹ : R) := rfl
  have key : ∀ z, (q : R) • z ∈ (fromEntries u).range → z ∈ (fromEntries u).range := fun z hz => by
    simpa [smul_smul] using Subalgebra.smul_mem _ hz (↑q⁻¹ : R)
  refine ⟨key _ ?_, key _ ?_⟩
  · have hm := sub_mem (mul_mem (harc (-1) 1) (h 1))
      (Subalgebra.smul_mem _ (mul_mem (harc 1 1) (h (-1))) (q : R))
    convert neg_mem hm using 1
    simp only [mul_sub, ← mul_assoc, mul_smul_comm, hq4, hq4', ca, cb, ad, add_mul, one_mul,
      smul_mul_assoc, smul_sub, smul_add, smul_smul, hq, one_smul]
    match_scalars <;> ring
  · have hm := sub_mem (mul_mem (harc (-1) (-1)) (h 1))
      (Subalgebra.smul_mem _ (mul_mem (harc 1 (-1)) (h (-1))) (q : R))
    convert neg_mem hm using 1
    simp only [mul_sub, ← mul_assoc, mul_smul_comm, hq4, db, da, add_mul, one_mul, smul_mul_assoc,
      smul_sub, smul_add, smul_smul]
    match_scalars <;> ring

/-- An arc stacked above the top end on the right edge: the exchange of the two signs costs a
tangle with fewer ends on that edge. -/
theorem exists_mk_flip (α : StatedTangle bigon.punctured) {x : bigon.punctured}
    (hx : (stripInv x).1 = 1) {q : α.End} (hq : (stripInv (α.endPoint q).proj.1).1 = 1)
    (htop : ∀ r, (stripInv (α.endPoint r).proj.1).1 = 1 →
      (α.endPoint r).height ≤ (α.endPoint q).height) (μ : ℤˣ) :
    ∃ β : StatedTangle bigon.punctured, β.endsOn x < α.endsOn x ∧
      arc u μ (-1) * mk bigon.puncturedOrientation u ⟨α.toTangle, update α.state q 1⟩ -
          ((u ^ 4 : Rˣ) : R) •
            (arc u μ 1 * mk bigon.puncturedOrientation u ⟨α.toTangle, update α.state q (-1)⟩) =
        (↑u⁻¹ : R) • mk bigon.puncturedOrientation u β := by
  set P : ℤˣ → StatedTangle bigon.punctured := fun s =>
    parallelTangle (fun _ : Fin 1 => μ) fun _ => s with hP
  set p : (P (-1)).End := ((0 : Fin 1), true) with hp
  have hpr : (stripInv ((P (-1)).endPoint p).proj.1).1 = 1 :=
    stripInv_parallelTangle_one _ _ true
  have honly : ∀ r, SameBoundaryEdge (α.endPoint q).proj.1 ((P (-1)).endPoint r).proj.1 →
      r = p := by
    rintro ⟨i, b⟩ h
    have hb := (stripInv_eq_of_sameBoundaryEdge h).symm.trans hq
    have hi : i = (0 : Fin 1) := Fin.fin_one_eq_zero i
    subst hi
    cases b
    · exact absurd ((stripInv_parallelTangle_one _ _ false).symm.trans hb) (by norm_num [endTime])
    · rfl
  obtain ⟨β, hβ, hmk⟩ := StatedTangle.exists_mk_swap_stack bigon.puncturedOrientation u (P (-1))
    ⟨α.toTangle, update α.state q 1⟩ (p := p) (q := q) (sameBoundaryEdge_of_right hq hpr) honly
    (fun r h => htop r ((stripInv_eq_of_sameBoundaryEdge h).symm.trans hq)) rfl
    (update_self ..)
  refine ⟨β, ?_, ?_⟩
  · rw [endsOn_right α.toTangle hx, endsOn_right β.toTangle hx]
    have h := hβ
    rwa [endsOn_right _ hq, endsOn_right _ hq] at h
  · have hP1 : (⟨(P (-1)).toTangle, update (P (-1)).state p 1⟩ : StatedTangle bigon.punctured) =
        P 1 := by
      refine congrArg (StatedTangle.mk (P (-1)).toTangle) (funext ?_)
      rintro ⟨i, b⟩
      have hi : i = (0 : Fin 1) := Fin.fin_one_eq_zero i
      subst hi
      cases b
      · exact update_of_ne (fun e => Bool.noConfusion (congrArg Prod.snd e)) _ _
      · exact update_self ..
    rw [update_idem, hP1] at hmk
    rw [show arc u μ (-1) = mk bigon.puncturedOrientation u (P (-1)) from rfl,
      show arc u μ 1 = mk bigon.puncturedOrientation u (P 1) from rfl, mk_mul_mk, mk_mul_mk,
      Units.val_pow_eq_pow_val, hmk, add_sub_cancel_left]

/-- A tangle with an end on the right edge is a polynomial in the arcs if all tangles with fewer
ends there are. -/
theorem mk_mem_range_of_fewer (α : StatedTangle bigon.punctured) {x : bigon.punctured}
    (hx : (stripInv x).1 = 1) (hr : α.endsOn x ≠ 0)
    (ih : ∀ β : StatedTangle bigon.punctured, β.endsOn x < α.endsOn x →
      mk bigon.puncturedOrientation u β ∈ (fromEntries u).range) :
    mk bigon.puncturedOrientation u α ∈ (fromEntries u).range := by
  classical
  rw [endsOn_right α.toTangle hx] at hr
  obtain ⟨⟨⟨q₀, hq₀⟩⟩, -⟩ := Nat.card_ne_zero.1 hr
  obtain ⟨q, hq, htop⟩ := Finset.exists_max_image
    ({r | (stripInv (α.endPoint r).proj.1).1 = 1} : Finset α.End)
    (fun r => (α.endPoint r).height) ⟨q₀, by simp [hq₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq htop
  obtain ⟨h₁, h₂⟩ := mem_range_of_flip (u := u)
    (x := mk bigon.puncturedOrientation u ⟨α.toTangle, update α.state q 1⟩)
    (y := mk bigon.puncturedOrientation u ⟨α.toTangle, update α.state q (-1)⟩) fun μ => by
      obtain ⟨β, hβ, e⟩ := exists_mk_flip (u := u) α hx hq htop μ
      rw [e]
      exact Subalgebra.smul_mem _ (ih β hβ) _
  rw [show α = ⟨α.toTangle, update α.state q (α.state q)⟩ by rw [update_eq_self]]
  rcases Int.units_eq_one_or (α.state q) with e | e <;> rw [e]
  exacts [h₁, h₂]

/-- If the tangles without ends on the right edge are polynomials in the arcs, all elements
are. -/
theorem surjective_fromEntries_of_base {x : bigon.punctured} (hx : (stripInv x).1 = 1)
    (h₀ : ∀ α : StatedTangle bigon.punctured, α.endsOn x = 0 →
      mk bigon.puncturedOrientation u α ∈ (fromEntries u).range) :
    Surjective (fromEntries u) := by
  have hmk : ∀ α, mk bigon.puncturedOrientation u α ∈ (fromEntries u).range := fun α => by
    induction hn : α.endsOn x using Nat.strong_induction_on generalizing α with
    | _ n ih =>
      by_cases h : α.endsOn x = 0
      · exact h₀ α h
      · exact mk_mem_range_of_fewer α hx h fun β hβ => ih _ (hn ▸ hβ) β rfl
  intro z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction z using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, (map_zero (fromEntries u)).trans (map_zero _).symm⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    refine ⟨a' + b', ?_⟩
    rw [map_add, ha, hb]
    exact (map_add _ _ _).symm
  | single γ r =>
    induction γ using Quotient.inductionOn with
    | h γ =>
      obtain ⟨a, ha⟩ := hmk γ
      refine ⟨r • a, ?_⟩
      have e : MonoidAlgebra.single (TangleClass.mk γ) r = r • freeClass R γ := by simp [freeClass]
      change _ = Ideal.Quotient.mk _ (MonoidAlgebra.single (TangleClass.mk γ) r)
      rw [e, map_smul]
      exact congrArg (r • ·) ha

end BigonSkeinAlgebra

end Canon.Skein

end
