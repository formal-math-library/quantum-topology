import Canon.Other.Proofs.Lemmas.QuantumInvariant.AdInvariant.Slices
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Trace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BottomTangle.Evaluation

/-!
# The universal invariant of a bottom tangle is invariant under the adjoint action

Along the slices of a diagram the beads on the pieces below a line, placed in legs of a tensor
power, are fixed by the action of the bottom and of the line, unless a piece has closed up. The
pieces of a bottom tangle are its components, so its universal invariant is fixed by the adjoint
action on all the factors.

## Main definitions

* `Canon.LegActions.adjointPowerAct`: the adjoint action on a tensor power.
* `Canon.BeadCalculus.IsFixedState`: the property carried along the slices.

## Main statements

* `Canon.adjointPowerAct_universalInvariant`: the invariance of the universal invariant.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra WithConv Canon.LegMerge Function

namespace Canon

attribute [-simp] PiTensorProduct.singleAlgHom_apply

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {N : ℕ}

namespace LegActions

/-- The adjoint action on a tensor power, the factors in their order. -/
def adjointPowerAct (n : ℕ) : WithConv (H →ₗ[k] Module.End k (⨂[k] _ : Fin n, H)) :=
  ((List.finRange n).map fun i ↦ convAct (sideAct (i, true)) * convAct (sideAct (i, false))).prod

/-- A tensor power placed in legs, carried back by the counit on the other legs. -/
theorem exists_retraction {n : ℕ} (σ : Fin n ↪ Fin N) :
    ∃ ρ : (⨂[k] _ : Fin N, H) →ₗ[k] ⨂[k] _ : Fin n, H, ∀ z, ρ (placeLegs σ z) = z := by
  classical
  let α : Fin N → H →ₐ[k] ⨂[k] _ : Fin n, H := fun l ↦
    if h : ∃ i, σ i = l then inLeg h.choose
    else (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H)
  have hα : ∀ i j, i ≠ j → ∀ x y, Commute (α i x) (α j y) := fun i j hij x y ↦ by
    simp only [α]
    split_ifs with hi hj hj
    · exact commute_inLeg (fun e ↦ hij (by rw [← hi.choose_spec, ← hj.choose_spec, e])) x y
    · exact Algebra.commute_algebraMap_right (Bialgebra.counitAlgHom k H y) _
    · exact Algebra.commute_algebraMap_left (Bialgebra.counitAlgHom k H x) _
    · exact Algebra.commute_algebraMap_left (Bialgebra.counitAlgHom k H x) _
  refine ⟨(tensorPowerLift α hα).toLinearMap, AlgHom.congr_fun
    (φ₁ := (tensorPowerLift α hα).comp (placeLegs σ)) (φ₂ := AlgHom.id k _)
    (PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_)⟩
  have h : ∃ i', σ i' = σ i := ⟨i, rfl⟩
  simp [placeLegs, α]

/-- Placing legs carries the actions on legs to those on their places. -/
theorem intertwines_placeLegs {n : ℕ} (σ : Fin n ↪ Fin N) (e : Fin n × Bool) :
    Intertwines (placeLegs σ).toLinearMap (convAct (sideAct (k := k) (H := H) e))
      (convAct (sideAct (Prod.map σ id e))) := fun y z ↦ by
  obtain ⟨i, b⟩ := e
  cases b <;> simp [sideAct_true, sideAct_false, placeLegs]

end LegActions

namespace BeadCalculus

open SlicedTangle SlicedTangle.StrandTrace LegActions

/-- The ends of pieces in their legs. -/
abbrev legEnds {m : ℕ} (π : Fin m ↪ Fin N) (L : List (Fin m × Bool)) : List (Fin N × Bool) :=
  L.map (Prod.map π _root_.id)

theorem map_ne {m : ℕ} {π : Fin m ↪ Fin N} {e e' : Fin m × Bool} (h : e ≠ e') :
    Prod.map π _root_.id e ≠ Prod.map π _root_.id e' :=
  (π.injective.prodMap injective_id).ne h

universe u

variable {κ : Type u} {s : List (TangleEnd κ)}

/-- The ends on the bottom and on the line are distinct, and unless some piece has no end there the
beads, placed in legs, are fixed by their action. -/
def IsFixedState (N : ℕ) {t : List (TangleEnd κ)} (p : StrandTrace s t) (x : Words k H p) :
    Prop :=
  (lineEnds p ++ lineBottom p).Nodup ∧
    ((∃ i, ∀ b, (i, b) ∉ lineEnds p ++ lineBottom p) ∨
      ∃ π : Fin p.numPieces ↪ Fin N,
        IsLineFixed (legEnds π (lineBottom p)) (legEnds π (lineEnds p)) (placeWords k H π x))

theorem IsFixedState.recount {t : List (TangleEnd κ)} {p q : StrandTrace s t} (e : p = q)
    {x : Words k H p} (h : IsFixedState N p x) :
    IsFixedState N q (BeadCalculus.recount k (congrArg StrandTrace.numPieces e) x) := by
  subst e
  simpa [BeadCalculus.recount] using h

/-- A bead on a piece in its leg. -/
theorem placeWords_putBead_inLeg {m : ℕ} (π : Fin m ↪ Fin N) (i : Fin m) (up : Bool)
    (b : TensorAlgebra k H) (x : ⨂[k] _ : Fin m, TensorAlgebra k H) :
    placeWords k H π (BeadCalculus.putBead k i up b x) =
      if up then inLeg (π i) (letters b) * placeWords k H π x
      else placeWords k H π x * inLeg (π i) (letters b) := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]; cases up <;> simp [mul_add, add_mul]
  | smul_tprod r f =>
    simp only [map_smul]
    rw [BeadCalculus.putBead_tprod, placeWords_tprod, placeWords_tprod,
      PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
    cases up <;>
      simp only [Bool.false_eq_true, if_false, if_true, mul_smul_comm, smul_mul_assoc,
        PiTensorProduct.tprod_mul_tprod] <;>
    · refine congrArg _ (congrArg _ (funext fun j ↦ ?_))
      by_cases hj : ∃ i', π i' = j
      · obtain ⟨i', rfl⟩ := hj
        rcases eq_or_ne i' i with rfl | hi
        · simp [π.injective.extend_apply]
        · simp [π.injective.extend_apply, hi, π.injective.ne hi]
      · rw [extend_apply' _ _ _ hj]
        simp [show j ≠ π i from fun h ↦ hj ⟨i, h.symm⟩, extend_apply' _ _ _ hj]

/-- The legs of an element fixed by the antipode on both legs, at two ends. -/
theorem placeWords_putLegs_lift {m : ℕ} (π : Fin m ↪ Fin N) (i j : Fin m) (upi upj : Bool)
    (h : (π i, upi) ≠ (π j, upj)) {Z : H ⊗[k] H}
    (hZ : TensorProduct.map (antipode k) (antipode k) Z = Z)
    (x : ⨂[k] _ : Fin m, TensorAlgebra k H) :
    placeWords k H π (BeadCalculus.putLegs k (legBead k) i j upi upj Z x) =
      Algebra.TensorProduct.lift (lineSideAct (π i, upi)) (lineSideAct (π j, upj))
        (commute_lineSideAct h) Z (placeWords k H π x) := by
  conv_lhs => rw [← hZ]
  clear hZ
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul, putLegs_tmul, placeWords_putBead_inLeg,
      placeWords_putBead_inLeg, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply]
    cases upi <;> cases upj <;>
      simp [legBead, lineSideAct_true, lineSideAct_false]

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)

/-- The element at a crossing, read from the left end, exchanges the coproduct with its flip. -/
theorem crossingElement_mul_comul (o : Bool) (y : H) :
    (if o then tensorFlip k (crossingElement hv o) else crossingElement hv o) *
        tensorFlip k (comul y) =
      comul y * if o then tensorFlip k (crossingElement hv o) else crossingElement hv o := by
  have hR := hv.isUniversalRMatrix
  cases o
  · obtain ⟨u, hu⟩ := hR.isUnit
    have e : crossingElement hv false = ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) :=
      Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← hu, Units.mul_inv])
    rw [if_neg Bool.false_ne_true, e, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hu, ← hR.flip_comul_mul,
      ← hu, mul_assoc, Units.mul_inv, mul_one]
  · have h := congrArg (tensorFlip k) (hR.flip_comul_mul y)
    simp only [map_mul] at h
    rw [if_pos rfl]
    refine h.symm.trans (congrArg (· * _) ?_)
    exact TensorProduct.comm_comm _ _ _ _

theorem lineBottom_addCrossing (l r : List (TangleEnd κ)) (a b : TangleEnd κ)
    (p : StrandTrace s (l ++ ([a, b] ++ r))) :
    (lineBottom (p.addCrossing l r a b) : List (Fin p.numPieces × Bool)) = lineBottom p := rfl

/-- A crossing keeps fixed states. -/
theorem IsFixedState.addCrossing (l r : List (TangleEnd κ)) (a b : TangleEnd κ) (o : Bool)
    {p : StrandTrace s (l ++ ([a, b] ++ r))} {x : Words k H p} (h : IsFixedState N p x) :
    IsFixedState N (p.addCrossing l r a b)
      (BeadCalculus.addCrossing (legBead k) (crossingElement hv) l r a b o p x) := by
  obtain ⟨hn, h⟩ := h
  set i := p.top (middle l [a, b] r ⟨0, by simp⟩) with hi
  set j := p.top (middle l [a, b] r ⟨1, by simp⟩) with hj
  set A := (lineEnds p).take l.length
  set C := (lineEnds p).drop (l.length + 2)
  have e₁ : lineEnds p = A ++ (i, a.2) :: (j, b.2) :: C := lineEnds_eq_cons_cons l r a b p
  have e₂ : (lineEnds (p.addCrossing l r a b) : List (Fin p.numPieces × Bool)) =
      A ++ (j, b.2) :: (i, a.2) :: C := lineEnds_addCrossing l r a b p
  have hperm : (lineEnds p ++ lineBottom p).Perm
      (A ++ (j, b.2) :: (i, a.2) :: C ++ lineBottom p) := by
    rw [e₁]
    exact ((List.Perm.swap _ _ _).append_left A).append_right _
  unfold IsFixedState
  rw [lineBottom_addCrossing, e₂]
  refine ⟨hperm.nodup_iff.1 hn, h.imp ?_ ?_⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, fun d hd ↦ hq d (hperm.mem_iff.2 hd)⟩
  · rintro ⟨π, hπ⟩
    refine ⟨π, ?_⟩
    have hperm' : (lineEnds p ++ lineBottom p).Perm
        ((i, a.2) :: (j, b.2) :: (A ++ C ++ lineBottom p)) := by
      rw [e₁]
      simpa only [List.append_assoc, List.cons_append] using
        List.perm_middle.trans (List.perm_middle.cons _)
    have hn' := hperm'.nodup_iff.1 hn
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons] at hn'
    have hab : (i, a.2) ≠ (j, b.2) := fun e ↦ hn'.1 (Or.inl e)
    have hout : ∀ e ∈ lineBottom p ++ (A ++ C), e ≠ (i, a.2) ∧ e ≠ (j, b.2) := fun e he ↦ by
      have he' : e ∈ A ++ C ++ lineBottom p := by
        simp only [List.mem_append] at he ⊢
        exact he.symm
      exact ⟨fun h ↦ hn'.1 (Or.inr (h ▸ he')), fun h ↦ hn'.2.1 (h ▸ he')⟩
    have hout' : ∀ L, (∀ e ∈ L, e ∈ lineBottom p ++ (A ++ C)) → ∀ e ∈ legEnds π L,
        e ≠ (π i, a.2) ∧ e ≠ (π j, b.2) := fun L hL e he ↦ by
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact ⟨map_ne (hout e' (hL e' he')).1, map_ne (hout e' (hL e' he')).2⟩
    have hab' : (π i, a.2) ≠ (π j, b.2) := map_ne (π := π) hab
    rw [e₁] at hπ
    simp only [legEnds, List.map_append, List.map_cons] at hπ
    have := IsLineFixed.crossing (C := legEnds π C) hab' (hout' _ fun e he ↦ List.mem_append_left _ he)
      (fun e he ↦ hout' _ (fun e he ↦ List.mem_append_right _ he) e (by rwa [legEnds, List.map_append]))
      (crossingElement_mul_comul hv o) hπ
    change IsLineFixed (legEnds π (lineBottom p))
      (legEnds π (A ++ (j, b.2) :: (i, a.2) :: C : List (Fin p.numPieces × Bool))) _
    simp only [legEnds, List.map_append, List.map_cons]
    convert this using 1
    · rfl
    cases o
    · exact placeWords_putLegs_lift π i j a.2 b.2 hab' (map_antipode_crossingElement hv false) x
    · refine (placeWords_putLegs_lift π j i b.2 a.2 hab'.symm
        (map_antipode_crossingElement hv true) x).trans ?_
      rw [if_pos rfl]
      refine LinearMap.congr_fun ?_ _
      induction crossingElement hv true using TensorProduct.induction_on with
      | zero => simp
      | add u w hu hw => simp only [map_add, hu, hw]
      | tmul u w =>
        simp only [tensorFlip, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.lift_tmul]
        exact (commute_lineSideAct hab'.symm u w).eq

/-- A minimum keeps fixed states. -/
theorem IsFixedState.addCup (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    {p : StrandTrace s (l ++ ([] ++ r))} {x : Words k H p} (h : IsFixedState N p x)
    (hN : p.numPieces < N) :
    IsFixedState N (p.addCup l r a) (BeadCalculus.addCup (cupBead hv) l r a p x) := by
  obtain ⟨hn, h⟩ := h
  set A := (lineEnds p).take l.length with hA
  set C := (lineEnds p).drop l.length with hC
  have e₁ : lineEnds p = A ++ C := (List.take_append_drop _ _).symm
  set emb : Fin p.numPieces × Bool → Fin (p.numPieces + 1) × Bool :=
    Prod.map Fin.castSucc _root_.id with hemb
  have hperm : (A.map emb ++ (Fin.last _, a.2) :: (Fin.last _, !a.2) :: C.map emb ++
      (lineBottom p).map emb).Perm
      ((Fin.last _, a.2) :: (Fin.last _, !a.2) :: (lineEnds p ++ lineBottom p).map emb) := by
    rw [e₁]
    simp only [List.map_append, List.append_assoc, List.cons_append]
    exact List.perm_middle.trans (List.perm_middle.cons _)
  unfold IsFixedState
  rw [lineBottom_addCup, lineEnds_addCup]
  have hlast : ∀ (b : Bool) (e : Fin p.numPieces × Bool),
      emb e ≠ (Fin.last _, b) := fun b e he ↦ Fin.castSucc_ne_last e.1 (congrArg Prod.fst he)
  refine ⟨hperm.nodup_iff.2 ?_, h.imp ?_ ?_⟩
  · rw [List.nodup_cons, List.nodup_cons, List.mem_cons, List.mem_map, List.mem_map]
    refine ⟨?_, ?_, hn.map ((Fin.castSucc_injective _).prodMap injective_id)⟩
    · rintro (e | ⟨e, -, he⟩)
      exacts [Bool.not_ne_self a.2 (congrArg Prod.snd e).symm, hlast _ e he]
    · rintro ⟨e, -, he⟩
      exact hlast _ e he
  · rintro ⟨q, hq⟩
    refine ⟨q.castSucc, fun d hd ↦ ?_⟩
    have hd' : (q.castSucc, d) ∈ (Fin.last p.numPieces, a.2) :: (Fin.last p.numPieces, !a.2) ::
        (lineEnds p ++ lineBottom p).map emb := hperm.mem_iff.1 hd
    simp only [List.mem_cons, List.mem_map] at hd'
    rcases hd' with e | e | ⟨⟨q', d'⟩, he, e⟩
    · exact Fin.castSucc_ne_last q (congrArg Prod.fst e)
    · exact Fin.castSucc_ne_last q (congrArg Prod.fst e)
    · obtain ⟨rfl, rfl⟩ : q' = q ∧ d' = d := by simpa [hemb] using e
      exact hq _ he
  · rintro ⟨π, hπ⟩
    obtain ⟨c, hc⟩ : ∃ c, c ∉ Finset.univ.image π :=
      (Finset.exists_mem_notMem_of_card_lt_card (s := Finset.univ.image π) (t := Finset.univ) (by
        rw [Finset.card_image_of_injective _ π.injective]; simpa using hN)).imp fun _ h ↦ h.2
    have hc' : ∀ q, π q ≠ c := fun q e ↦ hc (Finset.mem_image.2 ⟨q, Finset.mem_univ q, e⟩)
    refine ⟨⟨Fin.snoc π c, Fin.snoc_injective_iff.2
      ⟨π.injective, fun ⟨q, hq⟩ ↦ hc' q hq⟩⟩, ?_⟩
    have hl : ∀ L : List (Fin p.numPieces × Bool),
        (L.map emb).map (Prod.map (Fin.snoc π c) _root_.id) = L.map (Prod.map π _root_.id) :=
      fun L ↦ by simp [hemb, List.map_map, Function.comp_def]
    rw [e₁, legEnds, legEnds, List.map_append] at hπ
    have := hπ.cup (isPivotalElement_balancedElement hv) (c := c) (a := a.2)
      (fun e he ↦ by
        obtain ⟨e, -, rfl⟩ := List.mem_map.1 he
        exact hc' _)
      (fun e he ↦ by
        rw [← List.map_append] at he
        obtain ⟨e, -, rfl⟩ := List.mem_map.1 he
        exact hc' _)
      (fun y ↦ commute_placeLegs_single hc' _ y) (w := letters (cupBead hv a))
      (by rcases a with ⟨a₀, _ | _⟩ <;> simp [cupBead])
    change IsLineFixed (((lineBottom p).map emb).map (Prod.map (Fin.snoc π c) _root_.id))
      ((A.map emb ++ (Fin.last _, a.2) :: (Fin.last _, !a.2) :: C.map emb :
        List (Fin (p.numPieces + 1) × Bool)).map (Prod.map (Fin.snoc π c) _root_.id)) _
    simp only [List.map_append, List.map_cons, hl, Prod.map_apply, Fin.snoc_last, id_eq]
    convert this using 1
    refine (placeWords_appendPiece π _ (fun q ↦ ?_) _ x).trans ?_
    · exact Fin.snoc_castSucc (α := fun _ ↦ Fin N) c π q
    · exact congrArg₂ (· * ·) (congrArg (fun l ↦ inLeg l (letters (cupBead hv a)))
        (Fin.snoc_last (α := fun _ ↦ Fin N) c π)) rfl

/-- A maximum keeps fixed states. -/
theorem IsFixedState.addCap (l r : List (TangleEnd κ)) (a : TangleEnd κ) :
    ∀ {p : StrandTrace s (l ++ ([a, a.flip] ++ r))} {x : Words k H p}, IsFixedState N p x →
      IsFixedState N (p.addCap l r a) (BeadCalculus.addCap (capBead hv) l r a p x)
  | ⟨0, top, _⟩, _, _ => (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  | ⟨n + 1, top, bot⟩, x, ⟨hn, h⟩ => by
    set i := top (middle l [a, a.flip] r ⟨0, by simp⟩) with hi
    set j := top (middle l [a, a.flip] r ⟨1, by simp⟩) with hj
    let p : StrandTrace s (l ++ ([a, a.flip] ++ r)) := ⟨n + 1, top, bot⟩
    set A := (lineEnds p).take l.length with hA
    set C := (lineEnds p).drop (l.length + 2) with hC
    have e₁ : lineEnds p = A ++ (i, a.2) :: (j, !a.2) :: C :=
      lineEnds_eq_cons_cons l r a a.flip p
    have hperm : (lineEnds p ++ lineBottom p).Perm
        ((i, a.2) :: (j, !a.2) :: (A ++ C ++ lineBottom p)) := by
      rw [e₁]
      simp only [List.append_assoc, List.cons_append]
      exact List.perm_middle.trans (List.perm_middle.cons _)
    have hn' := hperm.nodup_iff.1 hn
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons] at hn'
    have hout : ∀ e ∈ A ++ C ++ lineBottom p, e ≠ (i, a.2) ∧ e ≠ (j, !a.2) := fun e he ↦
      ⟨fun e' ↦ hn'.1 (Or.inr (e' ▸ he)), fun e' ↦ hn'.2.1 (e' ▸ he)⟩
    by_cases hij : i = j
    · -- the piece closes up
      have key : IsFixedState N
          (⟨n + 1, fun z ↦ top (beside l [] [a, a.flip] r z (by have := z.2; simp; omega)), bot⟩ :
            StrandTrace s (l ++ ([] ++ r))) (BeadCalculus.putBead k i true (capBead hv a) x) := by
        unfold IsFixedState
        have e : lineEnds (⟨n + 1, fun z ↦ top (beside l [] [a, a.flip] r z
            (by have := z.2; simp; omega)), bot⟩ : StrandTrace s (l ++ ([] ++ r))) = A ++ C :=
          ofFn_beside_eq l r a p
        rw [e]
        refine ⟨hn'.2.2, Or.inl ⟨i, fun d hd ↦ ?_⟩⟩
        rcases Bool.eq_or_eq_not d a.2 with rfl | rfl
        exacts [(hout _ hd).1 rfl, (hout _ hd).2 (by rw [hij])]
      have := key.recount (q := StrandTrace.addCap l r a p) (by
        simp only [p, StrandTrace.addCap]; rw [dif_pos hij])
      convert this using 1
      simp only [BeadCalculus.addCap, p, ← hi, ← hj, dif_pos hij, LinearMap.comp_apply]
    · have hab : ∀ e ∈ A ++ C ++ lineBottom p, ∀ e' ∈ A ++ C ++ lineBottom p,
          Prod.map (absorb i j hij) _root_.id e = Prod.map (absorb i j hij) _root_.id e' →
            e = e' := by
        rintro ⟨q, d⟩ he ⟨q', d'⟩ he' e
        obtain ⟨e₀, rfl⟩ : absorb i j hij q = absorb i j hij q' ∧ d = d' :=
          Prod.mk.injEq _ _ _ _ ▸ (e : (absorb i j hij q, d) = (absorb i j hij q', d'))
        rcases (absorb_eq_iff i j hij q q').1 e₀ with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rcases Bool.eq_or_eq_not d a.2 with rfl | rfl
          exacts [absurd rfl (hout _ he).1, absurd rfl (hout _ he').2]
        · rcases Bool.eq_or_eq_not d a.2 with rfl | rfl
          exacts [absurd rfl (hout _ he').1, absurd rfl (hout _ he).2]
      set q : StrandTrace s (l ++ ([] ++ r)) := ⟨n,
        fun z ↦ absorb i j hij (top (beside l [] [a, a.flip] r z (by have := z.2; simp; omega))),
        fun z ↦ absorb i j hij (bot z)⟩ with hq
      have e₂ : lineEnds q = (A ++ C).map (Prod.map (absorb i j hij) _root_.id) := by
        rw [← ofFn_beside_eq l r a p, List.map_ofFn]
        rfl
      have e₃ : lineBottom q = (lineBottom p).map (Prod.map (absorb i j hij) _root_.id) := by
        rw [lineBottom, lineBottom, List.map_ofFn]
        rfl
      have key : IsFixedState N q
          (BeadCalculus.joinPieces k i j hij a.2 (capBead hv a) x) := by
        unfold IsFixedState
        rw [e₂, e₃, ← List.map_append]
        refine ⟨hn'.2.2.map_on hab, h.imp ?_ ?_⟩
        · rintro ⟨o, ho⟩
          have hoi : o ≠ i := fun e ↦ ho a.2 (hperm.mem_iff.2 (by simp [e]))
          have hoj : o ≠ j := fun e ↦ ho (!a.2) (hperm.mem_iff.2 (by simp [e]))
          refine ⟨absorb i j hij o, fun d hd ↦ ?_⟩
          obtain ⟨⟨o', d'⟩, he, e⟩ := List.mem_map.1 hd
          obtain ⟨e₀, rfl⟩ : absorb i j hij o' = absorb i j hij o ∧ d' = d :=
            Prod.mk.injEq _ _ _ _ ▸ (e : (absorb i j hij o', d') = (absorb i j hij o, d))
          rcases (absorb_eq_iff i j hij o' o).1 e₀ with rfl | ⟨-, e'⟩ | ⟨-, e'⟩
          exacts [ho d' (hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))),
            hoj e', hoi e']
        · rintro ⟨π, hπ⟩
          refine ⟨(Fin.succAboveEmb j).trans π, ?_⟩
          have hπij : π i ≠ π j := π.injective.ne hij
          have hren : ∀ L : List (Fin (n + 1) × Bool),
              legEnds ((Fin.succAboveEmb j).trans π)
                  (L.map (Prod.map (absorb i j hij) _root_.id)) =
                (legEnds π L).map (Prod.map (update _root_.id (π j) (π i)) _root_.id) :=
            fun L ↦ by
              simp only [legEnds, List.map_map]
              refine List.map_congr_left fun e _ ↦ ?_
              obtain ⟨z, d⟩ := e
              refine Prod.ext ?_ rfl
              change π (j.succAbove (absorb i j hij z)) = update _root_.id (π j) (π i) (π z)
              rcases eq_or_ne z j with rfl | hz
              · rw [absorb_self, absorb_of_ne i _ hij hij, update_self]
              · rw [absorb_of_ne i j hij hz, update_of_ne (π.injective.ne hz), id_eq]
          rw [e₁] at hπ
          simp only [legEnds, List.map_append, List.map_cons] at hπ
          have := hπ.cap (isPivotalElement_balancedElement hv) hπij (a := a.2)
            (fun e he ↦ by
              obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
              exact ⟨map_ne (hout e' (List.mem_append_right _ he')).1,
                map_ne (hout e' (List.mem_append_right _ he')).2⟩)
            (fun e he ↦ by
              rw [← List.map_append] at he
              obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
              exact ⟨map_ne (hout e' (List.mem_append_left _ he')).1,
                map_ne (hout e' (List.mem_append_left _ he')).2⟩)
            (x := letters (capBead hv a))
            (by rcases a with ⟨a₀, _ | _⟩ <;> simp [capBead])
          rw [hren, hren]
          convert this using 1
          · exact congrArg _ List.map_append
          rw [placeWords_joinPieces π ((Fin.succAboveEmb j).trans π) i j hij (fun _ ↦ rfl),
            apply_ite π]
      have := key.recount (q := StrandTrace.addCap l r a p) (by
        simp only [p, q, StrandTrace.addCap]; rw [dif_neg hij])
      convert this using 1
      simp only [BeadCalculus.addCap, p, ← hi, ← hj, dif_neg hij, LinearMap.comp_apply]

/-- A word of slices keeps fixed states. -/
theorem IsFixedState.addWord : ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ)))
    (hw : IsPath t w u) (p : StrandTrace s t) {x : Words k H p}, IsFixedState N p x →
      p.numPieces + w.length ≤ N →
      IsFixedState N (p.addWord w hw)
        (BeadCalculus.addWord (legBead k) (crossingElement hv) (cupBead hv) (capBead hv) w hw p
          x) := by
  intro t u w
  induction w generalizing t with
  | nil =>
    intro hw p x h _
    cases hw
    exact h.recount rfl
  | cons z w ih =>
    intro hw p x h hN
    obtain ⟨h₁, h₂⟩ := hw
    cases h₁
    have step : IsFixedState N (StrandTrace.addSlice z p)
        (BeadCalculus.addSlice (legBead k) (crossingElement hv) (cupBead hv) (capBead hv) z p x) ∧
        (StrandTrace.addSlice z p).numPieces ≤ p.numPieces + 1 := by
      obtain ⟨l, g, r⟩ := z
      cases g with
      | crossing a b o => exact ⟨h.addCrossing hv l r a b o, Nat.le_succ _⟩
      | cup a => exact ⟨h.addCup hv l r a (by simp at hN; omega), le_rfl⟩
      | cap a =>
        refine ⟨h.addCap hv l r a, ?_⟩
        obtain ⟨_ | q, top, bottom⟩ := p
        · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
        · simp only [StrandTrace.addSlice, StrandTrace.addCap]
          split_ifs <;> simp only [StrandTrace.numPieces] <;> omega
      | coupon box => exact nomatch box
    have := ih h₂ _ step.1 (by simp at hN; omega)
    change IsFixedState N (StrandTrace.addWord w h₂ (StrandTrace.addSlice z p))
      (BeadCalculus.addWord (legBead k) (crossingElement hv) (cupBead hv) (capBead hv) w h₂ _
        (BeadCalculus.addSlice (legBead k) (crossingElement hv) (cupBead hv) (capBead hv) z p
          (BeadCalculus.recount k rfl x)))
    simpa [BeadCalculus.recount] using this

/-- Words on renumbered pieces placed in legs. -/
theorem placeWords_eq_placeLegs {m n : ℕ} (e : Fin n ≃ Fin m) (π : Fin m ↪ Fin N)
    (x : ⨂[k] _ : Fin m, TensorAlgebra k H) :
    placeWords k H π x = placeLegs (e.toEmbedding.trans π)
      ((PiTensorProduct.reindex k (fun _ : Fin m ↦ H) e.symm).toLinearMap
        (PiTensorProduct.map (fun _ ↦ readFrom 0) x)) := by
  induction x using PiTensorProduct.induction_on with
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_tprod r f =>
    simp only [map_smul]
    refine congrArg _ ?_
    rw [placeWords_tprod, PiTensorProduct.map_tprod,
      show (PiTensorProduct.reindex k (fun _ : Fin m ↦ H) e.symm).toLinearMap
          (PiTensorProduct.tprod k fun i ↦ readFrom 0 (f i)) =
        PiTensorProduct.tprod k fun i ↦ readFrom 0 (f (e i)) from
          PiTensorProduct.reindex_tprod e.symm _,
      placeLegs_tprod_extend]
    refine congrArg _ (funext fun j ↦ ?_)
    by_cases hj : ∃ i, π i = j
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨l, rfl⟩ := e.surjective i
      rw [π.injective.extend_apply, show π (e l) = (e.toEmbedding.trans π) l from rfl,
        (e.toEmbedding.trans π).injective.extend_apply]
      simp [readFrom_zero, letters]
    · rw [extend_apply' _ _ _ hj, extend_apply' _ _ _ fun ⟨l, hl⟩ ↦ hj ⟨_, hl⟩]

/-- Placing legs carries the adjoint action to the action of pairs of ends on the bottom. -/
theorem intertwines_placeLegs_pairs {n : ℕ} (σ : Fin n ↪ Fin N) :
    Intertwines (placeLegs σ).toLinearMap (adjointPowerAct (k := k) (H := H) n)
      (lineAct ((List.finRange n).flatMap fun i ↦ [(σ i, true), (σ i, false)]) []) := by
  have hflat : ∀ L : List (Fin n),
      ((L.flatMap fun i ↦ [(σ i, true), (σ i, false)]).map
          fun e ↦ convAct (sideAct (k := k) (H := H) e)).prod =
        (L.map fun i ↦ convAct (sideAct (σ i, true)) * convAct (sideAct (σ i, false))).prod :=
    fun L ↦ by induction L <;> simp [*, mul_assoc]
  rw [lineAct, hflat, List.reverse_nil, List.map_nil, List.prod_nil, mul_one]
  exact Intertwines.prod _ _ _ fun i _ ↦
    (intertwines_placeLegs σ (i, true)).mul (intertwines_placeLegs σ (i, false))

end BeadCalculus

open BeadCalculus SlicedTangle SlicedTangle.StrandTrace LegActions in
/-- The universal invariant of a bottom tangle is fixed by the adjoint action on all factors. -/
theorem adjointPowerAct_universalInvariant {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)
    {n : ℕ} (T : BottomTangleDiagram n) (y : H) :
    adjointPowerAct n y (universalInvariant hv T) =
      counit (R := k) y • universalInvariant hv T := by
  set p₀ := StrandTrace.initial (BottomTangleDiagram.bottomEnds n)
  set M := p₀.numPieces + T.diagram.slices.length with hM
  set π₀ : Fin p₀.numPieces ↪ Fin M := Fin.castLEEmb (Nat.le_add_right _ _)
  have hline : lineBottom p₀ = (lineEnds p₀).map (Prod.map _root_.id Bool.not) := by
    rw [lineBottom, lineEnds, List.map_ofFn]
    rfl
  have h₀ : IsFixedState (k := k) (H := H) M p₀ (PiTensorProduct.tprod k fun _ ↦ 1) := by
    refine ⟨?_, Or.inr ⟨π₀, ?_⟩⟩
    · rw [List.nodup_append, lineEnds, lineBottom, List.nodup_ofFn, List.nodup_ofFn]
      refine ⟨fun a b h ↦ (congrArg Prod.fst h :), fun a b h ↦ (congrArg Prod.fst h :), ?_⟩
      intro x hx z hz hxz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
      obtain ⟨rfl, h⟩ : i = j ∧ _ := Prod.ext_iff.1 hxz
      exact Bool.eq_not_self _ |>.mp h
    · have h1 : placeWords k H π₀ (PiTensorProduct.tprod k fun _ ↦ 1) = 1 := by
        rw [placeWords_tprod, PiTensorProduct.one_def]
        refine congrArg _ (funext fun j ↦ ?_)
        by_cases hj : ∃ i, π₀ i = j
        · obtain ⟨i, rfl⟩ := hj
          simp [π₀.injective.extend_apply]
        · rw [extend_apply' _ _ _ hj]
      have := isLineFixed_one (k := k) (H := H) (L := legEnds π₀ (lineEnds p₀)) (by
        simp only [legEnds, lineEnds, List.map_ofFn, List.nodup_ofFn]
        exact fun a b h ↦ π₀.injective h)
      rw [h1, hline]
      convert this using 1
      simp [legEnds, List.map_map, Function.comp_def]
  obtain ⟨hn, hfix⟩ := h₀.addWord hv T.diagram.slices T.diagram.isPath _ le_rfl
  set e := Equiv.ofBijective _ T.bijective_component with he
  have hbot : lineBottom T.diagram.strandTrace =
      (List.finRange n).flatMap fun i ↦ [(e i, true), (e i, false)] := by
    rw [lineBottom, ofFn_bottomEnds]
    refine List.flatMap_congr fun i _ ↦ ?_
    obtain ⟨h₁, h₂⟩ := get_bottomEnds i
    rw [h₁, h₂]
    exact congrArg (fun x ↦ [(x, true), (e i, false)]) (T.component_pair i)
  obtain ⟨π, hπ⟩ : ∃ π, IsLineFixed (legEnds π (lineBottom T.diagram.strandTrace))
      (legEnds π (lineEnds T.diagram.strandTrace))
      (placeWords k H (N := M) π (wordTensor hv T.diagram)) := by
    refine hfix.resolve_left ?_
    rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := e.surjective i
    refine hi true (List.mem_append_right _ ?_)
    change (i, true) ∈ lineBottom T.diagram.strandTrace
    rw [hbot, ← hj]
    exact List.mem_flatMap.2 ⟨j, List.mem_finRange j, List.mem_cons_self⟩
  set σ : Fin n ↪ Fin M := e.toEmbedding.trans π with hσ
  have hval : placeWords k H π (wordTensor hv T.diagram) =
      placeLegs σ (universalInvariant hv T) := placeWords_eq_placeLegs e π _
  have hT : Intertwines (placeLegs σ).toLinearMap (adjointPowerAct n)
      (lineAct (k := k) (H := H) (legEnds π (lineBottom T.diagram.strandTrace))
        (legEnds π (lineEnds T.diagram.strandTrace))) := by
    have e₀ : lineEnds T.diagram.strandTrace = [] := List.ofFn_zero
    rw [e₀, hbot, legEnds, legEnds, List.map_nil, List.map_flatMap]
    exact intertwines_placeLegs_pairs σ
  obtain ⟨ρ, hρ⟩ := exists_retraction (k := k) (H := H) σ
  rw [hval] at hπ
  have := (congrArg ρ ((hT y _).trans (hπ y)))
  rwa [AlgHom.toLinearMap_apply, hρ, map_smul, hρ] at this

end Canon

end
