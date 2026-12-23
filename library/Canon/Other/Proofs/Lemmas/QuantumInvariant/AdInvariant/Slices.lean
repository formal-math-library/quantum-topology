import Canon.Other.Proofs.Lemmas.Algebra.TensorLegs.Words
import Canon.Other.Proofs.Lemmas.HopfAlgebra.LegActions
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Ribbon

/-!
# The slices of a diagram and the actions on the ends of its pieces

A list of ends of pieces, each with a side of a leg, acts on a tensor power of a Hopf algebra by
convolution, the ends on the bottom from the left to the right and those on the line from the
right to the left, these through the square of the antipode on the left side. The beads of a
crossing, a minimum or a maximum carry a vector fixed by the action of the ends before the slice
to one fixed by the action of the ends after it.

## Main definitions

* `Canon.LegActions.lineAct`: the action of the ends on the bottom and on the line.
* `Canon.LegActions.IsLineFixed`: the vectors on which it is the counit.

## Main statements

* `Canon.LegActions.IsLineFixed.crossing`, `IsLineFixed.cup`, `IsLineFixed.cap`: the slices.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra WithConv Canon.LegMerge Function

namespace Canon.LegActions

attribute [-simp] PiTensorProduct.singleAlgHom_apply

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {N : ℕ}

/-- The action at an end on the line: `sideAct`, through the square of the antipode on the left
side. -/
def lineSideAct (e : Fin N × Bool) : H →ₐ[k] Module.End k (⨂[k] _ : Fin N, H) :=
  if e.2 then (sideAct e).comp (antipodeSq k H) else sideAct e

theorem lineSideAct_true (p : Fin N) (y : H) (z : ⨂[k] _ : Fin N, H) :
    lineSideAct (k := k) (p, true) y z = inLeg p (antipode k (antipode k y)) * z := rfl

theorem lineSideAct_false (p : Fin N) (y : H) (z : ⨂[k] _ : Fin N, H) :
    lineSideAct (k := k) (p, false) y z = z * inLeg p (antipode k y) := rfl

theorem lineSideAct_eq (e : Fin N × Bool) (y : H) :
    lineSideAct (k := k) e y =
      sideAct (k := k) e (if e.2 then antipode k (antipode k y) else y) := by
  obtain ⟨p, b⟩ := e
  cases b <;> rfl

/-- Different sides of legs on the line commute. -/
theorem commute_lineSideAct {e e' : Fin N × Bool} (h : e ≠ e') (x y : H) :
    Commute (lineSideAct (k := k) e x) (lineSideAct e' y) := by
  simp only [lineSideAct_eq]
  exact commute_sideAct h _ _

/-- An action by an algebra map, for convolution. -/
abbrev convAct {V : Type*} [AddCommGroup V] [Module k V] (f : H →ₐ[k] Module.End k V) :
    WithConv (H →ₗ[k] Module.End k V) :=
  toConv f.toLinearMap

/-- The action of the ends `bot` on the bottom and `top` on the line. -/
def lineAct (bot top : List (Fin N × Bool)) :
    WithConv (H →ₗ[k] Module.End k (⨂[k] _ : Fin N, H)) :=
  (bot.map fun e ↦ convAct (sideAct e)).prod *
    (top.reverse.map fun e ↦ convAct (lineSideAct e)).prod

/-- A vector on which the action of the ends is the counit. -/
def IsLineFixed (bot top : List (Fin N × Bool)) (v : ⨂[k] _ : Fin N, H) : Prop :=
  ∀ y : H, lineAct bot top y v = counit (R := k) y • v

variable {bot bot' top top' A C : List (Fin N × Bool)} {v : ⨂[k] _ : Fin N, H}

/-- An intertwiner carries fixed vectors to fixed vectors. -/
theorem IsLineFixed.map (hv : IsLineFixed bot top v)
    {T : (⨂[k] _ : Fin N, H) →ₗ[k] ⨂[k] _ : Fin N, H}
    (hT : Intertwines T (lineAct bot top) (lineAct bot' top')) :
    IsLineFixed bot' top' (T v) := fun y ↦ by
  rw [← hT, hv, map_smul]

/-- A linear map that respects every end outside a middle part, and the middle part itself,
intertwines the actions. -/
theorem intertwines_lineAct {T : (⨂[k] _ : Fin N, H) →ₗ[k] ⨂[k] _ : Fin N, H}
    (σ : Fin N × Bool → Fin N × Bool) {M M' : List (Fin N × Bool)}
    (hbot : ∀ e ∈ bot, Intertwines T (convAct (sideAct (k := k) (H := H) e))
      (convAct (sideAct (σ e))))
    (htop : ∀ e ∈ A ++ C, Intertwines T (convAct (lineSideAct (k := k) (H := H) e))
      (convAct (lineSideAct (σ e))))
    (hM : Intertwines T (M.reverse.map fun e ↦ convAct (lineSideAct (k := k) (H := H) e)).prod
      (M'.reverse.map fun e ↦ convAct (lineSideAct e)).prod) :
    Intertwines T (lineAct bot (A ++ (M ++ C)))
      (lineAct (bot.map σ) (A.map σ ++ (M' ++ C.map σ))) := by
  simp only [lineAct, List.reverse_append, List.map_append, List.prod_append, ← List.map_reverse,
    List.map_map]
  refine (Intertwines.prod _ _ bot hbot).mul (((Intertwines.prod _ _ C.reverse fun e he ↦ ?_).mul
    hM).mul (Intertwines.prod _ _ A.reverse fun e he ↦ ?_))
  · exact htop e (List.mem_append_right _ (List.mem_reverse.1 he))
  · exact htop e (List.mem_append_left _ (List.mem_reverse.1 he))

/-- The two ends in the middle of the line. -/
theorem prod_pair (a b : Fin N × Bool) :
    ([a, b].reverse.map fun e ↦ convAct (lineSideAct (k := k) (H := H) e)).prod =
      convAct (lineSideAct b) * convAct (lineSideAct a) := by
  simp

/-- The two ends in the middle of the line, at the coproduct. -/
theorem prod_pair_apply {a b : Fin N × Bool} (h : a ≠ b) (y : H) :
    ([a, b].reverse.map fun e ↦ convAct (lineSideAct (k := k) (H := H) e)).prod y =
      Algebra.TensorProduct.lift (lineSideAct a) (lineSideAct b)
        (commute_lineSideAct h) (tensorFlip k (comul y)) := by
  rw [prod_pair]
  refine (mul_eq_lift_comul _ _ (commute_lineSideAct h.symm) y).trans ?_
  induction comul (R := k) y using TensorProduct.induction_on with
  | zero => simp
  | tmul x z =>
    simpa [tensorFlip] using (commute_lineSideAct h.symm x z).eq
  | add x z hx hz => simp only [map_add, hx, hz]

/-- A crossing: an element of the square that exchanges the coproduct with its flip. -/
theorem IsLineFixed.crossing {a b : Fin N × Bool} (hab : a ≠ b)
    (hbot : ∀ e ∈ bot, e ≠ a ∧ e ≠ b) (hAC : ∀ e ∈ A ++ C, e ≠ a ∧ e ≠ b) {Z : H ⊗[k] H}
    (hZ : ∀ y : H, Z * tensorFlip k (comul y) = comul y * Z)
    (hv : IsLineFixed bot (A ++ ([a, b] ++ C)) v) :
    IsLineFixed bot (A ++ ([b, a] ++ C))
      (Algebra.TensorProduct.lift (lineSideAct a) (lineSideAct b) (commute_lineSideAct hab) Z
        v) := by
  set ρ := Algebra.TensorProduct.lift (lineSideAct (k := k) (H := H) a) (lineSideAct b)
    (commute_lineSideAct hab) with hρ
  have hside : ∀ f : H →ₐ[k] Module.End k (⨂[k] _ : Fin N, H),
      (∀ x y, Commute (lineSideAct a x) (f y)) → (∀ x y, Commute (lineSideAct b x) (f y)) →
        Intertwines (ρ Z) (convAct f) (convAct f) := fun f h₁ h₂ y w ↦ by
    have hall : ∀ W, Commute (ρ W) (f y) := fun W ↦ by
      induction W using TensorProduct.induction_on with
      | zero => simp
      | tmul x z =>
        rw [hρ, Algebra.TensorProduct.lift_tmul]
        exact (h₁ x y).mul_left (h₂ z y)
      | add x z hx hz =>
        rw [map_add]
        exact hx.add_left hz
    have hc := hall Z
    exact LinearMap.congr_fun hc.eq w
  have := intertwines_lineAct (T := ρ Z) (bot := bot) (A := A) (C := C) id (M := [a, b])
    (M' := [b, a])
    (fun e he ↦ hside _ (fun x y ↦ by
        rw [lineSideAct_eq]; exact commute_sideAct (hbot e he).1.symm _ _)
      fun x y ↦ by rw [lineSideAct_eq]; exact commute_sideAct (hbot e he).2.symm _ _)
    (fun e he ↦ hside _ (commute_lineSideAct (hAC e he).1.symm)
      (commute_lineSideAct (hAC e he).2.symm))
    (fun y w ↦ by
      have h₂ : ([b, a].reverse.map fun e ↦ convAct (lineSideAct (k := k) (H := H) e)).prod y =
          ρ (comul y) := by
        rw [prod_pair]
        exact mul_eq_lift_comul _ _ (commute_lineSideAct hab) y
      rw [prod_pair_apply hab, h₂, ← Module.End.mul_apply, ← map_mul, hZ, map_mul,
        Module.End.mul_apply])
  simpa using hv.map this

/-- A minimum: a fresh leg with the bead `w`. -/
theorem IsLineFixed.cup {g : H} (hg : IsPivotalElement k g) {c : Fin N} {a : Bool}
    (hbot : ∀ e ∈ bot, e.1 ≠ c) (hAC : ∀ e ∈ A ++ C, e.1 ≠ c) (hvc : ∀ y, Commute v (inLeg c y))
    {w : H} (hw : w = if a then 1 else g) (hv : IsLineFixed bot (A ++ C) v) :
    IsLineFixed bot (A ++ ((c, a) :: (c, !a) :: C)) (inLeg c w * v) := fun y ↦ by
  have hside : ∀ e : Fin N × Bool, e.1 ≠ c →
      Intertwines (LinearMap.mulLeft k (inLeg c w))
        (convAct (sideAct (k := k) (H := H) e)) (convAct (sideAct e)) := fun e he x z ↦ by
    obtain ⟨p, b⟩ := e
    cases b
    · exact (mul_assoc _ _ _).symm
    · exact ((commute_inLeg (fun h : c = p ↦ he h.symm) w x).left_comm z :)
  have hline : ∀ e : Fin N × Bool, e.1 ≠ c →
      Intertwines (LinearMap.mulLeft k (inLeg c w))
        (convAct (lineSideAct (k := k) (H := H) e)) (convAct (lineSideAct e)) := fun e he x z ↦ by
    have := hside e he (if e.2 then antipode k (antipode k x) else x) z
    change inLeg c w * lineSideAct e x z = lineSideAct e x (inLeg c w * z)
    rw [lineSideAct_eq]
    exact this
  have hmap := (intertwines_lineAct (T := LinearMap.mulLeft k (inLeg c w)) (bot := bot) (A := A)
    (C := C) (M := []) (M' := []) id (fun e he ↦ hside e (hbot e he))
    (fun e he ↦ hline e (hAC e he)) (Intertwines.one _))
  have hv' : IsLineFixed bot (A ++ C) (inLeg c w * v) :=
    hv.map (T := LinearMap.mulLeft k (inLeg c w))
      (by simpa only [List.nil_append, List.map_id] using hmap)
  -- the two new ends fix the new vector
  have hpair : ∀ z : H, ([(c, a), (c, !a)].reverse.map
      fun e ↦ convAct (lineSideAct (k := k) e)).prod z (inLeg c w * v) =
        counit (R := k) z • (inLeg c w * v) := fun z ↦ by
    subst hw
    rw [prod_pair, (ℛ k z).convMul_apply, LinearMap.sum_apply]
    cases a
    · simp only [Bool.not_false, Module.End.mul_apply, AlgHom.toLinearMap_apply,
        lineSideAct_true, lineSideAct_false, Bool.false_eq_true, if_false]
      simp only [mul_assoc, (hvc _).eq]
      simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, ← hg.mul_eq]
      simp only [mul_assoc g, ← Finset.mul_sum, sum_mul_antipode_eq_smul]
      simp
    · simp only [Bool.not_true, Module.End.mul_apply, AlgHom.toLinearMap_apply, lineSideAct_true,
        lineSideAct_false, if_true, map_one, one_mul]
      simp only [mul_assoc, (hvc _).eq]
      simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum,
        ← antipode_mul_antidistrib, sum_mul_antipode_eq_smul]
      simp [antipode_one]
  -- the new pair may be dropped at the new vector
  set pair := ([(c, a), (c, !a)].reverse.map fun e ↦ convAct (lineSideAct (k := k) (H := H) e)).prod
  set rest := (A.reverse.map fun e ↦ convAct (lineSideAct (k := k) (H := H) e)).prod
  have hcomm : ∀ x z : H, Commute (pair x) (rest z) := fun x z ↦
    commute_prod _ _ _ (fun e he z' ↦ (commute_prod _ _ _ (fun e' he' x' ↦ by
      refine commute_lineSideAct (fun h ↦ hAC e (List.mem_append_left _ (List.mem_reverse.1 he)) ?_)
        _ _
      rw [h]
      rcases (show e' = (c, a) ∨ e' = (c, !a) by simpa [or_comm] using he') with rfl | rfl <;>
        rfl) x).symm) z
  rw [← hv' y]
  simp only [lineAct, show (c, a) :: (c, !a) :: C = [(c, a), (c, !a)] ++ C from rfl,
    List.reverse_append, List.map_append, List.prod_append, mul_assoc]
  exact mul_apply_congr _ (fun z ↦ mul_apply_congr _ (mul_apply_of_fixed hcomm hpair) z) y

/-- A maximum on two legs: they are joined through the bead. -/
theorem IsLineFixed.cap {g : H} (hg : IsPivotalElement k g) {p q : Fin N} (hpq : p ≠ q) {a : Bool}
    (hbot : ∀ e ∈ bot, e ≠ (p, a) ∧ e ≠ (q, !a))
    (hAC : ∀ e ∈ A ++ C, e ≠ (p, a) ∧ e ≠ (q, !a))
    {x : H} (hx : x = if a then antipode k g else 1)
    (hv : IsLineFixed bot (A ++ ((p, a) :: (q, !a) :: C)) v) :
    IsLineFixed (bot.map (Prod.map (update id q p) id))
      ((A ++ C).map (Prod.map (update id q p) id))
      (joinLeg k H a p q (inLeg (if a then p else q) x * v)) := by
  set T := joinLeg k H a p q ∘ₗ LinearMap.mulLeft k (inLeg (if a then p else q) x) with hT
  have hTf : ∀ f : Fin N → H, T (PiTensorProduct.tprod k f) = PiTensorProduct.tprod k
      (update (update f p (if a then f q * (x * f p) else f p * (x * f q))) q 1) := fun f ↦ by
    rw [hT, LinearMap.comp_apply, LinearMap.mulLeft_apply, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod, joinLeg_tprod hpq]
    congr 1
    funext j
    cases a <;> rcases eq_or_ne j p with rfl | hp <;> rcases eq_or_ne j q with rfl | hq <;>
      simp_all [hpq.symm]
  have hside : ∀ e : Fin N × Bool, e ≠ (p, a) → e ≠ (q, !a) →
      Intertwines T (convAct (sideAct (k := k) (H := H) e))
        (convAct (sideAct (Prod.map (update id q p) id e))) := fun e h₁ h₂ y z ↦ by
    refine linear_ext (g := T ∘ₗ sideAct e y)
      (g' := sideAct (Prod.map (update id q p) id e) y ∘ₗ T) (fun f ↦ ?_) z
    obtain ⟨l, b⟩ := e
    simp only [LinearMap.comp_apply, Prod.map, id_eq, sideAct_tprod, hTf]
    congr 1
    funext j
    rcases eq_or_ne l q with rfl | hlq
    · -- an end of the second leg moves to the first
      obtain rfl : b = a := by_contra fun h ↦ h₂ (by rw [Bool.eq_not_of_ne h])
      rcases eq_or_ne j p with rfl | hjp
      · cases b <;> simp [hpq, mul_assoc]
      · rcases eq_or_ne j l with rfl | hjl
        · simp [hpq.symm]
        · simp [hjp, hjl]
    · rcases eq_or_ne l p with rfl | hlp
      · obtain rfl : b = !a := Bool.eq_not_of_ne fun h ↦ h₁ (by rw [h])
        rcases eq_or_ne j l with rfl | hjl
        · cases a <;> simp [hpq, hpq.symm, mul_assoc]
        · rcases eq_or_ne j q with rfl | hjq
          · simp [hlq, Ne.symm hlq]
          · simp [hjl, hjq, hlq]
      · rcases eq_or_ne j l with rfl | hjl
        · simp [hlq, hlp]
        · rcases eq_or_ne j q with rfl | hjq
          · simp [hlq, Ne.symm hlq]
          · rcases eq_or_ne j p with rfl | hjp
            · simp [hlq, hlp, Ne.symm hlp, Ne.symm hlq, hjq]
            · simp [hlq, hjl, hjq, hjp]
  have hline : ∀ e : Fin N × Bool, e ≠ (p, a) → e ≠ (q, !a) →
      Intertwines T (convAct (lineSideAct (k := k) (H := H) e))
        (convAct (lineSideAct (Prod.map (update id q p) id e))) := fun e h₁ h₂ y z ↦ by
    have := hside e h₁ h₂ (if e.2 then antipode k (antipode k y) else y) z
    simp only [AlgHom.toLinearMap_apply, lineSideAct_eq]
    exact this
  have hcancel : ∀ y : H, antipode k g * antipode k (antipode k y) = y * antipode k g := fun y ↦ by
    have e := congrArg (fun z ↦ antipode k g * z * antipode k g) (hg.mul_eq y)
    simp only [← mul_assoc, hg.isGroupLikeElem.antipode_mul_cancel, one_mul] at e
    rwa [mul_assoc (_ * _) g, hg.isGroupLikeElem.mul_antipode_cancel, mul_one, eq_comm] at e
  have hmid : Intertwines T
      ([(p, a), (q, !a)].reverse.map fun e ↦ convAct (lineSideAct (k := k) (H := H) e)).prod
      (([] : List (Fin N × Bool)).reverse.map fun e ↦ convAct (lineSideAct e)).prod := fun y z ↦ by
    refine linear_ext (g := T ∘ₗ _) (g' := (([] : List (Fin N × Bool)).reverse.map
      fun e ↦ convAct (lineSideAct (k := k) (H := H) e)).prod y ∘ₗ T) (fun f ↦ ?_) z
    simp only [LinearMap.comp_apply, List.reverse_nil, List.map_nil, List.prod_nil,
      LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply]
    rw [prod_pair, (ℛ k y).convMul_apply, LinearMap.sum_apply, map_sum, hTf]
    simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, lineSideAct_eq, sideAct_tprod, hTf]
    -- only the factor in the leg `p` varies with the summand
    set F := update (update f p (if a then f q * (x * f p) else f p * (x * f q))) q 1
    have hsum : ∑ i ∈ (ℛ k y).index, (if a then
          f q * antipode k ((ℛ k y).left i) *
            (x * (antipode k (antipode k ((ℛ k y).right i)) * f p))
        else f p * antipode k ((ℛ k y).right i) *
            (x * (antipode k (antipode k ((ℛ k y).left i)) * f q))) =
        counit (R := k) y • F p := by
      subst hx
      cases a
      · simp only [Bool.false_eq_true, if_false, one_mul, F, update_of_ne hpq, update_self]
        simp only [mul_assoc (f p), ← Finset.mul_sum, ← mul_assoc (antipode k ((ℛ k y).right _)),
          ← antipode_mul_antidistrib, ← Finset.sum_mul, ← map_sum, sum_antipode_mul_eq_smul]
        simp [antipode_one]
      · simp only [if_true, F, update_of_ne hpq, update_self]
        simp only [mul_assoc (f q), ← mul_assoc (antipode k g), hcancel, ← Finset.mul_sum,
          ← mul_assoc (antipode k ((ℛ k y).left _)), ← Finset.sum_mul, sum_antipode_mul_eq_smul]
        simp
    conv_rhs => rw [← update_eq_self p F, ← MultilinearMap.map_update_smul, ← hsum,
      MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (funext fun j ↦ ?_)
    rcases eq_or_ne j q with rfl | hjq
    · simp [F, hpq.symm]
    · rcases eq_or_ne j p with rfl | hjp
      · cases a <;> simp [hpq, hpq.symm, mul_assoc]
      · cases a <;> simp [F, hjp, hjq]
  have hmap := intertwines_lineAct (T := T) (bot := bot) (A := A) (C := C)
    (Prod.map (update id q p) id) (M := [(p, a), (q, !a)]) (M' := [])
    (fun e he ↦ hside e (hbot e he).1 (hbot e he).2)
    (fun e he ↦ hline e (hAC e he).1 (hAC e he).2) hmid
  rw [List.map_append]
  exact (hv.map (by simpa using hmap) :)

/-- Vertical strands fix the unit. -/
theorem isLineFixed_one : ∀ {L : List (Fin N × Bool)}, (L.map Prod.fst).Nodup →
    IsLineFixed (k := k) (H := H) (L.map (Prod.map id Bool.not)) L 1
  | [], _ => fun y ↦ by simp [lineAct, Algebra.algebraMap_eq_smul_one]
  | (c, b) :: L, hL => fun y ↦ by
    rw [List.map_cons, List.nodup_cons] at hL
    have ih := isLineFixed_one hL.2
    have hc : ∀ x z, Commute (lineAct (H := H) (L.map (Prod.map id Bool.not)) L x)
        (convAct (lineSideAct (k := k) (c, b)) z) := fun x z ↦ by
      rw [lineAct, (ℛ k x).convMul_apply]
      refine Commute.sum_left _ _ _ fun i _ ↦ Commute.mul_left ?_ ?_ <;>
        refine (commute_prod _ _ _ (fun e he z' ↦ ?_) _).symm
      · change Commute (lineSideAct (c, b) z) (sideAct (k := k) e z')
        rw [lineSideAct_eq]
        refine commute_sideAct (fun h ↦ ?_) _ _
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        exact hL.1 (List.mem_map.2 ⟨e', he', (Prod.ext_iff.1 h).1.symm⟩)
      · refine commute_lineSideAct (fun h ↦ ?_) _ _
        exact hL.1 (List.mem_map.2 ⟨e, List.mem_reverse.1 he, by rw [← h]⟩)
    have hsplit : lineAct (k := k) (H := H) (((c, b) :: L).map (Prod.map id Bool.not)) ((c, b) :: L) =
        convAct (sideAct (k := k) (H := H) (c, !b)) *
          (lineAct (L.map (Prod.map id Bool.not)) L *
            convAct (lineSideAct (k := k) (H := H) (c, b))) := by
      simp [lineAct, mul_assoc]
    rw [hsplit, mul_apply_congr _ (mul_apply_of_fixed hc ih) y, (ℛ k y).convMul_apply,
      LinearMap.sum_apply]
    cases b
    · simp only [Bool.not_false, Module.End.mul_apply, AlgHom.toLinearMap_apply, sideAct_true,
        lineSideAct_false, one_mul, ← map_mul, ← map_sum, sum_mul_antipode_eq_smul]
      simp
    · simp only [Bool.not_true, Module.End.mul_apply, AlgHom.toLinearMap_apply, sideAct_false,
        lineSideAct_true, mul_one, ← map_mul, ← antipode_mul_antidistrib, ← map_sum,
        sum_mul_antipode_eq_smul]
      simp [antipode_one]

end Canon.LegActions

end
