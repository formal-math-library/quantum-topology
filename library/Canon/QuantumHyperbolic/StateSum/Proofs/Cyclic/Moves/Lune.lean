/-
The lune move and the cyclic state sum.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.ChargeShift
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Lifts
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.TwoThree
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Passes
import Canon.RelativeModular.Spherical.StateSum.Proofs.Moves.Lune

/-!
# The lune move and the cyclic state sum

A charge before a lune move is first shifted by a multiple of the vector of one copy of the split
edge, so that the two tetrahedra have opposite charges on the first two types.  In the listings of
an order that lists the four vertices increasingly the lune relation of the reduced weights then
contracts the two tetrahedra to the powers of the roots of the split edge and of the edge that
disappears, which the normalisation takes up.  A lift after the move is one before it when the
stars after the move are connected, as the two triangles at the split edge then have one sign.

## Main results

* `SpineCalculus.TetComplex.Lune.cyclicSum_eq`: the local identity inside the state sum.
* `SpineCalculus.TetComplex.Lune.restrict`: the decoration read after the move.
* `SpineCalculus.TetComplex.Lune.isLift_small`, `isLift_big`: lifts across the move.
* `SpineCalculus.TetComplex.Lune.passes_small`, `passes_big`:
  charges pass in both directions with equal sums.
-/

noncomputable section

open Finset QuantumHyperbolic
open scoped Classical

namespace SpineCalculus.TetComplex.Lune

open Dilogarithm

variable {K K' : TetComplex} (m : K.Lune K') {ℓ : K.Tet → Equiv.Perm (Fin 4)}
  {ℓ' : K'.Tet → Equiv.Perm (Fin 4)}

/-- Kept tetrahedra are listed alike by rank. -/
theorem rankOrder_kept (rk' : K'.Vertex ↪ ℕ) (t : K'.Tet) :
    K.rankOrder (m.rank rk') (m.tet (.inl t)) = K'.rankOrder rk' t :=
  (K'.rankOrder_eq _ fun a b hab => by
    simpa [m.vertex_kept] using
      (K.strictMono_rankOrder (m.rank rk') (m.tet (.inl t)) hab)).symm

section Listed

variable (hold : ∀ j, ℓ (m.tet (.inr j)) = m.order j)
  (hkept : ∀ t, ℓ (m.tet (.inl t)) = ℓ' t)

include hkept in
/-- The edges of the kept tetrahedra by places. -/
theorem listEdge_kept (t : K'.Tet) {p q : Fin 4} (h : p ≠ q) :
    ∃ x, K.listEdge ℓ (m.tet (.inl t)) p q = m.edge (.inl x) ∧
      K'.listEdge ℓ' t p q = m.edgeMerge x := by
  obtain ⟨x, hx, hx'⟩ := m.edge_kept t (ℓ' t p) (ℓ' t q) ((ℓ' t).injective.ne h)
  exact ⟨x, by rw [listEdge, hkept, hx], hx'⟩

include hold in
/-- The edges of the two tetrahedra by places. -/
theorem listEdge_old (j : Fin 2) {p q : Fin 4} (h : p < q) :
    K.listEdge ℓ (m.tet (.inr j)) p q = m.edge (luneEdge m.rim j p q) := by
  rw [listEdge, hold, m.edge_old j p q h]

variable {R : Type*} [CommRing R]

include hold hkept in
/-- Values on the merged edges, `0` on the edge that disappears, pair with opposite values on the
two tetrahedra as they do after the move, up to twice the value on the split edge. -/
theorem edgePairing_merge (T : K.Tet → Fin 3 → R) (T' : K'.Tet → Fin 3 → R)
    (hT : ∀ t, T (m.tet (.inl t)) = T' t)
    (hA : T (m.tet (.inr 1)) 0 = -T (m.tet (.inr 0)) 0)
    (hB : T (m.tet (.inr 1)) 1 = -T (m.tet (.inr 0)) 1)
    (hC : T (m.tet (.inr 1)) 2 = 2 - T (m.tet (.inr 0)) 2) (f : K'.Edge → R) :
    K.edgePairing ℓ T (Sum.elim (f ∘ m.edgeMerge) 0 ∘ m.edge.symm) =
      K'.edgePairing ℓ' T' f + 2 * f (m.rim 0 2) := by
  have hk : ∀ t i, K.typeValue ℓ (Sum.elim (f ∘ m.edgeMerge) 0 ∘ m.edge.symm) (m.tet (.inl t)) i =
      K'.typeValue ℓ' f t i := fun t i => by
    have h : ∀ p q : Fin 4, p ≠ q → Sum.elim (f ∘ m.edgeMerge) 0
        (m.edge.symm (K.listEdge ℓ (m.tet (.inl t)) p q)) = f (K'.listEdge ℓ' t p q) :=
      fun p q hpq => by
      obtain ⟨x, hx, hx'⟩ := m.listEdge_kept hkept t hpq
      simp [hx, hx']
    fin_cases i <;> simp [typeValue, oppositePair, h]
  simp only [edgePairing, ← m.tet.sum_comp, Fintype.sum_sum_type, hT, hk]
  congr 1
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul, typeValue_zero, typeValue_one,
    typeValue_two]
  simp (disch := decide) only [m.listEdge_old hold, hA, hB, hC]
  simp [luneEdge, edgeMerge]
  ring

variable {N : ℕ}

include hold hkept in
/-- The totals of a charge before the move in terms of the values after it. -/
theorem edgePairing_total {c : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c)
    (T' : K'.Tet → Fin 3 → ZMod N) (hT : ∀ t, K.typeCharge ℓ c (m.tet (.inl t)) = T' t)
    (hA : K.typeCharge ℓ c (m.tet (.inr 1)) 0 = -K.typeCharge ℓ c (m.tet (.inr 0)) 0)
    (hB : K.typeCharge ℓ c (m.tet (.inr 1)) 1 = -K.typeCharge ℓ c (m.tet (.inr 0)) 1)
    (hC : K.typeCharge ℓ c (m.tet (.inr 1)) 2 = 2 - K.typeCharge ℓ c (m.tet (.inr 0)) 2)
    (f : K'.Edge → ZMod N) :
    ∑ e, (if m.edge (.inl (.inl e)) ∈ K.link then 0 else 2) * f e +
        (if m.edge (.inl (.inr ())) ∈ K.link then 0 else 2) * f (m.rim 0 2) =
      K'.edgePairing ℓ' T' f + 2 * f (m.rim 0 2) := by
  rw [← m.edgePairing_merge hold hkept (K.typeCharge ℓ c) T' hT hA hB hC f, edgePairing_eq_sum]
  simp only [hc.edgePairing_single, smul_eq_mul, ← m.edge.sum_comp, Fintype.sum_sum_type,
    Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, sum_const_zero, add_zero, edgeMerge, id, Fintype.sum_unique]

include hold hkept in
/-- The pairing with the indicator of the edge that disappears sees the third types only. -/
theorem edgePairing_axis (T : K.Tet → Fin 3 → ZMod N) :
    K.edgePairing ℓ T (fun x => if x = m.edge (.inr ()) then (1 : ZMod N) else 0) =
      T (m.tet (.inr 0)) 2 + T (m.tet (.inr 1)) 2 := by
  have hk : ∀ t i, K.typeValue ℓ (fun x => if x = m.edge (.inr ()) then (1 : ZMod N) else 0)
      (m.tet (.inl t)) i = 0 := fun t i => by
    have h : ∀ p q : Fin 4, p ≠ q →
        K.listEdge ℓ (m.tet (.inl t)) p q ≠ m.edge (.inr ()) := fun p q hpq => by
      obtain ⟨x, hx, -⟩ := m.listEdge_kept hkept t hpq
      simp [hx]
    fin_cases i <;> simp [typeValue, oppositePair, h]
  simp only [edgePairing, ← m.tet.sum_comp, Fintype.sum_sum_type, hk, smul_zero, sum_const_zero,
    zero_add]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, typeValue_zero, typeValue_one, typeValue_two]
  simp (disch := decide) only [m.listEdge_old hold]
  simp [luneEdge]

include hold hkept in
/-- A charge before the move with opposite values on the two tetrahedra gives one after it. -/
theorem exists_charge_small {c : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c)
    (hA : K.typeCharge ℓ c (m.tet (.inr 1)) 0 = -K.typeCharge ℓ c (m.tet (.inr 0)) 0)
    (hB : K.typeCharge ℓ c (m.tet (.inr 1)) 1 = -K.typeCharge ℓ c (m.tet (.inr 0)) 1) :
    ∃ c', K'.IsChargeMod N c' ∧
      ∀ t, K.typeCharge ℓ c (m.tet (.inl t)) = K'.typeCharge ℓ' c' t := by
  set T := K.typeCharge ℓ c
  let T' : K'.Tet → Fin 3 → ZMod N := fun t => T (m.tet (.inl t))
  refine ⟨K'.ofTypeCharge ℓ' T',
    isChargeMod_ofTypeCharge (fun t => hc.sum_typeCharge (m.tet (.inl t))) fun e => ?_,
    fun t => by rw [typeCharge_ofTypeCharge]⟩
  have hC : T (m.tet (.inr 1)) 2 = 2 - T (m.tet (.inr 0)) 2 := by
    linear_combination (hc.sum_typeCharge (ℓ := ℓ) (m.tet (.inr 0)))
      + (hc.sum_typeCharge (ℓ := ℓ) (m.tet (.inr 1))) - hA - hB
  have h := m.edgePairing_total hold hkept hc T' (fun _ => rfl) hA hB hC
    (fun x => if x = e then (1 : ZMod N) else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at h
  rcases eq_or_ne e (m.rim 0 2) with rfl | he
  · have hl := m.link_merge
    have hn := m.link_once
    simp only [if_true] at h
    by_cases p : m.edge (.inl (.inl (m.rim 0 2))) ∈ K.link
    · have q : m.edge (.inl (.inr ())) ∉ K.link := fun q => hn ⟨p, q⟩
      simp [p, q, hl] at h ⊢
      linear_combination h
    · by_cases q : m.edge (.inl (.inr ())) ∈ K.link <;> simp [p, q, hl] at h ⊢ <;>
        first | linear_combination h | linear_combination -h
  · simp only [if_neg he.symm, add_zero, ← m.link_kept e he] at h
    exact h.symm

include hold hkept in
/-- A charge after the move gives one before it, with opposite values on the two tetrahedra. -/
theorem exists_charge_big {c' : K'.Tet → Fin 4 → Fin 4 → ZMod N} (hc' : K'.IsChargeMod N c') :
    ∃ c, K.IsChargeMod N c ∧
      K.typeCharge ℓ c (m.tet (.inr 1)) 0 = -K.typeCharge ℓ c (m.tet (.inr 0)) 0 ∧
      K.typeCharge ℓ c (m.tet (.inr 1)) 1 = -K.typeCharge ℓ c (m.tet (.inr 0)) 1 ∧
      ∀ t, K.typeCharge ℓ c (m.tet (.inl t)) = K'.typeCharge ℓ' c' t := by
  set T' := K'.typeCharge ℓ' c'
  let ind : K.Edge → K.Edge → ZMod N := fun z x => if x = z then 1 else 0
  let z₁ := m.edge (.inl (.inl (m.rim 0 2)))
  let z₂ := m.edge (.inl (.inr ()))
  let tgt : K.Edge → ZMod N := fun z => if z ∈ K.link then 0 else 2
  let S : ZMod N := K.edgePairing ℓ (Sum.elim T' (fun _ _ => 0) ∘ m.tet.symm) (ind z₁)
  let C : ZMod N := tgt z₁ - S
  let T : K.Tet → Fin 3 → ZMod N :=
    Sum.elim T' ![![0, 1 - C, C], ![0, -(1 - C), 2 - C]] ∘ m.tet.symm
  have hT : ∀ t, T (m.tet (.inl t)) = T' t := fun t => by simp [T]
  have hA : T (m.tet (.inr 1)) 0 = -T (m.tet (.inr 0)) 0 := by simp [T]
  have hB : T (m.tet (.inr 1)) 1 = -T (m.tet (.inr 0)) 1 := by simp [T]
  have hC : T (m.tet (.inr 1)) 2 = 2 - T (m.tet (.inr 0)) 2 := by simp [T]
  have hs : ∀ t, T t 0 + T t 1 + T t 2 = 1 := fun t => by
    obtain ⟨t | j, rfl⟩ := m.tet.surjective t
    · rw [hT]; exact hc'.sum_typeCharge t
    · fin_cases j <;> simp [T]
      ring
  refine ⟨K.ofTypeCharge ℓ T, isChargeMod_ofTypeCharge hs ?_,
    by rw [typeCharge_ofTypeCharge]; exact ⟨hA, hB, hT⟩⟩
  have hm := m.edgePairing_merge hold hkept T T' hT hA hB hC
  have hz₁ : K.edgePairing ℓ T (ind z₁) = tgt z₁ := by
    have h : K.edgePairing ℓ T (ind z₁) = S + C := by
      simp only [S, edgePairing, ← m.tet.sum_comp, Fintype.sum_sum_type, hT, Function.comp_apply,
        Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, zero_smul, sum_const_zero, add_zero]
      congr 1
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, typeValue_zero, typeValue_one,
        typeValue_two]
      simp (disch := decide) only [m.listEdge_old hold]
      simp [T, ind, z₁, luneEdge]
      split_ifs <;> ring
    rw [h]
    simp [C]
  intro z
  obtain ⟨(e | ⟨⟩) | ⟨⟩, rfl⟩ := m.edge.surjective z
  · rcases eq_or_ne e (m.rim 0 2) with rfl | he
    · exact hz₁
    · have h := hm (fun x => if x = e then (1 : ZMod N) else 0)
      rw [hc'.edgePairing_single, if_neg he.symm, mul_zero, add_zero,
        if_congr (m.link_kept e he) rfl rfl] at h
      rw [← h]
      refine congrArg _ (funext fun x => ?_)
      obtain ⟨(x | ⟨⟩) | ⟨⟩, rfl⟩ := m.edge.surjective x <;>
        simp [edgeMerge, he.symm]
      congr
  · have h := hm (fun x => if x = m.rim 0 2 then (1 : ZMod N) else 0)
    have hsum : K.edgePairing ℓ T (Sum.elim ((fun x => if x = m.rim 0 2 then (1 : ZMod N) else 0) ∘
        m.edgeMerge) 0 ∘ m.edge.symm) =
        K.edgePairing ℓ T (ind z₁) + K.edgePairing ℓ T (ind z₂) := by
      rw [edgePairing_eq_sum (c := T)]
      simp only [smul_eq_mul, ← m.edge.sum_comp, Fintype.sum_sum_type, Function.comp_apply,
        Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        sum_const_zero, add_zero, Fintype.sum_unique]
      rw [Fintype.sum_eq_single (m.rim 0 2) fun x hx => by simp [edgeMerge, hx]]
      simp [edgeMerge, ind, z₁, z₂]
    rw [hsum, hz₁, hc'.edgePairing_single, if_pos rfl, mul_one] at h
    simp only [ind, z₂, tgt, z₁] at h
    have hl := m.link_merge
    have hn := m.link_once
    by_cases p : m.edge (.inl (.inl (m.rim 0 2))) ∈ K.link
    · have q : m.edge (.inl (.inr ())) ∉ K.link := fun q => hn ⟨p, q⟩
      simp [p, q, hl] at h ⊢
      linear_combination h
    · by_cases q : m.edge (.inl (.inr ())) ∈ K.link <;> simp [p, q, hl] at h ⊢ <;>
        linear_combination h
  · rw [m.edgePairing_axis hold hkept, if_neg m.axis_notMem, hC]
    ring

variable [NeZero N]

include hold hkept in
/-- A charge before the move can be shifted so that the two tetrahedra get opposite values. -/
theorem exists_opposite_charge (hN : Odd N) (hℓ : K.IsListing ℓ) (r : K.Edge → ℂ)
    {c : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c) :
    ∃ d, K.IsChargeMod N d ∧
      K.typeCharge ℓ d (m.tet (.inr 1)) 0 = -K.typeCharge ℓ d (m.tet (.inr 0)) 0 ∧
      K.typeCharge ℓ d (m.tet (.inr 1)) 1 = -K.typeCharge ℓ d (m.tet (.inr 0)) 1 ∧
      ∀ q, RootEq N (K.cyclicSum N ℓ r q d) (K.cyclicSum N ℓ r q c) := by
  set T := K.typeCharge ℓ c
  let v := half N * (T (m.tet (.inr 0)) 0 + T (m.tet (.inr 1)) 0)
  obtain ⟨d, hd, hT, h⟩ := exists_charge_shift hN hℓ r hc
    (fun x => if x = m.edge (.inl (.inr ())) then v else 0)
  have h2 := half_mul_two hN
  have hax := hc.edgePairing_single (ℓ := ℓ) (m.edge (.inr ()))
  rw [m.edgePairing_axis hold hkept, if_neg m.axis_notMem] at hax
  have s0 := hc.sum_typeCharge (ℓ := ℓ) (m.tet (.inr 0))
  have s1 := hc.sum_typeCharge (ℓ := ℓ) (m.tet (.inr 1))
  have sgn : ∀ j, K.listSign ℓ N (m.tet (.inr j)) = if j = 0 then 1 else -1 := fun j => by
    rw [listSign_eq, hold, m.sign_order]
    split_ifs <;> simp
  refine ⟨d, hd, ?_, ?_, h⟩ <;>
  · simp only [hT, Pi.add_apply, edgeVector_zero, edgeVector_one, typeValue_zero, typeValue_one,
      typeValue_two, sgn]
    simp (disch := decide) only [m.listEdge_old hold]
    simp [luneEdge]
    first
      | linear_combination -(T (m.tet (.inr 0)) 0 + T (m.tet (.inr 1)) 0) * h2
      | linear_combination (T (m.tet (.inr 0)) 0 + T (m.tet (.inr 1)) 0) * h2 + s0 + s1 - hax

include hold hkept in
/-- **The cyclic state sum across a lune move** for opposite charges on the two tetrahedra, in
listings of the four vertices in increasing order, the roots of the two tetrahedra equal. -/
theorem cyclicSum_eq (hN : Odd N) {r' : K'.Edge → ℂ} {r : K.Edge → ℂ}
    (hr : ∀ x, r (m.edge (.inl x)) = r' (m.edgeMerge x)) {q : K.Tet → Fin 3 → ℂ}
    {q' : K'.Tet → Fin 3 → ℂ} (hqk : ∀ t, q (m.tet (.inl t)) = q' t)
    (hq01 : q (m.tet (.inr 1)) = q (m.tet (.inr 0)))
    (hsum : q (m.tet (.inr 0)) 0 ^ N + q (m.tet (.inr 0)) 1 ^ N + q (m.tet (.inr 0)) 2 ^ N = 0)
    (hne : ∀ i, q (m.tet (.inr 0)) i ≠ 0)
    (hq2 : q (m.tet (.inr 0)) 2 ^ 2 = (r' (m.rim 0 2) * r (m.edge (.inr ()))) ^ 2)
    {c : K.Tet → Fin 4 → Fin 4 → ZMod N} {c' : K'.Tet → Fin 4 → Fin 4 → ZMod N}
    (hA : K.typeCharge ℓ c (m.tet (.inr 1)) 0 = -K.typeCharge ℓ c (m.tet (.inr 0)) 0)
    (hB : K.typeCharge ℓ c (m.tet (.inr 1)) 1 = -K.typeCharge ℓ c (m.tet (.inr 0)) 1)
    (hT : ∀ t, K.typeCharge ℓ c (m.tet (.inl t)) = K'.typeCharge ℓ' c' t) :
    K.cyclicSum N ℓ r q c = K'.cyclicSum N ℓ' r' q' c' := by
  set a := r' (m.rim 0 2)
  set b := r (m.edge (.inr ()))
  set f : ℂ := (a * b) ^ (2 * (N / 2)) with hf
  have hqf : q (m.tet (.inr 0)) 2 ^ (2 * (N / 2)) = f := by rw [pow_mul, hq2, ← pow_mul]
  obtain ⟨hloc, -⟩ := reducedEntry_orthogonal hN
    (P := Equiv.Perm.sign (ℓ (m.tet (.inr 0))) = 1) (P' := Equiv.Perm.sign (ℓ (m.tet (.inr 1))) = 1)
    (by rw [hold, hold, m.sign_order, m.sign_order]; decide) hsum hne
    (K.typeCharge ℓ c (m.tet (.inr 0)) 0) (K.typeCharge ℓ c (m.tet (.inr 0)) 1)
  choose y hy hy' using m.face_kept
  let g : K'.Tet → (K'.Face ⊕ Fin 2 → ZMod N) → ℂ := fun t τ =>
    reducedEntry N (Equiv.Perm.sign (ℓ' t) = 1) (q' t)
      (K'.typeCharge ℓ' c' t 0) (K'.typeCharge ℓ' c' t 1) (τ (y t (ℓ' t 3))) (τ (y t (ℓ' t 1)))
      (τ (y t (ℓ' t 2))) (τ (y t (ℓ' t 0)))
  have hk : ∀ (t : K'.Tet) (τ : K'.Face ⊕ Fin 2 → ZMod N) (ρ : Fin 2 → ZMod N),
      K.cyclicWeight N ℓ q c (Sum.elim τ ρ ∘ m.face.symm) (m.tet (.inl t)) = g t τ := by
    intro t τ ρ
    have e0 := congrFun (hT t) 0
    have e1 := congrFun (hT t) 1
    simp only [typeCharge, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    simp only [g, cyclicWeight, hqk, listFace, Function.comp_apply, typeCharge,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hkept] at e0 e1 ⊢
    simp only [hy, e0, e1, Equiv.symm_apply_apply, Sum.elim_inl]
  have hk' : ∀ (t : K'.Tet) (τ : K'.Face → ZMod N),
      g t (τ ∘ m.faceMerge) = K'.cyclicWeight N ℓ' q' c' τ t := fun t τ => by
    simp [g, cyclicWeight, listFace, hy', faceMerge, typeCharge]
  have hin : ∀ τ : K'.Face ⊕ Fin 2 → ZMod N,
      ∑ ρ : Fin 2 → ZMod N, ∏ j, K.cyclicWeight N ℓ q c (Sum.elim τ ρ ∘ m.face.symm)
        (m.tet (.inr j)) =
      if τ (.inl (m.outer 1)) = τ (.inr 1) ∧ τ (.inl (m.outer 0)) = τ (.inr 0) then f else 0 := by
    intro τ
    rw [← Fintype.piFinset_univ, sum_piFinset_fin_two, ← hqf,
      ← hloc (τ (.inl (m.outer 1))) (τ (.inl (m.outer 0))) (τ (.inr 1)) (τ (.inr 0)), sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [Fin.prod_univ_two, cyclicWeight, listFace, hold, m.face_old, Function.comp_apply,
      Equiv.symm_apply_apply, hq01]
    simp only [typeCharge, Matrix.cons_val_zero, Matrix.cons_val_one, hold] at hA hB ⊢
    simp [luneFace, hA, hB]
  have hcontr : K.cyclicContraction N ℓ q c = f * K'.cyclicContraction N ℓ' q' c' := by
    rw [cyclicContraction, ← Fintype.piFinset_univ, sum_piFinset_sumEquiv m.face]
    simp only [Fintype.piFinset_univ, ← m.tet.prod_comp, Fintype.prod_sum_type, hk, ← mul_sum, hin]
    rw [← Fintype.piFinset_univ, sum_piFinset_sumEquiv (Equiv.refl (K'.Face ⊕ Fin 2)),
      Fintype.piFinset_univ, Fintype.piFinset_univ, cyclicContraction, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [Fintype.sum_eq_single (fun i => τ (m.outer i))]
    · have hι : Sum.elim τ (fun i => τ (m.outer i)) ∘ (Equiv.refl (K'.Face ⊕ Fin 2)).symm =
          τ ∘ m.faceMerge := funext fun x => by rcases x with x | x <;> rfl
      rw [hι, if_pos ⟨rfl, rfl⟩, mul_comm]
      simp only [hk']
    · intro υ hυ
      rw [if_neg, mul_zero]
      rintro ⟨h1, h0⟩
      exact hυ (funext fun i => by fin_cases i; exacts [h0.symm, h1.symm])
  have hprod : ∏ e ∈ univ.filter (· ∉ K.link), r e ^ (2 * (N / 2)) =
      f * ∏ e ∈ univ.filter (· ∉ K'.link), r' e ^ (2 * (N / 2)) := by
    have hu : ∀ g : Unit → ℂ, ∏ i, g i = g () := fun g => Fintype.prod_unique g
    rw [prod_filter, prod_filter, ← m.edge.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type,
      hu, hu, ← mul_prod_erase _ _ (mem_univ (m.rim 0 2)),
      ← mul_prod_erase _ (fun e => if e ∉ K'.link then r' e ^ (2 * (N / 2)) else 1)
        (mem_univ (m.rim 0 2)),
      prod_congr rfl (g := fun e => if e ∉ K'.link then r' e ^ (2 * (N / 2)) else 1) fun e he => by
        rw [hr, if_congr (not_congr (m.link_kept e (ne_of_mem_erase he)).symm) rfl rfl]; rfl]
    simp only [hr, edgeMerge, Sum.elim_inl, Sum.elim_inr, id, if_pos,
      m.axis_notMem, not_false_iff, hf, mul_pow]
    have hl := m.link_merge
    have hn := m.link_once
    by_cases p : m.edge (.inl (.inl (m.rim 0 2))) ∈ K.link
    · have q : m.edge (.inl (.inr ())) ∉ K.link := fun q => hn ⟨p, q⟩
      simp [p, q, hl, a, b]
      ring
    · by_cases q : m.edge (.inl (.inr ())) ∈ K.link <;> simp [p, q, hl, a, b] <;> ring
  have hf0 : f ≠ 0 := by
    rw [← hqf]; exact pow_ne_zero _ (hne 2)
  simp only [cyclicSum, Fintype.card_congr m.vertexMap, hprod, hcontr, mul_inv]
  field_simp

end Listed

section Decoration

/-- A decoration gives the two copies of the edge `02` one value at their ends. -/
theorem value_rim (D : K.Decoration) {u : K.Vertex}
    (hu : u ∈ K.ends (m.edge (.inl (.inr ())))) :
    D.value (m.edge (.inl (.inr ()))) u = D.value (m.edge (.inl (.inl (m.rim 0 2)))) u := by
  have h0 := m.ends_old 0 0 2 (by decide)
  have h1 := m.ends_old 1 0 2 (by decide)
  simp [luneEdge] at h0 h1
  have hp : D.value (m.edge (.inl (.inr ()))) (m.point 0) =
      D.value (m.edge (.inl (.inl (m.rim 0 2)))) (m.point 0) := by
    have h := fun j => D.value_mul (m.tet (.inr j)) (m.order j 0) (m.order j 1) (m.order j 2)
      ((m.order j).injective.ne (by decide)) ((m.order j).injective.ne (by decide))
      ((m.order j).injective.ne (by decide))
    simp (disch := decide) only [m.edge_old, m.vertex_old] at h
    have k0 := h 0
    have k1 := h 1
    simp [luneEdge] at k0 k1
    rw [k1, ← k0]
  rw [h1, Sym2.mem_iff] at hu
  rcases hu with rfl | rfl
  · exact hp
  · rw [D.value_inv _ _ _ h1, D.value_inv _ _ _ h0, hp]

/-- A kept tetrahedron reads the value of an edge after the move as before it. -/
theorem value_kept (D : K.Decoration) (t : K'.Tet) {a b : Fin 4} (h : a ≠ b) :
    D.value (m.edge (.inl (.inl (K'.edge t a b)))) (K.vertex (m.tet (.inl t)) a) =
      D.value (K.edge (m.tet (.inl t)) a b) (K.vertex (m.tet (.inl t)) a) := by
  obtain ⟨x, hx, hx'⟩ := m.edge_kept t a b h
  rw [hx, hx']
  rcases x with x | ⟨⟩
  · rfl
  · exact (m.value_rim D (by rw [← hx, K.ends_edge _ a b h]; exact Sym2.mem_mk_left _ _)).symm

/-- The decoration read after the move. -/
def restrict (D : K.Decoration) : K'.Decoration where
  value e v := D.value (m.edge (.inl (.inl e))) (m.vertexMap.symm v)
  value_inv e u v h := by
    refine D.value_inv _ _ _ (Sym2.map.injective m.vertexMap.injective ?_)
    rw [← m.ends_kept]
    simpa [edgeMerge] using h
  value_mul t a b c hab hbc hac := by
    simp only [m.vertex_kept, Equiv.symm_apply_apply, m.value_kept D t hac, m.value_kept D t hab,
      m.value_kept D t hbc]
    exact D.value_mul _ a b c hab hbc hac
  point v := D.point (m.vertexMap.symm v)

/-- The restriction keeps the squared brackets. -/
theorem sqBracket_restrict (D : K.Decoration) (e : K'.Edge) :
    (m.restrict D).sqBracket e = D.sqBracket (m.edge (.inl (.inl e))) := by
  obtain ⟨⟨u, v⟩, h⟩ : ∃ p : K.Vertex × K.Vertex, K.ends (m.edge (.inl (.inl e))) = s(p.1, p.2) :=
    Sym2.ind (fun u v => ⟨(u, v), rfl⟩) (K.ends (m.edge (.inl (.inl e))))
  have h' : K'.ends e = s(m.vertexMap u, m.vertexMap v) := by
    simpa [edgeMerge, h] using m.ends_kept (.inl e)
  rw [D.sqBracket_eq h, (m.restrict D).sqBracket_eq h']
  simp [restrict]

/-- The carried vectors of the restriction are those before the move. -/
theorem carriedPoint_restrict (D : K.Decoration) (t : K'.Tet) (i c : Fin 4) :
    (m.restrict D).carriedPoint t i c = D.carriedPoint (m.tet (.inl t)) i c := by
  unfold Decoration.carriedPoint
  rcases eq_or_ne i c with rfl | hic
  · simp [restrict, m.vertex_kept]
  · simp [restrict, m.vertex_kept, hic, m.value_kept D t hic]

/-- The outer faces of the first tetrahedron are glued to kept tetrahedra. -/
theorem exists_kept_otherSide {a : Fin 4} (ha : a = 1 ∨ a = 3) :
    ∃ (t : K'.Tet) (φ : Equiv.Perm (Fin 4)),
      (∀ b, b ≠ m.order 0 a →
        K.vertex (m.tet (.inl t)) (φ b) = K.vertex (m.tet (.inr 0)) b) ∧
      ∀ b c, b ≠ c → b ≠ m.order 0 a → c ≠ m.order 0 a →
        K.edge (m.tet (.inl t)) (φ b) (φ c) = K.edge (m.tet (.inr 0)) b c := by
  obtain ⟨u, φ, hne, hface, hv, he⟩ := exists_otherSide K (m.tet (.inr 0)) (m.order 0 a)
  obtain ⟨t | j, rfl⟩ := m.tet.surjective u
  · exact ⟨t, φ, hv, he⟩
  exfalso
  have hp : ∀ p, p ≠ a → φ (m.order 0 p) = m.order j p := fun p hp => by
    refine K.vertex_injective (m.tet (.inr j)) ?_
    rw [hv _ ((m.order 0).injective.ne hp), m.vertex_old, m.vertex_old]
  have hφa : φ (m.order 0 a) = m.order j a := by
    obtain ⟨q, hq⟩ := (m.order j).surjective (φ (m.order 0 a))
    rcases eq_or_ne q a with rfl | hqa
    · exact hq.symm
    · exact absurd ((m.order 0).injective (φ.injective ((hp q hqa).trans hq))) hqa
  rw [hφa] at hne hface
  rw [m.face_old, m.face_old, m.face.apply_eq_iff_eq] at hface
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
  · exact hne rfl
  · rcases ha with rfl | rfl <;> simp [luneFace] at hface

variable {N : ℕ} [NeZero N] {D : K.Decoration} {D' : K'.Decoration}

include m in
/-- A decoration of the smaller side with the brackets of a full one of the bigger side is
full. -/
theorem isFull_of_sqBracket_eq (hD : D.IsFull)
    (hDD' : ∀ x, D.sqBracket (m.edge (.inl x)) = D'.sqBracket (m.edgeMerge x)) : D'.IsFull :=
  fun e => by
    have h := hDD' (.inl e)
    simp only [edgeMerge, Sum.elim_inl, id] at h
    exact h ▸ hD _

/-- A lift before the move gives one after it. -/
theorem isLift_small (hDD' : ∀ x, D.sqBracket (m.edge (.inl x)) = D'.sqBracket (m.edgeMerge x))
    {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V) : D'.IsLift (V ∘ m.vertexMap.symm) := by
  intro t a b hab
  obtain ⟨x, hx, hx'⟩ := m.edge_kept t a b hab
  simp only [Function.comp_apply, m.vertex_kept, Equiv.symm_apply_apply, hV _ a b hab, hx, hDD']
  exact congrArg D'.sqBracket hx'.symm

/-- A lift after the move gives one before it, if the stars after the move are connected. -/
theorem isLift_big (hD : D.IsFull)
    (hDD' : ∀ x, D.sqBracket (m.edge (.inl x)) = D'.sqBracket (m.edgeMerge x))
    (hK' : K'.HasConnectedStars) {V' : K'.Vertex → Fin 2 → ℂ} (hV' : D'.IsLift V') :
    D.IsLift (V' ∘ m.vertexMap) := by
  set V := V' ∘ m.vertexMap with hVdef
  have hend : ∀ x u v, K.ends (m.edge (.inl x)) = s(u, v) →
      det2 (V u) (V v) ^ 2 = D.sqBracket (m.edge (.inl x)) := fun x u v h => by
    rw [hDD']
    exact hV'.sq_det2_ends (by rw [m.ends_kept, h, Sym2.map_mk])
  have hlift : (m.restrict D).IsLift V' := fun t a b hab => by
    rw [hV' t a b hab, m.sqBracket_restrict, hDD']
    rfl
  have hfull : (m.restrict D).IsFull := fun e => by
    rw [m.sqBracket_restrict]
    exact hD _
  let W : Fin 4 → Fin 2 → ℂ := fun p =>
    D.carriedPoint (m.tet (.inr 0)) (m.order 0 0) (m.order 0 p)
  let U : Fin 4 → Fin 2 → ℂ := fun p => V (m.point p)
  have hW : ∀ p q, p < q → det2 (W p) (W q) ^ 2 = D.sqBracket (m.edge (luneEdge m.rim 0 p q)) :=
    fun p q h => by
      rw [D.sq_det2_carriedPoint _ _ ((m.order 0).injective.ne h.ne), m.edge_old 0 p q h]
  have hU : ∀ p q, p < q → (p, q) ≠ (1, 3) →
      det2 (U p) (U q) ^ 2 = D.sqBracket (m.edge (luneEdge m.rim 0 p q)) := fun p q h hpq => by
    have e := m.ends_old 0 p q h
    rw [luneEdge, if_neg hpq, if_neg (by simp)] at e ⊢
    exact hend _ _ _ e
  have hsign : triangleSign W U 0 1 2 = triangleSign W U 0 2 3 := by
    obtain ⟨t, φ, hv, he⟩ := m.exists_kept_otherSide (Or.inr rfl : (3 : Fin 4) = 1 ∨ _)
    obtain ⟨u, ψ, kv, ke⟩ := m.exists_kept_otherSide (Or.inl rfl : (1 : Fin 4) = 1 ∨ _)
    have key : ∀ (t : K'.Tet) (φ : Equiv.Perm (Fin 4)) (a p q : Fin 4),
        (∀ b, b ≠ m.order 0 a →
          K.vertex (m.tet (.inl t)) (φ b) = K.vertex (m.tet (.inr 0)) b) →
        (∀ b c, b ≠ c → b ≠ m.order 0 a → c ≠ m.order 0 a →
          K.edge (m.tet (.inl t)) (φ b) (φ c) = K.edge (m.tet (.inr 0)) b c) →
        0 ≠ a → p ≠ a → q ≠ a →
        triangleSign W U 0 p q = cornerSign (m.restrict D) V' t (φ (m.order 0 0))
          (φ (m.order 0 p)) (φ (m.order 0 q)) := fun t φ a p q hv he h0 hp hq => by
      have hi := (m.order 0).injective.ne h0
      have hpt := fun c (hc : c ≠ a) =>
        D.carriedPoint_otherSide hv he hi ((m.order 0).injective.ne hc)
      have hvt := fun c (hc : c ≠ a) => hv _ ((m.order 0).injective.ne hc)
      simp only [cornerSign, triangleSign, W, U, hVdef, Function.comp_apply,
        m.carriedPoint_restrict, m.vertex_kept, hpt 0 h0, hpt p hp, hpt q hq, hvt 0 h0, hvt p hp,
        hvt q hq, m.vertex_old]
    rw [key t φ 3 1 2 hv he (by decide) (by decide) (by decide),
      key u ψ 1 2 3 kv ke (by decide) (by decide) (by decide)]
    have hinj : ∀ (φ : Equiv.Perm (Fin 4)) {p q : Fin 4}, p ≠ q →
        φ (m.order 0 p) ≠ φ (m.order 0 q) := fun φ _ _ h =>
      φ.injective.ne ((m.order 0).injective.ne h)
    refine hlift.triangleSign_eq_of_vertex_eq hfull hK' ?_ (hinj φ (by decide))
      (hinj φ (by decide)) (hinj φ (by decide)) (hinj ψ (by decide)) (hinj ψ (by decide))
      (hinj ψ (by decide))
    rw [m.vertex_kept, m.vertex_kept, hv _ ((m.order 0).injective.ne (by decide)),
      kv _ ((m.order 0).injective.ne (by decide))]
  have haxis := sq_det2_of_triangleSign_eq (W := W) (U := U)
    (fun p q h hpq => (hW p q h).trans (hU p q h hpq).symm)
    (fun p q h hpq hd => hD _ (by rw [← hU p q h hpq, hd, zero_pow two_ne_zero])) hsign
  intro t a b hab
  have hends := K.ends_edge t a b hab
  obtain ⟨x | ⟨⟩, he⟩ := m.edge.surjective (K.edge t a b)
  · rw [← he] at hends ⊢
    exact hend x _ _ hends
  · have h13 := m.ends_old 0 1 3 (by decide)
    rw [show luneEdge m.rim 0 1 3 = .inr () from rfl, he, hends] at h13
    rw [← he, show (Sum.inr () : (K'.Edge ⊕ Unit) ⊕ Unit) = luneEdge m.rim 0 1 3 from rfl,
      ← hW 1 3 (by decide), haxis]
    rcases Sym2.eq_iff.1 h13 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, det2_comm, neg_sq]

/-- The sums of two decorations with equal brackets on the common edges, for charges related
along the move and any listings. -/
theorem phaseEq_decoratedSum (hN : Odd N) (hD : D.IsFull)
    (hDD' : ∀ x, D.sqBracket (m.edge (.inl x)) = D'.sqBracket (m.edgeMerge x))
    (hℓ : K.IsListing ℓ) (hℓ' : K'.IsListing ℓ') {rk' : K'.Vertex ↪ ℕ}
    (hrk : StrictMono (rk' ∘ m.vertexMap ∘ m.point))
    {c : K.Tet → Fin 4 → Fin 4 → ZMod N} {c' : K'.Tet → Fin 4 → Fin 4 → ZMod N}
    (hc : K.IsChargeMod N c) (hc' : K'.IsChargeMod N c')
    (hA : K.typeCharge (K.rankOrder (m.rank rk')) c (m.tet (.inr 1)) 0 =
      -K.typeCharge (K.rankOrder (m.rank rk')) c (m.tet (.inr 0)) 0)
    (hB : K.typeCharge (K.rankOrder (m.rank rk')) c (m.tet (.inr 1)) 1 =
      -K.typeCharge (K.rankOrder (m.rank rk')) c (m.tet (.inr 0)) 1)
    (hT : ∀ t, K.typeCharge (K.rankOrder (m.rank rk')) c (m.tet (.inl t)) =
      K'.typeCharge (K'.rankOrder rk') c' t) :
    PhaseEq N (D.decoratedSum N ℓ c) (D'.decoratedSum N ℓ' c') ∧
      ∀ V, D.IsLift V →
        RootEq N (D.liftedSum N ℓ V c) (D'.liftedSum N ℓ' (V ∘ m.vertexMap.symm) c') := by
  have hD' := m.isFull_of_sqBracket_eq hD hDD'
  have hr := Decoration.isRootSystem_edgeRoot (N := N) hD
  have hr' := Decoration.isRootSystem_edgeRoot (N := N) hD'
  have hroot : ∀ x, D.edgeRoot N (m.edge (.inl x)) = D'.edgeRoot N (m.edgeMerge x) := fun x => by
    simp [Decoration.edgeRoot, hDD']
  have hold := fun j => m.rankOrder_old hrk j
  have hkept := fun t => m.rankOrder_kept rk' t
  have hrim : D.edgeRoot N (m.edge (.inl (.inr ()))) =
      D.edgeRoot N (m.edge (.inl (.inl (m.rim 0 2)))) := by
    rw [hroot, hroot]; rfl
  refine ⟨?_, fun V hV => ?_⟩
  · have h := m.cyclicSum_eq hold hkept hN hroot
      (q := K.tetRoots N (K.rankOrder (m.rank rk')) (D.edgeRoot N))
      (q' := K'.tetRoots N (K'.rankOrder rk') (D'.edgeRoot N))
      (fun t => by
        have h : ∀ p q : Fin 4, p ≠ q → D.edgeRoot N (K.listEdge (K.rankOrder (m.rank rk'))
            (m.tet (.inl t)) p q) = D'.edgeRoot N (K'.listEdge (K'.rankOrder rk') t p q) :=
          fun p q hpq => by
          obtain ⟨x, hx, hx'⟩ := m.listEdge_kept hkept t hpq
          rw [hx, hx', hroot]
        simp (disch := decide) only [tetRoots, h])
      (by
        simp (disch := decide) only [tetRoots, m.listEdge_old hold]
        simp [luneEdge, hrim])
      (hr.tetRoots_spec hN _ _).1 (hr.tetRoots_spec hN _ _).2 (by
        simp (disch := decide) only [tetRoots, signedTriple_sq, m.listEdge_old hold]
        simp [luneEdge, hroot, edgeMerge]) hA hB hT
    refine (phaseEq_cyclicSum_listing hN (K.isListing_rankOrder (m.rank rk')) hℓ hr hc).trans ?_
    rw [h]
    exact phaseEq_cyclicSum_listing hN hℓ' (K'.isListing_rankOrder rk') hr' hc'
  · have h := m.cyclicSum_eq hold hkept hN hroot
      (q := Decoration.liftRoots N (K.rankOrder (m.rank rk')) V)
      (q' := Decoration.liftRoots N (K'.rankOrder rk') (V ∘ m.vertexMap.symm))
      (fun t => by simp [Decoration.liftRoots, hkept, m.vertex_kept])
      (by simp [Decoration.liftRoots, hold, m.vertex_old])
      (hV.liftRoots_spec hN hD _ _).1 (hV.liftRoots_spec hN hD _ _).2 (by
        rw [hV.liftRoots_sq hN]
        simp (disch := decide) only [m.listEdge_old hold]
        simp [luneEdge, hroot, edgeMerge]) hA hB hT
    refine (hV.rootEq_liftedSum_listing hN hD (K.isListing_rankOrder (m.rank rk')) hℓ hc).trans ?_
    unfold Decoration.liftedSum
    rw [h]
    exact (m.isLift_small hDD' hV).rootEq_liftedSum_listing hN hD' hℓ'
      (K'.isListing_rankOrder rk') hc'

/-- **From the lune to the merged edge.** Every charge before a lune move has one after it with
the same state sum up to a phase. -/
theorem passes_small (hN : Odd N) (hD : D.IsFull)
    (hDD' : ∀ x, D.sqBracket (m.edge (.inl x)) = D'.sqBracket (m.edgeMerge x)) :
    D.Passes N D' := by
  intro ℓ ℓ' hℓ hℓ' c hc
  obtain ⟨rk', hrk⟩ := exists_rank_strictMono (m.vertexMap ∘ m.point)
    (m.vertexMap.injective.comp fun a b h => (m.order 0).injective
      (K.vertex_injective (m.tet (.inr 0)) (by rw [m.vertex_old, m.vertex_old, h])))
  have hl := K.isListing_rankOrder (m.rank rk')
  obtain ⟨d, hd, hA, hB, hcd⟩ := m.exists_opposite_charge (fun j => m.rankOrder_old hrk j)
    (fun t => m.rankOrder_kept rk' t) hN hl (D.edgeRoot N) hc
  obtain ⟨c', hc', hT⟩ := m.exists_charge_small (fun j => m.rankOrder_old hrk j)
    (fun t => m.rankOrder_kept rk' t) hd hA hB
  have hr := Decoration.isRootSystem_edgeRoot (N := N) hD
  obtain ⟨h, hlifted⟩ := m.phaseEq_decoratedSum hN hD hDD' hℓ hℓ' hrk hd hc' hA hB hT
  refine ⟨c', hc', (PhaseEq.trans ?_ h).symm, fun V hV =>
    ⟨_, m.isLift_small hDD' hV, (RootEq.trans ?_ (hlifted V hV)).symm⟩⟩
  · exact (phaseEq_cyclicSum_listing hN hl hℓ hr hc).trans
      ((hcd _).phaseEq.symm.trans (phaseEq_cyclicSum_listing hN hℓ hl hr hd))
  · exact (hV.rootEq_liftedSum_listing hN hD hl hℓ hc).trans
      ((hcd _).symm.trans (hV.rootEq_liftedSum_listing hN hD hℓ hl hd))

/-- **From the merged edge to the lune.** Every charge after a lune move has one before it with
the same state sum up to a phase. -/
theorem passes_big (hN : Odd N) (hD : D.IsFull)
    (hDD' : ∀ x, D.sqBracket (m.edge (.inl x)) = D'.sqBracket (m.edgeMerge x))
    (hK' : K'.HasConnectedStars) : D'.Passes N D := by
  intro ℓ' ℓ hℓ' hℓ c' hc'
  obtain ⟨rk', hrk⟩ := exists_rank_strictMono (m.vertexMap ∘ m.point)
    (m.vertexMap.injective.comp fun a b h => (m.order 0).injective
      (K.vertex_injective (m.tet (.inr 0)) (by rw [m.vertex_old, m.vertex_old, h])))
  obtain ⟨c, hc, hA, hB, hT⟩ := m.exists_charge_big (fun j => m.rankOrder_old hrk j)
    (fun t => m.rankOrder_kept rk' t) hc'
  obtain ⟨h, hlifted⟩ := m.phaseEq_decoratedSum hN hD hDD' hℓ hℓ' hrk hc hc' hA hB hT
  refine ⟨c, hc, h, fun V' hV' => ⟨_, m.isLift_big hD hDD' hK' hV', ?_⟩⟩
  simpa [Function.comp_assoc] using hlifted _ (m.isLift_big hD hDD' hK' hV')

end Decoration

end SpineCalculus.TetComplex.Lune

end
