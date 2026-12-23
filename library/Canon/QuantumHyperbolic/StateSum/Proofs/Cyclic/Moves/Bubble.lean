/-
The bubble move and the cyclic state sum.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.TwoThree
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Passes
import Canon.RelativeModular.Spherical.StateSum.Proofs.Moves.Bubble

/-!
# The bubble move and the cyclic state sum

A charge after a bubble is `0` in total on the two new edges of the link, so the two tetrahedra
have opposite charges on the first two types.  In the listings of an order that lists the four
vertices increasingly the bubble relation of the reduced weights contracts the two tetrahedra to
`N` times the powers of the roots of the two edges that leave or miss the link, and the
normalisation takes up both, one vertex being new.  A lift extends to the new vertex, uniquely up
to sign.

## Main results

* `SpineCalculus.TetComplex.Bubble.cyclicSum_eq`: the local identity inside the state sum.
* `SpineCalculus.TetComplex.Bubble.exists_isLift_big`: lifts extend to the new vertex.
* `SpineCalculus.TetComplex.Bubble.passes_small`, `passes_big`:
  charges pass in both directions with equal sums.
-/

noncomputable section

open Finset QuantumHyperbolic
open scoped Classical

namespace SpineCalculus.TetComplex.Bubble

open Dilogarithm

variable {K K' : TetComplex} (m : K.Bubble K') {ℓ : K.Tet → Equiv.Perm (Fin 4)}
  {ℓ' : K'.Tet → Equiv.Perm (Fin 4)}

/-- Kept tetrahedra are listed alike by rank. -/
theorem rankOrder_kept (rk : K.Vertex ↪ ℕ) (t : K'.Tet) :
    K.rankOrder rk (m.tet (.inl t)) = K'.rankOrder (m.rank rk) t :=
  K.rankOrder_eq _ fun a b hab => by
    simpa [m.vertex_kept] using K'.strictMono_rankOrder (m.rank rk) t hab

section Listed

variable (hnew : ∀ j, ℓ (m.tet (.inr j)) = m.order j)
  (hkept : ∀ t, ℓ (m.tet (.inl t)) = ℓ' t)

include hkept in
/-- The edges of the kept tetrahedra by places. -/
theorem listEdge_kept (t : K'.Tet) {p q : Fin 4} (h : p ≠ q) :
    K.listEdge ℓ (m.tet (.inl t)) p q = m.edge (.inl (K'.listEdge ℓ' t p q)) := by
  rw [listEdge, listEdge, hkept, m.edge_kept _ _ _ ((ℓ' t).injective.ne h)]

include hnew in
/-- The edges of the two tetrahedra by places. -/
theorem listEdge_new (j : Fin 2) {p q : Fin 4} (h : p < q) :
    K.listEdge ℓ (m.tet (.inr j)) p q = m.edge (bubbleEdge m.rim p q) := by
  rw [listEdge, hnew, m.edge_new j p q h]

variable {R : Type*} [CommRing R]

include hnew hkept in
/-- Values on the old edges, `0` on the new ones, pair with opposite values on the two tetrahedra
as they do before the bubble, up to twice the value on the edge `02`. -/
theorem edgePairing_old (T : K.Tet → Fin 3 → R) (T' : K'.Tet → Fin 3 → R)
    (hT : ∀ t, T (m.tet (.inl t)) = T' t)
    (hA : T (m.tet (.inr 1)) 0 = -T (m.tet (.inr 0)) 0)
    (hB : T (m.tet (.inr 1)) 1 = -T (m.tet (.inr 0)) 1)
    (hC : T (m.tet (.inr 1)) 2 = 2 - T (m.tet (.inr 0)) 2) (f : K'.Edge → R) :
    K.edgePairing ℓ T (Sum.elim f 0 ∘ m.edge.symm) =
      K'.edgePairing ℓ' T' f + 2 * f (m.rim 0 2) := by
  have hk : ∀ t i, K.typeValue ℓ (Sum.elim f 0 ∘ m.edge.symm) (m.tet (.inl t)) i =
      K'.typeValue ℓ' f t i := fun t i => by
    fin_cases i <;> simp [typeValue, oppositePair, m.listEdge_kept hkept]
  simp only [edgePairing, ← m.tet.sum_comp, Fintype.sum_sum_type, hT, hk]
  congr 1
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul, typeValue_zero, typeValue_one,
    typeValue_two]
  simp (disch := decide) only [m.listEdge_new hnew, hA, hB, hC]
  simp [bubbleEdge]
  ring

variable {N : ℕ}

include hnew hkept in
/-- The pairing with the indicator of a new edge sees one type in each of the two tetrahedra. -/
theorem edgePairing_new (T : K.Tet → Fin 3 → ZMod N) (i : Fin 3) :
    K.edgePairing ℓ T (fun x => if x = m.edge (.inr i) then (1 : ZMod N) else 0) =
      T (m.tet (.inr 0)) (![1, 2, 0] i) + T (m.tet (.inr 1)) (![1, 2, 0] i) := by
  have hk : ∀ t k, K.typeValue ℓ (fun x => if x = m.edge (.inr i) then (1 : ZMod N) else 0)
      (m.tet (.inl t)) k = 0 := fun t k => by
    fin_cases k <;> simp [typeValue, oppositePair, m.listEdge_kept hkept]
  simp only [edgePairing, ← m.tet.sum_comp, Fintype.sum_sum_type, hk, smul_zero, sum_const_zero,
    zero_add]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, typeValue_zero, typeValue_one, typeValue_two]
  simp (disch := decide) only [m.listEdge_new hnew]
  fin_cases i <;> simp [bubbleEdge]

include hnew hkept in
/-- Every charge after a bubble has opposite values on the two tetrahedra. -/
theorem opposite_charge {c : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c) :
    K.typeCharge ℓ c (m.tet (.inr 1)) 0 = -K.typeCharge ℓ c (m.tet (.inr 0)) 0 ∧
      K.typeCharge ℓ c (m.tet (.inr 1)) 1 = -K.typeCharge ℓ c (m.tet (.inr 0)) 1 ∧
      K.typeCharge ℓ c (m.tet (.inr 1)) 2 = 2 - K.typeCharge ℓ c (m.tet (.inr 0)) 2 := by
  have h : ∀ i, K.typeCharge ℓ c (m.tet (.inr 0)) (![1, 2, 0] i) +
      K.typeCharge ℓ c (m.tet (.inr 1)) (![1, 2, 0] i) = if i ≠ 1 then 0 else 2 := fun i => by
    rw [← m.edgePairing_new hnew hkept, hc.edgePairing_single,
      if_congr (m.link_new i) rfl rfl]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp at h0 h1 h2
  exact ⟨eq_neg_of_add_eq_zero_right h2, eq_neg_of_add_eq_zero_right h0,
    eq_sub_of_add_eq (by rw [add_comm]; exact h1)⟩

include hnew hkept in
/-- A charge after a bubble gives one before it. -/
theorem exists_charge_small {c : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c) :
    ∃ c', K'.IsChargeMod N c' ∧
      ∀ t, K.typeCharge ℓ c (m.tet (.inl t)) = K'.typeCharge ℓ' c' t := by
  set T := K.typeCharge ℓ c
  let T' : K'.Tet → Fin 3 → ZMod N := fun t => T (m.tet (.inl t))
  refine ⟨K'.ofTypeCharge ℓ' T',
    isChargeMod_ofTypeCharge (fun t => hc.sum_typeCharge (m.tet (.inl t))) fun e => ?_,
    fun t => by rw [typeCharge_ofTypeCharge]⟩
  obtain ⟨hA, hB, hC⟩ := m.opposite_charge hnew hkept hc
  have h : ∀ f : K'.Edge → ZMod N, ∑ x, (if m.edge (.inl x) ∈ K.link then 0 else 2) * f x =
      K'.edgePairing ℓ' T' f + 2 * f (m.rim 0 2) := fun f => by
    rw [← m.edgePairing_old hnew hkept T T' (fun _ => rfl) hA hB hC f, edgePairing_eq_sum]
    simp only [T, hc.edgePairing_single, smul_eq_mul, ← m.edge.sum_comp, Fintype.sum_sum_type,
      Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, sum_const_zero, add_zero]
  have he := h (fun x => if x = e then (1 : ZMod N) else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at he
  rcases eq_or_ne e (m.rim 0 2) with rfl | hne
  · simp only [if_pos, m.rim_notMem, if_false] at he
    rw [if_pos m.rim_mem]
    linear_combination -he
  · rw [if_congr (m.link_kept e hne) rfl rfl, if_neg hne.symm, add_zero] at he
    exact he.symm

include hnew hkept in
/-- A charge before a bubble gives one after it. -/
theorem exists_charge_big {c' : K'.Tet → Fin 4 → Fin 4 → ZMod N} (hc' : K'.IsChargeMod N c') :
    ∃ c, K.IsChargeMod N c ∧
      ∀ t, K.typeCharge ℓ c (m.tet (.inl t)) = K'.typeCharge ℓ' c' t := by
  set T' := K'.typeCharge ℓ' c'
  let T : K.Tet → Fin 3 → ZMod N := Sum.elim T' (fun _ => ![0, 0, 1]) ∘ m.tet.symm
  have hT : ∀ t, T (m.tet (.inl t)) = T' t := fun t => by simp [T]
  have hs : ∀ t, T t 0 + T t 1 + T t 2 = 1 := fun t => by
    obtain ⟨t | j, rfl⟩ := m.tet.surjective t
    · rw [hT]; exact hc'.sum_typeCharge t
    · simp [T]
  refine ⟨K.ofTypeCharge ℓ T, isChargeMod_ofTypeCharge hs ?_,
    fun t => by rw [typeCharge_ofTypeCharge, hT]⟩
  intro z
  obtain ⟨e | i, rfl⟩ := m.edge.surjective z
  · have h := m.edgePairing_old hnew hkept T T' hT (by simp [T]) (by simp [T])
      (by simp [T]; ring) (fun x => if x = e then (1 : ZMod N) else 0)
    have hl : (Sum.elim (fun x => if x = e then (1 : ZMod N) else 0) 0 ∘ m.edge.symm) =
        fun x => if x = m.edge (.inl e) then (1 : ZMod N) else 0 := funext fun x => by
      obtain ⟨x | i, rfl⟩ := m.edge.surjective x <;> simp
    rw [hl, hc'.edgePairing_single] at h
    rw [h]
    rcases eq_or_ne e (m.rim 0 2) with rfl | hne
    · simp [m.rim_mem, m.rim_notMem]
    · rw [if_congr (m.link_kept e hne) rfl rfl, if_neg hne.symm, mul_zero, add_zero]
  · rw [m.edgePairing_new hnew hkept, if_congr (m.link_new i) rfl rfl]
    fin_cases i <;> simp [T]
    ring

variable [NeZero N]

include hnew hkept in
/-- **The cyclic state sum across a bubble** in listings of the four vertices in increasing
order, the roots of the two new tetrahedra equal. -/
theorem cyclicSum_eq (hN : Odd N) (hcard : Fintype.card K.Vertex = Fintype.card K'.Vertex + 1)
    {r' : K'.Edge → ℂ} {r : K.Edge → ℂ} (hr : ∀ e, r (m.edge (.inl e)) = r' e)
    {q : K.Tet → Fin 3 → ℂ} {q' : K'.Tet → Fin 3 → ℂ} (hqk : ∀ t, q (m.tet (.inl t)) = q' t)
    (hq01 : q (m.tet (.inr 1)) = q (m.tet (.inr 0)))
    (hsum : q (m.tet (.inr 0)) 0 ^ N + q (m.tet (.inr 0)) 1 ^ N + q (m.tet (.inr 0)) 2 ^ N = 0)
    (hne : ∀ i, q (m.tet (.inr 0)) i ≠ 0)
    (hq2 : q (m.tet (.inr 0)) 2 ^ 2 = (r' (m.rim 0 2) * r (m.edge (.inr 1))) ^ 2)
    {c : K.Tet → Fin 4 → Fin 4 → ZMod N} {c' : K'.Tet → Fin 4 → Fin 4 → ZMod N}
    (hc : K.IsChargeMod N c)
    (hT : ∀ t, K.typeCharge ℓ c (m.tet (.inl t)) = K'.typeCharge ℓ' c' t) :
    K.cyclicSum N ℓ r q c = K'.cyclicSum N ℓ' r' q' c' := by
  obtain ⟨hA, hB, -⟩ := m.opposite_charge hnew hkept hc
  set a := r' (m.rim 0 2)
  set b := r (m.edge (.inr 1))
  set f : ℂ := (a * b) ^ (2 * (N / 2)) with hf
  have hqf : q (m.tet (.inr 0)) 2 ^ (2 * (N / 2)) = f := by rw [pow_mul, hq2, ← pow_mul]
  obtain ⟨-, hloc, -, -⟩ := reducedEntry_bubble hN
    (P := Equiv.Perm.sign (ℓ (m.tet (.inr 0))) = 1) (P' := Equiv.Perm.sign (ℓ (m.tet (.inr 1))) = 1)
    (by rw [hnew, hnew, m.sign_order, m.sign_order]; decide) hsum hne
    (K.typeCharge ℓ c (m.tet (.inr 0)) 0) (K.typeCharge ℓ c (m.tet (.inr 0)) 1)
  choose y hy hy' using m.face_kept
  let g : K'.Tet → (K'.Face ⊕ Unit → ZMod N) → ℂ := fun t τ =>
    reducedEntry N (Equiv.Perm.sign (ℓ' t) = 1) (q' t)
      (K'.typeCharge ℓ' c' t 0) (K'.typeCharge ℓ' c' t 1) (τ (y t (ℓ' t 3))) (τ (y t (ℓ' t 1)))
      (τ (y t (ℓ' t 2))) (τ (y t (ℓ' t 0)))
  have hk : ∀ (t : K'.Tet) (τ : K'.Face ⊕ Unit → ZMod N) (ρ : Fin 3 → ZMod N),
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
  have hin : ∀ τ : K'.Face ⊕ Unit → ZMod N,
      ∑ ρ : Fin 3 → ZMod N, ∏ j, K.cyclicWeight N ℓ q c (Sum.elim τ ρ ∘ m.face.symm)
        (m.tet (.inr j)) = if τ (.inl m.base) = τ (.inr ()) then N * f else 0 := by
    intro τ
    rw [← Fintype.piFinset_univ, sum_piFinset_fin_three, ← hqf,
      ← hloc (τ (.inl m.base)) (τ (.inr ())), sum_comm]
    refine sum_congr rfl fun β _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun γ _ => sum_congr rfl fun δ _ => ?_
    simp only [Fin.prod_univ_two, cyclicWeight, listFace, hnew, m.face_new, Function.comp_apply,
      Equiv.symm_apply_apply, hq01]
    simp only [typeCharge, Matrix.cons_val_zero, Matrix.cons_val_one, hnew] at hA hB ⊢
    simp [bubbleFace, hA, hB]
  have hcontr : K.cyclicContraction N ℓ q c = N * f * K'.cyclicContraction N ℓ' q' c' := by
    rw [cyclicContraction, ← Fintype.piFinset_univ, sum_piFinset_sumEquiv m.face]
    simp only [Fintype.piFinset_univ, ← m.tet.prod_comp, Fintype.prod_sum_type, hk, ← mul_sum, hin]
    rw [← Fintype.piFinset_univ, sum_piFinset_sumEquiv (Equiv.refl (K'.Face ⊕ Unit)),
      Fintype.piFinset_univ, Fintype.piFinset_univ, cyclicContraction, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [Fintype.sum_eq_single (fun _ => τ m.base)]
    · have hι : Sum.elim τ (fun _ => τ m.base) ∘ (Equiv.refl (K'.Face ⊕ Unit)).symm =
          τ ∘ m.faceMerge := funext fun x => by rcases x with x | x <;> rfl
      rw [hι, if_pos (by rfl), mul_comm]
      simp only [hk']
    · intro υ hυ
      rw [if_neg, mul_zero]
      exact fun h => hυ (funext fun _ => h.symm)
  have hprod : ∏ e ∈ univ.filter (· ∉ K.link), r e ^ (2 * (N / 2)) =
      f * ∏ e ∈ univ.filter (· ∉ K'.link), r' e ^ (2 * (N / 2)) := by
    rw [prod_filter, prod_filter, ← m.edge.prod_comp, Fintype.prod_sum_type,
      ← mul_prod_erase _ _ (mem_univ (m.rim 0 2)),
      ← mul_prod_erase _ (fun e => if e ∉ K'.link then r' e ^ (2 * (N / 2)) else 1)
        (mem_univ (m.rim 0 2)),
      prod_congr rfl (g := fun e => if e ∉ K'.link then r' e ^ (2 * (N / 2)) else 1) fun e he => by
        rw [hr, if_congr (not_congr (m.link_kept e (ne_of_mem_erase he))) rfl rfl]]
    simp [hr, m.link_new, m.rim_mem, m.rim_notMem, hf, mul_pow, a, b]
    ring
  have hf0 : f ≠ 0 := by
    rw [← hqf]; exact pow_ne_zero _ (hne 2)
  simp only [cyclicSum, hcard, hprod, hcontr, mul_inv, pow_succ]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  field_simp

end Listed

section Decoration

variable {N : ℕ} [NeZero N] {D : K.Decoration} {D' : K'.Decoration}

include m in
/-- A decoration of the smaller side with the brackets of a full one of the bigger side is
full. -/
theorem isFull_of_sqBracket_eq (hD : D.IsFull)
    (hDD' : ∀ e, D.sqBracket (m.edge (.inl e)) = D'.sqBracket e) : D'.IsFull :=
  fun e => hDD' e ▸ hD _

/-- The four vertices of the two tetrahedra are distinct. -/
theorem point_injective : Function.Injective m.point := fun a b h =>
  (m.order 0).injective
    (K.vertex_injective (m.tet (.inr 0)) (by rw [m.vertex_new, m.vertex_new, h]))

include m in
/-- When every vertex of the larger side is a vertex of a tetrahedron and one vertex is new, it is
the last of the four. -/
theorem vertexMap_ne_point (hne : ∀ v : K.Vertex, ∃ t a, K.vertex t a = v)
    (hcard : Fintype.card K.Vertex = Fintype.card K'.Vertex + 1) (v : K'.Vertex) :
    m.vertexMap v ≠ m.point 3 := by
  obtain ⟨z, hz⟩ : ∃ z, ∀ v, m.vertexMap v ≠ z := by
    by_contra! h
    have := Fintype.card_le_of_surjective m.vertexMap h
    omega
  obtain ⟨t, a, rfl⟩ := hne z
  obtain ⟨t | j, rfl⟩ := m.tet.surjective t
  · exact absurd (m.vertex_kept t a).symm (hz _)
  obtain ⟨p, rfl⟩ := (m.order j).surjective a
  rw [m.vertex_new] at hz
  rcases eq_or_ne p 3 with rfl | hp
  · exact hz v
  exfalso
  obtain ⟨q, hq, hqp⟩ := (by decide : ∀ p : Fin 4, p ≠ 3 → ∃ q, q ≠ 3 ∧ q ≠ p) p hp
  have hrim : ∀ a b, a < b → b ≠ 3 → ∀ w, w ∈ s(m.point a, m.point b) →
      ∃ u, m.vertexMap u = w := fun a b h hb w hw => by
    rw [← m.ends_new a b h, show bubbleEdge m.rim a b = .inl (m.rim a b) from if_neg hb,
      m.ends_kept] at hw
    obtain ⟨u, -, hu⟩ := Sym2.mem_map.1 hw
    exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ : ∃ u, m.vertexMap u = m.point p := by
    rcases lt_or_gt_of_ne hqp with h | h
    · exact hrim q p h hp _ (Sym2.mem_mk_right _ _)
    · exact hrim p q h hq _ (Sym2.mem_mk_left _ _)
  exact hz u hu

/-- A lift after a bubble gives one before it. -/
theorem isLift_small (hDD' : ∀ e, D.sqBracket (m.edge (.inl e)) = D'.sqBracket e)
    {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V) : D'.IsLift (V ∘ m.vertexMap) :=
  fun t a b hab => by
  rw [Function.comp_apply, Function.comp_apply, ← m.vertex_kept, ← m.vertex_kept, hV _ a b hab,
    m.edge_kept t a b hab, hDD']

/-- A lift before a bubble gives one after it, if the new vertex is not an old one. -/
theorem exists_isLift_big (hD : D.IsFull)
    (hDD' : ∀ e, D.sqBracket (m.edge (.inl e)) = D'.sqBracket e)
    (hz : ∀ v, m.vertexMap v ≠ m.point 3) {V' : K'.Vertex → Fin 2 → ℂ} (hV' : D'.IsLift V') :
    ∃ V, D.IsLift V ∧ V ∘ m.vertexMap = V' := by
  let W : Fin 4 → Fin 2 → ℂ := fun a =>
    D.carriedPoint (m.tet (.inr 0)) (m.order 0 0) (m.order 0 a)
  have hW : ∀ a b, a < b → det2 (W a) (W b) ^ 2 = D.sqBracket (m.edge (bubbleEdge m.rim a b)) :=
    fun a b h => by
      rw [D.sq_det2_carriedPoint _ _ ((m.order 0).injective.ne h.ne), m.edge_new 0 a b h]
  let U₀ : K.Vertex → Fin 2 → ℂ := Function.extend m.vertexMap V' 0
  have hU₀ : ∀ v, U₀ (m.vertexMap v) = V' v := m.vertexMap.injective.extend_apply _ _
  have hrim : ∀ a b, a < b → b ≠ 3 → det2 (U₀ (m.point a)) (U₀ (m.point b)) ^ 2 =
      D.sqBracket (m.edge (bubbleEdge m.rim a b)) := fun a b h hb => by
    have hbe : bubbleEdge m.rim a b = .inl (m.rim a b) := if_neg hb
    have hends := m.ends_new a b h
    rw [hbe, m.ends_kept] at hends
    obtain ⟨⟨u, v⟩, huv⟩ : ∃ p : K'.Vertex × K'.Vertex, K'.ends (m.rim a b) = s(p.1, p.2) :=
      Sym2.ind (fun u v => ⟨(u, v), rfl⟩) (K'.ends (m.rim a b))
    rw [huv, Sym2.map_mk] at hends
    rw [hbe, hDD', ← hV'.sq_det2_ends huv, ← hU₀ u, ← hU₀ v]
    rcases Sym2.eq_iff.1 hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, det2_comm, neg_sq]
  obtain ⟨u, hu⟩ := exists_sq_det2_fourth (W := W) (U := fun a => U₀ (m.point a))
    (fun a b h hb => (hrim a b h hb).trans (hW a b h).symm)
    fun a b h _ hd => hD _ (by rw [← hW a b h, hd, zero_pow two_ne_zero])
  let V : K.Vertex → Fin 2 → ℂ := Function.update U₀ (m.point 3) u
  have hV : ∀ v, V (m.vertexMap v) = V' v := fun v => by
    simp only [V, Function.update_of_ne (hz v), hU₀]
  have hp : ∀ a, a ≠ 3 → V (m.point a) = U₀ (m.point a) := fun a ha =>
    Function.update_of_ne (m.point_injective.ne ha) _ _
  have hall : ∀ a b, a < b → det2 (V (m.point a)) (V (m.point b)) ^ 2 =
      D.sqBracket (m.edge (bubbleEdge m.rim a b)) := fun a b h => by
    rcases eq_or_ne b 3 with rfl | hb
    · rw [hp a h.ne, show V (m.point 3) = u from Function.update_self .., hu a h.ne, hW a 3 h]
    · rw [hp a (lt_of_lt_of_le h (Fin.le_last b)).ne, hp b hb, hrim a b h hb]
  refine ⟨V, fun t a b hab => ?_, funext hV⟩
  obtain ⟨t | j, rfl⟩ := m.tet.surjective t
  · rw [m.vertex_kept, m.vertex_kept, hV, hV, m.edge_kept t a b hab, hDD', hV' t a b hab]
  obtain ⟨p, rfl⟩ := (m.order j).surjective a
  obtain ⟨p', rfl⟩ := (m.order j).surjective b
  rw [m.vertex_new, m.vertex_new]
  rcases lt_or_gt_of_ne (ne_of_apply_ne (m.order j) hab) with h | h
  · rw [hall p p' h, m.edge_new j p p' h]
  · rw [det2_comm, neg_sq, hall p' p h, ← m.edge_new j p' p h, K.edge_symm]

/-- The sums of two decorations with equal brackets on the common edges, for charges related
along the move and any listings. -/
theorem phaseEq_decoratedSum (hN : Odd N)
    (hcard : Fintype.card K.Vertex = Fintype.card K'.Vertex + 1) (hD : D.IsFull)
    (hDD' : ∀ e, D.sqBracket (m.edge (.inl e)) = D'.sqBracket e)
    (hℓ : K.IsListing ℓ) (hℓ' : K'.IsListing ℓ') {rk : K.Vertex ↪ ℕ}
    (hrk : StrictMono (rk ∘ m.point))
    {c : K.Tet → Fin 4 → Fin 4 → ZMod N} {c' : K'.Tet → Fin 4 → Fin 4 → ZMod N}
    (hc : K.IsChargeMod N c) (hc' : K'.IsChargeMod N c')
    (hT : ∀ t, K.typeCharge (K.rankOrder rk) c (m.tet (.inl t)) =
      K'.typeCharge (K'.rankOrder (m.rank rk)) c' t) :
    PhaseEq N (D.decoratedSum N ℓ c) (D'.decoratedSum N ℓ' c') ∧
      ∀ V, D.IsLift V →
        RootEq N (D.liftedSum N ℓ V c) (D'.liftedSum N ℓ' (V ∘ m.vertexMap) c') := by
  have hD' := m.isFull_of_sqBracket_eq hD hDD'
  have hr := Decoration.isRootSystem_edgeRoot (N := N) hD
  have hr' := Decoration.isRootSystem_edgeRoot (N := N) hD'
  have hroot : ∀ e, D.edgeRoot N (m.edge (.inl e)) = D'.edgeRoot N e := fun e => by
    simp [Decoration.edgeRoot, hDD']
  have hnew := fun j => m.rankOrder_new hrk j
  have hkept := fun t => m.rankOrder_kept rk t
  refine ⟨?_, fun V hV => ?_⟩
  · have h := m.cyclicSum_eq hnew hkept hN hcard hroot
      (q := K.tetRoots N (K.rankOrder rk) (D.edgeRoot N))
      (q' := K'.tetRoots N (K'.rankOrder (m.rank rk)) (D'.edgeRoot N))
      (fun t => by simp (disch := decide) only [tetRoots, m.listEdge_kept hkept, hroot])
      (by simp (disch := decide) only [tetRoots, m.listEdge_new hnew])
      (hr.tetRoots_spec hN _ _).1 (hr.tetRoots_spec hN _ _).2 (by
        simp (disch := decide) only [tetRoots, signedTriple_sq, m.listEdge_new hnew]
        simp [bubbleEdge, hroot]) hc hT
    refine (phaseEq_cyclicSum_listing hN (K.isListing_rankOrder rk) hℓ hr hc).trans ?_
    rw [h]
    exact phaseEq_cyclicSum_listing hN hℓ' (K'.isListing_rankOrder (m.rank rk)) hr' hc'
  · have h := m.cyclicSum_eq hnew hkept hN hcard hroot
      (q := Decoration.liftRoots N (K.rankOrder rk) V)
      (q' := Decoration.liftRoots N (K'.rankOrder (m.rank rk)) (V ∘ m.vertexMap))
      (fun t => by simp [Decoration.liftRoots, hkept, m.vertex_kept])
      (by simp [Decoration.liftRoots, hnew, m.vertex_new])
      (hV.liftRoots_spec hN hD _ _).1 (hV.liftRoots_spec hN hD _ _).2 (by
        rw [hV.liftRoots_sq hN]
        simp (disch := decide) only [m.listEdge_new hnew]
        simp [bubbleEdge, hroot]) hc hT
    refine (hV.rootEq_liftedSum_listing hN hD (K.isListing_rankOrder rk) hℓ hc).trans ?_
    unfold Decoration.liftedSum
    rw [h]
    exact (m.isLift_small hDD' hV).rootEq_liftedSum_listing hN hD' hℓ'
      (K'.isListing_rankOrder (m.rank rk)) hc'

/-- **From the bubble to the face.** Every charge after a bubble has one before it with the same
state sum up to a phase. -/
theorem passes_small (hN : Odd N)
    (hcard : Fintype.card K.Vertex = Fintype.card K'.Vertex + 1) (hD : D.IsFull)
    (hDD' : ∀ e, D.sqBracket (m.edge (.inl e)) = D'.sqBracket e) :
    D.Passes N D' := by
  intro ℓ ℓ' hℓ hℓ' c hc
  obtain ⟨rk, hrk⟩ := exists_rank_strictMono _ m.point_injective
  obtain ⟨c', hc', hT⟩ := m.exists_charge_small (fun j => m.rankOrder_new hrk j)
    (fun t => m.rankOrder_kept rk t) hc
  obtain ⟨h, hV⟩ := m.phaseEq_decoratedSum hN hcard hD hDD' hℓ hℓ' hrk hc hc' hT
  exact ⟨c', hc', h.symm, fun V hlift => ⟨_, m.isLift_small hDD' hlift, (hV V hlift).symm⟩⟩

/-- **From the face to the bubble.** Every charge before a bubble has one after it with the same
state sum up to a phase. -/
theorem passes_big (hN : Odd N)
    (hcard : Fintype.card K.Vertex = Fintype.card K'.Vertex + 1) (hD : D.IsFull)
    (hDD' : ∀ e, D.sqBracket (m.edge (.inl e)) = D'.sqBracket e)
    (hz : ∀ v, m.vertexMap v ≠ m.point 3) : D'.Passes N D := by
  intro ℓ' ℓ hℓ' hℓ c' hc'
  obtain ⟨rk, hrk⟩ := exists_rank_strictMono _ m.point_injective
  obtain ⟨c, hc, hT⟩ := m.exists_charge_big (fun j => m.rankOrder_new hrk j)
    (fun t => m.rankOrder_kept rk t) hc'
  obtain ⟨h, hV⟩ := m.phaseEq_decoratedSum hN hcard hD hDD' hℓ hℓ' hrk hc hc' hT
  refine ⟨c, hc, h, fun V' hV' => ?_⟩
  obtain ⟨V, hlift, rfl⟩ := m.exists_isLift_big hD hDD' hz hV'
  exact ⟨V, hlift, hV V hlift⟩

end Decoration

end SpineCalculus.TetComplex.Bubble

end
