/-
The 2-3 move and the cyclic state sum.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Branching
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Decoration
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Lifts
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.LocalIdentities
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Passes
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.TypeCharge
import Canon.RelativeModular.Spherical.StateSum.Proofs.Moves.TwoThree
import Canon.Lemmas.SpineCalculus.Dilogarithm.Exchange

/-!
# The 2-3 move and the cyclic state sum

Across a 2-3 move with equal roots on the common edges charges pass in both directions, with equal
cyclic state sums up to `2N`-th roots of unity, and lifts with equal sums up to `N`-th roots of
unity.  In the listings of an order of the vertices that
lists the five vertices increasingly only the positive pentagon identity of the reduced weights is
used, and its factor, a power of the root of the new edge, is taken up by the normalisation.

## Main results

* `SpineCalculus.TetComplex.TwoThree.rootEq_cyclicSum`: the local identity inside the state sum.
* `SpineCalculus.TetComplex.TwoThree.isLift_small`, `exists_isLift_big`: lifts across the move.
* `SpineCalculus.TetComplex.TwoThree.exists_decoratedSum_big`, `exists_decoratedSum_small`,
  `passes_big`, `passes_small`: charges pass in both directions with equal sums.
-/

noncomputable section

open Finset QuantumHyperbolic
open scoped Classical

namespace SpineCalculus

/-- The states that agree with a given one on the first summand of the legs are the states of the
second summand. -/
theorem sum_fiber_sumEquiv {F B U X R : Type*} [Fintype F] [DecidableEq F] [Fintype B]
    [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [AddCommMonoid R]
    (e : B ⊕ U ≃ F) (τ : B → X) (Φ : (F → X) → R) :
    ∑ σ ∈ univ.filter (fun σ : F → X => (σ ∘ fun b => e (.inl b)) = τ), Φ σ =
      ∑ ρ : U → X, Φ (Sum.elim τ ρ ∘ e.symm) := by
  refine sum_nbij' (fun σ u => σ (e (.inr u))) (fun ρ => Sum.elim τ ρ ∘ e.symm) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro ρ _; simp [funext_iff]
  · intro σ hσ
    funext f
    obtain ⟨b | u, rfl⟩ := e.surjective f
    · simp [← (mem_filter.1 hσ).2]
    · simp
  · intro ρ _; funext u; simp
  · intro σ hσ
    congr 1
    funext f
    obtain ⟨b | u, rfl⟩ := e.surjective f
    · simp [← (mem_filter.1 hσ).2]
    · simp

/-- The nodes outside the first summand are those of the second. -/
theorem compl_map_inl_eq {T K L : Type*} [Fintype T] [DecidableEq T] [Fintype K] [Fintype L]
    (e : K ⊕ L ≃ T) :
    (univ.map (Function.Embedding.inl.trans e.toEmbedding))ᶜ =
      univ.map (Function.Embedding.inr.trans e.toEmbedding) := by
  ext t
  obtain ⟨k | l, rfl⟩ := e.surjective t <;> simp

namespace TetComplex.TwoThree

open Dilogarithm

attribute [local instance] fintypeOuterFace fintypeKept

variable {K K' : TetComplex} (m : K.TwoThree K') {ℓ : K.Tet → Equiv.Perm (Fin 4)}
  {ℓ' : K'.Tet → Equiv.Perm (Fin 4)}

/-- Kept tetrahedra are listed alike by rank. -/
theorem rankOrder_kept (rk' : K'.Vertex ↪ ℕ) (t : m.Kept) :
    K'.rankOrder rk' (m.tet' (.inl t)) =
      K.rankOrder (m.vertexMap.trans rk') (m.tet (.inl t)) :=
  K'.rankOrder_eq _ fun a b hab => by
    simpa [m.vertex_kept] using
      (K.strictMono_rankOrder (m.vertexMap.trans rk') (m.tet (.inl t)) hab)

include m in
/-- When every vertex of the three-tetrahedra side is a vertex of a tetrahedron, no vertex
appears. -/
theorem vertexMap_surjective (hne : ∀ v : K'.Vertex, ∃ t a, K'.vertex t a = v) :
    Function.Surjective m.vertexMap := by
  intro v
  obtain ⟨t, a, rfl⟩ := hne v
  obtain ⟨t | j, rfl⟩ := m.tet'.surjective t
  · exact ⟨_, (m.vertex_kept t a).symm⟩
  · obtain ⟨a, rfl⟩ := (m.order' j).surjective a
    exact ⟨_, (m.vertex_new j a).symm⟩

/-- An edge of the bipyramid other than the axis is kept. -/
theorem exists_span_eq {j k : Fin 5} (h : j < k) (hne : (j, k) ≠ (1, 3)) :
    ∃ e, m.span j k = m.edgeMap (.inl e) := by
  have key : ∀ j k : Fin 5, j < k → (j, k) ≠ (1, 3) →
      ∃ i a b, a < b ∧ oldPoint i a = j ∧ oldPoint i b = k := by decide
  obtain ⟨i, a, b, hab, rfl, rfl⟩ := key j k h hne
  exact ⟨_, (m.edge_old i a b hab).symm⟩

section Listed

variable (hold : ∀ j, ℓ (m.tet (.inr j)) = m.order j)
  (hnew : ∀ j, ℓ' (m.tet' (.inr j)) = m.order' j)
  (hkept : ∀ t, ℓ' (m.tet' (.inl t)) = ℓ (m.tet (.inl t)))

include hkept in
/-- The edges of the kept tetrahedra by places. -/
theorem listEdge_kept (t : m.Kept) {p q : Fin 4} (h : p ≠ q) :
    K'.listEdge ℓ' (m.tet' (.inl t)) p q =
      m.edgeMap (.inl (K.listEdge ℓ (m.tet (.inl t)) p q)) := by
  rw [listEdge, listEdge, hkept, m.edge_kept _ _ _ ((ℓ (m.tet (.inl t))).injective.ne h)]

include hold in
/-- The edges of the two tetrahedra by places. -/
theorem listEdge_old (j : Fin 2) {p q : Fin 4} (h : p < q) :
    m.edgeMap (.inl (K.listEdge ℓ (m.tet (.inr j)) p q)) =
      m.span (oldPoint j p) (oldPoint j q) := by
  rw [listEdge, hold, m.edge_old j p q h]

include hnew in
/-- The edges of the three tetrahedra by places. -/
theorem listEdge_new (j : Fin 3) {p q : Fin 4} (h : p < q) :
    K'.listEdge ℓ' (m.tet' (.inr j)) p q = m.span (newPoint j p) (newPoint j q) := by
  rw [listEdge, hnew, m.edge_new j p q h]

variable {R : Type*} [CommRing R]

include hold hnew hkept in
/-- Values by types agreeing on the kept tetrahedra, of sum one at each tetrahedron and related
as the five tetrahedra require, pair with values on the edges alike, up to twice the value on the
axis. -/
theorem edgePairing_eq (T : K.Tet → Fin 3 → R) (T' : K'.Tet → Fin 3 → R)
    (hT : ∀ t, T' (m.tet' (.inl t)) = T (m.tet (.inl t)))
    (hs : ∀ t, T t 0 + T t 1 + T t 2 = 1) (hs' : ∀ t, T' t 0 + T' t 1 + T' t 2 = 1)
    (hA1 : T (m.tet (.inr 0)) 0 = T' (m.tet' (.inr 1)) 0 + T' (m.tet' (.inr 2)) 0)
    (hA3 : T (m.tet (.inr 1)) 0 = T' (m.tet' (.inr 0)) 0 + T' (m.tet' (.inr 1)) 0)
    (hB1 : T (m.tet (.inr 0)) 1 = T' (m.tet' (.inr 2)) 1 + T' (m.tet' (.inr 0)) 0)
    (hB3 : T (m.tet (.inr 1)) 1 = T' (m.tet' (.inr 0)) 1 + T' (m.tet' (.inr 2)) 0)
    (hB2 : T' (m.tet' (.inr 1)) 1 = T (m.tet (.inr 0)) 1 + T (m.tet (.inr 1)) 1)
    (l : K'.Edge → R) :
    K'.edgePairing ℓ' T' l =
      K.edgePairing ℓ T (fun e => l (m.edgeMap (.inl e))) + 2 * l (m.edgeMap (.inr ())) := by
  have hk : ∀ t i, K'.typeValue ℓ' l (m.tet' (.inl t)) i =
      K.typeValue ℓ (fun e => l (m.edgeMap (.inl e))) (m.tet (.inl t)) i := fun t i => by
    fin_cases i <;> simp [typeValue, oppositePair, m.listEdge_kept hkept]
  simp only [edgePairing, ← m.tet.sum_comp, ← m.tet'.sum_comp, Fintype.sum_sum_type, hT, hk]
  rw [add_assoc]
  congr 1
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul, typeValue_zero, typeValue_one,
    typeValue_two]
  simp (disch := decide) only [m.listEdge_old hold, m.listEdge_new hnew]
  simp only [oldPoint, newPoint, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← m.span_axis]
  have e1 := hs (m.tet (.inr 0))
  have e3 := hs (m.tet (.inr 1))
  have e4 := hs' (m.tet' (.inr 0))
  have e2 := hs' (m.tet' (.inr 1))
  have e0 := hs' (m.tet' (.inr 2))
  rw [show T (m.tet (.inr 0)) 2 = 1 - T (m.tet (.inr 0)) 0 - T (m.tet (.inr 0)) 1 by
      linear_combination e1,
    show T (m.tet (.inr 1)) 2 = 1 - T (m.tet (.inr 1)) 0 - T (m.tet (.inr 1)) 1 by
      linear_combination e3,
    show T' (m.tet' (.inr 0)) 2 = 1 - T' (m.tet' (.inr 0)) 0 - T' (m.tet' (.inr 0)) 1 by
      linear_combination e4,
    show T' (m.tet' (.inr 1)) 2 = 1 - T' (m.tet' (.inr 1)) 0 - T' (m.tet' (.inr 1)) 1 by
      linear_combination e2,
    show T' (m.tet' (.inr 2)) 2 = 1 - T' (m.tet' (.inr 2)) 0 - T' (m.tet' (.inr 2)) 1 by
      linear_combination e0, hB2, hB1, hB3, hA1, hA3]
  ring

include hnew hkept in
/-- The pairing with the indicator of the axis sees the three new tetrahedra only. -/
theorem edgePairing_axis (T' : K'.Tet → Fin 3 → R) :
    K'.edgePairing ℓ' T' (fun x => if x = m.edgeMap (.inr ()) then (1 : R) else 0) =
      T' (m.tet' (.inr 0)) 2 + T' (m.tet' (.inr 1)) 1 + T' (m.tet' (.inr 2)) 2 := by
  have hne : ∀ e, m.edgeMap (.inl e) ≠ m.edgeMap (.inr ()) := fun e => by simp
  have hk : ∀ t i, K'.typeValue ℓ' (fun x => if x = m.edgeMap (.inr ()) then (1 : R) else 0)
      (m.tet' (.inl t)) i = 0 := fun t i => by
    fin_cases i <;> simp [typeValue, oppositePair, m.listEdge_kept hkept]
  have hspan : ∀ j k : Fin 5, j < k → (if m.span j k = m.edgeMap (.inr ()) then (1 : R) else 0) =
      if (j, k) = (1, 3) then 1 else 0 := fun j k h => by
    by_cases hjk : (j, k) = (1, 3)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hjk
      simp [m.span_axis]
    · obtain ⟨e, he⟩ := m.exists_span_eq h hjk
      simp [hjk, he]
  simp only [edgePairing, ← m.tet'.sum_comp, Fintype.sum_sum_type, hk, smul_zero, sum_const_zero,
    zero_add]
  simp only [Fin.sum_univ_three, typeValue_zero, typeValue_one, typeValue_two]
  simp (disch := decide) only [m.listEdge_new hnew, hspan]
  simp [newPoint]

variable {N : ℕ}

include hold hnew hkept in
/-- A charge before the move gives one after it. -/
theorem exists_charge_big {c : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c) :
    ∃ c', K'.IsChargeMod N c' ∧
      (∀ t, K'.typeCharge ℓ' c' (m.tet' (.inl t)) = K.typeCharge ℓ c (m.tet (.inl t))) ∧
      let T := K.typeCharge ℓ c
      let T' := K'.typeCharge ℓ' c'
      T (m.tet (.inr 0)) 0 = T' (m.tet' (.inr 1)) 0 + T' (m.tet' (.inr 2)) 0 ∧
      T (m.tet (.inr 1)) 0 = T' (m.tet' (.inr 0)) 0 + T' (m.tet' (.inr 1)) 0 ∧
      T (m.tet (.inr 0)) 1 = T' (m.tet' (.inr 2)) 1 + T' (m.tet' (.inr 0)) 0 ∧
      T (m.tet (.inr 1)) 1 = T' (m.tet' (.inr 0)) 1 + T' (m.tet' (.inr 2)) 0 ∧
      T' (m.tet' (.inr 1)) 1 = T (m.tet (.inr 0)) 1 + T (m.tet (.inr 1)) 1 := by
  set T := K.typeCharge ℓ c
  let a1 := T (m.tet (.inr 0)) 0
  let b1 := T (m.tet (.inr 0)) 1
  let a3 := T (m.tet (.inr 1)) 0
  let b3 := T (m.tet (.inr 1)) 1
  let T' : K'.Tet → Fin 3 → ZMod N := Sum.elim (fun t => T (m.tet (.inl t)))
    ![![a3, b3 - a1, 1 - a3 - (b3 - a1)], ![0, b1 + b3, 1 - (b1 + b3)],
      ![a1, b1 - a3, 1 - a1 - (b1 - a3)]] ∘ m.tet'.symm
  have hT : ∀ t, T' (m.tet' (.inl t)) = T (m.tet (.inl t)) := fun t => by simp [T']
  have hs : ∀ t, T t 0 + T t 1 + T t 2 = 1 := fun t => hc.sum_typeCharge t
  have hs' : ∀ t, T' t 0 + T' t 1 + T' t 2 = 1 := fun t => by
    obtain ⟨t | j, rfl⟩ := m.tet'.surjective t
    · rw [hT]; exact hs _
    · fin_cases j <;> simp [T']
  refine ⟨K'.ofTypeCharge ℓ' T', isChargeMod_ofTypeCharge hs' fun e => ?_, ?_⟩
  · rw [m.edgePairing_eq hold hnew hkept T T' hT hs hs' (by simp [T', a1]) (by simp [T', a3])
      (by simp [T', a3, b1]) (by simp [T', a1, b3]) (by simp [T', b1, b3])]
    obtain ⟨e | ⟨⟩, rfl⟩ := m.edgeMap.surjective e
    · simpa [m.link_kept] using hc.edgePairing_single e
    · simp [edgePairing, typeValue, m.axis_notMem]
  · simp [typeCharge_ofTypeCharge, T', a1, a3, b1, b3]

include hold hnew hkept in
/-- A charge after the move gives one before it. -/
theorem exists_charge_small {c' : K'.Tet → Fin 4 → Fin 4 → ZMod N} (hc' : K'.IsChargeMod N c') :
    ∃ c, K.IsChargeMod N c ∧
      (∀ t, K'.typeCharge ℓ' c' (m.tet' (.inl t)) = K.typeCharge ℓ c (m.tet (.inl t))) ∧
      let T := K.typeCharge ℓ c
      let T' := K'.typeCharge ℓ' c'
      T (m.tet (.inr 0)) 0 = T' (m.tet' (.inr 1)) 0 + T' (m.tet' (.inr 2)) 0 ∧
      T (m.tet (.inr 1)) 0 = T' (m.tet' (.inr 0)) 0 + T' (m.tet' (.inr 1)) 0 ∧
      T (m.tet (.inr 0)) 1 = T' (m.tet' (.inr 2)) 1 + T' (m.tet' (.inr 0)) 0 ∧
      T (m.tet (.inr 1)) 1 = T' (m.tet' (.inr 0)) 1 + T' (m.tet' (.inr 2)) 0 ∧
      T' (m.tet' (.inr 1)) 1 = T (m.tet (.inr 0)) 1 + T (m.tet (.inr 1)) 1 := by
  set T' := K'.typeCharge ℓ' c'
  let a4 := T' (m.tet' (.inr 0)) 0
  let b4 := T' (m.tet' (.inr 0)) 1
  let a2 := T' (m.tet' (.inr 1)) 0
  let a0 := T' (m.tet' (.inr 2)) 0
  let b0 := T' (m.tet' (.inr 2)) 1
  let T : K.Tet → Fin 3 → ZMod N := Sum.elim (fun t => T' (m.tet' (.inl t)))
    ![![a2 + a0, b0 + a4, 1 - (a2 + a0) - (b0 + a4)],
      ![a4 + a2, b4 + a0, 1 - (a4 + a2) - (b4 + a0)]] ∘ m.tet.symm
  have hT : ∀ t, T' (m.tet' (.inl t)) = T (m.tet (.inl t)) := fun t => by simp [T]
  have hs' : ∀ t, T' t 0 + T' t 1 + T' t 2 = 1 := fun t => hc'.sum_typeCharge t
  have hs : ∀ t, T t 0 + T t 1 + T t 2 = 1 := fun t => by
    obtain ⟨t | j, rfl⟩ := m.tet.surjective t
    · rw [← hT]; exact hs' _
    · fin_cases j <;> simp [T]
  have hB2 : T' (m.tet' (.inr 1)) 1 = T (m.tet (.inr 0)) 1 + T (m.tet (.inr 1)) 1 := by
    have h := hc'.edgePairing_single (ℓ := ℓ') (m.edgeMap (.inr ()))
    rw [m.edgePairing_axis hnew hkept, if_neg m.axis_notMem] at h
    simp [T, a4, b4, a0, b0]
    linear_combination h - hs' (m.tet' (.inr 0)) - hs' (m.tet' (.inr 2))
  refine ⟨K.ofTypeCharge ℓ T, isChargeMod_ofTypeCharge hs fun e => ?_, ?_⟩
  · have h := m.edgePairing_eq hold hnew hkept T T' hT hs hs' (by simp [T, a2, a0])
      (by simp [T, a4, a2]) (by simp [T, b0, a4]) (by simp [T, b4, a0]) hB2
      (fun x => if x = m.edgeMap (.inl e) then (1 : ZMod N) else 0)
    rw [hc'.edgePairing_single] at h
    simp [m.link_kept] at h
    exact h.symm
  · rw [typeCharge_ofTypeCharge]
    exact ⟨hT, by simp [T, a2, a0], by simp [T, a4, a2], by simp [T, b0, a4],
      by simp [T, b4, a0], hB2⟩

variable [NeZero N]

include hold hnew hkept in
/-- **The cyclic state sum across a 2-3 move** for the listings of the five vertices in increasing
order, the roots of the five tetrahedra those of five vectors. -/
theorem rootEq_cyclicSum (hN : Odd N) (hne : ∀ v : K'.Vertex, ∃ t a, K'.vertex t a = v)
    (r' : K'.Edge → ℂ) (W : Fin 5 → Fin 2 → ℂ)
    (hW : ∀ j k, j < k → det2 (W j) (W k) ≠ 0)
    (haxis : Dilogarithm.edgeRoot N (det2 (W 1) (W 3)) ^ 2 = r' (m.span 1 3) ^ 2)
    {q : K.Tet → Fin 3 → ℂ} {q' : K'.Tet → Fin 3 → ℂ}
    (hqk : ∀ t, q' (m.tet' (.inl t)) = q (m.tet (.inl t)))
    (hqo : ∀ j, q (m.tet (.inr j)) = -quadRoot N (W ∘ oldPoint j))
    (hqn : ∀ j, q' (m.tet' (.inr j)) = -quadRoot N (W ∘ newPoint j))
    {c : K.Tet → Fin 4 → Fin 4 → ZMod N} {c' : K'.Tet → Fin 4 → Fin 4 → ZMod N}
    (hT : ∀ t, K'.typeCharge ℓ' c' (m.tet' (.inl t)) = K.typeCharge ℓ c (m.tet (.inl t)))
    (hrel : let T := K.typeCharge ℓ c
      let T' := K'.typeCharge ℓ' c'
      T (m.tet (.inr 0)) 0 = T' (m.tet' (.inr 1)) 0 + T' (m.tet' (.inr 2)) 0 ∧
      T (m.tet (.inr 1)) 0 = T' (m.tet' (.inr 0)) 0 + T' (m.tet' (.inr 1)) 0 ∧
      T (m.tet (.inr 0)) 1 = T' (m.tet' (.inr 2)) 1 + T' (m.tet' (.inr 0)) 0 ∧
      T (m.tet (.inr 1)) 1 = T' (m.tet' (.inr 0)) 1 + T' (m.tet' (.inr 2)) 0 ∧
      T' (m.tet' (.inr 1)) 1 = T (m.tet (.inr 0)) 1 + T (m.tet (.inr 1)) 1) :
    RootEq N (K'.cyclicSum N ℓ' r' q' c')
      (K.cyclicSum N ℓ (fun e => r' (m.edgeMap (.inl e))) q c) := by
  set r := fun e => r' (m.edgeMap (.inl e)) with hr
  let R : Fin 5 → Fin 5 → ℂ := fun j k => Dilogarithm.edgeRoot N (det2 (W j) (W k))
  obtain ⟨ξ, hξ, hloc⟩ := reducedEntry_pentagon hN True (r := R)
    (fun j k h => edgeRoot_ne_zero hN (hW j k h))
    (fun i j k l _ _ _ => by
      simp only [R, mul_pow, Dilogarithm.edgeRoot_pow hN]
      linear_combination det2_plucker (W i) (W j) (W k) (W l))
    (A := ![K'.typeCharge ℓ' c' (m.tet' (.inr 2)) 0, K.typeCharge ℓ c (m.tet (.inr 0)) 0,
      K'.typeCharge ℓ' c' (m.tet' (.inr 1)) 0, K.typeCharge ℓ c (m.tet (.inr 1)) 0,
      K'.typeCharge ℓ' c' (m.tet' (.inr 0)) 0])
    (B := ![K'.typeCharge ℓ' c' (m.tet' (.inr 2)) 1, K.typeCharge ℓ c (m.tet (.inr 0)) 1,
      K'.typeCharge ℓ' c' (m.tet' (.inr 1)) 1, K.typeCharge ℓ c (m.tet (.inr 1)) 1,
      K'.typeCharge ℓ' c' (m.tet' (.inr 0)) 1])
    hrel.1 hrel.2.1 hrel.2.2.1 hrel.2.2.2.1 hrel.2.2.2.2
  choose y hy hy' using m.face_kept
  let g : m.Kept → (m.OuterFace → ZMod N) → ℂ := fun t τ =>
    reducedEntry N (Equiv.Perm.sign (ℓ (m.tet (.inl t))) = 1) (q (m.tet (.inl t)))
      (K.typeCharge ℓ c (m.tet (.inl t)) 0) (K.typeCharge ℓ c (m.tet (.inl t)) 1)
      (τ (y t (ℓ (m.tet (.inl t)) 3))) (τ (y t (ℓ (m.tet (.inl t)) 1)))
      (τ (y t (ℓ (m.tet (.inl t)) 2))) (τ (y t (ℓ (m.tet (.inl t)) 0)))
  have hk : ∀ (t : m.Kept) (σ : K'.Face → ZMod N),
      K'.cyclicWeight N ℓ' q' c' σ (m.tet' (.inl t)) = g t (σ ∘ fun x => m.face' (.inl x)) := by
    intro t σ
    have e0 := congrFun (hT t) 0
    have e1 := congrFun (hT t) 1
    simp only [typeCharge, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    simp only [g, cyclicWeight, hqk, hkept, listFace, hy', Function.comp_apply, typeCharge,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hkept] at e0 e1
    rw [e0, e1]
  have hk' : ∀ (t : m.Kept) (σ : K.Face → ZMod N),
      K.cyclicWeight N ℓ q c σ (m.tet (.inl t)) = g t (σ ∘ fun x => m.face (.inl x)) := by
    intro t σ
    simp [g, cyclicWeight, listFace, hy, typeCharge]
  have hcontr : K'.cyclicContraction N ℓ' q' c' =
      ξ * R 1 3 ^ (2 * (N / 2)) * K.cyclicContraction N ℓ q c := by
    refine sum_prod_exchange (fun x => m.face' (.inl x)) (fun x => m.face (.inl x))
      (Function.Embedding.inl.trans m.tet'.toEmbedding)
      (Function.Embedding.inl.trans m.tet.toEmbedding)
      (fun t σ => K'.cyclicWeight N ℓ' q' c' σ t) (fun t σ => K.cyclicWeight N ℓ q c σ t) g hk hk'
      _ fun τ => ?_
    rw [compl_map_inl_eq m.tet', compl_map_inl_eq m.tet, sum_fiber_sumEquiv m.face',
      sum_fiber_sumEquiv m.face]
    simp only [prod_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Function.Embedding.inr_apply, Fin.prod_univ_two, Fin.prod_univ_three]
    rw [← (Equiv.funUnique Unit (ZMod N)).symm.sum_comp, ← Fintype.piFinset_univ,
      sum_piFinset_fin_three]
    have hTrue : ∀ {P : Prop} [Decidable P], P → ∀ q x x' α β γ δ,
        reducedEntry N P q x x' α β γ δ = reducedEntry N True q x x' α β γ δ :=
      fun {P} _ hP _ _ _ _ _ _ _ => by simp [reducedEntry, chargeKernel, hP]
    have hW' : ∀ j σ, K'.cyclicWeight N ℓ' q' c' σ (m.tet' (.inr j)) =
        reducedEntry N True
          ![-(R (newPoint j 0) (newPoint j 1) * R (newPoint j 2) (newPoint j 3)),
            -(R (newPoint j 1) (newPoint j 2) * R (newPoint j 0) (newPoint j 3)),
            R (newPoint j 0) (newPoint j 2) * R (newPoint j 1) (newPoint j 3)]
          (K'.typeCharge ℓ' c' (m.tet' (.inr j)) 0) (K'.typeCharge ℓ' c' (m.tet' (.inr j)) 1)
          (σ (m.face' (newFace m.outer j 3))) (σ (m.face' (newFace m.outer j 1)))
          (σ (m.face' (newFace m.outer j 2))) (σ (m.face' (newFace m.outer j 0))) := by
      intro j σ
      rw [cyclicWeight, hTrue (by rw [hnew, m.sign_order'])]
      simp [hqn, quadRoot, R, listFace, hnew, m.face_new, typeCharge]
    have hW : ∀ j σ, K.cyclicWeight N ℓ q c σ (m.tet (.inr j)) =
        reducedEntry N True
          ![-(R (oldPoint j 0) (oldPoint j 1) * R (oldPoint j 2) (oldPoint j 3)),
            -(R (oldPoint j 1) (oldPoint j 2) * R (oldPoint j 0) (oldPoint j 3)),
            R (oldPoint j 0) (oldPoint j 2) * R (oldPoint j 1) (oldPoint j 3)]
          (K.typeCharge ℓ c (m.tet (.inr j)) 0) (K.typeCharge ℓ c (m.tet (.inr j)) 1)
          (σ (m.face (oldFace m.outer j 3))) (σ (m.face (oldFace m.outer j 1)))
          (σ (m.face (oldFace m.outer j 2))) (σ (m.face (oldFace m.outer j 0))) := by
      intro j σ
      rw [cyclicWeight, hTrue (by rw [hold, m.sign_order])]
      simp [hqo, quadRoot, R, listFace, hold, m.face_old, typeCharge]
    simp only [hW, hW', oldPoint, newPoint, oldFace, newFace, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const]
    exact hloc (τ (m.outer 1 2)) (τ (m.outer 0 2)) (τ (m.outer 0 1)) (τ (m.outer 1 1))
      (τ (m.outer 1 0)) (τ (m.outer 0 0))
  have hcard : Fintype.card K'.Vertex = Fintype.card K.Vertex :=
    (Fintype.card_of_bijective ⟨m.vertexMap.injective, m.vertexMap_surjective hne⟩).symm
  have hprod : ∏ e ∈ univ.filter (· ∉ K'.link), r' e ^ (2 * (N / 2)) =
      R 1 3 ^ (2 * (N / 2)) * ∏ e ∈ univ.filter (· ∉ K.link), r e ^ (2 * (N / 2)) := by
    rw [show R 1 3 ^ (2 * (N / 2)) = r' (m.span 1 3) ^ (2 * (N / 2)) by
        rw [pow_mul, pow_mul, ← haxis], prod_filter, prod_filter, ← m.edgeMap.prod_comp,
      Fintype.prod_sum_type]
    simp [hr, m.span_axis, m.link_kept, m.axis_notMem, mul_comm]
  refine ⟨ξ, hξ, ?_⟩
  simp only [cyclicSum, hcard, hprod, hcontr, mul_inv]
  have h13' : R 1 3 ^ (2 * (N / 2)) ≠ 0 :=
    pow_ne_zero _ (edgeRoot_ne_zero hN (hW 1 3 (by decide)))
  field_simp

end Listed

section Decoration

/-- A decoration gives five vectors, carried to the first apex, with the squared brackets of the
ten edges. -/
theorem exists_bipyramidVectors (D' : K'.Decoration) :
    ∃ V : Fin 5 → Fin 2 → ℂ,
      ∀ j k, j < k → det2 (V j) (V k) ^ 2 = D'.sqBracket (m.span j k) := by
  let u : Fin 5 → K'.Vertex := fun j => m.vertexMap (m.point j)
  let e : Fin 5 → K'.Edge := fun j => if j < 1 then m.span j 1 else m.span 1 j
  let V : Fin 5 → Fin 2 → ℂ := fun j =>
    if j = 1 then D'.point (u 1) else moveVec (D'.value (e j) (u 1)) (D'.point (u j))
  refine ⟨V, fun j k h => ?_⟩
  have key : ∀ j k : Fin 5, j < k →
      ∃ (i : Fin 3) (q a b : Fin 4), newPoint i q = 1 ∧ a < b ∧ newPoint i a = j ∧
        newPoint i b = k := by
    decide
  obtain ⟨i, q, a, b, hq, hab, rfl, rfl⟩ := key j k h
  have hV : ∀ p, V (newPoint i p) =
      D'.carriedPoint (m.tet' (.inr i)) (m.order' i q) (m.order' i p) := by
    intro p
    have hp : newPoint i p = 1 ↔ q = p :=
      (show ∀ (i : Fin 3) (q p : Fin 4), newPoint i q = 1 → (newPoint i p = 1 ↔ q = p) by decide)
        i q p hq
    simp only [V, Decoration.carriedPoint, hp, (m.order' i).injective.eq_iff, m.vertex_new]
    split_ifs with hqp
    · simp [u, hq]
    · have hlt : ∀ (i : Fin 3) (q p : Fin 4), q ≠ p → newPoint i q = 1 →
          (newPoint i p < 1 ↔ p < q) := by decide
      have he : e (newPoint i p) = K'.edge (m.tet' (.inr i)) (m.order' i q) (m.order' i p) := by
        simp only [e, hlt i q p hqp hq]
        split_ifs with h'
        · rw [← K'.edge_symm _ (m.order' i q), m.edge_new i p q h', hq]
        · rw [m.edge_new i q p (lt_of_le_of_ne (not_lt.1 h') hqp), hq]
      simp only [he, u, hq]
  rw [hV, hV, D'.sq_det2_carriedPoint _ _ ((m.order' i).injective.ne hab.ne),
    m.edge_new i a b hab]

variable {N : ℕ} [NeZero N] {D : K.Decoration} {D' : K'.Decoration}

include m in
/-- A decoration of the smaller side with the brackets of a full one of the bigger side is
full. -/
theorem isFull_of_sqBracket_eq (hD' : D'.IsFull)
    (hDD' : ∀ e, D'.sqBracket (m.edgeMap (.inl e)) = D.sqBracket e) : D.IsFull :=
  fun e => hDD' e ▸ hD' _

/-- The pairs of a lift at the five points have the squared brackets of the ten edges. -/
theorem sq_det2_point {V' : K'.Vertex → Fin 2 → ℂ} (hV' : D'.IsLift V') {j k : Fin 5}
    (h : j < k) :
    det2 (V' (m.vertexMap (m.point j))) (V' (m.vertexMap (m.point k))) ^ 2 =
      D'.sqBracket (m.span j k) := by
  have key : ∀ j k : Fin 5, j < k →
      ∃ (i : Fin 3) (a b : Fin 4), a < b ∧ newPoint i a = j ∧ newPoint i b = k := by decide
  obtain ⟨i, a, b, hab, rfl, rfl⟩ := key j k h
  rw [← m.vertex_new, ← m.vertex_new, hV' _ _ _ ((m.order' i).injective.ne hab.ne),
    m.edge_new i a b hab]

/-- A lift after the move gives one before it. -/
theorem isLift_small (hDD' : ∀ e, D'.sqBracket (m.edgeMap (.inl e)) = D.sqBracket e)
    {V' : K'.Vertex → Fin 2 → ℂ} (hV' : D'.IsLift V') : D.IsLift (V' ∘ m.vertexMap) := by
  intro t a b hab
  obtain ⟨t | j, rfl⟩ := m.tet.surjective t
  · simpa [m.vertex_kept, m.edge_kept _ _ _ hab, hDD'] using hV' (m.tet' (.inl t)) a b hab
  obtain ⟨p, rfl⟩ := (m.order j).surjective a
  obtain ⟨p', rfl⟩ := (m.order j).surjective b
  have hlt : ∀ (j : Fin 2) (p p' : Fin 4), p < p' → oldPoint j p < oldPoint j p' := by decide
  simp only [Function.comp_apply, m.vertex_old]
  rcases lt_or_gt_of_ne (ne_of_apply_ne (m.order j) hab) with h | h
  · rw [m.sq_det2_point hV' (hlt j p p' h), ← hDD', m.edge_old j p p' h]
  · rw [det2_comm, neg_sq, m.sq_det2_point hV' (hlt j p' p h), ← hDD', ← m.edge_old j p' p h,
      K.edge_symm]

/-- A lift before the move gives one after it. -/
theorem exists_isLift_big (hne : ∀ v : K'.Vertex, ∃ t a, K'.vertex t a = v) (hD' : D'.IsFull)
    (hDD' : ∀ e, D'.sqBracket (m.edgeMap (.inl e)) = D.sqBracket e)
    {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V) :
    ∃ V', D'.IsLift V' ∧ V' ∘ m.vertexMap = V := by
  let e := Equiv.ofBijective _ ⟨m.vertexMap.injective, m.vertexMap_surjective hne⟩
  let V' : K'.Vertex → Fin 2 → ℂ := fun v => V (e.symm v)
  have he : ∀ v, V' (m.vertexMap v) = V v := fun v => congrArg V (e.symm_apply_apply v)
  have hp : ∀ j k : Fin 5, j < k → (j, k) ≠ (1, 3) →
      det2 (V (m.point j)) (V (m.point k)) ^ 2 = D'.sqBracket (m.span j k) := fun j k h h13 => by
    have key : ∀ j k : Fin 5, j < k → (j, k) ≠ (1, 3) →
        ∃ i a b, a < b ∧ oldPoint i a = j ∧ oldPoint i b = k := by decide
    obtain ⟨i, a, b, hab, rfl, rfl⟩ := key j k h h13
    rw [← m.vertex_old, ← m.vertex_old, hV _ _ _ ((m.order i).injective.ne hab.ne),
      ← m.edge_old i a b hab, hDD']
  obtain ⟨U, hU⟩ := m.exists_bipyramidVectors D'
  have h13 := sq_det2_bipyramid (W := fun j => V (m.point j)) (U := U)
    (fun j k h hjk => by rw [hp j k h hjk, hU j k h])
    fun j k h _ hd => hD' (m.span j k) (by rw [← hU j k h, hd, zero_pow two_ne_zero])
  have hall : ∀ j k : Fin 5, j < k →
      det2 (V (m.point j)) (V (m.point k)) ^ 2 = D'.sqBracket (m.span j k) := fun j k h => by
    by_cases hjk : (j, k) = (1, 3)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hjk
      exact h13.trans (hU 1 3 h)
    · exact hp j k h hjk
  refine ⟨V', fun t a b hab => ?_, funext he⟩
  obtain ⟨t | i, rfl⟩ := m.tet'.surjective t
  · rw [m.vertex_kept, m.vertex_kept, he, he, m.edge_kept _ _ _ hab, hDD', hV _ _ _ hab]
  obtain ⟨p, rfl⟩ := (m.order' i).surjective a
  obtain ⟨p', rfl⟩ := (m.order' i).surjective b
  have hlt : ∀ (i : Fin 3) (p p' : Fin 4), p < p' → newPoint i p < newPoint i p' := by decide
  rw [m.vertex_new, m.vertex_new, he, he]
  rcases lt_or_gt_of_ne (ne_of_apply_ne (m.order' i) hab) with h | h
  · rw [hall _ _ (hlt i p p' h), m.edge_new i p p' h]
  · rw [det2_comm, neg_sq, hall _ _ (hlt i p' p h), ← m.edge_new i p' p h, K'.edge_symm]

/-- The sums of two decorations with equal brackets on the common edges, for charges related
along the move and any listings. -/
theorem phaseEq_decoratedSum (hN : Odd N) (hne : ∀ v : K'.Vertex, ∃ t a, K'.vertex t a = v)
    (hD' : D'.IsFull) (hDD' : ∀ e, D'.sqBracket (m.edgeMap (.inl e)) = D.sqBracket e)
    (hℓ : K.IsListing ℓ) (hℓ' : K'.IsListing ℓ') {rk' : K'.Vertex ↪ ℕ}
    (hrk : StrictMono (rk' ∘ m.vertexMap ∘ m.point))
    {c : K.Tet → Fin 4 → Fin 4 → ZMod N} {c' : K'.Tet → Fin 4 → Fin 4 → ZMod N}
    (hc : K.IsChargeMod N c) (hc' : K'.IsChargeMod N c')
    (hT : ∀ t, K'.typeCharge (K'.rankOrder rk') c' (m.tet' (.inl t)) =
      K.typeCharge (K.rankOrder (m.vertexMap.trans rk')) c (m.tet (.inl t)))
    (hrel : let T := K.typeCharge (K.rankOrder (m.vertexMap.trans rk')) c
      let T' := K'.typeCharge (K'.rankOrder rk') c'
      T (m.tet (.inr 0)) 0 = T' (m.tet' (.inr 1)) 0 + T' (m.tet' (.inr 2)) 0 ∧
      T (m.tet (.inr 1)) 0 = T' (m.tet' (.inr 0)) 0 + T' (m.tet' (.inr 1)) 0 ∧
      T (m.tet (.inr 0)) 1 = T' (m.tet' (.inr 2)) 1 + T' (m.tet' (.inr 0)) 0 ∧
      T (m.tet (.inr 1)) 1 = T' (m.tet' (.inr 0)) 1 + T' (m.tet' (.inr 2)) 0 ∧
      T' (m.tet' (.inr 1)) 1 = T (m.tet (.inr 0)) 1 + T (m.tet (.inr 1)) 1) :
    PhaseEq N (D'.decoratedSum N ℓ' c') (D.decoratedSum N ℓ c) ∧
      ∀ V', D'.IsLift V' →
        RootEq N (D'.liftedSum N ℓ' V' c') (D.liftedSum N ℓ (V' ∘ m.vertexMap) c) := by
  have hD := m.isFull_of_sqBracket_eq hD' hDD'
  have hroot : (fun e => D'.edgeRoot N (m.edgeMap (.inl e))) = D.edgeRoot N :=
    funext fun e => by simp [Decoration.edgeRoot, hDD']
  have hr' := Decoration.isRootSystem_edgeRoot (N := N) hD'
  have hr := Decoration.isRootSystem_edgeRoot (N := N) hD
  have hold := fun j => m.rankOrder_old hrk j
  have hnew := fun j => m.rankOrder_new hrk j
  have hkept := fun t => m.rankOrder_kept rk' t
  set ρ := K.rankOrder (m.vertexMap.trans rk')
  set ρ' := K'.rankOrder rk'
  have hsum : ∀ W : Fin 5 → Fin 2 → ℂ,
      (∀ j k, j < k → det2 (W j) (W k) ^ 2 = D'.sqBracket (m.span j k)) →
      ∀ (q : K.Tet → Fin 3 → ℂ) (q' : K'.Tet → Fin 3 → ℂ),
        (∀ t, q' (m.tet' (.inl t)) = q (m.tet (.inl t))) →
        (∀ j, q (m.tet (.inr j)) = -quadRoot N (W ∘ oldPoint j)) →
        (∀ j, q' (m.tet' (.inr j)) = -quadRoot N (W ∘ newPoint j)) →
        RootEq N (K'.cyclicSum N ρ' (D'.edgeRoot N) q' c')
          (K.cyclicSum N ρ (D.edgeRoot N) q c) := fun W hW q q' hqk hqo hqn => by
    rw [← hroot]
    refine m.rootEq_cyclicSum hold hnew hkept hN hne _ W (fun j k h hd => ?_) ?_
      hqk hqo hqn hT hrel
    · exact hD' (m.span j k) (by rw [← hW j k h, hd, zero_pow two_ne_zero])
    · rw [Dilogarithm.edgeRoot_sq, hW 1 3 (by decide), Decoration.edgeRoot]
  refine ⟨?_, fun V' hV' => ?_⟩
  · obtain ⟨W, hW⟩ := m.exists_bipyramidVectors D'
    let q : K.Tet → Fin 3 → ℂ := Sum.elim (fun t => K.tetRoots N ρ (D.edgeRoot N) (m.tet (.inl t)))
      (fun j => -quadRoot N (W ∘ oldPoint j)) ∘ m.tet.symm
    let q' : K'.Tet → Fin 3 → ℂ :=
      Sum.elim (fun t => K.tetRoots N ρ (D.edgeRoot N) (m.tet (.inl t)))
        (fun j => -quadRoot N (W ∘ newPoint j)) ∘ m.tet'.symm
    have hroots : ∀ t, K'.tetRoots N ρ' (D'.edgeRoot N) (m.tet' (.inl t)) =
        K.tetRoots N ρ (D.edgeRoot N) (m.tet (.inl t)) := fun t => by
      simp (disch := decide) only [tetRoots, m.listEdge_kept hkept, ← hroot]
    have hW' : ∀ j k, j < k → Dilogarithm.edgeRoot N (det2 (W j) (W k)) ^ 2 =
        D'.edgeRoot N (m.span j k) ^ 2 := fun j k h => by
      rw [Dilogarithm.edgeRoot_sq, hW j k h, Decoration.edgeRoot]
    have hlt : (∀ (j : Fin 2) (p p' : Fin 4), p < p' → oldPoint j p < oldPoint j p') ∧
        ∀ (j : Fin 3) (p p' : Fin 4), p < p' → newPoint j p < newPoint j p' := by decide
    have hso := fun j => Decoration.neg_quadRoot_spec (N := N) hN (W ∘ oldPoint j)
      (a := fun p p' => D'.edgeRoot N (m.span (oldPoint j p) (oldPoint j p')))
      fun p p' h => hW' _ _ (hlt.1 j p p' h)
    have hsn := fun j => Decoration.neg_quadRoot_spec (N := N) hN (W ∘ newPoint j)
      (a := fun p p' => D'.edgeRoot N (m.span (newPoint j p) (newPoint j p')))
      fun p p' h => hW' _ _ (hlt.2 j p p' h)
    have e₁ : PhaseEq N (K'.cyclicSum N ρ' (D'.edgeRoot N) q' c')
        (D'.decoratedSum N ρ' c') := by
      refine phaseEq_cyclicSum_tetRoots hN hr' ρ' (fun t => ?_) (fun t i => ?_) c' <;>
        obtain ⟨t | j, rfl⟩ := m.tet'.surjective t
      · simpa [q'] using (hr.tetRoots_spec hN ρ (m.tet (.inl t))).1
      · simpa [q'] using (hsn j).1
      · simp [q', hroots]
      · rw [tetRoots, signedTriple_sq]
        simpa (disch := decide) [q', m.listEdge_new hnew] using (hsn j).2 i
    have e₂ : PhaseEq N (K.cyclicSum N ρ (D.edgeRoot N) q c) (D.decoratedSum N ρ c) := by
      refine phaseEq_cyclicSum_tetRoots hN hr ρ (fun t => ?_) (fun t i => ?_) c <;>
        obtain ⟨t | j, rfl⟩ := m.tet.surjective t
      · simpa [q] using (hr.tetRoots_spec hN ρ (m.tet (.inl t))).1
      · simpa [q] using (hso j).1
      · simp [q]
      · rw [tetRoots, signedTriple_sq]
        simpa (disch := decide) [q, ← hroot, m.listEdge_old hold] using (hso j).2 i
    have h := e₁.symm.trans ((hsum W hW q q' (fun t => by simp [q, q']) (fun j => by simp [q])
      fun j => by simp [q']).phaseEq.trans e₂)
    exact ((phaseEq_cyclicSum_listing hN (K'.isListing_rankOrder rk') hℓ' hr' hc').trans h).trans
      (phaseEq_cyclicSum_listing hN hℓ (K.isListing_rankOrder _) hr hc)
  · have hV := m.isLift_small hDD' hV'
    have h := hsum (fun j => V' (m.vertexMap (m.point j)))
      (fun j k h => m.sq_det2_point hV' h) (Decoration.liftRoots N ρ (V' ∘ m.vertexMap))
      (Decoration.liftRoots N ρ' V')
      (fun t => by simp [Decoration.liftRoots, hkept, m.vertex_kept])
      (fun j => by simp [Decoration.liftRoots, hold, m.vertex_old, Function.comp_def])
      fun j => by simp [Decoration.liftRoots, hnew, m.vertex_new, Function.comp_def]
    exact ((hV'.rootEq_liftedSum_listing hN hD' (K'.isListing_rankOrder rk') hℓ' hc').trans h).trans
      (hV.rootEq_liftedSum_listing hN hD hℓ (K.isListing_rankOrder _) hc)

/-- **From two tetrahedra to three.** Every charge before a 2-3 move has one after it with the
same state sum up to a phase. -/
theorem exists_decoratedSum_big (hN : Odd N) (hne : ∀ v : K'.Vertex, ∃ t a, K'.vertex t a = v)
    (hD' : D'.IsFull) (hDD' : ∀ e, D'.sqBracket (m.edgeMap (.inl e)) = D.sqBracket e)
    (hℓ : K.IsListing ℓ) (hℓ' : K'.IsListing ℓ') {c : K.Tet → Fin 4 → Fin 4 → ZMod N}
    (hc : K.IsChargeMod N c) :
    ∃ c', K'.IsChargeMod N c' ∧
      PhaseEq N (D'.decoratedSum N ℓ' c') (D.decoratedSum N ℓ c) ∧
      ∀ V', D'.IsLift V' →
        RootEq N (D'.liftedSum N ℓ' V' c') (D.liftedSum N ℓ (V' ∘ m.vertexMap) c) := by
  obtain ⟨rk', hrk⟩ :=
    exists_rank_strictMono (m.vertexMap ∘ m.point) (m.vertexMap.injective.comp m.point_injective)
  obtain ⟨c', hc', hT, hrel⟩ := m.exists_charge_big (fun j => m.rankOrder_old hrk j)
    (fun j => m.rankOrder_new hrk j) (fun t => m.rankOrder_kept rk' t) hc
  exact ⟨c', hc', m.phaseEq_decoratedSum hN hne hD' hDD' hℓ hℓ' hrk hc hc' hT hrel⟩

/-- **From three tetrahedra to two.** Every charge after a 2-3 move has one before it with the
same state sum up to a phase. -/
theorem exists_decoratedSum_small (hN : Odd N) (hne : ∀ v : K'.Vertex, ∃ t a, K'.vertex t a = v)
    (hD' : D'.IsFull) (hDD' : ∀ e, D'.sqBracket (m.edgeMap (.inl e)) = D.sqBracket e)
    (hℓ : K.IsListing ℓ) (hℓ' : K'.IsListing ℓ') {c' : K'.Tet → Fin 4 → Fin 4 → ZMod N}
    (hc' : K'.IsChargeMod N c') :
    ∃ c, K.IsChargeMod N c ∧
      PhaseEq N (D'.decoratedSum N ℓ' c') (D.decoratedSum N ℓ c) ∧
      ∀ V', D'.IsLift V' →
        RootEq N (D'.liftedSum N ℓ' V' c') (D.liftedSum N ℓ (V' ∘ m.vertexMap) c) := by
  obtain ⟨rk', hrk⟩ :=
    exists_rank_strictMono (m.vertexMap ∘ m.point) (m.vertexMap.injective.comp m.point_injective)
  obtain ⟨c, hc, hT, hrel⟩ := m.exists_charge_small (fun j => m.rankOrder_old hrk j)
    (fun j => m.rankOrder_new hrk j) (fun t => m.rankOrder_kept rk' t) hc'
  exact ⟨c, hc, m.phaseEq_decoratedSum hN hne hD' hDD' hℓ hℓ' hrk hc hc' hT hrel⟩

/-- Charges pass from two tetrahedra to three. -/
theorem passes_big (hN : Odd N) (hne : ∀ v : K'.Vertex, ∃ t a, K'.vertex t a = v)
    (hD' : D'.IsFull) (hDD' : ∀ e, D'.sqBracket (m.edgeMap (.inl e)) = D.sqBracket e) :
    D.Passes N D' :=
  fun _ _ hℓ hℓ' _ hc => by
    obtain ⟨c', hc', h, hV'⟩ := m.exists_decoratedSum_big hN hne hD' hDD' hℓ hℓ' hc
    refine ⟨c', hc', h, fun V hV => ?_⟩
    obtain ⟨V', hlift, rfl⟩ := m.exists_isLift_big hne hD' hDD' hV
    exact ⟨V', hlift, hV' V' hlift⟩

/-- Charges pass from three tetrahedra to two. -/
theorem passes_small (hN : Odd N) (hne : ∀ v : K'.Vertex, ∃ t a, K'.vertex t a = v)
    (hD' : D'.IsFull) (hDD' : ∀ e, D'.sqBracket (m.edgeMap (.inl e)) = D.sqBracket e) :
    D'.Passes N D := fun _ _ hℓ' hℓ c' hc' => by
  obtain ⟨c, hc, h, hV⟩ := m.exists_decoratedSum_small hN hne hD' hDD' hℓ hℓ' hc'
  exact ⟨c, hc, h.symm, fun V' hV' => ⟨_, m.isLift_small hDD' hV', (hV V' hV').symm⟩⟩

end Decoration

end TetComplex.TwoThree

end SpineCalculus

end
