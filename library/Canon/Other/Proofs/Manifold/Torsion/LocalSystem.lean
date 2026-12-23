import Canon.Other.Proofs.Manifold.Torsion.ChainComplex
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Chains of a simplicial complex with coefficients in a local system

A local system on a finite simplicial complex whose vertices are numbered attaches to every edge
`a < b` an invertible matrix, the transport from `a` to `b`, composable on every triangle. The
simplicial chains with these coefficients are a based chain complex, whose torsion is the
Reidemeister torsion of the local system.

## Main definitions

* `Canon.SimplicialLocalSystem`: invertible transports along edges, composable on triangles;
* `Canon.SimplicialLocalSystem.chainComplex`: the based complex of chains with these coefficients.
-/

noncomputable section

namespace Canon

open Matrix

/-- A local system of free modules of rank `r` on a simplicial complex with numbered vertices: an
invertible matrix for each edge, read as the transport from its smaller vertex to its larger one,
such that on every triangle `a < b < c` the transports along `a b` and `b c` compose to that along
`a c`. The matrices are stored on all ordered pairs and are `1` on the pairs that are no edge read
upwards, so a local system is nothing but its values on the edges.


-/
structure SimplicialLocalSystem {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (F : Type*)
    [CommRing F] (r : ℕ) where
  /-- The transport from the first vertex to the second, on edges with increasing ends. -/
  transport : Fin n → Fin n → GL (Fin r) F
  /-- Transports compose on triangles. -/
  transport_mul : ∀ a b c, a < b → b < c → ({a, b, c} : Finset (Fin n)) ∈ K.faces →
    transport b c * transport a b = transport a c
  /-- No other pair carries a transport. -/
  transport_eq_one : ∀ a b, ¬ (a < b ∧ ({a, b} : Finset (Fin n)) ∈ K.faces) → transport a b = 1

open Classical in
/-- The local system with the given matrices on the edges read upwards. -/
def SimplicialLocalSystem.ofTransport {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {F : Type*}
    [CommRing F] {r : ℕ} (t : Fin n → Fin n → GL (Fin r) F)
    (ht : ∀ a b c, a < b → b < c → ({a, b, c} : Finset (Fin n)) ∈ K.faces →
      t b c * t a b = t a c) : SimplicialLocalSystem K F r where
  transport a b := if a < b ∧ ({a, b} : Finset (Fin n)) ∈ K.faces then t a b else 1
  transport_mul a b c hab hbc h := by
    have he : ∀ s : Finset (Fin n), s ⊆ {a, b, c} → s.Nonempty → s ∈ K.faces :=
      fun _ hs hne => K.isRelLowerSet_faces.mem_of_le h hs hne
    rw [if_pos ⟨hbc, he _ (by simp) (by simp)⟩, if_pos ⟨hab, he _ (by grind) (by simp)⟩,
      if_pos ⟨hab.trans hbc, he _ (by grind) (by simp)⟩]
    exact ht a b c hab hbc h
  transport_eq_one _ _ h := if_neg h

/-- On an edge read upwards the local system has the given matrix. -/
theorem SimplicialLocalSystem.ofTransport_apply {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    {F : Type*} [CommRing F] {r : ℕ} {t : Fin n → Fin n → GL (Fin r) F}
    {ht : ∀ a b c, a < b → b < c → ({a, b, c} : Finset (Fin n)) ∈ K.faces →
      t b c * t a b = t a c} {a b : Fin n} (hab : a < b)
    (h : ({a, b} : Finset (Fin n)) ∈ K.faces) :
    (SimplicialLocalSystem.ofTransport t ht).transport a b = t a b :=
  if_pos ⟨hab, h⟩

/-- Local systems with the same transports along the edges are equal. -/
theorem SimplicialLocalSystem.ext_edges {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    {F : Type*} [CommRing F] {r : ℕ} {L L' : SimplicialLocalSystem K F r}
    (h : ∀ a b, a < b → ({a, b} : Finset (Fin n)) ∈ K.faces →
      L.transport a b = L'.transport a b) : L = L' := by
  obtain ⟨t, ht, ht1⟩ := L
  obtain ⟨t', ht', ht1'⟩ := L'
  obtain rfl : t = t' := funext fun a => funext fun b =>
    (em (a < b ∧ ({a, b} : Finset (Fin n)) ∈ K.faces)).elim (fun he => h a b he.1 he.2)
      fun he => (ht1 a b he).trans (ht1' a b he).symm
  rfl

/-- The simplices of dimension `k`, each listed with its vertices in increasing order. -/
def OrderedFace {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) : Type :=
  {σ : Fin (k + 1) ↪o Fin n // Finset.univ.map σ.toEmbedding ∈ K.faces}

namespace OrderedFace

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {k : ℕ}

instance : Fintype (OrderedFace K k) :=
  Fintype.ofInjective (fun σ : OrderedFace K k => (σ.1 : Fin (k + 1) → Fin n))
    fun _ _ h => Subtype.ext (DFunLike.coe_injective h)

/-- Simplices are ordered lexicographically by their increasing lists of vertices. -/
instance : LinearOrder (OrderedFace K k) :=
  LinearOrder.lift' (fun σ : OrderedFace K k => toLex (σ.1 : Fin (k + 1) → Fin n))
    fun _ _ h => Subtype.ext (DFunLike.coe_injective (toLex.injective h))

/-- The face opposite to the vertex in position `i`. -/
def face (σ : OrderedFace K (k + 1)) (i : Fin (k + 2)) : OrderedFace K k :=
  ⟨(Fin.succAboveOrderEmb i).trans σ.1, K.isRelLowerSet_faces.mem_of_le σ.2
    (fun v hv => by
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨j, rfl⟩ := hv
      exact ⟨i.succAbove j, rfl⟩)
    (Finset.map_nonempty.2 Finset.univ_nonempty)⟩

@[simp]
theorem face_apply (σ : OrderedFace K (k + 1)) (i : Fin (k + 2)) (j : Fin (k + 1)) :
    (σ.face i).1 j = σ.1 (i.succAbove j) := rfl

end OrderedFace

namespace SimplicialLocalSystem

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {F : Type*} [CommRing F] {r : ℕ}
  (L : SimplicialLocalSystem K F r)

/-- The transport from the first vertex of a simplex to that of the face in position `i`: the
identity unless the first vertex is left out. -/
def faceTransport {k : ℕ} (σ : OrderedFace K (k + 1)) (i : Fin (k + 2)) :
    Matrix (Fin r) (Fin r) F :=
  if i = 0 then (L.transport (σ.1 0) (σ.1 1) : Matrix (Fin r) (Fin r) F) else 1

open Classical in
/-- The boundary of chains with coefficients in the local system, a chain `x ⊗ [v₀, …, v_{k+1}]`
having its coefficient at `v₀`: it goes to `(T x) ⊗ [v₁, …]`, `T` the transport from `v₀` to `v₁`,
plus `(-1) ^ i x ⊗ [v₀, …, v̂ᵢ, …]` for `i ≥ 1`. -/
def boundary (k : ℕ) : Matrix (OrderedFace K k × Fin r) (OrderedFace K (k + 1) × Fin r) F :=
  Matrix.of fun p q => ∑ i : Fin (k + 2),
    if q.1.face i = p.1 then (-1) ^ (i : ℕ) * L.faceTransport q.1 i p.2 q.2 else 0

/-- Two transports of successive faces agree when the faces are taken in the other order. -/
theorem faceTransport_face {k : ℕ} (σ : OrderedFace K (k + 2)) {i : Fin (k + 3)}
    {j : Fin (k + 2)} (h : j.castSucc < i) :
    L.faceTransport (σ.face i) j * L.faceTransport σ i =
      L.faceTransport (σ.face j.castSucc) (i.pred (Fin.ne_zero_of_lt h)) *
        L.faceTransport σ j.castSucc := by
  have hi : i ≠ 0 := Fin.ne_zero_of_lt h
  by_cases hj : j = 0
  · subst hj
    by_cases hi1 : i = 1
    · subst hi1
      have hp : (1 : Fin (k + 3)).pred hi = 0 := by simp
      simp only [faceTransport, hp, if_neg hi, mul_one, if_pos, Fin.castSucc_zero,
        OrderedFace.face_apply, Fin.succAbove_zero]
      have e0 : (1 : Fin (k + 3)).succAbove 0 = 0 := by simp [Fin.succAbove]
      have e1 : (1 : Fin (k + 3)).succAbove 1 = (2 : Fin (k + 3)) := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp)]
        rfl
      rw [e0, e1]
      have hab : σ.1 0 < σ.1 1 := σ.1.strictMono Fin.zero_lt_one
      have h12 : (1 : Fin (k + 3)) < 2 := by
        rw [← Fin.succ_zero_eq_one, ← Fin.succ_one_eq_two, Fin.succ_lt_succ_iff]
        exact Fin.zero_lt_one
      have hbc : σ.1 1 < σ.1 2 := σ.1.strictMono h12
      have hmem : ({σ.1 0, σ.1 1, σ.1 2} : Finset (Fin n)) ∈ K.faces :=
        K.isRelLowerSet_faces.mem_of_le σ.2 (fun v hv => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp) (by simp)
      rw [← Units.val_mul, ← L.transport_mul _ _ _ hab hbc hmem]
      simp [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    · have hp : i.pred hi ≠ 0 := fun e => hi1 (by
        rw [← Fin.succ_pred i hi, e, Fin.succ_zero_eq_one])
      have h2 : 2 ≤ (i : ℕ) := by
        have h0 : (i : ℕ) ≠ 0 := Fin.val_ne_iff.2 hi
        have h1 : (i : ℕ) ≠ 1 := fun e => hi1 (Fin.ext (by simpa using e))
        omega
      have e0 : i.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero hi
      have e1 : i.succAbove 1 = 1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
        rfl
      simp [faceTransport, hi, hp, e0, e1]
  · have hj' : j.castSucc ≠ 0 := by simpa using hj
    have hp : i.pred hi ≠ 0 := fun e => by
      have := congrArg Fin.val e
      have hj0 : (j : ℕ) ≠ 0 := Fin.val_ne_iff.2 hj
      simp [Fin.lt_def] at h this
      omega
    simp [faceTransport, hi, hj, hj', hp]

/-- The boundary squares to zero. -/
theorem boundary_mul (k : ℕ) : L.boundary k * L.boundary (k + 1) = 0 := by
  classical
  ext p q
  simp only [Matrix.mul_apply, Matrix.zero_apply, boundary, Matrix.of_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ (j : Fin (k + 2)), (∑ x : OrderedFace K (k + 1) × Fin r, ∑ i : Fin (k + 3),
      (if x.1.face j = p.1 then (-1) ^ (j : ℕ) * L.faceTransport x.1 j p.2 x.2 else 0) *
        (if q.1.face i = x.1 then (-1) ^ (i : ℕ) * L.faceTransport q.1 i x.2 q.2 else 0)) =
      ∑ i : Fin (k + 3), if (q.1.face i).face j = p.1 then
        (-1) ^ (j : ℕ) * (-1) ^ (i : ℕ) *
          (L.faceTransport (q.1.face i) j * L.faceTransport q.1 i) p.2 q.2 else 0 := by
    intro j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (q.1.face i)
      (fun σ _ hσ => by simp [Ne.symm hσ]) (by simp)]
    split_ifs with h
    · rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [if_true]
      ring
    · simp
  rw [Finset.sum_congr rfl fun j _ => key j, ← Fintype.sum_prod_type']
  let φ : Fin (k + 2) × Fin (k + 3) → Fin (k + 2) × Fin (k + 3) := fun x =>
    if h : x.1.castSucc < x.2 then (x.2.pred (Fin.ne_zero_of_lt h), x.1.castSucc)
    else (x.2.castPred (ne_of_lt (lt_of_le_of_lt (not_lt.1 h) (Fin.castSucc_lt_last _))), x.1.succ)
  refine Finset.sum_involution (fun x _ => φ x) ?_ ?_ (fun x _ => Finset.mem_univ _) ?_
  · rintro ⟨j, i⟩ -
    simp only
    by_cases h : j.castSucc < i
    · have hi : i ≠ 0 := Fin.ne_zero_of_lt h
      have hface : (q.1.face j.castSucc).face (i.pred hi) = (q.1.face i).face j := by
        refine Subtype.ext (RelEmbedding.ext fun l => ?_)
        simp only [OrderedFace.face_apply]
        congr 1
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_pred, Fin.val_castSucc] at h ⊢
        split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at * <;> omega
      simp only [φ, dif_pos h, hface]
      rw [← L.faceTransport_face q.1 h]
      split_ifs
      · have hi1 : (i : ℕ) = ((i.pred hi : Fin (k + 2)) : ℕ) + 1 := by
          have : (i : ℕ) ≠ 0 := Fin.val_ne_iff.2 hi
          simp
          omega
        rw [hi1, Fin.val_castSucc, pow_succ]
        ring
      · simp
    · have hlast := ne_of_lt (lt_of_le_of_lt (not_lt.1 h) (Fin.castSucc_lt_last j))
      have h' : (i.castPred hlast).castSucc < j.succ := by
        simp [Fin.lt_def] at h ⊢
        omega
      have hp : j.succ.pred (Fin.ne_zero_of_lt h') = j := by simp
      have hface : (q.1.face j.succ).face (i.castPred hlast) = (q.1.face i).face j := by
        refine Subtype.ext (RelEmbedding.ext fun l => ?_)
        simp only [OrderedFace.face_apply]
        congr 1
        simp only [Fin.succAbove, Fin.lt_def, Fin.coe_castPred, Fin.val_castSucc,
          Fin.val_succ] at h ⊢
        split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at * <;> omega
      have ht := L.faceTransport_face q.1 h'
      rw [hp, Fin.castSucc_castPred] at ht
      simp only [φ, dif_neg h, hface, ← ht]
      split_ifs
      · rw [Fin.coe_castPred, Fin.val_succ, pow_succ]
        ring
      · simp
  · rintro ⟨j, i⟩ - - e
    by_cases h : j.castSucc < i
    · simp only [φ, dif_pos h, Prod.mk.injEq] at e
      exact h.ne e.2
    · simp only [φ, dif_neg h, Prod.mk.injEq] at e
      exact h (e.2 ▸ Fin.castSucc_lt_succ)
  · rintro ⟨j, i⟩ -
    simp only [φ]
    by_cases h : j.castSucc < i
    · have h' : ¬ (i.pred (Fin.ne_zero_of_lt h)).castSucc < j.castSucc := by
        simp [Fin.lt_def] at h ⊢
        omega
      simp only [dif_pos h, dif_neg h', Prod.mk.injEq]
      simp
    · have hlast := ne_of_lt (lt_of_le_of_lt (not_lt.1 h) (Fin.castSucc_lt_last j))
      have h' : (i.castPred hlast).castSucc < j.succ := by
        simp [Fin.lt_def] at h ⊢
        omega
      simp only [dif_neg h, dif_pos h', Prod.mk.injEq]
      simp

/-- The position of a pair of a simplex and a coordinate among the basis vectors of its degree, in
the lexicographic order. -/
def index (k : ℕ) : OrderedFace K k × Fin r ≃ Fin (Fintype.card (OrderedFace K k × Fin r)) :=
  toLex.trans (monoEquivOfFin (OrderedFace K k ×ₗ Fin r) (Fintype.card_congr ofLex)).symm.toEquiv

/-- The based complex of simplicial chains with coefficients in the local system: in degree `k`
its basis is formed by the pairs of a `k`-simplex and a coordinate, the coefficient of a simplex
living at its first vertex.


-/
def chainComplex : BasedChainComplex F where
  length := n
  rank k := Fintype.card (OrderedFace K k × Fin r)
  rank_eq_zero k hk := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun p => ?_⟩
    have := Fintype.card_le_of_embedding p.1.1.toEmbedding
    simp at this
    omega
  differential k := Matrix.reindex (index k) (index (k + 1)) (L.boundary k)
  differential_mul k := by
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, L.boundary_mul k]
    rfl

end SimplicialLocalSystem

end Canon

end
