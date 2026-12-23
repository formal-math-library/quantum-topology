/-
Pairings of spaces with local systems and the product of their chains.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CrossProduct
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedChains

/-!
# Products of chains with coefficients in local systems

A map from the product of two spaces with local systems to a third one is recorded by a pairing of
oriented simplices.  It induces a bilinear map of the chains: the signed sum over shuffles of the
pairings of degenerated simplices.

## Main definitions

* `StatementNotions.OpenModuli.OrientedPairing`: pairings of oriented simplices.
* `StatementNotions.OpenModuli.OrientedPairing.cross`: the induced product of chains.
-/

open CategoryTheory Simplicial StatementNotions.ChainPairing
open ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet

/-- A map from the product of two spaces with graded local systems to a third one: a natural pairing
of their simplices and a map that multiplies the orientations, so that a reversal of either factor
reverses the product, and adds the degrees.

See more: costello-tcft-calabi-yau p.19 -/
structure OrientedPairing (X Y Z : OrientedSimplicialSet.{u}) where
  /-- The pairing of two simplices. -/
  toFun : ∀ n : ℕ, X.simplices _⦋n⦌ → Y.simplices _⦋n⦌ → Z.simplices _⦋n⦌
  map_toFun : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : X.simplices _⦋n⦌) (b : Y.simplices _⦋n⦌),
    Z.simplices.map θ.op (toFun n a b) =
      toFun m (X.simplices.map θ.op a) (Y.simplices.map θ.op b)
  reverse_left : ∀ (n : ℕ) (a : X.simplices _⦋n⦌) (b : Y.simplices _⦋n⦌),
    toFun n (X.reverse a) b = Z.reverse (toFun n a b)
  reverse_right : ∀ (n : ℕ) (a : X.simplices _⦋n⦌) (b : Y.simplices _⦋n⦌),
    toFun n a (Y.reverse b) = Z.reverse (toFun n a b)
  degree_toFun : ∀ (n : ℕ) (a : X.simplices _⦋n⦌) (b : Y.simplices _⦋n⦌),
    Z.degree (toFun n a b) = X.degree a + Y.degree b

namespace OrientedPairing

variable {K : Type u} [CommRing K] {d : ℤ} {X Y Z : OrientedSimplicialSet.{u}}
  (P : OrientedPairing X Y Z)

/-- The term of one shuffle in the product of two simplices. -/
def term {p q : ℕ} (n : ℕ) (a : X.simplices _⦋p⦌) (b : Y.simplices _⦋q⦌) (S : Finset ℕ) :
    Z.simplices _⦋n⦌ :=
  P.toFun n (X.simplices.map (gop n p (EZ.lv S) (EZ.lv_mono S)).op a)
    (Y.simplices.map (gop n q (fun x => x - EZ.lv S x) (EZ.bmono S)).op b)

variable (K d) in
/-- The product of two simplices: the signed sum over shuffles, with the sign of exchanging the
line over the first simplex and the second simplex. -/
def shuffle {p q : ℕ} (a : X.simplices _⦋p⦌) (b : Y.simplices _⦋q⦌) : Z.Chains K d :=
  (((d * X.degree a * q).negOnePow : ℤ) : K) • ∑ S ∈ (Finset.range (p + q)).powersetCard p,
    (EZ.sgn p S : K) • chain K d (P.term (p + q) a b S)

theorem shuffle_reverse_left {p q : ℕ} (a : X.simplices _⦋p⦌) (b : Y.simplices _⦋q⦌) :
    P.shuffle K d (X.reverse a) b = ((d.negOnePow : ℤ) : K) • P.shuffle K d a b := by
  rw [shuffle, shuffle, smul_comm, X.degree_reverse]
  refine congrArg _ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [smul_comm, ← chain_reverse]
  congr 2
  rw [term, X.map_reverse, P.reverse_left]
  rfl

theorem shuffle_reverse_right {p q : ℕ} (a : X.simplices _⦋p⦌) (b : Y.simplices _⦋q⦌) :
    P.shuffle K d a (Y.reverse b) = ((d.negOnePow : ℤ) : K) • P.shuffle K d a b := by
  rw [shuffle, shuffle, smul_comm]
  refine congrArg _ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [smul_comm, ← chain_reverse]
  congr 2
  rw [term, Y.map_reverse, P.reverse_right]
  rfl

/-- A pairing of degenerated simplices is degenerate when both operators identify the same
neighbours. -/
theorem toFun_mem_degenerate {n p q : ℕ} (f : ⦋n⦌ ⟶ ⦋p⦌) (g : ⦋n⦌ ⟶ ⦋q⦌)
    (a : X.simplices _⦋p⦌) (b : Y.simplices _⦋q⦌) {k : ℕ} (hk : k < n)
    (hf : f.toOrderHom (⟨k, by omega⟩ : Fin (n + 1)) =
      f.toOrderHom (⟨k + 1, by omega⟩ : Fin (n + 1)))
    (hg : g.toOrderHom (⟨k, by omega⟩ : Fin (n + 1)) =
      g.toOrderHom (⟨k + 1, by omega⟩ : Fin (n + 1))) :
    P.toFun n (X.simplices.map f.op a) (Y.simplices.map g.op b) ∈ Z.simplices.degenerate n := by
  obtain _ | n := n
  · omega
  obtain ⟨f', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' f ⟨k, hk⟩ hf
  obtain ⟨g', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' g ⟨k, hk⟩ hg
  rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← P.map_toFun]
  exact Z.simplices.σ_mem_degenerate _ _

theorem term_degenerate_left {p q : ℕ} {a : X.simplices _⦋p⦌} (ha : a ∈ X.simplices.degenerate p)
    (b : Y.simplices _⦋q⦌) {S : Finset ℕ} (hS : S ∈ (Finset.range (p + q)).powersetCard p) :
    P.term (p + q) a b S ∈ Z.simplices.degenerate (p + q) := by
  obtain _ | p := p
  · simp at ha
  obtain ⟨hS, hp⟩ := Finset.mem_powersetCard.1 hS
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at ha
  obtain ⟨i, a, rfl⟩ := ha
  obtain ⟨k, hk, hkS, hki⟩ := exists_lv_eq hS (i := i) (by omega)
  have hk' := EZ.lv_succ S k
  rw [if_pos hkS] at hk'
  have h := P.toFun_mem_degenerate (gop (p + 1 + q) (p + 1) (EZ.lv S) (EZ.lv_mono S) ≫
    SimplexCategory.σ i) (gop (p + 1 + q) q (fun x => x - EZ.lv S x) (EZ.bmono S)) a b hk ?_ ?_
  · rwa [op_comp, Functor.map_comp_apply] at h
  · have e₁ : (gop (p + 1 + q) (p + 1) (EZ.lv S) (EZ.lv_mono S)).toOrderHom
        (⟨k, by omega⟩ : Fin (p + 1 + q + 1)) = i.castSucc := Fin.ext (by
      rw [gop_apply, Fin.val_castSucc]
      show min (EZ.lv S k) (p + 1) = i
      omega)
    have e₂ : (gop (p + 1 + q) (p + 1) (EZ.lv S) (EZ.lv_mono S)).toOrderHom
        (⟨k + 1, by omega⟩ : Fin (p + 1 + q + 1)) = i.succ := Fin.ext (by
      rw [gop_apply, Fin.val_succ]
      show min (EZ.lv S (k + 1)) (p + 1) = i + 1
      omega)
    show Fin.predAbove i _ = Fin.predAbove i _
    rw [e₁, e₂, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  · exact Fin.ext (by
      rw [gop_apply, gop_apply]
      show min (k - EZ.lv S k) q = min (k + 1 - EZ.lv S (k + 1)) q
      omega)

theorem term_degenerate_right {p q : ℕ} (a : X.simplices _⦋p⦌) {b : Y.simplices _⦋q⦌}
    (hb : b ∈ Y.simplices.degenerate q) {S : Finset ℕ}
    (hS : S ∈ (Finset.range (p + q)).powersetCard p) :
    P.term (p + q) a b S ∈ Z.simplices.degenerate (p + q) := by
  obtain _ | q := q
  · simp at hb
  obtain ⟨hS, hp⟩ := Finset.mem_powersetCard.1 hS
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hb
  obtain ⟨i, b, rfl⟩ := hb
  obtain ⟨k, hk, hkS, hki⟩ := exists_lv_eq (S := Finset.range (p + (q + 1)) \ S)
    Finset.sdiff_subset (i := i) (by
      rw [Finset.card_sdiff_of_subset hS, hp, Finset.card_range]
      omega)
  rw [Finset.mem_sdiff] at hkS
  have hk' := EZ.lv_succ S k
  rw [if_neg hkS.2] at hk'
  have hc := EZ.lv_compl S k hk.le
  have h := P.toFun_mem_degenerate (gop (p + (q + 1)) p (EZ.lv S) (EZ.lv_mono S))
    (gop (p + (q + 1)) (q + 1) (fun x => x - EZ.lv S x) (EZ.bmono S) ≫
      SimplexCategory.σ i) a b hk ?_ ?_
  · rwa [op_comp, Functor.map_comp_apply] at h
  · exact Fin.ext (by
      rw [gop_apply, gop_apply]
      show min (EZ.lv S k) p = min (EZ.lv S (k + 1)) p
      omega)
  · have e₁ : (gop (p + (q + 1)) (q + 1) (fun x => x - EZ.lv S x) (EZ.bmono S)).toOrderHom
        (⟨k, by omega⟩ : Fin (p + (q + 1) + 1)) = i.castSucc := Fin.ext (by
      rw [gop_apply, Fin.val_castSucc]
      show min (k - EZ.lv S k) (q + 1) = i
      omega)
    have e₂ : (gop (p + (q + 1)) (q + 1) (fun x => x - EZ.lv S x) (EZ.bmono S)).toOrderHom
        (⟨k + 1, by omega⟩ : Fin (p + (q + 1) + 1)) = i.succ := Fin.ext (by
      rw [gop_apply, Fin.val_succ]
      show min (k + 1 - EZ.lv S (k + 1)) (q + 1) = i + 1
      have := EZ.lv_le S k
      omega)
    show Fin.predAbove i _ = Fin.predAbove i _
    rw [e₁, e₂, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]

theorem shuffle_degenerate_left {p q : ℕ} {a : X.simplices _⦋p⦌}
    (ha : a ∈ X.simplices.degenerate p) (b : Y.simplices _⦋q⦌) : P.shuffle K d a b = 0 := by
  rw [shuffle, Finset.sum_eq_zero fun S hS => by
    rw [chain_degenerate (P.term_degenerate_left ha b hS), smul_zero], smul_zero]

theorem shuffle_degenerate_right {p q : ℕ} (a : X.simplices _⦋p⦌) {b : Y.simplices _⦋q⦌}
    (hb : b ∈ Y.simplices.degenerate q) : P.shuffle K d a b = 0 := by
  rw [shuffle, Finset.sum_eq_zero fun S hS => by
    rw [chain_degenerate (P.term_degenerate_right a hb hS), smul_zero], smul_zero]

variable (K d) in
/-- The product of chains that a map from the product of two spaces with local systems induces: the
bilinear extension of the product of simplices.

See more: costello-tcft-calabi-yau p.48
Convention: a product of two simplices is cut into the simplices of its shuffles, while the source allows products of simplices as cells. -/
def cross : X.Chains K d →ₗ[K] Y.Chains K d →ₗ[K] Z.Chains K d :=
  lift (fun _ a => lift (fun _ b => P.shuffle K d a b) (fun _ _ => P.shuffle_reverse_right _ _)
      fun _ _ => P.shuffle_degenerate_right _)
    (fun _ a => chains_ext fun b => by
      rw [LinearMap.smul_apply, lift_chain, lift_chain, shuffle_reverse_left])
    fun _ a ha => chains_ext fun b => by
      rw [lift_chain, LinearMap.zero_apply, shuffle_degenerate_left _ ha]

theorem cross_chain {p q : ℕ} (a : X.simplices _⦋p⦌) (b : Y.simplices _⦋q⦌) :
    P.cross K d (chain K d a) (chain K d b) = P.shuffle K d a b := by
  rw [cross, lift_chain, lift_chain]

end OrientedPairing

end StatementNotions.OpenModuli

end
