import Canon.Other.Proofs.Lemmas.QuantumGroup.Parity.Braiding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule
import Mathlib.Order.Interval.Finset.Fin

/-!
# Coloured numbers of root colours are even in `v`

A map `σ` of the scalars with `σ ζ = -ζ` fixes the coloured number at `ζ` of every closed braid
whose colours are Weyl modules with highest weights in the root lattice: on the tensor powers of
parity bases, with the signs of the parity form between the places, the twist of matrices fixes
the generators of the braid group and the pivot.

## Main definitions

* `Canon.CartanDatum.tupleSign`: the signs on a tuple of weight vectors.

## Main statements

* `Canon.LusztigSpecialisation.IsColouredInvariant.map_eq_self_of_root`
-/

noncomputable section

open TensorProduct Finsupp Matrix

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I) {ι : Type*} {n : ℕ}

/-- The sign of a tuple of signed weight vectors: the parity form on every pair of places in
their order, and the signs. -/
def tupleSign (deg : ι → I →₀ ℤ) (ε : ι → ℤˣ) (x : Fin n → ι) : ℤˣ :=
  (∑ p, D.parityForm (deg (x p)) (∑ q ∈ Finset.Ioi p, deg (x q))).negOnePow * ∏ p, ε (x p)

/-- Changing two neighbouring places and keeping their total degree changes the sign as on the
pair. -/
lemma tupleSign_update_mul (deg : ι → I →₀ ℤ) (ε : ι → ℤˣ) (x : Fin n → ι) {l r : Fin n}
    (hlr : (r : ℕ) = l + 1) (a : ι × ι) (ha : deg a.1 + deg a.2 = deg (x l) + deg (x r)) :
    D.tupleSign deg ε (Function.update (Function.update x l a.1) r a.2) * D.tupleSign deg ε x =
      D.paritySign deg ε a * D.paritySign deg ε (x l, x r) := by
  classical
  set y := Function.update (Function.update x l a.1) r a.2 with hy
  have hne : l ≠ r := fun e => by rw [e] at hlr; omega
  have hyl : y l = a.1 := by simp [hy, hne]
  have hyr : y r = a.2 := by simp [hy]
  have hyo : ∀ p, p ≠ l → p ≠ r → y p = x p := fun p h1 h2 => by simp [hy, h1, h2]
  -- the sums over the later places
  have hIoi : Finset.Ioi l = insert r (Finset.Ioi r) := by
    ext q
    simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, hlr]
    omega
  have hsuf : ∀ p, p ≠ l → (∑ q ∈ Finset.Ioi p, deg (y q)) = ∑ q ∈ Finset.Ioi p, deg (x q) := by
    intro p hp
    by_cases hpl : p < l
    · have hl : l ∈ Finset.Ioi p := Finset.mem_Ioi.2 hpl
      have hr : r ∈ (Finset.Ioi p).erase l := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_Ioi.2 (by
        simp only [Fin.lt_def] at hpl ⊢; omega)⟩
      rw [← Finset.add_sum_erase _ _ hl, ← Finset.add_sum_erase _ _ hl,
        ← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase _ _ hr, hyl, hyr, ← add_assoc,
        ← add_assoc, ha]
      refine congrArg _ (Finset.sum_congr rfl fun q hq => ?_)
      obtain ⟨h2, h1, -⟩ := by simpa [Finset.mem_erase] using hq
      rw [hyo q h1 h2]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hpq := Finset.mem_Ioi.1 hq
      simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at hpq hp hpl
      rw [hyo q (fun e => by rw [e] at hpq; omega) (fun e => by rw [e] at hpq; omega)]
  have hterm : ∀ p, D.parityForm (deg (y p)) (∑ q ∈ Finset.Ioi p, deg (y q)) -
      D.parityForm (deg (x p)) (∑ q ∈ Finset.Ioi p, deg (x q)) =
        (if p = l then D.parityForm (deg a.1) (deg a.2 + ∑ q ∈ Finset.Ioi r, deg (x q)) -
          D.parityForm (deg (x l)) (deg (x r) + ∑ q ∈ Finset.Ioi r, deg (x q)) else 0) +
        if p = r then D.parityForm (deg a.2) (∑ q ∈ Finset.Ioi r, deg (x q)) -
          D.parityForm (deg (x r)) (∑ q ∈ Finset.Ioi r, deg (x q)) else 0 := by
    intro p
    rcases eq_or_ne p l with rfl | hpl
    · rw [if_pos rfl, if_neg hne, add_zero, hIoi, Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), hsuf r hne.symm, hyl, hyr]
    rcases eq_or_ne p r with rfl | hpr
    · rw [if_neg hpl, if_pos rfl, zero_add, hsuf p hpl, hyr]
    · rw [if_neg hpl, if_neg hpr, add_zero, hsuf p hpl, hyo p hpl hpr, sub_self]
  have hsum := Finset.sum_congr rfl fun p (_ : p ∈ (Finset.univ : Finset (Fin n))) => hterm p
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l,
    Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _),
    map_add, map_add, show deg a.2 = deg (x l) + deg (x r) - deg a.1 from
      eq_sub_of_add_eq' ha] at hsum
  have hprod : (∏ p, ε (y p)) * ∏ p, ε (x p) = ε a.1 * ε a.2 * (ε (x l) * ε (x r)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_subset (Finset.subset_univ {l, r})
      (fun p _ hp => by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        rw [hyo p hp.1 hp.2, Int.units_mul_self]), Finset.prod_pair hne, hyl, hyr]
    ac_rfl
  have hform : (∑ p, D.parityForm (deg (y p)) (∑ q ∈ Finset.Ioi p, deg (y q))).negOnePow *
      (∑ p, D.parityForm (deg (x p)) (∑ q ∈ Finset.Ioi p, deg (x q))).negOnePow =
        (D.parityForm (deg a.1) (deg a.2)).negOnePow *
          (D.parityForm (deg (x l)) (deg (x r))).negOnePow := by
    rw [← Int.negOnePow_sub, ← Int.negOnePow_sub]
    congr 1
    rw [hsum, show deg a.2 = deg (x l) + deg (x r) - deg a.1 from eq_sub_of_add_eq' ha]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  rw [tupleSign, tupleSign, mul_mul_mul_comm, hform, hprod, paritySign, paritySign]
  dsimp only
  ac_rfl

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  (hζ : Function.Injective (evalLaurent ζ)) {σ : k →+* k}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι k V} {deg : ι → I →₀ ℤ}
  {ε : ι → ℤˣ} {n : ℕ}

include hζ in
/-- On a tensor power of a parity basis the twist of matrices fixes a generator of the braid
group. -/
lemma IsParityBasis.signTwist_pairMap (h : IsParityBasis D hζ σ b deg ε) (hD : D.IsFiniteType)
    (hV : IsFGenerated D hζ V) (hσ : σ (ζ : k) = -(ζ : k)) {word : List I}
    {R : V ⊗[k] V →ₗ[k] V ⊗[k] V} (hR : IsRMatrixAction D ζ s word V V R) (i : Fin (n - 1)) :
    signTwist_o σ (D.tupleSign (n := n) deg ε) (LinearMap.toMatrixAlgEquiv
        (Basis.piTensorProduct fun _ : Fin n => b)
        (pairMap ((TensorProduct.comm k V V).toLinearMap ∘ₗ R)
          (EnhancedYangBaxterOperator.left_ne_right i))) =
      LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n => b)
        (pairMap ((TensorProduct.comm k V V).toLinearMap ∘ₗ R)
          (EnhancedYangBaxterOperator.left_ne_right i)) := by
  classical
  set c : Module.End k (V ⊗[k] V) := (TensorProduct.comm k V V).toLinearMap ∘ₗ R
  set C := LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) c with hC
  set l := BraidGroup.left i
  set r := BraidGroup.right i
  have hentry : ∀ f' f : Fin n → ι, LinearMap.toMatrixAlgEquiv
      (Basis.piTensorProduct fun _ : Fin n => b)
      (pairMap c (EnhancedYangBaxterOperator.left_ne_right i)) f' f =
        ∑ p, if Function.update (Function.update f l p.1) r p.2 = f' then C p (f l, f r) else 0 := by
    intro f' f
    rw [LinearMap.toMatrixAlgEquiv_apply, Basis.piTensorProduct_apply, pairMap_tprod,
      ← Module.Basis.tensorProduct_apply' b b (f l, f r),
      ← (b.tensorProduct b).sum_repr (c ((b.tensorProduct b) (f l, f r)))]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, Module.Basis.tensorProduct_apply', insertPair_tmul, hC,
      LinearMap.toMatrix_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : Function.update (Function.update (fun q => b (f q)) l (b p.1)) r (b p.2) =
        fun q => b (Function.update (Function.update f l p.1) r p.2 q) := by
      funext q
      simp only [Function.update_apply]
      split_ifs <;> rfl
    rw [e, ← Basis.piTensorProduct_apply (fun _ : Fin n => b), Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> simp
  refine Matrix.ext fun f' f => ?_
  rw [signTwist_apply, hentry, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · rcases eq_or_ne (C p (f l, f r)) 0 with h0 | h0
    · simp [h0]
    have hfix := congrFun (congrFun (h.signTwist_braiding hζ hD hV hσ hR) p) (f l, f r)
    rw [signTwist_apply, ← hC] at hfix
    rw [← hp, D.tupleSign_update_mul deg ε f rfl p (h.degree_braiding hζ hD hR h0), hfix]
  · simp

include hζ in
/-- A map of the scalars with `σ ζ = -ζ` fixes the coloured numbers of root colours. -/
theorem IsColouredInvariant.map_eq_self_of_root (hD : D.IsFiniteType)
    (hσ : σ (ζ : k) = -(ζ : k)) {J : Type*} [Fintype J] {g : J → I → ℕ}
    (hg : ∀ j, (fun i => (g j i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom)
    {β : BraidGroup n} {colour : Fin n → J} {x : k}
    (hx : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β colour x) :
    σ x = x := by
  classical
  choose η hη using hg
  obtain ⟨-, hfd, -, -, word, R, ρ, hR, hρ, rfl⟩ := hx.exists_eq_trace
  choose S hS b hb using fun j =>
    exists_isParityBasis_weylModule hζ (σ := σ) hD hR.1 hσ (n := g j) (η₀ := η j) (hη j)
  let B := Pi.basis b
  have hB := IsParityBasis.pi hζ hb
  set ε : (Σ j, S j) → ℤˣ := fun a => wordSign D (η a.1) a.2.1
  set deg : (Σ j, S j) → I →₀ ℤ := fun a => wordDegree (η a.1) a.2.1
  let Bn := Basis.piTensorProduct fun _ : Fin n => B
  let φ := LinearMap.toMatrixAlgEquiv Bn
  let G := signTwist_o σ (D.tupleSign (n := n) deg ε)
  let ψ := (Units.map φ.toAlgHom.toRingHom.toMonoidHom).comp ρ
  have hgen : ∀ i, G (ψ (BraidGroup.σ i)).val = (ψ (BraidGroup.σ i)).val := fun i => by
    simpa [G, ψ, φ, Bn, hρ] using
      hB.signTwist_pairMap hζ hD (isFGenerated_weylProduct hζ) hσ hR i
  have hβ : ∀ γ : BraidGroup n, G (ψ γ).val = (ψ γ).val := fun γ => by
    induction γ using BraidGroup.induction_on with
    | one => simp
    | σ_mul i a ha => rw [map_mul ψ, Units.val_mul, map_mul, hgen, ha]
    | inv_σ_mul i a ha =>
      rw [map_mul ψ, map_inv, Units.val_mul, map_mul, signTwist_inv_eq (hgen i), ha]
  have hpiv : G (φ (PiTensorProduct.map fun p =>
      colouredPivot D ζ (fun j => WeylModule D ζ (g j)) (colour p))) =
      φ (PiTensorProduct.map fun p =>
        colouredPivot D ζ (fun j => WeylModule D ζ (g j)) (colour p)) := by
    let d : (Σ j, S j) → J → k := fun a j =>
      if a.1 = j then ((ζ ^ D.form D.twoRho (deg a) : kˣ) : k) else 0
    have hd : ∀ a j, colouredPivot D ζ (fun j => WeylModule D ζ (g j)) j (B a) = d a j • B a := by
      rintro ⟨l, a⟩ j
      have e : pivotalElement D ζ • b l a =
          ((ζ ^ D.form D.twoRho (wordDegree (η l) a.1) : kˣ) : k) • b l a := by
        rw [← CartanDatum.weightPairing_rootHom, ← genericAction_K_apply hζ
          ((hb l).mem_weightSpace a), genericAction_K]
        rfl
      rw [colouredPivot_apply, Pi.basis_apply]
      rcases eq_or_ne l j with rfl | hlj
      · simp [d, deg, e, ← Pi.single_smul]
      · simp [d, hlj]
    have hdiag : φ (PiTensorProduct.map fun p =>
        colouredPivot D ζ (fun j => WeylModule D ζ (g j)) (colour p)) =
          Matrix.diagonal fun f => ∏ p, d (f p) (colour p) := by
      refine Matrix.ext fun f' f => ?_
      simp only [φ, Bn, LinearMap.toMatrixAlgEquiv_apply, Basis.piTensorProduct_apply,
        PiTensorProduct.map_tprod, hd]
      rw [MultilinearMap.map_smul_univ, ← Basis.piTensorProduct_apply (fun _ : Fin n => B),
        map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      split_ifs with h1 h2 h3
      · subst h1; rw [mul_one]
      · exact absurd h1.symm h2
      · exact absurd h3.symm h1
      · rw [mul_zero]
    have heven : ∀ y : I →₀ ℤ, Even (D.form D.twoRho y) := fun y => by
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact ha.add hb
      | single i m =>
        rw [D.form_comm, show single i m = m • single i (1 : ℤ) by simp, map_smul,
          LinearMap.smul_apply, D.form_single_one_left, hD.coroot_twoRho, smul_eq_mul]
        exact ⟨m * D.d i, by ring⟩
    rw [hdiag]
    show signTwist_o σ _ _ = _
    rw [signTwist_diagonal]
    refine congrArg _ (funext fun f => ?_)
    simp only [Function.comp_apply, map_prod, d, apply_ite σ, map_zero, map_zpow_neg_one hσ,
      Int.negOnePow_even _ (heven _), Units.val_one, Int.cast_one, one_mul]
  set P : Module.End k (⨂[k] _ : Fin n, ∀ l, WeylModule D ζ (g l)) := PiTensorProduct.map fun p =>
    colouredPivot D ζ (fun j => WeylModule D ζ (g j)) (colour p) with hP
  have hfix : G (φ ((ρ β).val * P)) = φ ((ρ β).val * P) := by
    rw [map_mul φ, map_mul G, hpiv]
    exact congrArg (· * φ P) (hβ β)
  calc σ (LinearMap.trace k _ ((ρ β).val * P))
      = σ (φ ((ρ β).val * P)).trace := congrArg σ (LinearMap.trace_eq_matrix_trace k Bn _)
    _ = (G (φ ((ρ β).val * P))).trace := (Matrix.trace_signTwist σ _ _).symm
    _ = (φ ((ρ β).val * P)).trace := by rw [hfix]
    _ = LinearMap.trace k _ ((ρ β).val * P) := (LinearMap.trace_eq_matrix_trace k Bn _).symm

end LusztigSpecialisation

end Canon

end
