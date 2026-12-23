import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix.Unique
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Separation
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# The quasi-R-matrix in the tensor square, degree by degree

For `q` not a root of unity the parts of each degree of the product of the q-exponentials along a
word of the longest element satisfy in `U ⊗ U` the identities that make the product intertwine the
comultiplication with its conjugate by the bar involution: they hold in all finite-dimensional
representations, are separated into degrees by the conjugations by the `K γ`, and the two Borel
subalgebras are separated by these representations.

## Main definitions

* `Canon.QuantumGroup.quasiRPart`: the part of degree `β`.
* `Canon.QuantumGroup.quasiRSeries`: the parts as a power series in one variable for each index.

## Main statements

* `Canon.QuantumGroup.semiconjBy_quasiRSeries_E`, `Canon.QuantumGroup.semiconjBy_quasiRSeries_F`
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

variable (D q) in
/-- The part of degree `β` of the product of the q-exponentials along the word. -/
def quasiRPart (w : List I) (β : I →₀ ℤ) :
    QuantumGroup D.rootLattice q ⊗[k] QuantumGroup D.rootLattice q :=
  ∑ᶠ m ∈ {m : Fin w.length → ℕ | ∑ r, m r • D.wordRoot w r = β}, quasiRMonomial D q w m

/-- The part of degree `β` as a finite sum. -/
lemma quasiRPart_eq_sum (hD : D.IsFiniteType) {w : List I} (hw : D.IsReducedWord w) (β : I →₀ ℤ) :
    quasiRPart D q w β = ∑ m ∈ (finite_setOf_sum_wordRoot hD hw β).toFinset,
      quasiRMonomial D q w m :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- The parts whose degree has a negative coordinate vanish. -/
lemma quasiRPart_eq_zero (hD : D.IsFiniteType) {w : List I} (hw : D.IsReducedWord w)
    {β : I →₀ ℤ} {i : I} (hi : β i < 0) : quasiRPart D q w β = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero fun m (hm : _ = β) => absurd hi (not_lt.2 ?_)
  rw [← hm, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun r _ => by
    rw [Finsupp.smul_apply]
    exact nsmul_nonneg (hw.wordRoot_nonneg hD r i) _

/-- The part of degree `0` is `1`. -/
lemma quasiRPart_zero (hD : D.IsFiniteType) {w : List I} (hw : D.IsReducedWord w) :
    quasiRPart D q w 0 = 1 := by
  classical
  have h : (finite_setOf_sum_wordRoot hD hw 0).toFinset = {0} := by
    ext m
    simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
    refine ⟨fun hm => funext fun r => ?_, fun hm => by simp [hm]⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg
      fun r _ => nsmul_nonneg (hw.wordRoot_nonneg hD r) _).1 hm r (Finset.mem_univ r)
    simpa [CartanDatum.wordRoot_ne_zero] using smul_eq_zero.1 this
  rw [quasiRPart_eq_sum hD hw, h, Finset.sum_singleton, quasiRMonomial]
  simp [quasiRCoefficient, qFactorial_zero, List.ofFn_const, Algebra.TensorProduct.one_def]

section Representation

variable {A : Type*} [Ring A] [Algebra k A] {π π' : QuantumGroup D.rootLattice q →ₐ[k] A}
  (hc : ∀ x y, Commute (π x) (π' y))

/-- The truncated product is the sum of the images of its terms. -/
lemma quasiRMatrix_eq_sum (N : ℕ) (w : List I) :
    quasiRMatrix π π' N w = ∑ m : Fin w.length → Fin N,
      Algebra.TensorProduct.lift π π' hc (quasiRMonomial D q w fun r => (m r : ℕ)) := by
  rw [quasiRMatrix]
  simp only [← Fin.sum_univ_eq_sum_range]
  rw [prod_ofFn_sum_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [prod_ofFn_smul_mul _ _ _ fun r t => hc _ _, quasiRMonomial, map_smul,
    Algebra.TensorProduct.lift_tmul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  rfl

/-- Terms with an exponent beyond the nilpotency act by zero. -/
lemma lift_quasiRMonomial_eq_zero {N : ℕ} {w : List I} (hN : IsRootNilpotent π π' N w)
    {m : Fin w.length → ℕ} {r : Fin w.length} (hr : N ≤ m r) :
    Algebra.TensorProduct.lift π π' hc (quasiRMonomial D q w m) = 0 := by
  rw [quasiRMonomial, map_smul, Algebra.TensorProduct.lift_tmul, map_list_prod, List.map_ofFn,
    List.prod_eq_zero, zero_mul, smul_zero]
  exact List.mem_ofFn.2 ⟨r, by
    rw [Function.comp_apply, ← Nat.add_sub_cancel' hr, pow_add, map_mul, (hN r).1, zero_mul]⟩

open scoped Classical in
/-- The part of degree `β` acts by the terms of the truncated product of that degree. -/
lemma lift_quasiRPart (hD : D.IsFiniteType) {N : ℕ} {w : List I} (hw : D.IsReducedWord w)
    (hN : IsRootNilpotent π π' N w) (β : I →₀ ℤ) :
    Algebra.TensorProduct.lift π π' hc (quasiRPart D q w β) = ∑ m : Fin w.length → Fin N,
      if ∑ r, (m r : ℕ) • D.wordRoot w r = β then
        Algebra.TensorProduct.lift π π' hc (quasiRMonomial D q w fun r => (m r : ℕ)) else 0 := by
  let val : (Fin w.length → Fin N) → Fin w.length → ℕ := fun m r => m r
  have hval : Function.Injective val := fun a b e => funext fun r => Fin.ext (congrFun e r)
  rw [quasiRPart_eq_sum hD hw, map_sum, ← Finset.sum_filter,
    ← Finset.sum_image (f := fun m => Algebra.TensorProduct.lift π π' hc (quasiRMonomial D q w m))
      (g := val) fun a _ b _ e => hval e]
  refine (Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_).symm
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hm
    simpa [val] using (Finset.mem_filter.1 ha).2
  · by_contra hne
    refine hm' (Finset.mem_image.2 ⟨fun r => ⟨m r, ?_⟩, ?_, rfl⟩)
    · by_contra h
      exact hne (lift_quasiRMonomial_eq_zero hc hN (not_lt.1 h))
    · simpa [val] using hm

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)

include hq hD

/-- Moving `K γ` past a term multiplies it by the character of its degree. -/
lemma K_mul_lift_quasiRMonomial {w : List I} (hw : D.IsReducedWord w) (m : Fin w.length → ℕ)
    (γ : I →₀ ℤ) :
    π (K γ) * Algebra.TensorProduct.lift π π' hc (quasiRMonomial D q w m) =
      ((q ^ D.form γ (∑ r, m r • D.wordRoot w r) : kˣ) : k) •
        (Algebra.TensorProduct.lift π π' hc (quasiRMonomial D q w m) * π (K γ)) := by
  obtain ⟨P, Q, h⟩ := exists_halfRootVectors hq hD hw
  have hE : (List.ofFn fun r => rootVectorE D.rootLattice q w r ^ m r).prod =
      posHom D q (List.ofFn fun r => P r ^ m r).prod := by
    simp [map_list_prod, List.map_ofFn, Function.comp_def, fun r => (h r).2.2.1]
  rw [quasiRMonomial, map_smul, Algebra.TensorProduct.lift_tmul, mul_smul_comm, smul_mul_assoc,
    smul_comm (_ : k)]
  congr 1
  rw [hE, ← mul_assoc, ← map_mul, K_mul_posHom, Pos.twist_of_mem
    (prod_pow_mem_degreePart P _ (fun r => (h r).1) m), map_smul, smul_mul_assoc, map_smul,
    smul_mul_assoc, map_mul, mul_assoc, mul_assoc, (hc _ _).eq]

/-- The image of the identity of each degree in a representation on which root vectors act
nilpotently. -/
theorem lift_intertwiner_E_eq_zero {N : ℕ} {w : List I} (hw : D.IsLongestWord w)
    (hN : IsRootNilpotent π π' N w) (i : I) (β : I →₀ ℤ) :
    Algebra.TensorProduct.lift π π' hc
      (quasiRPart D q w β * (1 ⊗ₜ E i) - (1 ⊗ₜ E i) * quasiRPart D q w β +
        (quasiRPart D q w (β - single i 1) * (E i ⊗ₜ Ki i) -
          (E i ⊗ₜ K (-single i 1)) * quasiRPart D q w (β - single i 1))) = 0 := by
  classical
  set Ψ := Algebra.TensorProduct.lift π π' hc with hΨ
  set deg : (Fin w.length → Fin N) → I →₀ ℤ := fun m => ∑ r, (m r : ℕ) • D.wordRoot w r with hdeg
  set M : (Fin w.length → Fin N) → A := fun m => Ψ (quasiRMonomial D q w fun r => (m r : ℕ))
    with hM
  set Z : (I →₀ ℤ) → A := fun b => ∑ m,
    ((if deg m = b then M m * π' (E i) - π' (E i) * M m else 0) +
      if deg m + single i 1 = b then M m * (π (E i) * π' (Ki i)) -
        π (E i) * π' (K (-single i 1)) * M m else 0) with hZ
  have hZ' : ∀ b, Ψ (quasiRPart D q w b * (1 ⊗ₜ E i) - (1 ⊗ₜ E i) * quasiRPart D q w b +
      (quasiRPart D q w (b - single i 1) * (E i ⊗ₜ Ki i) -
        (E i ⊗ₜ K (-single i 1)) * quasiRPart D q w (b - single i 1))) = Z b := by
    intro b
    simp only [map_add, map_sub, map_mul, hΨ, lift_quasiRPart hc hD hw.1 hN,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, hZ, hdeg, hM, ite_mul, mul_ite,
      zero_mul, mul_zero, eq_sub_iff_add_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [hZ']
  set B := Finset.univ.image deg ∪ Finset.univ.image (fun m => deg m + single i 1)
  by_cases hβ : β ∈ B
  swap
  · refine Finset.sum_eq_zero fun m _ => ?_
    simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hβ
    rw [if_neg (hβ.1 m), if_neg (hβ.2 m), add_zero]
  -- conjugation by the `K γ` gives a relation between distinct characters
  let χ : (I →₀ ℤ) → Multiplicative (I →₀ ℤ) →* k := fun b =>
    { toFun := fun γ => ((q ^ D.form γ.toAdd b : kˣ) : k)
      map_one' := by simp
      map_mul' := fun γ γ' => by rw [← Units.val_mul, ← zpow_add, ← LinearMap.add_apply,
        ← map_add, toAdd_mul] }
  have hzpow : ∀ a : ℤ, q ^ a = 1 → a = 0 := fun a ha => by
    by_contra h0
    rcases Int.natAbs_eq a with e | e <;> rw [e] at ha
    · exact hq _ (Int.natAbs_pos.2 h0) (by simpa using ha)
    · exact hq _ (Int.natAbs_pos.2 h0) (by simpa using ha)
  have hχ : Function.Injective χ := fun b b' e => hD.rootHom_injective (funext fun j => by
    have e' := DFunLike.congr_fun e (Multiplicative.ofAdd (single j 1))
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at e'
    have := sub_eq_zero.1 (hzpow (D.form (single j 1) b - D.form (single j 1) b')
      (by rw [zpow_sub, Units.ext e', mul_inv_cancel]))
    rw [D.form_single_one_left, D.form_single_one_left] at this
    simpa [CartanDatum.weightLattice_rootHom_apply, (D.d_pos j).ne'] using this)
  have hrel : ∀ γ, ∑ b ∈ B, ((q ^ D.form γ b : kˣ) : k) • Z b = 0 := by
    intro γ
    have hsum : ∑ b ∈ B, ((q ^ D.form γ b : kˣ) : k) • Z b = ∑ m,
        (((q ^ D.form γ (deg m) : kˣ) : k) • (M m * π' (E i) - π' (E i) * M m) +
          ((q ^ D.form γ (deg m + single i 1) : kˣ) : k) • (M m * (π (E i) * π' (Ki i)) -
            π (E i) * π' (K (-single i 1)) * M m)) := by
      simp only [hZ, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))),
        if_pos (Finset.mem_union_right _ (Finset.mem_image.2 ⟨m, Finset.mem_univ m, rfl⟩))]
    set S := ∑ m, ((q ^ D.form γ (deg m) : kˣ) : k) • M m
    set c : k := ((q ^ D.form γ (single i 1) : kˣ) : k)
    have hS : π (K γ) * quasiRMatrix π π' N w = S * π (K γ) := by
      rw [quasiRMatrix_eq_sum hc, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by
        rw [K_mul_lift_quasiRMonomial hc hq hD hw.1, smul_mul_assoc]
    have hA : ∀ u, π (K γ) * (π (E i) * π' u + π' (E i)) =
        (c • (π (E i) * π' u) + π' (E i)) * π (K γ) := fun u => by
      rw [mul_add, add_mul, smul_mul_assoc, ← mul_assoc, ← map_mul, K_mul_E,
        rootLattice_exponent, map_smul, map_mul, smul_mul_assoc, mul_assoc (π (E i)),
        (hc (K γ) u).eq, ← mul_assoc, (hc (K γ) (E i)).eq]
    have key : S * (c • (π (E i) * π' (Ki i)) + π' (E i)) =
        (c • (π (E i) * π' (K (-single i 1))) + π' (E i)) * S := by
      have hu : IsUnit (π (K γ)) :=
        ⟨⟨π (K γ), π (K (-γ)), by rw [← map_mul, K_mul_K_neg, map_one],
          by rw [← map_mul, K_neg_mul_K, map_one]⟩, rfl⟩
      refine hu.mul_left_inj.1 ?_
      rw [mul_assoc, ← hA, ← mul_assoc, ← hS, mul_assoc, quasiRMatrix_mul_E hq hD hw hc hN i,
        ← mul_assoc, show D.rootLattice.root i = single i 1 from rfl, hA, mul_assoc, hS,
        ← mul_assoc]
    rw [hsum, ← sub_eq_zero.2 key]
    simp only [S, c, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, Finset.smul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, smul_sub, smul_smul, map_add,
      zpow_add, Units.val_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [smul_add, smul_smul]
    rw [mul_comm ((q ^ D.form γ (single i 1) : kˣ) : k)]
    abel
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
  refine linearIndependent_iff'.1 ((linearIndependent_monoidHom _ k).comp χ hχ) B
    (fun b => φ (Z b)) (funext fun γ => ?_) β hβ
  have e := congrArg φ (hrel γ.toAdd)
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at e
  simpa [χ, Finset.sum_apply, mul_comm] using e

end Representation

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)

omit hq hD in
/-- A pure tensor of elements of the two subalgebras lies in their product. -/
lemma tmul_mem_borelSquare {x y : QuantumGroup D.rootLattice q} (hx : x ∈ borelPos D q)
    (hy : y ∈ borelNeg D q) : x ⊗ₜ y ∈ borelSquare D q :=
  ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, rfl⟩

omit hq hD in
/-- The product of the two subalgebras is closed under multiplication. -/
lemma mul_mem_borelSquare {x y : QuantumGroup D.rootLattice q ⊗[k] QuantumGroup D.rootLattice q}
    (hx : x ∈ borelSquare D q) (hy : y ∈ borelSquare D q) : x * y ∈ borelSquare D q := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, map_mul (Algebra.TensorProduct.map (borelPos D q).val (borelNeg D q).val) a b⟩

include hq hD

/-- A term of the quasi-R-matrix is a scaled pair of elements of the halves. -/
lemma exists_quasiRMonomial_eq {w : List I} (hw : D.IsReducedWord w) (m : Fin w.length → ℕ) :
    ∃ (c : k) (x y : Pos D q), quasiRMonomial D q w m = c • (posHom D q x ⊗ₜ negHom D q y) := by
  obtain ⟨P, Q, h⟩ := exists_halfRootVectors hq hD hw
  refine ⟨∏ r, quasiRCoefficient (q ^ D.d (w.get r)) (m r), (List.ofFn fun r => P r ^ m r).prod,
    (List.ofFn fun r => Q r ^ m r).prod, ?_⟩
  rw [quasiRMonomial]
  simp [map_list_prod, List.map_ofFn, Function.comp_def, fun r => (h r).2.2.1,
    fun r => (h r).2.2.2]

variable {w : List I} (hw : D.IsLongestWord w)

include hw

/-- The identity of each degree for the commutation with the `E i`, in the tensor square. -/
theorem quasiRPart_intertwiner_E (i : I) (β : I →₀ ℤ) :
    quasiRPart D q w β * (1 ⊗ₜ E i) + quasiRPart D q w (β - single i 1) * (E i ⊗ₜ Ki i) =
      (1 ⊗ₜ E i) * quasiRPart D q w β +
        (E i ⊗ₜ K (-single i 1)) * quasiRPart D q w (β - single i 1) := by
  classical
  rw [← sub_eq_zero]
  have hmem : ∀ b, quasiRPart D q w b ∈ borelSquare D q := fun b => by
    rw [quasiRPart_eq_sum hD hw.1]
    refine Submodule.sum_mem _ fun m _ => ?_
    obtain ⟨c, x, y, e⟩ := exists_quasiRMonomial_eq hq hD hw.1 m
    rw [e]
    exact Submodule.smul_mem _ _
      (tmul_mem_borelSquare (posHom_mem_borelPos x) (negHom_mem_borelNeg y))
  have hK : ∀ γ, (K γ : QuantumGroup D.rootLattice q) ∈ borelNeg D q := fun γ =>
    Algebra.subset_adjoin (Or.inr ⟨γ, rfl⟩)
  have hcomm : quasiRPart D q w β * (1 ⊗ₜ E i) - (1 ⊗ₜ E i) * quasiRPart D q w β ∈
      borelSquare D q := by
    rw [quasiRPart_eq_sum hD hw.1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun m _ => ?_
    obtain ⟨c, x, y, e⟩ := exists_quasiRMonomial_eq hq hD hw.1 m
    rw [e, smul_mul_assoc, mul_smul_comm, ← smul_sub, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← tmul_sub, E_mul_negHom,
      sub_add_cancel_left, ← neg_smul]
    exact Submodule.smul_mem _ _ (tmul_mem_borelSquare (posHom_mem_borelPos x)
      (Subalgebra.smul_mem _ (sub_mem (mul_mem (hK _) (negHom_mem_borelNeg _))
        (mul_mem (negHom_mem_borelNeg _) (hK _))) _))
  have hE : ∀ γ, (E i : QuantumGroup D.rootLattice q) ⊗ₜ K γ ∈ borelSquare D q := fun γ =>
    tmul_mem_borelSquare (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)) (hK γ)
  refine eq_zero_of_mem_borelSquare hq hD ?_ fun l l' hl hl' v v' => ?_
  · rw [add_sub_add_comm]
    exact add_mem hcomm (sub_mem (mul_mem_borelSquare (hmem _) (hE _))
      (mul_mem_borelSquare (hE _) (hmem _)))
  have := finiteDimensional_dominantModule hl hq hD
  have := finiteDimensional_dominantModule hl' hq hD
  obtain ⟨hg, hgE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  obtain ⟨hg', hgE', hgen'⟩ := generator_spec (D := D) (q := q) (l := l')
  have hV := Flipped.isTypeOne (isTypeOne_of_generated hg hgE hgen)
  have hW := isTypeOne_of_generated hg' hgE' hgen'
  let π : QuantumGroup D.rootLattice q →ₐ[k]
      Module.End k (Flipped D q (DominantModule D q l) ⊗[k] DominantModule D q l') :=
    (Module.End.rTensorAlgHom k _ _).comp (Algebra.lsmul k k _)
  let π' : QuantumGroup D.rootLattice q →ₐ[k]
      Module.End k (Flipped D q (DominantModule D q l) ⊗[k] DominantModule D q l') :=
    (Module.End.lTensorAlgHom k _ _).comp (Algebra.lsmul k k _)
  have hc : ∀ x y, Commute (π x) (π' y) := fun x y => TensorProduct.ext' fun a b => rfl
  obtain ⟨P, Q, h⟩ := exists_halfRootVectors hq hD hw.1
  choose a ha using fun r => exists_pow_smul_eq_zero hq hD hV
    (u := rootVectorE D.rootLattice q w r) (CartanDatum.wordRoot_ne_zero w r) fun μ x hx => by
      rw [← (h r).2.2.1]; exact posHom_smul_mem_weightSpace hx (h r).1
  choose b hb using fun r => exists_pow_smul_eq_zero hq hD hW
    (u := rootVectorF D.rootLattice q w r) (neg_ne_zero.2 (CartanDatum.wordRoot_ne_zero w r))
      fun μ x hx => by
        rw [← (h r).2.2.2, map_neg, ← sub_eq_add_neg]
        exact negHom_smul_mem_weightSpace hx (h r).2.1
  have hN : IsRootNilpotent π π' (Finset.univ.sup a + Finset.univ.sup b) w := fun r => by
    have := Finset.le_sup (f := a) (Finset.mem_univ r)
    have := Finset.le_sup (f := b) (Finset.mem_univ r)
    exact ⟨TensorProduct.ext' fun x y => by
        change (rootVectorE D.rootLattice q w r ^ _ • x) ⊗ₜ[k] y = 0
        rw [ha r _ (show a r ≤ _ by omega), zero_tmul],
      TensorProduct.ext' fun x y => by
        change x ⊗ₜ[k] (rootVectorF D.rootLattice q w r ^ _ • y) = 0
        rw [hb r _ (show b r ≤ _ by omega), tmul_zero]⟩
  have hev : ∀ z, TensorProduct.map (LinearMap.toSpanSingleton (QuantumGroup D.rootLattice q) _ v
      |>.restrictScalars k) (LinearMap.toSpanSingleton (QuantumGroup D.rootLattice q) _ v'
        |>.restrictScalars k) z = Algebra.TensorProduct.lift π π' hc z (v ⊗ₜ v') := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [Algebra.TensorProduct.lift_tmul]; rfl
    | add x y hx hy => simp [hx, hy]
  rw [hev, add_sub_add_comm, lift_intertwiner_E_eq_zero hc hq hD hw hN i β,
    LinearMap.zero_apply]

omit hq hD hw in
variable (D q) in
/-- The parts of the product of the q-exponentials as the coefficients of a power series, the
exponent `n` standing for the degree `∑ i, n i • α_i`. -/
def quasiRSeries (w : List I) :
    MvPowerSeries I (QuantumGroup D.rootLattice q ⊗[k] QuantumGroup D.rootLattice q) :=
  fun n => quasiRPart D q w (n.mapRange Nat.cast Nat.cast_zero)

/-- The series intertwines the comultiplication of `E i` with its conjugate. -/
theorem semiconjBy_quasiRSeries_E (i : I) :
    SemiconjBy (quasiRSeries D q w) (MvPowerSeries.monomial (single i 1) (E i ⊗ₜ Ki i) +
      MvPowerSeries.C (1 ⊗ₜ E i))
      (MvPowerSeries.monomial (single i 1) (E i ⊗ₜ K (-single i (1 : ℤ))) +
        MvPowerSeries.C (1 ⊗ₜ E i)) := by
  classical
  refine MvPowerSeries.ext fun n => ?_
  set β : I →₀ ℤ := n.mapRange Nat.cast Nat.cast_zero
  have hsub : quasiRPart D q w (β - single i 1) =
      if single i 1 ≤ n then MvPowerSeries.coeff (n - single i 1) (quasiRSeries D q w) else 0 := by
    split_ifs with h
    · refine congrArg (quasiRPart D q w) ?_
      ext j
      have := h j
      rcases eq_or_ne j i with rfl | hji
      · simp only [single_eq_same] at this
        simp [β, Nat.cast_sub this]
      · simp [β, single_eq_of_ne hji]
    · refine quasiRPart_eq_zero hD hw.1 (i := i) ?_
      have h0 : n i = 0 := by
        by_contra h0
        exact h fun j => by
          rcases eq_or_ne j i with rfl | hji
          · simpa using Nat.one_le_iff_ne_zero.2 h0
          · simp [single_eq_of_ne hji]
      simp [β, h0]
  have key := quasiRPart_intertwiner_E hq hD hw i β
  rw [hsub] at key
  simp only [map_add, mul_add, add_mul, MvPowerSeries.coeff_mul_monomial,
    MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_C_mul]
  rw [ite_mul, mul_ite, zero_mul, mul_zero] at key
  exact (add_comm _ _).trans (key.trans (add_comm _ _))

omit hw in
/-- The parts are fixed by exchanging the factors and the `E i` with the `F i`. -/
lemma comm_map_flipHom_quasiRPart {w : List I} (hw : D.IsReducedWord w) (β : I →₀ ℤ) :
    Algebra.TensorProduct.comm k _ _ (Algebra.TensorProduct.map (flipHom D.rootLattice q)
      (flipHom D.rootLattice q) (quasiRPart D q w β)) = quasiRPart D q w β := by
  rw [quasiRPart_eq_sum hD hw, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  choose d hd hF using exists_rootVectorF_eq_smul_flipHom (q := q) hq hD hw
  have hE' : ∀ r, flipHom D.rootLattice q (rootVectorE D.rootLattice q w r) =
      (d r)⁻¹ • rootVectorF D.rootLattice q w r := fun r => by
    rw [hF, smul_smul, inv_mul_cancel₀ (hd r), one_smul]
  have hF' : ∀ r, flipHom D.rootLattice q (rootVectorF D.rootLattice q w r) =
      d r • rootVectorE D.rootLattice q w r := fun r => by
    rw [hF, map_smul, flipHom_flipHom]
  rw [quasiRMonomial, map_smul, map_smul, Algebra.TensorProduct.map_tmul, map_list_prod,
    map_list_prod, List.map_ofFn, List.map_ofFn, Algebra.TensorProduct.comm_tmul]
  simp only [Function.comp_def, map_pow, hE', hF', smul_pow, prod_ofFn_smul]
  rw [smul_tmul_smul, ← Finset.prod_mul_distrib]
  simp [mul_inv_cancel₀ (pow_ne_zero _ (hd _))]

/-- The series intertwines the comultiplication of `F i` with its conjugate. -/
theorem semiconjBy_quasiRSeries_F (i : I) :
    SemiconjBy (quasiRSeries D q w) (MvPowerSeries.monomial (single i 1)
      (K (-single i (1 : ℤ)) ⊗ₜ F i) + MvPowerSeries.C (F i ⊗ₜ 1))
      (MvPowerSeries.monomial (single i 1) (Ki i ⊗ₜ F i) + MvPowerSeries.C (F i ⊗ₜ 1)) := by
  let Φ := (Algebra.TensorProduct.comm k (QuantumGroup D.rootLattice q)
    (QuantumGroup D.rootLattice q)).toAlgHom.comp (Algebra.TensorProduct.map
      (flipHom D.rootLattice q) (flipHom D.rootLattice q))
  have hfix : MvPowerSeries.map Φ.toRingHom (quasiRSeries D q w) = quasiRSeries D q w :=
    MvPowerSeries.ext fun n => comm_map_flipHom_quasiRPart hq hD hw.1 _
  have h := (semiconjBy_quasiRSeries_E hq hD hw i).map (MvPowerSeries.map Φ.toRingHom)
  rw [hfix] at h
  simpa [MvPowerSeries.map_monomial, MvPowerSeries.map_C, Φ, Ki_eq,
    show D.rootLattice.root i = single i 1 from rfl] using h

end Canon.QuantumGroup

end
