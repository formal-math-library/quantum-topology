import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Relations
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootVectorWeight

/-!
# The symmetries preserve the integral form of `U_ℏ`

At the symmetrisers the symmetries `T_i` map the divided powers of the generators into the integral
form and permute the `K γ` by the simple reflection, so they preserve the integral form, and the
divided powers of the root vectors of every word are integral.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 3.5 and 5.2.

## Main statements

* `Canon.FormalQuantumGroup.braidSymmetry_mem_integralForm`: `T_i` preserves the integral form.
* `Canon.FormalQuantumGroup.invFactorial_smul_rootVector_pow_mem`: the divided powers of the root
  vectors.
-/

open PowerSeries
open Finsupp (single)

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ}

section Symmetry

variable {i : I} {f : FormalQuantumGroup D.a d →ₐ[PowerSeries k] FormalQuantumGroup D.a d}
  (hf : ∀ u, f (mk D.a d u) = mk D.a d (HAdic.extend (braidSymmetry D.a d i) u))

include hf

omit [Fintype I] in
/-- `T_i (E i) = -F i K i` and `T_i (F i) = -(K i)⁻¹ E i`. -/
theorem braidSymmetry_self : f (E D.a d i) = -(F D.a d i * mk D.a d (kSeries d i (freeH i))) ∧
    f (F D.a d i) = -(mk D.a d (kSeries d i (-freeH i)) * E D.a d i) := by
  constructor
  · rw [E, hf, HAdic.extend_apply_C, (braidSymmetry_generators D.a d i i).2.1, if_pos rfl,
      map_neg, map_mul]
    rfl
  · rw [F, hf, HAdic.extend_apply_C, (braidSymmetry_generators D.a d i i).2.2, if_pos rfl,
      map_neg, map_mul]
    rfl

omit [Fintype I] in
/-- `T_i (E j)` is the top iterated q-commutator of `E i` on `E j`. -/
theorem braidSymmetry_E_of_ne {j : I} (hji : j ≠ i) :
    f (E D.a d j) = invFactorial d i (-D.a i j).toNat •
      qCommIter (q d i) (-((-D.a i j).toNat : ℤ)) (E D.a d i) (E D.a d j) (-D.a i j).toNat := by
  rw [← sum_dividedPowers_eq, E, hf, HAdic.extend_apply_C,
    (braidSymmetry_generators D.a d i j).2.1, if_neg hji, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mk_scalarSeries_mul, map_mul, map_mul, map_pow, map_pow]
  simp only [map_mul, map_pow, smul_mul_assoc, mul_smul_comm, smul_smul, E]
  congr 1
  ring

omit [Fintype I] in
/-- `T_i (F j)` is the top iterated q-commutator of `F i` on `F j`, up to sign and a power of
`q_i`. -/
theorem braidSymmetry_F_of_ne {j : I} (hji : j ≠ i) :
    f (F D.a d j) =
      ((-1 : PowerSeries k) ^ (-D.a i j).toNat *
          ((q d i ^ ((-D.a i j).toNat : ℤ) : (PowerSeries k)ˣ) : PowerSeries k)) •
        (invFactorial d i (-D.a i j).toNat •
          qCommIter (q d i) (-((-D.a i j).toNat : ℤ)) (F D.a d i) (F D.a d j)
            (-D.a i j).toNat) := by
  rw [← sum_dividedPowers_eq, F, hf, HAdic.extend_apply_C,
    (braidSymmetry_generators D.a d i j).2.2, if_neg hji, map_sum, Finset.smul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht => ?_
  set r := (-D.a i j).toNat
  have ht' : t ≤ r := Nat.le_of_lt_succ (Finset.mem_range.1 ht)
  rw [show r + 1 - 1 - t = r - t by omega, Nat.sub_sub_self ht', mk_scalarSeries_mul]
  simp only [map_mul, map_pow, smul_mul_assoc, mul_smul_comm, smul_smul, F]
  congr 1
  have hone : (-1 : PowerSeries k) ^ (r - t) = (-1) ^ r * (-1) ^ t := by
    rw [← pow_add, show r + t = r - t + 2 * t by omega, pow_add _ (r - t), pow_mul]
    simp
  rw [hone, Nat.cast_sub ht', sub_eq_add_neg, zpow_add, Units.val_mul]
  ring

/-- `T_i (K γ) = K (s_i γ)`. -/
theorem braidSymmetry_K (hd : ∀ l, (d l : k) = D.d l) (γ : I →₀ ℤ) :
    f (K D.a d γ) = K D.a d (D.rootLattice.reflection i γ) := by
  rw [K_eq_mk, hf, extend_expSeries_of_apply _ (y := cartanSymbol d (D.rootLattice.reflection i γ)),
    K_eq_mk]
  have hsym : ∀ l, half d l * (D.a l i : k) = half d i * (D.a i l : k) := fun l => by
    have e := congrArg (fun n : ℤ => (n : k)) (D.symmetrizable l i)
    push_cast at e
    rw [half, half, hd, hd, mul_assoc, mul_assoc, e]
  have hH : ∀ l, braidSymmetry D.a d i (freeH l) =
      constSeries k (Free I k) (freeH l - (D.a l i : k) • freeH i) :=
    fun l => (braidSymmetry_generators D.a d i l).1
  change braidSymmetry D.a d i (cartanSymbol d γ) =
    constSeries k (Free I k) (cartanSymbol d (D.rootLattice.reflection i γ))
  simp only [cartanSymbol, map_sum, map_smul, hH, RootDatum.reflection_apply]
  simp only [← map_smul, ← map_sum]
  congr 1
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, Int.cast_sub, sub_mul, sub_smul,
    Finset.sum_sub_distrib, smul_sub, smul_smul]
  congr 1
  have hcor : D.rootLattice.coroot i γ = ∑ l, γ l * D.a i l := by
    conv_lhs => rw [← Finsupp.univ_sum_single γ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => D.rootLattice_coroot_single i l _
  rw [← Finset.sum_smul, hcor]
  refine Eq.trans ?_ (Finset.sum_eq_single i (fun l _ hl => by
    simp [CartanDatum.rootLattice, Finsupp.single_eq_of_ne hl]) (by simp)).symm
  congr 1
  simp only [CartanDatum.rootLattice, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, hsym l]; ring

/-- The symmetry `T_i` preserves the integral form. -/
theorem braidSymmetry_mem_integralForm (hd : ∀ l, (d l : k) = D.d l)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ integralForm D.a d) :
    f x ∈ integralForm D.a d := by
  obtain ⟨hE, hF⟩ := braidSymmetry_self hf
  have hscal : ∀ (m : ℕ) (z : ℤ) (x : FormalQuantumGroup D.a d), x ∈ integralForm D.a d →
      ((-1 : PowerSeries k) ^ m * ((q d i ^ z : (PowerSeries k)ˣ) : PowerSeries k)) • x ∈
        integralForm D.a d := fun m z x hx => sign_q_zpow_smul_mem_integralForm (hd i) m z hx
  refine map_mem_of_mem_integralForm f.toRingHom _ (fun j n => ?_) (fun j n => ?_) (fun γ => ?_)
    (fun z => ?_) hx
  · change f (dividedE D.a d j n) ∈ _
    rw [dividedE, map_smul, map_pow]
    rcases eq_or_ne j i with rfl | hji
    · rw [hE]
      exact invFactorial_smul_neg_F_mul_K_pow_mem hd j n
    · obtain ⟨r, hr, hr'⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) ∧ (-D.a i j).toNat = r :=
        ⟨_, by have := D.a_nonpos hji.symm; omega, rfl⟩
      have hy := qCommIter_E_eq_zero (d := d) (a := D.a) hji.symm (D.a_nonpos hji.symm)
      rw [hr, show (1 - -(r : ℤ)).toNat = r + 1 by omega] at hy
      rw [braidSymmetry_E_of_ne hf hji, hr',
        invFactorial_smul_qCommIter_pow hy (invFactorial d j n) n]
      exact sum_mem fun s _ => hscal _ _ _ (mul_mem (mul_mem (dividedE_mem_integralForm i _)
        (dividedE_mem_integralForm j n)) (dividedE_mem_integralForm i s))
  · change f (dividedF D.a d j n) ∈ _
    rw [dividedF, map_smul, map_pow]
    rcases eq_or_ne j i with rfl | hji
    · rw [hF]
      exact invFactorial_smul_neg_K_mul_E_pow_mem hd j n
    · obtain ⟨r, hr, hr'⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) ∧ (-D.a i j).toNat = r :=
        ⟨_, by have := D.a_nonpos hji.symm; omega, rfl⟩
      have hy := qCommIter_F_eq_zero (d := d) (a := D.a) hji.symm (D.a_nonpos hji.symm)
      rw [hr, show (1 - -(r : ℤ)).toNat = r + 1 by omega] at hy
      rw [braidSymmetry_F_of_ne hf hji, hr', smul_pow, smul_comm,
        invFactorial_smul_qCommIter_pow hy (invFactorial d j n) n, mul_pow,
        ← pow_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast (q d i ^ _), ← zpow_mul]
      exact hscal _ _ _ (sum_mem fun s _ => hscal _ _ _ (mul_mem (mul_mem
        (dividedF_mem_integralForm i _) (dividedF_mem_integralForm j n))
        (dividedF_mem_integralForm i s)))
  · change f (K D.a d γ) ∈ _
    rw [braidSymmetry_K hf hd]
    exact K_mem_integralForm _
  · change f (_ • (1 : FormalQuantumGroup D.a d)) ∈ _
    rw [map_smul, map_one]
    exact vParam_zpow_smul_mem_integralForm z (one_mem _)

end Symmetry

variable {k : Type*} [Field k] [Algebra ℚ k] {d : I → kˣ}

/-- The divided powers of the root vectors of every word are integral. -/
theorem invFactorial_smul_rootVector_pow_mem (hD : D.IsFiniteType)
    (hd : ∀ i, (d i : k) = D.d i) : ∀ (w : List I) (r : Fin w.length) (n : ℕ),
    invFactorial d (w.get r) n • rootVectorE D.a d w r ^ n ∈ integralForm D.a d ∧
      invFactorial d (w.get r) n • rootVectorF D.a d w r ^ n ∈ integralForm D.a d
  | [], r, _ => r.elim0
  | i :: w, ⟨0, _⟩, n => by
    simp only [rootVectorE, rootVectorF, List.take_zero, braidWord, List.foldr_nil]
    exact ⟨dividedE_mem_integralForm i n, dividedF_mem_integralForm i n⟩
  | i :: w, ⟨r + 1, h⟩, n => by
    obtain ⟨f, hf⟩ := exists_braidSymmetry_hom_of_scaling (d := d) (c := 1) hD one_ne_zero
      (fun j => by rw [hd, one_mul]) i
    have ih := invFactorial_smul_rootVector_pow_mem hD hd w ⟨r, by simpa using h⟩ n
    have h1 := braidSymmetry_mem_integralForm hf hd ih.1
    have h2 := braidSymmetry_mem_integralForm hf hd ih.2
    rw [map_smul, map_pow] at h1 h2
    rw [show (⟨r + 1, h⟩ : Fin (i :: w).length) = Fin.succ ⟨r, by simpa using h⟩ from rfl,
      rootVectorE_cons_succ (f := f.restrictScalars k) hf,
      rootVectorF_cons_succ (f := f.restrictScalars k) hf]
    exact ⟨h1, h2⟩

end Canon.FormalQuantumGroup

end
