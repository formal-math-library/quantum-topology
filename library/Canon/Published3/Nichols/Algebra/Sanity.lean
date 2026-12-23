import Canon.Lemmas.Links3.Nichols.BraidedCoproduct
import Canon.Published3.Nichols.Algebra
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Tests for Nichols algebras of diagonal type

* `Published3.NicholsAlgebraTests.mem_iff`: the ideal is the largest braided Hopf ideal of the
  tensor algebra, for every braiding which is diagonal in a basis.
* `Published3.NicholsAlgebraTests.isGreatest`: the ideal is the largest one without constant terms
  that is stable under the skew derivations.
* `Published3.NicholsAlgebraTests.isGreatest_homogeneous`: it is the largest homogeneous ideal in
  the degrees at least two that is stable under the skew derivations.
* `Published3.NicholsAlgebraTests.linearIndependent_generators`: the generators of the Nichols
  algebra are linearly independent.
* `Published3.NicholsAlgebraTests.pow_mem_iff`: the powers of a generator.
* `Published3.NicholsAlgebraTests.commutator_mem_iff`: the commutation of two generators.
* `Published3.NicholsAlgebraTests.nonempty_algEquiv_mvPolynomial`: polynomial algebras.
* `Published3.NicholsAlgebraTests.finrank_quantumLine`: the dimension of a quantum line.
* `Published3.NicholsAlgebraTests.card_quantumLine`: its number of elements over a finite field.
-/

namespace Published3.NicholsAlgebraTests

open FreeAlgebra Nichols TensorProduct

variable {k I : Type*} [Field k] [DecidableEq I] (q : I → I → kˣ)

/-- For a braiding `c` which is diagonal in a basis, with the matrix `q`, the ideal is the largest
braided Hopf ideal of the tensor algebra in the degrees at least two. -/
theorem mem_iff {V : Type*} [AddCommGroup V] [Module k V] {c : V ⊗[k] V →ₗ[k] V ⊗[k] V}
    {b : Module.Basis I k V} (hc : ∀ i j, c (b i ⊗ₜ b j) = (q i j : k) • b j ⊗ₜ b i)
    (x : TensorAlgebra k V) :
    TensorAlgebra.equivFreeAlgebra b x ∈ nicholsIdeal q ↔ x ∈ TensorAlgebra.nicholsIdeal c :=
  equivFreeAlgebra_mem_nicholsIdeal_iff hc

/-- The ideal is the largest one without constant terms that is stable under the right skew
derivations. -/
theorem isGreatest : IsGreatest {J : Ideal (FreeAlgebra k I) | (∀ a ∈ J, algebraMapInv a = 0) ∧
    ∀ i, ∀ a ∈ J, rightDerivation q i a ∈ J} (nicholsIdeal q) := by
  refine ⟨⟨fun a ha => ha [], fun i a => rightDerivation_mem_nicholsIdeal i⟩, fun J hJ a ha w => ?_⟩
  induction w using List.reverseRecOn generalizing a with
  | nil => exact hJ.1 a ha
  | append_singleton w i ih =>
    rw [wordDerivation_concat]
    exact ih _ (hJ.2 i a ha)

/-- The generators are linearly independent in the Nichols algebra. -/
theorem linearIndependent_generators :
    LinearIndependent k fun i => Ideal.Quotient.mkₐ k (nicholsIdeal q) (ι k i) := by
  refine linearIndependent_iff'.2 fun s c h i hi => ?_
  simp only [← map_smul, ← map_sum] at h
  have h := (Ideal.Quotient.eq_zero_iff_mem.1 h : _ ∈ nicholsIdeal q) [i]
  simpa [wordDerivation, apply_ite, hi] using h

/-- The ideal is, as in the source, the largest homogeneous ideal in the degrees at least two that
is stable under the skew derivations. -/
theorem isGreatest_homogeneous : IsGreatest {J : Ideal (FreeAlgebra k I) | J.IsTwoSided ∧
    J.restrictScalars k ≤ ⨆ n ≥ 2, J.restrictScalars k ⊓ Submodule.span k (Set.range (ι k)) ^ n ∧
    ∀ i, ∀ a ∈ J, rightDerivation q i a ∈ J} (nicholsIdeal q) := by
  refine ⟨⟨inferInstance, fun a ha => ?_, fun i a => rightDerivation_mem_nicholsIdeal i⟩,
    fun J hJ => (isGreatest q).2 ⟨fun a ha => ?_, hJ.2.2⟩⟩
  · have htop : ⨆ n : ℕ, Submodule.span k (Set.range (ι k : I → FreeAlgebra k I)) ^ n = ⊤ := by
      have hle (n : ℕ) := le_iSup
        (fun n : ℕ => Submodule.span k (Set.range (ι k : I → FreeAlgebra k I)) ^ n) n
      refine eq_top_iff.2 fun a _ => ?_
      induction a using word_induction with
      | one => exact hle 0 (Submodule.one_le.1 le_rfl)
      | smul r a ha => exact Submodule.smul_mem _ r (ha trivial)
      | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
      | mul j a ha =>
        refine Submodule.iSup_induction _ (motive := fun a => ι k j * a ∈ _) (ha trivial)
          (fun n b hb => hle (n + 1) ?_) (by simp)
          fun b c hb hc => mul_add (ι k j) b c ▸ add_mem hb hc
        rw [pow_succ']
        exact Submodule.mul_mem_mul (Submodule.subset_span ⟨j, rfl⟩) hb
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ a).1 (htop ▸ Submodule.mem_top)
    refine Submodule.sum_mem _ fun n _ => ?_
    have hn : f n ∈ nicholsIdeal q := fun w => by
      rcases eq_or_ne n w.length with rfl | hw
      · have h := ha w
        rw [Finsupp.sum, map_sum, map_sum, Finset.sum_eq_single w.length] at h
        · exact h
        · exact fun m _ hm => wordDerivation_eq_zero q hm (hf m)
        · intro h
          rw [Finsupp.notMem_support_iff.1 h, map_zero, map_zero]
      · exact wordDerivation_eq_zero q hw (hf n)
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | h2
    · obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hf 0)
      have h := hn []
      rw [← hr, wordDerivation_nil, AlgHom.commutes] at h
      rw [← hr, show r = 0 from h, map_zero]
      exact zero_mem _
    · have h1 := hf 1
      rw [pow_one] at h1
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
      have h := linearIndependent_iff.1 (linearIndependent_generators q) c (by
        rw [Finsupp.linearCombination_apply]
        simp only [← map_smul, Finsupp.sum, ← map_sum]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hc.symm ▸ hn : c.sum (fun i r => r • ι k i) ∈ _))
      rw [← hc, h, Finsupp.sum_zero_index]
      exact zero_mem _
    · exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem h2 ⟨hn, hf n⟩)
  · have h : J.restrictScalars k ≤ LinearMap.ker (algebraMapInv (R := k) (X := I)).toLinearMap :=
      hJ.2.1.trans (iSup₂_le fun n hn b hb => wordDerivation_eq_zero q (w := [])
        (by simp only [List.length_nil]; omega) hb.2)
    exact h ha

/-- The right skew derivatives of a power of a generator. -/
theorem rightDerivation_pow (i j : I) (n : ℕ) : rightDerivation q i (ι k j ^ (n + 1)) =
    if i = j then (∑ l ∈ Finset.range (n + 1), (q i i : k) ^ l) • ι k j ^ n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rightDerivation_mul, ih, rightDerivation_ι, rescale_ι]
    split_ifs with h
    · subst h
      rw [mul_one, smul_mul_smul_comm, ← pow_succ, Finset.sum_range_succ' _ (n + 1), add_smul,
        pow_zero, one_smul, add_comm, Finset.sum_mul]
      simp only [pow_succ]
    · simp

/-- A multiple of an element belongs to the ideal only if the factor is zero or the element belongs
to it. -/
theorem smul_mem_iff {r : k} {a : FreeAlgebra k I} :
    r • a ∈ nicholsIdeal q ↔ r = 0 ∨ a ∈ nicholsIdeal q := by
  by_cases hr : r = 0
  · simp [hr]
  · simpa [hr] using ((nicholsIdeal q).restrictScalars k).smul_mem_iff hr

/-- The power `x i ^ n` vanishes in the Nichols algebra exactly when one of the sums
`1 + q i i + ⋯ + q i i ^ m` with `m < n` does. -/
theorem pow_mem_iff (i : I) (n : ℕ) : ι k i ^ n ∈ nicholsIdeal q ↔
    ∃ m < n, ∑ l ∈ Finset.range (m + 1), (q i i : k) ^ l = 0 := by
  induction n with
  | zero => simp [mem_nicholsIdeal_iff]
  | succ n ih =>
    have h : ι k i ^ (n + 1) ∈ nicholsIdeal q ↔
        (∑ l ∈ Finset.range (n + 1), (q i i : k) ^ l) • ι k i ^ n ∈ nicholsIdeal q := by
      rw [mem_nicholsIdeal_iff]
      refine ⟨fun h => by simpa [rightDerivation_pow] using h.2 i, fun h => ⟨by simp, fun j => ?_⟩⟩
      rw [rightDerivation_pow]
      split_ifs with hj
      · exact hj ▸ h
      · exact zero_mem _
    rw [h, smul_mem_iff, ih, Nat.exists_lt_succ_right, or_comm]

/-- Two generators commute up to the factor `q i j` in the Nichols algebra exactly when
`q i j * q j i = 1`. -/
theorem commutator_mem_iff {i j : I} (hij : i ≠ j) :
    ι k i * ι k j - (q i j : k) • (ι k j * ι k i) ∈ nicholsIdeal q ↔ q i j * q j i = 1 := by
  have hi : ι k i ∉ nicholsIdeal q := by simpa using (pow_mem_iff q i 1).not
  have h (l : I) : rightDerivation q l (ι k i * ι k j - (q i j : k) • (ι k j * ι k i)) =
      if l = j then (1 - q i j * q j i : k) • ι k i else 0 := by
    by_cases hj : l = j
    · simp [rightDerivation_mul, hj, hij.symm, sub_smul, smul_smul]
    · by_cases hi : l = i <;> simp [rightDerivation_mul, hi, hj, hij]
  rw [mem_nicholsIdeal_iff]
  simp only [h]
  refine ⟨fun h => ?_, fun h => ⟨by simp, fun l => ?_⟩⟩
  · have h := h.2 j
    rw [if_pos rfl, smul_mem_iff, or_iff_left hi, sub_eq_zero] at h
    exact Units.ext h.symm
  · rw [show (1 - q i j * q j i : k) = 0 by rw [← Units.val_mul, h, Units.val_one, sub_self]]
    simp

/-- For the flip, that is for `q = 1`, the Nichols algebra over a field of characteristic zero is
the symmetric algebra, the algebra of polynomials in the generators. -/
theorem nonempty_algEquiv_mvPolynomial [CharZero k] :
    Nonempty (NicholsAlgebra (fun _ _ : I => (1 : kˣ)) ≃ₐ[k] MvPolynomial I k) := by
  let φ : FreeAlgebra k I →ₐ[k] MvPolynomial I k := lift k MvPolynomial.X
  have hφ (i : I) : φ (ι k i) = MvPolynomial.X i := lift_ι_apply _ _
  have hs : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hφ i⟩
  have hσ (a : FreeAlgebra k I) : rescale (fun _ : I => (1 : kˣ)) a = a := by
    refine DFunLike.congr_fun (f := rescale fun _ : I => (1 : kˣ)) (g := AlgHom.id k _) ?_ a
    ext j
    simp
  have hd (i : I) (a : FreeAlgebra k I) : φ (rightDerivation (fun _ _ : I => (1 : kˣ)) i a) =
      MvPolynomial.pderiv i (φ a) := by
    induction a with
    | grade0 r => simp [MvPolynomial.algebraMap_eq]
    | grade1 j =>
      rw [rightDerivation_ι, hφ, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite φ, map_one,
        map_zero]
      exact if_congr eq_comm rfl rfl
    | mul a b ha hb =>
      rw [rightDerivation_mul, hσ, map_add, map_mul, map_mul, map_mul, MvPolynomial.pderiv_mul, ha,
        hb, add_comm]
    | add a b ha hb => simp [ha, hb]
  have hε (a : FreeAlgebra k I) : MvPolynomial.constantCoeff (φ a) = algebraMapInv a := by
    induction a with
    | grade0 r => simp [MvPolynomial.algebraMap_eq]
    | grade1 j => simp [hφ]
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  have hker : nicholsIdeal (fun _ _ : I => (1 : kˣ)) = RingHom.ker φ := by
    ext a
    rw [RingHom.mem_ker]
    refine ⟨fun h => MvPolynomial.ext _ _ fun m => ?_, fun h w => ?_⟩
    · rw [MvPolynomial.coeff_zero]
      obtain ⟨n, hn⟩ : ∃ n, m.degree = n := ⟨_, rfl⟩
      induction n generalizing m a with
      | zero =>
        rw [(Finsupp.degree_eq_zero_iff m).1 hn]
        exact (hε a).trans (h [])
      | succ n ih =>
        obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
          by_contra! h0
          rw [show m = 0 from Finsupp.ext h0, map_zero] at hn
          omega
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + Finsupp.single i 1 :=
          ⟨m - Finsupp.single i 1, (tsub_add_cancel_of_le
            (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
        have h1 := ih _ (rightDerivation_mem_nicholsIdeal i h) m (by simpa using hn)
        rw [hd, MvPolynomial.coeff_pderiv] at h1
        exact (mul_eq_zero.1 h1).resolve_right (by exact_mod_cast Nat.succ_ne_zero (m i))
    · rw [← hε]
      induction w using List.reverseRecOn generalizing a with
      | nil => rw [wordDerivation_nil, h, map_zero]
      | append_singleton w i ih =>
        rw [wordDerivation_concat]
        exact ih _ (by rw [hd, h, map_zero])
  exact ⟨(Ideal.quotientEquivAlgOfEq k hker).trans (Ideal.quotientKerAlgEquivOfSurjective hs)⟩

/-- The quantum line: for a primitive root of unity `q` of order `n > 1` the Nichols algebra of the
one-dimensional space with the braiding `q` has dimension `n`. -/
theorem finrank_quantumLine {q : kˣ} {n : ℕ} (hq : IsPrimitiveRoot q n) (hn : 1 < n) :
    Module.finrank k (NicholsAlgebra fun _ _ : Unit => q) = n := by
  have hq₁ : (q : k) ≠ 1 := fun h => hn.ne' (hq.eq_orderOf.trans (by simpa using h))
  have hpow (m : ℕ) : ι k () ^ m ∈ nicholsIdeal (fun _ _ : Unit => q) ↔ n ≤ m := by
    have h (l : ℕ) : ∑ m ∈ Finset.range l, (q : k) ^ m = 0 ↔ n ∣ l := by
      rw [geom_sum_eq hq₁, div_eq_zero_iff, or_iff_left (sub_ne_zero.2 hq₁), sub_eq_zero,
        ← hq.pow_eq_one_iff_dvd, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    simp only [pow_mem_iff, h]
    exact ⟨fun ⟨l, hl, h⟩ => (Nat.le_of_dvd l.succ_pos h).trans hl,
      fun h => ⟨n - 1, by omega, by rw [Nat.sub_add_cancel hn.le]⟩⟩
  have hli : LinearIndependent k fun m : Fin n =>
      Ideal.Quotient.mkₐ k (nicholsIdeal fun _ _ : Unit => q) (ι k () ^ (m : ℕ)) := by
    refine linearIndependent_iff'.2 fun s c h m hm => ?_
    simp only [← map_smul, ← map_sum] at h
    have h₀ {w : List Unit} {l : Fin n} (hl : (l : ℕ) ≠ w.length) : algebraMapInv
        (wordDerivation (fun _ _ => q) w (c l • ι k () ^ (l : ℕ))) = 0 :=
      wordDerivation_eq_zero _ hl (Submodule.smul_mem _ _
        (Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self _)) _))
    refine ((smul_mem_iff _).1 fun w => ?_).resolve_right ((hpow m).not.2 m.2.not_ge)
    by_cases hw : (m : ℕ) = w.length
    · have h := (Ideal.Quotient.eq_zero_iff_mem.1 h : _ ∈ nicholsIdeal _) w
      simp only [map_sum] at h
      exact (Finset.sum_eq_single m (fun l _ hl => h₀ fun h => hl (Fin.ext (h.trans hw.symm)))
        fun h => (h hm).elim).symm.trans h
    · exact h₀ hw
  have hsp : ⊤ ≤ Submodule.span k (Set.range fun m : Fin n =>
      Ideal.Quotient.mkₐ k (nicholsIdeal fun _ _ : Unit => q) (ι k () ^ (m : ℕ))) := by
    rintro z -
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ z
    have h (m : ℕ) : Ideal.Quotient.mkₐ k (nicholsIdeal fun _ _ : Unit => q) (ι k () ^ m) ∈
        Submodule.span k (Set.range fun m : Fin n =>
          Ideal.Quotient.mkₐ k (nicholsIdeal fun _ _ : Unit => q) (ι k () ^ (m : ℕ))) := by
      by_cases hm : n ≤ m
      · rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 ((hpow m).2 hm)]
        exact zero_mem _
      · exact Submodule.subset_span ⟨⟨m, not_le.1 hm⟩, rfl⟩
    have ha : a ∈ Submodule.span k (Set.range fun m : ℕ => ι k () ^ m) := by
      induction a using word_induction with
      | one => exact Submodule.subset_span ⟨0, pow_zero _⟩
      | smul r a ha => exact Submodule.smul_mem _ r ha
      | add a b ha hb => exact add_mem ha hb
      | mul j a ha =>
        refine Submodule.span_induction (p := fun a _ => ι k j * a ∈ _) ?_ (by simp) ?_ ?_ ha
        · rintro _ ⟨m, rfl⟩
          exact Submodule.subset_span ⟨m + 1, pow_succ' _ _⟩
        · exact fun a b _ _ ha hb => mul_add (ι k j) a b ▸ add_mem ha hb
        · exact fun r a _ ha => mul_smul_comm r (ι k j) a ▸ Submodule.smul_mem _ r ha
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨m, rfl⟩ := ha; exact h m
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

/-- The quantum line over a finite field: the number of elements of the Nichols algebra. -/
theorem card_quantumLine [Finite k] {q : kˣ} {n : ℕ} (hq : IsPrimitiveRoot q n) (hn : 1 < n) :
    Nat.card (NicholsAlgebra fun _ _ : Unit => q) = Nat.card k ^ n := by
  have : Module.Finite k (NicholsAlgebra fun _ _ : Unit => q) :=
    Module.finite_of_finrank_pos (finrank_quantumLine hq hn ▸ hn.pos)
  rw [Module.natCard_eq_pow_finrank (K := k), finrank_quantumLine hq hn]

end Published3.NicholsAlgebraTests
