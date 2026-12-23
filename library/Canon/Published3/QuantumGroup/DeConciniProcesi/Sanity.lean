/-
Tests of the De Concini-Procesi integral form, of its positive part and of its even negative part.
-/
import Canon.Lemmas.Links3.QuantumGroup.DeConciniProcesiLusztig
import Canon.Lemmas.Links3.QuantumGroup.QPochhammerFactorial
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.Lemmas.RootSystem.LongestRotation
import Canon.Published3.QuantumGroup.DeConciniProcesi
import Canon.Published3.QuantumGroup.RationalSubalgebra.Sanity
import Canon.QuantumGroup.PBW.Sanity

/-!
# Tests of the integral form of De Concini and Procesi

* The form as the source has it: it is the smallest subalgebra of Lusztig's integral form that
  contains the generators and that the braid group preserves.
* Generators: a multiple `c E_i` or `c F_i` lies in the form if and only if `c` is a multiple of
  `1 - q_i` by a Laurent polynomial in `v`; the scalars in the form are the Laurent polynomials.
* Bases: along a longest reduced word the products `(q; q)_m (q; q)_n F^(m) K_γ E^(n)` are a basis
  of the form, the elements `(q; q)_n E^(n)` one of the positive part, and the elements
  `(q; q)_n F^(n) K_n` one of the even negative part.
* Only longest words will do: in type `A₂` the elements `(q; q)_n E^(n)` of a word with one letter
  do not span the positive part.
* Non-examples: the `K_i` are not in the positive part, and the elements `(1 - q_i) F_i` are not in
  the even negative part.
-/

namespace Published3.DeConciniProcesiSanity

open PowerSeries DeConciniProcesi
open _root_.QuantumGroup

section Pochhammer

variable {I : Type} (k : Type) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- For a unit vector the factor is `1 - q_r`. -/
theorem pochhammer_single (w : List I) (r : Fin w.length) :
    pochhammer k C t w (Pi.single r 1) = 1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d (w.get r)) := by
  rw [pochhammer, Finset.prod_eq_single r]
  · simp [qPochhammerSelf]
  · intro s _ hs
    simp [qPochhammerSelf, Pi.single_eq_of_ne hs]
  · simp

/-- For one letter the multiple `(q; q)_n x^(n)` of a divided power is the `n`-th power of
`(1 - q_i) x`, up to a power of `v`. -/
theorem pochhammer_smul_dividedPowerB (i : I) (x : UhB k C t) (n : Fin 1 → ℕ) :
    pochhammer k C t [i] n • dividedPowerB (UhB.q k t ^ C.d i) x (n 0) =
      (UhB.q k t : k⟦X⟧) ^ (C.d i * (n 0).choose 2) •
        ((1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • x) ^ n 0 := by
  have h : pochhammer k C t [i] n =
      qPochhammerSelf (((UhB.q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) ^ 2) (n 0) := by
    refine (Fin.prod_univ_one _).trans (congrArg (fun y => qPochhammerSelf y (n 0)) ?_)
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
    rfl
  rw [h, qPochhammerSelf_sq, dividedPowerB, smul_smul, mul_assoc,
    Ring.mul_inverse_cancel _ (UhB.isUnit_qFactorial_q_pow k t _ _), mul_one, smul_pow, smul_smul]
  simp only [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]

end Pochhammer

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)

/-! ### The form -/

/-- **The source's definition**: the form is the smallest subalgebra of Lusztig's integral form that
contains the elements `(1 - q_i) E_i`, `(1 - q_i) F_i` and `K_i^{±1}` and that the braid
automorphisms map onto itself. -/
theorem isLeast_form : IsLeast {S : Subalgebra (UhB.integerRing k t) (UhB k C t) |
    S ≤ LusztigForm.form k C t ∧
      (∀ i, (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • UhB.E k C t i ∈ S ∧
        (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • UhB.F k C t i ∈ S ∧
        ∀ n : ℤ, ((UhB.K k C t i ^ n : (UhB k C t)ˣ) : UhB k C t) ∈ S) ∧
      ∀ i, UhB.braidAut k C t hC ht i '' S = S} (form k C t hC ht) := by
  constructor
  · refine ⟨form_le_lusztigForm hC ht, fun i => ⟨smul_E_mem_form hC ht i, smul_F_mem_form hC ht i,
      fun n => ?_⟩, fun i => Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
    · rw [← UhB.rootK_lattice_single]
      exact rootK_mem_form hC ht _
    · rintro ⟨x, hx, rfl⟩
      exact (braidAut_mem_form_iff hC ht i x).2 hx
    · obtain ⟨x, rfl⟩ := (UhB.braidAut k C t hC ht i).surjective x
      exact ⟨x, (braidAut_mem_form_iff hC ht i x).1 hx, rfl⟩
  · rintro S ⟨-, hS, hT⟩
    refine sInf_le ⟨fun i => ⟨(hS i).1, (hS i).2.1, ?_, ?_⟩, fun i x => ?_⟩
    · simpa using (hS i).2.2 1
    · simpa using (hS i).2.2 (-1)
    · constructor
      · intro h
        obtain ⟨y, hy, hyx⟩ := (hT i).ge h
        exact (UhB.braidAut k C t hC ht i).injective hyx ▸ hy
      · exact fun h => (hT i).le ⟨x, h, rfl⟩

/-- **Invariance** under the braid group. -/
theorem braidAut_mem_iff (i : I) (x : UhB k C t) :
    UhB.braidAut k C t hC ht i x ∈ form k C t hC ht ↔ x ∈ form k C t hC ht :=
  braidAut_mem_form_iff hC ht i x

/-- **The multiples of `E_i`** in the form are the multiples of `(1 - q_i) E_i` by Laurent
polynomials in `v`. -/
theorem smul_E_mem_form_iff (i : I) (c : k⟦X⟧) : c • UhB.E k C t i ∈ form k C t hC ht ↔
    ∃ a ∈ UhB.integerRing k t, c = a * (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨u, hu⟩ := hw.exists_isLongestWord_cons C i
  have h := smul_mem_form_iff hC ht hu 0 (Pi.single (0 : Fin (u.length + 1)) 1) 0 c
  have h0 : UhB.negDividedMonomial k C t (i :: u) 0 = 1 := prod_dividedPower_zero _ _
  have hE : UhB.posRootVector k C t (i :: u) (0 : Fin (u.length + 1)) = UhB.E k C t i :=
    rootVectorE_cons_zero _ _ _ _ _ _ i u
  rwa [pochhammer_zero, one_mul, pochhammer_single, (PBWSanity.uh_dividedMonomial_single k C t
    (i :: u) (0 : Fin (u.length + 1)) 1).1, dividedPower_one, hE, h0, UhB.rootK_lattice_zero,
    Units.val_one, one_mul, one_mul] at h

/-- **The multiples of `F_i`** in the form are the multiples of `(1 - q_i) F_i` by Laurent
polynomials in `v`. -/
theorem smul_F_mem_form_iff (i : I) (c : k⟦X⟧) : c • UhB.F k C t i ∈ form k C t hC ht ↔
    ∃ a ∈ UhB.integerRing k t, c = a * (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨u, hu⟩ := hw.exists_isLongestWord_cons C i
  have h := smul_mem_form_iff hC ht hu (Pi.single (0 : Fin (u.length + 1)) 1) 0 0 c
  have h0 : UhB.posDividedMonomial k C t (i :: u) 0 = 1 := prod_dividedPower_zero _ _
  have hF : UhB.negRootVector k C t (i :: u) (0 : Fin (u.length + 1)) = UhB.F k C t i :=
    rootVectorF_cons_zero _ _ _ _ _ _ i u
  rwa [pochhammer_zero, mul_one, pochhammer_single, (PBWSanity.uh_dividedMonomial_single k C t
    (i :: u) (0 : Fin (u.length + 1)) 1).2, dividedPower_one, hF, h0, UhB.rootK_lattice_zero,
    Units.val_one, mul_one, mul_one] at h

/-- **The scalars** in the form are the Laurent polynomials in `v` with integral coefficients. -/
theorem algebraMap_mem_form_iff (c : k⟦X⟧) :
    algebraMap k⟦X⟧ (UhB k C t) c ∈ form k C t hC ht ↔ c ∈ UhB.integerRing k t := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have h := smul_mem_form_iff hC ht hw 0 0 0 c
  have h0 : UhB.posDividedMonomial k C t w 0 = 1 := prod_dividedPower_zero _ _
  have h1 : UhB.negDividedMonomial k C t w 0 = 1 := prod_dividedPower_zero _ _
  rw [h0, h1, UhB.rootK_lattice_zero, Units.val_one, mul_one, mul_one, pochhammer_zero, mul_one,
    ← Algebra.algebraMap_eq_smul_one] at h
  simpa using h

/-- **The PBW basis**: along a longest word the products `(q; q)_m (q; q)_n F^(m) K_γ E^(n)` are a
basis of the form over the ring of Laurent polynomials in `v`. -/
theorem basis_form {w : List I} (hw : C.IsLongestWord w) :
    LinearIndependent (UhB.integerRing k t)
        (fun p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) =>
          (pochhammer k C t w p.1 * pochhammer k C t w p.2.2) •
            (UhB.negDividedMonomial k C t w p.1 * (UhB.rootK k C t p.2.1 : UhB k C t) *
              UhB.posDividedMonomial k C t w p.2.2)) ∧
      Submodule.span (UhB.integerRing k t)
        (Set.range fun p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) =>
          (pochhammer k C t w p.1 * pochhammer k C t w p.2.2) •
            (UhB.negDividedMonomial k C t w p.1 * (UhB.rootK k C t p.2.1 : UhB k C t) *
              UhB.posDividedMonomial k C t w p.2.2)) =
        Subalgebra.toSubmodule (form k C t hC ht) := by
  refine ⟨linearIndependent_iff'.2 fun s g hg p hp => Subtype.ext ?_, (form_eq_span hC ht hw).symm⟩
  have h := linearIndependent_iff'.1 (linearIndependent_mul_rootK_mul hC ht hw) s
    (fun p => (g p : k⟦X⟧) * (pochhammer k C t w p.1 * pochhammer k C t w p.2.2))
    (by simpa [mul_smul, Subring.smul_def] using hg) p hp
  exact (mul_eq_zero.1 h).resolve_right
    (mul_ne_zero (pochhammer_ne_zero ht w _) (pochhammer_ne_zero ht w _))

/-! ### The positive part and the even negative part -/

/-- **The basis of the positive part**: along a longest word the elements `(q; q)_n E^(n)` are a
basis over the ring of Laurent polynomials in `v`. -/
theorem basis_positivePart {w : List I} (hw : C.IsLongestWord w) :
    LinearIndependent (UhB.integerRing k t)
        (fun n => pochhammer k C t w n • UhB.posDividedMonomial k C t w n) ∧
      Submodule.span (UhB.integerRing k t)
        (Set.range fun n => pochhammer k C t w n • UhB.posDividedMonomial k C t w n) =
        Subalgebra.toSubmodule (positivePart k C t hC ht) := by
  refine ⟨?_, (positivePart_eq_span hC ht hw).symm⟩
  have h := (basis_form hC ht hw).1.comp (fun n : Fin w.length → ℕ => (0, 0, n)) fun m n h => by
    simpa using h
  have h0 : UhB.negDividedMonomial k C t w 0 = 1 := prod_dividedPower_zero _ _
  simpa only [Function.comp_def, h0, pochhammer_zero, UhB.rootK_lattice_zero, Units.val_one,
    one_mul] using h

/-- **The basis of the even negative part**: along a longest word the elements `(q; q)_n F^(n) K_n`
are a basis over the ring of Laurent polynomials in `v`. -/
theorem basis_evenNegativePart {w : List I} (hw : C.IsLongestWord w) :
    LinearIndependent (UhB.integerRing k t) (fun n => pochhammer k C t w n •
        (UhB.negDividedMonomial k C t w n *
          (UhB.rootK k C t (∑ r, n r • C.wordRoot w r) : UhB k C t))) ∧
      Submodule.span (UhB.integerRing k t) (Set.range fun n => pochhammer k C t w n •
        (UhB.negDividedMonomial k C t w n *
          (UhB.rootK k C t (∑ r, n r • C.wordRoot w r) : UhB k C t))) =
        Subalgebra.toSubmodule (evenNegativePart k C t hC ht) := by
  refine ⟨?_, (evenNegativePart_eq_span hC ht hw).symm⟩
  have h := (basis_form hC ht hw).1.comp
    (fun n : Fin w.length → ℕ => (n, ∑ r, n r • C.wordRoot w r, 0)) fun m n h => by
      simpa using congrArg Prod.fst h
  have h0 : UhB.posDividedMonomial k C t w 0 = 1 := prod_dividedPower_zero _ _
  simpa only [Function.comp_def, h0, pochhammer_zero, mul_one] using h

/-- **Generators**: the elements `(1 - q_i) E_i` are in the positive part, and the
`(1 - q_i) F_i K_i` in the even negative part. -/
theorem generator_mem (i : I) : (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • UhB.E k C t i ∈
      positivePart k C t hC ht ∧
    (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • (UhB.F k C t i * (UhB.K k C t i : UhB k C t)) ∈
      evenNegativePart k C t hC ht := by
  have h : 1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i) ∈ UhB.integerRing k t :=
    sub_mem (one_mem _) (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) _)
  refine ⟨⟨smul_E_mem_form hC ht i, Subalgebra.smul_mem _
    (RationalSubalgebraSanity.subset_rationalSubalgebra _ (Set.mem_range_self i))
    (⟨_, h⟩ : UhB.integerRing k t)⟩, ⟨?_, Subalgebra.smul_mem _
    (RationalSubalgebraSanity.subset_rationalSubalgebra _ (Set.mem_range_self i))
    (⟨_, h⟩ : UhB.integerRing k t)⟩⟩
  have hK := rootK_mem_form hC ht (Finsupp.single i 1)
  rw [UhB.rootK_lattice_single, zpow_one] at hK
  rw [← smul_mul_assoc]
  exact mul_mem (smul_F_mem_form hC ht i) hK

omit [Fintype I] [DecidableEq I] in
/-- For a unit vector `n` the sum `∑ n_r γ_r` is one of the roots of the word. -/
theorem sum_single_smul_wordRoot (w : List I) (r : Fin w.length) :
    ∑ s, (Pi.single r 1 : Fin w.length → ℕ) s • C.wordRoot w s = C.wordRoot w r := by
  rw [Finset.sum_eq_single r, Pi.single_eq_same, one_smul]
  · exact fun s _ hs => by rw [Pi.single_eq_of_ne hs, zero_smul]
  · simp

/-- The multiples `(1 - q_r) E_r` of the root vectors of a longest word are in the positive part,
and the elements `(1 - q_r) F_r K_r` in the even negative part. -/
theorem smul_rootVector_mem {w : List I} (hw : C.IsLongestWord w) (r : Fin w.length) :
    (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d (w.get r))) • UhB.posRootVector k C t w r ∈
        positivePart k C t hC ht ∧
      (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d (w.get r))) •
          (UhB.negRootVector k C t w r * UhB.rootK k C t (C.wordRoot w r)) ∈
        evenNegativePart k C t hC ht := by
  have h1 : pochhammer k C t w (Pi.single r 1) •
      UhB.posDividedMonomial k C t w (Pi.single r 1) ∈ positivePart k C t hC ht :=
    (positivePart_eq_span hC ht hw).ge (Submodule.subset_span ⟨Pi.single r 1, rfl⟩)
  have h2 : pochhammer k C t w (Pi.single r 1) • (UhB.negDividedMonomial k C t w (Pi.single r 1) *
      (UhB.rootK k C t (∑ s, (Pi.single r 1 : Fin w.length → ℕ) s • C.wordRoot w s) : UhB k C t)) ∈
        evenNegativePart k C t hC ht :=
    (evenNegativePart_eq_span hC ht hw).ge (Submodule.subset_span ⟨Pi.single r 1, rfl⟩)
  rw [pochhammer_single, (PBWSanity.uh_dividedMonomial_single k C t w r 1).1,
    dividedPower_one] at h1
  rw [pochhammer_single, (PBWSanity.uh_dividedMonomial_single k C t w r 1).2,
    dividedPower_one, sum_single_smul_wordRoot] at h2
  exact ⟨h1, h2⟩

/-- **Not the whole form**: the elements `K_i` are in the form, but not in the positive part. -/
theorem K_notMem_positivePart (i : I) :
    (UhB.K k C t i : UhB k C t) ∉ positivePart k C t hC ht := fun h => by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have h0 : UhB.negDividedMonomial k C t w 0 = 1 := prod_dividedPower_zero _ _
  have h1 : UhB.posDividedMonomial k C t w 0 = 1 := prod_dividedPower_zero _ _
  obtain ⟨n, hn⟩ := mem_range_of_smul_mem_span hC ht hw (fun n => (0, 0, n))
    (fun n => pochhammer k C t w n) (p := (0, Finsupp.single i 1, 0)) one_ne_zero (by
      simpa only [h0, h1, UhB.rootK_lattice_single, zpow_one, UhB.rootK_lattice_zero, Units.val_one,
        one_mul, mul_one, one_smul] using (positivePart_eq_span hC ht hw).le h)
  simpa using congrArg (fun p => p.2.1 i) hn

/-- **Even elements only**: the elements `(1 - q_i) F_i` are in the form, but not in the even
negative part. -/
theorem smul_F_notMem_evenNegativePart (i : I) :
    (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • UhB.F k C t i ∉ evenNegativePart k C t hC ht := by
  intro h
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨u, hu⟩ := hw.exists_isLongestWord_cons C i
  have h0 : UhB.posDividedMonomial k C t (i :: u) 0 = 1 := prod_dividedPower_zero _ _
  have hF : UhB.negDividedMonomial k C t (i :: u) (Pi.single (0 : Fin (u.length + 1)) 1) =
      UhB.F k C t i := by
    rw [(PBWSanity.uh_dividedMonomial_single k C t (i :: u) (0 : Fin (u.length + 1)) 1).2,
      dividedPower_one]
    exact rootVectorF_cons_zero _ _ _ _ _ _ i u
  have hc : 1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i) ≠ 0 := fun h => pochhammer_ne_zero ht (i :: u)
    (Pi.single (0 : Fin (u.length + 1)) 1) ((pochhammer_single k C t (i :: u) _).trans h)
  obtain ⟨m, hm⟩ := mem_range_of_smul_mem_span hC ht hu
    (fun m => (m, ∑ r, m r • C.wordRoot (i :: u) r, 0)) (fun m => pochhammer k C t (i :: u) m)
    (p := (Pi.single (0 : Fin (u.length + 1)) 1, 0, 0)) hc (by
      simpa only [h0, hF, UhB.rootK_lattice_zero, Units.val_one, mul_one] using
        (evenNegativePart_eq_span hC ht hu).le h)
  have h1 : m = Pi.single (0 : Fin (u.length + 1)) 1 := congrArg Prod.fst hm
  have h2 : ∑ r, m r • C.wordRoot (i :: u) r = 0 := congrArg (fun p => p.2.1) hm
  rw [h1, sum_single_smul_wordRoot] at h2
  exact C.wordRoot_ne_zero _ _ h2

/-- **Only longest words will do**: in type `A₂` the elements `(q; q)_n E^(n)` of the word `[0]` do
not span the positive part, which contains `(1 - q) E_1`. -/
theorem span_singleton_ne_positivePart (hC : (CartanDatum.typeA 2).IsFiniteType) :
    Submodule.span (UhB.integerRing k t) (Set.range fun n =>
        pochhammer k (CartanDatum.typeA 2) t [0] n •
          UhB.posDividedMonomial k (CartanDatum.typeA 2) t [0] n) ≠
      Subalgebra.toSubmodule (positivePart k (CartanDatum.typeA 2) t hC ht) := by
  intro h
  have key : ∀ x ∈ Submodule.span (UhB.integerRing k t) (Set.range fun n =>
      pochhammer k (CartanDatum.typeA 2) t [0] n •
        UhB.posDividedMonomial k (CartanDatum.typeA 2) t [0] n),
      UhB.vectorRepA2 k t x 1 2 = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      have h1 : UhB.posDividedMonomial k (CartanDatum.typeA 2) t [0] n = dividedPowerB _ _ (n 0) :=
        pbwDividedE_singleton _ _ _ _ _ _ 0 n
      rw [map_smul, h1, dividedPowerB, map_smul, map_pow, UhB.vectorRepA2_E_zero, Matrix.smul_apply,
        Matrix.smul_apply]
      cases n 0 with
      | zero => simp
      | succ m => simp [pow_succ', Matrix.mul_apply, Matrix.single]
    | zero => rw [map_zero, Matrix.zero_apply]
    | add x y _ _ hx hy => rw [map_add, Matrix.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [Subring.smul_def, map_smul, Matrix.smul_apply, hx, smul_zero]
  have h1 := key _ (h.ge (generator_mem hC ht 1).1)
  rw [map_smul, UhB.vectorRepA2_E_one] at h1
  exact pochhammer_ne_zero ht [1] (Pi.single (0 : Fin 1) 1)
    ((pochhammer_single k (CartanDatum.typeA 2) t [1] 0).trans (by simpa using h1))

end Published3.DeConciniProcesiSanity
