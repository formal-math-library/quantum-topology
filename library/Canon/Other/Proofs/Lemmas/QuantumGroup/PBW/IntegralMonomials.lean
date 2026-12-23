import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.IntegralTransport
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.KernelTransport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Expansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.TriangularBasis

/-!
# The PBW monomials in the integral form of `f`

For any datum of finite type the monomials in the divided root vectors of a reduced word, read in
`f` by `barEmbedding`, are integral, and an integral combination of them has coefficients in
`ℤ[q, q⁻¹]`; for a word of the longest element they form a basis of the integral form.

## Main statements

* `Canon.NegativeHalf.exists_integral_pbwMonomials`: integrality and coefficients.
* `Canon.NegativeHalf.exists_integral_pbwBasis`: the same with spanning, for a longest word.
-/

noncomputable section

open Finsupp (linearCombination)

namespace Canon.NegativeHalf

open QuantumGroup

variable {I : Type*} {D : CartanDatum I}

/-- The divided powers of `θ_i` go to those of `E_i`. -/
lemma barEmbedding_dividedPower (i : I) (t : ℕ) : barEmbedding D (dividedPower i t) =
    (qFactorial (qVar ^ D.d i) t)⁻¹ • E i ^ t := by
  rw [barEmbedding_apply, bar_dividedPower, dividedPower, map_smul, map_pow, lift_theta]

/-- `barEmbedding` reaches all of `U⁺`. -/
lemma exists_barEmbedding_eq {u : QuantumGroup D.rootLattice qVar}
    (hu : u ∈ positivePart D.rootLattice qVar) : ∃ x, barEmbedding D x = u := by
  induction hu using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨l, rfl⟩ := hy; exact ⟨theta l, barEmbedding_theta l⟩
  | algebraMap c =>
    exact ⟨algebraMap _ _ (barQ c), by rw [barEmbedding_algebraMap, barQ_barQ]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ x y⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x * y, map_mul _ x y⟩

/-- `barEmbedding` lands in `U⁺`. -/
lemma barEmbedding_mem_positivePart (x : NegativeHalf D) :
    barEmbedding D x ∈ positivePart D.rootLattice qVar := by
  induction x using induction with
  | algebraMap c => rw [barEmbedding_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | theta i => rw [barEmbedding_theta]; exact Algebra.subset_adjoin ⟨i, rfl⟩
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- The PBW monomial of `i w` is `T_i` of that of `w` times a divided power of `E_i`. -/
lemma pbwDividedE_cons (i : I) (w : List I) (n : Fin (i :: w).length → ℕ) :
    pbwDividedE D.rootLattice qVar (i :: w) n =
      braidEquiv D qVar_pow_ne_one i (pbwDividedE D.rootLattice qVar w (Fin.tail n)) *
        ((qFactorial (qVar ^ D.d i) (n 0))⁻¹ • E i ^ n 0) := by
  have h : ∀ r : Fin w.length, rootVectorE D.rootLattice qVar (i :: w) r.succ =
      braidEquiv D qVar_pow_ne_one i (rootVectorE D.rootLattice qVar w r) :=
    rootVectorE_cons_succ qVar_pow_ne_one i w
  simp only [pbwDividedE, map_list_prod, List.map_reverse, List.map_ofFn]
  rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
  simp [Function.comp_def, Fin.tail, h, rootVectorE_cons_zero]

/-- The PBW monomials of a reduced word lie in `U⁺`. -/
lemma pbwDividedE_mem_positivePart (hfin : D.IsFiniteType) {w : List I}
    (hw : D.IsReducedWord w) (n : Fin w.length → ℕ) :
    pbwDividedE D.rootLattice qVar w n ∈ positivePart D.rootLattice qVar := by
  obtain ⟨B⟩ := nonempty_wordBasis (k := RatFunc ℚ) qVar_pow_ne_one hfin hw
  obtain ⟨c, -, hc⟩ := exists_pbwDividedE_eq_smul (R := D.rootLattice) qVar_pow_ne_one B n
  rw [hc, ← Subalgebra.mem_toSubmodule, ← range_posImage]
  exact Submodule.smul_mem _ _ ⟨_, rfl⟩

/-- The monomials of a reduced word: integral, and with
integral coefficients in every integral combination. -/
theorem exists_integral_pbwMonomials (hfin : D.IsFiniteType) : ∀ {w : List I}, D.IsReducedWord w →
    ∃ P : (Fin w.length → ℕ) → NegativeHalf D,
      (∀ n, barEmbedding D (P n) = pbwDividedE D.rootLattice qVar w n) ∧
      (∀ n, P n ∈ integralForm D) ∧
      ∀ c : (Fin w.length → ℕ) →₀ RatFunc ℚ,
        linearCombination (RatFunc ℚ) P c ∈ integralForm D → ∀ n, c n ∈ integralLaurent := by
  classical
  intro w
  induction w with
  | nil =>
    intro _
    have : Unique (Fin ([] : List I).length → ℕ) :=
      ⟨⟨fun r => r.elim0⟩, fun f => funext fun r => r.elim0⟩
    refine ⟨fun _ => 1, fun n => by simp [pbwDividedE], fun n => one_mem _, fun c hc n => ?_⟩
    rw [Finsupp.linearCombination_unique] at hc
    have h := augmentation_mem_integralLaurent hc
    rw [map_smul, map_one, smul_eq_mul, mul_one] at h
    convert h using 2
    exact Subsingleton.elim _ _
  | cons i w ih =>
    intro hw
    obtain ⟨Q, hQ, hQint, hQcoef⟩ := ih hw.of_cons
    have hy : ∀ m, ∃ y, IsBraidImage D i (Q m) y := by
      intro m
      have := pbwDividedE_mem_positivePart hfin hw (Fin.cons 0 m)
      rw [pbwDividedE_cons, Fin.tail_cons, Fin.cons_zero] at this
      obtain ⟨y, hy⟩ := exists_barEmbedding_eq
        (u := braidEquiv D qVar_pow_ne_one i (pbwDividedE D.rootLattice qVar w m))
        (by simpa [qFactorial_zero] using this)
      exact ⟨y, by rw [IsBraidImage, hQ, hy]⟩
    choose y hy using hy
    have hkill : ∀ m, skewDerivation i (rev D (y m)) = 0 := fun m => by
      obtain ⟨y', hy', h'⟩ := exists_isBraidImage_of_skewDerivation_eq_zero
        (hy m).skewDerivation_eq_zero
      exact (hy m).unique hy' ▸ h'
    have hyint : ∀ m, y m ∈ integralForm D := fun m => (hy m).mem_integralForm_iff.2 (hQint m)
    let P : (Fin (i :: w).length → ℕ) → NegativeHalf D :=
      fun n => y (Fin.tail n) * dividedPower i (n 0)
    refine ⟨P, fun n => ?_, fun n => mul_mem (hyint _) (dividedPower_mem_integralForm i _),
      fun c hc n => ?_⟩
    · rw [pbwDividedE_cons, map_mul, ← hy, hQ, barEmbedding_dividedPower]
    · have hinj : Function.Injective (Fin.cons (α := fun _ => ℕ) (n 0) : (Fin w.length → ℕ) → _) :=
        fun a b h => by simpa using congrArg Fin.tail h
      set ca := c.comapDomain (Fin.cons (α := fun _ => ℕ) (n 0)) hinj.injOn with hca
      have hker : kerComponent D i (n 0) (rev D (linearCombination (RatFunc ℚ) P c)) =
          rev D (linearCombination (RatFunc ℚ) y ca) := by
        rw [hca]
        clear hca ca hc
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg =>
          rw [Finsupp.comapDomain_add_of_injective hinj]
          simp only [map_add, hf, hg]
        | single m s =>
          simp only [Finsupp.linearCombination_single, map_smul, P, rev_mul, rev_dividedPower,
            kerComponent_dividedPower_mul (hkill _)]
          rcases eq_or_ne (m 0) (n 0) with h0 | h0
          · obtain ⟨m', rfl⟩ : ∃ m', m = Fin.cons (n 0) m' :=
              ⟨Fin.tail m, by rw [← h0, Fin.cons_self_tail]⟩
            rw [if_pos h0, Finsupp.comapDomain_single, Finsupp.linearCombination_single,
              Fin.tail_cons, map_smul]
          · rw [if_neg h0, smul_zero]
            have : Finsupp.comapDomain (Fin.cons (α := fun _ => ℕ) (n 0)) (Finsupp.single m s)
                hinj.injOn = 0 := Finsupp.ext fun m' => by
              rw [Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
              exact Finsupp.single_eq_of_ne fun e => h0 (by rw [← e, Fin.cons_zero])
            rw [this]
            simp
      have hY : linearCombination (RatFunc ℚ) y ca ∈ integralForm D := by
        rw [← rev_rev (linearCombination (RatFunc ℚ) y ca), ← hker]
        exact rev_mem_integralForm (kerComponent_mem_integralForm (rev_mem_integralForm hc) (n 0))
      have himg : IsBraidImage D i (linearCombination (RatFunc ℚ) Q ca)
          (linearCombination (RatFunc ℚ) y ca) := by
        clear hY hker hca
        induction ca using Finsupp.induction_linear with
        | zero => simpa using IsBraidImage.zero (D := D) (i := i)
        | add f g hf hg => simpa using hf.add hg
        | single m s => simpa using (hy m).smul s
      have := hQcoef ca (himg.mem_integralForm_iff.1 hY) (Fin.tail n)
      rwa [hca, Finsupp.comapDomain_apply, Fin.cons_self_tail] at this

/-- For a word of the longest element the monomials span `f`, and the integral form over
`ℤ[q, q⁻¹]`. -/
theorem exists_integral_pbwBasis (hfin : D.IsFiniteType) {w : List I} (hw : D.IsLongestWord w) :
    ∃ P : (Fin w.length → ℕ) → NegativeHalf D,
      (∀ n, barEmbedding D (P n) = pbwDividedE D.rootLattice qVar w n) ∧
      (∀ n, P n ∈ integralForm D) ∧
      ∀ x ∈ integralForm D, ∃ c : (Fin w.length → ℕ) →₀ RatFunc ℚ,
        (∀ n, c n ∈ integralLaurent) ∧ linearCombination (RatFunc ℚ) P c = x := by
  obtain ⟨P, hP, hint, hcoef⟩ := exists_integral_pbwMonomials hfin hw.1
  refine ⟨P, hP, hint, fun x hx => ?_⟩
  suffices x ∈ Submodule.span (RatFunc ℚ) (Set.range P) by
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp.1 this)
    exact ⟨c, hcoef c hx, rfl⟩
  have hmem := barEmbedding_mem_positivePart x
  rw [← Subalgebra.mem_toSubmodule,
    ← (pbwDividedE_basis (R := D.rootLattice) qVar_pow_ne_one hfin hw).2] at hmem
  suffices ∀ u ∈ Submodule.span (RatFunc ℚ) (Set.range (pbwDividedE D.rootLattice qVar w)),
      ∃ v ∈ Submodule.span (RatFunc ℚ) (Set.range P), barEmbedding D v = u by
    obtain ⟨v, hv, e⟩ := this _ hmem
    exact barEmbedding_injective e ▸ hv
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨n, rfl⟩ := hu
    exact ⟨P n, Submodule.subset_span ⟨n, rfl⟩, hP n⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact ⟨u + v, add_mem hu hv, map_add _ u v⟩
  | smul r a _ ha =>
    obtain ⟨u, hu, rfl⟩ := ha
    exact ⟨barQ r • u, Submodule.smul_mem _ _ hu, by rw [barEmbedding_smul, barQ_barQ]⟩

end Canon.NegativeHalf

end
