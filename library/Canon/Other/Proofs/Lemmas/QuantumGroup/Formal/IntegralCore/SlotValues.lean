import Canon.Other.Proofs.Lemmas.Algebra.Adic.Product
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Parity

/-!
# Integral slot values on the completed plain core

A table gives values at the rescaled monomials of the core subalgebra, as a twist form or a
quantum trace does. It is integral for a family `e` with factors `s` if on each `s J • e J` its
value is in the ring of the integral core and is `s J` times a quotient of Laurent polynomials in
`v`. For an element of the completed plain core of the family the products of integral tables over
all slots then take values in the Habiro ring in `v`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Proposition 7.1 and the proof of Proposition 8.28.

## Main definitions

* `Canon.FormalQuantumGroup.IsIntegralTable`: integral tables.

## Main results

* `Canon.FormalQuantumGroup.mem_filteredCompletion_of_slotValues`,
  `mem_range_seriesValue_of_slotValues`: all slots.
-/

open PowerSeries
open scoped LaurentPolynomial
open LaurentPolynomial (T)

noncomputable section

namespace Canon.FormalQuantumGroup

/-- The completion of `ℤ[v, v⁻¹]` along the `(q; q)ₖ` lies in the Habiro ring in `v`. -/
theorem mem_range_seriesValue_of_mem_filteredCompletion {z : PowerSeries ℂ}
    (hz : z ∈ filteredCompletion (X : PowerSeries ℂ) (rootPochhammer ℂ)
      parameterHom.range.toAddSubgroup) :
    z ∈ (HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)).range := by
  obtain ⟨f, g, rfl⟩ := exists_eq_habiroSeries_add_mul hz
  have h2 : parameterHom (T 2) = parameterHom (T 1) ^ 2 := by
    rw [← map_pow, LaurentPolynomial.T_pow]
    norm_num
  refine ⟨HabiroRing.expand 2 f + HabiroRing.q ℤ * HabiroRing.expand 2 g, ?_⟩
  rw [map_add, map_mul, HabiroRing.seriesValue_q,
    HabiroRing.seriesValue_expand _ (constantCoeff_parameterHom_T 2) h2,
    HabiroRing.seriesValue_expand _ (constantCoeff_parameterHom_T 2) h2, habiroSeries]

/-- Multiples of the `(q; q)ₖ` in a completed tensor power have a sum. -/
theorem exists_hasAdicSum_rootPochhammer_smul {I : Type*} {a : I → I → ℤ} {d : I → ℂˣ} {n : ℕ}
    (y : ℕ → RootPower a d n) :
    ∃ v, HasAdicSum (X : PowerSeries ℂ) (fun k ↦ rootPochhammer ℂ k • y k) v := by
  choose p hp using X_pow_dvd_rootPochhammer ℂ
  obtain ⟨v, hv⟩ := exists_hasAdicSum (fun k ↦ 2 * k)
    (fun N ↦ (Set.finite_Iio N).subset fun k (hk : 2 * k < N) ↦ show k < N by omega)
    fun k ↦ p k • y k
  exact ⟨v, by simpa only [smul_smul, ← hp] using hv⟩

/-- An element of the integral part is a combination of the scaled family with coefficients in
the ring whose multiples by the factors are Laurent polynomials in `v`. -/
theorem exists_sum_of_mem_integralPart {M ι : Type*} [AddCommGroup M] [Module (PowerSeries ℂ) M]
    {e : ι → M} {s : ι → PowerSeries ℂ} (he : LinearIndependent (PowerSeries ℂ) e) {x : M}
    (hx : x ∈ integralPart e s) :
    ∃ (S : Finset ι) (h : ι → PowerSeries ℂ), (∀ i, h i ∈ rootCyclotomicRing) ∧
      (∀ i, h i * s i ∈ parameterHom.range) ∧ x = ∑ i ∈ S, (h i * s i) • e i := by
  classical
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx.1
  obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx.2
  let F : ι →₀ PowerSeries ℂ := Finsupp.onFinset f.support
    (fun i ↦ (f i : PowerSeries ℂ) * s i) fun i hi ↦
    Finsupp.mem_support_iff.2 fun h0 ↦ hi (by simp [h0])
  let G : ι →₀ PowerSeries ℂ := g.mapRange Subtype.val rfl
  have hF : Finsupp.linearCombination (PowerSeries ℂ) e F = x := by
    rw [← hf, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset F Finsupp.support_onFinset_subset _ (by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [F, mul_smul, Subring.smul_def]
  have hG : Finsupp.linearCombination (PowerSeries ℂ) e G = x := by
    rw [← hg, Finsupp.linearCombination_apply, show G = g.mapRange Subtype.val rfl from rfl]
    refine (Finsupp.sum_mapRange_index fun i ↦ zero_smul (PowerSeries ℂ) (e i)).trans ?_
    rfl
  refine ⟨f.support, fun i ↦ f i, fun i ↦ (f i).2, fun i ↦ ?_, ?_⟩
  · have h := DFunLike.congr_fun (he (hF.trans hG.symm)) i
    simp only [F, G, Finsupp.onFinset_apply, Finsupp.mapRange_apply] at h
    exact h ▸ (g i).2
  · rw [← hF, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset F Finsupp.support_onFinset_subset _ (by simp)]
    rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w) {n : ℕ}

section Table

variable {ι : Type*} (e : ι → FormalQuantumGroup D.a d) (s : ι → PowerSeries ℂ)

/-- The table `f` of values at the rescaled monomials is integral for the scaled family: each
`s J • e J` is in the core subalgebra, its value is in the ring of the integral core, and a
non-zero multiple of the value is `s J` times a Laurent polynomial in `v`. -/
def IsIntegralTable (f : PBWIndex w → PowerSeries ℂ) : Prop :=
  ∀ J, ∃ (b : PBWIndex w → PowerSeries ℂ) (z : PowerSeries ℂ),
    IsAdicNull (X : PowerSeries ℂ) b ∧
    HasAdicSum (X : PowerSeries ℂ) (fun K ↦ b K • coreTensorBasis D d w h fun _ : Fin 1 ↦ K)
      (s J • rootLeg D.a d 0 (e J)) ∧
    HasAdicSum (X : PowerSeries ℂ) (fun K ↦ b K * f K) z ∧ z ∈ rootCyclotomicRing ∧
    ∃ a g : ℤ[T;T⁻¹], a ≠ 0 ∧ parameterHom a * z = s J * parameterHom g

variable {h e s}

/-- The expansion of a member of the plain core in the rescaled monomials. -/
theorem hasAdicSum_smul_braidedBasis {J : Fin n → ι} {b : Fin n → PBWIndex w → PowerSeries ℂ}
    (hb : ∀ i, IsAdicNull (X : PowerSeries ℂ) (b i))
    (hsum : ∀ i, HasAdicSum (X : PowerSeries ℂ)
      (fun K ↦ b i K • coreTensorBasis D d w h fun _ : Fin 1 ↦ K)
      (s (J i) • rootLeg D.a d 0 (e (J i)))) :
    HasAdicSum (X : PowerSeries ℂ) (fun K ↦ (∏ i, b i (K i)) • coreTensorBasis D d w h K)
      ((∏ i, s (J i)) • braidedBasis e (0 : ι → I →₀ ℤ) J) := by
  have h' := hasAdicSum_multilinearMap (legTensor D.a d n) hb hsum
  rw [MultilinearMap.map_smul_univ] at h'
  rw [braidedBasis, show ((0 : ι → I →₀ ℤ) ∘ J) = 0 from rfl, transmutedTensor_zero]
  convert h' using 3 with K
  rw [legTensor_apply, h.coreTensorBasis_eq_prod]

variable {S : Finset (Fin n → ι)} {r : (Fin n → ι) → PowerSeries ℂ}
  {c : (Fin n → PBWIndex w) → PowerSeries ℂ}

/-- The values of integral tables in all slots on an element of the plain core are Laurent
polynomials in `v`. -/
theorem exists_slotValue_mem_range (hr : ∀ J, r J ∈ rootCyclotomicRing)
    (hrs : ∀ J, r J * ∏ i, s (J i) ∈ parameterHom.range) {f : Fin n → PBWIndex w → PowerSeries ℂ}
    (hf : ∀ i, IsIntegralTable h e s (f i)) :
    ∃ c : (Fin n → PBWIndex w) → PowerSeries ℂ, ∃ z ∈ parameterHom.range,
      IsAdicNull (X : PowerSeries ℂ) c ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K • coreTensorBasis D d w h K)
        (∑ J ∈ S, (r J * ∏ i, s (J i)) • braidedBasis e (0 : ι → I →₀ ℤ) J) ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K * ∏ i, f i (K i)) z := by
  choose b z hb hsum hz hzR a g ha hag using hf
  refine ⟨fun K ↦ ∑ J ∈ S, r J * ∏ i, b i (J i) (K i), ∑ J ∈ S, r J * ∏ i, z i (J i),
    sum_mem fun J _ ↦ ?_, ?_, ?_, ?_⟩
  · have hz' : r J * ∏ i, z i (J i) ∈ rootCyclotomicRing :=
      mul_mem (hr J) (prod_mem fun i _ ↦ hzR i (J i))
    obtain ⟨t, ht⟩ := hrs J
    refine mem_range_of_mul_mem_range (a := t * ∏ i, g i (J i)) (b := ∏ i, a i (J i)) hz'
      (Finset.prod_ne_zero_iff.2 fun i _ ↦ ha i (J i)) ?_
    rw [map_mul, ht, map_prod, map_prod]
    calc r J * (∏ i, z i (J i)) * ∏ i, parameterHom (a i (J i))
      _ = r J * ∏ i, parameterHom (a i (J i)) * z i (J i) := by
        rw [Finset.prod_mul_distrib]; ring
      _ = _ := by
        rw [Finset.prod_congr rfl fun i _ ↦ hag i (J i), Finset.prod_mul_distrib]; ring
  · exact isAdicNull_finset_sum S fun J _ ↦ by
      simpa [Pi.smul_def] using (isAdicNull_prod fun i ↦ hb i (J i)).smul (r J)
  · have h' := hasAdicSum_finset_sum S fun J _ ↦
      ((hasAdicSum_smul_braidedBasis (J := J) (fun i ↦ hb i (J i)) fun i ↦ hsum i (J i)).smul
        (r J))
    simpa [Pi.smul_def, smul_smul, Finset.sum_smul] using h'
  · have h' := hasAdicSum_finset_sum S fun J _ ↦
      ((hasAdicSum_multilinearMap (MultilinearMap.mkPiAlgebra (PowerSeries ℂ) (Fin n)
        (PowerSeries ℂ)) (fun i ↦ hb i (J i)) (v := fun i K ↦ f i K)
        (fun i ↦ by simpa only [smul_eq_mul] using hz i (J i))).smul (r J))
    simpa [Pi.smul_def, smul_eq_mul, Finset.sum_mul, mul_assoc] using h'

/-- The pairs of a value and a vector, multiplied over all slots but `i`, with the vector of
`i`. -/
def slotProduct {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (i : Fin n) :
    MultilinearMap R (fun _ : Fin n ↦ R × M) M :=
  MultilinearMap.mk' (fun p ↦ (∏ j ∈ Finset.univ.erase i, (p j).1) • (p i).2)
    (fun p j x y ↦ by
      rcases eq_or_ne j i with rfl | hj
      · have : ∀ z : R × M, ∏ l ∈ Finset.univ.erase j, (Function.update p j z l).1 =
            ∏ l ∈ Finset.univ.erase j, (p l).1 := fun z ↦ Finset.prod_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.1 hl).1]
        simp [this]
      · have : ∀ z : R × M, ∏ l ∈ Finset.univ.erase i, (Function.update p j z l).1 =
            z.1 * ∏ l ∈ (Finset.univ.erase i).erase j, (p l).1 := fun z ↦ by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩),
            Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun l hl ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.1 hl).1]
        simp [this, hj.symm, add_mul, add_smul])
    fun p j c x ↦ by
      rcases eq_or_ne j i with rfl | hj
      · have : ∀ z : R × M, ∏ l ∈ Finset.univ.erase j, (Function.update p j z l).1 =
            ∏ l ∈ Finset.univ.erase j, (p l).1 := fun z ↦ Finset.prod_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.1 hl).1]
        simp [this, smul_comm c]
      · have : ∀ z : R × M, ∏ l ∈ Finset.univ.erase i, (Function.update p j z l).1 =
            z.1 * ∏ l ∈ (Finset.univ.erase i).erase j, (p l).1 := fun z ↦ by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩),
            Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun l hl ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.1 hl).1]
        simp [this, hj.symm, mul_smul, mul_assoc]

/-- A family of pairs has as sum the pair of the sums. -/
theorem hasAdicSum_prodMk {κ R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {t : R} {f : κ → M} {g : κ → N} {x : M} {y : N}
    (hf : HasAdicSum t f x) (hg : HasAdicSum t g y) :
    HasAdicSum t (fun j ↦ (f j, g j)) (x, y) := by
  have := (hf.map (LinearMap.inl R M N)).add (hg.map (LinearMap.inr R M N))
  simpa [Pi.add_def] using this

/-- All integral tables but one leave on an element of the plain core an element of the plain
core in one leg. -/
theorem exists_slotElement_mem_braidedCore (hr : ∀ J, r J ∈ rootCyclotomicRing)
    (hrs : ∀ J, r J * ∏ i, s (J i) ∈ parameterHom.range)
    (hsR : ∀ J, s J ∈ rootCyclotomicRing)
    (he1 : LinearIndependent (PowerSeries ℂ)
      (braidedBasis e (0 : ι → I →₀ ℤ) : (Fin 1 → ι) → RootPower D.a d 1))
    (hcore : ∀ J, s J • rootLeg D.a d (0 : Fin 1) (e J) ∈ coreTensorPower D d w h 1) (i : Fin n)
    {f : Fin n → PBWIndex w → PowerSeries ℂ} (hf : ∀ j, j ≠ i → IsIntegralTable h e s (f j)) :
    ∃ c : (Fin n → PBWIndex w) → PowerSeries ℂ, ∃ y ∈ braidedCore e (0 : ι → I →₀ ℤ) s 1,
      IsAdicNull (X : PowerSeries ℂ) c ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K • coreTensorBasis D d w h K)
        (∑ J ∈ S, (r J * ∏ i, s (J i)) • braidedBasis e (0 : ι → I →₀ ℤ) J) ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ (c K * ∏ j ∈ Finset.univ.erase i, f j (K j)) •
        coreTensorBasis D d w h fun _ : Fin 1 ↦ K i) y := by
  classical
  have key : ∀ (j : Fin n) (L : ι), ∃ (b : PBWIndex w → PowerSeries ℂ) (z : PowerSeries ℂ),
      IsAdicNull (X : PowerSeries ℂ) b ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ b K • coreTensorBasis D d w h fun _ : Fin 1 ↦ K)
        (s L • rootLeg D.a d 0 (e L)) ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ b K * Function.update f i 0 j K) z ∧
      z ∈ rootCyclotomicRing ∧
      ∃ a g : ℤ[T;T⁻¹], a ≠ 0 ∧ parameterHom a * z = s L * parameterHom g := fun j L ↦ by
    rcases eq_or_ne j i with rfl | hj
    · obtain ⟨b, hb, hsum⟩ := hcore L
      set σ : PBWIndex w ≃ (Fin 1 → PBWIndex w) :=
        (Equiv.funUnique (Fin 1) (PBWIndex w)).symm
      refine ⟨b ∘ σ, 0, fun N ↦ (hb N).preimage σ.injective.injOn, hsum.comp_equiv σ, ?_,
        zero_mem _, 1, 0, one_ne_zero, by simp⟩
      simpa [Pi.zero_def] using HasAdicSum.zero (t := (X : PowerSeries ℂ)) (M := PowerSeries ℂ)
        (ι := PBWIndex w)
    · simpa only [Function.update_of_ne hj] using hf j hj L
  choose b z hb hsum hz hzR a g ha hag using key
  let q : (Fin n → ι) → PowerSeries ℂ := fun J ↦ r J * ∏ j ∈ Finset.univ.erase i, z j (J j)
  refine ⟨fun K ↦ ∑ J ∈ S, r J * ∏ j, b j (J j) (K j),
    ∑ J ∈ S, q J • s (J i) • rootLeg D.a d 0 (e (J i)), sum_mem fun J _ ↦ ?_, ?_, ?_, ?_⟩
  · have hq : q J ∈ rootCyclotomicRing := mul_mem (hr J) (prod_mem fun j _ ↦ hzR j (J j))
    have hbasis : braidedBasis e (0 : ι → I →₀ ℤ) (fun _ : Fin 1 ↦ J i) =
        rootLeg D.a d 0 (e (J i)) := by
      rw [braidedBasis, show ((0 : ι → I →₀ ℤ) ∘ fun _ : Fin 1 ↦ J i) = 0 from rfl,
        transmutedTensor_zero, legTensor_apply]
      simp [rootPlace_rootLeg]
    refine mem_integralPart_of_smul_mem he1 (fun L ↦ prod_mem fun l _ ↦ hsR (L l))
      (a := ∏ j ∈ Finset.univ.erase i, a j (J j))
      (Finset.prod_ne_zero_iff.2 fun j _ ↦ ha j (J j)) ?_ ?_
    · refine Submodule.smul_mem _ (⟨q J, hq⟩ : rootCyclotomicRing) ?_
      have := smul_mem_dilatation (braidedBasis e (0 : ι → I →₀ ℤ) (n := 1))
        (fun L ↦ ∏ l, s (L l)) fun _ ↦ J i
      simpa [hbasis] using this
    · obtain ⟨t, ht⟩ := hrs J
      rw [smul_smul, smul_smul, ← hbasis]
      refine Submodule.smul_mem _ (⟨_, t * ∏ j ∈ Finset.univ.erase i, g j (J j), ?_⟩ :
        ↥parameterHom.range) (Submodule.subset_span ⟨_, rfl⟩)
      rw [map_mul, ht, map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      calc r J * (s (J i) * ∏ j ∈ Finset.univ.erase i, s (J j)) *
            ∏ j ∈ Finset.univ.erase i, parameterHom (g j (J j))
        _ = r J * s (J i) * ∏ j ∈ Finset.univ.erase i, parameterHom (a j (J j)) * z j (J j) := by
          rw [Finset.prod_congr rfl fun j _ ↦ hag j (J j), Finset.prod_mul_distrib]
          ring
        _ = _ := by rw [Finset.prod_mul_distrib]; ring
  · exact isAdicNull_finset_sum S fun J _ ↦ by
      simpa [Pi.smul_def] using (isAdicNull_prod fun j ↦ hb j (J j)).smul (r J)
  · have h' := hasAdicSum_finset_sum S fun J _ ↦
      ((hasAdicSum_smul_braidedBasis (J := J) (fun j ↦ hb j (J j)) fun j ↦ hsum j (J j)).smul
        (r J))
    simpa [Pi.smul_def, smul_smul, Finset.sum_smul] using h'
  · have h' := hasAdicSum_finset_sum S fun J _ ↦
      ((hasAdicSum_multilinearMap (slotProduct i) (fun j ↦ hb j (J j))
        (v := fun j K ↦ ((Function.update f i 0 j K, coreTensorBasis D d w h fun _ : Fin 1 ↦ K) :
          PowerSeries ℂ × RootPower D.a d 1))
        (fun j ↦ by simpa using hasAdicSum_prodMk (hz j (J j)) (hsum j (J j)))).smul (r J))
    convert h' using 1
    · funext K
      simp only [Pi.smul_apply, slotProduct, MultilinearMap.mk'_apply, smul_smul,
        Finset.sum_mul, Finset.sum_smul, mul_assoc]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      congr 3
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
    · simp [slotProduct, q, mul_smul]

end Table

variable {ι : Type*} {e : ι → FormalQuantumGroup D.a d} {s : ι → PowerSeries ℂ}
  {c : (Fin n → PBWIndex w) → PowerSeries ℂ} {x : RootPower D.a d n}

include h in
/-- The values of integral tables in all slots on an element of the completed plain core are in
the completion of the Laurent polynomials in `v` along the `(q; q)ₖ`. -/
theorem mem_filteredCompletion_of_slotValues
    (he : LinearIndependent (PowerSeries ℂ)
      (braidedBasis e (0 : ι → I →₀ ℤ) : (Fin n → ι) → RootPower D.a d n))
    {f : Fin n → PBWIndex w → PowerSeries ℂ} (hf : ∀ i, IsIntegralTable h e s (f i))
    (hx : x ∈ braidedCompletion e (0 : ι → I →₀ ℤ) s n)
    (hsum : HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K • coreTensorBasis D d w h K) x)
    {z : PowerSeries ℂ} (hz : HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K * ∏ i, f i (K i)) z) :
    z ∈ filteredCompletion (X : PowerSeries ℂ) (rootPochhammer ℂ)
      parameterHom.range.toAddSubgroup := by
  obtain ⟨u, hu, hux⟩ := hx
  have key : ∀ k, ∃ c : (Fin n → PBWIndex w) → PowerSeries ℂ, ∃ z ∈ parameterHom.range,
      IsAdicNull (X : PowerSeries ℂ) c ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K • coreTensorBasis D d w h K) (u k) ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K * ∏ i, f i (K i)) z := fun k ↦ by
    obtain ⟨S, r, hr, hrs, hxS⟩ := exists_sum_of_mem_integralPart he (hu k)
    rw [hxS]
    exact exists_slotValue_mem_range hr hrs hf
  choose c' z' hz'R hnull hc' hz' using key
  have hnull' := isAdicNull_rootPochhammer ℂ
  obtain ⟨v, hv⟩ := exists_hasAdicSum_series hnull' z'
  have hcc : c = combinedCoefficient hnull' c' := coreTensorBasis_coeff_unique h.isTopologicalBasis
    hsum (hasAdicSum_combinedCoefficient hnull' hc' hux)
  have hzv : z = v := by
    rw [hcc] at hz
    exact hz.unique series_eq_zero <| hasAdicSum_combinedCoefficient (M := PowerSeries ℂ) hnull'
      (e := c') (g := z') (b := fun K ↦ ∏ i, f i (K i)) hz' hv
  exact hzv ▸ ⟨z', hz'R, hv⟩

include h in
/-- The values of integral tables in all slots on an element of the completed plain core are in
the Habiro ring in `v`. -/
theorem mem_range_seriesValue_of_slotValues
    (he : LinearIndependent (PowerSeries ℂ)
      (braidedBasis e (0 : ι → I →₀ ℤ) : (Fin n → ι) → RootPower D.a d n))
    {f : Fin n → PBWIndex w → PowerSeries ℂ} (hf : ∀ i, IsIntegralTable h e s (f i))
    (hx : x ∈ braidedCompletion e (0 : ι → I →₀ ℤ) s n)
    (hsum : HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K • coreTensorBasis D d w h K) x)
    {z : PowerSeries ℂ} (hz : HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K * ∏ i, f i (K i)) z) :
    z ∈ (HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)).range :=
  mem_range_seriesValue_of_mem_filteredCompletion
    (mem_filteredCompletion_of_slotValues h he hf hx hsum hz)

end Canon.FormalQuantumGroup

end
