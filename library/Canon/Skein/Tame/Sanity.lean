import Canon.Skein.Tame
import Canon.Lemmas.Tame.CyclicSum
import Canon.Lemmas.Tame.Laurent
import Canon.Lemmas.Tame.Structure
import Canon.Lemmas.Tame.Torsion
import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Tests for tame modules over `ℚ[A, A⁻¹]`

* every finitely generated module is tame, and so is every free module of any rank;
* tameness is the conjunction of a splitting into cyclic submodules with the vanishing, for
  one odd `N`, of the torsion by the cyclotomic polynomial `φ_{2N}`;
* a module is tame exactly when, for some odd `N`, it is a direct sum of copies of `ℚ[A, A⁻¹]`
  and of cyclic modules `ℚ[A, A⁻¹] ⧸ (q ^ s)` with `q` irreducible and prime to `φ_{2N}`; in
  particular no power of `φ_{2N}` gives a submodule `ℚ[A, A⁻¹] ⧸ (φ_{2N} ^ s)`, and the
  specialisation at a primitive `2N`-th root of unity has the dimension of the generic fibre
  `ℚ(A) ⊗ S`;
* the sum of all `ℚ[A, A⁻¹] ⧸ (φ_{2N})`, `N` odd, splits into cyclic modules but is not tame,
  and the same holds with `φ_{2N}²` in place of `φ_{2N}`;
* the sum of all `ℚ[A, A⁻¹] ⧸ (φ_{2n})`, `n ≥ 2`, is tame although it is not finitely
  generated and has torsion of every even order from `4` on;
* the module `ℚ[A, A⁻¹] ⊕ ⨁_{i ≥ 1} ℚ[A, A⁻¹] ⧸ (1 - A^(2i+4))`, the skein module of `S¹ × S²`
  as computed by Hoste and Przytycki, is not tame;
* the field of fractions `ℚ(A)` and the ring `ℚ[A, A⁻¹][1 / (A + 1)]` are not tame, because
  they are not direct sums of cyclic modules.
-/

namespace Skein

open Polynomial LaurentPolynomial Submodule

section

variable {S S' : Type*} [AddCommGroup S] [Module ℚ[T;T⁻¹] S] [AddCommGroup S']
  [Module ℚ[T;T⁻¹] S']

/-- Tameness means: `S` is spanned by independent cyclic submodules and, for one odd `N`, no
nonzero element of `S` is killed by the cyclotomic polynomial of order `2N`. -/
theorem isTame_iff_torsionBy :
    IsTame S ↔
      (∃ g : Set S, iSupIndep (fun x : g => span ℚ[T;T⁻¹] {(x : S)}) ∧
        ⨆ x : g, span ℚ[T;T⁻¹] {(x : S)} = ⊤) ∧
      ∃ N : ℕ, Odd N ∧ torsionBy ℚ[T;T⁻¹] S (toLaurent (cyclotomic (2 * N) ℚ)) = ⊥ := by
  classical
  have := isPrincipalIdealRing_laurentPolynomial ℚ
  unfold IsTame
  refine and_congr (exists_congr fun g =>
    DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _) (exists_congr fun N =>
      and_congr_right fun hN => ?_)
  have hpos : 0 < 2 * N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  constructor
  · intro h
    by_contra hne
    obtain ⟨p, ⟨e⟩⟩ := exists_linearEquiv_quotient_of_torsionBy_ne_bot
      (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_toLaurent_cyclotomic hpos)) hne
    exact (h p).false e
  · intro h p
    refine ⟨fun e => ?_⟩
    exact torsionBy_ne_bot_of_linearEquiv_quotient (not_isUnit_toLaurent_cyclotomic hpos) p e h

/-- Tameness is invariant under linear isomorphism. -/
theorem isTame_of_linearEquiv (e : S ≃ₗ[ℚ[T;T⁻¹]] S') (h : IsTame S) : IsTame S' := by
  rw [isTame_iff_torsionBy] at h ⊢
  obtain ⟨hdec, N, hN, htor⟩ := h
  exact ⟨exists_iSupIndep_span_singleton_of_linearEquiv e hdec, N, hN,
    torsionBy_eq_bot_of_linearEquiv e htor⟩

/-- Every free module over `ℚ[A, A⁻¹]`, of any rank, is tame. -/
theorem isTame_of_free [Module.Free ℚ[T;T⁻¹] S] : IsTame S := by
  rw [isTame_iff_torsionBy]
  exact ⟨exists_iSupIndep_span_singleton_of_free, 1, odd_one,
    torsionBy_eq_bot_of_isTorsionFree (toLaurent_cyclotomic_ne_zero _)⟩

/-- Every finitely generated module over `ℚ[A, A⁻¹]` is tame. -/
theorem isTame_of_finite [Module.Finite ℚ[T;T⁻¹] S] : IsTame S := by
  have := isPrincipalIdealRing_laurentPolynomial ℚ
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := Module.equiv_free_prod_directSum ℚ[T;T⁻¹] S
  rw [isTame_iff_torsionBy]
  refine ⟨exists_iSupIndep_span_singleton_of_linearEquiv f.symm
    (exists_iSupIndep_span_singleton_prod exists_iSupIndep_span_singleton_of_free
      (exists_iSupIndep_span_singleton_directSum _)), ?_⟩
  -- each irreducible `p i` divides at most one of the pairwise coprime `φ_{2N}`
  have hbad : ∀ i,
      {N : ℕ | ¬IsCoprime (toLaurent (cyclotomic (2 * N) ℚ)) (p i ^ e i)}.Subsingleton := by
    intro i N hN N' hN'
    by_contra hne
    have hdvd : ∀ M : ℕ, ¬IsCoprime (toLaurent (cyclotomic (2 * M) ℚ)) (p i ^ e i) →
        p i ∣ toLaurent (cyclotomic (2 * M) ℚ) := by
      intro M hM
      by_contra hnd
      exact hM (((hp i).coprime_iff_not_dvd.2 hnd).symm.pow_right)
    have hcop : IsCoprime (toLaurent (cyclotomic (2 * N) ℚ)) (toLaurent (cyclotomic (2 * N') ℚ)) :=
      isCoprime_toLaurent_cyclotomic fun h => hne (by omega)
    exact (hp i).not_isUnit (hcop.isUnit_of_dvd' (hdvd N hN) (hdvd N' hN'))
  have hfin : (⋃ i, {N : ℕ | ¬IsCoprime (toLaurent (cyclotomic (2 * N) ℚ)) (p i ^ e i)}).Finite :=
    Set.finite_iUnion fun i => (hbad i).finite
  have hinf : {N : ℕ | Odd N}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
      (fun a b hab => by simpa using hab) fun k => odd_two_mul_add_one k
  obtain ⟨N, hN, hNbad⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨N, hN, torsionBy_eq_bot_of_linearEquiv f.symm (torsionBy_prod_eq_bot
    (torsionBy_eq_bot_of_isTorsionFree (toLaurent_cyclotomic_ne_zero _))
    (torsionBy_directSum_eq_bot _ fun i => torsionBy_quotient_span_singleton_eq_bot ?_))⟩
  by_contra hc
  exact hNbad (Set.mem_iUnion.2 ⟨i, hc⟩)

/-- In a tame module the odd `N` of the definition excludes every power of `φ_{2N}`: no
submodule is isomorphic to `ℚ[A, A⁻¹] ⧸ (φ_{2N} ^ s)` for any `s ≥ 1`, because the class of
`φ_{2N} ^ (s - 1)` would be a nonzero element killed by `φ_{2N}`. -/
theorem exists_odd_forall_pow_of_isTame (h : IsTame S) :
    ∃ N : ℕ, Odd N ∧ ∀ s : ℕ, 0 < s → ∀ p : Submodule ℚ[T;T⁻¹] S,
      IsEmpty (p ≃ₗ[ℚ[T;T⁻¹]]
        ℚ[T;T⁻¹] ⧸ Ideal.span {toLaurent (cyclotomic (2 * N) ℚ) ^ s}) := by
  rw [isTame_iff_torsionBy] at h
  obtain ⟨-, N, hN, htor⟩ := h
  have hpos : 0 < 2 * N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  refine ⟨N, hN, fun s hs p => ⟨fun e => ?_⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hne := torsionBy_quotient_span_singleton_mul_ne_bot (R := ℚ[T;T⁻¹])
    (not_isUnit_toLaurent_cyclotomic hpos) (pow_ne_zero k (toLaurent_cyclotomic_ne_zero (2 * N)))
  rw [← pow_succ'] at hne
  exact hne (torsionBy_eq_bot_of_injective (R := ℚ[T;T⁻¹]) (p.subtype.comp e.symm.toLinearMap)
    (p.injective_subtype.comp e.symm.injective) htor)

end

section

universe u

variable {S : Type u} [AddCommGroup S] [Module ℚ[T;T⁻¹] S]

open scoped DirectSum in
/-- The shape of a tame module: `S` is tame if and only if, for some odd `N`, it is isomorphic
to a direct sum of copies of `ℚ[A, A⁻¹]` (the summands with `c k = 0`) and of cyclic modules
`ℚ[A, A⁻¹] ⧸ (q ^ s)` with `q` irreducible and not dividing `φ_{2N}`. -/
theorem isTame_iff_exists_linearEquiv_directSum :
    IsTame S ↔ ∃ N : ℕ, Odd N ∧ ∃ (κ : Type u) (c : κ → ℚ[T;T⁻¹]),
      (∀ k, c k = 0 ∨ ∃ (q : ℚ[T;T⁻¹]) (s : ℕ), Irreducible q ∧
        ¬q ∣ toLaurent (cyclotomic (2 * N) ℚ) ∧ c k = q ^ s) ∧
      Nonempty (S ≃ₗ[ℚ[T;T⁻¹]] ⨁ k, ℚ[T;T⁻¹] ⧸ Ideal.span {c k}) := by
  classical
  have := isPrincipalIdealRing_laurentPolynomial ℚ
  rw [isTame_iff_torsionBy]
  constructor
  · rintro ⟨hdec, N, hN, htor⟩
    obtain ⟨κ, c, hc, ⟨e⟩⟩ := exists_linearEquiv_directSum_of_iSupIndep (R := ℚ[T;T⁻¹]) hdec
    refine ⟨N, hN, κ, c, fun k => ?_, ⟨e⟩⟩
    rcases hc k with h0 | ⟨q, s, hq, hqs⟩
    · exact Or.inl h0
    refine Or.inr ?_
    -- the `k`-th summand has no torsion by `φ_{2N}`
    have hk : torsionBy ℚ[T;T⁻¹] (ℚ[T;T⁻¹] ⧸ Ideal.span {c k})
        (toLaurent (cyclotomic (2 * N) ℚ)) = ⊥ :=
      torsionBy_eq_bot_of_injective (R := ℚ[T;T⁻¹])
        (e.symm.toLinearMap.comp (DirectSum.lof ℚ[T;T⁻¹] κ
          (fun k => ℚ[T;T⁻¹] ⧸ Ideal.span {c k}) k))
        (e.symm.injective.comp (DirectSum.of_injective k)) htor
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · -- a zero summand: any irreducible element prime to `φ_{2N}` will do
      refine ⟨toLaurent (cyclotomic (2 * N + 1) ℚ), 0,
        irreducible_toLaurent_cyclotomic (Nat.succ_pos _), fun hdvd => ?_, by rw [hqs]; rfl⟩
      exact not_isUnit_toLaurent_cyclotomic (Nat.succ_pos (2 * N))
        ((isCoprime_toLaurent_cyclotomic (Nat.succ_ne_self (2 * N))).isUnit_of_dvd' dvd_rfl hdvd)
    · refine ⟨q, s, hq, fun hdvd => ?_, hqs⟩
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      have hne := torsionBy_quotient_span_singleton_mul_ne_bot (R := ℚ[T;T⁻¹]) hq.not_isUnit
        (pow_ne_zero t hq.ne_zero)
      rw [← pow_succ', ← hqs] at hne
      exact hne (eq_bot_iff.2 ((torsionBy_le_torsionBy_of_dvd _ _ hdvd).trans hk.le))
  · rintro ⟨N, hN, κ, c, hc, ⟨e⟩⟩
    have hd := exists_iSupIndep_span_singleton_directSum (R := ℚ[T;T⁻¹])
      fun k => Ideal.span {c k}
    refine ⟨exists_iSupIndep_span_singleton_of_linearEquiv e.symm hd, N, hN,
      torsionBy_eq_bot_of_linearEquiv e.symm (torsionBy_directSum_eq_bot _ fun k => ?_)⟩
    rcases hc k with h0 | ⟨q, s, hq, hnd, hqs⟩
    · rw [h0]
      exact torsionBy_quotient_span_singleton_zero_eq_bot (toLaurent_cyclotomic_ne_zero _)
    · rw [hqs]
      exact torsionBy_quotient_span_singleton_eq_bot
        ((hq.coprime_iff_not_dvd.2 hnd).symm.pow_right)

open scoped TensorProduct in
/-- The use that the source makes of tameness: for the odd `N` that tameness provides, the
specialisation of a tame module `S` at any primitive `2N`-th root of unity `ζ` has the dimension
of the generic fibre.  The specialisation is `K ⊗ S` for a field `K`, for instance `ℂ`, which
is a `ℚ[A, A⁻¹]`-algebra with `A ↦ ζ`, and the generic fibre is `ℚ(A) ⊗ S`. -/
theorem exists_odd_forall_rank_tensorProduct_eq_of_isTame (h : IsTame S) :
    ∃ N : ℕ, Odd N ∧ ∀ (K : Type) [Field K] [Algebra ℚ[T;T⁻¹] K],
      IsPrimitiveRoot (algebraMap ℚ[T;T⁻¹] K (T 1)) (2 * N) →
      Module.rank K (K ⊗[ℚ[T;T⁻¹]] S) =
        Module.rank (FractionRing ℚ[T;T⁻¹]) (FractionRing ℚ[T;T⁻¹] ⊗[ℚ[T;T⁻¹]] S) := by
  obtain ⟨N, hN, κ, c, hc, ⟨e⟩⟩ := isTame_iff_exists_linearEquiv_directSum.1 h
  refine ⟨N, hN, fun K _ _ hζ => ?_⟩
  have hpos : 0 < 2 * N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  rw [(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e).rank_eq,
    (TensorProduct.AlgebraTensorModule.congr
      (LinearEquiv.refl (FractionRing ℚ[T;T⁻¹]) (FractionRing ℚ[T;T⁻¹])) e).rank_eq]
  refine rank_tensorProduct_directSum_quotient_span_singleton_congr c fun k => ?_
  rw [map_eq_zero_iff _ (IsFractionRing.injective ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹]))]
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, map_zero]⟩
  rcases hc k with h | ⟨q, s, hq, hnd, hqs⟩
  · exact h
  · rw [hqs, map_pow] at h0
    exact absurd (eq_zero_of_pow_eq_zero h0)
      (algebraMap_ne_zero_of_irreducible_of_not_dvd hpos hζ hq hnd)

end

/-- The ring `ℚ[A, A⁻¹]` itself, the Kauffman bracket skein module of the 3-sphere, is tame. -/
theorem isTame_self : IsTame ℚ[T;T⁻¹] :=
  isTame_of_free

/-- The direct sum of the cyclic modules `ℚ[A, A⁻¹] ⧸ (φ_{2N})` over all odd `N` is not tame:
it contains each of these modules, so no odd `N` is missed. -/
theorem not_isTame_oddCyclotomicSum :
    ¬IsTame (DirectSum {N : ℕ // Odd N} fun N =>
      ℚ[T;T⁻¹] ⧸ Ideal.span {toLaurent (cyclotomic (2 * (N : ℕ)) ℚ)}) := by
  rintro ⟨-, N, hN, h⟩
  exact (h _).false (LinearEquiv.ofInjective
    (DirectSum.lof ℚ[T;T⁻¹] {N : ℕ // Odd N}
      (fun N => ℚ[T;T⁻¹] ⧸ Ideal.span {toLaurent (cyclotomic (2 * (N : ℕ)) ℚ)}) ⟨N, hN⟩)
    (DirectSum.of_injective _)).symm

/-- The direct sum of the cyclic modules `ℚ[A, A⁻¹] ⧸ (φ_{2n})` over all `n ≥ 2` is tame: it
is not finitely generated and has torsion of every even order from `4` on, but nothing in it
is killed by `φ_2 = A + 1`. -/
theorem isTame_cyclotomicSum_two_le :
    IsTame (DirectSum {n : ℕ // 2 ≤ n} fun n =>
      ℚ[T;T⁻¹] ⧸ Ideal.span {toLaurent (cyclotomic (2 * (n : ℕ)) ℚ)}) := by
  rw [isTame_iff_torsionBy]
  refine ⟨exists_iSupIndep_span_singleton_directSum _, 1, odd_one,
    torsionBy_directSum_eq_bot _ fun n => torsionBy_quotient_span_singleton_eq_bot
      (isCoprime_toLaurent_cyclotomic ?_)⟩
  have := n.2
  omega

/-- The direct sum of the cyclic modules `ℚ[A, A⁻¹] ⧸ (φ_{2N}²)` over all odd `N` is not tame
either: no summand is isomorphic to some `ℚ[A, A⁻¹] ⧸ (φ_{2N})`, but the multiples of `φ_{2N}`
in the `N`-th summand form a submodule that is. -/
theorem not_isTame_oddCyclotomicSquareSum :
    ¬IsTame (DirectSum {N : ℕ // Odd N} fun N =>
      ℚ[T;T⁻¹] ⧸ Ideal.span {toLaurent (cyclotomic (2 * (N : ℕ)) ℚ) ^ 2}) := by
  rw [isTame_iff_torsionBy]
  rintro ⟨-, N, hN, h⟩
  have hpos : 0 < 2 * N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  have hmem : DirectSum.lof ℚ[T;T⁻¹] {N : ℕ // Odd N}
      (fun N => ℚ[T;T⁻¹] ⧸ Ideal.span {toLaurent (cyclotomic (2 * (N : ℕ)) ℚ) ^ 2}) ⟨N, hN⟩
      (Ideal.Quotient.mk _ (toLaurent (cyclotomic (2 * N) ℚ))) ∈
      torsionBy ℚ[T;T⁻¹] _ (toLaurent (cyclotomic (2 * N) ℚ)) := by
    have hsm : toLaurent (cyclotomic (2 * N) ℚ) •
        (Ideal.Quotient.mk (Ideal.span {toLaurent (cyclotomic (2 * N) ℚ) ^ 2})
          (toLaurent (cyclotomic (2 * N) ℚ))) =
        Ideal.Quotient.mk (Ideal.span {toLaurent (cyclotomic (2 * N) ℚ) ^ 2})
          (toLaurent (cyclotomic (2 * N) ℚ) ^ 2) := by
      rw [pow_two]
      rfl
    rw [mem_torsionBy_iff, ← map_smul]
    erw [hsm]
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  rw [h, mem_bot] at hmem
  have h0 := DirectSum.of_injective (β := fun N : {N : ℕ // Odd N} =>
    ℚ[T;T⁻¹] ⧸ Ideal.span {toLaurent (cyclotomic (2 * (N : ℕ)) ℚ) ^ 2}) ⟨N, hN⟩
    (hmem.trans (map_zero _).symm)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  obtain ⟨c, hc⟩ := h0
  have h1 : toLaurent (cyclotomic (2 * N) ℚ) * 1 =
      toLaurent (cyclotomic (2 * N) ℚ) * (toLaurent (cyclotomic (2 * N) ℚ) * c) := by
    rw [mul_one, ← mul_assoc, ← pow_two]
    exact hc
  exact not_isUnit_toLaurent_cyclotomic hpos
    (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ (toLaurent_cyclotomic_ne_zero _) h1).symm)

/-- The module `ℚ[A, A⁻¹] ⊕ ⨁_{i ≥ 1} ℚ[A, A⁻¹] ⧸ (1 - A^(2i+4))`, the value that Hoste and
Przytycki found for the skein module of `S¹ × S²`, is not tame: for every odd `N` some summand
has a nonzero element killed by `φ_{2N}`, because `φ_{2N}` divides `1 - A^(2i+4)` for `i = 1`
when `N = 1` and for `i = N - 2` when `N ≥ 3`. -/
theorem not_isTame_prod_directSum_one_sub_T :
    ¬IsTame (ℚ[T;T⁻¹] × DirectSum {i : ℕ // 1 ≤ i} fun i =>
      ℚ[T;T⁻¹] ⧸ Ideal.span {(1 - T (2 * (i : ℕ) + 4 : ℕ) : ℚ[T;T⁻¹])}) := by
  rw [isTame_iff_torsionBy]
  rintro ⟨-, N, hN, h⟩
  have hpos : 0 < 2 * N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  -- an index `i ≥ 1` with `2N ∣ 2i + 4`
  obtain ⟨i, hi⟩ : ∃ i : {i : ℕ // 1 ≤ i}, 2 * N ∣ 2 * (i : ℕ) + 4 := by
    obtain ⟨k, rfl⟩ := hN
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨⟨1, le_rfl⟩, ⟨3, by norm_num⟩⟩
    · exact ⟨⟨2 * k + 1 - 2, by omega⟩, ⟨1, by simp only []; omega⟩⟩
  obtain ⟨b, hb⟩ := toLaurent_cyclotomic_dvd_one_sub_T (by omega : 0 < 2 * (i : ℕ) + 4) hi
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hb
    exact one_sub_T_ne_zero (by omega : 0 < 2 * (i : ℕ) + 4) hb
  have hne := torsionBy_quotient_span_singleton_mul_ne_bot (R := ℚ[T;T⁻¹])
    (not_isUnit_toLaurent_cyclotomic hpos) hb0
  rw [← hb] at hne
  exact hne (torsionBy_eq_bot_of_prod_directSum (R := ℚ[T;T⁻¹]) _ h i)

/-- The field of fractions `ℚ(A)`, as a module over `ℚ[A, A⁻¹]`, is not tame: it is not a
direct sum of cyclic submodules, because `A + 1`, which is not a unit of `ℚ[A, A⁻¹]`, acts on
it bijectively; a projection onto a nonzero cyclic summand `ℚ[A, A⁻¹] ∙ x` would send
`x / (A + 1)` to a multiple `r • x` with `(A + 1) * r = 1`. -/
theorem not_isTame_fractionRing : ¬IsTame (FractionRing ℚ[T;T⁻¹]) := by
  rw [isTame_iff_torsionBy]
  rintro ⟨hdec, -⟩
  have hinj := IsFractionRing.injective ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹])
  have ha0 : algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹]) (toLaurent (cyclotomic (2 * 1) ℚ)) ≠ 0 :=
    fun h => toLaurent_cyclotomic_ne_zero _ (hinj (by rw [h, map_zero]))
  refine not_exists_iSupIndep_span_singleton_of_smul_surjective (R := ℚ[T;T⁻¹])
    (fun r x hrx => ?_) (not_isUnit_toLaurent_cyclotomic (n := 2 * 1) (by norm_num))
    (fun x => ⟨(algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹])
      (toLaurent (cyclotomic (2 * 1) ℚ)))⁻¹ * x, ?_⟩) hdec
  · rw [Algebra.smul_def] at hrx
    rcases mul_eq_zero.1 hrx with h | h
    · exact Or.inl (hinj (by rw [h, map_zero]))
    · exact Or.inr h
  · rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]

/-- The ring `ℚ[A, A⁻¹][1 / (A + 1)]`, as a module over `ℚ[A, A⁻¹]`, is not tame.  Nothing in it
is killed by a nonzero Laurent polynomial, and it is not the whole field of fractions, but it
is not a direct sum of cyclic submodules: `A + 1` is not a unit of `ℚ[A, A⁻¹]` and acts on it
bijectively. -/
theorem not_isTame_localizationAway : ¬IsTame (Localization.Away (T 1 + 1 : ℚ[T;T⁻¹])) := by
  rw [isTame_iff_torsionBy]
  rintro ⟨hdec, -⟩
  have h2 : (T 1 + 1 : ℚ[T;T⁻¹]) = toLaurent (cyclotomic 2 ℚ) := by
    rw [cyclotomic_two, map_add, toLaurent_X, map_one]
  refine not_exists_iSupIndep_span_singleton_localizationAway ?_ ?_ hdec
  · rw [h2]
    exact toLaurent_cyclotomic_ne_zero 2
  · rw [h2]
    exact not_isUnit_toLaurent_cyclotomic (by norm_num)

end Skein
