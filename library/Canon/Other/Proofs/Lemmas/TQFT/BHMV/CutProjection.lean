import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Vacuum
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutEigen
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutFree
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutLongitude
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutReduce
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The projection of the state space to the vacuum line

At a cut through a hole the reduction leaves crossing numbers at most `r - 2`, where `r` is the
order of the fourth power of the parameter, and for odd order of its square only even ones. The
meridian of the hole has on them the eigenvalues of the colours `0 < j < M`, so the product of the
`X - μ j` at the meridian of a hole clears its cut, and the product over all holes leaves multiples
of the empty link.

## Main results

* `Canon.BHMVPlanar.prod_meridians_mem_vacuum_line`
-/

noncomputable section

open Set Function Polynomial
open Canon.ChebyshevVacuum (eigenvalue)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {genera : List ℕ} {q : Hole genera} {S : Finset (Hole genera)} {s : ℤˣ}

section Ring

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- Isotopic links have one vector. -/
lemma vector_eq_of_isIsotopic {L L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    (h : L.IsIsotopic L') : bhmvStateSpace.vector R A L = bhmvStateSpace.vector R A L' :=
  congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic h)

/-- A span of few crossings is spanned by the links that cross transversally as often as their
parity allows. -/
lemma cutSpan_le_of_transversal {W : Submodule R (bhmvStateSpace R A genera)} {n : ℕ}
    (h : ∀ (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) (m : ℕ),
      MissesCuts S (inSpace L) → IsTransversalAt q (inSpace L) →
      ((inSpace L).image ∩ cutPlane q.1 q.2).encard = m → m ≤ n → (-1) ^ m = s →
      L.windingSign (holeAngle q) = s → bhmvStateSpace.vector R A L ∈ W) :
    cutSpan q R A S n s ≤ W := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L, ⟨hS, hn, hs⟩, rfl⟩
  obtain ⟨L', hiso, hS', ht, hn'⟩ := exists_transversal_encard_le L q hS hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((inSpace L').image ∩ cutPlane q.1 q.2).encard = m :=
    ⟨_, (finite_image_inter_cutPlane L' ht).encard_eq_coe_toFinset_card⟩
  have hs' : L'.windingSign (holeAngle q) = s :=
    (FramedLink.windingSign_eq_of_isIsotopic (continuous_holeAngle q) hiso).symm.trans hs
  rw [vector_eq_of_isIsotopic hiso]
  exact h L' m hS' ht hm (by rw [hm] at hn'; exact_mod_cast hn')
    ((windingSign_holeAngle_eq q L' ht hm).symm.trans hs') hs'

/-- Every link crosses a further cut finitely often after an isotopy. -/
lemma freeSpan_le_iSup_iSup_cutSpan (q : Hole genera) :
    freeSpan R A S ≤ ⨆ (n : ℕ) (s : ℤˣ), cutSpan q R A S n s := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L, hS, rfl⟩
  obtain ⟨L', hiso, hS', ht⟩ := exists_transversal L q hS
  rw [vector_eq_of_isIsotopic hiso]
  exact le_iSup₂ (f := fun n s => cutSpan q R A S n s)
    (finite_image_inter_cutPlane L' ht).toFinset.card (L'.windingSign (holeAngle q))
    (Submodule.subset_span ⟨L',
      ⟨hS', (finite_image_inter_cutPlane L' ht).encard_eq_coe_toFinset_card.le, rfl⟩, rfl⟩)

variable (R A) in
/-- The links without conditions span the space. -/
lemma freeSpan_empty : freeSpan R A (∅ : Finset (Hole genera)) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  induction x using SkeinModule.induction_on with
  | h0 => exact Submodule.zero_mem _
  | hmk r L =>
    rw [Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨L, fun _ h => by simp at h, rfl⟩)
  | hadd x y hx hy =>
    rw [Submodule.Quotient.mk_add]
    exact Submodule.add_mem _ (hx trivial) (hy trivial)

/-- The links that miss all cuts span the line of the empty link. -/
lemma freeSpan_univ_le :
    freeSpan R A (Finset.univ : Finset (Hole genera)) ≤
      R ∙ bhmvStateSpace.vector R A (FramedLink.emptyLink (𝓡 3) _) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L, hS, rfl⟩
  obtain ⟨t, ht⟩ := exists_vector_eq_smul_empty (R := R) (A := A) L
    fun k j => hS ⟨k, j⟩ (Finset.mem_univ _)
  exact Submodule.mem_span_singleton.2 ⟨t, ht.symm⟩

lemma eigenvalue_sq (n : ℕ) {K : Type*} [Field K] {A : Kˣ} :
    eigenvalue (A ^ 2) n = -(A : K) ^ (2 * n + 2) - ((A⁻¹ : Kˣ) : K) ^ (2 * n + 2) := by
  rw [eigenvalue, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul,
    ← pow_mul, mul_add, mul_one, neg_add']

end Ring

variable {K : Type*} [Field K] {A : Kˣ} {T : Module.End K (bhmvStateSpace K A genera)}

/-- Crossing numbers from `r - 1` on reduce, so those up to `r - 2` remain. -/
lemma cutSpan_le_cutSpan_of_orderOf {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (n : ℕ) :
    cutSpan q K A S n s ≤ cutSpan q K A S (r - 2) s := by
  have : NeZero r := ⟨by omega⟩
  have hrK : (r : K) ≠ 0 := (IsPrimitiveRoot.coe_units_iff.2
    (hA ▸ IsPrimitiveRoot.orderOf (A ^ 4))).neZero'.out
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine cutSpan_le_of_transversal fun L m hS ht hm hmn _ hs => ?_
    by_cases hmr : m ≤ r - 2
    · exact cutSpan_mono q hmr s
        (Submodule.subset_span ⟨L, ⟨hS, hm.le, hs⟩, rfl⟩)
    · exact ih (m - 2) (by omega)
        (hs ▸ vector_mem_cutSpan_of_le hr hA hrK L hS ht hm (by omega))

/-- The product of `X - μ m` over the positive crossing numbers of a parity clears the cut. -/
lemma aeval_prod_mem_cutSpan_zero (hqS : q ∉ S) (hT : (meridianKind q.1 q.2).Adds T) (n : ℕ) :
    ∀ E : Finset ℕ, (∀ m, 1 ≤ m → m ≤ n → (-1) ^ m = s → m ∈ E) →
      cutSpan q K A S n s ≤ (cutSpan q K A S 0 s).comap
        (aeval T (∏ m ∈ E, (X - C (eigenvalue (A ^ 2) m)))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hE
    refine cutSpan_le_of_transversal fun L m hS ht hm hmn hpar hs => ?_
    rw [Submodule.mem_comap]
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · exact aeval_apply_smul_mem_of_le_comap (q := cutSpan q K A S 0 s)
        (Submodule.subset_span ⟨L, ⟨hS, hm.le, hs⟩, rfl⟩) _ T
        (Submodule.map_le_iff_le_comap.1 (map_cutSpan_le hqS hT 0 s))
    · rw [← Finset.prod_erase_mul E _ (hE m hm1 hmn hpar), map_mul, Module.End.mul_apply]
      refine ih (m - 2) (by omega) (E.erase m) (fun m' h1 h2 h3 =>
        Finset.mem_erase.2 ⟨by omega, hE m' h1 (by omega) h3⟩) ?_
      rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
        eigenvalue_sq, ← hs]
      exact apply_sub_smul_mem_cutSpan hT L hS ht hm1 hm

/-- The order of the fourth power halves that of the square when it is even. -/
lemma orderOf_pow_four (x : Kˣ) :
    orderOf (x ^ 4) = orderOf (x ^ 2) / (orderOf (x ^ 2)).gcd 2 := by
  rw [← orderOf_pow' (x ^ 2) two_ne_zero, ← pow_mul]

/-- The even numbers up to `2 M - 2` label the eigenvalues of the colours below `M`. -/
lemma prod_even_eigenvalue {M : ℕ} (hq : orderOf (A ^ 2) = 2 * M + 1) :
    ∏ m ∈ (Finset.Icc 1 (2 * M - 2)).filter Even, (X - C (eigenvalue (A ^ 2) m)) =
      ∏ j ∈ Finset.Ico 1 M, (X - C (eigenvalue (A ^ 2) j)) := by
  refine Finset.prod_nbij' (fun m => if m < M then m else 2 * M - 1 - m)
    (fun j => if Even j then j else 2 * M - 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Nat.even_iff] at hm ⊢
    split_ifs <;> omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico,
      Nat.even_iff] at hj ⊢
    split_ifs <;> omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.even_iff] at hm ⊢
    by_cases h : m < M
    · simp [h, hm.2]
    · simp only [h, if_false]
      split_ifs <;> omega
  · intro j hj
    simp only [Finset.mem_Ico, Nat.even_iff] at hj ⊢
    split_ifs <;> omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.even_iff] at hm
    split_ifs with h
    · rfl
    · congr 2
      have e : ∀ a : Kˣ, a ^ (2 * M + 1) = 1 → a ^ (m + 1) = (a⁻¹) ^ (2 * M - 1 - m + 1) :=
        fun a ha => by
          rw [inv_pow, eq_inv_iff_mul_eq_one, ← pow_add,
            show m + 1 + (2 * M - 1 - m + 1) = 2 * M + 1 by omega, ha]
      have h1 := e (A ^ 2) (hq ▸ pow_orderOf_eq_one _)
      have h2 := e (A ^ 2)⁻¹ (by rw [inv_pow, ← hq, pow_orderOf_eq_one, inv_one])
      simp only [eigenvalue, ← Units.val_pow_eq_pow_val]
      rw [h1, h2, inv_inv, add_comm]

variable {M : ℕ}

/-- The vacuum polynomial at the meridian of a hole clears its cut. -/
theorem aeval_meridian_mem_freeSpan_insert (hM : 1 ≤ M)
    (hq : orderOf (A ^ 2) = 2 * M + 1 ∨ orderOf (A ^ 2) = 2 * M + 2)
    (hT : (meridianKind q.1 q.2).Adds T) (hqS : q ∉ S)
    (hlong : orderOf (A ^ 2) = 2 * M + 1 → ∃ U, (longitudeKind q.1 q.2).Adds U ∧
      aeval (R := K) (A := Module.End K (bhmvStateSpace K A genera)) U
        (Chebyshev.S K (((2 * M + 1 : ℕ) : ℤ) - 2)) = 1) :
    freeSpan K A S ≤ (freeSpan K A (insert q S)).comap
      (aeval T (∏ j ∈ Finset.Ico 1 M, (X - C (eigenvalue (A ^ 2) j)))) := by
  have hA := orderOf_pow_four A
  rcases hq with hq | hq
  · have hA' : orderOf (A ^ 4) = 2 * M + 1 := by
      rw [hA, hq, (Nat.Coprime.gcd_eq_one (Nat.coprime_two_right.2 (odd_two_mul_add_one M))),
        Nat.div_one]
    obtain ⟨U, hU, hcol⟩ := hlong hq
    refine (freeSpan_le_iSup_cutSpan hqS (odd_two_mul_add_one M) hU hcol).trans
      (iSup_le fun n => ?_)
    refine (cutSpan_le_cutSpan_of_orderOf (by omega) hA' n).trans ?_
    rw [← prod_even_eigenvalue hq]
    refine (aeval_prod_mem_cutSpan_zero hqS hT _ _ fun m h1 h2 h3 => ?_).trans
      (Submodule.comap_mono (cutSpan_zero_le q 1))
    rw [neg_one_pow_eq_one_iff_even (by decide)] at h3
    rw [Nat.even_iff] at h3
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.even_iff]
    omega
  · have hA' : orderOf (A ^ 4) = M + 1 := by
      rw [hA, hq, show 2 * M + 2 = (M + 1) * 2 by ring, Nat.gcd_mul_left_left,
        Nat.mul_div_cancel _ two_pos]
    refine (freeSpan_le_iSup_iSup_cutSpan q).trans (iSup₂_le fun n s => ?_)
    refine (cutSpan_le_cutSpan_of_orderOf (by omega) hA' n).trans ?_
    exact (aeval_prod_mem_cutSpan_zero hqS hT _ _ fun m h1 h2 _ =>
      Finset.mem_Ico.2 ⟨h1, by omega⟩).trans (Submodule.comap_mono (cutSpan_zero_le q s))

/-- The product of the vacuum polynomials at the meridians of all holes projects the state space
into the line of the empty link. -/
theorem prod_meridians_mem_vacuum_line (hM : 1 ≤ M)
    (hq : orderOf (A ^ 2) = 2 * M + 1 ∨ orderOf (A ^ 2) = 2 * M + 2)
    (hlong : orderOf (A ^ 2) = 2 * M + 1 → ∀ q : Hole genera,
      ∃ U, (longitudeKind q.1 q.2).Adds U ∧
        aeval (R := K) (A := Module.End K (bhmvStateSpace K A genera)) U
          (Chebyshev.S K (((2 * M + 1 : ℕ) : ℤ) - 2)) = 1)
    {l : List (Hole genera)} (hl : l.Nodup) (hmem : ∀ q, q ∈ l)
    {T : Hole genera → Module.End K (bhmvStateSpace K A genera)}
    (hT : ∀ q, (meridianKind q.1 q.2).Adds (T q)) (v : bhmvStateSpace K A genera) :
    (l.map fun q => aeval (T q) (∏ j ∈ Finset.Ico 1 M, (X - C (eigenvalue (A ^ 2) j)))).prod v ∈
      K ∙ bhmvStateSpace.vector K A (FramedLink.emptyLink (𝓡 3) _) := by
  classical
  suffices h : ∀ m : List (Hole genera), m.Nodup → ⊤ ≤ (freeSpan K A m.toFinset).comap
      (m.map fun q => aeval (T q) (∏ j ∈ Finset.Ico 1 M, (X - C (eigenvalue (A ^ 2) j)))).prod from
    freeSpan_univ_le (Finset.eq_univ_of_forall (fun q => List.mem_toFinset.2 (hmem q)) ▸
      h l hl (Submodule.mem_top (x := v)))
  intro m hm
  induction m with
  | nil => simp [freeSpan_empty]
  | cons q m ih =>
    obtain ⟨hq', hm'⟩ := List.nodup_cons.1 hm
    intro w hw
    rw [Submodule.mem_comap, List.map_cons, List.prod_cons, Module.End.mul_apply,
      List.toFinset_cons]
    exact aeval_meridian_mem_freeSpan_insert hM hq (hT q)
      (fun h => hq' (List.mem_toFinset.1 h)) (fun h => hlong h q) (ih hm' hw)

end Canon.BHMVPlanar
