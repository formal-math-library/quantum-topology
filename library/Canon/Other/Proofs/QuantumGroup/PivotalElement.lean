import Canon.Other.Proofs.HopfAlgebra.Ribbon
import Canon.Other.Proofs.QuantumGroup.LusztigForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylGroupFiniteType
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The pivotal element `K_{2ρ}`

The sum `2ρ` of the positive roots pairs to two with every simple coroot, so that in the quantum
group conjugation by `K_{2ρ}` is the square of the antipode. The same holds in the integral form
and in its specialisations.

## Main definitions and results

* `Canon.CartanDatum.twoRho`: the sum of the positive roots, in the root lattice.
* `Canon.CartanDatum.IsFiniteType.coroot_twoRho`
* `Canon.LusztigSpecialisation.pivotalElement`, `isPivotalElement_pivotalElement`
-/

noncomputable section

open Finsupp HopfAlgebra

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace CartanDatum

variable (D) in
/-- The element `2ρ` of the root lattice: the sum of the positive roots.


-/
def twoRho : I →₀ ℤ := ∑ᶠ β ∈ D.positiveRoots, β

/-- A datum of finite type has finitely many positive roots. -/
lemma IsFiniteType.finite_positiveRoots (h : D.IsFiniteType) : D.positiveRoots.Finite := by
  have := h.1
  cases nonempty_fintype I
  refine (D.finite_setOf_form_self_le h (∑ i, 2 * (D.d i : ℤ))).subset ?_
  rintro _ ⟨⟨g, hg, i, rfl⟩, -⟩
  rw [Set.mem_ofPred_eq, D.form_of_mem_weylGroup hg, form_single, dot_self, one_mul, one_mul]
  exact Finset.single_le_sum (f := fun i => 2 * (D.d i : ℤ)) (fun j _ => by positivity)
    (Finset.mem_univ i)

lemma single_one_mem_positiveRoots (i : I) : single i 1 ∈ D.positiveRoots :=
  ⟨⟨1, one_mem _, i, rfl⟩, single_nonneg.2 zero_le_one⟩

/-- A simple reflection permutes the positive roots other than its simple root. -/
lemma IsFiniteType.reflection_mem_positiveRoots (h : D.IsFiniteType) (i : I) {β : I →₀ ℤ}
    (hβ : β ∈ D.positiveRoots) (hne : β ≠ single i 1) :
    D.simpleReflection i β ∈ D.positiveRoots ∧ D.simpleReflection i β ≠ single i 1 := by
  obtain ⟨⟨g, hg, j, rfl⟩, hpos⟩ := hβ
  have hg' : D.simpleReflection i * g ∈ D.weylGroup :=
    mul_mem (D.simpleReflection_mem_weylGroup i) hg
  have e : (D.simpleReflection i * g) (single j 1) = D.simpleReflection i (g (single j 1)) :=
    LinearEquiv.mul_apply _ _ _
  refine ⟨⟨⟨_, hg', j, e⟩, ?_⟩, fun he => ?_⟩
  · rcases h.nonneg_or_nonpos hg' j with h' | h' <;> rw [e] at h'
    · exact h'
    · exact absurd (h.eq_single_of_reflection_nonpos hg hpos h') hne
  · have h2 := congrArg (D.simpleReflection i) he
    rw [← LinearEquiv.mul_apply, simpleReflection_mul_self, simpleReflection_single_self] at h2
    change g (single j 1) = -single i 1 at h2
    have h3 := hpos i
    rw [h2] at h3
    simp at h3

/-- Every simple coroot takes the value two on `2ρ`. -/
theorem IsFiniteType.coroot_twoRho (h : D.IsFiniteType) (i : I) :
    D.rootLattice.coroot i D.twoRho = 2 := by
  classical
  have hfin := h.finite_positiveRoots
  set T := hfin.toFinset.erase (single i 1) with hT
  have hmem : ∀ β, β ∈ T ↔ β ≠ single i 1 ∧ β ∈ D.positiveRoots := by simp [hT]
  have hsum : D.twoRho = single i 1 + ∑ β ∈ T, β := by
    rw [twoRho, finsum_mem_eq_finite_toFinset_sum _ hfin,
      ← Finset.add_sum_erase _ _ (hfin.mem_toFinset.2 (single_one_mem_positiveRoots i)), hT]
  have hperm : ∑ β ∈ T, D.simpleReflection i β = ∑ β ∈ T, β :=
    Finset.sum_nbij' (D.simpleReflection i) (D.simpleReflection i)
      (fun β hβ => (hmem _).2 (h.reflection_mem_positiveRoots i ((hmem β).1 hβ).2
        ((hmem β).1 hβ).1).symm)
      (fun β hβ => (hmem _).2 (h.reflection_mem_positiveRoots i ((hmem β).1 hβ).2
        ((hmem β).1 hβ).1).symm)
      (fun β _ => by rw [← LinearEquiv.mul_apply, simpleReflection_mul_self]; rfl)
      (fun β _ => by rw [← LinearEquiv.mul_apply, simpleReflection_mul_self]; rfl)
      (fun β _ => rfl)
  have hrefl : D.simpleReflection i D.twoRho = D.twoRho - single i 2 := by
    rw [hsum, map_add, map_sum, simpleReflection_single_self, hperm,
      show single i (2 : ℤ) = single i 1 + single i 1 by rw [← single_add]; norm_num]
    abel
  rw [simpleReflection_eq_sub_single] at hrefl
  simpa using DFunLike.congr_fun (sub_right_inj.1 hrefl) i

end CartanDatum

namespace QuantumGroup

variable {X : Type*} [AddCommGroup X] {R : RootDatum D X} {k : Type*} [Field k] {q : kˣ}

lemma isGroupLikeElem_K (γ : X) : IsGroupLikeElem k (K γ : QuantumGroup R q) :=
  ⟨counit_K γ, comul_K γ⟩

/-- If every simple coroot takes the value two on `γ`, conjugation by `K γ` is the square of the
antipode. -/
theorem isPivotalElement_K {γ : X} (hγ : ∀ i, R.coroot i γ = 2) :
    IsPivotalElement k (K γ : QuantumGroup R q) := by
  refine ⟨isGroupLikeElem_K γ, fun x => ?_⟩
  have hx : x ∈ Algebra.adjoin k
      (Set.range (E (R := R) (q := q)) ∪ Set.range F ∪ Set.range K) := by
    rw [adjoin_generators]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨δ, rfl⟩
    · rw [antipode_E, map_neg, antipode_mul_antidistrib, antipode_E, antipode_K, neg_neg,
        mul_neg, neg_neg, ← mul_assoc, K_mul_E, K_mul_E, R.coroot_root, D.a_self, hγ,
        smul_mul_assoc, smul_mul_assoc, mul_assoc (E i) _ (K _), K_mul_K_neg, mul_one]
    · rw [antipode_F, map_neg, antipode_mul_antidistrib, antipode_F, Ki_eq, antipode_K]
      simp only [neg_mul, neg_neg]
      rw [K_mul_F, K_mul_F, smul_mul_assoc, smul_mul_assoc, mul_assoc (F i) (K _) (K _),
        K_mul_K_neg, mul_one, R.coroot_root, D.a_self, hγ]
    · rw [antipode_K, antipode_K, neg_neg, K_comm]
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, antipode_one, antipode_one,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  | add a b _ _ ha hb => rw [mul_add, ha, hb, map_add, map_add, add_mul]
  | mul a b _ _ ha hb =>
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, ← mul_assoc, ha, mul_assoc, hb,
      mul_assoc]

/-- `K_{2ρ}` is a pivotal element of the quantum group of the root lattice. -/
theorem isPivotalElement_K_twoRho (h : D.IsFiniteType) :
    IsPivotalElement k (K D.twoRho : QuantumGroup D.rootLattice q) :=
  isPivotalElement_K h.coroot_twoRho

end QuantumGroup

namespace lusztigForm

/-- `K_{2ρ}` is a pivotal element of the integral form. -/
theorem isPivotalElement_K_twoRho (h : D.IsFiniteType) :
    IsPivotalElement (LaurentPolynomial ℚ) (K D D.twoRho) :=
  ⟨isGroupLikeElem_K D _, fun x => Subtype.ext (by
    simp only [MulMemClass.coe_mul, coe_antipode]
    exact (QuantumGroup.isPivotalElement_K_twoRho (k := RatFunc ℚ) h).mul_eq _)⟩

end lusztigForm

namespace LusztigSpecialisation

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

variable (D ζ) in
/-- The pivotal element `K_{2ρ}` of the specialised form, written `q^{2ρ}`.


-/
def pivotalElement : LusztigSpecialisation D ζ := ofForm D ζ (lusztigForm.K D D.twoRho)

/-- `K_{2ρ}` is a pivotal element of every specialisation of the integral form. -/
theorem isPivotalElement_pivotalElement (h : D.IsFiniteType) :
    IsPivotalElement k (pivotalElement D ζ) := by
  refine ⟨isGroupLikeElem_ofForm (lusztigForm.isGroupLikeElem_K D _), fun x => ?_⟩
  have hx : x ∈ Submodule.span k (Set.range (ofForm D ζ)) := by
    rw [span_range_ofForm]; trivial
  rw [pivotalElement]
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, rfl⟩ := ha
    rw [antipode_ofForm, antipode_ofForm, ← map_mul, ← map_mul,
      (lusztigForm.isPivotalElement_K_twoRho h).mul_eq]
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, ha, hb, map_add, map_add, add_mul]
  | smul c a _ ha => rw [mul_smul_comm, ha, map_smul, map_smul, smul_mul_assoc]

end LusztigSpecialisation

end Canon
