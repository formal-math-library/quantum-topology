/-
Tests of the even part of the De Concini-Procesi integral form.
-/
import Canon.Published3.QuantumGroup.DeConciniProcesi.Sanity
import Canon.Published3.QuantumGroup.DeConciniProcesiEven
import Canon.Published3.QuantumGroup.DeConciniProcesiEvenForm

/-!
# Tests of the even part of the integral form of De Concini and Procesi

* The triangular decomposition: the even part is the product of its negative part, its Cartan part
  and its positive part.
* The Cartan part consists of the elements of the form in the Cartan part of the even quantum group.
* Along a longest reduced word the products `(q; q)_m (q; q)_n F^(m) K_m K_{2 γ} E^(n)` are a basis.
* The elements `K_i ^ 2` lie in the even part, and the elements `K_i` do not.
-/

namespace Published3.DeConciniProcesiEvenFormSanity

open PowerSeries DeConciniProcesi
open _root_.QuantumGroup

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)

/-- **The triangular decomposition** of the even part. -/
theorem evenForm_eq_mul : Subalgebra.toSubmodule (evenForm k C t hC ht) =
    Subalgebra.toSubmodule (evenNegativePart k C t hC ht) * evenCartanPart k C t *
      Subalgebra.toSubmodule (positivePart k C t hC ht) :=
  DeConciniProcesi.evenForm_eq_mul hC ht

/-- **The even Cartan part** consists of the elements of the form that are Laurent polynomials in
the `K_i ^ 2` over the rational functions in `v`. -/
theorem form_inf_rationalEvenCartan :
    Subalgebra.toSubmodule (form k C t hC ht ⊓ UhB.rationalEvenCartan k C t) =
      evenCartanPart k C t :=
  DeConciniProcesi.form_inf_rationalEvenCartan hC ht

/-- **The basis**: along a longest word the products `(q; q)_m (q; q)_n F^(m) K_m K_{2 γ} E^(n)` are
a basis of the even part over the ring of Laurent polynomials in `v`. -/
theorem basis_evenForm {w : List I} (hw : C.IsLongestWord w) :
    LinearIndependent (UhB.integerRing k t)
        (fun p : (Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℤ) =>
          (pochhammer k C t w p.1 * pochhammer k C t w p.2.1) •
            (UhB.negDividedMonomial k C t w p.1 *
              (UhB.rootK k C t (∑ r, p.1 r • C.wordRoot w r + 2 • p.2.2) : UhB k C t) *
              UhB.posDividedMonomial k C t w p.2.1)) ∧
      Submodule.span (UhB.integerRing k t)
        (Set.range fun p : (Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℤ) =>
          (pochhammer k C t w p.1 * pochhammer k C t w p.2.1) •
            (UhB.negDividedMonomial k C t w p.1 *
              (UhB.rootK k C t (∑ r, p.1 r • C.wordRoot w r + 2 • p.2.2) : UhB k C t) *
              UhB.posDividedMonomial k C t w p.2.1)) =
        Subalgebra.toSubmodule (evenForm k C t hC ht) := by
  refine ⟨?_, (evenForm_eq_span hC ht hw).symm⟩
  refine (DeConciniProcesiSanity.basis_form hC ht hw).1.comp
    (fun p : (Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℤ) =>
      (p.1, ∑ r, p.1 r • C.wordRoot w r + 2 • p.2.2, p.2.1)) ?_
  rintro ⟨m, n, γ⟩ ⟨m', n', γ'⟩ h
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
  obtain ⟨h, rfl⟩ := Prod.ext_iff.1 h
  have h1 : γ = γ' := Finsupp.ext fun i => by
    have h2 := DFunLike.congr_fun (add_left_cancel h) i
    simpa using h2
  rw [h1]

/-- **Generators**: the even part contains the elements `(1 - q_i) E_i`, `(1 - q_i) F_i K_i` and
`K_i ^ 2`. -/
theorem generator_mem (i : I) :
    (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • UhB.E k C t i ∈ evenForm k C t hC ht ∧
      (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • (UhB.F k C t i * (UhB.K k C t i : UhB k C t)) ∈
        evenForm k C t hC ht ∧ (UhB.K k C t i : UhB k C t) ^ 2 ∈ evenForm k C t hC ht := by
  obtain ⟨h1, h2, h3⟩ := le_rationalEven (k := k) (C := C) (t := t)
  obtain ⟨hE, hF⟩ := DeConciniProcesiSanity.generator_mem hC ht i
  have hK := rootK_mem_form hC ht (Finsupp.single i 1)
  rw [UhB.rootK_lattice_single, zpow_one] at hK
  exact ⟨⟨hE.1, h3 hE.2⟩, ⟨hF.1, h1 hF.2⟩, pow_mem hK 2,
    RationalSubalgebraSanity.subset_rationalSubalgebra _ (Or.inl (Or.inl ⟨i, Or.inl rfl⟩))⟩

/-- **Not everything is even**: the elements `K_i` lie in the form, but not in its even part. -/
theorem K_notMem (i : I) : (UhB.K k C t i : UhB k C t) ∉ evenForm k C t hC ht := fun h =>
  RationalSubalgebraSanity.K_notMem_rationalEven hC ht i h.2

end Published3.DeConciniProcesiEvenFormSanity
