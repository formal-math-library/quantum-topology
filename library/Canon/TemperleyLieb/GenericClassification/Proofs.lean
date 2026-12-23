import Canon.TemperleyLieb.GenericClassification.Statements
import Canon.Lemmas.BMW.GenericSemisimple
import Canon.Lemmas.Hecke.BraidQuotientSemisimple
import Canon.Lemmas.TemperleyLieb.GenericClassification
import Canon.Lemmas.AlgebraicSet.ProperZeroLocus
import Canon.Lemmas.TensorCat.SimpleClassModule

/-!
# Generic semisimplicity of the Birman–Murakami–Wenzl, Hecke and Temperley–Lieb algebras: proof
-/

/-- The zero locus of an ideal is the set of common zeros of its elements, which shows that it
is an algebraic set. -/
theorem MvPolynomial.zeroLocus_eq_setOf {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.zeroLocus K I =
      {x | ∀ p ∈ (I : Set (MvPolynomial σ K)), MvPolynomial.eval x p = 0} := by
  ext x
  simp

/-- The Birman–Murakami–Wenzl, Hecke and Temperley–Lieb algebras are semisimple for generic
parameters, and their simple modules are labelled by partitions.

Route: the source (Ohtsuki's problem list, §6.3) states the result without proof and refers to
Murakami and to Birman and Wenzl for an analysis of the Birman–Murakami–Wenzl algebra; no lemma is
cited there, so each of the three conjuncts has a lemma of this library, all three by one principle.
Deformation (`RegularTrace.exists_forall_isSemisimpleRing_and_finrank_center`): in a family of
algebras with a basis over a ring of parameters, if one fibre is semisimple then all fibres outside
the zeros of one function are semisimple and their centres have the same dimension; over `ℂ` the
dimension of the centre counts the simple modules (`SimpleCount.exists_simple_family`).
Temperley–Lieb algebra: `TemperleyLiebB.exists_polynomial_classification`, the family over `ℂ[X]` on
the basis of diagrams, with the fibre at loop value `2 + 1 / 2` semisimple by the Jones–Wenzl
idempotents (`TemperleyLiebB.isSemisimpleRing_and_standardModule`). Hecke algebra:
`Hecke.BraidQuotient.generic_semisimple_classification`, by the isomorphism of the quotient of the
algebra of braids at `A ≠ 0` with the Hecke algebra of parameter `q = A ^ 4`, a family over `ℂ[X]`
whose fibre at `q = 1` is the group algebra of the symmetric group (Maschke's theorem; the conjugacy
classes are the partitions of `n`). Birman–Murakami–Wenzl algebra:
`BMWAlgebraB.generic_semisimple_classification`. Its good fibres are the parameters
`(-i q ^ (2 m), i (q - q⁻¹))` of the tensor representations of the odd orthogonal braiding data, for
real `q > 1` and `n ≤ m` (`BMW.isSemisimpleRing_and_finrank_center_of_real`): there Wenzl's
induction on the tower (`BMWAlgebraB.injective_of_tower`, with the lemma on the ideal of a basic
construction `SandwichIdeal.eq_zero_of_mem_span_mul_mul_of_map_eq_zero`) shows that the tensor
representations are injective, their images are closed under adjoints for a positive definite form
(`BMW.isSemisimpleRing_of_rep_injective`), and the centre of the algebra on `k + 2` strands is the
sum of the centres of its Hecke quotient and of the algebra on `k` strands
(`BMWAlgebraB.finrank_center_of_tower`, by `CornerCenter.finrank_center_eq_add_of_corner`). These
points are dense for polynomials (`BMW.exists_eval_ne_zero_of_infinite`), the algebra is generically
free over its ring of parameters, and the deformation principle gives the polynomial
(`BMWAlgebraB.generic_semisimple_classification_of_dense`).
Departures: Birman and Wenzl work over the field of fractions of the ring of parameters, with Jones'
basic construction, and Wenzl obtains semisimplicity from the nondegeneracy of the Markov trace,
computed from its weights, at all parameters that are not roots of unity; here the trace is positive
at the points of the tensor representations only, and the deformation principle carries
semisimplicity and the count of simple modules to the complement of the zeros of a polynomial, which
is not made explicit. The simple modules are counted, by the dimension of the centre, and are not
constructed from partitions. The three lemmas give a nonzero polynomial each; the proper algebraic
subset of the statement is the zero locus of the ideal that it spans
(`MvPolynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero`,
`Polynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero`). Each lemma gives a family of simple modules
indexed by the partitions, without repetition and containing a copy of every simple module;
`TensorCat.nonempty_equiv_simpleClass_moduleCat` turns such a complete list into the bijection with
the isomorphism classes of simple modules. -/
theorem generic_semisimple_classification_bmw_hecke_temperleyLieb_proved.{v} (n : ℕ) :
    (∃ Z : Set (Fin 2 → ℂ), AffineVariety.IsAlgebraicSet Z ∧ Z ≠ Set.univ ∧
      ∀ l m : ℂˣ, ![(l : ℂ), (m : ℂ)] ∉ Z →
        IsSemisimpleRing (BMWAlgebraB ℂ l m n) ∧
        Nonempty ((Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k)) ≃
          TensorCat.SimpleClass (ModuleCat.{v} (BMWAlgebraB ℂ l m n)))) ∧
    (∃ Z : Set (Fin 1 → ℂ), AffineVariety.IsAlgebraicSet Z ∧ Z ≠ Set.univ ∧
      ∀ A : ℂ, ![A] ∉ Z →
        IsSemisimpleRing (Hecke.BraidQuotient A n) ∧
        Nonempty (Nat.Partition n ≃
          TensorCat.SimpleClass (ModuleCat.{v} (Hecke.BraidQuotient A n)))) ∧
    (∃ Z : Set (Fin 1 → ℂ), AffineVariety.IsAlgebraicSet Z ∧ Z ≠ Set.univ ∧
      ∀ τ : ℂ, ![τ] ∉ Z →
        IsSemisimpleRing (TemperleyLiebB.TL ℂ τ n) ∧
        Nonempty ({μ : Nat.Partition n // Multiset.card μ.parts ≤ 2} ≃
          TensorCat.SimpleClass (ModuleCat.{v} (TemperleyLiebB.TL ℂ τ n)))) := by
  obtain ⟨f₁, hf₁, h₁⟩ := BMWAlgebraB.generic_semisimple_classification n
  obtain ⟨f₂, hf₂, h₂⟩ := Hecke.BraidQuotient.generic_semisimple_classification n
  obtain ⟨f₃, hf₃, h₃⟩ := TemperleyLiebB.exists_polynomial_classification n
  obtain ⟨I₁, hI₁, g₁⟩ := MvPolynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero hf₁
  obtain ⟨I₂, hI₂, g₂⟩ := Polynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero hf₂
  obtain ⟨I₃, hI₃, g₃⟩ := Polynomial.exists_ideal_zeroLocus_ne_univ_of_ne_zero hf₃
  refine ⟨⟨_, ⟨I₁, MvPolynomial.zeroLocus_eq_setOf I₁⟩, hI₁, fun l m h => ?_⟩,
    ⟨_, ⟨I₂, MvPolynomial.zeroLocus_eq_setOf I₂⟩, hI₂, fun A h => ?_⟩,
    ⟨_, ⟨I₃, MvPolynomial.zeroLocus_eq_setOf I₃⟩, hI₃, fun τ h => ?_⟩⟩
  · obtain ⟨hss, V, a, b, c⟩ := h₁ l m (g₁ _ h)
    exact ⟨hss, TensorCat.nonempty_equiv_simpleClass_moduleCat.{v} V a b c⟩
  · obtain ⟨hss, V, a, b, c⟩ := h₂ A (g₂ A h)
    exact ⟨hss, TensorCat.nonempty_equiv_simpleClass_moduleCat.{v} V a b c⟩
  · obtain ⟨hss, V, a, b, c⟩ := h₃ τ (g₃ τ h)
    exact ⟨hss, TensorCat.nonempty_equiv_simpleClass_moduleCat.{v} V a b c⟩
