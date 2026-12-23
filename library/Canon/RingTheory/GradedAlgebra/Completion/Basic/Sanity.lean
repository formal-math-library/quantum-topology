import Canon.RingTheory.GradedAlgebra.Completion
import Canon.RingTheory.GradedAlgebra.Completion.Basic
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Tests for the graded completion

* The completion is the full product of the homogeneous parts: every family `x` with
  `x n ∈ 𝒜 n` is the family of components of exactly one element, and the module operations are
  those of each degree.
* The polynomials `ℚ[X]`, graded by degree: the geometric series `1 + X + X² + ⋯` is an element
  of the completion all of whose components are nonzero, so the completion is bigger than the
  direct sum of the homogeneous parts.
* Over a field the completion is the product of the homogeneous parts of a graded vector space.
* The inclusion of `A = ⨁ n, 𝒜 n` sends every element to the family of its homogeneous
  components; it is injective and its image consists of the families with finitely many nonzero
  components.
* The completion of a graded algebra, with the product of
  `Canon.RingTheory.GradedAlgebra.Completion`: the component of degree `n` of a product is the
  sum of the `a_p * b_q` over `p + q = n`, the product extends that of `A`, and the square of
  the geometric series is `1 + 2 X + 3 X² + ⋯`.
* A linear map that preserves degrees extends degreewise to the completions, in one way; so
  does the coproduct of a graded coalgebra, to a map into the completion of `A ⊗ A` with its
  tensor grading. For the deconcatenation coproduct of `ℚ[X]` the coproduct of the geometric
  series is computed.
-/

namespace GradedAlgebra.CompletionSanity

section General

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] {𝒜 : ℕ → Submodule R A}

/-- Every family `x` with `x n ∈ 𝒜 n` for all `n` is the family of components of exactly one
element of the completion. -/
theorem existsUnique_proj_eq (x : ℕ → A) (hx : ∀ n, x n ∈ 𝒜 n) :
    ∃! a : Completion 𝒜, ∀ n, Completion.proj n a = x n :=
  ⟨fun n => ⟨x n, hx n⟩, fun _ => rfl, fun _ hb => funext fun n => Subtype.ext (hb n)⟩

/-- The component of degree `n` of an element of the completion lies in `𝒜 n`. -/
theorem proj_mem (a : Completion 𝒜) (n : ℕ) : Completion.proj n a ∈ 𝒜 n :=
  (a n).2

/-- Sums and scalar multiples are formed in each degree. -/
theorem proj_add_smul (r : R) (a b : Completion 𝒜) (n : ℕ) :
    Completion.proj n (a + r • b) =
      Completion.proj n a + r • Completion.proj n b := rfl

/-- The element of the completion whose component of degree `p` is `a`, the others being zero. -/
def homogeneous (p : ℕ) (a : 𝒜 p) : Completion 𝒜 := Pi.single p a

/-- The components of the element with the single component `a` in degree `p`. -/
theorem coe_homogeneous_apply {p : ℕ} (a : 𝒜 p) (n : ℕ) :
    (homogeneous p a n : A) = if n = p then (a : A) else 0 := by
  by_cases h : n = p
  · subst h
    simp [homogeneous]
  · simp [homogeneous, h]

end General

section Polynomial

open AddMonoidAlgebra

/-- The monomial `Xⁿ` of the polynomials `ℚ[X]`, here the monoid algebra of `ℕ`, as an element
of the part of degree `n`. -/
noncomputable def monomial (n : ℕ) : grade ℚ n :=
  ⟨single n 1, single_mem_grade n 1⟩

/-- The geometric series `1 + X + X² + ⋯` in the completion of the polynomials graded by
degree. -/
noncomputable def geom : Completion (grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ)) :=
  fun n => monomial n

/-- The component of degree `n` of the geometric series is `Xⁿ`. -/
theorem proj_geom (n : ℕ) : Completion.proj n geom = single n 1 := rfl

/-- Every component of the geometric series is nonzero: an element of the completion need not
have finitely many nonzero components, as the elements of the direct sum do. -/
theorem geom_apply_ne_zero (n : ℕ) : geom n ≠ 0 := by
  intro h
  have h1 : (single n (1 : ℚ) : AddMonoidAlgebra ℚ ℕ) = 0 := congrArg Subtype.val h
  rw [single_eq_zero] at h1
  exact one_ne_zero h1

end Polynomial

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- For a graded vector space over a field the completion is the product of its homogeneous
parts. -/
theorem completion_eq_pi (𝒜 : ℕ → Submodule k V) : Completion 𝒜 = ((n : ℕ) → 𝒜 n) := rfl

end Field

section Inclusion

open DirectSum

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] {𝒜 : ℕ → Submodule R A}
  [Decomposition 𝒜]

/-- The inclusion of `A` in its completion sends every element, a finite sum of homogeneous
elements, to the family of its homogeneous components. -/
theorem proj_of (a : A) (n : ℕ) :
    Completion.proj n (Completion.of (𝒜 := 𝒜) a) = decompose 𝒜 a n :=
  rfl

/-- The inclusion of `A` in its completion is injective. -/
theorem of_injective : Function.Injective (Completion.of : A →ₗ[R] Completion 𝒜) := by
  intro a b h
  exact (decompose 𝒜).injective (DFinsupp.ext fun n => congrFun h n)

/-- The image of `A` in its completion consists of the families with finitely many nonzero
components. -/
theorem range_of :
    Set.range (Completion.of : A →ₗ[R] Completion 𝒜) = {a | {n | a n ≠ 0}.Finite} := by
  classical
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    refine (decompose 𝒜 x).support.finite_toSet.subset fun n hn => ?_
    exact Finset.mem_coe.2 (DFinsupp.mem_support_iff.2 hn)
  · intro ha
    refine ⟨∑ n ∈ ha.toFinset, (a n : A), funext fun m => ?_⟩
    rw [Completion.of_apply, decompose_sum, DFinsupp.finsetSum_apply]
    simp only [decompose_coe]
    by_cases hm : a m = 0
    · rw [hm]
      refine Finset.sum_eq_zero fun n hn => ?_
      refine of_eq_of_ne (β := fun n => 𝒜 n) n m (a n) ?_
      rintro rfl
      exact (Set.Finite.mem_toFinset ha).1 hn hm
    · rw [Finset.sum_eq_single m]
      · exact of_eq_same (β := fun n => 𝒜 n) m (a m)
      · intro n _ hne
        exact of_eq_of_ne (β := fun n => 𝒜 n) n m (a n) hne.symm
      · intro hmem
        exact absurd ((Set.Finite.mem_toFinset ha).2 hm) hmem

end Inclusion

section Algebra

open DirectSum

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMul 𝒜]

/-- The product of the completion of a graded algebra is given degreewise: the component of
degree `n` of `a * b` is the finite sum of the products `a_p * b_q` over `p + q = n`. -/
theorem proj_mul (a b : Completion 𝒜) (n : ℕ) :
    Completion.proj n (a * b) =
      ∑ ij ∈ Finset.antidiagonal n, Completion.proj ij.1 a * Completion.proj ij.2 b :=
  rfl

/-- The product of the completion extends the product of `A`. -/
theorem of_mul_of [Decomposition 𝒜] (a b : A) :
    Completion.of (𝒜 := 𝒜) (a * b) = Completion.of a * Completion.of b :=
  Completion.of_mul a b

end Algebra

section PolynomialProduct

open AddMonoidAlgebra

/-- A computed product with infinitely many nonzero terms: in the completion of the polynomials
`ℚ[X]` the square of the geometric series `1 + X + X² + ⋯` has the component `(n + 1) Xⁿ` in
degree `n`. -/
theorem proj_geom_mul_geom (n : ℕ) :
    Completion.proj n (geom * geom) = single n ((n : ℚ) + 1) := by
  rw [proj_mul]
  have h : ∀ ij ∈ Finset.antidiagonal n,
      Completion.proj ij.1 geom * Completion.proj ij.2 geom =
        (single n (1 : ℚ) : AddMonoidAlgebra ℚ ℕ) := by
    intro ij hij
    rw [proj_geom, proj_geom, single_mul_single, mul_one, Finset.mem_antidiagonal.1 hij]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.Nat.card_antidiagonal,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_single', mul_one, Nat.cast_add, Nat.cast_one]

end PolynomialProduct

section Coalgebra

open TensorProduct

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B}

/-- A linear map `f : A → B` that carries `𝒜 n` into `ℬ n` for every `n` extends to the
completions in exactly one way computed degreewise: `(a n) ↦ (f (a n))`. -/
theorem existsUnique_linearMap_proj_eq (f : A →ₗ[R] B) (hf : ∀ n, ∀ a ∈ 𝒜 n, f a ∈ ℬ n) :
    ∃! g : Completion 𝒜 →ₗ[R] Completion ℬ,
      ∀ a n, Completion.proj n (g a) = f (Completion.proj n a) := by
  refine ⟨{ toFun := fun a n => ⟨f (a n), hf n _ (a n).2⟩
            map_add' := fun a b => funext fun n => Subtype.ext ?_
            map_smul' := fun r a => funext fun n => Subtype.ext ?_ }, fun _ _ => rfl, ?_⟩
  · exact map_add f (a n : A) (b n)
  · exact map_smul f r (a n : A)
  · intro g hg
    refine LinearMap.ext fun a => funext fun n => Subtype.ext ?_
    exact hg a n

/-- The part of degree `n` of the tensor square `A ⊗ A` of a graded module: the sum of the
images of the `𝒜 p ⊗ 𝒜 q` with `p + q = n`. -/
def tensorGrading (𝒜 : ℕ → Submodule R A) (n : ℕ) : Submodule R (A ⊗[R] A) :=
  ⨆ ij ∈ Finset.antidiagonal n,
    LinearMap.range (TensorProduct.map (𝒜 ij.1).subtype (𝒜 ij.2).subtype)

/-- The coproduct `Δ` of a graded coalgebra, carrying `𝒜 n` into the part of degree `n` of
`A ⊗ A`, extends to a map from the completion of `A` to the completion of `A ⊗ A` with its
tensor grading, by `Δ ((a n)) = (Δ (a n))`. -/
theorem existsUnique_comul_proj_eq [Coalgebra R A]
    (hΔ : ∀ n, ∀ a ∈ 𝒜 n, Coalgebra.comul (R := R) a ∈ tensorGrading 𝒜 n) :
    ∃! Δ' : Completion 𝒜 →ₗ[R] Completion (tensorGrading 𝒜),
      ∀ a n, Completion.proj n (Δ' a) = Coalgebra.comul (R := R) (Completion.proj n a) :=
  existsUnique_linearMap_proj_eq Coalgebra.comul hΔ

end Coalgebra

section Deconcatenation

open AddMonoidAlgebra TensorProduct

/-- The deconcatenation coproduct of the polynomials `ℚ[X]`, as a linear map:
`Xⁿ ↦ ∑ X^p ⊗ X^q` over `p + q = n`. -/
noncomputable def deconcat :
    AddMonoidAlgebra ℚ ℕ →ₗ[ℚ] AddMonoidAlgebra ℚ ℕ ⊗[ℚ] AddMonoidAlgebra ℚ ℕ :=
  (Finsupp.lsum ℚ fun n => LinearMap.toSpanSingleton ℚ _
    (∑ ij ∈ Finset.antidiagonal n, single ij.1 (1 : ℚ) ⊗ₜ[ℚ] single ij.2 (1 : ℚ))) ∘ₗ
    (coeffLinearEquiv ℚ).toLinearMap

/-- The deconcatenation coproduct on the monomials. -/
theorem deconcat_single (n : ℕ) (r : ℚ) :
    deconcat (single n r) =
      r • ∑ ij ∈ Finset.antidiagonal n, single ij.1 (1 : ℚ) ⊗ₜ[ℚ] single ij.2 (1 : ℚ) := by
  simp [deconcat]

/-- The deconcatenation coproduct carries the polynomials of degree `n` into the part of degree
`n` of the tensor square. -/
theorem deconcat_mem (n : ℕ) (a : AddMonoidAlgebra ℚ ℕ) (ha : a ∈ grade ℚ n) :
    deconcat a ∈ tensorGrading (grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ)) n := by
  obtain ⟨r, rfl⟩ := (mem_grade_iff' ℚ n a).1 ha
  rw [lsingle_apply, deconcat_single]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ij hij => ?_)
  refine Submodule.mem_iSup_of_mem ij (Submodule.mem_iSup_of_mem hij ?_)
  exact ⟨⟨single ij.1 1, single_mem_grade _ _⟩ ⊗ₜ ⟨single ij.2 1, single_mem_grade _ _⟩, rfl⟩

/-- The deconcatenation coproduct of `ℚ[X]` extends to the completion, and the coproduct of the
geometric series `1 + X + X² + ⋯` has the component `∑ X^p ⊗ X^q`, over `p + q = n`, in degree
`n`. -/
theorem exists_deconcat_extension :
    ∃ Δ' : Completion (grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ)) →ₗ[ℚ]
        Completion (tensorGrading (grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ))),
      (∀ a n, Completion.proj n (Δ' a) = deconcat (Completion.proj n a)) ∧
        ∀ n, Completion.proj n (Δ' geom) =
          ∑ ij ∈ Finset.antidiagonal n, single ij.1 (1 : ℚ) ⊗ₜ[ℚ] single ij.2 (1 : ℚ) := by
  obtain ⟨Δ', h, -⟩ := existsUnique_linearMap_proj_eq deconcat deconcat_mem
  exact ⟨Δ', h, fun n => by rw [h, proj_geom, deconcat_single, one_smul]⟩

end Deconcatenation

end GradedAlgebra.CompletionSanity
