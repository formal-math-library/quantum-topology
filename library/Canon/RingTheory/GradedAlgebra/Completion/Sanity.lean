import Canon.RingTheory.GradedAlgebra.Completion
import Canon.RingTheory.GradedAlgebra.Completion.Basic.Sanity
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Tests for the graded completion of a graded algebra

* The product of the completion on elements with a single nonzero component: multiplying by a
  homogeneous element of degree `p` shifts degrees by `p`, and the product of homogeneous
  elements of degrees `p` and `q` is their product in `A`, placed in degree `p + q`. The product
  is bilinear over the scalars when the product of `A` is.
* `GradedAlgebra.Completion.ofAlgHom` sends a homogeneous element of degree `p` to the family
  with this one component, in degree `p`; it is injective and multiplicative, and for a unital
  graded algebra it preserves the unit and the scalars.
* The polynomials `ℚ[X]` graded by degree: the geometric series `g` satisfies `g = X g + 1`, it
  is not in the image of `ℚ[X]`, and it is the inverse of `1 - X` in the completion.
* The completion of the polynomials over `R`, with its product, is the ring of power series.
-/

namespace GradedAlgebra.CompletionSanity

open DirectSum

section Product

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMul 𝒜]

/-- Multiplying on the left by a homogeneous element of degree `p` shifts degrees by `p`: the
component of degree `n` of the product is `a * c (n - p)`, and zero below degree `p`. -/
theorem coe_homogeneous_mul_apply {p : ℕ} (a : 𝒜 p) (c : Completion 𝒜) (n : ℕ) :
    ((homogeneous p a * c) n : A) = if p ≤ n then (a : A) * c (n - p) else 0 := by
  rw [Completion.coe_mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (p, n - p)]
    · rw [coe_homogeneous_apply, if_pos rfl]
    · intro ij _ hne
      rw [coe_homogeneous_apply, if_neg, zero_mul]
      intro h1
      have h2 := Finset.mem_antidiagonal.1 ‹_›
      exact hne (Prod.ext h1 (by simp only; omega))
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.2 (by simp only; omega)) hmem
  · refine Finset.sum_eq_zero fun ij hij => ?_
    rw [coe_homogeneous_apply, if_neg, zero_mul]
    intro h1
    have h2 := Finset.mem_antidiagonal.1 hij
    omega

/-- The product of homogeneous elements of degrees `p` and `q` is their product in `A`, in this
order, placed in degree `p + q`. -/
theorem homogeneous_mul_homogeneous {p q : ℕ} (a : 𝒜 p) (b : 𝒜 q) :
    homogeneous p a * homogeneous q b =
      homogeneous (p + q) ⟨(a : A) * b, SetLike.mul_mem_graded a.2 b.2⟩ := by
  funext n
  apply Subtype.ext
  rw [coe_homogeneous_mul_apply, coe_homogeneous_apply, coe_homogeneous_apply]
  by_cases h : n = p + q
  · subst h
    simp
  · by_cases h1 : p ≤ n
    · rw [if_pos h1, if_neg (by omega), if_neg h, mul_zero]
    · rw [if_neg h1, if_neg h]

/-- Scalars move out of the first factor of a product when they do so in `A`. -/
theorem smul_mul [IsScalarTower R A A] (r : R) (a b : Completion 𝒜) :
    (r • a) * b = r • (a * b) :=
  smul_mul_assoc r a b

/-- Scalars move out of the second factor of a product when they do so in `A`. -/
theorem mul_smul [SMulCommClass R A A] (r : R) (a b : Completion 𝒜) :
    a * (r • b) = r • (a * b) :=
  mul_smul_comm r a b

end Product

section General

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMul 𝒜] [Decomposition 𝒜]

/-- A homogeneous element of degree `p` goes to the family whose only component is this element,
in degree `p`. -/
theorem ofAlgHom_coe {p : ℕ} (a : 𝒜 p) :
    Completion.ofAlgHom (R := R) (a : A) = homogeneous p a := by
  funext n
  rw [Completion.ofAlgHom_apply, decompose_coe]
  by_cases h : n = p
  · subst h
    rw [of_eq_same]
    exact (Pi.single_eq_same (M := fun n => 𝒜 n) n a).symm
  · exact (of_eq_of_ne (β := fun n => 𝒜 n) p n a h).trans
      (Pi.single_eq_of_ne (M := fun n => 𝒜 n) h a).symm

/-- The components of the image of a homogeneous element of degree `p`: the element itself in
degree `p`, and zero in every other degree. -/
theorem coe_ofAlgHom_coe_apply {p : ℕ} (a : 𝒜 p) (n : ℕ) :
    ((Completion.ofAlgHom (R := R) (a : A) n : 𝒜 n) : A) = if n = p then (a : A) else 0 := by
  rw [ofAlgHom_coe, coe_homogeneous_apply]

/-- The map to the completion is injective: an element is determined by its components. -/
theorem ofAlgHom_injective :
    Function.Injective (Completion.ofAlgHom : A →ₙₐ[R] Completion 𝒜) := by
  intro a b h
  refine (decompose 𝒜).injective (DFinsupp.ext fun n => ?_)
  exact congrFun h n

/-- The product of the completion extends the product of `A`. -/
theorem ofAlgHom_mul (a b : A) :
    Completion.ofAlgHom (R := R) (𝒜 := 𝒜) (a * b) =
      Completion.ofAlgHom a * Completion.ofAlgHom b :=
  map_mul _ a b

end General

section Unital

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [GradedAlgebra 𝒜]

/-- For a unital graded algebra the map to the completion preserves the unit. -/
theorem ofAlgHom_one : Completion.ofAlgHom (R := R) (𝒜 := 𝒜) (1 : A) = 1 := by
  funext n
  apply Subtype.ext
  rw [Completion.ofAlgHom_apply, Completion.coe_one_apply]
  split_ifs with h
  · exact h ▸ decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem
  · exact decompose_of_mem_ne 𝒜 SetLike.GradedOne.one_mem (Ne.symm h)

/-- For a unital graded algebra the map to the completion preserves the scalars. -/
theorem ofAlgHom_algebraMap (r : R) :
    Completion.ofAlgHom (R := R) (𝒜 := 𝒜) (algebraMap R A r) =
      algebraMap R (Completion 𝒜) r := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, ofAlgHom_one]

end Unital

section Polynomial

open AddMonoidAlgebra

/-- The geometric series satisfies `g = X g + 1`. -/
theorem geom_eq :
    geom = homogeneous 1 (monomial 1) * geom + homogeneous 0 (monomial 0) := by
  funext n
  apply Subtype.ext
  rw [Completion.add_apply, Submodule.coe_add, coe_homogeneous_mul_apply, coe_homogeneous_apply]
  rcases n with _ | n
  · simp [geom]
  · rw [if_pos (by omega), if_neg (by omega), add_zero]
    simp only [geom, monomial, Nat.add_sub_cancel]
    rw [single_mul_single, one_mul, add_comm]

/-- The geometric series is not the family of components of a polynomial: the completion of
`ℚ[X]` is strictly bigger than `ℚ[X]`. -/
theorem geom_notMem_range :
    geom ∉ Set.range (Completion.ofAlgHom :
      AddMonoidAlgebra ℚ ℕ →ₙₐ[ℚ] Completion (grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ))) := by
  rintro ⟨f, hf⟩
  classical
  set n := (decompose (grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ)) f).support.sup id + 1
    with hn
  have h0 : decompose (grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ)) f n = 0 := by
    by_contra hne
    have hmem := (DFinsupp.mem_support_iff).2 hne
    have hle : n ≤ _ := Finset.le_sup (f := id) hmem
    omega
  exact geom_apply_ne_zero n ((congrFun hf n).symm.trans h0)

/-- In the completion of `ℚ[X]` the geometric series is the inverse of `1 - X`. -/
theorem ofAlgHom_one_sub_X_mul_geom :
    (Completion.ofAlgHom (R := ℚ) (1 - single 1 1 : AddMonoidAlgebra ℚ ℕ) :
      Completion (grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ))) * geom = 1 := by
  have h1 : (Completion.ofAlgHom (R := ℚ) (single 1 1 : AddMonoidAlgebra ℚ ℕ) :
      Completion (grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ))) =
      homogeneous 1 (monomial 1) := ofAlgHom_coe (monomial 1)
  have h2 : (1 : Completion (grade ℚ : ℕ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ))) =
      homogeneous 0 (monomial 0) := by
    rw [← ofAlgHom_one (R := ℚ)]
    exact ofAlgHom_coe (monomial 0)
  rw [map_sub, sub_mul, ofAlgHom_one, one_mul, h1, sub_eq_iff_eq_add, h2, add_comm]
  exact geom_eq

end Polynomial

section PowerSeries

open AddMonoidAlgebra

variable (R : Type*) [CommSemiring R]

theorem eq_single_of_mem_grade {n : ℕ} (a : grade R n) :
    (a : AddMonoidAlgebra R ℕ) = single n ((a : AddMonoidAlgebra R ℕ).coeff n) := by
  obtain ⟨r, hr⟩ := (mem_grade_iff' R n _).1 a.2
  have h : (a : AddMonoidAlgebra R ℕ) = single n r := hr.symm
  rw [h, coeff_single, Finsupp.single_eq_same]

/-- The completion of the polynomials over `R`, graded by degree, is the ring of power series:
taking the coefficient of `Xⁿ` in the component of degree `n` is an isomorphism of rings. -/
theorem exists_ringEquiv_powerSeries :
    ∃ e : Completion (grade R : ℕ → Submodule R (AddMonoidAlgebra R ℕ)) ≃+* PowerSeries R,
      ∀ a n, PowerSeries.coeff n (e a) = (a n : AddMonoidAlgebra R ℕ).coeff n := by
  refine ⟨{ toFun := fun a => PowerSeries.mk fun n => (a n : AddMonoidAlgebra R ℕ).coeff n
            invFun := fun f n => ⟨single n (PowerSeries.coeff n f), single_mem_grade n _⟩
            left_inv := fun a => funext fun n => Subtype.ext ?_
            right_inv := fun f => PowerSeries.ext fun n => ?_
            map_mul' := fun a b => PowerSeries.ext fun n => ?_
            map_add' := fun a b => PowerSeries.ext fun n => ?_ }, fun a n => ?_⟩
  · simp only [PowerSeries.coeff_mk]
    exact (eq_single_of_mem_grade R (a n)).symm
  · simp only [PowerSeries.coeff_mk, coeff_single, Finsupp.single_eq_same]
  · rw [PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk, Completion.coe_mul_apply, coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [eq_single_of_mem_grade R (a ij.1), eq_single_of_mem_grade R (b ij.2), single_mul_single,
      Finset.mem_antidiagonal.1 hij]
    simp only [coeff_single, Finsupp.single_eq_same]
  · simp only [PowerSeries.coeff_mk, map_add, Completion.add_apply, Submodule.coe_add, coeff_add,
      Finsupp.add_apply]
  · exact PowerSeries.coeff_mk n fun n => (a n : AddMonoidAlgebra R ℕ).coeff n

end PowerSeries

end GradedAlgebra.CompletionSanity
