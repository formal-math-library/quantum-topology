/-
Complete contractions of tensors by a bilinear form.
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Complete contractions by a bilinear form

A bilinear form on a module and a perfect matching of `n` points give a multilinear form in `n`
vectors: the product of the values of the form on the matched vectors. The first fundamental theorem
of invariant theory says that these span the invariant multilinear forms of the orthogonal and of
the symplectic groups.

## Main definitions

* `Published2.InvariantTheory.PerfectMatching ι`: the partitions of `ι` into pairs.
* `Published2.InvariantTheory.contraction B σ`: the complete contraction of the matching `σ`.
* `Published2.InvariantTheory.contractionSpan B ι`: the span of the complete contractions.
-/

namespace Published2.InvariantTheory

/-- A **perfect matching** of the points of `ι`: a partition of `ι` into pairs, given by the map
that exchanges the two points of each pair.

See more: egno-tensor-categories p.326 -/
@[ext]
structure PerfectMatching (ι : Type*) where
  /-- The other point of the pair of a point. -/
  partner : ι → ι
  /-- The partner of the partner of a point is the point. -/
  involutive : Function.Involutive partner
  /-- No point is its own partner. -/
  partner_ne : ∀ i, partner i ≠ i

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [LinearOrder ι] [Fintype ι]

/-- As a function of one of the vectors the product over the pairs is linear. -/
private theorem exists_linearMap [DecidableEq ι] (B : LinearMap.BilinForm R M)
    (σ : PerfectMatching ι) (v : ι → M) (j : ι) : ∃ φ : M →ₗ[R] R, ∀ x,
      ∏ i with i < σ.partner i,
        B (Function.update v j x i) (Function.update v j x (σ.partner i)) = φ x := by
  obtain ⟨σ, hσ, hne⟩ := σ
  dsimp only
  rcases lt_or_gt_of_ne (hne j) with h | h
  · have hj : σ j ∈ Finset.univ.filter fun i => i < σ i := by simpa [hσ j] using h
    refine ⟨(∏ i ∈ (Finset.univ.filter fun i => i < σ i).erase (σ j), B (v i) (v (σ i))) •
      B (v (σ j)), fun x => ?_⟩
    rw [← Finset.mul_prod_erase _ _ hj, hσ j, Function.update_self,
      Function.update_of_ne (hne j), LinearMap.smul_apply, smul_eq_mul, mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i hi => ?_)
    obtain ⟨hi1, hi2⟩ := Finset.mem_erase.1 hi
    have h1 : i ≠ j := by
      rintro rfl
      exact lt_asymm h (Finset.mem_filter.1 hi2).2
    have h2 : σ i ≠ j := by
      rintro rfl
      exact hi1 (hσ i).symm
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
  · have hj : j ∈ Finset.univ.filter fun i => i < σ i := by simpa using h
    refine ⟨(∏ i ∈ (Finset.univ.filter fun i => i < σ i).erase j, B (v i) (v (σ i))) •
      B.flip (v (σ j)), fun x => ?_⟩
    rw [← Finset.mul_prod_erase _ _ hj, Function.update_self,
      Function.update_of_ne (hne j), LinearMap.smul_apply, smul_eq_mul, mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i hi => ?_)
    obtain ⟨hi1, hi2⟩ := Finset.mem_erase.1 hi
    have h2 : σ i ≠ j := by
      rintro rfl
      rw [hσ i] at h
      exact lt_asymm h (Finset.mem_filter.1 hi2).2
    rw [Function.update_of_ne hi1, Function.update_of_ne h2]

/-- The **complete contraction** of a perfect matching `σ` of the points `ι` by a bilinear form `B`:
the multilinear form that sends the vectors `v i` to the product of the values `B (v i) (v j)` over
the pairs `{i, j}` of the matching.

Original citation: Weyl, The Classical Groups.
See more: Lehrer, Zhang, The Brauer category and invariant theory, arXiv:1207.5889, Theorem 4.1, (4.1);
Goldberg, Jerrum, Inapproximability of the Tutte polynomial, arXiv:cs/0605140, (4.1).
Convention: in each pair the smaller point stands in the first place of `B`; for a symmetric form this does not matter, for an alternating one it fixes the sign. -/
def contraction (B : LinearMap.BilinForm R M) (σ : PerfectMatching ι) :
    MultilinearMap R (fun _ : ι => M) R where
  toFun v := ∏ i with i < σ.partner i, B (v i) (v (σ.partner i))
  map_update_add' v j x y := by
    obtain ⟨φ, hφ⟩ := exists_linearMap B σ v j
    simp only [hφ, map_add]
  map_update_smul' v j c x := by
    obtain ⟨φ, hφ⟩ := exists_linearMap B σ v j
    simp only [hφ, map_smul]

/-- The **span of the complete contractions** by a bilinear form `B` in the multilinear forms in the
vectors `v i`, with `i` in `ι`. By the first fundamental theorem these are, for a nondegenerate
symmetric or alternating form on a complex vector space of finite dimension, all multilinear forms
that the isometry group of `B` leaves invariant.

See more: egno-tensor-categories p.326.
Original citation: Weyl, The Classical Groups.
See more: Lehrer, Zhang, The Brauer category and invariant theory, arXiv:1207.5889, Theorem 4.1.
Convention: the usual space of homomorphisms between two tensor powers is read as that of the multilinear forms, all points on one side. -/
def contractionSpan (B : LinearMap.BilinForm R M) (ι : Type*) [LinearOrder ι] [Fintype ι] :
    Submodule R (MultilinearMap R (fun _ : ι => M) R) :=
  Submodule.span R (Set.range (contraction B))

end Published2.InvariantTheory
