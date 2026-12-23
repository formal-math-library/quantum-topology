import Canon.Topology.VectorBundle.Classical.Operations
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# The complex conjugate of a von Neumann algebra

The complex conjugate `M̄` of an algebra of operators has the same elements, addition,
multiplication, adjoint and topology, and the scalar `c` acts on it as `conj c` acts on `M`. For a
von Neumann algebra on `H` it is realised on the conjugate Hilbert space `H̄`: every operator of
`H` is, as a map, an operator of `H̄`.

## Main definitions

* the inner product of the conjugate Hilbert space `ConjugateSpace H`;
* `ContinuousLinearMap.conjugateSpaceEquiv`: an operator of `H` as an operator of `H̄`;
* `VonNeumannAlgebra.complexConjugate M`: the complex conjugate of `M`.
-/

universe u

open scoped ComplexConjugate

namespace ConjugateSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inner product of `H̄` is that of `H` with its two arguments exchanged. -/
noncomputable instance : InnerProductSpace ℂ (ConjugateSpace H) where
  inner x y := inner ℂ (toConj.symm y) (toConj.symm x)
  norm_sq_eq_re_inner x := (norm_sq_eq_re_inner (𝕜 := ℂ) (toConj.symm x) :)
  conj_inner_symm x y := inner_conj_symm (toConj.symm y) (toConj.symm x)
  add_left x y z := inner_add_right (toConj.symm z) (toConj.symm x) (toConj.symm y)
  smul_left x y c := inner_smul_right (toConj.symm y) (toConj.symm x) (conj c)

instance [CompleteSpace H] : CompleteSpace (ConjugateSpace H) := ‹CompleteSpace H›

end ConjugateSpace

namespace ContinuousLinearMap

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator of `H` as an operator of the conjugate space `H̄`: the same map, which is linear
there too. This is an isomorphism of rings and is conjugate-linear. -/
noncomputable def conjugateSpaceEquiv :
    (H →L[ℂ] H) ≃+* (ConjugateSpace H →L[ℂ] ConjugateSpace H) where
  toFun T :=
    { toFun := fun x => ConjugateSpace.toConj (T (ConjugateSpace.toConj.symm x))
      map_add' := fun x y => T.map_add _ _
      map_smul' := fun c x => T.map_smul (conj c) _
      cont := T.continuous }
  invFun S :=
    { toFun := fun x => ConjugateSpace.toConj.symm (S (ConjugateSpace.toConj x))
      map_add' := fun x y => S.map_add _ _
      map_smul' := fun c x => by
        have h := S.map_smul (conj c) (ConjugateSpace.toConj x)
        change S (ConjugateSpace.toConj ((conj (conj c)) • x)) =
          ConjugateSpace.toConj ((conj (conj c)) • ConjugateSpace.toConj.symm (S _)) at h
        rw [Complex.conj_conj] at h
        exact congrArg ConjugateSpace.toConj.symm h
      cont := S.continuous }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable {H} [CompleteSpace H]

/-- Taking the adjoint commutes with passing to the conjugate space. -/
theorem conjugateSpaceEquiv_star (T : H →L[ℂ] H) :
    star (conjugateSpaceEquiv H T) = conjugateSpaceEquiv H (star T) := by
  rw [star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  exact (adjoint_inner_right T (ConjugateSpace.toConj.symm y) (ConjugateSpace.toConj.symm x) :)

end ContinuousLinearMap

namespace VonNeumannAlgebra

open ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complex conjugate `M̄` of the von Neumann algebra `M` on `H`: the operators of `M`, seen
on the conjugate Hilbert space `H̄`. Addition, multiplication, adjoint and norm are those of `M`,
and a scalar `c` acts on `M̄` as `conj c` on `M`.

See more: jones-morrison-snyder-index-5 p.19 -/
noncomputable def complexConjugate (M : VonNeumannAlgebra H) :
    VonNeumannAlgebra (ConjugateSpace H) where
  carrier := conjugateSpaceEquiv H '' (M : Set (H →L[ℂ] H))
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, map_mul _ a b⟩
  one_mem' := ⟨1, one_mem M, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, map_add _ a b⟩
  zero_mem' := ⟨0, zero_mem M, map_zero _⟩
  algebraMap_mem' c := ⟨algebraMap ℂ (H →L[ℂ] H) (conj c),
    M.toStarSubalgebra.algebraMap_mem (conj c), rfl⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, star_mem ha, (conjugateSpaceEquiv_star a).symm⟩
  centralizer_centralizer' := by
    have h : ∀ S : Set (H →L[ℂ] H),
        Set.centralizer (conjugateSpaceEquiv H '' S) = conjugateSpaceEquiv H '' S.centralizer := by
      intro S
      ext T
      obtain ⟨a, rfl⟩ := (conjugateSpaceEquiv H).surjective T
      simp [Set.mem_centralizer_iff, ← map_mul]
    change Set.centralizer (Set.centralizer _) = _
    rw [h, h]
    exact congrArg _ M.centralizer_centralizer'

end VonNeumannAlgebra
