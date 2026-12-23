import Mathlib.Algebra.Algebra.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Polynomial.Basic

namespace FiniteDimensionalAlgebraAgreement

open Polynomial

/-- Over a field `k` and a nontrivial ring `A`, a Mathlib `Algebra k A` is exactly a `k`-algebra
in the textbook sense: its structure map `algebraMap k A` is an injective ring map whose
range lies in the centre of `A`; conversely every ring map `f : k →+* A` with range in the centre
of `A` is the structure map of some `Algebra k A`.
Original citation: Milne, Class Field Theory, Ch. IV.
See more: Stacks Project, Tag 073Y and Tag 073Z; Edixhoven, van der Geer and Moonen, Abelian
Varieties, (A.4).
Catalogue: nt-def-finite-dimensional-algebra-over-a-field. -/
theorem algebra_agreement (k A : Type*) [Field k] [Ring A] [Nontrivial A] [Algebra k A] :
    (Function.Injective (algebraMap k A) ∧ Set.range (algebraMap k A) ⊆ Set.center A) ∧
      ∀ f : k →+* A, Set.range f ⊆ Set.center A →
        ∃ _ : Algebra k A, algebraMap k A = f := by
  refine ⟨⟨(algebraMap k A).injective, ?_⟩, fun f hf => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact Semigroup.mem_center_iff.mpr fun x => (Algebra.commutes c x).symm
  · refine ⟨f.toAlgebra' fun c x => ?_, rfl⟩
    exact (Semigroup.mem_center_iff.mp (hf ⟨c, rfl⟩) x).symm

/-- The `Algebra k A` structures on a ring `A` are in bijection with the ring maps `k →+* A`
whose range lies in the centre of `A`, by sending an algebra to its structure map: an algebra
structure is nothing more than a ring map of `k` into the centre.
Original citation: Milne, Class Field Theory, Ch. IV.
See more: Stacks Project, Tag 073Y and Tag 073Z; Edixhoven, van der Geer and Moonen, Abelian
Varieties, (A.4).
Catalogue: nt-def-finite-dimensional-algebra-over-a-field. -/
theorem algebra_equiv_central_ringHom (k A : Type*) [CommSemiring k] [Semiring A] :
    ∃ e : Algebra k A ≃ {f : k →+* A // Set.range f ⊆ Set.center A},
      ∀ i : Algebra k A, (e i : k →+* A) = @algebraMap k A _ _ i := by
  refine ⟨{ toFun := fun i => ⟨@algebraMap k A _ _ i, ?_⟩
            invFun := fun f => f.1.toAlgebra' fun c x => ?_
            left_inv := fun i => ?_
            right_inv := fun f => rfl }, fun i => rfl⟩
  · rintro _ ⟨c, rfl⟩
    exact Semigroup.mem_center_iff.mpr fun x => (@Algebra.commutes k A _ _ i c x).symm
  · exact (Semigroup.mem_center_iff.mp (f.2 ⟨c, rfl⟩) x).symm
  · exact Algebra.algebra_ext _ _ fun _ => rfl

/-- A `k`-vector space `V` is finite-dimensional in Mathlib's sense (`FiniteDimensional k V`,
i.e. `Module.Finite k V`, finitely generated) exactly when it has a finite basis
`e_1, …, e_n` over `k`, the textbook meaning of finite-dimensional.
Original citation: Milne, Class Field Theory, Ch. IV.
See more: Stacks Project, Tag 073Y and Tag 073Z; Edixhoven, van der Geer and Moonen, Abelian
Varieties, (A.4).
Catalogue: nt-def-finite-dimensional-algebra-over-a-field. -/
theorem finiteDimensional_iff_exists_fin_basis (k V : Type*) [Field k] [AddCommGroup V]
    [Module k V] :
    FiniteDimensional k V ↔ ∃ n : ℕ, Nonempty (Module.Basis (Fin n) k V) := by
  refine ⟨fun _ => ⟨Module.finrank k V, ⟨Module.finBasis k V⟩⟩, fun ⟨_, ⟨b⟩⟩ => ?_⟩
  exact b.finiteDimensional_of_finite

/-- The matrix algebra `M_n(k)` is a finite-dimensional `k`-algebra, of dimension `n²`, while
(by contrast) `k[X]`, a `k`-algebra, is not finite-dimensional.
Original citation: Milne, Class Field Theory, Ch. IV.
See more: Stacks Project, Tag 073Z.
Catalogue: nt-def-finite-dimensional-algebra-over-a-field. -/
theorem fd_agreement (k : Type*) [Field k] (n : ℕ) :
    FiniteDimensional k (Matrix (Fin n) (Fin n) k) ∧
      Module.finrank k (Matrix (Fin n) (Fin n) k) = n ^ 2 ∧ ¬ FiniteDimensional k k[X] :=
  ⟨inferInstance, by simp [Module.finrank_matrix, sq], Polynomial.not_finite⟩

end FiniteDimensionalAlgebraAgreement
