import Canon.RepresentationTheory.Invariants

open MvPolynomial

namespace Representation.InvariantsSanity

/-- In the representation `Representation.ofModule' V` of a `ℤπ`-module `V`, `γ ∈ π` acts by
multiplication by `γ ∈ ℤπ` (helper fact). -/
lemma ofModule'_apply {π V : Type*} [Group π] [AddCommGroup V] [Module (MonoidAlgebra ℤ π) V]
    (g : π) (v : V) :
    Representation.ofModule' (k := ℤ) (G := π) V g v = MonoidAlgebra.of ℤ π g • v :=
  rfl

/-- For a group `π` and a `ℤπ`-module `V`, the invariants `V^π` are all of `V` exactly
when `π` acts trivially on `V`. The reverse
direction fails for a carrier that is always the whole module, or that ignores the action.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §5.3.
See more: Seong, A Torres formula for twisted Reidemeister torsion, arXiv:2412.00080, Definition 2.4.
Original citation: Milne, Class Field Theory, Ch. II.
See more: Sutherland, 18.785 Number theory I, Lecture 23 (Fall 2021), Definitions 23.1 and 23.2;
Sharifi, Abstract Algebra, Definition 12.9.4.
Catalogue: ht-def-invariants. -/
theorem invariants_ofModule'_eq_top_iff {π V : Type*} [Group π] [AddCommGroup V]
    [Module (MonoidAlgebra ℤ π) V] :
    (Representation.ofModule' (k := ℤ) (G := π) V).invariants = ⊤ ↔
      ∀ (g : π) (v : V), MonoidAlgebra.of ℤ π g • v = v := by
  constructor
  · intro h g v
    have hv : v ∈ (Representation.ofModule' (k := ℤ) (G := π) V).invariants := by
      rw [h]; exact Submodule.mem_top
    exact (ofModule'_apply g v).symm.trans (hv g)
  · intro h
    refine eq_top_iff.2 fun v _ g => ?_
    rw [ofModule'_apply, h]

end Representation.InvariantsSanity

namespace MvPolynomial.SymmetricSanity

/-- The elementary symmetric function `a₁ = t₁ + ⋯ + tₙ` lies in the ring `S` of symmetric
polynomials in `ℤ[t₁, …, tₙ]`. This is checked by reindexing the sum under every permutation, not
by quoting `esymm_isSymmetric`. Non-instance: `t₁` alone is not symmetric once there are at least
two variables. The non-instance fails for a carrier that is the whole polynomial ring, or for
invariance under the identity permutation only.
Original citation: Milnor, Stasheff, Characteristic Classes, §16.
See more: Randal-Williams, Characteristic classes and K-theory; Conrad, Symmetric polynomials.
Catalogue: ht-def-symmetric-function-ring-of-symmetric-polynomials. -/
theorem esymm_one_mem_symmetricSubalgebra_and_X_zero_not_mem (n : ℕ) :
    esymm (Fin n) ℤ 1 ∈ symmetricSubalgebra (Fin n) ℤ ∧
      (X 0 : MvPolynomial (Fin (n + 2)) ℤ) ∉ symmetricSubalgebra (Fin (n + 2)) ℤ := by
  refine ⟨?_, fun h => ?_⟩
  · rw [mem_symmetricSubalgebra, esymm_one]
    intro e
    simp only [map_sum, rename_X]
    exact Equiv.sum_comp e X
  · have h01 := (mem_symmetricSubalgebra _).1 h (Equiv.swap 0 1)
    rw [rename_X, Equiv.swap_apply_left] at h01
    have h10 : (1 : Fin (n + 2)) = 0 := X_injective h01
    exact absurd (congrArg Fin.val h10) (by simp)

end MvPolynomial.SymmetricSanity
