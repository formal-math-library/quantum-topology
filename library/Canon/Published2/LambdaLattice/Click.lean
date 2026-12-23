/-
The one-click rotation of a λ-lattice.
-/
import Canon.Lemmas.Links2.LambdaLattice.Click

/-!
# The one-click rotation of a λ-lattice

The elements of a subfactor planar algebra with `k` strings at the top and at the bottom form two
spaces, one for each shading. Turning an element by one string is an isomorphism between them. Here
the planar algebra is given by its λ-lattice, and the spaces are the algebras `A i (i + k)`.

## Main definition

* `Published2.LambdaLattice.click L i hk`: this isomorphism.
-/

namespace Published2.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The **one-click rotation**, or Fourier transform, of a λ-lattice with modulus `d`: for `k ≥ 1`
the linear isomorphism of `A (i + 1) (i + k + 1)` onto `A i (i + k)` that sends `y` to `d ^ (k + 1)`
times the expectation onto `A i (i + k)` of `y e (i + 1) e (i + 2) ⋯ e (i + k)`. In diagrams, with
`y` above `z` in a product `y z`: the first lower end of `y` is led up on its left, and the last
upper end is led down on its right.

See more: amp-classification-subfactors-index p.6
See more: amp-classification-subfactors-index p.9
Convention: the planar algebra is given by its λ-lattice, with `P (k, +) = A 0 k` and `P (k, -) = A 1 (k + 1)`; of the two directions in which an element can be turned, one is chosen. -/
noncomputable def click (L : LambdaLattice 𝔄) (i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    L.alg (i + 1) (i + k + 1) ≃ₗ[ℂ] L.alg i (i + k) :=
  have := L.alg_finite i (i + k)
  LinearEquiv.ofInjectiveOfFinrankEq
    { toFun := fun y => ⟨(L.modulus : ℂ) ^ (k + 1) • L.cond i (i + k) (y * L.asc i k),
        (L.alg i (i + k)).smul_mem (L.cond_mem _ _ _) _⟩
      map_add' := fun y z => Subtype.ext (by simp [add_mul])
      map_smul' := fun c y => Subtype.ext (by simp [smul_comm c]) }
    ((injective_iff_map_eq_zero _).2 fun y h => Subtype.ext (eq_zero_of_cond_mul_asc hk y.2
      ((smul_eq_zero_iff_right (pow_ne_zero _ (Complex.ofReal_ne_zero.2 L.modulus_pos.ne'))).1
        (congrArg Subtype.val h))))
    (L.finrank_alg_succ i (i + k) (by omega)).symm

end Published2.LambdaLattice
