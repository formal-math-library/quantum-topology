import Canon.Published2.RegularAlgebra.Splitting

/-!
# Tests for the Galois splitting of the regular algebra

The projections are multiplication after a right translation of the second factor.  The tensor
square of the regular algebra is isomorphic to a direct sum of copies of it, and for a group with
more than one element it is not isomorphic to the algebra itself.
-/

namespace Published2.RegularAlgebra.SplittingTest

universe u

open CategoryTheory Limits MonoidalCategory TensorProduct

variable (k : Type u) [Field k] (G : Type u) [Group G] [Fintype G]

/-- The projection to the copy `g` of the algebra sends `a ⊗ b` to the product of `a` with the right
translate of `b`. -/
theorem splitting_π_apply (g : G) (a b : G → k) :
    ((splitting k G).bicone.π g).hom (a ⊗ₜ[k] b) = fun x => a x * b (x * g) :=
  rfl

/-- The tensor square of the regular algebra is a direct sum of copies of it. -/
theorem nonempty_iso_biproduct : ∃ _ : HasBiproduct fun _ : G => (Rep.regularAlgebra k G).X,
    Nonempty ((Rep.regularAlgebra k G).X ⊗ (Rep.regularAlgebra k G).X ≅
      ⨁ fun _ : G => (Rep.regularAlgebra k G).X) := by
  have h : HasBiproduct fun _ : G => (Rep.regularAlgebra k G).X := .mk (splitting k G)
  exact ⟨h, ⟨biproduct.uniqueUpToIso _ (splitting k G).isBilimit⟩⟩

/-- For a group with more than one element the tensor square is not a single copy of the algebra. -/
theorem isEmpty_iso [Nontrivial G] : IsEmpty
    ((Rep.regularAlgebra k G).X ⊗ (Rep.regularAlgebra k G).X ≅ (Rep.regularAlgebra k G).X) := by
  refine ⟨fun e => ?_⟩
  have h : (G → k) ⊗[k] (G → k) ≃ₗ[k] (G → k) := (Representation.equivOfIso e).toLinearEquiv
  have h1 := h.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card] at h1
  have h2 := Fintype.one_lt_card (α := G)
  nlinarith

end Published2.RegularAlgebra.SplittingTest
