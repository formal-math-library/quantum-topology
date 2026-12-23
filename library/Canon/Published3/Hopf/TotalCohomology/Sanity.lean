import Canon.Published3.Hopf.TotalCohomology
import Canon.RingTheory.Bialgebra.ExtAlgebra.Sanity

/-!
# Tests for the cohomology of a bialgebra with coefficients in a module

* When the trivial module is projective, as over a semisimple bialgebra, the cohomology is the space
  of maps from the trivial module, the invariants.
* For the trivial module it is the cohomology algebra of the library.
* For the group of order two in characteristic two the cohomology of the trivial module is
  infinite-dimensional.
-/

namespace Published3.TotalCohomologySanity

open CategoryTheory Abelian DirectSum Bialgebra
open scoped ModuleCat

universe u

variable (k : Type u) [Field k] {H : Type u} [Ring H] [Bialgebra k H]

/-- Value. When the trivial module is projective, the cohomology is the space of the maps from the
trivial module, which are the invariant vectors. -/
theorem nonempty_totalCohomology_equiv_hom [Projective (trivialModule k H)]
    (V : ModuleCat.{u} H) : Nonempty (TotalCohomology k V ≃ₗ[k] (trivialModule k H ⟶ V)) := by
  refine ⟨(LinearEquiv.ofBijective (DirectSum.lof k ℕ
    (fun n => Ext.{u} (trivialModule k H) V n) 0) ⟨DirectSum.of_injective 0, fun x => ?_⟩).symm ≪≫ₗ
      Ext.linearEquiv₀⟩
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n x =>
    rcases n with - | n
    · exact ⟨x, rfl⟩
    · exact ⟨0, by rw [Ext.eq_zero_of_projective x, map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

/-- When the trivial module is projective, the cohomology vanishes exactly when there is no map from
the trivial module that is not zero. -/
theorem subsingleton_totalCohomology_iff [Projective (trivialModule k H)] (V : ModuleCat.{u} H) :
    Subsingleton (TotalCohomology k V) ↔ Subsingleton (trivialModule k H ⟶ V) := by
  obtain ⟨e⟩ := nonempty_totalCohomology_equiv_hom k V
  exact e.toEquiv.subsingleton_congr

/-- Link. The cohomology of the trivial module is the cohomology algebra of the library. -/
theorem totalCohomology_trivialModule :
    TotalCohomology k (trivialModule k H) = CohomologyAlgebra k H :=
  rfl

/-- Value. For the group of order two in characteristic two the cohomology of the trivial module is
infinite-dimensional. -/
theorem not_finite_totalCohomology : ¬ Module.Finite (ZMod 2)
    (TotalCohomology (ZMod 2) (trivialModule (ZMod 2) ExtAlgebraSanity.TwoGroupAlgebra)) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := ExtAlgebraSanity.exists_bijective_aeval
  have h1 : Finite (CohomologyAlgebra (ZMod 2) ExtAlgebraSanity.TwoGroupAlgebra) :=
    Module.finite_of_finite (M := TotalCohomology (ZMod 2)
      (trivialModule (ZMod 2) ExtAlgebraSanity.TwoGroupAlgebra)) (ZMod 2)
  have := Finite.of_injective _ hx.1
  exact not_finite (Polynomial (ZMod 2))

end Published3.TotalCohomologySanity
