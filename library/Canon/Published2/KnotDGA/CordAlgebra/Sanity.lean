import Canon.Published2.KnotDGA.CordAlgebra
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of the algebra of cords

The algebra of cords is free on the ordered pairs of different strands.  For one strand it is the ground
ring, and for two strands it is not commutative.
-/

namespace Published2.KnotDGA.CordAlgebraSanity

variable {R : Type*} [CommRing R]

/-- The algebra of cords is free: its homomorphisms to an algebra are the families of elements indexed
by the ordered pairs of different strands. -/
theorem existsUnique_cordAlgebra_hom {ι S : Type*} [Ring S] [Algebra R S]
    (f : {p : ι × ι // p.1 ≠ p.2} → S) :
    ∃! F : CordAlgebra R ι →ₐ[R] S, ∀ p, F (FreeAlgebra.ι R p) = f p :=
  ⟨FreeAlgebra.lift R f, fun p => FreeAlgebra.lift_ι_apply f p, fun _ hF =>
    FreeAlgebra.hom_ext (funext fun p => (hF p).trans (FreeAlgebra.lift_ι_apply f p).symm)⟩

/-- On `n` strands there are `n (n - 1)` cords. -/
theorem card_cords (n : ℕ) : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
  rw [Fintype.card_subtype, show (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) =
    (Finset.univ : Finset (Fin n)).offDiag by ext; simp, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin, Nat.mul_sub_one]

/-- A single strand has no cords. -/
theorem bijective_algebraMap {ι : Type*} [Subsingleton ι] :
    Function.Bijective (algebraMap R (CordAlgebra R ι)) := by
  refine ⟨FreeAlgebra.algebraMap_leftInverse.injective, fun x => ?_⟩
  induction x using FreeAlgebra.induction with
  | grade0 r => exact ⟨r, rfl⟩
  | grade1 p => exact absurd (Subsingleton.elim _ _) p.2
  | mul x y hx hy =>
    obtain ⟨⟨r, rfl⟩, s, rfl⟩ := hx, hy
    exact ⟨r * s, map_mul _ _ _⟩
  | add x y hx hy =>
    obtain ⟨⟨r, rfl⟩, s, rfl⟩ := hx, hy
    exact ⟨r + s, map_add _ _ _⟩

/-- So over a finite ring the algebra of the cords of a single strand is finite. -/
theorem finite_of_subsingleton [Finite R] {ι : Type*} [Subsingleton ι] : Finite (CordAlgebra R ι) :=
  .of_surjective _ (bijective_algebraMap (R := R) (ι := ι)).2

/-- The two cords between two strands do not commute. -/
theorem exists_mul_ne_mul [Nontrivial R] : ∃ x y : CordAlgebra R (Fin 2), x * y ≠ y * x := by
  refine ⟨KnotContact.cord R 0 1, KnotContact.cord R 1 0, fun h => ?_⟩
  have h1 := congrArg (FreeAlgebra.lift R fun p : {p : Fin 2 × Fin 2 // p.1 ≠ p.2} =>
    Matrix.single p.1.1 p.1.2 (1 : R)) h
  have h2 := congrFun (congrFun h1 0) 0
  simp [KnotContact.cord] at h2

end Published2.KnotDGA.CordAlgebraSanity
