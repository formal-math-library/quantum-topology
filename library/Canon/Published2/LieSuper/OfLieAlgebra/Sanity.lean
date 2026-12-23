/-
Tests for Lie algebras as Lie superalgebras.
-/
import Canon.LieSuper.Basic.Sanity
import Canon.Published2.LieSuper.OfLieAlgebra

/-!
# Tests for Lie algebras as Lie superalgebras

The brackets of `2 × 2` matrices; ideals, simplicity and isomorphisms are the usual ones of Lie
algebras; where 2 is invertible, the Lie superalgebras with odd part zero are exactly the Lie
algebras; `gl(1|1)` is none of them.
-/

namespace Published2.LieSuper.OfLieAlgebraSanity

universe v

variable (R : Type*) (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Value. The bracket is the Lie bracket. -/
theorem ofLieAlgebra_bracket (x y : L) : (ofLieAlgebra R L).bracket x y = ⁅x, y⁆ := rfl

/-- Value. Every element is even. -/
theorem ofLieAlgebra_part_zero : (ofLieAlgebra R L).part 0 = ⊤ := by
  simp [ofLieAlgebra]

/-- Value. Only zero is odd. -/
theorem ofLieAlgebra_part_one : (ofLieAlgebra R L).part 1 = ⊥ := by
  simp [ofLieAlgebra]

/-- Example. In the Lie algebra of `2 × 2` matrices the bracket of the two off-diagonal matrix
units is `diag(1, -1)`. -/
theorem matrix_bracket :
    letI := LieRing.ofAssociativeRing (A := Matrix (Fin 2) (Fin 2) ℚ)
    (ofLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).bracket !![0, 1; 0, 0] !![0, 0; 1, 0] =
      !![1, 0; 0, -1] := by
  let := LieRing.ofAssociativeRing (A := Matrix (Fin 2) (Fin 2) ℚ)
  rw [ofLieAlgebra_bracket, LieRing.of_associative_ring_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Property. The Lie algebra is simple as a Lie superalgebra exactly when it is a simple Lie
algebra. -/
theorem ofLieAlgebra_isSimple_iff :
    (ofLieAlgebra R L).IsSimple ↔ LieAlgebra.IsSimple R L :=
  LieSuperalgebraB.Sanity.ofLie_isSimple_iff R L

/-- Property. Two Lie algebras are isomorphic as Lie superalgebras exactly when they are isomorphic
Lie algebras. -/
theorem ofLieAlgebra_isIsomorphic_iff (L' : Type*) [LieRing L'] [LieAlgebra R L'] :
    (ofLieAlgebra R L).IsIsomorphic (ofLieAlgebra R L') ↔ Nonempty (L ≃ₗ⁅R⁆ L') :=
  LieSuperalgebraB.Sanity.ofLie_isIsomorphic_iff R L L'

/-- Property. If 2 is invertible, every Lie superalgebra with odd part zero is a Lie algebra. -/
theorem exists_lieAlgebra_of_part_one_eq_bot {M : Type v} [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) (g : LieSuperalgebraB R M) (hg : g.part 1 = ⊥) :
    ∃ (N : Type v) (_ : LieRing N) (_ : LieAlgebra R N),
      g.IsIsomorphic (ofLieAlgebra R N) := by
  have h0 : ∀ x, x ∈ g.part 0 := fun x => by
    have h := g.isCompl.sup_eq_top
    rw [hg, sup_bot_eq] at h
    rw [h]
    exact Submodule.mem_top
  have hskew : ∀ x y, g.bracket x y = -g.bracket y x := fun x y => by
    simpa using g.bracket_skew 0 0 x y (h0 x) (h0 y)
  have hself : ∀ x, g.bracket x x = 0 := fun x => by
    have h : (2 : R) • g.bracket x x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hskew x x]
      exact neg_add_cancel _
    exact (h2.smul_eq_zero).1 h
  have hjac : ∀ x y z, g.bracket x (g.bracket y z) =
      g.bracket (g.bracket x y) z + g.bracket y (g.bracket x z) := fun x y z => by
    have h := g.jacobi 0 0 0 x y z (h0 x) (h0 y) (h0 z)
    simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul] at h
    rw [hskew z (g.bracket x y), hskew z x, map_neg] at h
    rw [← sub_eq_zero, ← h]
    abel
  let i : LieRing M :=
    { (inferInstance : AddCommGroup M) with
      bracket := fun x y => g.bracket x y
      add_lie := fun x y z => by simp
      lie_add := fun x y z => by simp
      lie_self := hself
      leibniz_lie := hjac }
  let a : LieAlgebra R M := { (inferInstance : Module R M) with
    lie_smul := fun c x y => (g.bracket x).map_smul c y }
  refine ⟨M, i, a, LinearEquiv.refl R M, fun j x hx => ?_, fun x y => rfl⟩
  rcases (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) j with rfl | rfl
  · simp [ofLieAlgebra]
  · rw [hg, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _

/-- Non-example. The Lie superalgebra `gl(1|1)`, whose odd part is not zero, is not a Lie
algebra. -/
theorem not_isIsomorphic_gl11 [LieAlgebra ℚ L] :
    ¬ LieSuperalgebraB.Sanity.gl11.IsIsomorphic (ofLieAlgebra ℚ L) := by
  rintro ⟨e, he, -⟩
  have h := he 1 _ LieSuperalgebraB.Sanity.Qp_mem_odd
  rw [ofLieAlgebra_part_one, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h
  simpa [LieSuperalgebraB.Sanity.Qp] using congrFun (congrFun h 1) 0

end Published2.LieSuper.OfLieAlgebraSanity
