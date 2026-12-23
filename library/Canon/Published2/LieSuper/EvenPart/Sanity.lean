import Canon.Published2.LieSuper.EvenPart
import Canon.Lemmas.LieSuper.SmallExamples
import Canon.LieSuper.Basic.Sanity
import Mathlib.Tactic

/-!
# Tests for the even part of a Lie superalgebra
-/

namespace Published2.LieSuper.EvenPartSanity

open LieSuperalgebraB LieSuperalgebraB.Witness LieSuperalgebraB.Sanity

section General

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- The bracket of two even elements is even. -/
theorem bracket_mem_part_zero (x y : g.part 0) : g.bracket x y ∈ g.part 0 := by
  simpa using g.bracket_mem 0 0 x y x.2 y.2

/-- The Lie algebra is determined up to isomorphism. -/
theorem nonempty_lieEquiv {K K' : Type*} [LieRing K] [LieAlgebra R K] [LieRing K'] [LieAlgebra R K']
    (h : HasEvenPart g K) (h' : HasEvenPart g K') : Nonempty (K ≃ₗ⁅R⁆ K') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨{ e.symm.trans e' with map_lie' := fun {x y} => ?_ }⟩
  have h1 := he (e.symm x) (e.symm y) ⟨_, bracket_mem_part_zero _ _⟩ rfl
  rw [e.apply_symm_apply, e.apply_symm_apply] at h1
  change e' (e.symm ⁅x, y⁆) = ⁅e' (e.symm x), e' (e.symm y)⁆
  rw [← h1, e.symm_apply_apply, he' _ _ _ rfl]

/-- If two is invertible, the even part is a Lie algebra. -/
theorem exists_hasEvenPart [Invertible (2 : R)] (g : LieSuperalgebraB R L) :
    ∃ (_ : LieRing (g.part 0)) (_ : LieAlgebra R (g.part 0)), HasEvenPart g (g.part 0) := by
  have h0 : ∀ x y : g.part 0, g.bracket x y = -g.bracket y x := fun x y => by
    simpa using g.bracket_skew 0 0 x y x.2 y.2
  let A : LieRing (g.part 0) :=
    { bracket := fun x y => ⟨g.bracket x y, bracket_mem_part_zero x y⟩
      add_lie := fun x y z => Subtype.ext (by simp)
      lie_add := fun x y z => Subtype.ext (by simp)
      lie_self := fun x => Subtype.ext (by
        have h1 : (2 : R) • g.bracket x x = 0 := by
          rw [two_smul]
          nth_rewrite 1 [h0 x x]
          exact neg_add_cancel _
        simpa using congrArg (⅟(2 : R) • ·) h1)
      leibniz_lie := fun x y z => Subtype.ext (by
        have h1 := g.jacobi 0 0 0 x y z x.2 y.2 z.2
        simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul] at h1
        have h2 := h0 ⟨_, bracket_mem_part_zero x y⟩ z
        have h3 := h0 z x
        change g.bracket x (g.bracket y z) =
          g.bracket (g.bracket x y) z + g.bracket y (g.bracket x z)
        rw [h3, map_neg] at h1
        rw [h2]
        linear_combination (norm := module) h1) }
  let B : LieAlgebra R (g.part 0) := { lie_smul := fun c x y => Subtype.ext (by
    change g.bracket x (c • (y : L)) = c • g.bracket x y
    exact map_smul _ _ _) }
  exact ⟨A, B, LinearEquiv.refl R _, fun x y z hz => Subtype.ext hz⟩

end General

section Rotation

attribute [local instance] Cross.lieRing

/-- Three-space with the cross product is a Lie algebra. -/
theorem lie_smul_cross (c : ℚ) (x y : Fin 3 → ℚ) : ⁅x, c • y⁆ = c • ⁅x, y⁆ := map_smul _ _ _

/-- The rotation algebra is a Lie algebra, and its even part is this Lie algebra, three-space with
the cross product. -/
theorem hasEvenPart_rotation :
    letI : LieAlgebra ℚ (Fin 3 → ℚ) := { lie_smul := lie_smul_cross }
    HasEvenPart rotation (Fin 3 → ℚ) :=
  ⟨Submodule.topEquiv, fun _ _ _ h => h⟩

end Rotation

section Abelian

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The even part of the rotation algebra is not abelian: it is not isomorphic to three-space with
the bracket zero. -/
theorem not_hasEvenPart_rotation : ¬ HasEvenPart rotation (Fin 3 → ℚ) := by
  rintro ⟨e, he⟩
  have h1 := he ⟨![1, 0, 0], mem_evenPart_zero _⟩ ⟨![0, 1, 0], mem_evenPart_zero _⟩
    ⟨![0, 0, 1], mem_evenPart_zero _⟩ (by simp [rotation_bracket, cross_apply])
  rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_eq_zero_iff e e.injective] at h1
  simpa using congrFun (congrArg Subtype.val h1) 2

/-- The even part of `gl(1|1)`, the diagonal matrices, is an abelian Lie algebra of dimension
two. -/
theorem hasEvenPart_gl11 : HasEvenPart gl11 (ℚ × ℚ) := by
  refine ⟨{ toFun := fun X => (X.1 0 0, X.1 1 1)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun v => ⟨!![v.1, 0; 0, v.2], (mem_gl11_part_zero _).2 ⟨rfl, rfl⟩⟩
            left_inv := fun X => Subtype.ext ?_
            right_inv := fun _ => rfl }, fun X Y Z h => ?_⟩
  · obtain ⟨h1, h2⟩ := (mem_gl11_part_zero _).1 X.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]
  · obtain ⟨h1, h2⟩ := (mem_gl11_part_zero _).1 X.2
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    change (Z.1 0 0, Z.1 1 1) = 0
    rw [h, gl11_bracket_apply]
    simp [h1, h2]

end Abelian

end Published2.LieSuper.EvenPartSanity
