import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas
import Canon.Lemmas.AlgebraicGeometry.StandardTorusAtlas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Monoid.Prod


noncomputable section

open CategoryTheory AlgebraicGeometry

namespace PositiveAtlasLaminationFinThree

open StandardTorusAtlas

local notation "𝕃" n:max => AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

local notation "𝕩" j:max => AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)

def zeroLamination {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n)
    (R : Type*) [AddCommGroup R] [LinearOrder R] : A.laminationSpace R where
  toFun _ := 1
  map_add' _ _ _ _ := (Tropical.add_self (1 : Tropical Rᵒᵈ)).symm
  map_mul' _ _ _ _ := (one_mul (1 : Tropical Rᵒᵈ)).symm

def laminationFinThree : (tautAtlas 1).laminationSpace (Fin 3) :=
  zeroLamination (tautAtlas 1) (Fin 3)

theorem laminationFinThree_apply (f : (tautAtlas 1).positiveSemifield) :
    laminationFinThree.toFun f = Tropical.trop (OrderDual.toDual 0) :=
  rfl

theorem not_isOrderedAddMonoid_finThree : ¬ IsOrderedAddMonoid (Fin 3) := fun h =>
  absurd (h.add_le_add_left 1 2 (by decide) 1) (by decide)

theorem not_leftDistribClass_tropical_finThree : ¬ LeftDistribClass (Tropical (Fin 3)ᵒᵈ) := by
  intro h
  have e := h.left_distrib (Tropical.trop (OrderDual.toDual 1))
    (Tropical.trop (OrderDual.toDual 1)) (Tropical.trop (OrderDual.toDual 2))
  have e' := congrArg (fun t => OrderDual.ofDual (Tropical.untrop t)) e
  simp only [Tropical.untrop_mul, Tropical.untrop_add, Tropical.untrop_trop] at e'
  revert e'
  decide

theorem printed_case_int :
    IsOrderedAddMonoid ℤ ∧ LeftDistribClass (Tropical ℤᵒᵈ) ∧
      Nonempty ((tautAtlas 1).laminationSpace ℤ) :=
  ⟨inferInstance, inferInstance, ⟨zeroLamination (tautAtlas 1) ℤ⟩⟩

def lexCoordinates : Fin 2 → ℤ ×ₗ ℤ := ![toLex (1, 0), toLex (0, 1)]

def laminationLex : (tautAtlas 2).laminationSpace (ℤ ×ₗ ℤ) :=
  pointOfCoordinates lexCoordinates

theorem laminationLex_x :
    laminationLex.toFun ⟨_, x_mem_positiveSemifield 0⟩ =
        Tropical.trop (OrderDual.toDual (toLex (1, 0))) ∧
      laminationLex.toFun ⟨_, x_mem_positiveSemifield 1⟩ =
        Tropical.trop (OrderDual.toDual (toLex (0, 1))) :=
  ⟨pointOfCoordinates_x lexCoordinates 0, pointOfCoordinates_x lexCoordinates 1⟩

theorem not_archimedean_lex : ¬ Archimedean (ℤ ×ₗ ℤ) := by
  intro h
  have hpos : (0 : ℤ ×ₗ ℤ) < toLex ((0 : ℤ), (1 : ℤ)) := by
    show toLex ((0 : ℤ), (0 : ℤ)) < toLex ((0 : ℤ), (1 : ℤ))
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, one_pos⟩)
  obtain ⟨k, hk⟩ := h.arch (toLex ((1 : ℤ), (0 : ℤ))) hpos
  have e : k • toLex ((0 : ℤ), (1 : ℤ)) = toLex ((0 : ℤ), (k : ℤ)) := by
    change toLex (k • ((0 : ℤ), (1 : ℤ))) = _
    simp
  rw [e, Prod.Lex.toLex_le_toLex] at hk
  rcases hk with h1 | ⟨h1, -⟩ <;> simp at h1

theorem lex_isOrderedAddMonoid_and_distrib :
    IsOrderedAddMonoid (ℤ ×ₗ ℤ) ∧ LeftDistribClass (Tropical (ℤ ×ₗ ℤ)ᵒᵈ) :=
  ⟨inferInstance, inferInstance⟩

end PositiveAtlasLaminationFinThree
