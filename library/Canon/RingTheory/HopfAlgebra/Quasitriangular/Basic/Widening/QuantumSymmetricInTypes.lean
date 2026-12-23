import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory MonoidalCategory MonObj

namespace QuasitriangularWidening.QuantumSymmetricInTypes

attribute [local simp] types_tensorObj_def types_tensorUnit_def in
/-- `ℕ²`, written multiplicatively, as a monoid object of `Type`. -/
local instance monObj : MonObj (Multiplicative (ℕ × ℕ)) where
  one := TypeCat.ofHom fun _ => 1
  mul := TypeCat.ofHom fun p => p.1 * p.2
  one_mul := by cat_disch
  mul_one := by cat_disch
  mul_assoc := ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, z⟩ => _root_.mul_assoc x y z

/-- The generators of `ℕ²`: `true ↦ (1, 0)`, `false ↦ (0, 1)`. -/
def gen (b : Bool) : Multiplicative (ℕ × ℕ) := Multiplicative.ofAdd (if b then (1, 0) else (0, 1))

theorem eq_gen_pow (x : Multiplicative (ℕ × ℕ)) :
    x = gen true ^ x.toAdd.1 * gen false ^ x.toAdd.2 := by
  apply Multiplicative.toAdd.injective
  ext <;> simp [gen]

/-- In `Type`, `ℕ²` with the generators `true ↦ (1, 0)`, `false ↦ (0, 1)` is `S_q(Bool)`.
Catalogue: qt-def-quantum-symmetric-algebra. -/
theorem isQuantumSymmetricAlgebra_gen : IsQuantumSymmetricAlgebra (TypeCat.ofHom gen) where
  comm := ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => mul_comm (gen y) (gen x)
  universal B _ j hj := by
    have hc : Commute (j true) (j false) := (types_congr_hom hj (true, false)).symm
    let F : Multiplicative (ℕ × ℕ) → B := fun x => j true ^ x.toAdd.1 * j false ^ x.toAdd.2
    have hF : ∀ x y, F (x * y) = F x * F y := by
      intro x y
      simp only [F, toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add, _root_.mul_assoc]
      congr 1
      rw [← _root_.mul_assoc, (hc.pow_pow _ _).eq, _root_.mul_assoc]
    refine ⟨TypeCat.ofHom F, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · refine ConcreteCategory.hom_ext _ _ fun _ => ?_
      change F 1 = 1
      simp [F]
    · exact ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => hF x y
    · refine ConcreteCategory.hom_ext _ _ fun b => ?_
      cases b <;> simp [F, gen]
    · rintro g ⟨hg, hgj⟩
      let G : Multiplicative (ℕ × ℕ) →* B :=
        { toFun := g
          map_one' := types_congr_hom (IsMonHom.one_hom g) PUnit.unit
          map_mul' := fun x y => types_congr_hom (IsMonHom.mul_hom g) (x, y) }
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      change G x = F x
      have hb (b : Bool) : G (gen b) = j b := types_congr_hom hgj b
      conv_lhs => rw [eq_gen_pow x]
      rw [map_mul, map_pow, map_pow, hb, hb]

/-- `Type` has no zero object, so it is not abelian, let alone multitensor.
Catalogue: qt-def-quantum-symmetric-algebra. -/
theorem not_hasZeroObject : ¬ Limits.HasZeroObject Type := by
  intro h
  obtain ⟨Z, hZ⟩ := h.zero
  obtain ⟨f⟩ := hZ.unique_to PEmpty
  obtain ⟨g⟩ := hZ.unique_from PUnit
  exact ((f.default : Z ⟶ PEmpty) ((g.default : PUnit ⟶ Z) PUnit.unit)).elim

/-- In `Type`, which has no zero object and so is not a multitensor category (the source's
standing assumption), the free commutative monoid `ℕ²` on
`Bool` with its two generators is the quantum symmetric algebra `S_q(Bool)` for the cartesian
braiding.
Catalogue: qt-def-quantum-symmetric-algebra. -/
theorem isQuantumSymmetricAlgebra_in_types_and_not_hasZeroObject :
    IsQuantumSymmetricAlgebra
      (TypeCat.ofHom fun b : Bool =>
        Multiplicative.ofAdd (if b then ((1, 0) : ℕ × ℕ) else (0, 1))) ∧
    ¬ Limits.HasZeroObject Type :=
  ⟨isQuantumSymmetricAlgebra_gen, not_hasZeroObject⟩

end QuasitriangularWidening.QuantumSymmetricInTypes
