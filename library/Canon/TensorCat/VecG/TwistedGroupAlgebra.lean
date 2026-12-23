/-
Twisted group algebras of subgroups in graded vector spaces with twisted associator, and
their categories of modules.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.TensorCat.VecG
import Canon.TensorCat.VecG.TwistedCochain

/-!
# The algebras `A(L, ψ)` in `Vec_G^ω`

Let `G` be a group, `ω` a 3-cocycle on `G` with values in the units of a field `k` and `L` a
finite subgroup of `G`.

* `TensorCat.VecG.twistedGroupAlgebra ω L ψ hψ`: the algebra `A(L, ψ) = ⊕_{a ∈ L} δ_a` with
  multiplication `δ_a ⊗ δ_b ⟶ δ_{ab}` by `ψ a b`.
* `TensorCat.VecG.TwistedModuleCat ω L ψ hψ`: the category `M(L, ψ)` of left modules over
  `A(L, ψ)`, on which `Vec_G^ω` acts on the right.
* `TensorCat.VecG.TwistedModuleCat.instRightAction`: that action, by tensor product.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ) (L : Subgroup G) (ψ : L → L → kˣ)

variable {ω L ψ}

theorem IsTwistedCochain.map_one_left (hψ : IsTwistedCochain ω L ψ) (a : L) :
    ψ 1 a = ψ 1 1 * (ω.1 1 1 a)⁻¹ := by
  have h := hψ 1 1 a
  simp only [one_mul, OneMemClass.coe_one] at h
  rw [← mul_assoc] at h
  have h' := mul_right_cancel h
  rw [h', mul_comm (ω.1 1 1 a), mul_inv_cancel_right]

theorem IsTwistedCochain.map_one_right (hψ : IsTwistedCochain ω L ψ) (a : L) :
    ψ a 1 = ω.1 a 1 1 * ψ 1 1 := by
  have h := hψ a 1 1
  simp only [mul_one, OneMemClass.coe_one] at h
  rw [← mul_assoc] at h
  exact mul_right_cancel h

variable (ω L)

open scoped Classical in
/-- The object `⊕_{a ∈ L} δ_a` of `Vec_G^ω`. -/
abbrev subgroupObj [Finite L] : VecG k ω :=
  letI := Fintype.ofFinite L
  Obj.of k ω L Subtype.val

variable [Finite L]

theorem subgroupObj_deg (a : L) : (subgroupObj ω L).deg a = (a : G) := rfl

open scoped Classical in
/-- The product `δ_a ⊗ δ_b ⟶ δ_{ab}`, scaled by `ψ a b`. -/
def twistedMul (ψ : L → L → kˣ) : subgroupObj ω L ⊗ subgroupObj ω L ⟶ subgroupObj ω L :=
  ofMat (Matrix.of fun (p : L × L) (c : L) => if p.1 * p.2 = c then (ψ p.1 p.2 : k) else 0) (by
    intro (p : L × L) (c : L) h
    simp only [Matrix.of_apply]
    rw [if_neg]
    intro hp
    apply h
    rw [← hp]
    rfl)

open scoped Classical in
/-- The unit `ψ(1,1)⁻¹ δ_1`. -/
def twistedOne (ψ : L → L → kˣ) : 𝟙_ (VecG k ω) ⟶ subgroupObj ω L :=
  ofMat (Matrix.of fun (_ : PUnit) (c : L) => if c = 1 then (((ψ 1 1)⁻¹ : kˣ) : k) else 0) (by
    intro _ (c : L) h
    simp only [Matrix.of_apply]
    rw [if_neg]
    intro hp
    apply h
    rw [hp]
    rfl)

open scoped Classical in
theorem mat_twistedMul (ψ : L → L → kˣ) (p : L × L) (c : L) :
    mat (twistedMul ω L ψ) p c = if p.1 * p.2 = c then (ψ p.1 p.2 : k) else 0 := rfl

open scoped Classical in
theorem mat_twistedOne (ψ : L → L → kˣ) (i : PUnit) (c : L) :
    mat (twistedOne ω L ψ) i c = if c = 1 then (((ψ 1 1)⁻¹ : kˣ) : k) else 0 := rfl

open scoped Classical in
theorem mat_whiskerRight_twistedMul (ψ : L → L → kˣ) (f : (subgroupObj ω L) ⊗ subgroupObj ω L ⟶
    subgroupObj ω L) (p : (L × L) × L) (c : L) :
    mat (twistedMul ω L ψ ▷ subgroupObj ω L ≫ f) p c =
      (ψ p.1.1 p.1.2 : k) * mat f (p.1.1 * p.1.2, p.2) c := by
  let _ := Fintype.ofFinite L
  rw [mat_comp_apply]
  refine (Fintype.sum_eq_single (α := L × L) (p.1.1 * p.1.2, p.2) fun q hq => ?_).trans ?_
  · rw [mat_whiskerRight, mat_twistedMul]
    by_cases h1 : p.2 = q.2
    · by_cases h2 : p.1.1 * p.1.2 = q.1
      · exact absurd (Prod.ext h2.symm h1.symm) hq
      · simp [h2]
    · simp [h1]
  · rw [mat_whiskerRight, mat_twistedMul]
    simp

open scoped Classical in
theorem mat_whiskerLeft_twistedMul (ψ : L → L → kˣ) (f : (subgroupObj ω L) ⊗ subgroupObj ω L ⟶
    subgroupObj ω L) (p : L × L × L) (c : L) :
    mat (subgroupObj ω L ◁ twistedMul ω L ψ ≫ f) p c =
      (ψ p.2.1 p.2.2 : k) * mat f (p.1, p.2.1 * p.2.2) c := by
  let _ := Fintype.ofFinite L
  rw [mat_comp_apply]
  refine (Fintype.sum_eq_single (α := L × L) (p.1, p.2.1 * p.2.2) fun q hq => ?_).trans ?_
  · rw [mat_whiskerLeft, mat_twistedMul]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2.1 * p.2.2 = q.2
      · exact absurd (Prod.ext h1.symm h2.symm) hq
      · simp [h2]
    · simp [h1]
  · rw [mat_whiskerLeft, mat_twistedMul]
    simp

variable {ω L}

theorem twistedMul_assoc (hψ : IsTwistedCochain ω L ψ) :
    twistedMul ω L ψ ▷ subgroupObj ω L ≫ twistedMul ω L ψ =
      (α_ _ _ _).hom ≫ subgroupObj ω L ◁ twistedMul ω L ψ ≫ twistedMul ω L ψ := by
  apply hom_ext
  rintro ⟨⟨a, b⟩, c⟩ d
  erw [mat_whiskerRight_twistedMul, mat_associator_hom_comp, mat_whiskerLeft_twistedMul]
  classical
  have h := congrArg Units.val (hψ a b c)
  simp only [Units.val_mul] at h
  simp only [mat_twistedMul, subgroupObj_deg, mul_ite, mul_zero, mul_assoc]
  split_ifs
  · exact h
  · rfl

theorem twistedOne_mul (hψ : IsTwistedCochain ω L ψ) :
    twistedOne ω L ψ ▷ subgroupObj ω L ≫ twistedMul ω L ψ = (λ_ _).hom := by
  apply hom_ext
  rintro ⟨⟨⟩, a⟩ d
  classical
  let _ := Fintype.ofFinite L
  rw [mat_comp_apply]
  refine (Fintype.sum_eq_single (α := L × L) (1, a) fun q hq => ?_).trans ?_
  · rw [mat_whiskerRight, mat_twistedOne]
    by_cases h1 : a = q.2
    · by_cases h2 : q.1 = 1
      · exact absurd (Prod.ext h2 h1.symm) hq
      · simp [h2]
    · simp [h1]
  · erw [mat_whiskerRight, mat_twistedOne, mat_twistedMul, mat_leftUnitor_hom]
    simp only [if_true, one_mul, subgroupObj_deg]
    rw [hψ.map_one_left a]
    split_ifs
    · simp [Units.val_inv_eq_inv_val]
    · simp

theorem twistedMul_one (hψ : IsTwistedCochain ω L ψ) :
    subgroupObj ω L ◁ twistedOne ω L ψ ≫ twistedMul ω L ψ = (ρ_ _).hom := by
  apply hom_ext
  rintro ⟨a, ⟨⟩⟩ d
  classical
  let _ := Fintype.ofFinite L
  rw [mat_comp_apply]
  refine (Fintype.sum_eq_single (α := L × L) (a, 1) fun q hq => ?_).trans ?_
  · rw [mat_whiskerLeft, mat_twistedOne]
    by_cases h1 : a = q.1
    · by_cases h2 : q.2 = 1
      · exact absurd (Prod.ext h1.symm h2) hq
      · simp [h2]
    · simp [h1]
  · erw [mat_whiskerLeft, mat_twistedOne, mat_twistedMul, mat_rightUnitor_hom]
    simp only [if_true, mul_one, subgroupObj_deg]
    rw [hψ.map_one_right a]
    split_ifs
    · simp [mul_comm (ω.1 a 1 1 : k)]
    · simp

variable (ω L ψ)

/-- The twisted group algebra `A(L, ψ)` of an admissible pair: the object `⊕_{a ∈ L} δ_a` of
`Vec_G^ω` with the multiplication whose component `δ_a ⊗ δ_b ⟶ δ_{ab}` is `ψ a b` times the
identity, and with the unit `ψ(1,1)⁻¹ δ_1`. It is an associative unital algebra in `Vec_G^ω`.

See more: egno-tensor-categories p.304
See more: standard textbooks
Convention: `G` is any group with its elements in the lowest universe, `L` a finite subgroup and `ω` any 3-cocycle; the source takes `G` finite. -/
def twistedGroupAlgebra (hψ : IsTwistedCochain ω L ψ) : Mon (VecG k ω) where
  X := subgroupObj ω L
  mon :=
    { one := twistedOne ω L ψ
      mul := twistedMul ω L ψ
      one_mul := twistedOne_mul hψ
      mul_one := twistedMul_one hψ
      mul_assoc := twistedMul_assoc hψ }

/-- The left `A(L, ψ)`-modules in `Vec_G^ω` with all their structures: the category of module
objects, the sums and scalar multiples of module maps, and the right action of `Vec_G^ω` by
tensor product. -/
@[reducible]
def twistedModuleBundle (hψ : IsTwistedCochain ω L ψ) :
    (M : Type (max u 1)) × (_ : Category.{u} M) × (_ : Preadditive M) × (_ : Linear k M) ×
      MonoidalRightAction (VecG k ω) M :=
  ⟨CategoryTheory.Mod (VecG k ω) (twistedGroupAlgebra ω L ψ hψ).X, inferInstance,
    Mod.preadditive _, Mod.linear _ k, Mod.rightAction _⟩

/-- The category `M(L, ψ)` of left `A(L, ψ)`-modules in `Vec_G^ω`, with its structure of a right
module category over `Vec_G^ω`: an object `X` sends a module `M` to `M ⊗ X`, on which the algebra
acts through the inverse associator followed by its action on `M`, and the associativity and unit
constraints are those of `Vec_G^ω`. Its morphisms are the module maps, with the sums and scalar
multiples of the underlying morphisms.

`TwistedModuleCat ω L ψ hψ` is the type of objects of `VecG.twistedModuleBundle ω L ψ hψ`, and
the instances declared after it are the other components of that package.

See more: egno-tensor-categories p.304 -/
abbrev TwistedModuleCat (hψ : IsTwistedCochain ω L ψ) : Type (max u 1) :=
  (twistedModuleBundle ω L ψ hψ).1

variable {ω L ψ}

instance TwistedModuleCat.instCategory (hψ : IsTwistedCochain ω L ψ) :
    Category.{u} (TwistedModuleCat ω L ψ hψ) :=
  (twistedModuleBundle ω L ψ hψ).2.1

instance TwistedModuleCat.instPreadditive (hψ : IsTwistedCochain ω L ψ) :
    Preadditive (TwistedModuleCat ω L ψ hψ) :=
  (twistedModuleBundle ω L ψ hψ).2.2.1

instance TwistedModuleCat.instLinear (hψ : IsTwistedCochain ω L ψ) :
    Linear k (TwistedModuleCat ω L ψ hψ) :=
  (twistedModuleBundle ω L ψ hψ).2.2.2.1

/-- The right action of `Vec_G^ω` on `M(L, ψ)`: an object `X` sends a left `A(L, ψ)`-module `M` to
`M ⊗ X`, on which the algebra acts through the inverse associator and its action on `M`, and a
morphism to its whiskering. The associativity constraint `M ⊗ (X ⊗ Y) ≅ (M ⊗ X) ⊗ Y` is the
inverse associator of `Vec_G^ω`, so it carries values of `ω`, and the unit constraint is the right
unitor.

See more: egno-tensor-categories p.304
See more: egno-tensor-categories p.160
See more: egno-tensor-categories p.161
Convention: left modules carry the right action by tensoring on the right, as p.304 has it; this is the mirror of the left action of p.160 (7.14) on right modules, with the same constraints read from the other side. -/
instance TwistedModuleCat.instRightAction (hψ : IsTwistedCochain ω L ψ) :
    MonoidalRightAction (VecG k ω) (TwistedModuleCat ω L ψ hψ) :=
  (twistedModuleBundle ω L ψ hψ).2.2.2.2

end VecG

end TensorCat
