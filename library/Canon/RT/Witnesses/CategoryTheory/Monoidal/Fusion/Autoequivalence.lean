import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence
import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence.Sanity

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.LinDisc

namespace RT.Witnesses.CategoryTheory.Monoidal.Fusion.Autoequivalence

section General

variable {k : Type} [Field k] {H : Type} [CommGroup H]

/-- Tensoring on the left with the simple object `z` of `Vec_H`, an autoequivalence of
`LinDisc k H` with inverse tensoring with `z⁻¹`. -/
def tensorEquiv (z : H) : LinDisc k H ≌ LinDisc k H :=
  CategoryTheory.Equivalence.mk (tensorLeft (LinDisc.mk z)) (tensorLeft (LinDisc.mk z⁻¹))
    (NatIso.ofComponents (fun X => isoOfEq (inv_mul_cancel_left z X.as).symm)
      (fun _ => hom_ext (by simp [isoOfEq, homOfEq])))
    (NatIso.ofComponents (fun X => isoOfEq (mul_inv_cancel_left z X.as))
      (fun _ => hom_ext (by simp [isoOfEq, homOfEq])))

/-- `z ⊗ -` keeps scalars. -/
@[simp] theorem tensorEquiv_map_val (z : H) {X Y : LinDisc k H} (f : X ⟶ Y) :
    ((tensorEquiv z).functor.map f).1 = f.1 := rfl

/-- The left lineator `c ⊗ (z ⊗ m) ≅ z ⊗ (c ⊗ m)` of `z ⊗ -` (the half-braiding of the central
object `z`, trivial since `H` is abelian). -/
instance tensorEquiv_leftLinear (z : H) :
    (tensorEquiv (k := k) z).functor.LeftLinear (LinDisc k H) where
  μₗ c m := homOfEq (mul_left_comm c.as z m.as) 1
  δₗ c m := homOfEq (mul_left_comm z c.as m.as) 1
  μₗ_naturality_left := by intros; exact hom_ext (by simp [homOfEq])
  μₗ_naturality_right := by intros; exact hom_ext (by simp [homOfEq])
  μₗ_associativity := by intros; exact hom_ext (by simp [homOfEq])
  μₗ_unitality := by intros; exact hom_ext (by simp [homOfEq])
  δₗ_naturality_left := by intros; exact hom_ext (by simp [homOfEq])
  δₗ_naturality_right := by intros; exact hom_ext (by simp [homOfEq])
  δₗ_associativity := by intros; exact hom_ext (by simp [homOfEq])
  δₗ_unitality_inv := by intros; exact hom_ext (by simp [homOfEq])
  μₗ_comp_δₗ := by intros; exact hom_ext (by simp [homOfEq])
  δₗ_comp_μₗ := by intros; exact hom_ext (by simp [homOfEq])

/-- The right lineator `(z ⊗ m) ⊗ d ≅ z ⊗ (m ⊗ d)` of `z ⊗ -`, the associator. -/
instance tensorEquiv_rightLinear (z : H) :
    (tensorEquiv (k := k) z).functor.RightLinear (LinDisc k H) where
  μᵣ m d := homOfEq (mul_assoc z m.as d.as) 1
  δᵣ m d := homOfEq (mul_assoc z m.as d.as).symm 1
  μᵣ_naturality_left := by intros; exact hom_ext (by simp [homOfEq])
  μᵣ_naturality_right := by intros; exact hom_ext (by simp [homOfEq])
  μᵣ_associativity := by intros; exact hom_ext (by simp [homOfEq])
  μᵣ_unitality := by intros; exact hom_ext (by simp [homOfEq])
  δᵣ_naturality_left := by intros; exact hom_ext (by simp [homOfEq])
  δᵣ_naturality_right := by intros; exact hom_ext (by simp [homOfEq])
  δᵣ_associativity := by intros; exact hom_ext (by simp [homOfEq])
  δᵣ_unitality_inv := by intros; exact hom_ext (by simp [homOfEq])
  μᵣ_comp_δᵣ := by intros; exact hom_ext (by simp [homOfEq])
  δᵣ_comp_μᵣ := by intros; exact hom_ext (by simp [homOfEq])

/-- `z ⊗ -` as a bimodule autoequivalence of the regular `Vec_H`-bimodule, `H` abelian. -/
def tensorBimoduleAuto (z : H) :
    BimoduleAutoequivalence (LinDisc k H) (LinDisc k H) where
  toEquivalence := tensorEquiv z
  middle_compat _ _ _ := hom_ext rfl

end General

/-- `Z = Aut_D(D)` for `D = Vec_{ℤ/2}` over `ℚ`: tensoring with the non-trivial simple object (the
generator of `ℤ/2`, central as `ℤ/2` is abelian) is a bimodule autoequivalence of the regular
bimodule. ENO, Fusion categories and homotopy theory, §8.2, p. 42. -/
def vecZ2_generator_bimoduleAuto :
    BimoduleAutoequivalence (LinDisc ℚ (Multiplicative (ZMod 2)))
      (LinDisc ℚ (Multiplicative (ZMod 2))) :=
  tensorBimoduleAuto (Multiplicative.ofAdd 1)

/-- The underlying bimodule endofunctor `z ⊗ -` of the regular `Vec_{ℤ/2}`-bimodule over `ℚ`, `z`
the generator. ENO, Fusion categories and homotopy theory, §8.2, p. 42. -/
def vecZ2_generator_bimoduleEndofunctor :
    BimoduleEndofunctor (LinDisc ℚ (Multiplicative (ZMod 2)))
      (LinDisc ℚ (Multiplicative (ZMod 2))) :=
  vecZ2_generator_bimoduleAuto.toBimoduleEndofunctor

/-- The model is not the identity: it sends the unit object `1` to the generator. -/
theorem vecZ2_generator_bimoduleAuto_obj_one :
    (vecZ2_generator_bimoduleAuto.toEquivalence.functor.obj (LinDisc.mk 1)).as =
      Multiplicative.ofAdd 1 :=
  mul_one _

end RT.Witnesses.CategoryTheory.Monoidal.Fusion.Autoequivalence
