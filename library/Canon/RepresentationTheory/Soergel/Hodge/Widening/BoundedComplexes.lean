import Canon.RepresentationTheory.Soergel.Hodge
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

open CategoryTheory Limits

namespace HomotopyCategory.BoundedWidening

/-- `ℤ/2` as a `ℤ`-module.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.1, unnumbered, pdf p. 29.
Catalogue: rt-def-bounded-complexes-soergel-bimodules-their-homotopy-category. -/
abbrev Z2 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

/-- `ℤ/2 ≠ 0`.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.1, unnumbered, pdf p. 29.
Catalogue: rt-def-bounded-complexes-soergel-bimodules-their-homotopy-category. -/
theorem not_isZero_Z2 : ¬ IsZero Z2 := fun h ↦ by
  have : Subsingleton (ZMod 2) := ModuleCat.subsingleton_of_isZero h
  exact absurd (Subsingleton.elim (1 : ZMod 2) 0) (by decide)

/-- Fact (1): `single₀ (ℤ/2)` has `ℤ/2 ≠ 0` in cohomological degree `0`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.1, unnumbered, pdf p. 29.
Catalogue: rt-def-bounded-complexes-soergel-bimodules-their-homotopy-category. -/
theorem single₀_Z2_X_zero_not_isZero :
    ¬ IsZero (Quotient.as ((HomotopyCategory.Bounded.single₀ (ModuleCat.{0} ℤ)).obj Z2).obj
      |>.X 0) := fun hz ↦
  not_isZero_Z2 (hz.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z2).symm)

/-- Fact (1): `single₀ (ℤ/2)` is a non-zero object of `K^b(ℤ-Mod)`: a null-homotopy of its identity
would be zero in degree `0`, the differentials of a complex in one degree being zero.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.1, unnumbered, pdf p. 29.
Catalogue: rt-def-bounded-complexes-soergel-bimodules-their-homotopy-category. -/
theorem single₀_Z2_not_isZero :
    ¬ IsZero ((HomotopyCategory.Bounded.single₀ (ModuleCat.{0} ℤ)).obj Z2) := by
  intro hz
  let K := (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj Z2
  have hq : IsZero ((HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj K) :=
    Functor.map_isZero (ObjectProperty.ι _) hz
  have w : (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).map (𝟙 K) =
      (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).map 0 := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact (IsZero.iff_id_eq_zero _).mp hq
  have hc := (HomotopyCategory.homotopyOfEq _ _ w).comm 0
  have hd : ∀ i j, K.d i j = 0 := fun i j ↦ by simp [K]
  simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero, dNext, prevD, hd,
    zero_comp, comp_zero, AddMonoidHom.mk'_apply] at hc
  exact single₀_Z2_X_zero_not_isZero ((IsZero.iff_id_eq_zero _).mpr hc)

/-- `2 • 𝟙 = 0` on `ℤ/2`.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.1, unnumbered, pdf p. 29.
Catalogue: rt-def-bounded-complexes-soergel-bimodules-their-homotopy-category. -/
theorem two_smul_id_Z2 : (2 : ℤ) • 𝟙 Z2 = 0 := by
  ext x
  simp [two_smul, CharTwo.add_self_eq_zero]

/-- Fact (2): the Hom-groups of `C = ℤ-Mod` are not `ℚ`- (let alone `ℝ`-) vector spaces: a morphism
`f` with `2 • f = 0` need not be zero. The source's `C`, Soergel bimodules over `R = Sym(𝔥^*)` for a
real vector space `𝔥`, has real vector spaces for Hom-groups.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.1, unnumbered, pdf p. 14.
Catalogue: rt-def-bounded-complexes-soergel-bimodules-their-homotopy-category. -/
theorem not_hom_torsionFree :
    ¬ ∀ (X Y : ModuleCat.{0} ℤ) (f : X ⟶ Y), (2 : ℤ) • f = 0 → f = 0 := fun h ↦
  not_isZero_Z2 ((IsZero.iff_id_eq_zero _).mpr (h Z2 Z2 (𝟙 Z2) two_smul_id_Z2))

end HomotopyCategory.BoundedWidening
