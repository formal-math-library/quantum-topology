import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Canon.CategoryTheory.Triangulated.TStructure.Defs.Sanity
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Abelian

open _root_.CategoryTheory _root_.CategoryTheory.Triangulated

namespace RT.Witnesses.CategoryTheory.Triangulated.TStructure.Defs

attribute [local instance] HasDerivedCategory.standard

/-- The canonical t-structure on the derived category `D(ℤ-Mod)`. -/
noncomputable abbrev tZ : TStructure (DerivedCategory (ModuleCat.{0} ℤ)) :=
  DerivedCategory.TStructure.t

/-- The complex `ℤ` concentrated in degree `0`, as a one-variable tuple of `D(ℤ-Mod)`. -/
noncomputable def zDegZero : Unit → DerivedCategory (ModuleCat.{0} ℤ) :=
  fun _ => (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- The canonical t-structure on `D(ℤ-Mod)` is non-degenerate: an object lying in every
`D^{≤n}` (or in every `D^{≥n}`) has vanishing cohomology, hence is zero.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.3 (between 1.3.6 and 1.3.7). -/
theorem derivedZ_isNonDegenerate : tZ.IsNonDegenerate :=
  CategoryTheory.Triangulated.TStructure.Sanity.derived_isNonDegenerate

/-- The comparison morphism (1.3.20.1) `H^0 ℤ → H^0 H^0 ℤ` for the identity functor of
`D(ℤ-Mod)` (t-exact, exact in its one variable) at `ℤ` in degree `0`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4). -/
theorem nonempty_leftTExactComparison_derivedZ :
    Nonempty (TStructure.LeftTExactComparison (fun _ : Unit => tZ) tZ
      (Pi.eval (fun _ : Unit => DerivedCategory (ModuleCat.{0} ℤ)) ()) zDegZero) :=
  CategoryTheory.Triangulated.TStructure.Sanity.nonempty_leftTExactComparison_eval tZ zDegZero

/-- The comparison morphism (1.3.20.4), `n = 0`, `H^0 H^0 ℤ → H^0 ℤ` for the identity functor of
`D(ℤ-Mod)` (t-exact, exact in its one variable) at `ℤ` in degree `0`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4). -/
theorem nonempty_rightTExactComparison_derivedZ :
    Nonempty (TStructure.RightTExactComparison (fun _ : Unit => tZ) tZ
      (Pi.eval (fun _ : Unit => DerivedCategory (ModuleCat.{0} ℤ)) ()) zDegZero) :=
  CategoryTheory.Triangulated.TStructure.Sanity.nonempty_rightTExactComparison_eval tZ zDegZero

end RT.Witnesses.CategoryTheory.Triangulated.TStructure.Defs

