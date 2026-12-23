import Canon.AlgebraicGeometry.Stack.BunG.Moduli
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.Data.ZMod.Defs

noncomputable section

open CategoryTheory

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.Moduli

/-- `Rep_ℚ(ℤ/2)`, representations of `ℤ/2` on `ℚ`-vector spaces. -/
abbrev RepZ2 : Type 1 := Action (ModuleCat.{0} ℚ) (Multiplicative (ZMod 2))

/-- The fibre functor `oblv : Rep_ℚ(ℤ/2) → Vect_ℚ` (symmetric monoidal). -/
abbrev oblvZ2 : RepZ2 ⥤ ModuleCat.{0} ℚ := Action.forget (ModuleCat.{0} ℚ) (Multiplicative (ZMod 2))

/-- The point of `Maps(Rep(ℤ/2), ℤ/2)^rigid(pt)` given by the identity homomorphism `ℤ/2 → ℤ/2`:
`F = 𝟭 : Rep_ℚ(ℤ/2) → Rep_ℚ(ℤ/2)` with `oblv ∘ F ≅ oblv` the left unitor (`u = φ = oblv`,
`S = pt`, `QCoh(pt) = Vect_ℚ`). -/
def rigidifiedMapsRepZ2 : Functor.RigidifiedMaps oblvZ2 oblvZ2 :=
  ⟨𝟭 _, Functor.leftUnitor _, inferInstance⟩

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.Moduli
