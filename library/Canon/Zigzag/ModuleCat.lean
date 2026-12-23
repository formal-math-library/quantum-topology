import Canon.GradedModule.Basic
import Canon.Zigzag.Algebra
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The category of finitely generated graded modules over the zigzag algebra

For a field `k` the graded left modules over `A_m = ZigzagAlgebra k m`, graded by the length of
paths, with the linear maps that keep degrees, form a category, of which the finitely generated
modules form a full subcategory.

## Main definitions

* `ZigzagAlgebra.finiteModules`: finite generation, as a property of graded modules.
* `ZigzagAlgebra.ModuleCat k m`: the category of finitely generated graded modules.
* `ZigzagAlgebra.ModuleCat.underlying`, `ZigzagAlgebra.ModuleCat.part` and
  `ZigzagAlgebra.ModuleCat.linearMaps`: the module under an object, its part of a given degree and
  the linear maps under the morphisms.
-/

universe u

open CategoryTheory

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

variable (k m) in
/-- Finite generation of a graded module over the zigzag algebra.

See more: khovanov-functor-valued-tangles p.69
Convention: finite generation of the underlying module. -/
def finiteModules : ObjectProperty (GradedModuleCatB (grading k m)) :=
  fun M => Module.Finite (ZigzagAlgebra k m) M

variable (k m) in
/-- The category of finitely generated graded left modules over the zigzag algebra, with the
degree-preserving linear maps.

See more: khovanov-functor-valued-tangles p.69
Convention: graded modules, as in the graded form of the result; a morphism `f` is the linear map `f.hom.1`. -/
abbrev ModuleCat : Type (u + 1) :=
  (finiteModules k m).FullSubcategory

/-- The module under an object, without its grading. -/
def ModuleCat.underlying (M : ModuleCat k m) : _root_.ModuleCat.{u} (ZigzagAlgebra k m) :=
  _root_.ModuleCat.of (ZigzagAlgebra k m) M.obj

/-- The part of degree `n` of an object. -/
def ModuleCat.part (M : ModuleCat k m) (n : ℤ) : AddSubgroup (ModuleCat.underlying M) :=
  M.obj.deg n

/-- The linear maps of the underlying modules that are morphisms. -/
def ModuleCat.linearMaps (M N : ModuleCat k m) :
    Set (ModuleCat.underlying M →ₗ[ZigzagAlgebra k m] ModuleCat.underlying N) :=
  Set.range fun f : M ⟶ N => f.hom.1

end ZigzagAlgebra
