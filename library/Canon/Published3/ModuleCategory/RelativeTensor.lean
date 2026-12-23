import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Relative tensor products in a module category

Let an algebra `F` in a monoidal category `A` act from the right on an object `P` of a right module
category over `A`, and from the left on an object `N` of `A`.  The relative tensor product `P ⊗_F N`
is the largest quotient of `P ⊙ N` on which the two actions of `F` agree.  It is formed in quantum
Hamiltonian reduction, where `F` acts on `P` through a quantum moment map.

## Main definitions

* `Published3.relativeTensor ρ N`: the relative tensor product `P ⊗_F N`.
-/

namespace Published3

open CategoryTheory Limits MonoidalCategory MonoidalRightAction MonObj

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {M : Type u'} [Category.{v} M]
  [MonoidalRightAction A M]

/-- The **relative tensor product** `P ⊗_F N` over an algebra `F` in a monoidal category `A`, where
`F` acts from the right on the object `P` of a right module category by an algebra map `ρ` to the
internal endomorphisms of `P`, and `N` is a left `F`-module in `A`: the coequalizer of the two maps
from `P ⊙ (F ⊗ N)` to `P ⊙ N` in which `F` acts on `P` and on `N`.

See more: egno-tensor-categories p.162 ; lurie-ha p.578 ; bzbj-quantum-character-varieties p.31
Convention: `P` lies in any right module category that has coequalizers, as in Lurie's remark; in the other sources it is `A` itself. A right action of `F` on `P` is the same as an algebra map `ρ` (proved). -/
noncomputable def relativeTensor [HasCoequalizers M] {F : Mon A} {P : M}
    [(actionLeft A P).IsLeftAdjoint] (ρ : F ⟶ internalEnd P) (N : A) [ModObj F.X N] : M :=
  coequalizer ((αᵣ P F.X N).hom ≫ (P ⊴ᵣ ρ.hom ≫ internalHomEv P P) ⊵ᵣ N) (P ⊴ᵣ γ[F.X, N])

end Published3
