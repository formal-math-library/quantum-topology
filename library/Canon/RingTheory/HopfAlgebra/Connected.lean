import Canon.RingTheory.Bialgebra.Basic
import Canon.RingTheory.Bialgebra.CommMon
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.GroupLike

open Coalgebra TensorProduct CategoryTheory

universe u v

namespace Bialgebra

section Connected

variable (κ : Type u) (H : Type v) [Field κ] [Semiring H] [Bialgebra κ H]

/-- A bialgebra `H` over a field `κ` (in the source, a commutative and cocommutative Hopf
algebra) is *connected* if the group `GLike(κ̄ ⊗_κ H)` of grouplike elements of its base change to
an algebraic closure `κ̄` of `κ` is trivial: every `x ∈ κ̄ ⊗_κ H` with `Δ x = x ⊗ x` and
`ε x = 1` (comultiplication and counit over `κ̄`) equals `1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1, unnumbered
(immediately following Definition 1.0.6), p. 4.
Catalogue: ht-def-connected-hopf-algebra. -/
def IsConnected : Prop :=
  ∀ x : AlgebraicClosure κ ⊗[κ] H, IsGroupLikeElem (AlgebraicClosure κ) x → x = 1

end Connected

section Multiplicative

variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- A bialgebra `H` over `κ` (in the source, a commutative and cocommutative Hopf algebra over a
field) is *multiplicative* if it has no nonzero primitive elements: the submodule
`Prim(H) = {x | Δ x = x ⊗ 1 + 1 ⊗ x}` is zero.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 1.0.6, p. 4.
Catalogue: ht-def-multiplicative-hopf-algebra. -/
def IsMultiplicative : Prop :=
  primitives R A = ⊥

end Multiplicative

end Bialgebra

namespace CommCocommBialgCat

variable (κ : Type u) [Field κ]

/-- The category `Hopf^c_κ`: the full subcategory of `Hopf_κ` (commutative, cocommutative Hopf
algebras over the field `κ`) spanned by the connected Hopf algebras.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1, unnumbered
(immediately following Definition 1.0.6), p. 4.
Catalogue: ht-def-connected-hopf-algebra. -/
abbrev ConnectedHopfCat : Type _ :=
  ObjectProperty.FullSubcategory fun H : HopfCat.{u, v} κ => Bialgebra.IsConnected κ H.obj.obj

/-- The category `Hopf^m_κ`: the full subcategory of `Hopf_κ` (commutative, cocommutative Hopf
algebras over the field `κ`) spanned by the multiplicative Hopf algebras.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 1.0.6, p. 4.
Catalogue: ht-def-multiplicative-hopf-algebra. -/
abbrev MultiplicativeHopfCat : Type _ :=
  ObjectProperty.FullSubcategory fun H : HopfCat.{u, v} κ => Bialgebra.IsMultiplicative κ H.obj.obj

end CommCocommBialgCat
