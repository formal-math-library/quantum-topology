/-
The presentable linear category of modules over an algebra.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.Lemmas.Links3.Category.ModulePresentable

/-!
# The presentable linear category of modules over an algebra

For an algebra `a` in a presentable `k`-linear monoidal category the modules over `a` are again a
presentable `k`-linear category.

## Main definition

* `Published3.modulePr A a`: the category of modules over `a`, as an object of `Pr k`.
-/

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [CommRing k]

/-- The category of modules over an algebra `a` in a tensor category `A`, that is, in a presentable
`k`-linear category with a tensor product that is `k`-linear and cocontinuous in each variable, as a
presentable `k`-linear category.  A module is an object `M` of `A` with an associative and unital
action `a ⊗ M ⟶ M`, and sums and multiples of morphisms are those of `A`.

See more: brochier-jordan-snyder-dualizability p.53 -/
def modulePr (A : Pr.{w, v, u} k) [MonoidalCategory A] [Pr.IsTensorCategory k A] (a : A)
    [MonObj a] : Pr.{w, v, max u v} k :=
  have h := (Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 a
  have hadd {X Y : A} (f g : X ⟶ Y) : a ◁ (f + g) = a ◁ f + a ◁ g := h.choose.map_add
  have hsmul {X Y : A} (r : k) (f : X ⟶ Y) : a ◁ (r • f) = r • a ◁ f :=
    h.choose_spec.1.map_smul f r
  letI : Preadditive (Mod A a) := Mod.preadditiveOfAdditiveAction hadd
  letI : Linear k (Mod A a) := Mod.linearOfSMulAction k hadd hsmul
  have : Limits.PreservesColimitsOfSize.{v, v} (tensorLeft a) := h.choose_spec.2
  { carrier := Mod A a
    isLocallyPresentable := isLocallyPresentable_mod a }

end Published3
