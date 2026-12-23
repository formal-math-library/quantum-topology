/-
The Goussarov groups of string links, after Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev
knot invariants, §12.6, with a string link given by a class of framed tangles up to its framing.

Main declaration: `TangleB.FT.GoussarovGroup`.
-/
import Canon.Tangle.GammaEquivalence
import Canon.Lemmas.Tangle.GammaCongruence
import Canon.Lemmas.Tangle.ShortCircuitScalar
import Mathlib.Algebra.Category.MonCat.Basic

/-!
# The Goussarov groups of string links

The string links with `m` components, the closures of the elements of the stable pure braid
group `P_∞`, are multiplied by stacking. Stacking respects γ_{n+1}-equivalence, so it multiplies
the classes of string links for this relation: this set of classes with the induced product is
the Goussarov group `L_m(n)`.

## Main definitions

* `TangleB.FT.GoussarovGroup m n`: the monoid of classes `L_m(n)` under the product that
  stacking induces.
* `TangleB.FT.GoussarovGroup.mk`: the class of a string link.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The relation of the string links with `m` components of having the same class in `L_m(n)`:
the equivalence relation that γ_{n+1}-equivalence generates. -/
def GoussarovGroup.setoid (m n : ℕ) : Setoid (Set.range (framedStableShortCircuitClosure m)) :=
  Setoid.comap Subtype.val (Relation.EqvGen.setoid (IsGammaEquivalent m (n + 1)))

/-- The classes of the string links with `m` components modulo γ_{n+1}-equivalence. -/
def GoussarovGroup.Classes (m n : ℕ) : Type :=
  Quotient (GoussarovGroup.setoid m n)

/-- The class of `L₁` times the class of `L₂` is the class of `L₁` stacked on `L₂`, the
composite `L₂ ≫ L₁`: stacking respects the relation, so this does not depend on the
representatives. -/
noncomputable instance (m n : ℕ) : Mul (GoussarovGroup.Classes m n) :=
  ⟨Quotient.map₂
    (fun L₁ L₂ => ⟨L₂.1 ≫ L₁.1, comp_mem_range_framedStableShortCircuitClosure L₂.2 L₁.2⟩)
    (fun _ L₁' h₁ L₂ _ h₂ => eqvGen_isGammaEquivalent_comp L₂.2 L₁'.2 h₂ h₁)⟩

/-- Stacking is associative and the class of the trivial string link is neutral. -/
noncomputable instance (m n : ℕ) : Monoid (GoussarovGroup.Classes m n) where
  one := Quotient.mk _ ⟨𝟙 _, 1, framedStableShortCircuitClosure_one m⟩
  mul_assoc a b c := by
    induction a, b, c using Quotient.inductionOn₃ with
    | h L₁ L₂ L₃ =>
      exact congrArg (Quotient.mk _) (Subtype.ext (Category.assoc L₃.1 L₂.1 L₁.1).symm)
  one_mul a := by
    induction a using Quotient.inductionOn with
    | h L => exact congrArg (Quotient.mk _) (Subtype.ext (Category.comp_id L.1))
  mul_one a := by
    induction a using Quotient.inductionOn with
    | h L => exact congrArg (Quotient.mk _) (Subtype.ext (Category.id_comp L.1))

/-- The Goussarov group `L_m(n)` of string links with `m` components: the set of their classes
modulo γ_{n+1}-equivalence, with the product that stacking induces.

A string link is a closure `S(x)` of an element `x` of the stable pure braid group `P_∞` for `m`
components (`framedStableShortCircuitClosure`), up to the framing, which the relation
`IsGammaEquivalent` ignores; the index of the relation is `n + 1`. The class of `L₁` stacked on
`L₂` is the product of their classes, and the class of the trivial string link is the unit. That
every class has an inverse is the theorem of Goussarov and Habiro.

See more: cdm-vassiliev-book p.374
See more: cdm-vassiliev-book p.374
Convention: the classes with the induced product, a monoid; inverses exist by a theorem and are not data. String links are closures of stable pure braids, framing ignored; classes are those of the equivalence γ_{n+1}-equivalence generates; `L₁` on `L₂` is `L₂ ≫ L₁`; any `m`. -/
noncomputable def GoussarovGroup (m n : ℕ) : MonCat :=
  MonCat.of (GoussarovGroup.Classes m n)

namespace GoussarovGroup

/-- The class in `L_m(n)` of a string link. -/
def mk {m n : ℕ} (L : Set.range (framedStableShortCircuitClosure m)) : GoussarovGroup m n :=
  Quotient.mk (GoussarovGroup.setoid m n) L

end GoussarovGroup

end FT

end TangleB
