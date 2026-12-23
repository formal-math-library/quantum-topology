import Canon.CobordismLurie.ComponentInclusion
import Canon.CobordismLurie.FunctorMaps
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete

/-!
# The universal part with duals, for targets of any size

Every symmetric monoidal `(∞, n)`-category, of whatever universe, has a part with duals through
which all symmetric monoidal functors into it from categories with duals in that universe factor,
in a way unique up to a contractible space of choices, and the objects of this part are the fully
dualizable ones.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie

namespace StandardForms.AnySize

/-- **The universal part with duals, for targets of any size.** Let `n ≥ 1` and let `C` be a
symmetric monoidal `(∞, n)`-category, of whatever universe. There are a symmetric monoidal
`(∞, n)`-category `Cfd` in that universe and a map `i : Cfd ⟶ C` of `Γ`-objects such that: (1)
`Cfd` has duals; (2) for every symmetric monoidal `(∞, n)`-category `D` with duals, composition
with `i` is a weak homotopy equivalence from the space of symmetric monoidal functors `D → Cfd` to
that of the functors `D → C`; (3) `i` is an inclusion of path components at every level of every
value, and an object of `C` is equivalent to one in the image of `i` exactly when it is fully
dualizable, that is, equivalent to the image of an object under some map into `C` from a symmetric
monoidal n-fold Segal space with duals.

Catalogue: qt-thm-w-std-anysize-universal-part-with-duals

See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: symmetric monoidal (∞,n)-categories are symmetric monoidal complete n-fold Segal spaces, C, Cfd and every D having their spaces in one universe, which is arbitrary; existence and uniqueness of the factorisation are read as a weak equivalence of spaces of functors. -/
theorem universal_part_with_duals (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C) :
    ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (i : Cfd ⟶ C),
      IsSymmetricMonoidalComplete Cfd ∧ HasDuals Cfd ∧
      (∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete D → HasDuals D →
        IsWeakEquivalence ((funPostcomp D i).app (op fun _ => ⦋0⦌))) ∧
      (∀ m K, IsPathComponentInclusion ((i.app m).app K)) ∧
      ∀ x : (C.obj (1 : ℕ)).Obj,
        (∃ d : (Cfd.obj (1 : ℕ)).Obj,
            IsEquivalentObj (C.obj (1 : ℕ))
              (((i.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) d) x) ↔
          IsFullyDualizable C x :=
  sorry

end StandardForms.AnySize
