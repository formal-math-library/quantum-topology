/-
Tests for the field theory of `R[X]/(X² - t)` on decorated cobordisms.
-/
import Canon.BarNatan.ElementaryCobordism
import Canon.BarNatan.KhovanovEntry
import Canon.Lemmas.Links3.Khovanov.DecoratedTheory
import Canon.Published3.Khovanov.DecoratedTheory
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the field theory of `R[X]/(X² - t)` on decorated cobordisms

The disks give the unit and the counit, a dot multiplies by `X`, and two dots or a sphere with three
dots multiply by `t`.  For `t = 0` the cobordisms without dots act as in Khovanov's field theory.
-/

namespace Published3

namespace DecoratedTheorySanity

open CategoryTheory BarNatan KhovanovB Finset

/-- The connected surface of genus `0` with `d` dots from `a` circles to `b` circles. -/
def connected (a b d : ℕ) : DottedCobordism (Smoothing.circles a) (Smoothing.circles b) where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => d
  dots_congr := fun _ _ _ => rfl
  closed := 0

universe u

variable {R : Type u} [CommRing R] [Algebra (ZMod 2) R] (t : R)

/-- The coefficient of the state `S'` in the image of the state `S` under a morphism. -/
noncomputable def entry {O O' : Smoothing 0} (f : Wehrli.CobEll.of O ⟶ Wehrli.CobEll.of O')
    (S : Finset O.Loop) (S' : Finset O'.Loop) : R :=
  (ModuleCat.Hom.hom ((decoratedFieldTheory t).map f) :
    (Finset O.Loop → R) →ₗ[R] (Finset O'.Loop → R)) (Pi.single S 1) S'

/-! ### Values over the field with two elements -/

/-- Value. The disk bounded by an outgoing circle is `1`, and with one dot it is `X`. -/
theorem entry_disk :
    entry (1 : ZMod 2) (Wehrli.CobEll.homMk (connected 0 1 0)) ∅ ∅ = 1 ∧
      entry (1 : ZMod 2) (Wehrli.CobEll.homMk (connected 0 1 1)) ∅ ∅ = 0 := by
  refine ⟨(decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_,
    (decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_⟩ <;> decide

/-- Value. The disk bounded by an incoming circle is the counit, `ε 1 = 0` and `ε X = 1`. -/
theorem entry_counit :
    entry (1 : ZMod 2) (Wehrli.CobEll.homMk (connected 1 0 0)) ∅ ∅ = 0 ∧
      entry (1 : ZMod 2) (Wehrli.CobEll.homMk (connected 1 0 0)) {(0 : Fin 1)} ∅ = 1 := by
  refine ⟨(decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_,
    (decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_⟩ <;> decide

/-- Value. The pair of pants with one outgoing circle is the product: for `t = 1` it takes `X ⊗ X`
to `1`, with no term in `X`. -/
theorem entry_mul :
    entry (1 : ZMod 2) (Wehrli.CobEll.homMk (connected 2 1 0)) univ ∅ = 1 ∧
      entry (1 : ZMod 2) (Wehrli.CobEll.homMk (connected 2 1 0)) univ univ = 0 := by
  refine ⟨(decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_,
    (decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_⟩ <;> decide

/-- Value. The pair of pants with one incoming circle is the coproduct: for `t = 1` the term in
`1 ⊗ 1` is `0` for `1` and `1` for `X`, and the term in `X ⊗ X` is `0` for `1` and `1` for `X`. -/
theorem entry_comul :
    (entry (1 : ZMod 2) (Wehrli.CobEll.homMk (connected 1 2 0)) ∅ ∅ = 0 ∧
      entry (1 : ZMod 2) (Wehrli.CobEll.homMk (connected 1 2 0)) univ ∅ = 1) ∧
    entry (1 : ZMod 2) (Wehrli.CobEll.homMk (connected 1 2 0)) ∅ univ = 0 ∧
      entry (1 : ZMod 2) (Wehrli.CobEll.homMk (connected 1 2 0)) univ univ = 1 := by
  refine ⟨⟨(decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_,
    (decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_⟩,
    (decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_,
    (decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_⟩ <;> decide

/-- Value. Two dots on a cylinder act as the identity for `t = 1`, the parameter of Lee's theory. -/
theorem entry_two_dots_one :
    entry (1 : ZMod 2) (Wehrli.CobEll.homMk (connected 1 1 2)) ∅ ∅ = 1 := by
  refine (decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_
  decide

/-- Non-example. Two dots on a cylinder do not act as the identity for `t = 0`, the parameter of
Khovanov's theory: they act as zero. -/
theorem entry_two_dots_zero :
    entry (0 : ZMod 2) (Wehrli.CobEll.homMk (connected 1 1 2)) ∅ ∅ = 0 := by
  refine (decoratedFieldTheory_map_homMk_single _ _ _ _).trans ?_
  decide

/-! ### Properties -/

/-- Value. A collection of `n` circles is sent to a free module of rank `2 ^ n`. -/
theorem finrank_obj [Nontrivial R] (O : Smoothing 0) :
    Module.finrank R ((decoratedFieldTheory t).obj (Wehrli.CobEll.of O)) =
      2 ^ Fintype.card O.Loop :=
  (Module.finrank_fintype_fun_eq_card R).trans Fintype.card_finset

/-- Property. A further sphere with three dots multiplies by `t`. -/
theorem entry_addClosed {O O' : Smoothing 0} (C : DottedCobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    entry t (Wehrli.CobEll.homMk (C.addClosed 0 3)) S S' =
      t * entry t (Wehrli.CobEll.homMk C) S S' := by
  rw [entry, entry, decoratedFieldTheory_map_homMk_single, decoratedFieldTheory_map_homMk_single,
    dottedEntry_addClosed]
  congr 1
  simp [componentValue, rankTwoCounit, pow_succ]

/-- Property. For `t = 0` a cobordism without dots acts as in Khovanov's field theory. -/
theorem entry_ofCobordism {O O' : Smoothing 0} (C : Cobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    entry (0 : R) (Wehrli.CobEll.homMk (DottedCobordism.ofCobordism C)) S S' =
      C.khovanovEntry S S' := by
  rw [entry, decoratedFieldTheory_map_homMk_single, dottedEntry_ofCobordism]

/-- Property. The action is additive in the morphism. -/
theorem map_add {X Y : Wehrli.CobEll 0} (f g : X ⟶ Y) :
    (decoratedFieldTheory t).map (f + g) =
      (decoratedFieldTheory t).map f + (decoratedFieldTheory t).map g :=
  (decoratedFieldTheory t).map_add

end DecoratedTheorySanity

end Published3
