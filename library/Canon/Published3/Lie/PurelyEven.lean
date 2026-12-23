/-
The Lie algebra given by a purely even Lie superalgebra.
-/
import Canon.LieSuper.Basic
import Mathlib.Algebra.Lie.Basic

/-!
# Purely even Lie superalgebras

On elements of degree `0` the identities of a Lie superalgebra carry no signs.  So a Lie
superalgebra whose odd part is zero is an ordinary Lie algebra with the same bracket.

## Main definitions

* `Published3.PurelyEven.lieRing`: a purely even Lie superalgebra as a Lie ring.
* `Published3.PurelyEven.lieAlgebra`: its structure of a Lie algebra.
-/

namespace Published3.PurelyEven

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {g : LieSuperalgebraB R L}

/-- In a purely even Lie superalgebra every element is even. -/
theorem mem_part_zero (hg : g.part 1 = ⊥) (x : L) : x ∈ g.part 0 := by
  have h := g.isCompl.sup_eq_top
  rw [hg, sup_bot_eq] at h
  exact h ▸ Submodule.mem_top

/-- The bracket of a purely even Lie superalgebra is antisymmetric. -/
theorem bracket_skew (hg : g.part 1 = ⊥) (x y : L) : g.bracket x y = -g.bracket y x := by
  simpa using g.bracket_skew 0 0 x y (mem_part_zero hg x) (mem_part_zero hg y)

variable [Invertible (2 : R)]

/-- The Lie ring of a purely even Lie superalgebra: a Lie superalgebra with odd part zero, over a
ring in which `2` is invertible, is a Lie ring for its own bracket.

See more: cdm-vassiliev-book p.471
See more: lieberum-vassiliev-not-from-semisimple p.2
See more: cdm-vassiliev-book p.198
See more: cdm-vassiliev-book p.199
See more: standard notion (V. G. Kac, Lie superalgebras, 1977)
Convention: the structure is on the given module; `2` is invertible in the scalars, so that `[x, x] = -[x, x]` gives `[x, x] = 0`. -/
abbrev lieRing (g : LieSuperalgebraB R L) (hg : g.part 1 = ⊥) : LieRing L where
  bracket x y := g.bracket x y
  add_lie x y z := LinearMap.map_add₂ g.bracket x y z
  lie_add x y z := map_add (g.bracket x) y z
  lie_self x := by
    have h : (2 : R) • g.bracket x x = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg, ← bracket_skew hg]
    exact (isUnit_of_invertible (2 : R)).smul_eq_zero.mp h
  leibniz_lie x y z := by
    have h := g.jacobi 0 0 0 x y z (mem_part_zero hg x) (mem_part_zero hg y) (mem_part_zero hg z)
    rw [bracket_skew hg z (g.bracket x y), bracket_skew hg z x, map_neg] at h
    simpa [← sub_eq_add_neg, sub_sub, sub_eq_zero] using h

/-- The Lie algebra of a purely even Lie superalgebra: its Lie ring with the given scalars.

See more: cdm-vassiliev-book p.471
See more: lieberum-vassiliev-not-from-semisimple p.2
See more: cdm-vassiliev-book p.198
See more: cdm-vassiliev-book p.199
See more: standard notion (V. G. Kac, Lie superalgebras, 1977)
Convention: over a commutative ring in which `2` is invertible. -/
abbrev lieAlgebra (g : LieSuperalgebraB R L) (hg : g.part 1 = ⊥) :
    letI := lieRing g hg
    LieAlgebra R L :=
  letI := lieRing g hg
  { lie_smul := fun t x y => map_smul (g.bracket x) t y }

end Published3.PurelyEven
