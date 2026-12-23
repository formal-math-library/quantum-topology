/-
Standard generators of surface groups.
-/
import Canon.SU2Rep.SymplecticVolume

/-!
# Standard generators of surface groups

## Main definition

* `Published3.IsSurfaceGenerators a b`: the elements `a i` and `b i` generate the group with the one
  relation `∏ ⁅a i, b i⁆ = 1`.
-/

namespace Published3

/-- The elements `a 0, b 0, …, a (g - 1), b (g - 1)` of the group `π` are **standard generators** of
`π` as the group of a closed oriented surface of genus `g`: they generate `π`, and the relations
between them are the consequences of the one relation `⁅a 0, b 0⁆ ⋯ ⁅a (g - 1), b (g - 1)⁆ = 1`,
where `⁅a, b⁆ = a b a⁻¹ b⁻¹`.  So `π` is the quotient of the free group on these letters by the
normal subgroup that the product of the commutators generates.

See more: goldman-symplectic-nature p.22
Convention: `g = 0` is included, with the trivial group; the orientation of the surface is not recorded. -/
def IsSurfaceGenerators {π : Type*} [Group π] {g : ℕ} (a b : Fin g → π) : Prop :=
  SU2Rep.IsStandardGenerators a b

end Published3
