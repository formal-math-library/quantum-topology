import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Chains of tori

The pieces of a chain of `g` tori and the rule that glues neighbours along annuli, in angle
coordinates on `Circle × Circle`.

* `StandardSurface.distSqOne`, `StandardSurface.distSqNegOne`: squared distances in angles to
  `(1, 1)` and to `(-1, 1)`.
* `StandardSurface.chainRegion`, `StandardSurface.ChainPiece`: the tori without their small discs;
  for `g = 0`, two discs.
* `StandardSurface.neckMap`, `StandardSurface.Neck`: the gluing of the annuli.
* `StandardSurface.ChainSpace`: the glued space, and `StandardSurface.TorusChain.mk` its points.
-/

open Set Real Complex
open scoped Classical

noncomputable section

namespace StandardSurface

/-- The square of the distance from `(1, 1)` in angle coordinates, each angle in `(-π, π]`; it
measures the discs removed in the connected sums at `(1, 1)`.

See more: juhasz-tqft-via-surgery p.35
Convention: the discs of the connected sums are chosen round in the flat metric of the angle coordinates on `S¹ × S¹`, so they are cut out by this squared distance; the source does not choose a metric. -/
def distSqOne (p : Circle × Circle) : ℝ := arg (p.1 : ℂ) ^ 2 + arg (p.2 : ℂ) ^ 2

/-- The square of the distance from `(-1, 1)` in angle coordinates, each angle in `(-π, π]`; the
first angle of `(z, w)` about `(-1, 1)` is the argument of `-z`.

See more: juhasz-tqft-via-surgery p.35
Convention: as for `distSqOne`, the discs of the connected sums are chosen round in the flat metric of the angle coordinates on `S¹ × S¹`, so those at `(-1, 1)` are cut out by this squared distance; the source does not choose a metric. -/
def distSqNegOne (p : Circle × Circle) : ℝ := arg (-(p.1 : ℂ)) ^ 2 + arg (p.2 : ℂ) ^ 2

/-- The gluing map of a connected sum at `(1, 1)` of one torus and `(-1, 1)` of the next: in
angles about these points it is `(a, b) ↦ (-a, b) / (4 (a² + b²))`, an inversion after a
reflection, which exchanges the inner and the outer side of the annuli of radii `1/4` and `1`.

See more: juhasz-tqft-via-surgery p.35
Convention: the round annuli of radii `1/4` and `1` are a choice of where the sum is made; the formula is evaluated on all of the torus, `(1, 1)` itself going to `(-1, 1)` by division by zero, and is used on the annulus `1/16 < a² + b² < 1` only. -/
def neckMap (p : Circle × Circle) : Circle × Circle :=
  (Circle.exp (π - arg (p.1 : ℂ) / (4 * distSqOne p)),
    Circle.exp (arg (p.2 : ℂ) / (4 * distSqOne p)))

/-- The number of pieces of `Σ_g`: one for each torus, and two discs for `g = 0`.

See more: juhasz-tqft-via-surgery p.35
Convention: the empty connected sum `Σ_0`, the sphere, is built from two discs, so for `g = 0` there are two pieces. -/
def chainLength : ℕ → ℕ
  | 0 => 2
  | g + 1 => g + 1

/-- Piece `k` of `Σ_g`: torus `k`, counted from `0`, without the closed discs of radius `1/4`
about the points at which it is joined to its neighbours; for `g = 0`, the open unit discs about
`(1, 1)` and `(-1, 1)`.

See more: juhasz-tqft-via-surgery p.35
Convention: the discs removed for a connected sum are round of radius `1/4` in angle coordinates, a choice of the size; the empty connected sum `Σ_0`, the sphere, is built from two open round unit discs, joined in the same way. -/
def chainRegion : (g : ℕ) → Fin (chainLength g) → Set (Circle × Circle)
  | 0, k => if k.val = 0 then {p | distSqOne p < 1} else {p | distSqNegOne p < 1}
  | g + 1, k => {p | (k.val < g → 1 / 16 < distSqOne p) ∧ (0 < k.val → 1 / 16 < distSqNegOne p)}

/-- The points of all pieces of `Σ_g`, before gluing. -/
abbrev ChainPiece (g : ℕ) :=
  {q : Fin (chainLength g) × (Circle × Circle) // q.2 ∈ chainRegion g q.1}

/-- A point of the annulus of piece `k` is glued to its image in piece `k + 1`. -/
def Neck (g : ℕ) (a b : ChainPiece g) : Prop :=
  b.1.1.val = a.1.1.val + 1 ∧ 1 / 16 < distSqOne a.1.2 ∧ distSqOne a.1.2 < 1 ∧
    b.1.2 = neckMap a.1.2

/-- The connected sum of `g` tori `Circle × Circle` in a row, as a space: torus `k` is joined to
torus `k + 1` at its point `(1, 1)` and at the point `(-1, 1)` of the latter, by gluing along an
annulus about these points; for `g = 0`, a sphere made of two discs.

See more: juhasz-tqft-via-surgery p.35
Convention: the space without its smooth structure and orientation; a connected sum is made along round annuli of radii `1/4` and `1` in angle coordinates, by the gluing map that preserves the product orientations; the empty one is the sphere, made of two discs in the same way. -/
def ChainSpace (g : ℕ) : Type := Quot (Neck g)

namespace TorusChain

instance (g : ℕ) : TopologicalSpace (ChainSpace g) :=
  inferInstanceAs (TopologicalSpace (Quot (Neck g)))

instance (g : ℕ) : Nonempty (ChainSpace g) := by
  cases g with
  | zero =>
    refine ⟨Quot.mk _ ⟨(⟨0, by decide⟩, (1, 1)), ?_⟩⟩
    simp only [chainRegion, ↓reduceIte, distSqOne, mem_ofPred_eq, Circle.coe_one, arg_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_lt_one]
  | succ g =>
    refine ⟨Quot.mk _ ⟨((0 : Fin (g + 1)), (Circle.exp π, Circle.exp π)), fun _ => ?_, nofun⟩⟩
    simp only [distSqOne, Circle.arg_exp (by linarith [pi_pos]) le_rfl]
    nlinarith [two_le_pi]

/-- The point of the chain given by the point `p` of piece `k`.

See more: juhasz-tqft-via-surgery p.35
Convention: for `p` outside the region of the piece, where the source has no point, the value is an arbitrary point, and it is used inside the region only. -/
def mk {g : ℕ} (k : Fin (chainLength g)) (p : Circle × Circle) : ChainSpace g :=
  if h : p ∈ chainRegion g k then Quot.mk _ ⟨(k, p), h⟩ else Classical.arbitrary _

end TorusChain
end StandardSurface
