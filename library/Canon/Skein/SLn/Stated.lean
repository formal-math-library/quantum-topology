/-
The stated SLn skein algebra of a surface and the SLn skein algebra of closed webs.
-/
import Canon.Skein.SLn.Relations
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra

/-!
# `SLₙ` skein algebras of a surface

Both algebras are presented on webs: isotopic webs are equal, the defining relations hold, the
empty web is `1`, and a product of two webs is the web obtained by stacking the first above the
second.  Since every product of two webs is a web, the classes of webs span.

## Main definitions

* `Skein.StatedSLnSkein n o R v`: the stated `SLₙ` skein algebra at `v = q^(1/(2n))`.
* `Skein.StatedSLnSkein.mk`: the class of a stated web.
* `Skein.SLnSkeinAlgebra n o R p`: the `SLₙ` skein algebra of closed webs at `p = q^(1/n)`.
* `Skein.SLnSkeinAlgebra.mk`: the class of a closed web.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The web `W` is `W₁` stacked above `W₂`: it is the union of a web isotopic to `W₁` at positive
heights and a web isotopic to `W₂` at negative heights. -/
def FramedWeb.IsStack {n : ℕ} (W₁ W₂ W : FramedWeb I S n) : Prop :=
  ∃ U₁ U₂ : FramedWeb I S n, W₁.Isotopic U₁ ∧ W₂.Isotopic U₂ ∧
    (∀ z ∈ U₁.carrier, 0 < z.2) ∧ (∀ z ∈ U₂.carrier, z.2 < 0) ∧
    W.frames = U₁.frames ∪ U₂.frames ∧ W.vertices = U₁.vertices ∪ U₂.vertices ∧
    ∀ k, W.states k = U₁.states k ∪ U₂.states k

variable (n : ℕ) (o : Manifold.Orientation I S) (R : Type*) [CommRing R]

/-- The relations on the free algebra on stated webs that define the stated `SLₙ` skein algebra:
isotopic webs, the interior and the wall relations, the empty web and stacking. -/
def statedSLnSkeinRel (v : Rˣ) (x y : FreeAlgebra R (FramedWeb I S n)) : Prop :=
  (∃ W W' : FramedWeb I S n, W.Isotopic W' ∧ x = FreeAlgebra.ι R W ∧ y = FreeAlgebra.ι R W') ∨
  (∃ c ∈ FramedWeb.interiorRelators n o (v ^ 2) ∪ FramedWeb.wallRelators n o v,
    x = Finsupp.linearCombination R (FreeAlgebra.ι R) c ∧ y = 0) ∨
  (x = FreeAlgebra.ι R ∅ ∧ y = 1) ∨
  ∃ W₁ W₂ W : FramedWeb I S n, FramedWeb.IsStack W₁ W₂ W ∧
    x = FreeAlgebra.ι R W₁ * FreeAlgebra.ι R W₂ ∧ y = FreeAlgebra.ι R W

/-- **The stated `SLₙ` skein algebra** of the oriented surface `S` over the commutative ring `R`,
for a unit `v` of `R` in the role of `q^(1/(2n))`: it is spanned by the isotopy classes of stated
`n`-webs (`Skein.FramedWeb`), subject to the interior relations at `q^(1/n) = v²` and the
relations at the walls at `v` (`Skein.FramedWeb.interiorRelators`,
`Skein.FramedWeb.wallRelators`); the product is stacking, the first factor above, and the empty
web is `1`.

See more: le-yu-quantum-traces-sl p.28
See more: le-yu-quantum-traces-sl p.29
Convention: v is the source's q^(1/(2n)), so q = v^(2n); the algebra is presented on webs with stacking among the relations, which gives the source's module with its product; S is any oriented manifold with boundary, thickened by the real line. -/
@[implicit_reducible]
def StatedSLnSkein (v : Rˣ) : Type _ :=
  RingQuot (statedSLnSkeinRel n o R v)

namespace StatedSLnSkein

/-- The ring structure of the stated `SLₙ` skein algebra. -/
instance instRing (v : Rˣ) : Ring (StatedSLnSkein n o R v) :=
  RingQuot.instRing _

/-- The algebra structure of the stated `SLₙ` skein algebra. -/
instance instAlgebra (v : Rˣ) : Algebra R (StatedSLnSkein n o R v) :=
  RingQuot.instAlgebra _

variable {n}

/-- The class of a stated web in the stated `SLₙ` skein algebra.

See more: le-yu-quantum-traces-sl p.28 -/
def mk (v : Rˣ) (W : FramedWeb I S n) : StatedSLnSkein n o R v :=
  RingQuot.mkAlgHom R (statedSLnSkeinRel n o R v) (FreeAlgebra.ι R W)

end StatedSLnSkein

/-- The relations on the free algebra on closed webs that define the `SLₙ` skein algebra:
isotopic webs, the interior relations between closed webs, the empty web and stacking. -/
def slnSkeinRel (p : Rˣ)
    (x y : FreeAlgebra R {W : FramedWeb I S n // W.IsClosed}) : Prop :=
  (∃ W W' : {W : FramedWeb I S n // W.IsClosed},
    W.1.Isotopic W'.1 ∧ x = FreeAlgebra.ι R W ∧ y = FreeAlgebra.ι R W') ∨
  (∃ c : {W : FramedWeb I S n // W.IsClosed} →₀ R,
    c.mapDomain Subtype.val ∈ FramedWeb.interiorRelators n o p ∧
      x = Finsupp.linearCombination R (FreeAlgebra.ι R) c ∧ y = 0) ∨
  (x = FreeAlgebra.ι R ⟨∅, fun _ => rfl⟩ ∧ y = 1) ∨
  ∃ W₁ W₂ W : {W : FramedWeb I S n // W.IsClosed}, FramedWeb.IsStack W₁.1 W₂.1 W.1 ∧
    x = FreeAlgebra.ι R W₁ * FreeAlgebra.ι R W₂ ∧ y = FreeAlgebra.ι R W

/-- **The `SLₙ` skein algebra** of the oriented surface `S` over the commutative ring `R`, for a
unit `p` of `R` in the role of `q^(1/n)`: it is spanned by the isotopy classes of `n`-webs without
end points, subject to the crossing, twist, trivial knot and sink–source relations
(`Skein.FramedWeb.interiorRelators`); the product is stacking, the first factor above, and the
empty web is `1`.  It is the
ordinary, unstated, skein algebra: for a surface without boundary that of Lê and Yu, and for a
surface with boundary the one of the webs in the interior, without states or wall relations.

See more: le-yu-quantum-traces-sl p.2
See more: le-yu-quantum-traces-sl p.28
Convention: p is the source's q^(1/n); only closed webs are generators, also when S has boundary, so this is the ordinary skein algebra, which is the stated one where the boundary is empty; presented on webs with stacking among the relations; S is any oriented manifold with boundary, thickened by the real line. -/
@[implicit_reducible]
def SLnSkeinAlgebra (p : Rˣ) : Type _ :=
  RingQuot (slnSkeinRel n o R p)

namespace SLnSkeinAlgebra

/-- The ring structure of the `SLₙ` skein algebra. -/
instance instRing (p : Rˣ) : Ring (SLnSkeinAlgebra n o R p) :=
  RingQuot.instRing _

/-- The algebra structure of the `SLₙ` skein algebra. -/
instance instAlgebra (p : Rˣ) : Algebra R (SLnSkeinAlgebra n o R p) :=
  RingQuot.instAlgebra _

variable {n}

/-- The class of a closed web in the `SLₙ` skein algebra.

See more: le-yu-quantum-traces-sl p.28 -/
def mk (p : Rˣ) (W : {W : FramedWeb I S n // W.IsClosed}) : SLnSkeinAlgebra n o R p :=
  RingQuot.mkAlgHom R (slnSkeinRel n o R p) (FreeAlgebra.ι R W)

end SLnSkeinAlgebra

end Skein
