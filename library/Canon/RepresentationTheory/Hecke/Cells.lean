import Canon.RepresentationTheory.Hecke.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.Antisymmetrization

noncomputable section

open LaurentPolynomial

namespace Module.Basis

variable {W H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)

/-- The structure constants `h_{x,y,z} ∈ ℤ[v, v⁻¹]` of a basis `(c_w)` of an algebra:
`c_x c_y = Σ_z h_{x,y,z} c_z`, i.e. `h_{x,y,z} = D_z(c_x c_y)`. For the Kazhdan–Lusztig basis these
are the constants of Lusztig's §13.1 used by the `a`-function.
See more: Lusztig, *Hecke algebras with unequal parameters*, §13.6(a),(b), p. 55.
Catalogue: rt-def-lusztig-s-function. -/
def structureConst (x y z : W) : ℤ[T;T⁻¹] :=
  c.repr (c x * c y) z

/-- Lusztig's `a`-function: `a(z)` is the least integer `n` such that `h_{x,y,z} ∈ v^n ℤ[v⁻¹]`
(i.e. `deg h_{x,y,z} ≤ n`) for all `x, y ∈ W`; equivalently (a) all `h_{x,y,z} ∈ v^{a(z)} ℤ[v⁻¹]`
and (b) some `h_{x,y,z} ∉ v^{a(z)−1} ℤ[v⁻¹]`. When no such least integer exists (outside the
standing assumption that `W, L` is bounded) the value is `sInf ∅ = 0`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §13.6(a),(b), p. 55.
Catalogue: rt-def-lusztig-s-function. -/
def lusztigA (z : W) : ℤ :=
  sInf {n : ℤ | ∀ x y : W, (c.structureConst x y z).degree ≤ n}

/-- The leading coefficients `γ_{x,y,z}`: `γ_{x,y,z⁻¹}` is the coefficient of `v^{a(z)}` in
`h_{x,y,z}`, so that `h_{x,y,z} ≡ γ_{x,y,z⁻¹} v^{a(z)}` modulo `v^{a(z)−1} ℤ[v⁻¹]`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §13.6(c), p. 56.
Catalogue: rt-def-leading-coefficients-gamma-x-y-z. -/
def lusztigGamma [Group W] (x y z : W) : ℤ :=
  (c.structureConst x y z⁻¹).coeff (c.lusztigA z⁻¹)

/-- Lusztig's function `Δ`: for the standard trace `τ` (`τ(T_w) = δ_{w,1}`, so `τ(c_z) = p_{1,z}`),
`Δ(z)` is the integer with `p_{1,z} = n_z v^{−Δ(z)} +` strictly smaller powers of `v`, `n_z ≠ 0`,
i.e. `Δ(z) = −deg p_{1,z}`; it is `0` if `p_{1,z} = 0`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §14.1(a), p. 58.
Catalogue: rt-def-function-delta. -/
def lusztigDelta (τ : H →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) (z : W) : ℤ :=
  -(τ (c z)).degree.unbotD 0

/-- The leading coefficient `n_z ∈ ℤ` of `p_{1,z} = τ(c_z)`: the coefficient of `v^{−Δ(z)}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §14.1(a), p. 58.
Catalogue: rt-def-function-delta. -/
def lusztigDeltaCoeff (τ : H →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) (z : W) : ℤ :=
  (τ (c z)).coeff (-c.lusztigDelta τ z)

end Module.Basis

namespace CoxeterSystem

variable {B W H : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)

/-- The elementary left relation `w ←L w'`: `D_w(c_s c_{w'}) ≠ 0` for some simple reflection `s`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def KLLeftStep (w w' : W) : Prop :=
  ∃ i : B, c.repr (c (cs.simple i) * c w') w ≠ 0

/-- The elementary right relation `w ←R w'`: `D_w(c_{w'} c_s) ≠ 0` for some simple reflection `s`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def KLRightStep (w w' : W) : Prop :=
  ∃ i : B, c.repr (c w' * c (cs.simple i)) w ≠ 0

/-- The Kazhdan–Lusztig left preorder `w ≤L w'`: a chain `w = w₀ ←L w₁ ←L ⋯ ←L wₙ = w'`, `n ≥ 0`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def KLLeftLE : W → W → Prop :=
  Relation.ReflTransGen (cs.KLLeftStep c)

/-- The Kazhdan–Lusztig right preorder `w ≤R w'`: a chain of `←R` steps from `w` to `w'`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def KLRightLE : W → W → Prop :=
  Relation.ReflTransGen (cs.KLRightStep c)

/-- The two-sided preorder `w ≤LR w'`: a chain from `w` to `w'` each step of which is `←L` or `←R`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def KLTwoSidedLE : W → W → Prop :=
  Relation.ReflTransGen fun w w' ↦ cs.KLLeftStep c w w' ∨ cs.KLRightStep c w w'

/-- The strict left order `w <L w'`: `w ≤L w'` and `w, w'` are not left-equivalent.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def KLLeftLT (w w' : W) : Prop :=
  cs.KLLeftLE c w w' ∧ ¬cs.KLLeftLE c w' w

/-- The strict right order `w <R w'`: `w ≤R w'` and `w, w'` are not right-equivalent.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def KLRightLT (w w' : W) : Prop :=
  cs.KLRightLE c w w' ∧ ¬cs.KLRightLE c w' w

/-- The strict two-sided order `w <LR w'`: `w ≤LR w'` and `w, w'` are not two-sided-equivalent.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def KLTwoSidedLT (w w' : W) : Prop :=
  cs.KLTwoSidedLE c w w' ∧ ¬cs.KLTwoSidedLE c w' w

/-- The left cell of `w`: its class `{w' | w' ≤L w ∧ w ≤L w'}` for `∼L`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def klLeftCell (w : W) : Set W :=
  {w' | AntisymmRel (cs.KLLeftLE c) w' w}

/-- The right cell of `w`: its class for `∼R`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def klRightCell (w : W) : Set W :=
  {w' | AntisymmRel (cs.KLRightLE c) w' w}

/-- The two-sided cell of `w`: its class for `∼LR`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def klTwoSidedCell (w : W) : Set W :=
  {w' | AntisymmRel (cs.KLTwoSidedLE c) w' w}

/-- The set of left cells of `W`: the equivalence classes of `∼L`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def klLeftCells : Set (Set W) :=
  Set.range (cs.klLeftCell c)

/-- The set of right cells of `W`: the equivalence classes of `∼R`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def klRightCells : Set (Set W) :=
  Set.range (cs.klRightCell c)

/-- The set of two-sided cells of `W`: the equivalence classes of `∼LR`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, p. 36.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §11.3, p. 55.
Catalogue: rt-def-kazhdan-lusztig-cells. -/
def klTwoSidedCells : Set (Set W) :=
  Set.range (cs.klTwoSidedCell c)

end CoxeterSystem
