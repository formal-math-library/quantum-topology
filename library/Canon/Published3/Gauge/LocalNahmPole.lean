/-
Solutions of the Kapustin–Witten equations with a Nahm pole, in coordinates near the boundary.
-/
import Canon.Gauge.NahmPole
import Canon.Published3.Gauge.NahmPoleField
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local solutions with a Nahm pole

Near a boundary point of a four-manifold whose metric is a product there, a solution of the
Kapustin–Witten equations with a Nahm pole is, in a suitable gauge, a pair of one-forms in
coordinates `(x¹, x², x³, y)` that differs from the Nahm pole of a coframe of the boundary by terms
less singular than `1 / y`.  For a homomorphism `ϱ` from `su(2)` that is not regular the boundary
condition asks for more: the parts in the centraliser of `ϱ` of the tangential components of the
connection and of the normal component of the other form vanish at the boundary.

## Main definition

* `Published3.KapustinWitten.IsLocalNahmPole G t e U A Φ`: the pair `(A, Φ)` is such a solution on
  the part `y > 0` of the open set `U`.
-/

open Asymptotics Filter
open scoped ContDiff Matrix Topology

noncomputable section

namespace Published3.KapustinWitten

open _root_.KapustinWitten

/-- The Gram matrix of the metric `(e¹)² + (e²)² + (e³)² + dy²`, for a coframe `e` of the
boundary. -/
def productGram (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (z : Coord) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex (finSumFinEquiv (m := 3) (n := 1)) (finSumFinEquiv (m := 3) (n := 1))
    (Matrix.fromBlocks ((e (Fin.init z))ᵀ * e (Fin.init z)) 0 0 1)

/-- The one-forms `(A, Φ)` are a **local solution of the Kapustin–Witten equations with a Nahm
pole** on the part `y ≥ 0` of the open set `U`, for the structure group `G`, the metric
`(e¹)² + (e²)² + (e³)² + dy²` of an oriented coframe `e` of the boundary and a homomorphism `ϱ` from
`su(2)` to the Lie algebra of `G`, given by the images `t₁, t₂, t₃` of a standard basis.  For
`y > 0` they are smooth, have values in the Lie algebra and solve the equations.  At `y = 0` they
satisfy the strict Nahm pole boundary condition of `ϱ`: there is `ε > 0` with `A = O(y^{ε-1})` and
`Φ = y⁻¹ ∑ tₐ eᵃ + O(y^{ε-1})` on every compact part of `U`, where `ε > 1/2` if spin `1/2` occurs in
the Lie algebra under `ϱ`, and the parts in the centraliser of `ϱ` of the tangential components of
`A` and of the normal component of `Φ` tend to zero.

For a principal `ϱ` the centraliser is zero and spin `1/2` does not occur, so that only the bounds
remain.  The homomorphism `ϱ = 0` is allowed; then there is no pole.

See more: mazzeo-witten-nahm-pole-boundary p.17
See more: mazzeo-witten-nahm-pole-boundary p.4
See more: mazzeo-witten-nahm-pole-boundary p.33
See more: mazzeo-witten-nahm-pole-boundary p.18
See more: mazzeo-witten-nahm-pole-boundary p.54
Convention: stated in the gauge in which it holds, for the components of the forms in a real normed algebra that contains `G`; less singular than a power of `y` means a bound by a greater power, and no asymptotic expansion is asked, since the regularity theorem (p.54) gives one in a suitable gauge; spin `1/2` means `∑ ad(tₐ)² = -3/4`; centraliser parts via functionals killing `[tₐ, X]`; `y` is the last coordinate and `e x a b` the component of `eᵃ` along `dx^b`. -/
structure IsLocalNahmPole {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (G : Submonoid 𝔸)
    (t : Fin 3 → 𝔸) (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (U : TopologicalSpace.Opens Coord) (A Φ : Coord → Fin 4 → 𝔸) : Prop where
  /-- The triple lies in the Lie algebra. -/
  triple_mem : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)
  /-- The triple has the brackets of a standard basis of `su(2)`. -/
  triple_bracket : ∀ a, t a * t (a + 1) - t (a + 1) * t a = t (a + 2)
  /-- The coframe is smooth. -/
  contDiffOn_coframe : ∀ a b,
    ContDiffOn ℝ ∞ (fun z : Coord => e (Fin.init z) a b) (U ∩ {z | 0 ≤ z 3})
  /-- The coframe is oriented. -/
  det_coframe_pos : ∀ z ∈ U, 0 ≤ z 3 → 0 < (e (Fin.init z)).det
  /-- The forms have values in the Lie algebra. -/
  mem_lieAlgebra : ∀ z ∈ U, 0 < z 3 → ∀ μ, A z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
    Φ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)
  /-- The forms are smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ A (U ∩ {z | 0 < z 3}) ∧ ContDiffOn ℝ ∞ Φ (U ∩ {z | 0 < z 3})
  /-- The forms solve the equations. -/
  equations : ∀ z ∈ U, 0 < z 3 →
    jetEquations (productGram e z) (divCoeff (productGram e) U z) (jet A z) (jet Φ z) = 0
  /-- The forms differ from the Nahm pole by terms less singular than `y⁻¹`, and than `y^(-1/2)` if
  spin `1/2` occurs. -/
  isBigO : ∃ ε > (0 : ℝ),
    ((∃ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ≠ 0 ∧
        ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = -(3 / 4 : ℝ) • X) →
      1 / 2 < ε) ∧
    ∀ K ⊆ (U : Set Coord), IsCompact K →
      A =O[𝓟 (K ∩ {z | 0 < z 3})] (fun z => z 3 ^ (ε - 1)) ∧
        (Φ - nahmPole t e) =O[𝓟 (K ∩ {z | 0 < z 3})] fun z => z 3 ^ (ε - 1)
  /-- The parts in the centraliser of the tangential components of `A` and of the normal component
  of `Φ` vanish at the boundary. -/
  tendsto_zero : ∀ ℓ : 𝔸 →L[ℝ] ℝ,
    (∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0) →
    ∀ z₀ ∈ U, z₀ 3 = 0 →
      (∀ a : Fin 3, Tendsto (fun z => ℓ (A z a.castSucc)) (𝓝[{z | 0 < z 3}] z₀) (𝓝 0)) ∧
        Tendsto (fun z => ℓ (Φ z 3)) (𝓝[{z | 0 < z 3}] z₀) (𝓝 0)

end Published3.KapustinWitten

end
