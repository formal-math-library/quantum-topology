/-
The Witten–Reshetikhin–Turaev space of a closed oriented surface at the parameter `k`.
-/
import Canon.WRT.BHMVSpace
import Canon.WRT.WittenRoot

/-!
# The Witten–Reshetikhin–Turaev space `V_k(Σ)`

For an integer `k ≥ 2` the topological quantum field theory of Chern–Simons theory with gauge
group `SU(2)` attaches a complex vector space `V_k(Σ)` to a closed oriented surface `Σ`.  In the
skein-theoretic construction of Blanchet, Habegger, Masbaum and Vogel it is the space of the
theory with `p = 2k`, taken at the value `ζ_k = -exp(iπ/(2k))` of the Kauffman variable, a
primitive `4k`-th root of unity; the integer `k - 2` is the level of the geometric construction.

## Main definitions

* `WRT.levelRoot k`: the complex number `ζ_k = -exp(iπ/(2k))`, as a unit; it is the root
  `WRT.wittenRoot k` of the quantum `SU(2)` invariant.
* `WRT.LevelSpace k s`: the space `V_k(Σ)` of the surface `Σ` along which the Heegaard splitting
  `s` cuts the 3-sphere.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The value `ζ_k = -exp(iπ/(2k))` of the Kauffman variable `A` at which the theory of
parameter `k` is taken, as a unit of `ℂ`: the root `WRT.wittenRoot k` of the quantum `SU(2)`
invariant.  For `k ≥ 1` it is a primitive `4k`-th root of unity. -/
def levelRoot (k : ℕ) : ℂˣ :=
  wittenRoot k

/-- The Witten–Reshetikhin–Turaev space `V_k(Σ)` of a closed oriented surface at the parameter
`k`: the complex vector space which the skein-theoretic theory of Blanchet, Habegger, Masbaum
and Vogel with `p = 2k` attaches to the surface, taken at the value `ζ_k = -exp(iπ/(2k))` of the
Kauffman variable.  The surface is the Heegaard surface `F` of a Heegaard splitting `s` of the
3-sphere, and the space is `WRT.BHMVSpace s ℂ ζ_k`: the skein module over `ℂ` at `A = ζ_k` of
the first handlebody divided by the kernel of the Hopf pairing with the second handlebody.  The
skein algebra at `ζ_k` of the thickened surface acts on it by the operators
`WRT.skeinOperator s ℂ (WRT.levelRoot k) x`.  The Hermitian inner product of the theory is a form
for which mirror images of links are adjoint (`Published3.QuantumRep.IsInvariantForm`); for `k ≥ 2`
this determines it up to a real factor.

See more: charles-marche-multicurves p.7
See more: charles-marche-multicurves p.7
Convention: `Σ` is given as the Heegaard surface of a splitting `s` of the 3-sphere and `V_k(Σ)` is the space of `s` in skein form at `A = ζ_k`; the type carries the vector space, not the Hermitian form; `k < 2`, outside the source's range: same formula (`ζ_0 = -1`). -/
def LevelSpace (k : ℕ) (s : HeegaardSplitting oF g) : Type _ :=
  BHMVSpace s ℂ (levelRoot k)

instance (k : ℕ) (s : HeegaardSplitting oF g) : AddCommGroup (LevelSpace k s) :=
  inferInstanceAs (AddCommGroup (BHMVSpace s ℂ (levelRoot k)))

instance (k : ℕ) (s : HeegaardSplitting oF g) : Module ℂ (LevelSpace k s) :=
  inferInstanceAs (Module ℂ (BHMVSpace s ℂ (levelRoot k)))

end WRT
