import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic
import Canon.AlgebraicTopology.TQFT.Spin.ModularCategory
import Canon.RingTheory.HopfAlgebra.Pairing
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section

universe u

open Set QuantumSl2 Matrix
open scoped Topology

namespace QuantumSl2

/-- The half Kirby colour `Ω⁺_α = ∑_{k ∈ H_r⁺} d(α + k) V_{α + k}` (`α ∉ ℤ`), `H_r⁺ = H_r ∩ ℕ`
the non-negative part of `H_r = weightSetH r` (`{1, 3, …, r - 1}` for even `r`), `d` the
modified dimension `normalization r`, `V_β = WeightModule.typical r β`.
`[r.AtLeastTwo]` is the range of `r` in which the weight modules named here are built, as fixed
at the start of bcgp-non-semisimple-tqft, §2.1, p. 6.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered (introduced in the statement of
Proposition 6.20).
Catalogue: qt-def-the-half-kirby-color-omega-alpha. -/
def halfKirbyColor (r : ℕ) [r.AtLeastTwo]
    (α : ℂ) (hα : α ∉ range ((↑) : ℤ → ℂ)) : WeightModule.{0} r →₀ ℂ :=
  ∑ k ∈ (weightSetH r).filter (0 ≤ ·), Finsupp.single (WeightModule.typical r (α + k)
      (mem_union_left _ fun ⟨n, hn⟩ => hα ⟨n - k, by push_cast; linear_combination hn⟩))
    (normalization r (α + k))

end QuantumSl2

open scoped Classical in
/-- Turaev's sign-determined torsion of the based complex `C_d → ⋯ → C_0`, `C_i = F^{n i}` with
its cell basis `c_i`, `∂_{i+1} = δ i`, and cycles `z i` whose classes form a basis `h_i` of `H_i`:
`τ = (-1)^{N} ∏_{i ≤ d} [b_i h_i b̃_{i-1} / c_i]^{(-1)^{i+1}}`, `b_i` the columns of `δ i` at a set
`S (i + 1)` of cells mapping to a basis of `im ∂_{i+1}`, `b̃_{i-1}` the cells of `S i`, `[x/c]`
the determinant of the columns `x` in order, `N = ∑_i (∑_{j ≤ i} n j)(∑_{j ≤ i} h j)`.
Domain: `δ i * δ (i + 1) = 0` for all `i`, each `z i` a family of `h i` cycles whose classes form
a basis of `H_i`, and `n j = 0` for `j > d`. Only there is the value independent of the choice of
`S`. Elsewhere it is a junk value: it depends on the choice of `S` made by `Classical.choice`,
and it is `0` when the columns are too few (for example, homology without a basis).
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23.
Catalogue: qt-def-reidemeister-turaev-torsion. -/
def Matrix.chainTorsion {F : Type*} [Field F] (d : ℕ) (n : ℕ → ℕ)
    (δ : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) F) (h : ℕ → ℕ)
    (z : ∀ i, Fin (h i) → Fin (n i) → F) : F :=
  if hS : ∃ S : ∀ i, Finset (Fin (n i)), S 0 = ∅ ∧ ∀ i,
      LinearIndependent F (fun s : S (i + 1) => fun r => δ i r s) ∧
      Submodule.span F (range fun s : S (i + 1) => fun r => δ i r s) =
        LinearMap.range (δ i).mulVecLin
  then (-1) ^ (∑ i ∈ Finset.range (d + 1),
      (∑ j ∈ Finset.range (i + 1), n j) * ∑ j ∈ Finset.range (i + 1), h j) *
    ∏ i ∈ Finset.range (d + 1), (Matrix.of fun r (k : Fin (n i)) =>
      ((((hS.choose (i + 1)).sort.map fun s r => δ i r s) ++ List.ofFn (z i) ++
        (hS.choose i).sort.map fun s => (Pi.single s 1 : Fin (n i) → F)).getD k 0) r).det ^
      ((-1 : ℤ) ^ (i + 1))
  else 0

/-- The point `e^{2π√-1 s}` of the unit circle `∂D²`, `D²` the closed unit disc of `ℂ` (the
circles of a Heegaard diagram are parametrised by it, the base point at `s = 0`).
See more: muger-subfactors-categories-i, Remark 7.2(1).
Catalogue: qt-con-kuperberg-invariant. -/
def unitCirclePoint (s : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp (2 * Real.pi * s), by
    rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe]⟩
