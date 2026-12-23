/-
The weight subspaces of a Verma module of a quantum group, spanned by vectors of its PBW basis.
-/
import Canon.QuantumGroup.VermaRMatrix

/-!
# The weight space decomposition of a Verma module

Let `C` be a Cartan datum with a longest reduced word `w` of length `t`, with roots `γ_r` and
negative root vectors `f_r` in the quantized enveloping algebra `U_q(𝔤)` of the root lattice
datum, over a field `k` in which `q` is not a root of unity.  The Verma module `M(λ)` of highest
weight `λ`, with canonical generator `η`, has the PBW basis of the vectors `f^n η`, and the
weight grading gives `f^n η` the weight `λ - ∑ r, n r • γ_r`.

## Main definitions

* `QuantumGroup.VermaModuleB.pbwWeightSpace hq hw x μ`: the weight subspace `M(λ)_μ`, the span
  of the vectors `f^n η` of weight `μ`; here `x` holds the coordinates of `λ`.
-/

namespace QuantumGroup

namespace VermaModuleB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w) (x : I → ℤ)

/-- The weight subspace `M(λ)_μ` of the Verma module `M(λ)` of highest weight `λ` of `U_q(𝔤)`,
for a longest reduced word `w` of length `t` with roots `γ_r` and negative root vectors `f_r`:
the span of those vectors `f^n η` of the PBW basis, `n` a family of `t` natural numbers, whose
weight `λ - ∑ r, n r • γ_r` in the weight grading is `μ`.  The Verma module is the direct sum of
these subspaces over all `μ`.

See more: garoufalidis-le-q-holonomic p.30
See more: garoufalidis-le-q-holonomic p.25
See more: garoufalidis-le-q-holonomic p.30
Convention: a weight is its coordinates in the fundamental weights, `λ = ∑ x i • ϖ_i`, likewise `μ`; `C.toWeight` gives those of a root; any field `k` and any `q` not a root of unity stand for `ℚ(v)` and `v`; the quantum group is that of the root lattice datum; positions of `w` count from `0`. -/
noncomputable def pbwWeightSpace (μ : I → ℤ) :
    Submodule k (VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :=
  Submodule.span k (pbwBasis hq hw x ''
    {n | x - ∑ r, (n r : ℤ) • C.toWeight ⇑(C.wordRoot w r) = μ})

end VermaModuleB

end QuantumGroup
