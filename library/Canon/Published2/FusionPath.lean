import Mathlib.Algebra.BigOperators.Finprod

/-!
# Fusing charges one after the other

Let `N a b c` be the number of ways in which the charges `a` and `b` fuse to the charge `c`, for the
charges of a type `I`: the structure constants of a fusion ring.  If a charge `d` is fused with the
charges `b 0, …, b (n - 1)` one after the other, then the intermediate charges form a path.

* `Published2.FusionPath.paths N b d c`: the paths from `d` to `c`.
* `Published2.FusionPath.multiplicity N b d c`: the number of ways in which `d` and the charges
  `b i` fuse to `c`.
-/

namespace Published2.FusionPath

variable {I : Type*} {n : ℕ}

/-- The **fusion paths** from the charge `d` to the charge `c` along the charges
`b 0, …, b (n - 1)`: the sequences `p 0 = d, p 1, …, p n = c` of charges in which `p (i + 1)` occurs
in the fusion of `p i` with `b i`.  Here `N a b c` is the multiplicity of `c` in the fusion of `a`
and `b`.

See more: bbcw-symmetry-fractionalization-defects p.38
Convention: the first charge of the source is `d`, and the total charge `c` may be any charge, not only the vacuum. -/
def paths (N : I → I → I → ℕ) (b : Fin n → I) (d c : I) : Set (Fin (n + 1) → I) :=
  {p | p 0 = d ∧ p (Fin.last n) = c ∧ ∀ i : Fin n, N (p i.castSucc) (b i) (p i.succ) ≠ 0}

/-- The **fusion multiplicity** of `c` in the fusion of `d` with the charges `b 0, …, b (n - 1)`:
the sum over the fusion paths `p` from `d` to `c` of the products of the multiplicities of
`p (i + 1)` in the fusion of `p i` with `b i`.

See more: bbcw-symmetry-fractionalization-defects p.38
Convention: the first charge of the source is `d`, and the total charge `c` may be any charge, not only the vacuum. As in the source two charges fuse to finitely many charges only; otherwise the sum may be infinite, and then the value is `0`. -/
noncomputable def multiplicity (N : I → I → I → ℕ) (b : Fin n → I) (d c : I) : ℕ :=
  ∑ᶠ p ∈ paths N b d c, ∏ i : Fin n, N (p i.castSucc) (b i) (p i.succ)

end Published2.FusionPath
