import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The Lickorish twists on the free fundamental group

The fundamental group of a surface of genus `n + 1` with one boundary component is free on
`a₀, b₀, …, a_n, b_n`, and the boundary is the product of the commutators `[a_i, b_i]`. This file
writes down how the twists that generate the mapping class group act on it.

## Main definitions

* `Published3.linkCurve i`: the curve that joins the handles `i` and `i + 1`.
* `Published3.lickorishTwist x`: the twist about `a_i`, about `b_i` or about such a curve.
-/

namespace Published3

variable {n : ℕ}

/-- The element `b_i a_i⁻¹ b_i⁻¹ a_{i+1}` of the free group on `a₀, …, a_n` (the letters `inl i`)
and `b₀, …, b_n` (the letters `inr i`). It is the simple closed curve that runs once through the
neighbouring handles `i` and `i + 1` of the surface; it is disjoint from all the `a_j` and meets
`b_i` and `b_{i+1}` once. -/
def linkCurve (i : Fin n) : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  .of (.inr i.castSucc) * (.of (.inl i.castSucc))⁻¹ * (.of (.inr i.castSucc))⁻¹ *
    .of (.inl i.succ)

/-- The **Lickorish twists** of a surface of genus `n + 1` with one boundary component, as
endomorphisms of its fundamental group, which is free on `a₀, …, a_n` (the letters `inl i`) and
`b₀, …, b_n` (the letters `inr i`), with boundary `[a₀, b₀] ⋯ [a_n, b_n]`. They are the Dehn twists
about `3 (n + 1) - 1` curves:

* `inl i`, about `a_i`: it sends `b_i` to `b_i a_i`;
* `inr (inl i)`, about `b_i`: it sends `a_i` to `a_i b_i⁻¹`;
* `inr (inr i)`, about `c = linkCurve i`: it sends `b_i` to `c⁻¹ b_i`, `a_{i+1}` to `c⁻¹ a_{i+1} c`
  and `b_{i+1}` to `b_{i+1} c`.

Every other letter is fixed. In genus two these are the five twists of Humphries: the chain
`a₀, b₀, c, b₁` and `a₁`.

See more: korkmaz-low-dimensional-homology p.3 ; standard (Massuyeau, Lectures on mapping class groups,
braid groups and formality; Aramayona, Souto, Homomorphisms between mapping class groups,
arXiv:1011.1855, Theorem 2.1 (after Lickorish, 1964))
Convention: a standard treatment has mapping classes of the closed surface; here they act on the free fundamental group of the surface with one boundary component. All twists turn the same way; on homology that about `c` adds `⟨c, x⟩ c` to `x`, where `⟨a_i, b_i⟩ = 1`. -/
def lickorishTwist : Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin n →
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) →* FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))
  | .inl i => FreeGroup.lift (Function.update .of (.inr i) (.of (.inr i) * .of (.inl i)))
  | .inr (.inl i) =>
    FreeGroup.lift (Function.update .of (.inl i) (.of (.inl i) * (.of (.inr i))⁻¹))
  | .inr (.inr i) => FreeGroup.lift fun x =>
    if x = .inr i.castSucc then (linkCurve i)⁻¹ * .of x
    else if x = .inl i.succ then (linkCurve i)⁻¹ * .of x * linkCurve i
    else if x = .inr i.succ then .of x * linkCurve i
    else .of x

end Published3
