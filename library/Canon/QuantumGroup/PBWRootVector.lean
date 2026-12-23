/-
The PBW root vectors of the quantum group over the field of rational functions.
-/
import Canon.QuantumGroup.RootVector
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The PBW root vectors `e_r(w)` and `f_r(w)`

For a word `w = (i_1, …, i_t)` in the simple reflections, the PBW root vectors of the quantum
group `U` over `ℚ(v)` attached to `w` are the images of the generators under Lusztig's braid
automorphisms:

`e_r(w) = T_{i_1} T_{i_2} ⋯ T_{i_{r-1}} (E_{i_r})`, `f_r(w) = T_{i_1} T_{i_2} ⋯ T_{i_{r-1}} (F_{i_r})`.

## Main definition

* `QuantumGroup.Uq.pbwRootVectors C w r`: the pair `(e_r(w), f_r(w))` in the quantum group over
  `ℚ(v)` at the parameter `v`, given through `Uq.posRootVector` and `Uq.negRootVector`.
-/

namespace QuantumGroup

variable {I : Type*} [DecidableEq I]

/-- The PBW root vectors `e_r(w)` and `f_r(w)` attached to a position `r` of a word
`w = (i_1, …, i_t)` in the simple reflections, in the Drinfeld–Jimbo quantum group `U` of a
Cartan datum over the field `ℚ(v)` of rational functions, at the quantum parameter `v`: the pair

`(T_{i_1} T_{i_2} ⋯ T_{i_{r-1}} (E_{i_r}), T_{i_1} T_{i_2} ⋯ T_{i_{r-1}} (F_{i_r}))`

of elements of `U`, where `T_i` is Lusztig's braid automorphism of `U` normalised by
`T_i (K_μ) = K_{s_i μ}`, `T_i (E_i) = -F_i K_i`, `T_i (F_i) = -K_i⁻¹ E_i` and, for `j ≠ i` and
`m = -a i j`, `T_i (E_j) = ∑_{s=0}^{m} (-1)^s v_i^{-s} E_i^(m-s) E_j E_i^(s)` and
`T_i (F_j) = ∑_{s=0}^{m} (-1)^s v_i^{s} F_i^(s) F_j F_i^(m-s)`, with `v_i = v ^ (d i)` and divided
powers formed with `v_i`.  The two components are the root vectors `Uq.posRootVector` and
`Uq.negRootVector` at the parameter `v`.  At the first position the composite of automorphisms
is empty and the pair is `(E_{i_1}, F_{i_1})`.

See more: garoufalidis-le-q-holonomic p.27
See more: habiro-le-unified-simple-lie p.41
See more: habiro-le-unified-simple-lie p.42
Convention: positions are counted from `0`, so that the source's `e_r(w)`, `f_r(w)` stand at position `r - 1`; the Lie algebra enters through its Cartan datum, the Cartan matrix with the symmetrisers `d_α`, and the torus part of `U` is indexed by the root lattice; every Cartan datum and every word are allowed, the source takes a semisimple Lie algebra and a reduced word of the longest element, and outside that case the `T_i` are applied by their values on the generators. -/
noncomputable def Uq.pbwRootVectors (C : CartanDatum I) (w : List I) (r : Fin w.length) :
    Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) ×
      Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) :=
  (Uq.posRootVector (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w r,
    Uq.negRootVector (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w r)

end QuantumGroup
