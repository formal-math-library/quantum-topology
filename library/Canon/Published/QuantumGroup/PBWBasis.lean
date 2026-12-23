/-
The PBW basis of Lusztig's algebra `f`.
-/
import Canon.Lemmas.Links.QuantumGroup.PBWMonomial

/-!
# The PBW basis

For a Cartan datum of finite type and a reduced word of the longest element of the Weyl group, the
PBW monomials form a basis of Lusztig's algebra `f` over `ℚ(q)`.  The isomorphism `x ↦ x⁺` carries
it to the basis of the monomials `E^(c)` of the positive part of the quantum group.

The coefficient of the monomial with exponents `c`, as a linear functional, is `Module.Basis.coord`
of the basis at `c`.

## Main definition

* `Published.QuantumGroup.pbwBasis`: the PBW basis of `f`.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The **PBW basis of Lusztig's algebra `f`** attached to a reduced word `w = (i_1, …, i_N)` of the
longest element of the Weyl group, for a Cartan datum of finite type: the basis of `f` over `ℚ(q)`
whose members are the PBW monomials `E^(c)` of `w`, indexed by their exponents `c = (c_1, …, c_N)`.

See more: habiro-le-unified-simple-lie p.42
See more: Habiro–Lê, Unified quantum invariants for integral homology spheres, arXiv:1503.03549, §3.6.2;
Voigt–Yuncken, Complex semisimple quantum groups and representation theory, arXiv:1705.05661, 2.6.4;
Saito, Quantized coordinate rings, PBW-type bases and q-boson algebras, arXiv:1411.7824 -/
noncomputable def pbwBasis (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) :
    Module.Basis (Fin w.length → ℕ) (RatFunc ℚ) (LusztigAlgebraB C) :=
  Module.Basis.mk (linearIndependent_pbwMonomial hC hw.1) (span_range_pbwMonomial hC hw).ge

end Published.QuantumGroup
