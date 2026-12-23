/-
The restriction of a weight representation of a quantum group along a morphism of root data.
-/
import Canon.Published3.QuantumGroup.WeightRep
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Restriction of weight representations to another root datum

The quantum groups of two root data with the same Cartan datum have the same generators `E_i` and
`F_i` and differ in their elements `K_μ`.  Let `X` and `X'` be the two groups of weights.  An
additive map `φ : X → X'` that respects the simple roots and the simple coroots, a morphism of root
data, induces a homomorphism of the quantum groups that is the identity on the `E_i` and the `F_i`.
A weight representation for `X` becomes one for `X'`: a vector of weight `x` has the weight `φ x`.

An example is the map from the weights of a reductive group to `ℤ ^ I`, the weights of the simply
connected cover of its derived group, that sends a weight to its values on the simple coroots.

## Main definitions

* `Published3.QuantumGroup.WeightRep.restrict φ hα hh M`: the restriction of `M` along `φ`.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}
  {X' : Type*} [AddCommGroup X'] {α' : I → X'} {h' : I → X' →+ ℤ}
  {D' : ∀ i j, h' i (α' j) = C.cartan i j}

/-- The **restriction** of a weight representation `M` along a morphism of root data: an additive
map `φ : X → X'` between the groups of weights of two root data that belong to the same Cartan
datum, with `φ (α i) = α' i` for the simple roots and `⟨h' i, φ x⟩ = ⟨h i, x⟩` for the simple
coroots.  The module and the operators `E_i` and `F_i` stay the same, and the weight space of `y` is
the sum of the weight spaces `M_x` with `φ x = y`.

See more: standard notion (Doty–Giaquinto, Cellular bases of generalized q-Schur algebras, arXiv:1012.5983,
Section 1; Ciappara–Williamson, Lectures on the geometry and modular representation theory of
algebraic groups, arXiv:2004.14791, Definition 4.4) -/
def restrict (φ : X →+ X') (hα : ∀ i, φ (α i) = α' i) (hh : ∀ i x, h' i (φ x) = h i x)
    (M : WeightRep D k q) : WeightRep D' k q where
  V := M.V
  weight y := ⨆ x ∈ φ ⁻¹' {y}, M.weight x
  iSupIndep_weight y :=
    (M.iSupIndep_weight.disjoint_biSup_biSup (s := φ ⁻¹' {y}) (t := φ ⁻¹' {y}ᶜ)
      ((disjoint_compl_right).preimage φ)).mono_right <| iSup₂_le fun _ hz => iSup₂_le fun x hx =>
        le_biSup M.weight (show φ x ≠ y from (Set.mem_singleton_iff.1 hx).trans_ne hz)
  iSup_weight := top_le_iff.1 <| M.iSup_weight.ge.trans <| iSup_le fun x =>
    le_iSup_of_le (φ x) (le_biSup M.weight rfl)
  E := M.E
  F := M.F
  E_mem i y :=
    have hle : ⨆ x ∈ φ ⁻¹' {y}, M.weight x ≤ (⨆ x ∈ φ ⁻¹' {y + α' i}, M.weight x).comap (M.E i) :=
      iSup₂_le fun x hx v hv => le_biSup M.weight (s := φ ⁻¹' {y + α' i}) (i := x + α i)
        (by rw [Set.mem_preimage, map_add, hx, hα]; rfl) (M.E_mem i x v hv)
    fun v hv => hle hv
  F_mem i y :=
    have hle : ⨆ x ∈ φ ⁻¹' {y}, M.weight x ≤ (⨆ x ∈ φ ⁻¹' {y - α' i}, M.weight x).comap (M.F i) :=
      iSup₂_le fun x hx v hv => le_biSup M.weight (s := φ ⁻¹' {y - α' i}) (i := x - α i)
        (by rw [Set.mem_preimage, map_sub, hx, hα]; rfl) (M.F_mem i x v hv)
    fun v hv => hle hv
  lie_self i y := show _ ≤ LinearMap.eqLocus (M.E i * M.F i - M.F i * M.E i)
      (qInt (q ^ C.d i) (h' i y) • LinearMap.id) from iSup₂_le fun x hx v hv =>
    (M.lie_self i x v hv).trans (by rw [← hh, hx]; rfl)
  lie_of_ne := M.lie_of_ne
  serre_E := M.serre_E
  serre_F := M.serre_F

end Published3.QuantumGroup.WeightRep

end
