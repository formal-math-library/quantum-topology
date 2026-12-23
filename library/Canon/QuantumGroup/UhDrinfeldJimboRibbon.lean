/-
The Drinfeld–Jimbo quantum group as a ribbon Hopf algebra, normalised by the Killing form.
-/
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhCartan
import Canon.QuantumInvariant.WeightForm
import Canon.Hadic.Core
import Canon.Hadic.Antipode
import Canon.Hadic.RibbonElement
import Canon.Hadic.TensorSquare
import Canon.Lie.Casimir
import Canon.Lie.LegPair
import Canon.RootSystem.ReducedWord
import Canon.Lemmas.QuantumGroup.UhKillingRibbon
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# The Drinfeld–Jimbo quantum group `U_h(𝔤)` as a ribbon Hopf algebra

For a simple Lie algebra `𝔤` the quantized enveloping algebra `U_h(𝔤)` of Drinfeld and Jimbo,
with its universal R-matrix `R` and the ribbon element `v` of Reshetikhin and Turaev, is a
ribbon Hopf algebra, complete for the `h`-adic topology.  In this library `U_h(𝔤)` is the
algebra `QuantumGroup.UhB K C t` of a Cartan datum `C` at a parameter `t`, with `q = e^{t h}`.
Le and Murakami normalise the parameter by the Killing form `κ` of `𝔤`, so that
`R₂₁ R = 1 + h τ + O(h²)` for the symmetric invariant tensor `τ` dual to `κ`: this is the
parameter `t = 1 / (d_i κ(h_i, h_i))`, where `h_i` is a simple coroot and `d_i` its symmetrizer.

## Main definitions

* `QuantumGroup.UhB.killingParameter b C i`: the parameter `1 / (d_i κ(h_i, h_i))`.
* `QuantumGroup.UhB.IsNormalisedRibbon κ b C t R v`: the laws of the ribbon Hopf algebra
  `(U_h(𝔤), R, v)` at a parameter `t`, with the normalisation `R₂₁ R = 1 + h τ + O(h²)` for the
  tensor `τ` dual to a form `κ`.
* `QuantumGroup.UhB.drinfeldJimboRibbon b C hb hC hC' w hw i`: the pair `(R, v)` of the
  universal R-matrix and the ribbon element of `U_h(𝔤)` at the parameter of the Killing form,
  with these laws, for a simple Lie algebra `𝔤` of finite dimension.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

section Parameter

variable {I : Type*} [Fintype I] {K : Type*} [Field K] {𝔤 : Type*} [LieRing 𝔤]
  [LieAlgebra K 𝔤] {𝔥 : LieSubalgebra K 𝔤}

/-- The deformation parameter of `U_h(𝔤)` normalised by the Killing form `κ` of `𝔤`: the
constant series `1 / (d_i κ(h_i, h_i))`, for the coroot `h_i` of Chevalley generators `b` of `𝔤`
and the symmetrizer `d_i` of a Cartan datum `C`.  It is `0` where `κ(h_i, h_i) = 0`, which does
not occur for a Lie algebra of finite dimension over a field of characteristic zero. -/
noncomputable def killingParameter (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I) (i : I) :
    K⟦X⟧ :=
  PowerSeries.C (((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹)

end Parameter

universe u

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type u} [Field K] [Algebra ℚ K]
  {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] {𝔥 : LieSubalgebra K 𝔤}

/-- The laws of the Drinfeld–Jimbo quantum group as a ribbon Hopf algebra, normalised by a
bilinear form `κ` on `𝔤`: for Chevalley generators `b` of a Lie algebra `𝔤`, the algebra
`U_h(𝔤) = UhB K C t` of a Cartan datum `C` at a parameter `t`, an element `R` of its completed
tensor square and an element `v` of `U_h(𝔤)`,

* `U_h(𝔤)` with its coproduct, its counit, the algebra map `ε` with
  `ε(E_j) = ε(F_j) = ε(H_j) = 0`, and its antipode is a topological Hopf algebra;
* `R` is a universal R-matrix and `v` is a ribbon element for it, so that `(U_h(𝔤), R, v)` is a
  ribbon Hopf algebra;
* there is an isomorphism `ψ` of `U_h(𝔤)` onto `U(𝔤)⟦h⟧`, as algebras over `K⟦h⟧`, that carries
  the generators `E_j`, `F_j`, `H_j` to `e_j`, `f_j`, `h_j` modulo `h`, such that `ψ ⊗̂ ψ` carries
  `R₂₁ R` to `1 + h τ + O(h²)`.  Here `R₂₁` is the flip of `R` and `τ` is the Casimir tensor of
  `κ`, the tensor `∑ x_a ⊗ x^a` dual to it, which is symmetric and invariant when `κ` is, read
  in `U(𝔤) ⊗ U(𝔤)`. -/
def IsNormalisedRibbon (κ : LinearMap.BilinForm K 𝔤) (b : LieAlgebra.Basis I 𝔥)
    (C : CartanDatum I) (t : K⟦X⟧)
    (R : Hadic.completedTensor K (UhB K C t) (UhB K C t)) (v : UhB K C t) : Prop :=
  Hadic.IsAntipode K (comul K C t)
      (lift K C t (fun _ => 0) (fun _ => 0) (fun _ => 0) (counit_relations K C t))
      (antipode K C t) ∧
    Hadic.IsRibbonElement K (comul K C t)
      (lift K C t (fun _ => 0) (fun _ => 0) (fun _ => 0) (counit_relations K C t))
      (antipode K C t) R v ∧
    ∃ (ψ : UhB K C t ≃ₐ[K⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra K 𝔤))
      (Y : PowerSeries (PiTensorProduct K fun _ : Fin 2 => UniversalEnvelopingAlgebra K 𝔤)),
      Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K 𝔤)
            (Hadic.completedTensorMap K ψ.toAlgHom ψ.toAlgHom
              (Hadic.completedTensorComm K _ _ R * R))) =
        1 + X * (PowerSeries.C (UniversalEnvelopingAlgebra.legPair K 𝔤 2 0 1
          (LieAlgebra.casimirTensor κ)) + X * Y) ∧
      (∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (E K C t j))) =
        UniversalEnvelopingAlgebra.ι K (b.e j)) ∧
      (∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (F K C t j))) =
        UniversalEnvelopingAlgebra.ι K (b.f j)) ∧
      ∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (H K C t j))) =
        UniversalEnvelopingAlgebra.ι K (b.h j)

/-- The Drinfeld–Jimbo quantum group of a simple Lie algebra `𝔤` as a ribbon Hopf algebra: the
pair `(R, v)` of the universal R-matrix and the ribbon element of `U_h(𝔤)`, normalised by the
Killing form, with the laws `IsNormalisedRibbon`: `U_h(𝔤)` is a topological Hopf algebra,
`(U_h(𝔤), R, v)` is a ribbon Hopf algebra, and `R₂₁ R = 1 + h τ + O(h²)` for the symmetric
invariant tensor `τ` dual to the Killing form, under an identification of `U_h(𝔤)` with
`U(𝔤)⟦h⟧`.

Here `𝔤` is simple of finite dimension over a field `K` of characteristic zero, `b` are Chevalley
generators whose Cartan matrix is that of the indecomposable Cartan datum `C` of finite type, `w`
is a reduced word of the longest element of the Weyl group, and `U_h(𝔤)` is `UhB K C t` with
`UhB.comul`, `UhB.counit`, `UhB.antipode`, at `t = 1 / (d_i κ(h_i, h_i))` for the Killing form
`κ`, so that `q = e^{t h}`; `t` does not depend on `i`.

* `R = D Θ⁻¹ = ∑ α ⊗ β` is the universal R-matrix of Drinfeld and Jimbo along `w`;
* `v = ∑ S(α) K_{-2ρ} β` is the ribbon element: `S` is the antipode and `2ρ` the sum of the
  positive roots.

See more: le-murakami-universal-vk p.21
See more: le-murakami-universal-vk p.20
See more: le-murakami-universal-vk p.21
Convention: `U_h(𝔤)` is `UhB`, `q = e^{t h}`; `t = 1 / (d_i κ(h_i, h_i))` is not `0` and the same for all `i` (`killingParameter_eq`), `R` the same for all reduced words `w` (`drinfeldJimboRibbon_eq_of_isLongestWord`); an identification with `U(𝔤)⟦h⟧` is asserted to exist; any field of characteristic zero. -/
noncomputable def drinfeldJimboRibbon [LieAlgebra.IsSimple K 𝔤]
    (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I)
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (hC' : C.IsIndecomposable)
    (w : List I) (hw : C.IsLongestWord w) (i : I) :
    {p : Hadic.completedTensor K (UhB K C (killingParameter b C i))
        (UhB K C (killingParameter b C i)) × UhB K C (killingParameter b C i) //
      IsNormalisedRibbon (killingForm K 𝔤) b C (killingParameter b C i) p.1 p.2} :=
  ⟨(rMatrixOp K C (killingParameter b C i) hC w,
      Hadic.ribbonFormula K (antipode K C (killingParameter b C i))
        (rMatrixOp K C (killingParameter b C i) hC w)
        (rootK K C (killingParameter b C i) (-C.twoRho))),
    ⟨isAntipode_antipode K C (killingParameter b C i),
      KillingRibbon.isRibbonElement_ribbonElement_rMatrixOp b C hb hC hw
        (KillingRibbon.inv_d_mul_killingForm_ne_zero b C i),
      exists_algEquiv_formalSeries_comm_mul_eq b C hb hC hw
        (KillingRibbon.inv_d_mul_killingForm_ne_zero b C i)
        (KillingRibbon.killingForm_mul_inv_mul_d b C hb hC' i)⟩⟩

end UhB

end QuantumGroup
