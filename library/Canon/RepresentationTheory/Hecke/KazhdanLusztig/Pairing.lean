import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Basis
import Canon.RepresentationTheory.Hecke.Trace
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.QuadraticForm.Basic

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The standard pairing `(x, y) = ε(ω(x) y)` on `H`, `ω` the antiinvolution with `ω(b_s) = b_s`
and `ω(a) = ā` (an argument, determined by these laws). It is additive in `x` (antilinear, a
result) and `ℤ[v, v⁻¹]`-linear in `y`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.1, unnumbered, p. 6.
See more: Elias–Williamson, *Soergel calculus*, §2.4, unnumbered, p. 18.
Catalogue: rt-def-semilinear-pairing-hecke-algebra. -/
def heckeStandardPairing (ω : cs.heckeAlgebra →+* cs.heckeAlgebraᵐᵒᵖ)
    (_hb : ∀ i, ω (cs.klGenerator i) = MulOpposite.op (cs.klGenerator i))
    (_hv : ∀ a, ω (algebraMap ℤ[T;T⁻¹] _ a) =
      MulOpposite.op (algebraMap ℤ[T;T⁻¹] _ (invert a))) :
    cs.heckeAlgebra →+ cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] where
  toFun x :=
    { toFun := fun y ↦ cs.heckeTrace ((ω x).unop * y)
      map_add' := fun _ _ ↦ by rw [mul_add, map_add]
      map_smul' := fun _ _ ↦ by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
  map_zero' := LinearMap.ext fun _ ↦ by
    simp only [map_zero, MulOpposite.unop_zero, zero_mul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply]
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [map_add, MulOpposite.unop_add, add_mul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply]

/-- Soergel's symmetric bilinear pairing `⟨F, G⟩ = ε(i(F) G)`: the coefficient of `T̃_e` in
`i(F) G`, with `i` the antiinvolution `T̃_x ↦ T̃_{x⁻¹}` fixing `v`; `⟨T̃_x, T̃_y⟩ = δ_{x,y}`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial rings*,
§5, unnumbered (proof of Theorem 5.15), p. 18.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups*, §2.7, unnumbered,
prose after (2.10), p. 14.
Catalogue: rt-con-standard-bilinear-form-iwahori-hecke-algebra. -/
def heckeBilinearForm :
    cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  LinearMap.mk₂ ℤ[T;T⁻¹] (fun F G ↦ cs.heckeTrace ((cs.heckeIndexInversion F).unop * G))
    (fun _ _ _ ↦ by simp only [map_add, MulOpposite.unop_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, MulOpposite.unop_smul, smul_mul_assoc])
    (fun _ _ _ ↦ by simp only [mul_add, map_add])
    (fun _ _ _ ↦ by simp only [mul_smul_comm, map_smul])

/-- Lusztig's dual basis functional `D_z ∈ Hom_A(H, A)`, `D_z(c_w) = δ_{z,w}`: the `c_z`-coordinate
`Σ_w q'_{z,w} a_w` of `h = Σ_w a_w T_w` (the coordinates of `CoxeterSystem.klBasisCoeff`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §8.1, unnumbered, p. 36.
Catalogue: rt-def-dual-basis-functionals-d-z-hecke-algebra. -/
def klDualFunctional (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) (z : W) :
    cs.iwahoriHeckeAlgebra (.lusztig L hL) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  Finsupp.linearCombination ℤ[T;T⁻¹] (fun w ↦ cs.klInversionChainSum L hL z w) ∘ₗ
    LinearMap.applyₗ (Finsupp.single 1 1) ∘ₗ
      (cs.iwahoriHeckeAlgebra (.lusztig L hL)).val.toLinearMap

/-- The specialisation `H → k[W]` at `v = 1`: `Σ_w a_w T_w ↦ Σ_w a_w(1) w`, on standard coordinates
`h δ_1`. For Lusztig's parameters it identifies `H_ℂ = ℂ ⊗_A H` with `ℂ[W]` via `T_w ↦ w`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.1(a), p. 93.
Catalogue: rt-con-h-c-identified-group-algebra-c-w-trace-form. -/
def iwahoriHeckeSpecialiseOne (k : Type*) [CommRing k] (p : M.HeckeParameters ℤ[T;T⁻¹]) :
    cs.iwahoriHeckeAlgebra p →+ MonoidAlgebra k W :=
  (MonoidAlgebra.coeffAddEquiv : MonoidAlgebra k W ≃+ (W →₀ k)).symm.toAddMonoidHom.comp <|
    (Finsupp.mapRange.addMonoidHom (eval₂ (Int.castRingHom k) 1).toAddMonoidHom).comp
      (LinearMap.applyₗ (Finsupp.single 1 1) ∘ₗ
        (cs.iwahoriHeckeAlgebra p).val.toLinearMap).toAddMonoidHom

/-- Lusztig's `H_{≤n}`-type submodules `⊕_w S T_w`: the `h = Σ_w a_w T_w` (coordinates `h δ_1`)
with every `a_w ∈ S`; `H_{≤0}` for `S = A_{≤0}`, `H_{<0}` for `S = A_{≤−1}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §5.1, p. 27.
Catalogue: rt-not-degree-submodules-h. -/
def iwahoriHeckeCoeffIn (p : M.HeckeParameters ℤ[T;T⁻¹]) (S : Submodule ℤ ℤ[T;T⁻¹]) :
    AddSubgroup (cs.iwahoriHeckeAlgebra p) :=
  ⨅ w : W, S.toAddSubgroup.comap (Finsupp.lapply w ∘ₗ LinearMap.applyₗ (Finsupp.single 1 1) ∘ₗ
    (cs.iwahoriHeckeAlgebra p).val.toLinearMap).toAddMonoidHom

end CoxeterSystem

namespace LaurentPolynomial

variable (R : Type*) [Semiring R]

/-- `A_{≤n} = ⊕_{m ≤ n} R v^m`: Mathlib's `AddMonoidAlgebra.supported` on `Set.Iic n`, the Laurent
polynomials with every exponent `≤ n` (`A_{≤0} = R[v⁻¹]`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §5.1, p. 27.
Catalogue: rt-not-degree-submodules-h. -/
def degreeLE (n : ℤ) : Submodule R R[T;T⁻¹] :=
  AddMonoidAlgebra.supported R R (Set.Iic n)

/-- `A_{≥n} = ⊕_{m ≥ n} R v^m`: Mathlib's `AddMonoidAlgebra.supported` on `Set.Ici n`, the Laurent
polynomials with every exponent `≥ n`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §5.1, p. 27.
Catalogue: rt-not-degree-submodules-h. -/
def degreeGE (n : ℤ) : Submodule R R[T;T⁻¹] :=
  AddMonoidAlgebra.supported R R (Set.Ici n)

end LaurentPolynomial

/-- A bilinear form `B` is `ε`-definite (`ε = ±1`) if `ε B(v, v) > 0` for every `v ≠ 0`: `+1`
definite is positive definite, `−1` definite is negative definite (Mathlib's `PosDef` of `ε B`).
`R` is an ordered commutative ring (`IsOrderedRing`), so `0 < −B(v, v) ↔ B(v, v) < 0`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered, p. 12.
Catalogue: rt-def-positive-negative-definite-bilinear-form. -/
def LinearMap.BilinForm.IsSignDefinite {R N : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] [AddCommGroup N] [Module R N] (B : LinearMap.BilinForm R N) (ε : ℤˣ) : Prop :=
  QuadraticMap.PosDef (LinearMap.BilinMap.toQuadraticMap (((ε : ℤ) : R) • B))

/-- The trace form `τ : k[G] → k`, `τ(x) = δ_{x,1}`: the coefficient of `1`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.1(a), p. 93.
Catalogue: rt-con-h-c-identified-group-algebra-c-w-trace-form. -/
def MonoidAlgebra.coeffOneTrace (k G : Type*) [CommRing k] [Monoid G] :
    MonoidAlgebra k G →ₗ[k] k :=
  Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
