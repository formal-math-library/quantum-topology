import Mathlib.Algebra.Field.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic.Ring

open scoped MonoidAlgebra
open MonoidAlgebra

noncomputable section

namespace Representation

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

/-- The two-sided regular representation: `G × G` acts on the group ring `RG` by
`(g₁, g₂) · x = g₁ x g₂⁻¹`, making `RG` an `R[G × G]`-module (through `Representation.asModule`).
Its restriction to `G × 1` is the left regular representation, to `1 × G` the regular
representation through right multiplication by inverses.
See more: Webb, A course in finite group representation theory, §12.3, unnumbered.
Catalogue: rt-con-rg-r-g-g-module. -/
def twoSidedRegular : Representation R (G × G) R[G] where
  toFun p := LinearMap.mulLeftRight R (of R G p.1, of R G p.2⁻¹)
  map_one' := by
    ext
    simp only [Prod.fst_one, of_apply, Prod.snd_one, inv_one, LinearMap.coe_comp,
      Function.comp_apply, lsingle_apply, LinearMap.mulLeftRight_apply, single_mul_single,
      one_mul, mul_one, coeff_single, Module.End.one_apply]
  map_mul' p q := by
    ext
    simp only [Prod.fst_mul, of_apply, Prod.snd_mul, mul_inv_rev, LinearMap.coe_comp,
      Function.comp_apply, lsingle_apply, LinearMap.mulLeftRight_apply, single_mul_single,
      mul_assoc, mul_one, coeff_single, Module.End.mul_apply]

end Representation

namespace Representation

open Finset

variable (K : Type*) [Field K] [CharZero K] {G H : Type*} [Group G] [Group H] [Fintype G]
  [Fintype H]

/-- Broué's generalised induction `I_μ` attached to a function `μ` on `G × H` (in the source a
virtual character of `(G, H)`-bimodules): `I_μ(β)(g) = (1/|H|) Σ_{h ∈ H} μ(g, h⁻¹) β(h)`, a
`K`-linear map from `K`-valued functions on `H` to `K`-valued functions on `G`.
See more: Broué, Isométries parfaites, types de blocs, catégories dérivées, §1, unnumbered
(opening setup, formulas (F)).
Catalogue: rt-con-generalized-induction-restriction. -/
def bimoduleInd (μ : G × H → K) : (H → K) →ₗ[K] (G → K) where
  toFun β g := (Fintype.card H : K)⁻¹ * ∑ h, μ (g, h⁻¹) * β h
  map_add' β β' := by
    ext g
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c β := by
    ext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun h _ => by ring

/-- Broué's generalised restriction `R_μ` attached to a function `μ` on `G × H` (in the source a
virtual character of `(G, H)`-bimodules): `R_μ(α)(h) = (1/|G|) Σ_{g ∈ G} μ(g⁻¹, h) α(g)`, a
`K`-linear map from `K`-valued functions on `G` to `K`-valued functions on `H`, the adjoint of
`I_μ` for `⟨α, α'⟩ = (1/|G|) Σ_g α(g) α'(g⁻¹)`. For self-dual `μ` (`μ(g⁻¹, h) = μ(g, h⁻¹)`, e.g.
permutation bimodules) it is `(1/|G|) Σ_g μ(g, h⁻¹) α(g)`.
See more: Broué, Isométries parfaites, types de blocs, catégories dérivées, §1, unnumbered
(opening setup, formulas (F)).
Catalogue: rt-con-generalized-induction-restriction. -/
def bimoduleRes (μ : G × H → K) : (G → K) →ₗ[K] (H → K) where
  toFun α h := (Fintype.card G : K)⁻¹ * ∑ g, μ (g⁻¹, h) * α g
  map_add' α α' := by
    ext h
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c α := by
    ext h
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun g _ => by ring

end Representation
