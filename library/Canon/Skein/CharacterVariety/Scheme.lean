import Canon.Skein.CharacterVariety.Trace
import Canon.Topology.ThreeManifold.KnotComplement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.TensorProduct.Basic

open scoped Manifold

open Matrix TensorProduct
open scoped MatrixGroups

noncomputable section

namespace Skein

variable (π : Type*) [Group π]

variable {π}

/-- `ρ : π → SL₂(ℂ)` is irreducible: no line of `ℂ²` is invariant (the `ρ(g)` have no common
eigenvector).
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  p. 7, prose.
Catalogue: qt-def-irreducible-character. -/
def IsIrreducibleSL2Rep (ρ : π →* SL(2, ℂ)) : Prop :=
  ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ c : ℂ, (ρ g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = c • v

namespace sl2CharacterVariety

open Classical in
/-- The trace function `t_γ : X(π) → ℂ`, `t_γ([ρ]) = tr ρ(γ)`: the value of `Tr j(γ)` at the point
`x`, i.e. the scalar `c` with `Tr j(γ) - c ∈ x` (`0` at a point with no such scalar).
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  §3, unnumbered.
See more: Bullock, Rings of SL₂(ℂ)-characters and the Kauffman bracket skein module, §2, unnumbered,
  prose.
See more: Przytycki–Sikora, On skein algebras and Sl₂(ℂ)-character varieties, p. 30, prose,
  unnumbered.
Catalogue: qt-def-trace-function. -/
def trace (γ : π) (x : sl2CharacterVariety π) : ℂ :=
  if h : ∃ c : ℂ, characterTrace ℂ 2 π γ - algebraMap ℂ _ c ∈ x.asIdeal then h.choose else 0

/-- `t_c` for a loop `c` at any point `y` of a path-connected `M`: `t_γ` for the class `γ ∈ π₁(M)`
of `c` conjugated to the basepoint along a chosen path.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  §3, unnumbered.
See more: Bullock, Rings of SL₂(ℂ)-characters and the Kauffman bracket skein module, §2, unnumbered,
  prose.
See more: Przytycki–Sikora, On skein algebras and Sl₂(ℂ)-character varieties, p. 30, prose,
  unnumbered.
Catalogue: qt-def-trace-function. -/
def loopTrace {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] {y : M} (c : Path y y) :
    sl2CharacterVarietyOfSpace M → ℂ :=
  trace (FundamentalGroup.Concat.mk (((PathConnectedSpace.somePath _ y).trans c).trans
    (PathConnectedSpace.somePath _ y).symm))

/-- Charles–Marché's `T_h = ∏_{γ ∈ π₀(Γ)} (-tr g_γ)` for `h : Γ → Σ`, `Γ` a finite disjoint union
of circles whose component `i` is sent to the loop `c i`, on the character variety of `Σ`.
See more: Charles–Marché, Multicurves and regular functions on the representation variety of a
  surface in SU(2), §4, unnumbered (opening of section 4).
Catalogue: qt-def-trace-function-2. -/
def multicurveTrace {S : Type*} [TopologicalSpace S] [PathConnectedSpace S] {ι : Type*}
    [Fintype ι] {y : ι → S} (c : ∀ i, Path (y i) (y i)) (x : sl2CharacterVarietyOfSpace S) : ℂ :=
  ∏ i, -loopTrace (c i) x

/-- An abelian character: the point `[ρ]` of a diagonal representation `ρ : π → SL₂(ℂ)`.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  p. 7, prose.
Catalogue: qt-def-abelian-character. -/
def IsAbelian (x : sl2CharacterVariety π) : Prop :=
  ∃ ρ : π →* SL(2, ℂ), (∀ g, (ρ g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) ∧ mk ρ = x

/-- An irreducible character: the point `[ρ]` of an irreducible representation.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  p. 7, prose.
Catalogue: qt-def-irreducible-character. -/
def IsIrreducible (x : sl2CharacterVariety π) : Prop :=
  ∃ ρ : π →* SL(2, ℂ), IsIrreducibleSL2Rep ρ ∧ mk ρ = x

end sl2CharacterVariety

/-- The maximal ideal `𝔪_ρ` of `ℂ[X(π)]` (the unreduced ring, `≅ S_{-1}(M)` by Bullock and
Przytycki–Sikora) at the character of `ρ`: the invariant functions vanishing at `ρ`.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  p. 8, prose.
Catalogue: qt-def-maximal-ideal-m-attached-to-an-irreducible-character. -/
def repMaximalIdeal (ρ : π →* SL(2, ℂ)) : Ideal (characterRing ℂ 2 π) :=
  (sl2CharacterVariety.mk ρ).asIdeal

/-- `ℂ/ℤ → ℂ^*`, `z ↦ e^{2πiz}`, written additively.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  p. 10, prose.
Catalogue: qt-def-abelian-representations-as-classes-in-h-1-m-c-z. -/
def expQuotInt : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift _
    { toFun := fun z => .ofMul (Units.mk0 (Complex.exp (z * (2 * Real.pi * Complex.I)))
        (Complex.exp_ne_zero _))
      map_zero' := Additive.toMul.injective (Units.ext (by
        simp only [zero_mul, Complex.exp_zero, Units.mk0_one, ofMul_one, toMul_zero,
          Units.val_one]))
      map_add' := fun z w => Additive.toMul.injective (Units.ext (by
        simp only [add_mul, Complex.exp_add, Units.mk0_mul, ofMul_mul, toMul_add, toMul_ofMul,
          Units.val_mul, Units.val_mk0])) }
    fun z hz => by
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
      exact Additive.toMul.injective (Units.ext (by
        simp only [zsmul_eq_mul, mul_one, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Complex.exp_int_mul_two_pi_mul_I, Units.mk0_one, ofMul_one, toMul_zero, Units.val_one]))

/-- The abelian representation `ρ_ω : π → H₁ → ℂ^* → SL₂(ℂ)`, `γ ↦ diag(e(ω γ), e(ω γ)⁻¹)`, of a
class `ω ∈ H¹(M;
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  p. 10, prose.
Catalogue: qt-def-abelian-representations-as-classes-in-h-1-m-c-z. -/
def abelianRepOfClass (ω : Additive π →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : π →* SL(2, ℂ) :=
  let u : π → ℂˣ := fun γ => (expQuotInt (ω (.ofMul γ))).toMul
  have hu : ∀ a b, u (a * b) = u a * u b := fun a b => by
    simp only [ofMul_mul, map_add, toMul_add, u]
  MonoidHom.mk' (fun γ => ⟨!![(u γ : ℂ), 0; 0, ((u γ)⁻¹ : ℂˣ)], by
    simp only [Units.val_inv_eq_inv_val, det_fin_two_of, ne_eq, Units.ne_zero, not_false_eq_true,
      mul_inv_cancel₀, mul_zero, sub_zero]⟩)
    fun a b => Subtype.ext <| by
      change !![(u (a * b) : ℂ), 0; 0, ((u (a * b))⁻¹ : ℂˣ)] =
        !![(u a : ℂ), 0; 0, ((u a)⁻¹ : ℂˣ)] * !![(u b : ℂ), 0; 0, ((u b)⁻¹ : ℂˣ)]
      rw [mul_fin_two, hu]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Units.val_mul, _root_.mul_inv_rev, mul_comm, Units.val_inv_eq_inv_val,
          Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_one,
          cons_val_fin_one, mul_zero, add_zero, zero_mul, zero_add]

/-- The tensor `A♭ ∈ ℂ² ⊗ ℂ²` of the holonomy `A ∈ SL₂(ℂ)` along an arc, `A ∈ Hom(E_p, E_q) ≅
E_q ⊗ E_p^* ≅ E_q ⊗ E_p` (fibres trivialised as `ℂ²` with `ω(e₀, e₁) = 1`): the value `T_h(E, θ)`
of the generalised holonomy trace on an interval component.
See more: Charles–Marché, Multicurves and regular functions on the representation variety of a
  surface in SU(2), §4.1, unnumbered.
Catalogue: qt-def-generalized-holonomy-trace. -/
def holonomyFlat (A : SL(2, ℂ)) : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  ∑ i, (Pi.single i 1 : Fin 2 → ℂ) ⊗ₜ ((A : Matrix (Fin 2) (Fin 2) ℂ) i 1 • Pi.single 0 1 -
    (A : Matrix (Fin 2) (Fin 2) ℂ) i 0 • Pi.single 1 1)

end Skein
