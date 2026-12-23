import Canon.RepresentationTheory.GeometricLanglands.Oper.Coordinate
import Canon.RepresentationTheory.GeometricLanglands.Oper.Singularity
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section

universe u

open scoped PowerSeries LaurentSeries
namespace AlgebraicGeometry

/-- An operator `∂ₜ + t⁻ⁿ (p₋₁ + v(t))`, `v ∈ 𝔟⟦t⟧`, for `G = PGL₂`: `N = p₋₁ + v ∈ 𝔰𝔩₂(k⟦t⟧)`.
See more: frenkel-langlands-loop-groups, §9.1.1, unnumbered generalization following
Definition 9.1.1, p. 252.
Catalogue: rt-def-opers-singularity-order-most-k. -/
@[ext]
structure PoleOperForm (k : Type u) [CommRing k] (n : ℕ) where
  /-- `N = p₋₁ + v(t)`. -/
  form : Matrix (Fin 2) (Fin 2) k⟦X⟧
  trace_form : form.trace = 0
  form_one_zero : form 1 0 = 1

namespace PoleOperForm

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The gauge action of `g = (1, a; 0, 1) ∈ N⟦t⟧`: `N ↦ g N g⁻¹ - tⁿ (∂ₜ g) g⁻¹`.
See more: frenkel-langlands-loop-groups, §9.1.1, unnumbered generalization following
Definition 9.1.1, p. 252.
Catalogue: rt-def-opers-singularity-order-most-k. -/
instance : VAdd k⟦X⟧ (PoleOperForm k n) where
  vadd a N :=
    { form := !![1, a; 0, 1] * N.form * !![1, -a; 0, 1] -
        !![0, PowerSeries.X ^ n * PowerSeries.derivative k a; 0, 0]
      trace_form := by
        have h := N.trace_form
        rw [Matrix.trace_fin_two] at h ⊢
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.sub_apply]
        linear_combination h
      form_one_zero := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.sub_apply]
        linear_combination N.form_one_zero }

/-- The matrix of `a +ᵥ N`, by definition of the gauge action. -/
@[simp] theorem vadd_form (a : k⟦X⟧) (N : PoleOperForm k n) :
    (a +ᵥ N).form = !![1, a; 0, 1] * N.form * !![1, -a; 0, 1] -
      !![0, PowerSeries.X ^ n * PowerSeries.derivative k a; 0, 0] := rfl

/-- `N⟦t⟧ ≅ k⟦t⟧` acts on operators `∂ₜ + t⁻ⁿ (p₋₁ + v)` by gauge transformations.
See more: frenkel-langlands-loop-groups, §9.1.1, unnumbered generalization following
Definition 9.1.1, p. 252.
Catalogue: rt-def-opers-singularity-order-most-k. -/
instance : AddAction k⟦X⟧ (PoleOperForm k n) where
  zero_vadd N := PoleOperForm.ext <| Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp only [vadd_form, Fin.zero_eta, Fin.mk_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.sub_apply] <;>
      simp only [Fin.isValue, one_mul, zero_mul, add_zero, mul_one, mul_zero, sub_zero, neg_zero,
        zero_add, map_zero]
  add_vadd a b N := PoleOperForm.ext <| Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp only [vadd_form, map_add, Fin.zero_eta, Fin.mk_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.sub_apply] <;> ring
/-- The canonical form (9.1-3) `∂ₜ + t⁻ⁿ (p₋₁ + v(t) p₁)`, `p₁ = e` spanning `V^can`.
See more: frenkel-langlands-loop-groups, §9.1.3, unnumbered, p. 253.
Catalogue: rt-con-canonical-form-oper-regular-singularity. -/
def canonical (n : ℕ) (v : k⟦X⟧) : PoleOperForm k n where
  form := !![0, v; 1, 0]
  trace_form := by
    simp only [Matrix.trace_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, add_zero]
  form_one_zero := by
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]

end PoleOperForm

/-- `Op^{ord≤n}_G(D)`, `G = PGL₂`: `N⟦t⟧`-gauge classes of `∂ₜ + t⁻ⁿ (p₋₁ + v)`; `n = 1` is `Op^RS`.
See more: frenkel-langlands-loop-groups, §9.1.1, unnumbered generalization following
Definition 9.1.1, p. 252.
Catalogue: rt-def-opers-singularity-order-most-k. -/
def PoleOrderOpers (k : Type u) [CommRing k] (n : ℕ) : Type u :=
  Quotient (AddAction.orbitRel k⟦X⟧ (PoleOperForm k n))

/-- The gauge class `[∂ₜ + t⁻ⁿ N] ∈ Op^{ord≤n}_G(D)` of an operator form.
See more: frenkel-langlands-loop-groups, §9.1.1, unnumbered generalization following
Definition 9.1.1, p. 252.
Catalogue: rt-def-opers-singularity-order-most-k. -/
def PoleOrderOpers.mk {k : Type u} [CommRing k] {n : ℕ} (N : PoleOperForm k n) :
    PoleOrderOpers k n :=
  Quotient.mk _ N

/-- The affine slice `𝔤^can = p₋₁ + V^can = f + k e ⊂ 𝔰𝔩₂` containing the residues (9.1-4).
See more: frenkel-langlands-loop-groups, §9.1.3, unnumbered, p. 253.
Catalogue: rt-con-canonical-form-oper-regular-singularity. -/
def canonicalSlice (k : Type u) [CommRing k] : AffineSubspace k (Matrix (Fin 2) (Fin 2) k) :=
  AffineSubspace.mk' (Matrix.single 1 0 1) (Submodule.span k {Matrix.single 0 1 1})

variable {k : Type u} [CommRing k]

/-- The adjoint quotient `𝔰𝔩₂ → Spec Inv(𝔰𝔩₂) = 𝔥//W = 𝔸¹`, `M ↦ -det M = ½ tr M²`: the target
of the residue of an oper with regular singularity. Here the target is identified with the
affine line via `M ↦ -det M` (Frenkel, §9.1.2, p. 252).
See more: beilinson-drinfeld-hitchin, §3.8.11, unnumbered (equation (132)).
See more: frenkel-langlands-loop-groups, §9.1.2, unnumbered, p. 252.
Catalogue: rt-def-residue-oper. -/
def slTwoCasimir (M : Matrix (Fin 2) (Fin 2) k) : k := -Matrix.det M
/-- The residue of `∂ₜ + t⁻¹ q(t)`: the image of `q(0)` in `Spec Inv(𝔤)`. For `𝔰𝔩₂` it is
computed by applying `slTwoCasimir` (that is, `-det`) to the constant term `q(0)` of the form
(Frenkel, §9.1.2, p. 252). This is not the residue of a nilpotent oper
of the same book's §9.2.3 (pp. 261-262), which is another map.
See more: beilinson-drinfeld-hitchin, §3.8.11, unnumbered (equation (132)).
See more: frenkel-langlands-loop-groups, §9.1.2, unnumbered, p. 252.
Catalogue: rt-def-residue-oper. -/
def PoleOperForm.residue (N : PoleOperForm k 1) : k :=
  slTwoCasimir (N.form.map PowerSeries.constantCoeff)
/-- `Res^RS : Op^RS_𝔤 → 𝔥//W`, the residue on gauge classes.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.4, unnumbered
(see [BD1], Sect. 3.8.11).
See more: frenkel-langlands-loop-groups, §9.1.2, unnumbered, p. 252.
Catalogue: rt-con-residue-map-res-rs-op-rs-g-h-w. -/
def PoleOrderOpers.residue : PoleOrderOpers k 1 → k :=
  Quotient.lift PoleOperForm.residue <| by
    rintro _ N ⟨a, rfl⟩
    simp only [PoleOperForm.residue, slTwoCasimir, Matrix.det_fin_two, Matrix.map_apply,
      PoleOperForm.vadd_form, map_sub, map_add, map_mul, map_neg, map_one, map_zero, map_pow,
      PowerSeries.constantCoeff_X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.sub_apply]
    ring
/-- `Op^RS_G(D)_ϖ = res⁻¹(ϖ)`, opers with regular singularity and residue `ϖ ∈ 𝔥//W`.
See more: frenkel-langlands-loop-groups, §9.1.2, unnumbered, p. 253.
Catalogue: rt-def-opers-regular-singularity-fixed-residue. -/
def PoleOrderOpers.residueFiber (ϖ : k) : Set (PoleOrderOpers k 1) :=
  PoleOrderOpers.residue ⁻¹' {ϖ}
/-- The projection `ϖ : 𝔥 → 𝔥//W`, `a ↦ diag(a, -a) ↦ -det = a²`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.4, unnumbered.
Catalogue: rt-not-fiber-op-rs-varpi-g-residue-map. -/
def cartanQuotientMap (a : k) : k := slTwoCasimir (Matrix.diagonal ![a, -a])
/-- `Op^{RS,ϖ(λ̌)}_𝔤`, the fibre of `Res^RS` over `ϖ(λ̌)`, `λ̌ ∈ 𝔥`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.4, unnumbered.
Catalogue: rt-not-fiber-op-rs-varpi-g-residue-map. -/
def PoleOrderOpers.coweightFiber (a : k) : Set (PoleOrderOpers k 1) :=
  PoleOrderOpers.residueFiber (cartanQuotientMap a)
/-- `Hitch^RS_𝔤 := Hitch^{ord_1}_𝔤`, `𝔤 = 𝔰𝔩₂`: sections of `(𝔥//W) ×^{𝔾ₘ} ω_D(x)`, i.e. quadratic
differentials `q(t) dt²` with a pole of order `≤ 2` (`𝔥//W = 𝔸¹` of weight `2`).
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.4, unnumbered.
Catalogue: rt-not-notation-hitch-rs-g. -/
abbrev regSingHitchin (k : Type u) [CommRing k] : Submodule k k⸨X⸩ := boundedPoleDifferentials k 2

variable (k) (h : Type*) [AddCommGroup h] [Module k h]

/-- `Conn(λ)_D^RS ⊂ Conn(λ)_{D°} = 𝔥⸨t⸩`: connections `∂ₜ + u`, `u ∈ t⁻¹ 𝔥⟦t⟧`.
See more: frenkel-langlands-loop-groups, §9.3.1, unnumbered, p. 265, formulas (9.3-1)-(9.3-2).
Catalogue: rt-con-connections-h-bundle-punctured-disc-regular-singularity-subs. -/
def regSingCartanConnections : Submodule k (LaurentSeries h) where
  carrier := {u | ∀ i : ℤ, i < -1 → u.coeff i = 0}
  add_mem' {f g} hf hg i hi := by rw [HahnSeries.coeff_add, hf i hi, hg i hi, add_zero]
  zero_mem' _ _ := HahnSeries.coeff_zero
  smul_mem' a f hf i hi := by rw [HahnSeries.coeff_smul, hf i hi, smul_zero]

variable {k h}

/-- `res_𝔥 = Res_𝔥 : Conn^RS → 𝔥`, `∂ₜ + t⁻¹ u(t) ↦ u(0)`.
See more: frenkel-langlands-loop-groups, §9.3.1, unnumbered, p. 265, formulas (9.3-1)-(9.3-2).
See more: frenkel-gaitsgory-local-geometric-langlands, section 3.5, unnumbered.
Catalogue: rt-con-connections-h-bundle-punctured-disc-regular-singularity-subs.
Catalogue: rt-con-residue-map-res-h-h-connections-regular-singularities. -/
def cartanConnectionResidue (u : regSingCartanConnections k h) : h :=
  (u : LaurentSeries h).coeff (-1)

variable (k) in
/-- `Conn(λ)_D^μ = Res_𝔥⁻¹(μ)`, connections with regular singularity and residue `μ ∈ 𝔥`.
See more: frenkel-langlands-loop-groups, §9.3.1, unnumbered, p. 265, formulas (9.3-1)-(9.3-2).
See more: frenkel-gaitsgory-local-geometric-langlands, section 3.5, unnumbered.
Catalogue: rt-con-connections-h-bundle-punctured-disc-regular-singularity-subs.
Catalogue: rt-con-residue-map-res-h-h-connections-regular-singularities. -/
def cartanConnectionResidueFiber (μ : h) : Set (regSingCartanConnections k h) :=
  {u | cartanConnectionResidue u = μ}

end AlgebraicGeometry
