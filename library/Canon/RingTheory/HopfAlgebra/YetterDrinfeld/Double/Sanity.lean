/-
Tests for the twisted quantum double `D^ω G` of a finite group.
-/
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.Double
import Canon.GroupCohomology.Cocycle3OnProd
import Canon.Lemmas.Hopf.DoubleOfGroup.RMatrix

/-!
# Tests for the twisted quantum double `D^ω G`

The maps `TwistedQuantumDouble.comul`, `associator`, `rMatrix`, `antipode`, `beta` are tested
against the axioms of a quasi-triangular quasi-Hopf algebra, for every finite group `G`, every
commutative ring `k` and every normalised 3-cocycle `ω : G × G × G → kˣ`
(`groupCohomology.IsMulCocycle₃OnProd`), with the product `mul`, the unit `unit` and the counit
`counit` of `D^ω G`:

* the algebra: `mul_mul`, `unit_mul`, `mul_unit`;
* the coproduct: `lid_counit_comul`, `rid_counit_comul`, `comul_mul`, `comul_unit`,
  `counit_mul`, and quasi-coassociativity `comul_quasi_coassoc`,
  `(id ⊗ Δ)(Δ x) · φ = φ · (Δ ⊗ id)(Δ x)`;
* the associator: `associator_mul_associatorInv`, `associatorInv_mul_associator` (it is
  invertible), `counit_associator`, and the pentagon identity `IsPentagon ω φ`,
  `(id ⊗ id ⊗ Δ)(φ) · (Δ ⊗ id ⊗ id)(φ) = (1 ⊗ φ) · (id ⊗ Δ ⊗ id)(φ) · (φ ⊗ 1)`
  in the fourth tensor power, which for a normalised `ω` holds exactly when `ω` is a 3-cocycle
  (`associator_pentagon_iff`);
* the element `R`: `rMatrix_mul_comul`, `R Δ(x) = Δ^op(x) R`, and `lid_counit_rMatrix`,
  `rid_counit_rMatrix`;
* the hexagon identities of `R` (normalised `ω` suffices), in the tensor cube with the
  associator and the copies `R₁₂`, `R₁₃`, `R₂₃` of `R`: `comul_rTensor_rMatrix`,
  `(Δ ⊗ id)(R) = φ₃₁₂ R₁₃ φ₁₃₂⁻¹ R₂₃ φ`, and `comul_lTensor_rMatrix`,
  `(id ⊗ Δ)(R) = φ₂₃₁⁻¹ R₁₃ φ₂₁₃ R₁₂ φ⁻¹`; the inverse of `R` is
  `∑ θ_{g h g⁻¹}(g, g⁻¹)⁻¹ e(g, 1) ⊗ e(h, g⁻¹)` (`rMatrix_mul_rMatrixInv`,
  `rMatrixInv_mul_rMatrix`), and `rMatrix_mul_e` is the product of `R` with a basis tensor;
* the antipode and `β`: the four antipode axioms `antipode_mul_comul`, `comul_beta_antipode`,
  `associator_beta_antipode`, `associatorInv_beta_antipode` (with `α = 1`), the antipode is an
  anti-homomorphism of algebras (`antipode_mul`, `antipode_unit`) and is bijective
  (`antipode_bijective`), `β` is invertible (`beta_mul_betaInv`, `betaInv_mul_beta`), and
  `counit_antipode`, `counit_beta`.

For `ω = 1` the structure is that of the Drinfeld double `D(G)` of the group algebra, the Hopf
algebra `HopfAlgebra.GroupDouble k G` (`ofGroupDouble`, `comul_ofGroupDouble`,
`antipode_ofGroupDouble`, `rMatrix_one`, `associator_one`, `beta_one`).  For the group with two
elements the values are computed for the twist `fluxTwist c`, equal to `c` at `(-1, -1, -1)` and
to `1` elsewhere: it is a cocycle exactly when `c * c = 1`, which is also exactly when the
pentagon identity holds (`associator_pentagon_fluxTwist_iff`), for `c = -1` it is not a
coboundary, and for `c = 2` the coproduct is not multiplicative (`comul_mul_fluxTwist_two_ne`);
the twist `c` is the coefficient of `e(-1, 1) ⊗ e(-1, 1)` in `R · R`
(`rMatrix_mul_rMatrix_fluxTwist`).  For `c = -1` the laws are stated with nothing assumed
(`comul_mul_fluxTwist_neg_one`, `comul_quasi_coassoc_fluxTwist_neg_one`,
`rMatrix_mul_comul_fluxTwist_neg_one`, `antipode_mul_comul_fluxTwist_neg_one`).
For the cyclic group of order three, with generator `t`, the values are computed for the twist
`cubicTwist ζ`, equal to `ζ ^ a` at `(tᵃ, tᵇ, tᶜ)` when `b + c ≥ 3` and to `1` otherwise
(`0 ≤ a, b, c ≤ 2`): it is a cocycle exactly when `ζ ^ 3 = 1`, again exactly when the pentagon
identity holds (`associator_pentagon_cubicTwist_iff`), and for `ζ ≠ 1` it is not a coboundary;
here a cocycle differs from its inverse, and the values `associator_cubicTwist`,
`beta_mul_e_cubicTwist`, `antipode_cubicTwist`, `comul_cubicTwist`, `mul_cubicTwist` tell `ω`
from `ω⁻¹` in each formula; for a cube root of unity `ζ` the laws are `comul_mul_cubicTwist`,
`comul_quasi_coassoc_cubicTwist`, `rMatrix_mul_comul_cubicTwist`,
`antipode_mul_comul_cubicTwist`.
`dualTensorEquiv_e` identifies the image of the basis under `dualTensorEquiv`, and through the
identification the product is `(δ_g ⊗ x)(δ_h ⊗ y) = [g = x h x⁻¹] θ_g(x, y) δ_g ⊗ xy` on
`(kG)* ⊗ kG` (`mul_dualTensorEquiv_symm`), with the `δ_g ⊗ 1` orthogonal idempotents
(`mul_dualTensorEquiv_symm_tmul_one`), the unit is `(∑_g δ_g) ⊗ 1` (`dualTensorEquiv_unit`) and
the counit is `ε(δ_g ⊗ x) = [g = 1]` (`counit_dualTensorEquiv_symm`).
-/

namespace TwistedQuantumDouble.Sanity

open TensorProduct groupCohomology

section General

variable {k : Type*} {G : Type*} [CommRing k] (ω : G × G × G → kˣ)

/-- A map `ω : G × G × G → kˣ` is normalised when it is `1` as soon as one of its arguments
is `1`. -/
def IsNormalized [One G] (ω : G × G × G → kˣ) : Prop :=
  ∀ g h : G, ω (1, g, h) = 1 ∧ ω (g, 1, h) = 1 ∧ ω (g, h, 1) = 1

variable [Group G]

/-- The 3-cocycle equation, with `ω(b, c, d) ω(a, bc, d) ω(a, b, c)` on the left. -/
theorem cocycle_eq {ω : G × G × G → kˣ} (hc : IsMulCocycle₃OnProd ω) (a b c d : G) :
    ω (b, c, d) * ω (a, b * c, d) * ω (a, b, c) = ω (a * b, c, d) * ω (a, b, c * d) := by
  rw [isMulCocycle₃OnProd_iff.mp hc a b c d, mul_comm (ω (b, c, d)), mul_comm _ (ω (a, b, c)),
    mul_assoc]

/-- `ω(g, g⁻¹, g) ω(g⁻¹, g, g⁻¹) = 1`, for a normalised 3-cocycle `ω`. -/
theorem cocycle_inv_self {ω : G × G × G → kˣ} (hω : IsNormalized ω)
    (hc : IsMulCocycle₃OnProd ω) (g : G) :
    ω (g, g⁻¹, g) * ω (g⁻¹, g, g⁻¹) = 1 := by
  have h := cocycle_eq hc g g⁻¹ g g⁻¹
  rw [inv_mul_cancel, mul_inv_cancel, (hω _ _).2.1, (hω _ _).1, (hω _ _).2.2, mul_one, mul_one]
    at h
  rw [mul_comm]
  exact h

variable [DecidableEq G]

/-- The product of `D^ω G ⊗ D^ω G`, factor by factor. -/

noncomputable def mul₂ :
    TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω →ₗ[k]
      TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω →ₗ[k]
      TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω :=
  TensorProduct.map₂ (mul ω) (mul ω)

/-- The product of `D^ω G ⊗ (D^ω G ⊗ D^ω G)`, factor by factor. -/
noncomputable def mul₃ :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω)
      →ₗ[k]
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω)
      →ₗ[k]
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) :=
  TensorProduct.map₂ (mul ω) (mul₂ ω)

theorem mul_e (a b : G × G) :
    mul ω (e ω a) (e ω b) =
      if a.1 = a.2 * b.1 * a.2⁻¹ then (theta ω a.1 a.2 b.2 : k) • e ω (a.1, a.2 * b.2) else 0 := by
  simp only [mul, Module.Basis.constr_basis]

variable {ω}

/-! ### Normalisation of `θ` and `γ` -/

omit [DecidableEq G] in
theorem theta_one_mid (hω : IsNormalized ω) (g y : G) : theta ω g 1 y = 1 := by
  simp [theta, (hω _ _).1, (hω _ _).2.1]

omit [DecidableEq G] in
theorem theta_one_right (hω : IsNormalized ω) (g x : G) : theta ω g x 1 = 1 := by
  simp [theta, (hω _ _).2.1, (hω _ _).2.2]

omit [DecidableEq G] in
theorem theta_one_left (hω : IsNormalized ω) (x y : G) : theta ω 1 x y = 1 := by
  simp [theta, (hω _ _).1, (hω _ _).2.1, (hω _ _).2.2]

omit [DecidableEq G] in
theorem gamma_one_left (hω : IsNormalized ω) (x h : G) : gamma ω x 1 h = 1 := by
  simp [gamma, (hω _ _).1, (hω _ _).2.1]

omit [DecidableEq G] in
theorem gamma_one_right (hω : IsNormalized ω) (x g : G) : gamma ω x g 1 = 1 := by
  simp [gamma, (hω _ _).2.1, (hω _ _).2.2]

omit [DecidableEq G] in
theorem gamma_one_base (hω : IsNormalized ω) (g h : G) : gamma ω 1 g h = 1 := by
  simp [gamma, (hω _ _).1, (hω _ _).2.1, (hω _ _).2.2]

/-! ### The identities of `θ` and `γ` that come from the cocycle equation -/

omit [DecidableEq G] in
theorem theta_mul_theta_aux (hc : IsMulCocycle₃OnProd ω) (g x y z g₁ g₂ g₃ : G)
    (h₁ : g * x = x * g₁) (h₂ : g₁ * y = y * g₂) (h₃ : g₂ * z = z * g₃) :
    (ω (g, x, y) * ω (x, y, g₂) * (ω (x, g₁, y))⁻¹) *
        (ω (g, x * y, z) * ω (x * y, z, g₃) * (ω (x * y, g₂, z))⁻¹) =
      (ω (g, x, y * z) * ω (x, y * z, g₃) * (ω (x, g₁, y * z))⁻¹) *
        (ω (g₁, y, z) * ω (y, z, g₃) * (ω (y, g₂, z))⁻¹) := by
  have c1 := cocycle_eq hc g x y z
  have c2 := cocycle_eq hc x g₁ y z
  have c3 := cocycle_eq hc x y g₂ z
  have c4 := cocycle_eq hc x y z g₃
  rw [← h₁, h₂] at c2
  rw [h₃] at c3
  apply Additive.ofMul.injective
  replace c1 := congrArg Additive.ofMul c1
  replace c2 := congrArg Additive.ofMul c2
  replace c3 := congrArg Additive.ofMul c3
  replace c4 := congrArg Additive.ofMul c4
  simp only [ofMul_mul, ofMul_inv] at c1 c2 c3 c4 ⊢
  linear_combination (norm := abel) c1 - c2 + c3 - c4

omit [DecidableEq G] in
/-- The identity behind associativity: for a 3-cocycle `ω`,
`θ_g(x, y) θ_g(xy, z) = θ_g(x, yz) θ_{x⁻¹ g x}(y, z)`. -/
theorem theta_mul_theta (hc : IsMulCocycle₃OnProd ω) (g x y z : G) :
    theta ω g x y * theta ω g (x * y) z = theta ω g x (y * z) * theta ω (x⁻¹ * g * x) y z := by
  have key := theta_mul_theta_aux hc g x y z (x⁻¹ * g * x) ((x * y)⁻¹ * g * (x * y))
    ((x * y * z)⁻¹ * g * (x * y * z)) (by group) (by group) (by group)
  simp only [theta]
  rw [show (x * (y * z))⁻¹ * g * (x * (y * z)) = (x * y * z)⁻¹ * g * (x * y * z) by group,
    show (y * z)⁻¹ * (x⁻¹ * g * x) * (y * z) = (x * y * z)⁻¹ * g * (x * y * z) by group,
    show y⁻¹ * (x⁻¹ * g * x) * y = (x * y)⁻¹ * g * (x * y) by group]
  exact key

omit [DecidableEq G] in
/-- The identity behind quasi-coassociativity: for a 3-cocycle `ω`,
`γ_x(a, bc) γ_x(b, c) ω(a, b, c) = γ_x(ab, c) γ_x(a, b) ω(x⁻¹ a x, x⁻¹ b x, x⁻¹ c x)`. -/
theorem gamma_mul_gamma (hc : IsMulCocycle₃OnProd ω) (x a b c : G) :
    gamma ω x a (b * c) * gamma ω x b c * ω (a, b, c) =
      gamma ω x (a * b) c * gamma ω x a b * ω (x⁻¹ * a * x, x⁻¹ * b * x, x⁻¹ * c * x) := by
  have h1 := cocycle_eq hc a b c x
  have h2 := cocycle_eq hc a b x (x⁻¹ * c * x)
  have h3 := cocycle_eq hc a x (x⁻¹ * b * x) (x⁻¹ * c * x)
  have h4 := cocycle_eq hc x (x⁻¹ * a * x) (x⁻¹ * b * x) (x⁻¹ * c * x)
  rw [show x * (x⁻¹ * c * x) = c * x by group] at h2
  rw [show x * (x⁻¹ * b * x) = b * x by group,
    show x⁻¹ * b * x * (x⁻¹ * c * x) = x⁻¹ * (b * c) * x by group] at h3
  rw [show x * (x⁻¹ * a * x) = a * x by group,
    show x⁻¹ * a * x * (x⁻¹ * b * x) = x⁻¹ * (a * b) * x by group,
    show x⁻¹ * b * x * (x⁻¹ * c * x) = x⁻¹ * (b * c) * x by group] at h4
  apply Additive.ofMul.injective
  replace h1 := congrArg Additive.ofMul h1
  replace h2 := congrArg Additive.ofMul h2
  replace h3 := congrArg Additive.ofMul h3
  replace h4 := congrArg Additive.ofMul h4
  simp only [gamma, ofMul_mul, ofMul_inv] at h1 h2 h3 h4 ⊢
  linear_combination (norm := abel) h1 - h2 + h3 - h4

omit [DecidableEq G] in
theorem theta_mul_gamma_aux (hc : IsMulCocycle₃OnProd ω) (a c x y a₁ a₂ c₁ c₂ : G)
    (ha₁ : a * x = x * a₁) (ha₂ : a₁ * y = y * a₂) (hc₁ : c * x = x * c₁) (hc₂ : c₁ * y = y * c₂) :
    (ω (a * c, x, y) * ω (x, y, a₂ * c₂) * (ω (x, a₁ * c₁, y))⁻¹) *
        (ω (a, c, x * y) * ω (x * y, a₂, c₂) * (ω (a, x * y, c₂))⁻¹) =
      (ω (a, c, x) * ω (x, a₁, c₁) * (ω (a, x, c₁))⁻¹) *
        (ω (a₁, c₁, y) * ω (y, a₂, c₂) * (ω (a₁, y, c₂))⁻¹) *
        (ω (a, x, y) * ω (x, y, a₂) * (ω (x, a₁, y))⁻¹) *
        (ω (c, x, y) * ω (x, y, c₂) * (ω (x, c₁, y))⁻¹) := by
  have s1 := cocycle_eq hc a c x y
  have s2 := cocycle_eq hc a x c₁ y
  have s3 := cocycle_eq hc a x y c₂
  have s4 := cocycle_eq hc x a₁ c₁ y
  have s5 := cocycle_eq hc x a₁ y c₂
  have s6 := cocycle_eq hc x y a₂ c₂
  rw [hc₁] at s1
  rw [ha₁, hc₂] at s2
  rw [ha₁] at s3
  rw [hc₂] at s4
  rw [ha₂] at s5
  apply Additive.ofMul.injective
  replace s1 := congrArg Additive.ofMul s1
  replace s2 := congrArg Additive.ofMul s2
  replace s3 := congrArg Additive.ofMul s3
  replace s4 := congrArg Additive.ofMul s4
  replace s5 := congrArg Additive.ofMul s5
  replace s6 := congrArg Additive.ofMul s6
  simp only [ofMul_mul, ofMul_inv] at s1 s2 s3 s4 s5 s6 ⊢
  linear_combination (norm := abel) -s1 + s2 - s3 - s4 + s5 - s6

omit [DecidableEq G] in
/-- The identity behind the multiplicativity of the coproduct: for a 3-cocycle `ω`,
`θ_{ac}(x, y) γ_{xy}(a, c) = γ_x(a, c) γ_y(x⁻¹ a x, x⁻¹ c x) θ_a(x, y) θ_c(x, y)`. -/
theorem theta_mul_gamma (hc : IsMulCocycle₃OnProd ω) (a c x y : G) :
    theta ω (a * c) x y * gamma ω (x * y) a c =
      gamma ω x a c * gamma ω y (x⁻¹ * a * x) (x⁻¹ * c * x) * theta ω a x y * theta ω c x y := by
  have key := theta_mul_gamma_aux hc a c x y (x⁻¹ * a * x) ((x * y)⁻¹ * a * (x * y))
    (x⁻¹ * c * x) ((x * y)⁻¹ * c * (x * y)) (by group) (by group) (by group) (by group)
  simp only [theta, gamma]
  rw [show (x * y)⁻¹ * (a * c) * (x * y) = (x * y)⁻¹ * a * (x * y) * ((x * y)⁻¹ * c * (x * y)) by
      group,
    show x⁻¹ * (a * c) * x = x⁻¹ * a * x * (x⁻¹ * c * x) by group,
    show y⁻¹ * (x⁻¹ * a * x) * y = (x * y)⁻¹ * a * (x * y) by group,
    show y⁻¹ * (x⁻¹ * c * x) * y = (x * y)⁻¹ * c * (x * y) by group]
  exact key

omit [DecidableEq G] in
/-- `γ_x(p, p⁻¹ g) θ_{g p⁻¹}(p, x) = γ_x(g p⁻¹, p) θ_{g p⁻¹}(x, x⁻¹ p x)`, for every `ω`. -/
theorem gamma_mul_theta (p g x : G) :
    gamma ω x p (p⁻¹ * g) * theta ω (g * p⁻¹) p x =
      gamma ω x (g * p⁻¹) p * theta ω (g * p⁻¹) x (x⁻¹ * p * x) := by
  simp only [theta, gamma]
  rw [show x⁻¹ * (p⁻¹ * g) * x = (p * x)⁻¹ * (g * p⁻¹) * (p * x) by group,
    show (x * (x⁻¹ * p * x))⁻¹ * (g * p⁻¹) * (x * (x⁻¹ * p * x)) =
      (p * x)⁻¹ * (g * p⁻¹) * (p * x) by group,
    show p⁻¹ * (g * p⁻¹) * p = p⁻¹ * g by group]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

omit [DecidableEq G] in
/-- `θ_{x⁻¹ g x}(x⁻¹, x) = θ_g(x, x⁻¹)`, for a normalised 3-cocycle `ω`. -/
theorem theta_inv_self (hω : IsNormalized ω) (hc : IsMulCocycle₃OnProd ω) (g x : G) :
    theta ω (x⁻¹ * g * x) x⁻¹ x = theta ω g x x⁻¹ := by
  have h := theta_mul_theta hc g x x⁻¹ x
  rw [mul_inv_cancel, inv_mul_cancel, theta_one_mid hω, theta_one_right hω, mul_one, one_mul] at h
  exact h.symm

omit [DecidableEq G] in
/-- `γ_x(h⁻¹, h) ω(h, h⁻¹, h) = γ_x(h, h⁻¹) ω(x⁻¹ h x, x⁻¹ h⁻¹ x, x⁻¹ h x)`, for a normalised
3-cocycle `ω`. -/
theorem gamma_inv_self (hω : IsNormalized ω) (hc : IsMulCocycle₃OnProd ω) (x h : G) :
    gamma ω x h⁻¹ h * ω (h, h⁻¹, h) =
      gamma ω x h h⁻¹ * ω (x⁻¹ * h * x, x⁻¹ * h⁻¹ * x, x⁻¹ * h * x) := by
  have h' := gamma_mul_gamma hc x h h⁻¹ h
  rw [mul_inv_cancel, inv_mul_cancel, gamma_one_right hω, gamma_one_left hω, one_mul, one_mul]
    at h'
  exact h'

omit [DecidableEq G] in
/-- The identity behind the anti-multiplicativity of the antipode: for a normalised 3-cocycle
`ω`, with `c(g, x) = θ_{g⁻¹}(x, x⁻¹) γ_x(g, g⁻¹)` the inverse of the coefficient of `S e(g, x)`,
`θ_g(x, y) c(x⁻¹ g x, y) c(g, x) = c(g, xy) θ_{(xy)⁻¹ g⁻¹ xy}(y⁻¹, x⁻¹)`. -/
theorem theta_mul_antipode_coeff (hω : IsNormalized ω) (hc : IsMulCocycle₃OnProd ω) (g x y : G) :
    theta ω g x y * (theta ω (x⁻¹ * g * x)⁻¹ y y⁻¹ * gamma ω y (x⁻¹ * g * x) (x⁻¹ * g * x)⁻¹) *
        (theta ω g⁻¹ x x⁻¹ * gamma ω x g g⁻¹) =
      theta ω g⁻¹ (x * y) (x * y)⁻¹ * gamma ω (x * y) g g⁻¹ *
        theta ω ((x * y)⁻¹ * g⁻¹ * (x * y)) y⁻¹ x⁻¹ := by
  have A := theta_mul_gamma hc g g⁻¹ x y
  rw [mul_inv_cancel, theta_one_left hω, one_mul] at A
  have B := theta_mul_theta hc g⁻¹ x y (x * y)⁻¹
  rw [show y * (x * y)⁻¹ = x⁻¹ by group] at B
  have C := theta_mul_theta hc (x⁻¹ * g⁻¹ * x) y y⁻¹ x⁻¹
  rw [mul_inv_cancel, theta_one_mid hω, mul_one,
    show y⁻¹ * (x⁻¹ * g⁻¹ * x) * y = (x * y)⁻¹ * g⁻¹ * (x * y) by group,
    show y⁻¹ * x⁻¹ = (x * y)⁻¹ by group] at C
  rw [show (x⁻¹ * g * x)⁻¹ = x⁻¹ * g⁻¹ * x by group, A, C]
  apply Additive.ofMul.injective
  replace B := congrArg Additive.ofMul B
  simp only [ofMul_mul] at B ⊢
  linear_combination (norm := abel) -B

/-! ### The algebra `D^ω G` -/

/-- `e(g, 1) e(a, x) = [g = a] e(a, x)`, for a normalised `ω`. -/
theorem e_one_mul_e (hω : IsNormalized ω) (g a x : G) :
    mul ω (e ω (g, 1)) (e ω (a, x)) = if g = a then e ω (a, x) else 0 := by
  rw [mul_e]
  by_cases h : g = a
  · subst h; simp [theta_one_mid hω]
  · simp [h]

/-- `e(a, x) e(g, 1) = [x⁻¹ a x = g] e(a, x)`, for a normalised `ω`. -/
theorem e_mul_e_one (hω : IsNormalized ω) (a x g : G) :
    mul ω (e ω (a, x)) (e ω (g, 1)) = if x⁻¹ * a * x = g then e ω (a, x) else 0 := by
  rw [mul_e]
  by_cases h : x⁻¹ * a * x = g
  · subst h; simp [theta_one_right hω, mul_assoc]
  · have : ¬ a = x * g * x⁻¹ := fun h' => h (by subst h'; group)
    simp [h, this]

/-- The product of `D^ω G` is associative, for a 3-cocycle `ω`. -/
theorem mul_mul (hc : IsMulCocycle₃OnProd ω) (x y z : TwistedQuantumDouble k G ω) :
    mul ω (mul ω x y) z = mul ω x (mul ω y z) := by
  have key : (mul ω).compr₂ (mul ω) = ((LinearMap.llcomp k _ _ _) ∘ₗ mul ω).compl₂ (mul ω) := by
    refine (e ω).ext fun a => (e ω).ext fun b => (e ω).ext fun c => ?_
    obtain ⟨g, x⟩ := a
    obtain ⟨h, y⟩ := b
    obtain ⟨l, z⟩ := c
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      LinearMap.llcomp_apply, mul_e]
    by_cases hg : g = x * h * x⁻¹
    · by_cases hh : h = y * l * y⁻¹
      · have hg' : g = x * y * l * (x * y)⁻¹ := by rw [hg, hh]; group
        have hh' : x⁻¹ * g * x = h := by rw [hg]; group
        have ht := congrArg Units.val (theta_mul_theta hc g x y z)
        rw [hh'] at ht
        simp only [Units.val_mul] at ht
        simp only [if_pos hg, if_pos hh, map_smul, LinearMap.smul_apply, mul_e, if_pos hg',
          smul_smul]
        rw [mul_assoc x y z, ht, mul_comm (theta ω g x (y * z) : k)]
      · have hg' : ¬ g = x * y * l * (x * y)⁻¹ := fun h' => hh (by
          have : h = x⁻¹ * g * x := by rw [hg]; group
          rw [this, h']; group)
        simp only [if_pos hg, if_neg hh, map_smul, LinearMap.smul_apply, mul_e, if_neg hg',
          smul_zero, map_zero]
    · simp only [if_neg hg, map_zero, LinearMap.zero_apply]
      split_ifs <;> simp [mul_e, hg]
  exact congrArg (fun f => f x y z) key

variable [Fintype G]

omit [DecidableEq G] in
theorem comul_e (a : G × G) :
    comul ω (e ω a) = ∑ h : G, (gamma ω a.2 h (h⁻¹ * a.1) : k) •
      e ω (h, a.2) ⊗ₜ[k] e ω (h⁻¹ * a.1, a.2) := by
  simp only [comul, Module.Basis.constr_basis]

omit [Fintype G] in
theorem counit_e (a : G × G) : counit ω (e ω a) = if a.1 = 1 then 1 else 0 := by
  simp only [counit, Module.Basis.constr_basis]

omit [DecidableEq G] [Fintype G] in
theorem antipode_e (a : G × G) :
    antipode ω (e ω a) = (((theta ω a.1⁻¹ a.2 a.2⁻¹ * gamma ω a.2 a.1 a.1⁻¹)⁻¹ : kˣ) : k) •
      e ω (a.2⁻¹ * a.1⁻¹ * a.2, a.2⁻¹) := by
  simp only [antipode, Module.Basis.constr_basis]

/-- The unit laws `1 · x = x` and `x · 1 = x`, for a normalised `ω`. -/
theorem unit_mul (hω : IsNormalized ω) (x : TwistedQuantumDouble k G ω) :
    mul ω (unit ω) x = x := by
  have key : mul ω (unit ω) = LinearMap.id := by
    refine (e ω).ext fun a => ?_
    obtain ⟨g, x⟩ := a
    simp [unit, map_sum, LinearMap.sum_apply, e_one_mul_e hω]
  exact congrArg (fun f => f x) key

theorem mul_unit (hω : IsNormalized ω) (x : TwistedQuantumDouble k G ω) :
    mul ω x (unit ω) = x := by
  have key : (mul ω).flip (unit ω) = LinearMap.id := by
    refine (e ω).ext fun a => ?_
    obtain ⟨g, x⟩ := a
    simp [unit, map_sum, e_mul_e_one hω]
  exact congrArg (fun f => f x) key

/-! ### The counit and the coproduct -/

/-- Left counit law `(ε ⊗ id) ∘ Δ = id`, for a normalised `ω`. -/
theorem lid_counit_comul (hω : IsNormalized ω) (x : TwistedQuantumDouble k G ω) :
    TensorProduct.lid k _ ((counit ω).rTensor _ (comul ω x)) = x := by
  have key : (TensorProduct.lid k (TwistedQuantumDouble k G ω)).toLinearMap ∘ₗ
      (counit ω).rTensor _ ∘ₗ comul ω = LinearMap.id := by
    refine (e ω).ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comul_e, map_sum, map_smul,
      LinearMap.rTensor_tmul, counit_e, TensorProduct.lid_tmul, LinearMap.id_apply]
    rw [Finset.sum_eq_single 1]
    · simp [gamma_one_left hω]
    · intro h _ hh; simp [hh]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact congrArg (fun f => f x) key

/-- Right counit law `(id ⊗ ε) ∘ Δ = id`, for a normalised `ω`. -/
theorem rid_counit_comul (hω : IsNormalized ω) (x : TwistedQuantumDouble k G ω) :
    TensorProduct.rid k _ ((counit ω).lTensor _ (comul ω x)) = x := by
  have key : (TensorProduct.rid k (TwistedQuantumDouble k G ω)).toLinearMap ∘ₗ
      (counit ω).lTensor _ ∘ₗ comul ω = LinearMap.id := by
    refine (e ω).ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comul_e, map_sum, map_smul,
      LinearMap.lTensor_tmul, counit_e, TensorProduct.rid_tmul, LinearMap.id_apply]
    rw [Finset.sum_eq_single a.1]
    · simp [gamma_one_right hω]
    · intro h _ hh
      have : ¬ h⁻¹ * a.1 = 1 := fun h' => hh (by rw [inv_mul_eq_one] at h'; exact h')
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact congrArg (fun f => f x) key

/-- The coproduct of `D^ω G` is multiplicative, `Δ(xy) = Δ(x) Δ(y)`, for a 3-cocycle `ω`. -/
theorem comul_mul (hc : IsMulCocycle₃OnProd ω) (x y : TwistedQuantumDouble k G ω) :
    comul ω (mul ω x y) = mul₂ ω (comul ω x) (comul ω y) := by
  have key : (mul ω).compr₂ (comul ω) = (mul₂ ω).compl₁₂ (comul ω) (comul ω) := by
    refine (e ω).ext fun a => (e ω).ext fun b => ?_
    obtain ⟨g, x⟩ := a
    obtain ⟨h, y⟩ := b
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mul_e, comul_e, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, mul₂, TensorProduct.map₂_apply_tmul,
      TensorProduct.map_tmul]
    by_cases hg : g = x * h * x⁻¹
    · simp only [if_pos hg, map_smul, comul_e, Finset.smul_sum, smul_smul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (x⁻¹ * a * x)]
      · have h1 : a = x * (x⁻¹ * a * x) * x⁻¹ := by group
        have h2 : a⁻¹ * g = x * ((x⁻¹ * a * x)⁻¹ * h) * x⁻¹ := by rw [hg]; group
        have h3 : x⁻¹ * (a⁻¹ * g) * x = (x⁻¹ * a * x)⁻¹ * h := by rw [hg]; group
        have ht := congrArg Units.val (theta_mul_gamma hc a (a⁻¹ * g) x y)
        rw [mul_inv_cancel_left, h3] at ht
        simp only [Units.val_mul] at ht
        rw [if_pos h1, if_pos h2, TensorProduct.smul_tmul_smul, smul_smul, ht]
        congr 1
        ring
      · intro b _ hb
        have h1 : ¬ a = x * b * x⁻¹ := fun h' => hb (by rw [h']; group)
        rw [if_neg h1, TensorProduct.zero_tmul, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [if_neg hg, map_zero]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.sum_eq_zero, smul_zero]
      intro a _
      by_cases h1 : a = x * b * x⁻¹
      · have h2 : ¬ a⁻¹ * g = x * (b⁻¹ * h) * x⁻¹ := fun h' => hg (by
          have : g = a * (a⁻¹ * g) := by group
          rw [this, h', h1]; group)
        rw [if_neg h2, TensorProduct.tmul_zero, smul_zero]
      · rw [if_neg h1, TensorProduct.zero_tmul, smul_zero]
  exact congrArg (fun f => f x y) key

omit [Fintype G] in
/-- The counit is multiplicative, `ε(xy) = ε(x) ε(y)`, for a normalised `ω`. -/
theorem counit_mul (hω : IsNormalized ω) (x y : TwistedQuantumDouble k G ω) :
    counit ω (mul ω x y) = counit ω x * counit ω y := by
  have key : (mul ω).compr₂ (counit ω) = (LinearMap.mul k k).compl₁₂ (counit ω) (counit ω) := by
    refine (e ω).ext fun a => (e ω).ext fun b => ?_
    obtain ⟨g, x⟩ := a
    obtain ⟨h, y⟩ := b
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mul_e, counit_e,
      LinearMap.mul_apply']
    by_cases hg : g = x * h * x⁻¹
    · rw [if_pos hg, map_smul, counit_e]
      by_cases h1 : h = 1
      · have h2 : g = 1 := by rw [hg, h1]; group
        subst h1 h2
        simp [theta_one_left hω]
      · have h2 : ¬ g = 1 := fun h' => h1 (by
          have : h = x⁻¹ * g * x := by rw [hg]; group
          rw [this, h']; group)
        simp [h1, h2]
    · rw [if_neg hg, map_zero]
      by_cases h1 : h = 1
      · have h2 : ¬ g = 1 := fun h' => hg (by rw [h', h1]; group)
        simp [h2]
      · simp [h1]
  exact congrArg (fun f => f x y) key

/-- `ε(1) = 1`. -/
theorem counit_unit : counit ω (unit ω) = 1 := by
  simp [unit, counit_e]

/-! ### The associator -/

/-- `φ (e(a, x) ⊗ e(b, y) ⊗ e(c, z)) = ω(a, b, c)⁻¹ e(a, x) ⊗ e(b, y) ⊗ e(c, z)`. -/
theorem associator_mul_e (hω : IsNormalized ω) (a x b y c z : G) :
    mul₃ ω (associator ω) (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) =
      (((ω (a, b, c))⁻¹ : kˣ) : k) • (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) := by
  simp only [associator, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, mul₃, mul₂,
    TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, e_one_mul_e hω]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro l' _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro h' _ hh; simp [hh]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro g' _ hg; simp [hg]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `(e(a, x) ⊗ e(b, y) ⊗ e(c, z)) φ` is `e(a, x) ⊗ e(b, y) ⊗ e(c, z)` times
`ω(x⁻¹ a x, y⁻¹ b y, z⁻¹ c z)⁻¹`. -/
theorem e_mul_associator (hω : IsNormalized ω) (a x b y c z : G) :
    mul₃ ω (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) (associator ω) =
      (((ω (x⁻¹ * a * x, y⁻¹ * b * y, z⁻¹ * c * z))⁻¹ : kˣ) : k) •
        (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) := by
  simp only [associator, map_sum, map_smul, mul₃, mul₂,
    TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, e_mul_e_one hω]
  rw [Finset.sum_eq_single (x⁻¹ * a * x)]
  · rw [Finset.sum_eq_single (y⁻¹ * b * y)]
    · rw [Finset.sum_eq_single (z⁻¹ * c * z)]
      · simp
      · intro l' _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro h' _ hh; simp [Ne.symm hh]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro g' _ hg; simp [Ne.symm hg]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (ω) in
/-- `∑ ω(g, h, l) e(g, 1) ⊗ (e(h, 1) ⊗ e(l, 1))`. -/
noncomputable def associatorInv :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) :=
  ∑ g : G, ∑ h : G, ∑ l : G,
    (ω (g, h, l) : k) • (e ω (g, 1) ⊗ₜ[k] (e ω (h, 1) ⊗ₜ[k] e ω (l, 1)))

omit [DecidableEq G] in
/-- `1 ⊗ 1 ⊗ 1` as a sum of basis tensors. -/
theorem unit_tmul_unit_tmul_unit :
    unit ω ⊗ₜ[k] (unit ω ⊗ₜ[k] unit ω) =
      ∑ g : G, ∑ h : G, ∑ l : G, e ω (g, 1) ⊗ₜ[k] (e ω (h, 1) ⊗ₜ[k] e ω (l, 1)) := by
  simp only [unit]
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [TensorProduct.tmul_sum, TensorProduct.tmul_sum]

/-- The associator is invertible: `φ · ∑ ω(g, h, l) e(g, 1) ⊗ e(h, 1) ⊗ e(l, 1) = 1 ⊗ 1 ⊗ 1`,
for a normalised `ω`. -/
theorem associator_mul_associatorInv (hω : IsNormalized ω) :
    mul₃ ω (associator ω) (associatorInv ω) = unit ω ⊗ₜ[k] (unit ω ⊗ₜ[k] unit ω) := by
  rw [unit_tmul_unit_tmul_unit]
  simp only [associatorInv, map_sum, map_smul, associator_mul_e hω, smul_smul,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- The inverse is two-sided: `(∑ ω(g, h, l) e(g, 1) ⊗ e(h, 1) ⊗ e(l, 1)) · φ = 1 ⊗ 1 ⊗ 1`, for
a normalised `ω`. -/
theorem associatorInv_mul_associator (hω : IsNormalized ω) :
    mul₃ ω (associatorInv ω) (associator ω) = unit ω ⊗ₜ[k] (unit ω ⊗ₜ[k] unit ω) := by
  rw [unit_tmul_unit_tmul_unit]
  simp only [associatorInv, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    e_mul_associator hω, inv_one, one_mul, mul_one, smul_smul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_smul]

/-- `(id ⊗ ε ⊗ id)(φ) = 1 ⊗ 1`, for a normalised `ω`. -/
theorem counit_associator (hω : IsNormalized ω) :
    (LinearMap.lTensor _ ((TensorProduct.lid k (TwistedQuantumDouble k G ω)).toLinearMap ∘ₗ
      (counit ω).rTensor _)) (associator ω) = unit ω ⊗ₜ[k] unit ω := by
  simp only [associator, unit, map_sum, map_smul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, counit_e, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single 1]
  · simp [(hω _ _).2.1]
  · intro h _ hh; simp [hh]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Quasi-coassociativity, `(id ⊗ Δ)(Δ x) · φ = φ · (Δ ⊗ id)(Δ x)`, for a normalised 3-cocycle
`ω`. -/
theorem comul_quasi_coassoc (hω : IsNormalized ω) (hc : IsMulCocycle₃OnProd ω)
    (x : TwistedQuantumDouble k G ω) :
    mul₃ ω ((comul ω).lTensor _ (comul ω x)) (associator ω) =
      mul₃ ω (associator ω)
        (TensorProduct.assoc k _ _ _ ((comul ω).rTensor _ (comul ω x))) := by
  have key : (mul₃ ω).flip (associator ω) ∘ₗ (comul ω).lTensor _ ∘ₗ comul ω =
      mul₃ ω (associator ω) ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
        (comul ω).rTensor _ ∘ₗ comul ω := by
    refine (e ω).ext fun a => ?_
    obtain ⟨g, x⟩ := a
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_coe, comul_e, map_sum,
      map_smul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.tmul_sum,
      TensorProduct.sum_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      TensorProduct.assoc_tmul, e_mul_associator hω, associator_mul_e hω, smul_smul]
    simp only [Finset.smul_sum, smul_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    conv_rhs => rw [← Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e1 : (h * m)⁻¹ * g = m⁻¹ * (h⁻¹ * g) := by group
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, e1]
    have hs := gamma_mul_gamma hc x h m (m⁻¹ * (h⁻¹ * g))
    rw [show m * (m⁻¹ * (h⁻¹ * g)) = h⁻¹ * g by group] at hs
    have U : gamma ω x h (h⁻¹ * g) * (gamma ω x m (m⁻¹ * (h⁻¹ * g)) *
          (ω (x⁻¹ * h * x, x⁻¹ * m * x, x⁻¹ * (m⁻¹ * (h⁻¹ * g)) * x))⁻¹) =
        gamma ω x (h * m) (m⁻¹ * (h⁻¹ * g)) * (gamma ω x h m *
          (ω (h, m, m⁻¹ * (h⁻¹ * g)))⁻¹) := by
      apply Additive.ofMul.injective
      replace hs := congrArg Additive.ofMul hs
      simp only [ofMul_mul, ofMul_inv] at hs ⊢
      linear_combination (norm := abel) hs
    have U' := congrArg Units.val U
    simp only [Units.val_mul] at U'
    rw [U']
  exact congrArg (fun f => f x) key

/-! ### The element `R` -/

/-- `(ε ⊗ id)(R) = 1`. -/
theorem lid_counit_rMatrix :
    TensorProduct.lid k _ ((counit ω).rTensor _ (rMatrix ω)) = unit ω := by
  simp only [rMatrix, unit, map_sum, LinearMap.rTensor_tmul, counit_e, TensorProduct.lid_tmul]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro g _ hg; simp [hg]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `(id ⊗ ε)(R) = 1`. -/
theorem rid_counit_rMatrix :
    TensorProduct.rid k _ ((counit ω).lTensor _ (rMatrix ω)) = unit ω := by
  simp only [rMatrix, unit, map_sum, LinearMap.lTensor_tmul, counit_e, TensorProduct.rid_tmul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single 1]
  · simp
  · intro h _ hh; simp [hh]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The element `R` intertwines the coproduct and its opposite, `R Δ(x) = Δ^op(x) R`, for a
normalised `ω`. -/
theorem rMatrix_mul_comul (hω : IsNormalized ω) (x : TwistedQuantumDouble k G ω) :
    mul₂ ω (rMatrix ω) (comul ω x) =
      mul₂ ω (TensorProduct.comm k _ _ (comul ω x)) (rMatrix ω) := by
  have key : mul₂ ω (rMatrix ω) ∘ₗ comul ω =
      (mul₂ ω).flip (rMatrix ω) ∘ₗ (TensorProduct.comm k _ _).toLinearMap ∘ₗ comul ω := by
    refine (e ω).ext fun a => ?_
    obtain ⟨g, x⟩ := a
    simp only [LinearMap.comp_apply, comul_e, rMatrix, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.flip_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      mul₂, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, e_one_mul_e hω,
      e_mul_e_one hω, mul_e]
    have L : ∀ h : G, (∑ a : G, ∑ d : G, (if a = h then e ω (h, x) else 0) ⊗ₜ[k]
        (if d = a * (h⁻¹ * g) * a⁻¹ then (theta ω d a x : k) • e ω (d, a * x) else 0)) =
        e ω (h, x) ⊗ₜ[k] ((theta ω (h * (h⁻¹ * g) * h⁻¹) h x : k) •
          e ω (h * (h⁻¹ * g) * h⁻¹, h * x)) := by
      intro h
      rw [Finset.sum_eq_single h]
      · rw [Finset.sum_eq_single (h * (h⁻¹ * g) * h⁻¹)]
        · rw [if_pos rfl, if_pos rfl]
        · intro d _ hd; rw [if_neg hd, TensorProduct.tmul_zero]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro a _ ha
        exact Finset.sum_eq_zero fun d _ => by rw [if_neg ha, TensorProduct.zero_tmul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have R : ∀ h : G, (∑ a : G, ∑ d : G,
        (if x⁻¹ * (h⁻¹ * g) * x = a then e ω (h⁻¹ * g, x) else 0) ⊗ₜ[k]
        (if h = x * d * x⁻¹ then (theta ω h x a : k) • e ω (h, x * a) else 0)) =
        e ω (h⁻¹ * g, x) ⊗ₜ[k] ((theta ω h x (x⁻¹ * (h⁻¹ * g) * x) : k) •
          e ω (h, x * (x⁻¹ * (h⁻¹ * g) * x))) := by
      intro h
      rw [Finset.sum_eq_single (x⁻¹ * (h⁻¹ * g) * x)]
      · rw [Finset.sum_eq_single (x⁻¹ * h * x)]
        · rw [if_pos rfl, if_pos (by group)]
        · intro d _ hd
          have : ¬ h = x * d * x⁻¹ := fun h' => hd (by rw [h']; group)
          rw [if_neg this, TensorProduct.tmul_zero]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro a _ ha
        exact Finset.sum_eq_zero fun d _ => by rw [if_neg (Ne.symm ha), TensorProduct.zero_tmul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    simp only [L, R]
    let φ : G ≃ G := ⟨fun p => g * p⁻¹, fun h => h⁻¹ * g, fun p => by group, fun h => by group⟩
    conv_rhs => rw [← Fintype.sum_equiv φ _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : φ p = g * p⁻¹ := rfl
    have h2 : (g * p⁻¹)⁻¹ * g = p := by group
    have h3 : p * (p⁻¹ * g) * p⁻¹ = g * p⁻¹ := by group
    have h4 : x * (x⁻¹ * p * x) = p * x := by group
    have hc := congrArg Units.val (gamma_mul_theta (ω := ω) p g x)
    simp only [Units.val_mul] at hc
    rw [h1, h2, h3, h4, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_smul, smul_smul, hc]
  exact congrArg (fun f => f x) key

/-! ### The antipode and the element `β` -/

omit [Fintype G] in
/-- `ε ∘ S = ε`, for a normalised `ω`. -/
theorem counit_antipode (hω : IsNormalized ω) (x : TwistedQuantumDouble k G ω) :
    counit ω (antipode ω x) = counit ω x := by
  have key : counit ω ∘ₗ antipode ω = counit ω := by
    refine (e ω).ext fun a => ?_
    simp only [LinearMap.comp_apply, antipode_e, map_smul, counit_e]
    by_cases ha : a.1 = 1
    · simp [ha, theta_one_left hω, gamma_one_left hω]
    · have : ¬ a.2⁻¹ * a.1⁻¹ * a.2 = 1 := fun h => ha (by
        have h2 : a.1⁻¹ = a.2 * 1 * a.2⁻¹ := by rw [← h]; group
        simpa using h2)
      simp [ha, this]
  exact congrArg (fun f => f x) key

/-- `ε(β) = 1`, for a normalised `ω`. -/
theorem counit_beta (hω : IsNormalized ω) : counit ω (beta ω) = 1 := by
  simp only [beta, map_sum, map_smul, counit_e]
  rw [Finset.sum_eq_single 1]
  · simp [(hω _ _).1]
  · intro g _ hg; simp [hg]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [DecidableEq G] [Fintype G] in
/-- `S e(h, 1) = e(h⁻¹, 1)`, for a normalised `ω`. -/
theorem antipode_e_one (hω : IsNormalized ω) (h : G) :
    antipode ω (e ω (h, 1)) = e ω (h⁻¹, 1) := by
  rw [antipode_e]; simp [theta_one_mid hω, gamma_one_base hω]

omit [DecidableEq G] in
/-- The antipode preserves the unit: `S(1) = 1`, for a normalised `ω`. -/
theorem antipode_unit (hω : IsNormalized ω) : antipode ω (unit ω) = unit ω := by
  simp only [unit, map_sum, antipode_e_one hω]
  exact Equiv.sum_comp (Equiv.inv G) fun g => e ω (g, 1)

/-- `β e(m, y) = ω(m, m⁻¹, m) e(m, y)`, for a normalised `ω`. -/
theorem beta_mul_e (hω : IsNormalized ω) (m y : G) :
    mul ω (beta ω) (e ω (m, y)) = (ω (m, m⁻¹, m) : k) • e ω (m, y) := by
  simp only [beta, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, e_one_mul_e hω]
  rw [Finset.sum_eq_single m]
  · simp
  · intro g _ hg; simp [hg]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (ω) in
/-- `∑ ω(g, g⁻¹, g)⁻¹ e(g, 1)`. -/
noncomputable def betaInv : TwistedQuantumDouble k G ω :=
  ∑ g : G, (((ω (g, g⁻¹, g))⁻¹ : kˣ) : k) • e ω (g, 1)

/-- The element `β` is invertible: `β · ∑ ω(g, g⁻¹, g)⁻¹ e(g, 1) = 1`, for a normalised `ω`. -/
theorem beta_mul_betaInv (hω : IsNormalized ω) : mul ω (beta ω) (betaInv ω) = unit ω := by
  simp only [betaInv, unit, map_sum, map_smul, beta_mul_e hω, smul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]

/-- `(∑ ω(g, g⁻¹, g)⁻¹ e(g, 1)) · β = 1`, for a normalised `ω`. -/
theorem betaInv_mul_beta (hω : IsNormalized ω) : mul ω (betaInv ω) (beta ω) = unit ω := by
  simp only [betaInv, beta, unit, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    e_one_mul_e hω, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- The antipode axiom `∑ S(x₁) α x₂ = ε(x) α` of a quasi-Hopf algebra, with `α = 1`, for a
normalised 3-cocycle `ω` (where `Δ x = ∑ x₁ ⊗ x₂`). -/
theorem antipode_mul_comul (hω : IsNormalized ω) (hc : IsMulCocycle₃OnProd ω)
    (x : TwistedQuantumDouble k G ω) :
    TensorProduct.lift (mul ω) ((antipode ω).rTensor _ (comul ω x)) = counit ω x • unit ω := by
  have key : TensorProduct.lift (mul ω) ∘ₗ (antipode ω).rTensor _ ∘ₗ comul ω =
      (counit ω).smulRight (unit ω) := by
    refine (e ω).ext fun a => ?_
    obtain ⟨g, x⟩ := a
    simp only [LinearMap.comp_apply, comul_e, map_sum, map_smul, LinearMap.rTensor_tmul,
      TensorProduct.lift.tmul, antipode_e, LinearMap.smul_apply, mul_e, LinearMap.smulRight_apply,
      counit_e, inv_inv]
    by_cases hg : g = 1
    · subst hg
      simp only [if_true, one_smul, unit]
      let φ : G ≃ G := ⟨fun h => x⁻¹ * h⁻¹ * x, fun m => x * m⁻¹ * x⁻¹, fun h => by group,
        fun m => by group⟩
      rw [← Fintype.sum_equiv φ (fun h => e ω (x⁻¹ * h⁻¹ * x, 1)) (fun m => e ω (m, 1))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h _ => ?_
      have h1 : x⁻¹ * h⁻¹ * x = x⁻¹ * (h⁻¹ * 1) * x := by group
      have h2 := congrArg Units.val (theta_inv_self hω hc h⁻¹ x)
      have h3 : gamma ω x h (h⁻¹ * 1) * (theta ω h⁻¹ x x⁻¹ * gamma ω x h h⁻¹)⁻¹ *
          theta ω h⁻¹ x x⁻¹ = 1 := by
        rw [mul_one, mul_right_comm, mul_comm (gamma ω x h h⁻¹), mul_inv_cancel]
      rw [if_pos h1, smul_smul, smul_smul, h2, inv_mul_cancel, ← Units.val_mul, ← Units.val_mul,
        h3, Units.val_one, one_smul]
    · rw [if_neg hg, zero_smul]
      refine Finset.sum_eq_zero fun h _ => ?_
      have h1 : ¬ x⁻¹ * h⁻¹ * x = x⁻¹ * (h⁻¹ * g) * x := fun h' => hg (by
        have h2 : h⁻¹ = h⁻¹ * g := by
          have := congrArg (fun t => x * t * x⁻¹) h'
          simpa [mul_assoc] using this
        simpa using h2)
      rw [if_neg h1, smul_zero, smul_zero]
  exact congrArg (fun f => f x) key

/-- The antipode axiom `∑ x₁ β S(x₂) = ε(x) β` of a quasi-Hopf algebra, for a normalised
3-cocycle `ω` (where `Δ x = ∑ x₁ ⊗ x₂`). -/
theorem comul_beta_antipode (hω : IsNormalized ω) (hc : IsMulCocycle₃OnProd ω)
    (x : TwistedQuantumDouble k G ω) :
    TensorProduct.lift ((mul ω).compl₂ ((mul ω (beta ω)).comp (antipode ω))) (comul ω x) =
      counit ω x • beta ω := by
  have key : TensorProduct.lift ((mul ω).compl₂ ((mul ω (beta ω)).comp (antipode ω))) ∘ₗ
      comul ω = (counit ω).smulRight (beta ω) := by
    refine (e ω).ext fun a => ?_
    obtain ⟨g, x⟩ := a
    simp only [LinearMap.comp_apply, comul_e, map_sum, map_smul, TensorProduct.lift.tmul,
      LinearMap.compl₂_apply, antipode_e, beta_mul_e hω, mul_e, LinearMap.smulRight_apply,
      counit_e]
    by_cases hg : g = 1
    · subst hg
      simp only [if_true, one_smul, beta, mul_one, inv_inv]
      refine Finset.sum_congr rfl fun h _ => ?_
      have h1 : h = x * (x⁻¹ * h * x) * x⁻¹ := by group
      have hm : (x⁻¹ * h * x)⁻¹ = x⁻¹ * h⁻¹ * x := by group
      have U : gamma ω x h h⁻¹ * (theta ω h x x⁻¹ * gamma ω x h⁻¹ h)⁻¹ *
          ω (x⁻¹ * h * x, x⁻¹ * h⁻¹ * x, x⁻¹ * h * x) * theta ω h x x⁻¹ = ω (h, h⁻¹, h) := by
        have h2 := gamma_inv_self hω hc x h
        apply Additive.ofMul.injective
        replace h2 := congrArg Additive.ofMul h2
        simp only [ofMul_mul, ofMul_inv] at h2 ⊢
        linear_combination (norm := abel) -h2
      have U' := congrArg Units.val U
      simp only [Units.val_mul] at U'
      rw [if_pos h1, hm]
      simp only [smul_smul]
      rw [mul_inv_cancel, ← U']
      congr 1
      ring
    · rw [if_neg hg, zero_smul]
      refine Finset.sum_eq_zero fun h _ => ?_
      have h1 : ¬ h = x * (x⁻¹ * (h⁻¹ * g)⁻¹ * x) * x⁻¹ := fun h' => hg (by
        have h2 : x * (x⁻¹ * (h⁻¹ * g)⁻¹ * x) * x⁻¹ = (h⁻¹ * g)⁻¹ := by group
        rw [h2] at h'
        have h3 : h * (h⁻¹ * g) = 1 := eq_inv_iff_mul_eq_one.mp h'
        rwa [mul_inv_cancel_left] at h3)
      rw [if_neg h1]
      simp
  exact congrArg (fun f => f x) key

/-- The antipode axiom `∑ Φ¹ β S(Φ²) α Φ³ = 1` of a quasi-Hopf algebra, with `α = 1`, for a
normalised `ω`: it ties the associator `φ = ∑ Φ¹ ⊗ Φ² ⊗ Φ³`, the element `β` and the antipode
`S`. -/
theorem associator_beta_antipode (hω : IsNormalized ω) :
    TensorProduct.lift ((mul ω).compl₂ (TensorProduct.lift
      ((mul ω).comp ((mul ω (beta ω)).comp (antipode ω))))) (associator ω) = unit ω := by
  simp only [associator, map_sum, map_smul, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
    LinearMap.comp_apply, antipode_e_one hω, beta_mul_e hω, LinearMap.smul_apply,
    e_one_mul_e hω, unit]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g⁻¹]
  · rw [Finset.sum_eq_single g]
    · simp [e_one_mul_e hω, ← mul_smul, ← Units.val_mul]
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro h _ hh
    have hg : g ≠ h⁻¹ := fun h' => hh (by rw [h', inv_inv])
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : h⁻¹ = l
    · subst hl; simp [e_one_mul_e hω, hg]
    · simp [hl]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The antipode axiom `∑ S(Φ̄¹) α Φ̄² β S(Φ̄³) = 1` of a quasi-Hopf algebra, with `α = 1`, for a
normalised 3-cocycle `ω`: it ties the inverse `φ⁻¹ = ∑ Φ̄¹ ⊗ Φ̄² ⊗ Φ̄³` of the associator, the
element `β` and the antipode `S`. -/
theorem associatorInv_beta_antipode (hω : IsNormalized ω) (hc : IsMulCocycle₃OnProd ω) :
    TensorProduct.lift (((mul ω).comp (antipode ω)).compl₂ (TensorProduct.lift
      ((mul ω).compl₂ ((mul ω (beta ω)).comp (antipode ω))))) (associatorInv ω) = unit ω := by
  have key : ∀ g h l : G, mul ω (e ω (g⁻¹, 1)) (mul ω (e ω (h, 1)) (e ω (l⁻¹, 1))) =
      if l = h⁻¹ then (if g = l then e ω (l⁻¹, 1) else 0) else 0 := by
    intro g h l
    rw [e_one_mul_e hω]
    by_cases h1 : h = l⁻¹
    · have h1' : l = h⁻¹ := by rw [h1, inv_inv]
      rw [if_pos h1, if_pos h1', e_one_mul_e hω]
      simp only [inv_inj]
    · have h1' : ¬ l = h⁻¹ := fun h' => h1 (by rw [h', inv_inv])
      rw [if_neg h1, if_neg h1', map_zero]
  simp only [associatorInv, map_sum, map_smul, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
    LinearMap.comp_apply, antipode_e_one hω, beta_mul_e hω, key, inv_inv, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul, ← Units.val_mul,
    mul_comm (ω (_⁻¹, _, _⁻¹)), cocycle_inv_self hω hc, Units.val_one, one_smul, unit]

omit [Fintype G] in
/-- The antipode is anti-multiplicative: `S(x y) = S(y) S(x)`, for a normalised 3-cocycle
`ω`. -/
theorem antipode_mul (hω : IsNormalized ω) (hc : IsMulCocycle₃OnProd ω)
    (x y : TwistedQuantumDouble k G ω) :
    antipode ω (mul ω x y) = mul ω (antipode ω y) (antipode ω x) := by
  have key : (mul ω).compr₂ (antipode ω) =
      ((mul ω).flip ∘ₗ antipode ω).compl₂ (antipode ω) := by
    refine (e ω).ext fun a => (e ω).ext fun b => ?_
    obtain ⟨g, x⟩ := a
    obtain ⟨h, y⟩ := b
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, mul_e, antipode_e, map_smul, LinearMap.smul_apply]
    by_cases hg : g = x * h * x⁻¹
    · have hh : h = x⁻¹ * g * x := by rw [hg]; group
      subst hh
      have h1 : y⁻¹ * (x⁻¹ * g * x)⁻¹ * y = y⁻¹ * (x⁻¹ * g⁻¹ * x) * y⁻¹⁻¹ := by group
      have h2 : y⁻¹ * (x⁻¹ * g * x)⁻¹ * y = (x * y)⁻¹ * g⁻¹ * (x * y) := by group
      have h3 : y⁻¹ * x⁻¹ = (x * y)⁻¹ := by group
      have K := theta_mul_antipode_coeff hω hc g x y
      rw [if_pos hg, if_pos h1, map_smul, antipode_e, smul_smul, smul_smul, smul_smul, h2, h3,
        ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
      congr 2
      apply Additive.ofMul.injective
      replace K := congrArg Additive.ofMul K
      simp only [ofMul_mul, ofMul_inv] at K ⊢
      linear_combination (norm := abel) K
    · have h1 : ¬ y⁻¹ * h⁻¹ * y = y⁻¹ * (x⁻¹ * g⁻¹ * x) * y⁻¹⁻¹ := fun h' => hg (by
        have h2 : h⁻¹ = x⁻¹ * g⁻¹ * x := by
          have := congrArg (fun t => y * t * y⁻¹) h'
          simpa [mul_assoc] using this
        have h3 : h = x⁻¹ * g * x := by rw [← inv_inv h, h2]; group
        rw [h3]; group)
      rw [if_neg hg, if_neg h1, map_zero, smul_zero, smul_zero]
  exact congrArg (fun f => f x y) key

omit [DecidableEq G] [Fintype G] in
/-- `S(S(e(g, x)))` is `e(g, x)` times a unit: the square of the antipode is diagonal in the
basis. -/
theorem antipode_antipode_e (g x : G) :
    antipode ω (antipode ω (e ω (g, x))) =
      (((theta ω g⁻¹ x x⁻¹ * gamma ω x g g⁻¹)⁻¹ *
        (theta ω (x⁻¹ * g * x) x⁻¹ x * gamma ω x⁻¹ (x⁻¹ * g⁻¹ * x) (x⁻¹ * g * x))⁻¹ : kˣ) : k) •
        e ω (g, x) := by
  have h1 : (x⁻¹ * g⁻¹ * x)⁻¹ = x⁻¹ * g * x := by group
  have h2 : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
  rw [antipode_e, map_smul, antipode_e]
  simp only [h1, h2, inv_inv, smul_smul, Units.val_mul]

omit [DecidableEq G] [Fintype G] in
/-- The antipode is bijective, for every `ω`. -/
theorem antipode_bijective : Function.Bijective (antipode ω) := by
  have h : Function.Bijective (antipode ω ∘ antipode ω) := by
    have hS : antipode ω ∘ₗ antipode ω = ((e ω).equiv ((e ω).unitsSMul fun a : G × G =>
        (theta ω a.1⁻¹ a.2 a.2⁻¹ * gamma ω a.2 a.1 a.1⁻¹)⁻¹ *
          (theta ω (a.2⁻¹ * a.1 * a.2) a.2⁻¹ a.2 *
            gamma ω a.2⁻¹ (a.2⁻¹ * a.1⁻¹ * a.2) (a.2⁻¹ * a.1 * a.2))⁻¹)
        (Equiv.refl _)).toLinearMap :=
      (e ω).ext fun a => by
        rw [LinearMap.comp_apply, antipode_antipode_e]
        simp [Module.Basis.unitsSMul_apply, Units.smul_def]
    have hS' : antipode ω ∘ antipode ω = ⇑(antipode ω ∘ₗ antipode ω) := rfl
    rw [hS', hS]
    exact LinearEquiv.bijective _
  exact ⟨Function.Injective.of_comp h.1, Function.Surjective.of_comp h.2⟩

end General

/-! ### The hexagon identities and the inverse of `R` -/

section Hexagon

variable {k : Type*} {G : Type*} [CommRing k] [Group G] [DecidableEq G] [Fintype G]
  {ω : G × G × G → kˣ}

omit [Fintype G] in
/-- The product of `D^ω G ⊗ D^ω G` on pure tensors. -/
theorem mul₂_tmul (x y x' y' : TwistedQuantumDouble k G ω) :
    mul₂ ω (x ⊗ₜ[k] y) (x' ⊗ₜ[k] y') = mul ω x x' ⊗ₜ[k] mul ω y y' := by
  simp only [mul₂, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul]

omit [Fintype G] in
/-- The product of `D^ω G ⊗ (D^ω G ⊗ D^ω G)` on pure tensors. -/
theorem mul₃_tmul (x y z x' y' z' : TwistedQuantumDouble k G ω) :
    mul₃ ω (x ⊗ₜ[k] (y ⊗ₜ[k] z)) (x' ⊗ₜ[k] (y' ⊗ₜ[k] z')) =
      mul ω x x' ⊗ₜ[k] (mul ω y y' ⊗ₜ[k] mul ω z z') := by
  simp only [mul₃, mul₂, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul]

variable (ω)

/-- `R₁₂ = ∑ e(g, 1) ⊗ e(h, g) ⊗ 1`: the element `R` in the first two factors of the cube. -/
noncomputable def rMatrix₁₂ :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) :=
  TensorProduct.assoc k _ _ _ (rMatrix ω ⊗ₜ[k] unit ω)

/-- `R₁₃ = ∑ e(g, 1) ⊗ 1 ⊗ e(h, g)`: the element `R` in the first and third factors. -/
noncomputable def rMatrix₁₃ :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) :=
  TensorProduct.leftComm k _ _ _ (unit ω ⊗ₜ[k] rMatrix ω)

/-- `R₂₃ = ∑ 1 ⊗ e(g, 1) ⊗ e(h, g)`: the element `R` in the last two factors. -/
noncomputable def rMatrix₂₃ :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) :=
  unit ω ⊗ₜ[k] rMatrix ω

/-- `φ₃₁₂ = ∑ ω(g, h, l)⁻¹ e(h, 1) ⊗ e(l, 1) ⊗ e(g, 1)`: the associator with its first factor in
the third place, its second in the first and its third in the second. -/
noncomputable def associator₃₁₂ :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) :=
  TensorProduct.assoc k _ _ _ (TensorProduct.comm k _ _ (associator ω))

/-- `φ₂₁₃ = ∑ ω(g, h, l)⁻¹ e(h, 1) ⊗ e(g, 1) ⊗ e(l, 1)`: the associator with its first two
factors exchanged. -/
noncomputable def associator₂₁₃ :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) :=
  TensorProduct.leftComm k _ _ _ (associator ω)

/-- `φ₁₃₂⁻¹ = ∑ ω(g, h, l) e(g, 1) ⊗ e(l, 1) ⊗ e(h, 1)`: the inverse of the associator with its
last two factors exchanged. -/
noncomputable def associatorInv₁₃₂ :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) :=
  (TensorProduct.comm k _ _).toLinearMap.lTensor _ (associatorInv ω)

/-- `φ₂₃₁⁻¹ = ∑ ω(g, h, l) e(l, 1) ⊗ e(g, 1) ⊗ e(h, 1)`: the inverse of the associator with its
first factor in the second place, its second in the third and its third in the first. -/
noncomputable def associatorInv₂₃₁ :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) :=
  TensorProduct.comm k _ _ ((TensorProduct.assoc k _ _ _).symm (associatorInv ω))

/-- `∑ θ_{g h g⁻¹}(g, g⁻¹)⁻¹ e(g, 1) ⊗ e(h, g⁻¹)`, the inverse of `R`. -/
noncomputable def rMatrixInv :
    TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω :=
  ∑ g : G, ∑ h : G, (((theta ω (g * h * g⁻¹) g g⁻¹)⁻¹ : kˣ) : k) •
    e ω (g, 1) ⊗ₜ[k] e ω (h, g⁻¹)

variable {ω}

/-- `R (e(a, 1) ⊗ e(b, y)) = θ_{a b a⁻¹}(a, y) e(a, 1) ⊗ e(a b a⁻¹, a y)`, for a normalised `ω`:
left multiplication by `R` conjugates the second factor by the `(kG)*`-label of the first. -/
theorem rMatrix_mul_e (hω : IsNormalized ω) (a b y : G) :
    mul₂ ω (rMatrix ω) (e ω (a, 1) ⊗ₜ[k] e ω (b, y)) =
      (theta ω (a * b * a⁻¹) a y : k) • (e ω (a, 1) ⊗ₜ[k] e ω (a * b * a⁻¹, a * y)) := by
  simp only [rMatrix, map_sum, LinearMap.sum_apply, mul₂_tmul, e_one_mul_e hω, mul_e,
    TensorProduct.ite_tmul, TensorProduct.tmul_ite, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, TensorProduct.tmul_smul]

/-- `R₁₃ (e(a, 1) ⊗ e(b, y) ⊗ e(c, z)) = θ_{a c a⁻¹}(a, z) e(a, 1) ⊗ e(b, y) ⊗ e(a c a⁻¹, a z)`. -/
theorem rMatrix₁₃_mul_e (hω : IsNormalized ω) (a b y c z : G) :
    mul₃ ω (rMatrix₁₃ ω) (e ω (a, 1) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) =
      (theta ω (a * c * a⁻¹) a z : k) •
        (e ω (a, 1) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (a * c * a⁻¹, a * z))) := by
  simp only [rMatrix₁₃, unit, rMatrix, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    TensorProduct.leftComm_tmul, LinearMap.sum_apply, mul₃_tmul, e_one_mul_e hω, mul_e,
    TensorProduct.ite_tmul, TensorProduct.tmul_ite, smul_ite, smul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    TensorProduct.tmul_smul]

/-- `φ₃₁₂ (e(a, x) ⊗ e(b, y) ⊗ e(c, z)) = ω(c, a, b)⁻¹ e(a, x) ⊗ e(b, y) ⊗ e(c, z)`. -/
theorem associator₃₁₂_mul_e (hω : IsNormalized ω) (a x b y c z : G) :
    mul₃ ω (associator₃₁₂ ω) (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) =
      (((ω (c, a, b))⁻¹ : kˣ) : k) • (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) := by
  simp only [associator₃₁₂, associator, map_sum, map_smul, TensorProduct.comm_tmul,
    TensorProduct.assoc_tmul, LinearMap.sum_apply, LinearMap.smul_apply, mul₃_tmul,
    e_one_mul_e hω, TensorProduct.ite_tmul, TensorProduct.tmul_ite, smul_ite, smul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- `φ₂₁₃ (e(a, x) ⊗ e(b, y) ⊗ e(c, z)) = ω(b, a, c)⁻¹ e(a, x) ⊗ e(b, y) ⊗ e(c, z)`. -/
theorem associator₂₁₃_mul_e (hω : IsNormalized ω) (a x b y c z : G) :
    mul₃ ω (associator₂₁₃ ω) (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) =
      (((ω (b, a, c))⁻¹ : kˣ) : k) • (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) := by
  simp only [associator₂₁₃, associator, map_sum, map_smul, TensorProduct.leftComm_tmul,
    LinearMap.sum_apply, LinearMap.smul_apply, mul₃_tmul, e_one_mul_e hω,
    TensorProduct.ite_tmul, TensorProduct.tmul_ite, smul_ite, smul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- `φ₁₃₂⁻¹ (e(a, x) ⊗ e(b, y) ⊗ e(c, z)) = ω(a, c, b) e(a, x) ⊗ e(b, y) ⊗ e(c, z)`. -/
theorem associatorInv₁₃₂_mul_e (hω : IsNormalized ω) (a x b y c z : G) :
    mul₃ ω (associatorInv₁₃₂ ω) (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) =
      (ω (a, c, b) : k) • (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) := by
  simp only [associatorInv₁₃₂, associatorInv, map_sum, map_smul, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.sum_apply, LinearMap.smul_apply,
    mul₃_tmul, e_one_mul_e hω, TensorProduct.ite_tmul, TensorProduct.tmul_ite, smul_ite,
    smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- `φ₂₃₁⁻¹ (e(a, x) ⊗ e(b, y) ⊗ e(c, z)) = ω(b, c, a) e(a, x) ⊗ e(b, y) ⊗ e(c, z)`. -/
theorem associatorInv₂₃₁_mul_e (hω : IsNormalized ω) (a x b y c z : G) :
    mul₃ ω (associatorInv₂₃₁ ω) (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) =
      (ω (b, c, a) : k) • (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) := by
  simp only [associatorInv₂₃₁, associatorInv, map_sum, map_smul, TensorProduct.assoc_symm_tmul,
    TensorProduct.comm_tmul, LinearMap.sum_apply, LinearMap.smul_apply, mul₃_tmul,
    e_one_mul_e hω, TensorProduct.ite_tmul, TensorProduct.tmul_ite, smul_ite, smul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- `(e(a, x) ⊗ e(b, y) ⊗ e(c, z)) φ⁻¹` is `e(a, x) ⊗ e(b, y) ⊗ e(c, z)` times
`ω(x⁻¹ a x, y⁻¹ b y, z⁻¹ c z)`. -/
theorem e_mul_associatorInv (hω : IsNormalized ω) (a x b y c z : G) :
    mul₃ ω (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) (associatorInv ω) =
      (ω (x⁻¹ * a * x, y⁻¹ * b * y, z⁻¹ * c * z) : k) •
        (e ω (a, x) ⊗ₜ[k] (e ω (b, y) ⊗ₜ[k] e ω (c, z))) := by
  simp only [associatorInv, map_sum, map_smul, mul₃_tmul, e_mul_e_one hω,
    TensorProduct.ite_tmul, TensorProduct.tmul_ite, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [Group G] [DecidableEq G] in
/-- Moving the innermost of three sums over `G` to the front. -/
theorem sum_rotate {M : Type*} [AddCommMonoid M] (F : G → G → G → M) :
    ∑ g : G, ∑ h : G, ∑ a : G, F g h a = ∑ a : G, ∑ g : G, ∑ h : G, F g h a :=
  calc ∑ g : G, ∑ h : G, ∑ a : G, F g h a = ∑ g : G, ∑ a : G, ∑ h : G, F g h a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : G, ∑ g : G, ∑ h : G, F g h a := Finset.sum_comm

/-- The first hexagon identity of a quasi-triangular quasi-Hopf algebra,
`(Δ ⊗ id)(R) = φ₃₁₂ R₁₃ φ₁₃₂⁻¹ R₂₃ φ`, for a normalised `ω`; both sides are
`∑ e(a, 1) ⊗ e(b, 1) ⊗ e(h, a b)`. The product of five elements is bracketed from the right. -/
theorem comul_rTensor_rMatrix (hω : IsNormalized ω) :
    TensorProduct.assoc k _ _ _ ((comul ω).rTensor _ (rMatrix ω)) =
      mul₃ ω (associator₃₁₂ ω) (mul₃ ω (rMatrix₁₃ ω)
        (mul₃ ω (associatorInv₁₃₂ ω) (mul₃ ω (rMatrix₂₃ ω) (associator ω)))) := by
  have inner : mul₃ ω (rMatrix₂₃ ω) (associator ω) =
      ∑ g : G, ∑ h : G, ∑ m : G, (((ω (m, g, g⁻¹ * h * g))⁻¹ : kˣ) : k) •
        (e ω (m, 1) ⊗ₜ[k] (e ω (g, 1) ⊗ₜ[k] e ω (h, g))) := by
    simp only [rMatrix₂₃, unit, rMatrix, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
      LinearMap.sum_apply, e_mul_associator hω, inv_one, one_mul, mul_one]
  have hC : ∀ g h m : G, ((((ω (m, g, g⁻¹ * h * g))⁻¹ : kˣ) : k) * (ω (m, h, g) : k) *
      (theta ω (m * h * m⁻¹) m g : k) * (((ω (m * h * m⁻¹, m, g))⁻¹ : kˣ) : k)) = 1 := by
    intro g h m
    have e1 : (m * g)⁻¹ * (m * h * m⁻¹) * (m * g) = g⁻¹ * h * g := by group
    have e2 : m⁻¹ * (m * h * m⁻¹) * m = h := by group
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, Units.val_eq_one, theta, e1, e2]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  rw [inner]
  simp only [map_sum, map_smul, associatorInv₁₃₂_mul_e hω, rMatrix₁₃_mul_e hω,
    associator₃₁₂_mul_e hω, smul_smul, hC, one_smul]
  simp only [rMatrix, map_sum, LinearMap.rTensor_tmul, comul_e, TensorProduct.sum_tmul,
    TensorProduct.assoc_tmul, gamma_one_base hω, Units.val_one, one_smul]
  rw [sum_rotate, sum_rotate (fun g h m => e ω (m, 1) ⊗ₜ[k]
    (e ω (g, 1) ⊗ₜ[k] e ω (m * h * m⁻¹, m * g)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft a)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  exact (Equiv.sum_comp (MulAut.conj a).toEquiv
    (fun h => e ω (a, 1) ⊗ₜ[k] (e ω (b, 1) ⊗ₜ[k] e ω (h, a * b)))).symm

/-- The second hexagon identity of a quasi-triangular quasi-Hopf algebra,
`(id ⊗ Δ)(R) = φ₂₃₁⁻¹ R₁₃ φ₂₁₃ R₁₂ φ⁻¹`, for a normalised `ω`; both sides are
`∑ γ_g(a, b) e(g, 1) ⊗ e(a, g) ⊗ e(b, g)`. The product of five elements is bracketed from the
right. -/
theorem comul_lTensor_rMatrix (hω : IsNormalized ω) :
    (comul ω).lTensor _ (rMatrix ω) =
      mul₃ ω (associatorInv₂₃₁ ω) (mul₃ ω (rMatrix₁₃ ω)
        (mul₃ ω (associator₂₁₃ ω) (mul₃ ω (rMatrix₁₂ ω) (associatorInv ω)))) := by
  have inner : mul₃ ω (rMatrix₁₂ ω) (associatorInv ω) =
      ∑ m : G, ∑ g : G, ∑ h : G, (ω (g, g⁻¹ * h * g, m) : k) •
        (e ω (g, 1) ⊗ₜ[k] (e ω (h, g) ⊗ₜ[k] e ω (m, 1))) := by
    simp only [rMatrix₁₂, unit, rMatrix, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
      TensorProduct.assoc_tmul, LinearMap.sum_apply, e_mul_associatorInv hω, inv_one, one_mul,
      mul_one]
  have hC : ∀ m g h : G, ((ω (g, g⁻¹ * h * g, m) : k) * (((ω (h, g, m))⁻¹ : kˣ) : k) *
      (ω (h, g * m * g⁻¹, g) : k)) = (gamma ω g h (g * m * g⁻¹) : k) := by
    intro m g h
    have e1 : g⁻¹ * (g * m * g⁻¹) * g = m := by group
    rw [← Units.val_mul, ← Units.val_mul, gamma, e1]
    congr 1
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [inner]
  simp only [map_sum, map_smul, associator₂₁₃_mul_e hω, rMatrix₁₃_mul_e hω,
    associatorInv₂₃₁_mul_e hω, smul_smul, theta_one_right hω, Units.val_one, mul_one, hC]
  rw [← sum_rotate (fun g h m => (gamma ω g h (g * m * g⁻¹) : k) •
    (e ω (g, 1) ⊗ₜ[k] (e ω (h, g) ⊗ₜ[k] e ω (g * m * g⁻¹, g))))]
  simp only [rMatrix, map_sum, LinearMap.lTensor_tmul, comul_e, TensorProduct.tmul_sum,
    TensorProduct.tmul_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft a)]
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  exact (Equiv.sum_comp (MulAut.conj g).toEquiv
    (fun l => (gamma ω g a l : k) • (e ω (g, 1) ⊗ₜ[k] (e ω (a, g) ⊗ₜ[k] e ω (l, g))))).symm

omit [DecidableEq G] in
/-- `1 ⊗ 1` as a sum of basis tensors. -/
theorem unit_tmul_unit :
    unit ω ⊗ₜ[k] unit ω = ∑ g : G, ∑ h : G, e ω (g, 1) ⊗ₜ[k] e ω (h, 1) := by
  simp only [unit, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  exact Finset.sum_comm

/-- `R` has a right inverse: `R · ∑ θ_{g h g⁻¹}(g, g⁻¹)⁻¹ e(g, 1) ⊗ e(h, g⁻¹) = 1 ⊗ 1`, for a
normalised `ω`. -/
theorem rMatrix_mul_rMatrixInv (hω : IsNormalized ω) :
    mul₂ ω (rMatrix ω) (rMatrixInv ω) = unit ω ⊗ₜ[k] unit ω := by
  rw [unit_tmul_unit]
  simp only [rMatrixInv, map_sum, map_smul, rMatrix_mul_e hω, smul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul, mul_inv_cancel]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact Equiv.sum_comp (MulAut.conj g).toEquiv (fun h => e ω (g, 1) ⊗ₜ[k] e ω (h, 1))

/-- `(∑ θ_{g h g⁻¹}(g, g⁻¹)⁻¹ e(g, 1) ⊗ e(h, g⁻¹)) (e(a, 1) ⊗ e(b, y))` is
`e(a, 1) ⊗ e(a⁻¹ b a, a⁻¹ y)` times `θ_b(a, a⁻¹)⁻¹ θ_{a⁻¹ b a}(a⁻¹, y)`. -/
theorem rMatrixInv_mul_e (hω : IsNormalized ω) (a b y : G) :
    mul₂ ω (rMatrixInv ω) (e ω (a, 1) ⊗ₜ[k] e ω (b, y)) =
      ((((theta ω b a a⁻¹)⁻¹ : kˣ) : k) * (theta ω (a⁻¹ * b * a) a⁻¹ y : k)) •
        (e ω (a, 1) ⊗ₜ[k] e ω (a⁻¹ * b * a, a⁻¹ * y)) := by
  have e1 : a * (a⁻¹ * b * a) * a⁻¹ = b := by group
  simp only [rMatrixInv, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, mul₂_tmul,
    e_one_mul_e hω, mul_e, TensorProduct.ite_tmul, TensorProduct.tmul_ite, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, TensorProduct.tmul_smul, smul_smul, inv_inv,
    e1]

/-- `R` has a left inverse, the same element:
`(∑ θ_{g h g⁻¹}(g, g⁻¹)⁻¹ e(g, 1) ⊗ e(h, g⁻¹)) · R = 1 ⊗ 1`, for a normalised 3-cocycle `ω`. -/
theorem rMatrixInv_mul_rMatrix (hω : IsNormalized ω) (hc : IsMulCocycle₃OnProd ω) :
    mul₂ ω (rMatrixInv ω) (rMatrix ω) = unit ω ⊗ₜ[k] unit ω := by
  rw [unit_tmul_unit]
  simp only [rMatrix, map_sum, rMatrixInv_mul_e hω, theta_inv_self hω hc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h := Equiv.sum_comp (MulAut.conj g⁻¹).toEquiv (fun h => e ω (g, 1) ⊗ₜ[k] e ω (h, 1))
  simpa only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, inv_inv] using h

end Hexagon

/-! ### The pentagon identity of the associator, and the coproduct of the unit -/

section Pentagon

variable {k : Type*} {G : Type*} [CommRing k] [Group G] [DecidableEq G] [Fintype G]
  {ω : G × G × G → kˣ}

variable (ω) in
/-- The product of `D^ω G ⊗ (D^ω G ⊗ (D^ω G ⊗ D^ω G))`, factor by factor. -/
noncomputable def mul₄ :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k]
      (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω)) →ₗ[k]
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k]
      (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω)) →ₗ[k]
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k]
      (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω)) :=
  TensorProduct.map₂ (mul ω) (mul₃ ω)

variable (ω) in
/-- `∑ c(a, b, c, d) e(a, 1) ⊗ e(b, 1) ⊗ e(c, 1) ⊗ e(d, 1)`, for a function `c` of four group
elements with values in the units of `k`. -/
noncomputable def diag₄ (c : G → G → G → G → kˣ) :
    TwistedQuantumDouble k G ω ⊗[k] (TwistedQuantumDouble k G ω ⊗[k]
      (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω)) :=
  ∑ a : G, ∑ b : G, ∑ c' : G, ∑ d : G, (c a b c' d : k) •
    (e ω (a, 1) ⊗ₜ[k] (e ω (b, 1) ⊗ₜ[k] (e ω (c', 1) ⊗ₜ[k] e ω (d, 1))))

omit [Fintype G] in
/-- The product of the fourth tensor power on pure tensors. -/
theorem mul₄_tmul (x x' : TwistedQuantumDouble k G ω)
    (y y' : TwistedQuantumDouble k G ω ⊗[k]
      (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω)) :
    mul₄ ω (x ⊗ₜ[k] y) (x' ⊗ₜ[k] y') = mul ω x x' ⊗ₜ[k] mul₃ ω y y' := by
  simp only [mul₄, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul]

/-- Such sums multiply coefficient by coefficient, for a normalised `ω`: the `e(g, 1)` are
orthogonal idempotents. -/
theorem mul₄_diag₄ (hω : IsNormalized ω) (c₁ c₂ : G → G → G → G → kˣ) :
    mul₄ ω (diag₄ ω c₁) (diag₄ ω c₂) = diag₄ ω fun a b c d => c₁ a b c d * c₂ a b c d := by
  simp only [diag₄, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, mul₄_tmul,
    mul₃_tmul, e_one_mul_e hω, TensorProduct.ite_tmul, TensorProduct.tmul_ite, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul, Units.val_mul]
  simp only [mul_comm]

omit [Group G] [DecidableEq G] in
/-- A sum over `g` and the factorisations `g = m · (m⁻¹ g)` is a sum over pairs. -/
theorem sum_split [Group G] {M : Type*} [AddCommMonoid M] (f : G → G → M) :
    ∑ g : G, ∑ m : G, f m (m⁻¹ * g) = ∑ a : G, ∑ b : G, f a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft m)]
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]

omit [DecidableEq G] in
/-- The coproduct preserves the unit: `Δ(1) = 1 ⊗ 1`, for a normalised `ω`. -/
theorem comul_unit (hω : IsNormalized ω) : comul ω (unit ω) = unit ω ⊗ₜ[k] unit ω := by
  rw [unit_tmul_unit]
  simp only [unit, map_sum, comul_e, gamma_one_base hω, Units.val_one, one_smul]
  exact sum_split fun a b => e ω (a, 1) ⊗ₜ[k] e ω (b, 1)

omit [DecidableEq G] in
/-- `(id ⊗ id ⊗ Δ)(φ) = ∑ ω(a, b, c d)⁻¹ e(a, 1) ⊗ e(b, 1) ⊗ e(c, 1) ⊗ e(d, 1)`. -/
theorem lTensor_lTensor_comul_associator (hω : IsNormalized ω) :
    LinearMap.lTensor _ (LinearMap.lTensor _ (comul ω)) (associator ω) =
      diag₄ ω fun a b c d => (ω (a, b, c * d))⁻¹ := by
  simp only [associator, diag₄, map_sum, map_smul, LinearMap.lTensor_tmul, comul_e,
    gamma_one_base hω, Units.val_one, one_smul, TensorProduct.tmul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [← sum_split fun c d => (((ω (g, h, c * d))⁻¹ : kˣ) : k) •
    (e ω (g, 1) ⊗ₜ[k] (e ω (h, 1) ⊗ₜ[k] (e ω (c, 1) ⊗ₜ[k] e ω (d, 1))))]
  simp only [mul_inv_cancel_left]

omit [DecidableEq G] in
/-- `(Δ ⊗ id ⊗ id)(φ) = ∑ ω(a b, c, d)⁻¹ e(a, 1) ⊗ e(b, 1) ⊗ e(c, 1) ⊗ e(d, 1)`. -/
theorem rTensor_comul_associator (hω : IsNormalized ω) :
    TensorProduct.assoc k _ _ _ ((comul ω).rTensor _ (associator ω)) =
      diag₄ ω fun a b c d => (ω (a * b, c, d))⁻¹ := by
  simp only [associator, diag₄, map_sum, map_smul, LinearMap.rTensor_tmul, comul_e,
    gamma_one_base hω, Units.val_one, one_smul, TensorProduct.sum_tmul,
    TensorProduct.assoc_tmul, Finset.smul_sum]
  rw [← sum_split fun a b => ∑ c : G, ∑ d : G, (((ω (a * b, c, d))⁻¹ : kˣ) : k) •
    (e ω (a, 1) ⊗ₜ[k] (e ω (b, 1) ⊗ₜ[k] (e ω (c, 1) ⊗ₜ[k] e ω (d, 1))))]
  simp only [mul_inv_cancel_left]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact sum_rotate _

omit [DecidableEq G] in
/-- `(id ⊗ Δ ⊗ id)(φ) = ∑ ω(a, b c, d)⁻¹ e(a, 1) ⊗ e(b, 1) ⊗ e(c, 1) ⊗ e(d, 1)`. -/
theorem lTensor_rTensor_comul_associator (hω : IsNormalized ω) :
    LinearMap.lTensor _ ((TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ (comul ω).rTensor _)
        (associator ω) =
      diag₄ ω fun a b c d => (ω (a, b * c, d))⁻¹ := by
  simp only [associator, diag₄, map_sum, map_smul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.rTensor_tmul, comul_e, gamma_one_base hω, Units.val_one,
    one_smul, TensorProduct.sum_tmul, TensorProduct.assoc_tmul, TensorProduct.tmul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← sum_split fun b c => ∑ d : G, (((ω (g, b * c, d))⁻¹ : kˣ) : k) •
    (e ω (g, 1) ⊗ₜ[k] (e ω (b, 1) ⊗ₜ[k] (e ω (c, 1) ⊗ₜ[k] e ω (d, 1))))]
  simp only [mul_inv_cancel_left]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact Finset.sum_comm

omit [DecidableEq G] in
/-- `1 ⊗ φ = ∑ ω(b, c, d)⁻¹ e(a, 1) ⊗ e(b, 1) ⊗ e(c, 1) ⊗ e(d, 1)`. -/
theorem unit_tmul_associator :
    unit ω ⊗ₜ[k] associator ω = diag₄ ω fun _ b c d => (ω (b, c, d))⁻¹ := by
  rw [unit, TensorProduct.sum_tmul]
  simp only [associator, diag₄, TensorProduct.tmul_sum, TensorProduct.tmul_smul]

omit [DecidableEq G] in
/-- `φ ⊗ 1 = ∑ ω(a, b, c)⁻¹ e(a, 1) ⊗ e(b, 1) ⊗ e(c, 1) ⊗ e(d, 1)`. -/
theorem associator_tmul_unit :
    LinearMap.lTensor _ (LinearMap.lTensor _ ((TensorProduct.mk k _ _).flip (unit ω)))
        (associator ω) =
      diag₄ ω fun a b c _ => (ω (a, b, c))⁻¹ := by
  simp only [unit, associator, diag₄, map_sum, map_smul, LinearMap.lTensor_tmul,
    LinearMap.sum_apply, LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.tmul_sum,
    Finset.smul_sum]

/-- The coefficient of `e(a, 1) ⊗ e(b, 1) ⊗ e(c, 1) ⊗ e(d, 1)` in `diag₄ ω c` is `c(a, b, c, d)`. -/
theorem repr_diag₄ (c : G → G → G → G → kˣ) (a b c' d : G) :
    ((e ω).tensorProduct ((e ω).tensorProduct ((e ω).tensorProduct (e ω)))).repr (diag₄ ω c)
      ((a, 1), (b, 1), (c', 1), (d, 1)) = c a b c' d := by
  classical
  simp [diag₄, Module.Basis.tensorProduct_repr_tmul_apply, Finsupp.single_apply]

variable (ω) in
/-- The pentagon identity for an element `Φ` of the tensor cube of `D^ω G`, in the fourth tensor
power: `(id ⊗ id ⊗ Δ)(Φ) · (Δ ⊗ id ⊗ id)(Φ) = (1 ⊗ Φ) · (id ⊗ Δ ⊗ id)(Φ) · (Φ ⊗ 1)`. -/
def IsPentagon (Φ : TwistedQuantumDouble k G ω ⊗[k]
    (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω)) : Prop :=
  mul₄ ω (LinearMap.lTensor _ (LinearMap.lTensor _ (comul ω)) Φ)
      (TensorProduct.assoc k _ _ _ ((comul ω).rTensor _ Φ)) =
    mul₄ ω (mul₄ ω (unit ω ⊗ₜ[k] Φ)
        (LinearMap.lTensor _ ((TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ (comul ω).rTensor _) Φ))
      (LinearMap.lTensor _ (LinearMap.lTensor _ ((TensorProduct.mk k _ _).flip (unit ω))) Φ)

/-- The pentagon identity of the associator of a quasi-bialgebra, in the fourth tensor power:
`(id ⊗ id ⊗ Δ)(φ) · (Δ ⊗ id ⊗ id)(φ) = (1 ⊗ φ) · (id ⊗ Δ ⊗ id)(φ) · (φ ⊗ 1)`. For a normalised
`ω` it holds exactly when `ω` is a 3-cocycle: the coefficients of
`e(a, 1) ⊗ e(b, 1) ⊗ e(c, 1) ⊗ e(d, 1)` on the two sides are the two sides of the cocycle
equation, inverted. -/
theorem associator_pentagon_iff (hω : IsNormalized ω) :
    IsPentagon ω (associator ω) ↔ IsMulCocycle₃OnProd ω := by
  unfold IsPentagon
  rw [lTensor_lTensor_comul_associator hω, rTensor_comul_associator hω, unit_tmul_associator,
    lTensor_rTensor_comul_associator hω, associator_tmul_unit, mul₄_diag₄ hω, mul₄_diag₄ hω,
    mul₄_diag₄ hω, isMulCocycle₃OnProd_iff]
  constructor
  · intro h a b c d
    have h' := congrArg (fun t => ((e ω).tensorProduct ((e ω).tensorProduct
      ((e ω).tensorProduct (e ω)))).repr t ((a, 1), (b, 1), (c, 1), (d, 1))) h
    simp only [repr_diag₄] at h'
    simpa only [mul_inv_rev, inv_inv, mul_comm, mul_left_comm, mul_assoc] using
      congrArg Inv.inv (Units.val_injective h')
  · intro hc
    congr 1
    funext a b c d
    simpa only [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
      congrArg Inv.inv (hc a b c d)

end Pentagon

/-! ### The case `ω = 1`: the Drinfeld double of the group algebra -/

section Untwisted

open HopfAlgebra

variable {k : Type*} {G : Type*} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

variable (k G) in

/-- The identification of the Drinfeld double `D(G)` of the group algebra (the Hopf algebra
`HopfAlgebra.GroupDouble k G` with basis `δ_a b`) with `D^ω G` at `ω = 1`: `δ_a b ↦ e(a, b)`. -/
noncomputable def ofGroupDouble : GroupDouble k G ≃ₗ[k] TwistedQuantumDouble k G 1 :=
  (GroupDouble.basis k G).equiv (e 1) (Equiv.refl _)

theorem ofGroupDouble_single (a b : G) :
    ofGroupDouble k G (GroupDouble.single k a b) = e 1 (a, b) :=
  (GroupDouble.basis k G).equiv_apply _ _ _

omit [Fintype G] [DecidableEq G] in
theorem theta_one (g x y : G) : theta (k := k) 1 g x y = 1 := by simp [theta]

omit [Fintype G] [DecidableEq G] in
theorem gamma_one (x g h : G) : gamma (k := k) 1 x g h = 1 := by simp [gamma]

/-- The product of `D^1 G` is the product of `D(G)`. -/
theorem ofGroupDouble_mul (x y : GroupDouble k G) :
    ofGroupDouble k G (x * y) = mul 1 (ofGroupDouble k G x) (ofGroupDouble k G y) := by
  have key : (LinearMap.mul k (GroupDouble k G)).compr₂ (ofGroupDouble k G).toLinearMap =
      (mul 1).compl₁₂ (ofGroupDouble k G).toLinearMap (ofGroupDouble k G).toLinearMap := by
    refine GroupDouble.linearMap_ext fun a b => GroupDouble.linearMap_ext fun c d => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', GroupDouble.single_mul_single,
      LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, ofGroupDouble_single, mul_e, theta_one,
      Units.val_one, one_smul]
    split_ifs
    · exact ofGroupDouble_single _ _
    · exact map_zero _
  exact congrArg (fun f => f x y) key

/-- The unit of `D^1 G` is the unit of `D(G)`. -/
theorem ofGroupDouble_one : ofGroupDouble k G 1 = unit 1 := by
  simp [GroupDouble.one_eq_sum, unit, ofGroupDouble_single]

/-- The coproduct of `D^1 G` is the coproduct of the Hopf algebra `D(G)`. -/
theorem comul_ofGroupDouble (x : GroupDouble k G) :
    comul 1 (ofGroupDouble k G x) = TensorProduct.map (ofGroupDouble k G).toLinearMap
      (ofGroupDouble k G).toLinearMap (Coalgebra.comul x) := by
  have key : comul 1 ∘ₗ (ofGroupDouble k G).toLinearMap =
      TensorProduct.map (ofGroupDouble k G).toLinearMap (ofGroupDouble k G).toLinearMap ∘ₗ
        Coalgebra.comul (R := k) (A := GroupDouble k G) :=
    GroupDouble.linearMap_ext fun a b => by
      simp [GroupDouble.comul_single, comul_e, ofGroupDouble_single, gamma_one]
  exact congrArg (fun f => f x) key

/-- The counit of `D^1 G` is the counit of the Hopf algebra `D(G)`. -/
theorem counit_ofGroupDouble (x : GroupDouble k G) :
    counit 1 (ofGroupDouble k G x) = Coalgebra.counit (R := k) x := by
  have key : counit 1 ∘ₗ (ofGroupDouble k G).toLinearMap =
      Coalgebra.counit (R := k) (A := GroupDouble k G) :=
    GroupDouble.linearMap_ext fun a b => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ofGroupDouble_single, counit_e]
      exact (GroupDouble.counitLinearMap_single a b).symm
  exact congrArg (fun f => f x) key

/-- The antipode of `D^1 G` is the antipode of the Hopf algebra `D(G)`. -/
theorem antipode_ofGroupDouble (x : GroupDouble k G) :
    antipode 1 (ofGroupDouble k G x) = ofGroupDouble k G (HopfAlgebra.antipode k x) := by
  have key : antipode 1 ∘ₗ (ofGroupDouble k G).toLinearMap =
      (ofGroupDouble k G).toLinearMap ∘ₗ HopfAlgebra.antipode k (A := GroupDouble k G) :=
    GroupDouble.linearMap_ext fun a b => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ofGroupDouble_single, antipode_e,
        theta_one, gamma_one, mul_one, inv_one, Units.val_one, one_smul]
      change _ = ofGroupDouble k G (GroupDouble.antipodeLinearMap k G (GroupDouble.single k a b))
      rw [GroupDouble.antipodeLinearMap_single, ofGroupDouble_single]
  exact congrArg (fun f => f x) key

/-- The element `R` of `D^1 G` is the universal R-matrix `∑_g δ_g 1 ⊗ g` of `D(G)`. -/
theorem rMatrix_one :
    rMatrix (k := k) (G := G) 1 = TensorProduct.map (ofGroupDouble k G).toLinearMap
      (ofGroupDouble k G).toLinearMap (GroupDouble.rMatrix k G) := by
  simp [GroupDouble.rMatrix, GroupDouble.ofGroup, rMatrix, ofGroupDouble_single,
    TensorProduct.tmul_sum]

omit [DecidableEq G] in
/-- At `ω = 1` the associator is `1 ⊗ 1 ⊗ 1`. -/
theorem associator_one :
    associator (k := k) (G := G) 1 = unit 1 ⊗ₜ[k] (unit 1 ⊗ₜ[k] unit 1) := by
  rw [unit_tmul_unit_tmul_unit]
  simp [associator]

omit [DecidableEq G] in
/-- At `ω = 1` the element `β` is `1`. -/
theorem beta_one : beta (k := k) (G := G) 1 = unit 1 := by
  simp [beta, unit]

end Untwisted
/-! ### A twisted example: the group with two elements -/

section FluxTwist

variable {k : Type*} [CommRing k]

/-- The normalised map on the triples of the group `{1, -1}` of units of `ℤ`, with values in the
units of a commutative ring `k`, that is `c` at `(-1, -1, -1)` and `1` elsewhere. -/
def fluxTwist (c : kˣ) : ℤˣ × ℤˣ × ℤˣ → kˣ :=
  fun p => if p.1 = -1 ∧ p.2.1 = -1 ∧ p.2.2 = -1 then c else 1

theorem fluxTwist_isNormalized (c : kˣ) : IsNormalized (fluxTwist c) := by
  intro g h
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
    simp [fluxTwist]

/-- `fluxTwist c` is a 3-cocycle exactly when `c * c = 1`. -/
theorem fluxTwist_isMulCocycle₃OnProd_iff (c : kˣ) :
    IsMulCocycle₃OnProd (fluxTwist c) ↔ c * c = 1 := by
  rw [isMulCocycle₃OnProd_iff]
  constructor
  · intro h
    have h1 := h (-1) (-1) (-1) (-1)
    simpa [fluxTwist] using h1.symm
  · intro hc a b c' d
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases Int.units_eq_one_or c' with rfl | rfl <;>
      rcases Int.units_eq_one_or d with rfl | rfl <;> simp [fluxTwist, hc]

/-- With values in `{1, -1}`, the units of `ℤ`, the cocycle `fluxTwist (-1)` is not a
coboundary. -/
theorem fluxTwist_neg_one_ne_coboundary (β : ℤˣ × ℤˣ → ℤˣ) :
    ¬ ∀ a b c : ℤˣ, fluxTwist (-1 : ℤˣ) (a, b, c) =
      β (b, c) * (β (a * b, c))⁻¹ * β (a, b * c) * (β (a, b))⁻¹ := by
  intro H
  have h1 := H (-1) 1 1
  have h2 := H 1 1 (-1)
  have h3 := H (-1) (-1) (-1)
  rcases Int.units_eq_one_or (β (1, 1)) with e1 | e1 <;>
  rcases Int.units_eq_one_or (β (-1, 1)) with e2 | e2 <;>
  rcases Int.units_eq_one_or (β (1, -1)) with e3 | e3 <;>
  rcases Int.units_eq_one_or (β (-1, -1)) with e4 | e4 <;>
  simp [fluxTwist, e1, e2, e3, e4] at h1 h2 h3

/-- Value. The square of `e(-1, -1)` is `c e(-1, 1)`. -/
theorem mul_fluxTwist (c : kˣ) :
    mul (fluxTwist c) (e (fluxTwist c) (-1, -1)) (e (fluxTwist c) (-1, -1)) =
      (c : k) • e (fluxTwist c) (-1, 1) := by
  simp [mul_e, theta, fluxTwist]

/-- Value. `Δ e(1, -1) = e(1, -1) ⊗ e(1, -1) + c e(-1, -1) ⊗ e(-1, -1)`. -/
theorem comul_fluxTwist (c : kˣ) :
    comul (fluxTwist c) (e (fluxTwist c) (1, -1)) =
      e (fluxTwist c) (1, -1) ⊗ₜ[k] e (fluxTwist c) (1, -1) +
        (c : k) • e (fluxTwist c) (-1, -1) ⊗ₜ[k] e (fluxTwist c) (-1, -1) := by
  simp [comul_e, gamma, fluxTwist, UnitsInt.univ]

/-- Value. `β = e(1, 1) + c e(-1, 1)`. -/
theorem beta_fluxTwist (c : kˣ) :
    beta (fluxTwist c) = e (fluxTwist c) (1, 1) + (c : k) • e (fluxTwist c) (-1, 1) := by
  simp [beta, fluxTwist, UnitsInt.univ]

/-- Value. `S e(-1, -1) = (c c)⁻¹ e(-1, -1)`. -/
theorem antipode_fluxTwist (c : kˣ) :
    antipode (fluxTwist c) (e (fluxTwist c) (-1, -1)) =
      (((c * c)⁻¹ : kˣ) : k) • e (fluxTwist c) (-1, -1) := by
  simp [antipode_e, theta, gamma, fluxTwist]

/-- Value. The coefficient of `e(-1, 1) ⊗ e(-1, 1) ⊗ e(-1, 1)` in the associator is `c⁻¹`:
`φ · (e(-1, 1) ⊗ e(-1, 1) ⊗ e(-1, 1)) = c⁻¹ e(-1, 1) ⊗ e(-1, 1) ⊗ e(-1, 1)`. -/
theorem associator_fluxTwist (c : kˣ) :
    mul₃ (fluxTwist c) (associator (fluxTwist c))
        (e (fluxTwist c) (-1, 1) ⊗ₜ[k] (e (fluxTwist c) (-1, 1) ⊗ₜ[k] e (fluxTwist c) (-1, 1))) =
      ((c⁻¹ : kˣ) : k) • (e (fluxTwist c) (-1, 1) ⊗ₜ[k]
        (e (fluxTwist c) (-1, 1) ⊗ₜ[k] e (fluxTwist c) (-1, 1))) := by
  rw [associator_mul_e (fluxTwist_isNormalized c)]
  simp [fluxTwist]

/-- A normalised `ω` that is not a cocycle does not give a quasi-bialgebra: for `c = 2` over
`ℚ` the coproduct is not multiplicative on `e(1, -1) · e(1, -1)`. -/
theorem comul_mul_fluxTwist_two_ne :
    comul (fluxTwist (Units.mk0 (2 : ℚ) two_ne_zero))
        (mul (fluxTwist (Units.mk0 (2 : ℚ) two_ne_zero)) (e _ (1, -1)) (e _ (1, -1))) ≠
      mul₂ (fluxTwist (Units.mk0 (2 : ℚ) two_ne_zero))
        (comul (fluxTwist (Units.mk0 (2 : ℚ) two_ne_zero)) (e _ (1, -1)))
        (comul (fluxTwist (Units.mk0 (2 : ℚ) two_ne_zero)) (e _ (1, -1))) := by
  intro h
  have h' := congrArg (fun t => ((e (fluxTwist (Units.mk0 (2 : ℚ) two_ne_zero))).tensorProduct
    (e (fluxTwist (Units.mk0 (2 : ℚ) two_ne_zero)))).repr t ((-1, 1), (-1, 1))) h
  simp [mul_e, comul_e, mul₂, TensorProduct.map₂_apply_tmul, theta, gamma, fluxTwist,
    UnitsInt.univ, Module.Basis.tensorProduct_repr_tmul_apply] at h'
  norm_num at h'

/-- Value. For the group with two elements, `R · R` is
`e(1, 1) ⊗ e(1, 1) + e(1, 1) ⊗ e(-1, 1) + e(-1, 1) ⊗ e(1, 1) + c e(-1, 1) ⊗ e(-1, 1)`: the
twist `c = ω(-1, -1, -1)` is the coefficient of `e(-1, 1) ⊗ e(-1, 1)`, where `R · R = 1 ⊗ 1`
for `c = 1`. -/
theorem rMatrix_mul_rMatrix_fluxTwist (c : kˣ) :
    mul₂ (fluxTwist c) (rMatrix (fluxTwist c)) (rMatrix (fluxTwist c)) =
      e (fluxTwist c) (1, 1) ⊗ₜ[k] e (fluxTwist c) (1, 1) +
        e (fluxTwist c) (1, 1) ⊗ₜ[k] e (fluxTwist c) (-1, 1) +
        e (fluxTwist c) (-1, 1) ⊗ₜ[k] e (fluxTwist c) (1, 1) +
        (c : k) • e (fluxTwist c) (-1, 1) ⊗ₜ[k] e (fluxTwist c) (-1, 1) := by
  simp [rMatrix, UnitsInt.univ, mul₂_tmul, mul_e, theta, fluxTwist]
  abel

/-- For the group with two elements and the normalised map `fluxTwist c`, the pentagon identity
of the associator holds exactly when `c * c = 1`, that is when `fluxTwist c` is a 3-cocycle:
for `c = -1` it holds, for `c = 2` over `ℚ` it fails. -/
theorem associator_pentagon_fluxTwist_iff (c : kˣ) :
    IsPentagon (fluxTwist c) (associator (fluxTwist c)) ↔ c * c = 1 := by
  rw [associator_pentagon_iff (fluxTwist_isNormalized c), fluxTwist_isMulCocycle₃OnProd_iff]

/-- `fluxTwist (-1)` is a 3-cocycle. -/
theorem fluxTwist_neg_one_isMulCocycle₃OnProd :
    IsMulCocycle₃OnProd (fluxTwist (-1 : kˣ)) :=
  (fluxTwist_isMulCocycle₃OnProd_iff _).2 (by simp)

/-- For the group with two elements and the cocycle `fluxTwist (-1)`, no hypothesis is left:
the coproduct of the twisted double is multiplicative. -/
theorem comul_mul_fluxTwist_neg_one (x y : TwistedQuantumDouble k ℤˣ (fluxTwist (-1))) :
    comul (fluxTwist (-1)) (mul (fluxTwist (-1)) x y) =
      mul₂ (fluxTwist (-1)) (comul (fluxTwist (-1)) x) (comul (fluxTwist (-1)) y) :=
  comul_mul fluxTwist_neg_one_isMulCocycle₃OnProd x y

/-- For the cocycle `fluxTwist (-1)` the coproduct is quasi-coassociative with the
associator. -/
theorem comul_quasi_coassoc_fluxTwist_neg_one (x : TwistedQuantumDouble k ℤˣ (fluxTwist (-1))) :
    mul₃ (fluxTwist (-1)) ((comul (fluxTwist (-1))).lTensor _ (comul (fluxTwist (-1)) x))
        (associator (fluxTwist (-1))) =
      mul₃ (fluxTwist (-1)) (associator (fluxTwist (-1)))
        (TensorProduct.assoc k _ _ _
          ((comul (fluxTwist (-1))).rTensor _ (comul (fluxTwist (-1)) x))) :=
  comul_quasi_coassoc (fluxTwist_isNormalized _) fluxTwist_neg_one_isMulCocycle₃OnProd x

/-- For the cocycle `fluxTwist (-1)`, `R Δ(x) = Δ^op(x) R`. -/
theorem rMatrix_mul_comul_fluxTwist_neg_one (x : TwistedQuantumDouble k ℤˣ (fluxTwist (-1))) :
    mul₂ (fluxTwist (-1)) (rMatrix (fluxTwist (-1))) (comul (fluxTwist (-1)) x) =
      mul₂ (fluxTwist (-1)) (TensorProduct.comm k _ _ (comul (fluxTwist (-1)) x))
        (rMatrix (fluxTwist (-1))) :=
  rMatrix_mul_comul (fluxTwist_isNormalized _) x

/-- For the cocycle `fluxTwist (-1)`, the antipode axioms `∑ S(x₁) x₂ = ε(x) 1` and
`∑ x₁ β S(x₂) = ε(x) β`. -/
theorem antipode_mul_comul_fluxTwist_neg_one (x : TwistedQuantumDouble k ℤˣ (fluxTwist (-1))) :
    TensorProduct.lift (mul (fluxTwist (-1)))
        ((antipode (fluxTwist (-1))).rTensor _ (comul (fluxTwist (-1)) x)) =
      counit (fluxTwist (-1)) x • unit (fluxTwist (-1)) ∧
    TensorProduct.lift ((mul (fluxTwist (-1))).compl₂
        ((mul (fluxTwist (-1)) (beta (fluxTwist (-1)))).comp (antipode (fluxTwist (-1)))))
        (comul (fluxTwist (-1)) x) = counit (fluxTwist (-1)) x • beta (fluxTwist (-1)) :=
  ⟨antipode_mul_comul (fluxTwist_isNormalized _) fluxTwist_neg_one_isMulCocycle₃OnProd x,
    comul_beta_antipode (fluxTwist_isNormalized _) fluxTwist_neg_one_isMulCocycle₃OnProd x⟩

end FluxTwist

/-! ### A second twisted example: the cyclic group of order three -/

section CubicTwist

variable {k : Type*} [CommRing k]

/-- The map on the triples of the cyclic group of order three, written additively as `ZMod 3`,
with values in the units of a commutative ring `k`, that sends `(a, b, c)` to
`ζ ^ (a · ⌊(b + c) / 3⌋)`, with `a`, `b`, `c` read in `{0, 1, 2}`: `ζ` to the power `a` when
`b + c` carries, and `1` otherwise. -/
def cubicTwist (ζ : kˣ) :
    Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → kˣ :=
  fun p => ζ ^ (p.1.toAdd.val * ((p.2.1.toAdd.val + p.2.2.toAdd.val) / 3))

theorem cubicTwist_isNormalized (ζ : kˣ) : IsNormalized (cubicTwist ζ) := by
  have key : ∀ g h : ZMod 3, (0 : ZMod 3).val * ((g.val + h.val) / 3) = 0 ∧
      g.val * (((0 : ZMod 3).val + h.val) / 3) = 0 ∧
      g.val * ((h.val + (0 : ZMod 3).val) / 3) = 0 := by decide
  intro g h
  obtain ⟨h1, h2, h3⟩ := key g.toAdd h.toAdd
  simp only [cubicTwist, toAdd_one, h1, h2, h3, pow_zero, and_self]

/-- For a cube root of unity `ζ`, `cubicTwist ζ` is a 3-cocycle. -/
theorem cubicTwist_isMulCocycle₃OnProd (ζ : kˣ) (hζ : ζ ^ 3 = 1) :
    IsMulCocycle₃OnProd (cubicTwist ζ) := by
  have key : ∀ a b c d : ZMod 3,
      ((a + b).val * ((c.val + d.val) / 3) + a.val * ((b.val + (c + d).val) / 3)) % 3 =
        (a.val * ((b.val + c.val) / 3) + a.val * (((b + c).val + d.val) / 3) +
          b.val * ((c.val + d.val) / 3)) % 3 := by decide
  rw [isMulCocycle₃OnProd_iff]
  intro a b c d
  simp only [cubicTwist, toAdd_mul, ← pow_add]
  rw [pow_eq_pow_mod _ hζ, key, ← pow_eq_pow_mod _ hζ]

/-- `cubicTwist ζ` is a 3-cocycle exactly when `ζ ^ 3 = 1`. -/
theorem cubicTwist_isMulCocycle₃OnProd_iff (ζ : kˣ) :
    IsMulCocycle₃OnProd (cubicTwist ζ) ↔ ζ ^ 3 = 1 := by
  refine ⟨fun h => ?_, cubicTwist_isMulCocycle₃OnProd ζ⟩
  have h2 : (2 : ZMod 3).val = 2 := rfl
  have h1 : (1 : ZMod 3).val = 1 := rfl
  have h3 : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd 2 = Multiplicative.ofAdd 1 :=
    rfl
  have h' := isMulCocycle₃OnProd_iff.mp h (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 2)
    (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 2)
  simp only [cubicTwist, toAdd_ofAdd, h1, h2, h3] at h'
  rw [← pow_add, ← pow_add, ← pow_add] at h'
  have h6 : ζ ^ 3 = ζ ^ (3 + 3) := h'
  rw [pow_add] at h6
  exact left_eq_mul.mp h6

/-- For `ζ ≠ 1` the map `cubicTwist ζ` is not a coboundary: the product of its values at
`(t, tⁱ, t)` over `i = 0, 1, 2` is `ζ`, and that of a coboundary is `1`. -/
theorem cubicTwist_ne_coboundary (ζ : kˣ) (hζ : ζ ≠ 1)
    (β : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → kˣ) :
    ¬ ∀ a b c : Multiplicative (ZMod 3), cubicTwist ζ (a, b, c) =
      β (b, c) * (β (a * b, c))⁻¹ * β (a, b * c) * (β (a, b))⁻¹ := by
  intro H
  have h1 : (1 : ZMod 3).val = 1 := rfl
  have h2 : (2 : ZMod 3).val = 2 := rfl
  have h3 : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd 1 = 1 := rfl
  have h4 : Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 2 = 1 := rfl
  have h5 : Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 2 :=
    rfl
  have e0 := H (Multiplicative.ofAdd 1) 1 (Multiplicative.ofAdd 1)
  have e1 := H (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  have e2 := H (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1)
  simp only [cubicTwist, toAdd_ofAdd, toAdd_one, ZMod.val_zero, h1, h2, h3, h4, h5, one_mul,
    mul_one, Nat.reduceAdd, Nat.reduceDiv, zero_add, pow_zero, pow_one] at e0 e1 e2
  refine hζ (Additive.ofMul.injective ?_)
  have a0 := congrArg Additive.ofMul e0
  have a1 := congrArg Additive.ofMul e1
  have a2 := congrArg Additive.ofMul e2
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at a0 a1 a2 ⊢
  linear_combination (norm := abel) a2 + a1 + a0

/-- For the cyclic group, `θ_g(x, y) = ω(g, x, y)` for `ω = cubicTwist ζ`. -/
theorem theta_cubicTwist (ζ : kˣ) (g x y : Multiplicative (ZMod 3)) :
    theta (cubicTwist ζ) g x y = cubicTwist ζ (g, x, y) := by
  have h1 : (x * y)⁻¹ * g * (x * y) = g := by rw [mul_comm (x * y)⁻¹, inv_mul_cancel_right]
  have h2 : x⁻¹ * g * x = g := by rw [mul_comm x⁻¹, inv_mul_cancel_right]
  rw [theta, h1, h2, mul_assoc]
  simp only [cubicTwist, add_comm y.toAdd.val, mul_inv_cancel, mul_one]

/-- For the cyclic group, `γ_x(g, h) = ω(x, g, h)` for `ω = cubicTwist ζ`. -/
theorem gamma_cubicTwist (ζ : kˣ) (x g h : Multiplicative (ZMod 3)) :
    gamma (cubicTwist ζ) x g h = cubicTwist ζ (x, g, h) := by
  have h1 : x⁻¹ * g * x = g := by rw [mul_comm x⁻¹, inv_mul_cancel_right]
  have h2 : x⁻¹ * h * x = h := by rw [mul_comm x⁻¹, inv_mul_cancel_right]
  rw [gamma, h1, h2, mul_comm (cubicTwist ζ (g, h, x)), mul_assoc]
  simp only [cubicTwist, add_comm x.toAdd.val, mul_inv_cancel, mul_one]

/-- A sum over the cyclic group of order three. -/
theorem sum_cyclic_three {M : Type*} [AddCommMonoid M] (f : Multiplicative (ZMod 3) → M) :
    ∑ g : Multiplicative (ZMod 3), f g =
      f 1 + f (Multiplicative.ofAdd 1) + f (Multiplicative.ofAdd 2) := by
  rw [← Equiv.sum_comp Multiplicative.ofAdd]
  exact Fin.sum_univ_three fun i : Fin 3 => f (Multiplicative.ofAdd (i : ZMod 3))

/-- Value. With `t` the generator, `e(t², t²) · e(t², t²) = ζ² e(t², t)`. -/
theorem mul_cubicTwist (ζ : kˣ) :
    mul (cubicTwist ζ) (e (cubicTwist ζ) (Multiplicative.ofAdd 2, Multiplicative.ofAdd 2))
        (e (cubicTwist ζ) (Multiplicative.ofAdd 2, Multiplicative.ofAdd 2)) =
      ((ζ ^ 2 : kˣ) : k) • e (cubicTwist ζ) (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) := by
  have h2 : (2 : ZMod 3).val = 2 := rfl
  have h3 : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd 2 = Multiplicative.ofAdd 1 :=
    rfl
  rw [mul_e, if_pos (by decide)]
  simp [theta, cubicTwist, h2, h3]

/-- Value. `Δ e(1, t) = e(1, t) ⊗ e(1, t) + ζ e(t, t) ⊗ e(t², t) + ζ e(t², t) ⊗ e(t, t)`. -/
theorem comul_cubicTwist (ζ : kˣ) :
    comul (cubicTwist ζ) (e (cubicTwist ζ) (1, Multiplicative.ofAdd 1)) =
      e (cubicTwist ζ) (1, Multiplicative.ofAdd 1) ⊗ₜ[k]
          e (cubicTwist ζ) (1, Multiplicative.ofAdd 1) +
        (ζ : k) • e (cubicTwist ζ) (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) ⊗ₜ[k]
          e (cubicTwist ζ) (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) +
        (ζ : k) • e (cubicTwist ζ) (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) ⊗ₜ[k]
          e (cubicTwist ζ) (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
  have c0 : cubicTwist ζ (Multiplicative.ofAdd 1, 1, 1) = 1 := pow_zero ζ
  have c1 : cubicTwist ζ (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1,
      Multiplicative.ofAdd 2) = ζ := pow_one ζ
  have c2 : cubicTwist ζ (Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
      Multiplicative.ofAdd 1) = ζ := pow_one ζ
  have i0 : (1 : Multiplicative (ZMod 3))⁻¹ * 1 = 1 := rfl
  have i1 : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ * 1 = Multiplicative.ofAdd 2 := rfl
  have i2 : (Multiplicative.ofAdd (2 : ZMod 3))⁻¹ * 1 = Multiplicative.ofAdd 1 := rfl
  rw [comul_e, sum_cyclic_three]
  simp only [gamma_cubicTwist, c0, c1, c2, i0, i1, i2, Units.val_one, one_smul]

/-- Value. The coefficient of `e(t, 1) ⊗ e(t, 1) ⊗ e(t², 1)` in the associator is `ζ⁻¹`:
`φ · (e(t, 1) ⊗ e(t, 1) ⊗ e(t², 1)) = ζ⁻¹ e(t, 1) ⊗ e(t, 1) ⊗ e(t², 1)`. -/
theorem associator_cubicTwist (ζ : kˣ) :
    mul₃ (cubicTwist ζ) (associator (cubicTwist ζ))
        (e (cubicTwist ζ) (Multiplicative.ofAdd 1, 1) ⊗ₜ[k]
          (e (cubicTwist ζ) (Multiplicative.ofAdd 1, 1) ⊗ₜ[k]
            e (cubicTwist ζ) (Multiplicative.ofAdd 2, 1))) =
      ((ζ⁻¹ : kˣ) : k) • (e (cubicTwist ζ) (Multiplicative.ofAdd 1, 1) ⊗ₜ[k]
        (e (cubicTwist ζ) (Multiplicative.ofAdd 1, 1) ⊗ₜ[k]
          e (cubicTwist ζ) (Multiplicative.ofAdd 2, 1))) := by
  have h1 : (1 : ZMod 3).val = 1 := rfl
  have h2 : (2 : ZMod 3).val = 2 := rfl
  rw [associator_mul_e (cubicTwist_isNormalized ζ)]
  simp [cubicTwist, h1, h2]

/-- For the cyclic group of order three and the normalised map `cubicTwist ζ`, the pentagon
identity of the associator holds exactly when `ζ ^ 3 = 1`, that is when `cubicTwist ζ` is a
3-cocycle. -/
theorem associator_pentagon_cubicTwist_iff (ζ : kˣ) :
    IsPentagon (cubicTwist ζ) (associator (cubicTwist ζ)) ↔ ζ ^ 3 = 1 := by
  rw [associator_pentagon_iff (cubicTwist_isNormalized ζ), cubicTwist_isMulCocycle₃OnProd_iff]

/-- Value. `β · e(t, 1) = ζ e(t, 1)`. -/
theorem beta_mul_e_cubicTwist (ζ : kˣ) :
    mul (cubicTwist ζ) (beta (cubicTwist ζ)) (e (cubicTwist ζ) (Multiplicative.ofAdd 1, 1)) =
      (ζ : k) • e (cubicTwist ζ) (Multiplicative.ofAdd 1, 1) := by
  have h1 : (1 : ZMod 3).val = 1 := rfl
  rw [beta_mul_e (cubicTwist_isNormalized ζ)]
  simp [cubicTwist, h1]

/-- Value. `S e(t, t²) = (ζ² ζ²)⁻¹ e(t², t)`, which is `ζ⁻¹ e(t², t)` for a cube root of
unity. -/
theorem antipode_cubicTwist (ζ : kˣ) :
    antipode (cubicTwist ζ) (e (cubicTwist ζ) (Multiplicative.ofAdd 1, Multiplicative.ofAdd 2)) =
      (((ζ ^ 2 * ζ ^ 2)⁻¹ : kˣ) : k) •
        e (cubicTwist ζ) (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) := by
  rw [antipode_e, theta_cubicTwist, gamma_cubicTwist]
  rfl

/-- For the cyclic group of order three, a cube root of unity `ζ` and the cocycle
`cubicTwist ζ`, the coproduct of the twisted double is multiplicative. -/
theorem comul_mul_cubicTwist (ζ : kˣ) (hζ : ζ ^ 3 = 1)
    (x y : TwistedQuantumDouble k (Multiplicative (ZMod 3)) (cubicTwist ζ)) :
    comul (cubicTwist ζ) (mul (cubicTwist ζ) x y) =
      mul₂ (cubicTwist ζ) (comul (cubicTwist ζ) x) (comul (cubicTwist ζ) y) :=
  comul_mul (cubicTwist_isMulCocycle₃OnProd ζ hζ) x y

/-- For a cube root of unity `ζ` and the cocycle `cubicTwist ζ` the coproduct is
quasi-coassociative with the associator. -/
theorem comul_quasi_coassoc_cubicTwist (ζ : kˣ) (hζ : ζ ^ 3 = 1)
    (x : TwistedQuantumDouble k (Multiplicative (ZMod 3)) (cubicTwist ζ)) :
    mul₃ (cubicTwist ζ) ((comul (cubicTwist ζ)).lTensor _ (comul (cubicTwist ζ) x))
        (associator (cubicTwist ζ)) =
      mul₃ (cubicTwist ζ) (associator (cubicTwist ζ))
        (TensorProduct.assoc k _ _ _
          ((comul (cubicTwist ζ)).rTensor _ (comul (cubicTwist ζ) x))) := by
  rw [comul_quasi_coassoc (cubicTwist_isNormalized ζ) (cubicTwist_isMulCocycle₃OnProd ζ hζ)]

/-- For every `ζ`, `R Δ(x) = Δ^op(x) R` in the double twisted by `cubicTwist ζ`. -/
theorem rMatrix_mul_comul_cubicTwist (ζ : kˣ)
    (x : TwistedQuantumDouble k (Multiplicative (ZMod 3)) (cubicTwist ζ)) :
    mul₂ (cubicTwist ζ) (rMatrix (cubicTwist ζ)) (comul (cubicTwist ζ) x) =
      mul₂ (cubicTwist ζ) (TensorProduct.comm k _ _ (comul (cubicTwist ζ) x))
        (rMatrix (cubicTwist ζ)) := by
  rw [rMatrix_mul_comul (cubicTwist_isNormalized ζ)]

/-- For a cube root of unity `ζ` and the cocycle `cubicTwist ζ`, the antipode axioms
`∑ S(x₁) x₂ = ε(x) 1` and `∑ x₁ β S(x₂) = ε(x) β`. -/
theorem antipode_mul_comul_cubicTwist (ζ : kˣ) (hζ : ζ ^ 3 = 1)
    (x : TwistedQuantumDouble k (Multiplicative (ZMod 3)) (cubicTwist ζ)) :
    TensorProduct.lift (mul (cubicTwist ζ))
        ((antipode (cubicTwist ζ)).rTensor _ (comul (cubicTwist ζ) x)) =
      counit (cubicTwist ζ) x • unit (cubicTwist ζ) ∧
    TensorProduct.lift ((mul (cubicTwist ζ)).compl₂
        ((mul (cubicTwist ζ) (beta (cubicTwist ζ))).comp (antipode (cubicTwist ζ))))
        (comul (cubicTwist ζ) x) = counit (cubicTwist ζ) x • beta (cubicTwist ζ) := by
  rw [antipode_mul_comul (cubicTwist_isNormalized ζ) (cubicTwist_isMulCocycle₃OnProd ζ hζ),
    comul_beta_antipode (cubicTwist_isNormalized ζ) (cubicTwist_isMulCocycle₃OnProd ζ hζ)]
  exact ⟨rfl, rfl⟩

end CubicTwist

/-! ### The underlying module -/

section Dual

variable {k : Type*} {G : Type*} [CommRing k] (ω : G × G × G → kˣ)

/-- The functional `δ_g` on the group algebra: the coefficient of `g`. -/
noncomputable def delta (g : G) : Module.Dual k (MonoidAlgebra k G) :=
  Finsupp.lapply g ∘ₗ (MonoidAlgebra.coeffLinearEquiv (M := G) (S := k) k).toLinearMap

/-- `δ_g` is `1` on the group element `g` and `0` on the others. -/
theorem delta_single [DecidableEq G] (g h : G) (r : k) :
    delta g (MonoidAlgebra.single h r) = if g = h then r else 0 := by
  simp [delta, Finsupp.single_apply, eq_comm]

/-- The identification of `D^ω G` with `(kG)* ⊗ kG` takes `e(g, x)` to `δ_g ⊗ x`: the first
coordinate is the functional, the second the group element. -/
theorem dualTensorEquiv_e [Finite G] (g x : G) :
    dualTensorEquiv ω (e ω (g, x)) = delta g ⊗ₜ[k] MonoidAlgebra.single x 1 := by
  classical
  change (TensorProduct.congr _ _)
    ((finsuppTensorFinsupp' k G G).symm (Finsupp.single (g, x) 1)) = _
  rw [finsuppTensorFinsupp'_symm_single_eq_single_one_tmul, TensorProduct.congr_tmul]
  congr 1
  · refine LinearMap.ext fun y => ?_
    simp [delta, Pi.single_apply, eq_comm]

/-- The preimage of `δ_g ⊗ x` under the identification is `e(g, x)`. -/
theorem dualTensorEquiv_symm_tmul [Finite G] (g x : G) :
    (dualTensorEquiv ω).symm (delta g ⊗ₜ[k] MonoidAlgebra.single x 1) = e ω (g, x) := by
  rw [LinearEquiv.symm_apply_eq, dualTensorEquiv_e]

/-- Through the identification the product of `D^ω G` is given on `(kG)* ⊗ kG` by
`(δ_g ⊗ x)(δ_h ⊗ y) = [g = x h x⁻¹] θ_g(x, y) δ_g ⊗ xy`: the first factor carries the functions
on `G`, the second the group elements. -/
theorem mul_dualTensorEquiv_symm [Group G] [DecidableEq G] [Finite G] (g x h y : G) :
    mul ω ((dualTensorEquiv ω).symm (delta g ⊗ₜ[k] MonoidAlgebra.single x 1))
        ((dualTensorEquiv ω).symm (delta h ⊗ₜ[k] MonoidAlgebra.single y 1)) =
      if g = x * h * x⁻¹ then (theta ω g x y : k) •
        (dualTensorEquiv ω).symm (delta g ⊗ₜ[k] MonoidAlgebra.single (x * y) 1) else 0 := by
  simp only [dualTensorEquiv_symm_tmul, mul_e]

/-- In the first factor the product is that of the functions on `G`: the elements `δ_g ⊗ 1`
are orthogonal idempotents, for a normalised `ω`. -/
theorem mul_dualTensorEquiv_symm_tmul_one [Group G] [DecidableEq G] [Finite G]
    (hω : IsNormalized ω) (g h : G) :
    mul ω ((dualTensorEquiv ω).symm (delta g ⊗ₜ[k] 1))
        ((dualTensorEquiv ω).symm (delta h ⊗ₜ[k] 1)) =
      if g = h then (dualTensorEquiv ω).symm (delta g ⊗ₜ[k] 1) else 0 := by
  simp only [MonoidAlgebra.one_def, dualTensorEquiv_symm_tmul, e_one_mul_e hω]
  split_ifs with h' <;> simp [h']

/-- The unit of `D^ω G` is `1 ⊗ 1`: the constant function `1 = ∑_g δ_g` in the first factor and
the identity of the group algebra in the second. -/
theorem dualTensorEquiv_unit [Group G] [Fintype G] :
    dualTensorEquiv ω (unit ω) = (∑ g : G, delta g) ⊗ₜ[k] 1 := by
  simp only [unit, map_sum, dualTensorEquiv_e, MonoidAlgebra.one_def, TensorProduct.sum_tmul]

/-- The counit of `D^ω G` evaluates the function at the identity: `ε(δ_g ⊗ x) = [g = 1]`. -/
theorem counit_dualTensorEquiv_symm [Group G] [DecidableEq G] [Finite G] (g x : G) :
    counit ω ((dualTensorEquiv ω).symm (delta g ⊗ₜ[k] MonoidAlgebra.single x 1)) =
      if g = 1 then 1 else 0 := by
  rw [dualTensorEquiv_symm_tmul, counit_e]

end Dual

end TwistedQuantumDouble.Sanity
