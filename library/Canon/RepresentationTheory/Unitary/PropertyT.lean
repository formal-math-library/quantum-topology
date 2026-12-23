import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Canon.RepresentationTheory.Lie.GKModule
import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Matrix.Basis
import Mathlib.Topology.Algebra.Group.Matrix

open Matrix

universe u

/-- `1_G` is isolated in the part of the unitary dual `Ĝ` (Fell topology) cut out by `S`: for some
compact `Q ⊆ G`, `ε > 0`, every irreducible unitary `π` in `S` with a unit vector `v`,
`‖π(g)v - v‖ < ε` on `Q` (a basic neighbourhood of `1_G`), fixes some `v ≠ 0`, i.e. is `1_G`.
See more: clay-harmonic-analysis-trace-formula, p. 662, prose.
Catalogue: nt-def-kazhdan-s-property-t. -/
def TrivialRepresentationIsolated (G : Type u) [Group G] [TopologicalSpace G]
    (S : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      (G →* unitary (H →L[ℂ] H)) → Prop) : Prop :=
  ∃ Q : Set G, IsCompact Q ∧ ∃ ε > (0 : ℝ), ∀ (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : G →* unitary (H →L[ℂ] H)), S H π →
    (∀ v, Continuous fun g => (π g : H →L[ℂ] H) v) → Nontrivial H →
    (∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ g, ∀ v ∈ W, (π g : H →L[ℂ] H) v ∈ W) →
      W = ⊥ ∨ W = ⊤) →
    (∃ v : H, ‖v‖ = 1 ∧ ∀ g ∈ Q, ‖(π g : H →L[ℂ] H) v - v‖ < ε) →
    ∃ v : H, v ≠ 0 ∧ ∀ g, (π g : H →L[ℂ] H) v = v

/-- Kazhdan's property (T): the trivial representation is an isolated point of the unitary dual
`Ĝ`.
See more: clay-harmonic-analysis-trace-formula, p. 662.
Catalogue: nt-def-kazhdan-s-property-t. -/
def HasPropertyT (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  TrivialRepresentationIsolated G fun _ _ _ _ _ => True

namespace Matrix

set_option hygiene false in
/-- `(n+1) × (n+1)` matrices over `R`. -/
local notation "𝕄" R:max => Matrix (Fin (n + 1)) (Fin (n + 1)) R

/-- The Gram matrix `J` of `f = 2x₁x_{n+1} + x₂² + ⋯ + x_n²` (indices `0, …, n`): `1` at `(0, n)`,
`(n, 0)` and on the diagonal strictly between, `0` elsewhere (`J = (1)` when `n = 0`).
See more: clay-harmonic-analysis-trace-formula, (30)-(31).
Catalogue: nt-def-special-orthogonal-group-so-n-1. -/
def splitLorentzForm (n : ℕ) (R : Type*) [CommRing R] : 𝕄 R :=
  of fun i j => if (i : ℕ) + j = n ∧ (i = 0 ∨ j = 0) ∨ i = j ∧ i ≠ 0 ∧ (i : ℕ) < n then 1 else 0

/-- The special orthogonal group `G = SO_f` of signature `(n,1)`, as a subgroup of `SL_{n+1}(R)`
given by its points `G(R) = {g ∈ SL_{n+1}(R) | gᵗ J g = J}`, `R` commutative (`G` is over `ℤ`,
so over `ℚ`); `G(ℝ) ≅ SO(n,1)`, both components. `n = 0` gives the trivial group `SL₁(R)`.
See more: clay-harmonic-analysis-trace-formula, (30)-(31).
Catalogue: nt-def-special-orthogonal-group-so-n-1. -/
def splitSpecialOrthogonalGroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (SpecialLinearGroup (Fin (n + 1)) R) where
  carrier := {g | (g : 𝕄 R)ᵀ * splitLorentzForm n R * g = splitLorentzForm n R}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_one, transpose_one, one_mul, mul_one]
  mul_mem' {g h} hg hh := by
    have := congrArg (fun X => (h : 𝕄 R)ᵀ * X * h) hg
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul, transpose_mul,
      Matrix.mul_assoc] at this hh ⊢
    rw [this, hh]
  inv_mem' {g} hg := by
    set B : 𝕄 R := ((g⁻¹ : SpecialLinearGroup (Fin (n + 1)) R) : 𝕄 R)
    have h1 : (g : 𝕄 R) * B = 1 := by
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
    simp only [Set.mem_ofPred_eq] at hg ⊢
    calc Bᵀ * splitLorentzForm n R * B = Bᵀ * ((g : 𝕄 R)ᵀ * splitLorentzForm n R * g) * B := by
          rw [hg]
      _ = ((g : 𝕄 R) * B)ᵀ * splitLorentzForm n R * ((g : 𝕄 R) * B) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [transpose_one, one_mul, mul_one]

namespace splitSpecialOrthogonalGroup

variable (n : ℕ)

set_option hygiene false in
/-- Continuous functions on `G(ℝ)`. -/
local notation "𝒞" => C(splitSpecialOrthogonalGroup n ℝ, ℂ)

/-- The split torus `A(ℝ) = {diag(a, I_{n-1}, a⁻¹) | a ∈ ℝˣ}` of `G(ℝ)`.
See more: clay-harmonic-analysis-trace-formula, (32)-(34).
Catalogue: nt-con-langlands-decomposition-3. -/
def splitTorus : Subgroup (splitSpecialOrthogonalGroup n ℝ) :=
  .closure {g | ∃ a : ℝˣ, (g : 𝕄 ℝ) =
    diagonal fun i => if i = 0 then (a : ℝ) else if i = Fin.last n then ↑a⁻¹ else 1}

/-- The unipotent radical `N(ℝ)`: rows `(1, -uᵗ, -⟨u,u⟩/2)`, `(0, I_{n-1}, u)`, `(0, 0, 1)`.
See more: clay-harmonic-analysis-trace-formula, (32)-(34).
Catalogue: nt-con-langlands-decomposition-3. -/
def unipotentRadical : Subgroup (splitSpecialOrthogonalGroup n ℝ) :=
  .closure {g | ∃ u : Fin (n + 1) → ℝ, u 0 = 0 ∧ u (Fin.last n) = 0 ∧ (g : 𝕄 ℝ) =
    1 - vecMulVec (Pi.single 0 1) u + vecMulVec u (Pi.single (Fin.last n) 1) -
      (u ⬝ᵥ u / 2) • single 0 (Fin.last n) 1}

/-- `M(ℝ) = {diag(1, h, 1)} ≅ SO(n-1)`: the `g ∈ G(ℝ)` equal to `1` off the middle block (so
`hᵗh = I_{n-1}`, `det h = 1`; the source's `h ∈ O(n-1)` with `det h = -1` is not in `SO_f`).
See more: clay-harmonic-analysis-trace-formula, (32)-(34).
Catalogue: nt-con-langlands-decomposition-3. -/
def anisotropicLevi : Subgroup (splitSpecialOrthogonalGroup n ℝ) :=
  .closure {g | ∀ i j : Fin (n + 1), (i = 0 ∨ i = Fin.last n ∨ j = 0 ∨ j = Fin.last n) →
    (g : 𝕄 ℝ) i j = (1 : 𝕄 ℝ) i j}

/-- The minimal parabolic `P(ℝ) = M(ℝ)A(ℝ)N(ℝ)`, Levi factor `MA`, unipotent radical `N`.
See more: clay-harmonic-analysis-trace-formula, (32)-(34).
Catalogue: nt-con-langlands-decomposition-3. -/
def minimalParabolic : Subgroup (splitSpecialOrthogonalGroup n ℝ) :=
  anisotropicLevi n ⊔ splitTorus n ⊔ unipotentRadical n

/-- The maximal compact subgroup `K = G(ℝ) ∩ O(n+1) ≅ S(O(n) × O(1))`.
See more: clay-harmonic-analysis-trace-formula, (35).
Catalogue: nt-con-spherical-principal-series-representation. -/
def maximalCompact : Subgroup (splitSpecialOrthogonalGroup n ℝ) :=
  .closure {g | (g : 𝕄 ℝ)ᵀ * g = 1}

/-- The exponent `ρ_n = (n - 1)/2` attached to the action of `A` on `Lie N`.
See more: clay-harmonic-analysis-trace-formula, (35).
Catalogue: nt-con-spherical-principal-series-representation. -/
noncomputable def rho : ℝ := ((n : ℝ) - 1) / 2

/-- `Ind_{MAN}^{G(ℝ)}(1_M ⊗ |a|^s)`, normalised: continuous `f`, `f(m a u g) = |a|^{s+ρ_n} f(g)`.
See more: clay-harmonic-analysis-trace-formula, (35).
Catalogue: nt-con-spherical-principal-series-representation. -/
noncomputable def principalSeriesSpace (s : ℂ) : Submodule ℂ 𝒞 where
  carrier := {f | ∀ m ∈ anisotropicLevi n, ∀ a ∈ splitTorus n, ∀ u ∈ unipotentRadical n, ∀ g,
    f (m * a * u * g) = ((|(a : 𝕄 ℝ) 0 0| : ℝ) : ℂ) ^ (s + rho n) * f g}
  add_mem' {f₁ f₂} h₁ h₂ := by
    intro m hm a ha u hu g
    simp only [ContinuousMap.add_apply, h₁ m hm a ha u hu g, h₂ m hm a ha u hu g, mul_add]
  zero_mem' := by intro m _ a _ u _ g; simp only [ContinuousMap.zero_apply, mul_zero]
  smul_mem' c f hf := by
    intro m hm a ha u hu g
    simp only [ContinuousMap.smul_apply, hf m hm a ha u hu g, smul_eq_mul, mul_left_comm]

/-- The right regular representation `(x · f)(g) = f(g x)` of `G(ℝ)` on `C(G(ℝ), ℂ)`.
See more: clay-harmonic-analysis-trace-formula, (35).
Catalogue: nt-con-spherical-principal-series-representation. -/
noncomputable def rightRegular : Representation ℂ (splitSpecialOrthogonalGroup n ℝ) 𝒞 where
  toFun x := { toFun f := f.comp (.mulRight x), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  map_one' := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.comp_apply,
      ContinuousMap.coe_mulRight, mul_one, Module.End.one_apply]
  map_mul' _ _ := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.comp_apply,
      ContinuousMap.coe_mulRight, Module.End.mul_apply, ContinuousMap.comp_assoc, mul_assoc]

/-- The principal series `π_s`: `G(ℝ)` acting on `principalSeriesSpace n s` by right translation.
See more: clay-harmonic-analysis-trace-formula, (35).
Catalogue: nt-con-spherical-principal-series-representation. -/
noncomputable def principalSeries (s : ℂ) :=
  (rightRegular n).subrepresentation (principalSeriesSpace n s) fun x f hf m hm a ha u hu g => by
    simpa only [rightRegular, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mul_assoc, ContinuousMap.comp_apply, ContinuousMap.coe_mulRight] using
      hf m hm a ha u hu (g * x)

/-- The closed `G(ℝ)`-subrepresentation generated by the `K`-fixed vectors of `π_s`.
See more: clay-harmonic-analysis-trace-formula, (35).
Catalogue: nt-con-spherical-principal-series-representation. -/
noncomputable def sphericalSpan (s : ℂ) : Submodule ℂ 𝒞 :=
  sInf {U | (∀ g, U ≤ U.comap (rightRegular n g)) ∧ IsClosed (U : Set 𝒞) ∧
    ∀ f ∈ principalSeriesSpace n s, (∀ k ∈ maximalCompact n, rightRegular n k f = f) → f ∈ U}

/-- The largest closed `G(ℝ)`-subrepresentation of `sphericalSpan n s` with no `K`-fixed vector.
See more: clay-harmonic-analysis-trace-formula, (35).
Catalogue: nt-con-spherical-principal-series-representation. -/
noncomputable def sphericalRadical (s : ℂ) : Submodule ℂ 𝒞 :=
  sSup {U | U ≤ sphericalSpan n s ∧ (∀ g, U ≤ U.comap (rightRegular n g)) ∧
    IsClosed (U : Set 𝒞) ∧ ∀ f ∈ U, (∀ k ∈ maximalCompact n, rightRegular n k f = f) → f = 0}

/-- The spherical principal series: the spherical constituent `sphericalSpan / sphericalRadical`
of `π_s` (all of `π_s` if irreducible), as the image of `sphericalSpan` in `C(G(ℝ), ℂ) / radical`.
See more: clay-harmonic-analysis-trace-formula, (35).
Catalogue: nt-con-spherical-principal-series-representation. -/
noncomputable def sphericalPrincipalSeries (s : ℂ) :=
  Representation.subrepresentation ((rightRegular n).quotient (sphericalRadical n s) fun g => by
      unfold sphericalRadical
      exact sSup_le fun U hU => (hU.2.1 g).trans (Submodule.comap_mono (le_sSup hU)))
    ((sphericalSpan n s).map (sphericalRadical n s).mkQ) fun g x hx => by
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨_, Submodule.mem_sInf.2 fun U hU =>
      hU.1 g (Submodule.mem_sInf.1 hv U hU), rfl⟩)

end splitSpecialOrthogonalGroup

end Matrix
