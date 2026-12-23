import Canon.AlgebraicTopology.Spectrum.StableStem
import Canon.RepresentationTheory.GeometricLanglands.Hitchin.LocalHitchin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.LinearCombination

open MvPolynomial HamiltonianInduction

namespace LocalHitchinSanity

/-- The standard Poisson bracket `{f, g} = ∂ₓf ∂_yg - ∂_yf ∂ₓg` on `ℚ[x, y]`, `x = X 0`,
`y = X 1`. -/
noncomputable def planeBracket :
    MvPolynomial (Fin 2) ℚ →ₗ[ℚ] MvPolynomial (Fin 2) ℚ →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
  LinearMap.mk₂ ℚ (fun f g => pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g)
    (fun f f' g => by simp only [map_add]; ring)
    (fun c f g => by
      rw [Derivation.map_smul, Derivation.map_smul, smul_mul_assoc, smul_mul_assoc, smul_sub])
    (fun f g g' => by simp only [map_add]; ring)
    (fun c f g => by
      rw [Derivation.map_smul, Derivation.map_smul, mul_smul_comm, mul_smul_comm, smul_sub])

/-- The line `x = 0` is co-isotropic in the symplectic plane, though `(x)` is not a Poisson
ideal (`{x, y} = 1 ∉ (x)`).
Catalogue: rt-def-co-isotropic-submanifold. -/
theorem isCoisotropic_span_X_zero : (Ideal.span {X 0}).IsCoisotropic planeBracket := by
  intro a ha b hb
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  refine Ideal.mem_span_singleton'.2
    ⟨(pderiv 0 f * X 0 + f) * pderiv 1 g - pderiv 1 f * (pderiv 0 g * X 0 + g), ?_⟩
  simp only [Fin.isValue, planeBracket, LinearMap.mk₂_apply, Derivation.leibniz, pderiv_X,
    Pi.single_eq_same, smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true,
    Pi.single_eq_of_ne, mul_zero, zero_add]
  ring

/-- The origin `(x, y)` of the symplectic plane is not co-isotropic: `{x, y} = 1`.
Catalogue: rt-def-co-isotropic-submanifold. -/
theorem not_isCoisotropic_span_X_X :
    ¬ (Ideal.span {X 0, X 1}).IsCoisotropic planeBracket := by
  intro h
  have h1 := h (X 0) (Ideal.subset_span (Set.mem_insert _ _)) (X 1)
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hb : planeBracket (X 0) (X 1) = 1 := by
    simp only [planeBracket, Fin.isValue, LinearMap.mk₂_apply, pderiv_X, Pi.single_eq_same,
      mul_one, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, one_ne_zero, mul_zero,
      sub_zero]
  rw [hb] at h1
  have hle : Ideal.span {X 0, X 1} ≤
      RingHom.ker (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ) := by
    rw [Ideal.span_le]
    intro p hp
    rcases hp with rfl | rfl <;>
      simp only [Fin.isValue, SetLike.mem_coe, RingHom.mem_ker, constantCoeff_X]
  simpa only [RingHom.mem_ker, map_one, one_ne_zero] using hle h1

section HamiltonianInduction

variable {G S 𝔤d 𝔥d : Type*} [Group G] (H : Subgroup G) [MulAction H S] [MulAction G 𝔤d]
  [MulAction H 𝔥d] (μ : S →[H] 𝔥d) (res : 𝔤d →[H] 𝔥d)

/-- The embedding `L → M = h-ind^G_H(S)` is injective.
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
theorem toSpace_injective : Function.Injective (toSpace H μ res) := by
  intro ℓ ℓ' e
  have := Quotient.exact' e
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at this
  obtain ⟨h, hh⟩ := this
  rw [Prod.smul_mk, Prod.mk.injEq] at hh
  have h1 : h = 1 := by
    have := hh.2
    rw [Subgroup.smul_def, smul_eq_mul, mul_one] at this
    exact Subtype.ext this
  subst h1
  rw [← hh.1, one_smul]

/-- `L` lies over the identity coset: `toCosets ∘ toSpace` is constant at `H·1`.
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
theorem toCosets_toSpace (ℓ : fiberProduct H μ res) :
    toCosets H μ res (toSpace H μ res ℓ) = Quotient.mk'' (1 : G) :=
  rfl

/-- The image of `L → M` is exactly the fibre of the bundle map `M → H\G` over the identity
coset.
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
theorem range_toSpace :
    Set.range (toSpace H μ res) = toCosets H μ res ⁻¹' {Quotient.mk'' (1 : G)} := by
  ext x
  induction x using Quotient.inductionOn' with
  | h x =>
    refine ⟨fun ⟨ℓ, hℓ⟩ => hℓ ▸ toCosets_toSpace H μ res ℓ, fun hx => ?_⟩
    obtain ⟨h, hh⟩ := Quotient.exact' hx
    have hh : (h : G) * 1 = x.2 := hh
    refine ⟨h⁻¹ • x.1, Quotient.sound' ⟨h⁻¹, Prod.ext rfl ?_⟩⟩
    change ((h⁻¹ : H) : G) * x.2 = 1
    rw [← hh, mul_one, Subgroup.coe_inv, inv_mul_cancel]

/-- The bundle map `M → H\G` is onto when `L` is non-empty.
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
theorem toCosets_surjective_of_nonempty [Nonempty (fiberProduct H μ res)] :
    Function.Surjective (toCosets H μ res) := by
  rintro ⟨g⟩
  exact ⟨Quotient.mk'' (Classical.arbitrary _, g), rfl⟩

/-- `M` is non-empty exactly when `L` is: `M = ∅` when `μ` and `res` have disjoint images.
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
theorem nonempty_space_iff : Nonempty (space H μ res) ↔ ∃ s ξ, μ s = res ξ := by
  refine ⟨fun ⟨x⟩ => ?_, fun ⟨s, ξ, h⟩ => ⟨toSpace H μ res ⟨(s, ξ), h⟩⟩⟩
  induction x using Quotient.inductionOn' with
  | h x => exact ⟨x.1.1.1, x.1.1.2, x.1.2⟩

/-- For `H = G`, every point of `M = h-ind^G_G(S)` lies on the image of `L`
(`h-ind^G_G(S) ≅ L`).
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
theorem toSpace_surjective_top [MulAction (⊤ : Subgroup G) S] [MulAction (⊤ : Subgroup G) 𝔥d]
    (μ : S →[(⊤ : Subgroup G)] 𝔥d) (res : 𝔤d →[(⊤ : Subgroup G)] 𝔥d) :
    Function.Surjective (toSpace (⊤ : Subgroup G) μ res) := by
  intro x
  induction x using Quotient.inductionOn' with
  | h x =>
    let h : (⊤ : Subgroup G) := ⟨x.2⁻¹, trivial⟩
    exact ⟨h • x.1, Quotient.sound' ⟨h, Prod.ext rfl (inv_mul_cancel x.2)⟩⟩

end HamiltonianInduction

/-- `L = S ×_{𝔥*} 𝔤*` is cut out by `μ s = res ξ`: for `H = G = ℤˣ` acting on `ℤ` by
multiplication and `μ = res = id`, `(0, 1) ∉ L`.
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
theorem zero_one_not_mem_fiberProduct :
    ((0, 1) : ℤ × ℤ) ∉
      fiberProduct (⊤ : Subgroup ℤˣ) (MulActionHom.id _ : ℤ →[(⊤ : Subgroup ℤˣ)] ℤ)
        (MulActionHom.id _) :=
  fun h => zero_ne_one (α := ℤ) h

/-- The standard symplectic form `ω((a, b), (c, d)) = ad - bc` on `R²`. -/
def stdSymplectic (R : Type*) [CommRing R] : LinearMap.BilinForm R (R × R) :=
  (LinearMap.mul R R).compl₁₂ (LinearMap.fst R R R) (LinearMap.snd R R R) -
    (LinearMap.mul R R).compl₁₂ (LinearMap.snd R R R) (LinearMap.fst R R R)

/-- The symmetric hyperbolic form `((a, b), (c, d)) ↦ ad + bc` on `R²`. -/
def hypSymmetric (R : Type*) [CommRing R] : LinearMap.BilinForm R (R × R) :=
  (LinearMap.mul R R).compl₁₂ (LinearMap.fst R R R) (LinearMap.snd R R R) +
    (LinearMap.mul R R).compl₁₂ (LinearMap.snd R R R) (LinearMap.fst R R R)

/-- The quadratic form `Q(a, b) = ab` on `R²`. -/
def hypQ (R : Type*) [CommRing R] : QuadraticForm R (R × R) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul R R).compl₁₂ (LinearMap.fst R R R) (LinearMap.snd R R R))

/-- The hyperbolic plane `(𝔽₂², ω)`, `ω` the standard symplectic form, admits the
quadratic refinement `Q(a, b) = ab`.
Catalogue: rt-def-quadratic-refinement-symplectic-form. -/
theorem stdSymplectic_isQuadraticRefinement :
    (stdSymplectic (ZMod 2)).IsQuadraticRefinement (hypQ (ZMod 2)) := by
  refine LinearMap.ext₂ fun x y => ?_
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp only [hypQ, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply,
    LinearMap.compl₁₂_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.mul_apply_apply, stdSymplectic, LinearMap.sub_apply]
  linear_combination (x.2 * y.1) * h2

/-- Over `ℤ`, `Q(a, b) = ab` refines `ad + bc` with the sign `Q(x + y) - Q(x) - Q(y) = +ω(x, y)`.
Catalogue: rt-def-quadratic-refinement-symplectic-form. -/
theorem hypSymmetric_isQuadraticRefinement :
    (hypSymmetric ℤ).IsQuadraticRefinement (hypQ ℤ) := by
  refine LinearMap.ext₂ fun x y => ?_
  simp only [hypQ, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply,
    LinearMap.compl₁₂_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.mul_apply_apply, hypSymmetric]
  ring

/-- The non-alternating form `ω(x, y) = xy` on `𝔽₂` has no quadratic refinement:
`ω(1, 1) = 1` but `polar Q 1 1 = 2 Q(1) = 0`.
Catalogue: rt-def-quadratic-refinement-symplectic-form. -/
theorem not_exists_isQuadraticRefinement_mul :
    ¬ ∃ Q : QuadraticForm (ZMod 2) (ZMod 2),
      LinearMap.BilinForm.IsQuadraticRefinement (LinearMap.mul (ZMod 2) (ZMod 2)) Q := by
  rintro ⟨Q, hQ⟩
  have := congrArg (fun B : LinearMap.BilinForm (ZMod 2) (ZMod 2) => B 1 1) hQ
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
    LinearMap.mul_apply', mul_one] at this
  rw [two_nsmul] at this
  generalize Q 1 = a at this
  revert a
  decide

/-- Degenerate case: the zero quadratic form refines the zero bilinear form, on any module over
any commutative ring.
Catalogue: rt-def-quadratic-refinement-symplectic-form. -/
theorem zero_isQuadraticRefinement {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] :
    (0 : LinearMap.BilinForm R V).IsQuadraticRefinement 0 :=
  LinearMap.ext₂ fun x y => by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, zero_apply,
      sub_zero, LinearMap.zero_apply]

/-- Agreement over `𝔽₂` with `LinearMap.BilinForm.QuadraticRefinement`
(`Canon.AlgebraicTopology.Spectrum.StableStem`, the data form used by `QuadraticMap.arf`): `b`
has a refinement in that sense iff some quadratic form `Q` satisfies `b.IsQuadraticRefinement Q`.
Catalogue: rt-def-quadratic-refinement-symplectic-form. -/
theorem nonempty_quadraticRefinement_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (b : LinearMap.BilinForm (ZMod 2) V) :
    Nonempty b.QuadraticRefinement ↔ ∃ Q, b.IsQuadraticRefinement Q :=
  ⟨fun ⟨q⟩ => ⟨q.toQuadraticForm, q.polarBilin_eq⟩, fun ⟨Q, h⟩ => ⟨⟨Q, h⟩⟩⟩

end LocalHitchinSanity
