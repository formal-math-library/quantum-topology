import Canon.SU2Rep.Cohomology
import Canon.SU2Rep.Witnesses.Representations
import Canon.Lemmas.Gauge.Holonomy.FirstCohomology
import Canon.Lemmas.SU2Rep.Invariants

/-!
# Tests for `h⁰` and `h¹` of `Ad ρ`

Values on explicit representations of the fundamental groups of `S³`, `S¹ × S²`, a lens space,
the quaternion manifold and a connected sum of two copies of `S¹ × S²`; the possible values of
`h⁰` and what they say about `ρ`; vanishing of `h¹` for finite groups and its value for free
groups; explicit crossed homomorphisms, principal and not; invariance under conjugation and under
isomorphisms of groups; agreement with Mathlib's invariants and first group cohomology; the
dimension `3 - h⁰` of the space of principal crossed homomorphisms; free abelian groups, where
`h¹ = n h⁰`, and the torus group, the surface group of genus one, where `h¹ = 2 h⁰`; for the
holonomy representation of a flat connection `A` on a closed connected manifold, the dimensions
`h⁰_A` and `h¹_A` of the cohomology of the covariant derivative complex of `A`.
-/

namespace SU2Rep.CohomologySanity

open Matrix Complex

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-! ### Invariants -/

/-- A matrix is invariant exactly when it lies in `su(2)` and commutes with every `ρ(g)`. -/
theorem mem_invariants_iff_commute (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} :
    X ∈ invariants ρ ↔ X ∈ su2 ∧ ∀ g : Γ, Commute (ρ g).1 X :=
  mem_invariants_iff ρ

/-- For the trivial representation all of `su(2)` is invariant. -/
theorem invariants_one : invariants (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) = su2 := by
  apply invariants_eq_su2_of_central
  intro g
  rw [vecPart_eq_zero_iff]
  exact Or.inl rfl

/-- The values of `intRep` are the powers of `diagI`. -/
theorem intRep_apply (g : Multiplicative ℤ) : intRep g = diagI ^ Multiplicative.toAdd g := rfl

/-- The values of `intRep` commute with the matrix `diag(i, -i)`. -/
theorem intRep_commute (g : Multiplicative ℤ) :
    (intRep g).1 * (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) = !![I, 0; 0, -I] * (intRep g).1 :=
  congrArg Subtype.val ((Commute.refl diagI).zpow_left (Multiplicative.toAdd g)).eq

/-- The matrix `diag(i, -i)` is invariant under the representation of `ℤ` that sends the
generator to `diag(i, -i)`. -/
theorem diag_mem_invariants_intRep :
    (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ) ∈ invariants intRep :=
  (mem_invariants_iff intRep).mpr ⟨diag_mem_su2, intRep_commute⟩

/-- The rotation matrix is not invariant under that representation: it does not commute with
`diag(i, -i)`. -/
theorem rotation_not_mem_invariants_intRep :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∉ invariants intRep := by
  intro h
  have h1 := ((mem_invariants_iff intRep).mp h).2 (Multiplicative.ofAdd 1)
  rw [intRep_gen] at h1
  exact diagI_mul_rotJ_ne h1

/-- The identity matrix commutes with everything but is not invariant: it is not in `su(2)`. -/
theorem one_not_mem_invariants_intRep :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ invariants intRep :=
  fun h => one_not_mem_su2 ((mem_invariants_iff intRep).mp h).1

/-! ### Values of `h⁰` -/

/-- `h⁰ = 3` for the trivial representation of any group. -/
theorem h0_one_eq_three : h0 (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) = 3 :=
  h0_one

/-- `h⁰ = 1` for the representation of `ℤ` that sends the generator to `diag(i, -i)`. -/
theorem h0_intRep : h0 intRep = 1 := by
  apply h0_eq_one_of_commute intRep (g₀ := Multiplicative.ofAdd 1)
  · intro g h
    have := congrArg Subtype.val (congrArg intRep (mul_comm g h))
    rw [map_mul, map_mul] at this
    exact this
  · rw [intRep_gen, Ne, vecPart_eq_zero_iff]
    rintro (h | h)
    · have := congrArg Complex.re (congrFun (congrFun h 0) 0)
      simp [coe_diagI] at this
    · have := congrArg Complex.re (congrFun (congrFun h 0) 0)
      simp [coe_diagI] at this

/-- `h⁰ = 0` for the representation of the free group on two generators by `diag(i, -i)` and the
rotation matrix. -/
theorem h0_freeRep : h0 freeRep = 0 := by
  apply h0_eq_zero_of_not_commute freeRep (g := FreeGroup.of 0) (h := FreeGroup.of 1)
  rw [freeRep_zero, freeRep_one]
  exact diagI_mul_rotJ_ne

/-- `h⁰ = 0` for the representation of the quaternion group of order eight. -/
theorem h0_quatRep : h0 quatRep = 0 := by
  apply h0_eq_zero_of_not_commute quatRep (g := QuaternionGroup.a 1) (h := QuaternionGroup.xa 0)
  rw [quatRep_a_one, quatRep_xa_zero]
  exact diagI_mul_rotJ_ne

/-- `h⁰` only takes the values `0`, `1` and `3`. -/
theorem h0_mem (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : h0 ρ = 0 ∨ h0 ρ = 1 ∨ h0 ρ = 3 :=
  h0_eq_zero_or_one_or_three ρ

/-- `h⁰ = 0` exactly when the image of `ρ` is not abelian. -/
theorem h0_eq_zero_iff_not_commute (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    h0 ρ = 0 ↔ ∃ g h : Γ, ρ g * ρ h ≠ ρ h * ρ g := by
  rw [h0_eq_zero_iff]
  refine exists_congr fun g => exists_congr fun h => not_congr ?_
  exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

/-- `h⁰ = 3` exactly when every `ρ(g)` is one of the central matrices `1` and `-1`. -/
theorem h0_eq_three_iff_central (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    h0 ρ = 3 ↔ ∀ g : Γ, (ρ g).1 = 1 ∨ (ρ g).1 = -1 :=
  h0_eq_three_iff ρ

/-- `h⁰ = 1` exactly when the image of `ρ` is abelian and not central. -/
theorem h0_eq_one_iff_abelian (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    h0 ρ = 1 ↔ (∀ g h : Γ, (ρ g).1 * (ρ h).1 = (ρ h).1 * (ρ g).1) ∧
      ∃ g : Γ, (ρ g).1 ≠ 1 ∧ (ρ g).1 ≠ -1 :=
  h0_eq_one_iff ρ

/-- `h⁰` does not change when `ρ` is conjugated by an element of `SU(2)`. -/
theorem h0_conj_eq (A : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    h0 ((MulAut.conj A).toMonoidHom.comp ρ) = h0 ρ :=
  h0_conj A ρ

/-- `h⁰` does not change under composition with a surjective homomorphism. -/
theorem h0_comp_surjective (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (f : Γ' →* Γ)
    (hf : Function.Surjective f) : h0 (ρ.comp f) = h0 ρ :=
  h0_comp_of_surjective ρ f hf

/-- `h⁰(ρ)` is the dimension of the invariants, in Mathlib's sense, of the representation of `Γ`
on `su(2)` by `g • X = ρ(g) X ρ(g)⁻¹`. -/
theorem h0_eq_finrank_representation_invariants (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    h0 ρ = Module.finrank ℝ (Representation.invariants (adRep ρ)) :=
  h0_eq_finrank_invariants ρ

/-! ### Crossed homomorphisms -/

/-- For the trivial representation the crossed homomorphisms are the additive maps into
`su(2)`. -/
theorem mem_cocycles_one_iff {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} :
    f ∈ cocycles (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) ↔
      (∀ g : Γ, f g ∈ su2) ∧ ∀ g h : Γ, f (g * h) = f g + f h := by
  rw [mem_cocycles_iff]
  simp

/-- For the trivial representation the only principal crossed homomorphism is zero. -/
theorem coboundaries_one : coboundaries (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) = ⊥ := by
  rw [eq_bot_iff]
  rintro f hf
  obtain ⟨X, -, rfl⟩ := (mem_coboundaries_iff _).mp hf
  rw [Submodule.mem_bot]
  funext g
  simp

/-- Principal crossed homomorphisms are crossed homomorphisms. -/
theorem coboundaries_le (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    coboundaries ρ ≤ cocycles ρ :=
  coboundaries_le_cocycles ρ

/-- A function is a principal crossed homomorphism exactly when it is `g ↦ ρ(g) X ρ(g)⁻¹ - X`
for some `X` in `su(2)`. -/
theorem mem_coboundaries_iff_exists (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} :
    f ∈ coboundaries ρ ↔ ∃ X ∈ su2, ∀ g : Γ, f g = (ρ g).1 * X * (ρ g)⁻¹.1 - X := by
  rw [mem_coboundaries_iff]
  exact exists_congr fun X => and_congr_right fun _ => funext_iff

/-- The function `n ↦ ρ(n) X ρ(n)⁻¹ - X`, for `X` the rotation matrix and `ρ` the representation
of `ℤ` generated by `diag(i, -i)`, is a crossed homomorphism. -/
theorem principal_mem_cocycles_intRep :
    (fun n : Multiplicative ℤ =>
      (intRep n).1 * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * (intRep n)⁻¹.1 -
        !![0, 1; -1, 0]) ∈ cocycles intRep :=
  coboundaries_le_cocycles intRep ((mem_coboundaries_iff intRep).mpr ⟨_, rotation_mem_su2, rfl⟩)

/-- The same for the representation of `ℤ` generated by `diag(3/5 + 4/5 i, 3/5 - 4/5 i)`, whose
adjoint action is not an involution. -/
theorem principal_mem_cocycles_intRepZ :
    (fun n : Multiplicative ℤ =>
      (intRepZ n).1 * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * (intRepZ n)⁻¹.1 -
        !![0, 1; -1, 0]) ∈ cocycles intRepZ :=
  coboundaries_le_cocycles intRepZ ((mem_coboundaries_iff intRepZ).mpr ⟨_, rotation_mem_su2, rfl⟩)

/-- That function is a principal crossed homomorphism. -/
theorem principal_mem_coboundaries_intRep :
    (fun n : Multiplicative ℤ =>
      (intRep n).1 * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * (intRep n)⁻¹.1 -
        !![0, 1; -1, 0]) ∈ coboundaries intRep :=
  (mem_coboundaries_iff intRep).mpr ⟨_, rotation_mem_su2, rfl⟩

/-- The function `n ↦ n • diag(i, -i)` is a crossed homomorphism for the representation of `ℤ`
generated by `diag(i, -i)`. -/
theorem translation_mem_cocycles_intRep :
    (fun n : Multiplicative ℤ =>
      ((Multiplicative.toAdd n : ℤ) : ℝ) • (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ)) ∈
        cocycles intRep := by
  rw [mem_cocycles_iff]
  refine ⟨fun g => su2.smul_mem _ diag_mem_su2, fun g h => ?_⟩
  have hc := (conj_eq_iff (intRep g) _).mpr (intRep_commute g)
  rw [mul_smul_comm, smul_mul_assoc, hc, toAdd_mul, Int.cast_add, add_smul]

/-- That crossed homomorphism is not principal. -/
theorem translation_not_mem_coboundaries_intRep :
    (fun n : Multiplicative ℤ =>
      ((Multiplicative.toAdd n : ℤ) : ℝ) • (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ)) ∉
        coboundaries intRep := by
  intro h
  obtain ⟨X, -, hX⟩ := (mem_coboundaries_iff intRep).mp h
  have h1 := congrFun (congrFun (congrFun hX (Multiplicative.ofAdd 1)) 0) 0
  have e : (diagI.1 * X * (diagI⁻¹).1 - X) 0 0 = 0 := by
    rw [coe_inv_diagI, coe_diagI]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    ring_nf
    simp
  rw [intRep_gen, e] at h1
  simp at h1

/-- A nonzero constant function is not a crossed homomorphism. -/
theorem const_not_mem_cocycles_intRep :
    (fun _ : Multiplicative ℤ => (!![I, 0; 0, -I] : Matrix (Fin 2) (Fin 2) ℂ)) ∉
      cocycles intRep := by
  intro h
  have h1 := congrFun (congrFun (cocycle_one intRep h) 0) 0
  simp at h1

/-- An additive map whose values are not in `su(2)` is not a crossed homomorphism for the
trivial representation. -/
theorem scalar_not_mem_cocycles_one :
    (fun n : Multiplicative ℤ =>
      ((Multiplicative.toAdd n : ℤ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∉
        cocycles (1 : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ) := by
  intro h
  have h1 := ((mem_cocycles_iff _).mp h).1 (Multiplicative.ofAdd 1)
  rw [toAdd_ofAdd, Int.cast_one, one_smul] at h1
  exact one_not_mem_su2 h1

/-! ### Values of `h¹` -/

/-- `h¹ = 3` for the trivial representation of `ℤ`: the crossed homomorphisms are the additive
maps `ℤ → su(2)`. -/
theorem h1_one_int : h1 (1 : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ) = 3 := by
  rw [h1_int, h0_one]

/-- `h¹ = 1` for the representation of `ℤ` that sends the generator to `diag(i, -i)`. -/
theorem h1_intRep : h1 intRep = 1 := by
  rw [h1_int, h0_intRep]

/-- `h¹ = h⁰` for every representation of `ℤ`. -/
theorem h1_eq_h0_int (ρ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ) : h1 ρ = h0 ρ :=
  h1_int ρ

/-- `h¹ = 3` for the representation of the free group on two generators by `diag(i, -i)` and the
rotation matrix. -/
theorem h1_freeRep : h1 freeRep = 3 := by
  have h := h1_add_three_free freeRep
  rw [h0_freeRep, Fintype.card_fin] at h
  omega

/-- For a representation of the free group on `n` generators, `h¹ + 3 = 3 n + h⁰`. -/
theorem h1_add_three_eq_free (n : ℕ) (ρ : FreeGroup (Fin n) →* specialUnitaryGroup (Fin 2) ℂ) :
    h1 ρ + 3 = 3 * n + h0 ρ := by
  have h := h1_add_three_free ρ
  rwa [Fintype.card_fin] at h

/-- `h¹ = 0` for every representation of a finite group. -/
theorem h1_eq_zero_finite [Finite Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : h1 ρ = 0 :=
  h1_eq_zero_of_finite ρ

/-- `h¹ = 0` for the representation of the quaternion group of order eight. -/
theorem h1_quatRep : h1 quatRep = 0 :=
  h1_eq_zero_of_finite quatRep

/-- `h¹ = 0` for the inclusion of the cyclic group of order four generated by `diag(i, -i)`. -/
theorem h1_cyclicFour : h1 cyclicFour.subtype = 0 :=
  haveI := finite_cyclicFour
  h1_eq_zero_of_finite cyclicFour.subtype

/-- When the space of crossed homomorphisms is finite-dimensional,
`h¹ + 3 = dim Z¹ + h⁰`. -/
theorem h1_add_three_eq (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) [Module.Finite ℝ (cocycles ρ)] :
    h1 ρ + 3 = Module.finrank ℝ (cocycles ρ) + h0 ρ :=
  h1_add_three ρ

/-- `dim B¹ = dim su(2) - h⁰`: the space of principal crossed homomorphisms, the tangent space of
the orbit of `ρ` under conjugation, has dimension `3 - h⁰(ρ)`. -/
theorem finrank_coboundaries_add_h0_eq (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Module.finrank ℝ (coboundaries ρ) + h0 ρ = 3 :=
  finrank_coboundaries_add_h0 ρ

/-- `h¹` does not change when `ρ` is conjugated by an element of `SU(2)`. -/
theorem h1_conj_eq (A : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    h1 ((MulAut.conj A).toMonoidHom.comp ρ) = h1 ρ :=
  h1_conj A ρ

/-- `h¹` does not change under composition with an isomorphism of groups. -/
theorem h1_comp_mulEquiv (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (e : Γ' ≃* Γ) :
    h1 (ρ.comp e.toMonoidHom) = h1 ρ :=
  h1_comp_equiv ρ e

/-- `h¹(ρ)` is the dimension of the first group cohomology, in Mathlib's sense, of the
representation of the group on `su(2)` by `g • X = ρ(g) X ρ(g)⁻¹`. -/
theorem h1_eq_finrank_groupCohomology_H1 {G : Type} [Group G]
    (ρ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    h1 ρ = Module.finrank ℝ (groupCohomology.H1 (Rep.of (adRep ρ))) :=
  h1_eq_finrank_H1 ρ

/-! ### Finitely generated groups -/

/-- For a finitely generated group the first cohomology with coefficients in `su(2)` twisted by
`Ad ρ` is finite-dimensional, so that `h¹(ρ)` is its dimension. -/
theorem finite_h1_of_fg [Group.FG Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Module.Finite ℝ (cocycles ρ ⧸ (coboundaries ρ).submoduleOf (cocycles ρ)) := by
  have := finite_cocycles ρ
  infer_instance

/-- For a finitely generated group, `h¹ + 3 = dim Z¹ + h⁰`, where `Z¹` is the space of crossed
homomorphisms. -/
theorem h1_add_three_eq_of_fg [Group.FG Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    h1 ρ + 3 = Module.finrank ℝ (cocycles ρ) + h0 ρ :=
  h1_add_three_of_fg ρ

/-- For a group generated by `n` elements, `-3 ≤ h¹ - h⁰ ≤ 3 n - 3`. -/
theorem h1_sub_h0_mem_Icc {n : ℕ} {s : Fin n → Γ} (hs : Subgroup.closure (Set.range s) = ⊤)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    (h1 ρ : ℤ) - (h0 ρ : ℤ) ∈ Set.Icc (-3 : ℤ) (3 * (n : ℤ) - 3) :=
  ⟨neg_three_le_h1_sub_h0 ρ, h1_sub_h0_le_of_closure_eq_top ρ hs⟩

/-! ### Free abelian groups and the torus -/

/-- For the free abelian group `ℤⁿ`, `h¹(ρ) = n h⁰(ρ)` for every representation `ρ`. -/
theorem h1_freeAbelian_eq_mul_h0 {n : ℕ}
    (ρ : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ) :
    h1 ρ = n * h0 ρ := by
  by_cases hz : ∀ g, vecPart (ρ g).1 = 0
  · rw [h1_eq_h1_one_of_central hz, h1_one_freeAbelian, h0_eq_three_of_central ρ hz, mul_comm]
  · push Not at hz
    obtain ⟨g₀, h₀⟩ := hz
    have hab : ∀ g h : Multiplicative (Fin n → ℤ), (ρ g).1 * (ρ h).1 = (ρ h).1 * (ρ g).1 := by
      intro g h
      have := congrArg Subtype.val (show ρ g * ρ h = ρ h * ρ g by
        rw [← map_mul, ← map_mul, mul_comm])
      simpa using this
    rw [h1_freeAbelian_of_vecPart_ne_zero ρ h₀, h0_eq_one_of_commute ρ hab h₀, mul_one]

/-- The torus group `ℤ²`, the fundamental group of the closed surface of genus one: `h¹ = 2 h⁰`
for every representation. This is the case `p = 1` of the formula
`dim H¹ = (2 p - 2) dim G + 2 dim H⁰` for the fundamental group of a closed orientable surface of
genus `p`. -/
theorem h1_eq_two_mul_h0_torus
    (ρ : Multiplicative (Fin 2 → ℤ) →* specialUnitaryGroup (Fin 2) ℂ) : h1 ρ = 2 * h0 ρ := by
  simpa using h1_freeAbelian_eq_mul_h0 ρ

/-! ### Flat connections -/

section FlatConnection

open scoped Manifold ContDiff Matrix.Norms.L2Operator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {A : Gauge.Connection I M (specialUnitaryGroup (Fin 2) ℂ)} {x₀ : M}
  {ρ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ}

/-- If `ρ` is the holonomy representation of a flat connection `A` on a closed connected manifold,
then `h⁰(ρ)` is the dimension `h⁰_A` of the cohomology of degree zero of the covariant derivative
complex of `A`. -/
theorem h0_eq_finrank_twistedCohomology_zero (hA : A.IsFlat) (hρ : A.HasHolonomy x₀ ρ) :
    h0 ρ = Module.finrank ℝ (A.twistedCohomology 0) :=
  (FurtherNotions.FlatCohomology.finrank_twistedCohomology_zero hA hρ).symm

/-- If `ρ` is the holonomy representation of a flat connection `A` on a closed connected manifold,
then `h¹(ρ)` is the dimension `h¹_A` of the first cohomology of the covariant derivative complex
of `A`. -/
theorem h1_eq_finrank_twistedCohomology_one [T2Space M] (hA : A.IsFlat)
    (hρ : A.HasHolonomy x₀ ρ) : h1 ρ = Module.finrank ℝ (A.twistedCohomology 1) :=
  (FurtherNotions.FlatCohomology.finrank_twistedCohomology_one hA hρ).symm

end FlatConnection

end SU2Rep.CohomologySanity
