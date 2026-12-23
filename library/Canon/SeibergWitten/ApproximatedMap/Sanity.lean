/-
Tests for the approximated Seiberg-Witten map.
-/
import Canon.SeibergWitten.ApproximatedMap
import Canon.Analysis.Normed.Operator.FredholmDetLine.Sanity
import Canon.Lemmas.SeibergWitten.ApproximatedMap

/-!
# Tests for the approximated Seiberg-Witten map

General facts about `SeibergWitten.IsApproximatedMap`, for a map `SW = L + C` of real Hilbert
spaces and a finite-dimensional subspace `V₂` of the target, with `V₁ = L⁻¹(V₂)`:

* the approximated map is the compression of `SW`: `f = pr_{V₂} ∘ SW` on `V₁`, and the error
  `SW v - f v` is orthogonal to `V₂`; where `C` has values in `V₂` the approximation is exact;
* the data determine the approximated map, and one exists exactly when `L + C` has the three
  properties and `V₂` is invariant and transverse to the image of `L`;
* the approximated map is continuous, and it commutes with the actions when `L` does;
* `V₁` is finite-dimensional and `dim V₁ - dim V₂` is the index of `L`:
  `dim V₁ + dim coker L = dim V₂ + dim ker L`.

Examples:

* on the complex numbers with the trivial action, `SW z = z + |z|² (1 + i) z` and the real axis
  `V₂`: the approximated map is `x ↦ x + x³`;
* on the quaternions with `Pin(2)` acting by left multiplication, the cubic map
  `SW x = x + |x|² x` and `V₂` the whole space: the approximated map is `SW`;
* on the real line with the sign representation of `Pin(2)`, where `j` acts by `-1`, the odd
  map `SW x = x + x³`: the approximated map is `SW`;
* on any real Hilbert space, the identity and any finite-dimensional subspace;
* on any real Hilbert space, of any dimension, `SW x = x + sin ⟪e, x⟫ • e` with its nonlinear
  compact part: the approximated map is `v ↦ v + sin ⟪e, v⟫ • pr_{V₂} e`;
* on `ℓ²` the right shift, of index `-1`, and the line of the first basis vector: `V₁ = 0`.

What is not an approximated map: for the real line in the quaternions, which is not invariant;
for the zero subspace when `L = 0`, which is not transverse; for the zero map, whose preimage
of a ball is unbounded; for `x ↦ x + 1` on the quaternions, which is not equivariant; for `x ↦ x + x²` on the real
line with the sign representation, which commutes with the circle and not with `j`; for
`L = C = id` on `ℓ²`, where `C` sends bounded sets to bounded sets and not to relatively compact
ones.

The map `Quaternion.SeibergWittenMap.approx` of the library is an approximated map in the sense
of `SeibergWitten.IsApproximatedMap`: `SeibergWitten.isApproximatedMap_approx`, in the file
`Canon/Lemmas/SeibergWitten/ApproximatedMapLink.lean`.
-/

namespace SeibergWitten

open Quaternion Metric

section General

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {ρ₁ : pin2 →* (H₁ ≃ₗᵢ[ℝ] H₁)} {ρ₂ : pin2 →* (H₂ ≃ₗᵢ[ℝ] H₂)} {L : H₁ →L[ℝ] H₂} {C : H₁ → H₂}
  {V₂ : Submodule ℝ H₂} [FiniteDimensional ℝ V₂]
  {f f' : V₂.comap (L : H₁ →ₗ[ℝ] H₂) → V₂}

/-- **The approximated map is the compression of `SW` to `V₁` and `V₂`**: `f` is the approximated
Seiberg-Witten map exactly when the data are as asked and `f = pr_{V₂} ∘ SW` on `V₁`, because
`L` maps `V₁` into `V₂`. -/
theorem isApproximatedMap_iff_forall_eq_orthogonalProjectionOnto :
    IsApproximatedMap ρ₁ ρ₂ L C V₂ f ↔
      IsSeibergWittenType ρ₁ ρ₂ L C ∧ (∀ g, ∀ v ∈ V₂, ρ₂ g v ∈ V₂) ∧
        V₂ ⊔ LinearMap.range (L : H₁ →ₗ[ℝ] H₂) = ⊤ ∧
        ∀ v : V₂.comap (L : H₁ →ₗ[ℝ] H₂), f v = V₂.orthogonalProjectionOnto (L v + C v) := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun v => ?_)))
  rw [map_add, V₂.orthogonalProjectionOnto_mem_subspace_eq_self ⟨L v, v.2⟩]

/-- **Uniqueness**: the data determine the approximated Seiberg-Witten map. -/
theorem IsApproximatedMap.eq (h : IsApproximatedMap ρ₁ ρ₂ L C V₂ f)
    (h' : IsApproximatedMap ρ₁ ρ₂ L C V₂ f') : f = f' :=
  funext fun v => (h.2.2.2 v).trans (h'.2.2.2 v).symm

/-- **Existence**: there is an approximated Seiberg-Witten map exactly when `L + C` has the three
properties and `V₂` is invariant and transverse to the image of `L`. -/
theorem exists_isApproximatedMap_iff :
    (∃ f, IsApproximatedMap ρ₁ ρ₂ L C V₂ f) ↔
      IsSeibergWittenType ρ₁ ρ₂ L C ∧ (∀ g, ∀ v ∈ V₂, ρ₂ g v ∈ V₂) ∧
        V₂ ⊔ LinearMap.range (L : H₁ →ₗ[ℝ] H₂) = ⊤ :=
  ⟨fun ⟨_, h⟩ => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨_, h.1, h.2.1, h.2.2, fun _ => rfl⟩⟩

/-- **The approximated map is continuous.** -/
theorem IsApproximatedMap.continuous (h : IsApproximatedMap ρ₁ ρ₂ L C V₂ f) : Continuous f := by
  have h2 := (isApproximatedMap_iff_forall_eq_orthogonalProjectionOnto.1 h).2.2.2
  rw [show f = fun v : V₂.comap (L : H₁ →ₗ[ℝ] H₂) => V₂.orthogonalProjectionOnto (L v + C v)
    from funext h2]
  exact V₂.orthogonalProjectionOnto.continuous.comp (h.1.1.1.comp continuous_subtype_val)

/-- **The approximation is exact where `C` has values in `V₂`**: then `f = SW` on `V₁`. -/
theorem IsApproximatedMap.coe_eq_of_mem (h : IsApproximatedMap ρ₁ ρ₂ L C V₂ f)
    (v : V₂.comap (L : H₁ →ₗ[ℝ] H₂)) (hv : C v ∈ V₂) : (f v : H₂) = L v + C v := by
  rw [h.2.2.2 v, Submodule.coe_add,
    V₂.orthogonalProjectionOnto_mem_subspace_eq_self ⟨C v, hv⟩]

/-- **The error of the approximation is orthogonal to `V₂`**: `SW v - f v ⊥ V₂` on `V₁`. -/
theorem IsApproximatedMap.sub_mem_orthogonal (h : IsApproximatedMap ρ₁ ρ₂ L C V₂ f)
    (v : V₂.comap (L : H₁ →ₗ[ℝ] H₂)) : L v + C v - (f v : H₂) ∈ V₂ᗮ := by
  rw [(isApproximatedMap_iff_forall_eq_orthogonalProjectionOnto.1 h).2.2.2 v,
    V₂.coe_orthogonalProjectionOnto_apply]
  exact V₂.sub_starProjection_mem_orthogonal _

/-- **Equivariance.**  If the linear part `L` commutes with the actions, as it does for the
Seiberg-Witten map, then `V₁` is invariant under `Pin(2)` and the approximated map commutes with
the actions. -/
theorem IsApproximatedMap.map_action (h : IsApproximatedMap ρ₁ ρ₂ L C V₂ f)
    (hL : ∀ g x, L (ρ₁ g x) = ρ₂ g (L x)) (g : pin2) (v : V₂.comap (L : H₁ →ₗ[ℝ] H₂)) :
    ∃ hv : ρ₁ g v ∈ V₂.comap (L : H₁ →ₗ[ℝ] H₂), (f ⟨ρ₁ g v, hv⟩ : H₂) = ρ₂ g (f v) := by
  have hmem : ρ₁ g v ∈ V₂.comap (L : H₁ →ₗ[ℝ] H₂) := by
    show L (ρ₁ g v) ∈ V₂
    rw [hL]
    exact h.2.1 g _ v.2
  refine ⟨hmem, ?_⟩
  have h2 := (isApproximatedMap_iff_forall_eq_orthogonalProjectionOnto.1 h).2.2.2
  rw [h2, h2, V₂.coe_orthogonalProjectionOnto_apply, V₂.coe_orthogonalProjectionOnto_apply]
  show V₂.starProjection (L (ρ₁ g v) + C (ρ₁ g v)) = _
  rw [h.1.2.2 g v]
  -- the projection onto an invariant subspace commutes with a linear isometry
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h.2.1 g _ (V₂.starProjection_apply_mem _)) fun u hu => ?_
  have hu' : (ρ₂ g).symm u ∈ V₂ := by
    have := h.2.1 g⁻¹ u hu
    rwa [map_inv] at this
  have h3 := V₂.starProjection_inner_eq_zero (L v + C v) _ hu'
  rwa [← (ρ₂ g).inner_map_map, LinearIsometryEquiv.apply_symm_apply, map_sub] at h3

/-- `V₁ = L⁻¹(V₂)` is finite-dimensional, because `L` is Fredholm. -/
theorem IsApproximatedMap.finiteDimensional_comap (h : IsApproximatedMap ρ₁ ρ₂ L C V₂ f) :
    FiniteDimensional ℝ (V₂.comap (L : H₁ →ₗ[ℝ] H₂)) := by
  have := h.1.1.2.1.finite_ker
  refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_of_fg_inf_ker (L : H₁ →ₗ[ℝ] H₂)
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ V₂)))
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le
      (inf_le_right (a := V₂.comap (L : H₁ →ₗ[ℝ] H₂)) (b := LinearMap.ker (L : H₁ →ₗ[ℝ] H₂))))))

/-- **The dimension count.**  The difference `dim V₁ - dim V₂` is the index of `L`, whatever the
subspace `V₂`: `dim V₁ + dim coker L = dim V₂ + dim ker L`.  This uses that `V₂` is transverse
to the image of `L`. -/
theorem IsApproximatedMap.finrank_comap_add_finrank_quotient_range
    (h : IsApproximatedMap ρ₁ ρ₂ L C V₂ f) :
    Module.finrank ℝ (V₂.comap (L : H₁ →ₗ[ℝ] H₂)) +
        Module.finrank ℝ (H₂ ⧸ LinearMap.range (L : H₁ →ₗ[ℝ] H₂)) =
      Module.finrank ℝ V₂ + Module.finrank ℝ (LinearMap.ker (L : H₁ →ₗ[ℝ] H₂)) := by
  have hV₁ := h.finiteDimensional_comap
  set Lℓ : H₁ →ₗ[ℝ] H₂ := (L : H₁ →ₗ[ℝ] H₂) with hLℓ
  -- the restriction of `L` to `V₁`
  have h1 := LinearMap.finrank_range_add_finrank_ker (Lℓ.domRestrict (V₂.comap Lℓ))
  have hr : LinearMap.range (Lℓ.domRestrict (V₂.comap Lℓ)) = LinearMap.range Lℓ ⊓ V₂ := by
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq]
  have hk : Module.finrank ℝ (LinearMap.ker (Lℓ.domRestrict (V₂.comap Lℓ))) =
      Module.finrank ℝ (LinearMap.ker Lℓ) := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.comapSubtypeEquivOfLe
      (fun x hx => by
        show Lℓ x ∈ V₂
        rw [LinearMap.mem_ker.1 hx]
        exact V₂.zero_mem)).finrank_eq
  -- the quotient map on `V₂`
  have h2 := LinearMap.finrank_range_add_finrank_ker
    ((LinearMap.range Lℓ).mkQ ∘ₗ V₂.subtype)
  have hr2 : LinearMap.range ((LinearMap.range Lℓ).mkQ ∘ₗ V₂.subtype) = ⊤ := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_mkQ_eq_top, sup_comm]
    exact h.2.2.1
  have hk2 : Module.finrank ℝ (LinearMap.ker ((LinearMap.range Lℓ).mkQ ∘ₗ V₂.subtype)) =
      Module.finrank ℝ ↥(LinearMap.range Lℓ ⊓ V₂) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have : Submodule.comap V₂.subtype (LinearMap.range Lℓ) =
        Submodule.comap V₂.subtype (LinearMap.range Lℓ ⊓ V₂) := by
      rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
    rw [this]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq
  rw [hr, hk] at h1
  rw [hr2, hk2, finrank_top] at h2
  omega

end General

section Examples

/-- On finite-dimensional spaces properties (I) hold for every continuous `C`. -/
theorem isSeibergWittenType_of_finiteDimensional {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂] [CompleteSpace H₁] [CompleteSpace H₂]
    {ρ₁ : pin2 →* (H₁ ≃ₗᵢ[ℝ] H₁)} {ρ₂ : pin2 →* (H₂ ≃ₗᵢ[ℝ] H₂)} {L : H₁ →L[ℝ] H₂} {C : H₁ → H₂}
    (hC : Continuous C) {R₀ ε : ℝ} (hR : 0 < R₀) (hε : 0 < ε) (h0 : ‖L 0 + C 0‖ ≤ ε)
    (hb : ∀ x, ‖L x + C x‖ ≤ ε → ‖x‖ ≤ R₀)
    (heq : ∀ g x, L (ρ₁ g x) + C (ρ₁ g x) = ρ₂ g (L x + C x)) :
    IsSeibergWittenType ρ₁ ρ₂ L C :=
  ⟨⟨L.continuous.add hC, isFredholm_of_finiteDimensional L,
      isCompact_closure_image_of_continuous hC⟩,
    ⟨R₀, hR, ε, hε, by simpa using h0, fun x hx => by
      simpa using hb x (by simpa using hx)⟩, heq⟩

/-- **An example with a proper subspace.**  On the complex numbers, a real Hilbert space of
dimension two with the trivial action, take `SW z = z + |z|² (1 + i) z`, with `L` the identity,
and the real axis `V₂`.  Then `V₁` is the real axis and the approximated map is
`x ↦ x + x³`: the projection removes the part `i x³` of `C`, which is orthogonal to `V₂`. -/
theorem exists_isApproximatedMap_complex :
    ∃ f, IsApproximatedMap (1 : pin2 →* (ℂ ≃ₗᵢ[ℝ] ℂ)) 1 (ContinuousLinearMap.id ℝ ℂ)
        (fun z => ‖z‖ ^ 2 • ((1 + Complex.I) * z)) (Submodule.span ℝ {(1 : ℂ)}) f ∧
      ∀ v, (f v : ℂ) = (v : ℂ) + ‖(v : ℂ)‖ ^ 2 • (v : ℂ) := by
  have hC : Continuous fun z : ℂ => ‖z‖ ^ 2 • ((1 + Complex.I) * z) := by fun_prop
  have hSW : IsSeibergWittenType (1 : pin2 →* (ℂ ≃ₗᵢ[ℝ] ℂ)) 1 (ContinuousLinearMap.id ℝ ℂ)
      (fun z => ‖z‖ ^ 2 • ((1 + Complex.I) * z)) := by
    refine isSeibergWittenType_of_finiteDimensional hC one_pos one_pos (by simp)
      (fun z hz => ?_) (fun g z => by simp)
    have h1 : (ContinuousLinearMap.id ℝ ℂ) z + ‖z‖ ^ 2 • ((1 + Complex.I) * z) =
        ((1 + ‖z‖ ^ 2 : ℝ) + (‖z‖ ^ 2 : ℝ) * Complex.I) * z := by
      simp [Complex.real_smul]
      ring
    rw [h1, norm_mul] at hz
    have h2 : 1 ≤ ‖(((1 + ‖z‖ ^ 2 : ℝ) : ℂ) + (‖z‖ ^ 2 : ℝ) * Complex.I)‖ := by
      have h3 := Complex.abs_re_le_norm (((1 + ‖z‖ ^ 2 : ℝ) : ℂ) + (‖z‖ ^ 2 : ℝ) * Complex.I)
      have h4 : (((1 + ‖z‖ ^ 2 : ℝ) : ℂ) + (‖z‖ ^ 2 : ℝ) * Complex.I).re = 1 + ‖z‖ ^ 2 := by
        simp [-Complex.ofReal_pow]
      rw [h4, abs_of_nonneg (by positivity)] at h3
      nlinarith [sq_nonneg ‖z‖]
    nlinarith [norm_nonneg z]
  refine ⟨_, ⟨hSW, fun g v hv => by simpa using hv, by simp, fun _ => rfl⟩, fun v => ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 v.2
  have hv : (v : ℂ) = (r : ℂ) := by
    rw [← hr]
    simp
  have hmem : ‖(v : ℂ)‖ ^ 2 • (v : ℂ) ∈ Submodule.span ℝ {(1 : ℂ)} :=
    Submodule.smul_mem _ _ v.2
  have hproj : (Submodule.span ℝ {(1 : ℂ)}).starProjection
      (‖(v : ℂ)‖ ^ 2 • ((1 + Complex.I) * (v : ℂ))) = ‖(v : ℂ)‖ ^ 2 • (v : ℂ) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hmem ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [hv]
    simp [Complex.real_smul, Complex.inner, -Complex.ofReal_pow]
  rw [Submodule.coe_add, Submodule.coe_orthogonalProjectionOnto_apply]
  exact congrArg (fun w => (v : ℂ) + w) hproj

/-- The cubic map `x ↦ x + |x|² x` of the quaternions has properties (I)-(III) for the action
of `Pin(2)` by left multiplication. -/
theorem isSeibergWittenType_quaternion_cubic :
    IsSeibergWittenType pin2LeftMul pin2LeftMul (ContinuousLinearMap.id ℝ ℍ[ℝ])
      (fun x => ‖x‖ ^ 2 • x) := by
  refine isSeibergWittenType_of_finiteDimensional (by fun_prop) one_pos one_pos (by simp)
    (fun x hx => ?_) (fun g x => ?_)
  · have h1 : (ContinuousLinearMap.id ℝ ℍ[ℝ]) x + ‖x‖ ^ 2 • x = (1 + ‖x‖ ^ 2) • x := by
      simp [add_smul]
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)] at hx
    nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
  · simp only [ContinuousLinearMap.id_apply, LinearIsometryEquiv.norm_map, map_add, map_smul]

/-- **An example with a nontrivial action of `Pin(2)`.**  On the quaternions with `Pin(2)`
acting by left multiplication, the cubic map `SW x = x + |x|² x`, with `L` the identity, has the
three properties, and for `V₂` the whole space the approximated map is `SW` itself. -/
theorem exists_isApproximatedMap_quaternion_cubic :
    ∃ f, IsApproximatedMap pin2LeftMul pin2LeftMul (ContinuousLinearMap.id ℝ ℍ[ℝ])
        (fun x => ‖x‖ ^ 2 • x) ⊤ f ∧
      ∀ v, (f v : ℍ[ℝ]) = (v : ℍ[ℝ]) + ‖(v : ℍ[ℝ])‖ ^ 2 • (v : ℍ[ℝ]) := by
  refine ⟨_, ⟨isSeibergWittenType_quaternion_cubic, fun g v _ => trivial, by simp,
    fun _ => rfl⟩, fun v => ?_⟩
  rw [Submodule.coe_add, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_top]
  rfl

/-- **The subspace must be invariant.**  For the cubic map of the quaternions with `Pin(2)`
acting by left multiplication, the real line is not invariant, `i · 1 = i`, and there is no
approximated map for it. -/
theorem not_isApproximatedMap_quaternion_cubic_span_one
    (f : (Submodule.span ℝ {(1 : ℍ[ℝ])}).comap
      ((ContinuousLinearMap.id ℝ ℍ[ℝ] : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) →
        Submodule.span ℝ {(1 : ℍ[ℝ])}) :
    ¬ IsApproximatedMap pin2LeftMul pin2LeftMul (ContinuousLinearMap.id ℝ ℍ[ℝ])
      (fun x => ‖x‖ ^ 2 • x) (Submodule.span ℝ {(1 : ℍ[ℝ])}) f := by
  intro h
  have h1 := h.2.1 pin2I 1 (Submodule.mem_span_singleton_self _)
  rw [pin2LeftMul_apply, coe_pin2I, mul_one] at h1
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imI) hr
  simp [quaternionI] at h2

/-- **The subspace must be transverse to the image of `L`.**  On the real line with the trivial
action, the map `SW = 0 + id` with linear part `L = 0` has the three properties, but the zero
subspace is not transverse to the image of `L` and there is no approximated map for it. -/
theorem not_isApproximatedMap_zero_id_bot
    (f : (⊥ : Submodule ℝ ℝ).comap ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) → (⊥ : Submodule ℝ ℝ)) :
    ¬ IsApproximatedMap (1 : pin2 →* (ℝ ≃ₗᵢ[ℝ] ℝ)) 1 (0 : ℝ →L[ℝ] ℝ) id ⊥ f := by
  intro h
  have h1 := h.2.2.1
  simp at h1

/-- **The preimage of a small ball must be bounded**, property (II).  On the real line with the
trivial action the zero map, with `L = 0` and `C = 0`, has no approximated map, even for the
whole line as `V₂`. -/
theorem not_isApproximatedMap_zero_zero_top
    (f : (⊤ : Submodule ℝ ℝ).comap ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) → (⊤ : Submodule ℝ ℝ)) :
    ¬ IsApproximatedMap (1 : pin2 →* (ℝ ≃ₗᵢ[ℝ] ℝ)) 1 (0 : ℝ →L[ℝ] ℝ) 0 ⊤ f := by
  intro h
  obtain ⟨R₀, hR, ε, hε, -, hsub⟩ := h.1.2.1
  have h1 : (R₀ + 1 : ℝ) ∈ closedBall (0 : ℝ) R₀ := hsub (by simp [hε.le])
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by linarith)] at h1
  linarith

/-- **The map must commute with the actions**, property (III).  On the quaternions with
`Pin(2)` acting by left multiplication the map `SW x = x + 1` does not commute with the action,
`i · SW 0 = i` and `SW (i · 0) = 1`, and it has no approximated map. -/
theorem not_isApproximatedMap_quaternion_add_one
    (f : (⊤ : Submodule ℝ ℍ[ℝ]).comap
      ((ContinuousLinearMap.id ℝ ℍ[ℝ] : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) →
        (⊤ : Submodule ℝ ℍ[ℝ])) :
    ¬ IsApproximatedMap pin2LeftMul pin2LeftMul (ContinuousLinearMap.id ℝ ℍ[ℝ])
      (fun _ => 1) ⊤ f := by
  intro h
  have h1 := h.1.2.2 pin2I 0
  rw [pin2LeftMul_apply, pin2LeftMul_apply, coe_pin2I] at h1
  simp only [mul_zero, map_zero, zero_add, mul_one] at h1
  have h2 := congrArg (fun q : ℍ[ℝ] => q.re) h1
  simp [quaternionI] at h2

/-- **An example which feels `j`.**  On the real line with the sign representation of `Pin(2)`,
where the circle `{e^{iθ}}` acts trivially and `j` by `-1`, the odd map `SW x = x + x³`, with
`L` the identity, has the three properties, and for `V₂` the whole line the approximated map is
`SW` itself. -/
theorem exists_isApproximatedMap_sign_cubic :
    ∃ f, IsApproximatedMap pin2SignIsometry pin2SignIsometry (ContinuousLinearMap.id ℝ ℝ)
        (fun x => x ^ 3) ⊤ f ∧ ∀ v, (f v : ℝ) = (v : ℝ) + (v : ℝ) ^ 3 := by
  have hSW : IsSeibergWittenType pin2SignIsometry pin2SignIsometry (ContinuousLinearMap.id ℝ ℝ)
      (fun x => x ^ 3) := by
    refine isSeibergWittenType_of_finiteDimensional (by fun_prop) one_pos one_pos (by simp)
      (fun x hx => ?_) (fun g x => ?_)
    · have h1 : |x + x ^ 3| ≤ 1 := by simpa using hx
      have h2 : |x| ≤ |x + x ^ 3| := by
        have h3 : x + x ^ 3 = x * (1 + x ^ 2) := by ring
        rw [h3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
        nlinarith [abs_nonneg x, sq_nonneg x]
      simpa using h2.trans h1
    · have hs := pin2SignValue_mul_self g
      simp only [ContinuousLinearMap.id_apply, pin2SignIsometry_apply]
      have h3 : (pin2SignValue g * x) ^ 3 =
          pin2SignValue g * pin2SignValue g * (pin2SignValue g * x ^ 3) := by ring
      rw [h3, hs]
      ring
  refine ⟨_, ⟨hSW, fun g v _ => trivial, by simp, fun _ => rfl⟩, fun v => ?_⟩
  rw [Submodule.coe_add, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_top]
  rfl

/-- **The map must commute with `j`.**  On the real line with the sign representation of
`Pin(2)` the map `SW x = x + x²` commutes with the circle, which acts trivially, but not with
`j`, which acts by `-1`: `j · SW 1 = -2` and `SW (j · 1) = 0`.  It has no approximated map. -/
theorem not_isApproximatedMap_sign_add_sq
    (f : (⊤ : Submodule ℝ ℝ).comap
      ((ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) → (⊤ : Submodule ℝ ℝ)) :
    ¬ IsApproximatedMap pin2SignIsometry pin2SignIsometry (ContinuousLinearMap.id ℝ ℝ)
      (fun x => x ^ 2) ⊤ f := by
  intro h
  have h1 := h.1.2.2 pin2J 1
  simp only [ContinuousLinearMap.id_apply, pin2SignIsometry_apply, pin2SignValue_pin2J] at h1
  norm_num at h1

/-- **An example in every dimension.**  On a real Hilbert space, of any dimension, with the
trivial action the identity, with `L` the identity and `C = 0`, has the three properties; every
finite-dimensional subspace `V₂` is invariant and transverse, `V₁ = V₂`, and the approximated
map is the identity of `V₂`. -/
theorem exists_isApproximatedMap_id_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (V₂ : Submodule ℝ H) [FiniteDimensional ℝ V₂] :
    ∃ f, IsApproximatedMap (1 : pin2 →* (H ≃ₗᵢ[ℝ] H)) 1 (ContinuousLinearMap.id ℝ H) 0 V₂ f ∧
      ∀ v, (f v : H) = v := by
  refine ⟨_, ⟨⟨⟨by simpa using continuous_id', isFredholm_id H, fun s _ => ?_⟩,
    ⟨1, one_pos, 1, one_pos, by simp, fun x hx => by simpa using hx⟩, fun g x => by simp⟩,
    fun g v hv => by simpa using hv, by simp, fun _ => rfl⟩, fun v => by simp⟩
  exact isCompact_singleton.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_subset_iff.2 fun _ _ => rfl) isClosed_singleton)

/-- **A nonlinear compact part in every dimension.**  On a real Hilbert space `H`, of any
dimension, with the trivial action and a vector `e`, take `L` the identity and
`C x = sin ⟪e, x⟫ • e`: a continuous map, not linear for `e ≠ 0`, which sends the whole space
into a bounded part of a line, so every bounded set to a relatively compact set.  The pair has
the three properties; every finite-dimensional subspace `V₂` is invariant and transverse,
`V₁ = V₂`, and the approximated map is `v ↦ v + sin ⟪e, v⟫ • pr_{V₂} e`. -/
theorem exists_isApproximatedMap_id_sin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (e : H) (V₂ : Submodule ℝ H)
    [FiniteDimensional ℝ V₂] :
    ∃ f, IsApproximatedMap (1 : pin2 →* (H ≃ₗᵢ[ℝ] H)) 1 (ContinuousLinearMap.id ℝ H)
        (fun x => Real.sin (inner ℝ e x) • e) V₂ f ∧
      ∀ v, (f v : H) = v + Real.sin (inner ℝ e v) • V₂.starProjection e := by
  have hcont : Continuous fun x : H => Real.sin (inner ℝ e x) • e :=
    (Real.continuous_sin.comp (continuous_const.inner continuous_id)).smul continuous_const
  refine ⟨_, ⟨⟨⟨continuous_id.add hcont, isFredholm_id H, fun s _ => ?_⟩,
    ⟨‖e‖ + 1, by positivity, 1, one_pos, by simp, fun x hx => ?_⟩, fun g x => by simp⟩,
    fun g v hv => by simpa using hv, by simp, fun _ => rfl⟩, fun v => ?_⟩
  · -- the image of `C` lies in the compact segment `[-1, 1] • e`
    refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image
      (continuous_id.smul continuous_const : Continuous fun t : ℝ => t • e)).closure_of_subset ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨Real.sin (inner ℝ e x), ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩, rfl⟩
  · -- `‖x‖ ≤ ‖x + C x‖ + ‖C x‖ ≤ 1 + ‖e‖`
    have h1 : ‖x + Real.sin (inner ℝ e x) • e‖ ≤ 1 := by simpa using hx
    have h2 : ‖Real.sin (inner ℝ e x) • e‖ ≤ ‖e‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg e) (Real.abs_sin_le_one _)
    have h3 : ‖x‖ ≤ ‖x + Real.sin (inner ℝ e x) • e‖ + ‖Real.sin (inner ℝ e x) • e‖ := by
      simpa using norm_sub_le (x + Real.sin (inner ℝ e x) • e) (Real.sin (inner ℝ e x) • e)
    rw [mem_closedBall_zero_iff]
    linarith
  · simp [Submodule.coe_orthogonalProjectionOnto_apply, map_smul]

/-- **The nonlinear part must be compact.**  On the Hilbert space `ℓ²` of square summable real
sequences, with the trivial action, take `L = id` and `C = id`.  The map `L + C = 2 id` is
continuous and commutes with the action, `L` is a Fredholm operator, the preimage of the closed
ball of radius `ε` is the closed ball of radius `ε / 2`, `C` sends bounded sets to bounded sets,
and the zero subspace is invariant and transverse to the image of `L`.  But `C` does not send
the unit ball to a set with compact closure: the pair has no approximated map. -/
theorem not_isApproximatedMap_id_id_lp
    (f : (⊥ : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2)).comap
        ((ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2) :
          lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2) :
          lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2) →
      (⊥ : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2))) :
    ¬ IsApproximatedMap (1 : pin2 →* (lp (fun _ : ℕ => ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2)) 1
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2)) id ⊥ f := by
  intro h
  have h1 := h.1.1.2.2 (closedBall 0 1) isBounded_closedBall
  rw [Set.image_id, isClosed_closedBall.closure_eq] at h1
  exact ContinuousLinearMap.FredholmDetLineSanity.not_finite_ellTwo (𝕜 := ℝ)
    (FiniteDimensional.of_isCompact_closedBall ℝ one_pos h1)

end Examples

section Shift

open ContinuousLinearMap.FredholmDetLineSanity

/-- **An example of index `-1` in infinite dimension.**  On the Hilbert space `ℓ²` of real
sequences with the trivial action, the right shift `S`, with `L = S` and `C = 0`, has the three
properties.  The line `V₂` spanned by the first basis vector is transverse to the image of `S`,
which is not the whole space, the space `V₁ = S⁻¹(V₂)` is zero, and there is an approximated
map, from the zero space to a line: `dim V₁ - dim V₂ = -1` is the index of `S`. -/
theorem exists_isApproximatedMap_shift :
    (∃ f, IsApproximatedMap (1 : pin2 →* (EllTwo ℝ ≃ₗᵢ[ℝ] EllTwo ℝ)) 1 (shift ℝ) 0
        (Submodule.span ℝ {(lp.single 2 0 (1 : ℝ) : EllTwo ℝ)}) f) ∧
      Submodule.comap (shift ℝ : EllTwo ℝ →ₗ[ℝ] EllTwo ℝ)
        (Submodule.span ℝ {(lp.single 2 0 (1 : ℝ) : EllTwo ℝ)}) = ⊥ ∧
      LinearMap.range (shift ℝ : EllTwo ℝ →ₗ[ℝ] EllTwo ℝ) ≠ ⊤ := by
  have he0 : (lp.single 2 0 (1 : ℝ) : EllTwo ℝ) 0 = 1 :=
    lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 0 1
  have hnorm : ∀ x : EllTwo ℝ, ‖x‖ ≤ ‖shift ℝ x‖ := fun x => by
    have h := norm_unshiftₗ_le (shift ℝ x)
    have h2 : unshiftₗ ℝ (shift ℝ x) = x := unshift_shift x
    rwa [h2] at h
  refine ⟨exists_isApproximatedMap_iff.2 ⟨⟨⟨by simpa using (shift ℝ).continuous,
    isFredholm_shift, fun s _ => ?_⟩, ⟨1, one_pos, 1, one_pos, by simp, fun x hx => ?_⟩,
    fun g x => by simp⟩, fun g v hv => by simpa using hv, ?_⟩, ?_, ?_⟩
  · exact isCompact_singleton.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_subset_iff.2 fun _ _ => rfl) isClosed_singleton)
  · have h1 : ‖shift ℝ x‖ ≤ 1 := by simpa using hx
    simpa using (hnorm x).trans h1
  · rw [range_shift, Submodule.eq_top_iff']
    intro x
    refine Submodule.mem_sup.2 ⟨(x 0) • lp.single 2 0 (1 : ℝ),
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      x - (x 0) • lp.single 2 0 (1 : ℝ), ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, evalAt_apply, evalAt_apply, he0]
    simp
  · rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hx
    have h0 : (shift ℝ x : ℕ → ℝ) 0 = 0 := rfl
    have hr0 : r = 0 := by
      have h1 := congrArg (fun y : EllTwo ℝ => (y : ℕ → ℝ) 0) hr
      simp only [lp.coeFn_smul, Pi.smul_apply, he0, smul_eq_mul, mul_one] at h1
      rw [h1]
      exact h0
    have h2 : shift ℝ x = 0 := by
      have hr' : shift ℝ x = r • lp.single 2 0 (1 : ℝ) := hr.symm
      rw [hr', hr0, zero_smul]
    have h3 := unshift_shift x
    rw [h2, map_zero] at h3
    exact h3.symm
  · rw [range_shift]
    intro h
    have h1 : (lp.single 2 0 (1 : ℝ) : EllTwo ℝ) ∈ LinearMap.ker (evalAt ℝ 0) := by
      rw [h]
      trivial
    rw [LinearMap.mem_ker, evalAt_apply, he0] at h1
    exact one_ne_zero h1

end Shift

end SeibergWitten
