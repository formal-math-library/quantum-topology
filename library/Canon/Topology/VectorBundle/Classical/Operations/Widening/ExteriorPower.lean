import Canon.Topology.VectorBundle.Classical.Operations

open Bundle

namespace ExteriorPowerBundleWidening

/-- The family with fibre `ℝ` over every point of `Bool`.

Catalogue: ht-def-exterior-power-bundle-e. -/
abbrev realLineFamily : Bool → Type := fun _ => ℝ

/-- The indiscrete topology on the total space of `realLineFamily`.

Catalogue: ht-def-exterior-power-bundle-e. -/
abbrev indiscreteTotal : TopologicalSpace (TotalSpace ℝ realLineFamily) := ⊤

/-- The module topology on the model fibre `⋀¹ ℝ`.

Catalogue: ht-def-exterior-power-bundle-e. -/
abbrev wedgeOneTop : TopologicalSpace (⋀[ℝ]^1 ℝ) := moduleTopology ℝ _

attribute [local instance] indiscreteTotal wedgeOneTop

/-- The topology `wedgeOneTop` on `⋀¹ ℝ` is its module topology.

Catalogue: ht-def-exterior-power-bundle-e. -/
theorem wedgeOne_isModuleTopology : IsModuleTopology ℝ (⋀[ℝ]^1 ℝ) :=
  ⟨rfl⟩

attribute [local instance] wedgeOne_isModuleTopology

/-- Every fibre of `λ¹` of the family is a copy of `ℝ`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Exterior powers').
Catalogue: ht-def-exterior-power-bundle-e. -/
theorem nonempty_fiber_equiv (b : Bool) :
    Nonempty (ExteriorPowerBundle ℝ 1 realLineFamily b ≃ₗ[ℝ] ℝ) :=
  ⟨exteriorPower.oneEquiv ℝ ℝ⟩

/-- On the total space of `λ¹` of the family, topologised by the declaration's chart topology,
the projection to `Bool` is continuous.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Exterior powers').
Catalogue: ht-def-exterior-power-bundle-e. -/
theorem continuous_proj_wedgeOne :
    Continuous (TotalSpace.proj :
      TotalSpace (⋀[ℝ]^1 ℝ) (ExteriorPowerBundle ℝ 1 realLineFamily) → Bool) :=
  continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun _ =>
    continuous_coinduced_dom.2 (continuous_subtype_val.comp continuous_fst)

/-- The projection of the family itself is not continuous: the preimage of `{true}` is neither
empty nor everything, in an indiscrete space.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Exterior powers').
Catalogue: ht-def-exterior-power-bundle-e. -/
theorem not_continuous_proj : ¬ Continuous (π ℝ realLineFamily) := by
  intro hc
  have ho : IsOpen (π ℝ realLineFamily ⁻¹' {true}) := (isOpen_discrete _).preimage hc
  rw [TopologicalSpace.isOpen_top_iff] at ho
  rcases ho with h | h
  · have hm : (⟨true, (0 : ℝ)⟩ : TotalSpace ℝ realLineFamily) ∈ π ℝ realLineFamily ⁻¹' {true} :=
      rfl
    rw [h] at hm
    exact hm
  · have hm : (⟨false, (0 : ℝ)⟩ : TotalSpace ℝ realLineFamily) ∈
        π ℝ realLineFamily ⁻¹' {true} := h ▸ Set.mem_univ _
    exact Bool.false_ne_true hm

/-- The usual assumption fails at this instance: the family is no fibre bundle with fibre `ℝ`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Exterior powers').
Catalogue: ht-def-exterior-power-bundle-e. -/
theorem isEmpty_fiberBundle : IsEmpty (FiberBundle ℝ realLineFamily) :=
  ⟨fun h => by
    have := h
    exact not_continuous_proj (FiberBundle.continuous_proj ℝ realLineFamily)⟩

end ExteriorPowerBundleWidening
