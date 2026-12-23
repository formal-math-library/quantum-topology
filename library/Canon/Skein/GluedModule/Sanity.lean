/-
Tests for the glued module structure on a tensor product of stated skein modules.
-/
import Canon.Skein.GluedModule
import Canon.Skein.Splitting.Sanity
import Canon.Skein.ReducedStated.Sanity
import Canon.Lemmas.Skein.StatedDisjointSum
import Canon.Lemmas.Skein.BigonBadArcs

/-!
# Tests for `Skein.IsGluedModule`

The glued module structure on `V₁ ⊗ V₂` is the action of the reduced stated skein algebra of
the glued surface through the splitting morphism of reduced stated skein algebras.

* Parts of a stated tangle over a summand: they exist, are unique and are compatible with
  stacking; an arc with another state is not a part.
* The identification of the stated skein algebra of a disjoint union with the tensor product:
  the linear map of the definition exists, is unique, is multiplicative, preserves the unit and
  is bijective.
* What a glued module structure carries: the gluing of the two boundary edges; nothing is a
  glued module structure along an injective map, or for the opposite orientation; the class of
  a stated tangle acts as the sum over its lifts of the tensor products of the actions of the
  two parts.
* For surfaces: the splitting morphism of reduced stated skein algebras and the glued module
  structure are unique; they exist when the glued surface has no bad arc, for instance for two
  half-planes glued to the plane, with any two modules.
* Two strips glued to a strip: the glued module structure exists and is unique for every pair of
  modules, since the coproduct sends both bad arcs of the strip into the ideal of the bad arcs of
  the two halves; the arc across the strip acts by the coproduct formula
  `Δ(α_{ε₀ε₁}) = α_{ε₀+} ⊗ α_{+ε₁} + α_{ε₀-} ⊗ α_{-ε₁}` of the quantum coordinate ring of `SL₂`.
-/

namespace Skein.GluedModuleSanity

open Set
open scoped Manifold ContDiff TensorProduct

universe u

section Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁] [Nonempty S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂] [Nonempty S₂]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o₁ : Manifold.Orientation I S₁) (o₂ : Manifold.Orientation I S₂)

omit [Nonempty S₁] in
/-- **A tangle has at most one part over a surface.** -/
theorem eq_of_isPart {j : S₁ → S} {T : StatedSurfaceTangle I S} {T' T'' : StatedSurfaceTangle I S₁}
    (h' : IsGluedModule.IsPart j T T') (h'' : IsGluedModule.IsPart j T T'') : T' = T'' :=
  Subtype.ext (Prod.ext (h'.1.trans h''.1.symm) (funext fun l => (h'.2 l).trans (h''.2 l).symm))

omit [Nonempty S₂] in
/-- **Every stated tangle of a disjoint union has a part over the first surface**: the tangle of
its components over this surface. -/
theorem isPart_inl (T : StatedSurfaceTangle I (S₁ ⊕ S₂)) :
    IsGluedModule.IsPart Sum.inl T (T.boundaryPart (isSummand_inl o₁ o₂)) :=
  ⟨rfl, fun _ => rfl⟩

omit [Nonempty S₁] in
/-- **Every stated tangle of a disjoint union has a part over the second surface.** -/
theorem isPart_inr (T : StatedSurfaceTangle I (S₁ ⊕ S₂)) :
    IsGluedModule.IsPart Sum.inr T (T.boundaryPart (isSummand_inr o₁ o₂)) :=
  ⟨rfl, fun _ => rfl⟩

omit [Nonempty S₁] in
/-- **The parts of a stack are the stacks of the parts.** -/
theorem isPart_stack {j : S₁ → S} {T U : StatedSurfaceTangle I S}
    {T' U' : StatedSurfaceTangle I S₁} (hT : IsGluedModule.IsPart j T T')
    (hU : IsGluedModule.IsPart j U U') : IsGluedModule.IsPart j (T.stack U) (T'.stack U') := by
  refine ⟨?_, fun l => ?_⟩
  · rw [StatedTangle.stack_fst, StatedTangle.stack_fst, Height.preimage_layers, hT.1, hU.1]
  · rw [StatedTangle.stack_snd, StatedTangle.stack_snd, Height.preimage_layers, hT.2, hU.2]

omit [Nonempty S₁] in
/-- **The part of the empty tangle is the empty tangle.** -/
theorem isPart_empty (j : S₁ → S) :
    IsGluedModule.IsPart j (StatedTangle.empty I (I.boundary S) ℤˣ)
      (StatedTangle.empty I (I.boundary S₁) ℤˣ) :=
  ⟨rfl, fun _ => rfl⟩

end Parts

/-! ### The stated skein algebra of a disjoint union -/

section SumIdentification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ S₂ : Type u} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁] [Nonempty S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂] [Nonempty S₂]
  (o₁ : Manifold.Orientation I S₁) (o₂ : Manifold.Orientation I S₂)
  (R : Type*) [CommRing R] (r : Rˣ)

/-- **The identification of the stated skein algebra of a disjoint union exists and is unique.**
Exactly one linear map from the stated skein algebra of the disjoint union to the tensor product
of the stated skein algebras of the two surfaces sends the class of every stated tangle to the
tensor product of the classes of its two parts.  So the map `F` in the definition of the
splitting morphism of reduced stated skein algebras is no choice. -/
theorem existsUnique_sumSplit :
    ∃! F : StatedSkein (o₁.sum o₂) R r →ₗ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r,
      ∀ (T : StatedSurfaceTangle I (S₁ ⊕ S₂)) (T₁ : StatedSurfaceTangle I S₁)
        (T₂ : StatedSurfaceTangle I S₂),
        IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
          F (StatedSkein.mk (o₁.sum o₂) R r T) =
            StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂ := by
  obtain ⟨F, hF⟩ := StatedSkein.exists_sumSplit o₁ o₂ R r
  refine ⟨F, fun T T₁ T₂ h₁ h₂ => ?_, fun F' hF' => ?_⟩
  · rw [hF, eq_of_isPart h₁ (isPart_inl o₁ o₂ T), eq_of_isPart h₂ (isPart_inr o₁ o₂ T)]
  · exact StatedSkein.linearMap_ext _ R r fun T =>
      (hF' T _ _ (isPart_inl o₁ o₂ T) (isPart_inr o₁ o₂ T)).trans (hF T).symm

variable {o₁ o₂ R r}
  {F : StatedSkein (o₁.sum o₂) R r →ₗ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r}

/-- **The identification is multiplicative**: the parts of a stack are the stacks of the parts,
and the product of the tensor product of two algebras is taken factor by factor. -/
theorem sumSplit_mul
    (hF : ∀ (T : StatedSurfaceTangle I (S₁ ⊕ S₂)) (T₁ : StatedSurfaceTangle I S₁)
      (T₂ : StatedSurfaceTangle I S₂),
      IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
        F (StatedSkein.mk (o₁.sum o₂) R r T) =
          StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂)
    (x y : StatedSkein (o₁.sum o₂) R r) : F (x * y) = F x * F y := by
  have key : (LinearMap.mul R (StatedSkein (o₁.sum o₂) R r)).compr₂ F =
      ((LinearMap.mul R (StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r)).comp F).compl₂ F := by
    refine StatedSkein.linearMap_ext _ R r fun T => StatedSkein.linearMap_ext _ R r fun U => ?_
    change F (StatedSkein.mk (o₁.sum o₂) R r T * StatedSkein.mk (o₁.sum o₂) R r U) =
      F (StatedSkein.mk (o₁.sum o₂) R r T) * F (StatedSkein.mk (o₁.sum o₂) R r U)
    rw [StatedSkein.mk_mul_mk,
      hF _ _ _ (isPart_stack (isPart_inl o₁ o₂ T) (isPart_inl o₁ o₂ U))
        (isPart_stack (isPart_inr o₁ o₂ T) (isPart_inr o₁ o₂ U)),
      hF T _ _ (isPart_inl o₁ o₂ T) (isPart_inr o₁ o₂ T),
      hF U _ _ (isPart_inl o₁ o₂ U) (isPart_inr o₁ o₂ U),
      Algebra.TensorProduct.tmul_mul_tmul, StatedSkein.mk_mul_mk, StatedSkein.mk_mul_mk]
  exact LinearMap.congr_fun₂ key x y

omit [Nonempty S₁] [Nonempty S₂] in
/-- **The identification sends the unit to the unit**: the two parts of the empty tangle are
empty. -/
theorem sumSplit_one
    (hF : ∀ (T : StatedSurfaceTangle I (S₁ ⊕ S₂)) (T₁ : StatedSurfaceTangle I S₁)
      (T₂ : StatedSurfaceTangle I S₂),
      IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
        F (StatedSkein.mk (o₁.sum o₂) R r T) =
          StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂) : F 1 = 1 := by
  rw [StatedSkein.one_def, hF _ _ _ (isPart_empty Sum.inl) (isPart_empty Sum.inr),
    ← StatedSkein.one_def, ← StatedSkein.one_def, Algebra.TensorProduct.one_def]

/-- **The identification is a bijection**: it is the inverse of the isomorphism that sends the
tensor product of the classes of two stated tangles to the class of their union. -/
theorem sumSplit_bijective
    (hF : ∀ (T : StatedSurfaceTangle I (S₁ ⊕ S₂)) (T₁ : StatedSurfaceTangle I S₁)
      (T₂ : StatedSurfaceTangle I S₂),
      IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
        F (StatedSkein.mk (o₁.sum o₂) R r T) =
          StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂) :
    Function.Bijective F := by
  obtain ⟨e, he⟩ := StatedSkein.exists_linearEquiv_sum o₁ o₂ R r
  have h : e.toLinearMap ∘ₗ F = LinearMap.id := StatedSkein.linearMap_ext _ R r fun T => by
    rw [LinearMap.comp_apply, hF T _ _ (isPart_inl o₁ o₂ T) (isPart_inr o₁ o₂ T)]
    exact he _ _ T (StatedTangle.sum_boundaryParts o₁ o₂ T).1
      (StatedTangle.sum_boundaryParts o₁ o₂ T).2
  have hF' : (F : StatedSkein (o₁.sum o₂) R r → _) = e.symm := by
    funext x
    rw [LinearEquiv.eq_symm_apply]
    exact LinearMap.congr_fun h x
  rw [hF']
  exact e.symm.bijective

end SumIdentification

/-! ### What a glued module structure carries -/

section Structure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁] [Nonempty S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂] [Nonempty S₂]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}
  {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  {a₁ : Set S₁} {a₂ : Set S₂} {pr : S₁ ⊕ S₂ → S}
  {ρ₁ : ReducedStatedSkein o₁ R r →ₐ[R] Module.End R V₁}
  {ρ₂ : ReducedStatedSkein o₂ R r →ₐ[R] Module.End R V₂}
  {ρ : ReducedStatedSkein o R r →ₐ[R] Module.End R (V₁ ⊗[R] V₂)}

omit [Nonempty S₁] [Nonempty S₂] in
/-- A glued module structure is for a gluing of two boundary edges: the surface `S` is the
disjoint union of `S₁` and `S₂` with the edge `a₁` of `S₁` glued to the edge `a₂` of `S₂`. -/
theorem isEdgeGluing_of_isGluedModule (h : IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ) :
    Surface.IsEdgeGluing (o₁.sum o₂) o (Sum.inl '' a₁) (Sum.inr '' a₂) pr := by
  obtain ⟨Θ, ⟨θ, F, hθ, -, -⟩, -⟩ := h
  exact hθ.1

omit [Nonempty S₁] [Nonempty S₂] in
/-- The two sets of a glued module structure are boundary edges: each of them is a whole
component of the boundary of its surface, and so is not empty. -/
theorem edges_of_isGluedModule (h : IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ) :
    (∃ x ∈ I.boundary (S₁ ⊕ S₂), Sum.inl '' a₁ = connectedComponentIn (I.boundary (S₁ ⊕ S₂)) x) ∧
      (∃ y ∈ I.boundary (S₁ ⊕ S₂),
        Sum.inr '' a₂ = connectedComponentIn (I.boundary (S₁ ⊕ S₂)) y) ∧
      a₁.Nonempty ∧ a₂.Nonempty := by
  obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩, -⟩ := isEdgeGluing_of_isGluedModule h
  refine ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩, ?_, ?_⟩
  · have hx' : x ∈ Sum.inl '' a₁ := ex ▸ mem_connectedComponentIn hx
    obtain ⟨z, hz, -⟩ := hx'
    exact ⟨z, hz⟩
  · have hy' : y ∈ Sum.inr '' a₂ := ey ▸ mem_connectedComponentIn hy
    obtain ⟨z, hz, -⟩ := hy'
    exact ⟨z, hz⟩

omit [Nonempty S₁] [Nonempty S₂] in
/-- The projection of a glued module structure is onto and glues the two edges to one arc: the
edge `a₁` and the edge `a₂` have the same image. -/
theorem image_eq_of_isGluedModule (h : IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ) :
    Function.Surjective pr ∧ pr '' (Sum.inl '' a₁) = pr '' (Sum.inr '' a₂) := by
  obtain ⟨-, -, -, -, -, hq, him, -⟩ := isEdgeGluing_of_isGluedModule h
  exact ⟨hq.surjective, him⟩

omit [Nonempty S₁] [Nonempty S₂] in
/-- **Something that fails: nothing is glued.**  Along an injective map, for instance the
identity of the disjoint union, no action is a glued module structure, whatever the two sets
and the two modules are. -/
theorem not_isGluedModule_of_injective (hpr : Function.Injective pr) :
    ¬ IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ := by
  intro h
  obtain ⟨z, hz⟩ := (edges_of_isGluedModule h).2.2.1
  have h1 : pr (Sum.inl z) ∈ pr '' (Sum.inr '' a₂) :=
    (image_eq_of_isGluedModule h).2 ▸ mem_image_of_mem pr (mem_image_of_mem Sum.inl hz)
  obtain ⟨_, ⟨z', -, rfl⟩, e⟩ := h1
  exact Sum.inr_ne_inl (hpr e)

omit [Nonempty S₁] [Nonempty S₂] in
/-- **Something that fails: the wrong orientation.**  If an action is a glued module structure
for a projection onto the oriented surface `S`, no action is one for the same projection onto
`S` with the opposite orientation: the gluing is a gluing of oriented surfaces. -/
theorem not_isGluedModule_neg (h : IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ)
    (ρ' : ReducedStatedSkein (-o) R r →ₐ[R] Module.End R (V₁ ⊗[R] V₂)) :
    ¬ IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ' := fun h' =>
  Surface.EdgeGluingSanity.not_isEdgeGluing_neg (isEdgeGluing_of_isGluedModule h)
    (isEdgeGluing_of_isGluedModule h')

omit [Nonempty S₁] [Nonempty S₂] in
/-- **The action is that of the image under the splitting morphism.**  For a glued module
structure there are a splitting homomorphism `θ` of the stated skein algebras and the
identification `F` of the stated skein algebra of the disjoint union with the tensor product
such that the class of every element `x` acts as the image of `F (θ x)` in the tensor product of
the two reduced algebras, with its natural action. -/
theorem exists_apply_ofStatedSkein_of_isGluedModule (h : IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ) :
    ∃ (θ : StatedSkein o R r →ₐ[R] StatedSkein (o₁.sum o₂) R r)
      (F : StatedSkein (o₁.sum o₂) R r →ₗ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r),
      IsSplittingHom (Sum.inl '' a₁) (Sum.inr '' a₂) pr θ ∧
      (∀ (T : StatedSurfaceTangle I (S₁ ⊕ S₂)) (T₁ : StatedSurfaceTangle I S₁)
          (T₂ : StatedSurfaceTangle I S₂),
        IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
          F (StatedSkein.mk (o₁.sum o₂) R r T) =
            StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂) ∧
      ∀ x, ρ (ReducedStatedSkein.ofStatedSkein o R r x) =
        Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (M := V₁) (N := V₂)
          (Algebra.TensorProduct.map ρ₁ ρ₂
            (TensorProduct.map (ReducedStatedSkein.ofStatedSkein o₁ R r).toLinearMap
              (ReducedStatedSkein.ofStatedSkein o₂ R r).toLinearMap (F (θ x)))) := by
  obtain ⟨Θ, ⟨θ, F, hθ, hF, hΘ⟩, rfl⟩ := h
  refine ⟨θ, F, hθ, hF, fun x => ?_⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hΘ]

omit [Nonempty S₁] [Nonempty S₂] in
/-- The natural action of the tensor product of the two reduced algebras on `V₁ ⊗ V₂`: the
tensor product of two classes acts factor by factor. -/
theorem endTensor_map_tmul (x₁ : StatedSkein o₁ R r) (x₂ : StatedSkein o₂ R r) :
    Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (M := V₁) (N := V₂)
        (Algebra.TensorProduct.map ρ₁ ρ₂
          (TensorProduct.map (ReducedStatedSkein.ofStatedSkein o₁ R r).toLinearMap
            (ReducedStatedSkein.ofStatedSkein o₂ R r).toLinearMap (x₁ ⊗ₜ[R] x₂))) =
      TensorProduct.map (ρ₁ (ReducedStatedSkein.ofStatedSkein o₁ R r x₁))
        (ρ₂ (ReducedStatedSkein.ofStatedSkein o₂ R r x₂)) := by
  rw [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
  rfl

/-- **The action of a stated tangle is the sum over its lifts.**  In a glued module structure,
the class of a stated tangle `T` that is vertically transverse to the glued arc acts on
`V₁ ⊗ V₂` as the sum, over the lifts of `T` to the disjoint union (one for each choice of states
at the points where `T` crosses the arc), of the tensor product of the action of the part of the
lift over `S₁` on `V₁` and of the action of its part over `S₂` on `V₂`. -/
theorem apply_mk_eq_sum_of_isGluedModule (h : IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ)
    {T : StatedSurfaceTangle I S} (hT : T.IsVerticallyTransverse (pr '' (Sum.inl '' a₁)))
    (s : Finset (StatedSurfaceTangle I (S₁ ⊕ S₂))) (hs : IsSplittingHom.lifts pr T = s) :
    ρ (ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T)) =
      ∑ K ∈ s, TensorProduct.map
        (ρ₁ (ReducedStatedSkein.ofStatedSkein o₁ R r
          (StatedSkein.mk o₁ R r (K.boundaryPart (isSummand_inl o₁ o₂)))))
        (ρ₂ (ReducedStatedSkein.ofStatedSkein o₂ R r
          (StatedSkein.mk o₂ R r (K.boundaryPart (isSummand_inr o₁ o₂))))) := by
  obtain ⟨θ, F, hθ, hF, hρ⟩ := exists_apply_ofStatedSkein_of_isGluedModule h
  rw [hρ, SplittingSanity.apply_mk_eq_sum hθ hT s hs, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [hF K _ _ (isPart_inl o₁ o₂ K) (isPart_inr o₁ o₂ K), endTensor_map_tmul]

end Structure

/-! ### Uniqueness and existence for surfaces -/

section Surfaces

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [Nonempty S₁] [TopologicalSpace S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂] [Nonempty S₂]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o₂ : Manifold.Orientation (𝓡∂ 2) S₂}
  {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R] {r : Rˣ}
  {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  {a₁ : Set S₁} {a₂ : Set S₂} {pr : S₁ ⊕ S₂ → S}
  {ρ₁ : ReducedStatedSkein o₁ R r →ₐ[R] Module.End R V₁}
  {ρ₂ : ReducedStatedSkein o₂ R r →ₐ[R] Module.End R V₂}

/-- **The splitting morphism of reduced stated skein algebras is unique**: the splitting
homomorphism of the stated skein algebras is unique, the identification of the stated skein
algebra of the disjoint union is unique, and the quotient map is onto. -/
theorem eq_of_isReducedSplitting
    {Θ Θ' : ReducedStatedSkein o R r →ₐ[R]
      ReducedStatedSkein o₁ R r ⊗[R] ReducedStatedSkein o₂ R r}
    (h : IsGluedModule.IsReducedSplitting a₁ a₂ pr Θ)
    (h' : IsGluedModule.IsReducedSplitting a₁ a₂ pr Θ') : Θ = Θ' := by
  obtain ⟨θ, F, hθ, hF, hΘ⟩ := h
  obtain ⟨θ', F', hθ', hF', hΘ'⟩ := h'
  have e₁ : θ = θ' :=
    (SplittingSanity.existsUnique_isSplittingHom_of_isEdgeGluing hθ.1).unique hθ hθ'
  have e₂ : F = F' := (existsUnique_sumSplit o₁ o₂ R r).unique hF hF'
  subst e₁ e₂
  refine AlgHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := ReducedStatedSanity.ofStatedSkein_surjective o R r y
  rw [hΘ, hΘ']

/-- **The glued module structure is unique**: two actions on `V₁ ⊗ V₂` that are glued module
structures for the same pair of edges and the same two modules are equal.  The splitting
morphism in the definition is no choice. -/
theorem eq_of_isGluedModule {ρ ρ' : ReducedStatedSkein o R r →ₐ[R] Module.End R (V₁ ⊗[R] V₂)}
    (h : IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ) (h' : IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ') : ρ = ρ' := by
  obtain ⟨Θ, hΘ, rfl⟩ := h
  obtain ⟨Θ', hΘ', rfl⟩ := h'
  rw [eq_of_isReducedSplitting hΘ hΘ']

/-- **The splitting morphism of reduced stated skein algebras exists when the glued surface has
no bad arc.**  The splitting homomorphism of the stated skein algebras, followed by the
identification of the stated skein algebra of the disjoint union and by the two quotient maps,
is a homomorphism of algebras; it factors through the quotient map of the glued surface when
there is no bad arc to send to zero. -/
theorem exists_isReducedSplitting_of_forall_not_isBadArc
    (h : Surface.IsEdgeGluing (o₁.sum o₂) o (Sum.inl '' a₁) (Sum.inr '' a₂) pr)
    (hbad : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, ¬T.IsBadArc o) :
    ∃ Θ : ReducedStatedSkein o R r →ₐ[R]
        ReducedStatedSkein o₁ R r ⊗[R] ReducedStatedSkein o₂ R r,
      IsGluedModule.IsReducedSplitting a₁ a₂ pr Θ := by
  obtain ⟨θ, hθ, -⟩ :=
    SplittingSanity.existsUnique_isSplittingHom_of_isEdgeGluing (R := R) (r := r) h
  obtain ⟨F, hF, -⟩ := existsUnique_sumSplit o₁ o₂ R r
  obtain ⟨Θ, hΘ, -⟩ := ReducedStatedSanity.existsUnique_lift o R r
    ((Algebra.TensorProduct.map (ReducedStatedSkein.ofStatedSkein o₁ R r)
      (ReducedStatedSkein.ofStatedSkein o₂ R r)).comp
        ((AlgHom.ofLinearMap F (sumSplit_one hF) (sumSplit_mul hF)).comp θ))
    fun T hT => absurd hT (hbad T)
  exact ⟨Θ, θ, F, hθ, hF, fun x => by rw [hΘ]; rfl⟩

/-- **The glued module structure exists and is unique when the glued surface has no bad arc**,
for every gluing of a boundary edge of `S₁` to a boundary edge of `S₂` and every pair of
modules. -/
theorem existsUnique_isGluedModule_of_forall_not_isBadArc
    (h : Surface.IsEdgeGluing (o₁.sum o₂) o (Sum.inl '' a₁) (Sum.inr '' a₂) pr)
    (hbad : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, ¬T.IsBadArc o)
    (ρ₁ : ReducedStatedSkein o₁ R r →ₐ[R] Module.End R V₁)
    (ρ₂ : ReducedStatedSkein o₂ R r →ₐ[R] Module.End R V₂) :
    ∃! ρ : ReducedStatedSkein o R r →ₐ[R] Module.End R (V₁ ⊗[R] V₂),
      IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ := by
  obtain ⟨Θ, hΘ⟩ := exists_isReducedSplitting_of_forall_not_isBadArc (R := R) (r := r) h hbad
  exact ⟨_, ⟨Θ, hΘ, rfl⟩, fun ρ' hρ' => eq_of_isGluedModule hρ' ⟨Θ, hΘ, rfl⟩⟩

/-- **An example: two half-planes glued to the plane.**  A closed half-plane is a disc with one
boundary edge, its boundary line, and one puncture on the boundary.  Gluing two of them along
their boundary lines, the second one after a half turn, gives the plane.  For every module `V₁`
of the reduced stated skein algebra of the first half-plane and every module `V₂` of that of
the second one, the tensor product `V₁ ⊗ V₂` has exactly one glued module structure over the
reduced stated skein algebra of the plane. -/
theorem existsUnique_isGluedModule_halfPlanes
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (ρ₁ : ReducedStatedSkein (Manifold.Orientation.ofModel (𝓡∂ 2) w) R r →ₐ[R] Module.End R V₁)
    (ρ₂ : ReducedStatedSkein (Manifold.Orientation.ofModel (𝓡∂ 2) w) R r →ₐ[R]
      Module.End R V₂) :
    ∃! ρ : ReducedStatedSkein
          (Manifold.OverHalfSpace.orientation 2 (Manifold.Orientation.ofModel (𝓡 2) w)) R r →ₐ[R]
        Module.End R (V₁ ⊗[R] V₂),
      IsGluedModule ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) ∞ ∘
          Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
            (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2)))) ρ₁ ρ₂ ρ :=
  existsUnique_isGluedModule_of_forall_not_isBadArc
    (Surface.EdgeGluingSanity.isEdgeGluing_halfPlanes_overHalfSpace w)
    (fun T => ReducedStatedSanity.not_isBadArc_of_boundary_eq_empty _
      ModelWithCorners.Boundaryless.boundary_eq_empty T) ρ₁ ρ₂

/-- **Something that fails, on two half-planes.**  The identity of the disjoint union of two
closed half-planes glues nothing: over every ring and for every pair of modules, no action of
the reduced stated skein algebra of the disjoint union on `V₁ ⊗ V₂` is a glued module structure
along it, whatever the two sets are. -/
theorem not_isGluedModule_halfPlanes_id (R : Type*) [CommRing R] (r : Rˣ) {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (a₁ a₂ : Set (EuclideanHalfSpace 2))
    (ρ₁ : ReducedStatedSkein halfPlaneOrientation R r →ₐ[R] Module.End R V₁)
    (ρ₂ : ReducedStatedSkein halfPlaneOrientation R r →ₐ[R] Module.End R V₂)
    (ρ : ReducedStatedSkein (halfPlaneOrientation.sum halfPlaneOrientation) R r →ₐ[R]
      Module.End R (V₁ ⊗[R] V₂)) :
    ¬ IsGluedModule a₁ a₂
      (id : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 →
        EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) ρ₁ ρ₂ ρ :=
  not_isGluedModule_of_injective Function.injective_id

end Surfaces

/-! ### Two strips glued to a strip: the coproduct -/

section Strips

variable {R : Type*} [CommRing R] {r : Rˣ}
  {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  {o₁ o₂ o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
  {ρ₁ : ReducedStatedSkein o₁ R r →ₐ[R] Module.End R V₁}
  {ρ₂ : ReducedStatedSkein o₂ R r →ₐ[R] Module.End R V₂}
  {ρ : ReducedStatedSkein o R r →ₐ[R] Module.End R (V₁ ⊗[R] V₂)}

/-- The part over the first strip of the tangle of two arcs across two strips is the first
arc. -/
theorem isPart_sumStripTangle_inl (a₀ a₁ b₀ b₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    IsGluedModule.IsPart Sum.inl (sumStripTangle a₀ a₁ b₀ b₁ w hw ε₀ ε₁ δ₀ δ₁)
      (stripTangle a₀ a₁ w hw ε₀ ε₁) :=
  ⟨Set.ext fun p => (mem_sumStripTangle_bands_inl hw ε₀ ε₁ δ₀ δ₁ p.1 p.2).symm,
    fun l => Set.ext fun p => (mem_sumStripTangle_ends_inl hw ε₀ ε₁ δ₀ δ₁ l p.1 p.2).symm⟩

/-- The part over the second strip of the tangle of two arcs across two strips is the second
arc. -/
theorem isPart_sumStripTangle_inr (a₀ a₁ b₀ b₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    IsGluedModule.IsPart Sum.inr (sumStripTangle a₀ a₁ b₀ b₁ w hw ε₀ ε₁ δ₀ δ₁)
      (stripTangle b₀ b₁ w hw δ₀ δ₁) :=
  ⟨Set.ext fun p => (mem_sumStripTangle_bands_inr hw ε₀ ε₁ δ₀ δ₁ p.1 p.2).symm,
    fun l => Set.ext fun p => (mem_sumStripTangle_ends_inr hw ε₀ ε₁ δ₀ δ₁ l p.1 p.2).symm⟩

/-- **Something that is not a part: another state.**  The arc across the strip with the state of
its first end reversed has the same bands, but it is not the part of the arc over the strip:
a part keeps the state of every end. -/
theorem not_isPart_stripTangle_neg (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ) :
    ¬ IsGluedModule.IsPart (id : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ)
      (stripTangle h₀ h₁ w hw ε₀ ε₁) (stripTangle h₀ h₁ w hw (-ε₀) ε₁) := by
  intro h
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hm : (((⟨0, z0⟩, 0), h₀) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      (stripTangle h₀ h₁ w hw ε₀ ε₁).1.2 ε₀ := by
    rw [mem_stripTangle_ends]
    exact ⟨rfl, Or.inl ⟨rfl, rfl, by simp [hw.le]⟩⟩
  have hm' : (((⟨0, z0⟩, 0), h₀) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      (stripTangle h₀ h₁ w hw (-ε₀) ε₁).1.2 ε₀ := by
    rw [h.2 ε₀]
    exact hm
  rw [mem_stripTangle_ends] at hm'
  rcases hm'.2 with ⟨e, -, -⟩ | ⟨-, e, -⟩
  · exact absurd e (by rcases Int.units_eq_one_or ε₀ with rfl | rfl <;> decide)
  · simp at e

/-- **The coproduct formula.**  The strip `[0, 1] × ℝ` is a disc with two boundary edges, the
lines `x = 0` and `x = 1`.  Two strips, mapped onto the left half and the right half of one
strip, are glued along the edge `x = 1` of the first and the edge `x = 0` of the second.  In
every glued module structure for this gluing, the class of the arc across the strip, from
height `h₀` with state `ε₀` to height `h₁` with state `ε₁`, acts on `V₁ ⊗ V₂` as the sum over the
two states `μ = +` and `μ = -` of the action on `V₁` of the arc across the first strip with
states `ε₀` and `μ`, tensor the action on `V₂` of the arc across the second strip with states
`μ` and `ε₁`: the formula `Δ(α_{ε₀ε₁}) = α_{ε₀+} ⊗ α_{+ε₁} + α_{ε₀-} ⊗ α_{-ε₁}` of the
coproduct of the quantum coordinate ring of `SL₂`. -/
theorem apply_mk_stripTangle_of_isGluedModule
    (h : IsGluedModule {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1}
      {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0} (Sum.elim stripLeft stripRight) ρ₁ ρ₂ ρ)
    (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ) :
    ρ (ReducedStatedSkein.ofStatedSkein o R r
        (StatedSkein.mk o R r (stripTangle h₀ h₁ w hw ε₀ ε₁))) =
      TensorProduct.map
          (ρ₁ (ReducedStatedSkein.ofStatedSkein o₁ R r
            (StatedSkein.mk o₁ R r (stripTangle h₀ ((h₀ + h₁) / 2) w hw ε₀ 1))))
          (ρ₂ (ReducedStatedSkein.ofStatedSkein o₂ R r
            (StatedSkein.mk o₂ R r (stripTangle ((h₀ + h₁) / 2) h₁ w hw 1 ε₁)))) +
        TensorProduct.map
          (ρ₁ (ReducedStatedSkein.ofStatedSkein o₁ R r
            (StatedSkein.mk o₁ R r (stripTangle h₀ ((h₀ + h₁) / 2) w hw ε₀ (-1)))))
          (ρ₂ (ReducedStatedSkein.ofStatedSkein o₂ R r
            (StatedSkein.mk o₂ R r (stripTangle ((h₀ + h₁) / 2) h₁ w hw (-1) ε₁)))) := by
  obtain ⟨θ, F, hθ, hF, hρ⟩ := exists_apply_ofStatedSkein_of_isGluedModule h
  rw [hρ, SplittingSanity.apply_mk_stripTangle_of_isSplittingHom hθ, map_add, map_add, map_add,
    map_add,
    hF _ _ _ (isPart_sumStripTangle_inl _ _ _ _ w hw ε₀ 1 1 ε₁)
      (isPart_sumStripTangle_inr _ _ _ _ w hw ε₀ 1 1 ε₁),
    hF _ _ _ (isPart_sumStripTangle_inl _ _ _ _ w hw ε₀ (-1) (-1) ε₁)
      (isPart_sumStripTangle_inr _ _ _ _ w hw ε₀ (-1) (-1) ε₁),
    endTensor_map_tmul, endTensor_map_tmul]

/-- **The coproduct formula on vectors**: in every glued module structure for the gluing of two
strips, the arc across the strip sends `v₁ ⊗ v₂` to the sum over the two states `μ` of
`(α_{ε₀μ} v₁) ⊗ (α_{με₁} v₂)`. -/
theorem apply_mk_stripTangle_tmul_of_isGluedModule
    (h : IsGluedModule {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1}
      {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0} (Sum.elim stripLeft stripRight) ρ₁ ρ₂ ρ)
    (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ) (v₁ : V₁) (v₂ : V₂) :
    ρ (ReducedStatedSkein.ofStatedSkein o R r
        (StatedSkein.mk o R r (stripTangle h₀ h₁ w hw ε₀ ε₁))) (v₁ ⊗ₜ[R] v₂) =
      ρ₁ (ReducedStatedSkein.ofStatedSkein o₁ R r
            (StatedSkein.mk o₁ R r (stripTangle h₀ ((h₀ + h₁) / 2) w hw ε₀ 1))) v₁ ⊗ₜ[R]
          ρ₂ (ReducedStatedSkein.ofStatedSkein o₂ R r
            (StatedSkein.mk o₂ R r (stripTangle ((h₀ + h₁) / 2) h₁ w hw 1 ε₁))) v₂ +
        ρ₁ (ReducedStatedSkein.ofStatedSkein o₁ R r
            (StatedSkein.mk o₁ R r (stripTangle h₀ ((h₀ + h₁) / 2) w hw ε₀ (-1)))) v₁ ⊗ₜ[R]
          ρ₂ (ReducedStatedSkein.ofStatedSkein o₂ R r
            (StatedSkein.mk o₂ R r (stripTangle ((h₀ + h₁) / 2) h₁ w hw (-1) ε₁))) v₂ := by
  rw [apply_mk_stripTangle_of_isGluedModule h, LinearMap.add_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul]

end Strips

/-! ### When the splitting morphism passes to the reduced algebras -/

section Existence

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [Nonempty S₁] [TopologicalSpace S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂] [Nonempty S₂]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o₂ : Manifold.Orientation (𝓡∂ 2) S₂}
  {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R] {r : Rˣ}
  {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
  {a₁ : Set S₁} {a₂ : Set S₂} {pr : S₁ ⊕ S₂ → S}
  {ρ₁ : ReducedStatedSkein o₁ R r →ₐ[R] Module.End R V₁}
  {ρ₂ : ReducedStatedSkein o₂ R r →ₐ[R] Module.End R V₂}

/-- **When the splitting morphism of reduced stated skein algebras exists.**  For a gluing of a
boundary edge of `S₁` to a boundary edge of `S₂`, the splitting homomorphism `θ` of the stated
skein algebras passes to the reduced algebras exactly when it respects the bad arcs: for every
bad arc `T` of the glued surface, the image of `θ [T]` in the tensor product of the two reduced
algebras is zero.  This is what a map induced on the quotients needs; in the source the
splitting of a bad arc is a sum of products that each contain a bad arc of `S₁` or of `S₂`.  The
definition asks no more of the glued surface than this, and nothing of it when it has no bad
arc. -/
theorem exists_isReducedSplitting_iff
    (h : Surface.IsEdgeGluing (o₁.sum o₂) o (Sum.inl '' a₁) (Sum.inr '' a₂) pr) :
    (∃ Θ : ReducedStatedSkein o R r →ₐ[R]
        ReducedStatedSkein o₁ R r ⊗[R] ReducedStatedSkein o₂ R r,
      IsGluedModule.IsReducedSplitting a₁ a₂ pr Θ) ↔
    ∀ (θ : StatedSkein o R r →ₐ[R] StatedSkein (o₁.sum o₂) R r)
      (F : StatedSkein (o₁.sum o₂) R r →ₗ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r),
      IsSplittingHom (Sum.inl '' a₁) (Sum.inr '' a₂) pr θ →
      (∀ (T : StatedSurfaceTangle (𝓡∂ 2) (S₁ ⊕ S₂)) (T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁)
          (T₂ : StatedSurfaceTangle (𝓡∂ 2) S₂),
        IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
          F (StatedSkein.mk (o₁.sum o₂) R r T) =
            StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂) →
      ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsBadArc o →
        TensorProduct.map (ReducedStatedSkein.ofStatedSkein o₁ R r).toLinearMap
          (ReducedStatedSkein.ofStatedSkein o₂ R r).toLinearMap
          (F (θ (StatedSkein.mk o R r T))) = 0 := by
  constructor
  · rintro ⟨Θ, θ', F', hθ', hF', hΘ⟩ θ F hθ hF T hT
    have e₁ : θ = θ' :=
      (SplittingSanity.existsUnique_isSplittingHom_of_isEdgeGluing h).unique hθ hθ'
    have e₂ : F = F' := (existsUnique_sumSplit o₁ o₂ R r).unique hF hF'
    rw [e₁, e₂, ← hΘ, ReducedStatedSanity.ofStatedSkein_mk_eq_zero o R r hT, map_zero]
  · intro H
    obtain ⟨θ, hθ, -⟩ :=
      SplittingSanity.existsUnique_isSplittingHom_of_isEdgeGluing (R := R) (r := r) h
    obtain ⟨F, hF, -⟩ := existsUnique_sumSplit o₁ o₂ R r
    obtain ⟨Θ, hΘ, -⟩ := ReducedStatedSanity.existsUnique_lift o R r
      ((Algebra.TensorProduct.map (ReducedStatedSkein.ofStatedSkein o₁ R r)
        (ReducedStatedSkein.ofStatedSkein o₂ R r)).comp
          ((AlgHom.ofLinearMap F (sumSplit_one hF) (sumSplit_mul hF)).comp θ))
      fun T hT => H θ F hθ hF T hT
    exact ⟨Θ, θ, F, hθ, hF, fun x => by rw [hΘ]; rfl⟩

/-- **When the glued module structure exists.**  For a gluing of a boundary edge of `S₁` to a
boundary edge of `S₂` and any two modules, the tensor product `V₁ ⊗ V₂` has a glued module
structure exactly when the splitting homomorphism of the stated skein algebras respects the bad
arcs: the image of the class of every bad arc of the glued surface vanishes in the tensor
product of the two reduced algebras. -/
theorem exists_isGluedModule_iff
    (h : Surface.IsEdgeGluing (o₁.sum o₂) o (Sum.inl '' a₁) (Sum.inr '' a₂) pr)
    (ρ₁ : ReducedStatedSkein o₁ R r →ₐ[R] Module.End R V₁)
    (ρ₂ : ReducedStatedSkein o₂ R r →ₐ[R] Module.End R V₂) :
    (∃ ρ : ReducedStatedSkein o R r →ₐ[R] Module.End R (V₁ ⊗[R] V₂),
      IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ) ↔
    ∀ (θ : StatedSkein o R r →ₐ[R] StatedSkein (o₁.sum o₂) R r)
      (F : StatedSkein (o₁.sum o₂) R r →ₗ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r),
      IsSplittingHom (Sum.inl '' a₁) (Sum.inr '' a₂) pr θ →
      (∀ (T : StatedSurfaceTangle (𝓡∂ 2) (S₁ ⊕ S₂)) (T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁)
          (T₂ : StatedSurfaceTangle (𝓡∂ 2) S₂),
        IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
          F (StatedSkein.mk (o₁.sum o₂) R r T) =
            StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂) →
      ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsBadArc o →
        TensorProduct.map (ReducedStatedSkein.ofStatedSkein o₁ R r).toLinearMap
          (ReducedStatedSkein.ofStatedSkein o₂ R r).toLinearMap
          (F (θ (StatedSkein.mk o R r T))) = 0 :=
  ⟨fun ⟨_, Θ, hΘ, _⟩ => (exists_isReducedSplitting_iff h).1 ⟨Θ, hΘ⟩, fun H => by
    obtain ⟨Θ, hΘ⟩ := (exists_isReducedSplitting_iff h).2 H
    exact ⟨_, Θ, hΘ, rfl⟩⟩

omit [Nonempty S₁] [Nonempty S₂] in
/-- **Bad arcs act by zero.**  In a glued module structure the class of a bad arc of the glued
surface acts on `V₁ ⊗ V₂` by zero: the action is one of the reduced stated skein algebra. -/
theorem apply_mk_eq_zero_of_isBadArc {ρ : ReducedStatedSkein o R r →ₐ[R] Module.End R (V₁ ⊗[R] V₂)}
    (_h : IsGluedModule a₁ a₂ pr ρ₁ ρ₂ ρ) {T : StatedSurfaceTangle (𝓡∂ 2) S}
    (hT : T.IsBadArc o) :
    ρ (ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T)) = 0 := by
  rw [ReducedStatedSanity.ofStatedSkein_mk_eq_zero o R r hT, map_zero]

end Existence

/-! ### Two strips glued to a strip: the glued module structure exists -/

section StripsExistence

open Bigon

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The single horizontal arc of the bigon is the arc across the strip at height `0`. -/
theorem arcs_tangle_single_eq_stripTangle (s t : ℤˣ) :
    arcs.tangle 1 ![s] ![t] = stripTangle 0 0 (1 / 4) (by norm_num) s t := by
  refine eq_stripTangle (by norm_num) (Set.ext fun q => ?_) fun l => Set.ext fun q => ?_
  · simp only [arcs.tangle, mem_bandSystemSet_band, Set.mem_ofPred_eq, Fin.exists_fin_one]
    simp
  · simp only [arcs.tangle, mem_bandEnds_band, Set.mem_ofPred_eq, Fin.exists_fin_one]
    simp

/-- **The two bad arcs of the strip.**  The arc across the strip with two different states
vanishes in the reduced stated skein algebra: it is a bad arc of one of the two ends. -/
theorem ofStatedSkein_mk_stripTangle_eq_zero (η : ℤˣ) :
    ReducedStatedSkein.ofStatedSkein Bigon.orientation R r
      (StatedSkein.mk Bigon.orientation R r (stripTangle 0 0 (1 / 4) (by norm_num) η (-η))) =
      0 := by
  rw [← arcs_tangle_single_eq_stripTangle]
  exact (ReducedStatedSanity.ofStatedSkein_eq_zero_iff _ R r _).2
    (arcs_single_mem_badArcIdeal R r η)

/-- **Two bigons glued to a bigon: the glued module structure exists and is unique.**  For every
ring, every unit `r` and every pair of modules over the reduced stated skein algebras of two
bigons, exactly one action of the reduced stated skein algebra of the glued bigon on the tensor
product of the two modules is a glued module structure.  The glued bigon has bad arcs at both
ends; each of the two terms of the coproduct of an arc with two different states has a factor
with two different states, a bad arc of one of the halves. -/
theorem existsUnique_isGluedModule_strips {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂]
    (ρ₁ : ReducedStatedSkein Bigon.orientation R r →ₐ[R] Module.End R V₁)
    (ρ₂ : ReducedStatedSkein Bigon.orientation R r →ₐ[R] Module.End R V₂) :
    ∃! ρ : ReducedStatedSkein Bigon.orientation R r →ₐ[R] Module.End R (V₁ ⊗[R] V₂),
      IsGluedModule {z : Set.Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1}
        {z : Set.Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0} (Sum.elim stripLeft stripRight) ρ₁ ρ₂ ρ := by
  let o := Bigon.orientation
  let π := ReducedStatedSkein.ofStatedSkein o R r
  obtain ⟨θ, hθ, hθu⟩ := StripHalves.existsUnique_isSplittingHom R r
  obtain ⟨F, hF, hFu⟩ := existsUnique_sumSplit o o R r
  let Φ := (Algebra.TensorProduct.map π π).comp
    ((AlgHom.ofLinearMap F (sumSplit_one hF) (sumSplit_mul hF)).comp θ)
  have hΦ : ∀ η : ℤˣ, Φ (arcs R r ![η] ![-η]) = 0 := by
    intro η
    rw [arcs, arcs_tangle_single_eq_stripTangle]
    change Algebra.TensorProduct.map π π (F (θ _)) = 0
    rw [SplittingSanity.apply_mk_stripTangle_of_isSplittingHom hθ, add_zero, zero_div, map_add,
      hF _ _ _ (isPart_sumStripTangle_inl _ _ _ _ _ _ η 1 1 (-η))
        (isPart_sumStripTangle_inr _ _ _ _ _ _ η 1 1 (-η)),
      hF _ _ _ (isPart_sumStripTangle_inl _ _ _ _ _ _ η (-1) (-1) (-η))
        (isPart_sumStripTangle_inr _ _ _ _ _ _ η (-1) (-1) (-η)),
      map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    have h := ofStatedSkein_mk_stripTangle_eq_zero R r η
    rcases Int.units_eq_one_or η with rfl | rfl
    · simp only [π, o] at *
      rw [h, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
    · simp only [neg_neg, π, o] at *
      rw [h, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
  obtain ⟨Θ, hΘ, hΘu⟩ := ReducedStatedSanity.existsUnique_lift o R r Φ
    fun T hT => map_mk_eq_zero_of_isBadArc R r Φ hΦ hT
  refine ⟨(Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ₁ ρ₂)).comp Θ,
    ⟨Θ, ⟨θ, F, hθ, hF, fun x => by rw [hΘ]; rfl⟩, rfl⟩, ?_⟩
  rintro ρ ⟨Θ', ⟨θ', F', hθ', hF', hΘ'⟩, rfl⟩
  rw [hΘu Θ' fun x => by rw [hΘ', hθu θ' hθ', hFu F' hF']; rfl]

end StripsExistence

end Skein.GluedModuleSanity
