/-
Tests of the form of linear relations.
-/
import Canon.Export.TQFT.BoundaryRelation
import Canon.Published3.LinearAlgebra.RelationForm

/-!
# Tests of the form of linear relations

* The graph of a linear map is isotropic exactly when the map respects the forms, so that doubling a
  symplectic plane gives a graph that is not isotropic.
* The graph of an isometry is Lagrangian, if the form is non-degenerate; the diagonal is an example.
* The form is alternating exactly when both forms are, and it separates the points exactly when both
  forms do.
* The Lagrangian relations of the library are the Lagrangian subspaces for this form.
* Exchanging the two factors changes the sign of the form.
-/

namespace Published3.RelationFormSanity

open LinearMap (BilinForm)

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {β : BilinForm K V} {β' : BilinForm K W}

/-- On `V` the form is the opposite of `β`. -/
theorem relationForm_inl (v v' : V) : relationForm β β' (v, 0) (v', 0) = -β v v' := by
  simp [relationForm]

/-- On `W` the form is `β'`. -/
theorem relationForm_inr (w w' : W) : relationForm β β' (0, w) (0, w') = β' w w' := by
  simp [relationForm]

/-- The two factors are orthogonal to each other. -/
theorem relationForm_inl_inr (v : V) (w : W) :
    relationForm β β' (v, 0) (0, w) = 0 ∧ relationForm β β' (0, w) (v, 0) = 0 := by
  simp [relationForm]

/-- The graph of a linear map is isotropic exactly when the map respects the forms. -/
theorem isotropic_graph_iff (f : V →ₗ[K] W) :
    (∀ x ∈ f.graph, ∀ y ∈ f.graph, relationForm β β' x y = 0) ↔ ∀ v w, β' (f v) (f w) = β v w := by
  simp [relationForm, LinearMap.mem_graph_iff, neg_add_eq_zero, eq_comm (a := β _ _)]

/-- The graph of an isometry is Lagrangian, if only zero is orthogonal to everything. -/
theorem isLagrangianB_graph (hβ : ∀ x, (∀ y, β x y = 0) → x = 0) (e : V ≃ₗ[K] W)
    (he : ∀ v w, β' (e v) (e w) = β v w) :
    (relationForm β β').IsLagrangianB e.toLinearMap.graph := by
  refine ⟨(isotropic_graph_iff _).2 he, fun L hL h x hx => ?_⟩
  have h0 : e.symm x.2 - x.1 = 0 := hβ _ fun y => by
    have := h x hx (y, e y) (hL ((LinearMap.mem_graph_iff _ _).2 rfl))
    rw [map_sub, LinearMap.sub_apply, ← he, e.apply_symm_apply, sub_eq_neg_add]
    simpa [relationForm] using this
  rw [LinearMap.mem_graph_iff, LinearEquiv.coe_coe, ← sub_eq_zero.1 h0, e.apply_symm_apply]

/-- The diagonal is Lagrangian for the form `-β ⊕ β`. -/
theorem isLagrangianB_diagonal (hβ : ∀ x, (∀ y, β x y = 0) → x = 0) :
    (relationForm β β).IsLagrangianB (LinearMap.graph (LinearMap.id : V →ₗ[K] V)) :=
  isLagrangianB_graph hβ (LinearEquiv.refl K V) fun _ _ => rfl

/-- The form is alternating exactly when both forms are. -/
theorem isAlt_relationForm_iff : (relationForm β β').IsAlt ↔ β.IsAlt ∧ β'.IsAlt := by
  refine ⟨fun h => ⟨fun v => ?_, fun w => ?_⟩, fun h x => ?_⟩
  · simpa using (relationForm_inl v v).symm.trans (h (v, 0))
  · simpa using (relationForm_inr w w).symm.trans (h (0, w))
  · simp [relationForm, h.1 x.1, h.2 x.2]

/-- Only zero is orthogonal to everything exactly when this holds for both forms. -/
theorem separating_relationForm_iff : (∀ x, (∀ y, relationForm β β' x y = 0) → x = 0) ↔
    (∀ v, (∀ v', β v v' = 0) → v = 0) ∧ ∀ w, (∀ w', β' w w' = 0) → w = 0 := by
  refine ⟨fun h => ⟨fun v hv => ?_, fun w hw => ?_⟩, fun h x hx => Prod.ext ?_ ?_⟩
  · exact congrArg Prod.fst (h (v, 0) fun y => by simp [relationForm, hv])
  · exact congrArg Prod.snd (h (0, w) fun y => by simp [relationForm, hw])
  · exact h.1 _ fun v' => by simpa [relationForm] using hx (v', 0)
  · exact h.2 _ fun w' => by simpa [relationForm] using hx (0, w')

/-- The Lagrangian relations of the library are the Lagrangian subspaces for this form. -/
theorem isLagrangianRelation_iff (R : Submodule K (V × W)) :
    Export.IsLagrangianRelation β β' R ↔ (relationForm β β').IsLagrangianB R :=
  Iff.rfl

/-- The form of the converse relations: exchanging the two factors changes the sign. -/
theorem relationForm_swap (x y : V × W) :
    relationForm β' β x.swap y.swap = -relationForm β β' x y := by
  simp [relationForm, add_comm]

/-- Doubling a plane does not respect an area form, so that its graph is not Lagrangian. -/
theorem not_isLagrangianB_graph_two (β : BilinForm ℝ (ℝ × ℝ))
    (hβ : ∀ x y, β x y = x.1 * y.2 - x.2 * y.1) :
    ¬(relationForm β β).IsLagrangianB
      (LinearMap.graph ((2 : ℝ) • (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))) := by
  intro h
  have := (isotropic_graph_iff _).1 h.1 (1, 0) (0, 1)
  norm_num [hβ] at this

end Published3.RelationFormSanity
