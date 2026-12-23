/-
Two handle glueings in either order, from the composites of their cobordisms.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Existence

/-!
# Two handles in either order

The summands of a twice glued space are the images of the composites of two handle cobordisms.
So the two ways of taking it apart agree as soon as these composites agree.

## Main results

* `FarTopology.ConformalBlocks.isHandleGlueing_comm_of_square`: the two ways agree.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {Λ : Type}
  [ModularFunctor.LabelSet Λ] {col : Λ → C} {δ : ∀ S, SurfaceDecoration S}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

variable {φ : ∀ a : Λ, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ}
  {hZ : IsGraphFunctor obj map μ ε}
  {hfin : ∀ X : Labeled Λ, Module.Finite ℂ (obj (decorationOf δ col X))}

/-- **Two handles may be added in either order** as soon as the composites of their cobordisms
agree for all labels and every glueing has an isomorphism given by handles. -/
theorem isHandleGlueing_comm_of_square
    (hex : ∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q c S') (l : S'.points → Λ), ∃ e, IsHandleGlueing φ hZ hfin G l e)
    {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points} {p₂ q₂ : S₂.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
    {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
    {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
    {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {G₂ : S.Glueing a b d S₂}
    {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂} {l : S₁₂.points → Λ}
    (ι : ∀ i j, Labeled.mk S (G₁.label (G₁₂.label l j) i) ⟶
      Labeled.mk S (G₂.label (G₂₁.label l i) j))
    (hsq : ∀ (i j : Λ)
      (M₁ : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G₁.label (G₁₂.label l j) i)))
        (decorationOf δ col (Labeled.mk S₁ (G₁₂.label l j))))
      (M₁₂ : DecoratedCobordism (decorationOf δ col (Labeled.mk S₁ (G₁₂.label l j)))
        (decorationOf δ col (Labeled.mk S₁₂ l)))
      (M₂ : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G₂.label (G₂₁.label l i) j)))
        (decorationOf δ col (Labeled.mk S₂ (G₂₁.label l i))))
      (M₂₁ : DecoratedCobordism (decorationOf δ col (Labeled.mk S₂ (G₂₁.label l i)))
        (decorationOf δ col (Labeled.mk S₁₂ l))),
      IsHandleCobordism G₁ (δ := δ S) (δ' := δ S₁)
        (col := fun x => col (G₁.label (G₁₂.label l j) i x))
        (col' := fun y => col (G₁₂.label l j y))
        (eqToHom (congrArg col (G₁.label_left (G₁₂.label l j) i)) ≫ (φ i).hom ≫
          eqToHom (congrArg (fun b => (col b)ᘁ) (G₁.label_right (G₁₂.label l j) i).symm)) M₁ →
      IsHandleCobordism G₁₂ (δ := δ S₁) (δ' := δ S₁₂) (col := fun x => col (G₁₂.label l j x))
        (col' := fun y => col (l y))
        (eqToHom (congrArg col (G₁₂.label_left l j)) ≫ (φ j).hom ≫
          eqToHom (congrArg (fun b => (col b)ᘁ) (G₁₂.label_right l j).symm)) M₁₂ →
      IsHandleCobordism G₂ (δ := δ S) (δ' := δ S₂)
        (col := fun x => col (G₂.label (G₂₁.label l i) j x))
        (col' := fun y => col (G₂₁.label l i y))
        (eqToHom (congrArg col (G₂.label_left (G₂₁.label l i) j)) ≫ (φ j).hom ≫
          eqToHom (congrArg (fun b => (col b)ᘁ) (G₂.label_right (G₂₁.label l i) j).symm)) M₂ →
      IsHandleCobordism G₂₁ (δ := δ S₂) (δ' := δ S₁₂) (col := fun x => col (G₂₁.label l i x))
        (col' := fun y => col (l y))
        (eqToHom (congrArg col (G₂₁.label_left l i)) ≫ (φ i).hom ≫
          eqToHom (congrArg (fun b => (col b)ᘁ) (G₂₁.label_right l i).symm)) M₂₁ →
      ∀ y : (morphismFunctor hZ hfin).obj (Labeled.mk S (G₁.label (G₁₂.label l j) i)),
        (map M₁₂).hom ((map M₁).hom y) =
          (map M₂₁).hom ((map M₂).hom ((morphismFunctor hZ hfin).map (ι i j) y)))
    (i j : Λ) {e₁ e₁₂ e₂ e₂₁} (he₁ : IsHandleGlueing φ hZ hfin G₁ (G₁₂.label l j) e₁)
    (he₁₂ : IsHandleGlueing φ hZ hfin G₁₂ l e₁₂)
    (he₂ : IsHandleGlueing φ hZ hfin G₂ (G₂₁.label l i) e₂)
    (he₂₁ : IsHandleGlueing φ hZ hfin G₂₁ l e₂₁)
    (x : (morphismFunctor hZ hfin).obj (Labeled.mk S₁₂ l)) :
    (morphismFunctor hZ hfin).map (ι i j) (e₁ (e₁₂ x j) i) = e₂ (e₂₁ x i) j := by
  classical
  -- isomorphisms for all labels which extend the two given ones
  obtain ⟨E₁, hE₁, rfl⟩ : ∃ E : ∀ j', _, (∀ j', IsHandleGlueing φ hZ hfin G₁ (G₁₂.label l j')
      (E j')) ∧ E j = e₁ :=
    ⟨Function.update (fun j' => (hex G₁ (G₁₂.label l j')).choose) j e₁, fun j' => by
      obtain rfl | hne := eq_or_ne j' j
      · simpa using he₁
      · simpa [hne] using (hex G₁ (G₁₂.label l j')).choose_spec, Function.update_self ..⟩
  obtain ⟨E₂, hE₂, rfl⟩ : ∃ E : ∀ i', _, (∀ i', IsHandleGlueing φ hZ hfin G₂ (G₂₁.label l i')
      (E i')) ∧ E i = e₂ :=
    ⟨Function.update (fun i' => (hex G₂ (G₂₁.label l i')).choose) i e₂, fun i' => by
      obtain rfl | hne := eq_or_ne i' i
      · simpa using he₂
      · simpa [hne] using (hex G₂ (G₂₁.label l i')).choose_spec, Function.update_self ..⟩
  obtain ⟨z, rfl⟩ := e₁₂.symm.surjective x
  rw [e₁₂.apply_symm_apply]
  induction z using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, DirectSum.add_apply, hu, hv]
  | of j' z =>
    obtain ⟨w, rfl⟩ := (E₁ j').symm.surjective z
    induction w using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, DirectSum.add_apply, hu, hv]
    | of i' y =>
      obtain ⟨M₁, hM₁, q₁⟩ := hE₁ j' i'
      obtain ⟨M₁₂, hM₁₂, q₁₂⟩ := he₁₂ j'
      obtain ⟨M₂, hM₂, q₂⟩ := hE₂ i' j'
      obtain ⟨M₂₁, hM₂₁, q₂₁⟩ := he₂₁ i'
      have key := hsq i' j' M₁ M₁₂ M₂ M₂₁ hM₁ hM₁₂ hM₂ hM₂₁ y
      have q : e₁₂.symm (DirectSum.lof ℂ Λ _ j' ((E₁ j').symm (DirectSum.lof ℂ Λ _ i' y))) =
          e₂₁.symm (DirectSum.lof ℂ Λ _ i' ((E₂ i').symm
            (DirectSum.lof ℂ Λ _ j' ((morphismFunctor hZ hfin).map (ι i' j') y)))) :=
        ((q₁₂ _).trans (congrArg _ (q₁ y))).trans
          (key.trans ((q₂₁ _).trans (congrArg _ (q₂ _))).symm)
      simp only [DirectSum.lof_eq_of] at q
      rw [q, e₂₁.apply_symm_apply]
      obtain rfl | hi := eq_or_ne i i'
      · rw [DirectSum.of_eq_same, (E₂ i).apply_symm_apply]
        obtain rfl | hj := eq_or_ne j j'
        · rw [DirectSum.of_eq_same, (E₁ j).apply_symm_apply, DirectSum.of_eq_same,
            DirectSum.of_eq_same]
        · simp [DirectSum.of_eq_of_ne _ _ _ hj]
      · rw [DirectSum.of_eq_of_ne _ _ _ hi, map_zero, DirectSum.zero_apply]
        obtain rfl | hj := eq_or_ne j j'
        · rw [DirectSum.of_eq_same, (E₁ j).apply_symm_apply, DirectSum.of_eq_of_ne _ _ _ hi,
            map_zero]
        · simp [DirectSum.of_eq_of_ne _ _ _ hj]

end FarTopology.ConformalBlocks

end
