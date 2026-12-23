import Canon.Lemmas.TensorCat.KongZheng.EnvelopingAction
import Canon.Published3.ModuleCategory.BimoduleOfEndofunctors

/-!
# Tests for the bimodule category of a monoidal functor to endofunctors

* The actions, their associators and the middle constraint are given by `F` and its monoidal
  structure.
* The functor `(c, d) ↦ c ⊙ (- ⊙ d)` of a bimodule category gives that bimodule category back.
* A group acts on itself by multiplication from both sides.
-/

namespace Published3.BimoduleOfEndofunctors

universe v₁ v₂ u₁ u₂ v u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat.BimoduleCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal

attribute [local instance] endofunctorMonoidalCategory

section Values

variable {C D : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} D]
  [MonoidalCategory D] {M : Type u₂} [Category.{v₂} M] (F : C × Dᴹᵒᵖ ⥤ (M ⥤ M)ᴹᵒᵖ) [F.Monoidal]

/-- An object `c` acts by the endofunctor `F (c, 𝟙)`. -/
theorem leftAction_obj (c : C) (m : M) :
    (bimoduleOfEndofunctors F).leftAction.actionObj c m = (F.obj (c, 𝟙_ Dᴹᵒᵖ)).unmop.obj m :=
  rfl

/-- An object `d` acts by the endofunctor `F (𝟙, d)`. -/
theorem rightAction_obj (m : M) (d : D) :
    (bimoduleOfEndofunctors F).rightAction.actionObj m d = (F.obj (𝟙_ C, mop d)).unmop.obj m :=
  rfl

/-- The associator of the left action is the inverse of the monoidal structure of `F`. -/
theorem leftAction_assoc (c c' : C) (m : M) :
    ((bimoduleOfEndofunctors F).leftAction.actionAssocIso c c' m).inv =
      (μ F (c, 𝟙_ Dᴹᵒᵖ) (c', 𝟙_ Dᴹᵒᵖ) ≫
        F.map (Prod.mkHom (𝟙 (c ⊗ c')) (λ_ (𝟙_ Dᴹᵒᵖ)).hom)).unmop.app m :=
  rfl

/-- The associator of the right action is the inverse of the monoidal structure of `F`; the order
of the two factors is reversed. -/
theorem rightAction_assoc (m : M) (d d' : D) :
    ((bimoduleOfEndofunctors F).rightAction.actionAssocIso m d d').inv =
      (μ F (𝟙_ C, mop d') (𝟙_ C, mop d) ≫
        F.map (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (mop (d ⊗ d'))))).unmop.app m :=
  rfl

/-- The middle constraint respects the identifications of `(c ⊙ m) ⊙ d` and of `c ⊙ (m ⊙ d)` with
`F (c, d) m` by the monoidal structure of `F`. -/
theorem middle_comp (c : C) (m : M) (d : D) :
    ((bimoduleOfEndofunctors F).middle c m d).hom ≫
        (μ F (c, 𝟙_ Dᴹᵒᵖ) (𝟙_ C, mop d) ≫
          F.map (Prod.mkHom (ρ_ c).hom (λ_ (mop d)).hom)).unmop.app m =
      (μ F (𝟙_ C, mop d) (c, 𝟙_ Dᴹᵒᵖ) ≫
        F.map (Prod.mkHom (λ_ c).hom (ρ_ (mop d)).hom)).unmop.app m := by
  have e : (exchangeIso F c d).hom ≫ μ F (c, 𝟙_ Dᴹᵒᵖ) (𝟙_ C, mop d) ≫
      F.map (Prod.mkHom (ρ_ c).hom (λ_ (mop d)).hom) =
      μ F (𝟙_ C, mop d) (c, 𝟙_ Dᴹᵒᵖ) ≫
        F.map (Prod.mkHom (λ_ c).hom (ρ_ (mop d)).hom) := by
    simp only [exchangeIso, Iso.trans_hom, Category.assoc, Iso.symm_hom,
      Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom, Functor.Monoidal.δ_μ_assoc,
      Functor.mapIso_hom, ← F.map_comp]
    congr 2
    ext <;> simp
  exact congrArg (fun t => t.unmop.app m) e

end Values

section ActionFunctor

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M]

variable (C D M) in
/-- The bimodule category of the monoidal functor that sends `(c, d)` to the endofunctor
`m ↦ c ⊙ (m ⊙ d)` of a bimodule category `M`. -/
def ofAction : TensorCat.BimoduleStructure C D M :=
  letI := prodAction C D M
  bimoduleOfEndofunctors (MonoidalLeftAction.curriedActionMop (C × Dᴹᵒᵖ) M)

variable (D) in
/-- The new action of `c` is `m ↦ c ⊙ (m ⊙ 𝟙)`, which is isomorphic to `c ⊙ m`. -/
def leftComparison (c : C) (m : M) : (ofAction C D M).leftAction.actionObj c m ≅ c ⊙ₗ m :=
  (MonoidalLeftAction.actionLeft M c).mapIso (ρᵣ[D] m)

variable (C) in
/-- The new action of `d` is `m ↦ 𝟙 ⊙ (m ⊙ d)`, which is isomorphic to `m ⊙ d`. -/
def rightComparison (m : M) (d : D) : (ofAction C D M).rightAction.actionObj m d ≅ m ⊙ᵣ d :=
  λₗ[C] (m ⊙ᵣ d)

private theorem fold_boxRL (c : C) (m : M) (d : D) :
    letI := prodAction C D M
    (ModuleFold.fold (ModuleFold.boxRL c d) m).hom =
      (λₗ[C] ((c ⊙ₗ (m ⊙ᵣ 𝟙_ D)) ⊙ᵣ d)).hom ≫ (c ⊴ₗ (ρᵣ m).hom) ⊵ᵣ d ≫
        (middleAssocIso c m d).hom := by
  change (𝟙_ C ⊴ₗ (middleAssocIso c (m ⊙ᵣ 𝟙_ D) d).hom ≫ 𝟙_ C ⊴ₗ c ⊴ₗ (αᵣ m (𝟙_ D) d).inv ≫
      (αₗ (𝟙_ C) c (m ⊙ᵣ (𝟙_ D ⊗ d))).inv) ≫ (λ_ c).hom ⊵ₗ (m ⊙ᵣ (𝟙_ D ⊗ d)) ≫
        c ⊴ₗ m ⊴ᵣ (λ_ d).hom = _
  rw [middle_natural]
  simp

private theorem fold_boxLR (c : C) (m : M) (d : D) :
    letI := prodAction C D M
    (ModuleFold.fold (ModuleFold.boxLR c d) m).hom =
      c ⊴ₗ ((ρᵣ (𝟙_ C ⊙ₗ (m ⊙ᵣ d))).hom ≫ (λₗ (m ⊙ᵣ d)).hom) := by
  change (c ⊴ₗ (middleAssocIso (𝟙_ C) (m ⊙ᵣ d) (𝟙_ D)).hom ≫ c ⊴ₗ 𝟙_ C ⊴ₗ (αᵣ m d (𝟙_ D)).inv ≫
      (αₗ c (𝟙_ C) (m ⊙ᵣ (d ⊗ 𝟙_ D))).inv) ≫ (ρ_ c).hom ⊵ₗ (m ⊙ᵣ (d ⊗ 𝟙_ D)) ≫
        c ⊴ₗ m ⊴ᵣ (ρ_ d).hom = _
  rw [← triangle_right]
  simp

/-- Every bimodule category comes from a monoidal functor: under the isomorphisms of the actions
the middle constraint of the new bimodule category is that of `M`. -/
theorem middle_ofAction (c : C) (m : M) (d : D) :
    ((ofAction C D M).middle c m d).hom ≫ (leftComparison D c _).hom ≫
        c ⊴ₗ (rightComparison C m d).hom =
      (rightComparison C _ d).hom ≫ (leftComparison D c m).hom ⊵ᵣ d ≫
        (middleAssocIso c m d).hom := by
  let _ := prodAction C D M
  have h : ((ofAction C D M).middle c m d).hom ≫ (ModuleFold.fold (ModuleFold.boxLR c d) m).hom =
      (ModuleFold.fold (ModuleFold.boxRL c d) m).hom := by
    have h' : ((ofAction C D M).middle c m d).hom = (ModuleFold.exchange c m d).hom :=
      congrArg Iso.hom (exchangeIso_unmop_app
        (MonoidalLeftAction.curriedActionMop (C × Dᴹᵒᵖ) M) c m d)
    exact (Iso.eq_comp_inv _).mp h'
  rw [fold_boxRL, fold_boxLR, MonoidalLeftAction.actionHomRight_comp] at h
  exact h

end ActionFunctor

/-- The symmetric group on three letters acts on itself by multiplication from both sides: the
permutations `g` and `h` act on `m` by `g * m` and `m * h`. -/
theorem ofAction_perm (g m h : Equiv.Perm (Fin 3)) :
    (ofAction (Discrete (Equiv.Perm (Fin 3))) (Discrete (Equiv.Perm (Fin 3)))
        (Discrete (Equiv.Perm (Fin 3)))).leftAction.actionObj ⟨g⟩ ⟨m⟩ = ⟨g * m⟩ ∧
      (ofAction (Discrete (Equiv.Perm (Fin 3))) (Discrete (Equiv.Perm (Fin 3)))
        (Discrete (Equiv.Perm (Fin 3)))).rightAction.actionObj ⟨m⟩ ⟨h⟩ = ⟨m * h⟩ :=
  ⟨congrArg Discrete.mk (congrArg (g * ·) (mul_one m)), congrArg Discrete.mk (one_mul (m * h))⟩

end Published3.BimoduleOfEndofunctors
