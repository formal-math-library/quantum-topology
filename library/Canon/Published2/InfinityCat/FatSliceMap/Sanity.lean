import Canon.InfinityCat.OverSlice.Sanity
import Canon.Published2.InfinityCat.FatSliceMap

/-!
# Tests for the functoriality of fat slices

* the map of fat slices lies over the map `F`;
* the identity and the composites;
* on the maps out of the fat join `X ⋄ Y`, which are the maps from `X` to the fat slice, it is the
  composition with `F`;
* over a vertex `x`, the object `y ⟶ x` goes to its image `F y ⟶ F x`; the example is the doubling
  of natural numbers, under which `1 ≤ 3` goes to `2 ≤ 6`.
-/

namespace Published2.InfinityCat.FatSliceMapSanity

universe u

open CategoryTheory SSet _root_.InfinityCat _root_.InfinityCat.OverSliceSanity MonoidalCategory
  CartesianMonoidalCategory Simplicial Opposite

variable {Y W W' W'' : SSet.{u}} {t : Y ⟶ W} {t' : Y ⟶ W'} {t'' : Y ⟶ W''}

/-- The map of fat slices lies over `F`. -/
theorem altSliceOverMap_forget (F : W ⟶ W') (h : t ≫ F = t') :
    altSliceOverMap F h ≫ altSliceOver.forget t' = altSliceOver.forget t ≫ F := by
  ext n s
  exact yonedaEquiv_comp s.1.2 F

/-- The identity induces the identity. -/
theorem altSliceOverMap_id : altSliceOverMap (𝟙 W) (Category.comp_id t) = 𝟙 (altSliceOver t) :=
  rfl

/-- A composite induces the composite. -/
theorem altSliceOverMap_comp (F : W ⟶ W') (h : t ≫ F = t') (G : W' ⟶ W'') (h' : t' ≫ G = t'') :
    altSliceOverMap (F ≫ G) (by rw [← Category.assoc, h, h']) =
      altSliceOverMap F h ≫ altSliceOverMap G h' :=
  rfl

/-- The tautological map `(W // t ⊗ Y) ⊗ Δ[1] ⟶ W` commutes with the maps of fat slices. -/
theorem altSliceOverMap_eval (F : W ⟶ W') (h : t ≫ F = t') :
    ((altSliceOverMap F h ▷ Y) ▷ Δ[1]) ≫ altSliceOver.eval t' = altSliceOver.eval t ≫ F :=
  rfl

/-- The edge `F y ⟶ F x` of the image of an object `s` over a vertex `x` is the image of its edge
`y ⟶ x`. -/
theorem altSliceOverMap_cocone (F : W ⟶ W') (x : W _⦋0⦌) :
    (altSliceOverMap F (yonedaEquiv_symm_comp x F) ▷ Δ[1]) ≫ altSliceOver.cocone (F.app _ x) =
      altSliceOver.cocone x ≫ F :=
  rfl

/-- The maps from `X` to a fat slice are the maps out of the fat join `X ⋄ Y` that are the diagram
on `Y`; on these the map of fat slices is the composition with `F`. -/
theorem fatJoinHomEquiv_altSliceOverMap (F : W ⟶ W') (h : t ≫ F = t') {X : SSet.{u}}
    (s : X ⟶ altSliceOver t) :
    (fatJoinHomEquiv t' X (s ≫ altSliceOverMap F h)).1 = (fatJoinHomEquiv t X s).1 ≫ F := by
  apply Limits.pushout.hom_ext
  · refine (Limits.pushout.inl_desc _ _ _).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ F) (Limits.pushout.inl_desc _ _ _)).symm.trans
      (Category.assoc _ _ _))
    rfl
  · refine (Limits.pushout.inr_desc _ _ _).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ F) (Limits.pushout.inr_desc _ _ _)).symm.trans
      (Category.assoc _ _ _))
    rw [Limits.coprod.desc_comp, h, Category.assoc, Category.assoc, altSliceOverMap_forget]

/-- The object of the fat slice over `x` that an edge `y ⟶ x` gives. -/
noncomputable def edgeObject {x y : W _⦋0⦌} (e : Edge y x) :
    (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌ :=
  ⟨⟨snd _ _ ≫ yonedaEquiv.symm e.edge, const y⟩, by
    rw [← Category.assoc, ι₀_snd, const_comp, comp_const, ← δ_one_yonedaEquiv,
      Equiv.apply_symm_apply, e.src_eq], by
    rw [← Category.assoc, ι₁_snd, const_comp, ← δ_zero_yonedaEquiv, Equiv.apply_symm_apply,
      e.tgt_eq, ← comp_const (snd _ _)]
    exact congrArg _ ((Equiv.eq_symm_apply _).2 (yonedaEquiv_const x))⟩

/-- The object `y ⟶ x` goes to the object `F y ⟶ F x`. -/
theorem altSliceOverMap_edgeObject (F : W ⟶ W') {x y : W _⦋0⦌} (e : Edge y x) :
    (altSliceOverMap F (yonedaEquiv_symm_comp x F)).app _ (edgeObject e) =
      edgeObject (e.map F) := by
  refine Subtype.ext (Prod.ext ?_ (const_comp y F))
  exact (Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) (yonedaEquiv_symm_comp e.edge F))

/-- The doubling of the natural numbers as a map of the nerve. -/
def double : nerve ℕ ⟶ nerve ℕ :=
  nerveMap (Monotone.functor (f := fun n => 2 * n) fun _ _ h => Nat.mul_le_mul_left 2 h)

/-- The doubling sends the object `1 ≤ 3` over `3` to the object `2 ≤ 6` over `6`. -/
theorem altSliceOverMap_double :
    (altSliceOverMap double (yonedaEquiv_symm_comp (nerveEquiv.symm 3) double)).app _
        (edgeObject (nerve.edgeMk (homOfLE (show 1 ≤ 3 by decide)))) =
      edgeObject (nerve.edgeMk (homOfLE (show 2 ≤ 6 by decide))) :=
  (altSliceOverMap_edgeObject double _).trans (congrArg edgeObject (Edge.ext
    (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))))

end Published2.InfinityCat.FatSliceMapSanity
