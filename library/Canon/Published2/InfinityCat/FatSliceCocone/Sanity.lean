import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Published2.InfinityCat.FatSliceCocone

/-!
# Tests for the tautological cocone of a fat slice

* The cocone runs from the diagram to the projection of the slice.
* Over a simplex of the slice it is the cocone that this simplex is.
* Every cocone on the diagram, with any simplicial set of parameters, is the restriction of the
  tautological one along exactly one map to the slice.
* Under an object `s` the tautological cocone gives every morphism out of `s` exactly once.
-/

namespace Published2.InfinityCat.FatSliceCoconeSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet _root_.InfinityCat

variable {K C Y : SSet.{u}} (p : K ⟶ C)

/-- The tautological cocone starts at the diagram. -/
theorem ι₀_altSliceCocone : ι₀ ≫ altSliceCocone p = fst K (altSlice p) ≫ p := by
  ext n ⟨k, s⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.2.1 n)
    ((k, stdSimplex.objEquiv.symm (𝟙 n.unop)) : (K ⊗ stdSimplex.obj n.unop).obj n)
  exact h

/-- The tautological cocone ends at the projection of the slice. -/
theorem ι₁_altSliceCocone :
    ι₁ ≫ altSliceCocone p = snd K (altSlice p) ≫ altSlice.forget p := by
  ext n ⟨k, s⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.2.2 n)
    ((k, stdSimplex.objEquiv.symm (𝟙 n.unop)) : (K ⊗ stdSimplex.obj n.unop).obj n)
  exact h

variable {p}

/-- **Universal property of the slice.** A family of cocones on `p` with vertices `v` is the
restriction of the tautological cocone along exactly one map to the slice. -/
theorem existsUnique_map (G : (K ⊗ Y) ⊗ Δ[1] ⟶ C) (v : Y ⟶ C) (h₀ : ι₀ ≫ G = fst K Y ≫ p)
    (h₁ : ι₁ ≫ G = snd K Y ≫ v) :
    ∃! f : Y ⟶ altSlice p, ((K ◁ f) ▷ Δ[1]) ≫ altSliceCocone p = G ∧ f ≫ altSlice.forget p = v := by
  have key {G : (K ⊗ Y) ⊗ Δ[1] ⟶ C} {v : Y ⟶ C} (h₀ : ι₀ ≫ G = fst K Y ≫ p)
      (h₁ : ι₁ ≫ G = snd K Y ≫ v) :
      ((K ◁ altSlice.lift G v h₀ h₁) ▷ Δ[1]) ≫ altSliceCocone p = G ∧
        altSlice.lift G v h₀ h₁ ≫ altSlice.forget p = v := by
    have hy (n : SimplexCategoryᵒᵖ) (y : Y.obj n) :
        ((yonedaEquiv (n := n.unop)).symm y).app n (stdSimplex.objEquiv.symm (𝟙 n.unop)) = y := by
      rw [yonedaEquiv_symm_app_objEquiv_symm]
      exact ConcreteCategory.congr_hom (Y.map_id n) y
    constructor
    · ext n ⟨⟨k, y⟩, t⟩
      exact congrArg (fun y => G.app n ((k, y), t)) (hy n y)
    · ext n y
      exact congrArg (v.app n) (hy n y)
  refine ⟨altSlice.lift G v h₀ h₁, key h₀ h₁, ?_⟩
  rintro f ⟨hG, hv⟩
  obtain ⟨G', v', h₀', h₁', rfl⟩ := altSlice.exists_lift_eq f
  obtain rfl := (key h₀' h₁').1.symm.trans hG
  obtain rfl := (key h₀' h₁').2.symm.trans hv
  rfl

/-- Over a simplex of the slice the tautological cocone is the cocone that this simplex is. -/
theorem whiskerRight_altSliceCocone {n : SimplexCategory} (s : (altSlice p).obj (op n)) :
    ((K ◁ yonedaEquiv.symm s) ▷ Δ[1]) ≫ altSliceCocone p = s.1.1 := by
  ext m ⟨⟨k, w⟩, t⟩
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective w
  refine (congrArg (fun z : (altSlice p).obj m =>
    z.1.1.app m ((k, stdSimplex.objEquiv.symm (𝟙 m.unop)), t))
      (yonedaEquiv_symm_app_objEquiv_symm s θ)).trans ?_
  exact congrArg (fun w => s.1.1.app m ((k, w), t))
    (stdSimplex.objEquiv.injective (Category.id_comp θ))

/-- **Morphisms out of an object.** Under an object `s` the tautological cocone gives every morphism
out of `s` at exactly one object of the slice. -/
theorem existsUnique_vertex {s y : C _⦋0⦌} (e : Edge s y) :
    ∃! c : (altSlice (const s : Δ[0] ⟶ C)) _⦋0⦌,
      ((Δ[0] ◁ yonedaEquiv.symm c) ▷ Δ[1]) ≫ altSliceCocone (const s) =
        snd _ _ ≫ yonedaEquiv.symm e.edge := by
  refine ⟨altSlice.edgeVertex s e, whiskerRight_altSliceCocone _, fun c hc => ?_⟩
  have h : c.1.1 = (altSlice.edgeVertex s e).1.1 := (whiskerRight_altSliceCocone c).symm.trans hc
  have h₁ := c.2.2.symm.trans ((congrArg (ι₁ ≫ ·) h).trans (altSlice.edgeVertex s e).2.2)
  refine altSlice.obj_ext h ?_
  simpa using congrArg (lift (𝟙 _) (𝟙 _) ≫ ·) h₁

end Published2.InfinityCat.FatSliceCoconeSanity
