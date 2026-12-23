import Canon.Lemmas.HigherCat.DiscreteMapSpace
import Canon.Published2.SegalSpace.UnderFiber

/-!
# Tests for the fibres of the under-slice

* The isomorphism keeps the arrow, and it sends an arrow with constant paths to the point
  `mapSpace.ofEdge` of the space of arrows.
* For the nerve of a category the components of the fibre over `b` of the under-slice of `a` are the
  morphisms from `a` to `b`.  For the order `0 < 1` the fibre over `0` of the under-slice of `1` is
  empty.
-/

namespace Published2.SegalSpace.UnderFiberSanity

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

section Arrow

variable (X : SimplicialObject SSet.{u}) (x y : (X _⦋0⦌) _⦋0⦌) (e : (X _⦋1⦌) _⦋0⦌)

/-- The isomorphism keeps the arrow. -/
theorem fiberIso_hom_fst : (under.fiberIso X x y).hom ≫ hoPullback.fst _ _ =
    hoPullback.fst _ _ ≫ hoPullback.fst _ _ :=
  fiberInStages_hom_fst (t := X.map (SimplexCategory.δ 0).op) _ _ _

/-- An arrow starts at its source. -/
theorem const_source : (SSet.const e : Δ[0] ⟶ _) ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
    𝟙 Δ[0] ≫ SSet.const (edgeSource X e) := by
  simp [SSet.const_comp]

/-- An arrow, as a point of the under-slice of its source. -/
noncomputable def ofArrow : Δ[0] ⟶ (under X (edgeSource X e)) _⦋0⦌ :=
  hoPullback.lift (const_source X e)

/-- The projection of the under-slice sends an arrow to its target. -/
theorem ofArrow_proj :
    ofArrow X e ≫ (under.proj X _).app (op ⦋0⦌) = 𝟙 Δ[0] ≫ SSet.const (edgeTarget X e) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map (SimplexCategory.δ 0).op)
    (hoPullback.lift_fst (const_source X e))).trans ?_)
  rw [SSet.const_comp, SimplexCategory.δ_zero_eq_const, Category.id_comp]

/-- An arrow with constant paths goes to its point in the space of arrows. -/
theorem fiberIso_ofArrow :
    SSet.yonedaEquiv (hoPullback.lift (ofArrow_proj X e) ≫ (under.fiberIso X _ _).hom) =
      mapSpace.ofEdge X e :=
  congrArg SSet.yonedaEquiv
    (lift_fiberInStages_hom (t := X.map (SimplexCategory.δ 0).op) _ _ _ (mapSpace.ofEdge_comm X e))

end Arrow

section Nerve

/-- An isomorphism is bijective on components. -/
theorem bijective_mapπ₀ {K L : SSet.{u}} (e : K ≅ L) : Function.Bijective (SSet.mapπ₀ e.inv) :=
  Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ e.hom,
    fun c => by rw [← SSet.mapπ₀_comp_apply, e.inv_hom_id, SSet.mapπ₀_id_apply],
    fun c => by rw [← SSet.mapπ₀_comp_apply, e.hom_inv_id, SSet.mapπ₀_id_apply]⟩

/-- For the nerve of a category the components of the fibre over `b` of the under-slice of `a` are
the morphisms from `a` to `b`. -/
theorem bijective_nerve {C : Type u} [Category.{v} C] (a b : C) :
    Function.Bijective fun f : a ⟶ b => SSet.mapπ₀
      (under.fiberIso (nerve C ⋙ discrete) (nerveEquiv.symm a) (nerveEquiv.symm b)).inv
        (SSet.π₀.mk (edgePoint (nerve.edgeMk f))) :=
  (bijective_mapπ₀ _).comp ((bijective_π₀_mk_edgePoint _ _).comp (bijective_nerve_edgeMk a b))

/-- There is no arrow from `1` to `0` in the order `0 < 1`: the fibre over `0` of the under-slice of
`1` is empty. -/
theorem isEmpty_nerve_fin_two : IsEmpty (SSet.π₀ (under.fiber (nerve (Fin 2) ⋙ discrete)
    (nerveEquiv.symm (1 : Fin 2)) (nerveEquiv.symm (0 : Fin 2)))) :=
  ⟨fun c => absurd (leOfHom ((bijective_nerve (1 : Fin 2) 0).2 c).choose) (by decide)⟩

end Nerve

end Published2.SegalSpace.UnderFiberSanity
