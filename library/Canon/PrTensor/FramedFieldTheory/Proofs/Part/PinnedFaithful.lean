/-
Maps of pinned spaces which are injective on cells.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product

/-!
# Maps of pinned spaces which are injective on cells

A map of bisimplicial spaces is injective on cells when the map of pinned spaces is injective on
the classes of arrows between edges with equal marks; its pseudofunctor between homotopy
bicategories is then faithful on 2-morphisms. Component inclusions are injective on cells, and
maps cartesian over the vertices, such as a change of objects, are bijective on them.

## Main definitions and results

* `BraidedDualizability.FramedPart.InjectiveOnCells`, `InjectiveOnCells.comp`
* `BraidedDualizability.FramedPart.BijectiveOnCells`, `BijectiveOnCells.comp`
* `InjectiveOnCells.faithful`: faithfulness of the pseudofunctor.
* `injectiveOnCells_of_componentInclusion`, `bijectiveOnCells_of_isHomotopyPullback`
* `isHomotopyPullback_pinnedMap_of_cartesian`: pinned spaces along maps cartesian over vertices.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open scoped Bicategory

namespace BraidedDualizability.FramedPart

/-- A component inclusion of discrete simplicial sets. -/
theorem isComponentInclusion_discrete_map {S T : Type u} {f : S ⟶ T} (hf : Function.Injective f) :
    IsComponentInclusion (discrete.map f) where
  injective _ := hf
  mem_range _ _ h := h

/-- Powers by vertices of component inclusions are component inclusions. -/
theorem isComponentInclusion_vertexPower_map {A X : SSet.{u}} {i : A ⟶ X}
    (hi : IsComponentInclusion i) (a : SimplexCategoryᵒᵖ) :
    IsComponentInclusion ((vertexPower.obj a).map i) where
  injective l _ _ h := funext fun v => hi.injective l (congrFun h v)
  mem_range s v := by
    rintro ⟨r, hr⟩
    have h := fun j => hi.mem_range (s j) v ⟨r j, congrFun hr j⟩
    choose r' hr' using h
    exact ⟨r', funext hr'⟩

variable {Y Y' Y'' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The map of pinned spaces is injective on classes of arrows between edges with equal marks. -/
def InjectiveOnCells (φ : Y' ⟶ Y) : Prop :=
  ∀ x y : levelPoint (pinned Y') 1, marksOf x = marksOf y →
    Function.Injective (SSet.mapπ₀ (mapSpace.map ((pinnedMap φ).app (op ⦋1⦌)) x y))

/-- Maps injective on cells compose. -/
theorem InjectiveOnCells.comp {φ : Y'' ⟶ Y'} {ψ : Y' ⟶ Y} (h₁ : InjectiveOnCells φ)
    (h₂ : InjectiveOnCells ψ) : InjectiveOnCells (φ ≫ ψ) := fun x y hxy c c' e => by
  have key : ∀ d : SSet.π₀ (mapSpace ((pinned Y'').obj (op ⦋1⦌)) x y),
      HoArrow.map ((pinnedMap ψ).app (op ⦋1⦌)) (HoArrow.map ((pinnedMap φ).app (op ⦋1⦌))
        (⟨x, y, d⟩ : HoArrow ((pinned Y'').obj (op ⦋1⦌)))) =
      HoArrow.map ((pinnedMap (φ ≫ ψ)).app (op ⦋1⦌))
        (⟨x, y, d⟩ : HoArrow ((pinned Y'').obj (op ⦋1⦌))) := fun d =>
    (HoArrow.map_map _ _ _).trans
      (congrArg (fun t => HoArrow.map (NatTrans.app t (op ⦋1⦌))
        (⟨x, y, d⟩ : HoArrow ((pinned Y'').obj (op ⦋1⦌)))) (pinnedMap_comp φ ψ))
  have e' := (key c).trans ((congrArg (fun d => (⟨_, _, d⟩ :
    HoArrow ((pinned Y).obj (op ⦋1⦌)))) e).trans (key c').symm)
  have hxy' : marksOf (mapPoint (pinnedMap φ) x) = marksOf (mapPoint (pinnedMap φ) y) :=
    funext fun v => (marksOf_mapPoint x v).trans ((congrArg (mapPoint φ) (congrFun hxy v)).trans
      (marksOf_mapPoint y v).symm)
  exact h₁ x y hxy (h₂ _ _ hxy'
    (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e').2)).2))

/-- The map of pinned spaces is bijective on classes of arrows between edges with equal marks. -/
def BijectiveOnCells (φ : Y' ⟶ Y) : Prop :=
  ∀ x y : levelPoint (pinned Y') 1, marksOf x = marksOf y →
    Function.Bijective (SSet.mapπ₀ (mapSpace.map ((pinnedMap φ).app (op ⦋1⦌)) x y))

/-- A map bijective on cells is injective on them. -/
theorem BijectiveOnCells.injectiveOnCells {φ : Y' ⟶ Y} (h : BijectiveOnCells φ) :
    InjectiveOnCells φ := fun x y hxy => (h x y hxy).1

/-- Bijectivity on classes of arrows between two points composes. -/
theorem bijective_mapπ₀_mapSpace_map_comp {Z Z' Z'' : SimplicialObject SSet.{u}} (α : Z ⟶ Z')
    (β : Z' ⟶ Z'') {x y : (Z _⦋0⦌) _⦋0⦌}
    (h₁ : Function.Bijective (SSet.mapπ₀ (mapSpace.map α x y)))
    (h₂ : Function.Bijective (SSet.mapπ₀ (mapSpace.map β ((α.app (op ⦋0⦌)).app (op ⦋0⦌) x)
      ((α.app (op ⦋0⦌)).app (op ⦋0⦌) y)))) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map (α ≫ β) x y)) := by
  rw [← mapSpace.map_comp]
  refine (congrArg Function.Bijective (funext fun c => ?_)).mpr (h₂.comp h₁)
  exact SSet.mapπ₀_comp_apply _ _ c

/-- Maps bijective on cells compose. -/
theorem BijectiveOnCells.comp {φ : Y'' ⟶ Y'} {ψ : Y' ⟶ Y} (h₁ : BijectiveOnCells φ)
    (h₂ : BijectiveOnCells ψ) : BijectiveOnCells (φ ≫ ψ) := fun x y hxy => by
  rw [← Bridge.pinnedMap_comp, NatTrans.comp_app]
  exact bijective_mapπ₀_mapSpace_map_comp _ _ (h₁ x y hxy) (h₂ _ _ (funext fun v =>
    (marksOf_mapPoint x v).trans ((congrArg (mapPoint φ) (congrFun hxy v)).trans
      (marksOf_mapPoint y v).symm)))

/-- The pseudofunctor of a map injective on cells is faithful on 2-morphisms. -/
theorem InjectiveOnCells.faithful {φ : Y' ⟶ Y} (h : InjectiveOnCells φ)
    {hr' : ∀ a, IsSegalSpace (Y'.obj a)}
    {hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)}
    {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    (a b : MarkedBicat (isMarked_pinned hr' hc')) :
    ((pinnedMarkMap φ hr' hc' hr hc).pseudofunctor.mapFunctor a b).Faithful :=
  ⟨fun {f g} _ _ e => h f.edge g.edge ((marksOf_edge hr' hc' f).trans
    (marksOf_edge hr' hc' g).symm) e⟩

/-- A levelwise component inclusion is injective on cells. -/
theorem injectiveOnCells_of_componentInclusion {φ : Y' ⟶ Y}
    (hφ : ∀ a b, IsComponentInclusion ((φ.app a).app b))
    (hY : ∀ a, IsSegalSpace (Y.obj a)) : InjectiveOnCells φ := fun x y _ => by
  have hp : ∀ b, IsComponentInclusion (((pinnedMap φ).app (op ⦋1⦌)).app b) := fun b =>
    (hφ _ _).hoPullback_map
      (isComponentInclusion_vertexPower_map
        (isComponentInclusion_discrete_map ((hφ _ _).injective _)) _)
      (isComponentInclusion_vertexPower_map (hφ _ _) _)
      (congrArg (fun t => (t.app (op ⦋1⦌)).app b) (vertexLeg_naturality φ))
      (congrArg (fun t => (t.app (op ⦋1⦌)).app b) (markLeg_naturality φ))
  have hK : ∀ n : ℕ, SSet.KanComplex (((pinned Y).obj (op ⦋1⦌)) _⦋n⦌) := fun n =>
    (isSegalSpace_pinned_row hY _).kanComplex_obj (op ⦋n⦌)
  have := kanComplex_mapSpace hK
    ((((pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x)
    ((((pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y)
  exact injective_mapπ₀_of_componentInclusion (isComponentInclusion_mapSpace_map hp x y)

variable {ψ : Y' ⟶ Y} (hY : ∀ a, IsSegalSpace (Y.obj a)) (hY' : ∀ a, IsSegalSpace (Y'.obj a))

include hY hY' in
/-- Along a map cartesian over the vertices the pinned source is the homotopy pullback of the
pinned target along the map of marks. -/
theorem isHomotopyPullback_pinnedMap_of_cartesian (a b : SimplexCategoryᵒᵖ)
    (hψ : IsHomotopyPullback ((ψ.app a).app b) (((vertexLeg Y').app a).app b)
      (((vertexLeg Y).app a).app b) (((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b)) :
    IsHomotopyPullback (((pinnedMap ψ).app a).app b) (((marksLeg Y').app a).app b)
      (((marksLeg Y).app a).app b)
      (((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app a).app b) := by
  have := (hY a).kanComplex_obj b
  have := (hY' a).kanComplex_obj b
  have := (hY (op ⦋0⦌)).kanComplex_obj b
  have := (hY' (op ⦋0⦌)).kanComplex_obj b
  have := discrete_kanComplex.{u} (levelPoint Y 0)
  have := discrete_kanComplex.{u} (levelPoint Y' 0)
  have := kanComplex_vertexPower a ((Y _⦋0⦌).obj b)
  have := kanComplex_vertexPower a ((Y' _⦋0⦌).obj b)
  have : SSet.KanComplex ((marksRow Y a).obj b) :=
    kanComplex_vertexPower a (discrete.obj (levelPoint Y 0))
  have : SSet.KanComplex ((marksRow Y' a).obj b) :=
    kanComplex_vertexPower a (discrete.obj (levelPoint Y' 0))
  have : SSet.KanComplex (((vertexRows (Y _⦋0⦌)).obj a).obj b) :=
    kanComplex_vertexPower a ((Y _⦋0⦌).obj b)
  have : SSet.KanComplex (((vertexRows (Y' _⦋0⦌)).obj a).obj b) :=
    kanComplex_vertexPower a ((Y' _⦋0⦌).obj b)
  let f : (Y.obj a).obj b ⟶ ((vertexRows (Y _⦋0⦌)).obj a).obj b := ((vertexLeg Y).app a).app b
  let f' : (Y'.obj a).obj b ⟶ ((vertexRows (Y' _⦋0⦌)).obj a).obj b :=
    ((vertexLeg Y').app a).app b
  let g : (marksRow Y a).obj b ⟶ ((vertexRows (Y _⦋0⦌)).obj a).obj b := ((markLeg Y).app a).app b
  let g' : (marksRow Y' a).obj b ⟶ ((vertexRows (Y' _⦋0⦌)).obj a).obj b :=
    ((markLeg Y').app a).app b
  let d : (marksRow Y' a).obj b ⟶ (marksRow Y a).obj b :=
    ((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app a).app b
  let γ : ((vertexRows (Y' _⦋0⦌)).obj a).obj b ⟶ ((vertexRows (Y _⦋0⦌)).obj a).obj b :=
    ((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b
  have h₁ : f' ≫ γ = (ψ.app a).app b ≫ f :=
    congrArg (fun t => (t.app a).app b) (vertexLeg_naturality ψ)
  have h₂ : g' ≫ γ = d ≫ g := congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ)
  have w : hoPullback.map (f := f') (g := g') (f' := f) (g' := g) ((ψ.app a).app b) d γ h₁ h₂ ≫
      hoPullback.map (f := f) (g := g) (f' := 𝟙 _) (g' := g) f (𝟙 _) (𝟙 _) (by simp) (by simp) =
      hoPullback.map (f := f') (g := g') (f' := 𝟙 _) (g' := g') f' (𝟙 _) (𝟙 _) (by simp)
        (by simp) ≫
      hoPullback.map (f := 𝟙 _) (g := g') (f' := 𝟙 _) (g' := g) γ d γ (by simp) h₂ := by
    rw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ h₁.symm (by simp) (by simp)
  have hM : IsWeakEquivalence (hoPullback.lift (show d ≫ 𝟙 _ = 𝟙 _ ≫ d by simp)) :=
    isWeakEquivalence_hoPullback_lift_id_left d
  have hV : IsWeakEquivalence (hoPullback.lift (show γ ≫ 𝟙 _ = 𝟙 _ ≫ γ by simp)) :=
    isWeakEquivalence_hoPullback_lift_id_left γ
  have := kanComplex_hoPullback f g
  have := kanComplex_hoPullback f' g'
  have := kanComplex_hoPullback (𝟙 _) g
  have := kanComplex_hoPullback (𝟙 _) g'
  have key := IsHomotopyPullback.of_isWeakEquivalence_lift w
    (isWeakEquivalence_lift_hoPullback_map (hp₁ := h₁) (hq₁ := h₂)
      (hp₂ := (Category.comp_id f').trans (Category.comp_id f').symm)
      (hq₂ := (Category.comp_id g').trans (Category.id_comp g').symm)
      (hf₁ := (Category.comp_id f).trans (Category.comp_id f).symm)
      (hg₁ := (Category.comp_id g).trans (Category.id_comp g).symm)
      (hf₂ := (Category.id_comp γ).trans (Category.comp_id γ).symm)
      (hg₂ := h₂) (wX := hψ.w) hψ.isWeakEquivalence_lift hM hV w)
  have hs := isWeakEquivalence_hoPullback_snd_of_isIso (𝟙 _) g
  have hs' := isWeakEquivalence_hoPullback_snd_of_isIso (𝟙 _) g'
  refine (isHomotopyPullback_iff_of_isWeakEquivalence
    (a := hoPullback.map (f := f') (g := g') (f' := f) (g' := g) ((ψ.app a).app b) d γ h₁ h₂)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) hs' hs ?_ ?_ ?_ ?_ key.w ?_).1 key
  · simp
    rfl
  · exact ((hoPullback.map_snd _ _ _ _ _).trans (Category.comp_id _)).trans
      (Category.id_comp _).symm
  · exact ((hoPullback.map_snd _ _ _ _ _).trans (Category.comp_id _)).trans
      (Category.id_comp _).symm
  · exact hoPullback.map_snd _ _ _ _ _
  · exact hoPullback.map_snd _ _ _
      (congrArg (fun t => (t.app a).app b) (vertexLeg_naturality ψ))
      (congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ))

include hY hY' in
/-- A map cartesian over the vertices, as a change of objects is, is bijective on cells. -/
theorem bijectiveOnCells_of_isHomotopyPullback
    (hψ : ∀ b, IsHomotopyPullback ((ψ.app (op ⦋1⦌)).app b)
      (((vertexLeg Y').app (op ⦋1⦌)).app b) (((vertexLeg Y).app (op ⦋1⦌)).app b)
      (((vertexRowsMap (ψ.app (op ⦋0⦌))).app (op ⦋1⦌)).app b)) :
    BijectiveOnCells ψ := fun x y hxy => by
  have hb := bijective_mapπ₀_pair (marksRowMap Y (op ⦋1⦌)) (isSegalSpace_pinned_row hY' _)
    (isSegalSpace_pinned_row hY _) (isSegalSpace_marksRow Y' _) (isSegalSpace_marksRow Y _)
    (isWeakEquivalence_marksRowMap Y _)
    (fun b => isHomotopyPullback_pinnedMap_of_cartesian hY hY' _ b (hψ b)) x y
  refine ⟨fun c c' e => hb.1 (Prod.ext e ?_), fun f => ?_⟩
  · exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (arrow_ext_of_discrete
      (marksRowMap Y' (op ⦋1⦌)) (isSegalSpace_marksRow Y' _)
      (isWeakEquivalence_marksRowMap Y' _)
      (a := HoArrow.map ((marksLeg Y').app (op ⦋1⦌))
        (⟨x, y, c⟩ : HoArrow ((pinned Y').obj (op ⦋1⦌))))
      (b := HoArrow.map ((marksLeg Y').app (op ⦋1⦌))
        (⟨x, y, c'⟩ : HoArrow ((pinned Y').obj (op ⦋1⦌))))
      rfl rfl)).2)).2
  · obtain ⟨d⟩ : Nonempty (SSet.π₀ (mapSpace (marksRow Y' (op ⦋1⦌))
        ((((marksLeg Y').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x)
        ((((marksLeg Y').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y))) := by
      rw [show ((((marksLeg Y').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x) =
        ((((marksLeg Y').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y) from hxy]
      exact ⟨SSet.π₀.mk (mapSpace.idPoint _ _)⟩
    obtain ⟨c, hc⟩ := hb.2 (f, d)
    exact ⟨c, congrArg Prod.fst hc⟩

end BraidedDualizability.FramedPart
