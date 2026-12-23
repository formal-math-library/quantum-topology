/-
Fullness on cells of maps cartesian over vertices and of parts in them.
-/
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellImages

/-!
# Fullness on cells of changes of objects

Followed by a map bijective on cells, a component inclusion is full on the cells whose
lift lies in the part, a condition read on the lift: it has the given 1-morphisms as sides and
lies over the given cell. So adjunctions lift along the whole map from a part to the space of
which it is a marked part with new objects.

## Main results

* `BraidedDualizability.FramedPart.exists_map₂_eq_of_componentInclusion_comp`,
  `liftsAdjunction_of_componentInclusion_comp`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open scoped Bicategory

namespace BraidedDualizability.FramedPart

variable {Y Y' Y'' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The underlying cell of the image of a class is the image of the underlying cell. -/
theorem underlyingCell_mapπ₀ (φ : Y' ⟶ Y) {x y : levelPoint (pinned Y') 1}
    (k : SSet.π₀ (mapSpace ((pinned Y').obj (op ⦋1⦌)) x y)) :
    underlyingCell (SSet.mapπ₀ (mapSpace.map ((pinnedMap φ).app (op ⦋1⦌)) x y) k) =
      SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋1⦌)) (underlyingCell k) := by
  obtain ⟨p, rfl⟩ := k.mk_surjective
  dsimp only [underlyingCell, HoArrow.edgeClass]
  simp only [SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk ?_
  refine (congrArg (fun z => (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z)
    (congrArg (fun t => t.app (op ⦋0⦌) p) (hoPullback.map_fst _ _ _ _ _))).trans ?_
  exact congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
    ((hoPullback.fst _ _).app (op ⦋0⦌) p)) (pinnedMap_comp_pinnedι φ)

/-- The sides of the underlying cell of a class of arrows between two pinned edges. -/
theorem sides_underlyingCell {x y : levelPoint (pinned Y) 1}
    (k : SSet.π₀ (mapSpace ((pinned Y).obj (op ⦋1⦌)) x y)) :
    SSet.mapπ₀ ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (underlyingCell k) =
        SSet.π₀.mk (mapPoint (pinnedι Y) x) ∧
      SSet.mapπ₀ ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (underlyingCell k) =
        SSet.π₀.mk (mapPoint (pinnedι Y) y) := by
  obtain ⟨p, rfl⟩ := k.mk_surjective
  have e := hoPullback.π₀_mk_app_fst_eq _ _ p
  dsimp only [underlyingCell, HoArrow.edgeClass]
  constructor
  · rw [← SSet.mapπ₀_comp_apply, ← ((pinnedι Y).app (op ⦋1⦌)).naturality,
      SSet.mapπ₀_comp_apply]
    refine Eq.trans ?_ (SSet.mapπ₀_mk (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) x)
    refine congrArg (SSet.mapπ₀ _) ?_
    refine ((congrArg (SSet.mapπ₀ · _) (lift_fst
      (((pinned Y).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (((pinned Y).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).symm).trans
      (SSet.mapπ₀_comp_apply _ (fst _ _) _)).trans ?_
    refine (congrArg (SSet.mapπ₀ (fst _ _)) (((congrArg (SSet.mapπ₀ _)
      (SSet.mapπ₀_mk (hoPullback.fst _ _) p)).trans (SSet.mapπ₀_mk _ _)).trans e)).trans
        ((SSet.mapπ₀_mk _ _).trans ?_)
    exact congrArg SSet.π₀.mk ((ConcreteCategory.congr_hom (congrArg (NatTrans.app · (op ⦋0⦌))
      (lift_fst (SSet.const x : Δ[0] ⟶ _) (SSet.const y))) _).trans (const_app_vertex _ _))
  · rw [← SSet.mapπ₀_comp_apply, ← ((pinnedι Y).app (op ⦋1⦌)).naturality,
      SSet.mapπ₀_comp_apply]
    refine Eq.trans ?_ (SSet.mapπ₀_mk (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) y)
    refine congrArg (SSet.mapπ₀ _) ?_
    refine ((congrArg (SSet.mapπ₀ · _) (lift_snd
      (((pinned Y).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (((pinned Y).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).symm).trans
      (SSet.mapπ₀_comp_apply _ (snd _ _) _)).trans ?_
    refine (congrArg (SSet.mapπ₀ (snd _ _)) (((congrArg (SSet.mapπ₀ _)
      (SSet.mapπ₀_mk (hoPullback.fst _ _) p)).trans (SSet.mapπ₀_mk _ _)).trans e)).trans
        ((SSet.mapπ₀_mk _ _).trans ?_)
    exact congrArg SSet.π₀.mk ((ConcreteCategory.congr_hom (congrArg (NatTrans.app · (op ⦋0⦌))
      (lift_snd (SSet.const x : Δ[0] ⟶ _) (SSet.const y))) _).trans (const_app_vertex _ _))

/-- A class between images comes from one when every cell over it with the given sides lies in
the part. -/
theorem exists_mapπ₀_eq_of_componentInclusion_comp {ι : Y'' ⟶ Y'} {ψ : Y' ⟶ Y}
    (hι : ∀ a b, IsComponentInclusion ((ι.app a).app b)) (hψ : BijectiveOnCells ψ)
    {x y : levelPoint (pinned Y'') 1} (hxy : marksOf x = marksOf y)
    (k : SSet.π₀ (mapSpace ((pinned Y).obj (op ⦋1⦌))
      (mapPoint (pinnedMap (ι ≫ ψ)) x) (mapPoint (pinnedMap (ι ≫ ψ)) y)))
    (hk : ∀ c, SSet.mapπ₀ ((ψ.app (op ⦋1⦌)).app (op ⦋1⦌)) c = underlyingCell k →
      SSet.mapπ₀ ((Y'.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) c =
        SSet.π₀.mk (mapPoint ι (mapPoint (pinnedι Y'') x)) →
      SSet.mapπ₀ ((Y'.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) c =
        SSet.π₀.mk (mapPoint ι (mapPoint (pinnedι Y'') y)) →
      c ∈ Set.range (SSet.mapπ₀ ((ι.app (op ⦋1⦌)).app (op ⦋1⦌)))) :
    ∃ c, SSet.mapπ₀ (mapSpace.map ((pinnedMap (ι ≫ ψ)).app (op ⦋1⦌)) x y) c = k := by
  have hs : ∀ z : levelPoint (pinned Y'') 1,
      mapPoint (pinnedι Y') (mapPoint (pinnedMap ι) z) = mapPoint ι (mapPoint (pinnedι Y'') z) :=
    fun z => congrArg (fun t => mapPoint t z) (pinnedMap_comp_pinnedι ι)
  have hxy' : marksOf (mapPoint (pinnedMap ι) x) = marksOf (mapPoint (pinnedMap ι) y) :=
    funext fun v => (marksOf_mapPoint x v).trans
      ((congrArg (mapPoint ι) (congrFun hxy v)).trans (marksOf_mapPoint y v).symm)
  suffices ∀ t : pinned Y'' ⟶ pinned Y, pinnedMap ι ≫ pinnedMap ψ = t →
      ∀ k : SSet.π₀ (mapSpace ((pinned Y).obj (op ⦋1⦌)) (mapPoint t x) (mapPoint t y)),
      (∀ c, SSet.mapπ₀ ((ψ.app (op ⦋1⦌)).app (op ⦋1⦌)) c = underlyingCell k →
        SSet.mapπ₀ ((Y'.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) c =
          SSet.π₀.mk (mapPoint ι (mapPoint (pinnedι Y'') x)) →
        SSet.mapπ₀ ((Y'.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) c =
          SSet.π₀.mk (mapPoint ι (mapPoint (pinnedι Y'') y)) →
        c ∈ Set.range (SSet.mapπ₀ ((ι.app (op ⦋1⦌)).app (op ⦋1⦌)))) →
      ∃ c, SSet.mapπ₀ (mapSpace.map (t.app (op ⦋1⦌)) x y) c = k from
    this _ (Bridge.pinnedMap_comp ι ψ) k hk
  rintro _ rfl k hk
  obtain ⟨m, hm⟩ := (hψ _ _ hxy').2 k
  obtain ⟨c, rfl⟩ := exists_mapπ₀_eq_of_componentInclusion hι m
    (hk _ ((underlyingCell_mapπ₀ ψ m).symm.trans (congrArg underlyingCell hm))
      ((sides_underlyingCell m).1.trans (congrArg SSet.π₀.mk (hs x)))
      ((sides_underlyingCell m).2.trans (congrArg SSet.π₀.mk (hs y))))
  refine ⟨c, Eq.trans ?_ hm⟩
  rw [← SSet.mapπ₀_comp_apply, mapSpace.map_comp]
  rfl

section Map₂

variable {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {hr'' : ∀ a, IsSegalSpace (Y''.obj a)}
  {hc'' : ∀ b, IsSegalSpace (Y'' ⋙ (evaluation _ _).obj b)}
  {a b : MarkedBicat (isMarked_pinned hr'' hc'')}

/-- The cells over a cell between images, with the sides of two 1-morphisms, lie in the part. -/
def CellsOverInPart (ι : Y'' ⟶ Y') (ψ : Y' ⟶ Y) {φ : Y'' ⟶ Y} {f g : a ⟶ b}
    (θ : (pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor.map f ⟶
      (pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor.map g) : Prop :=
  ∀ c, SSet.mapπ₀ ((ψ.app (op ⦋1⦌)).app (op ⦋1⦌)) c = underlyingCell θ →
    SSet.mapπ₀ ((Y'.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) c =
      SSet.π₀.mk (mapPoint ι (mapPoint (pinnedι Y'') f.edge)) →
    SSet.mapπ₀ ((Y'.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) c =
      SSet.π₀.mk (mapPoint ι (mapPoint (pinnedι Y'') g.edge)) →
    c ∈ Set.range (SSet.mapπ₀ ((ι.app (op ⦋1⦌)).app (op ⦋1⦌)))

/-- **Fullness along a part in a change of objects.** A cell between images is the image of a
cell when the cells over it lie in the part. -/
theorem exists_map₂_eq_of_componentInclusion_comp {ι : Y'' ⟶ Y'} {ψ : Y' ⟶ Y} {φ : Y'' ⟶ Y}
    (e : ι ≫ ψ = φ) (hι : ∀ a b, IsComponentInclusion ((ι.app a).app b)) (hψ : BijectiveOnCells ψ)
    {f g : a ⟶ b}
    (θ : (pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor.map f ⟶
      (pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor.map g)
    (hθ : CellsOverInPart ι ψ θ) :
    ∃ η : f ⟶ g, (pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor.map₂ η = θ := by
  subst e
  exact exists_mapπ₀_eq_of_componentInclusion_comp hι hψ
    ((marksOf_edge hr'' hc'' f).trans (marksOf_edge hr'' hc'' g).symm) θ hθ

/-- An adjunction between images lifts along a part in a change of objects when the cells over
its unit and its counit, read between images of composites, lie in the part. -/
theorem liftsAdjunction_of_componentInclusion_comp {ι : Y'' ⟶ Y'} {ψ : Y' ⟶ Y} {φ : Y'' ⟶ Y}
    (e : ι ≫ ψ = φ) (hι : ∀ a b, IsComponentInclusion ((ι.app a).app b)) (hψ : BijectiveOnCells ψ)
    {f : a ⟶ b} {g : b ⟶ a}
    (adj : (pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor.map f ⊣
      (pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor.map g)
    (hη : CellsOverInPart ι ψ (((pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor.mapId a).hom ≫
        adj.unit ≫ ((pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor.mapComp f g).inv))
    (hε : CellsOverInPart ι ψ
      (((pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor.mapComp g f).hom ≫ adj.counit ≫
        ((pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor.mapId b).inv)) :
    LiftsAdjunction (pinnedMarkMap φ hr'' hc'' hr hc).pseudofunctor f g := by
  obtain ⟨η, e₁⟩ := exists_map₂_eq_of_componentInclusion_comp e hι hψ _ hη
  obtain ⟨ε, e₂⟩ := exists_map₂_eq_of_componentInclusion_comp e hι hψ _ hε
  exact ⟨adj, η, ε, by rw [e₁]; simp, by rw [e₂]; simp⟩

end Map₂

end BraidedDualizability.FramedPart
