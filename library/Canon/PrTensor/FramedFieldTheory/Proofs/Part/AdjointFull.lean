/-
Maps of pinned spaces that are full on cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellImages

/-!
# Maps of pinned spaces that are full on cells

A map of bisimplicial spaces is full on cells when the map of pinned spaces reaches every class
of arrows between edges with equal marks; its pseudofunctor is then full on 2-morphisms, so
every adjunction between images lifts. Maps cartesian over the vertices are full on cells, and
so are component inclusions holding every cell between cells they hold.

## Main definitions and results

* `BraidedDualizability.FramedPart.FullOnCells`, `FullOnCells.comp`
* `fullOnCells_of_componentInclusion`
* `FullOnCells.liftsAdjunction`: adjunctions between images lift.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open scoped Bicategory

namespace BraidedDualizability.FramedPart

variable {Y Y' Y'' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The map of pinned spaces reaches every class of arrows between edges with equal marks. -/
def FullOnCells (φ : Y' ⟶ Y) : Prop :=
  ∀ x y : levelPoint (pinned Y') 1, marksOf x = marksOf y →
    Function.Surjective (SSet.mapπ₀ (mapSpace.map ((pinnedMap φ).app (op ⦋1⦌)) x y))

/-- A composite reaches every class of arrows between two points when both maps do. -/
theorem surjective_mapπ₀_mapSpace_comp {Z Z' Z'' : SimplicialObject SSet.{u}} (a : Z'' ⟶ Z')
    (b : Z' ⟶ Z) (x y : (Z'' _⦋0⦌) _⦋0⦌)
    (ha : Function.Surjective (SSet.mapπ₀ (mapSpace.map a x y)))
    (hb : Function.Surjective (SSet.mapπ₀ (mapSpace.map b ((a.app (op ⦋0⦌)).app (op ⦋0⦌) x)
      ((a.app (op ⦋0⦌)).app (op ⦋0⦌) y)))) :
    Function.Surjective (SSet.mapπ₀ (mapSpace.map (a ≫ b) x y)) := fun d => by
  obtain ⟨c', hc'⟩ := hb d
  obtain ⟨c, rfl⟩ := ha c'
  have key : (⟨_, _, SSet.mapπ₀ (mapSpace.map (a ≫ b) x y) c⟩ : HoArrow Z) = ⟨_, _, d⟩ :=
    (HoArrow.map_map a b (⟨x, y, c⟩ : HoArrow Z'')).symm.trans
      (congrArg (fun e => (⟨_, _, e⟩ : HoArrow Z)) hc')
  exact ⟨c, eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj key).2)).2⟩

/-- Maps full on cells compose. -/
theorem FullOnCells.comp {φ : Y'' ⟶ Y'} {ψ : Y' ⟶ Y} (h₁ : FullOnCells φ) (h₂ : FullOnCells ψ) :
    FullOnCells (φ ≫ ψ) := fun x y hxy => by
  have hxy' : marksOf (mapPoint (pinnedMap φ) x) = marksOf (mapPoint (pinnedMap φ) y) :=
    funext fun v => (marksOf_mapPoint x v).trans ((congrArg (mapPoint φ) (congrFun hxy v)).trans
      (marksOf_mapPoint y v).symm)
  rw [← pinnedMap_comp φ ψ]
  exact surjective_mapπ₀_mapSpace_comp ((pinnedMap φ).app (op ⦋1⦌))
    ((pinnedMap ψ).app (op ⦋1⦌)) x y (h₁ x y hxy) (h₂ _ _ hxy')

/-- A component inclusion holding every cell whose two ends it holds is full on cells. -/
theorem fullOnCells_of_componentInclusion {φ : Y' ⟶ Y}
    (hφ : ∀ a b, IsComponentInclusion ((φ.app a).app b))
    (hsat : ∀ z : ((Y.obj (op ⦋1⦌)).obj (op ⦋1⦌)) _⦋0⦌,
      (∀ j : Fin 2, ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) z ∈
        Set.range (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) →
      z ∈ Set.range (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌))) :
    FullOnCells φ := fun x y _ k => by
  have hp : ∀ b, IsComponentInclusion (((pinnedMap φ).app (op ⦋1⦌)).app b) := fun b =>
    (hφ _ _).hoPullback_map
      (isComponentInclusion_vertexPower_map
        (isComponentInclusion_discrete_map ((hφ _ _).injective _)) _)
      (isComponentInclusion_vertexPower_map (hφ _ _) _)
      (congrArg (fun t => (t.app (op ⦋1⦌)).app b) (vertexLeg_naturality φ))
      (congrArg (fun t => (t.app (op ⦋1⦌)).app b) (markLeg_naturality φ))
  obtain ⟨t, rfl⟩ := k.mk_surjective
  refine exists_mapπ₀_eq_of_componentInclusion hφ (SSet.π₀.mk t) ?_
  let p := (hoPullback.fst _ _).app (op ⦋0⦌) t
  let ι₁ := (pinnedι Y).app (op ⦋1⦌)
  have hi : ∀ (q : (((pinned Y').obj (op ⦋1⦌)) _⦋0⦌) _⦋0⦌),
      (ι₁.app (op ⦋0⦌)).app (op ⦋0⦌) ((((pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) q) =
        ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          ((((pinnedι Y').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) q) := fun q =>
    congrArg (fun h => h.app (op ⦋0⦌) q) (hoPullback.map_fst _ _ _
      (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (vertexLeg_naturality φ))
      (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (markLeg_naturality φ)))
  obtain ⟨⟨q₀, h₀⟩, q₁, h₁⟩ := mem_range_ends hp t
  have side : ∀ (j : Fin 2) q,
      (((pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) q =
        (((pinned Y).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) p →
      ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
          ((ι₁.app (op ⦋1⦌)).app (op ⦋0⦌) p) ∈
        Set.range (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) := fun j q hq =>
    ⟨_, (hi q).symm.trans ((congrArg _ hq).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (ι₁.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) (op ⦋0⦌)) p))⟩
  obtain ⟨c, hc⟩ := hsat ((ι₁.app (op ⦋1⦌)).app (op ⦋0⦌) p)
    (Fin.forall_fin_two.2 ⟨side 0 q₀ h₀, side 1 q₁ h₁⟩)
  refine ⟨SSet.π₀.mk c, (SSet.mapπ₀_mk _ c).trans ((congrArg SSet.π₀.mk hc).trans ?_)⟩
  exact ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ t)).trans (SSet.mapπ₀_mk _ p)).symm

variable {ψ : Y' ⟶ Y}

/-- A map bijective on cells is full on them. -/
theorem BijectiveOnCells.fullOnCells (h : BijectiveOnCells ψ) : FullOnCells ψ :=
  fun x y hxy => (h x y hxy).2

variable {hr' : ∀ a, IsSegalSpace (Y'.obj a)}
  {hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)}
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- Along a map full on cells every adjunction between images lifts. -/
theorem FullOnCells.liftsAdjunction (h : FullOnCells ψ)
    {a b : MarkedBicat (isMarked_pinned hr' hc')}
    {f : a ⟶ b} {g : b ⟶ a}
    (adj : (pinnedMarkMap ψ hr' hc' hr hc).pseudofunctor.map f ⊣
      (pinnedMarkMap ψ hr' hc' hr hc).pseudofunctor.map g) :
    LiftsAdjunction (pinnedMarkMap ψ hr' hc' hr hc).pseudofunctor f g := by
  let F := (pinnedMarkMap ψ hr' hc' hr hc).pseudofunctor
  have full : ∀ {a b : MarkedBicat (isMarked_pinned hr' hc')} {p q : a ⟶ b}
      (θ : F.map p ⟶ F.map q), ∃ η : p ⟶ q, F.map₂ η = θ := fun {a b p q} θ =>
    h p.edge q.edge ((marksOf_edge hr' hc' p).trans (marksOf_edge hr' hc' q).symm) θ
  obtain ⟨η, e⟩ := full ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv)
  obtain ⟨ε, e'⟩ := full ((F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv)
  exact ⟨adj, η, ε, by rw [e]; simp, by rw [e']; simp⟩

end BraidedDualizability.FramedPart
