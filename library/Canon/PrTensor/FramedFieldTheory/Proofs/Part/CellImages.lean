/-
Cells of pinned spaces in the image of a component inclusion.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.AdjointLift
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFaithful

/-!
# Cells of pinned spaces in the image of a component inclusion

A component inclusion of bisimplicial spaces is full on those cells of the homotopy bicategory
of the pinned space whose underlying cell lies in the components of the image: the marks of a
cell between images are marks of the image.

## Main results

* `BraidedDualizability.FramedPart.exists_mapπ₀_eq_of_componentInclusion`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open scoped Bicategory

namespace BraidedDualizability.FramedPart

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {φ : Y' ⟶ Y}

/-- The component of the underlying cell of a class of arrows between pinned edges. -/
noncomputable def underlyingCell {x y : levelPoint (pinned Y) 1}
    (k : SSet.π₀ (mapSpace ((pinned Y).obj (op ⦋1⦌)) x y)) :
    SSet.π₀ ((Y.obj (op ⦋1⦌)).obj (op ⦋1⦌)) :=
  SSet.mapπ₀ (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌))
    (HoArrow.edgeClass (⟨x, y, k⟩ : HoArrow ((pinned Y).obj (op ⦋1⦌))))

/-- Between images, a class of arrows whose underlying cell lies in a component of the image
comes from a class of arrows. -/
theorem exists_mapπ₀_eq_of_componentInclusion (hφ : ∀ a b, IsComponentInclusion ((φ.app a).app b))
    {x y : levelPoint (pinned Y') 1}
    (k : SSet.π₀ (mapSpace ((pinned Y).obj (op ⦋1⦌))
      (mapPoint (pinnedMap φ) x) (mapPoint (pinnedMap φ) y)))
    (hk : underlyingCell k ∈ Set.range (SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋1⦌)))) :
    ∃ c, SSet.mapπ₀ (mapSpace.map ((pinnedMap φ).app (op ⦋1⦌)) x y) c = k := by
  have h₀ : ∀ b, IsComponentInclusion ((vertexRowsMap (φ.app (op ⦋0⦌))).app (op ⦋1⦌) |>.app b) :=
    fun b => isComponentInclusion_vertexPower_map (hφ _ _) _
  have hd : ∀ b, IsComponentInclusion
      ((vertexRowsMap (pointsSpaceMap (φ.app (op ⦋0⦌)))).app (op ⦋1⦌) |>.app b) := fun _ =>
    isComponentInclusion_vertexPower_map
      (isComponentInclusion_discrete_map ((hφ _ _).injective _)) _
  have hp : ∀ b, IsComponentInclusion (((pinnedMap φ).app (op ⦋1⦌)).app b) := fun b =>
    (hφ _ _).hoPullback_map (hd b) (h₀ b)
      (congrArg (fun t => (t.app (op ⦋1⦌)).app b) (vertexLeg_naturality φ))
      (congrArg (fun t => (t.app (op ⦋1⦌)).app b) (markLeg_naturality φ))
  obtain ⟨t, rfl⟩ := k.mk_surjective
  refine exists_mapπ₀_eq hp t ?_
  let p := (hoPullback.fst _ _).app (op ⦋0⦌) t
  have hfst : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) p ∈
      Set.range (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) := by
    obtain ⟨c, hc⟩ := hk
    obtain ⟨a, rfl⟩ := c.mk_surjective
    rw [SSet.mapπ₀_mk] at hc
    refine ((hφ _ _).mem_range_of_π₀_eq (hc.trans ?_)).1 ⟨a, rfl⟩
    exact (congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ t)).trans (SSet.mapπ₀_mk _ p)
  obtain ⟨q, hq⟩ := (mem_range_ends hp t).1
  have hsnd : (hoPullback.snd _ _).app (op ⦋0⦌) p ∈
      Set.range (((vertexRowsMap (pointsSpaceMap (φ.app (op ⦋0⦌)))).app
        (op ⦋1⦌)).app (op ⦋1⦌) |>.app (op ⦋0⦌)) := by
    refine ⟨(hoPullback.snd _ _).app (op ⦋0⦌) q, ?_⟩
    have e := congrArg (fun z => (hoPullback.snd _ _).app (op ⦋0⦌) z) hq
    refine Eq.trans ?_ (e.trans ?_)
    · exact (congrArg (fun h => h.app (op ⦋0⦌) q) (hoPullback.map_snd _ _ _
        (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (vertexLeg_naturality φ))
        (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (markLeg_naturality φ)))).symm
    · let θ : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
      exact congrArg (fun h => h.app (op ⦋0⦌) p) (hoPullback.map_snd
        ((Y.obj (op ⦋1⦌)).map θ) _ _ (((vertexLeg Y).app (op ⦋1⦌)).naturality θ).symm
        (((markLeg Y).app (op ⦋1⦌)).naturality θ).symm)
  obtain ⟨ψ, hψ⟩ := IsComponentInclusion.exists_lift_hoPullback (hφ _ _) (hd (op ⦋1⦌))
    (h₀ (op ⦋1⦌))
    (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋1⦌)) (vertexLeg_naturality φ))
    (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋1⦌)) (markLeg_naturality φ))
    (SSet.yonedaEquiv.symm p)
    (fun s => by
      erw [symm_comp_eq_const]
      exact (const_app_vertex _ s).symm ▸ hfst)
    (fun s => by
      erw [symm_comp_eq_const]
      exact (const_app_vertex _ s).symm ▸ hsnd)
  exact ⟨SSet.yonedaEquiv ψ, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))⟩

end BraidedDualizability.FramedPart
