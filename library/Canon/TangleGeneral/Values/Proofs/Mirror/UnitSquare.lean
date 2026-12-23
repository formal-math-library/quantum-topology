import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit
import Canon.TangleGeneral.Values.Proofs.Mirror.Adjunction

/-!
# Units of adjunctions with the first direction read backwards

A square carrying the unit of an adjunction `f ⊣ g` carries, when the first direction is read
backwards, the unit of the adjunction with the two adjoints exchanged.  Adjointable morphisms
stay adjointable.

## Main definitions and results

* `TangleGeneral.Values.pinnedMirror`: the pinned space read backwards as such a map.
* `TangleGeneral.Values.isUnitSquare_reverseFirst`
* `TangleGeneral.Values.isAdjointable_reverseFirst`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace TangleGeneral.Values

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- The pinned space read backwards is the pinned space of the space read backwards, with the
same marks. -/
noncomputable def pinnedMirror :
    MirrorMap (isMarked_pinned hrows hcols)
      (isMarked_pinned (isSegalSpace_reverseFirst_row hrows)
        (isSegalSpace_reverseFirst_column hcols)) where
  space := (pinnedReverse Y).hom
  marks := id
  markOf_antiPoint x :=
    congrArg (fun k ↦ (vertexPower.π (op ⦋0⦌) _ (0 : Fin 1)).app (op ⦋0⦌)
      ((k : ((pinned Y _⦋0⦌).obj (op ⦋0⦌) : SSet.{u}) ⟶ _).app (op ⦋0⦌) x))
      (hoPullback.map_snd (𝟙 ((Y.obj (op ⦋0⦌)).obj (op ⦋0⦌))) _ _
        (congrArg (fun t ↦ (t.app (op ⦋0⦌)).app (op ⦋0⦌)) (vertexLeg_vertexReverse Y))
        (congrArg (fun t ↦ (t.app (op ⦋0⦌)).app (op ⦋0⦌)) (markLeg_vertexReverse Y)))

/-- The image under the mirror covers the same point. -/
theorem mapPoint_pinnedι_mirror {n : ℕ} (L : levelPoint (pinned Y) n) :
    mapPoint (pinnedι (reverseFirst.obj Y)) (antiPoint (pinnedMirror hrows hcols).space L) =
      mapPoint (pinnedι Y) L :=
  congrArg (fun t : reverseFirst.obj (pinned Y) ⟶ reverseFirst.obj Y =>
    ((t.app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) L) (pinnedReverse_hom_comp_pinnedι Y)

/-- **A square carrying a unit, read backwards, carries a unit.** -/
theorem isUnitSquare_reverseFirst {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsUnitSquare hrows hcols U z) :
    IsUnitSquare (Y := reverseFirst.obj Y) (isSegalSpace_reverseFirst_row hrows)
      (isSegalSpace_reverseFirst_column hcols) U z := by
  obtain ⟨L, P, k, w, a, b, f, g, i₀₁, i₁₂, φ, adj, hL, hk, hw, hi, hj, hφ, hη⟩ := hU
  let F := pinnedMirror hrows hcols
  obtain ⟨φ', adj', hφ', hη'⟩ := F.exists_unit (ω := L) (ω' := P) adj
    (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1) (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2)
    (of_decide_eq_true rfl : (0 : Fin 2) ≤ 1) hη
  refine ⟨antiPoint F.space L, antiPoint F.space P,
    ((F.space.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k,
    F.toEdge (i := (0 : Fin 2)) (j := 1) (i' := (0 : Fin 3)) (j' := 2) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) w, F.obj a, F.obj b, F.arr g, F.arr f,
    F.toArr (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2) i₁₂,
    F.toArr (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1) i₀₁, φ', adj',
    (mapPoint_pinnedι_mirror hrows hcols L).trans hL, ?_, ?_,
    F.isIso_toArr _ i₁₂, F.isIso_toArr _ i₀₁, hφ', hη'⟩
  · refine Eq.trans ?_ hk
    exact congrArg (fun t : reverseFirst.obj (pinned Y) ⟶ reverseFirst.obj Y =>
      ((t.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k) (pinnedReverse_hom_comp_pinnedι Y)
  · refine (IsPinned.arrow_antiCell F.space _ _ w).trans ?_
    exact (congrArg (HoArrow.map _) hw).trans (HoArrow.map_ofEdge _ _)

include hrows hcols in
/-- **Adjointable morphisms are adjointable read backwards.** -/
theorem isAdjointable_reverseFirst (hc : IsCompleteSegalSpace (Y _⦋2⦌)) {f : levelPoint Y 1}
    (hf : IsAdjointable Y f) : IsAdjointable (reverseFirst.obj Y) f := by
  refine ⟨{g | IsAdjointable Y g}, hf, fun g hg ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨z, hz, e₁, h₁⟩ := IsAdjointable.exists_left (Y := Y) (f := g) hg
    obtain ⟨ω, hω, p, q⟩ := exists_isAdjunctionCell_reverseFirst hrows hcols hc hz
    exact ⟨ω, hω, p.trans e₁, IsAdjointable.congr (f := edgeOf Y z 1 2) q.symm h₁⟩
  · obtain ⟨z, hz, e₁, h₁⟩ := IsAdjointable.exists_right (Y := Y) (f := g) hg
    obtain ⟨ω, hω, p, q⟩ := exists_isAdjunctionCell_reverseFirst hrows hcols hc hz
    exact ⟨ω, hω, q.trans e₁, IsAdjointable.congr (f := edgeOf Y z 2 3) p.symm h₁⟩

end TangleGeneral.Values
