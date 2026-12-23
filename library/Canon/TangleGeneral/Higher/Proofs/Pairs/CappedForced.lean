import Canon.TangleGeneral.Higher.Proofs.Pairs.ExchangeMembers
import Canon.TangleGeneral.Higher.Proofs.Pairs.OldCorner
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.ExchangeExport

/-!
# Old data joined to a capped corner are forced

A corner is capped when every map to a solid with adjoints makes it a universal cap.  Old data
with moving marks have degenerate regular boxes, so when their corner is joined, at one parameter
in each component, to a capped one, they are members of exchanges and every map into the target
lies over their units.  The corner need not come from values of planar members
in the solid itself: it may come from the solid read backwards.

## Main definitions

* `TangleGeneral.Higher.IsCappedCorner c`: a corner which is a universal cap in every solid with
  adjoints.

## Main results

* `TangleGeneral.Higher.exists_forced_member_of_capped`: **members of exchanges are forced.**
* `TangleGeneral.Higher.exists_forced_member_of_cappedMark`: with moving marks, in dimension three
  and more.
* `TangleGeneral.Higher.exists_forced_member_of_cappedMark_dimensionTwo`: in dimension two.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (pairFace_mem pairFace_mem_old)
open CobordismLow.Local (pairOld pairCorner pairCorner_le_old)
open CobordismGeneral.Generation (cubeOld cubeRegion)
open CobordismGeneral.Values (consIndex)
open CobordismGeneral.Exchange
open TangleGeneral.Local (classesOver)
open TangleGeneral.Continuous (movingMark)
open TangleGeneral.Values (shape shapeMap plane solid solidIndex edgePlane IsSolid cubeReading
  cubeFaces_pairOld_le cubeUnitClasses IsDegenerateBox)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

/-- **A capped corner**: one which every map to a solid with adjoints makes a universal cap. -/
def IsCappedCorner {Z : Local.Diagram 3}
    (c : (shape pairCorner).toDiagram ⟶ edgePlane Z) : Prop :=
  ∀ {Z' : Local.Diagram 3} (hZ : IsSolid Z'),
    AdmitsAdjoints 1 Z' → AdmitsAdjoints 2 Z' → ∀ φ : Z ⟶ Z',
      SSet.π₀.mk (mapSpace.ofHom (c ≫ Functor.whiskerLeft (consIndex (.mk 1) 2).op φ)) ∈
        Values.capClasses hZ.isPlane_edgePlane

/-- The corner at the second handle is capped. -/
theorem isCappedCorner_exchangeCorner {Z : Local.Diagram 3} {τ : Values.ModelTheory Z}
    (hτ : τ.AllowsSheared) (hf : τ.AllowsFolds) : IsCappedCorner (Values.exchangeCorner hτ) :=
  fun hZ hA₁ hA₂ φ ↦ hZ.mk_exchangeCorner_comp_mem_capClasses hτ hf hA₁ hA₂ φ

section Capped

variable {j : ℕ} {X : Local.Diagram (j + 3)} {C : Local.Diagram (j + 3)}

variable {S : SSet.{0}} {V : (shape (cubeOld (j + 1))).toDiagram ⋙ tensorRight S ⟶ X}

/-- **Old data with degenerate regular boxes whose corner is joined to a capped one**, at one
parameter in each component, **are forced.** -/
theorem exists_forced_member_of_capped {k : ℕ} (hC : IsTangleTarget k C) (hk : k ≤ j + 1)
    (hV : ∀ a : S _⦋0⦌, ∃ (a' : S _⦋0⦌)
      (c : (shape pairCorner).toDiagram ⟶ edgePlane (solid j X)),
      SSet.π₀.mk a' = SSet.π₀.mk a ∧ IsCappedCorner c ∧
      ∃ w : (shape pairOld).toDiagram ⟶ plane (j + 1) X,
        mapSpace.ofHom w = (cubeReading (j + 1) (cubeFaces_pairOld_le _) X).app (op ⦋0⦌)
            (mapSpace.ofHom (Local.insertAt _ a' ≫ V)) ∧
          IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
            (SimplexCategory.δ (2 : Fin 3))
            (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
              (by decide)) ∧
          IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
            (SimplexCategory.δ (0 : Fin 3))
            (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
              (by decide)) ∧
          SSet.π₀.mk (mapSpace.ofHom (c ≫ eqToHom (Values.edgePlane_solid j X))) =
            SSet.π₀.mk (mapSpace.ofHom (shapeMap pairCorner_le_old ≫ w)))
    (a : S _⦋0⦌) :
    ∃ (a' : S _⦋0⦌) (u : (shape (cubeOld (j + 1))).toDiagram ⟶ X),
      SSet.π₀.mk a' = SSet.π₀.mk a ∧
      mapSpace.ofHom u = (Local.member _ X S).app (op ⦋0⦌) (a', mapSpace.ofHom V) ∧
      classesOver (Canon.InjectiveReplacement.obj C) u
        (cubeUnitClasses (Values.plane_replacement hC (hk.trans (Nat.le_succ _))).1) =
          Set.univ := by
  obtain ⟨a', c, e, hcap, w, hw, hleft, hright, hc⟩ := hV a
  have hZ := Values.isSolid_solid_of_isTangleTarget hC.replacement
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun K ↦ hC.kanComplex K.unop) hk
  exact ⟨a', Local.insertAt _ a' ≫ V, e,
    by rw [Values.member_app_vertex, Canon.mapSpace.precomp_ofHom],
    IsExchangeMember.classesOver_eq_univ (hZ := hZ) ⟨w, c, hw, hleft, hright, hc, fun φ ↦
      hcap hZ (Values.admitsAdjoints_solid_of_isTangleTarget hC.replacement Nat.one_pos (by decide)
          (by omega))
        (Values.admitsAdjoints_solid_of_isTangleTarget hC.replacement two_pos (by decide)
          (by omega))
        (Functor.whiskerLeft (solidIndex j).op φ)⟩ _⟩

end Capped

variable {k n l : ℕ} {S : SSet.{0}}

/-- **Old data with moving marks in dimension three and more are forced**, when at one parameter
in each component their corner is joined to a capped one. -/
theorem exists_forced_member_of_cappedMark {p : Fin (n + 1 + 2)}
    {C : Local.Diagram (k + (n + 1 + 2))} (hC : IsTangleTarget k C)
    (ι : S ⟶ (rowFrameSet k (n + 1 + 1) p : SSet.{0}))
    (hle : cubeOld (k + (n + 1)) ≤ cubeRegion (k + (n + 1)))
    (g : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1 + 1)))
    (u : (shape (cubeOld (k + (n + 1)))).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (n + 1 + 1) l).toDiagram)
    (hu : u ≫ (markedPart k (n + 1 + 1) l).ι =
      Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫
      movingMark (n := n + 1 + 2) (pairConfigurationTang (k := k) (n := n + 1) ι) g)
    (hc : ∀ a : S _⦋0⦌, ∃ (a' : S _⦋0⦌)
      (c : (shape pairCorner).toDiagram ⟶
        edgePlane (solid (k + n) (markedPart k (n + 1 + 1) l).toDiagram)),
      SSet.π₀.mk a' = SSet.π₀.mk a ∧ IsCappedCorner c ∧
      ∀ w : (shape pairOld).toDiagram ⟶ plane (k + n + 1) (markedPart k (n + 1 + 1) l).toDiagram,
        mapSpace.ofHom w = (cubeReading (k + n + 1) (cubeFaces_pairOld_le _) _).app (op ⦋0⦌)
            (mapSpace.ofHom (Local.insertAt _ a' ≫ u)) →
          SSet.π₀.mk (mapSpace.ofHom (c ≫ eqToHom (Values.edgePlane_solid (k + n) _))) =
            SSet.π₀.mk (mapSpace.ofHom (shapeMap pairCorner_le_old ≫ w)))
    (a : S _⦋0⦌) :
    ∃ (a' : S _⦋0⦌) (w : (shape (cubeOld (k + (n + 1)))).toDiagram ⟶
        (markedPart k (n + 1 + 1) l).toDiagram),
      SSet.π₀.mk a' = SSet.π₀.mk a ∧
      mapSpace.ofHom w = (Local.member _ _ S).app (op ⦋0⦌) (a', mapSpace.ofHom u) ∧
      classesOver (Canon.InjectiveReplacement.obj C) w
        (cubeUnitClasses (j := k + (n + 1))
          (Values.plane_replacement hC (Nat.le_add_right k (n + 1 + 1))).1) = Set.univ :=
  exists_forced_member_of_capped (j := k + n) hC (Nat.le_add_right k (n + 1)) (fun b ↦
    have ⟨a', c, e, hcap, h⟩ := hc b
    have ⟨w, hw, hleft, hright⟩ :=
      exists_degenerate_of_movingMark (k := k) (n := n + 1) ι hle a' g hu
    ⟨a', c, e, hcap, w, hw, hleft, hright, h w hw⟩) a

/-- **Old data with moving marks in dimension two are forced**, when at one parameter in each
component their corner is joined to a capped one. -/
theorem exists_forced_member_of_cappedMark_dimensionTwo {p : Fin (0 + 2)}
    {C : Local.Diagram (k + 1 + (0 + 2))} (hC : IsTangleTarget (k + 1) C)
    (ι : S ⟶ (rowFrameSet (k + 1) (0 + 1) p : SSet.{0}))
    (hle : cubeOld (k + 1 + 0) ≤ cubeRegion (k + 1 + 0))
    (g : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark (k + 1) (0 + 1)))
    (u : (shape (cubeOld (k + 1 + 0))).toDiagram ⋙ tensorRight S ⟶
      (markedPart (k + 1) (0 + 1) l).toDiagram)
    (hu : u ≫ (markedPart (k + 1) (0 + 1) l).ι =
      Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫
        movingMark (n := 0 + 2) (pairConfigurationTang (k := k + 1) (n := 0) ι) g)
    (hc : ∀ a : S _⦋0⦌, ∃ (a' : S _⦋0⦌)
      (c : (shape pairCorner).toDiagram ⟶
        edgePlane (solid k (markedPart (k + 1) (0 + 1) l).toDiagram)),
      SSet.π₀.mk a' = SSet.π₀.mk a ∧ IsCappedCorner c ∧
      ∀ w : (shape pairOld).toDiagram ⟶ plane (k + 1) (markedPart (k + 1) (0 + 1) l).toDiagram,
        mapSpace.ofHom w = (cubeReading (k + 1) (cubeFaces_pairOld_le _) _).app (op ⦋0⦌)
            (mapSpace.ofHom (Local.insertAt _ a' ≫ u)) →
          SSet.π₀.mk (mapSpace.ofHom (c ≫ eqToHom (Values.edgePlane_solid k _))) =
            SSet.π₀.mk (mapSpace.ofHom (shapeMap pairCorner_le_old ≫ w)))
    (a : S _⦋0⦌) :
    ∃ (a' : S _⦋0⦌) (w : (shape (cubeOld (k + 1 + 0))).toDiagram ⟶
        (markedPart (k + 1) (0 + 1) l).toDiagram),
      SSet.π₀.mk a' = SSet.π₀.mk a ∧
      mapSpace.ofHom w = (Local.member _ _ S).app (op ⦋0⦌) (a', mapSpace.ofHom u) ∧
      classesOver (Canon.InjectiveReplacement.obj C) w
        (cubeUnitClasses (j := k + 1 + 0)
          (Values.plane_replacement hC (Nat.le_add_right (k + 1) (0 + 1))).1) = Set.univ :=
  exists_forced_member_of_capped (j := k) hC le_rfl (fun b ↦
    have ⟨a', c, e, hcap, h⟩ := hc b
    have ⟨w, hw, hleft, hright⟩ :=
      exists_degenerate_of_movingMark (k := k + 1) (n := 0) ι hle a' g hu
    ⟨a', c, e, hcap, w, hw, hleft, hright, h w hw⟩) a

end TangleGeneral.Higher

end
