/-
The 2-cells of a marked fibre over a part on two classes of cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartRange
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFibre

/-!
# The marked fibre over a part

Over a part of marked cells on two classes, a 2-cell of the marked fibre with sides over the
part lies over the part exactly when its marked cell is in the second class.

* `BraidedDualizability.RigidField.mem_range_fibreInclusion_iff_mem`,
  `isComponentInclusion_and_mem_range_iff_of_eq`: the 2-cells over the part.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open MonoidalCategory CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.FramedPart

variable {E Y Y' Z : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : E _⦋0⦌ ⟶ discreteSpace S} {θ : E ⟶ Z} {ψ : Y ⟶ Z} {ι : Y' ⟶ Y}

/-- A point is in the image exactly when its second point is. -/
theorem mem_range_fibreInclusion_iff (hι : ∀ a b, IsComponentInclusion ((ι.app a).app b))
    {a b : SimplexCategoryᵒᵖ} (w : (((hoPullbackRows θ ψ).obj a).obj b) _⦋0⦌) :
    w ∈ Set.range ((((fibreInclusion θ ψ ι).app a).app b).app (op ⦋0⦌)) ↔
      (((hoPullbackRows.snd θ ψ).app a).app b).app (op ⦋0⦌) w ∈
        Set.range (((ι.app a).app b).app (op ⦋0⦌)) := by
  refine ⟨?_, mem_range_fibreInclusion θ ψ ι hι w⟩
  rintro ⟨y, rfl⟩
  exact ⟨_, (congrArg (fun t => ((t.app a).app b).app (op ⦋0⦌) y)
    (fibreInclusion_snd θ ψ ι)).symm⟩

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open FramedPart

/-- The faces of the index of 2-cells in their direction. -/
theorem arrShape_face_eq (e : Fin 2) :
    eqToHom arrShape_eq ≫ globularFace (1 : Fin 4) e ≫ eqToHom squareShape_eq.symm =
      cellIndexMap 2 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) := by
  funext l
  fin_cases l <;> simp [globularFace] <;> rfl

/-- The 2-cells whose images along a map to the cells of a space lie in a class. -/
abbrev cellsPreimage {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {W : SimplicialObject (SimplicialObject SSet.{u + 1})} (s : W ⟶ (C.obj (1 : ℕ)).cells 1)
    (G : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)) : Set (((W _⦋1⦌) _⦋1⦌) _⦋0⦌) :=
  {c | ((s.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c ∈ G}

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {E Z : SimplicialObject (SimplicialObject SSet.{u + 1})} (θ : E ⟶ Z)
  (ψ : (C.obj (1 : ℕ)).cells 1 ⟶ Z)
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ C}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
  {V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)}
  {G : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)}
  (hU : CellUnits C V G) (L : CellLaws C V G) (hC : IsSymmetricMonoidal C)
  (hr : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
    z ∈ cellPart cellShapes (cellClasses C V G) m K)

include hι hU L hC hr

/-- **A 2-cell with sides over the part is over it exactly when its second point is in the second
class.** -/
theorem mem_range_fibreInclusion_iff_mem (c : (((hoPullbackRows θ ψ) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (h₀ : edgeSource ((hoPullbackRows θ ψ) _⦋1⦌) c ∈ Set.range ((((fibreInclusion θ ψ
      (Bridge.cellsMap 1 (ι.app (1 : ℕ)))).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)))
    (h₁ : edgeTarget ((hoPullbackRows θ ψ) _⦋1⦌) c ∈ Set.range ((((fibreInclusion θ ψ
      (Bridge.cellsMap 1 (ι.app (1 : ℕ)))).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))) :
    c ∈ Set.range ((((fibreInclusion θ ψ (Bridge.cellsMap 1 (ι.app (1 : ℕ)))).app (op ⦋1⦌)).app
      (op ⦋1⦌)).app (op ⦋0⦌)) ↔
      (((hoPullbackRows.snd θ ψ).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c ∈ G := by
  let υ := Bridge.cellsMap 1 (ι.app (1 : ℕ))
  have hυ : ∀ a b, IsComponentInclusion ((υ.app a).app b) := fun _ _ => hι _ _
  let z : ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ :=
    (((hoPullbackRows.snd θ ψ).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c
  refine (mem_range_fibreInclusion_iff (θ := θ) (ψ := ψ) (ι := υ) hυ c).trans
    ((hr (1 : ℕ) (op squareShape) z).trans
    ((mem_cellPart_squareShape_iff_mem hU L hC).trans ⟨And.left, fun h => ⟨h, fun i => ?_⟩⟩))
  rw [arrShape_face_eq]
  have key : ∀ f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌,
      (((hoPullbackRows θ ψ) _⦋1⦌).map f.op).app (op ⦋0⦌) c ∈ Set.range ((((fibreInclusion θ ψ
        υ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
      ((C.obj (1 : ℕ)).map (cellIndexMap 2 (𝟙 ⦋1⦌) f).op).app (op ⦋0⦌) z ∈ V := by
    intro f hf
    have h' := (hr (1 : ℕ) (op arrShape) _).1
      ((mem_range_fibreInclusion_iff (θ := θ) (ψ := ψ) (ι := υ) hυ _).1 hf)
    have e := congrArg (fun t => t.app (op ⦋0⦌) c)
      (((hoPullbackRows.snd θ ψ).app (op ⦋1⦌)).naturality f.op)
    exact (mem_cellPart_arrShape_iff_mem hU L hC).1 (e ▸ h')
  fin_cases i
  · exact key _ h₀
  · exact key _ h₁

/-- The same for a space given as equal to the fibre product, with its maps. -/
theorem isComponentInclusion_and_mem_range_iff_of_eq
    {W : SimplicialObject (SimplicialObject SSet.{u + 1})} (e : W = hoPullbackRows θ ψ)
    {i : hoPullbackRows θ (Bridge.cellsMap 1 (ι.app (1 : ℕ)) ≫ ψ) ⟶ W}
    (hi : HEq i (fibreInclusion θ ψ (Bridge.cellsMap 1 (ι.app (1 : ℕ)))))
    {s : W ⟶ (C.obj (1 : ℕ)).cells 1} (hs : HEq s (hoPullbackRows.snd θ ψ)) :
    (∀ a b, IsComponentInclusion ((i.app a).app b)) ∧
      ∀ c : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌,
        edgeSource (W _⦋1⦌) c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
        edgeTarget (W _⦋1⦌) c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
        (c ∈ Set.range (((i.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) ↔ c ∈ cellsPreimage s G) := by
  subst e
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hs
  exact ⟨fun a b => isComponentInclusion_fibreInclusion θ ψ _ (fun _ _ => hι _ _) a b,
    mem_range_fibreInclusion_iff_mem θ ψ hι hU L hC hr⟩

end BraidedDualizability.RigidField

end
