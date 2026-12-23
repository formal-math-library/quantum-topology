import Canon.TangleGeneral.Values.Proofs.ForcedUnits.AlignedMirrored
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.AlignedSlide

/-!
# The ends of the slide of a corner

At its start the slide of a corner has the intervals of the configuration of a pair and at its end
those of the mirrored configuration at the shifted face; the bending cap goes from the one cubic to
the other.

## Main definitions

* `TangleGeneral.Values.prefixMap`: a map of plane indices with the whole cube in front.

## Main results

* `TangleGeneral.Values.ext_of_faceValue`: maps out of shapes are determined by their values.
* `TangleGeneral.Values.cornerSlide_start`, `cornerSlide_finish`: **the ends of the slide.**
* `TangleGeneral.Values.alignedSlideHeight_vertex`: the bending cap at the two ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismLow.Sites (pairProfile)
open CobordismGeneral.Generation (cubePairIndex prefixIndex prefixGrid)
open CobordismGeneral.Values (shiftVertices)
open TangleGeneral.Generation (mirrorGrid axisIndex faceIntervals chirality)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Maps out of a shape are determined by their values at its faces. -/
theorem ext_of_faceValue {N : ℕ} {K : Fin N → SimplexCategory} {s : Faces K}
    {Y : Local.Diagram N} {φ ψ : (shape s).toDiagram ⟶ Y}
    (e : ∀ (J : (Fin N → SimplexCategory)ᵒᵖ) (f : op K ⟶ J) (h : labelledFace f ∈ s),
      faceValue (mapSpace.ofHom φ) f h = faceValue (mapSpace.ofHom ψ) f h) : φ = ψ := by
  refine NatTrans.ext (funext fun J ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _
    fun x ↦ ?_)
  let u : op ⦋0⦌ ⟶ L := (SimplexCategory.const L.unop ⦋0⦌ 0).op
  have h₁ := NatTrans.naturality_apply (φ.app J) u
    (⟨x.1, x.2⟩ : ((shape s).toDiagram.obj J) _⦋0⦌)
  have h₂ := NatTrans.naturality_apply (ψ.app J) u
    (⟨x.1, x.2⟩ : ((shape s).toDiagram.obj J) _⦋0⦌)
  exact h₁.trans ((congrArg (fun z ↦ (Y.obj J).map u z) (e J x.1 x.2)).trans h₂.symm)

/-- A map of plane indices with the whole cube in front. -/
def prefixMap {p q : Fin 2 → SimplexCategory} (θ : q ⟶ p) (j : ℕ) :
    prefixIndex j q ⟶ prefixIndex j p :=
  match j with
  | 0 => θ
  | j + 1 => (CobordismGeneral.Values.consIndex ⦋1⦌ (j + 2)).map (prefixMap θ j)

/-- The face over a shifted face is the face followed by the shift. -/
theorem prefixFace_comp_left {p q : Fin 2 → SimplexCategory} (θ : q ⟶ p) (j : ℕ)
    {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op q ⟶ J) :
    (prefixFace j (θ.op ≫ f)).unop = (prefixFace j f).unop ≫ prefixMap θ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    induction i using Fin.cases with
    | zero => exact (Category.id_comp _).symm
    | succ i => exact congrFun ih i

/-- The face over a face of a face. -/
theorem prefixFace_comp_right {p : Fin 2 → SimplexCategory} (j : ℕ)
    {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op p ⟶ J) (u : J ⟶ J') :
    prefixFace j (f ≫ u) = prefixFace j f ≫ (planeIndex j).op.map u := by
  refine Quiver.Hom.unop_inj ?_
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    induction i using Fin.cases with
    | zero => exact (Category.id_comp _).symm
    | succ i => exact congrFun ih i

/-- The last position of the slide is the shifted mirrored grid. -/
theorem prefixGrid_cornerStations_three : ∀ (j : ℕ) (i : Fin (j + 2))
    (x : Fin ((cubePairIndex j i).len + 1)),
    (prefixGrid (cornerStations 3) j).lo i x PUnit.unit =
        (mirrorGrid j).lo i ((prefixMap shiftVertices j i).toOrderHom x) PUnit.unit ∧
      (prefixGrid (cornerStations 3) j).hi i x PUnit.unit =
        (mirrorGrid j).hi i ((prefixMap shiftVertices j i).toOrderHom x) PUnit.unit := by
  intro j
  induction j with
  | zero =>
    intro i x
    change Fin 2 at i
    match i with
    | 0 =>
      have key : ∀ y : Fin 4, ((shiftVertices 0).toOrderHom y : Fin 4).rev =
          (![3, 3, 2, 1] : Fin 4 → Fin 4) y := fun y ↦ by
        fin_cases y <;> rfl
      change Fin 4 at x
      refine ⟨?_, ?_⟩
      · show _ = -(![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ)
          ((shiftVertices 0).toOrderHom x : Fin 4).rev
        rw [key]
        fin_cases x <;>
          simp [cornerStations, stationGrid, prefixGrid, CobordismLow.Sites.Exchange.boxGrid] <;>
          norm_num
      · show _ = -(![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ)
          ((shiftVertices 0).toOrderHom x : Fin 4).rev
        rw [key]
        fin_cases x <;>
          simp [cornerStations, stationGrid, prefixGrid, CobordismLow.Sites.Exchange.boxGrid] <;>
          norm_num
    | 1 => exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro i x
    have e : axisIndex (j + 1) = (axisIndex j).succ := Fin.ext (by simp)
    induction i using Fin.cases with
    | zero =>
      have h : (0 : Fin (j + 3)) ≠ axisIndex (j + 1) := e ▸ (Fin.succ_ne_zero _).symm
      simp only [mirrorGrid, if_neg h]
      exact ⟨rfl, rfl⟩
    | succ i =>
      refine (ih i x).imp (fun h ↦ h.trans ?_) fun h ↦ h.trans ?_ <;>
        by_cases h' : i = axisIndex j
      · simp only [mirrorGrid, h', if_pos, e]
        rfl
      · simp only [mirrorGrid, if_neg h', e, Fin.succ_inj]
        rfl
      · simp only [mirrorGrid, h', if_pos, e]
        rfl
      · simp only [mirrorGrid, if_neg h', e, Fin.succ_inj]
        rfl

variable {j : ℕ}

/-- At the start of the slide are the intervals of the configuration of a pair. -/
theorem cornerSlide_start {K : Fin (j + 2) → SimplexCategory} (g : K ⟶ cubePairIndex j)
    (i : Fin (j + 2)) :
    (((cornerSlide j i).reindex (g i).toOrderHom).spatial fun _ : Fin 1 ↦ (0 : Fin 2)) =
      Generation.pairIntervals g 0 i := by
  refine IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_)
  · refine (congrArg ((cornerSlide j i).a ((g i).toOrderHom y))
      (map_const_eq_vertex (0 : Fin 2) s)).trans ?_
    simp [cornerSlide, IntSimplex.conv, ExtSimplex.affine, ExtSimplex.vertex,
      Real.smoothTransition.zero_of_nonpos]
    rfl
  · refine (congrArg ((cornerSlide j i).b ((g i).toOrderHom y))
      (map_const_eq_vertex (0 : Fin 2) s)).trans ?_
    simp [cornerSlide, IntSimplex.conv, ExtSimplex.affine, ExtSimplex.vertex,
      Real.smoothTransition.zero_of_nonpos]
    rfl

/-- At its end are the intervals of the mirrored configuration at the shifted face. -/
theorem cornerSlide_finish {K : Fin (j + 2) → SimplexCategory} (g : K ⟶ cubePairIndex j)
    (i : Fin (j + 2)) :
    (((cornerSlide j i).reindex (g i).toOrderHom).spatial fun _ : Fin 1 ↦ (1 : Fin 2)) =
      faceIntervals (mirrorGrid j) (g ≫ prefixMap shiftVertices j) 0 i := by
  refine IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_)
  · refine (congrArg ((cornerSlide j i).a ((g i).toOrderHom y))
      (map_const_eq_vertex (1 : Fin 2) s)).trans ?_
    refine Eq.trans ?_ (prefixGrid_cornerStations_three j i ((g i).toOrderHom y)).1
    simp [cornerSlide, IntSimplex.conv, ExtSimplex.affine, ExtSimplex.vertex,
      Real.smoothTransition.one_of_one_le]
    rfl
  · refine (congrArg ((cornerSlide j i).b ((g i).toOrderHom y))
      (map_const_eq_vertex (1 : Fin 2) s)).trans ?_
    refine Eq.trans ?_ (prefixGrid_cornerStations_three j i ((g i).toOrderHom y)).2
    simp [cornerSlide, IntSimplex.conv, ExtSimplex.affine, ExtSimplex.vertex,
      Real.smoothTransition.one_of_one_le]
    rfl

/-- The bending cap at the two ends of the edge. -/
theorem alignedSlideHeight_vertex (v : Fin 2) (X : ℝ) :
    alignedSlideHeight (X, (ExtSimplex.vertex v).1) = pairProfile 0 (chirality (v == 0) * X) := by
  fin_cases v <;>
    simp [alignedSlideHeight, slideWeight, capHeight, chirality, pairProfile, ExtSimplex.vertex,
      Real.smoothTransition.zero_of_nonpos] <;>
    norm_num [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le] <;> ring

end TangleGeneral.Values

end
