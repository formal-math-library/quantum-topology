import Canon.TangleGeneral.Generation.Proofs.Pair.AlignedMember
import Canon.TangleGeneral.Generation.Proofs.Pair.CellCube
import Canon.TangleGeneral.Local.Proofs.PointedTensor
import Canon.TangleGeneral.Values.Proofs.CubeReadings

/-!
# Faces of the plane in the cube

A face of the plane of the last two directions, with the whole cube in front, is one of the cube;
over the bottom and top edges beside a cut the cubic of a pair has no point.

## Main definitions

* `TangleGeneral.Values.planeCube`: a square of the plane as the cube.

## Main results

* `TangleGeneral.Values.member_app_vertex`: members of families at vertices.
* `TangleGeneral.Values.prefixFace_long`: the long box of the plane is that of the cube.
* `TangleGeneral.Values.notMem_span_edge`: **the cubic misses the edges beside the cuts.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.Bridge HigherBord HigherTangle
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (pairIndex)
open CobordismLow.Sites (pairGrid pairProfile)
open CobordismGeneral.Generation (cubePairIndex cubeFaces lastFace exists_lastVertices)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- A vertex is its degeneracy at a vertex. -/
theorem map_const_self {L : SSet.{0}} (a : L _⦋0⦌) :
    L.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a := by
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i; fin_cases i; rfl,
    op_id, Functor.map_id_apply]

/-- The member of a family of maps at a vertex is its restriction to the copy there. -/
theorem member_app_vertex {J : Type} [SmallCategory J] {X Z : J ⥤ SSet.{0}} {L : SSet.{0}}
    (a : L _⦋0⦌) (y : (mapSpace (X ⋙ tensorRight L) Z) _⦋0⦌) :
    (Local.member X Z L).app (op ⦋0⦌) (a, y) =
      (mapSpace.precomp (Local.insertAt X a) Z).app (op ⦋0⦌) y := by
  have h : CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _) ≫ Local.member X Z L =
      mapSpace.precomp (Local.insertAt X a) Z := by
    refine Canon.mapSpace.homEquiv.injective (NatTrans.ext (funext fun k ↦ ?_))
    rw [Canon.mapSpace.homEquiv_comp]
    change X.obj k ◁ _ ≫ (Canon.mapSpace.homEquiv (Local.member X Z L)).app k = _
    rw [Local.member, Canon.mapSpace.homEquiv_tensorEquiv, ← Category.assoc,
      ← Category.id_comp (mapSpace.precomp (Local.insertAt X a) Z),
      Canon.mapSpace.homEquiv_precomp]
    change _ = (Local.insertAt X a).app k ▷ _ ≫ _
    refine congrArg (· ≫ _) ?_
    refine CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;>
      simp [Local.insertAt, SSet.comp_const]
  rw [← h, NatTrans.comp_app_apply]
  exact congrArg _ (Prod.ext (map_const_self a).symm rfl)

variable {j : ℕ} {s : Faces pairIndex}

/-- A face of the plane with the whole cube in front lies over its set. -/
theorem prefixFace_mem_cubeFaces (j : ℕ) {J : (Fin 2 → SimplexCategory)ᵒᵖ} {f : op pairIndex ⟶ J}
    (h : labelledFace f ∈ s) : labelledFace (prefixFace j f) ∈ cubeFaces j s :=
  show lastFace j (labelledFace (prefixFace j f)) ∈ s from
    (lastFace_prefixFace j f).symm ▸ h

/-- A face of the plane lies below every face with all its vertices and the label. -/
theorem labelledFace_pairMap_le {b c : ℕ} {α : ⦋b⦌ ⟶ ⦋3⦌} {β : ⦋c⦌ ⟶ ⦋2⦌}
    {G : CobordismLow.Local.Face 1 pairIndex} (h₀ : ∀ x, α.toOrderHom x ∈ G.1 0)
    (h₁ : ∀ x, β.toOrderHom x ∈ G.1 1) (h₂ : G.2 = Finset.univ) :
    labelledFace (pairMap α β) ≤ G := by
  refine ⟨fun i y hy ↦ ?_, h₂ ▸ Finset.subset_univ _⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
  fin_cases i
  exacts [h₀ x, h₁ x]

/-- A square of the plane, as the cube. -/
def planeCube (j : ℕ) :
    (planeIndex j).obj (cellIndex 1 1) ⟶ CobordismGeneral.Generation.cubeIndex (j + 2) :=
  match j with
  | 0 => fun i ↦ match i with
    | 0 => 𝟙 _
    | 1 => 𝟙 _
  | j + 1 => Fin.cases (𝟙 ⦋1⦌) (planeCube j)

/-- The long box of the plane with the whole cube in front is the long box of the cube. -/
theorem prefixFace_long (j : ℕ) :
    (prefixFace j (pairMap (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
        (SimplexCategory.δ (1 : Fin 3)))).unop =
      planeCube j ≫ fun i ↦ SimplexCategory.Hom.mk
        (CobordismGeneral.Generation.cubeBox j CobordismLow.Local.longVertices i).toOrderHom := by
  induction j with
  | zero =>
    funext i
    fin_cases i <;>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
  | succ j ih =>
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun ih i

/-- Over an edge below the cubic after the first cut, or above it before the last, the cubic
leaves the span of the last time. -/
theorem notMem_span_edge {K : Fin (j + 2) → SimplexCategory} (g : K ⟶ cubePairIndex j)
    (hg : ((∀ x ∈ (lastFace j (Generation.spannedFace g)).1 0, x ≠ (0 : Fin 4)) ∧
        ∀ y ∈ (lastFace j (Generation.spannedFace g)).1 1, y = (0 : Fin 3)) ∨
      ((∀ x ∈ (lastFace j (Generation.spannedFace g)).1 0, x ≠ (3 : Fin 4)) ∧
        ∀ y ∈ (lastFace j (Generation.spannedFace g)).1 1, y = (2 : Fin 3)))
    {l : ℕ} (s : ExtSimplex l) (X : ℝ)
    (hX : X ∈ Set.Ioo ((Generation.pairIntervals g l (Fin.last j).castSucc).a 0 s)
      ((Generation.pairIntervals g l (Fin.last j).castSucc).b (Fin.last _) s)) :
    pairProfile 0 X ∉ Set.Ioo ((Generation.pairIntervals g l (Fin.last (j + 1))).a 0 s)
      ((Generation.pairIntervals g l (Fin.last (j + 1))).b (Fin.last _) s) := by
  obtain ⟨hX₀, hX₁⟩ := hX
  rintro ⟨hH₀, hH₁⟩
  obtain ⟨φ₀, h₀, g₀⟩ := exists_lastVertices (l := 1) (pairGrid PUnit.{1}) j (Fin.last j).castSucc
    0 rfl
  obtain ⟨φ₁, h₁, g₁⟩ := exists_lastVertices (l := 1) (pairGrid PUnit.{1}) j (Fin.last (j + 1))
    1 rfl
  have hmem : ∀ i x, (g i).toOrderHom x ∈ (Generation.spannedFace g).1 i := fun i x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  change (CobordismGeneral.Generation.prefixGrid (pairGrid PUnit.{1}) j).lo _
    ((g _).toOrderHom 0) PUnit.unit < X at hX₀
  change X < (CobordismGeneral.Generation.prefixGrid (pairGrid PUnit.{1}) j).hi _
    ((g _).toOrderHom (Fin.last _)) PUnit.unit at hX₁
  change (CobordismGeneral.Generation.prefixGrid (pairGrid PUnit.{1}) j).lo _
    ((g _).toOrderHom 0) PUnit.unit < _ at hH₀
  change _ < (CobordismGeneral.Generation.prefixGrid (pairGrid PUnit.{1}) j).hi _
    ((g _).toOrderHom (Fin.last _)) PUnit.unit at hH₁
  rw [(h₀ _).1] at hX₀
  rw [(h₀ _).2] at hX₁
  rw [(h₁ _).1] at hH₀
  rw [(h₁ _).2] at hH₁
  have a₀ := g₀ _ _ (hmem (Fin.last j).castSucc 0)
  have a₁ := g₀ _ _ (hmem (Fin.last j).castSucc (Fin.last _))
  have b₀ := g₁ _ _ (hmem (Fin.last (j + 1)) 0)
  have b₁ := g₁ _ _ (hmem (Fin.last (j + 1)) (Fin.last _))
  generalize φ₀ ((g (Fin.last j).castSucc).toOrderHom 0) = u at hX₀ a₀
  generalize φ₀ ((g (Fin.last j).castSucc).toOrderHom (Fin.last _)) = v at hX₁ a₁
  generalize φ₁ ((g (Fin.last (j + 1))).toOrderHom 0) = a at hH₀ b₀
  generalize φ₁ ((g (Fin.last (j + 1))).toOrderHom (Fin.last _)) = b at hH₁ b₁
  change (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) u < X at hX₀
  change X < (![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) v at hX₁
  change (![-3, 1 / 16, 2] : Fin 3 → ℝ) a < _ at hH₀
  change _ < (![-2, 1 / 8, 3] : Fin 3 → ℝ) b at hH₁
  unfold pairProfile at hH₀ hH₁
  rcases hg with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain rfl := hy _ b₁
    have hu : (-5 : ℝ) / 8 ≤ (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) u := by
      have := hx _ a₀
      fin_cases u
      · exact absurd rfl this
      all_goals simp
      all_goals norm_num
    simp at hH₁
    nlinarith [mul_nonneg (sq_nonneg (X - 1)) (show (0 : ℝ) ≤ X + 2 by linarith)]
  · obtain rfl := hy _ b₀
    have hv : (![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) v ≤ -1 / 64 := by
      have := hx _ a₁
      fin_cases v
      all_goals first
        | exact absurd rfl this
        | (simp; all_goals norm_num)
    simp at hH₀
    nlinarith [mul_nonneg (sq_nonneg (X + 1)) (show (0 : ℝ) ≤ 2 - X by linarith)]

end TangleGeneral.Values

end
