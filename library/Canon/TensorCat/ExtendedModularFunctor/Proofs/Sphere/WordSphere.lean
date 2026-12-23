/-
The vector of a morphism into a word on a standard sphere.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Cylinder
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BallVector
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Placement
import Canon.TensorCat.TensorWord

/-!
# Words on standard spheres

The row of a word, bracketed as the tensor product of the word, has its points at
`1 / 2 - (3 / 4) 2⁻ⁱ` of the interval.  A standard sphere placed with its holes there turns the
ball with a coupon into a linear map from the morphisms into the word to the space of the sphere.

## Main definitions

* `BordismPresentation.ModularFunctor.wordRow`, `wordPlacement`.
* `BordismPresentation.ModularFunctor.rowVec`, `wordVec`: the vector of a morphism into the word.

## Main results

* `BordismPresentation.ModularFunctor.boundary_wordRow_pts`.
-/

open scoped Manifold ContDiff
open Set BordismB BordismB.ParametrizedSurface RibbonGraphB CategoryTheory MonoidalCategory
  TensorCat
open DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The place of the entry `i` of a word. -/
def wordPos (i : ℕ) : ℝ :=
  1 / 2 - 3 / 4 * (1 / 2) ^ i

theorem wordPos_succ (i : ℕ) : wordPos (i + 1) = 1 / 4 + wordPos i / 2 := by
  rw [wordPos, wordPos, pow_succ]
  ring

/-- The placement of a word. -/
def wordPlacement (n : ℕ) : Placement n where
  pos := wordPos
  slope i := (1 / 2 : ℝ) ^ i / 8
  cut i := 2 * i + 4 / 5
  pos_mem i _ := by
    have h0 : (0 : ℝ) < (1 / 2) ^ i := by positivity
    have h1 : ((1 / 2 : ℝ)) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> unfold wordPos <;> linarith
  slope_mem i _ := by
    have h0 : (0 : ℝ) < (1 / 2) ^ i := by positivity
    have h1 : ((1 / 2 : ℝ)) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> linarith
  gap i _ := by
    have h0 : (0 : ℝ) < (1 / 2) ^ i := by positivity
    simp only [wordPos, pow_succ]
    constructor <;> linarith
  cut_mem i _ := by constructor <;> norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The row of a word, bracketed to the right and ending in the empty row. -/
def wordRow : List C → FreeMonoidalCategory (C × Bool)
  | [] => FreeMonoidalCategory.unit
  | V :: L => (FreeMonoidalCategory.of (V, true)).tensor (wordRow L)

/-- Its object is the product of the word. -/
theorem obj_wordRow : ∀ L : List C, RibbonDiagramB.obj (wordRow L) = tensorWord L
  | [] => rfl
  | V :: L => congrArg (V ⊗ ·) (obj_wordRow L)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem ends_wordRow : ∀ L : List C,
    RibbonDiagramB.ends (wordRow L) = L.map fun V => (V, true)
  | [] => rfl
  | V :: L => congrArg ([(V, true)] ++ ·) (ends_wordRow L)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem ends_wordRow_ne_nil {L : List C} (h : L ≠ []) : RibbonDiagramB.ends (wordRow L) ≠ [] := by
  rw [ends_wordRow]
  simpa using h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the row of a word. -/
theorem boundary_wordRow_pts : ∀ L : List C, (RibbonDiagramB.boundary (wordRow L)).pts =
    range fun k : Fin L.length =>
      ((((1 / 2 : ℝ), wordPos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), L.get k, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
  | [] => (range_eq_empty_iff.2 (inferInstanceAs (IsEmpty (Fin 0)))).symm
  | V :: L => by
    show Boundary.movePt Block.lHalf '' (RibbonDiagramB.point (V, true)).pts ∪
      Boundary.movePt Block.rHalf '' (RibbonDiagramB.boundary (wordRow L)).pts = _
    rw [boundary_wordRow_pts L, RibbonDiagramB.point, image_singleton, ← range_comp]
    ext z
    simp only [mem_union, mem_singleton_iff, mem_range]
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨⟨0, Nat.succ_pos _⟩, by
          simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, wordPos]; norm_num⟩
      · exact ⟨k.succ, by
        simp [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, wordPos_succ]; ring⟩
    · rintro ⟨k, rfl⟩
      induction k using Fin.cases with
      | zero =>
        left
        simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, wordPos]
        norm_num
      | succ k =>
        right
        exact ⟨k, by simp [Boundary.movePt, Block.rHalf, Block.app_rect,
          Block.lin_rect, wordPos_succ]; ring⟩

variable {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (l : S.index → C)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the row of the colours of a standard sphere. -/
theorem boundary_wordRow_ofFn :
    (RibbonDiagramB.boundary (wordRow (List.ofFn fun k => l (P.order k)))).pts =
      range fun k : Fin n => ((((1 / 2 : ℝ), (wordPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
        l (P.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) := by
  rw [boundary_wordRow_pts]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨k, rfl⟩
    exact ⟨k.cast List.length_ofFn, by simp [wordPlacement]; rfl⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨k.cast List.length_ofFn.symm, by simp [wordPlacement]⟩

/-- The standard sphere with the holes at the places of a word. -/
abbrev wordModel : SmoothModel S :=
  (wordPlacement n).model P

omit [RightRigidCategory C] [MonoidalCategory C] [Category.{v} C] in
theorem ofFn_order_ne_nil (hn : n ≠ 0) : (List.ofFn fun k => l (P.order k)) ≠ [] := fun h =>
  hn (by simpa using congrArg List.length h)

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}

/-- The vector of a morphism into a row at the places of a placement: the ball with the morphism
on a coupon, on the placed sphere. -/
def rowVec (M : CGP.UnitBall.Model) (h : RespectsEval θ Th) (hproj : AllProjective C)
    (π : Placement n) (P : StandardSphere S n) (l : S.index → C)
    {Y : FreeMonoidalCategory (C × Bool)} (hY : RibbonDiagramB.ends Y ≠ [])
    (hB : (RibbonDiagramB.boundary Y).pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    (𝟙_ C ⟶ RibbonDiagramB.obj Y) →ₗ[ℂ] Th.functor.obj ⟨(π.model P).decorate l⟩ :=
  (Th.functor.map (Cob.ofIso (S := ⟨faceSphere (RibbonDiagramB.boundary Y)⟩)
      (T := ⟨(π.model P).decorate l⟩) (π.placeIso P _ l hB))).hom.hom ∘ₗ
    ballMap hproj hY M (RibbonDiagramB.id Y) h

/-- **The vector of a morphism into a word** on a standard sphere with holes: the ball with the
morphism on a coupon, on the sphere placed at the word. -/
def wordVec (M : CGP.UnitBall.Model) (h : RespectsEval θ Th) (hproj : AllProjective C)
    (hn : n ≠ 0) : (𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k))) →ₗ[ℂ]
      Th.functor.obj ⟨(wordModel P).decorate l⟩ :=
  rowVec M h hproj (wordPlacement n) P l (ends_wordRow_ne_nil (ofFn_order_ne_nil P l hn))
      (boundary_wordRow_ofFn P l) ∘ₗ
    Linear.rightComp ℂ (𝟙_ C) (eqToHom (obj_wordRow _).symm)

end BordismPresentation.ModularFunctor

end
