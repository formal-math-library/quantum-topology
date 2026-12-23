import Canon.TangleGeneral.Higher.Proofs.Morse.Centred
import Canon.TangleGeneral.Higher.Proofs.Pairs.CentredPairs

/-!
# Steps of pairs of marked tangles

Let the middle of a step be the marked tangles of a condition with one new point over those of a
smaller condition, and let configurations over a cube have their first cells attach the middle
and their long cells move to tangles of the smaller condition through tangles which, over neither
end, leave the middle condition.  When the part at the births is covered as for a step of pairs
and its middle tangles are read slot by slot, as are the starts, the configurations make one.

## Main results

* `TangleGeneral.Higher.isPairAttached_oneNewSub`: **the step of pairs of marked tangles.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub IsLocal IsPairAttached)
open TangleGeneral.Generation (IsOnBoundary OffBoundary newPart partSlot pathEnds IsAttached)
open CobordismGeneral.Generation (cubeIndex cubeOld cubeRegion cubeOld_le cubeOld_le_long
  cubeCell_le cubeLong_le)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (m + 2))} {G G₀ : MarkCondition k (m + 2) V}
  (h₀ : IsGoodOffHorizontal π G₀) (hG : IsGoodOffHorizontal π G)
  (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v)
  {P : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π V).obj K).obj L → Prop}
  (hP : (newMarking π G₀).IsCentreCondition P)

include hG in
/-- **A step of pairs of marked tangles.**  The middle consists of the tangles of a condition
with one new point over those of a smaller one, and the first cells attach it; the long cells move
to tangles of the smaller condition and, over neither end, through tangles outside the middle
condition; the part at the births covers the class with the middle, its old tangles include in it
by a weak equivalence and its middle ones are read slot by slot, as are the starts. -/
theorem isPairAttached_oneNewSub {W W' : Sub (markedTangles π V)}
    (hVU : markedSub G₀ π ≤ oneNewSub π G hP) (hUW : oneNewSub π G hP ≤ W) (hWW' : W ≤ W')
    (hloc : IsLocal (Sub.homOfLE hWW')) {S : SSet.{0}}
    (C : (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S ⟶ (oneNewSub π G hP).toDiagram)
    {w : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight S ⟶ (markedSub G₀ π).toDiagram}
    (hC : Functor.whiskerRight (shapeMap (cubeOld_le (k + m)) ≫ shapeMap (cubeCell_le (k + m)))
      (tensorRight S) ≫ C = w ≫ Sub.homOfLE hVU)
    (H : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶
      markedTangles (k := k) (n := m + 2) π V)
    (hstart : cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H = Functor.whiskerRight
      (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) (tensorRight S) ≫ C ≫
        (oneNewSub π G hP).ι)
    {w₀ : HigherCat.representableBoundary.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S ⟶
      (markedSub G₀ π).toDiagram}
    (hfirst : IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι.{0} (cubeIndex (k + m + 2)))
        (tensorRight S)) w₀
      (Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
        (tensorRight S) ≫ C) (Sub.homOfLE hVU))
    (hlower : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l), ¬ (markedSub G₀ π).Mem
      ((H.app (op (cubeIndex (k + m + 2)))).app l
        (ULift.up (𝟙 _), (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app l u)))
    (hfinish : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l), (markedSub G₀ π).Mem
      ((H.app (op (cubeIndex (k + m + 2)))).app l
        (ULift.up (𝟙 _), (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app l u)))
    (hmid : ∀ (l : SimplexCategoryᵒᵖ) (y : (S ⊗ Δ[1] : SSet.{0}).obj l),
      y ∉ (pathEnds S).obj l → ¬ (markedSub G π).Mem
        ((H.app (op (cubeIndex (k + m + 2)))).app l (ULift.up (𝟙 _), y)))
    (Z : ∀ K, ((markedTangles π V).obj K).Subcomplex)
    (hcov : ∀ K, Z K ⊔ (oneNewSub π G hP).set K = W.set K)
    (hcell : ∀ (K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
        tensorRight (S ⊗ Δ[1])).obj K).obj l),
      ¬ IsOnBoundary (cubeIndex (k + m + 2)) z.1.down → (H.app K).app l z ∈ (Z K).obj l)
    {R : SSet.{0}}
    (r : ∀ K, ((Z K ⊓ newPart (isCentredStep_oneNewSub h₀ hle hP).mem_of_simplicial K :
      ((markedTangles π V).obj K).Subcomplex) : SSet.{0}) ⟶ R)
    (ρ : S ⟶ R) (hρ : Canon.IsWeakEquivalence ρ)
    (hreadStart : ∀ (K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
      (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight S).obj K).obj l)
      (hz : ((cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H).app K).app l z ∈
        (Z K ⊓ newPart (isCentredStep_oneNewSub h₀ hle hP).mem_of_simplicial K).obj l),
      (r K).app l ⟨_, hz⟩ = ρ.app l z.2)
    (hA : ∀ K, Canon.IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (show Z K ⊓ (markedSub G₀ π).set K ≤ Z K from inf_le_left)))
    (hrZ : ∀ (K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K),
      Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
          (show Z K ⊓ newPart (isCentredStep_oneNewSub h₀ hle hP).mem_of_simplicial K ≤
            newPart (isCentredStep_oneNewSub h₀ hle hP).mem_of_simplicial K from inf_le_right) ≫
          (isCentredStep_oneNewSub h₀ hle hP).slotMap K) t).ι ≫ r K)) :
    IsPairAttached w (Functor.whiskerRight (shapeMap (cubeOld_le_long (k + m))) (tensorRight S))
      (Functor.whiskerRight (shapeMap (cubeLong_le (k + m))) (tensorRight S))
      (Sub.homOfLE ((hVU.trans hUW).trans hWW')) := by
  have h := isCentredStep_oneNewSub h₀ hle hP
  have hM' : oneNewSub π G hP ≤ (newMarking π G).unmarked :=
    (PointMarking.onePointSub_le hP).trans (unmarked_newMarking hG).ge
  revert w₀ hfirst
  revert w hVU
  revert hlower hfinish hmid hA
  rw [← unmarked_newMarking h₀, ← unmarked_newMarking hG]
  intro hlower hfinish hmid hA hVU w hC w₀ hfirst
  exact IsCentredStep.isPairAttached_cube (j := k + m)
    (F := markedTangles (k := k) (n := m + 2) π V) h hUW hWW' hloc hM' C hC H hstart hfirst
    hlower hfinish hmid Z hcov hcell r ρ hρ hreadStart hA hrZ

end TangleGeneral.Higher

end
