/-
The slab of the two crossings in the picture of the S-move.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Middle
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Slabs

/-!
# The middle slab

Five ribbons which run up over the heights `[1/4, 1/2]`, at rest near both ends and layered, make
a diagram with the value of the middle level, whose figure moved to these heights is theirs.

## Main results

* `BordismPresentation.ModularFunctor.exists_middleSlab`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein
open scoped ContDiff

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The middle slab.** -/
theorem exists_middleSlab (hθ : TensorCat.IsRibbon θ) (V X X' Y Y' : C) {η : ℝ} (hη : 0 < η)
    (hη' : η < 1 / 8) (p ν : Fin 5 → ℝ → ℝ × ℝ)
    (hp : ∀ i, ContDiffOn ℝ ∞ (p i) (Ioo (1 / 4 - η) (1 / 2 + η)))
    (hν : ∀ i, ContDiffOn ℝ ∞ (ν i) (Ioo (1 / 4 - η) (1 / 2 + η)))
    (hmem : ∀ i, ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), p i t ∈ openSquare)
    (hfront : ∀ i, ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), 0 < (ν i t).1)
    (hlow : ∀ i, ∀ t ∈ Ioo (1 / 4 - η) (1 / 4 + η), p i t = p i (1 / 4) ∧ ν i t = ν i (1 / 4))
    (hhigh : ∀ i, ∀ t ∈ Ioo (1 / 2 - η) (1 / 2 + η), p i t = p i (1 / 2) ∧ ν i t = ν i (1 / 2))
    (hend : ∀ i, ∀ t ∈ ({1 / 4, 1 / 2} : Set ℝ), ν i t = (1, 0) ∧ (p i t).1 = 1 / 2)
    (hlay : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ i j, i < j → (p i t).2 = (p j t).2 →
      (p j t).1 < (p i t).1)
    (h₀ : StrictMono fun i => (p i (1 / 4)).2)
    (h₁ : StrictMono fun i => (p (![0, 2, 1, 4, 3] i) (1 / 2)).2)
    {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
    (hAp : A.pts = range fun i => (p i (1 / 4), ((1 : ℝ), (0 : ℝ)), ![V, X, Y, Y', X'] i, true))
    (hBp : B.pts = range fun i => (p i (1 / 2), ((1 : ℝ), (0 : ℝ)), ![V, X, Y, Y', X'] i, true))
    (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') lowMiddle))
    (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') highMiddle)) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = (LabelledLanes.rowComparison A _ eA).hom ≫
        crossingLevel V X X' Y Y' ≫ (LabelledLanes.rowComparison B _ eB).inv ∧
      D.figure.map (heightMap (cutHeight 2)) = ⨆ i, curveFigureOn (Icc (1 / 4) (1 / 2))
        (fun t => ((p i t).1, (p i t).2, t)) (fun t => ((ν i t).1, (ν i t).2, 0)) 1
        (![V, X, Y, Y', X'] i) := by
  have hinj : ∀ i j, ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), p i t = p j t → i = j := fun i j t ht h => by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd (congrArg Prod.fst h) (hlay t ht i j hij (congrArg Prod.snd h)).ne'
    · exact hij
    · exact absurd (congrArg Prod.fst h) (hlay t ht j i hij (congrArg Prod.snd h).symm).ne
  obtain ⟨W, hcol, hdir, hat, hrep, hfig⟩ := exists_movingPoints_between
    (show (1 / 4 : ℝ) < 1 / 2 by norm_num) hη (by linarith) p ν ![V, X, Y, Y', X'] (fun _ => true)
    hp hν hmem (fun i t ht h => (hfront i t ht).ne' (congrArg Prod.fst h)) hinj hlow hhigh
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 4 : ℝ) + (1 / 2 - 1 / 4) * t ∈ Icc (1 / 4 : ℝ) (1 / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hz : ∀ i, W.pos i 0 = p i (1 / 4) ∧ W.frame i 0 = ν i (1 / 4) := fun i => by
    simpa using hat i 0 (by norm_num)
  have ho : ∀ i, W.pos i 1 = p i (1 / 2) ∧ W.frame i 1 = ν i (1 / 2) := fun i => by
    simpa using hat i 1 (by norm_num)
  have hlayW : ∀ t i j, i < j → (W.pos i t).2 = (W.pos j t).2 →
      (W.pos j t).1 < (W.pos i t).1 := by
    intro t i j hij h
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [(hat i t ht).1, (hat j t ht).1] at h ⊢
      exact hlay _ (hseg t ht) i j hij h
    · obtain ⟨δ, hδ, hc⟩ := W.const_near
      rcases lt_or_ge t 0 with h0 | h0
      · rw [((hc i t).1 (by linarith)).1, ((hc j t).1 (by linarith)).1, (hz i).1, (hz j).1] at h ⊢
        exact hlay _ (by norm_num) i j hij h
      · have h1 : 1 ≤ t := not_lt.1 fun h1 => ht ⟨h0, h1.le⟩
        rw [((hc i t).2 (by linarith)).1, ((hc j t).2 (by linarith)).1, (ho i).1, (ho j).1] at h ⊢
        exact hlay _ (by norm_num) i j hij h
  have hA' : A.pts = (W.boundary 0).pts := by
    rw [hAp]
    exact congrArg range (funext fun i => by
      rw [(hz i).1, (hz i).2, (hend i _ (Or.inl rfl)).1, hcol, hdir])
  have hB' : B.pts = (W.boundary 1).pts := by
    rw [hBp]
    exact congrArg range (funext fun i => by
      rw [(ho i).1, (ho i).2, (hend i _ (Or.inr rfl)).1, hcol, hdir])
  obtain ⟨D, hD⟩ := W.exists_diagram A B hA' hB'
  refine ⟨D, presentedVal_middle hθ V X X' Y Y' W hcol (fun i => congrFun hdir i)
    (fun i t => ?_) (fun i => ?_) (fun i => ?_) hlayW ?_ ?_ hA hB hA' hB' eA eB hD, ?_⟩
  · obtain ⟨t', ht', -, he⟩ := hrep i t
    rw [he, (hat i t' ht').2]
    exact hfront i _ (hseg t' ht')
  · rw [(hz i).1, (hz i).2]
    exact hend i _ (Or.inl rfl)
  · rw [(ho i).1, (ho i).2]
    exact hend i _ (Or.inr rfl)
  · convert h₀ using 2 with i
    rw [(hz i).1]
  · convert h₁ using 2 with i
    rw [(ho _).1]
  · rw [hD, show cutHeight 2 = fun t => (1 / 4 : ℝ) + (1 / 2 - 1 / 4) * t from funext fun t => by
      simp [cutHeight]; norm_num, hfig]
    simp [outward]

end BordismPresentation.ModularFunctor

end
