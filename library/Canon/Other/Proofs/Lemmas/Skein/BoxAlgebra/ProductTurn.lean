import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.LiftWindow
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.Realisation

/-!
# A turn inserted into a flat link of a thickened surface

In a window of a thickened surface over a chart of the surface the lift of a plane set is the lift
of its image at the middle height. So a link at the middle height over a set that consists over the
window of two straight lines has a partner in which the part over the square is replaced by a cap
over a cup that misses some level.

## Main results

* `Canon.Skein.BoxAlgebra.exists_turn_of_support_eq`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {V : FibreWindow I o (Prod.fst : F × openUnitInterval → F)}

/-- **A turn in a chart.** A link at the middle height over a set that meets a window over a chart
in the two standard lines has a partner with a tangle of the cap over the cup in place of the part
over the square; the tangle misses a level. -/
theorem exists_turn_of_support_eq (hV : V.space = productChart V.base)
    {N : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} {X : Set F}
    (hN : N.support = (fun x => liftPoint I x middleHeight 1) '' X)
    (hX : V.base ⁻¹' X =
      rowLines (Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ)) :
    ∃ T c l w, 0 < w ∧ |l| + w < 1 ∧
      IsPlanarTangle (Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ)
        (Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ) (-1) 1 T
        (PlanarMatching.capCup 0) c ∧
      (∀ z ∈ T, |z.1| < 1) ∧ (∀ z ∈ T, w ≤ |z.2 - l|) ∧
      ∃ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.support =
        (fun x => liftPoint I x middleHeight 1) ''
          (X \ V.base '' square ∪ V.base '' (T ∩ square)) := by
  obtain ⟨hflat, -, -⟩ := FramedLink.isFlat_of_support_eq one_pos hN
  set x₀ : Fin 2 → ℝ := Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0
  have hW := framed_flatPt_eq_liftPoint hV
  have hover : IsFlatOver V N (rowLines x₀) := hX ▸ isFlatOver_of_support_eq hW hN
  have hx0 : ∀ i, |x₀ i| < 1 := fun i => by fin_cases i <;> norm_num [x₀, Fin.snoc]
  have hrow := hover.isFlatRow hflat.isRegularShadow hx0 fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [x₀, Fin.snoc]
  obtain ⟨c, T, l, w, L, hw, hlw, hT, hT1, hTl, hL⟩ := hrow.exists_realises_turn
  refine ⟨T, c, l, w, hw, hlw, hT, hT1, hTl, L, ?_⟩
  rw [hL.2, image_union, outsideBox_of_support_eq hW hN, ← framed_image_planarLift hW]
  congr 2
  ext q
  constructor
  · rintro ⟨hq, hb⟩
    obtain ⟨z, hz, rfl⟩ := mem_planarLift_iff.1 hq
    exact mem_planarLift_iff.2 ⟨z, ⟨hz, flatPt_mem_modelBox.1 hb⟩, rfl⟩
  · intro hq
    obtain ⟨z, hz, rfl⟩ := mem_planarLift_iff.1 hq
    exact ⟨mem_planarLift_iff.2 ⟨z, hz.1, rfl⟩, flatPt_mem_modelBox.2 hz.2⟩

end Canon.Skein.BoxAlgebra

end
