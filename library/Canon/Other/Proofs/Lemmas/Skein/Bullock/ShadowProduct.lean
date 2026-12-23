import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection
import Canon.Other.Proofs.Lemmas.Skein.FlatLift

/-!
# Links with an embedded shadow are determined by it

A vertically framed link in a thickened surface whose shadow is embedded has a skein that depends
only on the points of the shadow. If the shadow is a simple closed curve and the shadow of another
such link, disjoint from it, then the skein is the product of their skeins.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- The points of the surface under a link in its thickening. -/
def FramedLink.shadowPoints (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) : Set F :=
  ⋃ i, Set.range fun t => (L.curve i t).1

/-- The shadow of a link is the projection of its framed points. -/
lemma FramedLink.shadowPoints_eq_image (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    L.shadowPoints = (fun x => x.proj.1) '' L.support := by
  simp only [shadowPoints, support, image_iUnion, ← Set.range_comp]
  rfl

variable {L L' L₀ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

variable [FiniteDimensional ℝ E] [T2Space F] (o : ManifoldOrientation I F) (R : Type*) [CommRing R]
  (A : Rˣ)

/-- Vertically framed links with embedded shadows on the same points have the same skein. -/
theorem SkeinAlgebra.mk_eq_of_shadowPoints_eq (hL : L.IsVerticallyFramed)
    (hinj : ∀ i j s t, (L.curve i s).1 = (L.curve j t).1 → i = j ∧ ∃ m : ℤ, t = s + m)
    (hL' : L'.IsVerticallyFramed)
    (hinj' : ∀ i j s t, (L'.curve i s).1 = (L'.curve j t).1 → i = j ∧ ∃ m : ℤ, t = s + m)
    (h : L.shadowPoints = L'.shadowPoints) :
    SkeinAlgebra.mk o R A L = SkeinAlgebra.mk o R A L' := by
  obtain ⟨c, hc, hd⟩ := FramedLink.exists_simpleClosedCurves_of_isVerticallyFramed hL hinj
  obtain ⟨c', hc', hd'⟩ := FramedLink.exists_simpleClosedCurves_of_isVerticallyFramed hL' hinj'
  let M : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    ⟨_, fun i => (c i).flatBand, isFramedLinkBand_flatBand c hd⟩
  let M' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    ⟨_, fun i => (c' i).flatBand, isFramedLinkBand_flatBand c' hd'⟩
  rw [mk_eq_prod_of_isVerticallyFramed o R A hL c hc hd,
    mk_eq_prod_of_isVerticallyFramed o R A hL' c' hc' hd',
    ← mk_eq_prod_of_isVerticallyFramed o R A (L := M) (fun _ _ => ⟨1, one_pos, rfl⟩) c
      (fun _ _ => rfl) hd,
    ← mk_eq_prod_of_isVerticallyFramed o R A (L := M') (fun _ _ => ⟨1, one_pos, rfl⟩) c'
      (fun _ _ => rfl) hd']
  refine SkeinAlgebra.mk_eq_of_isIsotopic o R A (FramedLink.isIsotopic_of_support_eq ?_)
  show (⋃ i, Set.range (c i).flatBand) = ⋃ i, Set.range (c' i).flatBand
  simp only [SimpleClosedCurve.range_flatBand, ← image_iUnion]
  congr 1
  simp only [FramedLink.shadowPoints] at h
  simp only [SimpleClosedCurve.range]
  rw [iUnion_congr fun i => congrArg Set.range (funext (hc i)),
    iUnion_congr fun i => congrArg Set.range (funext (hc' i)), h]

/-- If the shadow of a link is a simple closed curve and, disjoint from it, the shadow of a second
link, then its skein is that of the curve times that of the second link. -/
theorem SkeinAlgebra.mk_eq_mul_of_shadowPoints_eq (hL : L.IsVerticallyFramed)
    (hinj : ∀ i j s t, (L.curve i s).1 = (L.curve j t).1 → i = j ∧ ∃ m : ℤ, t = s + m)
    (hL₀ : L₀.IsVerticallyFramed)
    (hinj₀ : ∀ i j s t, (L₀.curve i s).1 = (L₀.curve j t).1 → i = j ∧ ∃ m : ℤ, t = s + m)
    (γ : SimpleClosedCurve I F) (hdis : Disjoint γ.range L₀.shadowPoints)
    (h : L.shadowPoints = γ.range ∪ L₀.shadowPoints) :
    SkeinAlgebra.mk o R A L =
      SkeinAlgebra.mk o R A γ.flatLift * SkeinAlgebra.mk o R A L₀ := by
  obtain ⟨c, hc, hd⟩ := FramedLink.exists_simpleClosedCurves_of_isVerticallyFramed hL₀ hinj₀
  let c' : Fin (L₀.numComponents + 1) → SimpleClosedCurve I F := Fin.cons γ c
  have hrange : ∀ j, (c j).range = Set.range fun t => (L₀.curve j t).1 := fun j =>
    congrArg Set.range (funext (hc j))
  have hd' : Pairwise fun i j => Disjoint (c' i).range (c' j).range := by
    have hγ : ∀ j, Disjoint γ.range (c j).range := fun j =>
      hdis.mono_right ((hrange j).le.trans
        (subset_iUnion (fun i => Set.range fun t => (L₀.curve i t).1) j))
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact absurd rfl hij
    · simpa [c'] using hγ _
    · simpa [c'] using (hγ _).symm
    · simpa [c'] using hd fun e => hij (congrArg Fin.succ e)
  let M : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    ⟨_, fun i => (c' i).flatBand, isFramedLinkBand_flatBand c' hd'⟩
  have hMinj : ∀ i j s t, (M.curve i s).1 = (M.curve j t).1 → i = j ∧ ∃ m : ℤ, t = s + m := by
    intro i j s t hst
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hd' hij) ⟨s, rfl⟩ ⟨t, hst.symm⟩
    exact ⟨rfl, (c' i).injective_mod s t hst⟩
  rw [mk_eq_of_shadowPoints_eq o R A hL hinj (L' := M) (fun _ _ => ⟨1, one_pos, rfl⟩) hMinj ?_,
    mk_eq_prod_of_isVerticallyFramed o R A (L := M) (fun _ _ => ⟨1, one_pos, rfl⟩) c'
      (fun _ _ => rfl) hd', mk_eq_prod_of_isVerticallyFramed o R A hL₀ c hc hd]
  · rw [List.ofFn_succ, List.prod_cons]
    simp [c']
  · rw [h]
    ext x
    simp only [mem_union, FramedLink.shadowPoints, mem_iUnion, ← hrange]
    show _ ↔ ∃ i : Fin (L₀.numComponents + 1), x ∈ (c' i).range
    rw [Fin.exists_fin_succ]
    simp [c']

end Canon

end
