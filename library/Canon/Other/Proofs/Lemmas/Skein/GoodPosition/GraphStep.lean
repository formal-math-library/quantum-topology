import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.GraphAdmissible

/-!
# Steps between reshaped graphs

A smooth family of data that agree outside a strip gives reshaped tangles. These are joined by
admissible steps when at each level to be kept either the data of all members are admissible or the
line avoids the moved strip.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} {b : ι → LevelBand F} {n m N : ℕ} {e : ι}
  {a c a' c' : ℝ} {G : GraphData N} {γ : Strands F n m} {r : ι → ℝ}
  (hγ : IsGraphOn (b e) a c γ G) (hG : G.IsProper a c) (hT : IsTangle γ) (ha : a < a')
  (hc : c' < c)
include hγ hG hT ha hc

/-- Reshaped strands are admissible at the levels where either their data are admissible or the
original strands are and the line avoids the moved strip. -/
theorem IsAdmissible.reshape {G' : GraphData N} (hG' : G'.IsProper a c)
    (hGG' : G.AgreeOutside G' a' c')
    (hr : ∀ i, (i = e ∧ r i ∈ Icc a c ∧ G'.IsAdmissibleLevel (r i)) ∨
      (IsAdmissibleAt (b i) (r i) γ ∧
        Disjoint ((b i).strip (r i) (r i)) ((b e).strip a' c'))) :
    IsAdmissible b r (reshapeStrands (b e) a c G G' γ) := fun i => by
  rcases hr i with ⟨rfl, hy, hadm⟩ | ⟨hadm, hd⟩
  · exact (hγ.reshape hG hT ha hc hG' hGG').isAdmissibleAt
      (isTangle_reshape hγ hG hT ha hc hG' hGG') hy hadm
  · exact hadm.reshape hγ hG hT hGG' hd

/-- The stated tangle of reshaped strands. -/
def reshapeTangle {G' : GraphData N} (hG' : G'.IsProper a c) (hGG' : G.AgreeOutside G' a' c')
    (σ : Fin m × Bool → ℤˣ) : StatedTangle F :=
  StatedTangle.ofStrands (reshapeStrands (b e) a c G G' γ)
    (isTangle_reshape hγ hG hT ha hc hG' hGG') σ

/-- **Steps of reshaping**: members of a family of data, admissible at the levels, give tangles that
differ by an admissible step. -/
theorem isAdmissibleStep_reshape {H : ℝ → GraphData N}
    (hP : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => (H q.1).place j q.2)
    (hw : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => (H q.1).vector j q.2)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1, (H x).IsProper a c) (hGH : ∀ x, G.AgreeOutside (H x) a' c')
    (hr : ∀ x ∈ Icc (0 : ℝ) 1, ∀ i, (i = e ∧ r i ∈ Icc a c ∧ (H x).IsAdmissibleLevel (r i)) ∨
      (IsAdmissibleAt (b i) (r i) γ ∧
        Disjoint ((b i).strip (r i) (r i)) ((b e).strip a' c')))
    (σ : Fin m × Bool → ℤˣ) :
    StatedTangle.IsAdmissibleStep b r
      (reshapeTangle hγ hG hT ha hc (hH 0 ⟨le_rfl, zero_le_one⟩) (hGH 0) σ)
      (reshapeTangle hγ hG hT ha hc (hH 1 ⟨zero_le_one, le_rfl⟩) (hGH 1) σ) := by
  set τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ x, τ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => false,
    fun k q => reshape (b e) a c G (H (τ q.1)) (γ k q.2), fun k => ?_, fun x => ?_, fun x => ?_,
    fun k s _ => ?_, fun k s _ => ?_, fun i u => congrArg (fun u => σ (i, u)) (Bool.false_xor u)⟩
  · have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => (τ q.1, q.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact contMDiffOn_reshape hγ hG hT ha hc (H := fun x => H (τ x))
      (fun j => (hP j).comp hs) (fun j => (hw j).comp hs) (fun x => hGH _) k
  · dsimp only
    exact isTangle_reshape hγ hG hT ha hc (hH _ (hτ x)) (hGH _)
  · dsimp only
    exact IsAdmissible.reshape hγ hG hT ha hc (hH _ (hτ x)) (hGH _) (hr _ (hτ x))
  · refine Eq.trans ?_ (congrFun (congrFun (StatedTangle.strands_ofStrands _ _ σ) k) s).symm
    simp [reshapeStrands, τ, Real.smoothTransition.zero]
  · refine (congrFun (congrFun (StatedTangle.strands_ofStrands _ _ σ) _) _).trans ?_
    rcases k with i | i <;>
      simp [reshapeStrands, τ, turnTime, Real.smoothTransition.one] <;> rfl

end Canon.Skein
