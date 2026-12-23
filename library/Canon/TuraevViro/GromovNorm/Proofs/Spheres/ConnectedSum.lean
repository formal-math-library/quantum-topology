/-
The growth rate of a connected sum.
-/
import Canon.Lemmas.Manifold3.SumBand
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Cut
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Clopen
import Canon.TuraevViro.GromovNorm.Proofs.Gluing.CutTorus

/-!
# The growth rate of a connected sum

Cut along the torus round the punctured ball of a connected sum, what is left is the disjoint
union of the summands, each without a solid torus of revolution in its chart.  So the rates of the
summands add up to a bound, given that taking away such a solid torus keeps a bound.

## Main results

* `TuraevViro.upperGrowthRate_le_add_of_isConnectedSum`
-/

open Set Topology TopologicalSpace

noncomputable section

namespace TuraevViro

open CliffordBand (core flip sumBand)

/-- **The rates of the summands add up to a bound for the rate of a connected sum**, if taking a
solid torus of revolution out of a chart keeps a bound. -/
theorem upperGrowthRate_le_add_of_isConnectedSum {A B P : TopManifold.OrientedManifold.{0} 3}
    (hA : Assembly.IsToralManifold A.carrier) (hB : Assembly.IsToralManifold B.carrier)
    (hP : Assembly.IsToralManifold P.carrier) (hsum : TopManifold.IsConnectedSum A B P)
    (hcirc : ∀ (M : Type) [TopologicalSpace M], Assembly.IsToralManifold M →
      ∀ e : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding e → ∀ a : ℝ,
        (∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ (a : EReal)) →
        ∀ T : GluedTetrahedra
            ↥(e '' {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1})ᶜ,
          T.upperGrowthRate ≤ (a : EReal))
    {a b : ℝ} (ha : ∀ T : GluedTetrahedra A.carrier, T.upperGrowthRate ≤ (a : EReal))
    (hb : ∀ T : GluedTetrahedra B.carrier, T.upperGrowthRate ≤ (b : EReal)) :
    ∀ T : GluedTetrahedra P.carrier, T.upperGrowthRate ≤ ((a + b : ℝ) : EReal) := by
  obtain ⟨i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, -, -, hcov, hinter, hmatch⟩ := hsum
  have := hA.compactSpace
  have := hB.compactSpace
  have := hP.t2Space
  obtain ⟨h, hh⟩ := CliffordBand.exists_homeomorph_image_revolution
  have key : ∀ {M : Type} [TopologicalSpace M], Assembly.IsToralManifold M →
      ∀ {e : EuclideanSpace ℝ (Fin 3) → M}, IsOpenEmbedding e → ∀ {c : ℝ},
        (∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ (c : EReal)) →
        ∀ T : GluedTetrahedra ↥(e '' core)ᶜ, T.upperGrowthRate ≤ (c : EReal) := by
    intro M _ hM e he c hc
    refine Assembly.upperGrowthRate_le_of_homeomorph (Homeomorph.setCongr (congrArg compl ?_))
      (hcirc M hM (e ∘ h) (he.comp h.isOpenEmbedding) c hc)
    rw [image_comp, hh]
  have hband := CliffordBand.isOpenEmbedding_sumBand hi₁ hj₁
  obtain ⟨e⟩ := CliffordBand.nonempty_homeomorph_compl_sumBand hi₁ hi₂ hj₁ hj₂ hcov hinter hmatch
  let one : (Circle × Circle) ≃ₜ Fin 1 × (Circle × Circle) :=
    (Homeomorph.uniqueProd (Fin 1) _).symm
  have hN := hP.compl_band one hband
  refine cutTorusBound _ hP _ hband _ fun T => ?_
  refine T.upperGrowthRate_le_of_clopen hN.manifold
    (U := ⟨e '' range Sum.inl, e.isOpenMap _ isOpen_range_inl⟩)
    (V := ⟨e '' range Sum.inr, e.isOpenMap _ isOpen_range_inr⟩)
    ⟨disjoint_image_of_injective e.injective isCompl_range_inl_range_inr.disjoint,
      codisjoint_iff_le_sup.2 (by
        intro x _
        obtain ⟨y | y, rfl⟩ := e.surjective x
        exacts [Or.inl (mem_image_of_mem e (mem_range_self y)),
          Or.inr (mem_image_of_mem e (mem_range_self y))])⟩ ?_ ?_
  · exact Assembly.upperGrowthRate_le_of_homeomorph
      (IsEmbedding.inl.toHomeomorph.trans (e.image _)) (key hA hi₁ ha)
  · exact Assembly.upperGrowthRate_le_of_homeomorph
      (IsEmbedding.inr.toHomeomorph.trans (e.image _))
      (key hB (hi₂.comp CliffordBand.flip.symm.isOpenEmbedding) hb)

end TuraevViro

end
