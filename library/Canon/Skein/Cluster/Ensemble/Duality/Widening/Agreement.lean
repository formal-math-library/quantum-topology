import Canon.Skein.Cluster.Ensemble.Duality


noncomputable section

namespace ClusterAlgebra

namespace Feed

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem langlandsDual_mutate (i : Feed I) (k : I) :
    (i.mutate k).integralLanglandsDual = i.integralLanglandsDual.mutate k := by
  refine Feed.ext ?_ rfl
  ext a b
  simp only [Feed.integralLanglandsDual, Feed.mutate, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.of_apply, neg_neg]
  by_cases hc : a = k ∨ b = k
  · rw [if_pos hc, if_pos hc.symm, neg_neg]
  · rw [if_neg hc, if_neg (fun h : b = k ∨ a = k => hc h.symm)]
    ring

theorem langlandsDual_relabel (i : Feed I) (σ : Equiv.Perm I) :
    (i.relabel σ).integralLanglandsDual = i.integralLanglandsDual.relabel σ := by
  refine Feed.ext ?_ ?_
  · ext a b
    simp [Feed.integralLanglandsDual, Feed.relabel]
  · funext a
    have h : Finset.univ.lcm (i.d ∘ σ.symm) = Finset.univ.lcm i.d := by
      rw [← Finset.lcm_image, Finset.image_univ_equiv]
    simp only [Feed.integralLanglandsDual, Feed.relabel, Function.comp_apply, h]

end Feed

end ClusterAlgebra
