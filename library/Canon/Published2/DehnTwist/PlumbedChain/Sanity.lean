import Canon.Lemmas.Links2.DehnTwist.TorusBands
import Canon.Published2.DehnTwist.PlumbedChain

/-!
# Tests for chains of plumbed annuli

* A band round the first factor and a band round the second factor of the torus are plumbed.
* Being plumbed is symmetric, and no band is plumbed into itself.
* The cores of two plumbed bands meet in exactly one point, those of bands of a chain that are not
  neighbours are disjoint.
-/

namespace Published2.DehnTwist.PlumbedChainSanity

open scoped Manifold ContDiff
open AnnularBand Set Topology

section Property

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- Being plumbed is symmetric. -/
theorem isPlumbed_symm {b b' : AnnularBand I S} (h : IsPlumbed b b') : IsPlumbed b' b :=
  Links.exists_square_symm h

/-- The cores of two plumbed bands meet in exactly one point. -/
theorem exists_core_inter_core {b b' : AnnularBand I S} (h : IsPlumbed b b') :
    ∃ x, range b.core ∩ range b'.core = {x} := by
  obtain ⟨α, α', hα, hα', hb, hr⟩ := h
  let m : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : unitInterval.symm m = m := Subtype.ext (by norm_num [m])
  refine ⟨b (α m, m), Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨α m, rfl⟩, α' m, ?_⟩)⟩
  · rintro _ ⟨⟨z, rfl⟩, z', hz'⟩
    obtain ⟨⟨s, t⟩, hst⟩ := hr.le ⟨⟨(z, m), rfl⟩, (z', m), hz'⟩
    have h1 := b.isEmbedding.injective hst
    have h2 := b'.isEmbedding.injective ((hb s t).symm.trans (hst.trans hz'.symm))
    obtain rfl : t = m := congrArg Prod.snd h1
    obtain rfl : s = m := by
      have h3 : unitInterval.symm s = m := congrArg Prod.snd h2
      rw [← hm, ← h3, unitInterval.symm_symm]
    exact hst.symm
  · rw [hb, hm]
    rfl

/-- No band is plumbed into itself. -/
theorem not_isPlumbed_self (b : AnnularBand I S) : ¬ IsPlumbed b b := by
  rintro ⟨α, α', hα, hα', hb, hr⟩
  have h : ∀ s t, α s = α' t := fun s t =>
    congrArg Prod.fst (b.isEmbedding.injective (hb s t))
  exact zero_ne_one (hα.injective ((h 0 0).trans (h 1 0).symm))

/-- In a chain the first and the third band are disjoint. -/
theorem disjoint_zero_two {b : Fin 3 → AnnularBand I S} (h : IsPlumbedChain b) :
    Disjoint (range (b 0)) (range (b 2)) :=
  (h 0 2).2 (by norm_num)

end Property

section Torus

/-- The two bands of the torus are plumbed. -/
theorem isPlumbed_torus : IsPlumbed Links.firstBand Links.secondBand :=
  Links.exists_square

/-- So they form a chain. -/
theorem isPlumbedChain_torus : IsPlumbedChain ![Links.firstBand, Links.secondBand] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [isPlumbed_torus]

end Torus

end Published2.DehnTwist.PlumbedChainSanity
