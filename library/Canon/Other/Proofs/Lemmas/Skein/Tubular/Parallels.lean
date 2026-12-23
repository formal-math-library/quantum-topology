import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Parallels of the core of a tube that meet a link

The parallels of the core of an embedded open solid torus that meet a given framed link form a
null set of the disc factor, as a link is a curve and the parallels form a two-parameter family.
-/

noncomputable section

open Set Function MeasureTheory
open scoped Manifold ContDiff

namespace Canon.SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Circle × ℂ → M} (he : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ e) (hei : Injective e)
  (hb : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) I e p)) (L : FramedLink I M)

omit [FiniteDimensional ℝ E] in
include he hei hb in
/-- The parallels that meet a link form a null set. -/
lemma measure_parallels_eq_zero :
    volume {c : ℂ | ∃ u, e (u, c) ∈ L.image} = 0 := by
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  obtain ⟨hU, hs⟩ := isOpen_range_and_contMDiffOn_invFun he hei hb
  let f : Fin L.numComponents → ℝ → ℂ := fun i t => (invFun e (L.curve i t)).2
  refine measure_mono_null (t := ⋃ i, f i '' {t | L.curve i t ∈ range e}) ?_
    (measure_iUnion_null fun i => Skein.null_image_of_finrank_lt volume
      (by simp [Complex.finrank_real_complex]) _ fun t ht =>
        (contMDiffAt_iff_contDiffAt.1 ((contMDiff_snd.contMDiffAt).comp t
          ((hs.contMDiffAt (hU.mem_nhds ht)).comp t (L.contMDiff_curve i t)))).differentiableAt
          (by simp))
  rintro c ⟨u, hu⟩
  obtain ⟨i, t, ht⟩ := FramedLink.mem_image.1 hu
  refine mem_iUnion.2 ⟨i, t, ⟨(u, c), ht.symm⟩, ?_⟩
  show (invFun e (L.curve i t)).2 = c
  rw [show L.curve i t = e (u, c) from ht, leftInverse_invFun hei (u, c)]

omit [FiniteDimensional ℝ E] in
include he hei hb in
/-- Every open set of parallels has one that avoids finitely many links. -/
lemma exists_parallel_notMem {ι : Type*} [Countable ι] (L : ι → FramedLink I M) {W : Set ℂ}
    (hW : IsOpen W) (hne : W.Nonempty) : ∃ c ∈ W, ∀ i u, e (u, c) ∉ (L i).image := by
  obtain ⟨c, hcW, hc⟩ := Skein.exists_mem_notMem_of_null volume hW hne
    (measure_iUnion_null fun i => measure_parallels_eq_zero he hei hb (L i))
  exact ⟨c, hcW, fun i u hu => hc (mem_iUnion.2 ⟨i, u, hu⟩)⟩

end Canon.SolidTorus

end
