import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Knot.Link.Basic

/-!
# Pictures of moved graphs in space

The image of a picture depends on a map only near the picture, and a graph moved by a motion of
space is isotopic to one whose picture is the moved picture.

## Main results

* `Canon.Skein.RibbonPicture.map_congr_germ`
* `Canon.ClosedEmbeddedRibbonGraph.exists_moved`
* `Canon.ClosedEmbeddedRibbonGraph.exists_moved_ambient`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type w'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Maps that agree near the points of a picture give it the same image. -/
theorem Skein.RibbonPicture.map_congr_germ {P : RibbonPicture κ Coupon I M} {f g : M → N}
    (hdir : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj)
    (h : ∀ p ∈ P.points, f =ᶠ[𝓝 p] g) :
    (P.map f : RibbonPicture κ Coupon J N) = P.map g := by
  have key : ∀ (b : TangentBundle I M), b.proj ∈ P.points →
      tangentMap I J f b = tangentMap I J g b := fun b hb =>
    Bundle.TotalSpace.ext (h _ hb).self_of_nhds
      (heq_of_eq (by
        show (mfderiv I J f b.proj b.2 : E') = mfderiv I J g b.proj b.2
        rw [(h _ hb).mfderiv_eq]
        rfl))
  refine Prod.ext (image_congr fun d hd => ?_) (image_congr fun c hc => ?_)
  · exact Prod.ext (key _ (.inl ⟨d, hd, rfl⟩))
      (Prod.ext (key _ (hdir d hd ▸ .inl ⟨d, hd, rfl⟩)) rfl)
  · refine Prod.ext (funext fun p => ?_) rfl
    exact (h _ (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩))).self_of_nhds

/-- In the picture of a graph the directions sit at the points of the ribbons. -/
lemma Skein.RibbonPicture.direction_proj [IsManifold I ∞ M]
    (T : EmbeddedRibbonGraph κ Coupon I M) :
    ∀ d ∈ (Skein.RibbonPicture.ofGraph T).ribbons, d.direction.proj = d.framed.proj := by
  rintro _ ⟨e, t, -, r, -, rfl⟩
  rfl

namespace ClosedEmbeddedRibbonGraph

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- A graph moved by a map isotopic to the identity is isotopic to one with the moved picture. -/
theorem exists_moved (T : ClosedEmbeddedRibbonGraph κ Coupon I M) {U : Set M} {h : M → M}
    (hh : IsIsotopicToIdIn I U h) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M, T.IsIsotopic T' ∧
      Skein.RibbonPicture.ofGraph T'.1 = (Skein.RibbonPicture.ofGraph T.1).map h := by
  obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hh
  have himm : ∀ s x, Injective (mfderiv I I (Φ s) x) := fun s x =>
    ((Φ s).mfderivToContinuousLinearEquiv (by simp) x).injective
  exact ⟨_, T.isIsotopic_map (g := fun s => ⇑(Φ s)) hΦ (fun s => (Φ s).injective) himm h0,
    T.1.ofGraph_map (Φ 1).contMDiff (Φ 1).injective (himm 1)⟩

/-- A graph in space moved by an ambient isotopy is isotopic to one with the moved picture. -/
theorem exists_moved_ambient
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (Φ : AmbientIsotopy) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      T.IsIsotopic T' ∧
        Skein.RibbonPicture.ofGraph T'.1 = (Skein.RibbonPicture.ofGraph T.1).map (Φ.toFun 1) := by
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Φ.toFun p.1 p.2 := by
    have h2 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Φ.toFun p.1 p.2 := Φ.smooth.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    exact h2
  have himm : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (Φ.toFun s) x) := fun s x => by
    have d1 : Differentiable ℝ (Φ.toFun s) :=
      (Φ.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have d2 : Differentiable ℝ (Φ.invFun s) :=
      (Φ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have e := ((d2 _).hasFDerivAt.comp x (d1 x).hasFDerivAt).unique
      ((funext (Φ.left_inv s) : Φ.invFun s ∘ Φ.toFun s = id) ▸ hasFDerivAt_id x)
    rw [mfderiv_eq_fderiv]
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v
  exact ⟨_, T.isIsotopic_map hg (fun s => LeftInverse.injective (Φ.left_inv s)) himm Φ.map_zero,
    T.1.ofGraph_map (hg.comp ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id))
      (LeftInverse.injective (Φ.left_inv 1)) (himm 1)⟩

end ClosedEmbeddedRibbonGraph

end Canon

end
