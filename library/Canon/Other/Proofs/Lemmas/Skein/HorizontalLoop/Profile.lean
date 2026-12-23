import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Horizontal loops given by profiles

A horizontal loop is the image of the unit circle under a product of two increasing changes of
coordinate, framed vertically. Two tuples of such loops are joined by blending the changes of
coordinate linearly, which is an isotopy as long as the loops stay apart.

## Main results

* `Canon.Skein.LoopShape.link`
* `Canon.Skein.LoopShape.isSmoothFamily_blend`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon

namespace FramedLink

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- An immersion carries a smooth family of framed links to one. -/
theorem IsSmoothFamily.map {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (h : IsSmoothFamily Φ)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) :
    IsSmoothFamily fun i p => tangentMap I J f (Φ i p) :=
  ⟨fun i => (hf.contMDiff_tangentMap (by simp)).comp (h.1 i),
    fun s => (h.member s).isFramedLinkBand.map hf hinj himm⟩

/-- A family of links which stays off a fixed link gives isotopic unions with it. -/
theorem IsSmoothFamily.isIsotopic_union {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (h : IsSmoothFamily Φ) (K : FramedLink I M)
    (hd : ∀ s, Disjoint (h.member s).image K.image) :
    ((h.member 0).union K (hd 0)).IsIsotopic ((h.member 1).union K (hd 1)) := by
  have hK := isSmoothFamily_const K
  have hAB := h.append hK hd
  have e : ∀ s i, ((h.member s).union K (hd s)).band i = (hAB.member s).band i := fun s i => by
    funext t
    show Fin.append (fun i t => Φ i (s, t)) K.band i t =
      Fin.append Φ (fun i (p : ℝ × ℝ) => K.band i p.2) i (s, t)
    revert i
    refine Fin.addCases (m := n) (n := K.numComponents) (fun i => ?_) fun i => ?_
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  exact .trans _ (hAB.member 0) _ (isIsotopic_of_band_eq (Equiv.refl _) fun i => (e 0 i).symm)
    (.trans _ (hAB.member 1) _ hAB.isIsotopic
      (isIsotopic_of_band_eq (Equiv.refl _) fun i => e 1 i))

/-- A smooth family of links inside the range of an injective map with bijective differentials is
the image of one. -/
theorem IsSmoothFamily.exists_lift [FiniteDimensional ℝ E'] [I.Boundaryless] [J.Boundaryless]
    [FiniteDimensional ℝ E] [Nonempty N] {j : N → M} (hj : ContMDiff J I ∞ j) (hji : Injective j)
    (hd : ∀ p, Bijective (mfderiv J I j p)) {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : IsSmoothFamily Φ) (hr : ∀ s, (hΦ.member s).image ⊆ range j) :
    ∃ (Ψ : Fin n → ℝ × ℝ → TangentBundle J N) (hΨ : IsSmoothFamily Ψ),
      ∀ s, tangentMap J I j '' (hΨ.member s).support = (hΦ.member s).support := by
  have hr' : ∀ i q, (Φ i q).proj ∈ range j := fun i q =>
    hr q.1 ((hΦ.member q.1).proj_band_mem_image i q.2)
  have hmap := fun i q => tangentMap_tangentMap_invFun hj hji hd (hr' i q)
  have hsm := fun i => contMDiff_tangentMap_invFun_of_range hj hji hd (hΦ.1 i) (hr' i)
  refine ⟨fun i q => tangentMap I J (invFun j) (Φ i q), ⟨hsm, fun s => IsFramedLinkBand.of_map
      (fun i => (hsm i).comp (contDiff_const.prodMk contDiff_id).contMDiff) hj hji
      (fun p => (hd p).injective) ?_⟩, fun s => ?_⟩
  · simp only [hmap]
    exact hΦ.2 s
  · simp only [FramedLink.support, IsSmoothFamily.member, image_iUnion, ← range_comp, comp_def,
      hmap]

end FramedLink

namespace Skein

open Closure

/-- The shape of a horizontal loop: two increasing changes of coordinate and a height. -/
@[ext]
structure LoopShape where
  /-- The first coordinate as a function of that of the unit circle. -/
  fst : ℝ → ℝ
  /-- The second coordinate as a function of that of the unit circle. -/
  snd : ℝ → ℝ
  /-- The height. -/
  height : ℝ
  contDiff_fst : ContDiff ℝ ∞ fst
  contDiff_snd : ContDiff ℝ ∞ snd
  deriv_fst_pos : ∀ x, 0 < deriv fst x
  deriv_snd_pos : ∀ x, 0 < deriv snd x

namespace LoopShape

variable (S T : LoopShape)

lemma strictMono_fst : StrictMono S.fst := strictMono_of_deriv_pos S.deriv_fst_pos

lemma strictMono_snd : StrictMono S.snd := strictMono_of_deriv_pos S.deriv_snd_pos

/-- The framed points of a loop. -/
def band : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  vband (fun t => S.fst (cn t) - S.snd (sn t)) (fun t => S.fst (cn t) + S.snd (sn t))
    fun _ => S.height

/-- The points of a loop. -/
def curve : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ p 0 = S.fst a ∧ p 1 = S.snd b ∧ p 2 = S.height}

lemma proj_band_mem_curve (t : ℝ) : (S.band t).proj ∈ S.curve :=
  ⟨cn t, sn t, by linarith [sn_sq_add_cn_sq t], by simp [band, vband, lift],
    by simp [band, vband, lift], by simp [band, vband, lift]⟩

lemma range_proj_band : range (fun t => (S.band t).proj) = S.curve := by
  refine Subset.antisymm (range_subset_iff.2 S.proj_band_mem_curve) ?_
  rintro p ⟨a, b, hab, h0, h1, h2⟩
  obtain ⟨t, hs, hc⟩ := exists_sn_cn (S := b) (C := a) (by linarith)
  refine ⟨t, PiLp.ext fun i => ?_⟩
  fin_cases i <;> simp [band, vband, lift, hs, hc, h0, h1, h2]

/-- The framed points of a loop are its points, framed vertically. -/
lemma range_band : range S.band = Closure.lift '' S.curve := by
  rw [← range_proj_band, ← range_comp]
  rfl

/-- Shapes whose loops are pairwise disjoint. -/
def IsSeparated {ι : Type*} (S : ι → LoopShape) : Prop :=
  Pairwise fun i j => Disjoint (S i).curve (S j).curve

lemma isSeparated_of_subsingleton {ι : Type*} [Subsingleton ι] (S : ι → LoopShape) :
    IsSeparated S := fun i j hij => absurd (Subsingleton.elim i j) hij

lemma isFramedLinkBand {n : ℕ} {S : Fin n → LoopShape} (h : IsSeparated S) :
    IsFramedLinkBand fun i => (S i).band := by
  refine isFramedLinkBand_vband
    (fun i => ((S i).contDiff_fst.comp contDiff_cn).sub ((S i).contDiff_snd.comp contDiff_sn))
    (fun i => ((S i).contDiff_fst.comp contDiff_cn).add ((S i).contDiff_snd.comp contDiff_sn))
    (fun _ => contDiff_const) (fun i t => by simp [sn_add_one, cn_add_one])
    (fun i j s t hu hw hz => ?_) fun i t => ?_
  · obtain rfl : i = j := by
      by_contra hij
      have e : ((S i).band s).proj = ((S j).band t).proj := pt_eq_iff.2 ⟨hu, hw, hz⟩
      exact disjoint_left.1 (h hij) ((S i).proj_band_mem_curve s)
        (e ▸ (S j).proj_band_mem_curve t)
    exact ⟨rfl, exists_eq_add_int ((S i).strictMono_snd.injective (by linarith))
      ((S i).strictMono_fst.injective (by linarith))⟩
  · have dF : HasDerivAt (fun t => (S i).fst (cn t)) _ t :=
      ((S i).contDiff_fst.differentiable (by simp) (cn t)).hasDerivAt.comp t (hasDerivAt_cn t)
    have dG : HasDerivAt (fun t => (S i).snd (sn t)) _ t :=
      ((S i).contDiff_snd.differentiable (by simp) (sn t)).hasDerivAt.comp t (hasDerivAt_sn t)
    rw [(dF.fun_sub dG).deriv, (dF.fun_add dG).deriv]
    by_contra hne
    push Not at hne
    have h1 : deriv (S i).fst (cn t) * Real.pi * sn t = 0 := by linarith [hne.1, hne.2]
    have h2 : deriv (S i).snd (sn t) * Real.pi * cn t = 0 := by linarith [hne.1, hne.2]
    have := sn_sq_add_cn_sq t
    rw [(mul_eq_zero.1 h1).resolve_left
        (mul_pos ((S i).deriv_fst_pos _) Real.pi_pos).ne',
      (mul_eq_zero.1 h2).resolve_left
        (mul_pos ((S i).deriv_snd_pos _) Real.pi_pos).ne'] at this
    norm_num at this

/-- The framed link of loops of separated shapes. -/
def link {n : ℕ} (S : Fin n → LoopShape) (h : IsSeparated S) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨n, fun i => (S i).band, isFramedLinkBand h⟩

lemma isVertical_link {n : ℕ} (S : Fin n → LoopShape) (h : IsSeparated S) :
    IsVertical (link S h) := fun _ _ => rfl

lemma image_link {n : ℕ} (S : Fin n → LoopShape) (h : IsSeparated S) :
    (link S h).image = ⋃ i, (S i).curve := by
  rw [FramedLink.image_eq_iUnion]
  exact iUnion_congr fun i => (S i).range_proj_band

lemma support_link {n : ℕ} (S : Fin n → LoopShape) (h : IsSeparated S) :
    (link S h).support = Closure.lift '' ⋃ i, (S i).curve := by
  rw [(isVertical_link S h).support, image_link]

/-- The shape moved to a height. -/
def atHeight (h : ℝ) : LoopShape := { S with height := h }

/-- The loop shrunk in the coordinates of the unit circle. -/
def shrink (r : ℝ) (hr : 0 < r) : LoopShape where
  fst x := S.fst (r * x)
  snd x := S.snd (r * x)
  height := S.height
  contDiff_fst := S.contDiff_fst.comp (contDiff_const.mul contDiff_id)
  contDiff_snd := S.contDiff_snd.comp (contDiff_const.mul contDiff_id)
  deriv_fst_pos x := by
    rw [deriv_comp_mul_left, smul_eq_mul]
    exact mul_pos hr (S.deriv_fst_pos _)
  deriv_snd_pos x := by
    rw [deriv_comp_mul_left, smul_eq_mul]
    exact mul_pos hr (S.deriv_snd_pos _)

/-- The blend of two shapes, from the first at `s ≤ 0` to the second at `1 ≤ s`. -/
def blend (s : ℝ) : LoopShape where
  fst x := (1 - Real.smoothTransition s) * S.fst x + Real.smoothTransition s * T.fst x
  snd x := (1 - Real.smoothTransition s) * S.snd x + Real.smoothTransition s * T.snd x
  height := (1 - Real.smoothTransition s) * S.height + Real.smoothTransition s * T.height
  contDiff_fst :=
    (contDiff_const.mul S.contDiff_fst).add (contDiff_const.mul T.contDiff_fst)
  contDiff_snd :=
    (contDiff_const.mul S.contDiff_snd).add (contDiff_const.mul T.contDiff_snd)
  deriv_fst_pos x := by
    rw [(((S.contDiff_fst.differentiable (by simp) x).hasDerivAt.const_mul _).fun_add
      ((T.contDiff_fst.differentiable (by simp) x).hasDerivAt.const_mul _)).deriv]
    exact convex_Ioi (0 : ℝ) (S.deriv_fst_pos x) (T.deriv_fst_pos x)
      (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.smoothTransition.nonneg s)
      (sub_add_cancel _ _)
  deriv_snd_pos x := by
    rw [(((S.contDiff_snd.differentiable (by simp) x).hasDerivAt.const_mul _).fun_add
      ((T.contDiff_snd.differentiable (by simp) x).hasDerivAt.const_mul _)).deriv]
    exact convex_Ioi (0 : ℝ) (S.deriv_snd_pos x) (T.deriv_snd_pos x)
      (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.smoothTransition.nonneg s)
      (sub_add_cancel _ _)

@[simp] lemma blend_zero : S.blend T 0 = S := by
  ext <;> simp [blend, Real.smoothTransition.zero]

@[simp] lemma blend_one : S.blend T 1 = T := by
  ext <;> simp [blend, Real.smoothTransition.one]

/-- Blending tuples of shapes moves their loops smoothly while they stay apart. -/
theorem isSmoothFamily_blend {n : ℕ} {S T : Fin n → LoopShape}
    (h : ∀ s, IsSeparated fun i => (S i).blend (T i) s) :
    FramedLink.IsSmoothFamily fun i (p : ℝ × ℝ) => ((S i).blend (T i) p.1).band p.2 := by
  refine ⟨fun i => contMDiff_vband ?_ ?_ ?_, fun s => isFramedLinkBand (h s)⟩
  all_goals
    have := (S i).contDiff_fst
    have := (S i).contDiff_snd
    have := (T i).contDiff_fst
    have := (T i).contDiff_snd
    have := contDiff_cn
    have := contDiff_sn
    have := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition)
    simp only [blend]
    fun_prop

end LoopShape

end Skein

end Canon
