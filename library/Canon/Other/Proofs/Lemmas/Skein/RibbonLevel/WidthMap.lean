import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# Drawings without coupons moved in the width

A map of space that moves the first coordinate by an increasing function and keeps the other two
keeps levels, walls, the order of strands and the side of the framing. If it takes the cube into
itself it takes drawings without coupons to drawings of the same diagrams.

## Main definitions

* `Canon.Skein.widthMap`

## Main results

* `Canon.Skein.IsDrawing.map_widthMap`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

universe u v

open RibbonExamples (Space)

/-- The first coordinate moved by `f`. -/
def widthMap (f : ℝ → ℝ) (z : Space) : Space := !₂[f (z 0), z 1, z 2]

variable {f : ℝ → ℝ}

/-- The moved coordinates of a vector. -/
lemma coord_tangentMap_widthMap (hf : ContDiff ℝ ∞ f) (v : TangentBundle (𝓡 3) Space) :
    coord 0 (tangentMap (𝓡 3) (𝓡 3) (widthMap f) v) = deriv f (v.proj 0) * coord 0 v ∧
      coord 1 (tangentMap (𝓡 3) (𝓡 3) (widthMap f) v) = coord 1 v ∧
      coord 2 (tangentMap (𝓡 3) (𝓡 3) (widthMap f) v) = coord 2 v := by
  obtain ⟨z, w⟩ := v
  have hproj : ∀ i : Fin 3, HasFDerivAt (fun u : Space => u i)
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) z := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h0 : HasFDerivAt (fun u : Space => widthMap f u 0)
      (deriv f (z 0) • (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ)) z :=
    ((hf.differentiable (by simp) (z 0)).hasDerivAt.comp_hasFDerivAt z (hproj 0) :)
  have hall : DifferentiableAt ℝ (widthMap f) z := differentiableAt_euclidean.2 fun i => by
    fin_cases i
    exacts [h0.differentiableAt, (hproj 1).differentiableAt, (hproj 2).differentiableAt]
  have key : ∀ i : Fin 3, ∀ L : Space →L[ℝ] ℝ,
      HasFDerivAt (fun u : Space => widthMap f u i) L z →
      coord i (tangentMap (𝓡 3) (𝓡 3) (widthMap f)
        (⟨z, w⟩ : TangentBundle (𝓡 3) Space)) = L w := fun i L hL => by
    show EuclideanSpace.proj i (mfderiv (𝓡 3) (𝓡 3) (widthMap f) z w : Space) = L w
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hall.hasFDerivAt).unique hL) w
  exact ⟨key 0 _ h0, key 1 _ (hproj 1), key 2 _ (hproj 2)⟩

/-- The map is smooth. -/
lemma contMDiff_widthMap (hf : ContDiff ℝ ∞ f) : ContMDiff (𝓡 3) (𝓡 3) ∞ (widthMap f) :=
  (contDiff_euclidean.2 fun i => by
    have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun z : Space => z j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    fin_cases i
    exacts [hf.comp (hp 0), hp 1, hp 2]).contMDiff

variable (hf : ∀ t, 0 < deriv f t)
include hf

private lemma strictMono_of_deriv : StrictMono f := strictMono_of_deriv_pos hf

/-- The map is injective. -/
lemma widthMap_injective : Injective (widthMap f) := fun z z' e => by
  have h := fun i : Fin 3 => congrArg (fun u : Space => u i) e
  refine PiLp.ext fun i => ?_
  fin_cases i
  exacts [(strictMono_of_deriv hf).injective (h 0), h 1, h 2]

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon} (hs : ContDiff ℝ ∞ f) {a b : ℝ}

include hs

private lemma isStrands_map (hbase : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj) {n : ℕ}
    {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → Space}
    (h : IsStrands P e lo hi γ) :
    IsStrands (P.map (widthMap f)) e lo hi fun i y => widthMap f (γ i y) := by
  obtain ⟨hcont, hheight, hset, hd⟩ := h
  refine ⟨fun i => (contMDiff_widthMap hs).continuous.comp_continuousOn (hcont i),
    fun i y hy => (rfl : widthMap f (γ i y) 1 = γ i y 1).trans (hheight i y hy), ?_, ?_⟩
  · have hp : (P.map (widthMap f) : SpacePicture κ Coupon).ribbonSet =
        widthMap f '' P.ribbonSet := by
      simp only [RibbonPicture.ribbonSet, RibbonPicture.map, RibbonPicture.ribbons, image_image]
      rfl
    rw [hp, hset, image_iUnion]
    exact iUnion_congr fun i => image_image _ _ _
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨⟨h2, hfr⟩, hi'⟩ := hd r hr
    obtain ⟨f0, f1, f2⟩ := coord_tangentMap_widthMap hs r.framed
    obtain ⟨v0, v1, -⟩ := coord_tangentMap_widthMap hs r.direction
    refine ⟨⟨f2.trans h2, ?_⟩, fun i y hy he => ?_⟩
    · show 0 < coord 0 (tangentMap (𝓡 3) (𝓡 3) (widthMap f) r.direction) *
          coord 1 (tangentMap (𝓡 3) (𝓡 3) (widthMap f) r.framed) -
        coord 1 (tangentMap (𝓡 3) (𝓡 3) (widthMap f) r.direction) *
          coord 0 (tangentMap (𝓡 3) (𝓡 3) (widthMap f) r.framed)
      rw [f0, f1, v0, v1, hbase r hr]
      nlinarith [mul_pos (hf (r.framed.proj 0)) hfr]
    · obtain ⟨h1, h3⟩ := hi' i y hy (widthMap_injective hf he)
      refine ⟨h1, ?_⟩
      show bif (e i).2 then 0 < coord 1 (tangentMap (𝓡 3) (𝓡 3) (widthMap f) r.direction)
        else coord 1 (tangentMap (𝓡 3) (𝓡 3) (widthMap f) r.direction) < 0
      rw [v1]
      exact h3

private lemma isVertical_map (hbase : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj)
    {s : List (TangleEnd κ)} (h : IsVertical P s a b) :
    IsVertical (P.map (widthMap f)) s a b := by
  obtain ⟨h0, γ, hγ, hlt⟩ := h
  exact ⟨image_eq_empty.2 h0, _, isStrands_map hf hs hbase hγ,
    fun i j hij y hy => strictMono_of_deriv hf (hlt i j hij y hy)⟩

private lemma isElementary_map (hbase : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj)
    (hc : P.coupons = ∅) {g : SlicedTangle.Generator κ Coupon} (h : IsElementary P a b g) :
    IsElementary (P.map (widthMap f)) a b g := by
  have hm := strictMono_of_deriv hf
  cases g with
  | crossing x y o =>
    obtain ⟨h0, γ, m, hmem, hγ, hlt, hgt, heq, hdepth⟩ := h
    exact ⟨image_eq_empty.2 h0, _, m, hmem, isStrands_map hf hs hbase hγ,
      fun t ht => hm (hlt t ht), fun t ht => hm (hgt t ht), congrArg f heq, hdepth⟩
  | cup x =>
    obtain ⟨h0, γ, m, hmem, hγ, heq, hlt⟩ := h
    exact ⟨image_eq_empty.2 h0, _, m, hmem, isStrands_map hf hs hbase hγ,
      congrArg _ heq, fun t ht => hm (hlt t ht)⟩
  | cap x =>
    obtain ⟨h0, γ, m, hmem, hγ, heq, hlt⟩ := h
    exact ⟨image_eq_empty.2 h0, _, m, hmem, isStrands_map hf hs hbase hγ,
      congrArg _ heq, fun t ht => hm (hlt t ht)⟩
  | coupon box =>
    obtain ⟨_, _, _, _, _, _, _, _, hQ, -⟩ := h
    exact absurd (hQ.symm.trans hc) (singleton_ne_empty _)

/-- A picture without coupons of a word of slices is one in the moved coordinates. -/
theorem IsWordPicture.map_widthMap (hbase : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj)
    (hc : P.coupons = ∅) {w : List (SlicedTangle.Slice κ Coupon)} {s : List (TangleEnd κ)}
    (h : IsWordPicture P w s a b) : IsWordPicture (P.map (widthMap f)) w s a b := by
  have hsub : ∀ U : Set Space, (∀ d ∈ (P.restrict U).ribbons, d.direction.proj = d.framed.proj) :=
    fun U d hd => hbase d hd.1
  have hcU : ∀ U, (P.restrict U).coupons = ∅ := fun U =>
    subset_empty_iff.1 fun c hc' => hc.subset hc'.1
  have hm := strictMono_of_deriv hf
  induction w generalizing s a with
  | nil =>
    show IsVertical _ _ _ _
    rw [RibbonPicture.restrict_map]
    exact isVertical_map hf hs (hsub _) h
  | cons x w ih =>
    obtain ⟨m, hmem, hx, hw⟩ := h
    obtain ⟨p, q, hp, hq, hpq, hz, hl, hmid, hr⟩ := hx
    refine ⟨m, hmem, ⟨f ∘ p, f ∘ q, hs.continuous.comp_continuousOn hp,
      hs.continuous.comp_continuousOn hq, fun y hy => hm (hpq y hy), fun z hz' hzy => ?_,
      ?_, ?_, ?_⟩, ih hw⟩
    · rw [RibbonPicture.points_map] at hz'
      obtain ⟨u, hu, rfl⟩ := hz'
      exact ⟨fun e => (hz u hu hzy).1 (hm.injective e),
        fun e => (hz u hu hzy).2 (hm.injective e)⟩
    all_goals rw [RibbonPicture.restrict_map]
    · convert isVertical_map hf hs (hsub _) hl using 3
      ext z
      exact and_congr_right fun _ => hm.lt_iff_lt
    · convert isElementary_map hf hs (hsub _) (hcU _) hmid using 3
      ext z
      exact and_congr_right fun _ => and_congr hm.lt_iff_lt hm.lt_iff_lt
    · convert isVertical_map hf hs (hsub _) hr using 3
      ext z
      exact and_congr_right fun _ => hm.lt_iff_lt

/-- A drawing without coupons is one in the moved coordinates, if these keep the cube. -/
theorem IsDrawing.map_widthMap {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    (hbase : ∀ e ∈ P.ribbons, e.direction.proj = e.framed.proj) (hc : P.coupons = ∅)
    (hbox : ∀ x : ℝ, |x| < 1 → |f x| < 1) (h : IsDrawing P d) :
    IsDrawing (P.map (widthMap f)) d := by
  refine ⟨fun z hz => ?_, h.2.1.map_widthMap hf hs hbase hc,
    h.2.2.map (contMDiff_widthMap hs) (widthMap_injective hf)⟩
  rw [RibbonPicture.points_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨h0, h1, h2⟩ := h.1 u hu
  exact ⟨hbox _ h0, h1, h2⟩

end Canon.Skein

end
