import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# Word pictures depend on the cores

Whether a picture shows a word of slices depends on its coupons and on the cores of its ribbons,
with their directions and colours, and only requires of the framings that they point to the left
in the plane of the drawing.

## Main definitions

* `Canon.Skein.RibbonPicture.cores`

## Main results

* `Canon.Skein.IsDrawing.of_cores_eq`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cores of the ribbons of a picture: their points with direction and colour. -/
def RibbonPicture.cores (P : SpacePicture κ Coupon) : Set (E3 × TangentBundle (𝓡 3) E3 × κ) :=
  (fun d => (d.framed.proj, d.2)) '' P.ribbons

variable {P Q : SpacePicture κ Coupon} {a b : ℝ}

/-- Pictures with the same cores cover the same points with their ribbons. -/
lemma ribbonSet_eq_of_cores_eq (h : P.cores = Q.cores) : P.ribbonSet = Q.ribbonSet := by
  have := congrArg (image Prod.fst) h
  rw [RibbonPicture.cores, RibbonPicture.cores, image_image, image_image] at this
  exact this

/-- Pictures with the same cores have the same cores in every region. -/
lemma cores_restrict_congr (h : P.cores = Q.cores) (U : Set E3) :
    (P.restrict U).cores = (Q.restrict U).cores := by
  have key : ∀ R : SpacePicture κ Coupon, (R.restrict U).cores = R.cores ∩ {q | q.1 ∈ U} :=
    fun R => Set.ext fun q => ⟨fun ⟨d, hd, e⟩ => ⟨⟨d, hd.1, e⟩, e ▸ hd.2⟩,
      fun ⟨⟨d, hd, e⟩, hq⟩ => ⟨d, ⟨hd, (congrArg (· ∈ U) (congrArg Prod.fst e)).mpr hq⟩, e⟩⟩
  rw [key, key, h]

/-- Strands of a picture are strands of one with the same cores and left framings. -/
lemma IsStrands.of_cores_eq {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → E3} (h : IsStrands P e lo hi γ) (hr : P.cores = Q.cores)
    (hleft : ∀ d ∈ Q.ribbons, IsFramedLeft d) : IsStrands Q e lo hi γ := by
  obtain ⟨hc, hy, hset, hd⟩ := h
  refine ⟨hc, hy, (ribbonSet_eq_of_cores_eq hr).symm.trans hset,
    fun d hdQ => ⟨hleft d hdQ, fun i y hyi he => ?_⟩⟩
  obtain ⟨d', hd', e'⟩ := hr.symm.subset ⟨d, hdQ, rfl⟩
  have h1 : d'.framed.proj = d.framed.proj := congrArg Prod.fst e'
  have h2 : d'.2 = d.2 := (congrArg Prod.snd e' :)
  have := (hd d' hd').2 i y hyi (h1.trans he)
  rwa [RibbonPoint.colour, RibbonPoint.direction, h2] at this

/-- Vertical strands depend only on the cores, the framings being to the left. -/
lemma IsVertical.of_cores_eq {s : List (TangleEnd κ)} (h : IsVertical P s a b)
    (hr : P.cores = Q.cores) (hc : P.coupons = Q.coupons)
    (hleft : ∀ d ∈ Q.ribbons, IsFramedLeft d) : IsVertical Q s a b := by
  obtain ⟨h0, γ, hγ, hord⟩ := h
  exact ⟨hc ▸ h0, γ, hγ.of_cores_eq hr hleft, hord⟩

/-- Elementary tangles depend only on the cores, the framings being to the left. -/
lemma IsElementary.of_cores_eq {x : SlicedTangle.Generator κ Coupon}
    (h : IsElementary P a b x) (hr : P.cores = Q.cores) (hc : P.coupons = Q.coupons)
    (hleft : ∀ d ∈ Q.ribbons, IsFramedLeft d) : IsElementary Q a b x := by
  cases x with
  | crossing x y o =>
    obtain ⟨h0, γ, m, hm, hγ, hrest⟩ := h
    exact ⟨hc ▸ h0, γ, m, hm, hγ.of_cores_eq hr hleft, hrest⟩
  | cup x =>
    obtain ⟨h0, γ, m, hm, hγ, hrest⟩ := h
    exact ⟨hc ▸ h0, γ, m, hm, hγ.of_cores_eq hr hleft, hrest⟩
  | cap x =>
    obtain ⟨h0, γ, m, hm, hγ, hrest⟩ := h
    exact ⟨hc ▸ h0, γ, m, hm, hγ.of_cores_eq hr hleft, hrest⟩
  | coupon box =>
    obtain ⟨c, r, w, γ, hpr, hpw, ha, hb, hQ, hγ, hrest⟩ := h
    exact ⟨c, r, w, γ, hpr, hpw, ha, hb, hc ▸ hQ, hγ.of_cores_eq hr hleft, hrest⟩

/-- Slices depend only on the coupons and the cores, the framings being to the left. -/
lemma IsSlice.of_cores_eq {x : SlicedTangle.Slice κ Coupon} (h : IsSlice P x a b)
    (hr : P.cores = Q.cores) (hc : P.coupons = Q.coupons)
    (hleft : ∀ d ∈ Q.ribbons, IsFramedLeft d) : IsSlice Q x a b := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hrg⟩ := h
  have hcp : ∀ U, (P.restrict U).coupons = (Q.restrict U).coupons := fun U => by
    ext c
    exact and_congr_left fun _ => (Set.ext_iff.1 hc c)
  have hpts : Q.points = P.points := by
    simp only [RibbonPicture.points, ribbonSet_eq_of_cores_eq hr, hc]
  refine ⟨p, q, hp, hq, hpq, fun z hz' => hz z (hpts ▸ hz'), ?_, ?_, ?_⟩
  · exact hl.of_cores_eq (cores_restrict_congr hr _) (hcp _) fun d hd => hleft d hd.1
  · exact hm.of_cores_eq (cores_restrict_congr hr _) (hcp _) fun d hd => hleft d hd.1
  · exact hrg.of_cores_eq (cores_restrict_congr hr _) (hcp _) fun d hd => hleft d hd.1

/-- Words of slices depend only on the coupons and the cores, the framings being to the left. -/
theorem IsWordPicture.of_cores_eq {w : List (SlicedTangle.Slice κ Coupon)}
    {s : List (TangleEnd κ)} (h : IsWordPicture P w s a b) (hr : P.cores = Q.cores)
    (hc : P.coupons = Q.coupons) (hleft : ∀ d ∈ Q.ribbons, IsFramedLeft d) :
    IsWordPicture Q w s a b := by
  induction w generalizing s a with
  | nil =>
    refine IsVertical.of_cores_eq h (cores_restrict_congr hr _) ?_ fun d hd => hleft d hd.1
    ext c
    exact and_congr_left fun _ => (Set.ext_iff.1 hc c)
  | cons x w ih =>
    obtain ⟨m, hm, hx, hw⟩ := h
    exact ⟨m, hm, hx.of_cores_eq hr hc hleft, ih hw⟩

/-- **Drawings depend on the cores.** A picture of arcs framed to the left with the coupons and
the cores of a drawing is a drawing of the same diagram. -/
theorem IsDrawing.of_cores_eq {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    (h : IsDrawing P d) (hr : P.cores = Q.cores) (hc : P.coupons = Q.coupons)
    (hleft : ∀ d ∈ Q.ribbons, IsFramedLeft d) (harcs : Q.IsOfArcs) : IsDrawing Q d := by
  refine ⟨?_, h.2.1.of_cores_eq hr hc hleft, harcs⟩
  simpa only [RibbonPicture.points, ribbonSet_eq_of_cores_eq hr, hc] using h.1

end Canon.Skein

end
