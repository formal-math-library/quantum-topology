import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossAgain
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongRoom
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongStage
import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach

/-!
# Contracting along the axis after squeezing again

At scale `0` across the axis a member is the sheet of its differential and of its Hessian across
the axis, so its chart is straight, and it holds every point of this sheet over the axis in the
boxes.  After squeezing again the new span lies in the fold.  So the squeezed boxes give room to
contract along the axis about any centres in that span.  Where such centres are natural and
smooth and the cuts allow it, contracting deforms the data from the end of the squeeze again.

## Main definitions

* `TangleGeneral.Higher.alongAgainStage`: the contraction.

## Main results

* `TangleGeneral.Higher.IsBirthChart.alongPoint_acrossPath_zero`: the chart at scale `0` is
  straight.
* `TangleGeneral.Higher.isAlongRoom_acrossSet`: room in families contracted to scale `0`.
* `TangleGeneral.Higher.squeezeAgainMap_acrossAgainStage`: squeezing again after contracting
  across cuts the contracted families down.
* `TangleGeneral.Higher.toSimplex_alongAgainStage_zero`: the contraction starts where the squeeze
  ends, so `TangleGeneral.Higher.SimplexData.Stage.IsReached.alongAgain`: **it is reached.**
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle CobordismGeneral
open CobordismGeneral.Generation
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open scoped Topology ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- **The chart at scale `0` across the axis is straight** over the points of the axis it holds. -/
theorem IsBirthChart.alongPoint_acrossPath_zero {M : Set (Total 0 (k + (n + 1)) l)}
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
    {x : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ} (hx : (Pi.single p (x p), w) ∈ dom) :
    alongPoint p (fun q ↦ acrossPath p φ F 0 q) (fun q ↦ acrossHeight p F 0 q) 0 1 (x, w) =
      acrossPath p φ F 0 (x, w) := by
  have hd : DifferentiableAt ℝ (fun y ↦ acrossPath p φ F 0 (y, w)) (Pi.single p (x p)) :=
    h.differentiableAt_acrossPath ⟨by simpa using hx, by simpa using hx⟩
  have hD : fderiv ℝ (fun y ↦ horizontal k n (acrossPath p φ F 0 (y, w))) (Pi.single p (x p)) =
      fderiv ℝ (fun y ↦ horizontal k n (φ (y, w))) (Pi.single p (x p)) := by
    refine ((horizontal k n).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv.trans (Eq.trans ?_
      ((horizontal k n).hasFDerivAt.comp _
        ((h.contDiffAt_slice hx).differentiableAt (by simp)).hasFDerivAt).fderiv.symm)
    rw [h.fderiv_acrossPath_single hx]
  have hH : fderiv ℝ (fderiv ℝ fun y ↦ acrossHeight p F 0 (y, w)) (Pi.single p (x p)) =
      fderiv ℝ (fderiv ℝ fun y ↦ F (y, w)) (Pi.single p (x p)) := by
    ext u v
    exact hessian_acrossHeight h.contDiff_height h.isAxisFunction _ _ _ u v
  have hF : acrossHeight p F 0 (Pi.single p (x p), w) = F (Pi.single p (x p), w) :=
    congrFun (axisRestriction_acrossHeight h.contDiff_height 0 w) (x p)
  rw [h.acrossPath_zero (x, w)]
  simp only [alongPoint, axisChord_one, axisCurve, h.acrossPath_single hx, one_smul, sub_zero,
    zero_add, axisForm, axisQuadratic, hD, hH, hF]

/-- **Room in families contracted to scale `0`**: in boxes whose span of the axis lies in their
fold, about centres in that span. -/
theorem isAlongRoom_acrossSet {K₀ K K' : Fin (k + (n + 1)) → ℕ}
    {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K₀ l} {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    {J₀ : ∀ i, IntSimplex (K i) l} {J : ∀ i, IntSimplex (K' i) l}
    {ζ T : (Fin (l + 1) → ℝ) → ℝ} (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
    (hT : ∀ s : ExtSimplex l, T s.1 = 0)
    (hν : ν.M = acrossSet p σ.M T J₀ ∩ Prod.snd ⁻¹' boxFamily ν.I)
    (hν₀ : boxFamily ν.I ⊆ boxFamily J₀) (hbox : boxFamily J ⊆ boxFamily ν.I)
    (hspan : ∀ s, ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      X ∈ foldSet ν s)
    (hζ : ∀ s : ExtSimplex l,
      ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s)) :
    IsAlongRoom p ν J ζ where
  box := hbox
  centre := hζ
  exists_chart s := by
    obtain ⟨D, ψ, G, sg, g⟩ := hc s
    let V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin 1 → ℝ)) :=
      (fun z ↦ euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), z.1)) ⁻¹'
        {v | (fun j ↦ v (Sum.inr j), s) ∈ boxFamily ν.I}
    have hV : IsOpen V := (isOpen_setOf_mem_boxFamily 0 ν.I s).preimage
      ((euclid 0 (k + (n + 1))).continuous.comp (continuous_const.prodMk continuous_fst))
    have g₀ := g.acrossMember (J := J₀) (T := T) hn
    rw [hT s] at g₀
    have g₁ : IsBirthChart (l := 0) p (memberOverPoint ν.M s) _ _ _ sg :=
      { g₀.inter_open hV with
        mem_iff := fun y o ↦ Iff.trans (by rw [hν]; rfl) ((g₀.inter_open hV).mem_iff y o) }
    refine ⟨_, _, _, _, g₁, fun X hX ↦ (mem_foldSet_iff hn g₁).1 (hspan s X hX),
      fun x hx ↦ (g.alongPoint_acrossPath_zero (by simpa using hx.1.1.1)).symm, fun x hx hb ↦ ?_⟩
    have hD : ((Pi.single p (x p) : Fin (n + 1) → ℝ), pointParam) ∈ D := by simpa using hx.1.1.1
    rw [g.alongPoint_acrossPath_zero hD] at hb
    exact ⟨⟨⟨by simpa using hD, by simpa using hD⟩, hν₀ hb⟩, hb⟩

section Room

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex} (hZ : IsBirthSubpart π p Q B Z)
  (S : SimplexData (Z : SSet)) (hn : 1 ≤ n) (last : S.Stage)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L),
    HasAcrossCuts p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))
      (acrossScale w) (acrossAgainIntervals hZ S hn last hform z))
  (hmiss : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L),
    MissesVertical p ((squeezeAgainMap S last).app L z : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
      (acrossScale w) (acrossAgainIntervals hZ S hn last hform z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L),
    acrossImage (squeezeAgainMap S last) hn (acrossAgainIntervals hZ S hn last hform)
      (isAcrossRoom_acrossAgainIntervals hZ S hn last hform) hcut hmiss w z ∈
        Z.obj L)

/-- **Squeezing again after contracting across** cuts the contracted families down. -/
theorem squeezeAgainMap_acrossAgainStage {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    ((squeezeAgainMap S (acrossAgainStage hZ S hn last hform hcut hmiss hmem)).app L z :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) =
      innerCut (acrossImage (squeezeAgainMap S last) hn (acrossAgainIntervals hZ S hn last hform)
        (isAcrossRoom_acrossAgainIntervals hZ S hn last hform) hcut hmiss (fun _ ↦ 1) z :
          LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
            (fun i ↦ (d.unop i).len) L.unop.len) fun _ ↦ 1 := by
  rw [← S.toSimplex_choose z, squeezeAgainMap, trimmedInnerMap_app, acrossAgainStage,
    toSimplex_acrossStage S (squeezeAgainMap S last) hn _
      (acrossAgainIntervals_map hZ S hn last hform)
      (isAcrossRoom_acrossAgainIntervals hZ S hn last hform) hcut hmiss hmem, S.toSimplex_choose]

end Room

section Stage

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex}
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hZ : IsBirthSubpart π p Q B Z) (S : SimplexData (Z : SSet))
  (α : TwistAction k (n + 1) (Mark k n)) (hn : 1 ≤ n) (last : S.Stage)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((S.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))
  (ζ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hζ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (ζ z))
  (hζn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    ζ ((Z : SSet).map f z) s.1 = ζ z (ExtSimplex.pushforward f.unop.toOrderHom s.1))
  (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsAlongRoom p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))
      (acrossAgainIntervals hZ S hn last hform z) (ζ z))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    AlongCuts p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap S last).app L z))
      (acrossAgainIntervals hZ S hn last hform z) (ζ z) (alongScale w))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    alongImage (squeezeAgainMap S last) α hn (acrossAgainIntervals hZ S hn last hform) ζ hζ hroom
      hcut w z ∈ Z.obj L)

/-- **The contraction along the axis after squeezing again.** -/
def alongAgainStage : S.Stage :=
  alongStage S (squeezeAgainMap S last) α hn (acrossAgainIntervals hZ S hn last hform)
    (acrossAgainIntervals_map hZ S hn last hform) ζ hζ hζn hroom hcut hmem

/-- **It starts where the squeeze again ends.** -/
theorem toSimplex_alongAgainStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((alongAgainStage hZ S α hn last hform ζ hζ hζn hroom hcut hmem).deform
        (fun _ ↦ 0) D) =
      S.toSimplex ((squeezeAgainStage hB hZ S hn last hform).deform (fun _ ↦ 1) D) := by
  let C := (nonempty_foldStar_squeezeAgainMap hZ S hn last hform (S.toSimplex D)).some
  exact Subtype.ext ((toSimplex_alongStage_zero S (squeezeAgainMap S last) α hn _
      (acrossAgainIntervals_map hZ S hn last hform) ζ hζ hζn hroom hcut hmem D
      (τ := squeezeFold ((squeezeAgainMap S last).app L (S.toSimplex D) : LabelledSimplex (r := 0)
          (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
        C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1)
      rfl rfl fun _ _ _ ↦ rfl).trans
    (toSimplex_squeezeAgainStage hB hZ S hn last hform _ D C).symm)

include hB in
/-- **Contracting along the axis after squeezing again keeps reached deformations.** -/
theorem SimplexData.Stage.IsReached.alongAgain {f₀ : S.Stage}
    (hlast : SimplexData.Stage.IsReached f₀ last) :
    SimplexData.Stage.IsReached f₀
      (alongAgainStage hZ S α hn last hform ζ hζ hζn hroom hcut hmem) :=
  (SimplexData.Stage.IsReached.squeezeAgain hB hZ hn hlast hform).step fun _ D ↦
    (toSimplex_alongAgainStage_zero hB hZ S α hn last hform ζ hζ hζn hroom hcut hmem D).symm

end Stage

end TangleGeneral.Higher
