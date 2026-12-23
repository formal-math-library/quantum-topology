/-
A split unknot in weighted colours.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscShrink
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.MeridianWeight

/-!
# Split unknots

A loop of framing number zero that bounds an embedded disc missing everything else multiplies the
value by the dimension of its colour, hence by the weighted sum of the dimensions when the colours
are weighted.

## Main results

* `HandleCalculus.value_withLoops_split`: a split unknot in one colour.
* `HandleCalculus.valueWithLoops_split_weight`: a split unknot in weighted colours.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real Metric
open scoped Manifold ContDiff
open Canon Canon.RibbonValue
open CylinderProfile (point flat)
open Skein.RibbonLevel
open Skein.Encircled (side side_mul_self)

namespace HandleCalculus

universe w v u

/-- A loop with framing number zero on the edge of a disc that misses a link is carried, with the
framing up to deformation, to the flat unit circle run anticlockwise, the link leaving the ball of
radius three. -/
theorem exists_motion_flat_circle (K : SpatialFramedLink) (i : Fin K.numComponents)
    (hf : K.framingNumber i = 0) (M : Link) {d : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hd : ContDiff ℝ ∞ d) (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z))
    (hinj : InjOn d (closedBall 0 1)) (hrim : range (K.curve i) = d '' sphere 0 1)
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ M.image) :
    ∃ (Θ : AmbientIsotopy) (g : CircleReparam),
      (∀ x ∈ M.image, 3 < ‖Θ.toFun 1 x‖) ∧
      (∀ t, Θ.toFun 1 (K.curve i t) =
        (flat (fun _ => π) 0 contDiff_const (by simp)).curve true (g.toFun t)) ∧
      AreFramingsHomotopic
        (fun t => (flat (fun _ => π) 0 contDiff_const (by simp)).curve true (g.toFun t))
        (fun t => fderiv ℝ (Θ.toFun 1) (K.curve i t) (K.framing i t))
        (fun t => (flat (fun _ => π) 0 contDiff_const (by simp)).field true (g.toFun t)) := by
  obtain ⟨ψ, hψd, hψM⟩ := exists_ambientIsotopy_disc_to_circle (G := M) hd himm hinj
    (fun z hz c t h => hmiss z hz (mem_iUnion.2 ⟨c, t, h⟩)) one_pos 3
  have hψM' : ∀ x ∈ M.image, 3 < ‖ψ.toFun 1 x‖ := fun x hx => by
    obtain ⟨c, t, rfl⟩ := mem_iUnion.1 hx
    exact hψM c t
  set K₁ := K.stage ψ 1
  have hrange : range (K₁.curve i) = horizontalUnitCircle := by
    show range (ψ.toFun 1 ∘ K.curve i) = _
    rw [range_comp, hrim, hψd]
    have e : SurgeryExamples.circle 1 0 = HopfPair.horizontalCircle := funext fun t => by
      simp [SurgeryExamples.circle, HopfPair.horizontalCircle]
    rw [e, SurgeryExamples.range_horizontalCircle]
    rfl
  have hnum : K₁.framingNumber i = 0 := (SpatialFramedLink.framingNumber_eq_of_isotopy (F := K)
    (G := K₁) (Equiv.refl _) ψ (fun _ => .id) (fun _ _ => rfl)
    (fun j => (K₁.isFraming j).homotopic_refl) i).trans hf
  obtain ⟨o, g, hflat⟩ := CylinderProfile.exists_flat_of_range K₁ i hrange hnum
  have hn : ∀ t : ℝ, (fun _ : ℝ => π) (t + 1) =
      (fun _ : ℝ => π) t + (bif o then -(0 : ℤ) else 0 : ℤ) * (2 * π) := fun _ => by
    cases o <;> simp
  obtain ⟨hcur, hfr⟩ := hflat (fun _ => π) contDiff_const hn
  cases o
  · refine ⟨ψ.trans halfTurn, g, fun x hx => ?_, fun t => ?_, ?_⟩
    · show 3 < ‖halfTurn.toFun 1 (ψ.toFun 1 x)‖
      rw [halfTurn_apply]
      simpa [EuclideanSpace.norm_eq, Fin.sum_univ_three] using hψM' x hx
    · show halfTurn.toFun 1 (K₁.curve i t) = _
      rw [hcur t, halfTurn_apply]
      ext j
      fin_cases j <;> simp [flat, CylinderProfile.curve, point, side]
    · have hcomp : ∀ t, fderiv ℝ ((ψ.trans halfTurn).toFun 1) (K.curve i t) (K.framing i t) =
          fderiv ℝ (halfTurn.toFun 1) (K₁.curve i t) (K₁.framing i t) := fun t => by
        show fderiv ℝ (halfTurn.toFun 1 ∘ ψ.toFun 1) _ _ = _
        rw [fderiv_comp _ ((halfTurn.smooth_at 1).differentiable (by simp) _)
          ((ψ.smooth_at 1).differentiable (by simp) _)]
        rfl
      have hmap := hfr.map (f := halfTurn.toFun 1) (g := halfTurn.invFun 1) (halfTurn.smooth_at 1)
        (halfTurn.smooth_inv_at 1) (halfTurn.left_inv 1) (K₁.smooth i) (K₁.periodic i)
      have hc : (fun t => halfTurn.toFun 1 (K₁.curve i t)) = fun t =>
          (flat (fun _ => π) 0 contDiff_const (by simp)).curve true (g.toFun t) := funext fun t => by
        rw [hcur t, halfTurn_apply]
        ext j
        fin_cases j <;> simp [flat, CylinderProfile.curve, point, side]
      rw [hc] at hmap
      simp only [hcomp]
      convert hmap using 2 with t
      rw [fderiv_halfTurn]
      ext j
      fin_cases j <;>
        simp [flat, CylinderProfile.field, CylinderProfile.radial, CylinderProfile.normal, side]
  · refine ⟨ψ, g, hψM', hcur, ?_⟩
    have hc : K₁.curve i = fun t =>
        (flat (fun _ => π) 0 contDiff_const (by simp)).curve true (g.toFun t) := funext hcur
    rw [hc] at hfr
    exact hfr

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]

/-- **The split unknot.** A loop of framing number zero that bounds an embedded disc off a graph
lying in a link multiplies the value by the dimension of its colour. -/
theorem value_withLoops_split (R : ClosedGraph C) (M : Link) (hR : R.1.image ⊆ M.image)
    (K : SpatialFramedLink) (hK : K.numComponents = 1) (hf : ∀ i, K.framingNumber i = 0)
    {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : ∀ i, range (K.curve i) = d '' sphere 0 1)
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ M.image) (U : C)
    (hdisj : Disjoint K.toFramedLink.image R.1.image) :
    value k (withLoops R K.toFramedLink (fun _ => U) hdisj) = qdim k U * value k R := by
  have : Subsingleton (Fin K.numComponents) := by rw [hK]; infer_instance
  obtain ⟨Θ, g, hout, hcur, hfr⟩ := exists_motion_flat_circle K ⟨0, by omega⟩ (hf _) M hd himm
    hinj (hrim _) hmiss
  set K₀ : SpatialFramedLink := (flat (fun _ => π) 0 contDiff_const (by simp)).toLink true
  have hfar : ∀ x ∈ (moved R Θ).1.image, 3 < ‖x‖ := by
    rw [image_moved]
    rintro _ ⟨x, hx, rfl⟩
    exact hout x (hR hx)
  have hcyl : ∀ x ∈ bundleCylinder 2, ‖x‖ < 3 := fun x hx => by
    obtain ⟨h01, h2⟩ := hx
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_le.1 h2]
  have hbundle : (moved R Θ).1.IsDiscBundle 2 [] :=
    ⟨one_lt_two, fun c p hp hm => (hfar _ (.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩))).not_gt (hcyl _ hm),
      fun a u hu hm => absurd (hfar _ (.inl (mem_iUnion.2 ⟨a, u, hu, rfl⟩))) (hcyl _ hm).not_gt,
      fun j => j.elim0⟩
  have hcurve₀ : ∀ i t, K₀.curve i t = !₂[cos (2 * π * t), side true * sin (2 * π * t), 0] :=
    fun _ _ => rfl
  have hd₀ : Disjoint K₀.toFramedLink.image (moved R Θ).1.image := by
    refine disjoint_left.2 fun x hx hx' => (hfar x hx').not_gt (hcyl x ?_)
    rw [image_toFramedLink K₀] at hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [hcurve₀]
    refine ⟨?_, by simp⟩
    simp [side]
  have hscalar : rightPartialTrace U ((β_ (Canon.endsObject (_root_.id : C → C) []) U).hom ≫
      (β_ U (Canon.endsObject (_root_.id : C → C) [])).hom) =
        qdim k U • 𝟙 (Canon.endsObject (_root_.id : C → C) []) := by
    show rightPartialTrace U ((β_ (𝟙_ C) U).hom ≫ (β_ U (𝟙_ C)).hom) = qdim k U • 𝟙 (𝟙_ C)
    rw [rightPartialTrace_monodromy k, ← hopfLinkScalar_unit_left (k := k) U,
      hopfLinkScalar_eq_loopScalar_mul, qdim_tensorUnit, mul_one]
  refine (value_eq_of_isIsotopic (k := k) (withLoops_isIsotopic_of_motion K K₀ (finCongr hK) Θ
      (fun i => ⟨g, fun t => by rw [Subsingleton.elim i ⟨0, by omega⟩]; exact hcur t,
        by rw [Subsingleton.elim i ⟨0, by omega⟩]; exact hfr⟩)
      (isCarriedBy_moved R Θ) (fun _ => U) hdisj hd₀)).trans ?_
  rw [value_eq_of_isIsotopic (k := k) (isIsotopic_moved R Θ)]
  exact value_withLoops_bundle hbundle
    (fun a u hu hm => absurd (hfar _ (.inl (mem_iUnion.2 ⟨a, u, hu, rfl⟩))) (hcyl _ hm).not_gt)
    K₀ rfl (fun i => (CylinderProfile.framingNumber_flat true (fun _ => π) 0 contDiff_const (by simp) i).trans
      (by simp)) hcurve₀ U hscalar hd₀

section Weighted

variable [Fintype (SimpleClass C)]

/-- A split unknot in weighted colours multiplies the value by the weighted sum of dimensions. -/
theorem valueWithLoops_split_weight (R : ClosedGraph C) (M : Link) (hR : R.1.image ⊆ M.image)
    (K : SpatialFramedLink) (hK : K.numComponents = 1) (hf : ∀ i, K.framingNumber i = 0)
    {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : ∀ i, range (K.curve i) = d '' sphere 0 1)
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ M.image) (w : SimpleClass C → k)
    (hdisj : Disjoint K.toFramedLink.image R.1.image) :
    valueWithLoops k R K.toFramedLink (fun s : SimpleClass C => s.rep) (fun _ => w) =
      (∑ U : SimpleClass C, w U * qdim k U.rep) * value k R := by
  classical
  have : Subsingleton (Fin K.numComponents) := by rw [hK]; infer_instance
  let i₀ : Fin K.numComponents := ⟨0, by omega⟩
  have : Unique (Fin K.toFramedLink.numComponents) :=
    { default := i₀, uniq := fun i => Subsingleton.elim (α := Fin K.numComponents) i i₀ }
  rw [valueWithLoops_of_disjoint hdisj, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun f => ?_
  rw [Fintype.prod_unique, mul_assoc, ← value_withLoops_split R M hR K hK hf hd himm hinj hrim
    hmiss _ hdisj]
  refine congrArg (fun c => _ * value k (withLoops R K.toFramedLink c hdisj)) ?_
  exact funext fun i => congrArg (fun j => (f j).rep) (Unique.eq_default i)

end Weighted

end HandleCalculus

end
