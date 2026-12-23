/-
Tests for lambda lengths of arcs that may cross themselves.
-/
import Canon.Lemmas.Links2.Teichmuller.ArcLifts
import Canon.Lemmas.Skein.RogerYang.Classical.ArcFamily
import Canon.Lemmas.Skein.RogerYang.Classical.ArcMagnitude
import Canon.Lemmas.Skein.RogerYang.Classical.PointModels
import Canon.Published2.RogerYang.FramedArc
import Canon.Published2.RogerYang.LambdaLength
import Canon.Teichmuller.LambdaLength

/-!
# Tests for lambda lengths

Every framed arc of a punctured surface, with crossings or without, has exactly one lambda length at
every point of decorated Teichmüller space.  For a simple arc it is `exp (δ / 2)`, with `δ` the
signed length between the horocycles, and `0` if the arc can be shrunk into a puncture.  It depends
on the horocycles as it should.
-/

namespace Published2.RogerYang.LambdaLengthSanity

open Filter Set Teichmuller Topology UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- An arc has at most one lambda length. -/
theorem hasLambdaLength_unique (hS : Surface.IsPuncturedSurface ι g n) {x : DecoratedSpace ι}
    {k : ℝ → Sbar} {r r' : ℝ} (h : HasLambdaLength x k r) (h' : HasLambdaLength x k r') :
    r = r' := by
  obtain ⟨p, hp, l, q₀, q₁, g₀, g₁, hx, hl, hk, hg₀, hg₁, hl₀, hl₁, rfl⟩ := h
  obtain ⟨p', hp', l', q₀', q₁', g₀', g₁', hx', hl', hk', hg₀', hg₁', hl₀', hl₁', rfl⟩ := h'
  exact ArcLifts.abs_det_eq_of_lifts hS (hx.trans hx'.symm) hl hl'
    (fun t ht => hS.2.1.injective ((hk t ht).trans (hk' t ht).symm)) hg₀ hg₁ hg₀' hg₁' hl₀ hl₁
    hl₀' hl₁' fun q => (x.horocycleLength q : ℝ)

/-- A simple arc of signed length `δ` has the lambda length `exp (δ / 2)`. -/
theorem exists_hasLambdaLength_exp (hι : Function.Injective ι) {x : DecoratedSpace ι} {A : Set S}
    {δ : ℝ} (h : DecoratedSpace.HasSignedLength x A δ) :
    ∃ k : ℝ → Sbar, InjOn k (Ioo 0 1) ∧ k '' Ioo 0 1 = ι '' A ∧
      HasLambdaLength x k (Real.exp (δ / 2)) := by
  obtain ⟨p, hp, l, q₀, q₁, g₀, g₁, hx, hl, hinj, hA, hg₀, hg₁, hl₀, hl₁, hδ⟩ :=
    ArcLifts.exists_lift_of_hasSignedLength h
  exact ⟨fun t => ι (p (l t)), hι.comp_injOn hinj, by rw [← hA, image_image],
    p, hp, l, q₀, q₁, g₀, g₁, hx, hl, fun _ _ => rfl, hg₀, hg₁, hl₀, hl₁, hδ.symm⟩

/-- Link with the functions of the library.  The lambda length of a simple arc is its Penner
coordinate, and `Teichmuller.DecoratedSpace.lambdaLength` of Kashaev without the factor `√2`. -/
theorem exists_hasLambdaLength_pennerCoordinate (hS : Surface.IsPuncturedSurface ι g n)
    {x : DecoratedSpace ι} {A : Set S} {δ : ℝ} (h : x.HasSignedLength A δ) :
    ∃ k : ℝ → Sbar, InjOn k (Ioo 0 1) ∧ k '' Ioo 0 1 = ι '' A ∧
      HasLambdaLength x k (x.pennerCoordinate A) ∧ HasLambdaLength x k (x.lambdaLength A / √2) := by
  obtain ⟨k, hk, hA, hr⟩ := exists_hasLambdaLength_exp hS.2.1.injective h
  refine ⟨k, hk, hA, ?_, ?_⟩
  · rwa [DecoratedSpace.pennerCoordinate, h.signedLength_eq hS]
  · rwa [DecoratedSpace.lambdaLength, h.signedLength_eq hS, mul_div_cancel_left₀ _ (by simp)]

/-- The lambda length of an arc from the puncture `q₀` to the puncture `q₁` is inversely
proportional to the square root of the product of the lengths of the horocycles at `q₀` and `q₁`. -/
theorem hasLambdaLength_change [T2Space Sbar] {x x' : DecoratedSpace ι} {k : ℝ → Sbar} {r : ℝ}
    (h : HasLambdaLength x k r) {q₀ q₁ : Puncture ι} (h₀ : Tendsto k (𝓝[>] 0) (𝓝 q₀.1))
    (h₁ : Tendsto k (𝓝[<] 1) (𝓝 q₁.1)) (hx : x'.forget = x.forget) :
    HasLambdaLength x' k (r * (√(x.horocycleLength q₀) * √(x.horocycleLength q₁)) /
      (√(x'.horocycleLength q₀) * √(x'.horocycleLength q₁))) := by
  obtain ⟨p, hp, l, q, q', g, g', hx₀, hl, hk, hg, hg', hl₀, hl₁, rfl⟩ := h
  obtain rfl : q = q₀ := by
    refine Subtype.ext (tendsto_nhds_unique ((hg.1.comp hl₀).congr' ?_) h₀)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simp [hk t ht]
  obtain rfl : q' = q₁ := by
    refine Subtype.ext (tendsto_nhds_unique ((hg'.1.comp hl₁).congr' ?_) h₁)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    simp [hk t ht]
  refine ⟨p, hp, l, q, q', g, g', hx₀.trans hx.symm, hl, hk, hg, hg', hl₀, hl₁, ?_⟩
  have hpos : ∀ (y : DecoratedSpace ι) q, 0 < √(y.horocycleLength q : ℝ) := fun y q =>
    Real.sqrt_pos.2 (y.horocycleLength q).2
  have h1 := hpos x q
  have h2 := hpos x q'
  have h3 := hpos x' q
  have h4 := hpos x' q'
  rw [ArcLifts.det_cuspVector, ArcLifts.det_cuspVector, abs_neg, abs_neg, abs_div, abs_div,
    abs_of_pos (mul_pos h1 h2), abs_of_pos (mul_pos h3 h4), div_mul_cancel₀ _ (mul_pos h1 h2).ne']

open Skein.RogerYang Skein.RogerYang.Classical in
/-- Every framed arc has a lambda length.  If the arc is simple, it is the value of the arc under
the classical limit. -/
theorem exists_hasLambdaLength [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
    [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (o : Manifold.Orientation (𝓡 2) Sbar)
    (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n) (x : DecoratedSpace ι)
    {a : ℝ × ℝ → Sbar × ℝ} (ha : IsFramedArc (range ι)ᶜ a) :
    ∃ r : ℝ, HasLambdaLength x (fun t => (a (t, 0)).1) r ∧
      (InjOn (fun t => (a (t, 0)).1) (Ioo 0 1) → (r : ℂ) = arcValue x fun t => (a (t, 0)).1) := by
  obtain ⟨p, hpA, j, N, D, Ψ, hx, hj, hN, hinj, htr, hτ, hpos, hD, hΨ, hΓ, ⟨E⟩⟩ :=
    exists_pointModels o hS hn x
  obtain ⟨u, hu⟩ := exists_isArcData (E := E) hS.2.1.isEmbedding hS.2.2.1 hΓ ha
  have hc : ContinuousOn (fun t => (a (t, 0)).1) (Icc 0 1) :=
    (continuous_fst.comp_continuousOn (ha.isArcParam 0).contMDiffOn.continuousOn).comp
      (continuous_id.prodMk continuous_const).continuousOn fun t ht => core_mem_bandRect ht
  have hU := hΓ.isUniformization
  obtain ⟨l, q₀, q₁, g₀, g₁, -, -, hl, hk, hg₀, hg₁, hu₀, hu₁, hl₀, hl₁⟩ :=
    hu.exists_cuspCoordinates hU hc
  refine ⟨_, ⟨p, hpA, l, q₀, q₁, g₀, g₁, hx, hl, hk, hg₀, hg₁, hl₀, hl₁, rfl⟩, fun hs => ?_⟩
  have hdet : ∀ (g g' : SL(2, ℝ)) (h h' : ℝ),
      Matrix.det (Matrix.of ![Penner.cuspVector g h, Penner.cuspVector g' h']) =
        vecDet (cuspVec g h) (cuspVec g' h') := fun g g' h h' => by
    rw [ArcLifts.det_cuspVector, vecDet_cuspVec]
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply]
    ring
  rw [← abs_vecDet_eq_arcValue hS hU hx hc (fun t ht => ?_) hs hu, hdet]
  · have hneg : ∀ X Y : ℝ × ℝ, vecDet (-X) Y = -vecDet X Y ∧ vecDet X (-Y) = -vecDet X Y :=
      fun X Y => by constructor <;> simp only [vecDet, Prod.fst_neg, Prod.snd_neg] <;> ring
    rcases hu₀ with e | e <;> rcases hu₁ with e' | e' <;> rw [e, e'] <;>
      simp only [hneg, abs_neg]
  · rw [← not_or, ← (ha.isArcParam 0).mem_iff _ (core_mem_bandRect ht)]
    exact not_not.symm

end Published2.RogerYang.LambdaLengthSanity
