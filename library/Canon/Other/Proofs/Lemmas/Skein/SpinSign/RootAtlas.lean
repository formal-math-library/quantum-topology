import Canon.Other.Proofs.Skein.FramedLink
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Root atlases and the spin signs of a framed link

A root chart of a framed link is a complex function on an open set that cuts out the link
transversely, with a choice of a square root of its direction; on the link the direction is that
of the derivative along the framing. The choices need not be continuous. A root atlas is a
covering by root charts whose choices name the same two sheets of a double cover branched along
the link: near each common point one choice is carried to the other by a continuous odd map of
the circle, which on the link lifts the linear map between the two derivatives.

Along the link the choices jump at finitely many points, the flips. The parity of their number
is the value, on the framing, of the mod two class that the double cover defines on the
complement; the spin signs of the link are these values for all root atlases.
-/

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The direction of a complex number, as a point of the circle; that of zero is `1`. -/
def direction (z : ℂ) : Circle := Circle.exp z.arg

lemma norm_mul_direction (z : ℂ) : (‖z‖ : ℂ) * direction z = z := by
  rw [direction, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

lemma coe_direction {z : ℂ} (hz : z ≠ 0) : (direction z : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), mul_comm]
  exact norm_mul_direction z

@[simp]
lemma direction_one : direction 1 = 1 := by simp [direction]

@[simp]
lemma direction_coe (u : Circle) : direction (u : ℂ) = u := Circle.exp_arg u

lemma direction_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    direction (z * w) = direction z * direction w := by
  ext
  rw [Circle.coe_mul, coe_direction (mul_ne_zero hz hw), coe_direction hz, coe_direction hw,
    norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

lemma continuousAt_direction {z : ℂ} (hz : z ≠ 0) : ContinuousAt direction z := by
  have h : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) z :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (by simpa using hz)
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 (h.congr ?_)
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact (coe_direction hw).symm

/-- An odd map of the circle lifts the linear map that carries the values of `B` to those of `A`
if it sends the roots of the direction of each value of `B` to roots of the direction of the
corresponding value of `A`. -/
def IsRootLift (A B : E →L[ℝ] ℂ) (Q : C(Circle, Circle)) : Prop :=
  ∀ v, B v ≠ 0 → ∀ b, b ^ 2 = direction (B v) → Q b ^ 2 = direction (A v)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

variable (M) in
/-- A complex function on an open set together with a choice of a point of the circle at each
point. -/
structure RootChart where
  /-- The open set. -/
  domain : Opens M
  /-- The function. -/
  fn : M → ℂ
  /-- The choice. -/
  root : M → Circle

variable (I) in
/-- The derivative of the function of a chart. -/
def RootChart.slope (c : RootChart M) (z : M) : E →L[ℝ] ℂ := differential I 𝓘(ℝ, ℂ) c.fn z

variable [IsManifold I ∞ M]

/-- The function of a chart cuts out the link transversely, and the choices square to its
direction off the link and to that of its derivative along the framing on it. -/
structure IsRootChart (L : FramedLink I M) (c : RootChart M) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℂ) 1 c.fn c.domain
  fn_eq_zero_iff : ∀ z ∈ c.domain, c.fn z = 0 ↔ z ∈ L.image
  surjective : ∀ z ∈ c.domain, z ∈ L.image → Function.Surjective (c.slope I z)
  root_sq : ∀ z ∈ c.domain, z ∉ L.image → c.root z ^ 2 = direction (c.fn z)
  root_sq_framing : ∀ p ∈ L.support, p.proj ∈ c.domain →
    c.root p.proj ^ 2 = direction (c.slope I p.proj p.2)

/-- The choices of two charts name the same sheets near a point. -/
def IsCompatible (L : FramedLink I M) (c c' : RootChart M) (z : M) : Prop :=
  ∃ Q : C(Circle, Circle), (∀ b, Q (-b) = -Q b) ∧
    (z ∈ L.image → IsRootLift (c.slope I z) (c'.slope I z) Q) ∧
    Tendsto (fun y => c.root y * (Q (c'.root y))⁻¹) (𝓝 z) (𝓝 1)

/-- A family of root charts that covers the manifold and agrees on the sheets. -/
structure IsRootAtlas (L : FramedLink I M) (A : Set (RootChart M)) : Prop where
  isRootChart : ∀ c ∈ A, IsRootChart L c
  exists_mem : ∀ z, ∃ c ∈ A, z ∈ c.domain
  isCompatible : ∀ c ∈ A, ∀ c' ∈ A, ∀ z ∈ c.domain, z ∈ c'.domain → IsCompatible L c c' z

/-- The points of the link at which the choices of an atlas jump: elsewhere they are continuous
along the link, and at these points they have no limit along it. -/
structure IsFlipSet (L : FramedLink I M) (A : Set (RootChart M)) (J : Finset M) : Prop where
  subset : (J : Set M) ⊆ L.image
  continuousWithinAt : ∀ c ∈ A, ∀ z ∈ c.domain, z ∈ L.image → z ∉ J →
    ContinuousWithinAt c.root L.image z
  not_tendsto : ∀ c ∈ A, ∀ z ∈ c.domain, z ∈ J →
    ∀ b, ¬Tendsto c.root (𝓝[L.image \ {z}] z) (𝓝 b)

/-- The spin signs of a framed link: the parities of the flips of its root atlases. -/
def spinSigns (L : FramedLink I M) : Set ℤˣ :=
  {s | ∃ A J, IsRootAtlas L A ∧ IsFlipSet L A J ∧ s = (-1) ^ J.card}

lemma isCompatible_self (L : FramedLink I M) (c : RootChart M) (z : M) : IsCompatible L c c z := by
  refine ⟨.id Circle, fun _ => rfl, fun _ _ _ _ hb => hb, ?_⟩
  simp

lemma IsRootChart.congr_support {L L' : FramedLink I M} {c : RootChart M} (h : IsRootChart L c)
    (e : L'.support = L.support) : IsRootChart L' c := by
  have e' : L'.image = L.image := by rw [FramedLink.image, FramedLink.image, e]
  exact ⟨h.contMDiffOn, e' ▸ h.fn_eq_zero_iff, e' ▸ h.surjective, e' ▸ h.root_sq,
    e ▸ h.root_sq_framing⟩

/-- The spin signs depend only on the framed points of the link. -/
theorem spinSigns_congr {L L' : FramedLink I M} (e : L'.support = L.support) :
    spinSigns L' = spinSigns L := by
  have main : ∀ {L L' : FramedLink I M}, L'.support = L.support → spinSigns L ⊆ spinSigns L' := by
    rintro L L' e _ ⟨A, J, hA, hJ, rfl⟩
    have e' : L'.image = L.image := by rw [FramedLink.image, FramedLink.image, e]
    refine ⟨A, J, ⟨fun c hc => (hA.isRootChart c hc).congr_support e, hA.exists_mem,
      fun c hc c' hc' z hz hz' => ?_⟩,
      ⟨e' ▸ hJ.subset, e' ▸ hJ.continuousWithinAt, e' ▸ hJ.not_tendsto⟩, rfl⟩
    obtain ⟨Q, h₁, h₂, h₃⟩ := hA.isCompatible c hc c' hc' z hz hz'
    exact ⟨Q, h₁, e' ▸ h₂, h₃⟩
  exact (main e.symm).antisymm (main e)

/-- The empty link has the spin sign `1` only. -/
@[simp]
theorem spinSigns_empty : spinSigns (FramedLink.emptyLink I M) = {1} := by
  have himg : (FramedLink.emptyLink I M).image = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    exact fun x hx => (FramedLink.mem_image.1 hx).choose.elim0
  refine Set.ext fun s => ⟨?_, ?_⟩
  · rintro ⟨A, J, -, hJ, rfl⟩
    have hJ0 : J = ∅ := by
      rw [← Finset.coe_eq_empty]; exact Set.subset_eq_empty hJ.subset himg
    simp [hJ0]
  · rintro rfl
    let c : RootChart M := ⟨⊤, fun _ => 1, fun _ => 1⟩
    refine ⟨{c}, ∅, ⟨?_, fun z => ⟨c, rfl, trivial⟩, ?_⟩, ⟨by simp, ?_, by simp⟩, by simp⟩
    · rintro _ rfl
      refine ⟨contMDiffOn_const, fun z _ => by simp [c, himg], fun z _ hz => ?_, ?_, ?_⟩
      · simp [himg] at hz
      · intro z _ _
        simp [c]
      · intro p hp
        exact (Set.mem_iUnion.1 hp).choose.elim0
    · rintro _ rfl _ rfl z _ _
      exact isCompatible_self _ _ _
    · rintro _ rfl z _ hz
      simp [himg] at hz

end Canon.Skein
