import Canon.Other.Proofs.Lemmas.Knot.Chain.Closure
import Canon.Other.Proofs.Lemmas.Knot.Chain.Flux
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.OuterSet

/-!
# The pushed flow and the flow, split at a cube

The flow of a graph is a chain off an open cube and the image of a chain in a drawing. Both are
closed up on the boundary of the cube, the pushed one at the ceiling and the other at the floor, so
that the part inside pairs with that outside by zero: the self-linking is the pairing of the two
parts inside plus a pairing off the cube, which only depends on the flow there.

## Main statements

* `Canon.Skein.RibbonLinking.CubeSplit.eventually_selfLinking_eq`.
* `Canon.Skein.RibbonLinking.CubeSplit.eventually_outerPairing_eq`.
-/

noncomputable section

open Set Filter Function CategoryTheory
open scoped Manifold Topology

namespace Canon.ChainLinking

/-- The segments that close a boundary at a height. -/
def closing (h : ℝ) : (V →₀ ℤ) →ₗ[ℤ] Chain := Finsupp.linearCombination ℤ (leg h)

variable {h : ℝ} {x : V →₀ ℤ} {C D : Chain} {f g : V → V}

lemma closeAt_eq (h : ℝ) (C : Chain) : closeAt h C = C - closing h (boundary C) := rfl

lemma exists_mem_closing {p : V} (hp : p ∈ points (closing h x)) :
    ∃ q ∈ x.support, p ∈ points (leg h q) := by
  classical
  obtain ⟨γ, hγ, t, rfl⟩ := mem_points.1 hp
  rw [closing, Finsupp.linearCombination_apply] at hγ
  obtain ⟨q, hq, hqγ⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hγ)
  exact ⟨q, hq, mem_points.2 ⟨γ, Finsupp.support_smul hqγ, t, rfl⟩⟩

lemma isSmooth_closing (h : ℝ) (x : V →₀ ℤ) : IsSmooth (closing h x) := fun γ hγ => by
  classical
  rw [closing, Finsupp.linearCombination_apply] at hγ
  obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hγ)
  exact isSmooth_leg h q γ (Finsupp.support_smul hq)

/-- Maps that agree on the points of a chain move it alike. -/
lemma mapChain_congr (h : EqOn f g (points C)) : mapChain f C = mapChain g C := by
  rw [eq_family C, mapChain_family, mapChain_family]
  congr 1
  funext γ t
  exact h (mem_points.2 ⟨_, γ.2, t, rfl⟩)

/-- Fields that agree on the points of a chain have one integral. -/
lemma flux_congr {F G : V → V →L[ℝ] ℝ} (h : EqOn F G (points C)) : flux F C = flux G C := by
  rw [flux_eq_sum, flux_eq_sum]
  refine Finset.sum_congr rfl fun γ hγ => congrArg _ (intervalIntegral.integral_congr fun s _ => ?_)
  simp only [h (mem_points.2 ⟨γ, hγ, s, rfl⟩)]

end Canon.ChainLinking

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle

universe u v

variable {W : Type u} [Category.{v} W] [MonoidalCategory W] [RightRigidCategory W]
  {φ : V → V} {K : RibbonPicture W (CouponColour W) (𝓡 3) V}
  {P P' : SpacePicture W (CouponColour W)}
  {T S : ClosedEmbeddedRibbonGraph W (CouponColour W) (𝓡 3) V}

/-- The flow of a graph that agrees with a drawing in a cube, as a chain `outer` off the open cube
and the image of a chain `inner` in the drawing. -/
structure CubeSplit (φ : V → V) (deg : W → ℤ) (K : RibbonPicture W (CouponColour W) (𝓡 3) V)
    (P : SpacePicture W (CouponColour W))
    (T : ClosedEmbeddedRibbonGraph W (CouponColour W) (𝓡 3) V) where
  /-- The part off the cube. -/
  outer : Chain
  /-- The part in the drawing, in the coordinates of the cube. -/
  inner : Chain
  smooth_outer : IsSmooth outer
  smooth_inner : IsSmooth inner
  outer_subset : points outer ⊆ outerSet φ T.1
  inner_subset : points inner ⊆ P.points
  image_inner_subset : φ '' points inner ⊆ flowSet T.1
  sameFlux : SameFlux (flowSet T.1) ((ownPlacement T.1).flowChain deg)
    (outer + mapChain φ inner)
  isDrawing : ∃ (s t : List (TangleEnd W)) (d : SlicedTangle W (CouponColour W) s t), IsDrawing P d
  agrees : GraphAgreesWith φ K P T

namespace CubeSplit

variable {deg : W → ℤ} (X : CubeSplit φ deg K P T)

/-- The pushed part off the cube, closed at the ceiling. -/
def pushedOuter (Ψ : ℝ → V → V) (ε : ℝ) : Chain :=
  mapChain (Ψ ε) X.outer + mapChain φ (closing 1 (boundary (mapChain (lift ε) X.inner)))

/-- The part off the cube, closed at the floor. -/
def closedOuter : Chain := X.outer + mapChain φ (closing (-1) (boundary X.inner))

/-- The pairing off the cube. -/
def outerPairing (Ψ : ℝ → V → V) (ε : ℝ) : ℝ := pairing (X.pushedOuter Ψ ε) X.closedOuter

/-- A point at the ceiling or straight over a lifted point of the drawing. -/
def IsUpper (P : SpacePicture W (CouponColour W)) (ε : ℝ) (z : V) : Prop :=
  z 2 = 1 ∨ ∃ p ∈ P.points, p 0 = z 0 ∧ p 1 = z 1 ∧ p 2 + ε ≤ z 2

/-- A point at the floor or straight under a point of the drawing. -/
def IsLower (P : SpacePicture W (CouponColour W)) (z : V) : Prop :=
  z 2 = -1 ∨ ∃ q ∈ P.points, q 0 = z 0 ∧ q 1 = z 1 ∧ z 2 ≤ q 2

include X in
lemma not_upper_and_lower {ε : ℝ} (hε : 0 < ε) {z : V} (hu : IsUpper P ε z) (hl : IsLower P z)
    (hz : z 2 = 1 ∨ z 2 = -1 ∨ |z 1| = 1) : False := by
  obtain ⟨s, t, d, hd⟩ := X.isDrawing
  have hb : ∀ p ∈ P.points, -1 < p 2 ∧ p 2 < 1 := fun p hp => abs_lt.1 (hd.1 p hp).2.2
  rcases hu with hu | ⟨p, hp, p0, p1, p2⟩ <;> rcases hl with hl | ⟨q, hq, q0, q1, q2⟩
  · linarith
  · linarith [(hb q hq).2]
  · linarith [(hb p hp).1]
  · rcases hz with h | h | h
    · linarith [(hb q hq).2]
    · linarith [(hb p hp).1]
    · have e := eq_of_level hd hp hq (p1 ▸ h) (p0.trans q0.symm) (p1.trans q1.symm)
      subst e
      linarith

include X in
lemma inner_bound {p : V} (hp : p ∈ points X.inner) : |p 0| < 1 ∧ |p 1| ≤ 1 ∧ |p 2| < 1 := by
  obtain ⟨s, t, d, hd⟩ := X.isDrawing
  exact hd.1 p (X.inner_subset hp)

variable (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
include hφ

lemma boundary_sum (hbal : IsBalanced T.1 deg) :
    boundary X.outer + Finsupp.mapDomain φ (boundary X.inner) = 0 := by
  have hs := FrameParity.contDiff_of_isPositiveEmbedding hφ
  rw [← boundary_mapChain, ← map_add, ← X.sameFlux.boundary_eq ?_
    (X.smooth_outer.add (X.smooth_inner.mapChain (hs.of_le (by simp))))]
  · exact Placement.boundary_flowChain T.2 ownPlacement_isEmbedded ownPlacement_isAttached deg hbal
  · exact isSmooth_flowChain T.1 deg

/-- The boundary of the part inside is on the top and the bottom. -/
lemma level_of_mem_boundary (hbal : IsBalanced T.1 deg) {p : V}
    (hp : p ∈ (boundary X.inner).support) : p ∈ points X.inner ∧ |p 1| = 1 := by
  refine ⟨boundary_support_subset hp, ?_⟩
  obtain ⟨s, t, d, hd⟩ := X.isDrawing
  have hφp : φ p ∈ (boundary X.outer).support := by
    rw [eq_neg_of_add_eq_zero_left (X.boundary_sum hφ hbal), Finsupp.support_neg,
      Finsupp.mapDomain_support_of_injective hφ.1.injective]
    exact Finset.mem_image_of_mem φ hp
  have hP := X.inner_subset (boundary_support_subset hp)
  obtain ⟨q, -, hq, e⟩ := level_of_mem_outerSet hd X.agrees hφ.1.injective
    (X.outer_subset (boundary_support_subset hφp)) ⟨p, points_subset_closedBox hd hP, rfl⟩
  rwa [← hφ.1.injective e]

/-- A segment closing at the floor lies on the boundary of the cube, at most as high as the
drawing. -/
lemma floor_cases (hbal : IsBalanced T.1 deg) {p z : V} (hp : p ∈ (boundary X.inner).support)
    (hz : z ∈ points (leg (-1) p)) :
    z ∈ closedBox ∧ z ∉ modelBox ∧ IsLower P z ∧ (z 2 = -1 ∨ |z 1| = 1) := by
  obtain ⟨hpI, hlev⟩ := X.level_of_mem_boundary hφ hbal hp
  obtain ⟨b0, b1, b2⟩ := X.inner_bound hpI
  rw [abs_lt] at b0 b2
  rw [abs_le] at b1
  rcases mem_leg hz with ⟨h2, h01⟩ | ⟨h0, h1, h2⟩
  · refine ⟨fun i => abs_le.2 ?_, fun h => by have := h 2; rw [h2] at this; simp at this,
      .inl h2, .inl h2⟩
    rcases h01 with ⟨e, he⟩ | ⟨he, e⟩ <;> rcases mem_uIcc.1 he with h | h <;> fin_cases i <;>
      constructor <;> simp [h2, e] <;> linarith
  · rw [uIcc_of_le b2.1.le] at h2
    refine ⟨fun i => abs_le.2 ?_, fun h => by have := h 1; rw [h1, hlev] at this; simp at this,
      .inr ⟨p, X.inner_subset hpI, h0.symm, h1.symm, h2.2⟩, .inr (h1 ▸ hlev)⟩
    fin_cases i <;> constructor <;> simp [h0, h1] <;> linarith [h2.1, h2.2]

/-- A segment closing at the ceiling lies on the boundary of the cube, at least as high as the
lifted drawing. -/
lemma ceiling_cases (hbal : IsBalanced T.1 deg) {ε : ℝ} (hε : 0 < ε)
    (hsm : ∀ p ∈ points X.inner, p 2 + ε < 1) {p' z : V}
    (hp' : p' ∈ (boundary (mapChain (lift ε) X.inner)).support) (hz : z ∈ points (leg 1 p')) :
    z ∈ closedBox ∧ z ∉ modelBox ∧ IsUpper P ε z ∧ (z 2 = 1 ∨ |z 1| = 1) := by
  classical
  rw [boundary_mapChain] at hp'
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp')
  obtain ⟨hpI, hlev⟩ := X.level_of_mem_boundary hφ hbal hp
  obtain ⟨b0, b1, b2⟩ := X.inner_bound hpI
  have b3 := hsm p hpI
  rw [abs_lt] at b0 b2
  rw [abs_le] at b1
  rcases mem_leg hz with ⟨h2, h01⟩ | ⟨h0, h1, h2⟩
  · refine ⟨fun i => abs_le.2 ?_, fun h => by have := h 2; rw [h2] at this; simp at this,
      .inl h2, .inl h2⟩
    simp only [lift_apply_zero, lift_apply_one] at h01
    rcases h01 with ⟨e, he⟩ | ⟨he, e⟩ <;> rcases mem_uIcc.1 he with h | h <;> fin_cases i <;>
      constructor <;> simp [h2, e] <;> linarith
  · simp only [lift_apply_zero, lift_apply_one, lift_apply_two] at h0 h1 h2
    rw [uIcc_of_ge b3.le] at h2
    refine ⟨fun i => abs_le.2 ?_, fun h => by have := h 1; rw [h1, hlev] at this; simp at this,
      .inr ⟨p, X.inner_subset hpI, h0.symm, h1.symm, h2.1⟩, .inr (h1 ▸ hlev)⟩
    fin_cases i <;> constructor <;> simp [h0, h1] <;> linarith [h2.1, h2.2]

/-- The part in the drawing, lifted and closed at the ceiling. -/
lemma inner_ceiling_cases (hbal : IsBalanced T.1 deg) {ε : ℝ} (hε : 0 < ε)
    (hsm : ∀ p ∈ points X.inner, p 2 + ε < 1) {z : V}
    (hz : z ∈ points (closeAt 1 (mapChain (lift ε) X.inner))) :
    z ∈ closedBox ∧ IsUpper P ε z ∧
      ((z 2 = 1 ∨ |z 1| = 1) ∨ ∃ p ∈ points X.inner, lift ε p = z) := by
  rcases mem_closeAt hz with h | ⟨p', hp', h⟩
  · obtain ⟨p, hp, rfl⟩ := points_mapChain_subset h
    obtain ⟨b0, b1, b2⟩ := X.inner_bound hp
    have b3 := hsm p hp
    rw [abs_lt] at b0 b2
    rw [abs_le] at b1
    refine ⟨fun i => abs_le.2 ?_, .inr ⟨p, X.inner_subset hp, by simp, by simp, by simp⟩,
      .inr ⟨p, hp, rfl⟩⟩
    fin_cases i <;> constructor <;> simp <;> linarith
  · obtain ⟨h1, -, h2, h3⟩ := X.ceiling_cases hφ hbal hε hsm hp' h
    exact ⟨h1, h2, .inl h3⟩

/-- The part in the drawing closed at the floor. -/
lemma inner_floor_cases (hbal : IsBalanced T.1 deg) {z : V}
    (hz : z ∈ points (closeAt (-1) X.inner)) :
    z ∈ closedBox ∧ IsLower P z ∧ ((z 2 = -1 ∨ |z 1| = 1) ∨ z ∈ points X.inner) := by
  rcases mem_closeAt hz with h | ⟨p, hp, h⟩
  · obtain ⟨s, t, d, hd⟩ := X.isDrawing
    exact ⟨points_subset_closedBox hd (X.inner_subset h),
      .inr ⟨z, X.inner_subset h, rfl, rfl, le_rfl⟩, .inr h⟩
  · obtain ⟨h1, -, h2, h3⟩ := X.floor_cases hφ hbal hp h
    exact ⟨h1, h2, .inl h3⟩

include X in
/-- For small times a pushed point off the open cube that comes into the closed one is a lifted
point of the top or the bottom. -/
lemma eventually_level_of_push {Ψ : ℝ → V → V} (hΨ : (ownPlacement T.1).IsPushOff Ψ) {δ : ℝ}
    (hδ : 0 < δ) (hbox : ∀ ε, ∀ z ∈ box (1 + δ), Ψ ε (φ z) = φ (lift ε z)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ outerSet φ T.1, ∀ z ∈ closedBox, Ψ ε y = φ z →
      ∃ w ∈ P.points, |w 1| = 1 ∧ y = φ w ∧ lift ε w = z := by
  obtain ⟨s, t, d, hd⟩ := X.isDrawing
  have hinj := hφ.1.injective
  have hcl : IsCompact (outerSet φ T.1) :=
    (isCompact_flowSet T.1).diff (hφ.1.isOpenMap _ isOpen_modelBox)
  set N : Set V := φ '' {w | ∀ j : Fin 3, |w j| < 1 + δ}
  have hN : IsOpen N := by
    refine hφ.1.isOpenMap _ ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous) continuous_const
  have hfar : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ outerSet φ T.1 \ N, Ψ ε y ∉ φ '' closedBox := by
    refine (hcl.diff hN).eventually_forall_of_forall_eventually fun y hy => ?_
    refine hΨ.contDiff.continuous.continuousAt.eventually_mem
      (((isCompact_box 1).image hφ.1.continuous).isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨z, hz, e⟩
    refine hy.2 ⟨z, fun j => (hz j).trans_lt (by linarith), ?_⟩
    exact e.trans (hΨ.zero y)
  set near : Set V := {w ∈ box (1 + δ) | φ w ∈ outerSet φ T.1 ∧ |w 0| ≤ 1 ∧ |w 1| ≤ 1 ∧ 1 ≤ |w 2|}
  have hnear : IsCompact near := by
    refine (isCompact_box (1 + δ)).of_isClosed_subset ?_ fun w hw => hw.1
    have hc : ∀ j : Fin 3, Continuous fun w : V => |w j| := fun j =>
      continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    exact (isCompact_box _).isClosed.inter ((hcl.isClosed.preimage hφ.1.continuous).inter
      ((isClosed_le (hc 0) continuous_const).inter ((isClosed_le (hc 1) continuous_const).inter
        (isClosed_le continuous_const (hc 2)))))
  obtain ⟨m, hm, hm'⟩ := hnear.exists_forall_le' (a := (1 : ℝ)) (f := fun w : V => |w 2|)
    (by fun_prop) fun w hw => by
      refine hw.2.2.2.2.lt_of_ne fun e => ?_
      obtain ⟨q, hq, -, hqw⟩ := level_of_mem_outerSet hd X.agrees hinj hw.2.1
        ⟨w, fun j => by fin_cases j; exacts [hw.2.2.1, hw.2.2.2.1, e.ge], rfl⟩
      have := (hd.1 q hq).2.2
      rw [hinj hqw, ← e] at this
      exact lt_irrefl _ this
  filter_upwards [hfar.filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (sub_pos.2 hm)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ε hε hεm hpos y hy z hz e
  have hyN : y ∈ N := by
    by_contra h
    exact hε y ⟨hy, h⟩ ⟨z, hz, e.symm⟩
  obtain ⟨w, hw, rfl⟩ := hyN
  rw [hbox ε w fun j => (hw j).le] at e
  have hwz : lift ε w = z := hinj e
  have h0 : |w 0| ≤ 1 := by have := hz 0; rw [← hwz, lift_apply_zero] at this; exact this
  have h1 : |w 1| ≤ 1 := by have := hz 1; rw [← hwz, lift_apply_one] at this; exact this
  have h2 : |w 2| ≤ 1 + ε := by
    have := hz 2
    rw [← hwz, lift_apply_two] at this
    rw [abs_le] at this ⊢
    constructor <;> linarith [show (0 : ℝ) < ε from hpos]
  have hwC : w ∈ closedBox := by
    by_contra hout
    have : 1 ≤ |w 2| := le_of_not_ge fun h =>
      hout fun j => by fin_cases j; exacts [h0, h1, h]
    linarith [hm' w ⟨fun j => (hw j).le, hy, h0, h1, this⟩]
  obtain ⟨q, hq, hlev, hqw⟩ := level_of_mem_outerSet hd X.agrees hinj hy ⟨w, hwC, rfl⟩
  exact ⟨q, hq, hlev, hqw.symm, hinj hqw ▸ hwz⟩

variable {Ψ : ℝ → V → V} (hΨ : (ownPlacement T.1).IsPushOff Ψ) {δ : ℝ} (hδ : 0 < δ)
  (hbox : ∀ ε, ∀ z ∈ box (1 + δ), Ψ ε (φ z) = φ (lift ε z))
include hΨ hδ hbox

/-- What holds for all small times. -/
lemma eventually_apart :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (∀ p ∈ points X.inner, p 2 + ε < 1) ∧
      Disjoint (Ψ ε '' flowSet T.1) (flowSet T.1) ∧
      (∀ y ∈ outerSet φ T.1, ∀ z ∈ closedBox, Ψ ε y = φ z →
        ∃ w ∈ P.points, |w 1| = 1 ∧ y = φ w ∧ lift ε w = z) := by
  have hsm : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ points X.inner, p 2 + ε < 1 :=
    X.smooth_inner.isCompact_points.eventually_forall_of_forall_eventually fun p hp => by
      have hc : Continuous fun z : ℝ × V => z.2 2 + z.1 := by fun_prop
      exact (hc.continuousAt (x := ((0 : ℝ), p))).eventually_lt_const
        (by simpa using (abs_lt.1 (X.inner_bound hp).2.2).2)
  filter_upwards [self_mem_nhdsWithin, hsm.filter_mono nhdsWithin_le_nhds,
    eventually_disjoint_push T.2 hΨ, X.eventually_level_of_push hφ hΨ hδ hbox] with ε h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The self-linking is the pairing inside plus that off the cube. -/
theorem eventually_selfLinking_eq (hbal : IsBalanced T.1 deg) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), selfLinking deg T.1 =
      crossPairing ε X.inner X.inner + X.outerPairing Ψ ε := by
  have hφ1 : ContDiff ℝ 1 φ := (FrameParity.contDiff_of_isPositiveEmbedding hφ).of_le (by simp)
  have hinj := hφ.1.injective
  obtain ⟨s, t, d, hd⟩ := X.isDrawing
  filter_upwards [selfLinking_spec deg T.2 hbal hΨ, X.eventually_apart hφ hΨ hδ hbox]
    with ε hsl ⟨hε, hsm, hdis, hpush⟩
  rw [← hsl, Placement.pushedPairing]
  set A := (ownPlacement T.1).flowChain deg
  set B := X.inner
  set O := X.outer
  have hΨ1 : ContDiff ℝ 1 (Ψ ε) := hΨ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hAs : IsSmooth A := isSmooth_flowChain T.1 deg
  have hsum : IsSmooth (O + mapChain φ B) :=
    X.smooth_outer.add (X.smooth_inner.mapChain hφ1)
  have hsub : points (O + mapChain φ B) ⊆ flowSet T.1 :=
    points_add_subset.trans (union_subset (X.outer_subset.trans sdiff_subset)
      (points_mapChain_subset.trans X.image_inner_subset))
  have hA : points A ⊆ flowSet T.1 := points_flowChain_subset T.1 deg
  rw [(X.sameFlux.mapChain hΨ1 hAs hsum).pairing_eq (hAs.mapChain hΨ1) (hsum.mapChain hΨ1) hAs
      (points_mapChain_subset.trans (image_mono hA))
      (points_mapChain_subset.trans (image_mono hsub)) (hdis.mono_right hA),
    X.sameFlux.pairing_eq_right hAs hsum (hsum.mapChain hΨ1) hA hsub
      (hdis.symm.mono_right (points_mapChain_subset.trans (image_mono hsub)))]
  have hmove : mapChain (Ψ ε) (mapChain φ B) = mapChain φ (mapChain (lift ε) B) := by
    rw [mapChain_mapChain, mapChain_mapChain]
    exact mapChain_congr fun p hp => hbox ε p
      (box_mono (by linarith) (points_subset_closedBox hd (X.inner_subset hp)))
  set U := closeAt 1 (mapChain (lift ε) B) with hU
  set L := closeAt (-1) B with hL
  have e1 : mapChain (Ψ ε) (O + mapChain φ B) = mapChain φ U + X.pushedOuter Ψ ε := by
    rw [map_add, hmove, hU, closeAt_eq, map_sub, pushedOuter]
    abel
  have e2 : O + mapChain φ B = mapChain φ L + X.closedOuter := by
    rw [hL, closeAt_eq, map_sub, closedOuter]
    abel
  have hUs : IsSmooth U := (X.smooth_inner.mapChain (contDiff_lift ε)).closeAt 1
  have hLs : IsSmooth L := X.smooth_inner.closeAt (-1)
  have hUo : IsSmooth (X.pushedOuter Ψ ε) :=
    (X.smooth_outer.mapChain hΨ1).add ((isSmooth_closing _ _).mapChain hφ1)
  have hLo : IsSmooth X.closedOuter :=
    X.smooth_outer.add ((isSmooth_closing _ _).mapChain hφ1)
  have h0 : boundary (O + mapChain φ B) = 0 := by
    rw [map_add, boundary_mapChain]
    exact X.boundary_sum hφ hbal
  have hUo0 : boundary (X.pushedOuter Ψ ε) = 0 := by
    have := congrArg boundary e1
    rw [boundary_mapChain, h0, Finsupp.mapDomain_zero, map_add, boundary_mapChain,
      boundary_closeAt, Finsupp.mapDomain_zero, zero_add] at this
    exact this.symm
  have hLo0 : boundary X.closedOuter = 0 := by
    have := congrArg boundary e2
    rw [h0, map_add, boundary_mapChain, boundary_closeAt, Finsupp.mapDomain_zero, zero_add] at this
    exact this.symm
  have hshrink : ∀ {C D : Chain}, points C ⊆ closedBox →
      (∀ y ∈ points D, y ∉ φ '' modelBox) → (∀ z ∈ points C, φ z ∉ points D) →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ points C, φ (0 + u • (z - 0)) ∉ points D := by
    intro C D hC hD hCD u hu z hz
    rw [zero_add, sub_zero]
    rcases hu.2.eq_or_lt with rfl | hlt
    · rw [one_smul]; exact hCD z hz
    · refine fun hmem => hD _ hmem ⟨_, fun i => ?_, rfl⟩
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hu.1]
      nlinarith [hC hz i, abs_nonneg (z i), hu.1]
  -- what lies in the closed cube
  have hlow : ∀ z ∈ closedBox, φ z ∈ points X.closedOuter →
      IsLower P z ∧ z ∉ modelBox ∧ (z 2 = -1 ∨ |z 1| = 1) := fun z hz h => by
    rcases points_add_subset h with h | h
    · obtain ⟨q, hq, hlev, e⟩ :=
        level_of_mem_outerSet hd X.agrees hinj (X.outer_subset h) ⟨z, hz, rfl⟩
      obtain rfl := hinj e
      exact ⟨.inr ⟨q, hq, rfl, rfl, le_rfl⟩, fun hb => (hb 1).ne hlev, .inr hlev⟩
    · obtain ⟨w, hw, e⟩ := points_mapChain_subset h
      obtain rfl := hinj e
      obtain ⟨p, hp, hw⟩ := exists_mem_closing hw
      obtain ⟨-, h1, h2, h3⟩ := X.floor_cases hφ hbal hp hw
      exact ⟨h2, h1, h3⟩
  have hup : ∀ z ∈ closedBox, φ z ∈ points (X.pushedOuter Ψ ε) →
      IsUpper P ε z ∧ z ∉ modelBox ∧ (z 2 = 1 ∨ |z 1| = 1) := fun z hz h => by
    rcases points_add_subset h with h | h
    · obtain ⟨y, hy, e⟩ := points_mapChain_subset h
      obtain ⟨w, hw, hlev, -, rfl⟩ := hpush y (X.outer_subset hy) z hz e
      exact ⟨.inr ⟨w, hw, by simp, by simp, by simp⟩,
        fun hb => (hb 1).ne (by simpa using hlev), .inr (by simpa using hlev)⟩
    · obtain ⟨w, hw, e⟩ := points_mapChain_subset h
      obtain rfl := hinj e
      obtain ⟨p, hp, hw⟩ := exists_mem_closing hw
      obtain ⟨-, h1, h2, h3⟩ := X.ceiling_cases hφ hbal hε hsm hp hw
      exact ⟨h2, h1, h3⟩
  have z1 : pairing (mapChain φ U) X.closedOuter = 0 :=
    (pairing_eq_zero_of_shrink hUs hLo (boundary_closeAt _ _) hLo0 hφ1 0
      (hshrink (fun z hz => (X.inner_ceiling_cases hφ hbal hε hsm hz).1)
        (fun y hy ⟨z, hz, e⟩ => (hlow z (fun i => (hz i).le) (e ▸ hy)).2.1 hz)
        fun z hz hmem => by
          obtain ⟨hC, hu, -⟩ := X.inner_ceiling_cases hφ hbal hε hsm hz
          obtain ⟨hl, -, hlev⟩ := hlow z hC hmem
          exact X.not_upper_and_lower hε hu hl (.inr hlev))).1
  have z2 : pairing (X.pushedOuter Ψ ε) (mapChain φ L) = 0 :=
    (pairing_eq_zero_of_shrink hLs hUo (boundary_closeAt _ _) hUo0 hφ1 0
      (hshrink (fun z hz => (X.inner_floor_cases hφ hbal hz).1)
        (fun y hy ⟨z, hz, e⟩ => (hup z (fun i => (hz i).le) (e ▸ hy)).2.1 hz)
        fun z hz hmem => by
          obtain ⟨hC, hl, -⟩ := X.inner_floor_cases hφ hbal hz
          obtain ⟨hu, -, hlev⟩ := hup z hC hmem
          exact X.not_upper_and_lower hε hu hl (hlev.imp_right .inr))).2
  have hUL : Disjoint (points U) (points L) := Set.disjoint_left.2 fun z hz hz' => by
    obtain ⟨-, hu, hu'⟩ := X.inner_ceiling_cases hφ hbal hε hsm hz
    obtain ⟨-, hl, hl'⟩ := X.inner_floor_cases hφ hbal hz'
    rcases hu' with h | ⟨p, hp, rfl⟩
    · exact X.not_upper_and_lower hε hu hl (h.imp_right .inr)
    rcases hl' with h | h
    · exact X.not_upper_and_lower hε hu hl (.inr h)
    refine Set.disjoint_left.1 hdis ⟨φ p, X.image_inner_subset ⟨p, hp, rfl⟩, ?_⟩
      (X.image_inner_subset ⟨_, h, rfl⟩)
    exact hbox ε p (box_mono (by linarith) (points_subset_closedBox hd (X.inner_subset hp)))
  have hz : pairing (mapChain φ U) (mapChain φ L) = crossPairing ε B B := by
    rw [crossPairing_apply]
    exact pairing_mapChain_embedding hUs hLs (boundary_closeAt _ _) (boundary_closeAt _ _) hUL
      (FrameParity.contDiff_of_isPositiveEmbedding hφ) hinj (LinkingForm.det_fderiv_pos hφ 0)
  rw [e1]
  conv_lhs => enter [2]; rw [e2]
  simp only [map_add, LinearMap.add_apply, z1, z2, hz, outerPairing]
  ring

/-- For small times the pairing off the cube only depends on the flow off the cube. -/
theorem eventually_outerPairing_eq (Y : CubeSplit φ deg K P' S)
    (hbal : IsBalanced T.1 deg) (hbal' : IsBalanced S.1 deg)
    (hout : SameFlux (outerSet φ T.1) X.outer Y.outer)
    (hset : outerSet φ T.1 = outerSet φ S.1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), X.outerPairing Ψ ε = Y.outerPairing Ψ ε := by
  have hφ1 : ContDiff ℝ 1 φ := (FrameParity.contDiff_of_isPositiveEmbedding hφ).of_le (by simp)
  have hinj := hφ.1.injective
  have hB : boundary X.inner = boundary Y.inner := by
    refine Finsupp.mapDomain_injective hinj ?_
    rw [eq_neg_of_add_eq_zero_right (X.boundary_sum hφ hbal),
      eq_neg_of_add_eq_zero_right (Y.boundary_sum hφ hbal'),
      hout.boundary_eq X.smooth_outer Y.smooth_outer]
  filter_upwards [X.eventually_apart hφ hΨ hδ hbox] with ε ⟨hε, hsm, hdis, hpush⟩
  have hΨ1 : ContDiff ℝ 1 (Ψ ε) := hΨ.contDiff.comp (contDiff_const.prodMk contDiff_id)
  set up := mapChain φ (closing 1 (boundary (mapChain (lift ε) X.inner))) with hupdef
  set low := mapChain φ (closing (-1) (boundary X.inner)) with hlowdef
  have hups : IsSmooth up := (isSmooth_closing _ _).mapChain hφ1
  have hlows : IsSmooth low := (isSmooth_closing _ _).mapChain hφ1
  have e1 : Y.pushedOuter Ψ ε = mapChain (Ψ ε) Y.outer + up := by
    rw [pushedOuter, hupdef, boundary_mapChain, boundary_mapChain, hB]
  have e2 : Y.closedOuter = Y.outer + low := by rw [closedOuter, hlowdef, hB]
  have e1' : X.pushedOuter Ψ ε = mapChain (Ψ ε) X.outer + up := rfl
  have e2' : X.closedOuter = X.outer + low := rfl
  have hYout : points Y.outer ⊆ outerSet φ T.1 := hset ▸ Y.outer_subset
  have hpushlow : Disjoint (Ψ ε '' outerSet φ T.1) (points low) :=
      Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz, e⟩ := points_mapChain_subset hx'
    obtain ⟨p, hp, hz⟩ := exists_mem_closing hz
    obtain ⟨hC, -, hl, hlev⟩ := X.floor_cases hφ hbal hp hz
    obtain ⟨w, hw, -, -, rfl⟩ := hpush y hy z hC e.symm
    exact X.not_upper_and_lower hε (.inr ⟨w, hw, by simp, by simp, by simp⟩) hl (.inr hlev)
  have houp : Disjoint (outerSet φ T.1) (points up) := Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨z, hz, rfl⟩ := points_mapChain_subset hx'
    obtain ⟨p, hp, hz⟩ := exists_mem_closing hz
    obtain ⟨hC, -, hu, hlev⟩ := X.ceiling_cases hφ hbal hε hsm hp hz
    obtain ⟨s, t, d, hd⟩ := X.isDrawing
    obtain ⟨q, hq, -, e⟩ := level_of_mem_outerSet hd X.agrees hinj hx ⟨z, hC, rfl⟩
    obtain rfl := hinj e
    exact X.not_upper_and_lower hε hu (.inr ⟨q, hq, rfl, rfl, le_rfl⟩) (hlev.imp_right .inr)
  have hflow : outerSet φ T.1 ⊆ flowSet T.1 := sdiff_subset
  simp only [outerPairing, e1, e2, e1', e2']
  calc pairing (mapChain (Ψ ε) X.outer + up) (X.outer + low)
      = pairing (mapChain (Ψ ε) Y.outer + up) (X.outer + low) := by
        rw [LinearMap.map_add₂, LinearMap.map_add₂,
          (hout.mapChain hΨ1 X.smooth_outer Y.smooth_outer).pairing_eq
            (X.smooth_outer.mapChain hΨ1) (Y.smooth_outer.mapChain hΨ1)
            (X.smooth_outer.add hlows) (points_mapChain_subset.trans (image_mono X.outer_subset))
            (points_mapChain_subset.trans (image_mono hYout)) ?_]
        refine Disjoint.mono_right points_add_subset (disjoint_union_right.2 ⟨?_, hpushlow⟩)
        exact hdis.mono (image_mono hflow) (X.outer_subset.trans hflow)
    _ = pairing (mapChain (Ψ ε) Y.outer + up) (Y.outer + low) := by
        rw [(pairing (mapChain (Ψ ε) Y.outer + up)).map_add,
          (pairing (mapChain (Ψ ε) Y.outer + up)).map_add,
          hout.pairing_eq_right X.smooth_outer Y.smooth_outer
            ((Y.smooth_outer.mapChain hΨ1).add hups) X.outer_subset hYout ?_]
        refine Disjoint.mono_right points_add_subset (disjoint_union_right.2 ⟨?_, houp⟩)
        exact (hdis.mono (image_mono hflow) hflow).symm.mono_right
          (points_mapChain_subset.trans (image_mono hYout))

end CubeSplit

end Canon.Skein.RibbonLinking
