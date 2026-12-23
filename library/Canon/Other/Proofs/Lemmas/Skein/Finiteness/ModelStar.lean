import Canon.Other.Proofs.Lemmas.Skein.BandModel.PatchImage
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ModelBands
import Mathlib.Analysis.Convex.Contractible

/-!
# Stars of the middle surface

Cut every middle rectangle along a level `p 0 = c e`. What is left falls apart into the open stars
of the vertices: a middle disc with the halves of the rectangles at its ends. Two stars are
disjoint, and each is the image under a positive patch of an open plane region that is star shaped
about the centre: the disc with the strips of its ports continued straight. So the stars, like the
rectangles, are simply connected.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set

namespace Canon.Skein

open BandModel (Plane IsPositivePatch)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o) (c : Γ.Edge → ℝ)

/-- The middle disc of a vertex, in the middle surface. -/
def middleDisc (v : Γ.Vertex) : Set Γ.middleSurface :=
  Γ.pieceAt (.inl v) '' Γ.middleDomain (.inl v)

/-- The middle rectangle of an edge, in the middle surface. -/
def middleRect (e : Γ.Edge) : Set Γ.middleSurface :=
  Γ.pieceAt (.inr e) '' Γ.middleDomain (.inr e)

/-- The half of a rectangle beyond its level, at one end. -/
def halfDomain (a : Γ.Edge × Bool) : Set Plane :=
  ↑(Γ.middleDomain (.inr a.1)) ∩ {p | 0 < endSign a.2 * (p 0 - c a.1)}

/-- The points of a half rectangle. -/
def halfRect (a : Γ.Edge × Bool) : Set Γ.middleSurface :=
  Γ.pieceAt (.inr a.1) '' Γ.halfDomain c a

/-- The points of the levels. -/
def levelSet : Set Γ.middleSurface :=
  ⋃ e, Γ.pieceAt (.inr e) '' (↑(Γ.middleDomain (.inr e)) ∩ {p | p 0 = c e})

/-- The star of a vertex: its disc and the half rectangles at its ends. -/
def star (v : Γ.Vertex) : Set Γ.middleSurface :=
  Γ.middleDisc v ∪ ⋃ a : {a // Γ.endPoint a = v}, Γ.halfRect c a

/-- Every point lies in a piece. -/
lemma exists_pieceAt_eq (x : Γ.middleSurface) :
    ∃ i, ∃ p ∈ Γ.middleDomain i, Γ.pieceAt i p = x :=
  ⟨_, Γ.middleChart _ x, by
      rw [← SetLike.mem_coe, ← Γ.middleChart_target]
      exact (Γ.middleChart _).map_source (Γ.mem_middleIndex_source x),
    (Γ.middleChart _).left_inv (Γ.mem_middleIndex_source x)⟩

/-- The image of an open part of a piece is open. -/
lemma isOpen_image_pieceAt {i : Γ.Vertex ⊕ Γ.Edge} {s : Set Plane} (hs : IsOpen s)
    (hsub : s ⊆ Γ.middleDomain i) : IsOpen (Γ.pieceAt i '' s) :=
  (Γ.middleChart i).isOpen_image_symm_of_subset_target hs (by rwa [Γ.middleChart_target])

/-- The image of a convex part of a piece is simply connected. -/
lemma isSimplyConnected_image_pieceAt {i : Γ.Vertex ⊕ Γ.Edge} {s : Set Plane} (hs : Convex ℝ s)
    (hne : s.Nonempty) (hsub : s ⊆ Γ.middleDomain i) :
    IsSimplyConnected (Γ.pieceAt i '' s) := by
  have hsub' : s ⊆ (Γ.middleChart i).symm.source := by
    rw [OpenPartialHomeomorph.symm_source, Γ.middleChart_target]; exact hsub
  have hemb := ((Γ.middleChart i).symm.isOpenEmbedding_restrict).isEmbedding
  have himg : Γ.pieceAt i '' s =
      (Γ.middleChart i).symm.source.domRestrict (Γ.middleChart i).symm '' (Subtype.val ⁻¹' s) := by
    rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hsub']; rfl
  rw [himg, hemb.isSimplyConnected_image, ← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image,
    Subtype.image_preimage_coe, inter_eq_right.2 hsub']
  have := hs.contractibleSpace hne
  exact (inferInstance : SimplyConnectedSpace s)

/-- The rectangle of a piece is convex. -/
lemma convex_middleDomain : ∀ i, Convex ℝ (Γ.middleDomain i : Set Plane)
  | .inl _ => convex_ball _ _
  | .inr _ => by
    rintro p ⟨hp0, hp1⟩ q ⟨hq0, hq1⟩ a b ha hb hab
    have key : ∀ {x y r : ℝ}, |x| < r → |y| < r → |a * x + b * y| < r := by
      intro x y r hx hy
      obtain ⟨hx', hx''⟩ := abs_lt.1 hx
      obtain ⟨hy', hy''⟩ := abs_lt.1 hy
      rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        simpa using hy
      · exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    exact ⟨by simpa using key hp0 hq0, by simpa using key hp1 hq1⟩

variable {Γ c} (hc : ∀ e, |c e| ≤ 1)
include hc

/-- Which stars a point of a rectangle lies in. -/
lemma pieceAt_mem_star_iff {e : Γ.Edge} {p : Plane} (hp : p ∈ Γ.middleDomain (.inr e))
    {v : Γ.Vertex} : Γ.pieceAt (.inr e) p ∈ Γ.star c v ↔
      ∃ s, Γ.endPoint (e, s) = v ∧ 0 < endSign s * (p 0 - c e) := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hc e)
  constructor
  · rintro (⟨q, hq, h⟩ | h)
    · rcases Γ.glued_of_pieceAt_eq hp hq h.symm with
        ⟨h, -⟩ | ⟨e', s, he, hv, hs, -⟩ | ⟨e', s, he, -⟩
      · exact absurd h (by simp)
      · cases Sum.inr.inj he
        exact ⟨s, (Sum.inl.inj hv).symm, by cases s <;> simp [endSign] at hs ⊢ <;> linarith⟩
      · exact absurd he (by simp)
    · obtain ⟨⟨⟨e', s⟩, hv⟩, q, hq, h⟩ := mem_iUnion.1 h
      rcases Γ.glued_of_pieceAt_eq hp hq.1 h.symm with
        ⟨he, rfl⟩ | ⟨e₁, t, -, he, -⟩ | ⟨e₁, t, -, he, -⟩
      · cases Sum.inr.inj he
        exact ⟨s, hv, hq.2⟩
      all_goals exact absurd he (by simp)
  · rintro ⟨s, hv, hs⟩
    exact .inr (mem_iUnion.2 ⟨⟨(e, s), hv⟩, p, ⟨hp, hs⟩, rfl⟩)

/-- Two stars are disjoint. -/
lemma eq_of_mem_star {v w : Γ.Vertex} {x : Γ.middleSurface} (hv : x ∈ Γ.star c v)
    (hw : x ∈ Γ.star c w) : v = w := by
  obtain ⟨i | e, p, hp, rfl⟩ := Γ.exists_pieceAt_eq x
  · have key : ∀ v, Γ.pieceAt (.inl i) p ∈ Γ.star c v → v = i := by
      rintro v (⟨q, hq, h⟩ | h)
      · rcases Γ.glued_of_pieceAt_eq hq hp h with ⟨h, -⟩ | ⟨e, s, he, -⟩ | ⟨e, s, he, -⟩
        · exact Sum.inl.inj h
        all_goals exact absurd he (by simp)
      · obtain ⟨⟨⟨e', s⟩, hv⟩, q, hq, h⟩ := mem_iUnion.1 h
        rcases Γ.glued_of_pieceAt_eq hq.1 hp h with ⟨h, -⟩ | ⟨e, t, he, hi, ht, -⟩ | ⟨e, t, he, -⟩
        · exact absurd h (by simp)
        · cases Sum.inr.inj he
          obtain rfl : t = s := by
            have := hq.2
            obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hc e')
            cases s <;> cases t <;> simp [endSign] at this ht ⊢ <;> linarith
          exact hv.symm.trans (Sum.inl.inj hi).symm
        · exact absurd he (by simp)
    rw [key v hv, key w hw]
  · obtain ⟨s, rfl, hs⟩ := (pieceAt_mem_star_iff hc hp).1 hv
    obtain ⟨t, rfl, ht⟩ := (pieceAt_mem_star_iff hc hp).1 hw
    cases s <;> cases t <;> simp [endSign] at hs ht ⊢ <;> linarith

/-- The stars avoid the levels. -/
lemma disjoint_star_levelSet (v : Γ.Vertex) : Disjoint (Γ.star c v) (Γ.levelSet c) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨e, p, ⟨hp, hpe⟩, rfl⟩ := mem_iUnion.1 hx'
  obtain ⟨s, -, hs⟩ := (pieceAt_mem_star_iff hc hp).1 hx
  rw [show p 0 = c e from hpe, sub_self, mul_zero] at hs
  exact lt_irrefl _ hs

omit hc in
/-- Off the levels every point lies in a star. -/
lemma exists_mem_star {x : Γ.middleSurface} (hx : x ∉ Γ.levelSet c) : ∃ v, x ∈ Γ.star c v := by
  obtain ⟨v | e, p, hp, rfl⟩ := Γ.exists_pieceAt_eq x
  · exact ⟨v, .inl ⟨p, hp, rfl⟩⟩
  · obtain ⟨s, hs⟩ : ∃ s, 0 < endSign s * (p 0 - c e) := by
      rcases lt_trichotomy (p 0) (c e) with h | h | h
      · exact ⟨false, by simp [endSign]; linarith⟩
      · exact (hx (mem_iUnion.2 ⟨e, p, ⟨hp, h⟩, rfl⟩)).elim
      · exact ⟨true, by simp [endSign]; linarith⟩
    exact ⟨_, .inr (mem_iUnion.2 ⟨⟨(e, s), rfl⟩, p, ⟨hp, hs⟩, rfl⟩)⟩

omit hc in
/-- A star is open. -/
lemma isOpen_star (v : Γ.Vertex) : IsOpen (Γ.star c v) :=
  (Γ.isOpen_image_pieceAt (Γ.middleDomain _).isOpen Subset.rfl).union (isOpen_iUnion fun a =>
    Γ.isOpen_image_pieceAt ((Γ.middleDomain _).isOpen.inter
      (isOpen_lt continuous_const (by fun_prop))) inter_subset_left)

omit hc in
/-- Shrinking towards the centre of a disc in the coordinates of a port. -/
lemma planePort_smul (w θ : ℝ) (s : Bool) (p : Plane) (t : ℝ) :
    planePort w θ s !₂[endSign s * (4 - t * (4 - endSign s * p 0)), t * p 1] =
      t • planePort w θ s p := by
  ext i
  fin_cases i <;> simp [planePort, ← mul_assoc, endSign_mul_self] <;> ring

omit hc in
/-- The distance from the centre of a point in the coordinates of a port. -/
lemma norm_sq_planePort (w θ : ℝ) (s : Bool) (p : Plane) :
    ‖planePort w θ s p‖ ^ 2 = (4 - endSign s * p 0) ^ 2 + (w * p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, planePort]
  simp
  linear_combination ((4 - endSign s * p 0) ^ 2 + (endSign s * w * p 1) ^ 2) *
    Real.cos_sq_add_sin_sq θ + (w * p 1) ^ 2 * endSign_mul_self s

omit hc in
/-- The strips of the ports at one vertex, continued straight, are disjoint. -/
lemma eq_of_planePort_eq {a b : Γ.Edge × Bool} (hv : Γ.endPoint a = Γ.endPoint b) {p q : Plane}
    (hp : p ∈ Γ.middleDomain (.inr a.1)) (hq : q ∈ Γ.middleDomain (.inr b.1))
    (h : planePort Γ.width (Γ.angle a) a.2 p = planePort Γ.width (Γ.angle b) b.2 q) :
    a = b ∧ p = q := by
  have hn := norm_sq_planePort Γ.width
  have hside : ∀ {e : Γ.Edge} {p : Plane}, p ∈ Γ.middleDomain (.inr e) → ∀ s,
      2 < 4 - endSign s * p 0 ∧ (Γ.width * p 1) ^ 2 ≤ 1 / 16 := by
    rintro e p ⟨hp₀, hp₁⟩ s
    obtain ⟨l₁, l₂⟩ := abs_lt.1 (show |p 0| < 2 from hp₀)
    refine ⟨by cases s <;> simp [endSign] <;> linarith, ?_⟩
    rw [mul_pow, show (1 : ℝ) / 16 = (1 / 4) ^ 2 * 1 by norm_num]
    refine mul_le_mul (pow_le_pow_left₀ Γ.width_pos.le Γ.width_le 2) ?_ (sq_nonneg _) (by norm_num)
    nlinarith [abs_lt.1 (show |p 1| < 1 from hp₁)]
  obtain ⟨r₁, u₁⟩ := hside hp a.2
  obtain ⟨r₂, u₂⟩ := hside hq b.2
  set r := 4 - endSign a.2 * p 0 with hr
  set r' := 4 - endSign b.2 * q 0 with hr'
  have hnn := congrArg (fun x => ‖x‖ ^ 2) h
  simp only [hn, ← hr, ← hr'] at hnn
  set t := min 1 (9 / 4 / max r r') with ht
  have hm : 0 < max r r' := by linarith [le_max_left r r']
  have ht₀ : 0 < t := lt_min one_pos (by positivity)
  have hscale : ∀ x, x ≤ max r r' → 9 * x > 8 * max r r' → 2 < x → 2 < t * x ∧ t * x ≤ 9 / 4 := by
    intro x hx hx' hx₂
    rcases le_total 1 (9 / 4 / max r r') with h1 | h1
    · rw [ht, min_eq_left h1]
      rw [le_div_iff₀ hm] at h1
      exact ⟨by linarith, by linarith⟩
    · rw [ht, min_eq_right h1, div_mul_eq_mul_div]
      exact ⟨(lt_div_iff₀ hm).2 (by linarith), (div_le_iff₀ hm).2 (by linarith)⟩
  have hclose : 9 * r > 8 * r' ∧ 9 * r' > 8 * r := by
    constructor <;> nlinarith [sq_nonneg (Γ.width * p 1), sq_nonneg (Γ.width * q 1)]
  obtain ⟨a₁, a₂⟩ := hscale r (le_max_left _ _)
    (by rcases max_choice r r' with h | h <;> rw [h] <;> linarith [hclose.1]) r₁
  obtain ⟨b₁, b₂⟩ := hscale r' (le_max_right _ _)
    (by rcases max_choice r r' with h | h <;> rw [h] <;> linarith [hclose.2]) r₂
  have key : ∀ (a : Γ.Edge × Bool) (p : Plane), p ∈ Γ.middleDomain (.inr a.1) →
      2 < t * (4 - endSign a.2 * p 0) → t * (4 - endSign a.2 * p 0) ≤ 9 / 4 →
      !₂[endSign a.2 * (4 - t * (4 - endSign a.2 * p 0)), t * p 1] ∈ Γ.middleDomain (.inr a.1) ∧
      1 / 2 ≤ endSign a.2 * (endSign a.2 * (4 - t * (4 - endSign a.2 * p 0))) ∧
      t • planePort Γ.width (Γ.angle a) a.2 p ∈ Γ.middleDomain (.inl (Γ.endPoint a)) := by
    intro a p hp h₁ h₂
    obtain ⟨l₁, l₂⟩ := abs_lt.1 (show |p 1| < 1 from hp.2)
    have ht₁ : t ≤ 1 := min_le_left _ _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show |_| < (2 : ℝ)
      simp [abs_mul, abs_endSign]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · show |_| < (1 : ℝ)
      simp
      rw [abs_of_pos ht₀]
      calc t * |p 1| ≤ 1 * |p 1| := by gcongr
        _ < 1 := by rw [one_mul]; exact hp.2
    · rw [← mul_assoc, endSign_mul_self]; linarith
    · show _ ∈ Metric.ball (0 : Plane) (5 / 2)
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀]
      have hu := (hside hp a.2).2
      have : (t * ‖planePort Γ.width (Γ.angle a) a.2 p‖) ^ 2 < (5 / 2) ^ 2 := by
        rw [mul_pow, hn]
        nlinarith [mul_le_mul (pow_le_one₀ (n := 2) ht₀.le ht₁) hu (sq_nonneg _) zero_le_one]
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 this
  obtain ⟨hpd, hps, hpb⟩ := key a p hp a₁ a₂
  obtain ⟨hqd, hqs, hqb⟩ := key b q hq b₁ b₂
  rw [← planePort_smul] at hpb hqb
  have heq : Γ.pieceAt (.inr a.1) !₂[endSign a.2 * (4 - t * r), t * p 1] =
      Γ.pieceAt (.inr b.1) !₂[endSign b.2 * (4 - t * r'), t * q 1] := by
    rw [Γ.pieceAt_port (s := a.2) hpd (by simpa using hps) hpb,
      Γ.pieceAt_port (s := b.2) hqd (by simpa using hqs) hqb, planePort_smul, planePort_smul, h, hv]
  rcases Γ.glued_of_pieceAt_eq hpd hqd heq with ⟨he, he'⟩ | ⟨e₁, s, -, he, -⟩ | ⟨e₁, s, -, he, -⟩
  · have h0 := congrArg (fun x : Plane => x 0) he'
    simp at h0
    obtain rfl : a = b := by
      refine Prod.ext (Sum.inr.inj he) ?_
      have a₃ : t * (4 - endSign a.2 * p 0) ≤ 9 / 4 := a₂
      have b₃ : t * (4 - endSign b.2 * q 0) ≤ 9 / 4 := b₂
      cases hs : a.2 <;> cases hs' : b.2 <;> simp [hs, hs', endSign] at h0 a₃ b₃ ⊢ <;> linarith
    refine ⟨rfl, ?_⟩
    simpa [planePortInv_planePort Γ.width_pos.ne'] using
      congrArg (planePortInv Γ.width (Γ.angle a) a.2) h
  all_goals exact absurd he (by simp)

variable (Γ c) in
/-- The strip of a port, continued straight up to the level. -/
def portStrip (a : Γ.Edge × Bool) : Set Plane :=
  planePort Γ.width (Γ.angle a) a.2 '' Γ.halfDomain c a

variable (Γ c) in
/-- The plane region of a star: the disc with the strips of its ports. -/
def starDomain (v : Γ.Vertex) : Set Plane :=
  ↑(Γ.middleDomain (.inl v)) ∪ ⋃ a : {a // Γ.endPoint a = v}, Γ.portStrip c a

open Classical in
variable (Γ c) in
/-- The chart of a star. -/
def starChart (v : Γ.Vertex) (q : Plane) : Γ.middleSurface :=
  if q ∈ Γ.middleDomain (.inl v) then Γ.pieceAt (.inl v) q
  else if h : ∃ a : {a // Γ.endPoint a = v}, q ∈ Γ.portStrip c a then
    Γ.pieceAt (.inr h.choose.1.1) (planePortInv Γ.width (Γ.angle h.choose) h.choose.1.2 q)
  else Γ.pieceAt (.inl v) q

omit hc in
/-- The chart of a star on its disc. -/
lemma starChart_disc {v : Γ.Vertex} {q : Plane} (hq : q ∈ Γ.middleDomain (.inl v)) :
    Γ.starChart c v q = Γ.pieceAt (.inl v) q := if_pos hq

omit hc in
/-- The chart of a star on a strip. -/
lemma starChart_port (a : Γ.Edge × Bool) {p : Plane} (hp : p ∈ Γ.halfDomain c a) :
    Γ.starChart c (Γ.endPoint a) (planePort Γ.width (Γ.angle a) a.2 p) =
      Γ.pieceAt (.inr a.1) p := by
  by_cases hb : planePort Γ.width (Γ.angle a) a.2 p ∈ Γ.middleDomain (.inl (Γ.endPoint a))
  · rw [starChart_disc hb]
    have := Γ.lt_of_planePort_mem hp.1 hb
    exact (Γ.pieceAt_port (e := a.1) (s := a.2) hp.1 (by linarith) hb).symm
  · have h : ∃ b : {b // Γ.endPoint b = Γ.endPoint a},
        planePort Γ.width (Γ.angle a) a.2 p ∈ Γ.portStrip c b := ⟨⟨a, rfl⟩, p, hp, rfl⟩
    rw [starChart, if_neg hb, dif_pos h]
    obtain ⟨q, hq, hqa⟩ := h.choose_spec
    obtain ⟨hab, -⟩ := eq_of_planePort_eq h.choose.2 hq.1 hp.1 hqa
    rw [hab, planePortInv_planePort Γ.width_pos.ne']

omit hc in
/-- The image of the chart of a star is the star. -/
lemma image_starChart (v : Γ.Vertex) : Γ.starChart c v '' Γ.starDomain c v = Γ.star c v := by
  rw [starDomain, image_union, image_iUnion, star]
  refine congrArg₂ _ (image_congr fun q hq => starChart_disc hq) (iUnion_congr ?_)
  rintro ⟨a, rfl⟩
  rw [portStrip, ← image_comp]
  exact image_congr fun p hp => starChart_port a hp

omit hc in
/-- The strip of a port is open. -/
lemma isOpen_portStrip (a : Γ.Edge × Bool) : IsOpen (Γ.portStrip c a) := by
  rw [show Γ.portStrip c a =
      planePortInv Γ.width (Γ.angle a) a.2 ⁻¹' Γ.halfDomain c a from
    image_eq_preimage_of_inverse (planePortInv_planePort Γ.width_pos.ne' _ _)
      (planePort_planePortInv Γ.width_pos.ne' _ _) ▸ rfl]
  exact ((Γ.middleDomain _).isOpen.inter (isOpen_lt continuous_const (by fun_prop))).preimage
    (contDiff_planePortInv _ _ _).continuous

omit hc in
/-- The plane region of a star is open. -/
lemma isOpen_starDomain (v : Γ.Vertex) : IsOpen (Γ.starDomain c v) :=
  (Γ.middleDomain _).isOpen.union (isOpen_iUnion fun a => isOpen_portStrip (Γ := Γ) (c := c) a.1)

omit hc in
/-- The plane region of a star is star shaped about the centre. -/
theorem starConvex_starDomain (v : Γ.Vertex) : StarConvex ℝ 0 (Γ.starDomain c v) := by
  rw [starConvex_zero_iff]
  rintro q (hq | hq) t ht ht'
  · exact .inl ((convex_ball (0 : Plane) (5 / 2)).starConvex (Metric.mem_ball_self (by norm_num))
      |>.smul_mem hq ht ht')
  · obtain ⟨⟨⟨e, s⟩, hv⟩, p, ⟨hp, hs⟩, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨l₁, l₂⟩ := abs_lt.1 (show |p 0| < 2 from hp.1)
    have hu : |p 1| < 1 := hp.2
    rcases le_or_gt (t * (4 - endSign s * p 0)) 2 with hle | hlt
    · refine .inl ?_
      show _ ∈ Metric.ball (0 : Plane) (5 / 2)
      rw [← planePort_smul, mem_ball_zero_iff]
      have h0 : 0 ≤ t * (4 - endSign s * p 0) :=
        mul_nonneg ht (by cases s <;> simp [endSign] <;> linarith)
      have hw : |Γ.width * (t * p 1)| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos Γ.width_pos, abs_mul, abs_of_nonneg ht]
        exact (mul_le_of_le_one_right Γ.width_pos.le
          (mul_le_one₀ ht' (abs_nonneg _) hu.le)).trans Γ.width_le
      have hsq : ‖planePort Γ.width (Γ.angle (e, s)) s
          !₂[endSign s * (4 - t * (4 - endSign s * p 0)), t * p 1]‖ ^ 2 < (5 / 2) ^ 2 := by
        rw [norm_sq_planePort]
        simp [← mul_assoc, endSign_mul_self]
        nlinarith [sq_abs (Γ.width * (t * p 1)), abs_nonneg (Γ.width * (t * p 1))]
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hsq
    · refine .inr (mem_iUnion.2 ⟨⟨(e, s), hv⟩,
        !₂[endSign s * (4 - t * (4 - endSign s * p 0)), t * p 1], ⟨⟨?_, ?_⟩, ?_⟩,
        planePort_smul _ _ _ _ _⟩)
      · show |_| < (2 : ℝ)
        have : t * (4 - endSign s * p 0) ≤ 4 - endSign s * p 0 :=
          mul_le_of_le_one_left (by cases s <;> simp [endSign] <;> linarith) ht'
        simp [abs_mul, abs_endSign]
        refine abs_lt.2 ⟨?_, by linarith⟩
        cases s <;> simp [endSign] at this ⊢ <;> linarith
      · show |_| < (1 : ℝ)
        simp
        rw [abs_of_nonneg ht]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans_lt hu
      · show 0 < endSign s * (_ - c e)
        have : t * (4 - endSign s * p 0) ≤ 4 - endSign s * p 0 :=
          mul_le_of_le_one_left (by cases s <;> simp [endSign] <;> linarith) ht'
        have hs' : 0 < endSign s * (p 0 - c e) := hs
        cases s <;> simp [endSign] at this hs' ⊢ <;> linarith

/-- The chart of a star is a positive patch. -/
theorem isPositivePatch_starChart (v : Γ.Vertex) :
    IsPositivePatch Γ.middleOrientation (Γ.starDomain c v) (Γ.starChart c v) := by
  have hlocal : ∀ q ∈ Γ.starDomain c v, ∃ (i : Γ.Vertex ⊕ Γ.Edge) (g : Plane → Plane),
      g q ∈ Γ.middleDomain i ∧ ContDiffAt ℝ ∞ g q ∧
      0 < LinearMap.det (fderiv ℝ g q).toLinearMap ∧
      Γ.starChart c v =ᶠ[𝓝 q] Γ.pieceAt i ∘ g := by
    rintro q (hq | hq)
    · exact ⟨.inl v, id, hq, contDiffAt_id, by simp, Filter.eventuallyEq_of_mem
        ((Γ.middleDomain (.inl v)).isOpen.mem_nhds hq) fun x hx => starChart_disc hx⟩
    · obtain ⟨⟨a, rfl⟩, hq⟩ := mem_iUnion.1 hq
      refine ⟨.inr a.1, planePortInv Γ.width (Γ.angle a) a.2, ?_,
        (contDiff_planePortInv _ _ _).contDiffAt, ?_, ?_⟩
      · obtain ⟨p, hp, rfl⟩ := hq
        rw [planePortInv_planePort Γ.width_pos.ne']
        exact hp.1
      · rw [(hasFDerivAt_planePortInv _ _ _ _).fderiv, det_portLinearInv]
        exact inv_pos.2 Γ.width_pos
      · filter_upwards [(isOpen_portStrip a).mem_nhds hq] with x hx
        obtain ⟨p, hp, rfl⟩ := hx
        rw [starChart_port a hp, Function.comp_apply, planePortInv_planePort Γ.width_pos.ne']
  have hmixed : ∀ q ∈ Γ.middleDomain (.inl v), ∀ (a : {a // Γ.endPoint a = v}),
      ∀ p ∈ Γ.halfDomain c a, Γ.pieceAt (.inr a.1.1) p = Γ.pieceAt (.inl v) q →
      planePort Γ.width (Γ.angle a) a.1.2 p = q := by
    rintro q hq ⟨⟨e, s⟩, hv⟩ p ⟨hp, hs⟩ h
    rcases Γ.glued_of_pieceAt_eq hp hq h with ⟨h', -⟩ | ⟨e', t, he, -, ht, rfl⟩ | ⟨e', t, he, -⟩
    · exact absurd h' (by simp)
    · cases Sum.inr.inj he
      have hs' : 0 < endSign s * (p 0 - c e) := hs
      obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hc e)
      obtain rfl : t = s := by
        cases s <;> cases t <;> simp [endSign] at hs' ht ⊢ <;> linarith
      rfl
    · exact absurd he (by simp)
  refine ⟨fun q hq => ?_, ?_, fun p _ => BoundarylessManifold.isInteriorPoint, fun q hq => ?_⟩
  · obtain ⟨i, g, hm, hg, -, hev⟩ := hlocal q hq
    exact ((((Γ.isPositivePatch_pieceAt i).smooth.contMDiffAt
      ((Γ.middleDomain i).isOpen.mem_nhds hm)).comp q hg.contMDiffAt).congr_of_eventuallyEq
        hev).contMDiffWithinAt
  · rintro q (hq | hq) q' (hq' | hq') h
    · rw [starChart_disc hq, starChart_disc hq'] at h
      exact (Γ.isPositivePatch_pieceAt _).injOn hq hq' h
    · obtain ⟨⟨a, rfl⟩, p, hp, rfl⟩ := mem_iUnion.1 hq'
      rw [starChart_disc hq, starChart_port a hp] at h
      exact (hmixed q hq ⟨a, rfl⟩ p hp h.symm).symm
    · obtain ⟨⟨a, rfl⟩, p, hp, rfl⟩ := mem_iUnion.1 hq
      rw [starChart_port a hp, starChart_disc hq'] at h
      exact hmixed q' hq' ⟨a, rfl⟩ p hp h
    · obtain ⟨⟨⟨e, s⟩, rfl⟩, p, hp, rfl⟩ := mem_iUnion.1 hq
      obtain ⟨⟨⟨e', s'⟩, hv⟩, p', hp', rfl⟩ := mem_iUnion.1 hq'
      have h' := starChart_port (e', s') hp'
      rw [show Γ.endPoint (e', s') = Γ.endPoint (e, s) from hv] at h'
      dsimp only at h
      rw [starChart_port (e, s) hp, h'] at h
      rcases Γ.glued_of_pieceAt_eq hp.1 hp'.1 h with
        ⟨he, rfl⟩ | ⟨e₁, t, -, he, -⟩ | ⟨e₁, t, -, he, -⟩
      · cases Sum.inr.inj he
        obtain rfl : s = s' := by
          have h₁ : 0 < endSign s * (p 0 - c e) := hp.2
          have h₂ : 0 < endSign s' * (p 0 - c e) := hp'.2
          cases s <;> cases s' <;> simp [endSign] at h₁ h₂ ⊢ <;> linarith
        rfl
      all_goals exact absurd he (by simp)
  · obtain ⟨i, g, hm, hg, hd, hev⟩ := hlocal q hq
    exact (((Γ.isPositivePatch_pieceAt i).positive _ hm).comp
      (BandModel.preservesOrientationAt_standard_iff.2 hd)
      (((Γ.isPositivePatch_pieceAt i).smooth.contMDiffAt
        ((Γ.middleDomain i).isOpen.mem_nhds hm)).mdifferentiableAt (by simp))
      (hg.contMDiffAt.mdifferentiableAt (by simp))).congr hev

/-- A star is simply connected. -/
theorem isSimplyConnected_star (v : Γ.Vertex) : IsSimplyConnected (Γ.star c v) := by
  set U := Γ.starDomain c v
  have hP := isPositivePatch_starChart hc v
  have hU : IsOpen U := isOpen_starDomain v
  have hemb : Topology.IsOpenEmbedding (U.domRestrict (Γ.starChart c v)) := by
    refine .of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 hP.smooth.continuousOn) hP.injOn.injective ?_
    intro W hW
    rw [domRestrict_eq, image_comp]
    exact hP.isOpen_image (by simp) hU (hU.isOpenMap_subtype_val W hW)
      (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  rw [← image_starChart v, show Γ.starChart c v '' U = U.domRestrict (Γ.starChart c v) '' univ by
    rw [image_univ, range_domRestrict], hemb.isEmbedding.isSimplyConnected_image,
    ← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, image_univ, Subtype.range_coe]
  have := (starConvex_starDomain (c := c) v).contractibleSpace
    ⟨0, .inl (Metric.mem_ball_self (by norm_num))⟩
  exact (inferInstance : SimplyConnectedSpace U)

omit hc in
/-- A middle rectangle is open. -/
lemma isOpen_middleRect (e : Γ.Edge) : IsOpen (Γ.middleRect e) :=
  Γ.isOpen_image_pieceAt (Γ.middleDomain _).isOpen Subset.rfl

end GraphModel

end Canon.Skein
