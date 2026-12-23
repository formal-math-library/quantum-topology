import Canon.Published3.SeifertAlgorithm.HalfTwistedBand
import Canon.Lemmas.Links3.SeifertAlgorithm.BandOverWindow

/-!
# Tests of the half-twisted bands

* The segments between the two strands form a half-twisted band; the saddle `x z = y (1 - x²)` and
  the bands of the library's all-`A` state surfaces are of this kind.
* The bands of the surfaces of Seifert's algorithm are half-twisted bands between the two strands
  of the link over the window of the crossing.
* The strands pass the crossing at different heights, so the flat window is not a band.
* Bands over disjoint windows are disjoint.
* The band of the other smoothing of the crossing is not a half-twisted band.
-/

namespace Published3

open scoped Manifold
open Set Diagram
open Diagram.PlaneDiagram (lift square)
open StandardForms.AlexanderBreadth (IsDiscBandPosition IsWindow smoothingArcs)
open Published3.Window

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}
  {S : Set (EuclideanSpace ℝ (Fin 2))} {B : Set (EuclideanSpace ℝ (Fin 3))}

/-- Example. The straight segments between points of the two strands, from `φ (x, x)` to
`φ (x, -x)` in the window, form a half-twisted band, with the vertical sides of the window as its
ends. -/
theorem isHalfTwistedBand_segments (hφ : ContinuousOn φ square) (hi : InjOn φ square)
    (ha : ContinuousOn a (Icc (-1) 1)) (hb : ContinuousOn b (Icc (-1) 1))
    (h : a (-1) = 0 ∧ a 1 = 0 ∧ b (-1) = 0 ∧ b 1 = 0) (h0 : a 0 ≠ b 0)
    (hS : φ '' ({-1, 1} ×ˢ Icc (-1) 1) ⊆ S) :
    IsHalfTwistedBand φ a b S ((fun p : ℝ × ℝ => lift (φ (p.1, p.1 * p.2))
      ((1 + p.2) / 2 * a p.1 + (1 - p.2) / 2 * b (-p.1))) '' square) := by
  have hm : ∀ p ∈ square, (p.1, p.1 * p.2) ∈ square := fun p hp =>
    ⟨hp.1, abs_le.1 (by
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.2 hp.1) (abs_nonneg _) (abs_le.2 hp.2))⟩
  refine ⟨hφ, hi, _, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_lift (hφ.comp (by fun_prop) hm) (((by fun_prop : Continuous fun p : ℝ × ℝ =>
      (1 + p.2) / 2).continuousOn.mul (ha.comp continuousOn_fst fun p hp => hp.1)).add
      ((by fun_prop : Continuous fun p : ℝ × ℝ => (1 - p.2) / 2).continuousOn.mul
      (hb.comp continuousOn_fst.neg fun p hp => ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩)))
  · intro p hp q hq e
    obtain ⟨e1, e2⟩ := lift_inj.1 e
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi (hm p hp) (hm q hq) e1)
    simp only at h1 h2
    refine Prod.ext h1 ?_
    by_cases hz : p.1 = 0
    · rw [← h1, hz, neg_zero] at e2
      exact mul_right_cancel₀ (sub_ne_zero.2 h0) (by linarith)
    · exact mul_left_cancel₀ hz (h2.trans (by rw [h1]))
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hm p hp, (vertProj_lift _ _).symm⟩
  · ext q
    constructor
    · rintro ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, 1), ⟨hx, rfl⟩, by simp⟩
  · ext q
    constructor
    · rintro ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩
      refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      norm_num
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(-x, -1), ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩, ?_⟩
      norm_num
  · exact fun y hy => ⟨(1, y), ⟨by norm_num, hy⟩, one_pos, hS ⟨(1, y), ⟨by simp, hy⟩, rfl⟩,
      by simp [h.2.1, h.2.2.1]⟩
  · have hn : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → -y ∈ Icc (-1 : ℝ) 1 := fun hy =>
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    exact fun y hy => ⟨(-1, -y), ⟨by norm_num, hn hy⟩, by norm_num,
      hS ⟨(-1, -y), ⟨by simp, hn hy⟩, rfl⟩, by simp [h.1, h.2.2.2]⟩

/-- Example. The saddle `x z = y (1 - x²)` over the standard square is a half-twisted band, with its
ends on the lines `x = 1` and `x = -1`. -/
theorem isHalfTwistedBand_saddle :
    IsHalfTwistedBand (fun p => !₂[p.1, p.2]) (fun y => 1 - y ^ 2) (fun y => y ^ 2 - 1)
      {q | q 0 ^ 2 = 1} ((fun p : ℝ × ℝ => !₂[p.1, p.1 * p.2, p.2 * (1 - p.1 ^ 2)]) '' square) := by
  convert isHalfTwistedBand_segments (φ := fun p => !₂[p.1, p.2]) (a := fun y => 1 - y ^ 2)
    (b := fun y => y ^ 2 - 1) (S := {q | q 0 ^ 2 = 1}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ using 3 with p
  · ext i
    fin_cases i <;> simp [lift]
    ring
  · exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)).continuousOn
  · exact fun p _ q _ h => Prod.ext (congrFun (congrArg WithLp.ofLp h) 0)
      (congrFun (congrArg WithLp.ofLp h) 1)
  · fun_prop
  · fun_prop
  · norm_num
  · norm_num
  · rintro _ ⟨p, ⟨h | h, -⟩, rfl⟩ <;> simp_all

/-- Property. The bands of the all-`A` state surfaces are half-twisted bands: the window is the
square on the end points of the two strands in the box of the crossing. -/
theorem isHalfTwistedBand_band {L : Set (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 2)} (h : PlaneDiagram.IsCrossingBox L x φ a b) :
    IsHalfTwistedBand (fun p => φ ((p.1 + p.2) / 2, (p.2 - p.1) / 2)) a b
      ((fun p => φ ((p.1 + p.2) / 2, (p.2 - p.1) / 2)) '' ({-1, 1} ×ˢ Icc (-1) 1))
      (PlaneDiagram.band φ a b) := by
  obtain ⟨-, hφ, hi, -, ha, hb, a0, a1, b0, b1, hab, -⟩ := h
  have hm : ∀ p ∈ square, ((p.1 + p.2) / 2, (p.2 - p.1) / 2) ∈ square := fun p hp =>
    ⟨⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩,
      ⟨by linarith [hp.1.2, hp.2.1], by linarith [hp.1.1, hp.2.2]⟩⟩
  convert isHalfTwistedBand_segments (φ := fun p => φ ((p.1 + p.2) / 2, (p.2 - p.1) / 2))
    (hφ.continuous.continuousOn.comp (by fun_prop) hm) (fun p hp q hq e => ?_) ha.continuousOn
    hb.continuousOn ⟨a0, a1, b0, b1⟩ ((hab 0 (by norm_num)).2.trans (hab 0 (by norm_num)).1).ne'
    Subset.rfl using 1
  · ext q
    constructor
    · rintro ⟨s, hs, u, hu, rfl⟩
      refine ⟨(s, 1 - 2 * u), ⟨hs, by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
      ring_nf
    · rintro ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩
      refine ⟨s, hs, (1 - v) / 2, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
      ring_nf
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi (hm p hp) (hm q hq) e)
    simp only at h1 h2
    exact Prod.ext (by linarith) (by linarith)

/-- Property. The two strands pass the crossing at different heights. -/
theorem height_ne (h : IsHalfTwistedBand φ a b S B) : a 0 ≠ b 0 := by
  obtain ⟨-, -, β, -, hβ, -, -, h1, h2, -⟩ := h
  intro h0
  obtain ⟨⟨s, _⟩, ⟨hs, rfl⟩, e⟩ := h1.symm ▸ mem_image_of_mem (fun y => lift (φ (y, y)) (a y))
    (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
  obtain ⟨⟨t, _⟩, ⟨ht, rfl⟩, e'⟩ := h2.symm ▸ mem_image_of_mem (fun y => lift (φ (-y, y)) (b y))
    (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
  have := congrArg Prod.snd (hβ (x₁ := (s, 1)) (x₂ := (t, -1)) ⟨hs, by norm_num⟩
    ⟨ht, by norm_num⟩ (by simp only [e, e', neg_zero, h0]))
  norm_num at this

/-- Property. On both sides of the crossing each strand comes to the height of the plane, where the
arcs of the smoothing begin and end. -/
theorem exists_height_eq_zero (h : IsHalfTwistedBand φ a b S B) :
    (∃ y ∈ Ioc (0 : ℝ) 1, a y = 0) ∧ (∃ y ∈ Ico (-1 : ℝ) 0, a y = 0) ∧
      (∃ y ∈ Ioc (0 : ℝ) 1, b y = 0) ∧ ∃ y ∈ Ico (-1 : ℝ) 0, b y = 0 := by
  obtain ⟨-, hi, β, -, -, -, -, ha, hb, hr, hl⟩ := h
  have m1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have m2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have neg : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → -y ∈ Icc (-1 : ℝ) 1 := fun h =>
    ⟨by linarith [h.2], by linarith [h.1]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, e⟩ := ha.subset ⟨(1, 1), ⟨m1, rfl⟩, rfl⟩
    obtain ⟨p, hp, hp', -, e'⟩ := hr 1 m1
    obtain ⟨e1, e2⟩ := lift_inj.1 (e.trans e')
    rw [← hi ⟨hy, hy⟩ hp e1] at hp'
    exact ⟨y, ⟨hp', hy.2⟩, e2⟩
  · obtain ⟨y, hy, e⟩ := ha.subset ⟨(-1, 1), ⟨m2, rfl⟩, rfl⟩
    obtain ⟨p, hp, hp', -, e'⟩ := hl 1 m1
    obtain ⟨e1, e2⟩ := lift_inj.1 (e.trans e')
    rw [← hi ⟨hy, hy⟩ hp e1] at hp'
    exact ⟨y, ⟨hy.1, hp'⟩, e2⟩
  · obtain ⟨y, hy, e⟩ := hb.subset ⟨(-1, -1), ⟨m2, rfl⟩, rfl⟩
    obtain ⟨p, hp, hp', -, e'⟩ := hl (-1) m2
    obtain ⟨e1, e2⟩ := lift_inj.1 (e.trans e')
    rw [← hi ⟨neg hy, hy⟩ hp e1] at hp'
    exact ⟨y, ⟨neg_neg_iff_pos.1 hp', hy.2⟩, e2⟩
  · obtain ⟨y, hy, e⟩ := hb.subset ⟨(1, -1), ⟨m1, rfl⟩, rfl⟩
    obtain ⟨p, hp, hp', -, e'⟩ := hr (-1) m2
    obtain ⟨e1, e2⟩ := lift_inj.1 (e.trans e')
    rw [← hi ⟨neg hy, hy⟩ hp e1] at hp'
    exact ⟨y, ⟨hy.1, neg_pos.1 hp'⟩, e2⟩

/-- Non-example. The flat window is not a half-twisted band. -/
theorem not_isHalfTwistedBand_flat :
    ¬ IsHalfTwistedBand φ a b S ((fun q => lift q 0) '' (φ '' square)) := by
  intro h
  refine height_ne h ?_
  obtain ⟨-, -, β, -, -, hB, -, h1, h2, -⟩ := h
  have key : ∀ {c : ℝ} {s : Set (ℝ × ℝ)}, s ⊆ square → lift (φ (0, 0)) c ∈ β '' s → c = 0 := by
    intro c s hs hc
    obtain ⟨q, -, e⟩ := hB ▸ image_mono hs hc
    exact (lift_inj.1 e).2.symm
  have hs : ∀ c ∈ Icc (-1 : ℝ) 1, Icc (-1 : ℝ) 1 ×ˢ {c} ⊆ square := fun c hc p hp =>
    ⟨hp.1, hp.2 ▸ hc⟩
  exact (key (hs 1 (by norm_num)) (h1 ▸ ⟨0, by norm_num, rfl⟩)).trans
    (key (hs (-1) (by norm_num)) (h2 ▸ ⟨0, by norm_num, by simp⟩)).symm

/-- Non-example. The ends lie on the circles of the smoothed diagram, so without circles there is no
half-twisted band. -/
theorem not_isHalfTwistedBand_empty : ¬ IsHalfTwistedBand φ a b ∅ B := by
  rintro ⟨-, -, β, -, -, -, -, -, -, h, -⟩
  obtain ⟨p, -, -, h, -⟩ := h 0 (by norm_num)
  exact h

/-- Property. Half-twisted bands over disjoint windows are disjoint. -/
theorem disjoint_of_disjoint_windows {φ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a' b' : ℝ → ℝ}
    {S' : Set (EuclideanSpace ℝ (Fin 2))} {B' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsHalfTwistedBand φ a b S B) (h' : IsHalfTwistedBand φ' a' b' S' B') (hd : Disjoint (φ '' square) (φ' '' square)) :
    Disjoint B B' := by
  obtain ⟨-, -, -, -, -, -, hB, -⟩ := h
  obtain ⟨-, -, -, -, -, -, hB', -⟩ := h'
  exact disjoint_left.2 fun p hp hp' => disjoint_left.1 hd (hB p hp) (hB' p hp')

/-- Non-example. The band over the standard square that joins its lower to its upper side, as for
the other smoothing of the crossing, is not a half-twisted band. -/
theorem not_isHalfTwistedBand_other :
    ¬ IsHalfTwistedBand (fun p => !₂[p.1, p.2]) a b S
      ((fun p : ℝ × ℝ => !₂[p.1 * p.2, p.2, p.1 * (1 - p.2 ^ 2)]) '' square) := by
  rintro ⟨-, -, β, cβ, -, hB, -, ha, hb, h, -⟩
  -- the right end lies over the lower and the upper side of the square
  have key : ∀ y ∈ Icc (-1 : ℝ) 1, β (1, y) 1 ^ 2 = 1 := by
    intro y hy
    obtain ⟨p, -, hp, -, e⟩ := h y hy
    obtain ⟨⟨u, v⟩, -, e'⟩ :=
      hB ▸ mem_image_of_mem β (show ((1 : ℝ), y) ∈ square from ⟨by norm_num, hy⟩)
    have h0 : u * v = p.1 := congrFun (congrArg WithLp.ofLp (e'.trans e)) 0
    have h2 : u * (1 - v ^ 2) = 0 := congrFun (congrArg WithLp.ofLp (e'.trans e)) 2
    have hu : u ≠ 0 := fun hu => by rw [hu, zero_mul] at h0; exact hp.ne h0
    rw [← e']
    show v ^ 2 = 1
    linarith [(mul_eq_zero.1 h2).resolve_left hu]
  -- but it begins on one strand and ends on the other
  obtain ⟨y, hy, e⟩ := ha.subset ⟨(1, 1), ⟨by norm_num, rfl⟩, rfl⟩
  obtain ⟨z, hz, e'⟩ := hb.subset ⟨(1, -1), ⟨by norm_num, rfl⟩, rfl⟩
  obtain ⟨p, -, hp, -, e1⟩ := h 1 (by norm_num)
  obtain ⟨q, -, hq, -, e2⟩ := h (-1) (by norm_num)
  have h1 : 0 < β (1, 1) 1 := by
    rw [← e]
    exact hp.trans_eq (congrFun (congrArg WithLp.ofLp (e1.symm.trans e.symm)) 0)
  have h2 : β (1, -1) 1 < 0 := by
    rw [← e']
    exact neg_pos.1 (hq.trans_eq (congrFun (congrArg WithLp.ofLp (e2.symm.trans e'.symm)) 0))
  have hc : ContinuousOn (fun y : ℝ => β (1, y) 1) (Icc (-1) 1) :=
    ((continuous_apply (1 : Fin 3)).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn
      (cβ.comp (by fun_prop) fun y hy => ⟨by norm_num, hy⟩)
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc (by norm_num) hc ⟨h2.le, h1.le⟩
  have := key y hy
  simp only at e
  rw [e] at this
  norm_num at this

/-- Property. Seifert's algorithm puts half-twisted bands at the crossings: each of them lies over a
window of its crossing, its ends are on the arcs of the smoothing, and the two strands there are the
part of the link over the window. -/
theorem exists_isHalfTwistedBand {n : ℕ} {D : PD} {o : D.Orientation} {P : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hP : P.IsProjectionOf L)
    (h : IsDiscBandPosition D o P L F) (x : P.crossings) :
    ∃ φ w a b, ∃ B ⊆ F, IsWindow P x φ w ∧ IsHalfTwistedBand φ a b (smoothingArcs φ w) B ∧
      L.carrier ∩ vertProj ⁻¹' (φ '' square) = (fun y => lift (φ (y, y)) (a y)) '' Icc (-1) 1 ∪
        (fun y => lift (φ (-y, y)) (b y)) '' Icc (-1) 1 := by
  obtain ⟨ε, φ, w, Δ, β, -, hw, hd, -, -, -, -, -, hβ, rfl⟩ := h
  obtain ⟨cβ, iβ, hmem, hr, hl, he⟩ := hβ x
  have hx : ∀ q ∈ P.crossings, q ∈ φ x '' square → q = x := by
    intro q hq hqx
    by_contra hne
    exact disjoint_left.1 (hd (show (⟨q, hq⟩ : P.crossings) ≠ x from fun e =>
      hne (congrArg Subtype.val e))) ⟨_, ⟨by norm_num, by norm_num⟩, (hw ⟨q, hq⟩).2.2.1⟩ hqx
  obtain ⟨a, b, h1, h2⟩ := Window.exists_isHalfTwistedBand hP (hw x) hx cβ iβ
    (fun p hp => (hmem p hp).1) hr hl he fun _ h => h
  exact ⟨φ x, w x, a, b, β x '' square,
    subset_union_of_subset_right (subset_iUnion (fun x => β x '' square) x) _, hw x, h1, h2⟩

end Published3
