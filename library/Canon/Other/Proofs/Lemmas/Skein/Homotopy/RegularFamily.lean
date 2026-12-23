import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PushedFamily
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily

/-!
# General position of a family of framed links against fixed curves

A smooth family of framed links has an arbitrarily small change, vanishing outside the unit time
interval, after which it meets finitely many given curves only regularly in between.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open FramedLink (IsSmoothFamily)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Pushes small enough keep a family of framed links inside a given open set of parameters and
points. -/
lemma eventually_pushed_mem {W : PushWindow I M} {β : ℝ × ℝ → ℝ}
    {Φ : ℝ × ℝ → TangentBundle I M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ)
    (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ p, β p ∈ Icc (0 : ℝ) 1)
    (hdom : ∀ p ∈ tsupport β, (Φ p).proj ∈ W.dom) {O : Set ((ℝ × ℝ) × M)} (hO : IsOpen O)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ p ∈ K, (p, (Φ p).proj) ∈ O) :
    ∀ᶠ θ in 𝓝 ((0 : ℝ), (0 : E)), ∀ p ∈ K, (p, (pushed I W β Φ (θ, p)).proj) ∈ O := by
  refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
  have hp0 : pushed I W β Φ ((0, 0), p) = Φ p :=
    pushed_eq_self hdom (by rw [W.shift_zero, smul_zero])
  have hc : ContinuousAt (fun r : (ℝ × E) × ℝ × ℝ => (r.2, (pushed I W β Φ r).proj))
      ((0, 0), p) := continuous_snd.continuousAt.prodMk
    (contMDiffAt_proj_comp ((contMDiffOn_pushed hΦ hβ hβ01 hdom).contMDiffAt
      ((W.isOpen_params.prod isOpen_univ).mem_nhds
        (show (((0 : ℝ), (0 : E)), p) ∈ _ from ⟨W.zero_mem_params, trivial⟩)))).continuousAt
  exact hc.eventually_mem (hO.mem_nhds (by simpa [hp0] using h p hp))

variable (I M) in
/-- The data of one push: a component, a square of parameters and a window. -/
structure Spot (n : ℕ) where
  /-- The component. -/
  index : Fin n
  /-- The centre of the square. -/
  centre : ℝ × ℝ
  /-- The inner radius of the square. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The window. -/
  window : PushWindow I M
  le_centre : 2 * radius < centre.1
  centre_le : centre.1 < 1 - 2 * radius

variable {n : ℕ}

/-- The points of the compact part of parameters that the spot pushes. -/
def Spot.IsValid (S : Spot I M n) (Φ : Fin n → ℝ × ℝ → TangentBundle I M) : Prop :=
  ∀ p ∈ periodicSquare S.centre.1 S.centre.2 (2 * S.radius), (Φ S.index p).proj ∈ S.window.dom

variable [FiniteDimensional ℝ E] [T2Space M] {ι : Type*} [Finite ι] {k : ι → ℝ → M}

/-- One push: it keeps finitely many open conditions and makes the hits on a spot regular. -/
lemma exists_regular_step (hE : Module.finrank ℝ E = 3) (hk : ∀ j, ContMDiff 𝓘(ℝ) I ∞ (k j))
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (hΦ : IsSmoothFamily Φ) (S : Spot I M n)
    (hS : S.IsValid Φ) {α : Type*} (all : Finset α) (spot : α → Spot I M n)
    (hvalid : ∀ a ∈ all, (spot a).IsValid Φ) (done : Set (Fin n × ℝ × ℝ × ℝ))
    (hdone : IsCompact done) (hreg : ∀ x ∈ done, ∀ j, IsRegularHit I (Φ x.1) (k j) x.2)
    {O : Set ((ℝ × ℝ) × M)} (hO : IsOpen O)
    (hΦO : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (p, (Φ i p).proj) ∈ O) :
    ∃ Ψ : Fin n → ℝ × ℝ → TangentBundle I M, IsSmoothFamily Ψ ∧
      (∀ i p, p.1 ∉ Ioo (0 : ℝ) 1 → Ψ i p = Φ i p) ∧
      (∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (p, (Ψ i p).proj) ∈ O) ∧
      (∀ a ∈ all, (spot a).IsValid Ψ) ∧
      (∀ x ∈ done, ∀ j, IsRegularHit I (Ψ x.1) (k j) x.2) ∧
      ∀ q : ℝ × ℝ × ℝ, |q.1 - S.centre.1| < S.radius →
        |Real.sin (Real.pi * (q.2.1 - S.centre.2))| < S.radius →
          ∀ j, IsRegularHit I (Ψ S.index) (k j) q := by
  classical
  set W := S.window
  set β := squareBump S.centre.1 S.centre.2 S.radius S.radius_pos
  have hβ : ContDiff ℝ ∞ β := contDiff_squareBump _
  have hβ01 : ∀ p, β p ∈ Icc (0 : ℝ) 1 := squareBump_mem_Icc _
  have hdom : ∀ p ∈ tsupport β, (Φ S.index p).proj ∈ W.dom := fun p hp =>
    hS p (tsupport_squareBump_subset _ hp)
  set G : Fin n → (ℝ × E) × ℝ × ℝ → TangentBundle I M := fun i r =>
    if i = S.index then pushed I W β (Φ i) r else Φ i r.2 with hG_def
  have hGsm : ∀ i, ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ × ℝ) I.tangent ∞ (G i) (W.params ×ˢ univ) := by
    intro i
    by_cases h : i = S.index
    · subst h; simpa [G] using contMDiffOn_pushed (hΦ.1 _) hβ hβ01 hdom
    · refine ((hΦ.1 i).comp contDiff_snd.contMDiff).contMDiffOn.congr fun r _ => ?_
      simp [G, h]
  have hG0 : ∀ i p, G i ((0, 0), p) = Φ i p := by
    intro i p
    by_cases h : i = S.index
    · subst h
      simpa [G] using pushed_eq_self (θ := ((0 : ℝ), (0 : E))) (p := p) hdom
        (by rw [W.shift_zero, smul_zero])
    · simp [G, h]
  have hβ0 : ∀ p : ℝ × ℝ, p.1 ∉ Ioo (0 : ℝ) 1 → β p = 0 := fun p hp => by
    by_contra h
    obtain ⟨h1, -⟩ := tsupport_squareBump_subset S.radius_pos (subset_closure h)
    refine hp ⟨?_, ?_⟩ <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2, S.le_centre, S.centre_le]
  have hGout : ∀ i θ p, p.1 ∉ Ioo (0 : ℝ) 1 → G i (θ, p) = Φ i p := fun i θ p hp => by
    by_cases h : i = S.index
    · subst h; simp [G, pushed, hβ0 p hp]
    · simp [G, h]
  have hper : ∀ i θ s, Periodic (fun t => G i (θ, s, t)) 1 := fun i θ s t => by
    have hP : Φ i (s, t + 1) = Φ i (s, t) := (hΦ.2 s).periodic i t
    have hB : β (s, t + 1) = β (s, t) := periodic_squareBump S.radius_pos s t
    by_cases h : i = S.index
    · subst h; simp [G, pushed, hB, hP]
    · simp [G, h, hP]
  -- embedded members
  let G' : Fin n → ((ℝ × E) × ℝ) × ℝ → TangentBundle I M := fun i r => G i (r.1.1, r.1.2, r.2)
  have hband : ∀ᶠ θ in 𝓝 ((0 : ℝ), (0 : E)), ∀ s ∈ Icc (0 : ℝ) 1,
      IsFramedLinkBand fun i t => G' i ((θ, s), t) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    refine eventually_isFramedLinkBand (U := W.params ×ˢ (univ : Set ℝ))
      (W.isOpen_params.prod isOpen_univ) (fun i => ?_) (fun i θ _ => hper i θ.1 θ.2)
      ⟨W.zero_mem_params, trivial⟩ ?_
    · exact (hGsm i).comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contMDiff.contMDiffOn
          fun r hr => ⟨hr.1.1, trivial⟩
    · refine (?_ : (fun i t => G' i (((0, 0), s), t)) = fun i t => Φ i (s, t)) ▸ hΦ.2 s
      funext i t
      exact hG0 i (s, t)
  -- the open set
  have hopen : ∀ᶠ θ in 𝓝 ((0 : ℝ), (0 : E)), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (p, (pushed I W β (Φ S.index) (θ, p)).proj) ∈ O :=
    eventually_pushed_mem (hΦ.1 _) hβ hβ01 hdom hO (isCompact_Icc.prod isCompact_Icc) (hΦO _)
  -- validity
  have hval : ∀ᶠ θ in 𝓝 ((0 : ℝ), (0 : E)), ∀ a ∈ all, (spot a).index = S.index →
      ∀ p ∈ periodicSquare (spot a).centre.1 (spot a).centre.2 (2 * (spot a).radius) ∩
        Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (p, (pushed I W β (Φ S.index) (θ, p)).proj) ∈ (univ ×ˢ (spot a).window.dom : Set _) := by
    refine (Finset.eventually_all all).2 fun a ha => ?_
    by_cases hidx : (spot a).index = S.index
    · refine (eventually_pushed_mem (hΦ.1 _) hβ hβ01 hdom
        (isOpen_univ.prod (spot a).window.isOpen_dom) ((isCompact_Icc.prod isCompact_Icc).inter_left
          (isClosed_periodicSquare _ _ _)) fun p hp => ⟨trivial, ?_⟩).mono fun θ h _ => h
      exact hidx ▸ hvalid a ha p hp.1
    · exact .of_forall fun θ h => absurd h hidx
  -- regular hits
  have hkeep : ∀ᶠ θ in 𝓝 ((0 : ℝ), (0 : E)), ∀ x ∈ done, ∀ j,
      IsRegularHit I (fun p => G x.1 (θ, p)) (k j) x.2 := by
    refine hdone.eventually_forall_of_forall_eventually fun x hx => eventually_all.2 fun j => ?_
    have h := eventually_isRegularHit W.isOpen_params (hGsm x.1) (hk j) W.zero_mem_params
      (q := x.2) (by simpa [hG0] using hreg x hx j)
    have hl : Continuous fun r : (ℝ × E) × Fin n × ℝ × ℝ × ℝ => (r.1, r.2.2) := by fun_prop
    filter_upwards [(hl.tendsto' ((0, 0), x) ((0, 0), x.2) rfl).eventually h,
      ((continuous_fst.comp continuous_snd).tendsto' (((0 : ℝ), (0 : E)), x) x.1 rfl).eventually
        (isOpen_discrete {x.1} |>.eventually_mem rfl)] with r hr hi
    have hi' : r.2.1 = x.1 := hi
    rw [hi']
    exact hr
  -- choice of the push
  obtain ⟨θ, ⟨⟨hb, ho⟩, hv, hk'⟩, hθW, hθ⟩ := exists_push_isRegularHit (hΦ.1 S.index) hβ hβ01 hdom
    hE hk (core := {p | |p.1 - S.centre.1| < S.radius ∧
      |Real.sin (Real.pi * (p.2 - S.centre.2))| < S.radius})
    ((isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - S.centre.1|) (g := fun _ => S.radius) (by fun_prop)
      continuous_const).inter (isOpen_lt
        (f := fun p : ℝ × ℝ => |Real.sin (Real.pi * (p.2 - S.centre.2))|) (g := fun _ => S.radius)
        (by fun_prop) continuous_const))
    (fun p hp => squareBump_eq_one _ ⟨hp.1.le, hp.2.le⟩)
    (inter_mem (inter_mem hband hopen) (inter_mem hval hkeep))
  refine ⟨fun i p => G i (θ, p), ⟨fun i => ?_, fun s => ?_⟩, fun i p hp => hGout i θ p hp,
    fun i p hp => ?_, fun a ha p hp => ?_, hk', fun q h1 h2 j => ?_⟩
  · exact (hGsm i).comp_contMDiff (contDiff_const.prodMk contDiff_id).contMDiff
      fun p => ⟨hθW, trivial⟩
  · by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact hb s hs
    · refine (?_ : (fun i t => G i (θ, s, t)) = fun i t => Φ i (s, t)) ▸ hΦ.2 s
      funext i t
      exact hGout i θ (s, t) fun h => hs ⟨h.1.le, h.2.le⟩
  · by_cases h : i = S.index
    · subst h; simpa [G] using ho p hp
    · simpa [G, h] using hΦO i p hp
  · by_cases h : (spot a).index = S.index
    · by_cases hs : p.1 ∈ Icc (0 : ℝ) 1
      · set p' : ℝ × ℝ := (p.1, Int.fract p.2)
        have hp' : p' ∈ periodicSquare (spot a).centre.1 (spot a).centre.2
            (2 * (spot a).radius) := by
          refine ⟨hp.1, ?_⟩
          have e : Real.pi * (Int.fract p.2 - (spot a).centre.2) =
              Real.pi * (p.2 - (spot a).centre.2) - ⌊p.2⌋ * Real.pi := by
            rw [Int.fract]; ring
          rw [e, Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
          exact hp.2
        have := (hv a ha h p'
          ⟨hp', hs, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).2
        have e : G S.index (θ, p) = G S.index (θ, p') := by
          have := (hper S.index θ p.1).int_mul ⌊p.2⌋ p'.2
          simpa [p', Int.fract_add_floor] using this
        show (G (spot a).index (θ, p)).proj ∈ _
        rw [h, e]
        simpa [G] using this
      · show (G (spot a).index (θ, p)).proj ∈ _
        rw [hGout _ θ p fun h' => hs ⟨h'.1.le, h'.2.le⟩]
        exact hvalid a ha p hp
    · simpa [G, h] using hvalid a ha p hp
  · have := hθ j q ⟨h1, h2⟩
    simpa [G] using this

/-- A smooth family of framed links may be changed, inside the unit time interval and inside a given
open set around it, so that it meets given curves only regularly at the times of `[η, 1 - η]`. -/
theorem exists_regular_family (hE : Module.finrank ℝ E = 3) (hk : ∀ j, ContMDiff 𝓘(ℝ) I ∞ (k j))
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (hΦ : IsSmoothFamily Φ) {η : ℝ} (hη : 0 < η)
    {O : Set ((ℝ × ℝ) × M)} (hO : IsOpen O)
    (hΦO : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (p, (Φ i p).proj) ∈ O) :
    ∃ Ψ : Fin n → ℝ × ℝ → TangentBundle I M, IsSmoothFamily Ψ ∧
      (∀ i p, p.1 ∉ Ioo (0 : ℝ) 1 → Ψ i p = Φ i p) ∧
      (∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (p, (Ψ i p).proj) ∈ O) ∧
      ∀ i j (q : ℝ × ℝ × ℝ), q.1 ∈ Icc η (1 - η) → q.2.1 ∈ Icc (0 : ℝ) 1 →
        q.2.2 ∈ Icc (0 : ℝ) 1 → IsRegularHit I (Ψ i) (k j) q := by
  classical
  let C : Set (Fin n × ℝ × ℝ) := univ ×ˢ Icc η (1 - η) ×ˢ Icc (0 : ℝ) 1
  have hspot : ∀ x : C, ∃ S : Spot I M n, S.index = x.1.1 ∧ S.centre = x.1.2 ∧ S.IsValid Φ := by
    rintro ⟨⟨i, a, b⟩, -, ⟨ha, ha'⟩, -⟩
    obtain ⟨W, hW⟩ := exists_pushWindow (I := I) (Φ i (a, b)).proj
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (((FiberBundle.continuous_proj E _).comp (hΦ.1 i).continuous).continuousAt.preimage_mem_nhds
        (W.isOpen_dom.mem_nhds (show (Φ i (a, b)).proj ∈ W.dom from hW ▸ W.centre_mem_dom)))
    refine ⟨⟨i, (a, b), min δ η / 4, by positivity, W, ?_, ?_⟩, rfl, rfl, fun p hp => ?_⟩
    · show 2 * (min δ η / 4) < a
      linarith [min_le_right δ η]
    · show a < 1 - 2 * (min δ η / 4)
      linarith [min_le_right δ η]
    · obtain ⟨m, hm⟩ := exists_int_dist_le hp
      have hP : Φ i (p.1, p.2 - m) = Φ i p := by
        simpa using ((hΦ.2 p.1).periodic i).sub_int_mul_eq (x := p.2) m
      have := hball (show (p.1, p.2 - m) ∈ Metric.ball (a, b) δ from
        hm.trans_lt (by linarith [min_le_left δ η]))
      exact hP ▸ this
  choose spot hidx hcen hvalid using hspot
  have hC : IsCompact C := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  let U : C → Set (Fin n × ℝ × ℝ) := fun x => {y | y.1 = (spot x).index ∧
    |y.2.1 - (spot x).centre.1| < (spot x).radius / 2 ∧
    |Real.sin (Real.pi * (y.2.2 - (spot x).centre.2))| < (spot x).radius / 2}
  have hU : ∀ x, IsOpen (U x) := fun x =>
    ((isOpen_discrete {(spot x).index}).preimage continuous_fst).inter
      ((isOpen_lt (f := fun y : Fin n × ℝ × ℝ => |y.2.1 - (spot x).centre.1|)
        (g := fun _ => (spot x).radius / 2) (by fun_prop) continuous_const).inter (isOpen_lt
        (f := fun y : Fin n × ℝ × ℝ => |Real.sin (Real.pi * (y.2.2 - (spot x).centre.2))|)
        (g := fun _ => (spot x).radius / 2) (by fun_prop) continuous_const))
  obtain ⟨all, hall⟩ := hC.elim_finite_subcover U hU fun x hx => mem_iUnion.2
    ⟨⟨x, hx⟩, (hidx ⟨x, hx⟩).symm, by simp [hcen, half_pos (spot ⟨x, hx⟩).radius_pos],
      by simp [hcen, half_pos (spot ⟨x, hx⟩).radius_pos]⟩
  let core : C → Set (Fin n × ℝ × ℝ × ℝ) := fun x => {y | y.1 = (spot x).index ∧
    (y.2.1, y.2.2.1) ∈ periodicSquare (spot x).centre.1 (spot x).centre.2 ((spot x).radius / 2) ∧
    y.2.1 ∈ Icc (0 : ℝ) 1 ∧ y.2.2.1 ∈ Icc (0 : ℝ) 1 ∧ y.2.2.2 ∈ Icc (0 : ℝ) 1}
  have hcore : ∀ x, IsCompact (core x) := fun x => by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))) ?_
      fun y hy => ⟨trivial, hy.2.2⟩
    exact (isClosed_eq continuous_fst continuous_const).inter
      (((isClosed_periodicSquare _ _ _).preimage (by fun_prop :
          Continuous fun y : Fin n × ℝ × ℝ × ℝ => (y.2.1, y.2.2.1))).inter
        ((isClosed_Icc.preimage (by fun_prop : Continuous fun y : Fin n × ℝ × ℝ × ℝ => y.2.1)).inter
          ((isClosed_Icc.preimage
            (by fun_prop : Continuous fun y : Fin n × ℝ × ℝ × ℝ => y.2.2.1)).inter
            (isClosed_Icc.preimage
              (by fun_prop : Continuous fun y : Fin n × ℝ × ℝ × ℝ => y.2.2.2)))))
  have key : ∀ part : Finset C, ∃ Ψ : Fin n → ℝ × ℝ → TangentBundle I M, IsSmoothFamily Ψ ∧
      (∀ i p, p.1 ∉ Ioo (0 : ℝ) 1 → Ψ i p = Φ i p) ∧
      (∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (p, (Ψ i p).proj) ∈ O) ∧
      (∀ x ∈ all ∪ part, (spot x).IsValid Ψ) ∧
      ∀ x ∈ part, ∀ y ∈ core x, ∀ j, IsRegularHit I (Ψ y.1) (k j) y.2 := by
    intro part
    induction part using Finset.induction_on generalizing all with
    | empty => exact ⟨Φ, hΦ, fun _ _ _ => rfl, hΦO, fun x _ => hvalid x, by simp⟩
    | insert a part _ ih =>
      obtain ⟨Ψ, hΨ, hout, hin, hv, hr⟩ := ih (insert a all) fun x hx => by
        obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (hall hx)
        exact mem_iUnion₂.2 ⟨y, Finset.mem_insert_of_mem hy, hy'⟩
      obtain ⟨Ψ', hΨ', hout', hin', hv', hr', hnew⟩ := exists_regular_step hE hk hΨ (spot a)
        (hv a (by simp)) (insert a all ∪ part) spot (fun x hx => hv x hx)
        (⋃ x ∈ part, core x) (part.isCompact_biUnion fun x _ => hcore x)
        (fun y hy => by obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy; exact hr x hx y hy) hO hin
      refine ⟨Ψ', hΨ', fun i p hp => (hout' i p hp).trans (hout i p hp), hin',
        fun x hx => hv' x (by simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto),
        fun x hx y hy j => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · have := hnew y.2 (hy.2.1.1.trans_lt (half_lt_self (spot x).radius_pos))
          (hy.2.1.2.trans_lt (half_lt_self (spot x).radius_pos)) j
        rwa [← hy.1] at this
      · exact hr' y (mem_iUnion₂.2 ⟨x, hx, hy⟩) j
  obtain ⟨Ψ, hΨ, hout, hin, -, hr⟩ := key all
  refine ⟨Ψ, hΨ, hout, hin, fun i j q h1 h2 h3 => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hall (show (i, q.1, q.2.1) ∈ C from ⟨trivial, h1, h2⟩))
  exact hr x hx (i, q) ⟨hy.1, ⟨hy.2.1.le, hy.2.2.le⟩,
    ⟨by linarith [h1.1], by linarith [h1.2]⟩, h2, h3⟩ j

end Canon.Skein
