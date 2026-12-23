import Canon.Other.Proofs.Lemmas.Topology.Plane.CollarImage
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing a Jordan domain back over thin bands of collars

A Jordan domain with thin bands of finitely many collars removed is carried onto the whole domain
by pushing along the collars. The push is a homeomorphism of the closures, has positive Jacobian
on the open domain, and in each collar is given by an explicit formula.

## Main definitions

* `Canon.BoundaryCollar.pushStrip l`: the push in the coordinates of a collar.
* `Canon.BoundaryCollar.remainder c l`, `Canon.BoundaryCollar.openRemainder c l`: what is left.
* `Canon.BoundaryCollar.push c l`: the push.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology ContDiff

namespace Canon

/-- The profile of the push: increasing, `0` at `1` and the identity from `3` on. -/
def pushProfile (x : ℝ) : ℝ := x - 1 + Real.smoothTransition (x - 2)

/-- The profile is smooth. -/
lemma contDiff_pushProfile : ContDiff ℝ ∞ pushProfile :=
  (contDiff_id.sub contDiff_const).add
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The profile vanishes at one. -/
lemma pushProfile_one : pushProfile 1 = 0 := by
  simp [pushProfile, Real.smoothTransition.zero_of_nonpos (show (1 : ℝ) - 2 ≤ 0 by norm_num)]

/-- The profile is the identity from three on. -/
lemma pushProfile_of_three_le {x : ℝ} (hx : 3 ≤ x) : pushProfile x = x := by
  simp [pushProfile, Real.smoothTransition.one_of_one_le (show 1 ≤ x - 2 by linarith)]

/-- The profile is strictly increasing. -/
lemma strictMono_pushProfile : StrictMono pushProfile := fun x y h => by
  have := Real.smoothTransition.monotone (show x - 2 ≤ y - 2 by linarith)
  simp only [pushProfile]
  linarith

/-- The profile has positive derivative. -/
lemma deriv_pushProfile_pos (x : ℝ) : 0 < deriv pushProfile x := by
  have h : DifferentiableAt ℝ (fun y : ℝ => Real.smoothTransition (y - 2)) x :=
    ((Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)).differentiable
      one_ne_zero x
  have e : deriv pushProfile x = 1 + deriv (fun y : ℝ => Real.smoothTransition (y - 2)) x :=
    (((hasDerivAt_id x).sub_const 1).add h.hasDerivAt).deriv
  have : 0 ≤ deriv (fun y : ℝ => Real.smoothTransition (y - 2)) x :=
    Monotone.deriv_nonneg (fun a b hab => Real.smoothTransition.monotone (by linarith))
  linarith

namespace BoundaryCollar

/-- The push in the coordinates of a collar, for the width `l`. -/
def pushStrip (l : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, l p.1 * pushProfile (p.2 / l p.1))

variable {l : ℝ → ℝ}

/-- The push in coordinates is smooth. -/
lemma contDiff_pushStrip (hl : ContDiff ℝ ∞ l) (hpos : ∀ s, 0 < l s) :
    ContDiff ℝ ∞ (pushStrip l) :=
  contDiff_fst.prodMk ((hl.comp contDiff_fst).mul (contDiff_pushProfile.comp
    (contDiff_snd.div (hl.comp contDiff_fst) fun p => (hpos p.1).ne')))

/-- The push in coordinates fixes what is above the threefold band. -/
lemma pushStrip_of_le (hpos : ∀ s, 0 < l s) {p : ℝ × ℝ} (h : 3 * l p.1 ≤ p.2) :
    pushStrip l p = p := by
  have h' : 3 ≤ p.2 / l p.1 := (le_div_iff₀ (hpos _)).2 h
  simp only [pushStrip, pushProfile_of_three_le h']
  rw [mul_div_cancel₀ _ (hpos p.1).ne']

/-- The push in coordinates carries the graph of the width to the base line. -/
lemma pushStrip_base (hpos : ∀ s, 0 < l s) (s : ℝ) : pushStrip l (s, l s) = (s, 0) := by
  simp [pushStrip, div_self (hpos s).ne', pushProfile_one]

/-- The push in coordinates is injective. -/
lemma injective_pushStrip (hpos : ∀ s, 0 < l s) : Injective (pushStrip l) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  have := strictMono_pushProfile.injective (mul_left_cancel₀ (hpos _).ne' h)
  simp [div_left_inj' (hpos s).ne'] at this
  rw [this]

/-- What is above the graph stays in the closed upper half. -/
lemma snd_pushStrip_nonneg (hpos : ∀ s, 0 < l s) {p : ℝ × ℝ} (h : l p.1 ≤ p.2) :
    0 ≤ (pushStrip l p).2 := by
  refine mul_nonneg (hpos _).le ?_
  rw [← pushProfile_one]
  exact strictMono_pushProfile.monotone ((le_div_iff₀ (hpos _)).2 (by simpa using h))

/-- What is strictly above the graph stays strictly above the base line. -/
lemma snd_pushStrip_pos (hpos : ∀ s, 0 < l s) {p : ℝ × ℝ} (h : l p.1 < p.2) :
    0 < (pushStrip l p).2 := by
  refine mul_pos (hpos _) ?_
  rw [← pushProfile_one]
  exact strictMono_pushProfile ((lt_div_iff₀ (hpos _)).2 (by simpa using h))

/-- The threefold band is not left by the push. -/
lemma snd_pushStrip_le (hpos : ∀ s, 0 < l s) {p : ℝ × ℝ} (h : p.2 ≤ 3 * l p.1) :
    (pushStrip l p).2 ≤ 3 * l p.1 := by
  rw [pushStrip, mul_comm 3]
  refine mul_le_mul_of_nonneg_left ?_ (hpos _).le
  rw [← pushProfile_of_three_le (le_refl (3 : ℝ))]
  exact strictMono_pushProfile.monotone ((div_le_iff₀ (hpos _)).2 h)

/-- The push in coordinates covers the threefold band. -/
lemma exists_pushStrip_eq (hpos : ∀ s, 0 < l s) {q : ℝ × ℝ} (h₀ : 0 ≤ q.2)
    (h₁ : q.2 ≤ 3 * l q.1) : ∃ t ∈ Icc (l q.1) (3 * l q.1), pushStrip l (q.1, t) = q := by
  have hl := hpos q.1
  obtain ⟨x, hx, hxq⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 3 by norm_num)
    contDiff_pushProfile.continuous.continuousOn (show q.2 / l q.1 ∈ _ from
    ⟨by rw [pushProfile_one]; positivity, by
      rw [pushProfile_of_three_le le_rfl, div_le_iff₀ hl]; exact h₁⟩)
  refine ⟨x * l q.1, ⟨le_mul_of_one_le_left hl.le hx.1, mul_le_mul_of_nonneg_right hx.2 hl.le⟩,
    ?_⟩
  simp only [pushStrip, mul_div_cancel_right₀ _ hl.ne', hxq, mul_div_cancel₀ _ hl.ne']

/-- The differential of the push in collar coordinates is triangular with positive diagonal. -/
lemma fderiv_pushStrip (hl : ContDiff ℝ ∞ l) (hpos : ∀ s, 0 < l s) (p : ℝ × ℝ) :
    ∃ x y : ℝ, 0 < y ∧
      fderiv ℝ (pushStrip l) p (1, 0) = (1 : ℝ) • (1, 0) + x • (0, 1) ∧
      fderiv ℝ (pushStrip l) p (0, 1) = (0 : ℝ) • (1, 0) + y • (0, 1) := by
  have hd : DifferentiableAt ℝ (pushStrip l) p :=
    (contDiff_pushStrip hl hpos).differentiable (by simp) p
  set A := fderiv ℝ (pushStrip l) p
  have h1 : ∀ v, (A v).1 = v.1 := fun v => by
    have := (hasFDerivAt_fst.comp p hd.hasFDerivAt).unique
      (show HasFDerivAt (fun q : ℝ × ℝ => (pushStrip l q).1) _ p from hasFDerivAt_fst)
    exact congrArg (fun B : ℝ × ℝ →L[ℝ] ℝ => B v) this
  have h2 : (A (0, 1)).2 = deriv pushProfile (p.2 / l p.1) := by
    have hline : HasDerivAt (fun t : ℝ => (p.1, t)) ((0, 1) : ℝ × ℝ) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h := hd.hasFDerivAt.comp_hasDerivAt p.2 hline
    have h' : HasDerivAt (fun t => l p.1 * pushProfile (t / l p.1))
        (deriv pushProfile (p.2 / l p.1)) p.2 := by
      have := ((contDiff_pushProfile.differentiable (by simp) _).hasDerivAt.comp p.2
        ((hasDerivAt_id p.2).div_const (l p.1))).const_mul (l p.1)
      refine this.congr_deriv ?_
      simp only [id_eq]
      field_simp [(hpos p.1).ne']
    exact (show HasDerivAt (fun t => l p.1 * pushProfile (t / l p.1)) (A (0, 1)).2 p.2 from
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt p.2 h).unique h'
  refine ⟨(A (1, 0)).2, _, h2 ▸ deriv_pushProfile_pos _, ?_, ?_⟩
  · exact Prod.ext (by simp [h1]) (by simp)
  · exact Prod.ext (by simp [h1]) (by simp)

variable {U : Set ℂ} {ι : Type*} (c : ι → BoundaryCollar U) (l : ι → ℝ → ℝ)

/-- What the thin open bands leave of the closed domain. -/
def remainder : Set ℂ :=
  closure U \ ⋃ i, c i '' (halfStrip ∩ {p | p.2 < l i p.1})

/-- What the thin closed bands leave of the open domain. -/
def openRemainder : Set ℂ := U \ ⋃ i, (c i).band (l i)

/-- The push along all the collars. -/
def push (z : ℂ) : ℂ :=
  open scoped Classical in
  if h : ∃ i, z ∈ c i '' bandDomain (fun s => 3 * l i s) then
    c h.choose (pushStrip (l h.choose) ((c h.choose).inv z))
  else z

/-- The widths are smooth and thin, and the threefold bands of different collars are disjoint. -/
structure IsPushWidth : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (l i)
  thin : ∀ i, (c i).IsThin fun s => 3 * l i s
  separated : Pairwise fun i j =>
    Disjoint (c i '' bandDomain (fun s => 3 * l i s)) ((c j).band fun s => 3 * l j s)

variable {c l}

namespace IsPushWidth

variable (h : IsPushWidth c l)

include h

/-- The widths are positive. -/
lemma pos (i : ι) (s : ℝ) : 0 < l i s := by linarith [(h.thin i s).1]

/-- The threefold widths are below one. -/
lemma three_mul_lt_one (i : ι) (s : ℝ) : 3 * l i s < 1 := (h.thin i s).2.1

/-- The threefold bands lie in the half strip. -/
lemma mem_halfStrip {i : ι} {p : ℝ × ℝ} (hp : p ∈ bandDomain fun s => 3 * l i s) :
    p ∈ halfStrip :=
  (h.thin i).bandDomain_subset hp

/-- In a band the push is given in the coordinates of its collar. -/
lemma push_apply {i : ι} {p : ℝ × ℝ} (hp : p ∈ bandDomain fun s => 3 * l i s) :
    push c l (c i p) = c i (pushStrip (l i) p) := by
  have he : ∃ j, c i p ∈ c j '' bandDomain (fun s => 3 * l j s) := ⟨i, p, hp, rfl⟩
  have hj : he.choose = i := by_contra fun hne =>
    disjoint_left.1 (h.separated hne) he.choose_spec (.inl ⟨p, hp, rfl⟩)
  rw [push, dif_pos he, hj, (c i).inv_apply (h.mem_halfStrip hp)]

omit h in
/-- Off all bands the push is the identity. -/
lemma push_of_notMem {z : ℂ} (hz : ∀ i, z ∉ c i '' bandDomain (fun s => 3 * l i s)) :
    push c l z = z :=
  dif_neg fun ⟨i, hi⟩ => hz i hi

/-- In a collar and away from the other bands, the push is the push in coordinates. -/
lemma push_apply_of_forall {i : ι} {p : ℝ × ℝ} (hp : p ∈ halfStrip)
    (hj : ∀ j ≠ i, c i p ∉ c j '' bandDomain (fun s => 3 * l j s)) :
    push c l (c i p) = c i (pushStrip (l i) p) := by
  by_cases hle : p.2 ≤ 3 * l i p.1
  · exact h.push_apply ⟨hp.1, hle⟩
  rw [pushStrip_of_le (h.pos i) (le_of_not_ge hle), push_of_notMem fun j => ?_]
  rcases eq_or_ne j i with rfl | hne
  · rintro ⟨q, hq, hqp⟩
    exact hle ((c j).injOn (h.mem_halfStrip hq) hp hqp ▸ hq.2)
  · exact hj j hne

/-- Between the graph and the top of the band the push in coordinates stays in the band. -/
lemma pushStrip_mem {i : ι} {p : ℝ × ℝ} (h₁ : l i p.1 ≤ p.2)
    (h₂ : p.2 ≤ 3 * l i p.1) : pushStrip (l i) p ∈ bandDomain fun s => 3 * l i s :=
  ⟨snd_pushStrip_nonneg (h.pos i) h₁, snd_pushStrip_le (h.pos i) h₂⟩

omit h in
/-- A collar point of the remainder is on or above the graph. -/
lemma le_of_mem_remainder {z : ℂ} (hz : z ∈ remainder c l) {i : ι} {p : ℝ × ℝ}
    (hp : p ∈ halfStrip) (hpz : c i p = z) : l i p.1 ≤ p.2 :=
  le_of_not_gt fun hlt => hz.2 (mem_iUnion.2 ⟨i, p, ⟨hp, hlt⟩, hpz⟩)

/-- What is left of the closed domain is compact. -/
lemma isCompact_remainder (hU : IsJordanDomain U) [Finite ι] : IsCompact (remainder c l) := by
  have hcl : IsCompact (closure U) := hU.isBounded.isCompact_closure
  refine hcl.of_isClosed_subset ?_ sdiff_subset
  have he : remainder c l =
      closure U ∩ ⋂ i, (closure U \ c i '' (halfStrip ∩ {p | p.2 < l i p.1})) := by
    ext
    simp only [remainder, Set.mem_sdiff, mem_iUnion, mem_inter_iff, mem_iInter]
    grind
  rw [he]
  exact hcl.isClosed.inter (isClosed_iInter fun i => ((c i).isCompact_closure_diff_image hU
    (isOpen_lt continuous_snd ((h.contDiff i).continuous.comp continuous_fst))).isClosed)

/-- The open remainder is open. -/
lemma isOpen_openRemainder (hU : IsJordanDomain U) [Finite ι] : IsOpen (openRemainder c l) :=
  hU.isOpen.sdiff (isClosed_iUnion_of_finite fun i =>
    (((h.thin i).mono (h.pos i) fun s => by linarith [h.pos i s]).isCompact_band
      (h.contDiff i).continuous).isClosed)

/-- The push lands in the closed domain. -/
lemma mapsTo_push : MapsTo (push c l) (remainder c l) (closure U) := by
  intro z hz
  by_cases hex : ∃ i, z ∈ c i '' bandDomain (fun s => 3 * l i s)
  · obtain ⟨i, p, hp, rfl⟩ := hex
    rw [h.push_apply hp]
    exact (c i).mapsTo_closure (h.mem_halfStrip
      (h.pushStrip_mem (le_of_mem_remainder hz (h.mem_halfStrip hp) rfl) hp.2))
  · rw [push_of_notMem fun i hi => hex ⟨i, hi⟩]
    exact hz.1

/-- Within a band the push stays within the band. -/
lemma push_mem_band {z : ℂ} (hz : z ∈ remainder c l) {i : ι}
    (hi : z ∈ c i '' bandDomain (fun s => 3 * l i s)) :
    push c l z ∈ c i '' bandDomain (fun s => 3 * l i s) := by
  obtain ⟨p, hp, rfl⟩ := hi
  rw [h.push_apply hp]
  exact mem_image_of_mem _
    (h.pushStrip_mem (le_of_mem_remainder hz (h.mem_halfStrip hp) rfl) hp.2)

/-- The push is injective on the remainder. -/
lemma injOn_push : InjOn (push c l) (remainder c l) := by
  intro z hz z' hz' heq
  by_cases hex : ∃ i, z ∈ c i '' bandDomain (fun s => 3 * l i s)
  · obtain ⟨i, hi⟩ := hex
    by_cases hex' : ∃ j, z' ∈ c j '' bandDomain (fun s => 3 * l j s)
    · obtain ⟨j, hj⟩ := hex'
      obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (h.separated hne)
        (h.push_mem_band hz hi) (.inl (heq ▸ h.push_mem_band hz' hj))
      obtain ⟨p, hp, rfl⟩ := hi
      obtain ⟨q, hq, rfl⟩ := hj
      rw [h.push_apply hp, h.push_apply hq] at heq
      rw [injective_pushStrip (h.pos i) ((c i).injOn
        (h.mem_halfStrip (h.pushStrip_mem (le_of_mem_remainder hz (h.mem_halfStrip hp) rfl) hp.2))
        (h.mem_halfStrip (h.pushStrip_mem (le_of_mem_remainder hz' (h.mem_halfStrip hq) rfl) hq.2))
        heq)]
    · refine absurd ⟨i, ?_⟩ hex'
      rw [← push_of_notMem fun j hj => hex' ⟨j, hj⟩, ← heq]
      exact h.push_mem_band hz hi
  · rw [push_of_notMem fun i hi => hex ⟨i, hi⟩] at heq
    by_cases hex' : ∃ j, z' ∈ c j '' bandDomain (fun s => 3 * l j s)
    · obtain ⟨j, hj⟩ := hex'
      exact absurd ⟨j, heq ▸ h.push_mem_band hz' hj⟩ hex
    · rwa [push_of_notMem fun j hj => hex' ⟨j, hj⟩] at heq

/-- A band lies in its threefold band. -/
lemma mem_band_of_mem_band {z : ℂ} {i : ι} (hz : z ∈ (c i).band (l i)) :
    z ∈ (c i).band fun s => 3 * l i s :=
  hz.imp (fun ⟨p, hp, hpz⟩ => ⟨p, ⟨hp.1, hp.2.trans (by linarith [h.pos i p.1])⟩, hpz⟩) id

/-- The open remainder is the part of the remainder that is pushed into the domain. -/
lemma openRemainder_eq (hU : IsJordanDomain U) :
    openRemainder c l = remainder c l ∩ push c l ⁻¹' U := by
  have hends : ∀ i, ∀ x ∈ ({(c i).left, (c i).right} : Set ℂ), x ∉ U := by
    rintro i x (rfl | rfl) hx
    exacts [(hU.isOpen.frontier_eq ▸ (c i).left_mem_frontier).2 hx,
      (hU.isOpen.frontier_eq ▸ (c i).right_mem_frontier).2 hx]
  ext z
  constructor
  · rintro ⟨hzU, hz⟩
    have hrem : z ∈ remainder c l := by
      refine ⟨subset_closure hzU, fun hz' => hz ?_⟩
      obtain ⟨i, p, ⟨hp, hlt⟩, hpz⟩ := mem_iUnion.1 hz'
      exact mem_iUnion.2 ⟨i, .inl ⟨p, ⟨hp.1, hlt.le⟩, hpz⟩⟩
    refine ⟨hrem, ?_⟩
    show push c l z ∈ U
    by_cases hex : ∃ i, z ∈ c i '' bandDomain (fun s => 3 * l i s)
    · obtain ⟨i, p, hp, rfl⟩ := hex
      have hlt : l i p.1 < p.2 := lt_of_not_ge fun hle =>
        hz (mem_iUnion.2 ⟨i, .inl ⟨p, ⟨hp.1, hle⟩, rfl⟩⟩)
      rw [h.push_apply hp]
      exact (c i).mapsTo ⟨snd_pushStrip_pos (h.pos i) hlt,
        (snd_pushStrip_le (h.pos i) hp.2).trans_lt (h.three_mul_lt_one i _)⟩
    · rwa [push_of_notMem fun i hi => hex ⟨i, hi⟩]
  · rintro ⟨hz, hzU⟩
    have hzU' : z ∈ U := by
      by_cases hex : ∃ i, z ∈ c i '' bandDomain (fun s => 3 * l i s)
      · obtain ⟨i, p, hp, rfl⟩ := hex
        have := le_of_mem_remainder hz (h.mem_halfStrip hp) rfl
        exact (c i).mapsTo ⟨(h.pos i p.1).trans_le this, (h.mem_halfStrip hp).2⟩
      · rwa [mem_preimage, push_of_notMem fun i hi => hex ⟨i, hi⟩] at hzU
    refine ⟨hzU', fun hz' => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
    rcases hi with ⟨p, hp, rfl⟩ | hi
    · have hp' : p ∈ bandDomain fun s => 3 * l i s :=
        ⟨hp.1, hp.2.trans (by linarith [h.pos i p.1])⟩
      have he : p.2 = l i p.1 :=
        hp.2.antisymm (le_of_mem_remainder hz (h.mem_halfStrip hp') rfl)
      rw [mem_preimage, h.push_apply hp', show p = (p.1, l i p.1) from Prod.ext rfl he,
        pushStrip_base (h.pos i)] at hzU
      exact (hU.isOpen.frontier_eq ▸ (c i).base_mem_frontier p.1).2 hzU
    · exact hends i z hi hzU'

/-- The push covers the closed domain. -/
lemma image_push : push c l '' remainder c l = closure U := by
  refine h.mapsTo_push.image_subset.antisymm fun y hy => ?_
  by_cases hex : ∃ i, y ∈ c i '' bandDomain (fun s => 3 * l i s)
  · obtain ⟨i, q, hq, rfl⟩ := hex
    obtain ⟨t, ht, hpt⟩ := exists_pushStrip_eq (h.pos i) hq.1 hq.2
    have hb : (q.1, t) ∈ bandDomain fun s => 3 * l i s :=
      ⟨(h.pos i _).le.trans ht.1, ht.2⟩
    refine ⟨c i (q.1, t), ⟨(c i).mapsTo_closure (h.mem_halfStrip hb), fun h' => ?_⟩, ?_⟩
    · obtain ⟨j, r, ⟨hr, hrl⟩, hre⟩ := mem_iUnion.1 h'
      have hrb : r ∈ bandDomain fun s => 3 * l j s :=
        ⟨hr.1, hrl.le.trans (by linarith [h.pos j r.1])⟩
      obtain rfl : i = j := by_contra fun hne =>
        disjoint_left.1 (h.separated hne) (mem_image_of_mem _ hb) (.inl ⟨r, hrb, hre⟩)
      obtain rfl := (c i).injOn hr (h.mem_halfStrip hb) hre
      exact (not_lt.2 ht.1) hrl
    · rw [h.push_apply hb, hpt]
  · refine ⟨y, ⟨hy, fun h' => ?_⟩, push_of_notMem fun i hi => hex ⟨i, hi⟩⟩
    obtain ⟨j, r, ⟨hr, hrl⟩, hre⟩ := mem_iUnion.1 h'
    exact hex ⟨j, r, ⟨hr.1, hrl.le.trans (by linarith [h.pos j r.1])⟩, hre⟩

end IsPushWidth

end BoundaryCollar

end Canon

end
