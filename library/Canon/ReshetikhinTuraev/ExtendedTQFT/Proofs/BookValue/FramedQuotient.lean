/-
A manifold obtained by surgery on a framed closed pure braid as a quotient of the page times the
interval.
-/
import Canon.Lemmas.Knot.TubeTwist
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.HoleTurn

/-!
# The open book of a framed pure braid

Surgery along the closure of a pure braid word, framed by the blackboard framing changed by the
integers `κ`, composes with the open book of the braid, turned about its holes, to a map of the
page times the interval.  It is continuous and surjective, collapses the intervals over the
boundary of the page and glues the two ends of the interval by the monodromy followed by `-κ k`
full turns about the hole `k`.

## Main definitions

* `ReshetikhinTuraev.BookValue.framedMonodromy w κ`: the monodromy.
* `ReshetikhinTuraev.BookValue.framedBook w κ`: the open book turned about its holes.
* `ReshetikhinTuraev.BookValue.framedMap`: the map to the manifold.

## Main results

* `continuousOn_framedMap`, `exists_framedMap_eq`, `framedMap_eq_iff`: it is the quotient.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Filter Set Braid Braid.ClosedBraid DefectTQFT.SurgeryHQFT.OpenBook
open Metric (sphere)

noncomputable section

namespace ReshetikhinTuraev.BookValue

variable {n m : ℕ} (w : List (Fin (n - 1) × Bool)) (κ : Fin n → ℤ)

/-- The monodromy of the framed pure braid: the page is turned about its holes and then moved
along the braid. -/
def framedMonodromy (p : ℂ) : ℂ :=
  monodromy w (holeTurn κ 1 p)

/-- **The open book turned about its holes.** -/
def framedBook (x : ℂ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  book w (holeTurn κ x.2 x.1, x.2)

variable {w}

theorem framedMonodromy_mem_page_iff {p : ℂ} : framedMonodromy w κ p ∈ page n ↔ p ∈ page n :=
  monodromy_mem_page_iff.trans (holeTurn_mem_page_iff κ)

theorem framedMonodromy_injective : Function.Injective (framedMonodromy w κ) :=
  (turn_injective w _).comp (holeTurn_injective κ 1)

/-- Near the holes the monodromy of a pure braid is a full number of turns, so on the hole it is
the identity. -/
theorem framedMonodromy_of_near (hw : strandPerm w = 1) {p : ℂ} {k : Fin n}
    (h : ‖p - k.val‖ ≤ 1 / 15) : framedMonodromy w κ p = p := by
  have e : turnFactor κ k 1 ‖p - k.val‖ = 1 := by
    rw [turnFactor, turnProfile_of_le h, Complex.exp_eq_one_iff]
    exact ⟨-κ k, by push_cast; ring⟩
  have h' : holeTurn κ 1 p = p := by
    rw [holeTurn_of_near κ (k := k) (by linarith), e, one_mul]
    ring
  rw [framedMonodromy, h', turn_length_sub_slot (k := k) (by linarith), hw, Equiv.Perm.one_apply]
  ring

theorem framedMonodromy_of_outer {p : ℂ} (h : ‖p + 9‖ = n + 9) : framedMonodromy w κ p = p := by
  rw [framedMonodromy, holeTurn_of_norm_add_nine κ h.ge, monodromy, turn_of_notMem_box]
  exact fun hb => (norm_add_nine_lt_of_safe hb.2.1.le hb.1.le hb.2.2.le).ne h

theorem framedMonodromy_of_boundary (hw : strandPerm w = 1) {p : ℂ} (hp : p ∈ page n)
    (h : p ∉ pageInterior n) : framedMonodromy w κ p = p := by
  by_cases hk : ∃ k : Fin n, ‖p - k.val‖ ≤ 1 / 15
  · obtain ⟨k, hk⟩ := hk
    exact framedMonodromy_of_near κ hw hk
  · push Not at hk
    exact framedMonodromy_of_outer κ (hp.1.antisymm (not_lt.1 fun hlt =>
      h ⟨hlt, fun k => lt_trans (by norm_num) (hk k)⟩))

theorem forall_lt_norm_framedMonodromy_sub (hw : strandPerm w = 1) {p : ℂ}
    (h : ∀ k : Fin n, 1 / 20 < ‖p - k.val‖) (k : Fin n) :
    1 / 20 < ‖framedMonodromy w κ p - k.val‖ := by
  by_contra hk
  have e := framedMonodromy_of_near κ hw (p := framedMonodromy w κ p) (k := k)
    ((not_lt.1 hk).trans (by norm_num))
  rw [framedMonodromy_injective κ e] at hk
  exact hk (h k)

/-- The time `1` is the time `0` after the monodromy. -/
theorem framedBook_one (p : ℂ) :
    framedBook w κ (p, 1) = framedBook w κ (framedMonodromy w κ p, 0) := by
  rw [framedBook, framedBook, book_one, holeTurn_zero]
  rfl

theorem continuousOn_framedBook : ContinuousOn (framedBook w κ) (page n ×ˢ univ) :=
  continuousOn_book.comp ((continuousOn_holeTurn κ).prodMk continuousOn_snd) fun _ hx =>
    ⟨(holeTurn_mem_page_iff κ).2 hx.1, mem_univ _⟩

theorem framedBook_outer_time {p : ℂ} (h : ‖p + 9‖ = n + 9) (t t' : ℝ) :
    framedBook w κ (p, t) = framedBook w κ (p, t') := by
  rw [framedBook, framedBook, holeTurn_of_norm_add_nine κ h.ge, holeTurn_of_norm_add_nine κ h.ge]
  exact book_outer_time h t t'

/-- The fibres of the turned open book off the holes. -/
theorem eq_of_framedBook_eq {p q : ℂ} (hp : p ∈ page n) (hp' : ∀ k : Fin n, 1 / 20 < ‖p - k.val‖)
    (hq : q ∈ page n) (hq' : ∀ k : Fin n, 1 / 20 < ‖q - k.val‖) {t t' : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1)
    (e : framedBook w κ (p, t) = framedBook w κ (q, t')) : p = q ∧ (t = t' ∨ ‖p + 9‖ = n + 9) := by
  obtain ⟨e₁, e₂⟩ := eq_of_book_eq ((holeTurn_mem_page_iff κ).2 hp)
    ((forall_lt_norm_holeTurn_sub_iff κ).2 hp') ((holeTurn_mem_page_iff κ).2 hq)
    ((forall_lt_norm_holeTurn_sub_iff κ).2 hq') ht ht' e
  rcases e₂ with rfl | h
  · exact ⟨holeTurn_injective κ t e₁, Or.inl rfl⟩
  · have e₃ : holeTurn κ t p = p := by
      have := holeTurn_of_norm_add_nine κ (t := -t) h.ge
      rwa [holeTurn_neg, eq_comm] at this
    have e₄ : holeTurn κ t' q = q := by
      have := holeTurn_of_norm_add_nine κ (t := -t') (e₁ ▸ h.ge)
      rwa [holeTurn_neg, eq_comm] at this
    rw [e₃] at e₁ h
    exact ⟨e₁.trans e₄, Or.inr h⟩

variable {f : Fin m → Fin n} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The turned open book covers the complement of the closed braid. -/
theorem exists_framedBook_eq (hL : IsClosedBraidFrom w f L)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : ∀ c u, L.toSphere c u ≠ y) :
    ∃ p ∈ page n, (∀ k : Fin n, 1 / 20 < ‖p - k.val‖) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, framedBook w κ (p, t) = y := by
  obtain ⟨p, hp, hp', t, ht, e⟩ := exists_book_eq hL hy
  refine ⟨holeTurn κ (-t) p, (holeTurn_mem_page_iff κ).2 hp,
    (forall_lt_norm_holeTurn_sub_iff κ).2 hp', t, ht, ?_⟩
  rw [framedBook, holeTurn_turn_neg, e]

theorem framedBook_mem_complement (hL : IsClosedBraidFrom w f L) {p : ℂ} (hp : p ∈ page n)
    (hp' : ∀ k : Fin n, 1 / 20 < ‖p - k.val‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    framedBook w κ (p, t) ∈ L.toSphere.complement :=
  book_mem_complement hL ((holeTurn_mem_page_iff κ).2 hp)
    ((forall_lt_norm_holeTurn_sub_iff κ).2 hp') ht

/-! ### Near the holes -/

variable {M : Type*} {T₁ : Knot.Tube L} {ε : ℝ}
  {σ₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {h : Fin m → ℝ × ℂ → M} {s : Fin m → ℤ}
  {κ : Fin n → ℤ} {fr : Fin m → ℤ}

theorem minimalPeriod_strandPerm (hw : strandPerm w = 1) (k : Fin n) :
    Function.minimalPeriod (strandPerm w) k = 1 := by
  rw [hw]
  exact Function.minimalPeriod_eq_one_iff_isFixedPt.2 rfl

theorem slotDir_turnFactor_mul (k : Fin n) (t d : ℝ) (o : ℂ) :
    slotDir (turnFactor κ k t d * o) =
      Complex.exp ((2 * Real.pi * κ k * t * turnProfile d : ℝ) * I) * slotDir o := by
  rw [slotDir, slotDir, norm_mul, norm_turnFactor, one_mul, map_mul, turnFactor, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [show ((-(2 * Real.pi * κ k * t * turnProfile d) : ℝ) : ℂ) * -I =
    ((2 * Real.pi * κ k * t * turnProfile d : ℝ) : ℂ) * I by push_cast; ring]
  ring

/-- **Near a hole the turned open book runs in the twisted round tube.** -/
theorem framedBook_near_eq (hw : strandPerm w = 1) (hL : IsClosedBraidFrom w f L)
    (hκ : ∀ k, κ k = fr (hL.baseOf k)) (hε : 0 < ε)
    (hT₁ : ∀ c (x : ℝ × ℂ), T₁ c x =
      cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * x.1) +
        (tubeScale ε x.2 * x.2.im, tubeScale ε x.2 * x.2.re))
        (Function.minimalPeriod (strandPerm w) (f c) * x.1))
    {p : ℂ} (hp : p ∈ page n) {k : Fin n} (hk : ‖p - k.val‖ ≤ 1 / 15)
    (hg : holeProfile ‖p - k.val‖ ≤ ε / 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    framedBook w κ (p, t) = (T₁.toSphere.twist fr) (hL.baseOf k) (2 * Real.pi * (t + hL.turnOf k),
      tubeRadius ε (holeProfile ‖p - k.val‖) * slotDir (p - k.val)) := by
  have hk' : ‖p - k.val‖ ≤ 1 / 2 := by linarith
  have hn := norm_holeTurn_sub κ (t := t) hk'
  rw [framedBook, book_near_eq hL hε hT₁ ((holeTurn_mem_page_iff κ).2 hp) (k := k)
    (by rw [hn]; linarith) (by rwa [hn]) ht, hn, minimalPeriod_strandPerm hw, Nat.cast_one, div_one]
  refine congrArg (T₁.toSphere (hL.baseOf k)) (Prod.ext rfl ?_)
  show (tubeRadius ε (holeProfile ‖p - k.val‖) : ℂ) * slotDir (holeTurn κ t p - k.val) =
    Complex.exp ((fr (hL.baseOf k) : ℂ) * ((2 * Real.pi * (t + hL.turnOf k) : ℝ) : ℂ) * I) *
      (tubeRadius ε (holeProfile ‖p - k.val‖) * slotDir (p - k.val))
  rw [holeTurn_of_near κ hk', add_sub_cancel_left, slotDir_turnFactor_mul, turnProfile_of_le hk,
    mul_left_comm, ← mul_assoc, ← mul_assoc, hκ]
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(fr (hL.baseOf k) * hL.turnOf k), by push_cast; ring⟩

/-! ### The map to the manifold -/

variable (κ) in
/-- **The map of the page times the interval to the result of the surgery**: on the circle about
a slot it is the core of the new solid torus. -/
def framedMap (hL : IsClosedBraidFrom w f L)
    (σ₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (h : Fin m → ℝ × ℂ → M) (x : ℂ × ℝ) : M :=
  open scoped Classical in
  if ∀ k : Fin n, 1 / 20 < ‖x.1 - k.val‖ then σ₀ (framedBook w κ x)
  else quotientMap hL σ₀ h (x.1, 0)

variable (hL : IsClosedBraidFrom w f L)

theorem framedMap_of_off {p : ℂ} (hp : ∀ k : Fin n, 1 / 20 < ‖p - k.val‖) (t : ℝ) :
    framedMap κ hL σ₀ h (p, t) = σ₀ (framedBook w κ (p, t)) :=
  if_pos hp

theorem framedMap_of_hole {p : ℂ} {k : Fin n} (hk : ‖p - k.val‖ ≤ 1 / 20) (t : ℝ) :
    framedMap κ hL σ₀ h (p, t) = h (hL.baseOf k) (-Complex.arg (slotDir (p - k.val)), 0) :=
  (if_neg fun hp => (hp k).not_ge hk).trans (quotientMap_of_hole hL hk 0)

variable (hw : strandPerm w = 1) (hκ : ∀ k, κ k = fr (hL.baseOf k)) (hε : 0 < ε)
  (hT₁ : ∀ c (x : ℝ × ℂ), T₁ c x =
      cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * x.1) +
        (tubeScale ε x.2 * x.2.im, tubeScale ε x.2 * x.2.re))
        (Function.minimalPeriod (strandPerm w) (f c) * x.1))

include hw in
theorem apply_baseOf (k : Fin n) : f (hL.baseOf k) = k := by
  have := sameCycle_baseOf hL k
  rwa [hw, Equiv.Perm.sameCycle_one] at this

variable [TopologicalSpace M]
  (hemb : Topology.IsOpenEmbedding fun y : L.toSphere.complement => σ₀ y)
  (hh : ∀ c, Continuous (h c))
  (hglue : ∀ (c : Fin m) (y : L.toSphere.complement) (t u θ : ℝ),
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = (T₁.toSphere.twist fr) c (θ + (s c : ℝ) * t,
      Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * I)) →
    σ₀ y = h c (t, Complex.exp ((u : ℂ) + (θ : ℂ) * I)))

omit [TopologicalSpace M] in
include hw hκ hT₁ hε hglue in
theorem framedMap_eq_nearMap {p : ℂ} (hp : p ∈ page n) {k : Fin n}
    (hk : ‖p - k.val‖ ≤ 1 / 15) (hg : holeProfile ‖p - k.val‖ ≤ ε / 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    framedMap κ hL σ₀ h (p, t) = nearMap hL ε h s k (p, t) := by
  rcases (hp.2 k).lt_or_eq with hd | hd
  · have hoff : ∀ j : Fin n, 1 / 20 < ‖p - j.val‖ := fun j => by
      rcases eq_or_ne j k with rfl | hj
      · exact hd
      · linarith [norm_sub_slot_ge hk (j := j.val) fun e => hj (Fin.ext e)]
    set o := p - k.val with ho
    have ho0 : o ≠ 0 := fun e => by rw [e, norm_zero] at hd; norm_num at hd
    set g := holeProfile ‖o‖ with hgdef
    have hgpos : 0 < g := holeProfile_pos hd
    have hρ : 0 < tubeRadius ε g := by
      have : 0 < ε ^ 2 - 2 * g ^ 2 := by nlinarith
      rw [tubeRadius]
      positivity
    set c := hL.baseOf k
    set u := 2 * Real.pi * (t + hL.turnOf k) with hu
    rw [framedMap_of_off hL hoff, nearMap, minimalPeriod_strandPerm hw]
    simp only [← ho, ← hgdef, Nat.cast_one, div_one]
    set e := slotDir o with he
    have harg := exp_arg_slotDir ho0
    rw [← he] at harg
    refine (hglue c ⟨framedBook w κ (p, t), framedBook_mem_complement κ hL hp hoff ht⟩
      (-Complex.arg e) (Real.log (tubeRadius ε g)) (u - (s c : ℝ) * -Complex.arg e) ?_).trans ?_
    · rw [sub_add_cancel, neg_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, harg]
      exact framedBook_near_eq hw hL hκ hε hT₁ hp hk hg ht
    · congr 2
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, mul_assoc,
        show ((u - (s c : ℝ) * -Complex.arg e : ℝ) : ℂ) * I =
          (u : ℂ) * I + (s c : ℂ) * ((Complex.arg e : ℂ) * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, harg]
  · rw [framedMap_of_hole hL hd.ge, nearMap]
    simp only [← hd, holeProfile_self, tubeRadius, zero_div, Complex.ofReal_zero, zero_mul]

include hw hκ hT₁ hε hemb hh hglue in
/-- **The map is continuous up to the holes.** -/
theorem continuousOn_framedMap [T2Space M] :
    ContinuousOn (framedMap κ hL σ₀ h) (page n ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨d₀, hd₀, hdε₀⟩ := exists_holeProfile_eq (by linarith : 0 < ε / 4)
  obtain ⟨d, hd, hd', hdε⟩ : ∃ d, 1 / 20 < d ∧ d ≤ 1 / 15 ∧ holeProfile d ≤ ε / 4 :=
    ⟨min d₀ (1 / 15), lt_min hd₀ (by norm_num), min_le_right _ _,
      (strictMono_holeProfile.monotone (min_le_left _ _)).trans_eq hdε₀⟩
  have hA : ∀ p ∈ page n, ∀ k : Fin n, ‖p - k.val‖ ≤ d → holeProfile ‖p - k.val‖ ≤ ε / 4 :=
    fun p _ k hk => (strictMono_holeProfile.monotone hk).trans hdε
  set C : Option (Fin n) → Set (ℂ × ℝ) := fun o => o.elim
    ((page n ×ˢ Icc (0 : ℝ) 1) ∩ {x | ∀ k : Fin n, d ≤ ‖x.1 - k.val‖})
    fun k => (page n ×ˢ Icc (0 : ℝ) 1) ∩ {x | ‖x.1 - k.val‖ ≤ d} with hC
  have hcov : page n ×ˢ Icc (0 : ℝ) 1 = ⋃ o, C o := by
    ext x
    simp only [mem_iUnion, Option.exists, hC, Option.elim_none, Option.elim_some, mem_inter_iff,
      mem_ofPred_eq]
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun h => h.1) fun ⟨k, h⟩ => h.1⟩
    by_cases h' : ∀ k : Fin n, d ≤ ‖x.1 - k.val‖
    · exact Or.inl ⟨hx, h'⟩
    · push Not at h'
      obtain ⟨k, hk⟩ := h'
      exact Or.inr ⟨k, hx, hk.le⟩
  have hclosed : IsClosed (page n ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_page n).isClosed.prod isClosed_Icc
  rw [hcov]
  refine (locallyFinite_of_finite C).continuousOn_iUnion (fun o => ?_) fun o => ?_
  · cases o with
    | none =>
      refine hclosed.inter ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
    | some k => exact hclosed.inter (isClosed_le (by fun_prop) continuous_const)
  cases o with
  | none =>
    have hσ : ContinuousOn σ₀ (L.toSphere.complement : Set _) :=
      continuousOn_iff_continuous_domRestrict.2 hemb.continuous
    refine ((hσ.comp ((continuousOn_framedBook (w := w) κ).mono fun x hx => ⟨hx.1.1, mem_univ _⟩)
      fun x hx => ?_)).congr
      fun x hx => ?_
    · exact framedBook_mem_complement κ hL hx.1.1 (fun k => hd.trans_le (hx.2 k)) hx.1.2
    · exact framedMap_of_off hL (fun k => hd.trans_le (hx.2 k)) x.2
  | some k =>
    refine ContinuousOn.congr ?_ fun x hx => framedMap_eq_nearMap hL hw hκ hε hT₁ hglue hx.1.1
      (le_trans hx.2 hd') (hA _ hx.1.1 k hx.2) hx.1.2
    have hne : ∀ x ∈ C (some k), x.1 - (k.val : ℂ) ≠ 0 := fun x hx =>
      sub_ne_zero.2 (ne_slot_of_mem_page hx.1.1 k)
    have hdir : ContinuousOn (fun x : ℂ × ℝ => slotDir (x.1 - k.val)) (C (some k)) :=
      continuousOn_slotDir.comp (Continuous.continuousOn (by fun_prop)) hne
    have hdir0 : ∀ x ∈ C (some k), slotDir (x.1 - (k.val : ℂ)) ≠ 0 := fun x hx e => by
      simpa [e] using norm_slotDir (hne x hx)
    refine continuousOn_solidTorus (hh _)
      (fun a z => periodic_solidTorus (T₁.toSphere.twist fr) _ (hh _) (g := σ₀) (hglue _) a z)
      hdir ?_ hdir0
    refine (ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))).mul
      (hdir.zpow₀ _ fun x hx => Or.inl (hdir0 x hx))
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    have hg : Continuous fun x : ℂ × ℝ => holeProfile ‖x.1 - k.val‖ :=
      contDiff_holeProfile.continuous.comp (by fun_prop)
    refine hg.continuousOn.div (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
    have h1 := holeProfile_nonneg (hx.1.1.2 k)
    have h2 := hA _ hx.1.1 k hx.2
    exact (Real.sqrt_pos.2 (by nlinarith)).ne'

include hh hglue in
/-- **Every point is a point of the turned open book.** -/
theorem exists_framedMap_eq [T2Space M]
    (hcov : (range (fun y : L.toSphere.complement => σ₀ y) ∪ ⋃ c, range (h c)) = univ) (y : M) :
    ∃ p ∈ page n, ∃ t ∈ Icc (0 : ℝ) 1, framedMap κ hL σ₀ h (p, t) = y := by
  have hout : ∀ z : L.toSphere.complement,
      ∃ p ∈ page n, ∃ t ∈ Icc (0 : ℝ) 1, framedMap κ hL σ₀ h (p, t) = σ₀ z := fun z => by
    obtain ⟨p, hp, hp', t, ht, e⟩ := exists_framedBook_eq κ hL ((L.toSphere.mem_complement _).1 z.2)
    exact ⟨p, hp, t, ht, by rw [framedMap_of_off hL hp', e]⟩
  rcases hcov.ge (mem_univ y) with ⟨z, rfl⟩ | hy
  · exact hout z
  obtain ⟨c, hy⟩ := mem_iUnion.1 hy
  obtain ⟨⟨a, z⟩, rfl⟩ := hy
  rcases eq_or_ne z 0 with rfl | hz
  · set o : ℂ := (1 / 20 : ℝ) * (-I) * Complex.exp ((a : ℂ) * I) with ho
    have hno : ‖o‖ = 1 / 20 := by
      rw [ho, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real]
      norm_num
    have hdir : slotDir o = Complex.exp (((-a : ℝ) : ℂ) * I) := by
      rw [slotDir, hno, ho, map_mul, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      field_simp
      linear_combination (-1 : ℂ) * Complex.I_mul_I
    have ho0 : o ≠ 0 := fun e => by rw [e, norm_zero] at hno; norm_num at hno
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((exp_arg_slotDir ho0).trans hdir)
    have hj' : -Complex.arg (slotDir o) = a + (-j : ℤ) * (2 * Real.pi) := by
      have := congrArg Complex.im hj
      simp at this
      push_cast
      linarith
    refine ⟨(f c).val + o, slot_add_mem_page _ hno.ge (by rw [hno]; norm_num), 0,
      ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [framedMap_of_hole hL (k := f c) (by simp [hno]), add_sub_cancel_left,
      baseOf_eq_of_sameCycle hL (Equiv.Perm.SameCycle.refl _ _), hj']
    exact (Function.Periodic.int_mul (f := fun b => h c (b, 0))
      (fun b => periodic_solidTorus (T₁.toSphere.twist fr) c (hh c) (hglue c) b 0) (-j)) a
  · obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, z = Complex.exp ((u : ℂ) + (θ : ℂ) * I) :=
      ⟨Real.log ‖z‖, Complex.arg z, by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz),
          Complex.norm_mul_exp_arg_mul_I]⟩
    rw [← hglue c ⟨(T₁.toSphere.twist fr) c
      (θ + (s c : ℝ) * a, Complex.exp ((u : ℂ) + ((-a : ℝ) : ℂ) * I)),
      (T₁.toSphere.twist fr).mem_complement c _ (Complex.exp_ne_zero _)⟩ a u θ rfl]
    exact hout _

include hw hemb in
/-- The fibres before the time `1`. -/
theorem eq_of_framedMap_eq
    (hinj : ∀ (i j : Fin m) (t t' : ℝ) (z z' : ℂ), h i (t, z) = h j (t', z') →
      i = j ∧ z = z' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi))
    (hcore : ∀ (i : Fin m) (t : ℝ), h i (t, 0) ∉ range fun y : L.toSphere.complement => σ₀ y)
    {p q : ℂ} (hp : p ∈ page n) (hq : q ∈ page n) {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) (e : framedMap κ hL σ₀ h (p, t) = framedMap κ hL σ₀ h (q, t')) :
    p = q ∧ (t = t' ∨ p ∉ pageInterior n) := by
  have hhole : ∀ {a b : ℂ} {ta tb : ℝ} (k : Fin n), ‖a - k.val‖ ≤ 1 / 20 →
      b ∈ page n → (∀ j : Fin n, 1 / 20 < ‖b - j.val‖) → tb ∈ Ico (0 : ℝ) 1 →
      framedMap κ hL σ₀ h (a, ta) ≠ framedMap κ hL σ₀ h (b, tb) :=
    fun k hk hb hb' htb e' => by
      rw [framedMap_of_hole hL hk, framedMap_of_off hL hb'] at e'
      exact hcore _ _ ⟨⟨_, framedBook_mem_complement κ hL hb hb' ⟨htb.1, htb.2.le⟩⟩, e'.symm⟩
  by_cases hpk : ∃ k : Fin n, ‖p - k.val‖ ≤ 1 / 20 <;>
    by_cases hqk : ∃ k : Fin n, ‖q - k.val‖ ≤ 1 / 20
  · obtain ⟨k, hk⟩ := hpk
    obtain ⟨l, hl⟩ := hqk
    rw [framedMap_of_hole hL hk, framedMap_of_hole hL hl] at e
    obtain ⟨hc, -, j, hj⟩ := hinj _ _ _ _ _ _ e
    obtain rfl : k = l := by rw [← apply_baseOf hL hw k, hc, apply_baseOf hL hw l]
    have hnk : ‖p - k.val‖ = 1 / 20 := le_antisymm hk (hp.2 k)
    have hnl : ‖q - k.val‖ = 1 / 20 := le_antisymm hl (hq.2 k)
    have ho0 : p - k.val ≠ 0 := fun e' => by rw [e', norm_zero] at hnk; norm_num at hnk
    have ho0' : q - k.val ≠ 0 := fun e' => by rw [e', norm_zero] at hnl; norm_num at hnl
    have hoo : p - k.val = q - k.val := by
      refine eq_of_slotDir_eq ho0 (hnk.trans hnl.symm) ?_
      rw [← exp_arg_slotDir ho0, ← exp_arg_slotDir ho0', Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-j, ?_⟩
      have : ((Complex.arg (slotDir (p - k.val)) : ℝ) : ℂ) =
          (Complex.arg (slotDir (q - k.val)) : ℂ) + ((-j : ℤ) : ℂ) * (2 * Real.pi) := by
        rw [show Complex.arg (slotDir (p - k.val)) =
          Complex.arg (slotDir (q - k.val)) + ((-j : ℤ) : ℝ) * (2 * Real.pi) by
            push_cast; linarith]
        push_cast
        ring
      rw [this]
      push_cast
      ring
    exact ⟨sub_left_injective hoo, Or.inr fun hi => (hi.2 k).ne' hnk⟩
  · obtain ⟨k, hk⟩ := hpk
    push Not at hqk
    exact absurd e (hhole k hk hq hqk ht')
  · obtain ⟨k, hk⟩ := hqk
    push Not at hpk
    exact absurd e.symm (hhole k hk hp hpk ht)
  · push Not at hpk hqk
    rw [framedMap_of_off hL hpk, framedMap_of_off hL hqk] at e
    have e' := congrArg Subtype.val (hemb.injective
      (a₁ := ⟨_, framedBook_mem_complement κ hL hp hpk ⟨ht.1, ht.2.le⟩⟩)
      (a₂ := ⟨_, framedBook_mem_complement κ hL hq hqk ⟨ht'.1, ht'.2.le⟩⟩) e)
    obtain ⟨e₁, e₂⟩ := eq_of_framedBook_eq κ hp hpk hq hqk ht ht' e'
    exact ⟨e₁, e₂.imp_right fun ho hi => hi.1.ne ho⟩

omit [TopologicalSpace M] in
/-- On the boundary of the page the map does not depend on the time. -/
theorem framedMap_boundary {p : ℂ} (hp : p ∈ page n) (hi : p ∉ pageInterior n) (t t' : ℝ) :
    framedMap κ hL σ₀ h (p, t) = framedMap κ hL σ₀ h (p, t') := by
  by_cases hk : ∃ k : Fin n, ‖p - k.val‖ ≤ 1 / 20
  · obtain ⟨k, hk⟩ := hk
    rw [framedMap_of_hole hL hk, framedMap_of_hole hL hk]
  · push Not at hk
    rw [framedMap_of_off hL hk, framedMap_of_off hL hk,
      framedBook_outer_time κ (hp.1.antisymm (not_lt.1 fun hlt => hi ⟨hlt, hk⟩)) t t']

omit [TopologicalSpace M] in
include hw in
/-- The time `1` is the time `0` after the monodromy. -/
theorem framedMap_one (p : ℂ) :
    framedMap κ hL σ₀ h (p, 1) = framedMap κ hL σ₀ h (framedMonodromy w κ p, 0) := by
  by_cases hk : ∃ k : Fin n, ‖p - k.val‖ ≤ 1 / 20
  · obtain ⟨k, hk⟩ := hk
    rw [framedMonodromy_of_near κ hw (k := k) (by linarith), framedMap_of_hole hL hk,
      framedMap_of_hole hL hk]
  · push Not at hk
    rw [framedMap_of_off hL hk, framedMap_of_off hL
      (forall_lt_norm_framedMonodromy_sub κ hw hk), framedBook_one]

include hw hemb in
/-- **The fibres**: the intervals over the boundary of the page are points and the time `1` is
glued to the time `0` by the monodromy. -/
theorem framedMap_eq_iff
    (hinj : ∀ (i j : Fin m) (t t' : ℝ) (z z' : ℂ), h i (t, z) = h j (t', z') →
      i = j ∧ z = z' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi))
    (hcore : ∀ (i : Fin m) (t : ℝ), h i (t, 0) ∉ range fun y : L.toSphere.complement => σ₀ y)
    {x y : ℂ × ℝ} (hx : x ∈ page n ×ˢ Icc (0 : ℝ) 1) (hy : y ∈ page n ×ˢ Icc (0 : ℝ) 1) :
    framedMap κ hL σ₀ h x = framedMap κ hL σ₀ h y ↔ x = y ∨
      (x.1 = y.1 ∧ x.1 ∉ pageInterior n) ∨ (x.2 = 1 ∧ y = (framedMonodromy w κ x.1, 0)) ∨
        (y.2 = 1 ∧ x = (framedMonodromy w κ y.1, 0)) := by
  obtain ⟨p, t⟩ := x
  obtain ⟨q, t'⟩ := y
  obtain ⟨hp, ht⟩ : p ∈ page n ∧ t ∈ Icc (0 : ℝ) 1 := hx
  obtain ⟨hq, ht'⟩ : q ∈ page n ∧ t' ∈ Icc (0 : ℝ) 1 := hy
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  -- one of the two times is `1`
  have hone : ∀ {a b : ℂ} {tb : ℝ}, a ∈ page n → b ∈ page n → tb ∈ Ico (0 : ℝ) 1 →
      framedMap κ hL σ₀ h (a, 1) = framedMap κ hL σ₀ h (b, tb) →
      (a = b ∧ a ∉ pageInterior n) ∨ (b, tb) = (framedMonodromy w κ a, 0) := by
    intro a b tb ha hb htb e
    rw [framedMap_one hL hw] at e
    obtain ⟨e₁, e₂ | e₂⟩ := eq_of_framedMap_eq hL hw hemb hinj hcore
      ((framedMonodromy_mem_page_iff κ).2 ha) hb h0 htb e
    · exact Or.inr (by rw [e₁, e₂])
    · have e₃ := framedMonodromy_injective κ (framedMonodromy_of_boundary κ hw
        ((framedMonodromy_mem_page_iff κ).2 ha) e₂)
      rw [e₃] at e₁ e₂
      exact Or.inl ⟨e₁, e₂⟩
  constructor
  · intro e
    rcases ht.2.lt_or_eq with h1 | rfl <;> rcases ht'.2.lt_or_eq with h1' | rfl
    · obtain ⟨rfl, rfl | hi⟩ := eq_of_framedMap_eq hL hw hemb hinj hcore hp hq ⟨ht.1, h1⟩
        ⟨ht'.1, h1'⟩ e
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, hi⟩)
    · rcases hone hq hp ⟨ht.1, h1⟩ e.symm with ⟨rfl, hi⟩ | h2
      · exact Or.inr (Or.inl ⟨rfl, hi⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
    · rcases hone hp hq ⟨ht'.1, h1'⟩ e with ⟨rfl, hi⟩ | h2
      · exact Or.inr (Or.inl ⟨rfl, hi⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩))
    · rw [framedMap_one hL hw, framedMap_one hL hw] at e
      obtain ⟨e₁, -⟩ := eq_of_framedMap_eq hL hw hemb hinj hcore
        ((framedMonodromy_mem_page_iff κ).2 hp) ((framedMonodromy_mem_page_iff κ).2 hq) h0 h0 e
      rw [framedMonodromy_injective κ e₁]
      exact Or.inl rfl
  · rintro (e | ⟨e, hi⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩)
    · rw [e]
    · obtain rfl : p = q := e
      exact framedMap_boundary hL hp hi t t'
    · obtain rfl : t = 1 := e₁
      rw [e₂, framedMap_one hL hw]
    · obtain rfl : t' = 1 := e₁
      rw [e₂, framedMap_one hL hw]

end ReshetikhinTuraev.BookValue

end
