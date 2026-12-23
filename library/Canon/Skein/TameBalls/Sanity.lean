import Canon.Skein.TameBalls
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section

open Set Topology
open unitInterval LaurentPolynomial

namespace Canon.Skein.TameBallsSanity

/-- The point `(0, 0, 0)` of `[-1,1]³`. -/
def pt0 : Canon.Skein.StandardBall :=
  (⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩)

/-- The point `(1, 0, 0)` of `[-1,1]³`. -/
def pt1 : Canon.Skein.StandardBall :=
  (⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩)

/-- The inclusion `[-1,1]³ → ℝ³`. -/
def incl : C(Canon.Skein.StandardBall, ℝ × ℝ × ℝ) :=
  ⟨fun p => ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)), by fun_prop⟩

theorem isEmbedding_incl : IsEmbedding incl :=
  (incl.continuous.isClosedEmbedding (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [incl, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    rw [Subtype.ext h.1, Subtype.ext h.2.1, Subtype.ext h.2.2])).isEmbedding

/-- The map `p ↦ 2p` from `[-1,1]³` to `ℝ³`. -/
def incl2 : C(Canon.Skein.StandardBall, ℝ × ℝ × ℝ) :=
  ⟨fun p => (2 * (p.1 : ℝ), 2 * (p.2.1 : ℝ), 2 * (p.2.2 : ℝ)), by fun_prop⟩

theorem isEmbedding_incl2 : IsEmbedding incl2 :=
  (incl2.continuous.isClosedEmbedding (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [incl2, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    rw [Subtype.ext (mul_left_cancel₀ two_ne_zero h.1),
      Subtype.ext (mul_left_cancel₀ two_ne_zero h.2.1),
      Subtype.ext (mul_left_cancel₀ two_ne_zero h.2.2)])).isEmbedding

theorem incl_eq_incl2_comp : incl = incl2.comp Canon.Skein.halfBall :=
  ContinuousMap.ext fun p => Prod.ext (by show (p.1 : ℝ) = 2 * ((p.1 : ℝ) / 2); ring)
    (Prod.ext (by show (p.2.1 : ℝ) = 2 * ((p.2.1 : ℝ) / 2); ring)
      (by show (p.2.2 : ℝ) = 2 * ((p.2.2 : ℝ) / 2); ring))

/-- `halfBall` is an embedding (injective and continuous from the compact cube). -/
theorem isEmbedding_halfBall : IsEmbedding Canon.Skein.halfBall :=
  (Canon.Skein.halfBall.continuous.isClosedEmbedding (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Canon.Skein.halfBall, ContinuousMap.coe_mk, Prod.mk.injEq, Subtype.mk.injEq] at h
    rw [Subtype.ext (show (a : ℝ) = a' by linarith [h.1]),
      Subtype.ext (show (b : ℝ) = b' by linarith [h.2.1]),
      Subtype.ext (show (c : ℝ) = c' by linarith [h.2.2])])).isEmbedding

/-- The wedge `[-1,1]³ ∪ [1,3]³ ⊂ ℝ³` of two cubes meeting only at the corner `(1, 1, 1)`,
written out as a subtype of `ℝ × ℝ × ℝ`. -/
abbrev Wedge : Type := {v : ℝ × ℝ × ℝ // (|v.1| ≤ 1 ∧ |v.2.1| ≤ 1 ∧ |v.2.2| ≤ 1) ∨
  (|v.1 - 2| ≤ 1 ∧ |v.2.1 - 2| ≤ 1 ∧ |v.2.2 - 2| ≤ 1)}

/-- The lobe `[-1,1]³` of the wedge. -/
def lobeA : Set Wedge := {m | |m.1.1| ≤ 1 ∧ |m.1.2.1| ≤ 1 ∧ |m.1.2.2| ≤ 1}

/-- The lobe `[1,3]³` of the wedge. -/
def lobeB : Set Wedge := {m | |m.1.1 - 2| ≤ 1 ∧ |m.1.2.1 - 2| ≤ 1 ∧ |m.1.2.2 - 2| ≤ 1}

theorem isClosed_lobeA : IsClosed lobeA := by
  have h1 : IsClosed {m : Wedge | |m.1.1| ≤ 1} := isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {m : Wedge | |m.1.2.1| ≤ 1} := isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {m : Wedge | |m.1.2.2| ≤ 1} := isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

theorem isClosed_lobeB : IsClosed lobeB := by
  have h1 : IsClosed {m : Wedge | |m.1.1 - 2| ≤ 1} := isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {m : Wedge | |m.1.2.1 - 2| ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {m : Wedge | |m.1.2.2 - 2| ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

/-- The two lobes meet only at the wedge point `(1, 1, 1)`. -/
theorem lobe_inter {m : Wedge} (hA : m ∈ lobeA) (hB : m ∈ lobeB) :
    m.1 = ((1 : ℝ), (1 : ℝ), (1 : ℝ)) := by
  obtain ⟨a1, a2, a3⟩ := hA
  obtain ⟨b1, b2, b3⟩ := hB
  rw [abs_le] at a1 a2 a3 b1 b2 b3
  exact Prod.ext (by linarith [a1.2, b1.1]) (Prod.ext (by linarith [a2.2, b2.1])
    (by linarith [a3.2, b3.1]))

/-- The coordinatewise clamp `ℝ³ → [-1,1]³`. -/
def clamp : C(ℝ × ℝ × ℝ, Canon.Skein.StandardBall) :=
  ⟨fun v => (projIcc (-1) 1 (by norm_num) v.1, projIcc (-1) 1 (by norm_num) v.2.1,
    projIcc (-1) 1 (by norm_num) v.2.2),
    ((continuous_projIcc (h := by norm_num)).comp continuous_fst).prodMk
      (((continuous_projIcc (h := by norm_num)).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_projIcc (h := by norm_num)).comp (continuous_snd.comp continuous_snd)))⟩

theorem eq_of_projIcc_eq {x c : ℝ} (hc : |c| < 1)
    (h : (projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) = c) : x = c := by
  rw [coe_projIcc] at h
  obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
  rcases le_total x 1 with hx | hx
  · rw [min_eq_right hx] at h
    rcases le_total (-1) x with hx' | hx'
    · rwa [max_eq_right hx'] at h
    · rw [max_eq_left hx'] at h
      linarith
  · rw [min_eq_left hx, max_eq_right (by norm_num)] at h
    linarith

theorem one_lt_rank_real3 : 1 < Module.rank ℝ (ℝ × ℝ × ℝ) := by
  apply Module.one_lt_rank_of_one_lt_finrank
  simp

/-- The cube minus an interior point is preconnected (the clamp of `ℝ³ ∖ {c}`). -/
theorem isPreconnected_compl_interior (c : Canon.Skein.StandardBall) (h1 : |(c.1 : ℝ)| < 1)
    (h2 : |(c.2.1 : ℝ)| < 1) (h3 : |(c.2.2 : ℝ)| < 1) :
    IsPreconnected ({c}ᶜ : Set Canon.Skein.StandardBall) := by
  have hE := (isConnected_compl_singleton_of_one_lt_rank one_lt_rank_real3
    ((c.1 : ℝ), (c.2.1 : ℝ), (c.2.2 : ℝ))).isPreconnected
  have himg := hE.image clamp clamp.continuous.continuousOn
  convert himg using 1
  ext q
  simp only [mem_compl_iff, mem_singleton_iff, mem_image]
  constructor
  · intro hq
    refine ⟨((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)), fun he => hq ?_, ?_⟩
    · simp only [Prod.mk.injEq] at he
      exact Prod.ext (Subtype.ext he.1) (Prod.ext (Subtype.ext he.2.1) (Subtype.ext he.2.2))
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact projIcc_val (h := by norm_num) q.1
      · exact projIcc_val (h := by norm_num) q.2.1
      · exact projIcc_val (h := by norm_num) q.2.2
  · rintro ⟨v, hv, rfl⟩ hcl
    apply hv
    have e1 := congrArg (fun p : Canon.Skein.StandardBall => (p.1 : ℝ)) hcl
    have e2 := congrArg (fun p : Canon.Skein.StandardBall => (p.2.1 : ℝ)) hcl
    have e3 := congrArg (fun p : Canon.Skein.StandardBall => (p.2.2 : ℝ)) hcl
    change ((projIcc (-1 : ℝ) 1 (by norm_num) v.1 : ℝ)) = c.1 at e1
    change ((projIcc (-1 : ℝ) 1 (by norm_num) v.2.1 : ℝ)) = c.2.1 at e2
    change ((projIcc (-1 : ℝ) 1 (by norm_num) v.2.2 : ℝ)) = c.2.2 at e3
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact eq_of_projIcc_eq h1 e1
    · exact eq_of_projIcc_eq h2 e2
    · exact eq_of_projIcc_eq h3 e3

theorem abs_half_lt_one (x : Canon.Skein.TrackInterval) : |(x : ℝ) / 2| < 1 :=
  abs_lt.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩

theorem isPreconnected_compl_boundary (c : Canon.Skein.StandardBall)
    (h : 1 ≤ |(c.1 : ℝ)| ∨ 1 ≤ |(c.2.1 : ℝ)| ∨ 1 ≤ |(c.2.2 : ℝ)|) :
    IsPreconnected ({c}ᶜ : Set Canon.Skein.StandardBall) := by
  have hmem : ∀ {b : ℝ} (x : Canon.Skein.TrackInterval), 0 ≤ b → b ≤ 1 →
      b * (x : ℝ) ∈ Canon.Skein.TrackInterval := fun x hb0 hb1 =>
    ⟨by nlinarith [x.2.1, x.2.2], by nlinarith [x.2.1, x.2.2]⟩
  have hc0 : c ≠ pt0 := by
    rintro rfl
    norm_num [pt0] at h
  have hS : StarConvex ℝ 0 (incl '' ({c}ᶜ : Set Canon.Skein.StandardBall)) := by
    rintro _ ⟨x, hx, rfl⟩ a b ha hb hab
    rw [smul_zero, zero_add]
    have hb1 : b ≤ 1 := by linarith
    refine ⟨(⟨_, hmem x.1 hb hb1⟩, ⟨_, hmem x.2.1 hb hb1⟩, ⟨_, hmem x.2.2 hb hb1⟩), ?_, ?_⟩
    · intro he
      apply hx
      have e1 := congrArg (fun p : Canon.Skein.StandardBall => (p.1 : ℝ)) he
      have e2 := congrArg (fun p : Canon.Skein.StandardBall => (p.2.1 : ℝ)) he
      have e3 := congrArg (fun p : Canon.Skein.StandardBall => (p.2.2 : ℝ)) he
      simp only at e1 e2 e3
      have hb' : b = 1 := by
        by_contra hne
        have hlt : b < 1 := lt_of_le_of_ne hb1 hne
        have k1 : |b * (x.1 : ℝ)| < 1 := by
          rw [abs_mul, abs_of_nonneg hb]
          nlinarith [abs_nonneg (x.1 : ℝ), abs_le.mpr ⟨x.1.2.1, x.1.2.2⟩]
        have k2 : |b * (x.2.1 : ℝ)| < 1 := by
          rw [abs_mul, abs_of_nonneg hb]
          nlinarith [abs_nonneg (x.2.1 : ℝ), abs_le.mpr ⟨x.2.1.2.1, x.2.1.2.2⟩]
        have k3 : |b * (x.2.2 : ℝ)| < 1 := by
          rw [abs_mul, abs_of_nonneg hb]
          nlinarith [abs_nonneg (x.2.2 : ℝ), abs_le.mpr ⟨x.2.2.2.1, x.2.2.2.2⟩]
        rw [e1] at k1
        rw [e2] at k2
        rw [e3] at k3
        rcases h with h | h | h <;> linarith
      subst hb'
      simp only [one_mul] at e1 e2 e3
      exact Prod.ext (Subtype.ext e1) (Prod.ext (Subtype.ext e2) (Subtype.ext e3))
    · show (b * (x.1 : ℝ), b * (x.2.1 : ℝ), b * (x.2.2 : ℝ)) =
        b • ((x.1 : ℝ), (x.2.1 : ℝ), (x.2.2 : ℝ))
      simp [Prod.smul_mk, smul_eq_mul]
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ incl '' ({c}ᶜ : Set Canon.Skein.StandardBall) :=
    ⟨pt0, fun he => hc0 he.symm, rfl⟩
  have himg := (hS.isPathConnected h0).isConnected.isPreconnected.image clamp
    clamp.continuous.continuousOn
  convert himg using 1
  ext q
  simp only [mem_compl_iff, mem_singleton_iff, mem_image]
  constructor
  · intro hq
    refine ⟨incl q, ⟨q, hq, rfl⟩, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact projIcc_val (h := by norm_num) q.1
    · exact projIcc_val (h := by norm_num) q.2.1
    · exact projIcc_val (h := by norm_num) q.2.2
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have e : clamp (incl x) = x := Prod.ext (projIcc_val (h := by norm_num) x.1)
      (Prod.ext (projIcc_val (h := by norm_num) x.2.1) (projIcc_val (h := by norm_num) x.2.2))
    rw [e]
    exact hx

/-- The cube minus any one point is preconnected (interior points: the clamp of `ℝ³ ∖ {c}`;
boundary points: star-convexity). -/
theorem isPreconnected_compl_point (c : Canon.Skein.StandardBall) :
    IsPreconnected ({c}ᶜ : Set Canon.Skein.StandardBall) := by
  by_cases h : |(c.1 : ℝ)| < 1 ∧ |(c.2.1 : ℝ)| < 1 ∧ |(c.2.2 : ℝ)| < 1
  · exact isPreconnected_compl_interior c h.1 h.2.1 h.2.2
  · apply isPreconnected_compl_boundary
    by_contra hn
    simp only [not_or, not_le] at hn
    exact h hn

/-- `Nontrivial` alone closed from Mathlib). -/
theorem nontrivial_standardBall :
    Nontrivial Canon.Skein.StandardBall ∧
    Canon.Skein.ballCenter ≠ ((⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
      ⟨1, by norm_num, by norm_num⟩) : Canon.Skein.StandardBall) ∧
    Canon.Skein.halfBall ((⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
      ⟨1, by norm_num, by norm_num⟩) : Canon.Skein.StandardBall) ≠
      ((⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
        ⟨1, by norm_num, by norm_num⟩) : Canon.Skein.StandardBall) ∧
    Canon.Skein.reflectBall ((⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
      ⟨1, by norm_num, by norm_num⟩) : Canon.Skein.StandardBall) ≠
      ((⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
        ⟨1, by norm_num, by norm_num⟩) : Canon.Skein.StandardBall) := by
  refine ⟨nontrivial_of_ne pt0 pt1 fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun p : Canon.Skein.StandardBall => (p.1 : ℝ)) h
    change (0 : ℝ) = 1 at h1
    norm_num at h1
  · have h1 := congrArg (fun p : Canon.Skein.StandardBall => (p.1 : ℝ)) h
    change (0 : ℝ) = 1 at h1
    norm_num at h1
  · have h1 := congrArg (fun p : Canon.Skein.StandardBall => (p.1 : ℝ)) h
    change (1 : ℝ) / 2 = 1 at h1
    norm_num at h1
  · have h1 := congrArg (fun p : Canon.Skein.StandardBall => (p.1 : ℝ)) h
    change -(1 : ℝ) = 1 at h1
    norm_num at h1

theorem ballCenter_coords :
    (((Canon.Skein.ballCenter.1 : ℝ), (Canon.Skein.ballCenter.2.1 : ℝ),
      (Canon.Skein.ballCenter.2.2 : ℝ)) : ℝ × ℝ × ℝ) = (0, 0, 0) ∧
    ∀ p : Canon.Skein.StandardBall,
      Canon.Skein.halfBall p = p ↔ p = Canon.Skein.ballCenter := by
  refine ⟨rfl, fun p => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := congrArg (fun q : Canon.Skein.StandardBall => (q.1 : ℝ)) h
    have h2 := congrArg (fun q : Canon.Skein.StandardBall => (q.2.1 : ℝ)) h
    have h3 := congrArg (fun q : Canon.Skein.StandardBall => (q.2.2 : ℝ)) h
    change (p.1 : ℝ) / 2 = p.1 at h1
    change (p.2.1 : ℝ) / 2 = p.2.1 at h2
    change (p.2.2 : ℝ) / 2 = p.2.2 at h3
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · show (p.1 : ℝ) = 0
      linarith
    · show (p.2.1 : ℝ) = 0
      linarith
    · show (p.2.2 : ℝ) = 0
      linarith
  · subst h
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
      show (0 : ℝ) / 2 = 0 <;> norm_num

theorem halfBall_corner :
    (((Canon.Skein.halfBall ((⟨1, by norm_num, by norm_num⟩, ⟨-1, by norm_num, by norm_num⟩,
      ⟨1, by norm_num, by norm_num⟩) : Canon.Skein.StandardBall)).1 : ℝ),
     ((Canon.Skein.halfBall ((⟨1, by norm_num, by norm_num⟩, ⟨-1, by norm_num, by norm_num⟩,
      ⟨1, by norm_num, by norm_num⟩) : Canon.Skein.StandardBall)).2.1 : ℝ),
     ((Canon.Skein.halfBall ((⟨1, by norm_num, by norm_num⟩, ⟨-1, by norm_num, by norm_num⟩,
      ⟨1, by norm_num, by norm_num⟩) : Canon.Skein.StandardBall)).2.2 : ℝ)) =
      ((1 / 2 : ℝ), (-1 / 2 : ℝ), (1 / 2 : ℝ)) ∧
    ∀ q : Canon.Skein.StandardBall, q ∈ Set.range Canon.Skein.halfBall ↔
      |(q.1 : ℝ)| ≤ 1 / 2 ∧ |(q.2.1 : ℝ)| ≤ 1 / 2 ∧ |(q.2.2 : ℝ)| ≤ 1 / 2 := by
  refine ⟨rfl, fun q => ⟨?_, ?_⟩⟩
  · have key : ∀ x : Canon.Skein.TrackInterval, |(x : ℝ) / 2| ≤ 1 / 2 := fun x =>
      abs_le.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
    rintro ⟨p, rfl⟩
    exact ⟨key p.1, key p.2.1, key p.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h1l, h1r⟩ := abs_le.mp h1
    obtain ⟨h2l, h2r⟩ := abs_le.mp h2
    obtain ⟨h3l, h3r⟩ := abs_le.mp h3
    refine ⟨(⟨2 * (q.1 : ℝ), by linarith, by linarith⟩, ⟨2 * (q.2.1 : ℝ), by linarith,
      by linarith⟩, ⟨2 * (q.2.2 : ℝ), by linarith, by linarith⟩), ?_⟩
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · show 2 * (q.1 : ℝ) / 2 = q.1
      ring
    · show 2 * (q.2.1 : ℝ) / 2 = q.2.1
      ring
    · show 2 * (q.2.2 : ℝ) / 2 = q.2.2
      ring

theorem reflectBall_half :
    ((Canon.Skein.reflectBall ((⟨1 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩) : Canon.Skein.StandardBall)).1 : ℝ) = -(1 / 2) ∧
    ∀ p : Canon.Skein.StandardBall, Canon.Skein.reflectBall p = p ↔ (p.1 : ℝ) = 0 := by
  refine ⟨rfl, fun p => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := congrArg (fun q : Canon.Skein.StandardBall => (q.1 : ℝ)) h
    change -(p.1 : ℝ) = p.1 at h1
    linarith
  · refine Prod.ext (Subtype.ext ?_) rfl
    show -(p.1 : ℝ) = p.1
    rw [h, neg_zero]

theorem reflectBall_yz :
    (((Canon.Skein.reflectBall ((⟨0, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨1 / 4, by norm_num, by norm_num⟩) : Canon.Skein.StandardBall)).2.1 : ℝ),
     ((Canon.Skein.reflectBall ((⟨0, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨1 / 4, by norm_num, by norm_num⟩) : Canon.Skein.StandardBall)).2.2 : ℝ)) =
      ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∧
    ∀ p : Canon.Skein.StandardBall,
      Canon.Skein.reflectBall (Canon.Skein.reflectBall p) = p := by
  refine ⟨rfl, fun p => Prod.ext (Subtype.ext ?_) rfl⟩
  show -(-(p.1 : ℝ)) = p.1
  exact neg_neg _

/-- The reflection is not the identity. -/
theorem reflectBall_ne_id :
    Canon.Skein.reflectBall ≠ ContinuousMap.id Canon.Skein.StandardBall := by
  intro h
  have h1 := congrArg (fun p : Canon.Skein.StandardBall => (p.1 : ℝ)) (DFunLike.congr_fun h pt1)
  change -(1 : ℝ) = 1 at h1
  norm_num at h1

/-- The overstrand point `(1/2, 1/4, 1/4)` lies on the crossing `L₊` (over the
understrand, `z > 0`). -/
theorem mem_crossingRibbon_over :
    ((⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩,
      ⟨1 / 4, by norm_num, by norm_num⟩) : Canon.Skein.TrackInterval × Canon.Skein.TrackInterval ×
        Canon.Skein.TrackInterval) ∈ Canon.Skein.Kauffman.crossingRibbon := by
  left
  change |(1 / 4 : ℝ) - (1 / 2 : ℝ) / 2| ≤ 1 / 8 ∧ (1 / 4 : ℝ) = (1 - |(1 / 2 : ℝ)|) / 2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- Test (chirality): `(1/2, 1/4, -1/4)`, the overstrand's band pushed under, is not on `L₊`;
on the mirror crossing it would be. -/
theorem notMem_crossingRibbon_mirror :
    ((⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩,
      ⟨-1 / 4, by norm_num, by norm_num⟩) : Canon.Skein.TrackInterval ×
        Canon.Skein.TrackInterval × Canon.Skein.TrackInterval) ∉
      Canon.Skein.Kauffman.crossingRibbon := by
  rintro (⟨-, h⟩ | ⟨h, -⟩)
  · change (-1 / 4 : ℝ) = (1 - |(1 / 2 : ℝ)|) / 2 at h
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
    norm_num at h
  · change |(1 / 4 : ℝ) + (1 / 2 : ℝ) / 2| ≤ 1 / 8 at h
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4 + 1 / 2 / 2)] at h
    norm_num at h

/-- `(1/2, 0, 0)` lies on the right cap of the A-smoothing `L₀`. -/
theorem mem_aSmoothingRibbon_cap :
    ((⟨1 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩) : Canon.Skein.TrackInterval × Canon.Skein.TrackInterval ×
        Canon.Skein.TrackInterval) ∈ Canon.Skein.Kauffman.aSmoothingRibbon := by
  change (0 : ℝ) = 0 ∧ 3 / 8 ≤ |(1 / 2 : ℝ)| ∧ |(0 : ℝ)| ≤ 5 / 8 ∧
    ¬(5 / 8 < |(1 / 2 : ℝ)| ∧ |(0 : ℝ)| < 3 / 8)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_zero]
  norm_num

/-- The cap is hollow: `(7/8, 0, 0)` (inside the cap's notch) is not on `L₀`. -/
theorem notMem_aSmoothingRibbon_notch :
    ((⟨7 / 8, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩) : Canon.Skein.TrackInterval × Canon.Skein.TrackInterval ×
        Canon.Skein.TrackInterval) ∉ Canon.Skein.Kauffman.aSmoothingRibbon := by
  rintro ⟨-, -, -, h⟩
  apply h
  change 5 / 8 < |(7 / 8 : ℝ)| ∧ |(0 : ℝ)| < 3 / 8
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8), abs_zero]
  norm_num

/-- Test (A against B): `(0, 1/2, 0)` is on the B-smoothing band but not on `L₀`. -/
theorem notMem_aSmoothingRibbon_band :
    ((⟨0, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩) : Canon.Skein.TrackInterval × Canon.Skein.TrackInterval ×
        Canon.Skein.TrackInterval) ∉ Canon.Skein.Kauffman.aSmoothingRibbon := by
  rintro ⟨-, h, -⟩
  change 3 / 8 ≤ |(0 : ℝ)| at h
  rw [abs_zero] at h
  norm_num at h

/-- `(0, 1/2, 0)` lies on the upper band of the B-smoothing `L_∞`. -/
theorem mem_bSmoothingRibbon_band :
    ((⟨0, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩) : Canon.Skein.TrackInterval × Canon.Skein.TrackInterval ×
        Canon.Skein.TrackInterval) ∈ Canon.Skein.Kauffman.bSmoothingRibbon := by
  refine ⟨rfl, Or.inl ?_⟩
  change |(1 / 2 : ℝ) - 1 / 2| ≤ 1 / 8
  norm_num

/-- Test (B against A): `(1/2, 0, 0)` is on `L₀` but not on `L_∞`. -/
theorem notMem_bSmoothingRibbon_cap :
    ((⟨1 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩) : Canon.Skein.TrackInterval × Canon.Skein.TrackInterval ×
        Canon.Skein.TrackInterval) ∉ Canon.Skein.Kauffman.bSmoothingRibbon := by
  rintro ⟨-, h | h⟩
  · change |(0 : ℝ) - 1 / 2| ≤ 1 / 8 at h
    rw [abs_of_neg (by norm_num : (0 : ℝ) - 1 / 2 < 0)] at h
    norm_num at h
  · change |(0 : ℝ) + 1 / 2| ≤ 1 / 8 at h
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 0 + 1 / 2)] at h
    norm_num at h

theorem notMem_aSmoothingRibbon_offPage :
    ((⟨1 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩) : Canon.Skein.TrackInterval × Canon.Skein.TrackInterval ×
        Canon.Skein.TrackInterval) ∈ Canon.Skein.Kauffman.aSmoothingRibbon ∧
    ((⟨1 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩,
      ⟨1 / 2, by norm_num, by norm_num⟩) : Canon.Skein.TrackInterval ×
        Canon.Skein.TrackInterval × Canon.Skein.TrackInterval) ∉
      Canon.Skein.Kauffman.aSmoothingRibbon := by
  refine ⟨?_, ?_⟩
  · change (0 : ℝ) = 0 ∧ 3 / 8 ≤ |(1 / 2 : ℝ)| ∧ |(0 : ℝ)| ≤ 5 / 8 ∧
      ¬(5 / 8 < |(1 / 2 : ℝ)| ∧ |(0 : ℝ)| < 3 / 8)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_zero]
    norm_num
  · rintro ⟨h, -⟩
    change (1 / 2 : ℝ) = 0 at h
    norm_num at h

theorem notMem_bSmoothingRibbon_offPage :
    ((⟨0, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩) : Canon.Skein.TrackInterval × Canon.Skein.TrackInterval ×
        Canon.Skein.TrackInterval) ∈ Canon.Skein.Kauffman.bSmoothingRibbon ∧
    ((⟨0, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨1 / 2, by norm_num, by norm_num⟩) : Canon.Skein.TrackInterval ×
        Canon.Skein.TrackInterval × Canon.Skein.TrackInterval) ∉
      Canon.Skein.Kauffman.bSmoothingRibbon := by
  refine ⟨⟨rfl, Or.inl ?_⟩, ?_⟩
  · change |(1 / 2 : ℝ) - 1 / 2| ≤ 1 / 8
    norm_num
  · rintro ⟨h, -⟩
    change (1 / 2 : ℝ) = 0 at h
    norm_num at h

theorem grow_mem (t : I) (x : Canon.Skein.TrackInterval) :
    (1 + (t : ℝ)) / 2 * (x : ℝ) ∈ Canon.Skein.TrackInterval :=
  ⟨by nlinarith [t.2.1, t.2.2, x.2.1, x.2.2], by nlinarith [t.2.1, t.2.2, x.2.1, x.2.2]⟩

/-- The growth isotopy `(t, p) ↦ ((1 + t)/2)·p` of the cube. -/
def grow : C(I × Canon.Skein.StandardBall, Canon.Skein.StandardBall) where
  toFun q := (⟨_, grow_mem q.1 q.2.1⟩, ⟨_, grow_mem q.1 q.2.2.1⟩, ⟨_, grow_mem q.1 q.2.2.2⟩)
  continuous_toFun := by fun_prop

theorem isEmbedding_grow (t : I) : IsEmbedding (grow.curry t) := by
  have hg : (1 + (t : ℝ)) / 2 ≠ 0 := ne_of_gt (div_pos (by linarith [t.2.1]) two_pos)
  refine ((grow.curry t).continuous.isClosedEmbedding ?_).isEmbedding
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [ContinuousMap.curry_apply, grow, ContinuousMap.coe_mk, Prod.mk.injEq,
    Subtype.mk.injEq] at h
  rw [Subtype.ext (mul_left_cancel₀ hg h.1), Subtype.ext (mul_left_cancel₀ hg h.2.1),
    Subtype.ext (mul_left_cancel₀ hg h.2.2)]

/-- `StandardBall.orientation` is the orientation of the standard ordered basis
`v₁ = (1,0,0)`, `v₂ = (0,1,0)`, `v₃ = (0,0,1)` of `ℝ³`, and it is not its own opposite. -/
theorem standardBall_orientation_eq :
    (∃ b : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ),
      ⇑b = ![((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0, 1, 0), (0, 0, 1)] ∧
        b.orientation = Canon.Skein.StandardBall.orientation) ∧
      Canon.Skein.StandardBall.orientation ≠ -Canon.Skein.StandardBall.orientation := by
  refine ⟨⟨_, ?_, rfl⟩, Module.Ray.ne_neg_self _⟩
  funext i
  fin_cases i <;> simp [Module.Basis.ofEquivFun, LinearEquiv.finTwoArrow, Fin.consEquiv, Fin.tail]

section SolidTorus

open Real

theorem int_eq_of_abs_lt {m : ℤ} (h1 : -2 < (m : ℝ)) (h2 : (m : ℝ) < 2) :
    m = -1 ∨ m = 0 ∨ m = 1 := by
  have a : -2 < m := by exact_mod_cast h1
  have b : m < 2 := by exact_mod_cast h2
  omega

theorem exists_of_cexp_eq {x y : ℝ} (h : Circle.exp (π * x / 2) = Circle.exp (π * y / 2)) :
    ∃ m : ℤ, x = y + 4 * m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  refine ⟨m, ?_⟩
  have h0 : π * (x - y - 4 * m) = 0 := by linear_combination 2 * hm
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact absurd h0 pi_ne_zero
  · linarith

theorem cexp_add_four (x : ℝ) : Circle.exp (π * (x + 4) / 2) = Circle.exp (π * x / 2) := by
  rw [show π * (x + 4) / 2 = π * x / 2 + 2 * π by ring, Circle.exp_add_two_pi]

theorem cexp_re (t : ℝ) : (Circle.exp t : ℂ).re = cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem cexp_im (t : ℝ) : (Circle.exp t : ℂ).im = sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem exists_cexp (u : Circle) : ∃ t, -4 < t ∧ t ≤ 4 ∧ u = Circle.exp (π * t / 4) := by
  refine ⟨4 / π * Complex.arg u, ?_, ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_left (Complex.neg_pi_lt_arg (u : ℂ)) (div_pos four_pos pi_pos)
    rwa [show 4 / π * -π = -4 by field_simp] at h
  · have h := mul_le_mul_of_nonneg_left (Complex.arg_le_pi (u : ℂ)) (div_pos four_pos pi_pos).le
    rwa [show 4 / π * π = 4 by field_simp] at h
  · rw [show π * (4 / π * Complex.arg u) / 4 = Complex.arg u by field_simp, Circle.exp_arg]

/-- `4/π · arccos (cos (πt/4)) = |t|` on `[-4, 4]`. -/
theorem tau_cexp {t : ℝ} (h1 : -4 ≤ t) (h2 : t ≤ 4) :
    4 / π * arccos (cos (π * t / 4)) = |t| := by
  have hπ := pi_pos
  rw [← cos_abs, show |π * t / 4| = π * |t| / 4 by
    rw [abs_div, abs_mul, abs_of_pos hπ]; norm_num]
  rw [arccos_cos (by positivity) (by
    have : |t| ≤ 4 := abs_le.2 ⟨by linarith, h2⟩
    nlinarith)]
  field_simp

/-- `2 − 4/π · arccos (sin (πt/4))` is the triangle wave on `[-4, 4]`. -/
theorem w_cexp {t : ℝ} (h1 : -4 ≤ t) (h2 : t ≤ 4) :
    2 - 4 / π * arccos (sin (π * t / 4)) = max (-4 - t) (min t (4 - t)) := by
  have hπ := pi_pos
  rcases le_total (-2) t with ht | ht
  · rw [← cos_pi_div_two_sub, ← cos_abs, show |π / 2 - π * t / 4| = π * |2 - t| / 4 by
      rw [show π / 2 - π * t / 4 = π * (2 - t) / 4 by ring, abs_div, abs_mul, abs_of_pos hπ]
      norm_num]
    rw [arccos_cos (by positivity) (by
      have : |2 - t| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith)]
    rw [show 4 / π * (π * |2 - t| / 4) = |2 - t| by field_simp]
    rcases le_total t 2 with h | h
    · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  · rw [show sin (π * t / 4) = cos (π * (t + 6) / 4) by
      rw [show π * (t + 6) / 4 = π * t / 4 - π / 2 + 2 * π by ring, cos_add_two_pi,
        cos_sub_pi_div_two]]
    rw [arccos_cos (by nlinarith) (by nlinarith)]
    rw [show 4 / π * (π * (t + 6) / 4) = t + 6 by field_simp, min_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring

theorem continuous_coe_circle : Continuous (fun u : Circle => (u : ℂ)) := continuous_subtype_val

theorem cexp_sq (t : ℝ) : Circle.exp (π * t / 4) ^ 2 = Circle.exp (π * t / 2) := by
  rw [sq, ← Circle.exp_add]; ring_nf

/-- The profile `t ↦ clamp (W t / 2)` of the crossing link's `y`-coordinate. -/
def yProf (t : ℝ) : ℝ := max (-1 / 2) (min (1 / 2) (max (-4 - t) (min t (4 - t)) / 2))

/-- The profile `a ↦ max 0 ((1 − a)/2) − max 0 ((a − 3)/2)` of its `z`-coordinate. -/
def zProf (a : ℝ) : ℝ := max 0 ((1 - a) / 2) - max 0 ((a - 3) / 2)

/-- The band offset `(2s − 1)/8 ∈ [-1/8, 1/8]`. -/
def band (s : I) : ℝ := (2 * (s : ℝ) - 1) / 8

theorem abs_band (s : I) : |band s| ≤ 1 / 8 := by
  unfold band; rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2]

theorem band_injective : Function.Injective band := fun s s' h => by
  unfold band at h; exact Subtype.ext (by linarith)

theorem exists_band {r : ℝ} (h : |r| ≤ 1 / 8) : ∃ s : I, band s = r := by
  rw [abs_le] at h
  exact ⟨⟨(8 * r + 1) / 2, by linarith, by linarith⟩, by
    unfold band; push_cast; ring⟩

theorem prof_mid {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    yProf t = t / 2 ∧ zProf |t| = (1 - |t|) / 2 := by
  have : |t| ≤ 1 := abs_le.2 ⟨h1, h2⟩
  have : 0 ≤ |t| := abs_nonneg t
  unfold yProf zProf; constructor
  · simp only [max_def, min_def]; split_ifs <;> linarith
  · simp only [max_def]; split_ifs <;> linarith

theorem prof_pos {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 3) : yProf t = 1 / 2 ∧ zProf |t| = 0 := by
  rw [abs_of_nonneg (by linarith)]
  unfold yProf zProf; constructor
  · simp only [max_def, min_def]; split_ifs <;> linarith
  · simp only [max_def]; split_ifs <;> linarith

theorem prof_neg {t : ℝ} (h1 : -3 ≤ t) (h2 : t ≤ -1) : yProf t = -1 / 2 ∧ zProf |t| = 0 := by
  rw [abs_of_nonpos (by linarith)]
  unfold yProf zProf; constructor
  · simp only [max_def, min_def]; split_ifs <;> linarith
  · simp only [max_def]; split_ifs <;> linarith

theorem prof_top {t : ℝ} (h1 : 3 ≤ t) (h2 : t ≤ 4) :
    yProf t = (4 - t) / 2 ∧ zProf |t| = -((t - 3) / 2) := by
  rw [abs_of_nonneg (by linarith)]
  unfold yProf zProf; constructor
  · simp only [max_def, min_def]; split_ifs <;> linarith
  · simp only [max_def]; split_ifs <;> linarith

theorem prof_bot {t : ℝ} (h1 : -4 ≤ t) (h2 : t ≤ -3) :
    yProf t = (-4 - t) / 2 ∧ zProf |t| = (t + 3) / 2 := by
  rw [abs_of_nonpos (by linarith)]
  unfold yProf zProf; constructor
  · simp only [max_def, min_def]; split_ifs <;> linarith
  · simp only [max_def]; split_ifs <;> linarith

/-- The thickened crossing link does not meet itself across one turn of `S¹`: for `0 < t ≤ 4`,
the points at parameters `t` and `t − 4` (same point of `S¹`) never share both the `y`- and
`z`-coordinate. Plumbing for `crossT_injective`. -/
theorem prof_shift {t b b' v v' : ℝ} (h1 : 0 < t) (h2 : t ≤ 4) (hb : |b| ≤ 1 / 8)
    (hb' : |b'| ≤ 1 / 8) (hv : |v| ≤ 1) (hv' : |v'| ≤ 1) :
    ¬ (yProf t + b = yProf (t - 4) + b' ∧ zProf |t| + v / 4 = zProf |t - 4| + v' / 4) := by
  rintro ⟨hY, hZ⟩
  rw [abs_le] at hb hb' hv hv'
  rcases le_total t 1 with h | h
  · obtain ⟨a1, a2⟩ := prof_mid (t := t) (by linarith) h
    obtain ⟨c1, c2⟩ := prof_bot (t := t - 4) (by linarith) (by linarith)
    rw [a1, c1] at hY; rw [a2, c2] at hZ; rw [abs_of_pos h1] at hZ
    linarith
  rcases le_total t 3 with h' | h'
  · obtain ⟨a1, -⟩ := prof_pos h h'
    obtain ⟨c1, -⟩ := prof_neg (t := t - 4) (by linarith) (by linarith)
    rw [a1, c1] at hY
    linarith
  · obtain ⟨a1, a2⟩ := prof_top h' h2
    obtain ⟨c1, c2⟩ := prof_mid (t := t - 4) (by linarith) (by linarith)
    rw [a1, c1] at hY; rw [a2, c2, abs_of_nonpos (by linarith : t - 4 ≤ 0)] at hZ
    linarith

/-- The crossing link `L` of the test object, thickened: `(u, s, v) ↦ (u², y, z + v/4)`. -/
def crossT : C(Fin 1 × Circle × I × TrackInterval, Circle × ℝ × ℝ) :=
  ⟨fun p => (p.2.1 ^ 2,
    max (-1 / 2) (min (1 / 2) ((2 - 4 / π * arccos (p.2.1 : ℂ).im) / 2)) + band p.2.2.1,
    zProf (4 / π * arccos (p.2.1 : ℂ).re) + (p.2.2.2 : ℝ) / 4), by
    have hc := continuous_coe_circle
    unfold zProf band
    fun_prop⟩

theorem crossT_cexp {t : ℝ} (h1 : -4 ≤ t) (h2 : t ≤ 4) (i : Fin 1) (s : I) (v : TrackInterval) :
    crossT (i, Circle.exp (π * t / 4), s, v) =
      (Circle.exp (π * t / 2), yProf t + band s, zProf |t| + (v : ℝ) / 4) := by
  simp only [crossT, ContinuousMap.coe_mk, cexp_sq, cexp_re, cexp_im]
  rw [tau_cexp h1 h2, w_cexp h1 h2]
  rfl

theorem abs_trackInterval (v : TrackInterval) : |(v : ℝ)| ≤ 1 := abs_le.2 ⟨v.2.1, v.2.2⟩

theorem crossT_injective : Function.Injective crossT := by
  rintro ⟨i, u, s, v⟩ ⟨i', u', s', v'⟩ h
  obtain ⟨t, ht1, ht2, rfl⟩ := exists_cexp u
  obtain ⟨t', ht1', ht2', rfl⟩ := exists_cexp u'
  rw [crossT_cexp ht1.le ht2, crossT_cexp ht1'.le ht2'] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨m, hm⟩ := exists_of_cexp_eq hx
  have hb := abs_band s
  have hb' := abs_band s'
  have hv := abs_trackInterval v
  have hv' := abs_trackInterval v'
  rcases int_eq_of_abs_lt (m := m) (by linarith) (by linarith) with rfl | rfl | rfl
  · push_cast at hm
    exact (prof_shift (t := t') (by linarith) ht2' hb' hb hv' hv
      ⟨by rw [show t' - 4 = t by linarith]; linarith,
        by rw [show t' - 4 = t by linarith]; linarith⟩).elim
  · simp only [Int.cast_zero, mul_zero, add_zero] at hm
    subst hm
    have hs : s = s' := band_injective (by linarith)
    have hw : v = v' := by
      refine Subtype.ext ?_
      linarith
    subst hs hw
    rw [Subsingleton.elim i i']
  · push_cast at hm
    exact (prof_shift (t := t) (by linarith) ht2 hb hb' hv hv'
      ⟨by rw [show t - 4 = t' by linarith]; linarith,
        by rw [show t - 4 = t' by linarith]; linarith⟩).elim

/-- The point `0` of `[-1, 1]`. -/
def track0 : TrackInterval := ⟨0, by norm_num, by norm_num⟩

/-- A framed link from a thickened ribbon `T` (an injective map of the compact
`Fin n × S¹ × I × [-1,1]`): its zero section. -/
def linkOf {n : ℕ} (T : C(Fin n × Circle × I × TrackInterval, Circle × ℝ × ℝ))
    (hT : Function.Injective T) : FramedLink (Circle × ℝ × ℝ) ∅ where
  n := n
  toFun := T.comp (⟨fun p => (p.1, p.2.1, p.2.2, track0), by fun_prop⟩)
  isEmbedding := ((ContinuousMap.continuous _).isClosedEmbedding
    (fun ⟨a, b, c⟩ ⟨a', b', c'⟩ h => by
      have := hT h
      simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl, -⟩ := this
      rfl)).isEmbedding
  notMem := fun _ => notMem_empty _
  tame := ⟨T, (T.continuous.isClosedEmbedding hT).isEmbedding, fun x u hu => by
    have : u = track0 := Subtype.ext hu
    subst this; rfl⟩

theorem mem_ribbon_linkOf {n : ℕ} {T : C(Fin n × Circle × I × TrackInterval, Circle × ℝ × ℝ)}
    {hT : Function.Injective T} {p : Circle × ℝ × ℝ} :
    p ∈ (linkOf T hT).ribbon ↔ ∃ i u s, T (i, u, s, track0) = p := by
  simp only [FramedLink.ribbon, linkOf, mem_range, Prod.exists]
  rfl

/-- The chart `(x, y, z) ↦ (exp (πix/2), y, z)` of the cube in `S¹ × ℝ × ℝ`. -/
def betaC : C(StandardBall, Circle × ℝ × ℝ) :=
  ⟨fun p => (Circle.exp (π * p.1 / 2), p.2.1, p.2.2), by fun_prop⟩

theorem betaC_injective : Function.Injective betaC := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩⟩ h
  simp only [betaC, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨hx0, rfl, rfl⟩ := h
  obtain ⟨m, hm⟩ := exists_of_cexp_eq hx0
  have : m = 0 := by
    rcases int_eq_of_abs_lt (m := m) (by linarith [hx.1, hx.2, hx'.1, hx'.2])
      (by linarith [hx.1, hx.2, hx'.1, hx'.2]) with rfl | rfl | rfl
    · push_cast at hm; linarith [hx.1, hx.2, hx'.1, hx'.2]
    · rfl
    · push_cast at hm; linarith [hx.1, hx.2, hx'.1, hx'.2]
  subst this
  simp only [Int.cast_zero, mul_zero, add_zero] at hm
  subst hm; rfl

theorem isEmbedding_betaC : IsEmbedding betaC :=
  (betaC.continuous.isClosedEmbedding betaC_injective).isEmbedding

/-- The crossing link `L`. -/
def linkL : FramedLink (Circle × ℝ × ℝ) ∅ := linkOf crossT crossT_injective

theorem preimage_linkL : betaC ⁻¹' linkL.ribbon = Kauffman.crossingRibbon := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  simp only [linkL, mem_preimage, mem_ribbon_linkOf, Kauffman.crossingRibbon, mem_ofPred_eq,
    betaC, ContinuousMap.coe_mk]
  obtain ⟨hx1, hx2⟩ := hx
  constructor
  · rintro ⟨i, u, s, hq⟩
    obtain ⟨t, ht1, ht2, rfl⟩ := exists_cexp u
    rw [crossT_cexp ht1.le ht2] at hq
    simp only [Prod.mk.injEq, track0] at hq
    obtain ⟨he, rfl, rfl⟩ := hq
    have hb := abs_band s
    rw [abs_le] at hb
    obtain ⟨m, hm⟩ := exists_of_cexp_eq he
    rcases int_eq_of_abs_lt (m := m) (by linarith) (by linarith) with rfl | rfl | rfl
    · push_cast at hm
      obtain ⟨a1, a2⟩ := prof_bot (t := t) (by linarith) (by linarith)
      right
      rw [a1, a2, abs_of_pos (by linarith : 0 < x)]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
    · simp only [Int.cast_zero, mul_zero, add_zero] at hm
      subst hm
      obtain ⟨a1, a2⟩ := prof_mid hx1 hx2
      left
      rw [a1, a2]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by ring⟩
    · push_cast at hm
      obtain ⟨a1, a2⟩ := prof_top (t := t) (by linarith) (by linarith)
      right
      rw [a1, a2, abs_of_nonpos (by linarith : x ≤ 0)]
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  · rintro (⟨hb, rfl⟩ | ⟨hb, rfl⟩)
    · obtain ⟨s, hs⟩ := exists_band hb
      refine ⟨0, Circle.exp (π * x / 4), s, ?_⟩
      rw [crossT_cexp (by linarith) (by linarith), hs, (prof_mid hx1 hx2).1,
        (prof_mid hx1 hx2).2]
      simp only [track0]; ring_nf
    · obtain ⟨s, hs⟩ := exists_band (by rwa [show y - -(x / 2) = y + x / 2 by ring] :
        |y - -(x / 2)| ≤ 1 / 8)
      rcases le_total x 0 with h0 | h0
      · refine ⟨0, Circle.exp (π * (x + 4) / 4), s, ?_⟩
        obtain ⟨a1, a2⟩ := prof_top (t := x + 4) (by linarith) (by linarith)
        rw [crossT_cexp (by linarith) (by linarith), hs, a1, a2, cexp_add_four,
          abs_of_nonpos h0]
        simp only [track0, Prod.mk.injEq]; refine ⟨trivial, by ring, by ring⟩
      · refine ⟨0, Circle.exp (π * (x - 4) / 4), s, ?_⟩
        obtain ⟨a1, a2⟩ := prof_bot (t := x - 4) (by linarith) (by linarith)
        rw [crossT_cexp (by linarith) (by linarith), hs, a1, a2, abs_of_nonneg h0,
          ← cexp_add_four (x - 4), sub_add_cancel]
        simp only [track0, Prod.mk.injEq]; refine ⟨trivial, by ring, by ring⟩

/-- The B-smoothing `L_∞` of the test object, thickened: two bands `y = ±1/2` around `S¹`. -/
def bandsT : C(Fin 2 × Circle × I × TrackInterval, Circle × ℝ × ℝ) :=
  ⟨fun p => (p.2.1, 1 / 2 - ((p.1 : ℕ) : ℝ) + band p.2.2.1, (p.2.2.2 : ℝ) / 4), by
    have : Continuous (fun i : Fin 2 => ((i : ℕ) : ℝ)) := continuous_of_discreteTopology
    unfold band
    fun_prop⟩

theorem bandsT_injective : Function.Injective bandsT := by
  rintro ⟨i, u, s, v⟩ ⟨i', u', s', v'⟩ h
  simp only [bandsT, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨rfl, hy, hz⟩ := h
  have hb := abs_band s
  have hb' := abs_band s'
  rw [abs_le] at hb hb'
  have hi : i = i' := by
    fin_cases i <;> fin_cases i' <;> simp at hy ⊢ <;> linarith
  subst hi
  have hs : s = s' := band_injective (by linarith)
  have hw : v = v' := by
    refine Subtype.ext ?_
    linarith
  subst hs hw
  rfl

/-- The B-smoothing link `L_∞`. -/
def linkInf : FramedLink (Circle × ℝ × ℝ) ∅ := linkOf bandsT bandsT_injective

theorem preimage_linkInf : betaC ⁻¹' linkInf.ribbon = Kauffman.bSmoothingRibbon := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  simp only [linkInf, mem_preimage, mem_ribbon_linkOf, Kauffman.bSmoothingRibbon,
    mem_ofPred_eq, betaC, ContinuousMap.coe_mk]
  constructor
  · rintro ⟨i, u, s, hq⟩
    simp only [bandsT, ContinuousMap.coe_mk, Prod.mk.injEq, track0] at hq
    obtain ⟨-, rfl, rfl⟩ := hq
    have hb := abs_band s
    rw [abs_le] at hb
    refine ⟨by norm_num, ?_⟩
    fin_cases i
    · left; refine abs_le.2 ⟨?_, ?_⟩ <;> simp <;> linarith
    · right; refine abs_le.2 ⟨?_, ?_⟩ <;> simp <;> linarith
  · rintro ⟨rfl, hb | hb⟩
    · obtain ⟨s, hs⟩ := exists_band hb
      refine ⟨0, Circle.exp (π * x / 2), s, ?_⟩
      simp only [bandsT, ContinuousMap.coe_mk, track0, hs, Prod.mk.injEq]
      refine ⟨trivial, by simp, by norm_num⟩
    · obtain ⟨s, hs⟩ := exists_band (by rwa [show y - -(1 / 2) = y + 1 / 2 by ring] :
        |y - -(1 / 2)| ≤ 1 / 8)
      refine ⟨1, Circle.exp (π * x / 2), s, ?_⟩
      simp only [bandsT, ContinuousMap.coe_mk, track0, hs, Prod.mk.injEq]
      refine ⟨trivial, by simp; ring, by norm_num⟩

/-- `max |re u| |im u|`, positive on `S¹`. -/
def muC (u : Circle) : ℝ := max |(u : ℂ).re| |(u : ℂ).im|

theorem re_sq_add_im_sq (u : Circle) : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
  rw [← Complex.normSq_apply]; exact Circle.normSq_coe u

theorem muC_pos (u : Circle) : 0 < muC u := by
  unfold muC
  by_contra h
  replace h := not_lt.1 h
  have h1 : (u : ℂ).re = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans h)
  have h2 : (u : ℂ).im = 0 := abs_nonpos_iff.1 ((le_max_right _ _).trans h)
  have := re_sq_add_im_sq u
  rw [h1, h2] at this; norm_num at this

/-- The sup-normalised coordinates of `u ∈ S¹` (a point of the unit square's boundary). -/
def nre (u : Circle) : ℝ := (u : ℂ).re / muC u

/-- See `nre`. -/
def nim (u : Circle) : ℝ := (u : ℂ).im / muC u

/-- Test for `nre` (R9): at `u = 1` the guard `muC u ≠ 0` holds and `nre 1 = 1`, not the
fallback `0`. -/
theorem nre_one : muC 1 ≠ 0 ∧ nre 1 = 1 := by
  refine ⟨(muC_pos 1).ne', ?_⟩
  simp [nre, muC]

/-- Test for `nim` (R9): at `u = exp (π/2 · i) = i` the guard `muC u ≠ 0` holds and
`nim u = 1`, not the fallback `0`. -/
theorem nim_exp_pi_div_two : muC (Circle.exp (π / 2)) ≠ 0 ∧ nim (Circle.exp (π / 2)) = 1 := by
  refine ⟨(muC_pos _).ne', ?_⟩
  simp [nim, muC]

theorem max_nre_nim (u : Circle) : max |nre u| |nim u| = 1 := by
  unfold nre nim
  rw [abs_div, abs_div, abs_of_pos (muC_pos u), max_div_div_right (muC_pos u).le]
  exact div_self (muC_pos u).ne'

theorem continuous_nre : Continuous nre :=
  (Complex.continuous_re.comp continuous_coe_circle).div
    (by unfold muC; have := continuous_coe_circle; fun_prop) fun u => (muC_pos u).ne'

theorem continuous_nim : Continuous nim :=
  (Complex.continuous_im.comp continuous_coe_circle).div
    (by unfold muC; have := continuous_coe_circle; fun_prop) fun u => (muC_pos u).ne'

theorem nre_nim_injective {u u' : Circle} (h1 : nre u = nre u') (h2 : nim u = nim u') :
    u = u' := by
  have hm := muC_pos u
  have hm' := muC_pos u'
  have e1 : (u : ℂ).re = nre u * muC u := by unfold nre; field_simp
  have e2 : (u : ℂ).im = nim u * muC u := by unfold nim; field_simp
  have e1' : (u' : ℂ).re = nre u' * muC u' := by unfold nre; field_simp
  have e2' : (u' : ℂ).im = nim u' * muC u' := by unfold nim; field_simp
  have n := re_sq_add_im_sq u
  have n' := re_sq_add_im_sq u'
  rw [e1, e2] at n
  rw [e1', e2', ← h1, ← h2] at n'
  have hq : (nre u * nre u + nim u * nim u) * (muC u * muC u - muC u' * muC u') = 0 := by
    linear_combination n - n'
  have hpos : 0 < nre u * nre u + nim u * nim u := by
    have := max_nre_nim u
    rcases le_total |nre u| |nim u| with h | h
    · rw [max_eq_right h] at this
      have : nim u ≠ 0 := fun h0 => by rw [h0, abs_zero] at this; norm_num at this
      linarith [mul_self_pos.2 this, mul_self_nonneg (nre u)]
    · rw [max_eq_left h] at this
      have : nre u ≠ 0 := fun h0 => by rw [h0, abs_zero] at this; norm_num at this
      linarith [mul_self_pos.2 this, mul_self_nonneg (nim u)]
  have hmm : muC u = muC u' := by
    rcases mul_eq_zero.1 hq with h | h
    · linarith
    · nlinarith
  apply Circle.ext
  apply Complex.ext
  · rw [e1, e1', h1, hmm]
  · rw [e2, e2', h2, hmm]

theorem shell_d {a b r : ℝ} (hr : |r| ≤ 1 / 8) (hab : max |a| |b| = 1) :
    max (|(3 / 2 + r) * a| - 3 / 2) (|(1 / 2 + r) * b| - 1 / 2) = r := by
  rw [abs_le] at hr
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 3 / 2 + r),
    abs_of_pos (by linarith : (0 : ℝ) < 1 / 2 + r)]
  have ha : |a| ≤ 1 := hab ▸ le_max_left _ _
  have hb : |b| ≤ 1 := hab ▸ le_max_right _ _
  have h1 := mul_le_mul_of_nonneg_left ha (by linarith : (0 : ℝ) ≤ 3 / 2 + r)
  have h2 := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ 1 / 2 + r)
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h] at hab
    rw [hab, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h] at hab
    rw [hab, max_eq_left (by linarith)]; ring

theorem shell_surj {P Q : ℝ} (hr : |max (|P| - 3 / 2) (|Q| - 1 / 2)| ≤ 1 / 8) :
    ∃ (u : Circle) (s : I), (3 / 2 + band s) * nre u = P ∧ (1 / 2 + band s) * nim u = Q := by
  set r := max (|P| - 3 / 2) (|Q| - 1 / 2) with hrdef
  obtain ⟨s, hs⟩ := exists_band hr
  have hr' := abs_le.1 hr
  have hp : 0 < 3 / 2 + r := by linarith
  have hq : 0 < 1 / 2 + r := by linarith
  set α := P / (3 / 2 + r)
  set β := Q / (1 / 2 + r)
  have hmax : max |α| |β| = 1 := by
    simp only [α, β, abs_div, abs_of_pos hp, abs_of_pos hq]
    have hP : |P| ≤ 3 / 2 + r := by linarith [le_max_left (|P| - 3 / 2) (|Q| - 1 / 2)]
    have hQ : |Q| ≤ 1 / 2 + r := by linarith [le_max_right (|P| - 3 / 2) (|Q| - 1 / 2)]
    rcases le_total (|P| - 3 / 2) (|Q| - 1 / 2) with h | h
    · have : r = |Q| - 1 / 2 := max_eq_right h
      rw [show |Q| = 1 / 2 + r by linarith, div_self hq.ne']
      exact max_eq_right ((div_le_one hp).2 hP)
    · have : r = |P| - 3 / 2 := max_eq_left h
      rw [show |P| = 3 / 2 + r by linarith, div_self hp.ne']
      exact max_eq_left ((div_le_one hq).2 hQ)
  set z : ℂ := ⟨α, β⟩
  have hz : z ≠ 0 := by
    intro h0
    have h1 : α = 0 := congrArg Complex.re h0
    have h2 : β = 0 := congrArg Complex.im h0
    rw [h1, h2, abs_zero, max_self] at hmax; norm_num at hmax
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set u := Circle.exp (Complex.arg z)
  have hu : (u : ℂ) = z / (‖z‖ : ℂ) := by
    rw [Circle.coe_exp, eq_div_iff (by exact_mod_cast hn.ne'), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hre : (u : ℂ).re = α / ‖z‖ := by
    rw [hu, Complex.div_ofReal_re]
  have him : (u : ℂ).im = β / ‖z‖ := by
    rw [hu, Complex.div_ofReal_im]
  have hmu : muC u = 1 / ‖z‖ := by
    unfold muC
    rw [hre, him, abs_div α, abs_div β, abs_of_pos hn, max_div_div_right hn.le, hmax]
  have hα : α * (3 / 2 + r) = P := div_mul_cancel₀ P hp.ne'
  have hβ : β * (1 / 2 + r) = Q := div_mul_cancel₀ Q hq.ne'
  refine ⟨u, s, ?_, ?_⟩
  · unfold nre; rw [hre, hmu, hs, div_div_div_cancel_right₀ hn.ne']
    rw [div_one]; linear_combination hα
  · unfold nim; rw [him, hmu, hs, div_div_div_cancel_right₀ hn.ne']
    rw [div_one]; linear_combination hβ

/-- The A-smoothing `L₀` of the test object, thickened: the sup-norm shell of width `1/4`
around the boundary of the square `[1/2, 7/2] × [-1/2, 1/2]` (`x` read through `exp (πix/2)`). -/
def capsT : C(Fin 1 × Circle × I × TrackInterval, Circle × ℝ × ℝ) :=
  ⟨fun p => (Circle.exp (π * (2 + (3 / 2 + band p.2.2.1) * nre p.2.1) / 2),
    (1 / 2 + band p.2.2.1) * nim p.2.1, (p.2.2.2 : ℝ) / 4), by
    have := continuous_nre
    have := continuous_nim
    unfold band
    fun_prop⟩

theorem abs_nre_le (u : Circle) : |nre u| ≤ 1 := max_nre_nim u ▸ le_max_left _ _

theorem abs_nim_le (u : Circle) : |nim u| ≤ 1 := max_nre_nim u ▸ le_max_right _ _

theorem capsT_injective : Function.Injective capsT := by
  rintro ⟨i, u, s, v⟩ ⟨i', u', s', v'⟩ h
  simp only [capsT, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨m, hm⟩ := exists_of_cexp_eq hx
  have hb := abs_band s
  have hb' := abs_band s'
  have hb1 := abs_le.1 hb
  have hb1' := abs_le.1 hb'
  have ha := abs_le.1 (abs_nre_le u)
  have ha' := abs_le.1 (abs_nre_le u')
  have k1 : |(3 / 2 + band s) * nre u| ≤ 13 / 8 := by
    rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nre_le u, abs_nonneg (nre u)]
  have k2 : |(3 / 2 + band s') * nre u'| ≤ 13 / 8 := by
    rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nre_le u', abs_nonneg (nre u')]
  rw [abs_le] at k1 k2
  have hm0 : m = 0 := by
    rcases int_eq_of_abs_lt (m := m) (by linarith) (by linarith) with rfl | rfl | rfl
    · push_cast at hm; linarith
    · rfl
    · push_cast at hm; linarith
  subst hm0
  simp only [Int.cast_zero, mul_zero, add_zero] at hm
  have hP : (3 / 2 + band s) * nre u = (3 / 2 + band s') * nre u' := by linarith
  have hr : band s = band s' := by
    rw [← shell_d hb (max_nre_nim u), ← shell_d hb' (max_nre_nim u'), hP, hy]
  have hs : s = s' := band_injective hr
  subst hs
  have hu : u = u' := nre_nim_injective
    (mul_left_cancel₀ (by linarith : (3 / 2 + band s) ≠ 0) hP)
    (mul_left_cancel₀ (by linarith : (1 / 2 + band s) ≠ 0) hy)
  have hw : v = v' := by
    refine Subtype.ext ?_
    linarith
  subst hu hw
  rw [Subsingleton.elim i i']

/-- The A-smoothing link `L₀`. -/
def linkZero : FramedLink (Circle × ℝ × ℝ) ∅ := linkOf capsT capsT_injective

theorem capsT_apply (i : Fin 1) (u : Circle) (s : I) :
    capsT (i, u, s, track0) = (Circle.exp (π * (2 + (3 / 2 + band s) * nre u) / 2),
      (1 / 2 + band s) * nim u, 0) := by
  simp only [capsT, ContinuousMap.coe_mk, track0, zero_div]

theorem preimage_linkZero : betaC ⁻¹' linkZero.ribbon = Kauffman.aSmoothingRibbon := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  simp only [linkZero, mem_preimage, mem_ribbon_linkOf, Kauffman.aSmoothingRibbon,
    mem_ofPred_eq, betaC, ContinuousMap.coe_mk]
  obtain ⟨hx1, hx2⟩ := hx
  constructor
  · rintro ⟨i, u, s, hq⟩
    rw [capsT_apply] at hq
    simp only [Prod.mk.injEq] at hq
    obtain ⟨he, rfl, rfl⟩ := hq
    have hd := shell_d (abs_band s) (max_nre_nim u)
    have hb := abs_le.1 (abs_band s)
    have ha := abs_le.1 (abs_nre_le u)
    have k1 : |(3 / 2 + band s) * nre u| ≤ 13 / 8 := by
      rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nre_le u, abs_nonneg (nre u)]
    have k1' := abs_le.1 k1
    obtain ⟨m, hm⟩ := exists_of_cexp_eq he
    have hP : |(3 / 2 + band s) * nre u| - 3 / 2 = 1 / 2 - |x| := by
      rcases int_eq_of_abs_lt (m := m) (by linarith) (by linarith) with rfl | rfl | rfl
      · push_cast at hm; linarith
      · simp only [Int.cast_zero, mul_zero, add_zero] at hm
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · push_cast at hm
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
    rw [hP] at hd
    refine ⟨rfl, by linarith [le_max_left (1 / 2 - |x|) (|(1 / 2 + band s) * nim u| - 1 / 2)],
      by linarith [le_max_right (1 / 2 - |x|) (|(1 / 2 + band s) * nim u| - 1 / 2)], ?_⟩
    rintro ⟨h1, h2⟩
    have := max_lt (by linarith : 1 / 2 - |x| < -1 / 8)
      (by linarith : |(1 / 2 + band s) * nim u| - 1 / 2 < -1 / 8)
    linarith
  · rintro ⟨rfl, h1, h2, h3⟩
    have hd : |max (1 / 2 - |x|) (|y| - 1 / 2)| ≤ 1 / 8 := by
      rw [abs_le]; constructor
      · by_contra hc; replace hc := not_le.1 hc
        exact h3 ⟨by linarith [le_max_left (1 / 2 - |x|) (|y| - 1 / 2)],
          by linarith [le_max_right (1 / 2 - |x|) (|y| - 1 / 2)]⟩
      · exact max_le (by linarith) (by linarith)
    rcases le_total 0 x with h0 | h0
    · obtain ⟨u, s, hP, hQ⟩ := shell_surj (P := x - 2) (Q := y) (by
        rwa [abs_of_nonpos (by linarith : x - 2 ≤ 0), show -(x - 2) - 3 / 2 = 1 / 2 - |x| by
          rw [abs_of_nonneg h0]; ring])
      refine ⟨0, u, s, ?_⟩
      rw [capsT_apply, hP, hQ, show 2 + (x - 2) = x by ring]
    · obtain ⟨u, s, hP, hQ⟩ := shell_surj (P := x + 2) (Q := y) (by
        rwa [abs_of_nonneg (by linarith : 0 ≤ x + 2), show x + 2 - 3 / 2 = 1 / 2 - |x| by
          rw [abs_of_nonpos h0]; ring])
      refine ⟨0, u, s, ?_⟩
      rw [capsT_apply, hP, hQ, show 2 + (x + 2) = x + 4 by ring, cexp_add_four]

/-- The part of the test object's links outside the chart: two bands over the arc
`1 < x < 3` of `S¹`. -/
def outsideBands : Set (Circle × ℝ × ℝ) :=
  {p | ∃ X, 1 < X ∧ X < 3 ∧ p.1 = Circle.exp (π * X / 2) ∧ p.2.2 = 0 ∧
    (|p.2.1 - 1 / 2| ≤ 1 / 8 ∨ |p.2.1 + 1 / 2| ≤ 1 / 8)}

theorem notMem_range_betaC {X y z : ℝ} (h1 : 1 < X) (h2 : X < 3) :
    (Circle.exp (π * X / 2), y, z) ∉ range betaC := by
  rintro ⟨⟨⟨x, hx⟩, _, _⟩, h⟩
  simp only [betaC, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨m, hm⟩ := exists_of_cexp_eq h.1
  have := hx.1
  have := hx.2
  rcases int_eq_of_abs_lt (m := m) (by linarith) (by linarith) with rfl | rfl | rfl <;>
    push_cast at hm <;> linarith

theorem mem_range_betaC {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    (Circle.exp (π * x / 2), y, z) ∈ range betaC :=
  ⟨(⟨x, abs_le.1 hx⟩, ⟨y, abs_le.1 hy⟩, ⟨z, abs_le.1 hz⟩), rfl⟩

theorem crossT_cexp0 {t : ℝ} (h1 : -4 ≤ t) (h2 : t ≤ 4) (i : Fin 1) (s : I) :
    crossT (i, Circle.exp (π * t / 4), s, track0) =
      (Circle.exp (π * t / 2), yProf t + band s, zProf |t|) := by
  rw [crossT_cexp h1 h2]; simp [track0]

theorem cexp_sub_four (x : ℝ) : Circle.exp (π * (x - 4) / 2) = Circle.exp (π * x / 2) := by
  rw [← cexp_add_four (x - 4), sub_add_cancel]

theorem diff_linkL : linkL.ribbon \ range betaC = outsideBands := by
  ext p
  simp only [linkL, mem_sdiff, mem_ribbon_linkOf, outsideBands, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, u, s, rfl⟩, hn⟩
    obtain ⟨t, ht1, ht2, rfl⟩ := exists_cexp u
    rw [crossT_cexp0 ht1.le ht2] at hn ⊢
    have hb := abs_le.1 (abs_band s)
    rcases le_or_gt t (-3) with h1 | h1
    · obtain ⟨a1, a2⟩ := prof_bot ht1.le h1
      rw [a1, a2, ← cexp_add_four t] at hn
      exact (hn (mem_range_betaC (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))).elim
    rcases lt_or_ge t (-1) with h2 | h2
    · obtain ⟨a1, a2⟩ := prof_neg h1.le h2.le
      refine ⟨t + 4, by linarith, by linarith, (cexp_add_four t).symm, a2, Or.inr ?_⟩
      rw [a1]; exact abs_le.2 ⟨by linarith, by linarith⟩
    rcases le_or_gt t 1 with h3 | h3
    · obtain ⟨a1, a2⟩ := prof_mid h2 h3
      rw [a1, a2] at hn
      have := abs_le.2 ⟨h2, h3⟩
      exact (hn (mem_range_betaC (abs_le.2 ⟨h2, h3⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
        (by rw [abs_le]; constructor <;> linarith [abs_nonneg t]))).elim
    rcases lt_or_ge t 3 with h4 | h4
    · obtain ⟨a1, a2⟩ := prof_pos h3.le h4.le
      refine ⟨t, h3, h4, rfl, a2, Or.inl ?_⟩
      rw [a1]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · obtain ⟨a1, a2⟩ := prof_top h4 ht2
      rw [a1, a2, ← cexp_sub_four t] at hn
      exact (hn (mem_range_betaC (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))).elim
  · rintro ⟨X, h1, h2, hp1, hp3, hb⟩
    obtain ⟨c, y, z⟩ := p
    simp only at hp1 hp3 hb
    subst hp1 hp3
    refine ⟨?_, notMem_range_betaC h1 h2⟩
    rcases hb with hb | hb
    · obtain ⟨s, hs⟩ := exists_band hb
      refine ⟨0, Circle.exp (π * X / 4), s, ?_⟩
      obtain ⟨a1, a2⟩ := prof_pos h1.le h2.le
      rw [crossT_cexp0 (by linarith) (by linarith), a1, a2, hs]
      simp only [Prod.mk.injEq]; exact ⟨trivial, by ring, trivial⟩
    · obtain ⟨s, hs⟩ := exists_band (by rwa [show y - -(1 / 2) = y + 1 / 2 by ring] :
        |y - -(1 / 2)| ≤ 1 / 8)
      refine ⟨0, Circle.exp (π * (X - 4) / 4), s, ?_⟩
      obtain ⟨a1, a2⟩ := prof_neg (t := X - 4) (by linarith) (by linarith)
      rw [crossT_cexp0 (by linarith) (by linarith), a1, a2, hs, cexp_sub_four]
      simp only [Prod.mk.injEq]; exact ⟨trivial, by ring, trivial⟩

theorem diff_linkInf : linkInf.ribbon \ range betaC = outsideBands := by
  ext p
  simp only [linkInf, mem_sdiff, mem_ribbon_linkOf, outsideBands, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, u, s, rfl⟩, hn⟩
    obtain ⟨t, ht1, ht2, rfl⟩ := exists_cexp u
    simp only [bandsT, ContinuousMap.coe_mk, track0] at hn ⊢
    rw [show π * t / 4 = π * (t / 2) / 2 by ring] at hn ⊢
    have hb := abs_le.1 (abs_band s)
    have hy : |1 / 2 - ((i : ℕ) : ℝ) + band s - 1 / 2| ≤ 1 / 8 ∨
        |1 / 2 - ((i : ℕ) : ℝ) + band s + 1 / 2| ≤ 1 / 8 := by
      fin_cases i
      · left; refine abs_le.2 ⟨?_, ?_⟩ <;> simp <;> linarith
      · right; refine abs_le.2 ⟨?_, ?_⟩ <;> simp <;> linarith
    have hy1 : |1 / 2 - ((i : ℕ) : ℝ) + band s| ≤ 1 := by
      fin_cases i <;> refine abs_le.2 ⟨?_, ?_⟩ <;> simp <;> linarith
    rcases lt_or_ge (t / 2) (-1) with h1 | h1
    · exact ⟨t / 2 + 4, by linarith, by linarith, (cexp_add_four _).symm, by norm_num, hy⟩
    rcases le_or_gt (t / 2) 1 with h2 | h2
    · exact (hn (mem_range_betaC (abs_le.2 ⟨h1, h2⟩) hy1 (by norm_num))).elim
    · exact ⟨t / 2, h2, by linarith, rfl, by norm_num, hy⟩
  · rintro ⟨X, h1, h2, hp1, hp3, hb⟩
    obtain ⟨c, y, z⟩ := p
    simp only at hp1 hp3 hb
    subst hp1 hp3
    refine ⟨?_, notMem_range_betaC h1 h2⟩
    rcases hb with hb | hb
    · obtain ⟨s, hs⟩ := exists_band hb
      refine ⟨0, Circle.exp (π * X / 2), s, ?_⟩
      simp only [bandsT, ContinuousMap.coe_mk, track0, hs, Prod.mk.injEq]
      exact ⟨trivial, by simp, by norm_num⟩
    · obtain ⟨s, hs⟩ := exists_band (by rwa [show y - -(1 / 2) = y + 1 / 2 by ring] :
        |y - -(1 / 2)| ≤ 1 / 8)
      refine ⟨1, Circle.exp (π * X / 2), s, ?_⟩
      simp only [bandsT, ContinuousMap.coe_mk, track0, hs, Prod.mk.injEq]
      exact ⟨trivial, by simp; ring, by norm_num⟩

theorem diff_linkZero : linkZero.ribbon \ range betaC = outsideBands := by
  ext p
  simp only [linkZero, mem_sdiff, mem_ribbon_linkOf, outsideBands, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, u, s, rfl⟩, hn⟩
    rw [capsT_apply] at hn ⊢
    have hd := shell_d (abs_band s) (max_nre_nim u)
    have hb := abs_le.1 (abs_band s)
    have k1 : |(3 / 2 + band s) * nre u| ≤ 13 / 8 := by
      rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nre_le u, abs_nonneg (nre u)]
    have k2 : |(1 / 2 + band s) * nim u| ≤ 5 / 8 := by
      rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nim_le u, abs_nonneg (nim u)]
    have k1' := abs_le.1 k1
    rcases le_or_gt (2 + (3 / 2 + band s) * nre u) 1 with h1 | h1
    · exact (hn (mem_range_betaC (abs_le.2 ⟨by linarith, h1⟩) (by linarith) (by norm_num))).elim
    rcases lt_or_ge (2 + (3 / 2 + band s) * nre u) 3 with h2 | h2
    · refine ⟨_, h1, h2, rfl, rfl, ?_⟩
      have hlt : |(3 / 2 + band s) * nre u| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      have hP : |(3 / 2 + band s) * nre u| - 3 / 2 < band s := by linarith
      have hQ : |(1 / 2 + band s) * nim u| - 1 / 2 = band s := by
        rcases le_total (|(3 / 2 + band s) * nre u| - 3 / 2)
            (|(1 / 2 + band s) * nim u| - 1 / 2) with h | h
        · rwa [max_eq_right h] at hd
        · rw [max_eq_left h] at hd; linarith
      rcases le_total 0 ((1 / 2 + band s) * nim u) with h0 | h0
      · left; rw [abs_of_nonneg h0] at hQ
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · right; rw [abs_of_nonpos h0] at hQ
        exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [← cexp_sub_four] at hn
      exact (hn (mem_range_betaC (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
        (by norm_num))).elim
  · rintro ⟨X, h1, h2, hp1, hp3, hb⟩
    obtain ⟨c, y, z⟩ := p
    simp only at hp1 hp3 hb
    subst hp1 hp3
    refine ⟨?_, notMem_range_betaC h1 h2⟩
    have hy : 3 / 8 ≤ |y| ∧ |y| ≤ 5 / 8 := by
      rcases hb with hb | hb <;> obtain ⟨b1, b2⟩ := abs_le.1 hb
      · rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
      · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
    have hX : |X - 2| - 3 / 2 ≤ |y| - 1 / 2 := by
      have := abs_lt.2 (⟨by linarith, by linarith⟩ : -1 < X - 2 ∧ X - 2 < 1)
      linarith
    obtain ⟨u, s, hP, hQ⟩ := shell_surj (P := X - 2) (Q := y) (by
      rw [max_eq_right hX, abs_le]; constructor <;> linarith)
    refine ⟨0, u, s, ?_⟩
    rw [capsT_apply, hP, hQ, show 2 + (X - 2) = X by ring]

theorem isotopic_isPreconnected_iff {L L' : FramedLink (Circle × ℝ × ℝ) ∅}
    (h : L.Isotopic L') : IsPreconnected L.ribbon ↔ IsPreconnected L'.ribbon := by
  obtain ⟨φ, ⟨F⟩, hφ⟩ := h
  obtain ⟨⟨e, he⟩, -⟩ := F.prop 1
  have h1 : ⇑e = ⇑φ := by
    rw [he]; funext x; exact F.apply_one x
  rw [← hφ, show ⇑φ = ⇑e from h1.symm, e.isPreconnected_image]

theorem isPreconnected_ribbon_linkZero : IsPreconnected linkZero.ribbon := by
  have : PreconnectedSpace (Fin 1) := ⟨Set.subsingleton_of_subsingleton.isPreconnected⟩
  exact isPreconnected_range (f := capsT.comp
    ⟨fun p : Fin 1 × Circle × I => (p.1, p.2.1, p.2.2, track0), by fun_prop⟩)
    (ContinuousMap.continuous _)

theorem not_isPreconnected_ribbon_linkInf : ¬ IsPreconnected linkInf.ribbon := by
  intro h
  have hI := h.image (fun p : Circle × ℝ × ℝ => p.2.1)
    (continuous_fst.comp continuous_snd).continuousOn
  obtain ⟨s, hs⟩ := exists_band (r := 0) (by norm_num)
  have m0 : (1 / 2 : ℝ) ∈ (fun p : Circle × ℝ × ℝ => p.2.1) '' linkInf.ribbon :=
    ⟨bandsT (0, 1, s, track0), mem_ribbon_linkOf.2 ⟨0, 1, s, rfl⟩, by
      simp [bandsT, hs]⟩
  have m1 : (-1 / 2 : ℝ) ∈ (fun p : Circle × ℝ × ℝ => p.2.1) '' linkInf.ribbon :=
    ⟨bandsT (1, 1, s, track0), mem_ribbon_linkOf.2 ⟨1, 1, s, rfl⟩, by
      simp [bandsT, hs]; norm_num⟩
  obtain ⟨q, hq, hq0⟩ := hI.Icc_subset m1 m0 (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc _ _)
  obtain ⟨i, u, s', rfl⟩ := mem_ribbon_linkOf.1 hq
  have hb := abs_le.1 (abs_band s')
  simp only [bandsT, ContinuousMap.coe_mk] at hq0
  fin_cases i <;> simp at hq0 <;> linarith

theorem toClass_linkZero_ne : linkZero.toClass ≠ linkInf.toClass := by
  intro h
  have key : ∀ a b : FramedLink (Circle × ℝ × ℝ) ∅,
      Relation.EqvGen FramedLink.Isotopic a b →
      (IsPreconnected a.ribbon ↔ IsPreconnected b.ribbon) := by
    intro a b hab
    induction hab with
    | rel x y hxy => exact isotopic_isPreconnected_iff hxy
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact not_isPreconnected_ribbon_linkInf
    ((key _ _ (Quot.eqvGen_exact h)).1 isPreconnected_ribbon_linkZero)

end SolidTorus

section UnionUnknot

/-- An ambient isotopy carries an empty ribbon to an empty ribbon, so emptiness of the ribbon is
constant along `Relation.EqvGen FramedLink.Isotopic`. -/
theorem ribbon_eq_empty_iff_of_eqvGen {M : Type*} [TopologicalSpace M] {bdry : Set M}
    {a b : FramedLink M bdry} (h : Relation.EqvGen FramedLink.Isotopic a b) :
    a.ribbon = ∅ ↔ b.ribbon = ∅ := by
  induction h with
  | rel x y hxy =>
    obtain ⟨φ, -, hφ⟩ := hxy
    rw [← hφ, Set.image_eq_empty]
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- The pair `L = ∅`, `L' = ∅ ⊔ ○` in `ℝ³`: `L` has empty ribbon, `L'` does not, and
`L.IsUnionUnknot L'` through the inclusion of the cube. -/
theorem exists_isUnionUnknot_empty :
    ∃ L L' : Canon.Skein.FramedLink (ℝ × ℝ × ℝ) ∅,
      L.ribbon = ∅ ∧ L'.ribbon.Nonempty ∧ L.IsUnionUnknot L' := by
  have hmax : ∀ c a b : ℝ, 0 ≤ c → max |c * a| |c * b| = c * max |a| |b| := by
    intro c a b hc
    rw [abs_mul, abs_mul, abs_of_nonneg hc, ← mul_max_of_nonneg _ _ hc]
  have hsq : ∀ θ : Circle, (θ : ℂ).re * (θ : ℂ).re + (θ : ℂ).im * (θ : ℂ).im = 1 := by
    intro θ
    have := Circle.normSq_coe θ
    rwa [Complex.normSq_apply] at this
  have mpos : ∀ θ : Circle, 0 < max |(θ : ℂ).re| |(θ : ℂ).im| := by
    intro θ
    by_contra hn
    rw [not_lt] at hn
    have h1 : (θ : ℂ).re = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans hn)
    have h2 : (θ : ℂ).im = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans hn)
    have := hsq θ
    rw [h1, h2] at this
    norm_num at this
  obtain ⟨k, hk, hkdef⟩ : ∃ k : Circle × unitInterval → ℝ, Continuous k ∧
      ∀ q, k q = (1 + (q.2 : ℝ)) / 4 / max |(q.1 : ℂ).re| |(q.1 : ℂ).im| :=
    ⟨_, Continuous.div (by fun_prop) (by fun_prop) fun q => (mpos q.1).ne', fun _ => rfl⟩
  have kpos : ∀ q, 0 < k q := by
    intro q
    rw [hkdef]
    exact div_pos (by linarith [q.2.2.1]) (mpos q.1)
  have kmax : ∀ q : Circle × unitInterval,
      max |k q * (q.1 : ℂ).re| |k q * (q.1 : ℂ).im| = (1 + (q.2 : ℝ)) / 4 := by
    intro q
    rw [hmax _ _ _ (kpos q).le, hkdef, div_mul_cancel₀ _ (mpos q.1).ne']
  have inj : ∀ q q' : Circle × unitInterval, k q * (q.1 : ℂ).re = k q' * (q'.1 : ℂ).re →
      k q * (q.1 : ℂ).im = k q' * (q'.1 : ℂ).im → q = q' := by
    intro q q' h1 h2
    have hs : (q.2 : ℝ) = q'.2 := by
      have := kmax q
      rw [h1, h2, kmax q'] at this
      linarith
    have hkk : k q = k q' := by
      have e1 : (k q * (q.1 : ℂ).re) * (k q * (q.1 : ℂ).re) +
          (k q * (q.1 : ℂ).im) * (k q * (q.1 : ℂ).im) = k q * k q := by
        linear_combination (k q * k q) * hsq q.1
      have e2 : (k q' * (q'.1 : ℂ).re) * (k q' * (q'.1 : ℂ).re) +
          (k q' * (q'.1 : ℂ).im) * (k q' * (q'.1 : ℂ).im) = k q' * k q' := by
        linear_combination (k q' * k q') * hsq q'.1
      rw [h1, h2, e2] at e1
      nlinarith [kpos q, kpos q']
    rw [hkk] at h1 h2
    have ha := mul_left_cancel₀ (kpos q').ne' h1
    have hb := mul_left_cancel₀ (kpos q').ne' h2
    exact Prod.ext (Circle.ext (Complex.ext ha hb)) (Subtype.ext hs)
  let L : Canon.Skein.FramedLink (ℝ × ℝ × ℝ) ∅ :=
    { n := 0
      toFun := ⟨fun x => x.1.elim0, (Topology.IsOpenEmbedding.of_isEmpty _).continuous⟩
      isEmbedding := Topology.IsEmbedding.of_subsingleton _
      notMem := fun x => x.1.elim0
      tame := ⟨⟨fun x => x.1.elim0, (Topology.IsOpenEmbedding.of_isEmpty _).continuous⟩,
        Topology.IsEmbedding.of_subsingleton _, fun x => x.1.elim0⟩ }
  have hL : L.ribbon = ∅ := Set.range_eq_empty _
  let F : C(Fin 1 × Circle × unitInterval, ℝ × ℝ × ℝ) :=
    ⟨fun x => (k x.2 * (x.2.1 : ℂ).re, k x.2 * (x.2.1 : ℂ).im, 0), by fun_prop⟩
  let G : C(Fin 1 × Circle × unitInterval × Canon.Skein.TrackInterval, ℝ × ℝ × ℝ) :=
    ⟨fun x => (k (x.2.1, x.2.2.1) * (x.2.1 : ℂ).re, k (x.2.1, x.2.2.1) * (x.2.1 : ℂ).im,
      (x.2.2.2 : ℝ)), by fun_prop⟩
  have hF : Topology.IsEmbedding F := by
    refine (F.continuous.isClosedEmbedding ?_).isEmbedding
    rintro ⟨i, q⟩ ⟨i', q'⟩ he
    simp only [F, ContinuousMap.coe_mk, Prod.mk.injEq] at he
    exact Prod.ext (Subsingleton.elim i i') (inj q q' he.1 he.2.1)
  have hG : Topology.IsEmbedding G := by
    refine (G.continuous.isClosedEmbedding ?_).isEmbedding
    rintro ⟨i, θ, s, u⟩ ⟨i', θ', s', u'⟩ he
    simp only [G, ContinuousMap.coe_mk, Prod.mk.injEq] at he
    have := inj (θ, s) (θ', s') he.1 he.2.1
    simp only [Prod.mk.injEq] at this
    rw [Subsingleton.elim i i', this.1, this.2, Subtype.ext he.2.2]
  let L' : Canon.Skein.FramedLink (ℝ × ℝ × ℝ) ∅ :=
    { n := 1
      toFun := F
      isEmbedding := hF
      notMem := fun _ => Set.notMem_empty _
      tame := ⟨G, hG, fun x u hu => by
        simp only [G, F, ContinuousMap.coe_mk, hu]⟩ }
  have hrange : Set.range F = incl '' Canon.Skein.unknotAnnulus := by
    ext v
    constructor
    · rintro ⟨⟨i, q⟩, rfl⟩
      have hq := kmax q
      have s0 := q.2.2.1
      have s1 := q.2.2.2
      have ba : |k q * (q.1 : ℂ).re| ≤ 1 := by
        have := le_max_left |k q * (q.1 : ℂ).re| |k q * (q.1 : ℂ).im|
        linarith
      have bb : |k q * (q.1 : ℂ).im| ≤ 1 := by
        have := le_max_right |k q * (q.1 : ℂ).re| |k q * (q.1 : ℂ).im|
        linarith
      refine ⟨(⟨_, (abs_le.mp ba).1, (abs_le.mp ba).2⟩, ⟨_, (abs_le.mp bb).1, (abs_le.mp bb).2⟩,
        ⟨0, by norm_num, by norm_num⟩), ⟨rfl, ?_⟩, rfl⟩
      show max |k q * (q.1 : ℂ).re| |k q * (q.1 : ℂ).im| ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)
      rw [hq]
      constructor <;> linarith
    · rintro ⟨p, ⟨hz, hr0, hr1⟩, rfl⟩
      set x : ℝ := (p.1 : ℝ) with hx
      set y : ℝ := (p.2.1 : ℝ) with hy
      set r : ℝ := max |x| |y| with hr
      have rpos : 0 < r := by linarith
      set w : ℂ := ⟨x, y⟩ with hw
      have wne : w ≠ 0 := by
        intro h0
        have e1 : x = 0 := congrArg Complex.re h0
        have e2 : y = 0 := congrArg Complex.im h0
        rw [hr, e1, e2] at rpos
        simp at rpos
      set n : ℝ := ‖w‖ with hn
      have npos : 0 < n := norm_pos_iff.mpr wne
      have hmem : w / (n : ℂ) ∈ Submonoid.unitSphere ℂ := by
        show w / (n : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg npos.le,
          div_self npos.ne']
      let θ : Circle := (⟨w / (n : ℂ), hmem⟩ : Submonoid.unitSphere ℂ)
      have hre : (θ : ℂ).re = n⁻¹ * x := by
        show (w / (n : ℂ)).re = n⁻¹ * x
        rw [Complex.div_ofReal_re]
        ring
      have him : (θ : ℂ).im = n⁻¹ * y := by
        show (w / (n : ℂ)).im = n⁻¹ * y
        rw [Complex.div_ofReal_im]
        ring
      let s : unitInterval := ⟨4 * r - 1, by linarith, by linarith⟩
      have hks : k (θ, s) = n := by
        rw [hkdef, hre, him, hmax _ _ _ (inv_nonneg.mpr npos.le)]
        show (1 + (4 * r - 1)) / 4 / (n⁻¹ * r) = n
        field_simp
        ring
      refine ⟨(0, θ, s), ?_⟩
      show (k (θ, s) * (θ : ℂ).re, k (θ, s) * (θ : ℂ).im, (0 : ℝ)) =
        ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ))
      rw [hks, hre, him, ← hx, ← hy, hz]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · show n * (n⁻¹ * x) = x
        field_simp
      · show n * (n⁻¹ * y) = y
        field_simp
  refine ⟨L, L', hL, ⟨_, (0, 1, 0), rfl⟩, incl, isEmbedding_incl, ?_, ?_⟩
  · rw [hL, Set.empty_union]
    exact Set.disjoint_empty _
  · show Set.range F = L.ribbon ∪ incl '' Canon.Skein.unknotAnnulus
    rw [hL, Set.empty_union, hrange]

end UnionUnknot

/-- Isotopic links have the same class. -/
theorem toClass_eq_of_isotopic {M : Type*} [TopologicalSpace M] {bdry : Set M}
    (L L' : Canon.Skein.FramedLink M bdry) (h : L.Isotopic L') : L.toClass = L'.toClass :=
  Quot.sound h

/-- Every framed link class is the class `[L]` of a framed link (`toClass` is the
quotient map, not a constant fallback). -/
theorem toClass_surjective {M : Type*} [TopologicalSpace M] {bdry : Set M} :
    Function.Surjective (Canon.Skein.FramedLink.toClass (M := M) (bdry := bdry)) :=
  fun c => Quot.exists_rep c

/-- The framing relation `L ⊔ ○ + (A² + A⁻²) L` has coefficient sum `1 + A² + A⁻²`; at
`A = 2` over `ℝ` this is `21/4`. -/
theorem framingRelation_augmentation (L L' : Canon.Skein.FramedLink (ℝ × ℝ × ℝ) ∅)
    (h : L.IsUnionUnknot L') :
    Finsupp.linearCombination ℝ (fun _ => (1 : ℝ))
      (Canon.Skein.Kauffman.framingRelation (Units.mk0 (2 : ℝ) two_ne_zero) L L' h) =
        21 / 4 := by
  norm_num [Canon.Skein.Kauffman.framingRelation, Finsupp.linearCombination_single]

/-- For `L = ∅` and `L' = ∅ ⊔ ○` in `ℝ³`, with `[∅] ≠ [○]`, the
framing relation at `A = 2` is `[L'] + (2² + 2⁻²)[L] = [L'] + (17/4)[L]` (a flipped loop sign
gives `−17/4`, a dropped `A⁻²` gives `4`). -/
theorem exists_framingRelation_eq :
    ∃ (L L' : Canon.Skein.FramedLink (ℝ × ℝ × ℝ) ∅) (h : L.IsUnionUnknot L'),
      L.toClass ≠ L'.toClass ∧
      Canon.Skein.Kauffman.framingRelation (Units.mk0 (2 : ℝ) two_ne_zero) L L' h =
        Finsupp.single L'.toClass 1 + (17 / 4 : ℝ) • Finsupp.single L.toClass 1 := by
  obtain ⟨L, L', hL, hL', h⟩ := exists_isUnionUnknot_empty
  refine ⟨L, L', h, fun he => hL'.ne_empty
    ((ribbon_eq_empty_iff_of_eqvGen (Quot.eqvGen_exact he)).1 hL), ?_⟩
  rw [Canon.Skein.Kauffman.framingRelation]
  norm_num

/-- In `V_2 = ℂ[A^{±1}] / (A − 2)`, the class of `A` is the class of `2`. -/
theorem specialisation_laurent_T_eq :
    (Submodule.Quotient.mk (T 1) :
      Canon.Skein.specialisation ℂ[T;T⁻¹] (Units.mk0 (2 : ℂ) two_ne_zero)) =
      Submodule.Quotient.mk (C (2 : ℂ)) := by
  rw [Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨1, by simp⟩

/-- `ℂ[A^{±1}] / (A − 2) ≠ 0` (it is `ℂ`). -/
theorem nontrivial_specialisation_laurent :
    Nontrivial (Canon.Skein.specialisation ℂ[T;T⁻¹] (Units.mk0 (2 : ℂ) two_ne_zero)) := by
  refine nontrivial_of_ne (Submodule.Quotient.mk 1) 0 ?_
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h1
  have key : ∀ x ∈ Submodule.span ℂ[T;T⁻¹] (range fun v : ℂ[T;T⁻¹] =>
      (T 1 - C ((Units.mk0 (2 : ℂ) two_ne_zero : ℂˣ) : ℂ)) • v),
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 (2 : ℂ) two_ne_zero) x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      simp [smul_eq_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [smul_eq_mul, hx]
  simpa using key 1 h1

/-- The binder type of `ζ` is left to elaboration (in the module it is
`ℂˣ`, Lê's `ξ ∈ ℂ×`): evaluation at the unit `ζ` kills `A − ζ`. With `ζ : ℂ` the statement fails
at `ζ = 0`, where `A` is a unit, so `(A) = ℂ[A^{±1}]`. Separating object: `ζ = 0`, which the module's type excludes. -/
theorem nontrivial_specialisation_laurent_forall :
    ∀ ζ, Nontrivial (Canon.Skein.specialisation ℂ[T;T⁻¹] ζ) := by
  intro ζ
  refine nontrivial_of_ne (Submodule.Quotient.mk 1) 0 ?_
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h1
  have key : ∀ x ∈ Submodule.span ℂ[T;T⁻¹] (range fun v : ℂ[T;T⁻¹] =>
      (T 1 - C (ζ : ℂ)) • v), LaurentPolynomial.eval₂ (RingHom.id ℂ) ζ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      simp [smul_eq_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [smul_eq_mul, hx]
  simpa using key 1 h1

/-- Agreement (R9, token `Module.Basis.ofEquivFun`): the basis that `StandardBall.orientation`
builds with Mathlib's `Module.Basis.ofEquivFun` (from the coordinate equivalence
`ℝ × ℝ × ℝ ≃ₗ (Fin 3 → ℝ)`, `(x, y, z) ↦ ![x, y, z]`) has vectors `(1,0,0)`, `(0,1,0)`,
`(0,0,1)` (Mathlib's `Module.Basis.ofEquivFun e i = e.symm (Pi.single i 1)`, read through the
equivalence), and its orientation is `StandardBall.orientation`: the module uses the Mathlib
constructor unchanged (SAME). -/
theorem standardBall_orientation_ofEquivFun :
    ⇑(Module.Basis.ofEquivFun (((LinearEquiv.refl ℝ ℝ).prodCongr
        (LinearEquiv.finTwoArrow ℝ ℝ).symm).trans (Fin.consLinearEquiv ℝ fun _ : Fin 3 => ℝ))) =
      ![((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0, 1, 0), (0, 0, 1)] ∧
    (Module.Basis.ofEquivFun ((LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
        (LinearEquiv.symm (LinearEquiv.finTwoArrow ℝ ℝ))).trans
          (Fin.consLinearEquiv ℝ fun _ : Fin 3 => ℝ))).orientation =
      Canon.Skein.StandardBall.orientation := by
  refine ⟨?_, rfl⟩
  funext i
  fin_cases i <;> simp [Module.Basis.ofEquivFun, LinearEquiv.finTwoArrow, Fin.consEquiv, Fin.tail]

end Canon.Skein.TameBallsSanity

end

#print axioms Canon.Skein.TameBallsSanity.isEmbedding_incl
#print axioms Canon.Skein.TameBallsSanity.incl2
#print axioms Canon.Skein.TameBallsSanity.isEmbedding_incl2
#print axioms Canon.Skein.TameBallsSanity.incl_eq_incl2_comp
#print axioms Canon.Skein.TameBallsSanity.isEmbedding_halfBall
#print axioms Canon.Skein.TameBallsSanity.nontrivial_standardBall
#print axioms Canon.Skein.TameBallsSanity.ballCenter_coords
#print axioms Canon.Skein.TameBallsSanity.halfBall_corner
#print axioms Canon.Skein.TameBallsSanity.reflectBall_half
#print axioms Canon.Skein.TameBallsSanity.reflectBall_yz
#print axioms Canon.Skein.TameBallsSanity.reflectBall_ne_id
#print axioms Canon.Skein.TameBallsSanity.mem_crossingRibbon_over
#print axioms Canon.Skein.TameBallsSanity.notMem_crossingRibbon_mirror
#print axioms Canon.Skein.TameBallsSanity.mem_aSmoothingRibbon_cap
#print axioms Canon.Skein.TameBallsSanity.notMem_aSmoothingRibbon_notch
#print axioms Canon.Skein.TameBallsSanity.notMem_aSmoothingRibbon_band
#print axioms Canon.Skein.TameBallsSanity.mem_bSmoothingRibbon_band
#print axioms Canon.Skein.TameBallsSanity.notMem_bSmoothingRibbon_cap
#print axioms Canon.Skein.TameBallsSanity.notMem_aSmoothingRibbon_offPage
#print axioms Canon.Skein.TameBallsSanity.notMem_bSmoothingRibbon_offPage
#print axioms Canon.Skein.TameBallsSanity.grow_mem
#print axioms Canon.Skein.TameBallsSanity.grow
#print axioms Canon.Skein.TameBallsSanity.isEmbedding_grow
#print axioms Canon.Skein.TameBallsSanity.isClosed_lobeA
#print axioms Canon.Skein.TameBallsSanity.isClosed_lobeB
#print axioms Canon.Skein.TameBallsSanity.lobe_inter
#print axioms Canon.Skein.TameBallsSanity.eq_of_projIcc_eq
#print axioms Canon.Skein.TameBallsSanity.one_lt_rank_real3
#print axioms Canon.Skein.TameBallsSanity.isPreconnected_compl_interior
#print axioms Canon.Skein.TameBallsSanity.isPreconnected_compl_boundary
#print axioms Canon.Skein.TameBallsSanity.isPreconnected_compl_point
#print axioms Canon.Skein.TameBallsSanity.abs_half_lt_one
#print axioms Canon.Skein.TameBallsSanity.standardBall_orientation_eq
#print axioms Canon.Skein.TameBallsSanity.toClass_eq_of_isotopic
#print axioms Canon.Skein.TameBallsSanity.toClass_surjective
#print axioms Canon.Skein.TameBallsSanity.preimage_linkL
#print axioms Canon.Skein.TameBallsSanity.preimage_linkZero
#print axioms Canon.Skein.TameBallsSanity.preimage_linkInf
#print axioms Canon.Skein.TameBallsSanity.diff_linkL
#print axioms Canon.Skein.TameBallsSanity.diff_linkZero
#print axioms Canon.Skein.TameBallsSanity.diff_linkInf
#print axioms Canon.Skein.TameBallsSanity.toClass_linkZero_ne
#print axioms Canon.Skein.TameBallsSanity.framingRelation_augmentation
#print axioms Canon.Skein.TameBallsSanity.ribbon_eq_empty_iff_of_eqvGen
#print axioms Canon.Skein.TameBallsSanity.exists_isUnionUnknot_empty
#print axioms Canon.Skein.TameBallsSanity.exists_framingRelation_eq
#print axioms Canon.Skein.TameBallsSanity.specialisation_laurent_T_eq
#print axioms Canon.Skein.TameBallsSanity.nontrivial_specialisation_laurent
#print axioms Canon.Skein.TameBallsSanity.nontrivial_specialisation_laurent_forall
#print axioms Canon.Skein.TameBallsSanity.standardBall_orientation_ofEquivFun
#print axioms Canon.Skein.TameBallsSanity.nre_one
#print axioms Canon.Skein.TameBallsSanity.nim_exp_pi_div_two
