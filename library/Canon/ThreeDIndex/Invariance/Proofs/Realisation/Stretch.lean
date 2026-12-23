/-
Stretching truncated tetrahedra up to a threshold.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Model
import Canon.TuraevViro.GluedTetrahedra

/-!
# The stretch of truncated tetrahedra

Each ray from a vertex is stretched between the truncation triangle and the middle of the simplex
so that the triangle goes to the threshold.  The stretch respects the gluings and is a bijection
from the truncated tetrahedron to the points above the threshold.

## Main results

* `SpineCalculus.Realisation.Model.IsThreshold.stretch_mem`
* `SpineCalculus.Realisation.Model.IsThreshold.exists_stretch_eq`
* `SpineCalculus.Realisation.Model.IsThreshold.stretch_glue`
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells TuraevViro

namespace SpineCalculus.Realisation.Model

variable {ι : Type*} {C : Sites ι} {G : Type*} [Group G] [MulAction G ι] {ρ : C.Action G}
  (D : Model C ρ) {ε : ℝ} {t : D.Tet} {a : Fin 4} {x : Fin 4 → ℝ}

/-- How far a point moves towards a vertex, as a share of its distance from it. -/
def stretchWeight (ε : ℝ) (t : D.Tet) (a : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  (1 / 3 - D.cornerValue ε t a x) * max 0 (6 * (1 / 2 - (1 - x a))) / (1 - x a)

/-- The stretch of a truncated tetrahedron. -/
def stretch (ε : ℝ) (t : D.Tet) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  x + ∑ a, D.stretchWeight ε t a x • (Pi.single a 1 - x)

variable {D}

/-- The threshold distance depends on the ray only. -/
theorem cornerValue_ray (ha : x a < 1) {s : ℝ} (hs : 0 < s) :
    D.cornerValue ε t a (Pi.single a 1 + s • (x - Pi.single a 1)) = D.cornerValue ε t a x := by
  simp only [cornerValue, cornerPoint_ray ha hs]

/-- Far from a vertex nothing moves towards it. -/
theorem stretchWeight_eq_zero (h : x a ≤ 1 / 2) : D.stretchWeight ε t a x = 0 := by
  rw [stretchWeight, max_eq_left (by linarith), mul_zero, zero_div]

/-- In the middle the stretch is the identity. -/
theorem stretch_eq_self (h : ∀ a, x a ≤ 1 / 2) : D.stretch ε t x = x := by
  simp [stretch, fun a => stretchWeight_eq_zero (D := D) (ε := ε) (t := t) (h a)]

/-- The distance from the vertex after the stretch. -/
def stretchedDist (L μ : ℝ) : ℝ :=
  μ - (1 / 3 - L) * (6 * (1 / 2 - μ))

/-- Near a vertex the stretch goes along the ray from it. -/
theorem stretch_eq (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : 1 / 2 ≤ x a) (ha : x a < 1) :
    D.stretch ε t x = Pi.single a 1 +
      (stretchedDist (D.cornerValue ε t a x) (1 - x a) / (1 - x a)) • (x - Pi.single a 1) := by
  have hother : ∀ b, b ≠ a → x b ≤ 1 / 2 := fun b hb => by
    have := Finset.add_le_sum (fun i _ => hx.1 i) (Finset.mem_univ b) (Finset.mem_univ a) hb
    rw [hx.2] at this
    linarith
  have hμ : 1 - x a ≠ 0 := by linarith
  rw [stretch, Finset.sum_eq_single a (fun b _ hb => by
    rw [stretchWeight_eq_zero (hother b hb), zero_smul]) fun h => absurd (Finset.mem_univ a) h,
    stretchWeight, max_eq_right (show 0 ≤ 6 * (1 / 2 - (1 - x a)) by linarith)]
  funext b
  simp only [stretchedDist, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

namespace IsThreshold

variable (h : D.IsThreshold ε)

include h

/-- The stretched point lies in the simplex above the threshold. -/
theorem stretch_mem (hx : x ∈ stdSimplex ℝ (Fin 4)) (ht : ∀ a, x a ≤ 2 / 3) :
    D.stretch ε t x ∈ stdSimplex ℝ (Fin 4) ∧ (∀ a, D.stretch ε t x a < 1) ∧
      ∀ a, D.cornerValue ε t a (D.stretch ε t x) ≤ 1 - D.stretch ε t x a ∧
        (x a < 2 / 3 → D.cornerValue ε t a (D.stretch ε t x) < 1 - D.stretch ε t x a) := by
  by_cases hc : ∀ a, x a ≤ 1 / 2
  · rw [stretch_eq_self hc]
    refine ⟨hx, fun a => by linarith [hc a], fun a => ?_⟩
    have := (h.cornerValue_mem t hx (show x a < 1 by linarith [hc a])).2
    have hθ := D.θ_le
    exact ⟨by linarith [hc a], fun _ => by linarith [hc a]⟩
  push Not at hc
  obtain ⟨a, ha⟩ := hc
  have ha1 : x a < 1 := by linarith [ht a]
  obtain ⟨hL0, hL1⟩ := h.cornerValue_mem t hx ha1
  set L := D.cornerValue ε t a x
  set μ := 1 - x a with hμ
  set μ' := stretchedDist L μ with hμ'
  have hμpos : 0 < μ := by linarith
  have h1 : L ≤ μ' ∧ μ' ≤ μ := by
    constructor <;> simp only [hμ', stretchedDist] <;> nlinarith [ht a, D.θ_le]
  have hs0 : 0 < μ' / μ := div_pos (hL0.trans_le h1.1) hμpos
  have hs1 : μ' / μ ≤ 1 := (div_le_one hμpos).2 h1.2
  rw [stretch_eq hx ha.le ha1]
  set z := Pi.single a (1 : ℝ) + (μ' / μ) • (x - Pi.single a 1) with hz
  have hza : z a = 1 - μ' := by
    simp only [hz, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul]
    rw [show x a - 1 = -μ by linarith, mul_neg, div_mul_cancel₀ _ hμpos.ne']
    ring
  have hzb : ∀ b, b ≠ a → z b = μ' / μ * x b := fun b hb => by simp [hz, hb]
  have hmem : z ∈ stdSimplex ℝ (Fin 4) := by
    have := (convex_stdSimplex ℝ (Fin 4)) hx (single_mem_stdSimplex ℝ a) hs0.le
      (show (0 : ℝ) ≤ 1 - μ' / μ by linarith) (add_sub_cancel _ _)
    convert this using 1
    rw [hz, smul_sub, sub_smul, one_smul]
    abel
  have hrest : ∀ b, b ≠ a → z b ≤ 1 / 2 := fun b hb => by
    have := Finset.add_le_sum (fun i _ => hx.1 i) (Finset.mem_univ b) (Finset.mem_univ a) hb
    rw [hx.2] at this
    rw [hzb b hb]
    nlinarith [hx.1 b]
  have hlt : ∀ b, z b < 1 := fun b => by
    rcases eq_or_ne b a with rfl | hb
    exacts [by linarith, by linarith [hrest b hb]]
  refine ⟨hmem, hlt, fun b => ?_⟩
  rcases eq_or_ne b a with rfl | hb
  · have hsame : D.cornerValue ε t b z = L := cornerValue_ray ha1 hs0
    rw [hsame, hza, sub_sub_cancel]
    refine ⟨h1.1, fun hb' => ?_⟩
    simp only [hμ', stretchedDist]
    nlinarith [D.θ_le]
  · have := (h.cornerValue_mem t hmem (hlt b)).2
    have hθ := D.θ_le
    exact ⟨by linarith [hrest b hb], fun _ => by linarith [hrest b hb]⟩

/-- **The stretch is injective.** -/
theorem stretch_injective {y : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (htx : ∀ a, x a ≤ 2 / 3) (hy : y ∈ stdSimplex ℝ (Fin 4)) (hty : ∀ a, y a ≤ 2 / 3)
    (he : D.stretch ε t x = D.stretch ε t y) : x = y := by
  have key : ∀ {x : Fin 4 → ℝ}, x ∈ stdSimplex ℝ (Fin 4) → (∀ a, x a ≤ 2 / 3) → ∀ a,
      1 / 2 < x a → 1 / 2 < D.stretch ε t x a := by
    intro x hx ht a ha
    have ha1 : x a < 1 := by linarith [ht a]
    rw [stretch_eq hx ha.le ha1]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul]
    rw [show x a - 1 = -(1 - x a) by ring, mul_neg, div_mul_cancel₀ _ (by linarith)]
    simp only [stretchedDist]
    nlinarith [(h.cornerValue_mem t hx ha1).2, D.θ_le]
  have key' : ∀ {x : Fin 4 → ℝ}, x ∈ stdSimplex ℝ (Fin 4) → (∀ a, x a ≤ 2 / 3) → ∀ a,
      1 / 2 < D.stretch ε t x a → 1 / 2 < x a := by
    intro x hx ht a ha
    by_contra! hle
    by_cases hc : ∀ b, x b ≤ 1 / 2
    · rw [stretch_eq_self hc] at ha
      linarith
    · push Not at hc
      obtain ⟨b, hb⟩ := hc
      have h1 := key hx ht b hb
      have hba : b ≠ a := fun e => by subst e; linarith
      obtain ⟨hm, -, -⟩ := stretch_mem h (t := t) hx ht
      have := Finset.add_le_sum (fun i _ => hm.1 i) (Finset.mem_univ b) (Finset.mem_univ a) hba
      rw [hm.2] at this
      linarith
  by_cases hc : ∀ a, x a ≤ 1 / 2
  · rw [stretch_eq_self hc] at he
    have hc' : ∀ a, y a ≤ 1 / 2 := fun a => not_lt.1 fun ha => by
      have := key hy hty a ha
      rw [← he] at this
      linarith [hc a]
    rwa [stretch_eq_self hc'] at he
  push Not at hc
  obtain ⟨a, ha⟩ := hc
  have hya : 1 / 2 < y a := key' hy hty a (he ▸ key hx htx a ha)
  have hx1 : x a < 1 := by linarith [htx a]
  have hy1 : y a < 1 := by linarith [hty a]
  rw [stretch_eq hx ha.le hx1, stretch_eq hy hya.le hy1] at he
  set Lx := D.cornerValue ε t a x
  set Ly := D.cornerValue ε t a y
  set sx := stretchedDist Lx (1 - x a) / (1 - x a) with hsx
  set sy := stretchedDist Ly (1 - y a) / (1 - y a) with hsy
  have hpos : ∀ {x : Fin 4 → ℝ} {L : ℝ}, 0 < L → L < D.θ → x a ≤ 2 / 3 → 1 / 2 < x a →
      0 < stretchedDist L (1 - x a) / (1 - x a) := fun {x L} h0 h1 ht hh =>
    div_pos (by simp only [stretchedDist]; nlinarith [D.θ_le]) (by linarith)
  have hx0 : 0 < sx := hpos (h.cornerValue_mem t hx hx1).1 (h.cornerValue_mem t hx hx1).2 (htx a) ha
  have hy0 : 0 < sy :=
    hpos (h.cornerValue_mem t hy hy1).1 (h.cornerValue_mem t hy hy1).2 (hty a) hya
  have hv : sx • (x - Pi.single a 1) = sy • (y - Pi.single a 1) := add_left_cancel he
  have hLe : Lx = Ly := by
    have hcp : D.cornerPoint a x = D.cornerPoint a y := by
      rw [← cornerPoint_ray (D := D) hx1 hx0, ← cornerPoint_ray (D := D) hy1 hy0, hv]
    simp only [Lx, Ly, cornerValue, hcp]
  have hd : stretchedDist Lx (1 - x a) = stretchedDist Lx (1 - y a) := by
    have hva := congrFun hv a
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul] at hva
    rw [show x a - 1 = -(1 - x a) by ring, show y a - 1 = -(1 - y a) by ring, mul_neg, mul_neg,
      neg_inj, hsx, hsy, ← hLe, div_mul_cancel₀ _ (by linarith),
      div_mul_cancel₀ _ (by linarith)] at hva
    exact hva
  have hxy : x a = y a := by
    simp only [stretchedDist] at hd
    have h0 : (1 + 6 * (1 / 3 - Lx)) * (x a - y a) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith [(h.cornerValue_mem t hx hx1).2, D.θ_le]
    · linarith
  have hs : sx = sy := by rw [hsx, hsy, ← hLe, hxy]
  rw [hs] at hv
  exact sub_left_injective (smul_right_injective _ hy0.ne' hv)

/-- **Every point above the threshold is a stretched point.** -/
theorem exists_stretch_eq {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) (hz1 : ∀ a, z a < 1)
    (hL : ∀ a, D.cornerValue ε t a z ≤ 1 - z a) :
    ∃ x ∈ stdSimplex ℝ (Fin 4), (∀ a, x a ≤ 2 / 3) ∧ D.stretch ε t x = z := by
  by_cases hc : ∀ a, z a ≤ 1 / 2
  · exact ⟨z, hz, fun a => by linarith [hc a], stretch_eq_self hc⟩
  push Not at hc
  obtain ⟨a, ha⟩ := hc
  obtain ⟨hL0, hL1⟩ := h.cornerValue_mem t hz (hz1 a)
  set L := D.cornerValue ε t a z with hLdef
  set μz := 1 - z a with hμz
  set K := 6 * (1 / 3 - L) with hK
  set μ := (μz + K / 2) / (1 + K) with hμ
  have hK0 : 0 ≤ K := by
    have := D.θ_le
    linarith
  have hμK : μ * (1 + K) = μz + K / 2 := div_mul_cancel₀ _ (by linarith)
  have h1 : 1 / 3 ≤ μ ∧ μ < 1 / 2 := by
    constructor <;> [rw [hμ, le_div_iff₀ (by linarith)]; rw [hμ, div_lt_iff₀ (by linarith)]] <;>
      linarith [hL a]
  have hμzpos : 0 < μz := by linarith [hz1 a]
  have hge : μz ≤ μ := by nlinarith
  set x := Pi.single a (1 : ℝ) + (μ / μz) • (z - Pi.single a 1) with hx
  have hxa : x a = 1 - μ := by
    simp only [hx, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul]
    rw [show z a - 1 = -μz by linarith, mul_neg, div_mul_cancel₀ _ hμzpos.ne']
    ring
  have hs : 0 < μ / μz := div_pos (by linarith) hμzpos
  have hxb : ∀ b, b ≠ a → x b = μ / μz * z b := fun b hb => by simp [hx, hb]
  have hmem : x ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun b => ?_, ?_⟩
    · rcases eq_or_ne b a with rfl | hb
      exacts [by linarith, by rw [hxb b hb]; exact mul_nonneg hs.le (hz.1 b)]
    · simp only [hx, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hz.2]
      simp
  have hle : ∀ b, x b ≤ 2 / 3 := fun b => by
    rcases eq_or_ne b a with rfl | hb
    · linarith
    · have := Finset.add_le_sum (fun i _ => hmem.1 i) (Finset.mem_univ b) (Finset.mem_univ a) hb
      rw [hmem.2] at this
      linarith
  refine ⟨x, hmem, hle, ?_⟩
  rw [stretch_eq (a := a) hmem (by linarith) (by linarith),
    show D.cornerValue ε t a x = L from cornerValue_ray (hz1 a) hs,
    hxa, sub_sub_cancel, show stretchedDist L μ = μz by
      simp only [stretchedDist]; rw [hK] at hμK; linarith]
  rw [hx, add_sub_cancel_left, smul_smul,
    show μz / μ * (μ / μz) = 1 by field_simp [hμzpos.ne', show μ ≠ 0 by linarith], one_smul,
    add_sub_cancel]

/-- The stretch is continuous on the truncated tetrahedron. -/
theorem continuousOn_stretch :
    ContinuousOn (D.stretch ε t) (truncatedTetrahedron fun _ => True) := by
  have hsub : ∀ x ∈ truncatedTetrahedron (fun _ : Fin 4 => True), ∀ a, x a < 1 :=
    fun x hx a => lt_of_le_of_lt (hx.2 a trivial) (by norm_num)
  suffices hw : ∀ a, ContinuousOn (D.stretchWeight ε t a) (truncatedTetrahedron fun _ => True) from
    continuousOn_id.add (continuousOn_finsetSum _ fun a _ =>
      ((hw a).smul (continuousOn_const.sub continuousOn_id) : ContinuousOn
        (fun x : Fin 4 → ℝ => D.stretchWeight ε t a x • (Pi.single a 1 - x)) _))
  intro a
  have hμ : ∀ x ∈ truncatedTetrahedron (fun _ : Fin 4 => True), (1 : ℝ) - x a ≠ 0 :=
    fun x hx => by linarith [hsub x hx a]
  have hμc : ContinuousOn (fun x : Fin 4 → ℝ => 1 - x a)
      (truncatedTetrahedron fun _ => True) :=
    continuousOn_const.sub (continuous_apply a).continuousOn
  have hp : ContinuousOn (D.cornerPoint a) (truncatedTetrahedron fun _ => True) :=
    continuousOn_const.add ((continuousOn_const.div hμc hμ).smul
      (continuousOn_id.sub continuousOn_const))
  have hm : ContinuousOn (fun x => D.map t (D.cornerPoint a x))
      (truncatedTetrahedron fun _ => True) :=
    (D.continuousOn_map t).comp hp fun x hx => (cornerPoint_mem hx.1 (hsub x hx a)).1
  have hA := (continuous_polar (C.site (D.vertex t a))).comp_continuousOn hm
  have hN := continuous_quad.comp_continuousOn hm
  have hden : ∀ x ∈ truncatedTetrahedron (fun _ : Fin 4 => True),
      C.value (D.vertex t a) (D.map t (D.cornerPoint a x)) ^ 2 -
        ε ^ 2 * quad (D.map t (D.cornerPoint a x)) +
          ε ^ 2 * C.value (D.vertex t a) (D.map t (D.cornerPoint a x)) ≠ 0 := fun x hx hc => by
    have := (h.cornerValue_mem t hx.1 (hsub x hx a)).1
    simp only [cornerValue, hc, div_zero, mul_zero] at this
    exact lt_irrefl _ this
  have hcv : ContinuousOn (D.cornerValue ε t a) (truncatedTetrahedron fun _ => True) :=
    continuousOn_const.mul ((continuousOn_const.mul hA).div
      (((hA.pow 2).sub (continuousOn_const.mul hN)).add (continuousOn_const.mul hA)) hden)
  exact ((continuousOn_const.sub hcv).mul (continuous_const.max
    (continuous_const.mul (continuous_const.sub
      (continuous_const.sub (continuous_apply a))))).continuousOn).div hμc hμ

omit h in
/-- **The stretch commutes with the gluings.** -/
theorem stretch_glue (f : D.Face) (hx : x ∈ stdSimplex ℝ (Fin 4)) (h1 : ∀ a, x a < 1)
    (h0 : x (D.side (f, false)).2 = 0) :
    D.stretch ε (D.side (f, true)).1 (x ∘ (D.perm f).symm) =
      D.stretch ε (D.side (f, false)).1 x ∘ (D.perm f).symm := by
  set π := D.perm f
  have hsingle : ∀ a, (Pi.single (π a) (1 : ℝ) : Fin 4 → ℝ) = Pi.single a 1 ∘ π.symm := fun a => by
    funext b
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  have hw : ∀ a, D.stretchWeight ε (D.side (f, true)).1 (π a) (x ∘ π.symm) =
      D.stretchWeight ε (D.side (f, false)).1 a x := fun a => by
    rcases eq_or_ne a (D.side (f, false)).2 with rfl | ha
    · rw [stretchWeight_eq_zero (by simp [h0]), stretchWeight_eq_zero (by simp [h0])]
    have hxa : (x ∘ π.symm) (π a) = x a := by simp
    have hcp : D.cornerPoint (π a) (x ∘ π.symm) = D.cornerPoint a x ∘ π.symm := by
      rw [cornerPoint, cornerPoint, hxa, hsingle]
      rfl
    have hcv : D.cornerValue ε (D.side (f, true)).1 (π a) (x ∘ π.symm) =
        D.cornerValue ε (D.side (f, false)).1 a x := by
      have hp0 : D.cornerPoint a x (D.side (f, false)).2 = 0 := by
        simp [cornerPoint, h0, Ne.symm ha]
      have hg := D.map_glue f _ (cornerPoint_mem hx (h1 a)).1 hp0
      simp only [cornerValue, hcp]
      rw [← hg, ρ.quad_rep, ← D.vertex_glue f a ha, ρ.value_rep]
    rw [stretchWeight, stretchWeight, hxa, hcv]
  funext b
  simp only [stretch, Pi.add_apply, Finset.sum_apply, Function.comp_apply]
  rw [← Equiv.sum_comp π]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => ?_)
  rw [hw, hsingle]
  rfl

end IsThreshold

end SpineCalculus.Realisation.Model

end
