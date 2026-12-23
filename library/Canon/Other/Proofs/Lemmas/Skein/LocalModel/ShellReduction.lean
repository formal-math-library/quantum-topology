import Canon.Other.Proofs.Lemmas.Analysis.RegularLevelCount
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.Negligible
import Canon.Other.Proofs.Lemmas.Skein.Encircling.ColourStack
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Expansion
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.ShellWindows
import Canon.Other.Proofs.Lemmas.Skein.ZeroParity

/-!
# Links reduced to links that miss a sphere of a shell

In a three-manifold with a shell chart let a linear map of the skein module at `orderOf (A ^ 4) = r`
kill every threading of the colour `r - 1`. Then it carries every link into each submodule that
contains the values of the links missing one of the spheres of the shell. A link crosses some
sphere transversally in finitely many points. Where these are fewer than `r - 1`, a loop round them
is a trivial circle and also its eigenvalue times the strands up to links with fewer crossings;
otherwise the colour threaded round `r - 1` of them gives the same.

## Main results

* `Canon.Skein.Shell.IsShellChart.map_mk_mem`
-/

noncomputable section

open Set Function Module Bundle Polynomial
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Shell

open LineKink (Space framed)
open Level (Plane join across)
open Encircling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {Lev : M → ℝ}
  {L : FramedLink (𝓡 3) M} {s : ℝ}

/-- Every crossing of the level is transverse. -/
def IsRegularLevel (Lev : M → ℝ) (L : FramedLink (𝓡 3) M) (s : ℝ) : Prop :=
  ∀ i t, Lev (L.curve i t) = s → deriv (fun u => Lev (L.curve i u)) t ≠ 0

lemma curve_periodic (L : FramedLink (𝓡 3) M) (i : Fin L.numComponents) :
    Periodic (L.curve i) 1 := fun t =>
  congrArg TotalSpace.proj (L.isFramedLinkBand.periodic i t)

lemma mem_image_iff {y : M} : y ∈ L.image ↔ ∃ i, ∃ t ∈ Ico (0 : ℝ) 1, L.curve i t = y := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    refine ⟨i, Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩
    have h := (curve_periodic L i).int_mul (-⌊t⌋) t
    rw [mul_one, Int.cast_neg, ← sub_eq_add_neg] at h
    exact h
  · rintro ⟨i, t, -, rfl⟩
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨i, mem_range_self t⟩)

/-- A link crosses a regular level an even number of times. -/
lemma IsRegularLevel.even_encard (h : IsRegularLevel Lev L s)
    (hLev : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Lev) {n : ℕ} (hn : (L.image ∩ Lev ⁻¹' {s}).encard = n) :
    Even n := by
  set Z : Fin L.numComponents → Set ℝ := fun i =>
    {t | t ∈ Ico (0 : ℝ) 1 ∧ Lev (L.curve i t) - s = 0}
  have hmem : ∀ a : Σ i, Z i, L.curve a.1 a.2 ∈ L.image ∩ Lev ⁻¹' {s} := fun ⟨i, t, ht⟩ =>
    ⟨mem_image_iff.2 ⟨i, t, ht.1, rfl⟩, sub_eq_zero.1 ht.2⟩
  have hbij : Bijective fun a : Σ i, Z i => (⟨_, hmem a⟩ : ↥(L.image ∩ Lev ⁻¹' {s})) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, t, ht⟩ ⟨j, u, hu⟩ e
      obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective i j t u (congrArg Subtype.val e)
      have h1 := ht.1.1; have h2 := ht.1.2; have h3 := hu.1.1; have h4 := hu.1.2
      obtain rfl : k = 0 := by
        have hk1 : (k : ℝ) < 1 := by linarith
        have hk2 : (-1 : ℝ) < k := by linarith
        have : k < 1 := by exact_mod_cast hk1
        have : -1 < k := by exact_mod_cast hk2
        omega
      obtain rfl : u = t := by simpa using hk
      rfl
    · rintro ⟨y, hy, hys⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_image_iff.1 hy
      exact ⟨⟨i, t, ht, sub_eq_zero.2 hys⟩, rfl⟩
  have : Finite ↥(L.image ∩ Lev ⁻¹' {s}) := (finite_of_encard_eq_coe hn).to_subtype
  have : Finite (Σ i, Z i) := Finite.of_injective _ hbij.injective
  have : ∀ i, Finite (Z i) := fun i => Finite.of_injective (Sigma.mk (β := fun i => Z i) i)
    sigma_mk_injective
  have hc : n = ∑ i, (Z i).ncard := by
    have h' : (L.image ∩ Lev ⁻¹' {s}).ncard = n := by simp [ncard_def, hn]
    rw [← h', ← Nat.card_coe_set_eq, ← Nat.card_eq_of_bijective _ hbij, Nat.card_sigma]
    exact Finset.sum_congr rfl fun i _ => Nat.card_coe_set_eq _
  rw [hc]
  refine Finset.even_sum _ fun i _ => ?_
  have hf : ContDiff ℝ ∞ fun u => Lev (L.curve i u) :=
    (hLev.comp (L.contMDiff_curve i)).contDiff
  exact even_ncard_zeros_periodic ((hf.differentiable (by simp)).sub_const s)
    (fun t => by simp [curve_periodic L i t]) fun t ht => by
      rw [deriv_sub_const]
      exact h i t (sub_eq_zero.1 ht)

section Values

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ}

/-- Round an even number of strands, positive and below `r - 1`, one loop is not a trivial
circle. -/
lemma loopEigen_ne_circle (hA : orderOf (A ^ 4) = r) {n : ℕ} (hn : Even n) (h0 : 0 < n)
    (hlt : n + 1 < r) : loopEigen A n ≠ -((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2) := by
  obtain ⟨k, rfl⟩ := hn
  intro e
  set a := (A : K) with ha
  have ha0 : a ≠ 0 := A.ne_zero
  rw [loopEigen, Units.val_inv_eq_inv_val, ← ha, show 2 * (k + k) + 2 = 4 * k + 2 by omega] at e
  have hX : a ^ (4 * k) ≠ 0 := pow_ne_zero _ ha0
  have hp : a ^ (4 * (k + 1)) = a ^ (4 * k) * a ^ 4 := by rw [← pow_add, mul_add, mul_one]
  have h : (a ^ (4 * k) - 1) * (a ^ (4 * (k + 1)) - 1) = 0 := by
    simp only [inv_pow, pow_add] at e
    rw [hp]
    set X := a ^ (4 * k)
    field_simp at e
    linear_combination -e
  have hne : ∀ j, 0 < j → j < r → a ^ (4 * j) - 1 ≠ 0 := fun j hj hjr e' => by
    refine pow_ne_one_of_lt_orderOf hj.ne' (hA.symm ▸ hjr) (Units.ext ?_)
    rw [← pow_mul, Units.val_pow_eq_pow_val, Units.val_one]
    exact sub_eq_zero.1 e'
  exact (mul_eq_zero.1 h).elim (hne k (by omega) (by omega)) (hne (k + 1) (by omega) (by omega))

end Values

variable [T2Space M] {K : Type*} [Field K] {A : Kˣ} {V : Type*} [AddCommGroup V] [Module K V]
  {q : SkeinModule o K A →ₗ[K] V} {W : Submodule K V} {T : Space → M} {ε δ l : ℝ}
  {C : Set (TangentBundle (𝓡 3) M)} {B : Finset Plane} {m : ℕ} {x : Fin m → ℝ}

/-- The values of links that cross some sphere fewer than `N` times are in the submodule. -/
def ReducedBelow (q : SkeinModule o K A →ₗ[K] V) (W : Submodule K V) (Lev : M → ℝ) (N : ℕ) :
    Prop :=
  ∀ k < N, ∀ (L : FramedLink (𝓡 3) M) (s : ℝ), s ∈ Ioo (1 / 2 : ℝ) 2 → IsRegularLevel Lev L s →
    (L.image ∩ Lev ⁻¹' {s}).encard = k → q (SkeinModule.mk o K A L) ∈ W

/-- In the middle of the box of a link that holds a row there is only `B` besides the row. -/
structure HoldsRest (T : Space → M) (Lev : M → ℝ) (s ε δ l : ℝ)
    (C : Set (TangentBundle (𝓡 3) M)) (B : Finset Plane) : Prop where
  outside : ∀ b ∈ B, (∀ j, |b j| < 1) ∧ l ≤ |b 1|
  only : ∀ z ∈ C, |Lev z.proj - s| < ε * δ → ∃ b ∈ B, ∃ u : ℝ, |u| < 1 ∧ z.proj = T (join u b)
  mem : ∀ b ∈ B, ∀ u : ℝ, |u| < δ → T (join u b) ∈ TotalSpace.proj '' C

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] in
/-- The level of a point of the box of a window. -/
lemma level_boxScale (haff : ∀ p ∈ modelBox, Lev (T p) = s + ε * p 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hl : 0 < l) (hl1 : l ≤ 1) {p : Space} (hp : p ∈ modelBox) :
    Lev ((T ∘ boxScale δ l) p) = s + ε * δ * p 1 := by
  show Lev (T (boxScale δ l p)) = _
  rw [haff _ (boxScale_mem_modelBox hδ hδ1 hl hl1 hp)]
  simp [mul_assoc]

variable (hT : IsPositiveEmbedding o T) (haff : ∀ p ∈ modelBox, Lev (T p) = s + ε * p 0)
  (hLev : Continuous Lev) (hlo : 1 / 2 < s - ε) (hhi : s + ε < 2) (hε : 0 < ε)
  (hl : 0 < l) (hl1 : l ≤ 1)

include hT haff hLev hlo hhi hε hl hl1

/-- One loop round a row is its eigenvalue times the row, up to links crossing fewer times. -/
theorem loop_sub_smul_mem (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 0 < m)
    (hIH : ReducedBelow q W Lev (m + B.card)) (hx : StrictMono x) (hxs : ∀ i, |x i| < 1 / 16)
    (hC : HoldsRest T Lev s ε δ l C B) {Lr L₀ : FramedLink (𝓡 3) M}
    (hr : HoldsInBox (T ∘ boxScale δ l) C (loopedRow x {0}) Lr)
    (h₀ : HoldsInBox (T ∘ boxScale δ l) C (loopedRow x ∅) L₀) :
    q (SkeinModule.mk o K A Lr) - loopEigen A m • q (SkeinModule.mk o K A L₀) ∈ W := by
  have hφ : IsPositiveEmbedding o (T ∘ boxScale δ l) :=
    (isPositiveEmbedding_boxScale hδ hl).comp hT.2.1 hT.1.injective hT.isOrientationPreserving
  match m, hm, x, hIH, hx, hxs, hr, h₀ with
  | 1, _, x, _, _, hxs, hr, h₀ =>
    rw [oneStrandValue x (hxs 0) _ hφ C Lr L₀ hr h₀, map_smul, sub_self]
    exact W.zero_mem
  | k + 2, _, x, hIH, hx, hxs, hr, h₀ =>
    obtain ⟨ι, hι, coef, N, hN⟩ := exists_expands (o := o) (A := A) x hx hxs
    obtain ⟨L', hL', e⟩ := hN _ hφ C Lr L₀ hr h₀
    rw [← map_smul, ← map_sub, e, map_sum]
    refine W.sum_mem fun i _ => ?_
    rw [map_smul]
    refine W.smul_mem _ ?_
    set pos : Fin k → Plane := fun j => !₂[0, l * (N i).middle j]
    have hjoin : ∀ {p : Space} {j}, p 0 = (N i).middle j → p 2 = 0 →
        boxScale δ l p = join (δ * p 1) (pos j) := fun h0 h2 => by
      ext a
      fin_cases a <;> simp [join, pos, h0, h2]
    have hposlt : ∀ j, |pos j 1| < l := fun j => by
      have := (N i).abs_middle_lt j
      show |l * (N i).middle j| < l
      rw [abs_mul, abs_of_pos hl]
      nlinarith
    have hlw := (N i).abs_level_lt
    have hw := (N i).width_pos
    have hlev : |(N i).level| < 1 := by linarith
    have hdl : |δ * (N i).level| < δ := by
      rw [abs_mul, abs_of_pos hδ]
      nlinarith
    have hB : ∀ b ∈ Finset.univ.image pos ∪ B, ∀ j, |b j| < 1 := fun b hb j => by
      rcases Finset.mem_union.1 hb with hb | hb
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
        fin_cases j
        · simp [pos]
        · exact (hposlt a).trans_le hl1
      · exact (hC.outside b hb).1 j
    have honly : ∀ y ∈ (L' i).image,
        |Lev y - (s + ε * (δ * (N i).level))| < ε * δ * (N i).width →
        ∃ b ∈ Finset.univ.image pos ∪ B, ∃ u : ℝ, |u| < 1 ∧ y = T (join u b) := fun y hy hy' => by
      obtain ⟨z, hz, rfl⟩ := hy
      rcases (hL' i).2.subset hz with hzC | ⟨p, ⟨⟨hp, h2, -⟩, hb⟩, rfl⟩
      · obtain ⟨b, hb, u, hu, e⟩ := hC.only z hzC (by
          have := abs_add_le (Lev z.proj - (s + ε * (δ * (N i).level))) (ε * δ * (N i).level)
          rw [show Lev z.proj - (s + ε * (δ * (N i).level)) + ε * δ * (N i).level =
            Lev z.proj - s by ring, abs_mul (ε * δ), abs_of_pos (mul_pos hε hδ)] at this
          nlinarith [mul_pos hε hδ])
        exact ⟨b, Finset.mem_union_right _ hb, u, hu, e⟩
      · change |Lev ((T ∘ boxScale δ l) p.1) - _| < _ at hy'
        rw [level_boxScale haff hδ hδ1 hl hl1 hb, show s + ε * δ * p.1 1 -
            (s + ε * (δ * (N i).level)) = ε * δ * (p.1 1 - (N i).level) by ring, abs_mul,
          abs_of_pos (mul_pos hε hδ), mul_lt_mul_iff_right₀ (mul_pos hε hδ)] at hy'
        obtain ⟨hy1, hy2⟩ := abs_lt.1 hy'
        rcases hp with (hp | ⟨-, j, hj⟩) | hp
        · obtain ⟨-, h⟩ := (N i).isPlanarTangle_lower.level_mem hp
          exact absurd h (not_le.2 (by simp only; linarith))
        · refine ⟨pos j, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
            δ * p.1 1, ?_, ?_⟩
          · rw [abs_mul, abs_of_pos hδ]
            nlinarith [hb 1, abs_nonneg (p.1 1)]
          · show T (boxScale δ l p.1) = _
            rw [hjoin hj h2]
        · obtain ⟨h, -⟩ := (N i).isPlanarTangle_upper.level_mem hp
          exact absurd h (not_le.2 (by simp only; linarith))
    have hmid : ∀ b ∈ Finset.univ.image pos ∪ B,
        T (join (δ * (N i).level) b) ∈ (L' i).image := fun b hb => by
      rcases Finset.mem_union.1 hb with hb | hb
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
        have hbox : (!₂[(N i).middle j, (N i).level, 0] : Space) ∈ modelBox := fun a => by
          have := (N i).abs_middle_lt j
          fin_cases a <;> simp <;> linarith
        have hq : ((!₂[(N i).middle j, (N i).level, 0] : Space), vertical) ∈
            (N i).framedPoints := by
          refine ⟨.inl (.inr ⟨?_, j, ?_⟩), ?_, rfl⟩ <;> simp [hw.le]
        refine ⟨_, (hL' i).framed_mem hq hbox, ?_⟩
        show T (boxScale δ l _) = _
        rw [hjoin (j := j) rfl rfl]
        simp
      · obtain ⟨z, hz, e⟩ := hC.mem b hb _ hdl
        exact ⟨z, (hL' i).2.symm.subset (.inl hz), e⟩
    obtain ⟨hcard, hreg⟩ := crossings_of_lines (L := L' i) hT haff hLev hε.ne'
      (hdl.trans_le hδ1) (by positivity) hB honly hmid
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun b hb hb' => ?_),
      Finset.card_image_of_injective _ (fun a b h => (N i).middle_strictMono.injective
        (mul_left_cancel₀ hl.ne' (by simpa [pos] using congrArg (fun p : Plane => p 1) h))),
      Finset.card_univ, Fintype.card_fin] at hcard
    · refine hIH (k + B.card) (by omega) (L' i) _ ?_ hreg hcard
      obtain ⟨h1, h2⟩ := abs_lt.1 (hdl.trans_le hδ1)
      constructor <;> nlinarith
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      exact absurd ((hC.outside _ hb').2) (not_le.2 (hposlt j))

/-- Loops round a row count with the powers of their eigenvalue, up to links crossing fewer
times. -/
theorem loops_sub_pow_smul_mem (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 0 < m)
    (hIH : ReducedBelow q W Lev (m + B.card)) (hx : StrictMono x) (hxs : ∀ i, |x i| < 1 / 16)
    (hC : HoldsRest T Lev s ε δ l C B) {Lk : ℕ → FramedLink (𝓡 3) M} {τ : ℕ → Finset ℝ}
    (hL : ∀ j, (τ j).card = j ∧ (∀ t ∈ τ j, |t| < 3 / 4) ∧
      HoldsInBox (T ∘ boxScale δ l) C (loopedRow x (τ j)) (Lk j)) (j : ℕ) :
    q (SkeinModule.mk o K A (Lk j)) - loopEigen A m ^ j • q (SkeinModule.mk o K A (Lk 0)) ∈ W := by
  induction j with
  | zero => simp
  | succ j ih =>
    set φ := T ∘ boxScale δ l
    have hφ : IsPositiveEmbedding o φ :=
      (isPositiveEmbedding_boxScale hδ hl).comp hT.2.1 hT.1.injective hT.isOrientationPreserving
    obtain ⟨hc, hb, hh⟩ := hL (j + 1)
    obtain ⟨hc', hb', hh'⟩ := hL j
    obtain ⟨LA, hA, hA'⟩ := hh.exists_window_row hφ hxs (Sin := {0}) (j := j) hb (by simp)
      (by rw [hc, Finset.card_singleton, add_comm])
    obtain ⟨LB, hB, hB'⟩ := hh'.exists_window_row hφ hxs (Sin := ∅) (j := j) hb' (by simp)
      (by simp [hc'])
    have hmap : φ ∘ windowMap 0 (1 / 2) = T ∘ boxScale (δ * (1 / 2)) l := by
      rw [comp_assoc, boxScale_comp_windowMap]
    have hrest : HoldsRest T Lev s ε (δ * (1 / 2)) l (windowRest (𝓡 3) φ C x 0 (1 / 2)
        (rowSegments x (-1) (-(1 / 2))) (rowSegments x (1 / 2) 1) (outerLevels j)) B := by
      refine ⟨hC.outside, ?_, fun b hb' u hu => image_mono subset_union_left
        (hC.mem b hb' u (by linarith))⟩
      rintro z (hz | ⟨p, ⟨⟨-, hp⟩, hn⟩, rfl⟩) hlt
      · exact hC.only z hz (hlt.trans_le (by nlinarith))
      · change |Lev (φ p.1) - s| < _ at hlt
        rw [level_boxScale haff hδ hδ1 hl hl1 hp, add_sub_cancel_left, abs_mul,
          abs_of_pos (mul_pos hε hδ), ← mul_assoc, mul_lt_mul_iff_right₀ (mul_pos hε hδ)] at hlt
        exact absurd ((mem_image_windowMap (by norm_num) (by norm_num)).2
          ⟨hp, by rwa [sub_zero]⟩) hn
    rw [hmap] at hA' hB'
    have h := loop_sub_smul_mem hT haff hLev hlo hhi hε hl hl1 (by positivity) (by linarith) hm
      hIH hx hxs hrest hA' hB'
    rw [← SkeinModule.mk_eq_mk_of_isIsotopic hA, ← SkeinModule.mk_eq_mk_of_isIsotopic hB] at h
    have e : q (SkeinModule.mk o K A (Lk (j + 1))) -
        loopEigen A m ^ (j + 1) • q (SkeinModule.mk o K A (Lk 0)) =
        (q (SkeinModule.mk o K A (Lk (j + 1))) - loopEigen A m • q (SkeinModule.mk o K A (Lk j))) +
          loopEigen A m • (q (SkeinModule.mk o K A (Lk j)) -
            loopEigen A m ^ j • q (SkeinModule.mk o K A (Lk 0))) := by
      rw [pow_succ', mul_smul, smul_sub]
      abel
    rw [e]
    exact W.add_mem h (W.smul_mem _ ih)

omit hlo hhi in
/-- A link straightened to a row in a window and lines beside it. -/
theorem exists_row {n : ℕ} (hn : (L.image ∩ Lev ⁻¹' {s}).encard = n)
    (hsq : L.image ∩ Lev ⁻¹' {s} ⊆ T '' {p | p 0 = 0 ∧ across p ∈ Level.square})
    (hreg : IsRegularLevel Lev L s) (hmn : m ≤ n) (hlm : m < n → l ≤ 3 / 8)
    (hx : StrictMono x) (hxs : ∀ i, |x i| < 1 / 16) :
    ∃ (δ : ℝ) (L' : FramedLink (𝓡 3) M) (C : Set (TangentBundle (𝓡 3) M)) (B : Finset Plane),
      0 < δ ∧ δ ≤ 1 ∧ L.IsIsotopic L' ∧ B.card = n - m ∧ HoldsRest T Lev s ε δ l C B ∧
      HoldsInBox (T ∘ boxScale δ l) C (planarLift (rowLines x)) L' := by
  classical
  have hn0 : (0 : ℝ) < 8 * (n + 1) := by positivity
  set pos : Fin n → ℝ := fun i =>
    if h : (i : ℕ) < m then l * x ⟨i, h⟩ else 3 / 8 + i / (8 * (n + 1))
  have hin : ∀ i : Fin n, (i : ℕ) < m → |pos i| < l ∧ |pos i| ≤ 1 / 16 := fun i h => by
    have := hxs ⟨i, h⟩
    simp only [pos, dif_pos h, abs_mul, abs_of_pos hl]
    constructor <;> nlinarith [abs_nonneg (x ⟨i, h⟩)]
  have hout : ∀ i : Fin n, ¬(i : ℕ) < m → 3 / 8 ≤ pos i ∧ pos i ≤ 1 / 2 ∧ l ≤ |pos i| :=
    fun i h => by
      have hi : (i : ℝ) ≤ n := Nat.cast_le.2 i.2.le
      have h1 : (i : ℝ) / (8 * (n + 1)) ≤ 1 / 8 := by
        rw [div_le_iff₀ hn0]; linarith
      have h0 : 0 ≤ (i : ℝ) / (8 * (n + 1)) := by positivity
      simp only [pos, dif_neg h]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [abs_of_nonneg (by positivity)]
      linarith [hlm (lt_of_le_of_lt (not_lt.1 h) i.2)]
  have hinj : Injective pos := fun i j e => by
    by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
    · simp only [pos, dif_pos hi, dif_pos hj] at e
      exact Fin.ext (Fin.mk.inj_iff.1 (hx.injective (mul_left_cancel₀ hl.ne' e)))
    · linarith [(abs_le.1 (hin i hi).2).2, (hout j hj).1, e]
    · linarith [(abs_le.1 (hin j hj).2).2, (hout i hi).1, e]
    · simp only [pos, dif_neg hi, dif_neg hj, add_right_inj, div_left_inj' hn0.ne',
        Nat.cast_inj] at e
      exact Fin.ext e
  set b : Fin n → Plane := fun i => !₂[0, pos i]
  have hb : Injective b := fun i j e => hinj (by simpa [b] using congrArg (fun p : Plane => p 1) e)
  have hbS : ∀ i j, |b i j| ≤ 1 / 2 := fun i j => by
    fin_cases j
    · simp [b]
    · show |pos i| ≤ 1 / 2
      by_cases hi : (i : ℕ) < m
      · linarith [(hin i hi).2]
      · rw [abs_of_nonneg (by linarith [(hout i hi).1])]
        exact (hout i hi).2.1
  obtain ⟨L', δ, hiso, hδ, hδ1, hline, honly⟩ := Level.exists_chart_straight_lines hT hLev hε
    haff hn hsq hreg hb hbS
  set φ := T ∘ boxScale δ l
  have hvert : boxScale δ l vertical = !₂[0, 1, 0] := by
    ext a; fin_cases a <;> simp [vertical]
  have hframe : ∀ p : Space, framed (𝓡 3) φ (p, vertical) =
      framed (𝓡 3) T (boxScale δ l p, !₂[0, 1, 0]) := fun p => by
    rw [framed_comp_clm hT.2.1, hvert]
  -- the points of a line in the box
  have hline' : ∀ {p : Space}, p ∈ modelBox → ∀ {i : Fin n} {u : ℝ},
      T (boxScale δ l p) = T (join u (b i)) →
      ∃ h : (i : ℕ) < m, p 0 = x ⟨i, h⟩ ∧ p 2 = 0 := by
    intro p hp i u e
    have e' := hT.1.injective e
    have e1 : p 2 = 0 := by simpa [join, b] using congrArg (fun y : Space => y 1) e'
    have e2 : l * p 0 = pos i := by simpa [join, b] using congrArg (fun y : Space => y 2) e'
    by_cases hi : (i : ℕ) < m
    · refine ⟨hi, mul_left_cancel₀ hl.ne' ?_, e1⟩
      rw [e2]
      simp [pos, hi]
    · have := (hout i hi).2.2
      rw [← e2, abs_mul, abs_of_pos hl] at this
      nlinarith [hp 0]
  set C := {z ∈ L'.support | z.proj ∉ φ '' modelBox}
  refine ⟨δ, L', C, (Finset.univ.filter fun i : Fin n => ¬(i : ℕ) < m).image b, hδ, hδ1.le, hiso,
    ?_, ⟨fun c hc => ?_, fun z hz hlt => ?_, fun c hc u hu => ?_⟩, disjoint_left.2 ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hb, Finset.filter_not, Finset.card_sdiff_of_subset
      (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt,
      min_eq_right hmn]
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨fun j => (hbS i j).trans_lt (by norm_num), (hout i (Finset.mem_filter.1 hi).2).2.2⟩
  · obtain ⟨i, u, hu, rfl⟩ := honly z hz.1 hlt.le
    refine ⟨b i, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, fun hi => ?_⟩),
      u, hu.trans_lt hδ1, rfl⟩
    have hjb : join u (b i) ∈ modelBox := fun a => by
      fin_cases a
      exacts [by simpa [join] using hu.trans_lt hδ1, by simp [join, b],
        by simpa [join, b] using (hin i hi).1.trans_le hl1]
    change |Lev (T (join u (b i))) - s| < _ at hlt
    rw [haff _ hjb, Level.join_zero, add_sub_cancel_left, abs_mul, abs_of_pos hε,
      mul_lt_mul_iff_right₀ hε] at hlt
    refine hz.2 ⟨!₂[x ⟨i, hi⟩, u / δ, 0], fun a => ?_, ?_⟩
    · fin_cases a
      exacts [by simpa using (hxs ⟨i, hi⟩).trans (by norm_num),
        by simpa [abs_div, abs_of_pos hδ, div_lt_one hδ] using hlt, by simp]
    · show T (boxScale δ l _) = T (join u (b i))
      congr 1
      ext a
      fin_cases a <;> simp [join, b, pos, hi, mul_div_cancel₀ _ hδ.ne']
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    refine ⟨_, ⟨hline i u hu.le, ?_⟩, rfl⟩
    rintro ⟨p, hp, e⟩
    exact (Finset.mem_filter.1 hi).2 (hline' hp e).1
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  · ext z
    constructor
    · intro hz
      by_cases hbox : z.proj ∈ φ '' modelBox
      · obtain ⟨p, hp, e⟩ := hbox
        have hle : |Lev z.proj - s| ≤ ε * δ := by
          rw [← e, level_boxScale haff hδ hδ1.le hl hl1 hp, add_sub_cancel_left, abs_mul,
            abs_of_pos (mul_pos hε hδ)]
          exact mul_le_of_le_one_right (mul_pos hε hδ).le (hp 1).le
        obtain ⟨i, u, -, rfl⟩ := honly z hz hle
        obtain ⟨hi, h0, h2⟩ := hline' hp e
        refine .inr ⟨(p, vertical), ⟨⟨⟨_, h0⟩, h2, rfl⟩, hp⟩, ?_⟩
        rw [hframe, show boxScale δ l p = join u (b i) from hT.1.injective e]
      · exact .inl ⟨hz, hbox⟩
    · rintro (hz | ⟨⟨p, v⟩, ⟨⟨⟨a, ha⟩, h2, hv⟩, hp⟩, rfl⟩)
      · exact hz.1
      · change v = vertical at hv
        change p 2 = 0 at h2
        change p 0 = x a at ha
        subst hv
        have e : boxScale δ l p = join (δ * p 1) (b ⟨a, a.2.trans_le hmn⟩) := by
          ext c
          fin_cases c <;> simp [join, b, pos, ha, h2, a.2]
        rw [hframe, e]
        refine hline _ _ ?_
        rw [abs_mul, abs_of_pos hδ]
        exact mul_le_of_le_one_right hδ.le (hp 1).le

omit hT haff hLev hlo hhi hε hl hl1

variable {Ψ : Space → M}

omit [T2Space M] in
/-- Some window of the shell has given finitely many points of one sphere in the middle of its
square. -/
lemma IsShellChart.exists_window_at (h : IsShellChart o Lev Ψ) {s : ℝ}
    (hs : s ∈ Ioo (1 / 2 : ℝ) 2) {S : Set M} (hS : S.Finite) (hSs : ∀ z ∈ S, Lev z = s) :
    ∃ (O : Space ≃ₗᵢ[ℝ] Space) (c ε : ℝ), LinearMap.det O.toLinearEquiv.toLinearMap = 1 ∧
      0 < c ∧ 0 < ε ∧ 1 / 2 < s - 3 * ε ∧ s + 3 * ε < 2 ∧
      S ⊆ shellChart Ψ O c s ε '' {p | p 0 = 0 ∧ across p ∈ Level.square} := by
  obtain ⟨hs0, hs2⟩ := hs
  set ε := min (s - 1 / 2) (2 - s) / 4 with hεdef
  have hε : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hε1 : 4 * ε ≤ s - 1 / 2 := by linarith [min_le_left (s - 1 / 2) (2 - s)]
  have hε2 : 4 * ε ≤ 2 - s := by linarith [min_le_right (s - 1 / 2) (2 - s)]
  -- a pole away from the points
  set dir : M → Space := fun z => s⁻¹ • invFunOn Ψ shell z
  have hdir : ∀ z ∈ S, ‖dir z‖ = 1 ∧ Ψ (s • dir z) = z := fun z hz => by
    have hex : ∃ y ∈ shell, Ψ y = z :=
      h.mem_image z (by rw [hSs z hz]; exact ⟨hs0, hs2⟩)
    have he := invFunOn_eq hex
    have hnorm : ‖invFunOn Ψ shell z‖ = s := by
      rw [← h.level_eq _ (invFunOn_mem hex), he]; exact hSs z hz
    refine ⟨?_, ?_⟩
    · rw [norm_smul, hnorm, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith),
        inv_mul_cancel₀ (by linarith)]
    · rw [smul_inv_smul₀ (by linarith), he]
  obtain ⟨w₀, hw₀, hw₀S⟩ : ∃ w₀ : Space, ‖w₀‖ = 1 ∧ w₀ ∉ dir '' S := by
    set P : ℝ → Space := fun t => !₂[t, Real.sqrt (1 - t ^ 2), 0]
    have hP : (P '' Icc 0 1).Infinite := (Icc_infinite zero_lt_one).image fun a _ b _ e => by
      simpa [P] using congrArg (fun y : Space => y 0) e
    obtain ⟨_, ⟨t, ht, rfl⟩, hn'⟩ := hP.exists_notMem_finset (hS.image dir).toFinset
    refine ⟨P t, ?_, by simpa using hn'⟩
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp [P, Real.sq_sqrt (show (0 : ℝ) ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2])]
  obtain ⟨O, hO, hpole⟩ := exists_turn hw₀
  set u : M → Space := fun z => O.symm (dir z)
  have hu : ∀ z ∈ S, ‖u z‖ = 1 ∧ 0 < 1 + u z 2 := fun z hz => by
    have h1 : ‖u z‖ = 1 := by rw [O.symm.norm_map, (hdir z hz).1]
    refine ⟨h1, ?_⟩
    have hsum := EuclideanSpace.norm_sq_eq (u z)
    rw [h1, Fin.sum_univ_three] at hsum
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at hsum
    by_contra hle
    have e2 : u z 2 = -1 := by nlinarith [sq_nonneg (u z 0), sq_nonneg (u z 1)]
    refine hw₀S ⟨z, hz, ?_⟩
    have e : u z = !₂[0, 0, -1] := by
      ext a
      fin_cases a
      exacts [show u z 0 = 0 by nlinarith [sq_nonneg (u z 1)],
        show u z 1 = 0 by nlinarith [sq_nonneg (u z 0)], e2]
    rw [← hpole, ← e]
    exact (O.apply_symm_apply _).symm
  obtain ⟨c, hc, hcS⟩ : ∃ c > 0, ∀ z ∈ S, c * |u z 0| < 1 + u z 2 ∧
      c * |u z 1| < 1 + u z 2 := by
    have hev : ∀ z ∈ S, ∀ᶠ c in 𝓝[>] (0 : ℝ), c * |u z 0| < 1 + u z 2 ∧
        c * |u z 1| < 1 + u z 2 := fun z hz => nhdsWithin_le_nhds <| by
      have hlim : ∀ a : ℝ, ∀ᶠ c in 𝓝 (0 : ℝ), c * a < 1 + u z 2 := fun a =>
        (continuous_mul_const a).continuousAt.eventually_lt continuousAt_const
          (by simpa using (hu z hz).2)
      exact (hlim _).and (hlim _)
    obtain ⟨c, hc, hcS⟩ := ((eventually_mem_nhdsWithin).and (hS.eventually_all.2 hev)).exists
    exact ⟨c, hc, hcS⟩
  refine ⟨O, c, ε, hO, hc, hε, by linarith, by linarith, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hu z hz
  obtain ⟨hc0, hc1⟩ := hcS z hz
  have habs : ∀ a : Fin 3, c * |u z a| < 1 + u z 2 → |c * u z a / (1 + u z 2)| < 1 :=
    fun a ha => by rwa [abs_div, abs_mul, abs_of_pos hc, abs_of_pos h2, div_lt_one h2]
  have hbox : (!₂[0, c * u z 0 / (1 + u z 2), c * u z 1 / (1 + u z 2)] : Space) ∈ modelBox :=
    fun a => by
      fin_cases a
      exacts [by simp, by simpa using habs 0 hc0, by simpa using habs 1 hc1]
  refine ⟨!₂[0, c * u z 0 / (1 + u z 2), c * u z 1 / (1 + u z 2)], ⟨rfl, ?_⟩, ?_⟩
  · rw [Level.across_apply]
    exact ⟨habs 0 hc0, habs 1 hc1⟩
  · show shellChart Ψ O c s ε _ = z
    rw [shellChart_of_mem hbox]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
    rw [capPoint_of_norm_one hc h1 (fun e => by rw [e] at h2; norm_num at h2),
      O.apply_symm_apply, (hdir z hz).2]

/-- **Reduction in a shell.** A linear map that kills every threading of the colour `r - 1`
carries every link into a submodule that contains the values of all links missing a sphere of
the shell. -/
theorem IsShellChart.map_mk_mem (h : IsShellChart o Lev Ψ) {r : ℕ} (hr : 2 ≤ r)
    (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (hq : ∀ (G : FramedLink (𝓡 3) M) (i : Fin G.numComponents) (Q : Fin G.numComponents → K[X]),
      Q i = Chebyshev.S K ((r : ℤ) - 1) → q (SkeinModule.threadEach o A G Q) = 0)
    (hW : ∀ L' : FramedLink (𝓡 3) M, (∃ u ∈ Ioo (1 / 2 : ℝ) 2, ∀ y ∈ L'.image, Lev y ≠ u) →
      q (SkeinModule.mk o K A L') ∈ W)
    (L : FramedLink (𝓡 3) M) : q (SkeinModule.mk o K A L) ∈ W := by
  classical
  have hLev : Continuous Lev := h.contMDiff_level.continuous
  suffices hall : ∀ N, ReducedBelow q W Lev N by
    have hf : ∀ i, ContDiff ℝ 1 fun u => Lev (L.curve i u) := fun i =>
      (h.contMDiff_level.comp (L.contMDiff_curve i)).contDiff.of_le (by simp)
    obtain ⟨u, hu, hfin, hder, -⟩ :=
      exists_regular_level_ncard_le hf (show (1 / 2 : ℝ) < 2 by norm_num)
    have hreg : IsRegularLevel Lev L u := fun i t ht => by
      have hp : Periodic (fun u => Lev (L.curve i u)) 1 := fun t =>
        congrArg Lev (curve_periodic L i t)
      have e : ∀ k : ℤ, (fun u => Lev (L.curve i (u + k))) = fun u => Lev (L.curve i u) :=
        fun k => funext fun t => by simpa using hp.int_mul k t
      have h1 : deriv (fun u => Lev (L.curve i u)) (Int.fract t) =
          deriv (fun u => Lev (L.curve i u)) t := by
        conv_rhs => rw [show t = Int.fract t + ((⌊t⌋ : ℤ) : ℝ) from (Int.fract_add_floor t).symm]
        rw [← deriv_comp_add_const (f := fun u => Lev (L.curve i u)), e]
      rw [← h1]
      refine hder i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ ?_
      have := congrFun (e ⌊t⌋) (Int.fract t)
      simp only [Int.fract_add_floor] at this
      exact this.symm.trans ht
    have hS : (L.image ∩ Lev ⁻¹' {u}).Finite := by
      refine (finite_iUnion fun i => (hfin i).image (L.curve i)).subset ?_
      rintro y ⟨hy, hyu⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_image_iff.1 hy
      exact mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨⟨ht.1, ht.2.le⟩, hyu⟩⟩
    exact hall _ _ (Nat.lt_succ_self _) L u hu hreg hS.cast_ncard_eq.symm
  intro N
  induction N with
  | zero => exact fun k hk => absurd hk k.not_lt_zero
  | succ n ih =>
    intro k hk L s hs hreg hn
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk' | rfl
    · exact ih k hk' L s hs hreg hn
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · refine hW L ⟨s, hs, fun y hy e => ?_⟩
      have hempty := encard_eq_zero.1 (by simpa using hn)
      exact (eq_empty_iff_forall_notMem.1 hempty y) ⟨hy, e⟩
    have heven := hreg.even_encard h.contMDiff_level hn
    obtain ⟨O, c, ε, hO, hc, hε, hε1, hε2, hsq⟩ :=
      h.exists_window_at hs (finite_of_encard_eq_coe hn) fun z hz => hz.2
    set T := shellChart Ψ O c s ε
    have hT : IsPositiveEmbedding o T :=
      h.isPositiveEmbedding_shellChart hO hc hε hε1.le hε2.le
    have haff : ∀ p ∈ modelBox, Lev (T p) = s + ε * p 0 := fun p hp =>
      h.level_shellChart hc hε hε1.le hε2.le hp
    -- the number of strands in the window
    set m := min k (r - 1) with hm
    have hmpos : 0 < m := lt_min hkpos (by omega)
    set x : Fin m → ℝ := fun i => (i : ℝ) / (32 * (m + 1))
    have hx : StrictMono x := fun i j hij =>
      div_lt_div_of_pos_right (Nat.cast_lt.2 hij) (by positivity)
    have hxs : ∀ i, |x i| < 1 / 16 := fun i => by
      have hi : (i : ℝ) ≤ m := Nat.cast_le.2 i.2.le
      rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
      linarith
    have hlo : 1 / 2 < s - ε := by linarith
    have hhi : s + ε < 2 := by linarith
    rcases lt_or_ge k (r - 1) with hsmall | hlarge
    · -- few strands: a loop round them is a trivial circle
      have hmk : m = k := min_eq_left hsmall.le
      obtain ⟨δ, L', C, B, hδ, hδ1, hiso, hB, hC, h₀⟩ := exists_row hT haff hLev hε one_pos
        le_rfl hn hsq hreg hmk.le (fun hlt => absurd hlt (by omega)) hx hxs
      rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso]
      obtain rfl : B = ∅ := Finset.card_eq_zero.1 (by omega)
      have hφ : IsPositiveEmbedding o (T ∘ boxScale δ 1) :=
        (isPositiveEmbedding_boxScale hδ one_pos).comp hT.2.1 hT.1.injective
          hT.isOrientationPreserving
      obtain ⟨La, Lr, ha, hr', e⟩ := h₀.exists_loops A hφ
        (fun i => (hxs i).trans (by norm_num)) (T := {0}) (by simp) (o := o) (R := K)
      have hstep := loop_sub_smul_mem (q := q) (W := W) hT haff hLev hlo hhi hε one_pos le_rfl
        hδ hδ1 hmpos (by simpa [hmk] using ih) hx hxs hC hr'
        (h₀.congr (by simp [loopedRow_eq]))
      rw [← e, h.mk_axisMeridian hO hc hε hε1.le hε2.le hδ hδ1
        (fun i => (hxs i).trans (by norm_num)) (fun z hz => le_of_not_gt fun hlt => by
          obtain ⟨b, hb, -⟩ := hC.only z hz hlt
          simp at hb) h₀ (ha.congr (by simp)), map_smul, ← sub_smul, hmk] at hstep
      exact (W.smul_mem_iff (sub_ne_zero.2 (loopEigen_ne_circle hA heven hkpos
        (by omega)).symm)).1 hstep
    · -- many strands: the colour round some of them
      have hmr : m = r - 1 := min_eq_right hlarge
      obtain ⟨δ, L', C, B, hδ, hδ1, hiso, hB, hC, h₀⟩ := exists_row hT haff hLev hε
        (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hn hsq hreg (min_le_left _ _)
        (fun _ => by norm_num) hx hxs
      rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso]
      set φ := T ∘ boxScale δ (1 / 4)
      have hφ : IsPositiveEmbedding o φ :=
        (isPositiveEmbedding_boxScale hδ (by norm_num)).comp hT.2.1 hT.1.injective
          hT.isOrientationPreserving
      have hlines : lineSet (Finset.univ.image x) = planarLift (rowLines x) := by
        ext p; simp [lineSet, planarLift, rowLines, eq_comm]
      obtain ⟨J, i, Q, τ, Nk, hQ, hN, hsum⟩ := exists_threadEach_eq_sum hφ A
        (fun y hy => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
          linarith [hxs a])
        (hlines ▸ h₀) (Chebyshev.S K ((r : ℤ) - 1))
      choose La Lr hla hlr he using fun j => h₀.exists_loops A hφ
        (fun i => (hxs i).trans (by norm_num)) (T := τ j)
        (fun t ht => ((hN j).2.1 t ht).trans (by norm_num)) (o := o) (R := K)
      have hNr : ∀ j, SkeinModule.mk o K A (Nk j) = SkeinModule.mk o K A (Lr j) := fun j => by
        rw [← he j]
        exact SkeinModule.mk_eq_mk_of_isIsotopic ((hlines ▸ (hN j).2.2).isIsotopic (hla j) rfl)
      have hL0 : SkeinModule.mk o K A (Lr 0) = SkeinModule.mk o K A L' :=
        SkeinModule.mk_eq_mk_of_isIsotopic ((hlr 0).isIsotopic h₀ (by
          rw [Finset.card_eq_zero.1 (hN 0).1]; simp [loopedRow_eq]))
      have hstep := fun j => loops_sub_pow_smul_mem (q := q) (W := W) hT haff hLev hlo hhi hε
        (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hδ hδ1 hmpos
        (by rw [hB, show m + (k - m) = k by omega]; exact ih) hx hxs hC
        (Lk := Lr) (τ := τ) (fun j => ⟨(hN j).1, (hN j).2.1, hlr j⟩) j
      simp only [hL0] at hstep
      set P := Chebyshev.S K ((r : ℤ) - 1)
      have h0 : ∑ j ∈ P.support, P.coeff j • q (SkeinModule.mk o K A (Lr j)) = 0 := by
        rw [← hq J i Q hQ, hsum, map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hNr j]
      have hmem : P.eval (loopEigen A m) • q (SkeinModule.mk o K A L') ∈ W := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_smul]
        have hsub : ∑ j ∈ P.support, P.coeff j • (q (SkeinModule.mk o K A (Lr j)) -
            loopEigen A m ^ j • q (SkeinModule.mk o K A L')) ∈ W :=
          W.sum_mem fun j _ => W.smul_mem _ (hstep j)
        simp only [smul_sub, Finset.sum_sub_distrib, h0, zero_sub, smul_smul] at hsub
        exact neg_mem_iff.1 hsub
      exact (W.smul_mem_iff (by rw [hmr]; exact BoxAlgebra.eval_loopEigen_ne_zero hr hA hrK)).1
        hmem

end Canon.Skein.Shell
