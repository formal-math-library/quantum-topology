import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic

/-!
# Arcs over the plane with increasing height

Two arcs over the square of a band with the same straight ends move into one another through
embedded arcs, whatever their plane parts do in between: first the middle is raised so that its
height increases strictly along it, then the plane parts are interpolated linearly, and at last
the height is taken away. Only the middles have to stay apart from the ends, in a convex set.

## Main definitions

* `Canon.Skein.Slide.humpProfile`: the height, strictly increasing along the middle.
* `Canon.Skein.Slide.humpMove`: the family of arcs.

## Main results

* `Canon.Skein.Slide.humpMove_injOn`, `Canon.Skein.Slide.deriv_humpMove_ne_zero`: every member is
  embedded.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.Slide

/-- The height over an arc on `[0, 1]` with middle `[δ, 1 - δ]`: zero near the ends and strictly
increasing along the middle. -/
def humpProfile (δ t : ℝ) : ℝ :=
  smoothTransition ((t - δ / 2) / (1 - δ)) *
    (1 - smoothTransition ((t - (1 - δ / 2)) / (δ / 4)))

lemma contDiff_humpProfile (δ : ℝ) : ContDiff ℝ ∞ (humpProfile δ) :=
  (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (contDiff_const.sub
      (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma humpProfile_mem (δ t : ℝ) : humpProfile δ t ∈ Icc (0 : ℝ) 1 := by
  have a := smoothTransition.nonneg ((t - δ / 2) / (1 - δ))
  have a' := smoothTransition.le_one ((t - δ / 2) / (1 - δ))
  have b := smoothTransition.nonneg ((t - (1 - δ / 2)) / (δ / 4))
  have b' := smoothTransition.le_one ((t - (1 - δ / 2)) / (δ / 4))
  exact ⟨mul_nonneg a (by linarith), mul_le_one₀ a' (by linarith) (by linarith)⟩

variable {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
include hδ hδ'

/-- Near both ends the profile vanishes. -/
lemma humpProfile_eq_zero {t : ℝ} (h : t ≤ δ / 2 ∨ 1 - δ / 4 ≤ t) : humpProfile δ t = 0 := by
  rw [humpProfile]
  rcases h with h | h
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), zero_mul]
  · rw [smoothTransition.one_of_one_le (x := (t - (1 - δ / 2)) / (δ / 4))
      ((one_le_div (by linarith)).2 (by linarith)), sub_self, mul_zero]

omit hδ' in
/-- Up to the last quarter of an end the profile is the rising transition. -/
lemma humpProfile_of_le {t : ℝ} (h : t ≤ 1 - δ / 2) :
    humpProfile δ t = smoothTransition ((t - δ / 2) / (1 - δ)) := by
  rw [humpProfile, smoothTransition.zero_of_nonpos (x := (t - (1 - δ / 2)) / (δ / 4))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero, mul_one]

omit hδ in
lemma humpArgument_mem {t : ℝ} (ht : t ∈ Icc δ (1 - δ)) (hδ : 0 < δ) :
    (t - δ / 2) / (1 - δ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (by linarith [ht.1]) (by linarith),
    (div_lt_one (by linarith)).2 (by linarith [ht.2])⟩

/-- Along the middle the profile increases strictly. -/
lemma humpProfile_lt {a b : ℝ} (ha : a ∈ Icc δ (1 - δ)) (hb : b ∈ Icc δ (1 - δ)) (hab : a < b) :
    humpProfile δ a < humpProfile δ b := by
  rw [humpProfile_of_le hδ (by linarith [ha.2]), humpProfile_of_le hδ (by linarith [hb.2])]
  exact smoothTransition_strictMonoOn (Ioo_subset_Icc_self (humpArgument_mem hδ' ha hδ))
    (Ioo_subset_Icc_self (humpArgument_mem hδ' hb hδ))
    (div_lt_div_of_pos_right (by linarith) (by linarith))

/-- Along the middle the profile has positive slope. -/
lemma deriv_humpProfile_pos {t : ℝ} (ht : t ∈ Icc δ (1 - δ)) : 0 < deriv (humpProfile δ) t := by
  have e : humpProfile δ =ᶠ[𝓝 t] fun x => smoothTransition ((x - δ / 2) / (1 - δ)) := by
    filter_upwards [eventually_lt_nhds (show t < 1 - δ / 2 by linarith [ht.2])] with x hx
    exact humpProfile_of_le hδ hx.le
  have h := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    ((t - δ / 2) / (1 - δ))).hasDerivAt.comp t
      (((hasDerivAt_id' t).sub_const (δ / 2)).div_const (1 - δ))
  rw [e.deriv_eq, show (fun x => smoothTransition ((x - δ / 2) / (1 - δ))) =
    smoothTransition ∘ fun x => (x - δ / 2) / (1 - δ) from rfl, h.deriv]
  obtain ⟨h0, h1⟩ := humpArgument_mem hδ' ht hδ
  exact mul_pos (deriv_smoothTransition_pos h0 h1) (div_pos one_pos (by linarith))

omit hδ hδ'

/-- The three shares of the move at the time `s`: how far the first height is exchanged for the
profile, how far the plane parts are interpolated, how far the profile is taken away. -/
def humpStage (k : ℕ) (s : ℝ) : ℝ := smoothTransition (3 * s - k)

lemma humpStage_mem (k : ℕ) (s : ℝ) : humpStage k s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma contDiff_humpStage (k : ℕ) : ContDiff ℝ ∞ (humpStage k) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- At every time the plane parts stand still or the height is the profile. -/
lemma humpStage_cases (s : ℝ) :
    (humpStage 0 s = 1 ∧ humpStage 2 s = 0) ∨ (humpStage 1 s = 0 ∧ humpStage 2 s = 0) ∨
      (humpStage 0 s = 1 ∧ humpStage 1 s = 1) := by
  simp only [humpStage, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
  rcases le_or_gt (3 * s) 1 with h | h
  · exact .inr (.inl ⟨smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)⟩)
  rcases le_or_gt (3 * s) 2 with h' | h'
  · exact .inl ⟨smoothTransition.one_of_one_le h.le, smoothTransition.zero_of_nonpos (by linarith)⟩
  · exact .inr (.inr ⟨smoothTransition.one_of_one_le h.le,
      smoothTransition.one_of_one_le (by linarith)⟩)

/-- The height of the arc at the time `s`, from `ζ` by way of the profile of height `η` to zero. -/
def humpLevel (δ η : ℝ) (ζ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (1 - humpStage 0 s) * ζ t + humpStage 0 s * (1 - humpStage 2 s) * (η * humpProfile δ t)

/-- The family of arcs from `p` at the height `ζ` to `q` at height zero. -/
def humpMove (δ η : ℝ) (p q : ℝ → ℝ × ℝ) (ζ : ℝ → ℝ) (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - humpStage 1 s) * (p t).1 + humpStage 1 s * (q t).1,
    (1 - humpStage 1 s) * (p t).2 + humpStage 1 s * (q t).2, humpLevel δ η ζ s t]

variable {η : ℝ} {p q : ℝ → ℝ × ℝ} {ζ : ℝ → ℝ}

lemma contDiff_humpMove (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (Function.uncurry (humpMove δ η p q ζ)) := by
  have s : ∀ k, ContDiff ℝ ∞ fun x : ℝ × ℝ => humpStage k x.1 := fun k =>
    (contDiff_humpStage k).comp contDiff_fst
  have hp' := hp.comp (contDiff_snd (E := ℝ))
  have hq' := hq.comp (contDiff_snd (E := ℝ))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact ((contDiff_const.sub (s 1)).mul hp'.fst).add ((s 1).mul hq'.fst)
  · exact ((contDiff_const.sub (s 1)).mul hp'.snd).add ((s 1).mul hq'.snd)
  · exact ((contDiff_const.sub (s 0)).mul (hζ.comp contDiff_snd)).add
      (((s 0).mul (contDiff_const.sub (s 2))).mul
        (contDiff_const.mul ((contDiff_humpProfile δ).comp contDiff_snd)))

/-- The family starts at `p` with height `ζ` and ends at `q` in the plane. -/
lemma humpMove_zero_one (t : ℝ) :
    humpMove δ η p q ζ 0 t = !₂[(p t).1, (p t).2, ζ t] ∧
      humpMove δ η p q ζ 1 t = !₂[(q t).1, (q t).2, 0] := by
  have h0 : ∀ k, humpStage k 0 = 0 := fun k => smoothTransition.zero_of_nonpos (by simp)
  have h1 : ∀ k ≤ 2, humpStage k 1 = 1 := fun k hk => smoothTransition.one_of_one_le (by
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    linarith)
  constructor <;>
    simp [humpMove, humpLevel, h0, h1 0 (by omega), h1 1 (by omega), h1 2 le_rfl]

/-- The plane part of the family is a point between those of the two arcs. -/
lemma humpMove_plane (s t : ℝ) :
    (humpMove δ η p q ζ s t 0, humpMove δ η p q ζ s t 1) =
      (1 - humpStage 1 s) • p t + humpStage 1 s • q t := by
  ext <;> simp [humpMove]

/-- The height stays between zero and any bound of the height at the start and of `η`. -/
lemma humpMove_height (hη : 0 ≤ η) {m : ℝ} (hm : η ≤ m) (s : ℝ) {t : ℝ} (hζ : ζ t ∈ Icc 0 m) :
    humpMove δ η p q ζ s t 2 ∈ Icc 0 m := by
  obtain ⟨a, a'⟩ := humpStage_mem 0 s
  obtain ⟨c, c'⟩ := humpStage_mem 2 s
  obtain ⟨h, h'⟩ := humpProfile_mem δ t
  obtain ⟨z, z'⟩ := hζ
  have hb : humpStage 0 s * (1 - humpStage 2 s) ∈ Icc 0 (humpStage 0 s) :=
    ⟨mul_nonneg a (by linarith), mul_le_of_le_one_right a (by linarith)⟩
  simp only [humpMove, humpLevel, Matrix.cons_val, PiLp.toLp_apply]
  exact ⟨add_nonneg (mul_nonneg (by linarith) z) (mul_nonneg hb.1 (mul_nonneg hη h)),
    (add_le_add (mul_le_mul_of_nonneg_left z' (by linarith))
      (mul_le_mul hb.2 ((mul_le_of_le_one_right hη h').trans hm) (mul_nonneg hη h) a)).trans_eq
      (by ring)⟩

include hδ hδ' in
/-- On the ends the family stands still in the plane, and near them also in height. -/
lemma humpMove_of_end (hpq : ∀ t, t < δ ∨ 1 - δ < t → p t = q t) (s : ℝ) {t : ℝ}
    (ht : t ≤ δ / 2 ∨ 1 - δ / 4 ≤ t) (hζ : ζ t = 0) :
    humpMove δ η p q ζ s t = !₂[(p t).1, (p t).2, 0] := by
  have e := hpq t (ht.imp (by intro; linarith) (by intro; linarith))
  simp [humpMove, humpLevel, humpProfile_eq_zero hδ hδ' ht, hζ, ← e]
  constructor <;> ring

variable (hη : 0 < η) {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
  (hpq : ∀ t, t < δ ∨ 1 - δ < t → p t = q t)
  (hmid : ∀ t ∈ Icc δ (1 - δ), p t ∈ K ∧ q t ∈ K)
  (hend : ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t → p t ∉ K)

include hpq hmid hend hK in
/-- The plane part of a member stays on the ends or in the convex set. -/
lemma humpMove_plane_cases (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t ∈ Icc δ (1 - δ) ∧ (humpMove δ η p q ζ s t 0, humpMove δ η p q ζ s t 1) ∈ K) ∨
      ((t < δ ∨ 1 - δ < t) ∧ (humpMove δ η p q ζ s t 0, humpMove δ η p q ζ s t 1) = p t ∧
        p t ∉ K) := by
  rw [humpMove_plane]
  by_cases h : t < δ ∨ 1 - δ < t
  · exact .inr ⟨h, by rw [← hpq t h, ← add_smul, sub_add_cancel, one_smul], hend t ht h⟩
  · simp only [not_or, not_lt] at h
    exact .inl ⟨h, hK (hmid t h).1 (hmid t h).2 (by linarith [(humpStage_mem 1 s).2])
      (humpStage_mem 1 s).1 (by ring)⟩

include hη hK hpq hmid hend hδ hδ' in
/-- **Every member is embedded**: where the first arc meets itself it is higher later, and the
second does not meet itself. -/
theorem humpMove_injOn
    (hinj : InjOn p (Icc 0 1 ∩ {t | t < δ ∨ 1 - δ < t}))
    (hcross : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b → p a = p b → ζ a < ζ b)
    (hq : InjOn q (Icc 0 1)) (s : ℝ) : InjOn (humpMove δ η p q ζ s) (Icc 0 1) := by
  suffices key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b →
      humpMove δ η p q ζ s a ≠ humpMove δ η p q ζ s b by
    intro a ha b hb e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    exacts [key a ha b hb h e, key b hb a ha h e.symm]
  intro a ha b hb hab e
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
  have e01 : (humpMove δ η p q ζ s a 0, humpMove δ η p q ζ s a 1) =
      (humpMove δ η p q ζ s b 0, humpMove δ η p q ζ s b 1) := by rw [e]
  obtain ⟨u, u'⟩ := humpStage_mem 0 s
  simp only [humpMove, humpLevel, Matrix.cons_val, PiLp.toLp_apply] at e2
  rcases humpMove_plane_cases (η := η) (ζ := ζ) hK hpq hmid hend s ha with
    ⟨hma, hka⟩ | ⟨hea, hpa, hna⟩ <;>
    rcases humpMove_plane_cases (η := η) (ζ := ζ) hK hpq hmid hend s hb with
      ⟨hmb, hkb⟩ | ⟨heb, hpb, hnb⟩
  · have hlt := mul_lt_mul_of_pos_left (humpProfile_lt hδ hδ' hma hmb hab) hη
    rw [humpMove_plane, humpMove_plane] at e01
    rcases humpStage_cases s with ⟨h0, h2⟩ | ⟨h1, h2⟩ | ⟨h0, h1⟩
    · rw [h0, h2] at e2; linarith
    · rw [h1] at e01
      simp only [sub_zero, one_smul, zero_smul, add_zero] at e01
      rw [h2] at e2
      simp only [sub_zero, mul_one] at e2
      have hz := hcross a ha b hb hab e01
      rcases u.eq_or_lt with h | h
      · rw [← h] at e2; linarith
      · have := mul_lt_mul_of_pos_left hlt h
        have := mul_le_mul_of_nonneg_left hz.le (show 0 ≤ 1 - humpStage 0 s by linarith)
        linarith
    · rw [h1] at e01
      simp only [sub_self, one_smul, zero_smul, zero_add] at e01
      exact absurd (hq ha hb e01) hab.ne
  · exact hnb (hpb ▸ e01 ▸ hka)
  · exact hna (hpa ▸ e01.symm ▸ hkb)
  · exact absurd (hinj ⟨ha, hea⟩ ⟨hb, heb⟩ (hpa.symm.trans (e01.trans hpb))) hab.ne

include hη hpq hδ hδ' in
/-- Every member has nowhere zero velocity. -/
theorem deriv_humpMove_ne_zero (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hζ : ContDiff ℝ ∞ ζ) (hp' : ∀ t, deriv p t ≠ 0) (hq' : ∀ t, deriv q t ≠ 0) (s t : ℝ) :
    deriv (humpMove δ η p q ζ s) t ≠ 0 := by
  intro h
  have hd : HasDerivAt (humpMove δ η p q ζ s) 0 t := by
    have := (((contDiff_humpMove (δ := δ) (η := η) hp hq hζ).comp ((contDiff_const (c := s)).prodMk
      contDiff_id)).differentiable (by simp) t).hasDerivAt
    rwa [show deriv (Function.uncurry (humpMove δ η p q ζ) ∘ fun x => (s, id x)) t = 0 from h]
      at this
  have hk : ∀ k, HasDerivAt (fun x => humpMove δ η p q ζ s x k) 0 t := fun k => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
  have hplane : HasDerivAt (fun x => (1 - humpStage 1 s) • p x + humpStage 1 s • q x) 0 t := by
    have hpair : HasDerivAt
        (fun x => (humpMove δ η p q ζ s x 0, humpMove δ η p q ζ s x 1)) ((0 : ℝ), (0 : ℝ)) t :=
      (hk 0).prodMk (hk 1)
    have := hpair.congr_of_eventuallyEq
      (Eventually.of_forall fun x => (humpMove_plane (δ := δ) (η := η) (ζ := ζ) s x).symm)
    exact this
  have hP := (hp.differentiable (by simp) t).hasDerivAt
  have hQ := (hq.differentiable (by simp) t).hasDerivAt
  have ev : ∀ {x}, x < δ ∨ 1 - δ < x → p =ᶠ[𝓝 x] q := fun {x} hx => by
    filter_upwards [((isOpen_Iio (a := δ)).union (isOpen_Ioi (a := 1 - δ))).mem_nhds hx]
      with y hy using hpq y hy
  have he := (hP.const_smul (1 - humpStage 1 s)).add (hQ.const_smul (humpStage 1 s))
  have e0 := hplane.unique he
  rcases humpStage_cases s with ⟨h0, h2⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · by_cases ht : t < δ ∨ 1 - δ < t
    · rw [← (ev ht).deriv_eq, ← add_smul, sub_add_cancel, one_smul] at e0
      exact hp' t e0.symm
    · simp only [not_or, not_lt] at ht
      have := (hk 2).unique ((((contDiff_humpProfile δ).differentiable (by simp) t).hasDerivAt
        |>.const_mul η).congr_of_eventuallyEq (Eventually.of_forall fun x => by
          simp [humpMove, humpLevel, h0, h2]))
      exact (mul_pos hη (deriv_humpProfile_pos hδ hδ' ⟨ht.1, ht.2⟩)).ne this
  · rw [h1] at e0; simp at e0; exact hp' t e0.symm
  · rw [h1] at e0; simp at e0; exact hq' t e0.symm

end Canon.Skein.Slide

end
