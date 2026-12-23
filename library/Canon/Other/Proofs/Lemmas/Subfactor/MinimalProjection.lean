import Canon.Other.Proofs.Subfactor.PrincipalGraph
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Minimal projections of a finite dimensional ⋆-algebra

In a finite dimensional complex ⋆-algebra with a positive definite functional `φ` every non-zero
projection dominates a minimal one, the corner of a minimal projection consists of scalars, two
minimal projections are equivalent exactly when the corner between them is non-zero, and, if `φ`
is tracial, the trace of a projection is determined by its corners with representatives of the
classes of minimal projections.
-/

noncomputable section

open scoped ComplexOrder
open Module

namespace Canon.Subfactor

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

omit [Algebra ℂ A] in
theorem mul_eq_right_iff_mul_eq_left {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : p * q = q ↔ q * p = q := by
  conv_rhs => rw [← star_inj, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]

theorem mem_cornerSubspace_iff_mul_eq {p q x : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : x ∈ cornerSubspace p q ↔ p * x = x ∧ x * q = x := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => mem_cornerSubspace_iff.2 ⟨x, by rw [h', h]⟩⟩
  obtain ⟨y, rfl⟩ := mem_cornerSubspace_iff.1 h
  exact ⟨by rw [← mul_assoc, hp.isIdempotentElem.eq],
    by rw [mul_assoc, mul_assoc, hq.isIdempotentElem.eq]⟩

omit [Algebra ℂ A] in
theorem exists_partialIsometry_refl {p : A} (hp : IsStarProjection p) :
    ∃ v, star v * v = p ∧ v * star v = p :=
  ⟨p, by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq],
    by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]⟩

omit [Algebra ℂ A] in
theorem exists_partialIsometry_symm {p q : A} :
    (∃ v, star v * v = p ∧ v * star v = q) → ∃ v, star v * v = q ∧ v * star v = p :=
  fun ⟨v, hv, hv'⟩ => ⟨star v, by rw [star_star, hv'], by rw [star_star, hv]⟩

omit [Algebra ℂ A] in
theorem exists_partialIsometry_trans {p q r : A} (hp : IsStarProjection p)
    (hr : IsStarProjection r) :
    (∃ v, star v * v = p ∧ v * star v = q) → (∃ v, star v * v = q ∧ v * star v = r) →
      ∃ v, star v * v = p ∧ v * star v = r := by
  rintro ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩
  refine ⟨w * v, ?_, ?_⟩
  · rw [star_mul, show star v * star w * (w * v) = star v * (star w * w) * v by noncomm_ring, hw,
      ← hv', show star v * (v * star v) * v = (star v * v) * (star v * v) by noncomm_ring, hv,
      hp.isIdempotentElem.eq]
  · rw [star_mul, show w * v * (star v * star w) = w * (v * star v) * star w by noncomm_ring, hv',
      ← hw, show w * (star w * w) * star w = (w * star w) * (w * star w) by noncomm_ring, hw',
      hr.isIdempotentElem.eq]

section FiniteDimensional

variable [FiniteDimensional ℂ A]

theorem finrank_cornerSubspace_lt {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : q * p = q) (hne : q ≠ p) :
    finrank ℂ (cornerSubspace q q) < finrank ℂ (cornerSubspace p p) := by
  have hpq := (mul_eq_right_iff_mul_eq_left hp hq).2 h
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun x hx => ?_) fun heq => hne ?_)
  · obtain ⟨h1, h2⟩ := (mem_cornerSubspace_iff_mul_eq hq hq).1 hx
    refine (mem_cornerSubspace_iff_mul_eq hp hp).2 ⟨?_, ?_⟩
    · rw [← h1, ← mul_assoc, hpq]
    · rw [← h2, mul_assoc, h]
  · have hmem : p ∈ cornerSubspace q q := heq ▸
      (mem_cornerSubspace_iff_mul_eq hp hp).2 ⟨hp.isIdempotentElem.eq, hp.isIdempotentElem.eq⟩
    exact h.symm.trans ((mem_cornerSubspace_iff_mul_eq hq hq).1 hmem).1

/-- A non-zero projection dominates a minimal projection. -/
theorem exists_isMinimalProjection_le {p : A} (hp : IsStarProjection p) (h0 : p ≠ 0) :
    ∃ q, IsMinimalProjection q ∧ q * p = q := by
  induction hn : finrank ℂ (cornerSubspace p p) using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hmin : ∀ q, IsStarProjection q → q * p = q → q = 0 ∨ q = p
    · exact ⟨p, ⟨hp, h0, hmin⟩, hp.isIdempotentElem.eq⟩
    · push Not at hmin
      obtain ⟨q, hq, hqp, hq0, hne⟩ := hmin
      obtain ⟨r, hr, hrq⟩ := ih _ (hn ▸ finrank_cornerSubspace_lt hp hq hqp hne) hq hq0 rfl
      exact ⟨r, hr, by rw [← hrq, mul_assoc, hqp]⟩

/-- A projection is a sum of finitely many mutually orthogonal minimal projections. -/
theorem exists_isMinimalProjection_sum_eq {p : A} (hp : IsStarProjection p) :
    ∃ (n : ℕ) (q : Fin n → A), (∀ i, IsMinimalProjection (q i)) ∧
      (∀ i j, i ≠ j → q i * q j = 0) ∧ ∑ i, q i = p := by
  induction hn : finrank ℂ (cornerSubspace p p) using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases h0 : p = 0
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp [h0]⟩
    · obtain ⟨r, hr, hrp⟩ := exists_isMinimalProjection_le hp h0
      have hpr := (mul_eq_right_iff_mul_eq_left hp hr.1).2 hrp
      have hrr := hr.1.isIdempotentElem.eq
      have hp' : IsStarProjection (p - r) :=
        ⟨by simp [IsIdempotentElem, mul_sub, sub_mul, hpr, hrp, hrr, hp.isIdempotentElem.eq],
          hp.isSelfAdjoint.sub hr.1.isSelfAdjoint⟩
      have hlt := finrank_cornerSubspace_lt hp hp'
        (by rw [sub_mul, hp.isIdempotentElem.eq, hrp]) (fun h => hr.2.1 (sub_eq_self.1 h))
      obtain ⟨m, q, hq, horth, hsum⟩ := ih _ (hn ▸ hlt) hp' rfl
      have hle : ∀ i, (p - r) * q i = q i := fun i => by
        rw [← hsum, Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => horth j i hj) (by simp),
          (hq i).1.isIdempotentElem.eq]
      have hrq : ∀ i, r * q i = 0 := fun i => by
        rw [← hle i, ← mul_assoc, mul_sub, hrp, hrr, sub_self, zero_mul]
      have hqr : ∀ i, q i * r = 0 := fun i => by
        simpa [hr.1.isSelfAdjoint.star_eq, (hq i).1.isSelfAdjoint.star_eq] using
          congrArg star (hrq i)
      refine ⟨m + 1, Fin.cons r q, fun i => ?_, fun i j hij => ?_, ?_⟩
      · exact Fin.cases hr hq i
      · induction i using Fin.cases <;> induction j using Fin.cases
        · exact absurd rfl hij
        · simpa using hrq _
        · simpa using hqr _
        · simpa using horth _ _ (fun h => hij (by rw [h]))
      · rw [Fin.sum_cons, hsum, add_sub_cancel]

variable [StarModule ℂ A] {φ : A →ₗ[ℂ] ℂ}

/-- A right ideal contains a projection that acts on it as a left unit. -/
theorem exists_isStarProjection_mem (hφ : ∀ x, x ≠ 0 → 0 < φ (star x * x)) (R : Submodule ℂ A)
    (hR : ∀ z ∈ R, ∀ a, z * a ∈ R) :
    ∃ e ∈ R, IsStarProjection e ∧ ∀ z ∈ R, e * z = z := by
  let T : R →ₗ[ℝ] (R →ₗ[ℂ] ℂ) :=
    { toFun := fun e => φ.comp ((LinearMap.mulLeft ℂ (star (e : A))).comp R.subtype)
      map_add' := fun e e' => by ext z; simp [add_mul]
      map_smul' := fun c e => by
        ext z
        simp [← Complex.coe_smul, Complex.conj_ofReal] }
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun e he => by
    by_contra hne
    have := LinearMap.congr_fun he e
    exact (hφ e fun h => hne (Subtype.ext h)).ne' this
  have hdim : finrank ℝ R = finrank ℝ (R →ₗ[ℂ] ℂ) := by
    rw [finrank_real_of_complex, finrank_real_of_complex, Subspace.dual_finrank_eq]
  have : FiniteDimensional ℝ R := FiniteDimensional.trans ℝ ℂ R
  have : FiniteDimensional ℝ (R →ₗ[ℂ] ℂ) := FiniteDimensional.trans ℝ ℂ _
  obtain ⟨⟨e, heR⟩, he⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hT (φ.comp R.subtype)
  have key : ∀ z ∈ R, star e * z = z := fun z hz => by
    by_contra hne
    let w := star e * z - z
    have hw : star (star w) * star w = star e * (z * star w) - z * star w := by
      simp [w, sub_mul, mul_assoc]
    have h1 : φ (star e * (z * star w)) = φ (z * star w) :=
      LinearMap.congr_fun he ⟨_, hR z hz (star w)⟩
    have h2 := hφ (star w) (fun h => sub_ne_zero.2 hne (star_eq_zero.1 h))
    rw [hw, map_sub, h1, sub_self] at h2
    exact lt_irrefl _ h2
  have hsa : star e = e := by
    have := congrArg star (key e heR)
    rw [star_mul, star_star, key e heR] at this
    exact this.symm
  exact ⟨e, heR, ⟨show e * e = e by simpa [hsa] using key e heR, hsa⟩,
    fun z hz => by simpa [hsa] using key z hz⟩

namespace IsMinimalProjection

variable {q s : A}

theorem exists_mul_eq (hφ : ∀ x, x ≠ 0 → 0 < φ (star x * x)) (hq : IsMinimalProjection q)
    {y : A} (h : q * y = y) (hy : y ≠ 0) : ∃ b, y * b = q := by
  obtain ⟨e, ⟨b, hb⟩, he, hfix⟩ := exists_isStarProjection_mem hφ
    (LinearMap.range (LinearMap.mulLeft ℂ y)) (by
      rintro _ ⟨a, rfl⟩ a'
      exact ⟨a * a', by simp [mul_assoc]⟩)
  simp only [LinearMap.mulLeft_apply] at hb
  have hey : e * y = y := hfix y ⟨1, by simp⟩
  have hqe : q * e = e := by rw [← hb, ← mul_assoc, h]
  rcases hq.2.2 e he ((mul_eq_right_iff_mul_eq_left hq.1 he).1 hqe) with h0 | h0
  · exact absurd (by simpa [h0] using hey.symm) hy
  · exact ⟨b, hb.trans h0⟩

/-- The corner of a minimal projection consists of scalars. -/
theorem exists_mul_mul_eq_smul (hφ : ∀ x, x ≠ 0 → 0 < φ (star x * x))
    (hq : IsMinimalProjection q) (x : A) : ∃ c : ℂ, q * x * q = c • q := by
  have hqq : q * q = q := hq.1.isIdempotentElem.eq
  let y := q * x * q
  have hy : q * y = y ∧ y * q = y := ⟨by simp [y, ← mul_assoc, hqq], by simp [y, mul_assoc, hqq]⟩
  let L : cornerSubspace q q →ₗ[ℂ] cornerSubspace q q :=
    ((LinearMap.mulLeft ℂ y).comp (cornerSubspace q q).subtype).codRestrict _ fun z =>
      (mem_cornerSubspace_iff_mul_eq hq.1 hq.1).2
        ⟨by simp [← mul_assoc, hy.1],
          by simp [mul_assoc, ((mem_cornerSubspace_iff_mul_eq hq.1 hq.1).1 z.2).2]⟩
  have : Nontrivial (cornerSubspace q q) :=
    ⟨⟨q, (mem_cornerSubspace_iff_mul_eq hq.1 hq.1).2 ⟨hqq, hqq⟩⟩, 0,
      fun h => hq.2.1 (congrArg Subtype.val h)⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue L
  obtain ⟨⟨z, hz⟩, hz'⟩ := hc.exists_hasEigenvector
  have hzq := (mem_cornerSubspace_iff_mul_eq hq.1 hq.1).1 hz
  have hyz : y * z = c • z := congrArg Subtype.val hz'.apply_eq_smul
  refine ⟨c, sub_eq_zero.1 ?_⟩
  by_contra hne
  let y' := y - c • q
  have hy' : y' * q = y' := by simp [y', sub_mul, hy.2, hqq]
  obtain ⟨b, hb⟩ := hq.exists_mul_eq hφ (y := star y')
    (by simpa [hq.1.isSelfAdjoint.star_eq] using congrArg star hy')
    (fun h => hne (star_eq_zero.1 h))
  refine hz'.2 (Subtype.ext ?_)
  calc z = star (star y' * b) * z := by rw [hb, hq.1.isSelfAdjoint.star_eq, hzq.1]
    _ = star b * (y' * z) := by simp [mul_assoc]
    _ = 0 := by simp [y', sub_mul, hyz, hzq.1]

/-- A non-zero element with right support in a minimal projection is a multiple of a partial
isometry with that initial projection. -/
theorem exists_smul_partialIsometry (hφ : ∀ x, x ≠ 0 → 0 < φ (star x * x))
    (hq : IsMinimalProjection q) {y : A} (h : y * q = y) (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ star ((r : ℂ) • y) * ((r : ℂ) • y) = q := by
  have hqy : q * star y = star y := by
    simpa [hq.1.isSelfAdjoint.star_eq] using congrArg star h
  obtain ⟨c, hc⟩ := hq.exists_mul_mul_eq_smul hφ (star y * y)
  rw [show q * (star y * y) * q = (q * star y) * (y * q) by noncomm_ring, hqy, h] at hc
  have h1 : 0 < c * φ q := by simpa [hc] using hφ y hy
  have h2 : 0 < φ q := by
    simpa [hq.1.isSelfAdjoint.star_eq, hq.1.isIdempotentElem.eq] using hφ q hq.2.1
  have hc0 : 0 < c := by
    obtain ⟨h2re, h2im⟩ := Complex.pos_iff.1 h2
    obtain ⟨h1re, h1im⟩ := Complex.pos_iff.1 h1
    rw [Complex.mul_re, ← h2im, mul_zero, sub_zero] at h1re
    rw [Complex.mul_im, ← h2im, mul_zero, zero_add] at h1im
    exact Complex.pos_iff.2 ⟨pos_of_mul_pos_left h1re h2re.le,
      ((mul_eq_zero.1 h1im.symm).resolve_right h2re.ne').symm⟩
  obtain ⟨hcre, hcim⟩ := Complex.pos_iff.1 hc0
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = c := ⟨c.re, Complex.ext rfl (by simp [hcim])⟩
  rw [Complex.ofReal_re] at hcre
  refine ⟨(Real.sqrt t)⁻¹, by positivity, ?_⟩
  rw [star_smul, smul_mul_smul_comm, hc, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hcre.le,
    inv_mul_cancel₀ hcre.ne', Complex.ofReal_one, one_smul]

/-- Minimal projections with a non-zero corner between them are equivalent. -/
theorem exists_partialIsometry_of_ne_zero (hφ : ∀ x, x ≠ 0 → 0 < φ (star x * x))
    (hq : IsMinimalProjection q) (hs : IsMinimalProjection s) {x : A} (h : s * x * q ≠ 0) :
    ∃ v, star v * v = q ∧ v * star v = s := by
  let y := s * x * q
  obtain ⟨r, -, hv⟩ := hq.exists_smul_partialIsometry hφ (y := y)
    (by simp [y, mul_assoc, hq.1.isIdempotentElem.eq]) h
  let v := (r : ℂ) • y
  have hsv : s * v = v := by simp [v, y, ← mul_assoc, hs.1.isIdempotentElem.eq]
  have hvq : v * q = v := by simp [v, y, mul_assoc, hq.1.isIdempotentElem.eq]
  refine ⟨v, hv, ?_⟩
  have hproj : IsStarProjection (v * star v) := by
    refine ⟨?_, by simp [IsSelfAdjoint]⟩
    show v * star v * (v * star v) = v * star v
    rw [show v * star v * (v * star v) = v * (star v * v) * star v by noncomm_ring, hv, hvq]
  have hle : s * (v * star v) = v * star v := by rw [← mul_assoc, hsv]
  rcases hs.2.2 _ hproj ((mul_eq_right_iff_mul_eq_left hs.1 hproj).1 hle) with h0 | h0
  · exfalso
    have hv0 : v * (star v * v) = 0 := by rw [← mul_assoc, h0, zero_mul]
    rw [hv, hvq] at hv0
    exact hq.2.1 (by rw [← hv]; show star v * v = 0; simp [hv0])
  · exact h0

open scoped Classical in
/-- The corner between two minimal projections is a line if they are equivalent, and zero
otherwise. -/
theorem finrank_cornerSubspace (hφ : ∀ x, x ≠ 0 → 0 < φ (star x * x))
    (hq : IsMinimalProjection q) (hs : IsMinimalProjection s) :
    finrank ℂ (cornerSubspace q s) =
      if ∃ v, star v * v = q ∧ v * star v = s then 1 else 0 := by
  split_ifs with h
  · obtain ⟨v, hv, hv'⟩ := h
    rw [finrank_cornerSubspace_eq (v := v) (w := s) hq.1 hs.1 hs.1 hs.1 hv hv'
      (by rw [hs.1.isSelfAdjoint.star_eq, hs.1.isIdempotentElem.eq])
      (by rw [hs.1.isSelfAdjoint.star_eq, hs.1.isIdempotentElem.eq])]
    have hspan : cornerSubspace s s = Submodule.span ℂ {s} := by
      refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
        ((mem_cornerSubspace_iff_mul_eq hs.1 hs.1).2
          ⟨hs.1.isIdempotentElem.eq, hs.1.isIdempotentElem.eq⟩))
      obtain ⟨h1, h2⟩ := (mem_cornerSubspace_iff_mul_eq hs.1 hs.1).1 hx
      obtain ⟨c, hc⟩ := hs.exists_mul_mul_eq_smul hφ x
      rw [h1, h2] at hc
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    rw [hspan, finrank_span_singleton hs.2.1]
  · rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := mem_cornerSubspace_iff.1 hx
    by_contra hne
    obtain ⟨v, hv, hv'⟩ := hs.exists_partialIsometry_of_ne_zero hφ hq
      (x := y) (by rwa [mul_assoc])
    exact h ⟨star v, by rwa [star_star], by rwa [star_star]⟩

end IsMinimalProjection

/-- Finitely many minimal projections represent every class of minimal projections exactly
once. -/
theorem exists_minimalProjection_representatives (hφ : ∀ x, x ≠ 0 → 0 < φ (star x * x)) :
    ∃ S : Finset A, (∀ s ∈ S, IsMinimalProjection s) ∧
      ∀ q, IsMinimalProjection q → ∃! s, s ∈ S ∧ ∃ v, star v * v = q ∧ v * star v = s := by
  classical
  let P : Finset A → Prop := fun S => (∀ s ∈ S, IsMinimalProjection s) ∧
    ∀ s ∈ S, ∀ t ∈ S, (∃ v, star v * v = s ∧ v * star v = t) → s = t
  have hbound : ∀ S, P S → S.card ≤ finrank ℂ A := by
    intro S hS
    have hli : LinearIndependent ℂ (fun s : S => (s : A)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : ∀ j, j ≠ i → (i : A) * j = 0 := fun j hj => by
        by_contra hne
        obtain ⟨v, hv, hv'⟩ := (hS.1 j j.2).exists_partialIsometry_of_ne_zero hφ (hS.1 i i.2)
          (x := (1 : A)) (by simpa using hne)
        exact hj (Subtype.ext (hS.2 j j.2 i i.2 ⟨v, hv, hv'⟩))
      have := congrArg (fun a => (i : A) * a) hg
      simp only [Finset.mul_sum, mul_smul_comm, mul_zero] at this
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [h0 j hj]) (by simp),
        (hS.1 i i.2).1.isIdempotentElem.eq, smul_eq_zero] at this
      exact this.resolve_right (hS.1 i i.2).2.1
    simpa using hli.fintype_card_le_finrank
  let N := Nat.findGreatest (fun n => ∃ S, P S ∧ S.card = n) (finrank ℂ A)
  obtain ⟨S, hS, hcard⟩ : ∃ S, P S ∧ S.card = N :=
    Nat.findGreatest_spec (P := fun n => ∃ S, P S ∧ S.card = n) (m := 0) (Nat.zero_le _)
      ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  refine ⟨S, hS.1, fun q hq => ?_⟩
  have hex : ∃ s ∈ S, ∃ v, star v * v = q ∧ v * star v = s := by
    by_contra hne
    push Not at hne
    have hqS : q ∉ S := fun h => hne q h q
      (by rw [hq.1.isSelfAdjoint.star_eq, hq.1.isIdempotentElem.eq])
      (by rw [hq.1.isSelfAdjoint.star_eq, hq.1.isIdempotentElem.eq])
    have hP : P (insert q S) := by
      refine ⟨by simpa [hq] using hS.1, fun s hs t ht ⟨v, hv, hv'⟩ => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs' <;>
        rcases Finset.mem_insert.1 ht with rfl | ht'
      · rfl
      · exact absurd hv' (hne t ht' v hv)
      · exact absurd (show star v * star (star v) = s by rwa [star_star])
          (hne s hs' (star v) (by rwa [star_star]))
      · exact hS.2 s hs' t ht' ⟨v, hv, hv'⟩
    have := Nat.le_findGreatest (P := fun n => ∃ S, P S ∧ S.card = n) (hbound _ hP) ⟨_, hP, rfl⟩
    rw [Finset.card_insert_of_notMem hqS] at this
    omega
  obtain ⟨s, hs, v, hv, hv'⟩ := hex
  refine ⟨s, ⟨hs, v, hv, hv'⟩, fun t ⟨ht, w, hw, hw'⟩ => ?_⟩
  obtain ⟨v, hv, hv', hvq, -⟩ := exists_supported_partialIsometry hq.1 (hS.1 s hs).1 hv hv'
  obtain ⟨w, hw, hw', hwq, -⟩ := exists_supported_partialIsometry hq.1 (hS.1 t ht).1 hw hw'
  refine hS.2 t ht s hs ⟨v * star w, ?_, ?_⟩
  · rw [star_mul, star_star, show w * star v * (v * star w) = w * (star v * v) * star w by
      noncomm_ring, hv, hwq, hw']
  · rw [star_mul, star_star, show v * star w * (w * star v) = v * (star w * w) * star v by
      noncomm_ring, hw, hvq, hv']

omit [StarModule ℂ A] in
/-- Corners add along an orthogonal sum of projections. -/
theorem finrank_cornerSubspace_add {q q' s : A} (hq : IsStarProjection q)
    (hq' : IsStarProjection q') (h : q * q' = 0) (hs : IsStarProjection s) :
    finrank ℂ (cornerSubspace (q + q') s) =
      finrank ℂ (cornerSubspace q s) + finrank ℂ (cornerSubspace q' s) := by
  have h' : q' * q = 0 := by
    simpa [hq.isSelfAdjoint.star_eq, hq'.isSelfAdjoint.star_eq] using congrArg star h
  have hsup : cornerSubspace (q + q') s = cornerSubspace q s ⊔ cornerSubspace q' s := by
    refine le_antisymm (fun x hx => ?_) (sup_le ?_ ?_)
    · obtain ⟨y, rfl⟩ := mem_cornerSubspace_iff.1 hx
      rw [add_mul]
      exact Submodule.add_mem_sup (mem_cornerSubspace_iff.2 ⟨y, rfl⟩)
        (mem_cornerSubspace_iff.2 ⟨y, rfl⟩)
    · intro x hx
      obtain ⟨y, rfl⟩ := mem_cornerSubspace_iff.1 hx
      exact mem_cornerSubspace_iff.2 ⟨q * y, by
        rw [mul_assoc, add_mul, ← mul_assoc q q, hq.isIdempotentElem.eq, ← mul_assoc q' q, h',
          zero_mul, add_zero]⟩
    · intro x hx
      obtain ⟨y, rfl⟩ := mem_cornerSubspace_iff.1 hx
      exact mem_cornerSubspace_iff.2 ⟨q' * y, by
        rw [mul_assoc, add_mul, ← mul_assoc q q', h, zero_mul, zero_add, ← mul_assoc q' q',
          hq'.isIdempotentElem.eq]⟩
  have hinf : cornerSubspace q s ⊓ cornerSubspace q' s = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨hx, hx'⟩ := Submodule.mem_inf.1 hx
    rw [← ((mem_cornerSubspace_iff_mul_eq hq hs).1 hx).1,
      ← ((mem_cornerSubspace_iff_mul_eq hq' hs).1 hx').1, ← mul_assoc, h, zero_mul]
  have := Submodule.finrank_sup_add_finrank_inf_eq (cornerSubspace q s) (cornerSubspace q' s)
  rw [hinf, finrank_bot, add_zero, ← hsup] at this
  exact this

omit [StarModule ℂ A] in
/-- Corners add along a finite orthogonal sum of projections. -/
theorem finrank_cornerSubspace_sum {J : Type*} [Fintype J] {R : J → A}
    (hR : ∀ j, IsStarProjection (R j)) (hort : ∀ i j, i ≠ j → R i * R j = 0) {s : A}
    (hs : IsStarProjection s) :
    finrank ℂ (cornerSubspace (∑ j, R j) s) = ∑ j, finrank ℂ (cornerSubspace (R j) s) := by
  classical
  suffices h : ∀ t : Finset J, IsStarProjection (∑ j ∈ t, R j) ∧
      finrank ℂ (cornerSubspace (∑ j ∈ t, R j) s) =
        ∑ j ∈ t, finrank ℂ (cornerSubspace (R j) s) from (h Finset.univ).2
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have hz : cornerSubspace (0 : A) s = ⊥ := by simp [cornerSubspace]
    refine ⟨by simp [IsStarProjection.zero], ?_⟩
    rw [Finset.sum_empty, Finset.sum_empty, hz, finrank_bot]
  | insert a t ha ih =>
    have h0 : R a * ∑ j ∈ t, R j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => hort a j fun h => ha (h ▸ hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(hR a).add ih.1 h0, by rw [finrank_cornerSubspace_add (hR a) ih.1 h0 hs, ih.2]⟩

/-- The trace of a projection is the sum of the traces of the representatives of the minimal
projections, weighted by the dimensions of the corners. -/
theorem trace_eq_sum_finrank_cornerSubspace (hφ : ∀ x, x ≠ 0 → 0 < φ (star x * x))
    (htr : ∀ x y, φ (x * y) = φ (y * x)) {S : Finset A} (hSmin : ∀ s ∈ S, IsMinimalProjection s)
    (hS : ∀ q, IsMinimalProjection q → ∃! s, s ∈ S ∧ ∃ v, star v * v = q ∧ v * star v = s)
    {p : A} (hp : IsStarProjection p) :
    φ p = ∑ s ∈ S, (finrank ℂ (cornerSubspace p s) : ℂ) * φ s := by
  classical
  induction hn : finrank ℂ (cornerSubspace p p) using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases h0 : p = 0
    · subst h0
      have hz : ∀ s : A, cornerSubspace (0 : A) s = ⊥ := fun s => by simp [cornerSubspace]
      rw [map_zero, Finset.sum_eq_zero fun s _ => ?_]
      rw [hz, finrank_bot, Nat.cast_zero, zero_mul]
    · obtain ⟨q, hq, hqp⟩ := exists_isMinimalProjection_le hp h0
      have hpq := (mul_eq_right_iff_mul_eq_left hp hq.1).2 hqp
      have hqq := hq.1.isIdempotentElem.eq
      have hp' : IsStarProjection (p - q) :=
        ⟨by simp [IsIdempotentElem, mul_sub, sub_mul, hpq, hqp, hqq, hp.isIdempotentElem.eq],
          hp.isSelfAdjoint.sub hq.1.isSelfAdjoint⟩
      have hlt := finrank_cornerSubspace_lt hp hp'
        (by rw [sub_mul, hp.isIdempotentElem.eq, hqp]) (fun h => hq.2.1 (sub_eq_self.1 h))
      have hih := ih _ (hn ▸ hlt) hp' rfl
      have hadd : ∀ s ∈ S, finrank ℂ (cornerSubspace p s) =
          finrank ℂ (cornerSubspace q s) + finrank ℂ (cornerSubspace (p - q) s) := fun s hs => by
        have h := finrank_cornerSubspace_add hq.1 hp' (by rw [mul_sub, hqp, hqq, sub_self])
          (hSmin s hs).1
        rwa [add_sub_cancel] at h
      obtain ⟨t, ⟨ht, v, hv, hv'⟩, huniq⟩ := hS q hq
      have hqsum : ∑ s ∈ S, (finrank ℂ (cornerSubspace q s) : ℂ) * φ s = φ q := by
        rw [Finset.sum_eq_single t (fun s hs hst => ?_) (fun h => absurd ht h),
          hq.finrank_cornerSubspace hφ (hSmin t ht), if_pos ⟨v, hv, hv'⟩, Nat.cast_one, one_mul,
          ← hv, ← hv', htr]
        rw [hq.finrank_cornerSubspace hφ (hSmin s hs),
          if_neg fun ⟨w, hw⟩ => hst (huniq s ⟨hs, w, hw⟩), Nat.cast_zero, zero_mul]
      rw [Finset.sum_congr rfl fun s hs => by rw [hadd s hs, Nat.cast_add, add_mul],
        Finset.sum_add_distrib, hqsum, ← hih, map_sub, add_sub_cancel]

end FiniteDimensional

end Canon.Subfactor

end
