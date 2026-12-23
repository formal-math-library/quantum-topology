import Canon.Hyperbolic.CuspShape.Sanity
import Canon.Lemmas.Hyperbolic.CuspSlope
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Lemmas.Links3.Hyperbolic.NormalisedCusp
import Canon.Published3.Hyperbolic.NormalisedCusp
import Canon.Published3.Hyperbolic.TranslationLattice.Sanity

/-!
# Tests of normalised cusps

* In terms of matrix entries: the translations by `1` and `τ` belong to the group up to sign, and
  the elements with lower left entry `0` have the diagonal `1, 1` or `-1, -1` and an upper right
  entry in the lattice.
* Infinity is a parabolic fixed point, and the group determines `τ` up to sign and up to the
  addition of an integer.
* A cusp of a complete hyperbolic 3-manifold, of shape `α`, is normalised by a suitable coordinate,
  with `τ = α`.
* The matrices of the Picard group that are congruent to `(1 *; 0 1)` modulo `2 + i` form a group
  with a normalised cusp for `τ = i`.
* The Picard group itself has none, as it contains a quarter turn about `0`; nor has its congruence
  subgroup of level `2 + i`, which has a cusp at infinity but does not contain the translation by
  `1`, nor the modular group `SL(2, ℤ)`, whose cusp has rank one.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic Matrix
open scoped MatrixGroups OnePoint

variable {Γ : Subgroup SL(2, ℂ)} {τ : ℂ}

/-- Property. In terms of matrix entries: the matrices `(1 1; 0 1)` and `(1 τ; 0 1)` lie in the
group up to sign, and every matrix `(a b; 0 d)` in the group has `a = d = 1` or `a = d = -1`, and
`b` in the lattice. -/
theorem hasNormalisedCusp_iff : HasNormalisedCusp Γ τ ↔ τ.im ≠ 0 ∧
    (translationMatrix 1 ∈ Γ ∨ -translationMatrix 1 ∈ Γ) ∧
    (translationMatrix τ ∈ Γ ∨ -translationMatrix τ ∈ Γ) ∧
    ∀ g ∈ Γ, g 1 0 = 0 → (g 0 0 = 1 ∧ g 1 1 = 1 ∨ g 0 0 = -1 ∧ g 1 1 = -1) ∧
      g 0 1 ∈ AddSubgroup.closure {1, τ} :=
  hasNormalisedCusp_iff_entries

/-- Property. Infinity is a parabolic fixed point of the group. -/
theorem HasNormalisedCusp.isParabolicFixedPoint (h : HasNormalisedCusp Γ τ) :
    IsParabolicFixedPoint (Γ.map moebius) ∞ := by
  refine ⟨translationMatrix 1, ?_, (isParabolic_iff_of_upperTriangular rfl).2 ⟨rfl, one_ne_zero⟩,
    moebiusAtInfinity_infty_eq_iff.2 rfl⟩
  rcases (hasNormalisedCusp_iff.1 h).2.1 with h' | h'
  exacts [⟨_, h', rfl⟩, ⟨_, h', moebius_neg _⟩]

/-- Property. The group determines `τ` up to sign and up to the addition of an integer. -/
theorem HasNormalisedCusp.iff_of_hasNormalisedCusp (h : HasNormalisedCusp Γ τ) {τ' : ℂ} :
    HasNormalisedCusp Γ τ' ↔ ∃ n : ℤ, τ' = τ + n ∨ τ' = -τ + n := by
  constructor
  · intro h'
    have e := h.translationLattice_eq.symm.trans h'.translationLattice_eq
    obtain ⟨a, b, hab⟩ := AddSubgroup.mem_closure_pair.1
      (e ▸ AddSubgroup.subset_closure (by simp) : τ' ∈ AddSubgroup.closure {1, τ})
    obtain ⟨c, d, hcd⟩ := AddSubgroup.mem_closure_pair.1
      (e ▸ AddSubgroup.subset_closure (by simp) : τ ∈ AddSubgroup.closure {1, τ'})
    have h1 := congrArg Complex.im hab
    have h2 := congrArg Complex.im hcd
    simp only [zsmul_eq_mul, mul_one, Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im,
      Complex.intCast_re, zero_mul, add_zero] at h1 h2
    have h3 : (d : ℝ) * b = 1 := by
      refine mul_right_cancel₀ h.im_ne_zero ?_
      rw [mul_assoc, h1, h2, one_mul]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' (by exact_mod_cast h3 : d * b = 1) with h4 | h4
    · exact ⟨a, .inl (by simp [← hab, h4.2, add_comm])⟩
    · exact ⟨a, .inr (by simp [← hab, h4.2, add_comm])⟩
  · have key {τ' : ℂ} (h1 : τ' ∈ AddSubgroup.closure {1, τ})
        (h2 : τ ∈ AddSubgroup.closure {1, τ'}) (h3 : τ'.im ≠ 0) : HasNormalisedCusp Γ τ' := by
      refine ⟨h3, h.translationLattice_eq.trans (le_antisymm ?_ ?_), h.exists_shift⟩ <;>
        refine (AddSubgroup.closure_le _).2 ?_
      · rintro _ (rfl | rfl)
        exacts [AddSubgroup.subset_closure (by simp), h2]
      · rintro _ (rfl | rfl)
        exacts [AddSubgroup.subset_closure (by simp), h1]
    have him := h.im_ne_zero
    rintro ⟨n, rfl | rfl⟩ <;> refine key ?_ ?_ (by simpa) <;> rw [AddSubgroup.mem_closure_pair]
    · exact ⟨n, 1, by simp [add_comm]⟩
    · exact ⟨-n, 1, by simp⟩
    · exact ⟨n, -1, by simp [add_comm]⟩
    · exact ⟨n, -1, by simp⟩

/-- Property. If `α` is a shape of a cusp of a complete hyperbolic 3-manifold, then the group of
the manifold, in a suitable coordinate `g` of hyperbolic space, has a normalised cusp with
`τ = α`. -/
theorem exists_hasNormalisedCusp_of_isCuspShape {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {C : Set X} {α : ℂ} (h : S.IsCuspShape C α) :
    ∃ g : SL(2, ℂ), HasNormalisedCusp
      (S.Γ.comap (moebius.comp (MulAut.conj g).toMonoidHom)) α := by
  have hα := CuspShapeSanity.im_ne_zero_of_isCuspShape h
  obtain ⟨g₀, hg₀, -, g, t, γ₁, γ₂, hB, h1, h2, hΓ⟩ := h
  have hmem (A : SL(2, ℂ)) : A ∈ S.Γ.comap (moebius.comp (MulAut.conj g).toMonoidHom) ↔
      moebius g * moebius A * (moebius g)⁻¹ ∈ S.Γ := by
    simp [Subgroup.mem_comap]
  refine ⟨g, hasNormalisedCusp_iff.2 ⟨hα, .inl ((hmem _).2 ?_), .inl ((hmem _).2 ?_),
    fun A hA h0 => ?_⟩⟩
  · rw [moebius_translationMatrix, ← eq_conj_translation h1]
    exact ((hΓ γ₁).2 (Subgroup.subset_closure (by simp))).1
  · rw [moebius_translationMatrix, ← eq_conj_translation h2]
    exact ((hΓ γ₂).2 (Subgroup.subset_closure (by simp))).1
  rw [hmem] at hA
  set γ := moebius g * moebius A * (moebius g)⁻¹ with hγ
  have hmaps (p : UpperHalfSpace) : γ (g • p) = g • A • p := by
    show moebius g (moebius A ((moebius g)⁻¹ (moebius g p))) = _
    rw [show (moebius g)⁻¹ (moebius g p) = p from (moebius g).symm_apply_apply p]
    rfl
  have hstab : γ '' closedHoroball g₀ = closedHoroball g₀ := by
    refine (hg₀.1 γ hA).resolve_right fun hd => ?_
    have hn : 0 < Complex.normSq (A 1 1) := Complex.normSq_pos.2 fun h11 => by
      have := HalfSpaceAux.det_entries A
      simp [h0, h11] at this
    have hs : 0 < (|t| + 1) * (1 + Complex.normSq (A 1 1)) := by positivity
    have ht : t ≤ |t| + 1 := (le_abs_self t).trans (lt_add_one _).le
    let p := UpperHalfSpace.mk 0 _ hs
    rw [hB] at hd
    refine Set.disjoint_left.1 hd ⟨g • p, ⟨p, ht.trans ?_, rfl⟩, hmaps p⟩ ⟨A • p, ht.trans ?_, rfl⟩
    · exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hn.le)
    · rw [smul_t_eq, h0]
      simp only [zero_mul, zero_add, map_zero, add_zero]
      rw [le_div_iff₀ hn]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  obtain ⟨x, y, hxy⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow h1 h2).1 ((hΓ γ).1 ⟨hA, hstab⟩)
  rw [zpow_mul_zpow_eq_conj_translation h1 h2, hγ, mul_left_inj, mul_right_inj,
    ← moebius_translationMatrix] at hxy
  have hL : x * 1 + y * α ∈ AddSubgroup.closure {1, α} :=
    AddSubgroup.mem_closure_pair.2 ⟨x, y, by simp⟩
  rcases eq_or_eq_neg_of_moebius_eq hxy.symm with rfl | rfl
  exacts [⟨.inl ⟨rfl, rfl⟩, hL⟩, ⟨.inr ⟨rfl, rfl⟩, neg_mem hL⟩]

/-- The matrices of the Picard group `SL(2, ℤ[i])` that are congruent to `(1 *; 0 1)` modulo
`2 + i`. -/
def picardGammaOne : Subgroup (SpecialLinearGroup (Fin 2) GaussianInt) where
  carrier := {A | Picard.red5 (A 0 0) = 1 ∧ Picard.red5 (A 1 0) = 0}
  one_mem' := ⟨map_one _, map_zero _⟩
  mul_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    simp [mul_apply, Fin.sum_univ_two, hA, hA', hB, hB']
  inv_mem' := by
    rintro A ⟨hA, hA'⟩
    have h := congrArg Picard.red5 A.det_coe
    rw [det_fin_two, map_sub, map_mul, map_mul, hA, hA', one_mul, mul_zero, sub_zero, map_one] at h
    simp [adjugate_fin_two, h, hA']

/-- Example. This group of matrices has a normalised cusp with `τ = i`. -/
theorem hasNormalisedCusp_picardGammaOne :
    HasNormalisedCusp (picardGammaOne.map Picard.toSL) Complex.I := by
  have htrans (b : GaussianInt) :
      translationMatrix b ∈ picardGammaOne.map Picard.toSL := by
    refine ⟨⟨!![1, b; 0, 1], by simp⟩, ⟨map_one _, map_zero _⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    exacts [map_one GaussianInt.toComplex, rfl, map_zero GaussianInt.toComplex,
      map_one GaussianInt.toComplex]
  refine hasNormalisedCusp_iff.2 ⟨by simp, .inl (by simpa using htrans 1),
    .inl (by simpa [GaussianInt.toComplex_def] using htrans ⟨0, 1⟩), ?_⟩
  rintro _ ⟨A, ⟨hA, -⟩, rfl⟩ h0
  have h10 : A 1 0 = 0 := GaussianInt.toComplex_eq_zero.1 h0
  have hdet := A.det_coe
  rw [det_fin_two, h10, mul_zero, sub_zero] at hdet
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide) _).2 (IsUnit.of_mul_eq_one _ hdet)
  rw [Zsqrtd.norm_def] at hn
  rw [Picard.red5_apply] at hA
  have h3 : (A 0 0).re ≤ 1 := by nlinarith [mul_self_nonneg (A 0 0).im]
  have h4 : -1 ≤ (A 0 0).re := by nlinarith [mul_self_nonneg (A 0 0).im]
  have h5 : (A 0 0).im ≤ 1 := by nlinarith [mul_self_nonneg (A 0 0).re]
  have h6 : -1 ≤ (A 0 0).im := by nlinarith [mul_self_nonneg (A 0 0).re]
  have h7 : (A 0 0).re = 1 ∧ (A 0 0).im = 0 := by
    generalize (A 0 0).re = x at *
    generalize (A 0 0).im = y at *
    interval_cases x <;> interval_cases y <;> revert hn hA <;> decide
  replace h7 : A 0 0 = 1 := Zsqrtd.ext h7.1 h7.2
  refine ⟨.inl ⟨?_, ?_⟩, AddSubgroup.mem_closure_pair.2 ⟨(A 0 1).re, (A 0 1).im, ?_⟩⟩
  · exact (congrArg GaussianInt.toComplex h7).trans (map_one _)
  · rw [h7, one_mul] at hdet
    exact (congrArg GaussianInt.toComplex hdet).trans (map_one _)
  · rw [zsmul_one, zsmul_eq_mul]
    exact (GaussianInt.toComplex_def _).symm

/-- Non-example. The modular group `SL(2, ℤ)` has no normalised cusp: its cusp has rank one, the
translations being those by integers. -/
theorem not_hasNormalisedCusp_modularGroup :
    ¬ HasNormalisedCusp (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)).range τ := by
  intro h
  refine h.im_ne_zero ?_
  rcases (hasNormalisedCusp_iff.1 h).2.2.1 with ⟨A, hA⟩ | ⟨A, hA⟩
  · exact (congrArg (fun g : SL(2, ℂ) => (g 0 1).im) hA).symm.trans (Complex.intCast_im (A 0 1))
  · exact neg_eq_zero.1 ((congrArg (fun g : SL(2, ℂ) => (g 0 1).im) hA).symm.trans
      (Complex.intCast_im (A 0 1)))

/-- Non-example. The Picard group `SL(2, ℤ[i])` has no normalised cusp: the matrix `(i 0; 0 -i)`,
which acts as `z ↦ -z`, fixes infinity without being a translation. -/
theorem not_hasNormalisedCusp_picard : ¬ HasNormalisedCusp Picard.toSL.range τ := by
  intro h
  have := (hasNormalisedCusp_iff.1 h).2.2.2 _ ⟨⟨!![⟨0, 1⟩, 0; 0, ⟨0, -1⟩], by decide⟩, rfl⟩
    (map_zero GaussianInt.toComplex)
  rcases this.1 with ⟨h1, -⟩ | ⟨h1, -⟩
  · have h2 : GaussianInt.toComplex ⟨0, 1⟩ = GaussianInt.toComplex 1 := h1.trans (map_one _).symm
    exact absurd (GaussianInt.toComplex_inj.1 h2) (by decide)
  · have h2 : GaussianInt.toComplex ⟨0, 1⟩ = GaussianInt.toComplex (-1) := h1.trans (by simp)
    exact absurd (GaussianInt.toComplex_inj.1 h2) (by decide)

/-- Non-example. The congruence subgroup of level `2 + i` of the Picard group has a cusp at
infinity, with the translations by the multiples of `2 + i`, but its lattice is not normalised. -/
theorem not_hasNormalisedCusp_picardGamma :
    ¬ HasNormalisedCusp (Picard.Gamma.map Picard.toSL) τ := by
  intro h
  have key {A : SpecialLinearGroup (Fin 2) GaussianInt} (hA : A ∈ Picard.Gamma) :
      A 0 1 ≠ 1 ∧ A 0 1 ≠ -1 := by
    obtain ⟨c, hc⟩ := ((Picard.mem_Gamma_iff_dvd A).1 hA).2.1
    have h1 := congrArg Zsqrtd.re hc
    have h2 := congrArg Zsqrtd.im hc
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2
    constructor <;> intro h3 <;> simp [h3] at h1 h2 <;> omega
  rcases (hasNormalisedCusp_iff.1 h).2.1 with ⟨A, hA, e⟩ | ⟨A, hA, e⟩
  · exact (key hA).1 (GaussianInt.toComplex_inj.1
      ((congrArg (fun g : SL(2, ℂ) => g 0 1) e).trans (map_one GaussianInt.toComplex).symm))
  · refine (key hA).2 (GaussianInt.toComplex_inj.1
      ((congrArg (fun g : SL(2, ℂ) => g 0 1) e).trans ?_))
    rw [map_neg, map_one]
    rfl

end Published3.Hyperbolic
