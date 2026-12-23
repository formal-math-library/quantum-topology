/-
The group of the positive structure on a complement of the knot 5₂ is that of the glued tetrahedra.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.ParabolicPair
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Representations

/-!
# Identification of the group of the knot `5₂`

Let the Wirtinger group of the closed word of `5₂`, or of its mirror image, map onto the group of
a structure of finite volume that consists of Möbius transformations, a meridian to the
translation by `1` and the upper product along the knot to one by `τ` with `Im τ < 0`.  Finite
volume makes the group non-commutative, so the lift to matrices is one of the parabolic
representations: the group is conjugate to that of the gluing of three tetrahedra, by a Möbius
transformation for the word and by one after the reflection for its mirror image.

## Main results

* `VolumeConjecture.Expansion.FiveTwo.exists_conj_group_word`
* `VolumeConjecture.Expansion.FiveTwo.exists_conj_group_mirror`
* `VolumeConjecture.Expansion.FiveTwo.eq_of_isShape`
-/

open Matrix
open scoped MatrixGroups Real

open Hyperbolic (CompleteStructure UpperHalfSpace moebius translation reflection reflection_inv
  isometryGroupEquiv isometryGroupEquiv_moebius otherGroup otherGroupEquiv
  reflection_mul_moebius_mul_reflection)

open Canon (LinkDiagram)
open Canon.FiveTwo (word IsShape lowerMeridian)
open Canon.UpperHalfSpace3 (translationMatrix toIsometryEquiv)

noncomputable section

namespace VolumeConjecture.Expansion.FiveTwo

/-- The shape of the gluing is unique. -/
theorem eq_of_isShape {q q' : ℂ} (hq : IsShape q) (hq' : IsShape q') : q' = q := by
  have hπ := Real.pi_pos
  have him : ∀ {z : ℂ}, IsShape z → z.im < 0 := fun h =>
    Complex.arg_neg_iff.1 (h.arg_mem.2.trans (by linarith))
  set p := starRingEnd ℂ q
  have hp : p ^ 3 = p ^ 2 - 1 := by simpa [p] using congrArg (starRingEnd ℂ) hq.cube
  have hne : q - p ≠ 0 := fun h => (him hq).ne <| by
    have := congrArg Complex.im (sub_eq_zero.1 h)
    simp [p] at this
    linarith
  have h2 : q ^ 2 + q * p + p ^ 2 = q + p :=
    mul_left_cancel₀ hne (by linear_combination hq.cube - hp)
  have hprod : (q' - q) * (q' - p) * (q' - (1 - q - p)) = 0 := by
    linear_combination hq'.cube - hq.cube + (q - q') * h2
  rcases mul_eq_zero.1 hprod with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (congrArg Complex.im (sub_eq_zero.1 h)) (by
        simp [p]; linarith [him hq, him hq'])
  · exact absurd (congrArg Complex.im (sub_eq_zero.1 h)) (by
      simp [p]; linarith [him hq'])

/-- Along a traversal, the upper product over a period is the product over the visits. -/
theorem upperProduct_minimalPeriod (D : LinkDiagram) (w : ℕ → Fin D.numCrossings × Bool) {N : ℕ}
    (hN : 0 < N)
    (h : (∀ j < N, D.edge ((w j).1, D.outSlot (w j).1 (w j).2) =
        ((w (j + 1)).1, D.inSlot (w (j + 1)).1 (w (j + 1)).2)) ∧
      w N = w 0 ∧ ∀ j, 0 < j → j < N → w j ≠ w 0) :
    D.upperProduct D.arcGen (w 0) (Function.minimalPeriod D.nextVisit (w 0)) =
      ((List.range N).map fun j =>
        D.arcGen ((w (j + 1)).1, 1) ^ D.longitudeExponent (w (j + 1))).reverse.prod := by
  obtain ⟨hstep, hper, hmin⟩ := h
  have hw : ∀ j ≤ N, D.nextVisit^[j] (w 0) = w j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
      show D.visitOfSlot (D.edge ((w j).1, D.outSlot (w j).1 (w j).2)) = _
      rw [hstep j hj, D.visitOfSlot_inSlot]
  have hperiod : Function.minimalPeriod D.nextVisit (w 0) = N := by
    have hle : Function.IsPeriodicPt D.nextVisit N (w 0) := (hw N le_rfl).trans hper
    refine le_antisymm (hle.minimalPeriod_le hN) (not_lt.1 fun hlt => ?_)
    exact hmin _ (hle.minimalPeriod_pos hN) hlt
      ((hw _ hlt.le).symm.trans Function.iterate_minimalPeriod)
  have hprod : ∀ j ≤ N, D.upperProduct D.arcGen (w 0) j = ((List.range j).map fun l =>
      D.arcGen ((w (l + 1)).1, 1) ^ D.longitudeExponent (w (l + 1))).reverse.prod := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [LinkDiagram.upperProduct_succ, hw _ hj, ih (Nat.le_of_succ_le hj)]
      simp [List.range_succ]
  rw [hperiod, hprod N le_rfl]

/-- The powers of a translation. -/
theorem translationMatrix_zpow (v : ℂ) (k : ℤ) :
    translationMatrix v ^ k = translationMatrix (k * v) := by
  let f : Multiplicative ℂ →* SL(2, ℂ) :=
    { toFun := fun z => translationMatrix z.toAdd
      map_one' := Subtype.ext (by simp [translationMatrix, one_fin_two])
      map_mul' := fun a b => Subtype.ext (by
        rw [SpecialLinearGroup.coe_mul]
        simp [translationMatrix, add_comm]) }
  have := map_zpow f (Multiplicative.ofAdd v) k
  rw [← ofAdd_zsmul, zsmul_eq_mul] at this
  exact this.symm

variable {X : Type*} [TopologicalSpace X] {D : LinkDiagram}

/-- A surjection of the group of a knot diagram onto the group of a structure of finite volume
that takes a meridian to the translation by `1` lifts to matrices in the frame of the translation,
with non-commutative image. -/
theorem exists_lift_of_surjective (hK : D.IsKnotDiagram) (S : CompleteStructure X)
    (hS : S.volume ≠ ⊤) (hΓ : ∀ γ ∈ S.Γ, ∃ A, moebius A = γ) (ρ : D.WirtingerGroup →* S.Γ)
    (hρ : Function.Surjective ρ) {x : Fin D.numCrossings × Fin 4} {l : D.WirtingerGroup}
    {a : SL(2, ℂ)} {τ : ℂ}
    (hμ : (ρ (D.arcGen x)).1 = moebius a * translation 1 * (moebius a)⁻¹)
    (hl : (ρ l).1 = moebius a * translation τ * (moebius a)⁻¹) :
    ∃ σ : D.WirtingerGroup →* SL(2, ℂ), σ (D.arcGen x) = translationMatrix 1 ∧
      (∃ b c, ¬ Commute (σ b) (σ c)) ∧
      (∀ k : ℤ, toIsometryEquiv (σ (D.arcGen x ^ k * l)) =
        toIsometryEquiv (translationMatrix (k + τ))) ∧
      otherGroup S.Γ = (σ.range.map toIsometryEquiv).map
        (MulAut.conj (isometryGroupEquiv (moebius a))).toMonoidHom := by
  let Ψ : D.WirtingerGroup →* otherGroup S.Γ := (otherGroupEquiv S.Γ).toMonoidHom.comp ρ
  have hΨ : ∀ w, (Ψ w).1 = isometryGroupEquiv (ρ w).1 := fun w => rfl
  have hT : ∀ v, isometryGroupEquiv (translation v) = toIsometryEquiv (translationMatrix v) :=
    fun v => by
      rw [← Hyperbolic.moebius_translationMatrix, isometryGroupEquiv_moebius]
      rfl
  have hframe : ∀ {w : D.WirtingerGroup} {v : ℂ},
      (ρ w).1 = moebius a * translation v * (moebius a)⁻¹ →
      (Ψ w).1 = toIsometryEquiv (a * translationMatrix v * a⁻¹) := fun {w v} h => by
    rw [hΨ, h, map_mul, map_mul, map_inv, isometryGroupEquiv_moebius, hT, map_mul, map_mul,
      map_inv]
  have hlift : ∀ γ : otherGroup S.Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1 := by
    rintro ⟨_, γ, hγ, rfl⟩
    obtain ⟨A, rfl⟩ := hΓ γ hγ
    exact ⟨A, (isometryGroupEquiv_moebius A).symm⟩
  have hP : ∀ y, ∃ P : SL(2, ℂ), P.1.trace = 2 ∧ toIsometryEquiv P = (Ψ (D.arcGen y)).1 := by
    intro y
    obtain ⟨d, hd⟩ := isConj_iff.1 (D.isWirtingerLabelling_arcGen.isConj hK x y)
    obtain ⟨A, hA⟩ := hlift (Ψ d)
    refine ⟨A * a * translationMatrix 1 * (A * a)⁻¹,
      Canon.UpperHalfSpace3.trace_conj_translationMatrix _ _, ?_⟩
    rw [← hd, map_mul Ψ, map_mul Ψ, map_inv Ψ, Subgroup.coe_mul, Subgroup.coe_mul,
      Subgroup.coe_inv, hframe hμ, ← hA]
    simp only [_root_.mul_inv_rev, map_mul, map_inv]
    group
  obtain ⟨σ₀, hσ₀⟩ := D.exists_lift_of_parabolic Ψ hlift hP
  -- change the sign on the meridians if necessary
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : D.WirtingerGroup →* SL(2, ℂ),
      (∀ w, toIsometryEquiv (σ w) = (Ψ w).1) ∧
        σ (D.arcGen x) = a * translationMatrix 1 * a⁻¹ := by
    rcases Canon.UpperHalfSpace3.eq_or_eq_neg_of_toIsometryEquiv_eq
      ((hσ₀ (D.arcGen x)).trans (hframe hμ)) with h | h
    · exact ⟨σ₀, hσ₀, h⟩
    obtain ⟨ε, hε, hεtriv⟩ := D.exists_signHom
    refine ⟨MonoidHom.mk' (fun w => (ε w : SL(2, ℂ)) * σ₀ w) fun u w => ?_, fun w => ?_, ?_⟩
    · rw [map_mul, map_mul, Subgroup.coe_mul, mul_assoc, mul_assoc]
      congr 1
      rw [← mul_assoc, ← mul_assoc, Subgroup.mem_center_iff.1 (ε w).2 (σ₀ u)]
    · simp [hεtriv, hσ₀]
    · simp [hε, h]
  let σ' : D.WirtingerGroup →* SL(2, ℂ) := (MulAut.conj a⁻¹).toMonoidHom.comp σ
  have hσ' : ∀ w, toIsometryEquiv (σ' w) =
      (isometryGroupEquiv (moebius a))⁻¹ * (Ψ w).1 * isometryGroupEquiv (moebius a) := fun w => by
    rw [isometryGroupEquiv_moebius, ← hσ w, ← map_inv, ← map_mul, ← map_mul]
    simp [σ']
  refine ⟨σ', by simp [σ', hσx, mul_assoc], ?_, fun k => ?_, ?_⟩
  · -- a commutative group has infinite volume
    by_contra! hc
    refine hS (S.volume_eq_top_of_central _ (ρ (D.arcGen x)).2 (fun h1 => ?_) fun g hg => ?_)
    · rw [hμ, mul_inv_eq_one, mul_eq_left] at h1
      have := congrArg UpperHalfSpace.z
        (DFunLike.congr_fun h1 (UpperHalfSpace.mk 0 1 one_pos))
      simp at this
    · obtain ⟨w, hw⟩ := hρ ⟨g, hg⟩
      rw [show g = (ρ w).1 from (congrArg Subtype.val hw).symm]
      refine isometryGroupEquiv.injective ?_
      have h1 := congrArg toIsometryEquiv (hc w (D.arcGen x)).eq
      simp only [map_mul, hσ'] at h1
      rw [map_mul, map_mul, ← hΨ, ← hΨ]
      exact mul_right_cancel (b := isometryGroupEquiv (moebius a))
        (by simpa [mul_assoc] using h1)
  · rw [map_mul σ', map_zpow σ', map_mul toIsometryEquiv, map_zpow toIsometryEquiv,
      show σ' (D.arcGen x) = translationMatrix 1 by simp [σ', hσx, mul_assoc], hσ', hframe hl,
      ← map_zpow, translationMatrix_zpow, isometryGroupEquiv_moebius, ← map_inv,
      ← map_mul, ← map_mul, ← map_mul]
    congr 1
    rw [show a⁻¹ * (a * translationMatrix τ * a⁻¹) * a = translationMatrix τ by group]
    refine Subtype.ext ?_
    rw [SpecialLinearGroup.coe_mul]
    simp [translationMatrix, add_comm]
  · ext γ
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      obtain ⟨w, hw⟩ := hρ ⟨δ, hδ⟩
      refine ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, ?_⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hσ', hΨ, hw]
      group
      rfl
    · rintro ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, rfl⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hσ']
      simp [mul_assoc]

/-- The reflection conjugates the group of the gluing to that of the two meridians with conjugate
entries. -/
theorem conj_reflection_closure (q : ℂ) :
    ((Canon.FiveTwo.gluing q).group.map
        (MulAut.conj (isometryGroupEquiv reflection)).toMonoidHom) =
      (Subgroup.closure {translationMatrix 1, lowerMatrix (starRingEnd ℂ (-q ^ 2))}).map
        toIsometryEquiv := by
  have h : ∀ M : SL(2, ℂ), MulAut.conj (isometryGroupEquiv reflection) (toIsometryEquiv M) =
      toIsometryEquiv (SpecialLinearGroup.map (starRingEnd ℂ) M) := fun M => by
    rw [MulAut.conj_apply, ← isometryGroupEquiv_moebius, ← map_inv, ← map_mul, ← map_mul,
      reflection_inv, reflection_mul_moebius_mul_reflection, isometryGroupEquiv_moebius]
  rw [group_gluing, MonoidHom.map_closure, MonoidHom.map_closure, MonoidHom.map_closure,
    Set.image_pair, Set.image_pair, Set.image_pair, MulEquiv.coe_toMonoidHom, h, h]
  congr 4
  · refine Subtype.ext ?_
    ext i j
    show starRingEnd ℂ ((translationMatrix 1).1 i j) = _
    fin_cases i <;> fin_cases j <;> simp [translationMatrix]
  · refine Subtype.ext ?_
    ext i j
    show starRingEnd ℂ ((lowerMeridian q).1 i j) = _
    fin_cases i <;> fin_cases j <;> simp [lowerMeridian, lowerMatrix]

/-- **The closed word.** The group is conjugate to that of the gluing by a Möbius
transformation. -/
theorem exists_conj_group_word (S : CompleteStructure X) (hS : S.volume ≠ ⊤)
    (hΓ : ∀ γ ∈ S.Γ, ∃ A, moebius A = γ) (ρ : word.closureDiagram.WirtingerGroup →* S.Γ)
    (hρ : Function.Surjective ρ) {a : SL(2, ℂ)} {τ : ℂ}
    (hμ : (ρ wordMeridian).1 = moebius a * translation 1 * (moebius a)⁻¹)
    (hl : (ρ (word.closureDiagram.upperProduct word.closureDiagram.arcGen (wordVisit 0)
      (Function.minimalPeriod word.closureDiagram.nextVisit (wordVisit 0)))).1 =
        moebius a * translation τ * (moebius a)⁻¹) (hτ : τ.im < 0) :
    ∃ q A, IsShape q ∧ otherGroup S.Γ = (Canon.FiveTwo.gluing q).group.map
      (MulAut.conj (isometryGroupEquiv (moebius A))).toMonoidHom := by
  obtain ⟨σ, hx, hne, hlong, hgroup⟩ :=
    exists_lift_of_surjective Canon.FiveTwo.word_isKnotDiagram S hS hΓ ρ hρ hμ hl
  set k : ℤ := -∑ j ∈ Finset.range 12,
    word.closureDiagram.longitudeExponent (wordVisit (j + 1))
  have hl' : toIsometryEquiv (σ wordLongitude) = toIsometryEquiv (translationMatrix (k + τ)) := by
    rw [← hlong, upperProduct_minimalPeriod _ _ (by norm_num) wordVisit_spec]
    rfl
  obtain ⟨q, t, hq, hrange⟩ := exists_isShape_word hx hne hl' (by simpa using hτ)
  refine ⟨q, a * translationMatrix t, hq, ?_⟩
  rw [hgroup, hrange, group_gluing, Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext1 M
  simp [isometryGroupEquiv_moebius, mul_assoc]

/-- **The mirror image.** The group is conjugate to that of the gluing by a Möbius transformation
after the reflection. -/
theorem exists_conj_group_mirror (S : CompleteStructure X) (hS : S.volume ≠ ⊤)
    (hΓ : ∀ γ ∈ S.Γ, ∃ A, moebius A = γ) (ρ : word.closureDiagram.mirror.WirtingerGroup →* S.Γ)
    (hρ : Function.Surjective ρ) {a : SL(2, ℂ)} {τ : ℂ}
    (hμ : (ρ mirrorMeridian).1 = moebius a * translation 1 * (moebius a)⁻¹)
    (hl : (ρ (word.closureDiagram.mirror.upperProduct word.closureDiagram.mirror.arcGen
      (mirrorVisit 0) (Function.minimalPeriod word.closureDiagram.mirror.nextVisit
        (mirrorVisit 0)))).1 = moebius a * translation τ * (moebius a)⁻¹) (hτ : τ.im < 0) :
    ∃ q A, IsShape q ∧ otherGroup S.Γ = (Canon.FiveTwo.gluing q).group.map
      (MulAut.conj (isometryGroupEquiv (moebius A * reflection))).toMonoidHom := by
  obtain ⟨σ, hx, hne, hlong, hgroup⟩ := exists_lift_of_surjective
    (isKnotDiagram_mirror _ Canon.FiveTwo.word_isKnotDiagram) S hS hΓ ρ hρ hμ hl
  set k : ℤ := -∑ j ∈ Finset.range 12,
    word.closureDiagram.mirror.longitudeExponent (mirrorVisit (j + 1))
  have hl' : toIsometryEquiv (σ mirrorLongitude) =
      toIsometryEquiv (translationMatrix (k + τ)) := by
    rw [← hlong, upperProduct_minimalPeriod _ _ (by norm_num) mirrorVisit_spec]
    rfl
  obtain ⟨q, t, hq, hrange⟩ := exists_isShape_mirror hx hne hl' (by simpa using hτ)
  refine ⟨q, a * translationMatrix t, hq, ?_⟩
  rw [show (MulAut.conj (isometryGroupEquiv (moebius (a * translationMatrix t) *
        reflection))).toMonoidHom =
      (MulAut.conj (isometryGroupEquiv (moebius (a * translationMatrix t)))).toMonoidHom.comp
        (MulAut.conj (isometryGroupEquiv reflection)).toMonoidHom from by
      ext1 M; simp [mul_assoc],
    ← Subgroup.map_map, conj_reflection_closure, hgroup, hrange, Subgroup.map_map,
    Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext1 M
  simp [isometryGroupEquiv_moebius, mul_assoc]

end VolumeConjecture.Expansion.FiveTwo
