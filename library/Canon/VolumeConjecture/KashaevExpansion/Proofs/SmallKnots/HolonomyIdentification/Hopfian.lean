/-
Finitely generated groups of Möbius transformations are Hopfian.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.GroupRing.ResidualFinite
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Finitely generated groups of Möbius transformations are Hopfian

The entries of lifts of finitely many generators generate a ring that is residually finite, so the
group is residually finite: Malcev's theorem for `PSL(2, ℂ)`.  Hence a surjection of the group
onto itself is one-to-one.

## Main results

* `VolumeConjecture.Expansion.SmallKnots.injective_of_surjective_of_le_orientationPreserving`
-/

noncomputable section

open Matrix Hyperbolic
open scoped MatrixGroups

namespace VolumeConjecture.Expansion.SmallKnots

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The change of ring commutes with the sign of a matrix. -/
theorem map_neg_specialLinearGroup {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (y : SL(2, R)) : SpecialLinearGroup.map f (-y) = -SpecialLinearGroup.map f y := by
  ext i j
  show f ((-y).1 i j) = _
  simp

/-- A matrix of determinant one over a finitely generated ring that is not `±1` stays so modulo
some ideal of finite index. -/
theorem exists_finite_quotient_ne_sign {A : Type*} [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] {x : SL(2, A)} (h1 : x ≠ 1) (h2 : x ≠ -1) :
    ∃ I : Ideal A, Finite (A ⧸ I) ∧ SpecialLinearGroup.map (Ideal.Quotient.mk I) x ≠ 1 ∧
      SpecialLinearGroup.map (Ideal.Quotient.mk I) x ≠ -1 := by
  obtain ⟨c, hc, hc'⟩ : ∃ c, c ≠ 0 ∧ (c = x.1 0 1 ∨ c = x.1 1 0 ∨ c = x.1 0 0 - x.1 1 1) := by
    by_contra! hcon
    have h01 : x.1 0 1 = 0 := by_contra fun h => (hcon _ h).1 rfl
    have h10 : x.1 1 0 = 0 := by_contra fun h => (hcon _ h).2.1 rfl
    have h00 : x.1 0 0 = x.1 1 1 := sub_eq_zero.1 (by_contra fun h => (hcon _ h).2.2 rfl)
    have hd := x.2
    rw [Matrix.det_fin_two, h01, h00, zero_mul, sub_zero] at hd
    rcases mul_self_eq_one_iff.1 hd with h | h
    · exact h1 (by ext i j; fin_cases i <;> fin_cases j <;> simp [h, h01, h10, h00])
    · exact h2 (by ext i j; fin_cases i <;> fin_cases j <;> simp [h, h01, h10, h00])
  obtain ⟨I, hI, hcI⟩ := GroupRing.exists_finite_quotient_notMem A hc
  have entry : ∀ y : SL(2, A ⧸ I), y = 1 ∨ y = -1 →
      y.1 0 1 = 0 ∧ y.1 1 0 = 0 ∧ y.1 0 0 - y.1 1 1 = 0 := by
    rintro y (rfl | rfl) <;> simp
  refine ⟨I, hI, ?_⟩
  rw [← not_or]
  intro h
  obtain ⟨e1, e2, e3⟩ := entry _ h
  simp only [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at e1 e2 e3
  rcases hc' with rfl | rfl | rfl
  exacts [hcI e1, hcI e2, hcI e3]

/-- An element other than one of a finitely generated group of Möbius transformations survives in
a finite group. -/
theorem exists_finite_monoidHom_ne_one (hfg : Γ.FG) (hΓ : Γ ≤ orientationPreserving) {k : Γ}
    (hk : k ≠ 1) : ∃ (Q : Type) (_ : Group Q), Finite Q ∧ ∃ φ : Γ →* Q, φ k ≠ 1 := by
  obtain ⟨S, hS⟩ := hfg
  have hmem : ∀ s : S, (s : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving := fun s =>
    hΓ (hS ▸ Subgroup.subset_closure s.2)
  choose g hg using hmem
  let T : Set ℂ := Set.range fun x : S × Fin 2 × Fin 2 => (g x.1).1 x.2.1 x.2.2
  have hft : Algebra.FiniteType ℤ (Algebra.adjoin ℤ T) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨T, Set.finite_range _, rfl⟩)
  let A := Algebra.adjoin ℤ T
  let ι : A →+* ℂ := A.val.toRingHom
  let m : SL(2, A) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    moebius.comp (SpecialLinearGroup.map ι)
  have hlift : Γ ≤ m.range := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    let M : Matrix (Fin 2) (Fin 2) A := Matrix.of fun i j =>
      ⟨(g ⟨s, hs⟩).1 i j, Algebra.subset_adjoin ⟨(⟨s, hs⟩, i, j), rfl⟩⟩
    have hM : ι.mapMatrix M = (g ⟨s, hs⟩).1 := by ext i j; rfl
    have hd : M.det = 1 := Subtype.ext <| by
      show ι M.det = 1
      rw [RingHom.map_det, hM]
      exact (g ⟨s, hs⟩).2
    refine ⟨⟨M, hd⟩, ?_⟩
    show moebius (SpecialLinearGroup.map ι ⟨M, hd⟩) = s
    rw [show SpecialLinearGroup.map ι ⟨M, hd⟩ = g ⟨s, hs⟩ from Subtype.ext hM]
    exact hg ⟨s, hs⟩
  choose a ha using fun γ : Γ => hlift γ.2
  have hinj : Function.Injective (SpecialLinearGroup.map (n := Fin 2) ι) := fun x y h => by
    ext i j
    exact congrArg (fun z : SL(2, ℂ) => z.1 i j) h
  have hsign : ∀ x y : SL(2, A), m x = m y → y = x ∨ y = -x := fun x y h => by
    have h1 : moebius (SpecialLinearGroup.map ι (x⁻¹ * y)) = 1 := by
      show m (x⁻¹ * y) = 1
      rw [map_mul, map_inv, h, inv_mul_cancel]
    rcases (moebius_eq_one_iff _).1 h1 with h2 | h2
    · left
      rw [← map_one (SpecialLinearGroup.map (n := Fin 2) ι)] at h2
      rw [inv_mul_eq_one.1 (hinj h2)]
    · right
      have h3 : x⁻¹ * y = -1 :=
        hinj (h2.trans (by rw [map_neg_specialLinearGroup, map_one]))
      rw [eq_mul_of_inv_mul_eq h3, mul_neg, mul_one]
  have hne1 : a k ≠ 1 := fun h => hk (Subtype.ext (by
    rw [OneMemClass.coe_one, ← ha k, h, map_one]))
  have hne2 : a k ≠ -1 := fun h => hk (Subtype.ext (by
    rw [OneMemClass.coe_one, ← ha k, h]
    exact (moebius_eq_one_iff _).2 (Or.inr (by rw [map_neg_specialLinearGroup, map_one]))))
  obtain ⟨I, hI, hI1, hI2⟩ := exists_finite_quotient_ne_sign hne1 hne2
  let Z : Subgroup SL(2, A ⧸ I) := Subgroup.zpowers (-1)
  have hZ : Z.Normal := ⟨fun n hn y => by
    obtain ⟨j, rfl⟩ := hn
    rw [← conj_zpow, show y * -1 * y⁻¹ = -1 by simp]
    exact ⟨j, rfl⟩⟩
  let r : SL(2, A) →* SL(2, A ⧸ I) ⧸ Z :=
    (QuotientGroup.mk' Z).comp (SpecialLinearGroup.map (Ideal.Quotient.mk I))
  have hrneg : ∀ y, r (-y) = r y := fun y => by
    refine QuotientGroup.eq.2 ⟨1, ?_⟩
    simp only [zpow_one]
    rw [map_neg_specialLinearGroup]
    simp
  let φ : Γ →* SL(2, A ⧸ I) ⧸ Z := MonoidHom.mk' (fun γ => r (a γ)) fun γ δ => by
    rw [← map_mul]
    rcases hsign (a γ * a δ) (a (γ * δ))
      (by rw [map_mul, ha, ha, ha, Subgroup.coe_mul]) with h | h
    · rw [h]
    · rw [h, hrneg]
  refine ⟨_, inferInstance, inferInstance, φ, fun hφ => ?_⟩
  have hmem' : SpecialLinearGroup.map (Ideal.Quotient.mk I) (a k) ∈ Z :=
    (QuotientGroup.eq_one_iff _).1 hφ
  obtain ⟨j, hj⟩ := hmem'
  rcases Int.even_or_odd j with hj' | hj'
  · exact hI1 (hj.symm.trans hj'.neg_one_zpow)
  · exact hI2 (hj.symm.trans hj'.neg_one_zpow)

/-- **A finitely generated group of Möbius transformations is Hopfian.** -/
theorem injective_of_surjective_of_le_orientationPreserving (hfg : Γ.FG)
    (hΓ : Γ ≤ orientationPreserving) {f : Γ →* Γ} (hf : Function.Surjective f) :
    Function.Injective f := by
  refine (injective_iff_map_eq_one f).2 fun k hk => by_contra fun hne => ?_
  obtain ⟨Q, _, _, φ, hφ⟩ := exists_finite_monoidHom_ne_one hfg hΓ hne
  obtain ⟨S, hS⟩ := (Group.fg_iff_subgroup_fg Γ).2 hfg
  have : Finite (Γ →* Q) := Finite.of_injective (fun ψ (s : S) => ψ s)
    fun ψ ψ' h => MonoidHom.eq_of_eqOn_dense hS fun s hs => congrFun h ⟨s, hs⟩
  obtain ⟨ψ, hψ⟩ := (Finite.injective_iff_surjective.1
    fun (ψ ψ' : Γ →* Q) (h : ψ.comp f = ψ'.comp f) => (MonoidHom.cancel_right hf).1 h) φ
  exact hφ (by rw [← hψ, MonoidHom.comp_apply, hk, map_one])

end VolumeConjecture.Expansion.SmallKnots

end
