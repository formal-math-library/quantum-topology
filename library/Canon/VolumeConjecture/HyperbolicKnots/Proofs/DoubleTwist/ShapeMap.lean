import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.ShapeMatrices
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.AxisEnds

/-!
# The equivariant map of a double twist knot with given shapes

Take the group of a hyperbolic structure on the complement of a double twist knot and its
representation with given shapes of the octahedra.  There is an equivariant map of the points at
infinity that carries the fixed point of the meridian to `1` and suitable fixed points of the
elements round the bands to `∞` and `0`.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.IsShapePair.exists_equivariantMap`
-/

noncomputable section

open Matrix Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.DoubleTwist

open Published3 RepresentationVolume

variable {X : Type} [TopologicalSpace X] {S : CompleteStructure X} {m l : Fin 1 → S.Γ}
  {g : Fin 1 → SL(2, ℂ)} {x y : Fin 1 → ℂ} {k n : ℤ} {s t : ℂ}

/-- A matrix is not `±1` if its lower left entry is not zero or its first entry is not `±1`. -/
theorem moebius_ne_one {A : SL(2, ℂ)} (h : A 1 0 ≠ 0 ∨ A 0 0 ^ 2 ≠ 1) : moebius A ≠ 1 := fun e => by
  rcases (moebius_eq_one_iff A).1 e with rfl | rfl <;> simp at h

/-- An element with exactly one fixed point is parabolic. -/
theorem isParabolicFixedPoint_of_unique (hΓ : S.IsOriented) {b : S.Γ} {F : OnePoint ℂ} :
    letI := infinityAction hΓ
    (∀ y : OnePoint ℂ, b • y = y ↔ y = F) → IsParabolicFixedPoint S.Γ F := by
  let _ := infinityAction hΓ
  intro hb
  by_contra hF
  have hb1 : b ≠ 1 := by
    rintro rfl
    exact OnePoint.infty_ne_coe (0 : ℂ) (((hb ∞).1 (one_smul _ _)).trans
      ((hb (0 : ℂ)).1 (one_smul _ _)).symm)
  obtain ⟨y, hy, hfix⟩ := exists_ne_forall_smul_eq_iff hΓ hb1 hF ((hb F).2 rfl)
  exact hy ((hb y).1 ((hfix y).2 (.inr rfl)))

/-- **The equivariant map of the points at infinity with given shapes.** -/
theorem IsShapePair.exists_equivariantMap (h : IsShapePair k (2 * n) s t) (hΓ : S.IsOriented)
    (hc : S.IsCuspCoordinates m l g x y) {a b v w : S.Γ} {F : OnePoint ℂ}
    (hab : IsTwoBridgePair (doubleTwistWord k ^ n) a b) (hv : v = b * a⁻¹)
    (hw : w = FreeGroup.lift ![a, b] (doubleTwistWord k)) :
    letI := infinityAction hΓ
    (∀ y : OnePoint ℂ, b • y = y ↔ y = F) →
    (∀ δ : S.Γ, v • δ • F ≠ δ • F ∧ w • δ • F ≠ δ • F) →
    ∃ (p₁ p₂ : OnePoint ℂ) (f : S.Γ →* SL(2, ℂ)) (κ μ : ℂˣ) (φ : OnePoint ℂ → OnePoint ℂ),
      v • p₁ = p₁ ∧ w • p₂ = p₂ ∧ (μ : ℂ) = s * t ∧
      (κ : ℂ) = -((s - 1) * (t + 1)) / ((s + 1) * (t - 1)) ∧
      f b = parabolicMatrix 1 ((s * t - 1) / (s - 1)) ∧
      f v = upperAxis (s * (1 + t) / (1 + s * t)) μ ∧ f w = lowerAxis ((1 - t) / (s - t)) κ ∧
      (∀ (γ : S.Γ) z, φ (γ • z) = moebiusAtInfinity (f γ) (φ z)) ∧
      φ F = (1 : ℂ) ∧ φ p₁ = ∞ ∧ φ p₂ = (0 : ℂ) := by
  let _ := infinityAction hΓ
  intro hb hne
  obtain ⟨f, κ, μ, hμ, hκ, hfb, hfv, hfw⟩ := h.exists_hom hab
  rw [← hv] at hfv
  rw [← hw] at hfw
  have hF := isParabolicFixedPoint_of_unique hΓ hb
  obtain ⟨hs1, hs2, ht1, ht2, -, hst⟩ := h.factors_ne_zero
  have hst1 : s * t - 1 ≠ 0 := fun e => h.mul_sq_ne_one (by linear_combination (s * t + 1) * e)
  obtain ⟨p₁, h₁⟩ := exists_moebiusAtInfinity_eq_self ((lift hΓ).toFun v)
  have hp₁ : v • p₁ = p₁ := h₁
  obtain ⟨p₂, hp₂, h₁₂⟩ := exists_smul_eq_forall_smul_ne hΓ hc hF (fun δ => (hne δ).2) p₁
  have key : ∀ {p : OnePoint ℂ} {c : S.Γ} {z : OnePoint ℂ}, c • p = p → moebius (f c) ≠ 1 →
      moebiusAtInfinity (f c) z = z → ∀ γ : S.Γ, γ • p = p → moebiusAtInfinity (f γ) z = z :=
    fun {p c z} hcp hc1 hz γ hγ => moebiusAtInfinity_eq_self_of_commute (by
      rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm_of_smul_eq hΓ hc p c hcp γ hγ]) hc1 hz
  have hX := key (c := b) ((hb F).2 rfl) (z := (1 : ℂ)) (by
    rw [hfb]
    exact moebius_ne_one (.inl (div_ne_zero hst1 hs2))) (by
    obtain ⟨h00, h01, h10, h11⟩ := parabolicMatrix_apply 1 ((s * t - 1) / (s - 1))
    rw [hfb, moebiusAtInfinity, Kleinian.toGL_smul_coe, h00, h01, h10, h11]
    simp)
  have hV := key hp₁ (z := ∞) (by
    rw [hfv]
    refine moebius_ne_one (.inr fun e => h.mul_sq_ne_one ?_)
    change (μ : ℂ)⁻¹ ^ 2 = 1 at e
    rwa [inv_pow, inv_eq_one, hμ] at e) (by
    rw [hfv]
    exact (Kleinian.moebiusAtInfinity_infty_iff _).2 rfl)
  have hW := key hp₂ (z := (0 : ℂ)) (by
    rw [hfw]
    refine moebius_ne_one (.inr fun e => mul_ne_zero hst hst1 ?_)
    change (κ : ℂ) ^ 2 = 1 at e
    rw [hκ, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (mul_ne_zero hs1 ht2))] at e
    linear_combination e / 4) (by
    rw [hfw, moebiusAtInfinity, Kleinian.toGL_smul_coe]
    change (if lowerAxis _ κ 1 0 * 0 + ((κ : ℂ)⁻¹) = 0 then _ else
      ((((κ : ℂ) * 0 + 0) / _ : ℂ) : OnePoint ℂ)) = _
    simp)
  obtain ⟨φ, hφ, hφ'⟩ := RepresentationVolume.exists_equivariantMap hΓ hc f ![F, p₁, p₂]
    ![((1 : ℂ) : OnePoint ℂ), ∞, ((0 : ℂ) : OnePoint ℂ)] (fun i j γ hγ => by
      have e₁ : ∀ δ : S.Γ, δ • F ≠ p₁ := fun δ e => (hne δ).1 (by rw [e, hp₁])
      have e₂ : ∀ δ : S.Γ, δ • F ≠ p₂ := fun δ e => (hne δ).2 (by rw [e, hp₂])
      have hi : ∀ {p q : OnePoint ℂ}, γ • p = q → γ⁻¹ • q = p := fun e => inv_smul_eq_iff.2 e.symm
      fin_cases i <;> fin_cases j
      exacts [hX γ hγ, (e₁ γ hγ).elim, (e₂ γ hγ).elim, (e₁ _ (hi hγ)).elim, hV γ hγ,
        (h₁₂ γ hγ).elim, (e₂ _ (hi hγ)).elim, (h₁₂ _ (hi hγ)).elim, hW γ hγ])
  exact ⟨p₁, p₂, f, κ, μ, φ, hp₁, hp₂, hμ, hκ, hfb, hfv, hfw, hφ, hφ' 0, hφ' 1, hφ' 2⟩

end KashaevVolumeConjecture.DoubleTwist
