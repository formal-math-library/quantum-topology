import Canon.Lemmas.Manifold3.Pattern.CuspedBase
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.CornerFormula
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.Volume
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.EquivariantMap
import Mathlib.Analysis.Complex.Cardinality

/-!
# Representations of the group of a diagram

Every representation of the group of a hyperbolic knot by matrices, in which the meridians are
parabolic, gives the corners of the regions of a diagram at most the volume of the knot.

## Main results

* `KashaevVolumeConjecture.DiagramOctahedra.exists_sum_cornerSymbol_eq`
* `KashaevVolumeConjecture.DiagramOctahedra.abs_sum_cornerSymbol_le`
-/

noncomputable section

open Diagram Knot Function Hyperbolic Hyperbolic.CompleteStructure FiniteTypeFoundations
  KashaevVolumeConjecture.RepresentationVolume
open scoped Manifold MatrixGroups OnePoint

namespace KashaevVolumeConjecture.DiagramOctahedra

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : PD} {o : P.Orientation}
  {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The two tetrahedra at a corner of a region: `p` is a point fixed by the matrix `Y` of the
region, `a` and `b` are the points of the upper and of the lower strand. -/
def cornerSymbol (Y : SL(2, ℂ)) (p a b : OnePoint ℂ) : PreBloch.Group :=
  PreBloch.tupleSymbol ![p, b, a, moebiusAtInfinity Y⁻¹ b] -
    PreBloch.tupleSymbol ![p, b, a, moebiusAtInfinity Y a]

/-- The five-term relation for any five points. -/
theorem fiveTerm (a b c d e : OnePoint ℂ) :
    PreBloch.tupleSymbol ![b, c, d, e] - PreBloch.tupleSymbol ![a, c, d, e] +
      PreBloch.tupleSymbol ![a, b, d, e] - PreBloch.tupleSymbol ![a, b, c, e] +
        PreBloch.tupleSymbol ![a, b, c, d] = 0 := by
  have h := PreBloch.sum_tupleSymbol_eq_zero ![a, b, c, d, e]
  have e₀ : ![a, b, c, d, e] ∘ Fin.succAbove 0 = ![b, c, d, e] :=
    funext fun i => by fin_cases i <;> rfl
  have e₁ : ![a, b, c, d, e] ∘ Fin.succAbove 1 = ![a, c, d, e] :=
    funext fun i => by fin_cases i <;> rfl
  have e₂ : ![a, b, c, d, e] ∘ Fin.succAbove 2 = ![a, b, d, e] :=
    funext fun i => by fin_cases i <;> rfl
  have e₃ : ![a, b, c, d, e] ∘ Fin.succAbove 3 = ![a, b, c, e] :=
    funext fun i => by fin_cases i <;> rfl
  have e₄ : ![a, b, c, d, e] ∘ Fin.succAbove 4 = ![a, b, c, d] :=
    funext fun i => by fin_cases i <;> rfl
  rw [Fin.sum_univ_five, e₀, e₁, e₂, e₃, e₄] at h
  rw [← h]
  norm_num [pow_succ]
  abel

/-- Some point at infinity is not a parabolic fixed point. -/
theorem exists_not_isParabolicFixedPoint (S : CompleteStructure X) :
    ∃ u, ¬IsParabolicFixedPoint S.Γ u := by
  by_contra! h
  have h1 := (countable_setOf_isParabolicFixedPoint (Γ := S.Γ)
    (Set.countable_coe_iff.1 (countable_group S))).preimage (OnePoint.coe_injective (X := ℂ))
  exact not_countable_complex (h1.mono fun z _ => Set.mem_preimage.2 (h z))

/-- **The corners of a diagram have the volume of the images of its octahedra**, in every
representation with parabolic meridians. -/
theorem exists_sum_cornerSymbol_eq (hΓ : S.IsOriented) {k : ℕ} {m l : Fin k → S.Γ}
    {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) {d₀ : P.Dart}
    {φ : DehnGroup P d₀ ≃* S.Γ} {c : P.Dart → OnePoint ℂ} (ρ : DehnGroup P d₀ →* SL(2, ℂ))
    {f p : P.Dart → OnePoint ℂ}
    (hf : ∀ d y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d)
    (hp : ∀ d, p (P.nextCorner d) = p d)
    (hY : ∀ d, moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (p d) = p d) (u : OnePoint ℂ) :
    letI := infinityAction hΓ
    (∀ d (y : OnePoint ℂ), φ (DehnGroup.meridian P d₀ d) • y = y ↔ y = c d) →
    ∃ ψ : OnePoint ℂ → OnePoint ℂ,
      (∀ y w, ψ (φ y • w) = moebiusAtInfinity (ρ y) (ψ w)) ∧
      ∑ d, sign d • cornerSymbol (ρ (DehnGroup.of P d₀ d)) (p d) (f (overDart d))
          (f (underDart d)) =
        ∑ d, sign d • PreBloch.tupleSymbol (ψ ∘ vertices φ.toMonoidHom c u u d) := by
  let _ := infinityAction hΓ
  let _ : MulAction SL(2, ℂ) (OnePoint ℂ) := .compHom _ Matrix.SpecialLinearGroup.toGL
  intro hc
  let θ : S.Γ →* SL(2, ℂ) := ρ.comp φ.symm.toMonoidHom
  have hθ : ∀ x, θ (φ x) = ρ x := fun x => congrArg ρ (φ.symm_apply_apply x)
  obtain ⟨ψ, hψ, hψc⟩ := exists_equivariantMap hΓ h θ c f fun i j γ hγ => by
    have h1 := mul_comm_of_smul_eq hΓ h (c j) (γ * φ (DehnGroup.meridian P d₀ i) * γ⁻¹) (by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← hγ, inv_smul_smul, (hc i _).2 rfl])
      (φ (DehnGroup.meridian P d₀ j)) (MulAction.mem_stabilizer_iff.2 ((hc j _).2 rfl))
    have h2 := congrArg θ h1
    simp only [map_mul, hθ, map_inv] at h2
    have key : ∀ (A B C : SL(2, ℂ)) (x : OnePoint ℂ), (∀ y, A • y = y ↔ y = x) →
        C * A * C⁻¹ * B = B * (C * A * C⁻¹) → B • C • x = C • x := fun A B C x hA hAB => by
      have h3 : A • C⁻¹ • B • C • x = C⁻¹ • B • C • x := by
        have h4 : C • A • C⁻¹ • B • C • x = B • C • A • C⁻¹ • C • x := by
          simp only [← mul_smul, ← mul_assoc] at hAB ⊢
          rw [hAB]
        rw [inv_smul_smul, (hA x).2 rfl] at h4
        rw [eq_inv_smul_iff, h4]
      rw [← inv_smul_eq_iff, (hA _).1 h3]
    exact (hf j _).1 (key _ _ _ _ (hf i) h2)
  have hψ' : ∀ y w, ψ (φ y • w) = moebiusAtInfinity (ρ y) (ψ w) := fun y w => by rw [hψ, hθ]
  refine ⟨ψ, hψ', ?_⟩
  refine (sum_sign_smul_eq (φ := ρ) (V := fun a b c d => PreBloch.tupleSymbol ![a, b, c, d])
    PreBloch.tupleSymbol_swap_middle PreBloch.tupleSymbol_swap_right fiveTerm (fun A a b c d => ?_)
    hf hp hY (ψ u)).symm.trans (Finset.sum_congr rfl fun d _ => congrArg _ (congrArg _ ?_))
  · rw [← PreBloch.tupleSymbol_moebius A ![a, b, c, d]]
    congr 1
    funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i
    exacts [rfl, (hψ' _ _).symm, (hψc _).symm, (hψc _).symm]

/-- **The corners of a diagram have at most the volume of the knot**, in every representation of the
group of the knot with parabolic meridians. -/
theorem abs_sum_cornerSymbol_le (hD : P.IsDiagramOf o L) (e : X ≃ₜ ↥L.toSphere.complement)
    (hΓ : S.IsOriented) (hS : S.volume < ⊤) {d₀ : P.Dart} (ρ : DehnGroup P d₀ →* SL(2, ℂ))
    {f p : P.Dart → OnePoint ℂ}
    (hf : ∀ d y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d)
    (hp : ∀ d, p (P.nextCorner d) = p d)
    (hY : ∀ d, moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (p d) = p d) :
    |blochWignerHom (∑ d, sign d • cornerSymbol (ρ (DehnGroup.of P d₀ d)) (p d) (f (overDart d))
      (f (underDart d)))| ≤ S.volume.toReal := by
  let _ := infinityAction hΓ
  obtain ⟨φ, c, -, hc, hmax⟩ := exists_hasMaximalVolume hD e hΓ hS d₀
  obtain ⟨u, hu⟩ := exists_not_isParabolicFixedPoint S
  obtain ⟨-, m, l, g, a, b, -, h, -⟩ := exists_holonomy hD e hΓ hS (d₀.1, true)
  obtain ⟨ψ, hψ, hsum⟩ := exists_sum_cornerSymbol_eq hΓ h ρ hf hp hY u hc
  rw [hsum]
  exact (hmax u u hu hu).abs_le ψ fun γ => ⟨ρ (φ.symm γ), fun w => by
    rw [← hψ, φ.apply_symm_apply]⟩

end KashaevVolumeConjecture.DiagramOctahedra

end
