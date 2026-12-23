import Canon.Other.Proofs.Lemmas.Subfactor.BasicConstructionLift
import Canon.Other.Proofs.Lemmas.Subfactor.TowerSpan

/-!
# Extending a representation of a Jones tower by one step

A homomorphism `φ` of `P_{q+2}` extends to `P_{q+3}`, with the new projection sent to `F`, as soon
as `F` is self-adjoint, commutes with the image of `P_{q+1}` and has with the image `G` of the old
projection the relations `F G F = λ F` and `G F G = λ G` of Temperley and Lieb.

## Main results

* `Canon.Subfactor.JonesTower.exists_lift_succ`
-/

noncomputable section

universe u w

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower) {A : Type w} [Ring A] [StarRing A] [Algebra ℂ A]

/-- A representation of `P_{q+2}` and a self-adjoint element with the relations of Temperley and
Lieb extend to `P_{q+3}`. The range of the extension contains every element whose compressions lie
in the image of `P_{q+2}` times `F`. -/
theorem exists_lift_succ (q : ℕ) (φ : T.obj (q + 2) →⋆ₐ[ℂ] A) {F : A} (hF : star F = F)
    (hFc : ∀ a, F * φ (T.incl (q + 1) a) = φ (T.incl (q + 1) a) * F)
    (hFGF : F * φ (T.proj q) * F = ((N.index.toReal⁻¹ : ℝ) : ℂ) • F)
    (hGFG : φ (T.proj q) * F * φ (T.proj q) = ((N.index.toReal⁻¹ : ℝ) : ℂ) • φ (T.proj q)) :
    ∃ Φ : T.obj (q + 3) →⋆ₐ[ℂ] A, (∀ x, Φ (T.incl (q + 2) x) = φ x) ∧
      Φ (T.proj (q + 1)) = F ∧
      ∀ S, (∀ x y, ∃ v, F * (φ x * S * φ y) * F = φ v * F) → S ∈ Set.range Φ := by
  set τ : ℂ := ((N.index.toReal⁻¹ : ℝ) : ℂ)
  set G := φ (T.proj q)
  have hτ0 : τ ≠ 0 := Complex.ofReal_ne_zero.2 T.inv_index_pos.ne'
  have hcorner : ∀ x, F * φ x * F = φ ((T.sub (q + 1)).condExp x : T.obj (q + 2)) * F := fun x => by
    obtain ⟨m, a, b, rfl⟩ := T.exists_sum_incl_mul_proj q x
    simp only [map_sum, AddSubmonoidClass.coe_finsetSum, T.condExp_sub_incl_proj_incl, map_smul,
      Finset.mul_sum, Finset.sum_mul, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc F * (φ (T.incl (q + 1) (a i)) * G * φ (T.incl (q + 1) (b i))) * F
        = φ (T.incl (q + 1) (a i)) * (F * G * F) * φ (T.incl (q + 1) (b i)) := by
          simp only [← mul_assoc, hFc]
          simp only [mul_assoc, hFc]
      _ = _ := by
          rw [hFGF, mul_smul_comm, smul_mul_assoc, mul_assoc, hFc, smul_mul_assoc, mul_assoc]
  obtain ⟨B, hB⟩ := exists_isPimsnerPopaBasis (T.sub (q + 1)) (T.hasFiniteIndex_sub (q + 1))
  have hsum : ∑ b ∈ B, φ b * F * φ (star b) = 1 := by
    set Z := ∑ b ∈ B, φ b * F * φ (star b) with hZ
    have hfix : ∀ x, Z * (φ x * F) = φ x * F := fun x => by
      rw [hZ, Finset.sum_mul]
      conv_rhs => rw [← (isPimsnerPopaBasis_iff _ _).1 hB x, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc φ b * F * φ (star b) * (φ x * F) = φ b * (F * φ (star b * x) * F) := by
            rw [map_mul]; simp only [mul_assoc]
        _ = _ := by rw [hcorner, map_mul φ, mul_assoc]
    obtain ⟨r, a, ha⟩ := T.exists_fin_basis q
    have h1 : (1 : A) = τ⁻¹ • ∑ k, φ (T.incl (q + 1) (a k) * T.proj q) * F *
        φ (T.proj q * T.incl (q + 1) (star (a k))) := by
      rw [← map_one φ, ← ha, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc φ (T.incl (q + 1) (a k) * T.proj q * T.incl (q + 1) (star (a k)))
          = τ⁻¹ • (φ (T.incl (q + 1) (a k)) * (G * F * G) *
              φ (T.incl (q + 1) (star (a k)))) := by
            rw [hGFG, mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hτ0, one_smul,
              map_mul, map_mul]
        _ = _ := by simp only [G, map_mul, mul_assoc]
    rw [← mul_one Z, h1, mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, hfix]
  obtain ⟨Φ, hι, he, hrange⟩ :=
    (T.isBasicConstruction (q + 1)).exists_lift hB φ hF hcorner hsum
  exact ⟨Φ, hι, he, fun S hS => hrange S fun b _ b' _ => hS _ _⟩

end Canon.Subfactor.JonesTower

end
