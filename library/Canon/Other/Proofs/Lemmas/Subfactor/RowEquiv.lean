import Canon.Other.Proofs.Lemmas.Subfactor.TowerUniqueness
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Isomorphic rows

An isomorphism of two rows of algebras that intertwines the inclusions and matches the Jones
projections identifies their principal graphs, and transports extremal traces.

## Main results

* `Canon.Subfactor.principalGraph_isIsomorphic_of_equiv`
* `Canon.Subfactor.IsExtremeTracialState.of_equiv`
-/

universe u v

namespace Canon.Subfactor

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {B : ℕ → Type v} [∀ k, Ring (B k)] [∀ k, Algebra ℂ (B k)] [∀ k, StarRing (B k)]
  {e : ∀ k, A (k + 2)} {f : ∀ k, B (k + 2)}
  {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {κ : ∀ k, B k →⋆ₐ[ℂ] B (k + 1)}
  (η : ∀ k, A k ≃⋆ₐ[ℂ] B k)

theorem mem_basicIdeal_equiv_iff (he : ∀ k, η (k + 2) (e k) = f k) :
    ∀ k (x : A k), η k x ∈ basicIdeal f k ↔ x ∈ basicIdeal e k
  | 0, x => by simp [basicIdeal]
  | 1, x => by simp [basicIdeal]
  | k + 2, x => by
    have hmap : (basicIdeal e (k + 2)).map ((η (k + 2)).toAlgEquiv.toLinearEquiv :
        A (k + 2) →ₗ[ℂ] B (k + 2)) = basicIdeal f (k + 2) := by
      rw [basicIdeal, basicIdeal, Submodule.map_span, ← Set.range_comp]
      refine congrArg (Submodule.span ℂ) (Set.ext fun y => ⟨?_, ?_⟩)
      · rintro ⟨⟨a, b⟩, rfl⟩
        exact ⟨(η _ a, η _ b), by simp [he]⟩
      · rintro ⟨⟨a, b⟩, rfl⟩
        exact ⟨((η _).symm a, (η _).symm b), by simp [← he]⟩
    rw [← hmap, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, h⟩ => EquivLike.injective (η (k + 2)) h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem finrank_cornerSubspace_equiv {k : ℕ} (p q : A k) :
    Module.finrank ℂ (cornerSubspace (η k p) (η k q)) =
      Module.finrank ℂ (cornerSubspace p q) := by
  have hmap : (cornerSubspace p q).map ((η k).toAlgEquiv.toLinearEquiv : A k →ₗ[ℂ] B k) =
      cornerSubspace (η k p) (η k q) := by
    ext y
    simp only [Submodule.mem_map, mem_cornerSubspace_iff]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨η k z, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨(η k).symm z, rfl⟩, by simp⟩
  rw [← hmap]
  exact LinearEquiv.finrank_map_eq _ _

/-- An isomorphism of rows identifies the principal graphs. -/
theorem principalGraph_isIsomorphic_of_equiv (hι : ∀ k x, η (k + 1) (ι k x) = κ k (η k x))
    (he : ∀ k, η (k + 2) (e k) = f k) (h₀ : IsMinimalProjection (1 : A 0))
    (h₀' : IsMinimalProjection (1 : B 0)) :
    (principalPart e ι h₀).IsIsomorphic (principalPart f κ h₀') := by
  have hp : ∀ k (x : A k), IsMinimalProjection x ∧ x ∉ basicIdeal e k ↔
      IsMinimalProjection (η k x) ∧ η k x ∉ basicIdeal f k := fun k x => by
    rw [mem_basicIdeal_equiv_iff η he]
    refine and_congr_left fun _ => ⟨fun h => h.map_equiv (η k), fun h => ?_⟩
    simpa using h.map_equiv (η k).symm
  let F : ∀ k, NewProjection e k ≃ NewProjection f k := fun k =>
    Equiv.subtypeEquiv (η k).toEquiv (hp k)
  have hF : ∀ k p q, (equivalenceSetoid e k) p q ↔ (equivalenceSetoid f k) (F k p) (F k q) :=
    fun k p q => by
    constructor
    · rintro ⟨v, hv, hv'⟩
      exact ⟨η k v, by rw [← map_star, ← map_mul, hv]; rfl,
        by rw [← map_star, ← map_mul, hv']; rfl⟩
    · rintro ⟨v, hv, hv'⟩
      refine ⟨(η k).symm v, EquivLike.injective (η k) ?_, EquivLike.injective (η k) ?_⟩
      · rw [map_mul, map_star, StarAlgEquiv.apply_symm_apply]; exact hv
      · rw [map_mul, map_star, StarAlgEquiv.apply_symm_apply]; exact hv'
  let G : ∀ k, Quotient (equivalenceSetoid e k) ≃ Quotient (equivalenceSetoid f k) :=
    fun k => Quotient.congr (F k) (hF k)
  let H := Equiv.sigmaCongrRight G
  have hcount : ∀ x y, upEdges f κ (H x) (H y) = upEdges e ι x y := by
    rintro ⟨k, x⟩ ⟨l, y⟩
    by_cases h : l = k + 1
    · subst h
      simp only [upEdges, H, Equiv.sigmaCongrRight_apply, dite_true]
      induction x using Quotient.ind with
      | _ p =>
        induction y using Quotient.ind with
        | _ q =>
          show Module.finrank ℂ (cornerSubspace (κ k (η k p.1)) (η (k + 1) q.1)) = _
          rw [← hι, finrank_cornerSubspace_equiv η]
          rfl
    · simp [upEdges, H, h]
  refine ⟨H, fun x y => ?_, ?_⟩
  · exact congrArg₂ (· + ·) (hcount x y) (hcount y x)
  · have h1 : (1 : B 0) = η 0 1 := (map_one (η 0)).symm
    exact congrArg (Sigma.mk 0) (Quotient.sound ⟨1, by rw [star_one, one_mul]; exact h1,
      by rw [star_one, one_mul]; rfl⟩)

/-- An isomorphism of rows that matches the traces transports extremality. -/
theorem IsExtremeTracialState.of_equiv {φ : ∀ k, A k →ₗ[ℂ] ℂ} {ψ : ∀ k, B k →ₗ[ℂ] ℂ}
    (hι : ∀ k x, η (k + 1) (ι k x) = κ k (η k x)) (hφ : ∀ k x, ψ k (η k x) = φ k x)
    (h : IsExtremeTracialState ι φ) : IsExtremeTracialState κ ψ := by
  let pull : ∀ χ : ∀ k, B k →ₗ[ℂ] ℂ, ∀ k, A k →ₗ[ℂ] ℂ := fun χ k =>
    (χ k).comp ((η k).toAlgEquiv.toLinearEquiv : A k →ₗ[ℂ] B k)
  have hpull : ∀ χ, IsTracialStateOnTower κ χ → IsTracialStateOnTower ι (pull χ) :=
    fun χ hχ => ⟨fun k x => by simp [pull, hι, hχ.1], fun k => by simp [pull, hχ.2.1],
      fun k x y => by simp [pull, hχ.2.2.1 k (η k x) (η k y)],
      fun k x => by simpa [pull, map_star] using hχ.2.2.2 k (η k x)⟩
  rw [isExtremeTracialState_iff] at h
  refine isExtremeTracialState_iff.2 ⟨⟨fun k y => ?_, fun k => ?_, fun k x y => ?_, fun k y => ?_⟩,
    fun χ₁ χ₂ h₁ h₂ t ht ht' hcomb => ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective (η k) y
    rw [← hι, hφ, hφ, h.1.1]
  · rw [← map_one (η k), hφ, h.1.2.1]
  · obtain ⟨x, rfl⟩ := EquivLike.surjective (η k) x
    obtain ⟨y, rfl⟩ := EquivLike.surjective (η k) y
    rw [← map_mul, ← map_mul, hφ, hφ, h.1.2.2.1]
  · obtain ⟨x, rfl⟩ := EquivLike.surjective (η k) y
    rw [← map_star, ← map_mul, hφ]
    exact h.1.2.2.2 k x
  · have := h.2 (pull χ₁) (pull χ₂) (hpull χ₁ h₁) (hpull χ₂ h₂) t ht ht' fun k x => by
      simpa [pull, hφ] using hcomb k (η k x)
    funext k
    ext y
    obtain ⟨x, rfl⟩ := EquivLike.surjective (η k) y
    rw [hφ]
    exact LinearMap.congr_fun (congrFun this k) x

end Canon.Subfactor
