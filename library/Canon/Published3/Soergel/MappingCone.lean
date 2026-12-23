import Canon.Soergel.Rouquier

/-!
# The mapping cone of a chain map between complexes of graded bimodules

* `Published3.Soergel.mappingCone φ hφ hd`: the mapping cone of the chain map `φ : A → B`, the
  complex `A[1] ⊕ B`.
-/

noncomputable section

open Soergel Soergel.BimoduleComplex

namespace Published3.Soergel

variable {k : Type} [CommRing k] {n : ℕ} {A B : BimoduleComplex k n}

/-- A homomorphism of bimodules of homological degree zero from `A` to `B` has homological degree
one as a homomorphism from `A[1]` to `B`. -/
theorem isHom_shift {φ : A.carrier →ₗ[k] B.carrier} (hφ : A.IsHom B 0 φ) :
    (A.shift 0 (-1)).IsHom B 1 φ := by
  refine ⟨hφ.1, hφ.2.1, fun a b m hm => ?_⟩
  have h := hφ.2.2 _ _ m hm
  rwa [sub_zero, add_zero, sub_neg_eq_add] at h

/-- A chain map from `A` to `B` anticommutes with the differentials of `A[1]` and `B`. -/
theorem shift_comp_eq_zero {φ : A.carrier →ₗ[k] B.carrier} (hd : φ ∘ₗ A.d = B.d ∘ₗ φ) :
    let f : (A.shift 0 (-1)).carrier →ₗ[k] B.carrier := φ
    B.d ∘ₗ f + f ∘ₗ (A.shift 0 (-1)).d = 0 := by
  have h : (((-1 : ℤ).negOnePow : ℤ) : k) • A.d = -A.d := by simp
  change B.d ∘ₗ φ + φ ∘ₗ ((((-1 : ℤ).negOnePow : ℤ) : k) • A.d) = 0
  rw [h, LinearMap.comp_neg, hd, add_neg_cancel]

/-- The mapping cone of a chain map `φ : A → B` between complexes of graded bimodules: the complex
`A[1] ⊕ B`, in which `A` is moved down by one homological degree and its differential is negated,
with `φ` as the component of the differential from `A[1]` to `B`.

See more: gorsky-hogancamp-hilbert-schemes-y p.20
See more: elias-hogancamp-torus-link-homology p.18 -/
def mappingCone (φ : A.carrier →ₗ[k] B.carrier) (hφ : A.IsHom B 0 φ)
    (hd : φ ∘ₗ A.d = B.d ∘ₗ φ) : BimoduleComplex k n :=
  (A.shift 0 (-1)).cone B φ (isHom_shift hφ) (shift_comp_eq_zero hd)

end Published3.Soergel
