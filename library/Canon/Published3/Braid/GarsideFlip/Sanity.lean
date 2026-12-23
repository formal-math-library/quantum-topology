import Canon.Published3.Braid.GarsideFlip
import Canon.Braid.Closure
import Canon.Braid.Perm
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.GarsideValues

/-!
# Tests of the symmetry given by the half twist

* `τ` sends `σ i` to `σ (n - 2 - i)`, and it is the only endomorphism of the braid group that does;
* a word for `τ X` is a word for `X` with the generators counted from the other end;
* `τ` is an involution that fixes the Garside element, and `X * Δ = Δ * τ X`;
* the permutation of `τ X` is that of `X` with the points counted from the other end;
* a braid and its image have the same closures;
* values on two, three and four strands; on three strands `τ` is not the identity.
-/

namespace Published3

open Braid Braid.BraidGroup
open scoped Manifold

variable {n : ℕ}

/-- Property. The symmetry exchanges the generators from the two ends: `τ (σ i) = σ (n - 2 - i)`. -/
theorem garsideFlip_σ (i : Fin (n - 1)) : garsideFlip n (σ i) = σ i.rev := by
  rw [garsideFlip, MulAut.conj_apply, inv_inv, garside_inv_mul_σ_mul_garside]

/-- Property. The symmetry is the only endomorphism of the braid group that sends every generator
`σ i` to `σ (n - 2 - i)`. -/
theorem eq_garsideFlip (φ : BraidGroup n →* BraidGroup n)
    (h : ∀ i : Fin (n - 1), φ (σ i) = σ i.rev) : φ = (garsideFlip n).toMonoidHom :=
  hom_ext fun i => (h i).trans (garsideFlip_σ i).symm

/-- Property. On words: the image of the braid of a word `w` is the braid of the word in which
every letter `(i, b)` of `w` is replaced by `(n - 2 - i, b)`. -/
theorem garsideFlip_mk (w : List (Fin (n - 1) × Bool)) :
    garsideFlip n (mk n (FreeGroup.mk w)) =
      mk n (FreeGroup.mk (w.map fun a => (a.1.rev, a.2))) := by
  have h : (garsideFlip n).toMonoidHom.comp (mk n) = (mk n).comp (FreeGroup.map Fin.rev) :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of, mk_of, mk_of]
      exact garsideFlip_σ i
  exact DFunLike.congr_fun h (FreeGroup.mk w)

/-- Property. The symmetry is an involution. -/
theorem garsideFlip_garsideFlip (X : BraidGroup n) : garsideFlip n (garsideFlip n X) = X := by
  have h : ((garsideFlip n).toMonoidHom.comp (garsideFlip n).toMonoidHom) =
      MonoidHom.id (BraidGroup n) :=
    hom_ext fun i => by
      change garsideFlip n (garsideFlip n (σ i)) = σ i
      rw [garsideFlip_σ, garsideFlip_σ, Fin.rev_rev]
  exact DFunLike.congr_fun h X

/-- Property. The symmetry fixes the Garside element. -/
theorem garsideFlip_garside : garsideFlip n (garside n) = garside n := by
  rw [garsideFlip, MulAut.conj_apply, inv_inv, inv_mul_cancel, one_mul]

/-- Property. The Garside element can be moved past a braid at the cost of the symmetry:
`X * Δ = Δ * τ X`. -/
theorem mul_garside_eq (X : BraidGroup n) : X * garside n = garside n * garsideFlip n X := by
  rw [garsideFlip, MulAut.conj_apply, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- Property. The permutation of the image of a braid is the permutation of the braid, with the
points counted from the other end. -/
theorem toPerm_garsideFlip (X : BraidGroup n) (k : Fin n) :
    toPerm n (garsideFlip n X) k = (toPerm n X k.rev).rev := by
  rw [garsideFlip, MulAut.conj_apply, inv_inv, map_mul, map_mul, map_inv, toPerm_garside]
  rfl

/-- Property. A link is a closure of the image of a braid exactly when it is a closure of the
braid. -/
theorem isClosure_garsideFlip_iff (X : BraidGroup n) {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    IsClosure (garsideFlip n X) L ↔ IsClosure X L :=
  isClosure_conj_iff (garside n)⁻¹

/-- Value. On two strands the symmetry is the identity. -/
theorem garsideFlip_two (X : BraidGroup 2) : garsideFlip 2 X = X := by
  have h : (garsideFlip 2).toMonoidHom = MonoidHom.id (BraidGroup 2) :=
    hom_ext fun i => by
      change garsideFlip 2 (σ i) = σ i
      rw [garsideFlip_σ]
      exact congrArg σ (Subsingleton.elim (α := Fin 1) _ _)
  exact DFunLike.congr_fun h X

/-- Value. On three strands the symmetry exchanges the two generators, for example
`τ (σ 0 * (σ 1)⁻¹) = σ 1 * (σ 0)⁻¹`. -/
theorem garsideFlip_three :
    garsideFlip 3 (σ 0) = σ 1 ∧ garsideFlip 3 (σ 1) = σ 0 ∧
      garsideFlip 3 (σ 0 * (σ 1)⁻¹) = σ 1 * (σ 0)⁻¹ := by
  have h0 : garsideFlip 3 (σ 0) = σ 1 := garsideFlip_σ (n := 3) 0
  have h1 : garsideFlip 3 (σ 1) = σ 0 := garsideFlip_σ (n := 3) 1
  exact ⟨h0, h1, by rw [map_mul, map_inv, h0, h1]⟩

/-- Value. On four strands the symmetry exchanges the outer generators and fixes the middle one. -/
theorem garsideFlip_four :
    garsideFlip 4 (σ 0) = σ 2 ∧ garsideFlip 4 (σ 1) = σ 1 ∧ garsideFlip 4 (σ 2) = σ 0 :=
  ⟨garsideFlip_σ (n := 4) 0, garsideFlip_σ (n := 4) 1, garsideFlip_σ (n := 4) 2⟩

/-- Non-example. On three strands the symmetry is not the identity: it moves `σ 0`. -/
theorem garsideFlip_three_ne : garsideFlip 3 (σ 0) ≠ σ 0 := by
  intro h
  have h' := congrArg (fun X => toPerm 3 X 0) h
  rw [toPerm_garsideFlip] at h'
  revert h'
  decide

end Published3
