/-
The cosets of the surface group of genus m + 1 inside the one of genus 2.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.CyclicCover

/-!
# Cosets in genus two

Every element of the surface group of genus 2 is an element of the image of genus `m + 1` followed
by a power of the first generator below `m`.  So a conjugate in genus 2 of an element of the image
is short only when a conjugate in genus `m + 1` is short, up to the factor `(4 m + 1)`.

## Main results

* `NormalSurfaces.Conjugacy.exists_eq_toGenusTwo_mul_pow`: the representatives.
* `NormalSurfaces.Conjugacy.exists_conj_hasLengthLE`: conjugators come back.

This file contains lemmas and auxiliary definitions only.
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open scoped commutatorElement

namespace NormalSurfaces.Conjugacy

/-- The first generator in genus 2. -/
def turnGen : SurfaceGroup 2 :=
  PresentedGroup.of (0, 0)

variable {m : ℕ}

/-- The image of a product of commutators. -/
theorem toGenusTwo_handleProd {k : ℕ} (hk : k ≤ m) :
    toGenusTwo m (handleProd (m + 1) k) =
      PresentedGroup.of (0, 1) * turnGen ^ k * (PresentedGroup.of (0, 1))⁻¹ * (turnGen ^ k)⁻¹ := by
  have hrel := handleProd_self 2
  rw [handleProd_succ, handleProd_succ] at hrel
  have hrel' : ⁅turnGen, (PresentedGroup.of (0, 1) : SurfaceGroup 2)⁆ *
      ⁅(PresentedGroup.of (1, 0) : SurfaceGroup 2), PresentedGroup.of (1, 1)⁆ = 1 := by
    simpa [handleProd, handleGen, turnGen] using hrel
  have hcd : ⁅(PresentedGroup.of (1, 0) : SurfaceGroup 2), PresentedGroup.of (1, 1)⁆ * turnGen =
      PresentedGroup.of (0, 1) * turnGen * (PresentedGroup.of (0, 1))⁻¹ := by
    rw [eq_inv_of_mul_eq_one_right hrel', commutatorElement_def]
    group
  rw [← conj_pow, ← hcd, ← prod_conj_pow]
  induction k with
  | zero => simp [handleProd]
  | succ k ih =>
    have hg : ∀ j, toGenusTwo m (handleGen (m + 1) k j) =
        turnGen ^ k * PresentedGroup.of (1, j) * (turnGen ^ k)⁻¹ := fun j => by
      rw [handleGen, dif_pos (show k < m + 1 by omega), toGenusTwo, PresentedGroup.toGroup.of,
        coverGen]
      simp only
      rw [if_neg (show k ≠ m by omega)]
      rfl
    rw [handleProd_succ, map_mul, map_commutatorElement, ih (by omega), hg, hg,
      List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      commutatorElement_def, commutatorElement_def]
    group

/-- **Representatives.**  Every element of genus 2 is an image followed by a small power. -/
theorem exists_eq_toGenusTwo_mul_pow (hm : 0 < m) (z : SurfaceGroup 2) :
    ∃ u : SurfaceGroup (m + 1), ∃ k < m, z = toGenusTwo m u * turnGen ^ k := by
  have key : ∀ w : List ((Fin 2 × Fin 2) × Bool), ∃ u : SurfaceGroup (m + 1), ∃ k < m,
      PresentedGroup.mk {Canon.SurfaceWord.orientableWord 2} (FreeGroup.mk w) =
        toGenusTwo m u * turnGen ^ k := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact ⟨1, 0, hm, by simp [← FreeGroup.one_eq_mk]⟩
    | append_singleton w a ih =>
      obtain ⟨u, k, hk, hw⟩ := ih
      have hstep : ∀ s : Fin 2 × Fin 2, ∀ k < m, (∃ v : SurfaceGroup (m + 1), ∃ k' < m,
          turnGen ^ k * PresentedGroup.of s = toGenusTwo m v * turnGen ^ k') ∧
          ∃ v : SurfaceGroup (m + 1), ∃ k' < m,
            turnGen ^ k * (PresentedGroup.of s)⁻¹ = toGenusTwo m v * turnGen ^ k' := by
        rintro ⟨i, j⟩ k hk
        fin_cases i
        · fin_cases j
          · have htop : toGenusTwo m (handleGen (m + 1) m 0) = turnGen ^ m := by
              rw [handleGen, dif_pos (Nat.lt_succ_self m), toGenusTwo, PresentedGroup.toGroup.of,
                coverGen]
              simp [turnGen]
            refine ⟨?_, ?_⟩
            · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h | h
              · exact ⟨handleGen (m + 1) m 0, 0, hm, by
                  rw [htop, pow_zero, mul_one, ← h, pow_succ]; rfl⟩
              · exact ⟨1, k + 1, h, by rw [map_one, one_mul, pow_succ]; rfl⟩
            · rcases k with _ | k
              · refine ⟨(handleGen (m + 1) m 0)⁻¹, m - 1, by omega, ?_⟩
                rw [map_inv, htop, pow_zero, one_mul,
                  show turnGen ^ m = turnGen ^ (m - 1) * turnGen by
                    rw [← pow_succ, Nat.sub_add_cancel hm], mul_inv_rev, inv_mul_cancel_right]
                rfl
              · exact ⟨1, k, by omega, by
                  rw [map_one, one_mul, pow_succ]; exact mul_inv_cancel_right _ _⟩
          · have hb : toGenusTwo m ((handleProd (m + 1) k)⁻¹ * handleGen (m + 1) m 1) =
                turnGen ^ k * PresentedGroup.of (0, 1) * (turnGen ^ k)⁻¹ := by
              rw [map_mul, map_inv, toGenusTwo_handleProd hk.le, handleGen,
                dif_pos (Nat.lt_succ_self m), toGenusTwo, PresentedGroup.toGroup.of, coverGen]
              simp only [↓reduceIte, Fin.isValue, one_ne_zero]
              group
            exact ⟨⟨_, k, hk, by rw [hb, inv_mul_cancel_right]; rfl⟩,
              ⟨((handleProd (m + 1) k)⁻¹ * handleGen (m + 1) m 1)⁻¹, k, hk, by
                rw [map_inv, hb]; simp [mul_assoc]⟩⟩
        · have hc : toGenusTwo m (handleGen (m + 1) k j) =
              turnGen ^ k * PresentedGroup.of (1, j) * (turnGen ^ k)⁻¹ := by
            rw [handleGen, dif_pos (show k < m + 1 by omega), toGenusTwo,
              PresentedGroup.toGroup.of, coverGen]
            simp only
            rw [if_neg hk.ne]
            rfl
          exact ⟨⟨_, k, hk, by rw [hc, inv_mul_cancel_right]; rfl⟩,
            ⟨(handleGen (m + 1) k j)⁻¹, k, hk, by rw [map_inv, hc]; simp [mul_assoc]⟩⟩
      obtain ⟨v, k', hk', hv⟩ : ∃ v : SurfaceGroup (m + 1), ∃ k' < m,
          turnGen ^ k * PresentedGroup.mk {Canon.SurfaceWord.orientableWord 2} (FreeGroup.mk [a]) =
            toGenusTwo m v * turnGen ^ k' := by
        obtain ⟨s, _ | _⟩ := a
        · rw [show FreeGroup.mk [(s, false)] = (FreeGroup.of s)⁻¹ from rfl, map_inv]
          exact (hstep s k hk).2
        · exact (hstep s k hk).1
      exact ⟨u * v, k', hk', by
        rw [← FreeGroup.mul_mk, map_mul, hw, mul_assoc, hv, map_mul, mul_assoc]⟩
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨l, rfl⟩ := Quot.exists_rep w
  exact key l

/-- A power of the first generator is no longer than its exponent. -/
theorem hasLengthLE_turnGen_pow (k : ℕ) : HasLengthLE (turnGen ^ k) k := by
  induction k with
  | zero => exact hasLengthLE_one _
  | succ k ih => rw [pow_succ]; exact ih.mul (hasLengthLE_of _)

/-- **Conjugators come back.**  If a conjugate in genus 2 of the image of an element is short,
then a conjugate in genus `m + 1` is short. -/
theorem exists_conj_hasLengthLE (hm : 0 < m) {x : SurfaceGroup (m + 1)} {z : SurfaceGroup 2}
    {L : ℕ} (h : HasLengthLE (z * toGenusTwo m x * z⁻¹) L) :
    IsSmallClass ((4 * m + 1) * (L + 2 * m)) x := by
  obtain ⟨u, k, hk, hz⟩ := exists_eq_toGenusTwo_mul_pow hm z⁻¹
  refine ⟨u⁻¹, hasLengthLE_of_toGenusTwo hm ?_⟩
  have he : toGenusTwo m (u⁻¹ * x * u⁻¹⁻¹) =
      turnGen ^ k * (z * toGenusTwo m x * z⁻¹) * (turnGen ^ k)⁻¹ := by
    rw [map_mul, map_mul, inv_inv, map_inv, show toGenusTwo m u = z⁻¹ * (turnGen ^ k)⁻¹ by
      rw [hz, mul_inv_cancel_right]]
    group
  rw [he]
  exact ((((hasLengthLE_turnGen_pow k).mul h).mul (hasLengthLE_turnGen_pow k).inv)).mono (by omega)

end NormalSurfaces.Conjugacy
