import Canon.Other.Proofs.Lemmas.Subfactor.BasicConstructionTrace
import Canon.Other.Proofs.Lemmas.Subfactor.Multiplicative

/-!
# The Markov property along a Jones tower

In any Jones tower every step has the Markov property with the inverse of the index as its
constant, and consecutive projections satisfy the relation of Temperley and Lieb.

## Main results

* `Canon.Subfactor.JonesTower.tr_incl_mul_proj`
* `Canon.Subfactor.JonesTower.proj_mul_proj_succ_mul_proj`
-/

open scoped ComplexOrder ENNReal

universe u

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

theorem hasFiniteIndex_sub (n : ℕ) : (T.sub n).HasFiniteIndex :=
  (T.isBasicConstruction n).hasFiniteIndex (T.tr_incl (n + 1)) (T.coe_sub (n + 1))

include T in
theorem inv_index_pos : 0 < N.index.toReal⁻¹ :=
  inv_pos.2 (lt_of_lt_of_le one_pos
    (by simpa using ENNReal.toReal_mono T.hasFiniteIndex N.one_le_index))

/-- Every step of a Jones tower has the Markov property for the inverse of the index. -/
theorem tr_incl_mul_proj (n : ℕ) (x : T.obj (n + 1)) :
    tr (T.incl (n + 1) x * T.proj n) = ((N.index.toReal⁻¹ : ℝ) : ℂ) * tr x := by
  induction n with
  | zero =>
    obtain ⟨x, rfl⟩ := EquivLike.surjective T.iso₁ x
    refine (T.isBasicConstruction_iso₁.tr_mul_proj_eq_inv_index
      (fun x => (T.tr_incl 1 _).trans (T.tr_iso₁ x)) (N' := T.sub 1) ?_ x).trans ?_
    · rw [T.coe_sub, StarAlgHom.coe_comp, Set.range_comp,
        show Set.range (T.iso₁ : M →⋆ₐ[ℂ] T.obj 1) = Set.univ from
          (EquivLike.surjective T.iso₁).range_eq, Set.image_univ]
    · rw [T.tr_iso₁]
  | succ n ih =>
    have hP := T.isBasicConstruction n
    obtain ⟨c, hc⟩ := (T.isBasicConstruction (n + 1)).exists_tr_mul_proj (T.tr_incl (n + 2))
      (T.coe_sub (n + 2))
    have h1 := IsBasicConstruction.proj_mul_proj'_mul_proj_of_pushdown (T.tr_incl (n + 1))
      (T.coe_sub (n + 1)) (T.isBasicConstruction (n + 1))
      (hP.exists_proj_mul_eq_of_hasFiniteIndex (T.hasFiniteIndex_sub n)) ih
    have h2 := congrArg tr h1
    have he : tr (T.proj n) = ((N.index.toReal⁻¹ : ℝ) : ℂ) := by
      simpa [tr_one] using ih 1
    rw [mul_assoc, tr_mul_comm, mul_assoc, ← map_mul, hP.proj_mul_self, tr_mul_comm, hc, map_smul,
      smul_eq_mul, T.tr_incl, he] at h2
    rw [hc, mul_right_cancel₀ (Complex.ofReal_ne_zero.2 T.inv_index_pos.ne') h2]

theorem proj_mul_proj_succ_mul_proj (n : ℕ) :
    T.incl (n + 2) (T.proj n) * T.proj (n + 1) * T.incl (n + 2) (T.proj n) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) • T.incl (n + 2) (T.proj n) :=
  IsBasicConstruction.proj_mul_proj'_mul_proj_of_pushdown (T.tr_incl (n + 1))
    (T.coe_sub (n + 1)) (T.isBasicConstruction (n + 1))
    ((T.isBasicConstruction n).exists_proj_mul_eq_of_hasFiniteIndex (T.hasFiniteIndex_sub n))
    (T.tr_incl_mul_proj n)

theorem proj_mul_incl_incl (k : ℕ) (a : T.obj k) :
    T.proj k * T.incl (k + 1) (T.incl k a) = T.incl (k + 1) (T.incl k a) * T.proj k :=
  (T.isBasicConstruction k).proj_mul_ι ⟨T.incl k a, by
    rw [← SetLike.mem_coe, T.coe_sub]; exact ⟨a, rfl⟩⟩

end Canon.Subfactor.JonesTower
