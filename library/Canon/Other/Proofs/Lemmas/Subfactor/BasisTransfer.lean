import Canon.Other.Proofs.Lemmas.Subfactor.BasicConstruction
import Canon.Other.Proofs.Lemmas.Subfactor.LocalIndex

/-!
# From `N′ ∩ M` to the commutant of `M` in the basic construction

For a basis `B` of `M` over `N` and `x` commuting with `N` the element `z = ∑ b x e b⋆` of a basic
construction commutes with `M` and satisfies `z e = x e`, `e z = e x`. It is a projection if `x` is
one, its trace is the Markov constant times the weight of `x`, and its weight for the basis
`δ b e` is `δ δ⋆` times the trace of `x`.

## Main results

* `Canon.Subfactor.IsBasicConstruction.exists_transfer`
* `Canon.Subfactor.IsBasicConstruction.isStarProjection_of_mul_proj`
-/

noncomputable section

universe u

namespace Canon.Subfactor.IsBasicConstruction

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} {B : Finset M}
  {P : Type u} [CStarAlgebra P] [FiniteVonNeumannAlgebra P] [IIOneFactor P]
  {ι : M →⋆ₐ[ℂ] P} {e : P} (hP : N.IsBasicConstruction ι e)

include hP

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] in
/-- An element commuting with `M` is determined by its product with the Jones projection. -/
theorem eq_of_mul_proj_eq (hB : N.IsPimsnerPopaBasis B) {y y' : P}
    (hy : ∀ m, ι m * y = y * ι m) (hy' : ∀ m, ι m * y' = y' * ι m) (h : y * e = y' * e) :
    y = y' := by
  have key : ∀ w : P, (∀ m, ι m * w = w * ι m) →
      w = ∑ b ∈ B, ι b * (w * e) * ι (star b) := fun w hw => by
    conv_lhs => rw [← mul_one w, ← hP.sum_ι_mul_proj_mul_ι hB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← hw, mul_assoc (ι b)]
  rw [key y hy, key y' hy', h]

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] in
/-- An element commuting with `M` that agrees with a projection under the Jones projection is a
projection. -/
theorem isStarProjection_of_mul_proj (hB : N.IsPimsnerPopaBasis B) {x : M} {z : P}
    (hx : IsStarProjection x) (hz : ∀ m, ι m * z = z * ι m) (hze : z * e = ι x * e)
    (hez : e * z = e * ι x) : IsStarProjection z := by
  have hzs : ∀ m, ι m * star z = star z * ι m := fun m => by
    have h := congrArg star (hz (star m))
    rwa [star_mul, star_mul, ← map_star, star_star, eq_comm] at h
  refine ⟨hP.eq_of_mul_proj_eq hB (fun m => ?_) hz ?_, hP.eq_of_mul_proj_eq hB hzs hz ?_⟩
  · rw [← mul_assoc, hz, mul_assoc, hz, ← mul_assoc]
  · rw [mul_assoc, hze, ← mul_assoc, ← hz, mul_assoc, hze, ← mul_assoc, ← map_mul,
      hx.isIdempotentElem.eq]
  · have h := congrArg star hez
    rw [star_mul, star_mul, hP.proj_star, ← map_star, hx.isSelfAdjoint.star_eq] at h
    rw [h, hze]

variable {c : ℂ} (hM : ∀ x, tr (ι x * e) = c * tr x)

include hM

omit [IIOneFactor P] in
/-- An element commuting with `N` goes to one commuting with `M`. -/
theorem exists_transfer (hB : N.IsPimsnerPopaBasis B) {x : M}
    (hx : ∀ a : N, (a : M) * x = x * (a : M)) (δ : ℂ) :
    ∃ z : P, (∀ m, ι m * z = z * ι m) ∧ z * e = ι x * e ∧ e * z = e * ι x ∧
      tr z = c * ∑ b ∈ B, tr (b * x * star b) ∧
      ∑ b ∈ B, tr (ι b * (δ • e) * z * star (ι b * (δ • e))) = δ * star δ * tr x := by
  have hrec := (isPimsnerPopaBasis_iff _ _).1 hB
  have hrec' : ∀ y : M, ∑ b ∈ B, (N.condExp (y * b) : M) * star b = y := fun y => by
    have h1 := congrArg star (hrec (star y))
    simp only [star_sum, star_mul, star_star, ← StarMemClass.coe_star, ← Subfactor.condExp_star]
      at h1
    exact h1
  have hz : ∀ m, ι m * (∑ b ∈ B, ι b * (ι x * e) * ι (star b)) =
      (∑ b ∈ B, ι b * (ι x * e) * ι (star b)) * ι m := by
    refine commute_average hB ι (Y := ι x * e) fun a => ?_
    rw [← mul_assoc, ← map_mul, hx, map_mul, mul_assoc, ← hP.proj_mul_ι, mul_assoc]
  set z := ∑ b ∈ B, ι b * (ι x * e) * ι (star b) with hzdef
  have hze : z * e = ι x * e := by
    calc z * e = ∑ b ∈ B, ι b * ι x * (e * ι (star b) * e) := by
          simp only [hzdef, Finset.sum_mul, mul_assoc]
      _ = ∑ b ∈ B, ι (b * (N.condExp (star b) : M) * x) * e := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hP.proj_mul_ι_mul_proj, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc b x, ← hx,
            ← mul_assoc b]
      _ = ι x * e := by
          have h1 := hrec 1
          simp only [mul_one] at h1
          rw [← Finset.sum_mul, ← map_sum, ← Finset.sum_mul, h1, one_mul]
  have hez : e * z = e * ι x := by
    calc e * z = ∑ b ∈ B, e * ι (b * x) * e * ι (star b) := by
          simp only [hzdef, Finset.mul_sum, map_mul, mul_assoc]
      _ = ∑ b ∈ B, e * ι ((N.condExp (x * b) : M) * star b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hP.proj_mul_ι_mul_proj, condExp_mul_comm hx, ← hP.proj_mul_ι, map_mul ι, mul_assoc]
      _ = e * ι x := by rw [← Finset.mul_sum, ← map_sum, hrec']
  refine ⟨z, hz, hze, hez, ?_, ?_⟩
  · rw [hzdef, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tr_mul_comm, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hM, tr_mul_comm (b * x),
      ← mul_assoc]
  · have hterm : ∀ b : M, tr (ι b * (δ • e) * z * star (ι b * (δ • e))) =
        δ * star δ * tr x * tr (ι b * e * ι (star b)) := fun b => by
      have h1 : ι b * e * z * (e * ι (star b)) = tr x • (ι b * e * ι (star b)) := by
        calc ι b * e * z * (e * ι (star b)) = ι b * (e * (z * e)) * ι (star b) := by
              simp only [mul_assoc]
          _ = ι b * (ι (N.condExp x : M) * e) * ι (star b) := by
              rw [hze, ← mul_assoc e, hP.proj_mul_ι_mul_proj]
          _ = _ := by
              rw [condExp_eq_trace_of_commute hx, map_smul, map_one, smul_mul_assoc, one_mul,
                mul_smul_comm, smul_mul_assoc]
      rw [star_mul, star_smul, hP.proj_star, ← map_star ι]
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, map_smul, smul_eq_mul, h1]
      ring
    rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.mul_sum, ← map_sum,
      hP.sum_ι_mul_proj_mul_ι hB, tr_one, mul_one]

end Canon.Subfactor.IsBasicConstruction

end
