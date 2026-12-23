import Canon.Lemmas.Subfactor.RightDualBasis
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.LevelSubmodule

/-!
# The right rank of a sub-bimodule of a level

In a Jones tower an idempotent `z` of `(T 0)' ∩ T (2 r)` cuts out a `T 0`-`T 0` bimodule of
right rank `tr z / τ ^ r`, `τ = tr (e 1)`: if `∑ j, u j * F * v j = 1` for the alternating
product `F` of `r` projections, the elements `z * u j * F` with the coordinates read off from
`F * v j * x` form a right dual basis.

## Main results

* `SmallIndexSubfactors.hasRightRank_levelSubmodule`: the rank.
-/

-- Instances under the binders and subobjects here need the deeper synthesis of pending goals.
set_option maxSynthPendingDepth 3

namespace SmallIndexSubfactors

open Subfactor MulOpposite
open scoped TensorProduct

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The trace of an element of `T a` times the alternating product of `r` projections. -/
theorem tr_mul_altProj (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) {x : B} (hx : x ∈ T a) :
    tr (x * altProj e a r) = tr (e 1) ^ r * tr x := by
  induction r with
  | zero => simp [altProj]
  | succ r ih =>
    change tr (x * (altProj e a r * e (a + 2 * r + 1))) = _
    rw [← mul_assoc, h.markov (a + 2 * r) _
      (mul_mem (h.mono_le (by omega) hx) (h.mono_le (by omega) (altProj_mem h a r))), ih]
    ring

/-- The trace of `T 1`, as a linear map. -/
noncomputable def levelTrace (T : ℕ → StarSubalgebra ℂ B) (tr : B →ₗ[ℂ] ℂ) : T 1 →ₗ[ℂ] ℂ :=
  tr ∘ₗ (T 1).subtype.toAlgHom.toLinearMap

/-- The unit is a finite sum of products `u * F * v`, `F` the alternating product. -/
theorem exists_sum_mul_altProj_mul (h : IsAlgebraicJonesTower T e tr) (a r : ℕ) :
    ∃ (m : ℕ) (u v : Fin m → B), (∀ j, u j ∈ T (a + 2 * r) ∧ v j ∈ T (a + 2 * r)) ∧
      ∑ j, u j * altProj e a r * v j = 1 := by
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 (one_mem_span_altProj h a r)
  choose x hx y hy hg using fun i => (g i).2
  refine ⟨m, fun i => f i • x i, y, fun i => ⟨(T _).smul_mem (hx i) _, hy i⟩, ?_⟩
  rw [← hfg]
  exact Finset.sum_congr rfl fun i _ => by rw [hg i, smul_mul_assoc, smul_mul_assoc]

/-- The right action on a sub-bimodule of a level is right multiplication. -/
theorem idealMap_coe_smul (hJ : IsJonesTower N M T e tr) {a r n : ℕ}
    (S : Submodule (↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ) (TensorPowerSucc (baseLevel T) n))
    (ha : T 0 ≤ T a) (q : ↥(baseLevel T)) (x : S) :
    idealMap hJ a r n (((((1 : ↥(baseLevel T)) ⊗ₜ[ℂ] op q :
      ↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ) • x : S)) : TensorPowerSucc (baseLevel T) n) =
      idealMap hJ a r n (x : TensorPowerSucc (baseLevel T) n) * ((q : T 1) : B) := by
  rw [Submodule.coe_smul]
  change idealMap hJ a r n ((((1 : ↥(baseLevel T)) : T 1) ⊗ₜ[ℂ] op (q : T 1)) •
    (x : TensorPowerSucc (baseLevel T) n)) = _
  rw [idealMap_tmul_smul hJ _ _ (ha q.2)]
  change ((1 : T 1) : B) * _ * _ = _
  rw [OneMemClass.coe_one, one_mul]

/-- **The rank.** An idempotent `z` of `(T 0)' ∩ T (2 (n + 1))` cuts out a bimodule over
`T 0` of right rank `tr z / τ ^ (n + 1)`. -/
theorem hasRightRank_levelSubmodule (hJ : IsJonesTower N M T e tr) (n : ℕ) {z : B}
    (hz : z ∈ relativeCommutant (T 0) (T (0 + 2 * (n + 1)))) (hz2 : IsIdempotentElem z) :
    HasRightRank (A := ↥(baseLevel T)) (baseLevel T) le_rfl
      (TensorPowerSucc.traceRestrict (baseLevel T) (levelTrace T tr))
      (levelSubmodule hJ 0 (n + 1) n (baseLevel T) (baseLevel T) z)
      ((tr (e 1))⁻¹ ^ (n + 1) * tr z) := by
  classical
  have h := hJ.isAlgebraic
  have hP : ∀ x : T 1, x ∈ baseLevel T ↔ (x : B) ∈ T 0 := fun _ => Iff.rfl
  have hn : 0 + (n + 1) = n + 1 := Nat.zero_add _
  set R := 0 + 2 * (n + 1)
  set F := altProj e 0 (n + 1)
  set L := idealMap hJ 0 (n + 1) n
  set S := levelSubmodule hJ 0 (n + 1) n (baseLevel T) (baseLevel T) z
  have hF : F ∈ T R := altProj_mem h 0 (n + 1)
  have hzR : z ∈ T R := Tower.mem_of_mem_relativeCommutant hz
  have hL : ∀ ξ, L ξ ∈ T R := idealMap_mem hJ hn
  have hinj : ∀ q ∈ T 0, q * F = 0 → q = 0 := fun q hq h0 =>
    h.eq_zero_of_tr_star_mul_self hq (by
      have h1 := tr_mul_altProj h 0 (n + 1) (mul_mem (star_mem hq) hq)
      rw [mul_assoc, h0, mul_zero, map_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ h.tau_ne_zero))
  have hmem : ∀ q : ↥(baseLevel T), ((q : T 1) : B) ∈ T 0 := fun q => q.2
  obtain ⟨m, u, v, huv, hsum⟩ := exists_sum_mul_altProj_mul h 0 (n + 1)
  -- the coordinates
  have hex : ∀ (j : Fin m) (x : S), ∃ q : ↥(baseLevel T),
      ((q : T 1) : B) * F = F * v j * L x := fun j x => by
    obtain ⟨q, hq, hqF⟩ := exists_altProj_mul_mul_altProj h 0 (n + 1)
      (mul_mem (huv j).2 (hL x))
    refine ⟨⟨⟨q, h.mono_le zero_le_one hq⟩, hq⟩, ?_⟩
    rw [← hqF, mul_assoc, mul_assoc, idealMap_mul_altProj, ← mul_assoc]
  choose φ hφ using hex
  have huniq : ∀ p q : ↥(baseLevel T), ((p : T 1) : B) * F = ((q : T 1) : B) * F → p = q :=
    fun p q hpq => Subtype.ext (Subtype.ext (sub_eq_zero.1
      (hinj _ (sub_mem p.2 q.2) (by rw [sub_mul, hpq, sub_self]))))
  let ψ : Fin m → S →+ ↥(baseLevel T) := fun j => AddMonoidHom.mk' (φ j) fun x y =>
    huniq _ _ (by
      rw [AddMemClass.coe_add, AddMemClass.coe_add, add_mul, hφ, hφ, hφ, Submodule.coe_add,
        map_add, mul_add])
  -- the basis
  have hy : ∀ j, ∃ y : S, L y = z * u j * F := fun j => by
    obtain ⟨ξ, hξ⟩ := exists_idealMap_eq hJ hn (mul_mem hzR (huv j).1)
    refine ⟨⟨ξ, (mem_levelSubmodule hJ hP hP hz).2 ?_⟩, hξ⟩
    change z * L ξ = L ξ
    rw [hξ, ← mul_assoc, ← mul_assoc, hz2.eq]
  choose y hy using hy
  have hsmul : ∀ (q : ↥(baseLevel T)) (x : S),
      L (((1 : ↥(baseLevel T)) ⊗ₜ[ℂ] op (Subalgebra.inclusion le_rfl q) :
        ↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ) • x : S) = L x * ((q : T 1) : B) :=
    fun q x => idealMap_coe_smul hJ S le_rfl q x
  have hbasis : IsRightDualBasis (A := ↥(baseLevel T)) (baseLevel T) le_rfl y ψ := by
    refine ⟨fun j q x => huniq _ _ ?_, fun x => Subtype.ext (idealMap_injective hJ hn ?_)⟩
    · change ((φ j _ : T 1) : B) * F = ((φ j x : T 1) : B) * ((q : T 1) : B) * F
      rw [hφ, hsmul, mul_assoc _ ((q : T 1) : B), ← (altProj_commute h (n + 1) le_rfl (hmem q)).eq,
        ← mul_assoc, ← mul_assoc, hφ, mul_assoc _ (L x)]
    · change L _ = L x
      rw [Submodule.coe_sum, map_sum]
      calc ∑ j, L (((1 : ↥(baseLevel T)) ⊗ₜ[ℂ] op (Subalgebra.inclusion le_rfl (ψ j x)) :
              ↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ) • y j : S)
          = ∑ j, z * (u j * F * v j) * L x := Finset.sum_congr rfl fun j _ => by
            rw [hsmul, hy]
            change z * u j * F * ((φ j x : T 1) : B) = _
            rw [mul_assoc _ F, (altProj_commute h (n + 1) le_rfl (hmem (φ j x))).eq, hφ]
            simp only [mul_assoc]
        _ = L x := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
          exact (mem_levelSubmodule hJ hP hP hz).1 x.2
  -- the trace
  have htr : ∀ j, tr ((φ j (y j) : T 1) : B) =
      (tr (e 1))⁻¹ ^ (n + 1) * tr (z * (u j * F * v j)) := fun j => by
    have h1 : tr (((φ j (y j) : T 1) : B) * F) = tr (z * (u j * F * v j)) := by
      rw [hφ, hy, mul_assoc F (v j), h.tr_mul_comm R F hF _
        (mul_mem (huv j).2 (mul_mem (mul_mem hzR (huv j).1) hF)),
        show v j * (z * u j * F) * F = v j * (z * (u j * F)) by
          rw [mul_assoc, mul_assoc _ F, altProj_mul_self h, mul_assoc z],
        h.tr_mul_comm R (v j) (huv j).2 _ (mul_mem hzR (mul_mem (huv j).1 hF)),
        mul_assoc z]
    rw [tr_mul_altProj h 0 (n + 1) (hmem (φ j (y j)))] at h1
    rw [← h1, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h.tau_ne_zero, one_pow, one_mul]
  convert hbasis.hasRightRank (TensorPowerSucc.traceRestrict (baseLevel T) (levelTrace T tr))
    using 1
  calc (tr (e 1))⁻¹ ^ (n + 1) * tr z
      = ∑ j, (tr (e 1))⁻¹ ^ (n + 1) * tr (z * (u j * F * v j)) := by
        rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, hsum, mul_one]
    _ = _ := Finset.sum_congr rfl fun j _ => (htr j).symm

end SmallIndexSubfactors
