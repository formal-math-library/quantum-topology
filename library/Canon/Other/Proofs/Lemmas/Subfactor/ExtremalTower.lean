import Canon.Other.Proofs.Lemmas.Subfactor.CommutantExpectation
import Canon.Other.Proofs.Lemmas.Subfactor.ExtremalCriterion

/-!
# Extremality along a Jones tower

Every element of `P_{j+1}′ ∩ P_{j+2}` is the transfer of one of `P_j′ ∩ P_{j+1}`, so for an
extremal subfactor every step of a Jones tower has a basis whose weight is the index times the
trace. Hence `tr (a e_{j+1} Y) = τ tr a tr Y` for `a` in `P_j` and `Y` commuting with `P_{j+1}`,
and the expectation of `P_{n+1}′ ∩ P_j` onto `P_{n+2}′ ∩ P_j` is implemented by `e_{n+1}`.

## Main results

* `Canon.Subfactor.sum_tr_eq_of_isExtremal`
* `Canon.Subfactor.JonesTower.tr_mul_proj_mul_of_isExtremal`
* `Canon.Subfactor.JonesTower.exists_average`
-/

noncomputable section

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} {B : Finset M}

/-- For an extremal subfactor the weight of a basis is the index times the trace on `N′ ∩ M`. -/
theorem sum_tr_eq_of_isExtremal (hB : N.IsPimsnerPopaBasis B) (hN : N.IsExtremal) {x : M}
    (hx : x ∈ N.relativeCommutant) :
    ∑ b ∈ B, tr (b * x * star b) = (N.index.toReal : ℂ) * tr x := by
  obtain ⟨τ, h1, hcomm, hpos, hagree⟩ := hN
  have hI : N.index.toReal ≠ 0 := (lt_of_lt_of_le one_pos
    (by simpa using ENNReal.toReal_mono hB.hasFiniteIndex N.one_le_index)).ne'
  rw [← hagree x hx, apply_leftMul_eq_sum_tr hB h1 hcomm hpos hx, ← mul_assoc,
    Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hI), one_mul]

namespace JonesTower

variable (T : N.JonesTower)

open Classical in
/-- In the tower of an extremal subfactor each step has a basis whose weight is the index times
the trace. -/
theorem exists_basis_sum_tr_eq (hN : N.IsExtremal) (j : ℕ) :
    ∃ B : Finset (T.obj (j + 1)), (T.sub j).IsPimsnerPopaBasis B ∧
      ∀ x, (∀ a, T.incl j a * x = x * T.incl j a) →
        ∑ b ∈ B, tr (b * x * star b) = (N.index.toReal : ℂ) * tr x := by
  induction j with
  | zero =>
    obtain ⟨B, hB⟩ := N.exists_isPimsnerPopaBasis T.hasFiniteIndex
    refine ⟨B.image T.iso₁, T.isPimsnerPopaBasis_sub_zero hB, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := EquivLike.surjective T.iso₁ x
    have hc : ∀ a : N, (a : M) * x = x * (a : M) := fun a => by
      refine EquivLike.injective T.iso₁ ?_
      rw [map_mul, map_mul, ← T.incl_iso₀, hx]
    have hmem : x ∈ N.relativeCommutant := by
      rw [relativeCommutant, StarSubalgebra.mem_centralizer_iff]
      exact fun g hg => ⟨hc ⟨g, hg⟩, hc ⟨star g, star_mem hg⟩⟩
    rw [Finset.sum_image (EquivLike.injective T.iso₁).injOn, T.tr_iso₁,
      ← sum_tr_eq_of_isExtremal hB hN hmem]
    simp only [← map_star, ← map_mul, T.tr_iso₁]
  | succ j ih =>
    obtain ⟨B, hB, hwt⟩ := ih
    have hI := inv_pos.1 T.inv_index_pos
    have hP := T.isBasicConstruction j
    have hδ : ((√N.index.toReal : ℝ) : ℂ) * star ((√N.index.toReal : ℝ) : ℂ) *
        ((N.index.toReal⁻¹ : ℝ) : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hI.le,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hI.ne', Complex.ofReal_one]
    have hinj : Set.InjOn (fun b => T.incl (j + 1) b * (((√N.index.toReal : ℝ) : ℂ) • T.proj j))
        B := fun b _ b' _ h => by
      simp only [mul_smul_comm] at h
      exact hP.ι_mul_proj_injective (smul_right_injective _
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hI).ne') h)
    refine ⟨_, (hP.isPimsnerPopaBasis_image (T.tr_incl (j + 1)) (T.coe_sub (j + 1))
      (T.isBasicConstruction (j + 1)) hB (T.tr_incl_mul_proj j) hδ).1, fun y hy => ?_⟩
    obtain ⟨m, hm⟩ := hP.exists_mul_proj_eq_of_hasFiniteIndex (T.hasFiniteIndex_sub j) y
    have hmc : ∀ a, T.incl j a * m = m * T.incl j a := fun a => hP.ι_mul_proj_injective <| by
      rw [map_mul, map_mul, mul_assoc, ← hm, ← mul_assoc, hy, mul_assoc,
        ← T.proj_mul_incl_incl, ← mul_assoc, hm, mul_assoc, T.proj_mul_incl_incl, mul_assoc]
    have hc : ∀ a : T.sub j, (a : T.obj (j + 1)) * m = m * (a : T.obj (j + 1)) := fun a => by
      obtain ⟨c, hc⟩ : (a : T.obj (j + 1)) ∈ Set.range (T.incl j) := T.coe_sub j ▸ a.2
      rw [← hc, hmc]
    obtain ⟨z, hz, hze, -, htr, hw⟩ :=
      hP.exists_transfer (T.tr_incl_mul_proj j) hB hc ((√N.index.toReal : ℝ) : ℂ)
    obtain rfl : z = y := hP.eq_of_mul_proj_eq hB hz hy (hze.trans hm.symm)
    rw [Finset.sum_image hinj, hw, htr, hwt m hmc, ← mul_assoc ((N.index.toReal⁻¹ : ℝ) : ℂ),
      Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hI.ne'), one_mul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hI.le]

/-- For `a` in `P_j` and `Y` in `P_{j+1}′ ∩ P_k` of an extremal subfactor
`tr (a e_{j+1} Y) = τ tr a tr Y`. -/
theorem tr_mul_proj_mul_of_isExtremal (hN : N.IsExtremal) {j k : ℕ} (h : j + 2 ≤ k) (a : T.obj j)
    {Y : T.obj k} (hY : Y ∈ T.higherRelativeCommutant (show j + 1 ≤ k by omega)) :
    tr (T.inclLE h (T.incl (j + 1) (T.incl j a) * T.proj j) * Y) =
      ((N.index.toReal⁻¹ : ℝ) : ℂ) * (tr a * tr Y) := by
  induction k, h using Nat.le_induction with
  | base =>
    obtain ⟨B, hB, hwt⟩ := T.exists_basis_sum_tr_eq hN j
    have hP := T.isBasicConstruction j
    have hy : ∀ c, T.incl (j + 1) c * Y = Y * T.incl (j + 1) c := fun c => by
      have h1 := (T.mem_higherRelativeCommutant_iff _ Y).1 hY c
      rwa [T.inclLE_succ le_rfl, T.inclLE_self, StarAlgHom.comp_id] at h1
    obtain ⟨m, hm⟩ := hP.exists_mul_proj_eq_of_hasFiniteIndex (T.hasFiniteIndex_sub j) Y
    have hmc : ∀ a, T.incl j a * m = m * T.incl j a := fun a => hP.ι_mul_proj_injective <| by
      rw [map_mul, map_mul, mul_assoc, ← hm, ← mul_assoc, hy, mul_assoc,
        ← T.proj_mul_incl_incl, ← mul_assoc, hm, mul_assoc, T.proj_mul_incl_incl, mul_assoc]
    have hc : ∀ a : T.sub j, (a : T.obj (j + 1)) * m = m * (a : T.obj (j + 1)) := fun a => by
      obtain ⟨c, hc⟩ : (a : T.obj (j + 1)) ∈ Set.range (T.incl j) := T.coe_sub j ▸ a.2
      rw [← hc, hmc]
    obtain ⟨z, hz, hze, hez, htr, -⟩ := hP.exists_transfer (T.tr_incl_mul_proj j) hB hc 1
    obtain rfl : z = Y := hP.eq_of_mul_proj_eq hB hz hy (hze.trans hm.symm)
    have hmem : T.incl j a ∈ T.sub j := by
      rw [← SetLike.mem_coe, T.coe_sub]; exact ⟨a, rfl⟩
    have hI := inv_pos.1 T.inv_index_pos
    rw [T.inclLE_self, show ∀ x, StarAlgHom.id ℂ (T.obj (j + 2)) x = x from fun _ => rfl, mul_assoc,
        hez, ← mul_assoc, tr_mul_comm, ← mul_assoc,
      ← map_mul, T.tr_incl_mul_proj, tr_mul_comm,
      ← (T.sub j).trace_mul_condExp ⟨_, hmem⟩ m, condExp_eq_trace_of_commute hc, mul_smul_comm,
      mul_one, map_smul, T.tr_incl, smul_eq_mul, htr, hwt m hmc,
      ← mul_assoc ((N.index.toReal⁻¹ : ℝ) : ℂ) (N.index.toReal : ℂ), Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hI.ne'), one_mul, mul_comm (tr a)]
  | succ k hk ih =>
    have hle : j + 1 ≤ k := by omega
    obtain ⟨Z, hZ, hZe, htr'⟩ : ∃ Z ∈ T.higherRelativeCommutant hle,
        T.incl k Z = ((T.sub k).condExp Y : T.obj (k + 1)) ∧
          ∀ W, tr (W * Z) = tr (T.incl k W * Y) := by
      obtain ⟨Z, hZ, hZe, htr', -⟩ := T.exists_expectation hle hY
      exact ⟨Z, hZ, hZe, htr'⟩
    have h1 := htr' 1
    rw [one_mul, map_one, one_mul] at h1
    rw [T.inclLE_succ hk, StarAlgHom.comp_apply, ← htr', ih hZ, h1]

/-- The expectation in the first index is the average over a basis. -/
theorem exists_average (hN : N.IsExtremal) {n j : ℕ} (h : n + 2 ≤ j) {X : T.obj j}
    (hX : X ∈ T.higherRelativeCommutant (show n + 1 ≤ j by omega)) :
    ∃ W ∈ T.higherRelativeCommutant h,
      T.inclLE h (T.proj n) * X * T.inclLE h (T.proj n) = W * T.inclLE h (T.proj n) ∧
        ∀ Z ∈ T.higherRelativeCommutant h, tr (Z * W) = tr (Z * X) := by
  obtain ⟨B', hB', -⟩ := T.exists_basis_sum_tr_eq hN n
  have hP := T.isBasicConstruction n
  set κ := T.inclLE h with hκ
  set e := κ (T.proj n) with he
  set β : T.obj (n + 1) →⋆ₐ[ℂ] T.obj j := κ.comp (T.incl (n + 1)) with hβ
  have hXβ : ∀ x, β x * X = X * β x := fun x => by
    have := (T.mem_higherRelativeCommutant_iff _ X).1 hX x
    rwa [← T.inclLE_trans (n + 1).le_succ h, T.inclLE_succ le_rfl, T.inclLE_self,
      StarAlgHom.comp_id] at this
  have hee : e * e = e := by rw [he, ← map_mul, hP.proj_mul_self]
  have hE : ∀ x, e * β x * e = β ((T.sub n).condExp x : T.obj (n + 1)) * e := fun x => by
    simp only [he, hβ, StarAlgHom.comp_apply, ← map_mul]
    rw [hP.proj_mul_ι_mul_proj]
  have heN : ∀ a : T.sub n, e * β (a : T.obj (n + 1)) = β (a : T.obj (n + 1)) * e := fun a => by
    simp only [he, hβ, StarAlgHom.comp_apply, ← map_mul]
    rw [hP.proj_mul_ι]
  have hrec := (isPimsnerPopaBasis_iff _ _).1 hB'
  have hrec' : ∀ x : T.obj (n + 1),
      ∑ b ∈ B', ((T.sub n).condExp (x * b) : T.obj (n + 1)) * star b = x := fun x => by
    have h1 := congrArg star (hrec (star x))
    simp only [star_sum, star_mul, star_star, ← StarMemClass.coe_star, ← Subfactor.condExp_star]
      at h1
    exact h1
  set Y := e * X * e with hY
  have hslide : ∀ a : T.sub n, β (a : T.obj (n + 1)) * Y = Y * β (a : T.obj (n + 1)) := fun a => by
    rw [hY, ← mul_assoc, ← mul_assoc, ← heN, mul_assoc e _ X, hXβ, ← mul_assoc, mul_assoc (e * X),
      ← heN, ← mul_assoc]
  set W := ∑ b ∈ B', β b * Y * β (star b) with hW
  have hcomm : ∀ x, β x * W = W * β x := commute_average hB' β hslide
  have hidx : ∑ b ∈ B', tr (b * star b) = ((N.index.toReal⁻¹ : ℝ) : ℂ)⁻¹ := T.sum_tr_basis n hB'
  have hYe : ∀ x : T.obj (n + 1),
      Y * β x * e = Y * β ((T.sub n).condExp x : T.obj (n + 1)) := fun x => by
    calc Y * β x * e = e * X * (e * β x * e) := by simp only [hY, mul_assoc]
      _ = _ := by rw [hE, ← heN, ← mul_assoc, hY]
  have heY : ∀ x : T.obj (n + 1),
      e * β x * Y = β ((T.sub n).condExp x : T.obj (n + 1)) * Y := fun x => by
    calc e * β x * Y = (e * β x * e) * (X * e) := by simp only [hY, mul_assoc]
      _ = _ := by rw [hE, hY]; simp only [mul_assoc]
  have hWe : W * e = Y := by
    calc W * e = ∑ b ∈ B', β b * (Y * β (star b) * e) := by
          simp only [hW, Finset.sum_mul, mul_assoc]
      _ = ∑ b ∈ B', β (b * ((T.sub n).condExp (star b * 1) : T.obj (n + 1))) * Y := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hYe, ← hslide, mul_one, map_mul, mul_assoc]
      _ = Y := by rw [← Finset.sum_mul, ← map_sum, hrec, map_one, one_mul]
  have heW : e * W = Y := by
    calc e * W = ∑ b ∈ B', e * β b * Y * β (star b) := by
          simp only [hW, Finset.mul_sum, mul_assoc]
      _ = ∑ b ∈ B', Y * β (((T.sub n).condExp (1 * b) : T.obj (n + 1)) * star b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [heY, hslide, one_mul, map_mul, mul_assoc]
      _ = Y := by rw [← Finset.mul_sum, ← map_sum, hrec', map_one, mul_one]
  refine ⟨W, (T.mem_higherRelativeCommutant_iff _ W).2 fun a => ?_, hWe.symm, fun Z hZ => ?_⟩
  · choose m hm using fun b : T.obj (n + 1) => hP.exists_mul_proj_eq hB' (a * T.incl (n + 1) b)
    have ha : κ a = ∑ b ∈ B', β (m b) * e * β (star b) := by
      conv_lhs => rw [← mul_one a, ← hP.sum_ι_mul_proj_mul_ι hB', Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, ← mul_assoc, hm b, map_mul, map_mul]
      rfl
    show κ a * W = W * κ a
    rw [ha, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc β (m b) * e * β (star b) * W = β (m b) * (e * W) * β (star b) := by
          rw [mul_assoc, hcomm]; simp only [mul_assoc]
      _ = β (m b) * (W * e) * β (star b) := by rw [heW, hWe]
      _ = _ := by rw [← mul_assoc (β (m b)), hcomm]; simp only [mul_assoc]
  · have hZκ : ∀ a, κ a * Z = Z * κ a := (T.mem_higherRelativeCommutant_iff _ Z).1 hZ
    have hZe : e * Z = Z * e := hZκ _
    have hZβ : ∀ x, β x * Z = Z * β x := fun x => hZκ _
    have hZX : Z * X ∈ T.higherRelativeCommutant (show n + 1 ≤ j by omega) := by
      refine mul_mem ((T.mem_higherRelativeCommutant_iff _ Z).2 fun x => ?_) hX
      rw [← T.inclLE_trans (n + 1).le_succ h, StarAlgHom.comp_apply]
      exact hZκ _
    have hterm : ∀ b, tr (Z * (β b * Y * β (star b))) =
        ((N.index.toReal⁻¹ : ℝ) : ℂ) * tr (b * star b) * tr (Z * X) := by
      intro b
      set c := star b * b
      calc tr (Z * (β b * Y * β (star b)))
          = tr (β (star b) * (Z * (β b * Y))) := by
            rw [← mul_assoc, tr_mul_comm]
        _ = tr (Z * β c * e * X * e) := by
            rw [← mul_assoc, hZβ, map_mul β]
            simp only [hY, mul_assoc]
        _ = tr (Z * (e * β c * e) * X) := by
            rw [tr_mul_comm]
            simp only [← mul_assoc, hZe]
        _ = tr (κ (T.incl (n + 1) ((T.sub n).condExp c : T.obj (n + 1)) * T.proj n) * (Z * X)) := by
            rw [hE, ← mul_assoc, ← hZβ, map_mul κ, ← he]
            change tr (β _ * Z * e * X) = tr (β _ * e * (Z * X))
            rw [mul_assoc (β _) Z e, ← hZe]
            simp only [mul_assoc]
        _ = _ := by
            obtain ⟨a, ha⟩ : ((T.sub n).condExp c : T.obj (n + 1)) ∈ Set.range (T.incl n) :=
              T.coe_sub n ▸ ((T.sub n).condExp c).2
            rw [← ha, hκ, T.tr_mul_proj_mul_of_isExtremal hN h a hZX, ← T.tr_incl n, ha,
              Subfactor.trace_condExp, tr_mul_comm (star b)]
            ring
    rw [hW, Finset.mul_sum, map_sum, Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_mul,
      ← Finset.mul_sum, hidx, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 T.inv_index_pos.ne'),
      one_mul]

end JonesTower

end Canon.Subfactor

end
