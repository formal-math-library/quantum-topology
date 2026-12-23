import Canon.Other.Proofs.Lemmas.Subfactor.GraphGrowth
import Canon.Other.Proofs.Lemmas.Subfactor.ExtremalCriterion
import Canon.Other.Proofs.Lemmas.Subfactor.CommutantExpectation
import Canon.Other.Proofs.Lemmas.Subfactor.CommutantLattice
import Canon.Other.Proofs.Lemmas.Subfactor.TowerRowData

/-!
# An amenable subfactor is extremal

Let `p` be a projection of `N′ ∩ M` with `t = tr p` and weight `w = ∑ tr (b p b⋆)`, and let
`s = √(t w) + √((1 - t) ([M : N] - w))`. The transfer along bases gives such a projection with
the same `s` at every step of a Jones tower, and their products split the unit of `N′ ∩ M_n` into
`2 ^ n` projections `R` with `∑ √(tr R · weight R) ≤ s ^ n`. As `tr q · weight q ≥ 1` at every
minimal projection `q`, at most `s ^ n` walks of length `n` leave the base point of the principal
graph, whose norm is thus at most `s`; and `s ^ 2 < [M : N]` unless `w = t [M : N]`.

## Main results

* `Canon.Subfactor.IsAmenable.isExtremal`
* `Canon.Subfactor.IsAmenable.exists_isStandardInvariant`

## See more

S. Popa, *Classification of amenable subfactors of type II*, Acta Math. 172 (1994).
-/

noncomputable section

open scoped ComplexOrder ENNReal
open Module

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

section Counting

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]

/-- If `φ q · ω q ≥ 1` at all minimal projections then a projection is the sum of at most
`√(φ R · ω R)` minimal ones. -/
theorem sum_finrank_cornerSubspace_le [StarModule ℂ A] {φ ω : A →ₗ[ℂ] ℂ}
    (hφ : ∀ x, x ≠ 0 → 0 < φ (star x * x)) {S : Finset A} (hS : ∀ s ∈ S, IsMinimalProjection s)
    (hS' : ∀ q, IsMinimalProjection q → ∃! s, s ∈ S ∧ ∃ v, star v * v = q ∧ v * star v = s)
    (hω : ∀ q, IsMinimalProjection q → 1 ≤ (φ q).re * (ω q).re)
    {R : A} (hR : IsStarProjection R) :
    ((∑ s ∈ S, finrank ℂ (cornerSubspace R s) : ℕ) : ℝ) ≤
      Real.sqrt (φ R).re * Real.sqrt (ω R).re := by
  classical
  obtain ⟨n, q, hq, hort, rfl⟩ := exists_isMinimalProjection_sum_eq hR
  have hone : ∀ i, ∑ s ∈ S, finrank ℂ (cornerSubspace (q i) s) = 1 := fun i => by
    obtain ⟨t, ⟨ht, hv⟩, huniq⟩ := hS' _ (hq i)
    rw [Finset.sum_eq_single t (fun s hs hst => ?_) (fun h => absurd ht h),
      (hq i).finrank_cornerSubspace hφ (hS t ht), if_pos hv]
    rw [(hq i).finrank_cornerSubspace hφ (hS s hs), if_neg fun hw => hst (huniq s ⟨hs, hw⟩)]
  rw [Finset.sum_congr rfl fun s hs =>
    finrank_cornerSubspace_sum (fun i => (hq i).1) hort (hS s hs).1, Finset.sum_comm,
    Finset.sum_congr rfl fun i _ => hone i, map_sum, map_sum, Complex.re_sum, Complex.re_sum]
  have ht : ∀ i, 0 < (φ (q i)).re := fun i => by
    have h := hφ (q i) (hq i).2.1
    rw [(hq i).1.isSelfAdjoint.star_eq, (hq i).1.isIdempotentElem.eq] at h
    exact (Complex.pos_iff.1 h).1
  have hw : ∀ i, 0 ≤ (ω (q i)).re := fun i => by
    nlinarith [hω _ (hq i), ht i]
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le Finset.univ (fun i => (ht i).le) hw)
  push_cast
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.sqrt_mul (ht i).le, Real.one_le_sqrt]
  exact hω _ (hq i)

end Counting

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M}

/-- The number `√(t w) + √((1 - t) (d - w))`: it is `√d` exactly for `w = t d`. -/
def balance (d t w : ℝ) : ℝ :=
  Real.sqrt (t * w) + Real.sqrt ((1 - t) * (d - w))

/-- A balance that is as large as `√d` forces `w = t d`. -/
theorem eq_mul_of_le_balance_sq {d t w : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ d)
    (h : d ≤ balance d t w ^ 2) : w = t * d := by
  rw [balance, Real.sqrt_mul ht, Real.sqrt_mul (sub_nonneg.2 ht')] at h
  have ha := Real.mul_self_sqrt ht
  have hb := Real.mul_self_sqrt hw
  have hc := Real.mul_self_sqrt (sub_nonneg.2 ht')
  have hd := Real.mul_self_sqrt (sub_nonneg.2 hw')
  set a := Real.sqrt t
  set b := Real.sqrt w
  set c := Real.sqrt (1 - t)
  set e := Real.sqrt (d - w)
  have hid : (a * b + c * e) ^ 2 + (a * e - c * b) ^ 2 = d := by
    linear_combination (b * b + e * e) * ha + (b * b + e * e) * hc + hb + hd
  have hz : a * e - c * b = 0 := by nlinarith [sq_nonneg (a * e - c * b)]
  have h2 : t * (d - w) = (1 - t) * w := by
    linear_combination (a * e + c * b) * hz - (d - w) * ha - a * a * hd + w * hc + c * c * hb
  linarith

namespace JonesTower

variable (T : N.JonesTower)

open Classical in
/-- Every step of a tower has a basis and a projection of the same balance as the first one. -/
theorem exists_balance_step {B : Finset M} (hB : N.IsPimsnerPopaBasis B) {p : M}
    (hp : IsStarProjection p) (hpc : ∀ a : N, (a : M) * p = p * (a : M)) (j : ℕ) :
    ∃ (B' : Finset (T.obj (j + 1))) (P : T.obj (j + 1)), (T.sub j).IsPimsnerPopaBasis B' ∧
      IsStarProjection P ∧ (∀ a, T.incl j a * P = P * T.incl j a) ∧
      balance N.index.toReal (tr P).re (∑ b ∈ B', tr (b * P * star b)).re =
        balance N.index.toReal (tr p).re (∑ b ∈ B, tr (b * p * star b)).re := by
  induction j with
  | zero =>
    refine ⟨B.image T.iso₁, T.iso₁ p, T.isPimsnerPopaBasis_sub_zero hB, hp.map T.iso₁,
      fun a => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := EquivLike.surjective T.iso₀ a
      rw [T.incl_iso₀, ← map_mul, ← map_mul, hpc]
    · rw [Finset.sum_image (EquivLike.injective T.iso₁).injOn]
      simp only [← map_star, ← map_mul, T.tr_iso₁]
  | succ j ih =>
    obtain ⟨B', P, hB', hP, hPc, hbal⟩ := ih
    have hI := inv_pos.1 T.inv_index_pos
    have hδδ : ((√N.index.toReal : ℝ) : ℂ) * star ((√N.index.toReal : ℝ) : ℂ) =
        (N.index.toReal : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hI.le]
    have hδ : ((√N.index.toReal : ℝ) : ℂ) * star ((√N.index.toReal : ℝ) : ℂ) *
        ((N.index.toReal⁻¹ : ℝ) : ℂ) = 1 := by
      rw [hδδ, ← Complex.ofReal_mul, mul_inv_cancel₀ hI.ne', Complex.ofReal_one]
    have hBC := T.isBasicConstruction j
    have hc : ∀ a : T.sub j, (a : T.obj (j + 1)) * P = P * (a : T.obj (j + 1)) := fun a => by
      obtain ⟨b, hb⟩ : (a : T.obj (j + 1)) ∈ Set.range (T.incl j) := T.coe_sub j ▸ a.2
      rw [← hb, hPc]
    obtain ⟨z, hz, hze, hez, htr, hw⟩ :=
      hBC.exists_transfer (T.tr_incl_mul_proj j) hB' hc ((√N.index.toReal : ℝ) : ℂ)
    have hinj : Set.InjOn (fun b => T.incl (j + 1) b * (((√N.index.toReal : ℝ) : ℂ) • T.proj j))
        B' := fun b _ b' _ h => by
      simp only [mul_smul_comm] at h
      exact hBC.ι_mul_proj_injective (smul_right_injective _
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hI).ne') h)
    refine ⟨_, z, (hBC.isPimsnerPopaBasis_image (T.tr_incl (j + 1)) (T.coe_sub (j + 1))
      (T.isBasicConstruction (j + 1)) hB' (T.tr_incl_mul_proj j) hδ).1,
      hBC.isStarProjection_of_mul_proj hB' hP hz hze hez, hz, ?_⟩
    rw [Finset.sum_image hinj, hw, htr, hδδ, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← hbal, balance, balance]
    have e1 : ∀ t w : ℝ, N.index.toReal⁻¹ * w * (N.index.toReal * t) = t * w ∧
        (1 - N.index.toReal⁻¹ * w) * (N.index.toReal - N.index.toReal * t) =
          (1 - t) * (N.index.toReal - w) := fun t w => by
      constructor <;> field_simp
    rw [(e1 _ _).1, (e1 _ _).2]

open Classical in
/-- If every step has a projection of balance `s` then for each `n` there are a basis of
`P_n` over `P_0` and a partition of the unit of `P_0′ ∩ P_n` into projections `R` with
`∑ √(tr R · weight R) ≤ s ^ n`. -/
theorem exists_partition {s : ℝ}
    (hstep : ∀ j, ∃ (B : Finset (T.obj (j + 1))) (P : T.obj (j + 1)),
      (T.sub j).IsPimsnerPopaBasis B ∧ IsStarProjection P ∧
      (∀ a, T.incl j a * P = P * T.incl j a) ∧
      balance N.index.toReal (tr P).re (∑ b ∈ B, tr (b * P * star b)).re = s) (n : ℕ) :
    ∃ (κ : Type u) (_ : Fintype κ) (b : κ → T.obj n) (J : Type) (_ : Fintype J) (R : J → T.obj n),
      (∀ x, ∑ i, b i * ((ofRange (T.inclLE n.zero_le) (T.tr_inclLE n.zero_le)).condExp
        (star (b i) * x) : T.obj n) = x) ∧
      (∀ j, IsStarProjection (R j) ∧ R j ∈ T.higherRelativeCommutant n.zero_le) ∧
      (∀ i j, i ≠ j → R i * R j = 0) ∧ ∑ j, R j = 1 ∧
      ∑ j, Real.sqrt (tr (R j)).re * Real.sqrt (weight b (R j)).re ≤ s ^ n := by
  induction n with
  | zero =>
    refine ⟨PUnit, inferInstance, fun _ => 1, PUnit, inferInstance, fun _ => 1, fun x => ?_,
      fun _ => ⟨.one _, one_mem _⟩, fun i j h => absurd (Subsingleton.elim i j) h, by simp,
      le_of_eq ?_⟩
    · have hx : x ∈ ofRange (T.inclLE (le_refl 0)) (T.tr_inclLE (le_refl 0)) :=
        ⟨x, by simp⟩
      simpa using congrArg Subtype.val (((ofRange _ _).condExp_coe ⟨x, hx⟩))
    · simp [weight_apply, tr_one]
  | succ n ih =>
    obtain ⟨κ, _, b, J, _, R, hb, hR, hort, hone, hle⟩ := ih
    obtain ⟨B, P, hB, hP, hPc, hbal⟩ := hstep n
    set F := ofRange (T.inclLE n.zero_le) (T.tr_inclLE n.zero_le) with hF
    have hmem : ∀ a, T.incl n a ∈ T.sub n := fun a => by
      rw [← SetLike.mem_coe, T.coe_sub]; exact ⟨a, rfl⟩
    choose Z hZ using fun x : T.obj (n + 1) =>
      (T.coe_sub n ▸ ((T.sub n).condExp x).2 :
        ((T.sub n).condExp x : T.obj (n + 1)) ∈ Set.range (T.incl n))
    have hmulZ : ∀ a x, Z (T.incl n a * x) = a * Z x := fun a x => by
      refine injective_of_tr_eq _ (T.tr_incl n) ?_
      rw [hZ, map_mul (T.incl n), hZ]
      exact congrArg Subtype.val ((T.sub n).condExp_mul_left ⟨_, hmem a⟩ x)
    have hE : ∀ x, ((ofRange (T.inclLE (n + 1).zero_le) (T.tr_inclLE _)).condExp x :
        T.obj (n + 1)) = T.incl n (F.condExp (Z x) : T.obj n) := fun x => by
      obtain ⟨a, ha⟩ := (F.condExp (Z x)).2
      have hm : T.incl n (F.condExp (Z x) : T.obj n) ∈
          ofRange (T.inclLE (n + 1).zero_le) (T.tr_inclLE _) :=
        ⟨a, by rw [T.inclLE_succ n.zero_le]; exact congrArg (T.incl n) ha⟩
      refine congrArg Subtype.val (Subfactor.condExp_eq_of_trace_mul _ (a := ⟨_, hm⟩) fun y => ?_)
      obtain ⟨c, hc⟩ := y.2
      have hc' : (y : T.obj (n + 1)) = T.incl n (T.inclLE n.zero_le c) := by
        rw [← hc, T.inclLE_succ n.zero_le]; rfl
      rw [hc', ← map_mul, T.tr_incl]
      refine (F.trace_mul_condExp ⟨_, mem_ofRange _ _ c⟩ (Z x)).trans ?_
      rw [← T.tr_incl n, map_mul, hZ]
      exact (T.sub n).trace_mul_condExp ⟨_, hmem _⟩ x
    have hnew : ∀ x, ∑ i : B × κ, (i.1 : T.obj (n + 1)) * T.incl n (b i.2) *
        ((ofRange (T.inclLE (n + 1).zero_le) (T.tr_inclLE _)).condExp
          (star ((i.1 : T.obj (n + 1)) * T.incl n (b i.2)) * x) : T.obj (n + 1)) = x := fun x => by
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [← (isPimsnerPopaBasis_iff _ _).1 hB x, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [hE, star_mul, ← map_star, mul_assoc, hmulZ]
      rw [← hZ, ← Finset.mul_sum]
      simp only [← map_mul, ← map_sum, hb]
    -- the projections `R P` and `R (1 - P)`
    let Q : Bool → T.obj (n + 1) := fun k => if k then P else 1 - P
    have hQ : ∀ k, IsStarProjection (Q k) ∧ ∀ a, T.incl n a * Q k = Q k * T.incl n a := fun k => by
      cases k
      · exact ⟨hP.one_sub, fun a => by
          show T.incl n a * (1 - P) = (1 - P) * T.incl n a
          rw [mul_sub, mul_one, sub_mul, one_mul, hPc]⟩
      · exact ⟨hP, hPc⟩
    have hQQ : ∀ k l, k ≠ l → Q k * Q l = 0 := fun k l h => by
      cases k <;> cases l <;>
        simp_all [Q, mul_sub, sub_mul, hP.isIdempotentElem.eq]
    have hcF : ∀ j (a : F), (a : T.obj n) * R j = R j * (a : T.obj n) := fun j a => by
      obtain ⟨c, hc⟩ := a.2
      rw [← hc]
      exact (T.mem_higherRelativeCommutant_iff _ _).1 (hR j).2 c
    have hcs : ∀ k, ∀ a : T.sub n, (a : T.obj (n + 1)) * Q k = Q k * (a : T.obj (n + 1)) :=
      fun k a => by
        obtain ⟨c, hc⟩ : (a : T.obj (n + 1)) ∈ Set.range (T.incl n) := T.coe_sub n ▸ a.2
        rw [← hc, (hQ k).2]
    have htr : ∀ j k, tr (T.incl n (R j) * Q k) = tr (R j) * tr (Q k) := fun j k => by
      rw [← (T.sub n).trace_mul_condExp ⟨_, hmem (R j)⟩ (Q k),
        condExp_eq_trace_of_commute (hcs k), mul_smul_comm, mul_one, map_smul, T.tr_incl,
        smul_eq_mul, mul_comm]
    set B' : B × κ → T.obj (n + 1) := fun i => (i.1 : T.obj (n + 1)) * T.incl n (b i.2) with hB'
    have hwt : ∀ j k, weight B' (T.incl n (R j) * Q k) =
        weight b (R j) * ∑ c ∈ B, tr (c * Q k * star c) := fun j k => by
      have h1 : ∀ c : T.obj (n + 1), ∑ i, tr (c * T.incl n (b i) * (T.incl n (R j) * Q k) *
          star (c * T.incl n (b i))) = weight b (R j) * tr (c * Q k * star c) := fun c => by
        have h2 : ∀ i, c * T.incl n (b i) * (T.incl n (R j) * Q k) * star (c * T.incl n (b i)) =
            c * T.incl n (b i * R j * star (b i)) * Q k * star c := fun i => by
          rw [star_mul, ← map_star, map_mul, map_mul]
          simp only [mul_assoc]
          rw [← mul_assoc (Q k), ← (hQ k).2, mul_assoc]
        simp only [h2]
        rw [← map_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum,
          sum_conj_eq_weight_smul hb (hcF j), map_smul, map_one, mul_smul_comm, mul_one,
          smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]
      rw [weight_apply, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_coe_sort B]
      exact Finset.sum_congr rfl fun c _ => h1 c
    refine ⟨B × κ, inferInstance, B', J × Bool, inferInstance,
      fun i => T.incl n (R i.1) * Q i.2, hnew, fun i => ⟨?_, mul_mem ?_ ?_⟩, fun i i' h => ?_, ?_,
      ?_⟩
    · exact ((hR i.1).1.map (T.incl n)).mul (hQ i.2).1 ((hQ i.2).2 (R i.1))
    · exact T.incl_mem_higherRelativeCommutant n.zero_le (hR i.1).2
    · refine (T.mem_higherRelativeCommutant_iff _ _).2 fun a => ?_
      rw [T.inclLE_succ n.zero_le]
      exact (hQ i.2).2 _
    · have hswap : T.incl n (R i.1) * Q i.2 * (T.incl n (R i'.1) * Q i'.2) =
          T.incl n (R i.1 * R i'.1) * (Q i.2 * Q i'.2) := by
        rw [mul_assoc, ← mul_assoc (Q i.2), ← (hQ i.2).2, map_mul]
        simp only [mul_assoc]
      rw [hswap]
      rcases eq_or_ne i.1 i'.1 with h1 | h1
      · rw [hQQ _ _ fun h2 => h (Prod.ext h1 h2), mul_zero]
      · rw [hort _ _ h1, map_zero, zero_mul]
    · rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, Fintype.sum_bool, Q, if_true, Bool.false_eq_true, if_false,
        add_sub_cancel, mul_one, ← map_sum, hone, map_one]
    · rw [Fintype.sum_prod_type, pow_succ]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hle
        (hbal ▸ add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hre : ∀ k,
          Real.sqrt (tr (T.incl n (R j) * Q k)).re *
            Real.sqrt (weight B' (T.incl n (R j) * Q k)).re =
          Real.sqrt (tr (R j)).re * Real.sqrt (weight b (R j)).re *
            Real.sqrt ((tr (Q k)).re * (∑ c ∈ B, tr (c * Q k * star c)).re) := fun k => by
        obtain ⟨ht, hti⟩ := Complex.nonneg_iff.1 (tr_projection_nonneg (hR j).1)
        obtain ⟨hu, hui⟩ := Complex.nonneg_iff.1 (weight_projection_nonneg b (hR j).1)
        obtain ⟨ht', -⟩ := Complex.nonneg_iff.1 (tr_projection_nonneg (hQ k).1)
        rw [htr, hwt, Complex.mul_re, Complex.mul_re, ← hti, ← hui, zero_mul, sub_zero, zero_mul,
          sub_zero, Real.sqrt_mul ht, Real.sqrt_mul hu, Real.sqrt_mul ht']
        ring
      rw [Fintype.sum_bool, hre, hre, ← mul_add, ← hbal, balance]
      simp only [Q, if_true, Bool.false_eq_true, if_false, mul_sub, mul_one, sub_mul, map_sub,
        Finset.sum_sub_distrib, Complex.sub_re, tr_one, Complex.one_re, T.sum_tr_basis n hB,
        Complex.ofReal_inv, inv_inv, Complex.ofReal_re]

open Classical in
/-- The principal graph has norm at most the balance of any projection of `N′ ∩ M`. -/
theorem graphNorm_le_balance {B : Finset M} (hB : N.IsPimsnerPopaBasis B) {p : M}
    (hp : IsStarProjection p) (hpc : ∀ a : N, (a : M) * p = p * (a : M)) :
    T.principalGraph.graphNorm ≤ ENNReal.ofReal
      (balance N.index.toReal (tr p).re (∑ b ∈ B, tr (b * p * star b)).re) := by
  have hrow := T.isRowData_evenRow
  have := T.finiteDimensional_evenRow
  refine PointedGraph.graphNorm_le_of_walkCount_le _
    (fun x => ⟨_, (hrow.walkCount_level_ne_zero (T.isMinimalProjection_one 0) x).1⟩)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun n => ?_
  obtain ⟨κ, _, b, J, _, R, hb, hR, hort, hone, hle⟩ :=
    T.exists_partition (T.exists_balance_step hB hp hpc) n
  obtain ⟨S, hS, hS'⟩ := exists_minimalProjection_representatives (hrow.trace_pos n)
  refine (hrow.tsum_walkCount_eq (T.isMinimalProjection_one 0) n hS hS').trans_le ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hle)
  let R' : J → T.evenRow n := fun j => ⟨R j, (hR j).2⟩
  have hR' : ∀ j, IsStarProjection (R' j) := fun j =>
    ⟨Subtype.ext (hR j).1.isIdempotentElem.eq, Subtype.ext (hR j).1.isSelfAdjoint.star_eq⟩
  have hort' : ∀ i j, i ≠ j → R' i * R' j = 0 := fun i j h => Subtype.ext (hort i j h)
  have hone' : ∑ j, R' j = 1 := Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum]; exact hone
  rw [← hone', Finset.sum_congr rfl fun s hs => finrank_cornerSubspace_sum hR' hort' (hS s hs).1,
    Finset.sum_comm, Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ => sum_finrank_cornerSubspace_le
    (φ := T.commutantTr n.zero_le)
    (ω := (weight b).comp (T.higherRelativeCommutant n.zero_le).toSubalgebra.val.toLinearMap)
    (hrow.trace_pos n) hS hS' (fun q hq => ?_) (hR' j)
  refine one_le_trace_mul_weight hb
    ⟨congrArg Subtype.val hq.1.isIdempotentElem.eq, congrArg Subtype.val hq.1.isSelfAdjoint⟩
    (fun h => hq.2.1 (Subtype.ext h)) fun a => ?_
  obtain ⟨c, hc⟩ := a.2
  rw [← hc]
  exact (T.mem_higherRelativeCommutant_iff _ _).1 q.2 c

end JonesTower

/-- An amenable subfactor is extremal. -/
theorem IsAmenable.isExtremal (h : N.IsAmenable) : N.IsExtremal := by
  classical
  obtain ⟨hfin, T, hT⟩ := h
  obtain ⟨B, hB⟩ := N.exists_isPimsnerPopaBasis hfin
  have hcomm : ∀ x ∈ N.relativeCommutant, ∀ a : N, (a : M) * x = x * (a : M) := fun x hx a => by
    rw [relativeCommutant, StarSubalgebra.mem_centralizer_iff] at hx
    exact (hx _ a.2).1
  let f : M →ₗ[ℂ] ℂ := weight (fun b : B => (b : M)) - (N.index.toReal : ℂ) • tr
  have hwB : ∀ x, weight (fun b : B => (b : M)) x = ∑ b ∈ B, tr (b * x * star b) := fun x => by
    rw [weight_apply]
    exact Finset.sum_coe_sort B fun b => tr (b * x * star b)
  -- the defect vanishes at projections
  have hproj : ∀ p ∈ N.relativeCommutant, IsStarProjection p → f p = 0 := by
    intro p hp hpp
    obtain ⟨ht, hti⟩ := Complex.nonneg_iff.1 (tr_projection_nonneg hpp)
    obtain ⟨hw, hwi⟩ := Complex.nonneg_iff.1 (weight_projection_nonneg (fun b : B => (b : M)) hpp)
    obtain ⟨ht', -⟩ := Complex.nonneg_iff.1 (tr_projection_nonneg hpp.one_sub)
    obtain ⟨hw', -⟩ :=
      Complex.nonneg_iff.1 (weight_projection_nonneg (fun b : B => (b : M)) hpp.one_sub)
    have hone : weight (fun b : B => (b : M)) 1 = (N.index.toReal : ℂ) := by
      have h1 := T.sum_tr_basis 0 (T.isPimsnerPopaBasis_sub_zero hB)
      rw [Finset.sum_image (EquivLike.injective T.iso₁).injOn, Complex.ofReal_inv, inv_inv] at h1
      simp only [← map_star, ← map_mul, T.tr_iso₁] at h1
      rw [hwB]
      simpa using h1
    rw [map_sub, tr_one, Complex.sub_re, Complex.one_re] at ht'
    rw [map_sub, hone, Complex.sub_re, Complex.ofReal_re] at hw'
    have hle := T.graphNorm_le_balance hB hpp (hcomm p hp)
    rw [← hwB] at hle
    have hI : ENNReal.ofReal N.index.toReal ≤ ENNReal.ofReal
        (balance N.index.toReal (tr p).re (weight (fun b : B => (b : M)) p).re ^ 2) := by
      calc ENNReal.ofReal N.index.toReal = T.principalGraph.graphNorm ^ 2 := by
            rw [ENNReal.ofReal_toReal hfin, hT]
        _ ≤ _ := by
            rw [ENNReal.ofReal_pow
              (show 0 ≤ balance _ _ _ from add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
            gcongr
    have heq := eq_mul_of_le_balance_sq ht (sub_nonneg.1 ht') hw (sub_nonneg.1 hw')
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hI)
    refine Complex.ext ?_ ?_
    · simp [f, heq, mul_comm]
    · simp [f, ← hwi, ← hti]
  refine isExtremal_of_sum_tr_eq hB fun x hx => ?_
  -- the defect is tracial on the relative commutant
  obtain ⟨τ, h1, hτ, hpos⟩ := N.exists_trace_commutantL2 hfin
  have hweight : ∀ y (hy : y ∈ N.relativeCommutant), weight (fun b : B => (b : M)) y =
      (N.index.toReal : ℂ) * τ ⟨leftMul y, leftMul_mem_commutantL2 hy⟩ := fun y hy => by
    rw [apply_leftMul_eq_sum_tr hB h1 hτ hpos hy, ← mul_assoc, Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (inv_pos.1 T.inv_index_pos).ne'), one_mul, hwB]
  have hftr : ∀ y ∈ N.relativeCommutant, ∀ z ∈ N.relativeCommutant, f (y * z) = f (z * y) := by
    intro y hy z hz
    have hmul : ∀ a b (ha : a ∈ N.relativeCommutant) (hb : b ∈ N.relativeCommutant),
        (⟨leftMul (a * b), leftMul_mem_commutantL2 (mul_mem ha hb)⟩ : N.commutantL2) =
          ⟨leftMul a, leftMul_mem_commutantL2 ha⟩ * ⟨leftMul b, leftMul_mem_commutantL2 hb⟩ :=
      fun a b _ _ => Subtype.ext (map_mul leftMul a b)
    simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, hweight _ (mul_mem hy hz),
      hweight _ (mul_mem hz hy), hmul y z hy hz, hmul z y hz hy]
    rw [hτ, tr_mul_comm]
  -- minimal projections of `N′ ∩ M`
  have := T.finiteDimensional_evenRow 1
  obtain ⟨n, q, hq, -, hsum⟩ :=
    exists_isMinimalProjection_sum_eq (A := T.evenRow 1) (.one _)
  have hrc : ∀ y : T.evenRow 1, T.iso₁.symm (y : T.obj 1) ∈ N.relativeCommutant := fun y => by
    rw [relativeCommutant, StarSubalgebra.mem_centralizer_iff]
    have key : ∀ a : N, (a : M) * T.iso₁.symm (y : T.obj 1) = T.iso₁.symm (y : T.obj 1) * a :=
      fun a => by
        refine EquivLike.injective T.iso₁ ?_
        rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply, ← T.incl_iso₀]
        have hy := (T.mem_higherRelativeCommutant_iff _ _).1 y.2 (T.iso₀ a)
        rwa [T.inclLE_succ (le_refl 0), T.inclLE_self, StarAlgHom.comp_id] at hy
    exact fun g hg => ⟨key ⟨g, hg⟩, key ⟨star g, star_mem hg⟩⟩
  have hx1 : T.iso₁ x ∈ T.higherRelativeCommutant (Nat.zero_le 1) := by
    refine (T.mem_higherRelativeCommutant_iff _ _).2 fun a => ?_
    obtain ⟨a, rfl⟩ := EquivLike.surjective T.iso₀ a
    rw [T.inclLE_succ (le_refl 0), T.inclLE_self, StarAlgHom.comp_id, T.incl_iso₀, ← map_mul,
      ← map_mul, hcomm x hx a]
  have hterm : ∀ i, f (T.iso₁.symm (q i : T.obj 1) * x) = 0 := fun i => by
    set p := T.iso₁.symm (q i : T.obj 1) with hpdef
    have hpp : IsStarProjection p := IsStarProjection.map
      ⟨congrArg Subtype.val (hq i).1.isIdempotentElem.eq,
        congrArg Subtype.val (hq i).1.isSelfAdjoint⟩ T.iso₁.symm
    obtain ⟨c, hc⟩ :=
      (hq i).exists_mul_mul_eq_smul (T.isRowData_evenRow.trace_pos 1) ⟨T.iso₁ x, hx1⟩
    have hc' : p * x * p = c • p := by
      refine EquivLike.injective T.iso₁ ?_
      rw [map_mul, map_mul, map_smul, hpdef, StarAlgEquiv.apply_symm_apply]
      exact congrArg Subtype.val hc
    calc f (p * x) = f (p * (p * x)) := by rw [← mul_assoc, hpp.isIdempotentElem.eq]
      _ = f (p * x * p) := hftr _ (hrc _) _ (mul_mem (hrc _) hx)
      _ = 0 := by rw [hc', map_smul, hproj p (hrc _) hpp, smul_zero]
  have hfx : f x = 0 := by
    have hone : ∑ i, T.iso₁.symm (q i : T.obj 1) = 1 := by
      rw [← map_sum, ← AddSubmonoidClass.coe_finsetSum, hsum, OneMemClass.coe_one, map_one]
    rw [← one_mul x, ← hone, Finset.sum_mul, map_sum, Finset.sum_eq_zero fun i _ => hterm i]
  rw [← hwB]
  exact sub_eq_zero.1 hfx

/-- An amenable subfactor has a standard invariant. -/
theorem IsAmenable.exists_isStandardInvariant (h : N.IsAmenable) :
    ∃ L, N.IsStandardInvariant L :=
  exists_isStandardInvariant_of_isExtremal h.1 h.isExtremal

end Canon.Subfactor

end
