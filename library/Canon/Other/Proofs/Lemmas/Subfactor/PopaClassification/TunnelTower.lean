import Canon.Other.Proofs.Lemmas.Subfactor.CommutantShift
import Canon.Other.Proofs.Lemmas.Subfactor.FactorSimple
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelFrame
import Canon.Other.Proofs.Lemmas.Subfactor.RightMultiplication
import Canon.Other.Proofs.Lemmas.Subfactor.TowerLift
import Canon.Other.Proofs.Lemmas.Subfactor.TowerUnion

/-!
# A tunnel against a tower

On `L²(M)` the commutants of the right multiplications by the levels `S n` of a tunnel form a
Jones tower of `S 1 ⊆ M`: the commutant at level `n` is `P (n + 1)`, and the right multiplication by
`e k` is the Jones projection `e (k + 2)`. So right multiplication carries the relative commutants
`S b′ ∩ S a` antimultiplicatively onto `P (a + 1)′ ∩ P (b + 1)`. For an extremal first step the
trace is kept: it is the only tracial state of `P (n + 1)`, and a frame of `M` over `S n` computes
it from the vectors of the frame.

## Main results

* `Canon.Subfactor.PopaClassification.IsTunnel.exists_commutantModel`
* `Canon.Subfactor.PopaClassification.IsTunnel.exists_regionMap`
-/

noncomputable section

open scoped InnerProductSpace

universe u

namespace Canon.Subfactor.PopaClassification

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ}

/-- A right multiplication lies in the commutant of the right multiplications by a level exactly
when the element commutes with the level. -/
theorem rightMul_mem_basicConstruction_iff {P : Subfactor M} {x : M} :
    rightMul x ∈ P.basicConstruction ↔ ∀ y ∈ P, y * x = x * y := by
  rw [P.mem_basicConstruction_iff_commute_rightMul]
  simp only [← rightMul_mul, (rightMul_injective (M := M)).eq_iff, Subtype.forall]

theorem commute_rightMul_of_mem {P : Subfactor M} {x : M} (hx : x ∈ P) {T : L2 M →L[ℂ] L2 M}
    (hT : T ∈ P.basicConstruction) : T * rightMul x = rightMul x * T :=
  P.commute_rightMul_of_mem_basicConstruction hT ⟨x, hx⟩

namespace IsExpansion

/-- A finite expansion of `M` gives finite index. -/
theorem hasFiniteIndex {i n : ℕ} {ι : Type*} [Fintype ι] {b : ι → M} (hb : IsExpansion S i n b)
    (hi : ∀ x : M, x ∈ S i) : (S n).HasFiniteIndex := by
  rw [HasFiniteIndex, index_eq_tsum_of_frame (S n) (fun k : ι => star (b k)) fun y => ?_,
    tsum_fintype]
  · exact (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top).ne
  · simp only [star_star]
    have h' := congrArg (toL2 (M := M)) (hb.sum_condExp_mul (hi y))
    rw [map_sum] at h'
    exact h' ▸ hasSum_fintype _

/-- A finite expansion of `M` over a level is a basis: `∑ b e b⋆ = 1` on `L²(M)`. -/
theorem sum_leftMul_jonesProjection {i n : ℕ} {ι : Type*} [Fintype ι] {b : ι → M}
    (hb : IsExpansion S i n b) (hi : ∀ x : M, x ∈ S i) :
    ∑ k, leftMul (b k) * (S n).jonesProjection * leftMul (star (b k)) = 1 := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ζ
  simp only [Function.comp_apply, FunLike.coe_sum, Finset.sum_apply, mul_apply_eq_comp,
    one_apply_eq_self, leftMul_toL2, jonesProjection_toL2, ← map_sum]
  rw [← hb.2 x (hi x)]

end IsExpansion

/-- A homomorphism of `P (j + 2)` onto the commutant at level `j + 1`, with `P (j + 1)` going onto
the one at level `j` and the relations of Temperley and Lieb between the image of the Jones
projection and the right multiplication by `e j`. -/
structure IsCommutantStep (S : ℕ → Subfactor M) (e : ℕ → M) (lam : ℝ) (T : (S 1).JonesTower)
    (j : ℕ) (π : T.obj (j + 2) →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M)) : Prop where
  range_eq : Set.range π = ((S (j + 1)).basicConstruction : Set (L2 M →L[ℂ] L2 M))
  range_incl : Set.range (fun x => π (T.incl (j + 1) x)) =
    ((S j).basicConstruction : Set (L2 M →L[ℂ] L2 M))
  proj_mul_proj : rightMul (e j) * π (T.proj j) * rightMul (e j) = (lam : ℂ) • rightMul (e j)
  proj'_mul_proj' : π (T.proj j) * rightMul (e j) * π (T.proj j) = (lam : ℂ) • π (T.proj j)

namespace IsTunnel

variable (h : IsTunnel S e lam)

include h

theorem basicConstruction_mono {i n : ℕ} (hin : i ≤ n) {T : L2 M →L[ℂ] L2 M}
    (hT : T ∈ (S i).basicConstruction) : T ∈ (S n).basicConstruction :=
  ((S n).mem_basicConstruction_iff_commute_rightMul).2 fun s =>
    commute_rightMul_of_mem (h.subset hin s.2) hT

theorem proj_mul_proj_succ_mul_proj (j : ℕ) : e j * e (j + 1) * e j = (lam : ℂ) • e j := by
  rw [h.corner j _ (h.mem (j + 1)), h.condExp_proj (j + 1), smul_one_mul]

theorem proj_succ_mul_proj_mul_proj_succ (j : ℕ) :
    e (j + 1) * e j * e (j + 1) = (lam : ℂ) • e (j + 1) := by
  have hp := h.isStarProjection j
  have hq := h.isStarProjection (j + 1)
  have h1 := h.proj_mul_proj_succ_mul_proj j
  set X := e (j + 1) * e j * e (j + 1) with hX
  have hXX : X * X = (lam : ℂ) • X := by
    calc X * X = e (j + 1) * (e j * (e (j + 1) * e (j + 1)) * e j) * e (j + 1) := by
          simp only [hX, mul_assoc]
      _ = _ := by
          rw [hq.isIdempotentElem.eq, h1, mul_smul_comm, smul_mul_assoc, hX]
  have hXq : X * e (j + 1) = X := by rw [hX, mul_assoc, hq.isIdempotentElem.eq]
  have hqX : e (j + 1) * X = X := by rw [hX, ← mul_assoc, ← mul_assoc, hq.isIdempotentElem.eq]
  have htrq : tr (e (j + 1)) = (lam : ℂ) := by
    simpa [tr_one] using h.tr_mul_proj (j + 1) (one_mem _)
  have htrX : tr X = (lam : ℂ) * lam := by
    rw [hX, tr_mul_comm, ← mul_assoc, hq.isIdempotentElem.eq,
      h.tr_mul_proj j (h.mem (j + 1)), htrq]
  set D := (lam : ℂ) • e (j + 1) - X with hD
  have hDD : D * D = (lam : ℂ) • D := by
    simp only [hD, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hXX, hXq, hqX,
      hq.isIdempotentElem.eq, smul_sub]
    abel
  have hDs : star D = D := by
    simp only [hD, hX, star_sub, star_smul, star_mul, hp.isSelfAdjoint.star_eq,
      hq.isSelfAdjoint.star_eq, Complex.star_def, Complex.conj_ofReal, mul_assoc]
  refine (sub_eq_zero.1 (?_ : D = 0)).symm
  refine eq_zero_of_trace_star_mul_self_re_le_zero ?_
  rw [hDs, hDD, map_smul, hD, map_sub, map_smul, htrq, htrX]
  simp

/-- The relations of `e 0` and the Jones projection of `S 1`. -/
theorem jonesProjection_mul_rightMul_mul :
    (S 1).jonesProjection * rightMul (e 0) * (S 1).jonesProjection =
        (lam : ℂ) • (S 1).jonesProjection ∧
      rightMul (e 0) * (S 1).jonesProjection * rightMul (e 0) = (lam : ℂ) • rightMul (e 0) := by
  have key : ∀ s ∈ S 1, ((S 1).condExp (s * e 0) : M) = (lam : ℂ) • s := fun s hs => by
    have := congrArg Subtype.val ((S 1).condExp_mul_left ⟨s, hs⟩ (e 0))
    simp only [MulMemClass.coe_mul] at this
    rw [this, h.condExp_proj 0, mul_smul_comm, mul_one]
  constructor <;>
  refine ContinuousLinearMap.ext fun ζ => congrFun (denseRange_toL2.equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ζ
  · simp only [Function.comp_apply, mul_apply_eq_comp, smul_apply, rightMul_toL2,
      jonesProjection_toL2]
    rw [key _ ((S 1).condExp x).2, map_smul]
  · obtain ⟨s, hs, hxs⟩ := h.exists_mul_proj_eq 0 (h.top x)
    simp only [Function.comp_apply, mul_apply_eq_comp, smul_apply, rightMul_toL2,
      jonesProjection_toL2]
    rw [hxs, key s hs, smul_mul_assoc, map_smul]

/-- Compressed by the right multiplication by `e j`, the commutant at level `j + 2` is the one at
level `j`. -/
theorem exists_corner (j : ℕ) {Y : L2 M →L[ℂ] L2 M} (hY : Y ∈ (S (j + 2)).basicConstruction) :
    ∃ Z ∈ (S j).basicConstruction, rightMul (e j) * Y * rightMul (e j) = Z * rightMul (e j) := by
  obtain ⟨m, a, ha, hsum⟩ := h.exists_partition j
  have hA := h.isExpansion_partition ha hsum
  set F := rightMul (e j) with hFdef
  have hFF : F * F = F := by rw [hFdef, ← rightMul_mul, (h.isStarProjection j).isIdempotentElem.eq]
  set Y' := F * Y * F with hY'
  have hcomm : ∀ s ∈ S (j + 2), Y' * rightMul s = rightMul s * Y' := fun s hs => by
    have hF : F * rightMul s = rightMul s * F := by
      rw [hFdef, ← rightMul_mul, ← rightMul_mul, h.commute j s hs]
    rw [hY', mul_assoc _ F, hF, ← mul_assoc _ (rightMul s), mul_assoc F Y,
      commute_rightMul_of_mem hs hY, ← mul_assoc, hF]
    simp only [mul_assoc]
  have hY'F : Y' * F = Y' := by rw [hY', mul_assoc, hFF]
  have hFY' : F * Y' = Y' := by rw [hY', ← mul_assoc, ← mul_assoc, hFF]
  set Z := ∑ k, rightMul (star (a k)) * Y' * rightMul (a k) with hZ
  have hZS : ∀ s ∈ S (j + 1), Z * rightMul s = rightMul s * Z := fun s hs => by
    rw [hZ, Finset.mul_sum, Finset.sum_mul, eq_comm]
    calc ∑ k, rightMul s * (rightMul (star (a k)) * Y' * rightMul (a k))
        = ∑ k, ∑ l, rightMul (star (a l)) * Y' *
            rightMul (a k * ((S (j + 2)).condExp (star (a k) * s * a l) : M)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          conv_lhs => rw [← mul_assoc, ← mul_assoc, ← rightMul_mul,
            ← hA.sum_condExp_mul (mul_mem (star_mem (ha k)) hs), rightMul_sum, Finset.sum_mul,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [rightMul_mul, rightMul_mul (a k), mul_assoc (rightMul (star (a l))) _ Y',
            ← hcomm _ ((S (j + 2)).condExp _).2]
          simp only [mul_assoc]
      _ = ∑ l, rightMul (star (a l)) * Y' * rightMul (a l) * rightMul s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [mul_assoc (star (a _)) s (a l)]
          rw [← Finset.mul_sum, ← rightMul_sum, ← hA.2 _ (mul_mem hs (ha l)), rightMul_mul,
            ← mul_assoc]
  have hZF : Z * F = Y' := by
    rw [hZ, Finset.sum_mul]
    calc ∑ k, rightMul (star (a k)) * Y' * rightMul (a k) * F
        = ∑ k, rightMul (((S (j + 2)).condExp (a k) : M) * star (a k)) * Y' := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hF : F * rightMul (a k) * F =
              F * rightMul ((S (j + 2)).condExp (a k) : M) := by
            rw [hFdef, ← rightMul_mul, ← rightMul_mul, ← mul_assoc, h.corner j _ (ha k),
              rightMul_mul]
          conv_lhs => rw [← hY'F, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc F, hF,
            ← mul_assoc Y', hY'F, hcomm _ ((S (j + 2)).condExp _).2, ← mul_assoc]
          rw [rightMul_mul]
      _ = Y' := by
          rw [← Finset.sum_mul, ← rightMul_sum]
          have h1 := hA.sum_condExp_mul (one_mem (S (j + 1)))
          simp only [one_mul] at h1
          rw [h1, rightMul_one, one_mul]
  have hFZ : F * Z = Y' := by
    rw [hZ, Finset.mul_sum]
    calc ∑ k, F * (rightMul (star (a k)) * Y' * rightMul (a k))
        = ∑ k, Y' * rightMul (a k * ((S (j + 2)).condExp (star (a k) * 1) : M)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hF : F * rightMul (star (a k)) * F =
              rightMul ((S (j + 2)).condExp (star (a k)) : M) * F := by
            rw [hFdef, ← rightMul_mul, ← rightMul_mul, ← rightMul_mul, ← mul_assoc,
              h.corner j _ (star_mem (ha k)), h.commute j _ ((S (j + 2)).condExp _).2]
          conv_lhs => rw [← hFY', ← mul_assoc, ← mul_assoc, ← mul_assoc, hF, mul_assoc _ F,
            hFY', ← hcomm _ ((S (j + 2)).condExp _).2, mul_assoc]
          rw [mul_one, rightMul_mul]
      _ = Y' := by
          rw [← Finset.mul_sum, ← rightMul_sum, ← hA.2 1 (one_mem _), rightMul_one, mul_one]
  refine ⟨Z, (S j).mem_basicConstruction_iff_commute_rightMul.2 ?_, hZF.symm⟩
  rintro ⟨x, hx⟩
  show Z * rightMul x = rightMul x * Z
  replace hx := h.span j x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hy
    rw [rightMul_mul, rightMul_mul, ← mul_assoc, hZS t ht, mul_assoc, ← mul_assoc Z, ← hFdef,
      hZF, ← hFZ, mul_assoc F, hZS s hs]
    simp only [mul_assoc]
  | zero =>
    rw [show rightMul (0 : M) = 0 from by simpa using rightMul_smul (0 : ℂ) (0 : M), mul_zero,
      zero_mul]
  | add y z _ _ hy hz => rw [rightMul_add, mul_add, add_mul, hy, hz]
  | smul c y _ hy => rw [rightMul_smul, mul_smul_comm, smul_mul_assoc, hy]

variable (T : (S 1).JonesTower)

/-- One step up the commutants. -/
theorem exists_commutantStep_succ {j : ℕ}
    {π : T.obj (j + 2) →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M)} (hπ : IsCommutantStep S e lam T j π) :
    ∃ π' : T.obj (j + 3) →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M), IsCommutantStep S e lam T (j + 1) π' ∧
      (∀ x, π' (T.incl (j + 2) x) = π x) ∧ π' (T.proj (j + 1)) = rightMul (e j) := by
  set F := rightMul (e j) with hF
  have hmemπ : ∀ x, π x ∈ (S (j + 1)).basicConstruction := fun x => by
    rw [← SetLike.mem_coe, ← hπ.range_eq]; exact ⟨x, rfl⟩
  have hmemincl : ∀ x, π (T.incl (j + 1) x) ∈ (S j).basicConstruction := fun x => by
    rw [← SetLike.mem_coe, ← hπ.range_incl]; exact ⟨x, rfl⟩
  have hlam := h.inv_index_toReal
  obtain ⟨Φ, hΦι, hΦe, hΦrange⟩ := T.exists_lift_succ j π (F := F)
    (by rw [hF, star_rightMul, (h.isStarProjection j).isSelfAdjoint.star_eq])
    (fun x => (commute_rightMul_of_mem (h.mem j) (hmemincl x)).symm)
    (by rw [hlam]; exact hπ.proj_mul_proj) (by rw [hlam]; exact hπ.proj'_mul_proj')
  have hFmem : F ∈ (S (j + 2)).basicConstruction :=
    rightMul_mem_basicConstruction_iff.2 (h.commute j)
  refine ⟨Φ, ⟨Set.Subset.antisymm ?_ fun U hU => ?_, ?_, ?_, ?_⟩, hΦι, hΦe⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨r, m, c, rfl⟩ := T.exists_sum_incl_mul_proj (j + 1) y
    rw [map_sum, SetLike.mem_coe]
    refine sum_mem fun k _ => ?_
    rw [map_mul, map_mul, hΦι, hΦι, hΦe]
    exact mul_mem (mul_mem (h.basicConstruction_mono (j + 1).le_succ (hmemπ _)) hFmem)
      (h.basicConstruction_mono (j + 1).le_succ (hmemπ _))
  · refine hΦrange U fun b b' => ?_
    obtain ⟨Z, hZ, hZe⟩ := h.exists_corner j (mul_mem (mul_mem
      (h.basicConstruction_mono (j + 1).le_succ (hmemπ b)) hU)
      (h.basicConstruction_mono (j + 1).le_succ (hmemπ b')))
    obtain ⟨v, hv⟩ : Z ∈ Set.range fun x => π (T.incl (j + 1) x) := hπ.range_incl ▸ hZ
    exact ⟨T.incl (j + 1) v, by rw [show π (T.incl (j + 1) v) = Z from hv]; exact hZe⟩
  · simp only [hΦι]
    exact hπ.range_eq
  · rw [hΦe, hF, ← rightMul_mul, ← rightMul_mul, ← mul_assoc,
      h.proj_succ_mul_proj_mul_proj_succ j, rightMul_smul]
  · rw [hΦe, hF, ← rightMul_mul, ← rightMul_mul, ← mul_assoc, h.proj_mul_proj_succ_mul_proj j,
      rightMul_smul]

/-- The first step: the basic construction of `S 1 ⊆ M` itself. -/
theorem exists_commutantStep_zero :
    ∃ π : T.obj 2 →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M), IsCommutantStep S e lam T 0 π ∧
      ∀ x, π (T.incl 1 (T.iso₁ x)) = leftMul x := by
  obtain ⟨φ, -, hrange, hι, he⟩ := T.isBasicConstruction_iso₁
  refine ⟨φ, ⟨hrange, Set.Subset.antisymm ?_ fun U hU => ?_, ?_, ?_⟩, hι⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := EquivLike.surjective T.iso₁ y
    show φ (T.incl 1 (T.iso₁ x)) ∈ (S 0).basicConstruction
    rw [show φ (T.incl 1 (T.iso₁ x)) = leftMul x from hι x]
    exact (S 0).leftMul_mem_basicConstruction x
  · obtain ⟨x, rfl⟩ := exists_leftMul_eq fun a => commute_rightMul_of_mem (h.top a) hU
    exact ⟨T.iso₁ x, hι x⟩
  · rw [he]; exact h.jonesProjection_mul_rightMul_mul.2
  · rw [he]; exact h.jonesProjection_mul_rightMul_mul.1

/-- The commutants of the levels of a tunnel form a Jones tower of the first step. -/
theorem exists_commutantModel :
    ∃ ρ : ∀ n, T.obj (n + 1) →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M),
      (∀ n, Function.Injective (ρ n)) ∧
      (∀ n, Set.range (ρ n) = ((S n).basicConstruction : Set (L2 M →L[ℂ] L2 M))) ∧
      (∀ a b (hab : a ≤ b) x, ρ b (T.inclLE (Nat.succ_le_succ hab) x) = ρ a x) ∧
      (∀ x, ρ 0 (T.iso₁ x) = leftMul x) ∧
      ∀ k, ρ (k + 2) (T.proj (k + 1)) = rightMul (e k) := by
  obtain ⟨π₀, hπ₀, hπ₀ι⟩ := h.exists_commutantStep_zero T
  choose next hnext hnext_incl hnext_proj using
    fun j (π : {π // IsCommutantStep S e lam T j π}) => h.exists_commutantStep_succ T π.2
  let seq : ∀ j, {π // IsCommutantStep S e lam T j π} :=
    Nat.rec ⟨π₀, hπ₀⟩ fun j p => ⟨next j p, hnext j p⟩
  let ρ : ∀ n, T.obj (n + 1) →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M) := fun n =>
    (seq n).1.comp (T.incl (n + 1))
  have hincl : ∀ n x, ρ (n + 1) (T.incl (n + 1) x) = ρ n x := fun n x =>
    hnext_incl n (seq n) (T.incl (n + 1) x)
  have : Nontrivial M := ⟨1, 0, fun h0 => by simpa [h0] using tr_one (M := M)⟩
  have : Nontrivial (L2 M →L[ℂ] L2 M) := (leftMul_injective (M := M)).nontrivial
  refine ⟨ρ, fun n => RingHom.injective (ρ n : T.obj (n + 1) →+* (L2 M →L[ℂ] L2 M)),
    fun n => (seq n).2.range_incl, fun a b hab x => ?_, hπ₀ι, fun k => ?_⟩
  · induction hab with
    | refl => rw [T.inclLE_self]; rfl
    | @step b hab ih =>
      rw [T.inclLE_succ (Nat.succ_le_succ hab), StarAlgHom.comp_apply]
      exact (hincl b _).trans ih
  · show (seq (k + 2)).1 (T.incl (k + 3) (T.proj (k + 1))) = _
    rw [show (seq (k + 2)).1 (T.incl (k + 3) (T.proj (k + 1))) =
      (seq (k + 1)).1 (T.proj (k + 1)) from hnext_incl (k + 1) (seq (k + 1)) _]
    exact hnext_proj k (seq k)

variable {T}

/-- For an extremal first step a model of the commutants matches the traces. -/
theorem tr_eq_of_commutantModel (hf : (S 1).HasFiniteIndex) (hext : (S 1).IsExtremal)
    {ρ : ∀ n, T.obj (n + 1) →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M)} (hinj : ∀ n, Function.Injective (ρ n))
    (hrange : ∀ n, Set.range (ρ n) = ((S n).basicConstruction : Set (L2 M →L[ℂ] L2 M)))
    (hincl : ∀ a b (hab : a ≤ b) x, ρ b (T.inclLE (Nat.succ_le_succ hab) x) = ρ a x)
    (hι₁ : ∀ x, ρ 0 (T.iso₁ x) = leftMul x) {n : ℕ} {x : M} (hx : x ∈ relComm S 0 n)
    {X : T.obj (n + 1)} (hX : ρ n X = rightMul x) : tr X = tr x := by
  let ι : M →⋆ₐ[ℂ] T.obj (n + 1) := (T.inclLE (Nat.succ_le_succ n.zero_le)).comp T.iso₁
  have hι : ∀ y, ρ n (ι y) = leftMul y := fun y => by
    rw [show ι y = T.inclLE (Nat.succ_le_succ n.zero_le) (T.iso₁ y) from rfl,
      hincl 0 n n.zero_le, hι₁]
  obtain ⟨p, hp⟩ : (S n).jonesProjection ∈ Set.range (ρ n) := by
    rw [hrange, SetLike.mem_coe]; exact (S n).jonesProjection_mem_basicConstruction
  have hP : (S n).IsBasicConstruction ι p := ⟨ρ n, hinj n, hrange n, hι, hp⟩
  obtain ⟨r, b, hb, hw⟩ := h.exists_expansion_weight hf hext n.zero_le
  have hone : ∑ k, ι (b k) * p * ι (star (b k)) = 1 := hinj n <| by
    simp only [map_sum, map_mul, map_one, hι, hp]
    exact hb.sum_leftMul_jonesProjection h.top
  have htr : ∀ y, tr (ι y) = tr y := fun y => (T.tr_inclLE _ _).trans (T.tr_iso₁ y)
  obtain ⟨c, hM⟩ := hP.exists_tr_mul_proj htr (N' := ofRange ι htr) (coe_ofRange ι htr)
  -- the state of the frame
  have key : ∀ (Z : T.obj (n + 1)) (z : M), ρ n Z = rightMul z →
      tr Z = c * ∑ k, tr (b k * z * star (b k)) := fun Z z hZ => by
    conv_lhs => rw [← mul_one Z, ← hone, Finset.mul_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc tr (Z * (ι (b k) * p * ι (star (b k))))
        = tr (p * (ι (star (b k)) * Z * ι (b k)) * p) := by
          conv_lhs => rw [← mul_assoc, tr_mul_comm, ← hP.proj_mul_self]
          simp only [← mul_assoc]
          rw [tr_mul_comm _ p, ← mul_assoc]
          simp only [mul_assoc]
      _ = _ := by
          rw [hP.tr_proj_mul_mul_proj (hP.hasFiniteIndex htr (coe_ofRange ι htr)) hM hι hp]
          simp only [map_mul, hι, hZ, mul_apply_eq_comp, leftMul_toL2, rightMul_toL2, inner_toL2,
            star_one, one_mul, mul_one]
          rw [tr_mul_comm]
  have h1 := key 1 1 (by rw [map_one, rightMul_one])
  rw [tr_one, hw 1 (one_mem _), tr_one, mul_one] at h1
  rw [key X x hX, hw x hx, ← mul_assoc, ← h1, one_mul]

omit T in
/-- A tunnel of an extremal subfactor against a tower: antimultiplicative trace preserving maps of
the relative commutants of the tunnel onto those of the tower, matching the projections. -/
theorem exists_regionMap (hf : (S 1).HasFiniteIndex) (hext : (S 1).IsExtremal)
    (T : (S 1).JonesTower) :
    ∃ f : ∀ n, relComm S 0 n →ₗ[ℂ] T.Union,
      (∀ n, Function.Injective (f n)) ∧ (∀ n, f n 1 = 1) ∧
      (∀ n x y, f n (x * y) = f n y * f n x) ∧ (∀ n x, f n (star x) = star (f n x)) ∧
      (∀ n x, T.unionTr (f n x) = tr (x : M)) ∧
      (∀ n (x : relComm S 0 n) (y : relComm S 0 (n + 1)), (x : M) = y → f (n + 1) y = f n x) ∧
      (∀ n a b, a ≤ b → b ≤ n → f n '' {x | (x : M) ∈ relComm S a b} =
        (T.commutantRegion (a + 1) (b + 1) : Set T.Union)) ∧
      ∀ n k (x : relComm S 0 n), k + 2 ≤ n → (x : M) = e k →
        f n x = T.toUnion (k + 3) (T.proj (k + 1)) := by
  obtain ⟨ρ, hinj, hrange, hincl, hι₁, hproj⟩ := h.exists_commutantModel T
  have hmem : ∀ n (x : relComm S 0 n), ∃ X, ρ n X = rightMul (x : M) := fun n x => by
    have : rightMul (x : M) ∈ (S n).basicConstruction :=
      rightMul_mem_basicConstruction_iff.2 (mem_relComm_iff.1 x.2).2
    rwa [← SetLike.mem_coe, ← hrange] at this
  choose g hg using hmem
  have hρ : ∀ n (X : T.obj (n + 1)), ρ n X ∈ (S n).basicConstruction := fun n X => by
    rw [← SetLike.mem_coe, ← hrange]; exact ⟨X, rfl⟩
  -- the element of a smaller level
  have hdown : ∀ n b (hbn : b ≤ n) (x : relComm S 0 n) (y : relComm S 0 b), (x : M) = y →
      T.toUnion (n + 1) (g n x) = T.toUnion (b + 1) (g b y) := fun n b hbn x y hxy => by
    rw [← T.toUnion_inclLE (Nat.succ_le_succ hbn) (g b y)]
    exact congrArg _ (hinj n (by rw [hincl b n hbn, hg, hg, hxy]))
  refine ⟨fun n => (T.toUnion (n + 1)).toAlgHom.toLinearMap.comp
    { toFun := g n
      map_add' := fun x y => hinj n <| by
        rw [map_add, hg, hg, hg, AddMemClass.coe_add, rightMul_add]
      map_smul' := fun c x => hinj n <| by
        rw [RingHom.id_apply, map_smul, hg, hg, SetLike.val_smul, rightMul_smul] },
    fun n x y hxy => ?_, fun n => ?_, fun n x y => ?_, fun n x => ?_, fun n x => ?_,
    fun n x y hxy => ?_, fun n a b hab hbn => ?_, fun n k x hk hx => ?_⟩
  · refine Subtype.ext (rightMul_injective ?_)
    rw [← hg, ← hg]
    exact congrArg _ (T.toUnion_injective _ hxy)
  · show T.toUnion (n + 1) (g n 1) = 1
    rw [show g n 1 = 1 from hinj n (by rw [hg, map_one, OneMemClass.coe_one, rightMul_one]),
      map_one]
  · show T.toUnion (n + 1) (g n (x * y)) = T.toUnion (n + 1) (g n y) * T.toUnion (n + 1) (g n x)
    rw [← map_mul]
    exact congrArg _ (hinj n (by rw [map_mul, hg, hg, hg, MulMemClass.coe_mul, rightMul_mul]))
  · show T.toUnion (n + 1) (g n (star x)) = star (T.toUnion (n + 1) (g n x))
    rw [← map_star]
    exact congrArg _ (hinj n (by rw [map_star, hg, hg, StarMemClass.coe_star, star_rightMul]))
  · show T.unionTr (T.toUnion (n + 1) (g n x)) = _
    rw [T.unionTr_toUnion]
    exact h.tr_eq_of_commutantModel hf hext hinj hrange hincl hι₁ x.2 (hg n x)
  · exact hdown (n + 1) n n.le_succ y x hxy.symm
  · refine Set.Subset.antisymm ?_ fun Z hZ => ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hxa, hxb⟩ := mem_relComm_iff.1 (show (x : M) ∈ relComm S a b from hx)
      let y : relComm S 0 b := ⟨x, mem_relComm_iff.2 ⟨h.top _, hxb⟩⟩
      show T.toUnion (n + 1) (g n x) ∈ T.commutantRegion (a + 1) (b + 1)
      rw [hdown n b hbn x y rfl, T.toUnion_mem_commutantRegion_iff (Nat.succ_le_succ hab),
        T.mem_higherRelativeCommutant_iff]
      intro A
      refine hinj b ?_
      rw [map_mul, map_mul, hincl a b hab, hg]
      exact commute_rightMul_of_mem hxa (hρ a A)
    · obtain ⟨X, hX, rfl⟩ := (T.mem_commutantRegion (Nat.succ_le_succ hab)).1 hZ
      rw [T.mem_higherRelativeCommutant_iff] at hX
      have hcomm : ∀ U ∈ (S a).basicConstruction, U * ρ b X = ρ b X * U := fun U hU => by
        rw [← SetLike.mem_coe, ← hrange] at hU
        obtain ⟨A, rfl⟩ := hU
        rw [← hincl a b hab, ← map_mul, ← map_mul, hX]
      obtain ⟨z, hz⟩ := (S a).exists_rightMul_eq_of_commute
        (fun x => hcomm _ ((S a).leftMul_mem_basicConstruction x))
        (hcomm _ (S a).jonesProjection_mem_basicConstruction)
      have hzb : ∀ s ∈ S b, s * (z : M) = z * s :=
        rightMul_mem_basicConstruction_iff.1 (hz ▸ hρ b X)
      let y : relComm S 0 b := ⟨z, mem_relComm_iff.2 ⟨h.top _, hzb⟩⟩
      let x : relComm S 0 n :=
        ⟨z, mem_relComm_iff.2 ⟨h.top _, fun s hs => hzb s (h.subset hbn hs)⟩⟩
      refine ⟨x, mem_relComm_iff.2 ⟨z.2, hzb⟩, ?_⟩
      show T.toUnion (n + 1) (g n x) = _
      rw [hdown n b hbn x y rfl]
      exact congrArg _ (hinj b (by rw [hg]; exact hz))
  · show T.toUnion (n + 1) (g n x) = _
    rw [← T.toUnion_inclLE (show k + 3 ≤ n + 1 by omega) (T.proj (k + 1))]
    exact congrArg _ (hinj n (by rw [hincl (k + 2) n hk, hproj, hg, hx]))

end IsTunnel

end Canon.Subfactor.PopaClassification

end
