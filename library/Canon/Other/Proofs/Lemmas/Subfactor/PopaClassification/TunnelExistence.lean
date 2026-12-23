import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteUniqueness.ProjectionTrace
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelTower
import Canon.Other.Proofs.Lemmas.Subfactor.TowerExistence
import Canon.Other.Proofs.Lemmas.Subfactor.TowerRowData

/-!
# Tunnels exist

In the basic construction of `N ⊆ M` the Jones projection is equivalent to a projection of `M` of
the same trace `λ`. Pushed down, the partial isometry gives a projection `e` of `M` with
`E_N e = λ` and `M e = N e`. The commutant of `e` in `N` is then a subfactor of index `λ⁻¹` in
`N`, onto which `e` implements the expectation, and iterating gives a tunnel.

## Main results

* `Canon.Subfactor.exists_proj_condExp_eq`
* `Canon.Subfactor.finiteDimensional_relativeCommutant`
* `Canon.Subfactor.exists_isTunnel`
-/

noncomputable section

open Filter Topology

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- A subfactor of finite index has a projection `e` whose expectation is the inverse `λ` of the
index, and `M e = N e`. -/
theorem exists_proj_condExp_eq (N : Subfactor M) (hN : N.HasFiniteIndex) :
    ∃ e : M, IsStarProjection e ∧
      (N.condExp e : M) = ((N.index.toReal⁻¹ : ℝ) : ℂ) • 1 ∧
      ∀ x, ∃ s ∈ N, x * e = s * e := by
  obtain ⟨F, hF⟩ := N.exists_rightFrame hN
  have hdim : N.index.toReal = F.dim := by
    rw [← hF, ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]
    rfl
  rw [hdim]
  set τ : ℝ := F.dim⁻¹ with hτ
  have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero F.dim_pos.ne')
  have hτ1 : τ ≤ 1 := inv_le_one_of_one_le₀ (by
    rw [← hdim]
    simpa using ENNReal.toReal_mono hN N.one_le_index)
  have hP := F.isBasicConstruction
  have hinj : Function.Injective F.incl := injective_of_tr_eq F.incl F.tr_incl
  have hp : IsStarProjection F.proj := ⟨hP.proj_mul_self, hP.proj_star⟩
  have htrp : (tr F.proj).re = τ := by
    have h := F.tr_mul_proj 1
    rw [map_one, one_mul, tr_one, mul_one] at h
    rw [h, Complex.ofReal_re]
  obtain ⟨f, hf, -, hftr⟩ := exists_le_of_tr (IsStarProjection.one M) (inv_nonneg.2 F.dim_pos.le)
    (by rwa [tr_one, Complex.one_re])
  have hf' : IsStarProjection (F.incl f) :=
    ⟨by rw [IsIdempotentElem, ← map_mul, hf.isIdempotentElem.eq],
      by rw [IsSelfAdjoint, ← map_star, hf.isSelfAdjoint.star_eq]⟩
  obtain ⟨v, hv, hve, hfv⟩ := exists_partialIsometry_of_tr_le hp hf' (by
    rw [htrp, F.tr_incl, hftr])
  have hvv : v * star v = F.incl f := by
    have hproj : IsStarProjection (v * star v) := by
      refine ⟨?_, IsSelfAdjoint.mul_star_self v⟩
      rw [IsIdempotentElem, mul_assoc, ← mul_assoc (star v), hv, ← mul_assoc, hve]
    refine eq_of_mul_eq_of_tr_eq hf' hproj ?_ ?_
    · have h := congrArg star hfv
      rw [star_mul, hf'.isSelfAdjoint.star_eq] at h
      rw [mul_assoc, h]
    · rw [tr_mul_comm, hv, htrp, F.tr_incl, hftr]
  obtain ⟨m, hm⟩ := hP.exists_mul_proj_eq_of_hasFiniteIndex hN v
  rw [hve] at hm
  -- the expectation onto `M` of the products `a e b`
  have hE : ∀ a b, (F.range.condExp (F.incl a * F.proj * F.incl b) : F.Carrier) =
      (τ : ℂ) • F.incl (a * b) := fun a b => by
    have h1 := congrArg Subtype.val
      (F.range.condExp_mul_right (F.incl a * F.proj) ⟨_, mem_ofRange F.incl F.tr_incl b⟩)
    simp only [MulMemClass.coe_mul] at h1
    rw [h1]
    show ((ofRange F.incl F.tr_incl).condExp _ : F.Carrier) * _ = _
    rw [condExp_ofRange_proj_mul F.incl F.tr_incl hP F.tr_mul_proj, smul_mul_assoc, map_mul]
  have hmf : f * m = m := hP.ι_mul_proj_injective (by
    rw [map_mul, mul_assoc, ← hm, hfv])
  have hone : (N.condExp (star m * m) : M) = 1 := hP.ι_mul_proj_injective (by
    rw [map_one, one_mul, ← hP.proj_mul_ι_mul_proj]
    conv_rhs => rw [← hv, hm]
    rw [star_mul, hP.proj_star, ← map_star, map_mul]
    simp only [mul_assoc])
  have hmid : F.incl m * F.proj * F.incl (star m) = F.incl f := by
    rw [← hvv, hm, star_mul, hP.proj_star, ← map_star]
    simp only [mul_assoc]
    rw [← mul_assoc F.proj F.proj, hP.proj_mul_self]
  have hmm : (τ : ℂ) • (m * star m) = f := hinj (by
    rw [map_smul, ← hE, hmid]
    exact congrArg Subtype.val (F.range.condExp_coe ⟨_, mem_ofRange F.incl F.tr_incl f⟩))
  set e : M := (τ : ℂ) • (star m * m) with he
  refine ⟨e, ⟨?_, ?_⟩, ?_, fun x => ?_⟩
  · calc e * e = (τ : ℂ) • (star m * ((τ : ℂ) • (m * star m)) * m) := by
          simp only [he, smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = _ := by rw [hmm, mul_assoc, hmf]
  · rw [IsSelfAdjoint, he, star_smul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  · rw [he, map_smul, SetLike.val_smul, hone]
  have hepe : F.incl e * F.proj * F.incl e = (τ : ℂ) • F.incl e := by
    calc F.incl e * F.proj * F.incl e = (τ : ℂ) • (τ : ℂ) •
          (F.incl (star m) * (F.incl m * F.proj * F.incl (star m)) * F.incl m) := by
          simp only [he, map_smul, map_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = _ := by rw [hmid, ← map_mul, ← map_mul, mul_assoc, hmf, he, map_smul F.incl]
  refine ⟨(τ : ℂ)⁻¹ • (N.condExp (x * e) : M), SMulMemClass.smul_mem _ (N.condExp (x * e)).2, ?_⟩
  have key : F.incl (N.condExp (x * e) : M) * F.proj * F.incl e =
      (τ : ℂ) • (F.incl 1 * F.proj * F.incl (x * e)) := by
    rw [← hP.proj_mul_ι_mul_proj, map_mul, map_one, one_mul,
      show F.proj * (F.incl x * F.incl e) * F.proj * F.incl e =
        F.proj * F.incl x * (F.incl e * F.proj * F.incl e) by simp only [mul_assoc], hepe,
      mul_smul_comm, mul_assoc]
  have h1 := congrArg (fun z => (F.range.condExp z : F.Carrier)) key
  simp only [map_smul, SetLike.val_smul, hE, one_mul] at h1
  have h2 := hinj ((smul_right_injective _ hτ0) (h1.trans (by rw [map_smul])))
  rw [smul_mul_assoc, h2, smul_smul, inv_mul_cancel₀ hτ0, one_smul]

/-- The relative commutant of a subfactor of finite index is finite dimensional. -/
theorem finiteDimensional_relativeCommutant (N : Subfactor M) (hN : N.HasFiniteIndex) :
    FiniteDimensional ℂ N.relativeCommutant := by
  obtain ⟨T⟩ := N.nonempty_jonesTower hN
  have : FiniteDimensional ℂ (T.higherRelativeCommutant (Nat.zero_le 1)) :=
    T.finiteDimensional_evenRow 1
  have hmem : ∀ x : N.relativeCommutant,
      T.iso₁ (x : M) ∈ T.higherRelativeCommutant (Nat.zero_le 1) := fun x => by
    refine (T.mem_higherRelativeCommutant_iff (Nat.zero_le 1) _).2 fun a => ?_
    obtain ⟨b, rfl⟩ := EquivLike.surjective T.iso₀ a
    rw [show T.inclLE (Nat.zero_le 1) (T.iso₀ b) = T.iso₁ (b : M) by
      rw [T.inclLE_succ le_rfl, T.inclLE_self]; exact T.incl_iso₀ b, ← map_mul, ← map_mul]
    exact congrArg T.iso₁ ((StarSubalgebra.mem_centralizer_iff ℂ).1 x.2 b b.2).1
  let g : N.relativeCommutant →ₗ[ℂ] T.higherRelativeCommutant (Nat.zero_le 1) :=
    { toFun := fun x => ⟨T.iso₁ (x : M), hmem x⟩
      map_add' := fun x y => Subtype.ext (map_add T.iso₁ (x : M) (y : M))
      map_smul' := fun c x => Subtype.ext (map_smul T.iso₁ c (x : M)) }
  exact Module.Finite.of_injective g fun x y h =>
    Subtype.ext (EquivLike.injective T.iso₁ (congrArg Subtype.val h))

namespace PopaClassification

/-- A subfactor inside another, as one of it, with the same expectation. -/
theorem exists_subfactor_of_le {R Q : Subfactor M} (h : (Q : Set M) ⊆ R) :
    ∃ Q' : Subfactor R, (∀ x : R, x ∈ Q' ↔ (x : M) ∈ Q) ∧
      ∀ x : R, ((Q'.condExp x : R) : M) = Q.condExp (x : M) := by
  let j : Q →⋆ₐ[ℂ] R := StarSubalgebra.inclusion (S₁ := Q.toStarSubalgebra) h
  have htr : ∀ x, tr (j x) = tr x := fun _ => rfl
  have hj : ∀ x : R, x ∈ ofRange j htr ↔ (x : M) ∈ Q := fun x => by
    rw [← SetLike.mem_coe, coe_ofRange]
    exact ⟨by rintro ⟨a, rfl⟩; exact a.2, fun hx => ⟨⟨x, hx⟩, Subtype.ext rfl⟩⟩
  refine ⟨_, hj, fun x => ?_⟩
  exact (congrArg Subtype.val (Q.condExp_eq_of_trace_mul
    (a := ⟨_, (hj _).1 ((ofRange j htr).condExp x).2⟩) fun y =>
      (ofRange j htr).trace_mul_condExp ⟨⟨y, h y.2⟩, (hj _).2 y.2⟩ x)).symm

/-- Subfactors `Q ⊆ R` with a projection of `R` of expectation `λ` on `Q` that pushes `R` down
to `Q`. -/
structure IsDownwardPair (lam : ℝ) (R Q : Subfactor M) (e : M) : Prop where
  subset : (Q : Set M) ⊆ R
  isStarProjection : IsStarProjection e
  mem : e ∈ R
  condExp_proj : (Q.condExp e : M) = (lam : ℂ) • 1
  push : ∀ x ∈ R, ∃ s ∈ Q, x * e = s * e

/-- A relative index `λ⁻¹` gives a pair. -/
theorem exists_isDownwardPair {R Q : Subfactor M} (h : (Q : Set M) ⊆ R) {Q' : Subfactor R}
    (hmem : ∀ x : R, x ∈ Q' ↔ (x : M) ∈ Q)
    (hcond : ∀ x : R, ((Q'.condExp x : R) : M) = Q.condExp (x : M)) {lam : ℝ} (hlam : 0 < lam)
    (hindex : Q'.index = ENNReal.ofReal lam⁻¹) : ∃ e, IsDownwardPair lam R Q e := by
  obtain ⟨e, he, hE, hpush⟩ := Q'.exists_proj_condExp_eq
    (show Q'.index ≠ ⊤ from hindex ▸ ENNReal.ofReal_ne_top)
  rw [hindex, ENNReal.toReal_ofReal (inv_nonneg.2 hlam.le), inv_inv] at hE
  refine ⟨e, h, ⟨congrArg Subtype.val he.isIdempotentElem.eq,
    congrArg Subtype.val he.isSelfAdjoint.star_eq⟩, e.2, ?_, fun x hx => ?_⟩
  · rw [← hcond, hE]
    rfl
  · obtain ⟨s, hs, hxs⟩ := hpush ⟨x, hx⟩
    exact ⟨s, (hmem s).1 hs, congrArg Subtype.val hxs⟩

namespace IsDownwardPair

variable {lam : ℝ} {R Q : Subfactor M} {e : M}
  (h : IsDownwardPair lam R Q e) (hlam : 0 < lam)

include h

theorem condExp_mul_proj {s : M} (hs : s ∈ Q) : (Q.condExp (s * e) : M) = (lam : ℂ) • s := by
  have := congrArg Subtype.val (Q.condExp_mul_left ⟨s, hs⟩ e)
  simp only [MulMemClass.coe_mul] at this
  rw [this, h.condExp_proj, mul_smul_comm, mul_one]

theorem condExp_proj_mul {s : M} (hs : s ∈ Q) : (Q.condExp (e * s) : M) = (lam : ℂ) • s := by
  have := congrArg Subtype.val (Q.condExp_mul_right e ⟨s, hs⟩)
  simp only [MulMemClass.coe_mul] at this
  rw [this, h.condExp_proj, smul_one_mul]

theorem tr_mul_proj {s : M} (hs : s ∈ Q) : tr (s * e) = (lam : ℂ) * tr s := by
  rw [← Q.trace_condExp, h.condExp_mul_proj hs, map_smul, smul_eq_mul]

/-- The push-down from the other side. -/
theorem exists_proj_mul {x : M} (hx : x ∈ R) : ∃ s ∈ Q, e * x = e * s := by
  obtain ⟨s, hs, hxs⟩ := h.push _ (star_mem hx)
  refine ⟨star s, star_mem hs, ?_⟩
  simpa [h.isStarProjection.isSelfAdjoint.star_eq] using congrArg star hxs

include hlam

theorem mul_proj_injective {s t : M} (hs : s ∈ Q) (ht : t ∈ Q) (he : s * e = t * e) : s = t := by
  refine smul_right_injective M (Complex.ofReal_ne_zero.2 hlam.ne') ?_
  show (lam : ℂ) • s = (lam : ℂ) • t
  rw [← h.condExp_mul_proj hs, ← h.condExp_mul_proj ht, he]

/-- The compression of the larger algebra lies in the commutant of the projection in the
smaller one. -/
theorem exists_corner {x : M} (hx : x ∈ R) :
    ∃ b ∈ Q, b * e = e * b ∧ e * x * e = b * e := by
  have hee := h.isStarProjection.isIdempotentElem.eq
  obtain ⟨s, hs, hl⟩ := h.push (e * x) (mul_mem h.mem hx)
  obtain ⟨t, ht, hr⟩ := h.exists_proj_mul (mul_mem hx h.mem)
  have hr' : e * x * e = e * t := by rw [mul_assoc, hr]
  have hst : s = t := smul_right_injective M (Complex.ofReal_ne_zero.2 hlam.ne') (by
    show (lam : ℂ) • s = (lam : ℂ) • t
    rw [← h.condExp_mul_proj hs, ← h.condExp_proj_mul ht, ← hl, hr'])
  exact ⟨s, hs, by rw [← hl, hr', hst], hl⟩

/-- The unit is a sum of conjugates of the projection by elements of the smaller algebra. -/
theorem exists_partition :
    ∃ (m : ℕ) (a : Fin m → M), (∀ k, a k ∈ Q) ∧ ∑ k, a k * e * star (a k) = 1 := by
  let p : R := ⟨e, h.mem⟩
  have hne : p ≠ 0 := fun h0 => Complex.ofReal_ne_zero.2 hlam.ne' (by
    have := h.tr_mul_proj (one_mem Q)
    simpa [show e = 0 from congrArg Subtype.val h0, tr_one] using this.symm)
  obtain ⟨m, v, hv, hsum⟩ := exists_partition_one (e := p)
    ⟨Subtype.ext h.isStarProjection.isIdempotentElem.eq,
      Subtype.ext h.isStarProjection.isSelfAdjoint.star_eq⟩ hne
  choose a ha hav using fun k => h.push _ (v k).2
  refine ⟨m, a, ha, ?_⟩
  have h1 := congrArg Subtype.val hsum
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, StarMemClass.coe_star,
    OneMemClass.coe_one] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : (v k : M) * e = v k := congrArg Subtype.val (hv k)
  conv_rhs => rw [← h2, hav k, star_mul, h.isStarProjection.isSelfAdjoint.star_eq]
  rw [← mul_assoc _ e, mul_assoc (a k) e e, h.isStarProjection.isIdempotentElem.eq]

/-- The larger algebra is spanned by the products `a e b` over the smaller one. -/
theorem span {x : M} (hx : x ∈ R) :
    x ∈ Submodule.span ℂ {y | ∃ a ∈ Q, ∃ b ∈ Q, y = a * e * b} := by
  obtain ⟨m, a, ha, hsum⟩ := h.exists_partition hlam
  rw [← mul_one x, ← hsum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun k _ => Submodule.subset_span ?_
  obtain ⟨s, hs, hxs⟩ := h.push _ (mul_mem hx (h.subset (ha k)))
  exact ⟨s, hs, _, star_mem (ha k), by rw [← mul_assoc, ← mul_assoc, hxs]⟩

/-- The larger algebra has a finite expansion over the smaller one. -/
theorem exists_expansion : ∃ (r : ℕ) (b : Fin r → M), (∀ k, b k ∈ R) ∧
    ∀ y ∈ R, y = ∑ k, b k * (Q.condExp (star (b k) * y) : M) := by
  obtain ⟨m, a, ha, hsum⟩ := h.exists_partition hlam
  set c : ℂ := ((√lam⁻¹ : ℝ) : ℂ) with hc
  have hcc : star c * c = (lam : ℂ)⁻¹ := by
    rw [hc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.2 hlam.le), Complex.ofReal_inv]
  refine ⟨m, fun k => c • (a k * e),
    fun k => SMulMemClass.smul_mem c (mul_mem (h.subset (ha k)) h.mem), fun y hy => ?_⟩
  conv_lhs => rw [← one_mul y, ← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨s, hs, hys⟩ := h.exists_proj_mul (mul_mem (star_mem (h.subset (ha k))) hy)
  rw [star_smul, smul_mul_assoc (star c), map_smul, SetLike.val_smul, star_mul,
    h.isStarProjection.isSelfAdjoint.star_eq, mul_assoc e, hys, h.condExp_proj_mul hs,
    smul_smul, mul_smul_comm, smul_mul_assoc, smul_smul, mul_right_comm, hcc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hlam.ne'), one_smul, mul_assoc (a k * e),
    mul_assoc (a k), hys, mul_assoc]

/-- The commutant of the projection in the smaller algebra is a subfactor of it. -/
theorem exists_commutant : ∃ P : Subfactor M, ∀ y, y ∈ P ↔ y ∈ Q ∧ y * e = e * y := by
  have hesa := h.isStarProjection.isSelfAdjoint.star_eq
  have hee := h.isStarProjection.isIdempotentElem.eq
  let A : StarSubalgebra ℂ M := Q.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ {e}
  have hA : ∀ y, y ∈ A ↔ y ∈ Q ∧ y * e = e * y := fun y => by
    rw [StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff]
    refine and_congr Iff.rfl ⟨fun hy => (hy e rfl).1.symm, ?_⟩
    rintro hy g rfl
    exact ⟨hy.symm, by rw [hesa]; exact hy.symm⟩
  obtain ⟨m, a, ha, hsum⟩ := h.exists_partition hlam
  refine ⟨{ toStarSubalgebra := A
            isVonNeumannSubalgebra := ?_
            center_eq' := ?_
            not_finiteDimensional' := ?_ }, hA⟩
  · intro x hx hc
    obtain ⟨b, hbQ, hb1, hlim⟩ :=
      Q.isVonNeumannSubalgebra x (fun n => ⟨((hA _).1 (hx n).1).1, (hx n).2⟩) hc
    refine ⟨b, (hA b).2 ⟨hbQ, toL2_injective ?_⟩, hb1, hlim⟩
    have ht : Tendsto (fun n => toL2 (x n)) atTop (𝓝 (toL2 b)) := by
      have h0 := hlim.sqrt
      rw [Real.sqrt_zero] at h0
      refine tendsto_iff_norm_sub_tendsto_zero.2 (h0.congr fun n => ?_)
      rw [← norm_toL2_sq, Real.sqrt_sq (norm_nonneg _), map_sub]
    have h1 := ((rightMul e).continuous.tendsto _).comp ht
    have h2 := ((leftMul e).continuous.tendsto _).comp ht
    simp only [Function.comp_def, rightMul_toL2, leftMul_toL2, ((hA _).1 (hx _).1).2] at h1 h2
    exact tendsto_nhds_unique h1 h2
  · refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨hzQ, hze⟩ := (hA _).1 z.2
      have hzc : ∀ b ∈ Q, b * e = e * b → b * z = z * b := fun b hb hbe =>
        congrArg Subtype.val (Semigroup.mem_center_iff.1 hz ⟨b, (hA b).2 ⟨hb, hbe⟩⟩)
      -- compressions commute with `z`
      have hcorner : ∀ y ∈ R, e * y * e * z = z * (e * y * e) := fun y hy => by
        obtain ⟨b, hb, hbe, hy'⟩ := h.exists_corner hlam hy
        rw [hy', mul_assoc, ← hze, ← mul_assoc, hzc b hb hbe, mul_assoc]
      set Z := ∑ k, a k * (e * z) * star (a k) with hZ
      have hZR : Z ∈ R := sum_mem fun k _ => mul_mem (mul_mem (h.subset (ha k))
        (mul_mem h.mem (h.subset hzQ))) (star_mem (h.subset (ha k)))
      have hZc : (⟨Z, hZR⟩ : R) ∈ Set.center R := Semigroup.mem_center_iff.2 fun x =>
        Subtype.ext (show (x : M) * Z = Z * (x : M) by
          rw [hZ, Finset.mul_sum, Finset.sum_mul]
          calc ∑ k, (x : M) * (a k * (e * z) * star (a k))
              = ∑ k, ∑ l, a l * (e * (star (a l) * (x : M) * a k) * e * z) * star (a k) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                conv_lhs => rw [← one_mul ((x : M) * _), ← hsum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun l _ => ?_
                simp only [mul_assoc]
            _ = ∑ k, ∑ l, a l * z * e * star (a l) * (x : M) * (a k * e * star (a k)) := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                rw [hcorner _ (mul_mem (mul_mem (star_mem (h.subset (ha l))) x.2)
                  (h.subset (ha k)))]
                simp only [mul_assoc]
            _ = _ := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [← Finset.mul_sum, hsum, mul_one, ← hze, ← mul_assoc (a l)])
      rw [IIOneFactor.center_eq] at hZc
      obtain ⟨c, hc⟩ := hZc
      have hc' : c • (1 : M) = Z := by
        rw [← Algebra.algebraMap_eq_smul_one]; exact congrArg Subtype.val hc
      have hze' : (z : M) * e = (c • (1 : M)) * e := by
        rw [smul_one_mul]
        calc (z : M) * e = z * e * ((∑ k, a k * e * star (a k)) * e) := by
              rw [hsum, one_mul, mul_assoc, hee]
          _ = e * Z * e := by
              simp only [hZ, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              calc (z : M) * e * (a k * e * star (a k) * e)
                  = z * (e * a k * e) * star (a k) * e := by simp only [mul_assoc]
                _ = _ := by rw [← hcorner _ (h.subset (ha k))]; simp only [mul_assoc]
          _ = c • e := by rw [← hc', mul_smul_comm, mul_one, smul_mul_assoc, hee]
      refine ⟨c, Subtype.ext ?_⟩
      show algebraMap ℂ M c = z
      rw [Algebra.algebraMap_eq_smul_one, h.mul_proj_injective hlam hzQ
        (SMulMemClass.smul_mem c (one_mem Q)) hze']
    · rintro _ ⟨c, rfl⟩
      exact Semigroup.mem_center_iff.2 fun y => (Algebra.commutes c y).symm
  · intro hfin
    refine IIOneFactor.not_finiteDimensional (M := R) ?_
    let g : (Fin m → Fin m → A) →ₗ[ℂ] R :=
      ∑ k, ∑ l,
        { toFun := fun w => ⟨a k * ((w k l : M) * e) * star (a l), mul_mem (mul_mem
            (h.subset (ha k)) (mul_mem (h.subset ((hA _).1 (w k l).2).1) h.mem))
            (star_mem (h.subset (ha l)))⟩
          map_add' := fun w w' => Subtype.ext (by simp [add_mul, mul_add])
          map_smul' := fun c w => Subtype.ext (by simp) }
    have := hfin
    refine Module.Finite.of_surjective g fun x => ?_
    choose b hb hbe hcor using fun k l => h.exists_corner hlam
      (mul_mem (mul_mem (star_mem (h.subset (ha k))) x.2) (h.subset (ha l)))
    refine ⟨fun k l => ⟨b k l, (hA _).2 ⟨hb k l, hbe k l⟩⟩, Subtype.ext ?_⟩
    simp only [g, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
      AddSubmonoidClass.coe_finsetSum, ← hcor]
    conv_rhs => rw [← one_mul (x : M), ← mul_one (1 * (x : M)), ← hsum, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    simp only [mul_assoc]

/-- The next pair down, with the compression onto it. -/
theorem exists_next : ∃ (P : Subfactor M) (f : M), IsDownwardPair lam Q P f ∧
    (∀ y ∈ P, y * e = e * y) ∧ ∀ s ∈ Q, e * s * e = (P.condExp s : M) * e := by
  obtain ⟨P, hP⟩ := h.exists_commutant hlam
  have hPQ : (P : Set M) ⊆ Q := fun y hy => ((hP y).1 hy).1
  have hcor : ∀ s ∈ Q, e * s * e = (P.condExp s : M) * e := fun s hs => by
    obtain ⟨b, hb, hbe, hs'⟩ := h.exists_corner hlam (h.subset hs)
    rw [hs', P.condExp_eq_of_trace_mul (a := ⟨b, (hP b).2 ⟨hb, hbe⟩⟩) fun y => ?_]
    obtain ⟨hy, hye⟩ := (hP y).1 y.2
    have hee := h.isStarProjection.isIdempotentElem.eq
    have h1 : tr ((y : M) * b * e) = tr ((y : M) * s * e) := by
      rw [mul_assoc, ← hs', ← mul_assoc, ← mul_assoc, hye, tr_mul_comm, ← mul_assoc, ← mul_assoc,
        hee, mul_assoc, tr_mul_comm]
    rw [h.tr_mul_proj (mul_mem hy hb), h.tr_mul_proj (mul_mem hy hs)] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hlam.ne') h1
  obtain ⟨m, a, ha, hsum⟩ := h.exists_partition hlam
  have hexp : ∀ y ∈ Q, y = ∑ k, a k * (P.condExp (star (a k) * y) : M) := fun y hy => by
    refine h.mul_proj_injective hlam hy
      (sum_mem fun k _ => mul_mem (ha k) (hPQ (P.condExp _).2)) ?_
    rw [Finset.sum_mul]
    conv_lhs => rw [← one_mul (y * e), ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc (a k) _ e, ← hcor _ (mul_mem (star_mem (ha k)) hy)]
    simp only [mul_assoc]
  obtain ⟨P', hmem, hcond⟩ := exists_subfactor_of_le hPQ
  have hsum' : ∑ k, tr (a k * star (a k)) = (lam : ℂ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [Finset.sum_mul, ← tr_one (M := M), ← hsum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, tr_mul_comm (a k), ← h.tr_mul_proj (mul_mem (star_mem (ha k)) (ha k)),
      mul_assoc, tr_mul_comm]
  have hindex : P'.index = ENNReal.ofReal lam⁻¹ := by
    rw [P'.index_eq_tsum_of_frame (fun k : Fin m => star (⟨a k, ha k⟩ : Q)) fun y => ?_,
      tsum_fintype]
    · simp only [star_star]
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (Complex.nonneg_iff.1
        (by simpa using tr_star_mul_self_nonneg (star (⟨a k, ha k⟩ : Q)))).1, ← Complex.re_sum]
      show ENNReal.ofReal (∑ k, tr (a k * star (a k))).re = _
      rw [hsum', ← Complex.ofReal_inv, Complex.ofReal_re]
    · simp only [star_star]
      have hy : ∑ k, (P'.condExp (y * ⟨a k, ha k⟩) : Q) * star (⟨a k, ha k⟩ : Q) = y := by
        refine Subtype.ext ?_
        have := congrArg star (hexp _ (star_mem y.2))
        simp only [star_star, star_sum, star_mul, ← StarMemClass.coe_star, ← condExp_star] at this
        simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, StarMemClass.coe_star,
          hcond]
        exact this.symm
      have h' := congrArg (toL2 (M := Q)) hy
      rw [map_sum] at h'
      exact h' ▸ hasSum_fintype _
  obtain ⟨f, hf⟩ := exists_isDownwardPair hPQ hmem hcond hlam hindex
  exact ⟨P, f, hf, fun y hy => ((hP y).1 hy).2, hcor⟩

end IsDownwardPair

end PopaClassification

open PopaClassification

/-- Every subfactor of finite index other than `M` is the first step of a tunnel. -/
theorem exists_isTunnel (N : Subfactor M) (hN : N.HasFiniteIndex) (h1 : N.index ≠ 1) :
    ∃ (S : ℕ → Subfactor M) (e : ℕ → M) (lam : ℝ), IsTunnel S e lam ∧ S 1 = N ∧
      N.index = ENNReal.ofReal lam⁻¹ := by
  set lam := N.index.toReal⁻¹ with hlam
  have hgt : 1 < N.index.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hN).2
      (N.one_le_index.lt_of_ne (Ne.symm h1))
    simpa using this
  have hpos : 0 < lam := inv_pos.2 (one_pos.trans hgt)
  have hindex : N.index = ENNReal.ofReal lam⁻¹ := by
    rw [hlam, inv_inv, ENNReal.ofReal_toReal hN]
  -- the first pair
  obtain ⟨e₀, he₀, hE₀, hpush₀⟩ := N.exists_proj_condExp_eq hN
  have hfirst : IsDownwardPair lam (Subfactor.self M) N e₀ :=
    ⟨fun _ _ => mem_self _, he₀, mem_self _, hE₀, fun x _ => hpush₀ x⟩
  choose next nextProj hnext hcomm hcorner using
    fun (p : {p : Subfactor M × Subfactor M × M // IsDownwardPair lam p.1 p.2.1 p.2.2}) =>
      p.2.exists_next hpos
  let seq : ℕ → {p : Subfactor M × Subfactor M × M // IsDownwardPair lam p.1 p.2.1 p.2.2} :=
    Nat.rec ⟨(_, _, _), hfirst⟩ fun _ p => ⟨(p.1.2.1, next p, nextProj p), hnext p⟩
  let S : ℕ → Subfactor M := fun j => (seq j).1.1
  let e : ℕ → M := fun j => (seq j).1.2.2
  have hp : ∀ j, IsDownwardPair lam (S j) (S (j + 1)) (e j) := fun j => (seq j).2
  have hsub : ∀ n, (S (n + 1) : Set M) ⊆ S n := fun n => (hp n).subset
  have hexp : ∀ n, ∃ (r : ℕ) (b : Fin r → M), IsExpansion S 0 n b := fun n => by
    induction n with
    | zero => exact ⟨1, _, isExpansion_one S 0⟩
    | succ n ih =>
      obtain ⟨r, b, hb⟩ := ih
      obtain ⟨t, c, hc, hc'⟩ := (hp n).exists_expansion hpos
      have hb' := hb.mul (c := c) (m := n + 1) ⟨hc, hc'⟩ (fun _ _ => mem_self _) (hsub n)
      refine ⟨_, fun k => _, fun k => hb'.1 (finProdFinEquiv.symm k), fun y hy => ?_⟩
      rw [finProdFinEquiv.symm.sum_comp fun p =>
        b p.1 * c p.2 * ((S (n + 1)).condExp (star (b p.1 * c p.2) * y) : M)]
      exact hb'.2 y hy
  refine ⟨S, e, lam, ?_, rfl, hindex⟩
  refine
    { antitone := hsub
      top := fun x => mem_self x
      lam_pos := hpos
      lam_lt_one := inv_lt_one_of_one_lt₀ hgt
      isStarProjection := fun j => (hp j).isStarProjection
      mem := fun j => (hp j).mem
      commute := fun j => hcomm (seq j)
      condExp_proj := fun j => (hp j).condExp_proj
      corner := fun j => hcorner (seq j)
      span := fun j x hx => (hp j).span hpos hx
      finiteDimensional := fun i j _ => ?_ }
  obtain ⟨r, b, hb⟩ := hexp j
  have := (S j).finiteDimensional_relativeCommutant (hb.hasFiniteIndex fun x => mem_self x)
  let g : relComm S i j →ₗ[ℂ] (S j).relativeCommutant :=
    { toFun := fun x => ⟨x, x.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective g fun x y hxy =>
    Subtype.ext (congrArg (fun z : (S j).relativeCommutant => (z : M)) hxy)

end Canon.Subfactor

end
