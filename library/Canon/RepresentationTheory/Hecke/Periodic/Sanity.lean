import Canon.RepresentationTheory.Hecke.Periodic

noncomputable section

open LaurentPolynomial

namespace RootPairing.PeriodicSanity

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base)
  {B : Type*} {C : CoxeterMatrix B} (cs : CoxeterSystem C P.affineWeylGroup) (x₀ : M)

/-- If `ws A₀` lies above `w A₀` then `T_s e(w) = e(ws)`.
Catalogue: rt-con-periodic-module. -/
theorem periodicOperator_single_of_ascent (w : P.affineWeylGroup) (i : B)
    (h : b.IsAlcoveAscent cs x₀ w i) :
    b.periodicOperator cs x₀ i (Finsupp.single w 1) = Finsupp.single (w * cs.simple i) 1 := by
  simp only [Base.periodicOperator, Finsupp.linearCombination_single, if_pos h, one_smul]

/-- Quadratic relation `T_s² = (q − 1) T_s + q` (`q = t²`) on `e(w)`, when exactly one of
`w A₀ → ws A₀`, `ws A₀ → w A₀` is an ascent.
Catalogue: rt-con-periodic-module. -/
theorem periodicOperator_quadratic (w : P.affineWeylGroup) (i : B)
    (h : b.IsAlcoveAscent cs x₀ (w * cs.simple i) i ↔ ¬ b.IsAlcoveAscent cs x₀ w i) :
    b.periodicOperator cs x₀ i (b.periodicOperator cs x₀ i (Finsupp.single w 1)) =
      (T 2 - 1 : ℤ[T;T⁻¹]) • b.periodicOperator cs x₀ i (Finsupp.single w 1) +
        (T 2 : ℤ[T;T⁻¹]) • Finsupp.single w 1 := by
  by_cases hw : b.IsAlcoveAscent cs x₀ w i
  · have hws : ¬ b.IsAlcoveAscent cs x₀ (w * cs.simple i) i := fun h' ↦ h.mp h' hw
    simp only [Base.periodicOperator, Finsupp.linearCombination_single, if_pos hw, if_neg hws,
      one_smul, cs.simple_mul_simple_cancel_right]
    abel
  · have hws : b.IsAlcoveAscent cs x₀ (w * cs.simple i) i := h.mpr hw
    simp only [Base.periodicOperator, map_add, map_smul, Finsupp.linearCombination_single,
      if_pos hws, if_neg hw, one_smul, cs.simple_mul_simple_cancel_right]
    abel

/-- At the base alcove (`⟨x₀, β^∨⟩ < 1`, `β > 0`) the affine simple reflection `s_{β,1}` is an
ascent: `T_{s₀} e(1) = e(s₀)`.
Catalogue: rt-con-periodic-module. -/
theorem isAlcoveAscent_one_of_affineReflection_one (i : B) (β : ι) (hβ : b.IsPos β)
    (hx : P.coroot' β x₀ < 1)
    (hs : ((cs.simple i : P.affineWeylGroup) : M ≃ᵃ[R] M) = P.affineReflection β 1) :
    b.IsAlcoveAscent cs x₀ 1 i := by
  refine ⟨β, 1, hβ, ?_, ?_⟩
  · simpa using hx
  · rw [one_mul, hs, affineReflection_apply, reflection_apply]
    have hx' : P.toLinearMap x₀ (P.coroot β) < 1 := hx
    simp [pairing_same]
    linarith

/-- A simple reflection fixing the base point (a base point on a wall) is never an ascent.
Catalogue: rt-con-periodic-module. -/
theorem not_isAlcoveAscent_of_fixed (w : P.affineWeylGroup) (i : B)
    (h : ((w * cs.simple i : P.affineWeylGroup) : M ≃ᵃ[R] M) x₀ = (w : M ≃ᵃ[R] M) x₀) :
    ¬ b.IsAlcoveAscent cs x₀ w i := by
  rintro ⟨j, n, -, h₁, h₂⟩
  rw [h] at h₂
  exact lt_asymm h₁ h₂

/-- The special point `0` lies in the closure of the alcove of `y` when `|⟨y, β^∨⟩| < 1` for all
roots (`0` is a vertex of the fundamental alcove).
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem zero_mem_alcoveClosure (y : M) (hy : ∀ i, -1 < P.coroot' i y ∧ P.coroot' i y < 1) :
    (0 : M) ∈ P.alcoveClosure y := by
  rw [alcoveClosure, Set.mem_ofPred_eq]
  intro i m
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : (-1 : ℤ) < m := by exact_mod_cast (hy i).1.trans h
    rw [map_zero]; exact_mod_cast (show (0 : ℤ) ≤ m by omega)
  · have : m < (1 : ℤ) := by exact_mod_cast h.trans (hy i).2
    rw [map_zero]; exact_mod_cast (show m ≤ (0 : ℤ) by omega)

/-- A point separated from `y` by a hyperplane `⟨x, β^∨⟩ = m` is not in the closure of its alcove.
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem not_mem_alcoveClosure_of_separated (x y : M) (i : ι) (m : ℤ)
    (hy : P.coroot' i y < m) (hx : (m : R) < P.coroot' i x) : x ∉ P.alcoveClosure y := by
  intro h
  have := (h i m).1 hy
  linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The origin is a special point.
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem isSpecialPoint_zero : P.IsSpecialPoint 0 := fun _ ↦ ⟨0, by simp⟩

/-- A point with `⟨μ, β^∨⟩ = 1/2` for some root is not special.
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem not_isSpecialPoint_of_half (μ : M) (i : ι) (h : P.coroot' i μ = 1 / 2) :
    ¬ P.IsSpecialPoint μ := by
  intro hμ
  obtain ⟨m, hm⟩ := hμ i
  rw [h] at hm
  have h2 : ((2 * m : ℤ) : R) = 1 := by push_cast; rw [← hm]; ring
  have : (2 * m : ℤ) = 1 := by exact_mod_cast h2
  omega

omit [IsStrictOrderedRing R] in
/-- On a finite star, the coefficient of `e(w)` in `Σ_{ν_Γ = μ} e(ν)` is `1` for `w A₀` around `μ`.
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem alcoveStarSum_apply_of_mem (μ : M)
    (hfin : {w : P.affineWeylGroup | μ ∈ P.alcoveClosure ((w : M ≃ᵃ[R] M) x₀)}.Finite)
    (w : P.affineWeylGroup) (hw : μ ∈ P.alcoveClosure ((w : M ≃ᵃ[R] M) x₀)) :
    P.alcoveStarSum x₀ μ w = 1 := by
  rw [alcoveStarSum, finsum_mem_eq_finite_toFinset_sum _ hfin, Finsupp.finsetSum_apply,
    Finset.sum_eq_single w]
  · simp
  · intro v _ hv; simp [hv]
  · intro hw'; exact absurd (hfin.mem_toFinset.mpr hw) hw'

omit [IsStrictOrderedRing R] in
/-- On a finite star, the coefficient of `e(w)` is `0` for `w A₀` not around `μ`.
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem alcoveStarSum_apply_of_not_mem (μ : M)
    (hfin : {w : P.affineWeylGroup | μ ∈ P.alcoveClosure ((w : M ≃ᵃ[R] M) x₀)}.Finite)
    (w : P.affineWeylGroup) (hw : μ ∉ P.alcoveClosure ((w : M ≃ᵃ[R] M) x₀)) :
    P.alcoveStarSum x₀ μ w = 0 := by
  rw [alcoveStarSum, finsum_mem_eq_finite_toFinset_sum _ hfin, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  have hvw : v ≠ w := fun h ↦ hw (h ▸ hfin.mem_toFinset.mp hv)
  simp [hvw]

/-- `𝔐°` contains the star sum of every special point.
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem alcoveStarSum_mem_periodicSubmodule (μ : M) (hμ : P.IsSpecialPoint μ) :
    P.alcoveStarSum x₀ μ ∈ b.periodicSubmodule cs x₀ :=
  Submodule.mem_sInf.mpr fun _ hN ↦ hN.1 μ hμ

/-- `𝔐°` is stable under every `T_s` (it is an `H`-submodule).
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem periodicOperator_mem_periodicSubmodule (i : B) {u : P.affineWeylGroup →₀ ℤ[T;T⁻¹]}
    (hu : u ∈ b.periodicSubmodule cs x₀) :
    b.periodicOperator cs x₀ i u ∈ b.periodicSubmodule cs x₀ :=
  Submodule.mem_sInf.mpr fun N hN ↦ hN.2 i u (Submodule.mem_sInf.mp hu N hN)

/-- `𝔐°` lies in every `T_s`-stable submodule containing the star sums of special points.
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem periodicSubmodule_le (N : Submodule ℤ[T;T⁻¹] (P.affineWeylGroup →₀ ℤ[T;T⁻¹]))
    (h₁ : ∀ μ, P.IsSpecialPoint μ → P.alcoveStarSum x₀ μ ∈ N)
    (h₂ : ∀ i, ∀ u ∈ N, b.periodicOperator cs x₀ i u ∈ N) :
    b.periodicSubmodule cs x₀ ≤ N :=
  sInf_le ⟨h₁, h₂⟩

/-- `Φ((T_s + 1)u) = t⁻² (T_s + 1) Φ(u)` for `u ∈ 𝔐°` (AJS §17.5).
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem lusztigInvolution_map_operator_add_self {δ : P.affineWeylGroup → ℤ}
    (Φ : b.LusztigInvolution cs x₀ δ) (i : B) (u v : b.periodicSubmodule cs x₀)
    (h : (v : P.affineWeylGroup →₀ ℤ[T;T⁻¹]) = b.periodicOperator cs x₀ i u + u) :
    (Φ.toAddMonoidHom v : P.affineWeylGroup →₀ ℤ[T;T⁻¹]) =
      (T (-2) : ℤ[T;T⁻¹]) •
        (b.periodicOperator cs x₀ i (Φ.toAddMonoidHom u) + Φ.toAddMonoidHom u) := by
  have hmem := periodicOperator_mem_periodicSubmodule (P := P) (b := b) (cs := cs) (x₀ := x₀)
    (i := i) u.2
  have hv : v = ⟨_, hmem⟩ + u := Subtype.ext (by rw [h]; rfl)
  rw [hv, map_add, Submodule.coe_add, Φ.map_operator' i u ⟨_, hmem⟩ rfl, smul_add, sub_smul,
    one_smul]
  abel

/-- At a special point `μ` with lowest alcove `w A₀`, `t^{-|R⁺| - δ(w)} Σ_{ν_Γ = μ} e(ν)` is
`Φ`-invariant (the value of `D` on the top alcove of the star).
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem lusztigInvolution_smul_alcoveStarSum {δ : P.affineWeylGroup → ℤ}
    (Φ : b.LusztigInvolution cs x₀ δ) (μ : M) (hμ : P.IsSpecialPoint μ) (w : P.affineWeylGroup)
    (hw : μ ∈ P.alcoveClosure ((w : M ≃ᵃ[R] M) x₀))
    (hmin : ∀ v : P.affineWeylGroup, μ ∈ P.alcoveClosure ((v : M ≃ᵃ[R] M) x₀) → δ w ≤ δ v)
    (u : b.periodicSubmodule cs x₀)
    (hu : (u : P.affineWeylGroup →₀ ℤ[T;T⁻¹]) = P.alcoveStarSum x₀ μ) :
    Φ.toAddMonoidHom ((T (-((Nat.card {j // b.IsPos j} : ℤ) + δ w)) : ℤ[T;T⁻¹]) • u) =
      (T (-((Nat.card {j // b.IsPos j} : ℤ) + δ w)) : ℤ[T;T⁻¹]) • u := by
  apply Subtype.ext
  rw [Φ.map_smul', Submodule.coe_smul, Φ.map_alcoveStarSum' μ hμ w hw hmin u hu,
    Submodule.coe_smul, hu, invert_T, smul_smul, ← T_add]
  congr 2
  ring

/-- Crossing a wall upwards (`y − x` a positive multiple of a positive root) goes up in the
dominance order.
Catalogue: rt-con-periodic-kazhdan-lusztig-basis. -/
theorem dominanceLE_of_sub_eq_smul_root (x y : M) (j : ι) (c : R) (hj : b.IsPos j)
    (hc : 0 < c) (h : y - x = c • P.root j) : b.PointDominanceLE x y := by
  refine ⟨Finsupp.single j c, fun k hk ↦ ?_, by simp [h]⟩
  have hkj : k = j := by simpa using Finsupp.support_single_subset hk
  subst hkj
  exact ⟨by simpa using hc, hj⟩

/-- The dominance order is reflexive.
Catalogue: rt-con-periodic-kazhdan-lusztig-basis. -/
theorem pointDominanceLE_refl (x : M) : b.PointDominanceLE x x :=
  ⟨0, by simp, by simp⟩

/-- Adding a positive root never goes down: `x + β ≤ x` fails for `β > 0` (the positive roots
have positive height, so `−β` is not a nonnegative combination of positive roots).
Catalogue: rt-con-periodic-kazhdan-lusztig-basis. -/
theorem not_pointDominanceLE_add_root (x : M) (j : ι) (hj : b.IsPos j) :
    ¬ b.PointDominanceLE (x + P.root j) x := by
  classical
  rintro ⟨c, hc, h⟩
  set f : ι → ι → ℤ := fun k ↦ (b.exists_root_eq_sum_int k).choose with hfdef
  have hf (k : ι) : P.root k = ∑ i ∈ b.support, (f k i : R) • P.root i := by
    simp_rw [Int.cast_smul_eq_zsmul]
    exact (b.exists_root_eq_sum_int k).choose_spec.2.2
  have hsum : ∑ i ∈ b.support,
      ((f j i : R) + ∑ k ∈ c.support, c k * f k i) • P.root i = 0 := by
    rw [sub_add_cancel_left, Finsupp.linearCombination_apply, Finsupp.sum] at h
    simp only [add_smul, Finset.sum_add_distrib, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm, ← hf]
    simp_rw [← Finset.smul_sum, ← hf, ← h]
    simp
  have hcoef := linearIndepOn_finset_iff.mp b.linearIndepOn_root _ hsum
  have hht (k : ι) : (b.height k : R) = ∑ i ∈ b.support, (f k i : R) := by
    rw [Base.height, Int.cast_sum]
  have hzero : (b.height j : R) + ∑ k ∈ c.support, c k * b.height k = 0 := by
    simp_rw [hht, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hcoef
  have hpos : (0 : R) < b.height j := by exact_mod_cast hj
  have hnn : 0 ≤ ∑ k ∈ c.support, c k * b.height k := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk' : (0 : R) < b.height k := by exact_mod_cast (hc k hk).2
    exact (mul_pos (hc k hk).1 hk').le
  linarith

/-- A periodic Kazhdan–Lusztig family is injective: distinct alcoves have distinct `D`.
Catalogue: rt-con-periodic-kazhdan-lusztig-basis. -/
theorem isPeriodicKazhdanLusztigFamily_injective {δ : P.affineWeylGroup → ℤ}
    {Φ : b.LusztigInvolution cs x₀ δ} {D : P.affineWeylGroup → b.periodicSubmodule cs x₀}
    (hD : b.IsPeriodicKazhdanLusztigFamily cs x₀ Φ D) : Function.Injective D := by
  intro w y hwy
  by_contra hne
  have h₁ := hD.coeff_eq_zero w y (Ne.symm hne) (-δ y) (by omega)
  rw [hwy, hD.coeff_self y, T_apply] at h₁
  simp at h₁

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- `D(w) = Σ_y D_{y,w} e(y)`: the coefficient `D_{y,w}` is that of `e(y)` in `D(w)`.
Catalogue: rt-not-coefficients-d-mu-lambda-d-graded-module-s-character. -/
theorem sum_periodicCoeff (D : P.affineWeylGroup → P.affineWeylGroup →₀ ℤ[T;T⁻¹])
    (w : P.affineWeylGroup) :
    ∑ y ∈ (D w).support, Finsupp.single y (P.periodicCoeff D y w) = D w :=
  Finsupp.sum_single (D w)

/-- For Lusztig's family, `D_{w,w} = t^{-δ(w)}`.
Catalogue: rt-not-coefficients-d-mu-lambda-d-graded-module-s-character. -/
theorem periodicCoeff_self {δ : P.affineWeylGroup → ℤ} {Φ : b.LusztigInvolution cs x₀ δ}
    {D : P.affineWeylGroup → b.periodicSubmodule cs x₀}
    (hD : b.IsPeriodicKazhdanLusztigFamily cs x₀ Φ D) (w : P.affineWeylGroup) :
    P.periodicCoeff (fun v ↦ (D v : P.affineWeylGroup →₀ ℤ[T;T⁻¹])) w w = T (-δ w) :=
  hD.coeff_self w

/-- For Lusztig's family and `y ≠ w`, `D_{y,w,n} = 0` for `n > −δ(y) − 1`.
Catalogue: rt-not-coefficients-d-mu-lambda-d-graded-module-s-character. -/
theorem periodicCoeff_coeff_eq_zero {δ : P.affineWeylGroup → ℤ}
    {Φ : b.LusztigInvolution cs x₀ δ} {D : P.affineWeylGroup → b.periodicSubmodule cs x₀}
    (hD : b.IsPeriodicKazhdanLusztigFamily cs x₀ Φ D) (w y : P.affineWeylGroup) (hy : y ≠ w)
    (n : ℤ) (hn : -δ y - 1 < n) :
    (P.periodicCoeff (fun v ↦ (D v : P.affineWeylGroup →₀ ℤ[T;T⁻¹])) y w).coeff n = 0 :=
  hD.coeff_eq_zero w y hy n hn

/-- The multiplication pairing `ℚ × ℚ → ℚ` is perfect. -/
instance mulPerfPairRat : (LinearMap.mul ℚ ℚ).IsPerfPair where
  bijective_left := ⟨fun x y h ↦ by simpa using LinearMap.congr_fun h 1,
    fun f ↦ ⟨f 1, by ext; simp⟩⟩
  bijective_right := ⟨fun x y h ↦ by simpa using LinearMap.congr_fun h 1,
    fun f ↦ ⟨f 1, by ext; simp⟩⟩

/-- The empty root pairing on `ℚ` (the root system of a rank-one torus): no roots, `W_a = 1`. -/
def emptyPairing : RootPairing Empty ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  root := ⟨isEmptyElim, fun a ↦ isEmptyElim a⟩
  coroot := ⟨isEmptyElim, fun a ↦ isEmptyElim a⟩
  root_coroot_two := isEmptyElim
  reflectionPerm := isEmptyElim
  reflectionPerm_root := isEmptyElim
  reflectionPerm_coroot := isEmptyElim

/-- The empty base of the empty root pairing. -/
def emptyBase : emptyPairing.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := isEmptyElim
  coroot_mem_or_neg_mem := isEmptyElim

/-- The Coxeter matrix on the empty index set. -/
def emptyCoxeterMatrix : CoxeterMatrix Empty where
  M := Matrix.of isEmptyElim
  isSymm := by ext i; exact isEmptyElim i
  diagonal := isEmptyElim
  off_diagonal := isEmptyElim

/-- With no roots there are no affine reflections: `W_a = 1`. -/
instance subsingleton_affineWeylGroup_empty : Subsingleton emptyPairing.affineWeylGroup := by
  have h : emptyPairing.affineWeylGroup = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [affineWeylGroup, Subgroup.closure_le]
    rintro _ ⟨⟨i, _⟩, -⟩
    exact isEmptyElim i
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  have ha : (a : ℚ ≃ᵃ[ℚ] ℚ) ∈ (⊥ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)) := h ▸ a.2
  have hb : (b : ℚ ≃ᵃ[ℚ] ℚ) ∈ (⊥ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)) := h ▸ b.2
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

/-- The Coxeter group of the empty Coxeter matrix is trivial. -/
instance subsingleton_emptyCoxeterMatrix_group : Subsingleton emptyCoxeterMatrix.Group := by
  have h := PresentedGroup.closure_range_of emptyCoxeterMatrix.relationsSet
  rw [Set.range_eq_empty, Subgroup.closure_empty] at h
  refine ⟨fun a b ↦ ?_⟩
  have ha : (a : PresentedGroup emptyCoxeterMatrix.relationsSet) ∈ (⊥ : Subgroup _) :=
    h ▸ Subgroup.mem_top _
  have hb : (b : PresentedGroup emptyCoxeterMatrix.relationsSet) ∈ (⊥ : Subgroup _) :=
    h ▸ Subgroup.mem_top _
  rw [Subgroup.mem_bot] at ha hb
  exact ha.trans hb.symm

/-- The (empty) Coxeter system on the trivial affine Weyl group of the empty root pairing. -/
def emptyCoxeterSystem : CoxeterSystem emptyCoxeterMatrix emptyPairing.affineWeylGroup :=
  ⟨{ toFun := 1, invFun := 1, left_inv := fun _ ↦ Subsingleton.elim _ _,
     right_inv := fun _ ↦ Subsingleton.elim _ _, map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩

/-- With no roots every alcove closure is everything, so each star sum is `e(1)`.
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem alcoveStarSum_empty (μ : ℚ) :
    emptyPairing.alcoveStarSum 0 μ = Finsupp.single 1 1 := by
  have hset : {w : emptyPairing.affineWeylGroup |
      μ ∈ emptyPairing.alcoveClosure ((w : ℚ ≃ᵃ[ℚ] ℚ) 0)} = {1} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subsingleton.elim w 1, iff_true]
    exact fun i ↦ isEmptyElim i
  rw [alcoveStarSum, hset, finsum_mem_singleton]

/-- For the empty root pairing `𝔐° = 𝔐`.
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem periodicSubmodule_empty :
    emptyBase.periodicSubmodule emptyCoxeterSystem 0 = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  have he : Finsupp.single 1 1 ∈ emptyBase.periodicSubmodule emptyCoxeterSystem 0 := by
    rw [← alcoveStarSum_empty 0]
    exact Submodule.mem_sInf.mpr fun _ hN ↦ hN.1 0 (fun i ↦ isEmptyElim i)
  have hu : u = u 1 • Finsupp.single 1 1 := by
    ext w; rw [Subsingleton.elim w 1]; simp
  rw [hu]
  exact Submodule.smul_mem _ _ he

/-- Every element of `𝔐` lies in `𝔐°` for the empty root pairing.
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
theorem mem_periodicSubmodule_empty (u : emptyPairing.affineWeylGroup →₀ ℤ[T;T⁻¹]) :
    u ∈ emptyBase.periodicSubmodule emptyCoxeterSystem 0 := by
  rw [periodicSubmodule_empty]; trivial

/-- `t ↦ t⁻¹` is an involution of `ℤ[t, t⁻¹]`. -/
theorem invert_invert (a : ℤ[T;T⁻¹]) : invert (invert a) = a :=
  invert.symm_apply_apply a

/-- Coefficientwise `t ↦ t⁻¹` on `𝔐 = W_a →₀ ℤ[t, t⁻¹]` of the empty root pairing. -/
def invertCoeffs : (emptyPairing.affineWeylGroup →₀ ℤ[T;T⁻¹]) ≃+
    (emptyPairing.affineWeylGroup →₀ ℤ[T;T⁻¹]) :=
  Finsupp.mapRange.addEquiv invert.toAddEquiv

/-- Degenerate `LusztigInvolution`: the empty root pairing over `ℚ` (`W_a = 1`, no simple
reflections, `x₀ = 0`, `δ = 0`); `𝔐° = 𝔐 = ℤ[t, t⁻¹] e(1)` and `Φ(a e(1)) = ā e(1)`.
Catalogue: rt-con-lusztig-s-involution-periodic-kazhdan-lusztig-module-structu. -/
def lusztigInvolutionEmpty :
    emptyBase.LusztigInvolution emptyCoxeterSystem 0 (fun _ ↦ 0) where
  toFun u := ⟨invertCoeffs u, mem_periodicSubmodule_empty _⟩
  map_zero' := by ext1; simp
  map_add' u v := by ext1; simp
  map_smul' a u := by
    ext w : 2
    simp [invertCoeffs]
  involutive' u := by
    ext w : 2
    simp [invertCoeffs, invert_invert]
  map_operator' i := isEmptyElim i
  map_alcoveStarSum' μ _ w _ _ u hu := by
    show invertCoeffs (u : emptyPairing.affineWeylGroup →₀ ℤ[T;T⁻¹]) = _
    rw [hu, alcoveStarSum_empty]
    simp [invertCoeffs]
  isLengthFunction _ i := isEmptyElim i

/-- Degenerate `IsPeriodicKazhdanLusztigFamily`: for the empty root pairing (`W_a = 1`, `δ = 0`),
`D(1) = e(1)` is Lusztig's family for `lusztigInvolutionEmpty`.
Catalogue: rt-con-periodic-kazhdan-lusztig-basis. -/
theorem klFamilyEmpty :
    emptyBase.IsPeriodicKazhdanLusztigFamily emptyCoxeterSystem 0 lusztigInvolutionEmpty
      fun w ↦ ⟨Finsupp.single w 1, mem_periodicSubmodule_empty _⟩ where
  invariant w := by
    ext v : 2
    simp [lusztigInvolutionEmpty, invertCoeffs]
  coeff_self w := by simp
  dominanceLE_of_coeff_ne_zero w y hy := absurd (Subsingleton.elim y w) hy
  coeff_eq_zero w y hy := absurd (Subsingleton.elim y w) hy

end RootPairing.PeriodicSanity
