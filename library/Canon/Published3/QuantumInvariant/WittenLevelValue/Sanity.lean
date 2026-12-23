/-
Tests for the rank and for the invariant at a level in Witten's normalisation.
-/
import Canon.Export.Invariant.WittenSUValue
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Links3.QuantumInvariant.LevelRank
import Canon.Published3.QuantumInvariant.WittenLevelValue
import Canon.QuantumInvariant.WRT.Level.Sanity
import Canon.Verlinde.Basic.Sanity

/-!
# Tests for `Published3.levelRank` and `Published3.IsWittenLevelValue`

The rank `𝒟` of `SU(2)` at the level `k` is `√((k + 2) / 2) / sin (π / (k + 2))`.  For every simple
Lie algebra it is `1` at the level `0`, and its square is the inverse of the square `S₀₀²` of an
entry of the matrix of Kac and Peterson.

The invariant is `1` on `S¹ × S²` and `𝒟⁻¹` on the 3-sphere, for every simple Lie algebra and every
level, and for `SU(2)` at the level `1` the unknots with framing `±1` present the 3-sphere with the
same value.  In general it is `𝒟 ^ (-1 - b)` times the invariant that is `1` on the 3-sphere, where
`b` is the number of zero eigenvalues of the linking matrix.
-/

noncomputable section

namespace Published3.WittenLevelValue.Sanity

open scoped Manifold ContDiff
open QuantumGroup QuantumGroup.CartanDatum QuantumInvariant QuantumInvariant.IsLinkValue WRT.Lie

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}

/-- Property. The square of the rank is the inverse of the square `S₀₀²` of the first entry of the
matrix of Kac and Peterson, the trace of the vacuum projector in the Verlinde algebra. -/
theorem levelRank_sq (hC : C.IsSimple) (k : ℕ) :
    levelRank C k ^ 2 = (Verlinde.projectorTrace C k 0)⁻¹ :=
  LevelRank.levelRank_sq hC k

/-- Value. The rank of `SU(2)` at the level `k` is `√((k + 2) / 2) / sin (π / (k + 2))`. -/
theorem levelRank_typeA_one (k : ℕ) :
    levelRank (typeA 1) k = √(((k : ℝ) + 2) / 2) / Real.sin (Real.pi / (k + 2)) := by
  have hC : (typeA 1).IsSimple := isStrongKirbyLevel_typeA_one_one.isSimple
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hsin : 0 < Real.sin (Real.pi / (k + 2)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hk]
    nlinarith [Real.pi_pos, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [← sq_eq_sq₀ (LevelRank.levelRank_pos hC k).le (by positivity), LevelRank.levelRank_sq hC,
    show (0 : Fin 1 → ℤ) = fun _ => 0 from rfl, Verlinde.projectorTrace_typeA1, div_pow,
    Real.sq_sqrt (by positivity), Int.cast_zero, zero_add, mul_one]
  field_simp

/-- Value. At the level `0`, where the trivial module is the only one, the rank is `1`. -/
theorem levelRank_zero (hC : C.IsSimple) : levelRank C 0 = 1 := by
  rw [LevelRank.levelRank_eq hC, Verlinde.levelWeights_zero C hC.1 hC.2.1, Finset.sum_singleton,
    LevelRank.sinWeylDim_zero hC, one_pow, Real.sqrt_one]

/-- Degenerate case. A datum that is not simple has no weights of any level and the rank `0`. -/
theorem levelRank_of_not_isSimple (hC : ¬ (C.IsFiniteType ∧ C.IsIndecomposable)) (k : ℕ) :
    levelRank C k = 0 := by
  rw [levelRank, Verlinde.levelWeights_eq_empty C k hC, Finset.sum_empty, Real.sqrt_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {z : ℂ}

/-- Value. The product `S¹ × S²` has the value `1`, for every simple Lie algebra and every level. -/
theorem circleSphere (hC : C.IsSimple) (k : ℕ)
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsWittenLevelValue C k (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o 1 := by
  obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isLevelModule hC k
  refine ⟨hC, N, ρ, col, w₀, 1, [], hρ, Braid.isClosureSurgery_nil_one_circleSphere o, ?_⟩
  have hD : (levelRank C k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (LevelRank.levelRank_pos hC k).ne'
  have hcard : Fintype.card (ReshetikhinTuraev.Component ([] : List (Fin (1 - 1) × Bool))) = 1 := by
    decide
  rw [IsWittenLevelValue.surgeryValue, Matrix.signature,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_one.1,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_one.2, hcard, LevelRank.linkValue_nil_one hC k hρ,
    ← zpow_natCast, mul_assoc, ← zpow_add₀ hD]
  norm_num

/-- Value. The 3-sphere has the value `𝒟⁻¹`, for every simple Lie algebra and every level. -/
theorem sphere (hC : C.IsSimple) (k : ℕ) :
    IsWittenLevelValue C k (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) (levelRank C k : ℂ)⁻¹ := by
  obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isLevelModule hC k
  refine ⟨hC, N, ρ, col, w₀, 0, [], hρ, Braid.isClosureSurgery_nil_sphere, ?_⟩
  have hcard : Fintype.card (ReshetikhinTuraev.Component ([] : List (Fin (0 - 1) × Bool))) = 0 := by
    decide
  rw [IsWittenLevelValue.surgeryValue, Matrix.signature,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_zero.1,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_zero.2, hcard, IsLevelValue.linkValue,
    IsLevelValue.linkValue, braidValue_nil_zero]
  simp

section Formula

variable {N n : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ)}

/-- Property. When the values of the unknots with framings `1` and `-1` have the product `𝒟²`, as in
a modular category, the value is `𝒟 ^ (-1 - b)` times the invariant normalised by the 3-sphere,
where `b` is the number of zero eigenvalues of the linking matrix. -/
theorem surgeryValue_eq (hC : C.IsSimple)
    (h : IsLevelValue.linkValue C k ⊤ ρ col c ([(0, true)] : List (Fin (2 - 1) × Bool)) *
      IsLevelValue.linkValue C k ⊤ ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) =
        (levelRank C k : ℂ) ^ 2) (w : List (Fin (n - 1) × Bool)) {b : ℕ}
    (hb : ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia +
      ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia + b =
        Fintype.card (ReshetikhinTuraev.Component w)) :
    IsWittenLevelValue.surgeryValue C k ρ col c w =
      (levelRank C k : ℂ)⁻¹ ^ (1 + b) * IsLevelValue.formula C k ⊤ ρ col c w := by
  have hD : (levelRank C k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (LevelRank.levelRank_pos hC k).ne'
  have hm : IsLevelValue.linkValue C k ⊤ ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) ≠ 0 :=
    fun h0 => pow_ne_zero 2 hD (by rw [← h, h0, mul_zero])
  rw [IsWittenLevelValue.surgeryValue, IsLevelValue.formula, ← hb, Matrix.signature,
    eq_div_of_mul_eq hm h]
  generalize IsLevelValue.linkValue C k ⊤ ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) = a
    at hm
  generalize ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia = p
  generalize ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia = q
  rw [show -((p : ℤ) - q) - ((p + q + b : ℕ) : ℤ) - 1 = -((2 * p + (1 + b) : ℕ) : ℤ) by
    push_cast; ring, zpow_sub₀ hm, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, pow_add,
    pow_mul, div_pow, inv_pow]
  field_simp

end Formula

/-- The rank of `SU(2)` at the level `1`. -/
theorem levelRank_typeA_one_one : levelRank (typeA 1) 1 = √2 := by
  have hC : (typeA 1).IsSimple := isStrongKirbyLevel_typeA_one_one.isSimple
  have : Real.pi / ((1 : ℕ) + 2) = Real.pi / 3 := by norm_num
  rw [← sq_eq_sq₀ (LevelRank.levelRank_pos hC 1).le (Real.sqrt_nonneg 2), levelRank_typeA_one,
    this, Real.sin_pi_div_three, div_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  norm_num

/-- The values of the unknots with framings `1` and `-1` at the level `1` of `SU(2)`. -/
theorem linkValue_mul_linkValue_typeA_one {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}
    (hρ : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀) :
    IsLevelValue.linkValue (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) *
      IsLevelValue.linkValue (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, false)] : List (Fin (2 - 1) × Bool)) = (levelRank (typeA 1) 1 : ℂ) ^ 2 := by
  obtain ⟨hp, hm⟩ := levelLinkValue_kink_sl2_one hρ
  rw [hp, hm, levelRank_typeA_one_one, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  linear_combination -Complex.I_sq

/-- Property. For `SU(2)` at the level `1` it is `𝒟 ^ (-1 - b)` times the invariant
`Export.IsWittenSUValue`, which is `1` on the 3-sphere. -/
theorem exists_of_isWittenSUValue (h : Export.IsWittenSUValue 2 1 M o z) :
    ∃ b : ℕ, IsWittenLevelValue (typeA 1) 1 M o ((√2 : ℂ)⁻¹ ^ (1 + b) * z) := by
  obtain ⟨-, N, ρ, col, w₀, m, w, hρ, hs, rfl⟩ := h
  have hC : (typeA 1).IsSimple := isStrongKirbyLevel_typeA_one_one.isSimple
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Matrix.posInertia_add_negInertia_le
    ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)))
  refine ⟨b, hC, N, ρ, col, w₀, m, w, hρ, hs, ?_⟩
  rw [surgeryValue_eq hC (linkValue_mul_linkValue_typeA_one hρ) w hb.symm, levelRank_typeA_one_one]
  rfl

/-- Value. At the level `1` of `SU(2)` the unknots with framings `1` and `-1`, which present the
3-sphere, give its value `1 / √2`. -/
theorem surgeryValue_kink_typeA_one {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}
    (hρ : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀) :
    IsWittenLevelValue.surgeryValue (typeA 1) 1 ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) = (√2 : ℂ)⁻¹ ∧
      IsWittenLevelValue.surgeryValue (typeA 1) 1 ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, false)] : List (Fin (2 - 1) × Bool)) = (√2 : ℂ)⁻¹ := by
  have hC : (typeA 1).IsSimple := isStrongKirbyLevel_typeA_one_one.isSimple
  have h2 := levelRank_typeA_one_one
  have h := surgeryValue_eq (n := 2) hC (linkValue_mul_linkValue_typeA_one hρ)
  constructor
  · rw [h _ (b := 0) (by
      rw [ReshetikhinTuraev.inertia_linkingMatrix_pos_kink.1,
        ReshetikhinTuraev.inertia_linkingMatrix_pos_kink.2]; decide),
      (levelFormula_kink_sl2_one hρ).1, h2]
    simp
  · rw [h _ (b := 0) (by
      rw [ReshetikhinTuraev.inertia_linkingMatrix_neg_kink.1,
        ReshetikhinTuraev.inertia_linkingMatrix_neg_kink.2]; decide),
      (levelFormula_kink_sl2_one hρ).2, h2]
    simp

/-- Property. The value passes along diffeomorphisms that keep the orientation. -/
theorem of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (h : IsWittenLevelValue C k M o z)
    (hd : o.Diffeomorphic o') : IsWittenLevelValue C k M' o' z := by
  obtain ⟨hC, N, ρ, col, w₀, n, w, hρ, hs, hz⟩ := h
  exact ⟨hC, N, ρ, col, w₀, n, w, hρ, hs.of_diffeomorphic hd, hz⟩

/-- Non-example. A datum that is not simple, such as `A₁ × A₁`, gives no value. -/
theorem not_of_not_isSimple (hC : ¬ C.IsSimple) : ¬ IsWittenLevelValue C k M o z :=
  fun h => hC h.1

/-- Non-example. The empty manifold has no value. -/
theorem not_of_isEmpty [IsEmpty M] : ¬ IsWittenLevelValue C k M o z := by
  rintro ⟨-, N, ρ, col, w₀, n, w, -, hs, -⟩
  exact hs.nonempty.elim isEmptyElim

end Published3.WittenLevelValue.Sanity

end
