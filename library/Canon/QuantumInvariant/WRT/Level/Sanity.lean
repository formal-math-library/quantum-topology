/-
Tests for the invariant of a simple simply connected compact group at a level.
-/
import Canon.QuantumInvariant.WRT.Level
import Canon.QuantumInvariant.WRT.Sanity
import Canon.QuantumInvariant.ClosureSurgery.Sanity
import Canon.RootSystem.LevelWeights.Sanity
import Canon.RootSystem.LacingNumber.Sanity
import Canon.RootSystem.Highest.Sanity
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Braid.ClosureSurgeryMirror
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumInvariant.Sl2AdjointHopf
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.QuantumInvariant.LevelOneStaircase
import Canon.Lemmas.QuantumInvariant.LevelRankOne

/-!
# Tests for `WRT.Lie.IsLevelValue`

* The root `s`: its power `2 d D` is `exp (2 π i / r)`, and it has the order `2 d D r`.  For
  `sl₂` it is `exp (2 π i / (4 (k + 2)))`, for `sl₃` `exp (2 π i / (6 (k + 3)))`, for `B₂`
  `exp (2 π i / (8 (k + 3)))`.
* For every simple datum a module exists, the formula does not depend on it, and the 3-sphere has
  the invariant `1` at every positive level.  There is no invariant at level `0`, of a datum that
  is not simple, or of a manifold that is empty, not compact or not connected.
* For `sl₂` the unknot with framing `f` coloured by `Ω` has the value
  `∑ j ≤ k, s ^ (f j (j + 2)) [j + 1] ^ 2`.  At level `1`, where `q = exp (2 π i / 3)`, this is
  `1 + i ^ f`: the unknots with the framings `1`, `-1` have the conjugate values `1 + i`,
  `1 - i`, surgery on both gives `1`, the product `S¹ × S²` has the invariant `2` and surgery on
  the unknot with framing `2` gives `0`.  Surgery on the unknot with framing `3` gives `-i`, and
  the lens space `L(4, 1)` has the invariants `1 + i` and `1 - i` with its two orientations.
* `SO(3)`, the lattice of the even weights: at level `1` the product `S¹ × S²` has the invariant
  `1`, and at level `2`, where `r` is even, there is no invariant.  A lattice without the roots
  gives none.
* At level `1` of `sl₂` the colour of the whole box at the same root, used in
  `WRT.Lie.IsValue`, is four times the colour of the level on these unknots.
-/

namespace WRT

namespace Lie

open scoped Manifold ContDiff

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue CartanDatum

section Param

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The product `2 d D r` is positive for a simple datum. -/
theorem levelOrder_pos (hC : C.IsSimple) (k : ℕ) :
    0 < 2 * (C.rootLengthRatio : ℤ) * C.index * ((k : ℤ) + C.dualCoxeterNumber) := by
  have hd : (0 : ℤ) < (C.rootLengthRatio : ℤ) :=
    Int.natCast_pos.2 (CartanDatum.one_le_rootLengthRatio_of_isIndecomposable hC.2.1)
  have hD : 0 < C.index := index_pos C hC.1
  have hh : 0 < C.dualCoxeterNumber := Nat.succ_pos _
  have hr : (0 : ℤ) < (k : ℤ) + C.dualCoxeterNumber := by omega
  positivity

/-- The root of level `k` is a primitive root of unity of order `2 d D (k + h)`. -/
theorem isPrimitiveRoot_param (hC : C.IsSimple) (k : ℕ) :
    IsPrimitiveRoot (IsLevelValue.param C k)
      (2 * (C.rootLengthRatio : ℤ) * C.index * ((k : ℤ) + C.dualCoxeterNumber)).toNat := by
  obtain ⟨m, hm⟩ :=
    Int.eq_ofNat_of_zero_le (levelOrder_pos hC k).le
  have hm0 : m ≠ 0 := by
    have := levelOrder_pos hC k
    omega
  rw [hm, Int.toNat_natCast, IsLevelValue.param]
  convert Complex.isPrimitiveRoot_exp m hm0 using 3
  exact_mod_cast hm

/-- The power `2 d D` of the root of level `k` is `exp (2 π i / (k + h))`. -/
theorem param_pow (hC : C.IsSimple) (k : ℕ) :
    IsLevelValue.param C k ^ (2 * (C.rootLengthRatio : ℤ) * C.index) =
      Complex.exp (2 * Real.pi * Complex.I / (k + C.dualCoxeterNumber)) := by
  have h := levelOrder_pos hC k
  have hD : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (index_pos C hC.1).ne'
  have hd : (C.rootLengthRatio : ℂ) ≠ 0 := by
    intro h0
    have h1 : C.rootLengthRatio = 0 := Nat.cast_eq_zero.1 h0
    rw [h1] at h
    simp at h
  have hr : ((k : ℂ) + C.dualCoxeterNumber) ≠ 0 := by
    have : (k + C.dualCoxeterNumber : ℕ) ≠ 0 := by
      have : 0 < C.dualCoxeterNumber := Nat.succ_pos _
      omega
    exact_mod_cast this
  rw [IsLevelValue.param, ← Complex.exp_int_mul]
  congr 1
  push_cast
  field_simp

end Param

/-- For `sl₂` the root is `exp (2 π i / (4 (k + 2)))`. -/
theorem param_typeA_one (k : ℕ) :
    IsLevelValue.param (typeA 1) k =
      Complex.exp (2 * Real.pi * Complex.I / (4 * ((k : ℂ) + 2))) := by
  rw [IsLevelValue.param, CartanDatum.rootLengthRatio_typeA1,
    CartanDatum.dualCoxeterNumber_typeA1, index_typeA_one]
  push_cast
  ring_nf

/-- For `sl₃` the root is `exp (2 π i / (6 (k + 3)))`. -/
theorem param_typeA_two (k : ℕ) :
    IsLevelValue.param (typeA 2) k =
      Complex.exp (2 * Real.pi * Complex.I / (6 * ((k : ℂ) + 3))) := by
  have hD : (typeA 2).index = 3 := by
    rw [CartanDatum.index]
    decide
  rw [IsLevelValue.param, CartanDatum.rootLengthRatio_typeA2,
    CartanDatum.dualCoxeterNumber_typeA2, hD]
  push_cast
  ring_nf

/-- For `B₂`, where `d = 2`, the root is `exp (2 π i / (8 (k + 3)))`. -/
theorem param_typeB2 (k : ℕ) :
    IsLevelValue.param typeB2 k =
      Complex.exp (2 * Real.pi * Complex.I / (8 * ((k : ℂ) + 3))) := by
  have hD : typeB2.index = 2 := by
    rw [CartanDatum.index]
    decide
  rw [IsLevelValue.param, CartanDatum.rootLengthRatio_typeB2,
    CartanDatum.dualCoxeterNumber_typeB2, hD]
  push_cast
  ring_nf

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}
  {L : AddSubgroup (I → ℤ)}

/-- A simple datum has a module of every level: a sum of the modules of the finitely many
weights of level at most `k`. -/
theorem exists_isLevelModule (hC : C.IsSimple) (k : ℕ) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I), IsLevelValue.IsModule C k ρ col w₀ :=
  exists_isModule_of_isSimple hC k

variable {N N' : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {ρ' : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N') (Fin N') (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {col' : Fin N' → I → ℤ} {w₀ w₀' : List I}

/-- The colour of the level is the same in two modules. -/
theorem levelColour_eq (h : IsLevelValue.IsModule C k ρ col w₀)
    (h' : IsLevelValue.IsModule C k ρ' col' w₀') :
    IsLevelValue.colour C k L ρ col = IsLevelValue.colour C k L ρ' col' := by
  funext μ
  unfold IsLevelValue.colour
  split_ifs with hμ
  · exact quantumDim_eq_of_isHighestWeightSum C ratParam ρ ρ'
      (fun n hn => pow_index_pow_ne_one C ratParam (CartanDatum.IsLongestWord.isFiniteType C h.2.1)
        not_isOfFinOrder_ratFuncX n hn) h.1 h'.1 h.2.1 (h.2.2 hμ.1) (h'.2.2 hμ.1)
  · rfl

/-- The value of a closed braid coloured by the colour of the level does not depend on the module
nor on the reduced word. -/
theorem levelLinkValue_eq (h : IsLevelValue.IsModule C k ρ col w₀)
    (h' : IsLevelValue.IsModule C k ρ' col' w₀') {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsLevelValue.linkValue C k L ρ col (braiding C ratParam ρ ρ w₀) w =
      IsLevelValue.linkValue C k L ρ' col' (braiding C ratParam ρ' ρ' w₀') w := by
  unfold IsLevelValue.linkValue
  rw [levelColour_eq h h']
  congr 1
  refine braidValue_eq_of_isHighestWeightSum C ratParam ρ ρ'
    (fun n hn => pow_index_pow_ne_one C ratParam (CartanDatum.IsLongestWord.isFiniteType C h.2.1)
      not_isOfFinOrder_ratFuncX n hn) h.1 h'.1 h.2.1 h'.2.1 w _ fun j μ hμ => ?_
  have hmem : μ ∈ C.levelWeights k := by
    by_contra hb
    exact hμ (by rw [IsLevelValue.colour, if_neg fun hc => hb hc.1])
  exact ⟨h.2.2 hmem, h'.2.2 hmem⟩

/-- The surgery formula does not depend on the module nor on the reduced word. -/
theorem levelFormula_eq (h : IsLevelValue.IsModule C k ρ col w₀)
    (h' : IsLevelValue.IsModule C k ρ' col' w₀') {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsLevelValue.formula C k L ρ col (braiding C ratParam ρ ρ w₀) w =
      IsLevelValue.formula C k L ρ' col' (braiding C ratParam ρ' ρ' w₀') w := by
  unfold IsLevelValue.formula
  rw [levelLinkValue_eq h h' w, levelLinkValue_eq h h' [(0, true)],
    levelLinkValue_eq h h' [(0, false)]]

/-- Modularity of the level does not depend on the module nor on the reduced word. -/
theorem isModular_iff (h : IsLevelValue.IsModule C k ρ col w₀)
    (h' : IsLevelValue.IsModule C k ρ' col' w₀') :
    IsLevelValue.IsModular C k L ρ col (braiding C ratParam ρ ρ w₀) ↔
      IsLevelValue.IsModular C k L ρ' col' (braiding C ratParam ρ' ρ' w₀') := by
  classical
  have hq : ∀ n : ℕ, n ≠ 0 → (ratParam ^ C.index : (RatFunc ℂ)ˣ) ^ n ≠ 1 := fun n hn =>
    pow_index_pow_ne_one C ratParam (CartanDatum.IsLongestWord.isFiniteType C h.2.1)
      not_isOfFinOrder_ratFuncX n hn
  refine forall₂_congr fun μ hμ => forall₂_congr fun _ _ => exists_congr fun ν =>
    and_congr_right fun hν => ?_
  rw [quantumDim_eq_of_isHighestWeightSum C ratParam ρ ρ' hq h.1 h'.1 h.2.1 (h.2.2 hν)
      (h'.2.2 hν),
    quantumDim_eq_of_isHighestWeightSum C ratParam ρ ρ' hq h.1 h'.1 h.2.1 (h.2.2 hμ)
      (h'.2.2 hμ),
    braidValue_eq_of_isHighestWeightSum C ratParam ρ ρ' hq h.1 h'.1 h.2.1 h'.2.1 _ _
      fun j x hx => ?_]
  by_cases hj : j = ReshetikhinTuraev.Component.mk _ 0
  · rw [if_pos hj] at hx
    obtain rfl : x = ν := by_contra fun hne => hx (Pi.single_eq_of_ne hne 1)
    exact ⟨h.2.2 hν, h'.2.2 hν⟩
  · rw [if_neg hj] at hx
    obtain rfl : x = μ := by_contra fun hne => hx (Pi.single_eq_of_ne hne 1)
    exact ⟨h.2.2 hμ, h'.2.2 hμ⟩

/-- The empty link has the value `1`. -/
theorem levelFormula_nil_zero (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ)) :
    IsLevelValue.formula C k L ρ col c ([] : List (Fin (0 - 1) × Bool)) = 1 := by
  rw [IsLevelValue.formula, ReshetikhinTuraev.inertia_linkingMatrix_nil_zero.1,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_zero.2, IsLevelValue.linkValue,
    braidValue_nil_zero]
  simp

/-- The unknots with the framings `1` and `-1` are normalised to `1` when their values do not
vanish, whatever the matrix of the crossing. -/
theorem levelFormula_kink (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ))
    (b : Bool)
    (h : IsLevelValue.linkValue C k L ρ col c ([(0, b)] : List (Fin (2 - 1) × Bool)) ≠ 0) :
    IsLevelValue.formula C k L ρ col c ([(0, b)] : List (Fin (2 - 1) × Bool)) = 1 := by
  cases b
  · rw [IsLevelValue.formula, ReshetikhinTuraev.inertia_linkingMatrix_neg_kink.1,
      ReshetikhinTuraev.inertia_linkingMatrix_neg_kink.2, pow_one, pow_zero, one_mul, div_self h]
  · rw [IsLevelValue.formula, ReshetikhinTuraev.inertia_linkingMatrix_pos_kink.1,
      ReshetikhinTuraev.inertia_linkingMatrix_pos_kink.2, pow_one, pow_zero, mul_one, div_self h]

/-- A weight that is not the colour of a basis vector has the coefficient zero. -/
theorem levelColour_eq_zero_of_forall_ne (μ : I → ℤ) (h : ∀ a, col a ≠ μ) :
    IsLevelValue.colour C k L ρ col μ = 0 := by
  rw [IsLevelValue.colour, IsStrongKirbyLevel.quantumDim]
  split_ifs
  · exact Finset.sum_eq_zero fun a _ => if_neg fun h' => h a h'.symm
  · rfl

/-- The weight `k + 1` of `sl₂` has no coefficient in the colour of level `k`. -/
theorem levelColour_succ {N : ℕ} (L : AddSubgroup (Fin 1 → ℤ))
    (ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (col : Fin N → Fin 1 → ℤ) (k : ℕ) :
    IsLevelValue.colour (typeA 1) k L ρ col (fun _ => (k : ℤ) + 1) = 0 := by
  rw [IsLevelValue.colour, if_neg]
  intro h
  have := ((LevelWeightsSanity.mem_levelWeights_typeA1 k _).1 h.1).2
  simp at this

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {z : ℂ}

/-- The 3-sphere has the invariant `1`, for every simply connected group and positive level. -/
theorem isLevelValue_sphere (hC : C.IsSimple) (hk : 0 < k) :
    IsLevelValue C k ⊤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 := by
  obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isLevelModule hC k
  exact ⟨hC, hk, fun _ => trivial, N, ρ, col, w₀, 0, [], hρ, Or.inl rfl,
    Braid.isClosureSurgery_nil_sphere,
    (levelFormula_nil_zero _).symm⟩

/-- There is no invariant at level `0`. -/
theorem not_isLevelValue_zero : ¬ IsLevelValue C 0 L M o z := fun h => Nat.lt_irrefl 0 h.2.1

/-- A datum that is not simple has no invariant. -/
theorem not_isLevelValue_of_not_isSimple (hC : ¬ C.IsSimple) : ¬ IsLevelValue C k L M o z :=
  fun h => hC h.1

/-- The affine datum `A₁⁽¹⁾` has no invariant. -/
theorem not_isLevelValue_affineA1 {L : AddSubgroup (Fin 2 → ℤ)} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} (k : ℕ) : ¬ IsLevelValue affineA1 k L M o z := by
  rintro ⟨-, -, -, N, ρ, col, w₀, n, w, ⟨-, hw, -⟩, -⟩
  exact ReducedWordSanity.affineA1_no_longest ⟨w₀, hw⟩

/-- A manifold with an invariant is not empty, compact and connected. -/
theorem IsLevelValue.nonempty_compactSpace_connectedSpace (h : IsLevelValue C k L M o z) :
    Nonempty M ∧ CompactSpace M ∧ ConnectedSpace M := by
  obtain ⟨-, -, -, N, ρ, col, w₀, n, w, -, -, hs, -⟩ := h
  exact ⟨hs.nonempty, hs.compactSpace, hs.connectedSpace⟩

/-- The empty manifold has no invariant. -/
theorem not_isLevelValue_of_isEmpty [IsEmpty M] : ¬ IsLevelValue C k L M o z := fun h =>
  h.nonempty_compactSpace_connectedSpace.1.elim isEmptyElim

/-- The invariant passes along diffeomorphisms that keep the orientation. -/
theorem IsLevelValue.of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (h : IsLevelValue C k L M o z)
    (hd : o.Diffeomorphic o') : IsLevelValue C k L M' o' z := by
  obtain ⟨hC, hk, hL, N, ρ, col, w₀, n, w, hρ, hm, hs, hz⟩ := h
  exact ⟨hC, hk, hL, N, ρ, col, w₀, n, w, hρ, hm, hs.of_diffeomorphic hd, hz⟩

/-- The relation may be read in any module. -/
theorem isLevelValue_iff_forall_isModule :
    IsLevelValue C k L M o z ↔ C.IsSimple ∧ 0 < k ∧ (∀ i, C.toWeight (Pi.single i 1) ∈ L) ∧
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o ∧
        ∀ (N : ℕ)
          (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
            Matrix (Fin N) (Fin N) (RatFunc ℂ))
          (col : Fin N → I → ℤ) (w₀ : List I), IsLevelValue.IsModule C k ρ col w₀ →
            (L = ⊤ ∨ IsLevelValue.IsModular C k L ρ col (braiding C ratParam ρ ρ w₀)) ∧
              z = IsLevelValue.formula C k L ρ col (braiding C ratParam ρ ρ w₀) w := by
  constructor
  · rintro ⟨hC, hk, hL, N, ρ, col, w₀, n, w, hρ, hm, hs, hz⟩
    exact ⟨hC, hk, hL, n, w, hs, fun N' ρ' col' w₀' hρ' =>
      ⟨hm.imp_right (isModular_iff hρ hρ').1, hz.trans (levelFormula_eq hρ hρ' w)⟩⟩
  · rintro ⟨hC, hk, hL, n, w, hs, h⟩
    obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isLevelModule hC k
    exact ⟨hC, hk, hL, N, ρ, col, w₀, n, w, hρ, (h N ρ col w₀ hρ).1, hs, (h N ρ col w₀ hρ).2⟩

end General

section Sl2

variable {k N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- For `sl₂` the unknot with framing `f` coloured by the colour of level `k` has the value
`∑ j ≤ k, s ^ (f j (j + 2)) [j + 1] ^ 2`. -/
theorem levelLinkValue_unknot_sl2 (h : IsLevelValue.IsModule (typeA 1) k ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    IsLevelValue.linkValue (typeA 1) k ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      ∑ a ∈ Finset.range (k + 1),
        IsLevelValue.param (typeA 1) k ^ (f * ((a : ℤ) * (a + 2))) *
          (∑ j ∈ Finset.range (a + 1),
            IsLevelValue.param (typeA 1) k ^ (2 * (2 * (j : ℤ) - a))) ^ 2 :=
  linkValue_unknot_typeA_one h hw

/-- At level `1` of `sl₂` the cube of `s` is `i` and `[2] = 1`. -/
theorem param_typeA_one_one :
    IsLevelValue.param (typeA 1) 1 ^ (3 : ℤ) = Complex.I ∧
      IsLevelValue.param (typeA 1) 1 ^ (-2 : ℤ) + IsLevelValue.param (typeA 1) 1 ^ (2 : ℤ) = 1 := by
  rw [param_typeA_one]
  norm_num only [Nat.cast_one]
  constructor
  · rw [← Complex.exp_int_mul,
      show ((3 : ℤ) : ℂ) * (2 * Real.pi * Complex.I / 12) = (Real.pi / 2 : ℝ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
    simp
  · rw [← Complex.exp_int_mul, ← Complex.exp_int_mul,
      show ((-2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I / 12) = -((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I / 12) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      add_comm, ← Complex.two_cos, ← Complex.ofReal_cos, Real.cos_pi_div_three]
    norm_num

/-- At level `1` of `sl₂` the unknot with framing `f` coloured by `Ω` has the value `1 + i ^ f`. -/
theorem levelLinkValue_unknot_sl2_one (h : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    IsLevelValue.linkValue (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      1 + Complex.I ^ f := by
  rw [levelLinkValue_unknot_sl2 h hw]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  have h2 := param_typeA_one_one.2
  rw [zpow_neg, zpow_ofNat] at h2
  rw [h2, mul_comm f 3, zpow_mul, param_typeA_one_one.1, one_pow, mul_one]

/-- At level `1` of `sl₂` the unknots with the framings `1` and `-1` have the values `1 + i` and
`1 - i`: they are not zero and they see the sign of a crossing. -/
theorem levelLinkValue_kink_sl2_one (h : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀) :
    IsLevelValue.linkValue (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) = 1 + Complex.I ∧
      IsLevelValue.linkValue (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, false)] : List (Fin (2 - 1) × Bool)) = 1 - Complex.I :=
  linkValue_kink_typeA_one_level_one h

/-- At level `1` of `sl₂` surgery along the unknots with framings `1` and `-1`, which gives the
3-sphere, gives the same value `1` as the empty link. -/
theorem levelFormula_kink_sl2_one (h : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀) :
    IsLevelValue.formula (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) = 1 ∧
      IsLevelValue.formula (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, false)] : List (Fin (2 - 1) × Bool)) = 1 := by
  obtain ⟨hp, hm⟩ := levelLinkValue_kink_sl2_one h
  constructor
  · rw [IsLevelValue.formula, ReshetikhinTuraev.inertia_linkingMatrix_pos_kink.1,
      ReshetikhinTuraev.inertia_linkingMatrix_pos_kink.2, pow_one, pow_zero, mul_one, hp,
      div_self]
    intro h0
    have := congrArg Complex.re h0
    simp at this
  · rw [IsLevelValue.formula, ReshetikhinTuraev.inertia_linkingMatrix_neg_kink.1,
      ReshetikhinTuraev.inertia_linkingMatrix_neg_kink.2, pow_one, pow_zero, one_mul, hm,
      div_self]
    intro h0
    have := congrArg Complex.re h0
    simp at this

/-- At level `1` of `sl₂` surgery along the unknot with framing `2` gives the value `0`. -/
theorem levelFormula_unknot_two_sl2_one (h : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀)
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => 2⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    IsLevelValue.formula (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w = 0 := by
  rw [IsLevelValue.formula, levelLinkValue_unknot_sl2_one h hw,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.I_sq, add_neg_cancel,
    zero_div]

/-- At level `1` of `sl₂` the product `S¹ × S²` has the invariant `2`, the number of colours. -/
theorem isLevelValue_sl2_one_circleSphere
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsLevelValue (typeA 1) 1 ⊤ (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o 2 := by
  have hC : (typeA 1).IsSimple := isStrongKirbyLevel_typeA_one_one.isSimple
  obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isLevelModule hC 1
  refine ⟨hC, Nat.one_pos, fun _ => trivial, N, ρ, col, w₀, 1, [], hρ, Or.inl rfl,
    Braid.isClosureSurgery_nil_one_circleSphere o, ?_⟩
  have hcl : Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => ReshetikhinTuraev.Component.mk [] 0) := by
    obtain ⟨f, hf⟩ := Braid.ClosedBraid.isClosedBraid_nil_unknot
    refine ⟨f, Knot.unknot, hf, Knot.Link.IsotopicB.refl _,
      fun c => congrArg _ (Subsingleton.elim _ _), fun c => ?_⟩
    rw [ReshetikhinTuraev.linkingMatrix_nil]
    rfl
  rw [IsLevelValue.formula, ReshetikhinTuraev.inertia_linkingMatrix_nil_one.1,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_one.2, levelLinkValue_unknot_sl2_one hρ hcl]
  norm_num

/-- At level `1` of `sl₂` surgery along an unknot with framing `3` has the invariant `-i`: the
invariant sees the orientation of this lens space. -/
theorem isLevelValue_unknot_three {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => 3⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e)
    (hM : Braid.IsClosureSurgery w M o) :
    IsLevelValue (typeA 1) 1 ⊤ M o (-Complex.I) := by
  have hC : (typeA 1).IsSimple := isStrongKirbyLevel_typeA_one_one.isSimple
  obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isLevelModule hC 1
  refine ⟨hC, Nat.one_pos, fun _ => trivial, N, ρ, col, w₀, n, w, hρ, Or.inl rfl, hM, ?_⟩
  have hp : ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia = 1 := by
    rw [hw.posInertia_linkingMatrix, Matrix.posInertia_of_subsingleton _ 0]
    exact if_pos (by simp [Knot.Link.linkingMatrix])
  have hn : ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia = 0 := by
    rw [hw.negInertia_linkingMatrix, Matrix.negInertia_of_subsingleton _ 0]
    exact if_neg (by simp [Knot.Link.linkingMatrix])
  rw [IsLevelValue.formula, hp, hn, levelLinkValue_unknot_sl2_one hρ hw,
    (levelLinkValue_kink_sl2_one hρ).1, pow_one, pow_zero, mul_one, eq_div_iff]
  · rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.I_pow_three]
    linear_combination -Complex.I_sq
  · intro h
    have := congrArg Complex.re h
    simp at this

open Manifold3 in
attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere in
/-- At level `1` of `sl₂` the lens space `L(4, 1)` has the invariant `1 + i` with the orientation
that comes from the 3-sphere, and `1 - i` with the opposite orientation. -/
theorem isLevelValue_sl2_one_lens :
    IsLevelValue (typeA 1) 1 ⊤ (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) (1 + Complex.I) ∧
      IsLevelValue (typeA 1) 1 ⊤ (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup) (1 - Complex.I) := by
  have hC : (typeA 1).IsSimple := isStrongKirbyLevel_typeA_one_one.isSimple
  obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isLevelModule hC 1
  have hs := Braid.isClosureSurgery_neg_four_lens
  exact ⟨⟨hC, Nat.one_pos, fun _ => trivial, N, ρ, col, w₀, 5, _, hρ, Or.inl rfl, hs,
      (formula_staircase_typeA_one_level_one hρ false).symm⟩,
    ⟨hC, Nat.one_pos, fun _ => trivial, N, ρ, col, w₀, 5, _, hρ, Or.inl rfl, hs.mirror,
      (formula_staircase_typeA_one_level_one hρ true).symm⟩⟩

/-- At level `1` of `sl₂` the colour of the whole box at the same root gives on every unknot four
times the value of the colour of the level. -/
theorem kirbyValue_eq_four_mul_levelLinkValue {N' : ℕ}
    {ρ' : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      →ₐ[RatFunc ℂ] Matrix (Fin N') (Fin N') (RatFunc ℂ)}
    {col' : Fin N' → Fin 1 → ℤ} {w₀' : List (Fin 1)}
    (h : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀)
    (h' : IsColourModule (typeA 1) (IsLevelValue.param (typeA 1) 1) ρ' col' w₀')
    {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) (IsLevelValue.param (typeA 1) 1) ρ' col'
        (braiding (typeA 1) ratParam ρ' ρ' w₀') w =
      4 * IsLevelValue.linkValue (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w := by
  obtain ⟨h3, h2⟩ := param_typeA_one_one
  rw [kirbyValue_unknot_sl2 (show IsLevelValue.param (typeA 1) 1 ≠ 0 from Complex.exp_ne_zero _) h' hw, levelLinkValue_unknot_sl2_one h hw]
  set ζ := IsLevelValue.param (typeA 1) 1 with hζdef
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  have h12 : ζ ^ (12 : ℤ) = 1 := by
    rw [show (12 : ℤ) = 3 * 4 by norm_num, zpow_mul, h3, zpow_ofNat, Complex.I_pow_four]
  have hord : orderOf (ζ ^ 4) = 3 := by
    refine (IsPrimitiveRoot.eq_orderOf (k := 3) ?_).symm
    rw [hζdef, param_typeA_one, Nat.cast_one, ← Complex.exp_nat_mul]
    convert Complex.isPrimitiveRoot_exp 3 (by norm_num) using 2
    push_cast
    ring
  have hz : ∀ a b : ℤ, a % 12 = b → ζ ^ a = ζ ^ b := fun a b hab => by
    conv_lhs => rw [← Int.mul_ediv_add_emod a 12, hab]
    rw [zpow_add₀ hζ, zpow_mul, h12, one_zpow, one_mul]
  have hf : ∀ a b : ℤ, a % 12 = b → ζ ^ (f * a) = (ζ ^ b) ^ f := fun a b hab => by
    rw [mul_comm, zpow_mul, hz a b hab]
  rw [hord]
  have hn : ∀ a : ℤ, ζ ^ a = ζ ^ (a % 12).toNat := fun a => by
    rw [hz a (a % 12) rfl, ← zpow_natCast ζ (a % 12).toNat,
      Int.toNat_of_nonneg (Int.emod_nonneg a (by norm_num))]
  have hf' : ∀ a : ℤ, ζ ^ (f * a) = (ζ ^ (a % 12).toNat) ^ f := fun a => by
    rw [mul_comm, zpow_mul, hn a]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hf', hn]
  norm_num
  simp only [Int.reduceToNat]
  have h3' : ζ ^ 3 = Complex.I := by
    rw [← zpow_ofNat]
    exact h3
  have h6 : ζ ^ 6 = -1 := by
    rw [show ζ ^ 6 = (ζ ^ 3) ^ 2 by ring, h3', Complex.I_sq]
  have h2' : ζ ^ 10 + ζ ^ 2 = 1 := by
    rw [hn (-2), hn 2] at h2
    exact h2
  have h10 : ζ ^ 10 = 1 - ζ ^ 2 := by linear_combination h2'
  have h84 : ζ ^ 4 - ζ ^ 2 + 1 = 0 := by
    linear_combination ζ ^ 4 * h6 - h2'
  have h8 : ζ ^ 8 = -1 - ζ ^ 4 := by linear_combination ζ ^ 2 * h6 + h84
  rw [h10, h8, h6, h3']
  ring

/-- A sum of powers of the variable takes at a non-zero number the sum of its powers. -/
theorem eval_sum_ratParam_zpow {ζ : ℂ} (hζ : ζ ≠ 0) (n : ℕ) (g : ℕ → ℤ) :
    RatFunc.eval (RingHom.id ℂ) ζ
        (∑ j ∈ Finset.range n, ((ratParam ^ g j : (RatFunc ℂ)ˣ) : RatFunc ℂ)) =
      ∑ j ∈ Finset.range n, ζ ^ g j := by
  have hzmem : ∀ m : ℤ, ((ratParam ^ m : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ := fun m => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem_laurentRing m
  have hE : (∑ j ∈ Finset.range n, ((ratParam ^ g j : (RatFunc ℂ)ˣ) : RatFunc ℂ)) =
      ((∑ j ∈ Finset.range n, (⟨_, hzmem (g j)⟩ : ↥(laurentRing ℂ))) : ↥(laurentRing ℂ)) := by
    push_cast
    rfl
  rw [hE, ← laurentEval_apply ζ hζ, map_sum]
  exact Finset.sum_congr rfl fun j _ => laurentEval_ratParam_zpow hζ _ _

/-- The lattice of the characters of `SO(3)` contains the root of `sl₂`. -/
theorem toWeight_mem_evenWeights (i : Fin 1) :
    (typeA 1).toWeight (Pi.single i 1) ∈ AddSubgroup.zmultiples (fun _ : Fin 1 => (2 : ℤ)) := by
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨1, funext fun j => ?_⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, CartanDatum.toWeight_eq_mulVec]
  simp [typeA, ofSymm, CartanMatrix.A]

/-- A lattice without the roots gives no invariant. -/
theorem not_isLevelValue_bot {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} : ¬ IsLevelValue (typeA 1) k ⊥ M o z := fun h => by
  have h1 := AddSubgroup.mem_bot.1 (h.2.2.1 0)
  rw [CartanDatum.toWeight_eq_mulVec] at h1
  simpa [typeA, ofSymm, CartanMatrix.A] using congrFun h1 0

/-- At level `1` the only label of `SO(3)` is `0`. -/
theorem eq_zero_of_mem_evenWeights {μ : Fin 1 → ℤ} (hμ : μ ∈ (typeA 1).levelWeights 1)
    (hL : μ ∈ AddSubgroup.zmultiples (fun _ : Fin 1 => (2 : ℤ))) : μ = 0 := by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hL
  obtain ⟨h0, h1⟩ := (LevelWeightsSanity.mem_levelWeights_typeA1 1 _).1 hμ
  have hm : m = 0 := by simp at h0 h1; omega
  simp [hm]

/-- The level `1` of `SO(3)`, with `r = 3`, is modular. -/
theorem isModular_evenWeights_one
    (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ)) :
    IsLevelValue.IsModular (typeA 1) 1 (AddSubgroup.zmultiples (fun _ => 2)) ρ col c :=
  fun _ hμ hL hne => absurd (eq_zero_of_mem_evenWeights hμ hL) hne

/-- At level `1` the product `S¹ × S²` has the invariant `1` of `SO(3)`, the number of its labels,
while it has the invariant `2` of `SU(2)`. -/
theorem isLevelValue_so3_one_circleSphere
    (o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 Manifold3.CircleSphere)) :
    IsLevelValue (typeA 1) 1 (AddSubgroup.zmultiples (fun _ => 2))
      (Manifold.OverEuclidean 3 Manifold3.CircleSphere) o 1 := by
  classical
  have hC : (typeA 1).IsSimple := isStrongKirbyLevel_typeA_one_one.isSimple
  obtain ⟨N, ρ, col, w₀, hρ⟩ := exists_isLevelModule hC 1
  refine ⟨hC, Nat.one_pos, toWeight_mem_evenWeights, N, ρ, col, w₀, 1, [], hρ,
    Or.inr (isModular_evenWeights_one _), Braid.isClosureSurgery_nil_one_circleSphere o, ?_⟩
  have hcl : Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => ReshetikhinTuraev.Component.mk [] 0) := by
    obtain ⟨f, hf⟩ := Braid.ClosedBraid.isClosedBraid_nil_unknot
    refine ⟨f, Knot.unknot, hf, Knot.Link.IsotopicB.refl _,
      fun c => congrArg _ (Subsingleton.elim _ _), fun c => ?_⟩
    rw [ReshetikhinTuraev.linkingMatrix_nil]
    rfl
  have hs : ¬ IsOfFinOrder (ratParam : (RatFunc ℂ)ˣ) := not_isOfFinOrder_ratFuncX
  have h0 : (fun _ => ((0 : ℕ) : ℤ) : Fin 1 → ℤ) ∈ (typeA 1).levelWeights 1 :=
    (LevelWeightsSanity.mem_levelWeights_typeA1 1 _).2 ⟨le_rfl, by norm_num⟩
  rw [IsLevelValue.formula, ReshetikhinTuraev.inertia_linkingMatrix_nil_one.1,
    ReshetikhinTuraev.inertia_linkingMatrix_nil_one.2, IsLevelValue.linkValue,
    braidValue_const_eq_sum (typeA 1) ratParam ρ col _ _ _ hcl.component_eq_of_one _
      {(fun _ => ((0 : ℕ) : ℤ))} fun μ hμ => ?_,
    Finset.sum_singleton, IsLevelValue.colour, if_pos (And.intro h0 ⟨0, by funext; simp⟩),
    quantumDim_typeA_one ratParam hs hρ.1 0 (hρ.2.2 h0),
    braidValue_unknot_typeA_one ratParam hs hρ.1 hρ.2.1 hcl 0 (hρ.2.2 h0)]
  · simp
  · rw [IsLevelValue.colour, if_neg fun h => hμ ?_]
    rw [Finset.mem_singleton, eq_zero_of_mem_evenWeights h.1 h.2]
    rfl

/-- The level `2` of `SO(3)`, with `r = 4`, is not modular: the label `2` is transparent, its
Hopf link with itself has the value `1 = [3] ^ 2`. -/
theorem not_isModular_evenWeights_two (h : IsLevelValue.IsModule (typeA 1) 2 ρ col w₀) :
    ¬ IsLevelValue.IsModular (typeA 1) 2 (AddSubgroup.zmultiples (fun _ => 2)) ρ col
      (braiding (typeA 1) ratParam ρ ρ w₀) := by
  classical
  intro hm
  have hs : ¬ IsOfFinOrder (ratParam : (RatFunc ℂ)ˣ) := not_isOfFinOrder_ratFuncX
  have hq : ∀ n : ℕ, n ≠ 0 → (ratParam ^ (typeA 1).index : (RatFunc ℂ)ˣ) ^ n ≠ 1 := fun n hn =>
    pow_index_pow_ne_one (typeA 1) ratParam (CartanDatum.IsLongestWord.isFiniteType _ h.2.1)
      not_isOfFinOrder_ratFuncX n hn
  have h2 : (fun _ => ((2 : ℕ) : ℤ) : Fin 1 → ℤ) ∈ (typeA 1).levelWeights 2 :=
    (LevelWeightsSanity.mem_levelWeights_typeA1 2 _).2 ⟨by norm_num, by norm_num⟩
  have h2L : (fun _ => ((2 : ℕ) : ℤ) : Fin 1 → ℤ) ∈
      AddSubgroup.zmultiples (fun _ : Fin 1 => (2 : ℤ)) := ⟨1, by funext; simp⟩
  obtain ⟨ν, hν, hνL, hν0, hne⟩ := hm _ h2 h2L fun h0 => by simpa using congrFun h0 0
  obtain rfl : ν = fun _ => ((2 : ℕ) : ℤ) := by
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hνL
    obtain ⟨ha, hb⟩ := (LevelWeightsSanity.mem_levelWeights_typeA1 2 _).1 hν
    have hm1 : m = 1 := by
      have : m ≠ 0 := fun hm0 => hν0 (by simp [hm0])
      simp at ha hb
      omega
    funext
    simp [hm1]
  refine hne ?_
  have hs4 : ((ratParam : (RatFunc ℂ)ˣ) : RatFunc ℂ) ^ 4 ≠ 1 := fun h4 =>
    hs (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Units.ext h4⟩)
  have hV := isHighestWeightSum_weylRep ratParam hs4 hs 2
  rw [quantumDim_typeA_one ratParam hs h.1 2 (h.2.2 h2),
    braidValue_eq_of_isHighestWeightSum (typeA 1) ratParam ρ (weylRep ratParam 2 hs4) hq h.1 hV
      h.2.1 CartanDatum.isLongestWord_typeA_one _ _ fun j x hx => ?_]
  · rw [show (fun _ _ => ((2 : ℕ) : ℤ) : Fin (2 + 1) → Fin 1 → ℤ) = fun _ _ => 2 by norm_num,
      braidValue_weylRep_two_sq ratParam hs4 hq _ (by simp) (by simp),
      eval_sum_ratParam_zpow (show IsLevelValue.param (typeA 1) 2 ≠ 0 from Complex.exp_ne_zero _),
      eval_sum_ratParam_zpow (show IsLevelValue.param (typeA 1) 2 ≠ 0 from Complex.exp_ne_zero _)]
    set ζ := IsLevelValue.param (typeA 1) 2 with hζdef
    have h4 : ζ ^ 4 = Complex.I := by
      rw [hζdef, param_typeA_one, ← Complex.exp_nat_mul,
        show ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (4 * ((2 : ℕ) + 2 : ℂ))) =
          (Real.pi / 2 : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    simp only [show ζ ^ 16 = (ζ ^ 4) ^ 4 by ring, show ζ ^ 12 = (ζ ^ 4) ^ 3 by ring,
      show ζ ^ 8 = (ζ ^ 4) ^ 2 by ring, h4]
    norm_num [pow_succ, Complex.I_mul_I, Complex.inv_I]
  · simp only [ite_self] at hx
    obtain rfl : x = fun _ => ((2 : ℕ) : ℤ) := by_contra fun hx' => hx (Pi.single_eq_of_ne hx' 1)
    exact ⟨h.2.2 h2, ⟨0, rfl⟩⟩

/-- At level `1` of `sl₂` the label `1` is not transparent: its Hopf link with itself has the
value `-1`, and `[2] ^ 2 = 1`.  The category of `SU(2)` is modular there. -/
theorem isModular_sl2_one (h : IsLevelValue.IsModule (typeA 1) 1 ρ col w₀) :
    IsLevelValue.IsModular (typeA 1) 1 ⊤ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) := by
  classical
  intro μ hμ _ hμ0
  obtain rfl : μ = fun _ => ((1 : ℕ) : ℤ) := by
    obtain ⟨ha, hb⟩ := (LevelWeightsSanity.mem_levelWeights_typeA1 1 μ).1 hμ
    have hne : μ 0 ≠ 0 := fun h0 => hμ0 (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)
    funext i
    rw [Subsingleton.elim i 0]
    simp at hb ⊢
    omega
  refine ⟨_, hμ, AddSubgroup.mem_top _, hμ0, ?_⟩
  have hs : ¬ IsOfFinOrder (ratParam : (RatFunc ℂ)ˣ) := not_isOfFinOrder_ratFuncX
  have hq : ∀ n : ℕ, n ≠ 0 → (ratParam ^ (typeA 1).index : (RatFunc ℂ)ˣ) ^ n ≠ 1 := fun n hn =>
    pow_index_pow_ne_one (typeA 1) ratParam (CartanDatum.IsLongestWord.isFiniteType _ h.2.1)
      not_isOfFinOrder_ratFuncX n hn
  have hs4 : ((ratParam : (RatFunc ℂ)ˣ) : RatFunc ℂ) ^ 4 ≠ 1 := fun h4 =>
    hs (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Units.ext h4⟩)
  have hV := isHighestWeightSum_weylRep ratParam hs4 hs 1
  have hsum : ((ratParam ^ (6 : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) +
      ((ratParam ^ (2 : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) +
      ((ratParam ^ (-2 : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) +
      ((ratParam ^ (-6 : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) =
      ∑ j ∈ Finset.range 4, ((ratParam ^ (6 - 4 * (j : ℤ)) : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
    simp [Finset.sum_range_succ]
  rw [quantumDim_typeA_one ratParam hs h.1 1 (h.2.2 hμ),
    braidValue_eq_of_isHighestWeightSum (typeA 1) ratParam ρ (weylRep ratParam 1 hs4) hq h.1 hV
      h.2.1 CartanDatum.isLongestWord_typeA_one _ _ fun j x hx => ?_]
  · rw [show (fun _ _ => ((1 : ℕ) : ℤ) : Fin (1 + 1) → Fin 1 → ℤ) = fun _ _ => 1 by norm_num,
      braidValue_typeA_one_sq (weylRep_one_E ratParam hs4 0) (weylRep_one_F ratParam hs4 0)
        (weylRep_one_K ratParam hs4) hq _ (by simp) (by simp), hsum,
      eval_sum_ratParam_zpow (show IsLevelValue.param (typeA 1) 1 ≠ 0 from Complex.exp_ne_zero _),
      eval_sum_ratParam_zpow (show IsLevelValue.param (typeA 1) 1 ≠ 0 from Complex.exp_ne_zero _)]
    obtain ⟨h3, h2⟩ := param_typeA_one_one
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    have h6 : IsLevelValue.param (typeA 1) 1 ^ 6 = -1 := by
      rw [zpow_ofNat] at h3
      rw [show IsLevelValue.param (typeA 1) 1 ^ 6 = (IsLevelValue.param (typeA 1) 1 ^ 3) ^ 2 by ring,
        h3, Complex.I_sq]
    rw [zpow_neg, zpow_ofNat] at h2
    rw [h6, h2]
    intro hcon
    norm_num at hcon
    have h5 : IsLevelValue.param (typeA 1) 1 ^ 2 +
        (IsLevelValue.param (typeA 1) 1 ^ 2)⁻¹ = 1 := by rw [add_comm]; exact h2
    have h7 : (-1 : ℂ) = 1 := by linear_combination hcon - h5
    norm_num at h7
  · simp only [ite_self] at hx
    obtain rfl : x = fun _ => ((1 : ℕ) : ℤ) := by_contra fun hx' => hx (Pi.single_eq_of_ne hx' 1)
    exact ⟨h.2.2 hμ, ⟨0, rfl⟩⟩

/-- So `SO(3)` has no invariant at level `2`. -/
theorem not_isLevelValue_so3_two {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} :
    ¬ IsLevelValue (typeA 1) 2 (AddSubgroup.zmultiples (fun _ => 2)) M o z := by
  rintro ⟨-, -, -, N, ρ, col, w₀, n, w, hρ, hm | hm, -, -⟩
  · have h1 : (fun _ => (1 : ℤ) : Fin 1 → ℤ) ∈ AddSubgroup.zmultiples (fun _ : Fin 1 => (2 : ℤ)) :=
      hm ▸ AddSubgroup.mem_top _
    obtain ⟨m, hm'⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
    have := congrFun hm' 0
    simp at this
    omega
  · exact not_isModular_evenWeights_two hρ hm

end Sl2

end Lie

end WRT
