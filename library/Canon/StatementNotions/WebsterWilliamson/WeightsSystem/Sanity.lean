import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LatticeWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.FiltrationUnique
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.RankOneWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.WeightBounds
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem

/-!
# Tests of the weights of complexes over Weil systems

Constant sheaves and their duals, constant sheaves on the closures of strata, the sheaf of a closed
braid with one crossing, and a complex whose weights are smaller than those of its stalks.
-/

namespace WebsterWilliamson.Weil.IsPure.Sanity

open CategoryTheory Limits DerivedCategory QuotientStack StatementNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

section

variable {S : QuotientStack k} [S.IsAlgebraic] {L : (latticeComplex S F E).FullSubcategory}
  {v : ℤ}

/-- The weights of a complex are those of the cohomology sheaves of a lattice. They do not depend on
the lattice. -/
theorem hasWeightLE_ofLattice_iff : HasWeightLE v ((ofLattice _ F E).obj L) ↔
    ∀ j, HasPointwiseWeights ((Plus.homologyFunctor _ j).obj L.obj) (Set.Iic (v + j)) :=
  ⟨fun h j ↦ have ⟨_, hX, ⟨r⟩⟩ := hasLattice_iff.1 h
    hasPointwiseWeights_of_retract r _ (hX j) Set.nonempty_Iic,
      fun h ↦ hasLattice_iff.2 ⟨L, h, ⟨.refl _⟩⟩⟩

variable [Fact S.HasSmoothSpace]

/-- The same for the cohomology sheaves of the dual of a lattice. -/
theorem hasWeightGE_ofLattice_iff : HasWeightGE v ((ofLattice _ F E).obj L) ↔
    ∀ j, HasPointwiseWeights ((dualHomology S F _ ℓ j).obj (.op L.obj)) (Set.Iic (-v + j)) := by
  refine ⟨fun h j ↦ ?_, fun h ↦ hasLattice_iff.2 ⟨L, h, ⟨.refl _⟩⟩⟩
  obtain ⟨X, hX, ⟨r⟩⟩ := hasLattice_iff.1 h
  let G := (latticeComplex S F E).ι ⋙ (dualHomology S F (IntegerRing E) ℓ j).rightOp
  have h' : IsSummandUpTo ℓ (G.obj L).unop (G.obj X).unop := fun N hN ↦
    (isSummandUpTo_of_retract r).map G (N.comap (unopHom _ _))
      fun f g ↦ hN g.unop f.unop
  exact .of_isSummandUpTo (Fact.out : ℓ.Prime).ne_zero h' (hX j) Set.nonempty_Iic

/-- The bounds pass to direct summands. -/
theorem hasWeight_of_retract {K K' : RationalComplex S F E} (r : Retract K' K) :
    (HasWeightLE v K → HasWeightLE v K') ∧ (HasWeightGE v K → HasWeightGE v K') := by
  constructor <;> intro h <;> obtain ⟨X, hX, ⟨t⟩⟩ := hasLattice_iff.1 h <;>
    exact hasLattice_iff.2 ⟨X, hX, ⟨r.trans t⟩⟩

/-- A bound implies the weaker ones. -/
theorem hasWeight_mono {K : RationalComplex S F E} {v' : ℤ} (hv : v ≤ v') :
    (HasWeightLE v K → HasWeightLE v' K) ∧ (HasWeightGE v' K → HasWeightGE v K) := by
  constructor <;> intro h <;> obtain ⟨X, hX, r⟩ := hasLattice_iff.1 h <;>
    exact hasLattice_iff.2 ⟨X, fun j ↦ (hX j).mono (Set.Iic_subset_Iic.2 (by lia)), r⟩

/-- A shift adds to the weights. -/
theorem hasWeight_shift {K : RationalComplex S F E} (d : ℤ) :
    (HasWeightLE v K → HasWeightLE (v + d) (K⟦d⟧)) ∧
      (HasWeightGE v K → HasWeightGE (v + d) (K⟦d⟧)) :=
  ⟨fun h ↦ h.shift d, fun h ↦ h.shift d⟩

end

/-- The zero complex has every weight. -/
theorem isPure_of_isZero {K : RationalComplex (braidStack w k) F E} (hK : IsZero K) (v : ℤ) :
    IsPure v K :=
  (isPerverse_isPure_of_isZero hK v).2

/-- A lower bound for the weights of a complex that is perverse up to a shift and not zero is at
most an upper bound. -/
theorem le_of_hasWeight {K : RationalComplex (braidStack w k) F E} (hK : ¬ IsZero K) {d : ℤ}
    (h : IsPerverse (K⟦d⟧)) {a b : ℤ} (ha : HasWeightGE a K) (hb : HasWeightLE b K) : a ≤ b :=
  WebsterWilliamson.le_of_hasWeight hK h ha hb

variable {S : Finset (Fin w.length)} (r : SquareRoot E k) {v a b : ℤ}

/-- Let `r` be a square root of the number of elements of the finite field. The constant sheaf on
the closure of a stratum on which the Frobenius automorphism acts by `r ^ v` has the weight `v`, and
a shift adds to the weight. -/
theorem hasWeight_stratumSheaf_iff :
    (HasWeightLE b ((stratumSheaf k F S (r.1 ^ v))⟦a⟧) ↔ v + a ≤ b) ∧
      (HasWeightGE b ((stratumSheaf k F S (r.1 ^ v))⟦a⟧) ↔ b ≤ v + a) := by
  let K := stratumSheaf k F S (r.1 ^ v)
  have h₀ : ¬ IsZero (K⟦a⟧) := fun h ↦ not_isZero_stratumSheaf (r.1 ^ v)
    (((shiftFunctor _ (-a)).map_isZero h).of_iso (shiftShiftNeg K a).symm)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, stratumDim k S = d := ⟨_, stratumDim_eq S⟩
  have h₁ : IsPerverse (K⟦a⟧⟦d - a⟧) := IsPerverse.prop_of_iso
    ((shiftFunctorAdd' _ a (d - a) d (by simp)).app K) (isPerverse_stratumSheaf _ hd)
  have h := hasWeight_stratumSheaf (F := F) (S := S) r (v := v) (c := a) le_rfl le_rfl
  exact ⟨⟨le_of_hasWeight h₀ h₁ h.2, fun hb ↦ (hasWeight_stratumSheaf r hb le_rfl).1⟩,
    ⟨fun hb ↦ le_of_hasWeight h₀ h₁ hb h.1, fun hb ↦ (hasWeight_stratumSheaf r le_rfl hb).2⟩⟩

/-- It is pure of this weight only. -/
theorem isPure_stratumSheaf_iff : IsPure b ((stratumSheaf k F S (r.1 ^ v))⟦a⟧) ↔ b = v + a :=
  (and_congr (hasWeight_stratumSheaf_iff r).1 (hasWeight_stratumSheaf_iff r).2).trans
    ⟨fun h ↦ h.2.antisymm h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- There are no maps from a perverse complex to a perverse shift of such a sheaf, if the weights of
the complex are smaller. -/
theorem eq_zero_of_lt {K : RationalComplex (braidStack w k) F E} (hK : IsPerverse K)
    (hL : IsPerverse ((stratumSheaf k F S (r.1 ^ v))⟦a⟧)) (h : HasWeightLE b K) (hb : b < v + a)
    (f : K ⟶ (stratumSheaf k F S (r.1 ^ v))⟦a⟧) : f = 0 :=
  eq_zero_of_hasWeightLE r hK hL h hb f

/-- Duality. On a smooth stack of dimension `d`, the dual of the constant sheaf of rank one for a
unit `u` is the constant sheaf for `u⁻¹`, shifted by `2 * d` and twisted by `d`. On the stack of a
closed braid, the first one has weights at least `v` if and only if the second one has weights at
most `-v`. -/
theorem hasWeightGE_iff_dual {u : (IntegerRing E)ˣ} (d : ℤ) :
    HasWeightGE v (rankOneSheaf (braidStack w k) F u) ↔ HasWeightLE (-v)
      ((twistShift (braidStack w k) F r (2 * d)).obj (rankOneSheaf _ F u⁻¹)) := by
  let K := AlgebraicClosure (FractionRing (IntegerRing E))
  obtain ⟨hq, hr⟩ := pos_and_algebraMap_sq_eq K r.2
  obtain ⟨i⟩ := nonempty_twist_rankOneSheaf_iso (G := twistShift (braidStack w k) F r (2 * d)) rfl
    (refl (r.1 ^ (-(2 * d)) * u⁻¹))
  have h₁ (x : ℤ) : IsWeilNumber (Nat.card k) x
      (algebraMap (IntegerRing E) K (r.1 ^ (-(2 * d)) * u⁻¹ : (IntegerRing E)ˣ)) ↔
        IsWeilNumber (Nat.card k) (-(2 * d) - x) (algebraMap (IntegerRing E) K u) := by
    rw [← isWeilNumber_zpow_mul_inv_iff hq hr, Units.val_mul, map_mul, algebraMap_units_zpow,
      ← zpow_neg_one u, algebraMap_units_zpow, zpow_neg_one]
  have h₂ (L : RationalComplex (braidStack w k) F E) :
      HasWeightLE (-v) (L⟦2 * d⟧) ↔ HasWeightLE (-v - 2 * d) L :=
    ⟨fun h ↦ (HasWeightLE _).prop_of_iso (shiftShiftNeg L (2 * d)) (h.shift (-(2 * d))),
      fun h ↦ by simpa using h.shift (2 * d)⟩
  rw [hasWeight_rankOneSheaf_iff.2, (HasWeightLE (-v)).prop_iff_of_iso i, h₂,
    hasWeight_rankOneSheaf_iff.1]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨-(2 * d) - x, by lia, (h₁ _).2 (by simpa using h)⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨-(2 * d) - x, by lia, (h₁ x).1 h⟩⟩

/-- The weights of the sheaf of a closed braid are at most the number of the crossings `true`, and
at least minus the number of the crossings `false`. -/
theorem hasWeight_braidSheaf : HasWeightLE (w.countP (·.2)) (braidSheaf w F r) ∧
    HasWeightGE (-(w.countP (!·.2))) (braidSheaf w F r) :=
  WebsterWilliamson.hasWeight_braidSheaf r

/-- The sheaf of a closed braid with one crossing is not pure. -/
theorem not_isPure_braidSheaf (i : Fin (n - 1)) (s : Bool) (v : ℤ) :
    ¬ IsPure v (braidSheaf [(i, s)] F r) :=
  not_isPure_one_crossing i s r v

variable (k F) in
include r in
/-- A complex can have smaller weights than its stalks. An example is the constant sheaf on the open
cell of the only crossing of a closed braid, extended by zero. -/
theorem exists_not_hasWeightGE (i : Fin (n - 1)) :
    ∃ K : (latticeComplex (braidStack [(i, false)] k) F E).FullSubcategory,
      (∀ j, HasPointwiseWeights ((Plus.homologyFunctor _ j).obj K.obj) (Set.Ici j)) ∧
        ¬ HasWeightGE 0 ((ofLattice _ F E).obj K) := by
  refine ⟨⟨_, latticeComplex_foldr [(i, false)] F fun a ↦ ([(i, false)].get a).2⟩, fun j ↦ ?_,
    fun h ↦ not_isPure_one_crossing i false r 0 ⟨?_, h.twistShift _ r⟩⟩
  · refine (HasStalkWeights.extension (braidStack.openCell _ k 0) (L := (Plus.singleFunctor _ 0).obj
      (constantSystem _ F 1)) ?_).hasPointwiseWeights Set.self_mem_Ici
    obtain rfl | hj := eq_or_ne j 0
    · have h := hasStalkWeights_scalarAut (S := braidStack [(i, false)] k) (F := F)
        (isWeilNumber_algebraMap_zpow _ r.2 0) (Set.mem_singleton 0)
      rw [zpow_zero, map_one] at h
      exact h.of_iso ((homologySingleIso _).app _)
    · exact hasStalkWeights_of_isZero
        (isZero_homology ⟨(shiftFunctorZero _ ℤ).symm.app _⟩ (by simpa)) _
  · simpa using (WebsterWilliamson.hasWeight_braidSheaf (F := F) (w := [(i, false)]) r).1

end WebsterWilliamson.Weil.IsPure.Sanity
