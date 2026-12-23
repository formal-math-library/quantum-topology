/-
Tests for the conditions on crystal bases.
-/
import Canon.Published3.CrystalBase.Conditions
import Canon.Lemmas.Links3.CrystalBase.Conditions
import Canon.Crystal.Infinity.Sanity
import Canon.Crystal.GlobalBasis.Sanity

/-!
# Tests for the conditions on crystal bases

* A pair `(L, B)` is a crystal base of a module over a quantum group exactly when it satisfies these
  conditions, for Kashiwara's operators and the weight spaces of the module, and the remaining ones.
* The pair `(L(∞), B(∞))` of the negative part satisfies both conditions.
* Operators: the identity and multiplication by `q` satisfy the condition, and so do composites;
  multiplication by `2` preserves `L(∞)` but not `B(∞)`, and multiplication by `q⁻¹` does not
  preserve `L(∞)`.
* Weights: a class `b ≠ 0` in `B` has only one weight; the line of `1 + θ_i` is not the sum of its
  parts.
-/

namespace Published3.CrystalBase.ConditionsSanity

open QuantumGroup Crystal
open scoped Pointwise

section Module

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
variable (M : Type*) [AddCommGroup M] [Module (RatFunc ℚ) M] [Module ℚ M]
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
variable (L : Submodule regularAtZero M)
variable (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))

/-- A pair `(L, B)` is a crystal base of a module `M` over the quantum group exactly when `L` is a
lattice, `B` a basis of `L / q L`, Kashiwara's operators on `M` satisfy the condition on operators,
the weight spaces of `M` satisfy the condition on weights, and `f̃_i b = b'` is equivalent to
`ẽ_i b' = b` for `b` and `b'` in `B`. -/
theorem isCrystalBasis_iff_conditions :
    IsCrystalBasis R M L B ↔
      (IsLatticeOver regularAtZero (L : Set M) ∧
        (LinearIndependent ℚ
          fun b : B => (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) ∧
        Submodule.span ℚ B = ⊤) ∧
      (∀ i, InducesOnBase L B
          (Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i) ∧
        InducesOnBase L B
          (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i)) ∧
      IsWeightCompatible L B
        (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M) ∧
      ∀ (i : I) (x y x' y' : L),
        (x' : M) = Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i x →
        (y' : M) = Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i y →
        Submodule.Quotient.mk x ∈ B → Submodule.Quotient.mk y ∈ B →
        ((Submodule.Quotient.mk x' :
            ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
            Submodule.Quotient.mk y ↔
          (Submodule.Quotient.mk y' :
            ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
            Submodule.Quotient.mk x) :=
  isCrystalBasis_iff R M L B

end Module

section Negative

variable {I : Type*} (C : CartanDatum I)

/-- The operators `ẽ_i` and `f̃_i` of the negative part preserve `L(∞)` and induce maps from `B(∞)`
to `B(∞) ∪ {0}`. -/
theorem inducesOnBase_kashiwara (i : I) :
    InducesOnBase (LusztigAlgebraB.crystalLattice C) (LusztigAlgebraB.crystal C)
        (LusztigAlgebraB.kashiwaraE C i) ∧
      InducesOnBase (LusztigAlgebraB.crystalLattice C) (LusztigAlgebraB.crystal C)
        (LusztigAlgebraB.kashiwaraF C i) := by
  have h := CrystalInfinitySanity.isCrystalBasis_crystalLattice C
  refine ⟨⟨h.stable_e i, ?_⟩, ⟨h.stable_f i, ?_⟩⟩
  · rintro x ⟨_, hy⟩ rfl hx
    exact (h.e_basis i x hx).symm
  · rintro x ⟨_, hy⟩ rfl hx
    exact Or.inr (h.f_basis i x hx)

/-- The crystal base `(L(∞), B(∞))` of the negative part satisfies the weight condition for the
weight spaces `f_ν`. -/
theorem isWeightCompatible_crystal :
    IsWeightCompatible (LusztigAlgebraB.crystalLattice C) (LusztigAlgebraB.crystal C)
      (LusztigAlgebraB.weightSpace C) :=
  have h := CrystalInfinitySanity.isCrystalBasis_crystalLattice C
  ⟨iSupIndep_inf_restrictScalars (LusztigAlgebraB.iSupIndep_weightSpace C), h.weight_sum.symm,
    h.basis_mem⟩

/-- The `A₀`-line of `1 + θ_i` in the negative part does not satisfy the weight condition: its parts
in the weight spaces `f_ν` are zero. -/
theorem not_isWeightCompatible (i : I)
    (B : Set (↥(Submodule.span regularAtZero {1 + LusztigAlgebraB.theta C i}) ⧸
      Submodule.comap (Submodule.span regularAtZero {1 + LusztigAlgebraB.theta C i}).subtype
        ((RatFunc.X : RatFunc ℚ) •
          Submodule.span regularAtZero {1 + LusztigAlgebraB.theta C i}))) :
    ¬ IsWeightCompatible (Submodule.span regularAtZero {1 + LusztigAlgebraB.theta C i}) B
      (LusztigAlgebraB.weightSpace C) := by
  intro h
  have hind := LusztigAlgebraB.iSupIndep_weightSpace C
  have hi : Finsupp.single i 1 ≠ (0 : I →₀ ℕ) := by simp
  have hθ := LusztigAlgebraB.theta_mem_weightSpace C i
  have h1 := LusztigAlgebraB.one_mem_weightSpace C
  have hbot : ⨆ ν, Submodule.span regularAtZero {1 + LusztigAlgebraB.theta C i} ⊓
      (LusztigAlgebraB.weightSpace C ν).restrictScalars regularAtZero = ⊥ := by
    refine le_bot_iff.mp (iSup_le fun ν => ?_)
    rintro x ⟨hx, hν⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    replace hν : (a : RatFunc ℚ) • (1 + LusztigAlgebraB.theta C i) ∈
      LusztigAlgebraB.weightSpace C ν := hν
    rw [smul_add] at hν
    have ha : (a : RatFunc ℚ) = 0 := by
      rcases eq_or_ne ν 0 with rfl | hne
      · have h2 := Submodule.disjoint_def.mp (hind.pairwiseDisjoint hi) _
          (Submodule.smul_mem _ (a : RatFunc ℚ) hθ)
          ((Submodule.add_mem_iff_right _ (Submodule.smul_mem _ (a : RatFunc ℚ) h1)).mp hν)
        exact (smul_eq_zero.mp h2).resolve_right (LusztigAlgebraB.theta_ne_zero C i)
      · have h3 : (a : RatFunc ℚ) • (1 : LusztigAlgebraB C) ∈
            ⨆ (μ) (_ : μ ≠ 0), LusztigAlgebraB.weightSpace C μ := by
          rw [← add_sub_cancel_right ((a : RatFunc ℚ) • (1 : LusztigAlgebraB C))
            ((a : RatFunc ℚ) • LusztigAlgebraB.theta C i)]
          have hle (μ : I →₀ ℕ) (hμ : μ ≠ 0) : LusztigAlgebraB.weightSpace C μ ≤
              ⨆ (μ) (_ : μ ≠ 0), LusztigAlgebraB.weightSpace C μ := le_iSup₂_of_le μ hμ le_rfl
          exact sub_mem (hle ν hne hν) (hle _ hi (Submodule.smul_mem _ _ hθ))
        have h2 := Submodule.disjoint_def.mp (hind 0) _ (Submodule.smul_mem _ (a : RatFunc ℚ) h1) h3
        exact (smul_eq_zero.mp h2).resolve_right one_ne_zero
    rw [Submodule.mem_bot]
    exact (congrArg (· • (1 + LusztigAlgebraB.theta C i)) ha).trans (zero_smul _ _)
  have h0 : 1 + LusztigAlgebraB.theta C i = 0 := by
    have h2 := Submodule.mem_span_singleton_self (R := regularAtZero)
      (1 + LusztigAlgebraB.theta C i)
    rwa [← h.iSup_eq, hbot, Submodule.mem_bot] at h2
  refine one_ne_zero (α := LusztigAlgebraB C) (Submodule.disjoint_def.mp
    (hind.pairwiseDisjoint hi.symm) _ h1 ?_)
  rw [eq_neg_of_add_eq_zero_left h0]
  exact neg_mem hθ

/-- Multiplication by `2` preserves `L(∞)` but does not map `B(∞)` into `B(∞) ∪ {0}`, and
multiplication by `q⁻¹` does not preserve `L(∞)`. -/
theorem not_inducesOnBase :
    ((∀ x ∈ LusztigAlgebraB.crystalLattice C, (2 : RatFunc ℚ) • x ∈
        LusztigAlgebraB.crystalLattice C) ∧
      ¬ InducesOnBase (LusztigAlgebraB.crystalLattice C) (LusztigAlgebraB.crystal C)
        ((2 : RatFunc ℚ) • LinearMap.id)) ∧
      ¬ InducesOnBase (LusztigAlgebraB.crystalLattice C) (LusztigAlgebraB.crystal C)
        ((RatFunc.X : RatFunc ℚ)⁻¹ • LinearMap.id) := by
  have h2 : ∀ x ∈ LusztigAlgebraB.crystalLattice C, (2 : RatFunc ℚ) • x ∈
      LusztigAlgebraB.crystalLattice C := fun x hx => by
    rw [two_smul]
    exact add_mem hx hx
  refine ⟨⟨h2, fun h => ?_⟩, fun h => ?_⟩
  · have h1 := h.maps_base ⟨1, CrystalInfinitySanity.one_mem C⟩
      ⟨(2 : RatFunc ℚ) • 1, h2 _ (CrystalInfinitySanity.one_mem C)⟩ rfl
      (CrystalInfinitySanity.mk_one_mem_crystal C)
    rcases h1 with h1 | h1
    · have h4 : (⟨(2 : RatFunc ℚ) • 1, h2 _ (CrystalInfinitySanity.one_mem C)⟩ :
          LusztigAlgebraB.crystalLattice C) = ⟨1, CrystalInfinitySanity.one_mem C⟩ +
            ⟨1, CrystalInfinitySanity.one_mem C⟩ := Subtype.ext (two_smul _ _)
      rw [h4, Submodule.Quotient.mk_add, ← two_smul ℚ] at h1
      have h5 := (smul_eq_zero.mp h1).resolve_left two_ne_zero
      exact CrystalInfinitySanity.zero_not_mem_crystal C
        (h5 ▸ CrystalInfinitySanity.mk_one_mem_crystal C)
    · exact CrystalInfinitySanity.mk_two_smul_one_not_mem_crystal C _ rfl h1
  · exact CrystalInfinitySanity.inv_X_smul_one_not_mem C
      (h.mapsTo 1 (CrystalInfinitySanity.one_mem C))

end Negative

section General

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] (L : Submodule regularAtZero V)
variable (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))

/-- The identity and multiplication by `q` satisfy the condition for every pair `(L, B)`. -/
theorem inducesOnBase_id_and_X :
    InducesOnBase L B LinearMap.id ∧
      InducesOnBase L B ((RatFunc.X : RatFunc ℚ) • LinearMap.id) := by
  refine ⟨⟨fun x hx => hx, fun x y hy hx => Or.inr ?_⟩,
    ⟨fun x hx => L.smul_mem ⟨RatFunc.X, X_mem_regularAtZero⟩ hx, fun x y hy _ => Or.inl ?_⟩⟩
  · obtain rfl : y = x := Subtype.ext hy
    exact hx
  · refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    change (y : V) ∈ (RatFunc.X : RatFunc ℚ) • L
    rw [hy]
    exact Submodule.smul_mem_pointwise_smul _ _ _ x.2

variable {L B}

/-- Composites of operators that satisfy the condition satisfy it. -/
theorem InducesOnBase.comp {S T : Module.End (RatFunc ℚ) V} (hS : InducesOnBase L B S)
    (hT : InducesOnBase L B T) : InducesOnBase L B (S ∘ₗ T) := by
  refine ⟨fun x hx => hS.mapsTo _ (hT.mapsTo x hx), fun x y hy hx => ?_⟩
  rcases hT.maps_base x ⟨T x, hT.mapsTo x x.2⟩ rfl hx with h | h
  · refine Or.inl ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
    change (y : V) ∈ (RatFunc.X : RatFunc ℚ) • L
    rw [hy]
    have h1 : (⟨T x, hT.mapsTo x x.2⟩ : L) ∈
        Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L) :=
      (Submodule.Quotient.mk_eq_zero _).mp h
    exact apply_mem_X_smul S hS.mapsTo h1
  · exact hS.maps_base _ y hy h

/-- In a pair with the weight condition every class `b ≠ 0` in `B` has exactly one weight, so that
`B` is the disjoint union of its parts. -/
theorem existsUnique_weight {ω : Type*} {W : ω → Submodule (RatFunc ℚ) V}
    (h : IsWeightCompatible L B W)
    {b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)} (hb : b ∈ B) (h0 : b ≠ 0) :
    ∃! ν, ∃ x : L, (x : V) ∈ W ν ∧ Submodule.Quotient.mk x = b := by
  obtain ⟨ν, x, hx, rfl⟩ := h.base b hb
  refine ⟨ν, ⟨x, hx, rfl⟩, ?_⟩
  rintro μ ⟨y, hy, hxy⟩
  by_contra hne
  refine h0 ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
  have hsub : y - x ∈ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L) :=
    (Submodule.Quotient.eq _).mp hxy
  obtain ⟨z, hz, hxz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hsub
  rw [← h.iSup_eq, iSup_split_single _ ν] at hz
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
  let q : regularAtZero := ⟨RatFunc.X, X_mem_regularAtZero⟩
  have hx0 : (x : V) + q • z₁ = 0 := by
    refine Submodule.disjoint_def.mp (h.indep ν) _
      (add_mem ⟨x.2, hx⟩ (Submodule.smul_mem _ q hz₁)) ?_
    have he : (x : V) + q • z₁ = y - q • z₂ := by
      have h1 : (RatFunc.X : RatFunc ℚ) • (z₁ + z₂) = (y : V) - x := hxz
      have h2 : q • z₁ + q • z₂ = (y : V) - x := by rw [← smul_add]; exact h1
      rw [← sub_eq_zero] at h2 ⊢
      rw [← h2]
      abel
    rw [he]
    exact sub_mem (le_iSup₂ (f := fun κ (_ : κ ≠ ν) =>
      L ⊓ (W κ).restrictScalars regularAtZero) μ hne ⟨y.2, hy⟩) (Submodule.smul_mem _ q hz₂)
  change (x : V) ∈ (RatFunc.X : RatFunc ℚ) • L
  rw [eq_neg_of_add_eq_zero_left hx0]
  exact neg_mem (Submodule.smul_mem_pointwise_smul _ _ _ hz₁.1)

end General

end Published3.CrystalBase.ConditionsSanity
