/-
Tests for the braid group representation on the tensor powers of a Verma module.
-/
import Canon.QuantumGroup.VermaBraidRepresentation
import Canon.QuantumGroup.VermaRMatrix.Sanity
import Canon.LinearAlgebra.TensorPowerSite.Sanity
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.QuantumGroup.VermaBraidingTwoStrands
import Canon.Lemmas.QuantumGroup.VermaTypeAOneYangBaxter
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Position
import Canon.RepresentationTheory.QuantumGroup.RMatrix.Widening.CheckVermaBraidRelators
import Canon.Topology.Knot.Braid.SigmaRelations

/-!
# Tests for the braid group representation on the tensor powers of a Verma module

* In general: the representation is unique; it exists if and only if the operators of the
  generators satisfy the relations of Artin's presentation; it exists on two strands, for every
  Cartan datum and every highest weight, and over the field `ℚ(s)`; for `m ≤ 1` the condition is
  empty.
* Under the Yang–Baxter equation for the braiding the representation exists on every number
  of strands.
* The comparison with `QuantumGroup.braidGroupRepresentation`, the braid group representation
  that an automorphism `c` of `W ⊗ W` defines on the tensor powers of any vector space `W`: for
  `c` the braiding of the Verma module, the operators of its generators are the ones asked for
  here.
* In type `A₁` on two strands: the values of the generator on `F η ⊗ η`, `η ⊗ F η` and `η ⊗ η`;
  the trivial homomorphism is not the representation; over `ℚ` with `s = 2` and the highest
  weight `1`, the representation exists and its generator multiplies `η ⊗ η` by `1/2`.
* In type `A₁` on three strands: the first generator acts on the first two factors and the
  second generator on the last two.
* In type `A₁` the braiding satisfies the Yang–Baxter equation, for every highest weight and
  every `q = s²` that is not a root of unity, so that the representation exists on every number
  of strands; on three strands the braid `σ_1 σ_2` carries `F η` from the third factor to the
  first.
-/

namespace QuantumGroup

namespace VermaBraidRepresentationSanity

open scoped TensorProduct

open VermaModuleB VermaRMatrixSanity PiTensorProduct TensorPower.AdjacentOperatorSanity

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]

section General

variable (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {w : List I}
  (hw : C.IsLongestWord w) (x : I → ℤ) (m : ℕ)

/-- At most one homomorphism is the braid group representation: the Artin generators generate
the braid group. -/
theorem isBraidGroupRepresentation_unique
    {τ τ' : Braid.BraidGroup m →* (Module.End k (⨂[k]^m
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))))ˣ}
    (h : IsBraidGroupRepresentation s hq hw x m τ)
    (h' : IsBraidGroupRepresentation s hq hw x m τ') : τ = τ' :=
  Braid.BraidGroup.hom_ext fun i => Units.ext ((h i).trans (h' i).symm)

/-- The braid group representation exists if and only if the operators `A i`, which are the
braiding `B` on the tensor factors `i` and `i + 1`, satisfy the relations of Artin's
presentation: `A i` and `A j` commute for `i + 2 ≤ j`, and `A i A j A i = A j A i A j` for
`j = i + 1`. -/
theorem exists_isBraidGroupRepresentation_iff
    (A : Fin (m - 1) → Module.End k (⨂[k]^m
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))))
    (hA : ∀ i, A i = TensorPower.adjacentOperator k _ m i (braiding s hq hw x)) :
    (∃ τ, IsBraidGroupRepresentation s hq hw x m τ) ↔
      (∀ i j : Fin (m - 1), i.val + 2 ≤ j.val → A i * A j = A j * A i) ∧
        ∀ i j : Fin (m - 1), i.val + 1 = j.val → A i * A j * A i = A j * A i * A j := by
  constructor
  · rintro ⟨τ, hτ⟩
    have hτ' : ∀ i, A i = (τ (Braid.BraidGroup.σ i)).val := fun i => (hA i).trans (hτ i).symm
    refine ⟨fun i j h => ?_, fun i j h => ?_⟩
    · rw [hτ', hτ', ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
        Braid.BraidGroup.σ_comm h]
    · rw [hτ', hτ', ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
        ← map_mul, ← map_mul, ← map_mul, ← map_mul, Braid.BraidGroup.σ_braid h]
  · rintro ⟨hcomm, hbraid⟩
    have hu : ∀ i, IsUnit (A i) := fun i => by
      rw [hA]
      exact TensorPower.isUnit_adjacentOperator m i (isUnit_braiding s hq hw x)
    refine ⟨Braid.BraidGroup.lift (fun i => (hu i).unit)
      (fun i j h => Units.ext (hcomm i j h)) (fun i j h => Units.ext (hbraid i j h)),
      fun i => ?_⟩
    rw [Braid.BraidGroup.lift_σ, IsUnit.unit_spec, hA]

/-- On two strands the braid group representation exists, for every Cartan datum, every longest
word and every highest weight: the braiding is invertible, and the braid group on two strands
has no relation. -/
theorem exists_isBraidGroupRepresentation_two :
    ∃ τ, IsBraidGroupRepresentation s hq hw x 2 τ := by
  refine (exists_isBraidGroupRepresentation_iff s hq hw x 2 _ fun i => rfl).2
    ⟨fun i j h => absurd j.isLt (by omega), fun i j h => absurd j.isLt (by omega)⟩

/-- For `m ≤ 1` there is no generator, and every homomorphism qualifies. -/
theorem isBraidGroupRepresentation_of_le_one (hm : m ≤ 1)
    (τ : Braid.BraidGroup m →* (Module.End k (⨂[k]^m
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))))ˣ) :
    IsBraidGroupRepresentation s hq hw x m τ :=
  fun i => absurd i.isLt (by omega)

end General

section RatFunc

variable {w : List I} (hw : C.IsLongestWord w) (x : I → ℤ)

/-- Over the field `ℚ(s)` of rational functions, with `s` the indeterminate, the source's
`v^(1/D)` for the determinant `D = C.index` of the Cartan matrix: the parameter `q = s ^ D` is not
a root of unity, and the braid group representation on two strands exists. -/
theorem exists_isBraidGroupRepresentation_ratFunc :
    ∃ (hq : ∀ n : ℕ, n ≠ 0 →
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.index) ^ n ≠ 1) (τ : _),
      IsBraidGroupRepresentation (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) hq hw x
        2 τ := by
  obtain ⟨hq, -⟩ := braiding_ratFunc_vermaVac_tmul_vermaVac hw x
  exact ⟨hq, exists_isBraidGroupRepresentation_two _ hq hw x⟩

end RatFunc

section Link

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- The braid group representation `QuantumGroup.braidGroupRepresentation c m hc` that a linear
automorphism `c` of `W ⊗ W` defines on the tensor powers of a vector space `W` sends the Artin
generator `σ_i` to `c` on the tensor factors `i` and `i + 1`, in the sense of
`TensorPower.adjacentOperator`. -/
theorem braidGroupRepresentation_sigma_eq_adjacentOperator (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W)
    (m : ℕ) (hc : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, braidWordHom c m r = 1)
    (i : Fin (m - 1)) :
    (braidGroupRepresentation c m hc (BraidGroup.sigma i)).toLinearMap =
      TensorPower.adjacentOperator F W m i c.toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe]
  rw [adjacentOperator_tprod m i (TuraevBraid.lo i) (TuraevBraid.hi i) rfl rfl _ f
    (TuraevBraid.insertPair m i f) (TuraevBraid.insertPair_tmul m i f), LinearEquiv.coe_coe]
  exact TuraevBraid.braidGeneratorAction_tprod c m i f

variable (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {w : List I}
  (hw : C.IsLongestWord w) (x : I → ℤ) (m : ℕ)

/-- The two declarations of the braid group representation agree.  Let `c` be a linear
automorphism of `M(λ) ⊗ M(λ)` that is the braiding, with which `braidGroupRepresentation c m hc`
is defined.  A homomorphism `τ` is the braid group representation of the Verma module if and
only if on every Artin generator it is the operator of `braidGroupRepresentation c m hc` on
that generator. -/
theorem isBraidGroupRepresentation_iff_braidGroupRepresentation
    (c : VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ≃ₗ[k]
      VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))
    (hcB : c.toLinearMap = braiding s hq hw x)
    (hc : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, braidWordHom c m r = 1)
    (τ : Braid.BraidGroup m →* (Module.End k (⨂[k]^m
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))))ˣ) :
    IsBraidGroupRepresentation s hq hw x m τ ↔
      ∀ i : Fin (m - 1), (τ (Braid.BraidGroup.σ i)).val =
        (braidGroupRepresentation c m hc (BraidGroup.sigma i)).toLinearMap := by
  refine forall_congr' fun i => ?_
  rw [braidGroupRepresentation_sigma_eq_adjacentOperator, hcB]

/-- The operator `B₁₂` on `M(λ) ⊗ (M(λ) ⊗ M(λ))`: the braiding on the first two tensor factors,
which is `B ⊗ id` carried along the associator. -/
noncomputable def braidingOneTwo :
    Module.End k (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))) :=
  (TensorProduct.assoc k _ _ _).conj ((braiding s hq hw x).rTensor _)

/-- The operator `B₂₃ = id ⊗ B` on `M(λ) ⊗ (M(λ) ⊗ M(λ))`: the braiding on the last two tensor
factors. -/
noncomputable def braidingTwoThree :
    Module.End k (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
      (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        VermaModuleB (s ^ C.index) (RootDatum.rootLattice C) (C.weight x))) :=
  (braiding s hq hw x).lTensor _

/-- The braid group representation exists on every number of strands as soon as the braiding
satisfies the Yang–Baxter equation `B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃` on `M(λ) ⊗ (M(λ) ⊗ M(λ))`, for the
operators `B₁₂` and `B₂₃` of `braidingOneTwo` and `braidingTwoThree`. -/
theorem exists_isBraidGroupRepresentation_of_yangBaxter
    (hB : braidingOneTwo s hq hw x * braidingTwoThree s hq hw x * braidingOneTwo s hq hw x =
      braidingTwoThree s hq hw x * braidingOneTwo s hq hw x * braidingTwoThree s hq hw x) :
    ∃ τ, IsBraidGroupRepresentation s hq hw x m τ := by
  have hcB : (LinearMap.GeneralLinearGroup.toLinearEquiv
      (isUnit_braiding s hq hw x).unit).toLinearMap = braiding s hq hw x :=
    LinearMap.ext fun _ => rfl
  have hc := RMatrixSanity.braidWordHom_braidRelationsSet_of_yangBaxter _
    (RMatrixSanity.pairCongr_yangBaxter_of_assoc
      (LinearMap.GeneralLinearGroup.toLinearEquiv (isUnit_braiding s hq hw x).unit)
      (by rw [hcB]; exact hB)) m
  have hA : ∀ i : Fin (m - 1), TensorPower.adjacentOperator k _ m i (braiding s hq hw x) =
      (braidGroupRepresentation _ m hc (BraidGroup.sigma i)).toLinearMap := fun i => by
    rw [braidGroupRepresentation_sigma_eq_adjacentOperator, hcB]
  have hmul : ∀ f g : (⨂[k]^m (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C)
      (C.weight x))) ≃ₗ[k] ⨂[k]^m (VermaModuleB (s ^ C.index) (RootDatum.rootLattice C)
      (C.weight x)), f.toLinearMap * g.toLinearMap = (f * g).toLinearMap := fun f g => rfl
  refine (exists_isBraidGroupRepresentation_iff s hq hw x m _ fun i => rfl).2
    ⟨fun i j h => ?_, fun i j h => ?_⟩
  · rw [hA, hA, hmul, hmul, ← map_mul, ← map_mul,
      (BraidGroup.sigma_commute_of_lt i j (by omega)).eq]
  · rw [hA, hA, hmul, hmul, hmul, hmul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      BraidGroup.sigma_braid_of_succ i j h]

end Link

/-! ### Type `A₁` -/

section TypeAOne

open CartanDatum

variable (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) (x : Fin 1 → ℤ)

/-- Type `A₁`, two strands, `q = s²`: the generator of the braid group acts on `F η ⊗ η` by the
braiding. -/
theorem isBraidGroupRepresentation_typeAOne_sigma_apply_fVac_vac
    (τ : Braid.BraidGroup 2 →* (Module.End k (⨂[k]^2 (VermaModuleB (s ^ (typeA 1).index)
      (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))))ˣ)
    (h : IsBraidGroupRepresentation s hq isLongestWord_typeA_one x 2 τ) :
    (τ (Braid.BraidGroup.σ ⟨0, Nat.zero_lt_one⟩)).val
        (tprod k ![fVacOneS s x, vacOneS s x]) =
      ((s ^ (-(x 0 * (x 0 - 2))) : kˣ) : k) •
        (tprod k ![vacOneS s x, fVacOneS s x] -
          (((s ^ (2 * x 0) : kˣ) : k) - ((s ^ (-(2 * x 0)) : kˣ) : k)) •
            tprod k ![fVacOneS s x, vacOneS s x]) := by
  have hup : ∀ a b c d : VermaModuleB (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      ((typeA 1).weight x), Function.update (Function.update ![a, b] 0 c) 1 d = ![c, d] := by
    intro a b c d
    funext j
    fin_cases j <;> rfl
  rw [h ⟨0, Nat.zero_lt_one⟩, adjacentOperator_tprod 2 ⟨0, Nat.zero_lt_one⟩ 0 1 rfl rfl _ _
    (putPair 0 1 (by decide) _) (putPair_tmul 0 1 (by decide) _)]
  change putPair 0 1 _ _ (braiding s hq isLongestWord_typeA_one x
    (fVacOneS s x ⊗ₜ[k] vacOneS s x)) = _
  rw [braiding_typeAOne_fVac_tmul_vac, map_smul, map_sub, map_smul, putPair_tmul,
    putPair_tmul, hup, hup]

/-- Type `A₁`, two strands, `q = s²`: the generator of the braid group acts on `η ⊗ F η` by the
braiding. -/
theorem isBraidGroupRepresentation_typeAOne_sigma_apply_vac_fVac
    (τ : Braid.BraidGroup 2 →* (Module.End k (⨂[k]^2 (VermaModuleB (s ^ (typeA 1).index)
      (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))))ˣ)
    (h : IsBraidGroupRepresentation s hq isLongestWord_typeA_one x 2 τ) :
    (τ (Braid.BraidGroup.σ ⟨0, Nat.zero_lt_one⟩)).val
        (tprod k ![vacOneS s x, fVacOneS s x]) =
      ((s ^ (-((x 0 - 2) * x 0)) : kˣ) : k) • tprod k ![fVacOneS s x, vacOneS s x] := by
  have hup : ∀ a b c d : VermaModuleB (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      ((typeA 1).weight x), Function.update (Function.update ![a, b] 0 c) 1 d = ![c, d] := by
    intro a b c d
    funext j
    fin_cases j <;> rfl
  rw [h ⟨0, Nat.zero_lt_one⟩, adjacentOperator_tprod 2 ⟨0, Nat.zero_lt_one⟩ 0 1 rfl rfl _ _
    (putPair 0 1 (by decide) _) (putPair_tmul 0 1 (by decide) _)]
  change putPair 0 1 _ _ (braiding s hq isLongestWord_typeA_one x
    (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)
      ⊗ₜ[k] (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
        vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
          ((typeA 1).weight x)))) = _
  rw [braiding_typeAOne_vermaVac_tmul_F, map_smul, putPair_tmul, hup]
  rfl

/-- Type `A₁`, two strands, `q = s²`: the generator of the braid group multiplies `η ⊗ η` by
`s ^ (-x²)`, for the highest weight `x`. -/
theorem isBraidGroupRepresentation_typeAOne_sigma_apply_vac_vac
    (τ : Braid.BraidGroup 2 →* (Module.End k (⨂[k]^2 (VermaModuleB (s ^ (typeA 1).index)
      (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))))ˣ)
    (h : IsBraidGroupRepresentation s hq isLongestWord_typeA_one x 2 τ) :
    (τ (Braid.BraidGroup.σ ⟨0, Nat.zero_lt_one⟩)).val
        (tprod k ![vacOneS s x, vacOneS s x]) =
      ((s ^ (-(x 0 * x 0)) : kˣ) : k) • tprod k ![vacOneS s x, vacOneS s x] := by
  rw [h ⟨0, Nat.zero_lt_one⟩]
  exact TensorPower.adjacentOperator_tprod_of_apply_eq_smul 2 ⟨0, Nat.zero_lt_one⟩ 0 1 rfl rfl
    _ _ _ (braiding_typeAOne_vermaVac_tmul_vermaVac s hq x)

/-- Type `A₁`, two strands: the trivial homomorphism is not the braid group representation. -/
theorem not_isBraidGroupRepresentation_typeAOne_one :
    ¬ IsBraidGroupRepresentation s hq isLongestWord_typeA_one x 2 1 := by
  intro h
  have h1 := isBraidGroupRepresentation_typeAOne_sigma_apply_vac_fVac s hq x 1 h
  rw [MonoidHom.one_apply, Units.val_one, Module.End.one_apply] at h1
  obtain ⟨φ, hφ⟩ := typeAOne_exists_tmul_coord (s ^ (typeA 1).index) x 0 1
  have c01 := hφ 0 1
  have c10 := hφ 1 0
  simp only [pow_zero, one_smul, pow_one, and_self, if_true] at c01
  simp only [pow_zero, one_smul, pow_one, one_ne_zero, false_and, if_false] at c10
  have h2 := congrArg (fun t => φ (TensorPower.tensorSquareEquiv.symm t)) h1
  simp only [map_smul, TuraevBraid.tensorSquareEquiv_symm_tprod] at h2
  change φ (vacOneS s x ⊗ₜ[k] fVacOneS s x) = _ • φ (fVacOneS s x ⊗ₜ[k] vacOneS s x) at h2
  rw [vacOneS, fVacOneS, c01, c10, smul_zero] at h2
  exact one_ne_zero h2

/-- Type `A₁`, three strands: the first generator acts on the first two tensor factors. -/
theorem isBraidGroupRepresentation_typeAOne_three_sigma_zero_apply
    (τ : Braid.BraidGroup 3 →* (Module.End k (⨂[k]^3 (VermaModuleB (s ^ (typeA 1).index)
      (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))))ˣ)
    (h : IsBraidGroupRepresentation s hq isLongestWord_typeA_one x 3 τ)
    (y : VermaModuleB (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      ((typeA 1).weight x)) :
    (τ (Braid.BraidGroup.σ ⟨0, Nat.zero_lt_two⟩)).val
        (tprod k ![vacOneS s x, fVacOneS s x, y]) =
      ((s ^ (-((x 0 - 2) * x 0)) : kˣ) : k) • tprod k ![fVacOneS s x, vacOneS s x, y] := by
  rw [h ⟨0, Nat.zero_lt_two⟩, adjacentOperator_tprod 3 ⟨0, Nat.zero_lt_two⟩ 0 1 rfl rfl _ _
    (putPair 0 1 (by decide) _) (putPair_tmul 0 1 (by decide) _)]
  change putPair 0 1 _ _ (braiding s hq isLongestWord_typeA_one x
    (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)
      ⊗ₜ[k] (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
        vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
          ((typeA 1).weight x)))) = _
  rw [braiding_typeAOne_vermaVac_tmul_F, map_smul, putPair_tmul]
  congr 2
  funext j
  fin_cases j <;> rfl

/-- Type `A₁`, three strands: the second generator acts on the last two tensor factors. -/
theorem isBraidGroupRepresentation_typeAOne_three_sigma_one_apply
    (τ : Braid.BraidGroup 3 →* (Module.End k (⨂[k]^3 (VermaModuleB (s ^ (typeA 1).index)
      (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))))ˣ)
    (h : IsBraidGroupRepresentation s hq isLongestWord_typeA_one x 3 τ)
    (y : VermaModuleB (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      ((typeA 1).weight x)) :
    (τ (Braid.BraidGroup.σ ⟨1, Nat.one_lt_two⟩)).val
        (tprod k ![y, vacOneS s x, fVacOneS s x]) =
      ((s ^ (-((x 0 - 2) * x 0)) : kˣ) : k) • tprod k ![y, fVacOneS s x, vacOneS s x] := by
  rw [h ⟨1, Nat.one_lt_two⟩, adjacentOperator_tprod 3 ⟨1, Nat.one_lt_two⟩ 1 2 rfl rfl _ _
    (putPair 1 2 (by decide) _) (putPair_tmul 1 2 (by decide) _)]
  change putPair 1 2 _ _ (braiding s hq isLongestWord_typeA_one x
    (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)
      ⊗ₜ[k] (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 •
        vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
          ((typeA 1).weight x)))) = _
  rw [braiding_typeAOne_vermaVac_tmul_F, map_smul, putPair_tmul]
  congr 2
  funext j
  fin_cases j <;> rfl

/-- Type `A₁`, `q = s²` not a root of unity: the braiding of the Verma module of highest weight
`x` satisfies the Yang–Baxter equation `B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃` on `M(λ) ⊗ (M(λ) ⊗ M(λ))`. -/
theorem braidingOneTwo_mul_braidingTwoThree_mul_braidingOneTwo_typeAOne :
    braidingOneTwo s hq isLongestWord_typeA_one x *
        braidingTwoThree s hq isLongestWord_typeA_one x *
        braidingOneTwo s hq isLongestWord_typeA_one x =
      braidingTwoThree s hq isLongestWord_typeA_one x *
        braidingOneTwo s hq isLongestWord_typeA_one x *
        braidingTwoThree s hq isLongestWord_typeA_one x :=
  typeAOne_braiding_yangBaxter s hq x

/-- Type `A₁`: the braid group representation on the tensor powers of the Verma module exists
on every number `m` of strands, for every highest weight `x` and every `q = s²` that is not a
root of unity. -/
theorem exists_isBraidGroupRepresentation_typeAOne (m : ℕ) :
    ∃ τ, IsBraidGroupRepresentation s hq isLongestWord_typeA_one x m τ :=
  exists_isBraidGroupRepresentation_of_yangBaxter s hq isLongestWord_typeA_one x m
    (braidingOneTwo_mul_braidingTwoThree_mul_braidingOneTwo_typeAOne s hq x)

/-- Type `A₁`, three strands: the braid group representation exists, and the braid `σ_1 σ_2`
carries `F η` from the third tensor factor to the first:
`τ (σ_1 σ_2) (η ⊗ η ⊗ F η) = s ^ (-2 (x - 2) x) • (F η ⊗ η ⊗ η)`. -/
theorem exists_isBraidGroupRepresentation_typeAOne_three_apply :
    ∃ τ, IsBraidGroupRepresentation s hq isLongestWord_typeA_one x 3 τ ∧
      (τ (Braid.BraidGroup.σ ⟨0, Nat.zero_lt_two⟩ * Braid.BraidGroup.σ ⟨1, Nat.one_lt_two⟩)).val
          (tprod k ![vacOneS s x, vacOneS s x, fVacOneS s x]) =
        ((s ^ (-(2 * ((x 0 - 2) * x 0))) : kˣ) : k) •
          tprod k ![fVacOneS s x, vacOneS s x, vacOneS s x] := by
  obtain ⟨τ, hτ⟩ := exists_isBraidGroupRepresentation_typeAOne s hq x 3
  refine ⟨τ, hτ, ?_⟩
  rw [map_mul, Units.val_mul, Module.End.mul_apply,
    isBraidGroupRepresentation_typeAOne_three_sigma_one_apply s hq x τ hτ, map_smul,
    isBraidGroupRepresentation_typeAOne_three_sigma_zero_apply s hq x τ hτ, smul_smul,
    ← Units.val_mul, ← zpow_add]
  congr 3
  ring

end TypeAOne

/-- The highest weight vector `η` of the Verma module of highest weight `1` in type `A₁` over
`ℚ`, with `s = 2` and `q = 4`. -/
noncomputable def vacOneRat :
    VermaModuleB (Sl2Weyl.unitTwo ^ (CartanDatum.typeA 1).index)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) ((CartanDatum.typeA 1).weight ![1]) :=
  vermaVac (Sl2Weyl.unitTwo ^ (CartanDatum.typeA 1).index)
    (RootDatum.rootLattice (CartanDatum.typeA 1)) ((CartanDatum.typeA 1).weight ![1])

/-- Type `A₁` over `ℚ`, with `s = 2`, `q = 4` and the highest weight `1`: the braid group
representation on two strands exists, and its generator multiplies `η ⊗ η`, for the highest
weight vector `η` of `vacOneRat`, by `s ^ (-1) = 1/2`. -/
theorem exists_isBraidGroupRepresentation_typeAOne_rat :
    ∃ τ, IsBraidGroupRepresentation Sl2Weyl.unitTwo
        VermaModuleB.typeAOne_unitTwo_zpow_index_pow_ne_one
        CartanDatum.isLongestWord_typeA_one ![1] 2 τ ∧
      (τ (Braid.BraidGroup.σ ⟨0, Nat.zero_lt_one⟩)).val (tprod ℚ ![vacOneRat, vacOneRat]) =
        (2⁻¹ : ℚ) • tprod ℚ ![vacOneRat, vacOneRat] := by
  obtain ⟨τ, hτ⟩ := exists_isBraidGroupRepresentation_two Sl2Weyl.unitTwo
    VermaModuleB.typeAOne_unitTwo_zpow_index_pow_ne_one CartanDatum.isLongestWord_typeA_one ![1]
  refine ⟨τ, hτ, ?_⟩
  refine (isBraidGroupRepresentation_typeAOne_sigma_apply_vac_vac _ _ _ τ hτ).trans ?_
  congr 1
  simp [Sl2Weyl.unitTwo]

end VermaBraidRepresentationSanity

end QuantumGroup
