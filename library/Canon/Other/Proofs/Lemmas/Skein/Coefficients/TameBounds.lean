import Canon.Other.Proofs.Lemmas.Algebra.CyclicSum
import Canon.Other.Proofs.Lemmas.CharacterVariety.PointCount
import Canon.Other.Proofs.Lemmas.Skein.BaseChange
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.Assembly
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.CrossingRelation
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HomotopyInvariance
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.LaurentPoints
import Canon.Other.Proofs.Lemmas.Skein.MinusOneEquiv
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Dimensions of a skein module that is a sum of cyclic modules

When the skein module of a closed connected oriented three-manifold over `ℚ[A, A⁻¹]` is a sum of
cyclic modules, its free summands count the dimension over `ℚ(A)`, and together with the torsion
summands at `A + 1`, which count the kernel of `A + 1`, they count the dimension of the character
ring.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial TensorProduct DirectSum

namespace Canon.Skein

open CharacterVariety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

variable {ι : Type*} {J : ι → Ideal ℚ[T;T⁻¹]}

/-- The skein module over a field with parameter `u` has one dimension for each summand whose
ideal vanishes at `A = u`. -/
lemma toENat_rank_skeinModule_eq (e : SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T
      1).unit ≃ₗ[ℚ[T;T⁻¹]]
      ⨁ i, ℚ[T;T⁻¹] ⧸ J i) (K : Type*) [Field K] [Algebra ℚ K] (u : Kˣ) :
    Cardinal.toENat (Module.rank K (SkeinModule o K u)) =
      Cardinal.toENat (Cardinal.mk
        {i // J i ≤ RingHom.ker (LaurentPolynomial.eval₂ (algebraMap ℚ K) u)}) := by
  let _ : Algebra ℚ[T;T⁻¹] K := (LaurentPolynomial.eval₂ (algebraMap ℚ K) u).toAlgebra
  obtain ⟨b, -⟩ := SkeinModule.exists_baseChange_equiv o (R' := K) (A :=
        (LaurentPolynomial.isUnit_T (R := ℚ) 1).unit) (A' := u)
    (show LaurentPolynomial.eval₂ (algebraMap ℚ K) u _ = _ by simp)
  rw [← CyclicSum.toENat_rank_congr b]
  exact CyclicSum.toENat_rank_tensor K e

/-- The dimension over `ℚ(A)` counts the free summands. -/
lemma toENat_rank_ratFunc_eq (e : SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
      ≃ₗ[ℚ[T;T⁻¹]]
      ⨁ i, ℚ[T;T⁻¹] ⧸ J i) :
    Cardinal.toENat (Module.rank (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) =
      Cardinal.toENat (Cardinal.mk {i // J i = ⊥}) := by
  rw [toENat_rank_skeinModule_eq e, ker_laurentEval_ratFunc]
  exact Cardinal.toENat_congr (Equiv.subtypeEquivRight fun i => le_bot_iff)

/-- A summand of torsion at the `n`-th cyclotomic polynomial gives a copy of the quotient by it,
so without such a copy the skein module at a primitive root of unity of order `n` has the
dimension of the skein module over `ℚ(A)`. -/
lemma toENat_rank_primitiveRoot_eq (e : SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T
      1).unit ≃ₗ[ℚ[T;T⁻¹]]
      ⨁ i, ℚ[T;T⁻¹] ⧸ J i) {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n) {u : Kˣ}
    (hu : IsPrimitiveRoot (u : K) n)
    (hinj : ∀ f : ℚ[T;T⁻¹] ⧸ cyclotomicIdeal n →ₗ[ℚ[T;T⁻¹]] SkeinModule o ℚ[T;T⁻¹]
          (LaurentPolynomial.isUnit_T 1).unit,
      ¬ Function.Injective f) :
    Cardinal.toENat (Module.rank K (SkeinModule o K u)) =
      Cardinal.toENat (Module.rank (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) := by
  have := isPrincipalIdealRing_laurentPolynomial
  rw [toENat_rank_ratFunc_eq e, toENat_rank_skeinModule_eq e K u,
    ker_laurentEval_primitiveRoot hn hu, CyclicSum.toENat_mk_le_eq_add]
  have : IsEmpty {i // J i ≠ ⊥ ∧ J i ≤ cyclotomicIdeal n} :=
    CyclicSum.isEmpty_torsion_index _ e hinj
  simp

/-- A submodule over `ℚ[A, A⁻¹]` has the same dimension over `ℚ` whether its scalars are
restricted or inherited. -/
lemma toENat_rank_restrictScalars {S : Type*} [AddCommGroup S] [Module ℚ[T;T⁻¹] S] [Module ℚ S]
    [IsScalarTower ℚ ℚ[T;T⁻¹] S] (P : Submodule ℚ[T;T⁻¹] S) :
    Cardinal.toENat (Module.rank ℚ (RestrictScalars ℚ ℚ[T;T⁻¹] P)) =
      Cardinal.toENat (Module.rank ℚ P) :=
  CyclicSum.toENat_rank_congr
    { RestrictScalars.addEquiv ℚ ℚ[T;T⁻¹] P with
      map_smul' := fun c x => algebraMap_smul ℚ[T;T⁻¹] c (RestrictScalars.addEquiv ℚ ℚ[T;T⁻¹] P x) }

/-- The kernel of `A + 1` counts the torsion summands at `A + 1`. -/
lemma toENat_rank_torsionBy_T_add_one (e : SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T
      1).unit ≃ₗ[ℚ[T;T⁻¹]]
      ⨁ i, ℚ[T;T⁻¹] ⧸ J i) :
    Cardinal.toENat (Module.rank ℚ (RestrictScalars ℚ ℚ[T;T⁻¹]
        (Submodule.torsionBy ℚ[T;T⁻¹] (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)
          (LaurentPolynomial.T 1 + 1)))) =
      Cardinal.toENat (Cardinal.mk
        {i // J i ≠ ⊥ ∧ J i ≤ Ideal.span {(LaurentPolynomial.T 1 + 1 : ℚ[T;T⁻¹])}}) := by
  have := isPrincipalIdealRing_laurentPolynomial
  rw [← CyclicSum.toENat_rank_torsionBy ℚ prime_T_add_one rank_quotient_T_add_one e]
  exact toENat_rank_restrictScalars _

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The dimension of the character ring is that of the skein module over `ℚ(A)` plus that of the
kernel of `A + 1`. -/
theorem toENat_rank_characterRing_eq_add (hE : Module.finrank ℝ E = 3) (x₀ : M)
    (e : SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit ≃ₗ[ℚ[T;T⁻¹]] ⨁ i, ℚ[T;T⁻¹]
          ⧸ J i) :
    Cardinal.toENat (Module.rank ℂ (characterRing (FundamentalGroup M x₀))) =
      Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) +
        Cardinal.toENat (Module.rank ℚ (RestrictScalars ℚ ℚ[T;T⁻¹]
          (Submodule.torsionBy ℚ[T;T⁻¹] (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)
            (LaurentPolynomial.T 1 + 1)))) := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners I
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨μ, -, -, -, -, ψ, -⟩ := exists_characterRingEquiv_atMinusOne hE o x₀
    (mk_eq_of_loopRepresents_of_free (mk_eq_of_curve_eq o ℂ hE) (by simp) hE)
    (exists_crossing_relation hE o ℂ)
  obtain ⟨d, -⟩ := SkeinModuleAtMinusOne.exists_linearEquiv_skeinModule (o := o)
  rw [← CyclicSum.toENat_rank_congr (d.symm.trans ψ), toENat_rank_skeinModule_eq e ℂ (-1),
    ker_laurentEval_neg_one, CyclicSum.toENat_mk_le_eq_add, toENat_rank_ratFunc_eq e,
    toENat_rank_torsionBy_T_add_one e]

/-- For a sum of cyclic modules the dimension over `ℚ(A)` is at most that of the character
ring. -/
theorem toENat_rank_ratFunc_le (hE : Module.finrank ℝ E = 3) (x₀ : M)
    (h : IsDirectSumOfCyclic ℚ[T;T⁻¹] (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T
          1).unit)) :
    Cardinal.toENat (Module.rank (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ≤
      Cardinal.toENat (Module.rank ℂ (characterRing (FundamentalGroup M x₀))) := by
  obtain ⟨ι, J, ⟨e⟩⟩ := h
  exact le_self_add.trans_eq (toENat_rank_characterRing_eq_add hE x₀ e).symm

/-- When the dimension over `ℚ(A)` is finite and bounds the number of characters, the kernel of
`A + 1` is at most the nilradical. -/
theorem toENat_rank_torsionBy_le (hE : Module.finrank ℝ E = 3) (x₀ : M)
    (h : IsDirectSumOfCyclic ℚ[T;T⁻¹] (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))
    (hX : Cardinal.toENat (Cardinal.mk (characterVariety (FundamentalGroup M x₀))) ≤
      Cardinal.toENat (Module.rank (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))))
    (hfin : Cardinal.toENat (Module.rank (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ≠ ⊤) :
    Cardinal.toENat (Module.rank ℚ (RestrictScalars ℚ ℚ[T;T⁻¹]
        (Submodule.torsionBy ℚ[T;T⁻¹] (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)
          (LaurentPolynomial.T 1 + 1)))) ≤
      Cardinal.toENat (Module.rank ℂ (nilradical (characterRing (FundamentalGroup M x₀)))) := by
  obtain ⟨ι, J, ⟨e⟩⟩ := h
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners I
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := fundamentalGroup_fg (x₀ := x₀) (M := M) I
  refine (ENat.add_le_add_iff_left hfin).1 ?_
  rw [← toENat_rank_characterRing_eq_add hE x₀ e, toENat_rank_characterRing]
  gcongr

/-- If the kernel of `A + 1` is zero then nothing is killed by a power of `A + 1`. -/
lemma plusOneTorsion_eq_bot {S : Type*} [AddCommGroup S] [Module ℚ[T;T⁻¹] S]
    (h : Submodule.torsionBy ℚ[T;T⁻¹] S (LaurentPolynomial.T 1 + 1) = ⊥) :
    plusOneTorsion S = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hx
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    refine ((Submodule.eq_bot_iff _).1 h) x ((Submodule.mem_torsionBy_iff _ _).2 (ih _ ?_))
    simpa [Submonoid.smul_def, smul_smul, pow_succ] using hn

/-- A vanishing dimension over `ℚ` of the kernel of `A + 1` makes the module free of
`(A + 1)`-torsion. -/
lemma plusOneTorsion_eq_bot_of_rank {S : Type*} [AddCommGroup S] [Module ℚ[T;T⁻¹] S] [Module ℚ S]
    [IsScalarTower ℚ ℚ[T;T⁻¹] S]
    (h : Cardinal.toENat (Module.rank ℚ (RestrictScalars ℚ ℚ[T;T⁻¹]
      (Submodule.torsionBy ℚ[T;T⁻¹] S (LaurentPolynomial.T 1 + 1)))) = 0) :
    plusOneTorsion S = ⊥ := by
  rw [toENat_rank_restrictScalars, Cardinal.toENat_eq_zero, rank_zero_iff] at h
  exact plusOneTorsion_eq_bot Submodule.eq_bot_of_subsingleton

/-- When the module has no copy of the quotient by `A + 1`, the dimension over `ℚ(A)` is that of
the character ring and there is no `(A + 1)`-torsion: the case `N = 1` of tameness. -/
theorem toENat_rank_ratFunc_eq_of_forall_not_injective (hE : Module.finrank ℝ E = 3) (x₀ : M)
    (h : IsDirectSumOfCyclic ℚ[T;T⁻¹] (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))
    (hinj : ∀ f : ℚ[T;T⁻¹] ⧸ cyclotomicIdeal 2 →ₗ[ℚ[T;T⁻¹]] SkeinModule o ℚ[T;T⁻¹]
          (LaurentPolynomial.isUnit_T 1).unit,
      ¬ Function.Injective f) :
    Cardinal.toENat (Module.rank (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) =
      Cardinal.toENat (Module.rank ℂ (characterRing (FundamentalGroup M x₀))) ∧
    plusOneTorsion (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) = ⊥ := by
  obtain ⟨ι, J, ⟨e⟩⟩ := h
  have := isPrincipalIdealRing_laurentPolynomial
  have h2 : cyclotomicIdeal 2 = Ideal.span {(LaurentPolynomial.T 1 + 1 : ℚ[T;T⁻¹])} := by
    simp [cyclotomicIdeal]
  rw [h2] at hinj
  have h0 := toENat_rank_torsionBy_T_add_one e
  have := CyclicSum.isEmpty_torsion_index _ e hinj
  rw [Cardinal.mk_eq_zero, map_zero] at h0
  refine ⟨?_, plusOneTorsion_eq_bot_of_rank h0⟩
  rw [toENat_rank_characterRing_eq_add hE x₀ e, h0, add_zero]

end Canon.Skein
