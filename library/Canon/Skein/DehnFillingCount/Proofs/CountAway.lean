/-
Counting the dimension of a skein module by characters, from finite generation over a localisation
of `ℂ[A, A⁻¹]` in which `A + 1` is not inverted.
-/
import Canon.Bridge.Proofs.CharacterVariety.CharRing
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.TorusKnotFilling
import Canon.CharacterVariety.Character
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Skein.ModuleBaseChange
import Canon.Lemmas.Tame.Laurent
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterScheme
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Assembly
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.LowerBound
import Canon.Skein.CharacterRing.Proofs.Isomorphism
import Mathlib.Algebra.Module.PID
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# From finite generation over a localisation to the character count

Let the skein module of a closed oriented 3-manifold be finitely generated over
`ℂ[A, A⁻¹, 1/d]` with `d(-1) ≠ 0`, and let the universal character ring have dimension at most
the number of characters.  The dimension over `ℚ(A)` is the free rank of the finitely generated
module; the fibre at `A = -1`, which is the character ring, has at least this dimension, and the
fibres at almost all roots of unity of order `2N`, `N` odd, have exactly this dimension and have
a functional for each character.  So the dimension over `ℚ(A)` is the number of characters.

## Main results

* `Module.exists_finrank_baseChange`: the fibres of a finite module over a principal ideal domain.
* `Skein.Filling.finrank_eq_ncard_of_finite_away`: the count for a filling of a knot.
-/

open scoped Manifold ContDiff LaurentPolynomial TensorProduct

noncomputable section

/-- The fibre of a finitely generated module over a principal ideal domain at a point in a field
has at least the dimension of the free part, and exactly this dimension where one non-zero element
killing the torsion does not vanish. -/
theorem Module.exists_finrank_baseChange (R S : Type*) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup S] [Module R S] [Module.Finite R S] :
    ∃ (n : ℕ) (a : R), a ≠ 0 ∧ ∀ (K : Type) [Field K] [Algebra R K],
      n ≤ Module.finrank K (K ⊗[R] S) ∧
        (algebraMap R K a ≠ 0 → Module.finrank K (K ⊗[R] S) = n) := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := Module.equiv_free_prod_directSum R S
  let π : S →ₗ[R] Fin n →₀ R := LinearMap.fst R _ _ ∘ₗ f.toLinearMap
  let σ : (Fin n →₀ R) →ₗ[R] S := f.symm.toLinearMap ∘ₗ LinearMap.inl R _ _
  let a : R := ∏ i, p i ^ e i
  have hπσ : π ∘ₗ σ = LinearMap.id := by ext; simp [π, σ]
  have ha : a • (LinearMap.id : S →ₗ[R] S) = a • (σ ∘ₗ π) := by
    refine LinearMap.ext fun z => f.injective ?_
    obtain ⟨w, rfl⟩ := f.symm.surjective z
    have hw : a • w.2 = 0 := by
      refine DirectSum.ext_component R fun i => ?_
      rw [map_smul, map_zero]
      obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (DirectSum.component R ι _ i w.2)
      rw [← hr, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact Submodule.mem_span_singleton.2 ⟨(∏ j ∈ Finset.univ.erase i, p j ^ e j) * r, by
        rw [smul_eq_mul, mul_right_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]⟩
    refine Prod.ext ?_ ?_
    · simp [π, σ]
    · simpa [π, σ] using hw
  refine ⟨n, a, Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hp i).ne_zero,
    fun K _ _ => ?_⟩
  have hn : Module.finrank K (K ⊗[R] (Fin n →₀ R)) = n := by
    rw [Module.finrank_baseChange, Module.finrank_finsupp_self, Fintype.card_fin]
  have hsurj : Function.Surjective (π.baseChange K) := fun z =>
    ⟨σ.baseChange K z, by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hπσ, LinearMap.baseChange_id]
      rfl⟩
  refine ⟨?_, fun hK => ?_⟩
  · have h := LinearMap.finrank_range_le (π.baseChange K)
    rwa [LinearMap.range_eq_top.2 hsurj, finrank_top, hn] at h
  have hinj : Function.Injective (π.baseChange K) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h := LinearMap.congr_fun (congrArg (LinearMap.baseChange K) ha) z
    rw [LinearMap.baseChange_smul, LinearMap.baseChange_smul, LinearMap.baseChange_id,
      LinearMap.baseChange_comp] at h
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hz, map_zero, smul_zero,
      LinearMap.id_apply, ← algebraMap_smul K a] at h
    exact (smul_eq_zero.1 h).resolve_left hK
  rw [(LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq, hn]

namespace Skein

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The skein module over a field is a fibre of that over a ring with a map to the field which
carries the parameter to the parameter. -/
theorem SkeinModule.nonempty_tensor_equiv (o : Manifold.Orientation (𝓡 3) M) {R : Type*}
    [CommRing R] (A : Rˣ) (K : Type*) [Field K] [Algebra R K] (u : Kˣ)
    (hu : algebraMap R K A = u) :
    Nonempty (K ⊗[R] SkeinModule o R A ≃ₗ[K] SkeinModule o K u) := by
  obtain rfl : Units.map (algebraMap R K : R →* K) A = u := Units.ext hu
  exact ⟨SkeinModule.baseChangeEquiv o R A K⟩

namespace Filling

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The characters are at most the dimension of the skein module at a suitable primitive root of
unity of order `2N`, for each odd `N ≥ 3`. -/
theorem exists_root_ncard_le_finrank (o : Manifold.Orientation (𝓡 3) M) (x : M) {N : ℕ}
    (hN : Odd N) (h3 : 3 ≤ N) :
    ∃ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (2 * N) ∧
      (FiniteDimensional ℂ (SkeinModule o ℂ A) →
        (CharacterVariety.characterSet (FundamentalGroup M x)).ncard ≤
          Module.finrank ℂ (SkeinModule o ℂ A)) := by
  obtain ⟨N', _, _, _, _, _, o', Φ, hΦ⟩ :=
    OtherBridge.exists_euclidean_model finrank_euclideanSpace_fin o
  have : ConnectedSpace N' := Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  have : SecondCountableTopology N' :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N'
  obtain ⟨A, hA, hX⟩ :=
    Canon.Skein.exists_root_characterVariety_subset_shadowSupport (M := N') (o := o'.toOther)
      (x₀ := Φ x) hN h3
  refine ⟨A, hA, fun _ => ?_⟩
  let η : SkeinModule o ℂ A ≃ₗ[ℂ] Canon.SkeinModule o'.toOther ℂ A :=
    (SkeinModule.mapEquiv Φ hΦ).trans (OtherBridge.skeinModuleEquiv o' (by simp) ℂ A).symm
  have := Module.Finite.equiv η
  have h := Canon.Skein.toENat_mk_le_toENat_rank_skeinModule finrank_euclideanSpace_fin hX
  rw [← Module.finrank_eq_rank, Cardinal.toENat_nat] at h
  let e : FundamentalGroup M x ≃* FundamentalGroup N' (Φ x) := MulEquiv.ofBijective _
    (Canon.bijective_fundamentalGroup_map_homeomorph Φ.toHomeomorph x)
  rw [η.finrank_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (CharacterVariety.characterSetCongr e)]
  exact (Cardinal.toNat_le_toNat (Cardinal.toENat_le_natCast.1 h)
    Cardinal.natCast_lt_aleph0).trans_eq (Cardinal.toNat_natCast _)

/-- The skein module over `ℚ(A)` counts the characters when the skein module over
`ℂ[A, A⁻¹, 1/d]`, `d(-1) ≠ 0`, is finitely generated and the character ring is no larger than the
set of characters. -/
theorem finrank_eq_ncard_of_finite_away_of_closed (o : Manifold.Orientation (𝓡 3) M) (x : M)
    (d : ℂ[T;T⁻¹]) (hd : LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ) d ≠ 0)
    (hfin : Module.Finite (Localization.Away d) (SkeinModule o (Localization.Away d)
      (Units.map (algebraMap ℂ[T;T⁻¹] (Localization.Away d)).toMonoidHom
        (LaurentPolynomial.isUnit_T 1).unit)))
    [FiniteDimensional ℂ (CharacterVariety.CharRing ℂ (FundamentalGroup M x))]
    (h : Module.finrank ℂ (CharacterVariety.CharRing ℂ (FundamentalGroup M x)) ≤
      (CharacterVariety.characterSet (FundamentalGroup M x)).ncard) :
    (CharacterVariety.characterSet (FundamentalGroup M x)).Finite ∧
      FiniteDimensional (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      Module.finrank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        (CharacterVariety.characterSet (FundamentalGroup M x)).ncard := by
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have := Canon.fundamentalGroup_fg (x₀ := x) (M := M) (𝓡 3)
  have hfinX : (CharacterVariety.characterSet (FundamentalGroup M x)).Finite := by
    obtain ⟨q, -⟩ :=
      Canon.CharacterVariety.exists_equiv_characterVariety (G := FundamentalGroup M x)
    let e : CharacterVariety.characterSet (FundamentalGroup M x) ≃
        (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) :=
      q.trans ((CharacterVariety.charRingEquiv _).arrowCongr AlgEquiv.refl).symm
    exact Set.finite_coe_iff.1 (e.finite_iff.2 inferInstance)
  -- the localisation is a principal ideal domain
  have hd0 : d ≠ 0 := fun h0 => hd (by rw [h0, map_zero])
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hd0
  have : IsDomain (Localization.Away d) := IsLocalization.isDomain_localization hle
  have := isPrincipalIdealRing_laurentPolynomial ℂ
  have : IsPrincipalIdealRing (Localization.Away d) := ⟨fun I => by
    rw [← IsLocalization.map_under (Submonoid.powers d) (Localization.Away d) I]
    exact Submodule.IsPrincipal.map_ringHom _ (IsPrincipalIdealRing.principal _)⟩
  obtain ⟨n, a, ha, hn⟩ := Module.exists_finrank_baseChange (Localization.Away d)
    (SkeinModule o (Localization.Away d) (Units.map
      (algebraMap ℂ[T;T⁻¹] (Localization.Away d)).toMonoidHom
        (LaurentPolynomial.isUnit_T 1).unit))
  obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj d a
  have hb0 : b ≠ 0 := fun h0 => ha <| by
    rw [h0, map_zero] at hb
    exact (mul_eq_zero.1 hb).resolve_right (pow_ne_zero _
      ((map_ne_zero_iff _ (IsLocalization.injective _ hle)).2 hd0))
  -- the fibre at a value of the parameter in a field
  have key : ∀ (K : Type) [Field K] (φ : ℂ →+* K) (u : Kˣ),
      LaurentPolynomial.eval₂ φ u d ≠ 0 → FiniteDimensional K (SkeinModule o K u) ∧
        n ≤ Module.finrank K (SkeinModule o K u) ∧
        (LaurentPolynomial.eval₂ φ u b ≠ 0 → Module.finrank K (SkeinModule o K u) = n) := by
    intro K _ φ u hu
    let ψ : Localization.Away d →+* K := IsLocalization.Away.lift d (isUnit_iff_ne_zero.2 hu)
    let : Algebra (Localization.Away d) K := ψ.toAlgebra
    have hψ : ∀ z, algebraMap (Localization.Away d) K (algebraMap ℂ[T;T⁻¹] _ z) =
        LaurentPolynomial.eval₂ φ u z := fun z => IsLocalization.Away.lift_eq d _ z
    obtain ⟨e⟩ := SkeinModule.nonempty_tensor_equiv o (Units.map
      (algebraMap ℂ[T;T⁻¹] (Localization.Away d)).toMonoidHom
        (LaurentPolynomial.isUnit_T 1).unit) K u ((hψ _).trans (by simp))
    rw [← e.finrank_eq]
    refine ⟨.equiv e, (hn K).1, fun hbu => (hn K).2 fun h0 => hbu ?_⟩
    rw [← hψ, ← hb, map_mul, h0, zero_mul]
  -- the generic fibre
  have hgen : FiniteDimensional (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      Module.finrank (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) = n := by
    let φ : RatFunc ℚ →+* RatFunc ℂ := RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℂ))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective))
    let : Algebra (RatFunc ℚ) (RatFunc ℂ) := φ.toAlgebra
    have hX : φ RatFunc.X = RatFunc.X := by
      simp only [φ, RatFunc.coe_mapRingHom_eq_coe_map, ← RatFunc.algebraMap_X]
      rw [← div_one (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X),
        ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)), RatFunc.map_apply_div]
      simp
    have hne : ∀ z : ℂ[T;T⁻¹], z ≠ 0 → LaurentPolynomial.eval₂ (algebraMap ℂ (RatFunc ℂ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero) z ≠ 0 := by
      intro z hz h0
      obtain ⟨m, P, hP⟩ := z.exists_T_pow
      have h1 := congrArg (LaurentPolynomial.eval₂ (algebraMap ℂ (RatFunc ℂ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) hP
      rw [map_mul, h0, zero_mul, LaurentPolynomial.eval₂_toLaurent, Units.val_mk0,
        ← Polynomial.aeval_def, ← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
        Polynomial.aeval_X_left_apply, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)] at h1
      rw [h1, map_zero] at hP
      exact hz ((LaurentPolynomial.isUnit_T _).mul_left_eq_zero.1 hP.symm)
    obtain ⟨hf, -, hr⟩ := key _ _ _ (hne d hd0)
    obtain ⟨e⟩ := SkeinModule.nonempty_tensor_equiv o (R := RatFunc ℚ)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) hX
    have := Module.Finite.equiv e.symm
    refine ⟨.of_finite_tensorProduct_of_faithfullyFlat (RatFunc ℂ), ?_⟩
    rw [← Module.finrank_baseChange (R := RatFunc ℂ), e.finrank_eq, hr (hne b hb0)]
  -- the fibre at `A = -1`
  have hneg : n ≤ Module.finrank ℂ (CharacterVariety.CharRing ℂ (FundamentalGroup M x)) := by
    let : Algebra ℤ[T;T⁻¹] ℂ := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1)).toAlgebra
    obtain ⟨ψ, -⟩ := exists_skeinModule_neg_one_equiv_charRing_proved
      finrank_euclideanSpace_fin o x
    obtain ⟨e⟩ := SkeinModule.nonempty_tensor_equiv o (R := ℤ[T;T⁻¹])
      (LaurentPolynomial.isUnit_T 1).unit ℂ (-1) (by simp [RingHom.algebraMap_toAlgebra])
    rw [← ψ.finrank_eq, e.finrank_eq]
    exact (key ℂ (RingHom.id ℂ) (-1) hd).2.1
  -- a root of unity at which neither `d` nor `b` vanishes
  obtain ⟨N, hN, h3, hgood⟩ : ∃ N : ℕ, Odd N ∧ 3 ≤ N ∧ ∀ ζ : ℂˣ,
      IsPrimitiveRoot (ζ : ℂ) (2 * N) → LaurentPolynomial.eval₂ (RingHom.id ℂ) ζ (d * b) ≠ 0 := by
    obtain ⟨m, P, hP⟩ := (d * b).exists_T_pow
    have hP0 : P ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hP
      exact mul_ne_zero hd0 hb0 ((LaurentPolynomial.isUnit_T _).mul_left_eq_zero.1 hP.symm)
    obtain ⟨N, hN, hNgood⟩ := ((Set.infinite_of_injective_forall_mem
      (s := {N : ℕ | Odd N ∧ 3 ≤ N}) (f := fun k : ℕ => 2 * k + 3) (fun i j hij => by simpa using hij)
      fun k => ⟨⟨k + 1, by ring⟩, Nat.le_add_left 3 _⟩).sdiff
        ((P.roots.toFinset.image fun z => orderOf z / 2).finite_toSet)).nonempty
    refine ⟨N, hN.1, hN.2, fun ζ hζ h0 => hNgood (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(ζ : ℂ), Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP0).2 ?_), ?_⟩))⟩
    · have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) ζ) hP
      rw [map_mul, h0, zero_mul, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id] at h1
      exact h1
    · rw [← hζ.eq_orderOf, Nat.mul_div_cancel_left _ two_pos]
  obtain ⟨A, hA, hle⟩ := exists_root_ncard_le_finrank o x hN h3
  have hg := hgood A hA
  rw [map_mul] at hg
  obtain ⟨hf, -, hr⟩ := key ℂ (RingHom.id ℂ) A (left_ne_zero_of_mul hg)
  exact ⟨hfinX, hgen.1, hgen.2.trans
    (le_antisymm (hneg.trans h) ((hle hf).trans_eq (hr (right_ne_zero_of_mul hg))))⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- The count for a filling of a knot of the 3-sphere from finite generation over
`ℂ[A, A⁻¹, 1/d]`, `d(-1) ≠ 0`. -/
theorem finrank_eq_ncard_of_finite_away {o : Manifold.Orientation (𝓡 3) M} (x : M)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {p q : Fin 1 → ℤ}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q o)
    (d : ℂ[T;T⁻¹]) (hd : LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ) d ≠ 0)
    (hfin : Module.Finite (Localization.Away d) (SkeinModule o (Localization.Away d)
      (Units.map (algebraMap ℂ[T;T⁻¹] (Localization.Away d)).toMonoidHom
        (LaurentPolynomial.isUnit_T 1).unit)))
    [FiniteDimensional ℂ (CharacterVariety.CharRing ℂ (FundamentalGroup M x))]
    (h : Module.finrank ℂ (CharacterVariety.CharRing ℂ (FundamentalGroup M x)) ≤
      (CharacterVariety.characterSet (FundamentalGroup M x)).ncard) :
    (CharacterVariety.characterSet (FundamentalGroup M x)).Finite ∧
      FiniteDimensional (RatFunc ℚ)
        (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
      Module.finrank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        (CharacterVariety.characterSet (FundamentalGroup M x)).ncard := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have := hM.compactSpace
  have := hM.pathConnectedSpace_of_sphere
  exact finrank_eq_ncard_of_finite_away_of_closed o x d hd hfin h

end Filling

end Skein

end
