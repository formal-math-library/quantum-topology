import Canon.RingTheory.HopfAlgebra.Pointed.Lifting.TypeA
import Canon.Lemmas.ComplementaryLemmas.RootVectorLifting.RankOne
import Canon.Lemmas.ComplementaryLemmas.RootVectorTypeA1
import Canon.Published3.Nichols.Algebra.Sanity

open BraidedVectorSpace TypeAData TensorProduct

namespace PointedLiftingTypeASanity

open ComplementaryLemmas.RootVectorLifting

/-- In `k[S₃]` with group-likes `a₁ = (0 1 2)`, `a₂ = (0 1)`, `E_{1,3} = ad(a₁)(a₂)` is the
conjugate `a₁a₂a₁⁻¹ = (1 2)` (not `a₂a₁a₂⁻¹`, a `3`-cycle, nor a commutator).
Catalogue: rt-con-lifted-root-vectors-e-i-j-hopf-algebra-h-containing-primitiv. -/
theorem liftedRootVector_perm {k : Type*} [CommRing k] :
    HopfAlgebra.liftedRootVector k
        ![MonoidAlgebra.single (finRotate 3) (1 : k), MonoidAlgebra.single (Equiv.swap 0 1) 1]
        ⟨(0, 2), by decide⟩ =
      MonoidAlgebra.single (Equiv.swap 1 2) 1 := by
  have key : ∀ g h : Equiv.Perm (Fin 3),
      HopfAlgebra.adjointRepresentation (R := k) (MonoidAlgebra.single g (1 : k))
        (MonoidAlgebra.single h 1) = MonoidAlgebra.single (g * h * g⁻¹) 1 := fun g h => by
    rw [HopfAlgebra.adjointRepresentation, LinearMap.comp_apply,
      (MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) g).comul_eq_tmul_self]
    simp [MonoidAlgebra.single_mul_single, mul_assoc]
  have hc : finRotate 3 * Equiv.swap 0 1 * (finRotate 3)⁻¹ = Equiv.swap 1 2 := by decide
  show HopfAlgebra.adjointRepresentation (R := k) (MonoidAlgebra.single (finRotate 3) (1 : k))
    (MonoidAlgebra.single (Equiv.swap 0 1) 1) = _
  rw [key, hc]

/-- Characterisation (the step `ad = [·,·]_c`): for `x` with `Δx = x ⊗ 1 + g ⊗ x`, `g` group-like
and `g y S(g) = c y`, the adjoint action is the braided commutator `ad(x)(y) = xy − c·yx`.
Catalogue: rt-con-lifted-root-vectors-e-i-j-hopf-algebra-h-containing-primitiv. -/
theorem adjointRepresentation_skewPrimitive {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    {x g y : H} {c : k} (hg : IsGroupLikeElem k g)
    (hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] 1 + g ⊗ₜ[k] x)
    (hy : g * y * HopfAlgebra.antipode k g = c • y) :
    HopfAlgebra.adjointRepresentation (R := k) x y = x * y - c • (y * x) := by
  have h1 := Coalgebra.rTensor_counit_comul (R := k) x
  rw [hx] at h1
  simp only [map_add, LinearMap.rTensor_tmul, hg.counit_eq_one] at h1
  have h2 : Coalgebra.counit (R := k) x • (1 : H) = 0 := by
    simpa using congrArg (TensorProduct.lid k H) h1
  have hS : HopfAlgebra.antipode k x = -(HopfAlgebra.antipode k g * x) := by
    have h3 := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) x
    rw [hx] at h3
    simp only [map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_one,
      Algebra.algebraMap_eq_smul_one, h2] at h3
    exact eq_neg_of_add_eq_zero_left h3
  have key : HopfAlgebra.adjointRepresentation (R := k) x y =
      x * (y * HopfAlgebra.antipode k 1) + g * (y * HopfAlgebra.antipode k x) := by
    rw [HopfAlgebra.adjointRepresentation, LinearMap.comp_apply, hx]
    simp
  rw [key, HopfAlgebra.antipode_one, hS, mul_one, ← smul_mul_assoc, ← hy]
  noncomm_ring

/-- Agreement with `e_{i,j}`: for `A₂` with `a₁ ∈ P_{g,1}` and `g a₂ g⁻¹ = q₁₂ a₂`, the lifted
`E_{1,3}` is the root vector `e_{1,3} = a₁a₂ − q₁₂ a₂a₁` of `Nichols.TypeA` in the `aᵢ`.
Catalogue: rt-con-lifted-root-vectors-e-i-j-hopf-algebra-h-containing-primitiv. -/
theorem liftedRootVector_two {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (d : TypeAData k 2) (a : Fin 2 → H) {g : H} (hg : IsGroupLikeElem k g)
    (ha : Coalgebra.comul (R := k) (a 0) = a 0 ⊗ₜ[k] 1 + g ⊗ₜ[k] a 0)
    (hχ : g * a 1 * HopfAlgebra.antipode k g = (d.scalar 0 1 : k) • a 1) :
    HopfAlgebra.liftedRootVector k a ⟨(0, 2), by decide⟩ = d.rootVector a ⟨(0, 2), by decide⟩ := by
  have hw : PositiveRoot.word (⟨(0, 2), by decide⟩ : PositiveRoot 2) =
      FreeMagma.of 0 * FreeMagma.of 1 := rfl
  have hr : d.rootVector a ⟨(0, 2), by decide⟩ = a 0 * a 1 - (d.scalar 0 1 : k) • (a 1 * a 0) := by
    simp [rootVector, hw, ← FreeMagma.mul_eq, FreeMagma.braidedBracket, Matrix.diagonalChar,
      FreeMagma.degree, Fin.prod_univ_two, braidingMatrix]
  rw [hr, ← adjointRepresentation_skewPrimitive hg ha hχ, HopfAlgebra.liftedRootVector, hw]
  rfl

/-- Degenerate case: for the zero family `a = 0` every lifted root vector vanishes, `E_{i,i+1} = 0`
and `E_{i,j} = ad(E_{i,j-1})(0) = 0` for `j − i ≥ 2` (`ad(x)` is linear).
Catalogue: rt-con-lifted-root-vectors-e-i-j-hopf-algebra-h-containing-primitiv. -/
theorem liftedRootVector_zero {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
    {n : ℕ} (r : PositiveRoot n) : HopfAlgebra.liftedRootVector R (0 : Fin n → H) r = 0 := by
  unfold HopfAlgebra.liftedRootVector
  generalize r.word = w
  induction w with
  | ih1 i => rfl
  | ih2 x y _ hy => simp only [FreeMagma.adjointBracket, hy, map_zero]

section Lifted

universe v w

variable {θ : ℕ} {a : Matrix (Fin θ) (Fin θ) ℤ} {Γ : Type v} {k : Type w} [CommGroup Γ] [Field k]
  {J F M N : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M] [AddCommGroup N]
  [Module F N] {P : RootPairing J F M N} [P.IsCrystallographic] [Finite J] [P.IsRootSystem]
  [P.IsReduced] {q₀ : Matrix (Fin θ) (Fin θ) k} {b : P.Base} {e : b.support ≃ Fin θ}

/-- Agreement: with all `u_α = 0` the lifted relations are those of `u(D)` (`a_α^{N_α} = 0`).
Catalogue: rt-con-lifted-root-vector-relations-generators-i. -/
theorem liftedRel_zero (D : LinkingDatumOfFiniteCartanType a Γ k)
    (L : LusztigRootVectors q₀ a b e) : D.LiftedRel L 0 = D.Rel L := by
  funext x y
  apply propext
  simp only [LinkingDatumOfFiniteCartanType.LiftedRel, LinkingDatumOfFiniteCartanType.Rel,
    Pi.zero_apply, MonoidAlgebra.coeff_zero, map_zero]

/-- Characterisation: in the lifted algebra `a_α^{N_α} = u_α = Σ_g c_g h_g`.
Catalogue: rt-con-lifted-root-vector-relations-generators-i. -/
theorem liftedAlgebra_rootVector_pow (D : LinkingDatumOfFiniteCartanType a Γ k)
    (L : LusztigRootVectors q₀ a b e) (u : {j // b.IsPos j} → MonoidAlgebra k Γ)
    (α : {j // b.IsPos j}) :
    RingQuot.mkAlgHom k (D.LiftedRel L u) ((L.word α).braidedBracket D.braidingMatrix
        (fun i => FreeAlgebra.ι k (Sum.inl i : Fin θ ⊕ Γ)) ^
      orderOf (D.braidingMatrix.diagonalChar (L.root α) (L.root α))) =
      (u α).coeff.sum fun g c =>
        c • RingQuot.mkAlgHom k (D.LiftedRel L u) (FreeAlgebra.ι k (Sum.inr g)) := by
  have h := RingQuot.mkAlgHom_rel k (show D.LiftedRel L u
    (((L.word α).braidedBracket D.braidingMatrix fun i => FreeAlgebra.ι k (Sum.inl i : Fin θ ⊕ Γ)) ^
      orderOf (D.braidingMatrix.diagonalChar (L.root α) (L.root α)))
    (Finsupp.linearCombination k (fun g => FreeAlgebra.ι k (Sum.inr g : Fin θ ⊕ Γ)) (u α).coeff)
    from Or.inr (Or.inr (Or.inr (Or.inl ⟨α, rfl, rfl⟩))))
  rw [h]
  simp [Finsupp.linearCombination_apply, map_finsuppSum]

/-- The lifted algebra of an admissible family is a Hopf algebra, in which the elements of `Γ` are
group-like and `aᵢ` is `(gᵢ, 1)`-skew-primitive.
Catalogue: rt-con-lifted-root-vector-relations-generators-i. -/
theorem isRootVectorLifting_hopfAlgebra {D : LinkingDatumOfFiniteCartanType a Γ k}
    {L : LusztigRootVectors q₀ a b e} {u : {j // b.IsPos j} → MonoidAlgebra k Γ}
    (hu : D.IsRootVectorLifting L u) :
    ∃ (H : Type max v w) (_ : Ring H) (_ : HopfAlgebra k H) (f : D.LiftedAlgebra L u ≃ₐ[k] H),
      (∀ h, IsGroupLikeElem k (f (D.liftedGenerator L u (.inr h)))) ∧
      ∀ i, Coalgebra.comul (R := k) (f (D.liftedGenerator L u (.inl i))) =
        f (D.liftedGenerator L u (.inl i)) ⊗ₜ 1 +
          f (D.liftedGenerator L u (.inr (D.g i))) ⊗ₜ f (D.liftedGenerator L u (.inl i)) :=
  ⟨D.LiftedAlgebra L u, inferInstance, hopfAlgebra hu, AlgEquiv.refl,
    isGroupLikeElem_group hu, comul_gen hu⟩

/-- The counit of an admissible `u_α = Σ_g c_g g` vanishes: `Σ_g c_g = 0`.
Catalogue: rt-con-lifted-root-vector-relations-generators-i. -/
theorem isRootVectorLifting_sum_eq_zero {D : LinkingDatumOfFiniteCartanType a Γ k}
    {L : LusztigRootVectors q₀ a b e} {u : {j // b.IsPos j} → MonoidAlgebra k Γ}
    (hu : D.IsRootVectorLifting L u) (α : {j // b.IsPos j}) :
    ((u α).coeff.sum fun _ c => c) = 0 := by
  have h := lift_one_eq_zero hu α
  simpa [MonoidAlgebra.lift_apply] using h

/-- The relation (5.22) of a simple root `αᵢ`: `uᵢ = μᵢ(1 - gᵢ^{Nᵢ})`.
Catalogue: rt-con-lifted-root-vector-relations-generators-i. -/
theorem isRootVectorLifting_simple {D : LinkingDatumOfFiniteCartanType a Γ k}
    {L : LusztigRootVectors q₀ a b e} {u : {j // b.IsPos j} → MonoidAlgebra k Γ}
    (hu : D.IsRootVectorLifting L u) (α : {j // b.IsPos j}) {i : Fin θ}
    (hα : L.root α = Pi.single i 1) :
    ∃ μ : k, u α = μ • (1 - MonoidAlgebra.single (D.g i ^ orderOf (D.χ i (D.g i))) 1) :=
  exists_eq_smul_one_sub hu α hα

/-- The condition (5.23) on the character, for every root `α = Σ nᵢαᵢ`: an admissible `u_α` is `0`
unless `χ_α^{N_α} = 1`, where `χ_α = Π χᵢ^{nᵢ}`.
Catalogue: rt-con-lifted-root-vector-relations-generators-i. -/
theorem isRootVectorLifting_eq_zero_of_character {D : LinkingDatumOfFiniteCartanType a Γ k}
    {L : LusztigRootVectors q₀ a b e} {u : {j // b.IsPos j} → MonoidAlgebra k Γ}
    (hu : D.IsRootVectorLifting L u) (α : {j // b.IsPos j})
    (hα : (∏ i, D.χ i ^ L.root α i) ^
      orderOf (D.braidingMatrix.diagonalChar (L.root α) (L.root α)) ≠ 1) : u α = 0 := by
  obtain ⟨h, hh⟩ := DFunLike.ne_iff.1 hα
  refine eq_zero_of_character hu α (h := h) ?_
  simpa [MonoidHom.finsetProd_apply] using hh

/-- Degenerate case: if `Γ^{N_α} = 1` (every `γ^{N_α} = 1`), an admissible `u_α` is `0`.
Catalogue: rt-con-lifted-root-vector-relations-generators-i. -/
theorem isRootVectorLifting_eq_zero {D : LinkingDatumOfFiniteCartanType a Γ k}
    {L : LusztigRootVectors q₀ a b e} {u : {j // b.IsPos j} → MonoidAlgebra k Γ}
    (hu : D.IsRootVectorLifting L u) (α : {j // b.IsPos j})
    (hΓ : ∀ γ : Γ, γ ^ orderOf (D.braidingMatrix.diagonalChar (L.root α) (L.root α)) = 1) :
    u α = 0 := by
  classical
  have h := MonoidAlgebra.mem_supported'.mp (hu.mem_supported α)
  have h1 : u α = MonoidAlgebra.single 1 ((u α).coeff 1) := by
    ext g
    by_cases hg : g = 1
    · subst hg
      simp [MonoidAlgebra.coeff_single]
    · rw [h g ?_, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hg)]
      rintro ⟨γ, rfl⟩
      exact hg (hΓ γ)
  have h2 := lift_one_eq_zero hu α
  rw [h1, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one] at h2
  rw [h1, h2, MonoidAlgebra.single_zero]

end Lifted

section TypeAOne

/-- For a diagonal braiding the Nichols algebra agrees with that of `Published3`. -/
theorem nonempty_nicholsAlgebra_equiv {k I V : Type*} [Field k] [DecidableEq I] [AddCommGroup V]
    [Module k V] {q : I → I → kˣ} {c : V ⊗[k] V →ₗ[k] V ⊗[k] V} {b : Module.Basis I k V}
    (hc : ∀ i j, c (b i ⊗ₜ b j) = (q i j : k) • b j ⊗ₜ b i) :
    Nonempty (NicholsAlgebra c ≃ₐ[k] Published3.NicholsAlgebra q) := by
  let φ : TensorAlgebra k V →ₐ[k] Published3.NicholsAlgebra q :=
    (Ideal.Quotient.mkₐ k (Published3.nicholsIdeal q)).comp (TensorAlgebra.equivFreeAlgebra b)
  have hφ (x : TensorAlgebra k V) : φ x = 0 ↔ x ∈ TensorAlgebra.nicholsIdeal c := by
    rw [← Published3.equivFreeAlgebra_mem_nicholsIdeal_iff hc]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hr ⦃x y : TensorAlgebra k V⦄ (h : x ∈ TensorAlgebra.nicholsIdeal c ∧ y = 0) :
      φ x = φ y := by
    rw [(hφ x).2 h.1, h.2, map_zero]
  refine ⟨AlgEquiv.ofBijective (RingQuot.liftAlgHom k ⟨φ, hr⟩) ⟨?_, fun y => ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ z
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, hφ] at hz
    exact (RingQuot.mkAlgHom_rel k ⟨hz, rfl⟩).trans (map_zero _)
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ y
    refine ⟨RingQuot.mkAlgHom k _ ((TensorAlgebra.equivFreeAlgebra b).symm x), ?_⟩
    rw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp [φ]

variable {a : Matrix (Fin 1) (Fin 1) ℤ} {Γ k : Type*} [CommGroup Γ] [Field k]

/-- For `θ = 1` the Nichols algebra has the dimension `N = ord χ(g)`. -/
theorem finrank_nicholsAlgebra_typeA_one (D : LinkingDatumOfFiniteCartanType a Γ k) :
    Module.finrank k (NicholsAlgebra
      (D.yetterDrinfeldModule.braiding D.yetterDrinfeldModule)) = orderOf (D.χ 0 (D.g 0)) := by
  obtain ⟨f⟩ := nonempty_nicholsAlgebra_equiv (q := fun _ _ : Unit => D.χ 0 (D.g 0))
    (c := D.yetterDrinfeldModule.braiding D.yetterDrinfeldModule)
    (b := (Finsupp.basisSingleOne (R := k)).reindex (Equiv.ofUnique (Fin 1) Unit)) fun i j => by
      simp [YetterDrinfeldModule.braiding, Matrix.CartanRealization.yetterDrinfeldModule,
        TensorProduct.smul_tmul']
  have h1 : orderOf (D.χ 0 (D.g 0)) ≠ 1 := fun h => D.ne_one 0 (orderOf_eq_one_iff.1 h)
  have h2 := orderOf_pos D 0
  rw [f.toLinearEquiv.finrank_eq, Published3.NicholsAlgebraTests.finrank_quantumLine
    (IsPrimitiveRoot.orderOf _) (by omega)]

/-- **Type `A₁`.** For `θ = 1` the admissible families are those of (5.22) and (5.23):
`u = μ(1 - g^N)` with `N = ord χ(g)`, where `μ` is arbitrary if `χ^N = 1` and `μ = 0` otherwise.
Catalogue: rt-con-lifted-root-vector-relations-generators-i. -/
theorem isRootVectorLifting_typeA_one_iff {J F M N : Type*} [Field F] [CharZero F] [AddCommGroup M]
    [Module F M] [AddCommGroup N] [Module F N] {P : RootPairing J F M N} [P.IsCrystallographic]
    [Finite J] [P.IsRootSystem] [P.IsReduced] {q₀ : Matrix (Fin 1) (Fin 1) k} {b : P.Base}
    {e : b.support ≃ Fin 1} (D : LinkingDatumOfFiniteCartanType a Γ k)
    (L : LusztigRootVectors q₀ a b e) (u : {j // b.IsPos j} → MonoidAlgebra k Γ) :
    D.IsRootVectorLifting L u ↔
      ∃ μ : k, (μ ≠ 0 → D.χ 0 ^ orderOf (D.χ 0 (D.g 0)) = 1) ∧
        ∀ α, u α = μ • (1 - MonoidAlgebra.single (D.g 0 ^ orderOf (D.χ 0 (D.g 0))) 1) := by
  refine ⟨fun hu => ?_, fun ⟨μ, hμ, hu⟩ =>
    isRootVectorLifting_of_eq hμ hu (finrank_nicholsAlgebra_typeA_one D)⟩
  by_cases hχ : D.χ 0 ^ orderOf (D.χ 0 (D.g 0)) = 1
  · have hr (α : {j // b.IsPos j}) : α.1 = e.symm 0 := P.root.injective (by
      rw [L.root_eq_sum, root_eq_single, Fin.sum_univ_one, Pi.single_eq_same, one_smul])
    obtain ⟨μ, h⟩ := isRootVectorLifting_simple hu
      ⟨_, b.isPos_of_mem_support (e.symm 0).2⟩ (root_eq_single L _)
    exact ⟨μ, fun _ => hχ, fun α => (congrArg u (Subtype.ext (hr α))).trans h⟩
  · refine ⟨0, fun h => absurd rfl h, fun α => ?_⟩
    rw [zero_smul]
    refine isRootVectorLifting_eq_zero_of_character hu α ?_
    rw [root_eq_single, diagonalChar_single, orderOf_units, Fin.prod_univ_one, Pi.single_eq_same]
    exact fun h => hχ ((congrArg (· ^ orderOf _) (pow_one _)).symm.trans h)

open ComplementaryLemmas.TypeA1

/-- Example: over the group of ninth roots of unity, with `χ(h) = h³`, the relation `a³ = 1 - g³`
is admissible, and its right-hand side is not `0`.
Catalogue: rt-con-lifted-root-vector-relations-generators-i. -/
theorem isRootVectorLifting_one_sub_root :
    linkingDatum.IsRootVectorLifting (rootVectors _ not_isOfFinOrder_two)
        (fun _ => 1 - MonoidAlgebra.single (root ^ 3) 1) ∧
      (1 - MonoidAlgebra.single (root ^ 3) 1 : MonoidAlgebra ℂ (rootsOfUnity 9 ℂ)) ≠ 0 := by
  have h3 : orderOf (linkingDatum.χ 0 (linkingDatum.g 0)) = 3 := orderOf_character
  refine ⟨(isRootVectorLifting_typeA_one_iff _ _ _).2 ⟨1, fun _ => ?_, fun _ => ?_⟩, fun h => ?_⟩
  · rw [h3]
    exact character_pow
  · rw [h3, one_smul]
    rfl
  · rw [sub_eq_zero, MonoidAlgebra.one_def] at h
    have h1 := orderOf_dvd_of_pow_eq_one (MonoidAlgebra.single_left_injective one_ne_zero h).symm
    rw [orderOf_root] at h1
    omega

/-- Nonexample: the relation `a³ = 1` is not admissible, although `1 ∈ k[Γ³]`.
Catalogue: rt-con-lifted-root-vector-relations-generators-i. -/
theorem not_isRootVectorLifting_one :
    ¬linkingDatum.IsRootVectorLifting (rootVectors _ not_isOfFinOrder_two) fun _ => 1 := by
  intro h
  have h1 := isRootVectorLifting_sum_eq_zero h
    ⟨true, base.isPos_of_mem_support (Finset.mem_singleton_self true)⟩
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl] at h1
  exact one_ne_zero h1

end TypeAOne

/-- Test for `A₂` (0-indexed `C^2_{0,1}`): `C^3_{1,2} = (1 − q⁻¹)^N (B^{2,3}_{1,2})^{N(N−1)/2}`
with `B^{2,3}_{1,2} = q₂₁` (not `q₁₂`).
Catalogue: rt-not-notation-h-i-j-c-i-p-j-lifting-cocycle-combinatorics. -/
theorem liftingCocycleCoeff_two {k : Type*} [Field k] (d : TypeAData k 2) :
    d.liftingCocycleCoeff 0 1 2 (by decide) (by decide) =
      (1 - ((d.q⁻¹ : kˣ) : k)) ^ d.order *
        ((d.scalar 1 0 : kˣ) : k) ^ (d.order * (d.order - 1) / 2) := by
  have h₁ : PositiveRoot.support (⟨(1, 2), by decide⟩ : PositiveRoot 2) = {1} := by decide
  have h₀ : PositiveRoot.support (⟨(0, 1), by decide⟩ : PositiveRoot 2) = {0} := by decide
  simp [liftingCocycleCoeff, rootScalar, h₁, h₀]

/-- Theorem 6.18's hypothesis `C^j_{i,p} ∈ kˣ`: the coefficients never vanish (`q ≠ 1`).
Catalogue: rt-not-notation-h-i-j-c-i-p-j-lifting-cocycle-combinatorics. -/
theorem liftingCocycleCoeff_ne_zero {k : Type*} [Field k] {n : ℕ} (d : TypeAData k n)
    (i p j : Fin (n + 1)) (hip : i < p) (hpj : p < j) :
    d.liftingCocycleCoeff i p j hip hpj ≠ 0 := by
  have hq : ((d.q⁻¹ : kˣ) : k) ≠ 1 := fun h =>
    d.isPrimitiveRoot.ne_one (by have := d.two_lt_order; omega)
      (inv_eq_one.mp (Units.val_eq_one.mp h))
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hq))) (pow_ne_zero _ (Units.ne_zero _))

/-- Characterisation (6.38): `h_{i,j} = h_{i,p} h_{p,j}` for `i < p < j`, `Γ` abelian.
Catalogue: rt-not-notation-h-i-j-c-i-p-j-lifting-cocycle-combinatorics. -/
theorem liftingGroupElement_mul {k : Type*} [Field k] {n : ℕ} {d : TypeAData k n} {Γ : Type*}
    [CommGroup Γ] (R : d.Realization Γ) (i p j : Fin (n + 1)) (hip : i < p) (hpj : p < j) :
    R.liftingGroupElement ⟨(i, j), hip.trans hpj⟩ =
      R.liftingGroupElement ⟨(i, p), hip⟩ * R.liftingGroupElement ⟨(p, j), hpj⟩ := by
  have hs : PositiveRoot.support (⟨(i, j), hip.trans hpj⟩ : PositiveRoot n) =
      PositiveRoot.support ⟨(i, p), hip⟩ ∪ PositiveRoot.support ⟨(p, j), hpj⟩ := by
    ext ℓ
    simp only [PositiveRoot.support, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : ℓ.castSucc < p
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨not_lt.mp h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hpj⟩
      · exact ⟨hip.le.trans h1, h2⟩
  have hd : Disjoint (PositiveRoot.support (⟨(i, p), hip⟩ : PositiveRoot n))
      (PositiveRoot.support ⟨(p, j), hpj⟩) := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    simp only [PositiveRoot.support, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact absurd h1.2 (not_lt.mpr h2.1)
  simp only [Realization.liftingGroupElement, Realization.rootGroupElement,
    Finset.prod_map_toList, hs, Finset.prod_union hd, mul_pow]

/-- Degenerate case: if every `g_ℓ^N = 1` (e.g. `Γ = (ℤ/N)^n` of Remark 6.1), every `h_{i,j} = 1`,
so (6.39) forces all `γ_{i,j} = 0`.
Catalogue: rt-not-notation-h-i-j-c-i-p-j-lifting-cocycle-combinatorics. -/
theorem liftingGroupElement_eq_one {k : Type*} [Field k] {n : ℕ} {d : TypeAData k n} {Γ : Type*}
    [CommGroup Γ] (R : d.Realization Γ) (hg : ∀ ℓ, R.g ℓ ^ d.order = 1) (r : PositiveRoot n) :
    R.liftingGroupElement r = 1 := by
  simp only [Realization.liftingGroupElement, Realization.rootGroupElement,
    Finset.prod_map_toList, ← Finset.prod_pow, hg, Finset.prod_const_one]

end PointedLiftingTypeASanity
