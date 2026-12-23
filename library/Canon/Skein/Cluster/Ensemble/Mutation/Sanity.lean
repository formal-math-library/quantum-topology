import Canon.Skein.Cluster.Ensemble.Mutation

noncomputable section

open CategoryTheory AlgebraicGeometry Module

namespace ClusterAlgebra.Feed.MutationSanity

/-- The feed of type `B₂` with `d = (1, 2)`. -/
def b2 : Feed (Fin 2) := ⟨!![0, 2; -1, 0], ![1, 2], by decide, by decide⟩

/-- The exchange matrix of `b2`. -/
theorem b2_ε : b2.ε = !![0, 2; -1, 0] := rfl
/-- The multipliers of `b2`. -/
theorem b2_d : b2.d = ![1, 2] := rfl
/-- The multipliers of the lattice form of `b2`. -/
theorem b2L_d : b2.toFeedLattice.d = ![1, 2] := rfl
/-- `sgn 2 = 1`. -/
theorem sign_two : Int.sign 2 = 1 := by decide

/-- The feed read off the lattice form of a feed `i` is `i`. -/
theorem toFeed_toFeedLattice {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) :
    i.toFeedLattice.toFeed = i := by
  refine Feed.ext (Matrix.ext fun a b => ?_) rfl
  have hb : (i.d b : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos b).ne'
  have h : (i.d b : ℚ) * i.toFeedLattice.form (Pi.basisFun ℤ I a) (Pi.basisFun ℤ I b) =
      i.ε a b := by
    simp [Feed.toFeedLattice, Pi.basisFun_apply, Pi.single_apply]; field_simp
  show ⌊(i.d b : ℚ) * i.toFeedLattice.form (Pi.basisFun ℤ I a) (Pi.basisFun ℤ I b)⌋ = i.ε a b
  rw [h, Int.floor_intCast]

/-- The quasidual basis vectors are the `f_i`. -/
theorem quasidualBasis_coe {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (i : I) : (L.quasidualBasis i : Λ →ₗ[ℤ] ℚ) = L.quasidual i :=
  congrArg Subtype.val (Basis.span_apply _ i)

/-- `f_i(e_j) = δ_ij / d_i`. -/
theorem quasidual_basis {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (i j : I) :
    L.quasidual i (L.basis j) = if j = i then (L.d i : ℚ)⁻¹ else 0 := by
  simp only [FeedLattice.quasidual, LinearMap.smul_apply, LinearMap.comp_apply,
    Algebra.linearMap_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- `inr i ↦ f_i` in the basis of `Λ_D`. -/
theorem doubleBasis_inr {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (i : I) : L.doubleBasis (.inr i) = (0, L.quasidualBasis i) := by
  simp [FeedLattice.doubleBasis, Basis.prod_apply]

/-- The mutated basis (34) of the lattice form of a feed. -/
theorem mutatedBasis_apply {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (k a : I) :
    i.toFeedLattice.mutatedBasis k a = if a = k then -i.toFeedLattice.basis k else
      i.toFeedLattice.basis a + max (i.ε a k) 0 • i.toFeedLattice.basis k := by
  simp only [FeedLattice.mutatedBasis, FeedLattice.mutationAut, Basis.map_apply,
    LinearEquiv.coe_ofInvolutive, Basis.constr_basis, toFeed_toFeedLattice]

/-- `s_k` on the quasidual basis (35). -/
theorem dualMutationAut_apply {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (k a : I) :
    L.dualMutationAut k (L.quasidualBasis a) = if a = k then
      -L.quasidualBasis k + ∑ b, max (-L.toFeed.ε k b) 0 • L.quasidualBasis b
      else L.quasidualBasis a := by
  simp only [FeedLattice.dualMutationAut, LinearEquiv.coe_ofInvolutive, Basis.constr_basis]

/-- `τ_1(f_1) + f_1 = f_0` for `b2` (`f'_1 = −f_1 + [−ε_10]₊ f_0`). -/
theorem basisChangeDual_b2 :
    b2.basisChangeDual 1 ((b2.mutate 1).toFeedLattice.quasidualBasis 1) +
      b2.toFeedLattice.quasidualBasis 1 = b2.toFeedLattice.quasidualBasis 0 := by
  rw [Feed.basisChangeDual, Basis.equiv_apply, Equiv.refl_apply, Basis.map_apply,
    dualMutationAut_apply, if_pos rfl, toFeed_toFeedLattice, b2_ε]
  simp [Fin.sum_univ_two]

/-- `τ_1(e_0) = e'_0 = e_0 + 2 e_1` for `b2`. -/
theorem basisChangeX_b2 :
    b2.basisChangeX 1 ((b2.mutate 1).toFeedLattice.basis 0) =
      b2.toFeedLattice.basis 0 + (b2.toFeedLattice.basis 1 + b2.toFeedLattice.basis 1) := by
  rw [Feed.basisChangeX, Basis.equiv_apply, Equiv.refl_apply, mutatedBasis_apply,
    if_neg (by decide), b2_ε]
  simp [two_mul]

/-- Characterisation (FG Lemma 2.6): `τ_k` on `Λ*_X` is the quasidual of `τ_k` on `Λ_X`,
`f'_a(e'_b) = δ_ab / d_a`, for `b2` in both directions `k`.
Catalogue: qt-def-basis-change-isomorphisms-k. -/
theorem basisChange_pairing_b2 (k a b : Fin 2) :
    (b2.basisChangeDual k ((b2.mutate k).toFeedLattice.quasidualBasis a) :
        (Fin 2 → ℤ) →ₗ[ℤ] ℚ) (b2.basisChangeX k ((b2.mutate k).toFeedLattice.basis b)) =
      if a = b then ((b2.d a : ℤ) : ℚ)⁻¹ else 0 := by
  simp only [Feed.basisChangeDual, Feed.basisChangeX, Basis.equiv_apply, Equiv.refl_apply,
    Basis.map_apply, dualMutationAut_apply, mutatedBasis_apply, toFeed_toFeedLattice]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [quasidualBasis_coe, quasidual_basis, b2L_d, b2_d, b2_ε, Fin.sum_univ_two, max_def,
      two_mul]
  all_goals norm_num

/-- Characterisation (FG Lemma 2.7): `τ_k : Λ_{X,μ_k i} → Λ_{X,i}` is an isometry,
`(e'_a, e'_b)_X = (e_a, e_b)_{X,μ_k i}`, for `b2` in both directions `k`.
Catalogue: qt-def-basis-change-isomorphisms-k. -/
theorem basisChangeX_isometry_b2 (k a b : Fin 2) :
    b2.toFeedLattice.form (b2.basisChangeX k ((b2.mutate k).toFeedLattice.basis a))
        (b2.basisChangeX k ((b2.mutate k).toFeedLattice.basis b)) =
      (b2.mutate k).toFeedLattice.form ((b2.mutate k).toFeedLattice.basis a)
        ((b2.mutate k).toFeedLattice.basis b) := by
  simp only [Feed.basisChangeX, Basis.equiv_apply, Equiv.refl_apply, mutatedBasis_apply]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [Feed.toFeedLattice, Feed.mutate, b2, Fin.sum_univ_two, max_def]

/-- Characterisation: `τ_k` on `Λ_D = Λ_X × Λ*_X` is `τ_k × τ_k`, for every feed.
Catalogue: qt-def-basis-change-isomorphisms-k. -/
theorem basisChangeD_apply {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (k : I)
    (x : I → ℤ) (φ : (i.mutate k).toFeedLattice.dualLattice) :
    i.basisChangeD k (x, φ) = (i.basisChangeX k x, i.basisChangeDual k φ) := by
  have h : (i.basisChangeD k).toLinearMap =
      LinearMap.prodMap (i.basisChangeX k).toLinearMap (i.basisChangeDual k).toLinearMap :=
    (i.mutate k).toFeedLattice.doubleBasis.ext fun a => by
      show i.basisChangeD k ((i.mutate k).toFeedLattice.doubleBasis a) = _
      rw [Feed.basisChangeD, Basis.equiv_apply]
      rcases a with a | a <;> refine Prod.ext ?_ ?_ <;>
        simp [FeedLattice.doubleBasis, Basis.prod_apply, Feed.basisChangeX, Feed.basisChangeDual]
  exact LinearMap.congr_fun h (x, φ)

/-- Test (FG (42), right): on `X`-tori of `b2`, `μ'_1` pulls `X'_0` back to
`X_0 X_1^{[ε_01]₊} = X_0 X_1²`; read on the Hopf algebra map `ℤ[Λ_{X,i'}] → ℤ[Λ_{X,i}]`.
Catalogue: qt-def-the-mutation-isomorphisms-k. -/
theorem mutationIsoX_b2 :
    ((hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
        (X := Opposite.op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ (Fin 2 → ℤ))))
        (Y := Opposite.op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ (Fin 2 → ℤ))))
        (b2.mutationIsoX 1).hom).unop.hom
        (AddMonoidAlgebra.of' ℤ _ ((b2.mutate 1).toFeedLattice.basis 0)) =
      AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.basis 0) *
        AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.basis 1) ^ 2 := by
  rw [Feed.mutationIsoX, torusOfLattice.isoOfAddEquiv, Functor.mapIso_hom, Iso.op_hom]
  erw [Functor.FullyFaithful.preimage_map]
  show AddMonoidAlgebra.mapDomain (b2.basisChangeX 1)
    (AddMonoidAlgebra.of' ℤ _ ((b2.mutate 1).toFeedLattice.basis 0)) = _
  simp only [AddMonoidAlgebra.of'_apply]
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow, two_nsmul,
    AddMonoidAlgebra.single_mul_single, basisChangeX_b2, one_pow, one_mul]

/-- Test (FG (44)): on `A`-tori of `b2`, `μ'_1` pulls `A'_1` back to
`A_1^- / A_1 = A_0 / A_1`, i.e. `μ'^*(A'_1) · A_1 = A_0`.
Catalogue: qt-def-the-mutation-isomorphisms-k. -/
theorem mutationIsoA_b2 :
    ((hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
        (X := Opposite.op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ b2.toFeedLattice.dualLattice)))
        (Y := Opposite.op (CommHopfAlgCat.of ℤ
          (AddMonoidAlgebra ℤ (b2.mutate 1).toFeedLattice.dualLattice)))
        (b2.mutationIsoA 1).hom).unop.hom
        (AddMonoidAlgebra.of' ℤ _ ((b2.mutate 1).toFeedLattice.quasidualBasis 1)) *
      AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.quasidualBasis 1) =
      AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.quasidualBasis 0) := by
  rw [Feed.mutationIsoA, torusOfLattice.isoOfAddEquiv, Functor.mapIso_hom, Iso.op_hom]
  erw [Functor.FullyFaithful.preimage_map]
  show AddMonoidAlgebra.mapDomain (b2.basisChangeDual 1)
    (AddMonoidAlgebra.of' ℤ _ ((b2.mutate 1).toFeedLattice.quasidualBasis 1)) * _ = _
  simp only [AddMonoidAlgebra.of'_apply]
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, basisChangeDual_b2,
    one_mul]

/-- Test (FG (42), left): on `D`-tori of `b2`, `μ'_1` pulls `B'_1` back to
`B_1^- / B_1 = B_0 / B_1`, i.e. `μ'^*(B'_1) · B_1 = B_0`.
Catalogue: qt-def-the-mutation-isomorphisms-k. -/
theorem mutationIsoD_b2 :
    ((hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
        (X := Opposite.op (CommHopfAlgCat.of ℤ
          (AddMonoidAlgebra ℤ b2.toFeedLattice.DoubleLattice)))
        (Y := Opposite.op (CommHopfAlgCat.of ℤ
          (AddMonoidAlgebra ℤ (b2.mutate 1).toFeedLattice.DoubleLattice)))
        (b2.mutationIsoD 1).hom).unop.hom
        (AddMonoidAlgebra.of' ℤ _ ((b2.mutate 1).toFeedLattice.doubleBasis (.inr 1))) *
      AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.doubleBasis (.inr 1)) =
      AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.doubleBasis (.inr 0)) := by
  have h : b2.basisChangeD 1 ((b2.mutate 1).toFeedLattice.doubleBasis (.inr 1)) +
      b2.toFeedLattice.doubleBasis (.inr 1) = b2.toFeedLattice.doubleBasis (.inr 0) := by
    rw [doubleBasis_inr, doubleBasis_inr, doubleBasis_inr, basisChangeD_apply, map_zero]
    exact Prod.ext (by simp) basisChangeDual_b2
  rw [Feed.mutationIsoD, torusOfLattice.isoOfAddEquiv, Functor.mapIso_hom, Iso.op_hom]
  erw [Functor.FullyFaithful.preimage_map]
  show AddMonoidAlgebra.mapDomain (b2.basisChangeD 1)
    (AddMonoidAlgebra.of' ℤ _ ((b2.mutate 1).toFeedLattice.doubleBasis (.inr 1))) * _ = _
  simp only [AddMonoidAlgebra.of'_apply]
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, h, one_mul]

/-- Characterisation (FG Lemma 2.12, instance): `μ_k = μ'_k ∘ μ♯_k` on `A_i` for `b2` at
`A = (2, 3)`, in both directions (`μ_0`: `A'_0 = (A_1² + 1)/A_0 = 5`;
`μ_1`: `A'_1 = (1 + A_0)/A_1 = 1`).
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateA_decomposition_b2 (k : Fin 2) :
    b2.mutateAPrime k (b2.mutateASharp k (![2, 3] : Fin 2 → ℚ)) = b2.mutateACluster k ![2, 3] := by
  funext a
  fin_cases k <;> fin_cases a <;>
    simp [Feed.mutateAPrime, Feed.mutateASharp, Feed.mutateACluster, Feed.monomialPlus,
      Feed.monomialMinus, b2, Fin.prod_univ_two, Function.update_apply] <;> norm_num

/-- Characterisation (FG Lemma 2.13, right square, instance): `p : A → X`,
`p^*X_a = ∏_j A_j^{ε_aj}`, intertwines `μ'_k` on `A` and on `X`:
`μ'_k(p(A)) = p_{μ_k i}(μ'_k A)`, for `b2` at `A = (2, 3)`.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateAPrime_ensembleMap_b2 (k a : Fin 2) :
    b2.mutateXPrime k (fun b => ∏ j, (![2, 3] : Fin 2 → ℚ) j ^ b2.ε b j) a =
      ∏ j, b2.mutateAPrime k ![2, 3] j ^ (b2.mutate k).ε a j := by
  fin_cases k <;> fin_cases a <;>
    simp [Feed.mutateXPrime, Feed.mutateAPrime, Feed.monomialMinus, Feed.mutate, b2,
      Fin.prod_univ_two, Function.update_apply, max_def]
  all_goals norm_num

/-- Test (FG Lemma 2.10, with the `D`-mutation `B'_k = (X_k B_k^+ + B_k^-)/(B_k(1 + X_k))`,
`X'` the `X`-mutation): `μ'_k ∘ μ♯_k` at `B = (2, 3)`, `X = (5, 7)` for `b2` is
`(B', X') = ((2, 3/8), (245/64, 1/7))` for `k = 1` and `((23/6, 3), (1/5, 42))` for `k = 0`.
Catalogue: qt-con-decomposition-data-for-the-d-space-mutation-k-and-k-on-coord. -/
theorem mutateD_b2 :
    b2.mutateDPrime 1 (b2.mutateDSharp 1 ((![2, 3], ![5, 7]) : (Fin 2 → ℚ) × (Fin 2 → ℚ))) =
        (![2, 3 / 8], ![245 / 64, 1 / 7]) ∧
      b2.mutateDPrime 0 (b2.mutateDSharp 0 ((![2, 3], ![5, 7]) : (Fin 2 → ℚ) × (Fin 2 → ℚ))) =
        (![23 / 6, 3], ![1 / 5, 42]) := by
  refine ⟨Prod.ext (funext fun a => ?_) (funext fun a => ?_),
    Prod.ext (funext fun a => ?_) (funext fun a => ?_)⟩ <;>
    fin_cases a <;>
    simp [Feed.mutateDPrime, Feed.mutateDSharp, Feed.mutateXPrime, Feed.mutateXSharp,
      Feed.monomialMinus, Feed.tildeX, b2, Fin.prod_univ_two, Function.update_apply] <;> norm_num

/-- Characterisation (FG Lemma 2.11, instance): `μ_k = μ'_k ∘ μ♯_k` on `X_i` for `b2` at
`X = (5, 7)`, in both directions.
Catalogue: qt-con-decomposition-data-for-the-d-space-mutation-k-and-k-on-coord. -/
theorem mutateX_decomposition_b2 (k : Fin 2) :
    b2.mutateXPrime k (b2.mutateXSharp k (![5, 7] : Fin 2 → ℚ)) = b2.mutateXCluster k ![5, 7] := by
  funext a
  fin_cases k <;> fin_cases a <;>
    simp [Feed.mutateXPrime, Feed.mutateXSharp, Feed.mutateXCluster, b2, sign_two]
  all_goals norm_num

/-- Agreement (FG Definition 2.8 with (37)): the coordinate formula for `μ'_1` on `X`-tori of `b2`
is the character of the basis change, `X'_a ↦ ∏_j X_j^{(τ_1 e_a)_j}`, at `X = (5, 7)`.
Catalogue: qt-con-decomposition-data-for-the-d-space-mutation-k-and-k-on-coord. -/
theorem mutateXPrime_eq_basisChangeX_b2 (a : Fin 2) :
    b2.mutateXPrime 1 (![5, 7] : Fin 2 → ℚ) a =
      ∏ j, (![5, 7] : Fin 2 → ℚ) j ^ b2.basisChangeX 1 ((b2.mutate 1).toFeedLattice.basis a) j := by
  simp only [Feed.basisChangeX, Basis.equiv_apply, Equiv.refl_apply, mutatedBasis_apply]
  fin_cases a <;>
    simp [Feed.mutateXPrime, Feed.toFeedLattice, b2, Fin.prod_univ_two, Pi.basisFun_apply]

/-- Characterisation (FG (34), p. 18): the whole table of `τ_k(e_a) = e'_a` for `b2`, in both
directions: `τ_0 : e_0 ↦ −e_0, e_1 ↦ e_1` and `τ_1 : e_0 ↦ e_0 + 2 e_1, e_1 ↦ −e_1`, as
`e'_a = e_a + [ε_ak]₊ e_k` (`a ≠ k`), `e'_k = −e_k` give them.
Catalogue: qt-def-basis-change-isomorphisms-k. -/
theorem basisChangeX_table_b2 (k a : Fin 2) :
    b2.basisChangeX k ((b2.mutate k).toFeedLattice.basis a) =
      (![![![-1, 0], ![0, 1]], ![![1, 2], ![0, -1]]] : Fin 2 → Fin 2 → Fin 2 → ℤ) k a := by
  simp only [Feed.basisChangeX, Basis.equiv_apply, Equiv.refl_apply, mutatedBasis_apply]
  fin_cases k <;> fin_cases a <;> funext j <;> fin_cases j <;>
    simp [Feed.toFeedLattice, b2_ε, Pi.basisFun_apply]

/-- Characterisation (FG (35), p. 18, `j ∈ J` read as `j ∈ I`): the whole table of
`τ_k(f_a) = f'_a` on `Λ*_X` of `b2`, read at `e_b`, in both directions:
`f_0 = e_0^∨`, `f_1 = e_1^∨ / 2`, and
`τ_0 : f_0 ↦ −f_0, f_1 ↦ f_1`, `τ_1 : f_0 ↦ f_0, f_1 ↦ −f_1 + f_0`, as
`f'_k = −f_k + ∑_j [−ε_kj]₊ f_j`, `f'_a = f_a` (`a ≠ k`) give them.
Catalogue: qt-def-basis-change-isomorphisms-k. -/
theorem basisChangeDual_table_b2 (k a b : Fin 2) :
    (b2.basisChangeDual k ((b2.mutate k).toFeedLattice.quasidualBasis a) :
        (Fin 2 → ℤ) →ₗ[ℤ] ℚ) (b2.toFeedLattice.basis b) =
      (![![![-1, 0], ![0, 1 / 2]], ![![1, 0], ![1, -1 / 2]]] : Fin 2 → Fin 2 → Fin 2 → ℚ)
        k a b := by
  simp only [Feed.basisChangeDual, Basis.equiv_apply, Equiv.refl_apply, Basis.map_apply,
    dualMutationAut_apply, toFeed_toFeedLattice]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [quasidualBasis_coe, quasidual_basis, b2L_d, b2_ε, Fin.sum_univ_two]
  all_goals norm_num

/-- Characterisation (FG (42), right, p. 19): on `X`-tori of `b2`, `μ'_1` pulls `X'_1` back to
`X_1⁻¹`, i.e. `μ'^*(X'_1) · X_1 = 1`; read on the Hopf algebra map `ℤ[Λ_{X,i'}] → ℤ[Λ_{X,i}]`.
Catalogue: qt-def-the-mutation-isomorphisms-k. -/
theorem mutationIsoX_inv_b2 :
    ((hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
        (X := Opposite.op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ (Fin 2 → ℤ))))
        (Y := Opposite.op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ (Fin 2 → ℤ))))
        (b2.mutationIsoX 1).hom).unop.hom
        (AddMonoidAlgebra.of' ℤ _ ((b2.mutate 1).toFeedLattice.basis 1)) *
      AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.basis 1) = 1 := by
  have h : b2.basisChangeX 1 ((b2.mutate 1).toFeedLattice.basis 1) +
      b2.toFeedLattice.basis 1 = 0 := by
    rw [Feed.basisChangeX, Basis.equiv_apply, Equiv.refl_apply, mutatedBasis_apply, if_pos rfl,
      neg_add_cancel]
  rw [Feed.mutationIsoX, torusOfLattice.isoOfAddEquiv, Functor.mapIso_hom, Iso.op_hom]
  erw [Functor.FullyFaithful.preimage_map]
  show AddMonoidAlgebra.mapDomain (b2.basisChangeX 1)
    (AddMonoidAlgebra.of' ℤ _ ((b2.mutate 1).toFeedLattice.basis 1)) * _ = _
  simp only [AddMonoidAlgebra.of'_apply]
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, h, one_mul,
    AddMonoidAlgebra.one_def]

/-- Values (FG (44) and the line above it): for `b2`, with `ε = (0, 2; -1, 0)`, at `A = (2, 3)`
the monomials `A_k^+ = ∏_j A_j^{[ε_kj]₊}` are `A_0^+ = A_1² = 9` and `A_1^+ = 1`.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem monomialPlus_b2 :
    b2.monomialPlus 0 (![2, 3] : Fin 2 → ℚ) = 9 ∧ b2.monomialPlus 1 (![2, 3] : Fin 2 → ℚ) = 1 := by
  constructor
  · simp [Feed.monomialPlus, b2, Fin.prod_univ_two]
    norm_num
  · simp [Feed.monomialPlus, b2, Fin.prod_univ_two]

/-- Values: for `b2` at `A = (2, 3)` the monomials `A_k^- = ∏_j A_j^{[-ε_kj]₊}` are `A_0^- = 1`
and `A_1^- = A_0 = 2`.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem monomialMinus_b2 :
    b2.monomialMinus 0 (![2, 3] : Fin 2 → ℚ) = 1 ∧
      b2.monomialMinus 1 (![2, 3] : Fin 2 → ℚ) = 2 := by
  constructor <;> simp [Feed.monomialMinus, b2, Fin.prod_univ_two]

/-- Characterisation: `A_k^+ / A_k^- = ∏_j A_j^{ε_kj}`, the pullback `p^* X_k` of the `k`-th
coordinate under the ensemble map, for every feed (and at every point, a vanishing coordinate
being read with `0⁻¹ = 0` on both sides).
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem monomialPlus_div_monomialMinus {I : Type} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (i : Feed I) (k : I) (x : I → K) :
    i.monomialPlus k x / i.monomialMinus k x = ∏ j, x j ^ i.ε k j := by
  rw [Feed.monomialPlus, Feed.monomialMinus, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases le_total 0 (i.ε k j) with h | h
  · have h' : (-i.ε k j).toNat = 0 := Int.toNat_eq_zero.2 (by linarith)
    rw [h', pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg h]
  · have h' : (i.ε k j).toNat = 0 := Int.toNat_eq_zero.2 h
    rw [h', pow_zero, one_div, ← zpow_natCast, Int.toNat_of_nonneg (by linarith), zpow_neg,
      inv_inv]

/-- Degenerate: at the unit point of the torus both monomials take the value `1`.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem monomialPlus_one_monomialMinus_one {I : Type} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (i : Feed I) (k : I) :
    i.monomialPlus k (fun _ => (1 : K)) = 1 ∧ i.monomialMinus k (fun _ => (1 : K)) = 1 := by
  constructor <;> simp [Feed.monomialPlus, Feed.monomialMinus]

/-- Values (FG Lemma 2.12, the map `μ♯_k`): for `b2` at `A = (2, 3)`,
`A_0^♯ = A_0 (1 + A_0^+/A_0^-)⁻¹ = 2 / (1 + 9) = 1/5` and
`A_1^♯ = A_1 (1 + A_1^+/A_1^-)⁻¹ = 3 / (1 + 1/2) = 2`; the other coordinate is fixed.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateASharp_b2 :
    b2.mutateASharp 0 (![2, 3] : Fin 2 → ℚ) = ![1 / 5, 3] ∧
      b2.mutateASharp 1 (![2, 3] : Fin 2 → ℚ) = ![2, 2] := by
  constructor <;> funext a <;> fin_cases a <;>
    simp [Feed.mutateASharp, Feed.monomialPlus, Feed.monomialMinus, b2, Fin.prod_univ_two] <;>
    norm_num

/-- Values (FG (44), the map `μ'_k`): for `b2` at `A = (2, 3)`, `A'_0 = A_0^- / A_0 = 1/2` and
`A'_1 = A_1^- / A_1 = 2/3`; the other coordinate is fixed.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateAPrime_b2 :
    b2.mutateAPrime 0 (![2, 3] : Fin 2 → ℚ) = ![1 / 2, 3] ∧
      b2.mutateAPrime 1 (![2, 3] : Fin 2 → ℚ) = ![2, 2 / 3] := by
  constructor <;> funext a <;> fin_cases a <;>
    simp [Feed.mutateAPrime, Feed.monomialMinus, b2, Fin.prod_univ_two]

/-- Both maps fix every coordinate other than the `k`-th, for every feed.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateASharp_mutateAPrime_apply_of_ne {I : Type} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (i : Feed I) {k a : I} (h : a ≠ k) (x : I → K) :
    i.mutateASharp k x a = x a ∧ i.mutateAPrime k x a = x a :=
  ⟨Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩

/-- The `k`-th coordinates, for every feed: `A_k^♯ = A_k (1 + A_k^+/A_k^-)⁻¹` and
`A'_k = A_k^- / A_k`; in the form `A_k^♯ (A_k^+ + A_k^-) = A_k A_k^-` on points where
`A_k^-` and `A_k^+ + A_k^-` do not vanish.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateASharp_apply_self_mul {I : Type} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (i : Feed I) (k : I) (x : I → K) (h1 : i.monomialMinus k x ≠ 0)
    (h2 : i.monomialPlus k x + i.monomialMinus k x ≠ 0) :
    i.mutateASharp k x k * (i.monomialPlus k x + i.monomialMinus k x) =
      x k * i.monomialMinus k x := by
  rw [Feed.mutateASharp, Function.update_self, show 1 + i.monomialPlus k x / i.monomialMinus k x =
    (i.monomialPlus k x + i.monomialMinus k x) / i.monomialMinus k x by field_simp; ring,
    inv_div, mul_assoc, div_mul_cancel₀ _ h2]

/-- `ε_kk = 0`, by the skew condition and `d_k > 0`. -/
theorem ε_self {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) (k : I) : i.ε k k = 0 :=
  (mul_eq_zero.1 (by linarith [i.skew k k] : i.ε k k * i.d k = 0)).resolve_right (i.d_pos k).ne'

/-- The monomials `A_k^±` do not involve the coordinate `A_k`, as `ε_kk = 0`. -/
theorem monomial_update {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (i : Feed I) (k : I) (x : I → K) (c : K) :
    i.monomialPlus k (Function.update x k c) = i.monomialPlus k x ∧
      i.monomialMinus k (Function.update x k c) = i.monomialMinus k x := by
  constructor <;> refine Finset.prod_congr rfl fun j _ => ?_ <;> by_cases hj : j = k
  · subst hj; simp [ε_self]
  · rw [Function.update_of_ne hj]
  · subst hj; simp [ε_self]
  · rw [Function.update_of_ne hj]

/-- Birationality (FG Lemma 2.12): `μ♯_k` is inverted by `A_k ↦ A_k (1 + p^*X_k)`, where
`p^*X_k = A_k^+ / A_k^-` does not involve `A_k`, the other coordinates being kept. For every feed,
both composites are the identity at the points where `A_k^-` and `A_k^+ + A_k^-` do not vanish.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateASharp_inverse {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (i : Feed I) (k : I) (x : I → K) (h1 : i.monomialMinus k x ≠ 0)
    (h2 : i.monomialPlus k x + i.monomialMinus k x ≠ 0) :
    Function.update (i.mutateASharp k x) k (i.mutateASharp k x k *
        (1 + i.monomialPlus k (i.mutateASharp k x) / i.monomialMinus k (i.mutateASharp k x))) = x ∧
      i.mutateASharp k (Function.update x k
        (x k * (1 + i.monomialPlus k x / i.monomialMinus k x))) = x := by
  have h3 : 1 + i.monomialPlus k x / i.monomialMinus k x ≠ 0 := by
    rw [show 1 + i.monomialPlus k x / i.monomialMinus k x =
      (i.monomialPlus k x + i.monomialMinus k x) / i.monomialMinus k x by field_simp; ring]
    exact div_ne_zero h2 h1
  constructor
  · rw [Feed.mutateASharp, (monomial_update i k x _).1, (monomial_update i k x _).2,
      Function.update_self, Function.update_idem, mul_assoc, inv_mul_cancel₀ h3, mul_one,
      Function.update_eq_self]
  · rw [Feed.mutateASharp, (monomial_update i k x _).1, (monomial_update i k x _).2,
      Function.update_self, Function.update_idem, mul_assoc, mul_inv_cancel₀ h3, mul_one,
      Function.update_eq_self]

/-- Agreement with the map of the torus: at a point `u` of `(Kˣ)^I` where `1 + p^*X_k`, with
`p^*X_k = ∏_j u_j^{ε_kj}` the character, is a unit `w`, the total map gives the point
`(u with u_k w⁻¹ in place of u_k)` of `(Kˣ)^I`, for every feed.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateASharp_units {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (i : Feed I) (k : I) (u : I → Kˣ) (w : Kˣ)
    (hw : (w : K) = 1 + ((∏ j, u j ^ i.ε k j : Kˣ) : K)) :
    i.mutateASharp k (fun j => (u j : K)) =
      fun j => ((Function.update u k (u k * w⁻¹) j : Kˣ) : K) := by
  funext j
  by_cases hj : j = k
  · subst hj
    rw [Feed.mutateASharp, Function.update_self, Function.update_self,
      monomialPlus_div_monomialMinus, Units.val_mul, Units.val_inv_eq_inv_val, hw,
      Units.coe_prod]
    simp only [Units.val_zpow_eq_zpow_val]
  · rw [Feed.mutateASharp, Function.update_of_ne hj, Function.update_of_ne hj]

/-- Non-example (`μ♯_k` is birational, not regular): for `b2` the point `A = (−1, 3)` of the
torus, where `1 + p^*X_1 = 1 + 1/A_0 = 0`, is outside its domain; there the total map returns
`(−1, 0)`, the value `0` of a division by zero, which is no point of the torus.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateASharp_b2_pole : b2.mutateASharp 1 (![-1, 3] : Fin 2 → ℚ) = ![-1, 0] := by
  funext a
  fin_cases a <;>
    simp [Feed.mutateASharp, Feed.monomialPlus, Feed.monomialMinus, b2, Fin.prod_univ_two]

/-- `μ'_k` on the torus: a point `u` of `(Kˣ)^I` goes to the point
`(u with (∏_j u_j^{[−ε_kj]₊}) / u_k in place of u_k)` of `(Kˣ)^I`, and this map of `(Kˣ)^I` is a
bijection, for every feed: it is its own inverse, as `A_k^-` does not involve `A_k`.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem exists_equiv_units_mutateAPrime {I : Type} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (i : Feed I) (k : I) :
    ∃ e : (I → Kˣ) ≃ (I → Kˣ), ∀ u : I → Kˣ,
      (fun j => ((e u j : Kˣ) : K)) = i.mutateAPrime k fun j => (u j : K) := by
  have hp : ∀ (u : I → Kˣ) (c : Kˣ), ∏ j, Function.update u k c j ^ (-i.ε k j).toNat =
      ∏ j, u j ^ (-i.ε k j).toNat := fun u c => Finset.prod_congr rfl fun j _ => by
    by_cases hj : j = k
    · subst hj; simp [ε_self]
    · rw [Function.update_of_ne hj]
  have hf : Function.Involutive fun u : I → Kˣ =>
      Function.update u k ((∏ j, u j ^ (-i.ε k j).toNat) / u k) := fun u => by
    simp only [hp, Function.update_self, Function.update_idem, div_div_cancel,
      Function.update_eq_self]
  refine ⟨hf.toPerm _, fun u => funext fun j => ?_⟩
  rw [Function.Involutive.coe_toPerm, Feed.mutateAPrime]
  by_cases hj : j = k
  · subst hj
    rw [Function.update_self, Function.update_self, Feed.monomialMinus,
      Units.val_div_eq_div_val, Units.coe_prod]
    simp only [Units.val_pow_eq_pow_val]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

/-- Agreement (FG (35) and (44)): the coordinate form is that of the isomorphism of tori induced
by the base change `τ_k : Λ*_{μ_k i} → Λ*_i` of the lattices, for every feed. At the `K`-point
`χ : Λ*_i → Kˣ` of `A_i`, whose coordinates are `A_b = χ(f_b)`, the coordinates
`A'_a = χ(τ_k f'_a)` of its image are the ones `mutateAPrime` gives.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateAPrime_eq_character {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (i : Feed I) (k : I) (χ : i.toFeedLattice.dualLattice →+ Additive Kˣ) (a : I) :
    i.mutateAPrime k (fun b => ((χ (i.toFeedLattice.quasidualBasis b)).toMul : K)) a =
      ((χ (i.basisChangeDual k ((i.mutate k).toFeedLattice.quasidualBasis a))).toMul : K) := by
  rw [Feed.basisChangeDual, Basis.equiv_apply, Equiv.refl_apply, Basis.map_apply,
    dualMutationAut_apply, toFeed_toFeedLattice]
  by_cases h : a = k
  · subst h
    rw [if_pos rfl, map_add, map_neg, map_sum, Feed.mutateAPrime, Function.update_self,
      Feed.monomialMinus]
    simp only [map_zsmul, toMul_add, toMul_neg, toMul_sum, toMul_zsmul, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    rw [inv_mul_eq_div]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Int.toNat_eq_max, zpow_natCast]
  · rw [if_neg h, Feed.mutateAPrime, Function.update_of_ne h]

/-- Characterisation (FG Lemma 2.12): `μ_k = μ'_k ∘ μ♯_k` on `A_i`, for every feed, at every
point where `A_k^-` does not vanish, so on the whole torus.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateA_decomposition {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (i : Feed I) (k : I) (x : I → K) (h1 : i.monomialMinus k x ≠ 0) :
    i.mutateAPrime k (i.mutateASharp k x) = i.mutateACluster k x := by
  rw [Feed.mutateAPrime, Feed.mutateASharp, (monomial_update i k x _).2, Function.update_self,
    Function.update_idem, Feed.mutateACluster]
  congr 1
  show i.monomialMinus k x / (x k * (1 + i.monomialPlus k x / i.monomialMinus k x)⁻¹) =
    (x k)⁻¹ * (i.monomialPlus k x + i.monomialMinus k x)
  rw [div_eq_mul_inv, mul_inv, inv_inv, mul_left_comm,
    show i.monomialMinus k x * (1 + i.monomialPlus k x / i.monomialMinus k x) =
      i.monomialPlus k x + i.monomialMinus k x by field_simp; ring]

/-- Degenerate: outside the torus the total map `mutateAPrime` returns the value `0` of a division
by zero, `A'_k = A_k^- / A_k = 0` where `A_k = 0`, for every feed.
Catalogue: qt-con-decomposition-data-for-the-a-space-mutation-k-and-k-on-coord. -/
theorem mutateAPrime_apply_self_of_eq_zero {I : Type} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (i : Feed I) (k : I) (x : I → K) (h : x k = 0) : i.mutateAPrime k x k = 0 := by
  rw [Feed.mutateAPrime, Function.update_self, h, div_zero]

end ClusterAlgebra.Feed.MutationSanity
