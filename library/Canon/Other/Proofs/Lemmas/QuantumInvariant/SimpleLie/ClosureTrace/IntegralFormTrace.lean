import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.CyclotomicRing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.HalfExchange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenBinomialValues
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredLaurent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.EvenExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.WeylBasis

/-!
# Quantum traces of the integral form

The trace of an element of Lusztig's form over `ℤ[q, q⁻¹]` times an operator with values in
`ℤ[q, q⁻¹]` on the weight spaces is, on Weyl modules, one Laurent polynomial with integer
coefficients at every transcendental parameter: in the bases by global elements it is one over `ℚ`,
and it is integral over `ℤ[q, q⁻¹]` as a lattice is preserved. In lattice bases the integral form
of `U_ℏ` acts through that form at `q = exp (ℏ / 2)`, so the quantum traces of the representations
of dominant weights take it and the even monomials into `ℤ[v, v⁻¹]`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Lemma 8.14 (a).

## Main results

* `Canon.LusztigSpecialisation.exists_laurent_trace_genericAction`: the traces on Weyl modules.
* `Canon.FormalQuantumGroup.IsSimpleLattice.exists_laurent_weightedTrace`: the traces weighted
  on the weight spaces.
* `Canon.FormalQuantumGroup.IsSimpleLattice.rootTrace_mem_range`,
  `rootTrace_evenMonomial_mem_range`: the quantum traces in series in `√ℏ`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.LusztigSpecialisation

open lusztigForm (laurentQ)

/-- An operator given on a basis of weight vectors by scalars of the weights is that scalar on
every vector of a weight. -/
lemma constr_apply_of_mem_weightSpace {I : Type*} {D : CartanDatum I} {k : Type*} [Field k]
    [CharZero k] {ζ : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    {β : Type*} (B : Module.Basis β k V) (wt : β → I → ℤ)
    (hB : ∀ b, B b ∈ weightSpace D ζ V (wt b)) (c : (I → ℤ) → k) {μ : I → ℤ} {x : V}
    (hx : x ∈ weightSpace D ζ V μ) :
    B.constr k (fun b => c (wt b) • B b) x = c μ • x := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l, Finsupp.linearCombination k B l = x := ⟨_, B.linearCombination_repr x⟩
  have hmem : ∀ m : β →₀ k, ∀ (p : Submodule k V), (∀ b ∈ m.support, B b ∈ p) →
      Finsupp.linearCombination k B m ∈ p := fun m p h => by
    rw [Finsupp.linearCombination_apply]
    exact p.sum_mem fun b hb => p.smul_mem _ (h b hb)
  have hrest : Finsupp.linearCombination k B (l.filter fun b => wt b ≠ μ) = 0 := by
    refine Submodule.disjoint_def.1 (iSupIndep_weightSpace (D := D) (ζ := ζ) (V := V) μ) _ ?_
        (hmem _ _ fun b hb => ?_)
    · have e := congrArg (Finsupp.linearCombination k B) (Finsupp.filter_add_filter_not l
        fun b => wt b = μ)
      rw [map_add] at e
      rw [eq_sub_of_add_eq' e]
      refine sub_mem hx (hmem _ _ fun b hb => ?_)
      rw [Finsupp.support_filter, Finset.mem_filter] at hb
      exact hb.2 ▸ hB b
    · rw [Finsupp.support_filter, Finset.mem_filter] at hb
      exact Submodule.mem_iSup_of_mem (wt b) (Submodule.mem_iSup_of_mem hb.2 (hB b))
  have hl : ∀ b ∈ l.support, wt b = μ := fun b hb => by
    by_contra hne
    have := DFunLike.congr_fun (B.linearIndependent (hrest.trans (map_zero _).symm)) b
    rw [Finsupp.filter_apply_pos (fun b => wt b ≠ μ) l hne] at this
    exact Finsupp.mem_support_iff.1 hb this
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_smul, B.constr_basis, hl b hb, smul_comm]

/-- The trace of an element of the form over `ℤ[q, q⁻¹]` times an operator with values in it on
the weight spaces is, on a product of Weyl modules, one Laurent polynomial with integer
coefficients at every transcendental parameter. -/
theorem exists_laurent_trace_genericAction {I : Type*} [Fintype I] {D : CartanDatum I}
    (hD : D.IsFiniteType) {J : Type*} [Fintype J] (g : J → I → ℕ) {u : GenericQuantumGroup D}
    (hu : u ∈ integerForm D) (c : (I → ℤ) → ℤ[T;T⁻¹]) :
    ∃ P : ℤ[T;T⁻¹], ∀ {k : Type} [Field k] [CharZero k] (ζ : kˣ)
      (hζ : Function.Injective (evalLaurent ζ)) (C : Module.End k (∀ j, WeylModule D ζ (g j))),
      (∀ μ, ∀ x ∈ weightSpace D ζ (∀ j, WeylModule D ζ (g j)) μ,
        C x = LaurentPolynomial.eval₂ (Int.castRingHom k) ζ (c μ) • x) →
      LinearMap.trace k (∀ j, WeylModule D ζ (g j)) (genericAction D hζ _ u * C) =
        LaurentPolynomial.eval₂ (Int.castRingHom k) ζ P := by
  classical
  have hq : Function.Injective (evalLaurent (qVar : (RatFunc ℚ)ˣ)) := by
    simpa using evalLaurent_qVar_pow_injective one_pos
  have hfin := fun j => finiteDimensional_weylModule (ζ := (qVar : (RatFunc ℚ)ˣ)) (n := g j) hD
  have : ∀ j, Fintype (weylLabels D (g j)) := fun j =>
    have := Module.Finite.finite_basis (weylGlobalBasis D (qVar : (RatFunc ℚ)ˣ) (g j))
    Fintype.ofFinite _
  obtain ⟨X, hX⟩ := exists_ofForm_matrix (D := D) g
  let u' : lusztigForm D := ⟨u, integerForm_le hu⟩
  let wt : (j : J) × weylLabels D (g j) → I → ℤ := fun b => lusztigForm.labelWeight (g b.1) b.2.1
  have hwt : ∀ {k : Type} [Field k] [CharZero k] (ζ : kˣ) b,
      piGlobalBasis D g ζ b ∈ weightSpace D ζ (∀ j, WeylModule D ζ (g j)) (wt b) :=
    fun {k} _ _ ζ b => mem_weightSpace_pi.2 fun j => by
      obtain ⟨j', b⟩ := b
      rw [Pi.basis_apply]
      rcases eq_or_ne j j' with rfl | h
      · rw [Pi.single_eq_same, weylGlobalBasis_apply]
        exact weylGlobalVector_mem_weightSpace ζ b.1
      · rw [Pi.single_eq_of_ne h]
        exact zero_mem _
  let c' : (j : J) × weylLabels D (g j) → LaurentPolynomial ℚ := fun b =>
    LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℚ)) laurentQ (c (wt b))
  have key : ∀ {k : Type} [Field k] [CharZero k] (ζ : kˣ)
      (hζ : Function.Injective (evalLaurent ζ)) (C : Module.End k (∀ j, WeylModule D ζ (g j))),
      (∀ μ, ∀ x ∈ weightSpace D ζ (∀ j, WeylModule D ζ (g j)) μ,
        C x = LaurentPolynomial.eval₂ (Int.castRingHom k) ζ (c μ) • x) →
      LinearMap.trace k (∀ j, WeylModule D ζ (g j)) (genericAction D hζ _ u * C) =
        evalLaurent ζ (∑ b, c' b * X u' b b) := fun {k} _ _ ζ hζ C hC => by
    rw [LinearMap.trace_eq_matrix_trace k (piGlobalBasis D g ζ), Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.End.mul_apply,
      hC _ _ (hwt ζ b), map_smul,
      show genericAction D hζ _ u (piGlobalBasis D g ζ b) = ofForm D ζ u' • piGlobalBasis D g ζ b
        from genericAction_coe hζ u' _, hX, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_sum_self, map_mul, evalLaurent_eval₂_laurentQ, smul_eq_mul]
  have : FiniteDimensional (RatFunc ℚ) (∀ j, WeylModule D qVar (g j)) := inferInstance
  have hL : IsModuleLattice D hq (∀ j, WeylModule D qVar (g j))
      (weylProductLattice D qVar g qVar) :=
    isModuleLattice_weylProductLattice hq hD (L := 1) (pow_one _)
  obtain ⟨S, hS, hspan, hSw⟩ := hL.generators
  let C₀ : Module.End (RatFunc ℚ) (∀ j, WeylModule D qVar (g j)) :=
    (piGlobalBasis D g (qVar : (RatFunc ℚ)ˣ)).constr (RatFunc ℚ) fun b =>
      LaurentPolynomial.eval₂ (Int.castRingHom _) qVar (c (wt b)) • piGlobalBasis D g qVar b
  have hC₀ : ∀ μ, ∀ x ∈ weightSpace D qVar (∀ j, WeylModule D qVar (g j)) μ,
      C₀ x = LaurentPolynomial.eval₂ (Int.castRingHom _) qVar (c μ) • x := fun μ x hx =>
    constr_apply_of_mem_weightSpace (piGlobalBasis D g qVar) wt (hwt qVar)
      (fun μ => LaurentPolynomial.eval₂ (Int.castRingHom _) qVar (c μ)) hx
  have hmap : ∀ x ∈ weylProductLattice D qVar g qVar, C₀ x ∈ weylProductLattice D qVar g qVar :=
    fun x hx => by
      rw [← hspan] at hx
      induction hx using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨μ, hμ⟩ := hSw a ha
        rw [hC₀ μ a hμ, ← hspan]
        exact Submodule.smul_mem _ (⟨_, c μ, rfl⟩ : laurentSubring (qVar : (RatFunc ℚ)ˣ))
          (Submodule.subset_span ha)
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r a _ ha => rw [Subring.smul_def, map_smul]; exact Submodule.smul_mem _ r ha
  have hint : IsIntegral (laurentSubring (qVar : (RatFunc ℚ)ˣ)) (LinearMap.trace (RatFunc ℚ) _
      (genericAction D hq (∀ j, WeylModule D qVar (g j)) u * C₀)) :=
    isIntegral_trace_of_map_le _ (Submodule.fg_def.2 ⟨S, hS, hspan⟩) hL.span_top
      fun x hx => hL.stable u hu _ (hmap x hx)
  obtain ⟨P, hP⟩ := mem_range_integralLaurentHom_of_isIntegral hint
  rw [key qVar hq C₀ hC₀] at hP
  have hP' : LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℚ)) laurentQ P =
      ∑ b, c' b * X u' b b := hq ((evalLaurent_eval₂_laurentQ P qVar).trans hP)
  exact ⟨P, fun {k} _ _ ζ hζ C hC => by
    rw [key ζ hζ C hC, ← hP', evalLaurent_eval₂_laurentQ]⟩

end Canon.LusztigSpecialisation

namespace Canon.FormalQuantumGroup

open LusztigSpecialisation Matrix PowerSeries

variable {I : Type*} [Fintype I] {k : Type} [Field k] [Algebra ℚ k] [CharZero k]
  {D : CartanDatum I} {d : I → kˣ} {n : ℕ} {Λ : LatticeRep D (1 : k) d n} {l : I → ℕ}
  {top : Fin n}

attribute [local instance] charZero_laurentSeries

/-- The trace of an element of the integral form on the representation of a dominant weight, with
each weight space weighted by a Laurent polynomial, is one in `v` with integer coefficients. -/
theorem IsSimpleLattice.exists_laurent_weightedTrace [DecidableEq I]
    (hΛ : IsSimpleLattice Λ (fun i => (l i : ℤ)) top) {w : List I} (h : IsStandardData D d w)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ integralForm D.a d) (c : (I → ℤ) → ℤ[T;T⁻¹]) :
    ∃ P : ℤ[T;T⁻¹], ∑ a, matrixEntry a a (Λ.toMatrixRep.toHom x) *
        LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries k)) (vParam k) (c (Λ.weight a)) =
      LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries k)) (vParam k) P := by
  classical
  have hd : ∀ i, (d i : k) = D.d i := h.coe_scaling
  have hζ := evalLaurent_genericParam_injective k
  obtain ⟨b, hb⟩ := exists_weylBasis (J := Unit) (fun _ => Λ) (g := fun _ => l)
    (tops := fun _ => top) (fun _ => hΛ) h.isFiniteType
  let φ : GenericQuantumGroup D →+* Matrix (Σ _ : Unit, Fin n) (Σ _ : Unit, Fin n)
      (LaurentSeries k) :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp
      (genericAction D hζ (∀ _ : Unit, WeylModule D (genericParam k) l))
  let ψ : FormalQuantumGroup D.a d →+* Matrix (Σ _ : Unit, Fin n) (Σ _ : Unit, Fin n)
      (LaurentSeries k) :=
    (Matrix.blockDiagonal'RingHom (fun _ : Unit => Fin n) (LaurentSeries k)).comp
      (RingHom.pi fun _ => (laurentMatrix k (Fin n)).comp Λ.toMatrixRep.toHom.toRingHom)
  have hsmul : ∀ (c : RatFunc ℚ) (u : GenericQuantumGroup D),
      φ (c • u) = genericScalar k c • φ u := fun c u => by
    change LinearMap.toMatrixAlgEquiv b (genericAction D hζ _ (c • u)) = _
    rw [genericAction_smul, map_smul]
    rfl
  have hψsmul : ∀ (c : PowerSeries k) (y : FormalQuantumGroup D.a d),
      ψ (c • y) = algebraMap (PowerSeries k) (LaurentSeries k) c • ψ y := fun c y => by
    obtain ⟨y, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) y
    change Matrix.blockDiagonal' (fun _ : Unit => laurentMatrix k (Fin n)
      (Λ.toMatrixRep.toHom (c • FormalQuantumGroup.mk D.a d y))) = _ • Matrix.blockDiagonal'
        (fun _ : Unit => laurentMatrix k (Fin n) (Λ.toMatrixRep.toHom
            (FormalQuantumGroup.mk D.a d y)))
    rw [← mk_scalarSeries_mul, MatrixRep.toHom_mk, MatrixRep.toHom_mk, map_mul,
      HAdic.extend_scalarSeries, laurentMatrix_scalarSeries_mul, ← Matrix.blockDiagonal'_smul]
    rfl
  have hE : ∀ i, φ (QuantumGroup.E i) = ψ (E D.a d i) := fun i => by
    change LinearMap.toMatrix b b _ = _
    rw [hb.toMatrix_E]
    change Matrix.blockDiagonal' (fun _ : Unit => Λ.rep (QuantumGroup.E i)) =
      Matrix.blockDiagonal' (fun _ : Unit => laurentMatrix k (Fin n) (Λ.toMatrixRep.toHom _))
    rw [E, MatrixRep.toHom_mk, HAdic.extend_apply_C, Λ.rep_E]
  have hF : ∀ i, φ (QuantumGroup.F i) = ψ (F D.a d i) := fun i => by
    change LinearMap.toMatrix b b _ = _
    rw [hb.toMatrix_F]
    change Matrix.blockDiagonal' (fun _ : Unit => Λ.rep (QuantumGroup.F i)) =
      Matrix.blockDiagonal' (fun _ : Unit => laurentMatrix k (Fin n) (Λ.toMatrixRep.toHom _))
    rw [F, MatrixRep.toHom_mk, HAdic.extend_apply_C, Λ.rep_F]
  have hv : ∀ z : ℤ, algebraMap (PowerSeries k) (LaurentSeries k)
      ((vParam k ^ z : (PowerSeries k)ˣ) : PowerSeries k) =
        ((genericParam k ^ z : (LaurentSeries k)ˣ) : LaurentSeries k) := fun z => by
    rw [genericParam, laurentParam, mul_one, ← map_zpow]
    rfl
  have hK : ∀ γ, φ (QuantumGroup.K γ) = ψ (K D.a d γ) := fun γ => by
    change LinearMap.toMatrix b b _ = _
    rw [hb.toMatrix_K]
    change Matrix.blockDiagonal' (fun _ : Unit => Λ.rep (QuantumGroup.K γ)) =
      Matrix.blockDiagonal' (fun _ : Unit => laurentMatrix k (Fin n) (Λ.toMatrixRep.toHom _))
    congr 1
    funext _
    refine Matrix.ext fun a c => ?_
    rw [laurentMatrix_apply, Λ.toHom_K hd, Λ.rep_K, Matrix.diagonal_apply]
    split_ifs
    · rw [QuantumGroup.formalExp_intCast_mul]
      exact (hv _).symm
    · simp
  have hscalar : ∀ z : ℤ, φ (((qVar ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) • 1) =
      ψ (((vParam k ^ z : (PowerSeries k)ˣ) : PowerSeries k) • 1) := fun z => by
    rw [hsmul, hψsmul, map_one, map_one, hv,
      show genericScalar k ((qVar ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) = _ from map_qVar_zpow hζ z]
  have hS : x ∈ ((integerForm D).map φ).comap ψ := by
    refine map_mem_of_mem_integralForm (RingHom.id (FormalQuantumGroup D.a d))
      (((integerForm D).map φ).comap ψ) (fun i m => ?_) (fun i m => ?_)
      (fun γ => Subring.mem_map.2 ⟨_, K_mem_integerForm γ, hK γ⟩)
      (fun z => Subring.mem_map.2 ⟨_, qVar_zpow_smul_mem_integerForm z (one_mem _), hscalar z⟩) hx
    · refine Subring.mem_map.2 ⟨_, dividedE_mem_integerForm i m, ?_⟩
      rw [RingHom.id_apply, QuantumGroup.dividedE, hsmul, map_pow, hE,
        genericScalar_inv_qFactorial hd, dividedE, hψsmul, map_pow]
    · refine Subring.mem_map.2 ⟨_, dividedF_mem_integerForm i m, ?_⟩
      rw [RingHom.id_apply, QuantumGroup.dividedF, hsmul, map_pow, hF,
        genericScalar_inv_qFactorial hd, dividedF, hψsmul, map_pow]
  obtain ⟨u, hu, huψ⟩ := hS
  obtain ⟨P, hP⟩ := exists_laurent_trace_genericAction h.isFiniteType (fun _ : Unit => l) hu c
  refine ⟨P, IsFractionRing.injective (PowerSeries k) (LaurentSeries k) ?_⟩
  have heval : ∀ Q : ℤ[T;T⁻¹], algebraMap (PowerSeries k) (LaurentSeries k)
      (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries k)) (vParam k) Q) =
        LaurentPolynomial.eval₂ (Int.castRingHom (LaurentSeries k)) (genericParam k) Q :=
            fun Q => by
    induction Q using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T m a => simp only [map_mul, LaurentPolynomial.eval₂_T,
        eq_intCast, map_intCast, hv]
  let cw : (I → ℤ) → LaurentSeries k := fun μ =>
    LaurentPolynomial.eval₂ (Int.castRingHom (LaurentSeries k)) (genericParam k) (c μ)
  let C := b.constr (LaurentSeries k) fun p => cw (Λ.weight p.2) • b p
  have hC : ∀ μ, ∀ y ∈ LusztigSpecialisation.weightSpace D (genericParam k)
      (∀ _ : Unit, WeylModule D (genericParam k) l) μ, C y = cw μ • y := fun μ y hy =>
    constr_apply_of_mem_weightSpace b (fun p => Λ.weight p.2) hb.mem_weightSpace cw hy
  rw [heval, map_sum, ← hP (genericParam k) hζ C hC,
    LinearMap.trace_eq_matrix_trace (LaurentSeries k) b, Matrix.trace, Fintype.sum_sigma,
    Fintype.sum_unique (ι := Unit)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, heval, Matrix.diag_apply, LinearMap.toMatrix_apply, Module.End.mul_apply,
    show C (b ⟨default, a⟩) = cw (Λ.weight a) • b ⟨default, a⟩ from b.constr_basis _ _ _,
    map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  rw [← LinearMap.toMatrix_apply b b]
  refine Eq.trans ?_ (congrFun (congrFun huψ.symm ⟨default, a⟩) ⟨default, a⟩)
  exact (Matrix.blockDiagonal'_apply_eq (fun _ : Unit => laurentMatrix k (Fin n)
      (Λ.toMatrixRep.toHom x))
    default a a).symm

/-- The quantum traces of the representations of dominant weights take the integral form into
`ℤ[v, v⁻¹]`. -/
theorem IsSimpleLattice.rootTrace_mem_range [DecidableEq I] {d : I → ℂˣ} {n : ℕ}
    {Λ : LatticeRep D (1 : ℂ) d n} {l : I → ℕ} {top : Fin n}
    (hΛ : IsSimpleLattice Λ (fun i => (l i : ℤ)) top) {w : List I} (h : IsStandardData D d w)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ integralForm D.a d) :
    Λ.toMatrixRep.rootTrace w (rootLeg D.a d 0 x) ∈ parameterHom.range := by
  obtain ⟨P, hP⟩ := hΛ.exists_laurent_weightedTrace h
    (mul_mem (K_mem_integralForm (-∑ r, D.wordRoot w r)) hx) fun _ => 1
  refine ⟨P, ?_⟩
  rw [MatrixRep.rootTrace_rootLeg, MatrixRep.balancedTrace_apply, mk_balancedSeries_one]
  simp only [map_one, mul_one] at hP
  rw [hP]
  rfl

/-- The quantum traces of the representations of dominant weights take the even monomials into
`ℤ[v, v⁻¹]`: the binomials act on the weight spaces by their values. -/
theorem IsSimpleLattice.rootTrace_evenMonomial_mem_range [DecidableEq I] {d : I → ℂˣ} {n : ℕ}
    {Λ : LatticeRep D (1 : ℂ) d n} {l : I → ℕ} {top : Fin n}
    (hΛ : IsSimpleLattice Λ (fun i => (l i : ℤ)) top) {w : List I} (h : IsStandardData D d w)
    (J : PBWIndex w) :
    Λ.toMatrixRep.rootTrace w (rootLeg D.a d 0 (evenMonomial D d w J)) ∈ parameterHom.range := by
  classical
  have hc : ∀ μ : I → ℤ, ∃ c : ℤ[T;T⁻¹],
      formalParameterHom c = ∏ i, evenBinomialValue (D.d i) (J.2.1 i) (μ i) := fun μ =>
    prod_mem (S := formalParameterHom.range)
      (fun i _ => evenBinomial_value_mem (D.d_pos i).ne' (J.2.1 i) (μ i))
  choose c hc using hc
  have hm := fun m q : Fin w.length → ℕ =>
    pbwMonomial_zero_mem_integralForm (d := d) h.isFiniteType h.coe_scaling m q
  obtain ⟨P, hP⟩ := hΛ.exists_laurent_weightedTrace h (mul_mem (mul_mem (hm 0 J.2.2)
    (K_mem_integralForm (-∑ r, D.wordRoot w r))) (hm J.1 0)) c
  refine ⟨P, ?_⟩
  rw [MatrixRep.rootTrace_rootLeg, MatrixRep.balancedTrace_apply, mk_balancedSeries_one,
    evenMonomial]
  set F' := pbwMonomial D d w J.1 0 0
  set E' := pbwMonomial D d w 0 0 J.2.2
  set K' := K D.a d (-∑ r, D.wordRoot w r)
  set Q := evenCartanMonomial D.a d (Matrix.diagonal fun i => (d i : ℂ)) J.2.1 with hQ
  rw [show K' * (F' * Q * E') = K' * F' * (Q * E') by simp only [mul_assoc], map_mul,
    MatrixRep.sum_matrixEntry_mul_comm, ← map_mul,
    show Q * E' * (K' * F') = Q * (E' * K' * F') by simp only [mul_assoc], map_mul, hQ,
    Λ.toHom_evenCartanMonomial h.coe_scaling]
  refine congrArg (HAdic.squareParameter (k := ℂ)) (hP.symm.trans ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matrixEntry_mul, Finset.sum_eq_single a (fun e _ hea => ?_) (by simp), mul_comm]
  · congr 1
    rw [show LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ)) (vParam ℂ) (c (Λ.weight a)) =
      formalParameterHom (c (Λ.weight a)) from rfl, hc]
    have hdiag : ∀ u : PowerSeries (Fin n → ℂ),
        matrixEntry a a (mapAlgHom (Matrix.diagonalAlgHom ℂ) u) =
          mapAlgHom (Pi.evalAlgHom ℂ (fun _ : Fin n => ℂ) a) u := fun u =>
      PowerSeries.ext fun p => by simp [coeff_matrixEntry, mapAlgHom_apply]
    rw [hdiag, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mapAlgHom_evenCartanSeries, Pi.evalAlgHom_apply]
  · rw [show matrixEntry a e (mapAlgHom (Matrix.diagonalAlgHom ℂ : (Fin n → ℂ) →ₐ[ℂ] _) _) = 0 from
      PowerSeries.ext fun p => by
        simp [coeff_matrixEntry, mapAlgHom_apply, Matrix.diagonal_apply_ne' _ hea], zero_mul]

end Canon.FormalQuantumGroup

end
