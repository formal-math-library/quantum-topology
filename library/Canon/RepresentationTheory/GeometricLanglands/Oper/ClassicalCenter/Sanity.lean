import Canon.Lemmas.ComplementaryLemmas.Oper.LocalCochain
import Canon.Lemmas.ComplementaryLemmas.Oper.LocalCochainGrading
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Wakimoto.Sanity
import Canon.RepresentationTheory.GeometricLanglands.Oper.ClassicalCenter

open scoped PowerSeries TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.ClassicalCenterSanity

section Jet

variable {k : Type*} [CommRing k]

/-- `derivationOfLinearMap f` extends `f`.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
theorem derivationOfLinearMap_ι {M : Type*} [AddCommGroup M] [Module k M] (f : M →ₗ[k] M) (m : M) :
    SymmetricAlgebra.derivationOfLinearMap f (SymmetricAlgebra.ι k M m) =
      SymmetricAlgebra.ι k M (f m) := by
  simp [SymmetricAlgebra.derivationOfLinearMap]

/-- The jet coefficients are the generators `x_{r,n}`.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
theorem coeff_jetSeries {R : Type*} [CommRing R] [Algebra k R] (r : R) (n : ℕ) :
    PowerSeries.coeff n (Algebra.jetSeries k R r) =
      Ideal.Quotient.mk (Algebra.jetRelations k R) (MvPolynomial.X (r, n)) := by
  show PowerSeries.coeff n (PowerSeries.map (Ideal.Quotient.mk (Algebra.jetRelations k R))
    (Algebra.genericJet k R r)) = _
  simp [Algebra.genericJet, PowerSeries.coeff_map]

/-- The `Der O`-action on a generator `x_{r,n}`.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
theorem derivation_mk_X {R : Type*} [CommRing R] [Algebra k R] (A : Derivation k R R)
    (ξ : Derivation k k⟦X⟧ k⟦X⟧) (r : R) (n : ℕ) :
    Algebra.JetAlgebra.derivation A ξ
        (Ideal.Quotient.mk (Algebra.jetRelations k R) (MvPolynomial.X (r, n))) =
      Ideal.Quotient.mk (Algebra.jetRelations k R) (PowerSeries.coeff n
        (PowerSeries.map (MvPolynomial.C : k →+* MvPolynomial (R × ℕ) k)
            (PowerSeries.derivative k (ξ PowerSeries.X)) * Algebra.genericJet k R (A r) -
          PowerSeries.map (MvPolynomial.C : k →+* MvPolynomial (R × ℕ) k) (ξ PowerSeries.X) *
            PowerSeries.derivative _ (Algebra.genericJet k R r))) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k]
  simp only [Algebra.JetAlgebra.derivation, Derivation.liftOfRightInverse_apply,
    MvPolynomial.mkDerivation_X]

/-- Test (translation): `∂_t` sends the constant coefficient `x_{P,0}` of the jet of an invariant
to `-x_{P,1}`, i.e. `∂_t · P(t) = -∂_t P(t)`. Fails for the reparametrisation term with the
opposite sign and for an action forgetting it.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
theorem derivative_coeff_zero (g : Type*) [LieRing g] [LieAlgebra k g] (P : symInvariants k g) :
    classicalFeiginFrenkelDerivation k g (PowerSeries.derivative k)
        (PowerSeries.coeff 0 (Algebra.jetSeries k _ P)) =
      -PowerSeries.coeff 1 (Algebra.jetSeries k _ P) := by
  have hd : PowerSeries.constantCoeff (PowerSeries.derivative _
      (PowerSeries.mk fun n ↦ (MvPolynomial.X (P, n) : MvPolynomial (symInvariants k g × ℕ) k))) =
        MvPolynomial.X (P, 1) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]; simp
  rw [coeff_jetSeries, coeff_jetSeries, classicalFeiginFrenkelDerivation, derivation_mk_X]
  simp [Algebra.genericJet, hd]

/-- Test (weight of a `1`-differential): for abelian `𝔤` and `x ∈ 𝔤` (an invariant of degree
`1`), `t∂_t` acts on `x_{x,0}` by `-1 = -(0 + deg x)`. Fails when `G_m` acts along the grading
(`+1`) or not at all (`0`).
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
theorem eulerVectorField_coeff_zero (g : Type*) [LieRing g] [LieAlgebra k g] [IsLieAbelian g]
    (x : g) :
    let P : symInvariants k g := ⟨SymmetricAlgebra.ι k g x, fun y ↦ by
      rw [derivationOfLinearMap_ι]; simp [trivial_lie_zero]⟩
    classicalFeiginFrenkelDerivation k g ((PowerSeries.X : k⟦X⟧) • PowerSeries.derivative k)
        (PowerSeries.coeff 0 (Algebra.jetSeries k _ P)) =
      -PowerSeries.coeff 0 (Algebra.jetSeries k _ P) := by
  intro P
  have hA : symInvariantsWeight k g P = -P := Subtype.ext <|
    show -SymmetricAlgebra.derivationOfLinearMap LinearMap.id (SymmetricAlgebra.ι k g x) =
      -SymmetricAlgebra.ι k g x by rw [derivationOfLinearMap_ι]; rfl
  have hneg := congrArg (PowerSeries.coeff 0) (map_neg (Algebra.jetSeries k (symInvariants k g)) P)
  rw [coeff_jetSeries, map_neg, coeff_jetSeries] at hneg
  rw [coeff_jetSeries, classicalFeiginFrenkelDerivation, derivation_mk_X, hA, ← hneg]
  simp [Algebra.genericJet, Derivation.smul_apply]

/-- Degenerate (jets of a point are a point): `J(k)` is spanned by the constants. Fails without
the relation `x(c) = c`.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
theorem jetAlgebra_self_surjective :
    Function.Surjective (algebraMap k (Algebra.JetAlgebra k k)) := by
  have hX (r : k) (n : ℕ) : ∃ a, algebraMap k (Algebra.JetAlgebra k k) a =
      Ideal.Quotient.mk (Algebra.jetRelations k k) (MvPolynomial.X (r, n)) := by
    have := congrArg (PowerSeries.coeff n) ((Algebra.jetSeries k k).commutes r)
    rw [Algebra.algebraMap_self, RingHom.id_apply, coeff_jetSeries, PowerSeries.algebraMap_apply,
      PowerSeries.coeff_C] at this
    refine ⟨if n = 0 then r else 0, ?_⟩
    rw [this]; split_ifs <;> simp
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, rfl⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hX i.1 i.2
    exact ⟨a * b, by rw [map_mul, map_mul, ha, hb]⟩

/-- Non-instance: `ι(E₁₂) ∈ Sym 𝔤𝔩₂` is not invariant (`ad E₁₁ E₁₂ = E₁₂`). Fails for the
invariants of the trivial action.
Catalogue: rt-def-aut-o-algebra-z-cl-g. -/
theorem not_mem_symInvariants :
    SymmetricAlgebra.ι ℚ (Matrix (Fin 2) (Fin 2) ℚ) !![0, 1; 0, 0] ∉
      symInvariants ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  let f : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ :=
    { toFun A := A 0 1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have h1 := congrArg (SymmetricAlgebra.lift f) (h !![1, 0; 0, 0])
  rw [derivationOfLinearMap_ι, SymmetricAlgebra.lift_ι_apply, map_zero] at h1
  simp [f, LieRing.of_associative_ring_bracket, LinearMap.coe_mk] at h1
  change (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 at h1
  simp at h1

end Jet

section Weights

open ComplementaryLemmas

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] (H : LieSubalgebra k g)
  {σ : Type*} (rt : σ → Module.Dual k H)

variable (k g) in
/-- `∫ p dz` for a polynomial `p` in the `a*_{α,n≤0}`, a local `0`-cochain.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
noncomputable def integral (p : JetSpace.coordinateRing k σ) : LocalCochain k g σ 0 :=
  Submodule.Quotient.mk (p ⊗ₜ exteriorPower.ιMulti k 0 Fin.elim0)

variable (k g) in
/-- The coefficient of `a*_{α,0}` in `p`, as a linear form of `∫ p dz`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
noncomputable def linearTerm (α : σ) : LocalCochain k g σ 0 →ₗ[k] k :=
  Submodule.liftQ _ (MvPolynomial.lcoeff k (Finsupp.single (α, 0) 1) ∘ₗ
    AlternatingMap.constLinearEquivOfIsEmpty.symm.toLinearMap ∘ₗ chevalleyCochainMap k g _ 0)
    fun _ hx ↦ (coeff_chevalleyCochainMap_zero α hx :)

/-- The value of `linearTerm`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem linearTerm_mk (α : σ) (p : JetSpace.coordinateRing k σ) (v : Fin 0 → ℕ →₀ Module.Dual k g) :
    linearTerm k g α (Submodule.Quotient.mk (p ⊗ₜ exteriorPower.ιMulti k 0 v)) =
      MvPolynomial.coeff (Finsupp.single (α, 0) 1) p := by
  rw [Subsingleton.elim v Fin.elim0]
  exact congrArg (MvPolynomial.coeff _) (chevalleyCochainMap_elim0 (g := g) p 0)

/-- The integral of a total derivative vanishes, `∫ ∂_z p(z) dz = 0`. Fails when the
cochains are not taken modulo the image of `T`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem integral_translation (p : JetSpace.coordinateRing k σ) :
    (Submodule.Quotient.mk (JetSpace.translation k σ p ⊗ₜ exteriorPower.ιMulti k 0 Fin.elim0) :
      LocalCochain k g σ 0) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  refine Submodule.mem_comap.2 (Submodule.mem_sup_left
    ⟨p ⊗ₜ exteriorPower.ιMulti k 0 Fin.elim0, AlternatingMap.ext fun v ↦ ?_⟩)
  rw [chevalleyCochainMap_elim0]
  simp [JetSpace.superderivation, LieModule.Cohomology.cochainDerivation,
    chevalleyCochainMap_elim0]

/-- Degenerate: the integral `∫ |0⟩ dz` of a constant vanishes.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem integral_one : integral k g (1 : JetSpace.coordinateRing k σ) = 0 := by
  rw [integral, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_comap.2 (Submodule.mem_sup_right (Submodule.subset_span
    ⟨rfl, fun v ↦ chevalleyCochainMap_elim0 _ v⟩))

/-- `∫ a*_{α,-n} dz` has weight `-α`. Fails for `wt a* = +α`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem aStar_mem (α : σ) (n : ℕ) :
    integral k g (MvPolynomial.X (α, n)) ∈ localCochainWeightSpace H rt 0 (-rt α) :=
  Submodule.subset_span ⟨_, -rt α, Fin.elim0, Fin.elim0, Fin.elim0,
    MvPolynomial.isWeightedHomogeneous_X k _ _, fun j ↦ j.elim0, by simp, by
      rw [integral]; congr! 3⟩

/-- Non-example: `∫ a*_{α,0} dz` has no other weight than `-α`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem eq_neg_of_aStar_mem [Nontrivial k] (α : σ) (β : Module.Dual k H)
    (h : integral k g (MvPolynomial.X (α, 0)) ∈ localCochainWeightSpace H rt 0 β) : β = -rt α := by
  by_contra hβ
  suffices h0 : localCochainWeightSpace H rt 0 β ≤ LinearMap.ker (linearTerm k g α) by
    have := linearTerm_mk (g := g) α (MvPolynomial.X (α, 0) : JetSpace.coordinateRing k σ) Fin.elim0
    classical
    rw [MvPolynomial.coeff_X, if_pos rfl] at this
    exact one_ne_zero (this.symm.trans (h0 h))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, δ, n, φ, γ, hp, -, hδ, rfl⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hδ
  refine (linearTerm_mk α p _).trans (by_contra fun hd ↦ hβ ?_)
  rw [← hδ, ← hp hd, Finsupp.weight_single, one_smul]

/-- There are local functionals of weight `-α` for `α ≠ 0`: the class of `∫ a*_{α,0} dz` is not `0`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem localCochainWeightSpace_ne_bot [Nontrivial k] (α : σ) (hα : rt α ≠ 0) :
    localCochainWeightSpace (g := g) H rt 0 (-rt α) ≠ ⊥ := fun h ↦ by
  have h0 := aStar_mem H rt α 0
  rw [h, Submodule.mem_bot] at h0
  exact hα (neg_eq_zero.1 (eq_neg_of_aStar_mem H rt α 0 (h0 ▸ zero_mem _)).symm)

/-- Characterisation: the weights of local `0`-cochains are sums of negative roots, since `M_{𝔤,+}`
has no elements of other weights. Fails when the variables `a_{α,n<0}` of weight `α`, which stand
for vector fields, are allowed beside the coordinates `a*_{α,n≤0}`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem localCochainWeightSpace_eq_bot (β : Module.Dual k H)
    (hβ : β ∉ AddSubmonoid.closure (Set.range (-rt ·))) :
    localCochainWeightSpace H rt 0 β = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨p, δ, n, φ, γ, hp, -, hδ, rfl⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hδ
  suffices p = 0 by rw [this, TensorProduct.zero_tmul, Submodule.Quotient.mk_zero]
  ext d
  by_contra hd
  refine hβ (hδ ▸ hp hd ▸ ?_)
  rw [Finsupp.weight_apply]
  exact sum_mem fun q _ ↦ nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self q.1)) _

/-- `∫ ψ*_{φ,-n} dz` has weight `γ` for `φ ∈ 𝔤*_γ`, the coadjoint weight space.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem ghost_mem (φ : Module.Dual k g) (γ : Module.Dual k H)
    (hφ : φ ∈ LieModule.weightSpace (Module.Dual k g) (γ : H → k)) (n : ℕ) :
    (Submodule.Quotient.mk (1 ⊗ₜ exteriorPower.ιMulti k 1 fun _ ↦ Finsupp.single n φ) :
      LocalCochain k g σ 1) ∈ localCochainWeightSpace H rt 1 γ :=
  Submodule.subset_span ⟨_, 0, fun _ ↦ n, fun _ ↦ φ, fun _ ↦ γ,
    MvPolynomial.isWeightedHomogeneous_one k _, fun _ ↦ hφ, by simp, rfl⟩

/-- For `φ ∈ 𝔤*_γ` the weight of `∫ a*_{α,-m} ψ*_{φ,-n} dz` is `γ - α`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem aStar_ghost_mem (α : σ) (φ : Module.Dual k g) (β γ : Module.Dual k H)
    (hφ : φ ∈ LieModule.weightSpace (Module.Dual k g) (γ : H → k)) (hβ : γ - rt α = β) (m n : ℕ) :
    (Submodule.Quotient.mk (MvPolynomial.X (α, m) ⊗ₜ exteriorPower.ιMulti k 1
      fun _ ↦ Finsupp.single n φ) : LocalCochain k g σ 1) ∈ localCochainWeightSpace H rt 1 β :=
  Submodule.subset_span ⟨_, -rt α, fun _ ↦ n, fun _ ↦ φ, fun _ ↦ γ,
    MvPolynomial.isWeightedHomogeneous_X k _ _, fun _ ↦ hφ, by simp [neg_add_eq_sub, hβ], rfl⟩

/-- The weight spaces are a gradation: over a field they are independent, and they span the local
cochains when `𝔤*` is the sum of its weight spaces, as it is for a semisimple `𝔤`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem localCochainWeightSpace_gradation {k g σ : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    (H : LieSubalgebra k g) (rt : σ → Module.Dual k H) (i : ℕ) :
    iSupIndep (localCochainWeightSpace (g := g) H rt i) ∧ (⨆ γ : Module.Dual k H,
      (LieModule.weightSpace (Module.Dual k g) (γ : H → k)).toSubmodule = ⊤ →
        ⨆ β, localCochainWeightSpace (g := g) H rt i β = ⊤) :=
  localCochain_gradation H rt i fun _ ↦ rfl

end Weights

section SlTwo

open ComplementaryLemmas KacMoodyWakimotoSanity

/-- The positive root `α(diag(a, -a)) = 2a` of `𝔰𝔩₂`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
noncomputable def slTwoRoot : Module.Dual ℚ slTwoCartan :=
  (2 : ℚ) • slEntry 0 0 ∘ₗ slTwoCartan.toSubmodule.subtype

/-- `α ≠ 0`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem slTwoRoot_ne_zero : slTwoRoot ≠ 0 := fun h ↦ by
  have h2 : (2 : ℚ) * 1 = 0 := LinearMap.congr_fun h slTwoCartanH
  norm_num at h2

/-- The coefficient of `f` in `b e + a h + c f`, the linear form `ψ*_f`, has weight `α`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem slEntry_mem_weightSpace :
    slEntry 1 0 ∈ LieModule.weightSpace (Module.Dual ℚ SlTwo) (slTwoRoot : slTwoCartan → ℚ) := by
  refine (LieModule.mem_weightSpace _ _).2 fun h ↦ LinearMap.ext fun x ↦ ?_
  rw [LieSubalgebra.coe_bracket_of_module, Module.Dual.lie_apply, slEntry_lie, Fin.sum_univ_two,
    h.2.2, slEntry_one_one]
  change _ = 2 * slEntry 0 0 (h : SlTwo) * slEntry 1 0 x
  ring

/-- Real example, `𝔤 = 𝔰𝔩₂` with its positive root `α`: some local functional of weight `-α`, namely
`∫ a*_{α,0} dz`, is not zero.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem slTwo_ne_bot : localCochainWeightSpace (g := SlTwo) slTwoCartan
    (fun _ : Unit ↦ slTwoRoot) 0 (-slTwoRoot) ≠ ⊥ :=
  localCochainWeightSpace_ne_bot slTwoCartan (fun _ : Unit ↦ slTwoRoot) () slTwoRoot_ne_zero

/-- Real example: for `𝔤 = 𝔰𝔩₂` the local `1`-cochain `∫ a*_{α,0} ψ*_{f,0} dz` has weight `0`, where
`f` has weight `-α`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem slTwo_mem : (Submodule.Quotient.mk (MvPolynomial.X ((), 0) ⊗ₜ exteriorPower.ιMulti ℚ 1
    fun _ ↦ Finsupp.single 0 (slEntry 1 0)) : LocalCochain ℚ SlTwo Unit 1) ∈
      localCochainWeightSpace slTwoCartan (fun _ ↦ slTwoRoot) 1 0 :=
  aStar_ghost_mem slTwoCartan (fun _ ↦ slTwoRoot) () _ 0 slTwoRoot slEntry_mem_weightSpace
    (sub_self _) 0 0

/-- The linear forms on `𝔰𝔩₂` are sums of weight vectors: the entry `(i, j)` has the weight
`diag(a₀, a₁) ↦ a_j - a_i`.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem slTwo_iSup_weightSpace : ⨆ γ : Module.Dual ℚ slTwoCartan,
    (LieModule.weightSpace (Module.Dual ℚ SlTwo) (γ : slTwoCartan → ℚ)).toSubmodule = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun φ ↦ ?_
  have h (i j : Fin 2) : slEntry i j ∈ ⨆ γ : Module.Dual ℚ slTwoCartan,
      (LieModule.weightSpace (Module.Dual ℚ SlTwo) (γ : slTwoCartan → ℚ)).toSubmodule := by
    refine Submodule.mem_iSup_of_mem
      ((slEntry j j - slEntry i i) ∘ₗ slTwoCartan.toSubmodule.subtype)
      ((LieModule.mem_weightSpace _ _).2 fun h ↦ LinearMap.ext fun x ↦ ?_)
    change -slEntry i j ⁅(h : SlTwo), x⁆ =
      (slEntry j j (h : SlTwo) - slEntry i i (h : SlTwo)) * slEntry i j x
    have h01 := h.2.1
    have h10 := h.2.2
    rw [slEntry_lie]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, h01, h10] <;> ring
  let e : SlTwo := ⟨!![0, 1; 0, 0], by
    simp [SpecialLinear.sl, LinearMap.mem_ker, Matrix.trace_fin_two]⟩
  let f : SlTwo := ⟨!![0, 0; 1, 0], by
    simp [SpecialLinear.sl, LinearMap.mem_ker, Matrix.trace_fin_two]⟩
  have hφ : φ = φ e • slEntry 0 1 + φ slTwoH • slEntry 0 0 + φ f • slEntry 1 0 := by
    ext x
    have hx : x = slEntry 0 1 x • e + slEntry 0 0 x • slTwoH + slEntry 1 0 x • f := by
      have h11 := slEntry_one_one x
      simp only [slEntry_apply] at h11
      refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      fin_cases i <;> fin_cases j <;> simp [slTwoH, slEntry_apply, e, f, h11]
    conv_lhs => rw [hx]
    simp [mul_comm]
  rw [hφ]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (h 0 1)) (Submodule.smul_mem _ _ (h 0 0)))
    (Submodule.smul_mem _ _ (h 1 0))

open Classical in
/-- Real example: for `𝔤 = 𝔰𝔩₂` the local cochains are the direct sum of their weight spaces.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem slTwo_isInternal (i : ℕ) : DirectSum.IsInternal
    (localCochainWeightSpace (g := SlTwo) slTwoCartan (fun _ : Unit ↦ slTwoRoot) i) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ((localCochainWeightSpace_gradation _ _ i).imp_right fun h ↦ h slTwo_iSup_weightSpace)

end SlTwo

/-- Test (`wt ψ*_a = -wt J^a`): a coadjoint weight vector `φ ∈ 𝔤*_γ` (Mathlib's
`LieModule.weightSpace` of `𝔤*`) that is nonzero on an `ad 𝔥`-eigenvector `x` of weight `α` has
`γ = -α`. Fails for the coadjoint sign flipped.
Catalogue: rt-con-weight-gradation-root-lattice-local-cochain-complex-c-loc. -/
theorem dualWeightSpace_eq_neg {k : Type*} [Field k] {g : Type*} [LieRing g] [LieAlgebra k g]
    (H : LieSubalgebra k g) (x : g) (α γ : Module.Dual k H) (hx : ∀ h : H, ⁅(h : g), x⁆ = α h • x)
    (φ : Module.Dual k g) (hφ : φ ∈ LieModule.weightSpace (Module.Dual k g) (γ : H → k))
    (h0 : φ x ≠ 0) : γ = -α := by
  ext h
  have h1 : φ ⁅(h : g), x⁆ = -(γ h * φ x) := by
    have := LinearMap.congr_fun ((LieModule.mem_weightSpace _ _).1 hφ h) x
    rw [LinearMap.smul_apply, smul_eq_mul, LieSubalgebra.coe_bracket_of_module,
      Module.Dual.lie_apply] at this
    rw [← this, neg_neg]
  rw [hx h, map_smul, smul_eq_mul] at h1
  have h2 : (α h + γ h) * φ x = 0 := by linear_combination h1
  rw [LinearMap.neg_apply]
  linear_combination (mul_eq_zero.1 h2).resolve_right h0

end LieAlgebra.ClassicalCenterSanity
