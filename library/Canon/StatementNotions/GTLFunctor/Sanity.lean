/-
Tests of the functor of Gautam and Toledano Laredo.
-/
import Canon.Lemmas.FurtherTheory.GTLFunctor.HighestWeight
import Canon.Lemmas.FurtherTheory.GTLFunctor.Rigidity
import Canon.Lemmas.StatementNotions.MeromorphicTensor.FunctorExamples
import Canon.Lemmas.StatementNotions.MeromorphicTensor.Scalars
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ShiftMaps
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo.Sanity
import Canon.StatementNotions.GTLFunctor
import Canon.StatementNotions.ShiftAutomorphism.Sanity

/-!
# Tests of the functor of Gautam and Toledano Laredo

The functor exists exactly for the parameters and constants of the source.  The constants determine
it up to one isomorphism, and other constants only change the identifications.  It is faithful,
additive and exact, and exponentiates the roots of Drinfeld polynomials.  On the evaluation module
at `a` of the Yangian of `sl(2)` the operators are computed: with the constants `Γ(ħ)` its image is
the evaluation module at `exp(2πia)`.  Followed by a rotation it is no longer such a functor.
-/

noncomputable section

namespace StatementNotions.GTLFunctor

open CategoryTheory MeromorphicTensor QuantumGroup FurtherProofs.GautamToledanoLaredo
open scoped ModuleCat

variable {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ} {c : Bool → I → ℂ}
  {Φ Φ' : ObjectProperty.FullSubcategory
    (fun V : ModuleCat.{0} (Yangian C ħ) => Yangian.IsNonCongruentModule C ħ V) ⥤
      ModuleCat.{0} (QuantumAffine C q)}
  {g : ∀ V, V.obj ≃ₗ[ℂ] Φ.obj V} {g' : ∀ V, V.obj ≃ₗ[ℂ] Φ'.obj V}

/-! ### Existence and uniqueness -/

/-- **Example.** The functor exists exactly when `ħ` is not rational, `q = exp(πiħ)` and
`c_i^+ c_i^- = d_i Γ(ħ d_i)²` for all `i`. -/
theorem exists_isGTLFunctor_iff [Fintype I] :
    (∃ (Φ : ObjectProperty.FullSubcategory
        (fun V : ModuleCat.{0} (Yangian C ħ) => Yangian.IsNonCongruentModule C ħ V) ⥤
          ModuleCat.{0} (QuantumAffine C q))
      (g : ∀ V, V.obj ≃ₗ[ℂ] Φ.obj V), IsGTLFunctor C ħ c g) ↔
    (∀ r : ℚ, ħ ≠ r) ∧ (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ) ∧
      ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2 := by
  refine ⟨fun ⟨Φ, g, h⟩ => ?_, fun ⟨hħ, hq, hc⟩ => ?_⟩
  · have h0 : Yangian.IsNonCongruentModule C ħ PUnit.{1} := ⟨inferInstance, fun s i x hx => by
      rw [Yangian.xPoles, show (fun r => ħ • Yangian.xOp C ħ PUnit.{1} s i r) = fun _ => 0 from
        funext fun r => LinearMap.ext fun _ => rfl, RationalSeries.poles_zero] at hx
      exact hx.elim⟩
    obtain ⟨M, -⟩ := exists_linearEquiv_obj h0
    exact ⟨(h.isGTLAction M).irrational, (h.isGTLAction M).q_eq, (h.isGTLAction M).const⟩
  · obtain ⟨Φ, g, h₁, h₂⟩ := exists_functor_isGTLAction hq hħ hc
    exact ⟨Φ, g, h₁, fun {V W} => h₂ V W⟩

/-- The functor does not change maps. -/
theorem map_apply (h : IsGTLFunctor C ħ c g) {V W} (f : V ⟶ W) (v : V.obj) :
    Φ.map f (g V v) = g W (f.hom v) :=
  h.param_and_map_apply.2 f v

/-- The conditions on the parameters follow from the action on any module. -/
theorem isGTLFunctor_iff : IsGTLFunctor C ħ c g ↔
    (∀ V, Yangian.IsGTLAction (q := q) C ħ c (g V)) ∧
      ∀ {V W} (f : V ⟶ W) (v : V.obj), Φ.map f (g V v) = g W (f.hom v) :=
  ⟨fun h => ⟨h.isGTLAction, map_apply h⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, fun {V _} =>
    ⟨⟨(h₁ V).irrational, (h₁ V).q_eq, (h₁ V).const⟩, h₂⟩⟩⟩

/-- The constants determine the functor: two such functors are isomorphic by one isomorphism that
respects the identifications. -/
theorem existsUnique_iso [Fintype I] (h : IsGTLFunctor C ħ c g) (h' : IsGTLFunctor C ħ c g') :
    ∃! e : Φ ≅ Φ', ∀ V v, e.hom.app V (g V v) = g' V v := by
  let t V : Φ.obj V ≃ₗ[QuantumAffine C q] Φ'.obj V :=
    { (g V).symm.trans (g' V) with
      map_smul' := fun a w => by
        obtain ⟨v, rfl⟩ := (g V).surjective w
        simpa using map_smul_of_isGTLAction (h.isGTLAction V).q_eq (h.isGTLAction V).irrational
          (h.isGTLAction V).const (h.isGTLAction V) (h'.isGTLAction V) .id a v }
  have ht V v : t V (g V v) = g' V v := congrArg (g' V) ((g V).symm_apply_apply v)
  refine ⟨NatIso.ofComponents (fun V => (t V).toModuleIso) fun {V W} f => ?_, ht, fun e he => ?_⟩
  · ext w
    obtain ⟨v, rfl⟩ := (g V).surjective w
    exact (congrArg (t W) (map_apply h f v)).trans ((ht W _).trans ((map_apply h' f v).symm.trans
      (congrArg (Φ'.map f) (ht V v).symm)))
  · ext V w
    obtain ⟨v, rfl⟩ := (g V).surjective w
    exact (he V v).trans (ht V v).symm

/-- Other constants change only the identifications of `V` with `Φ(V)`, not the functor. -/
theorem exists_isGTLFunctor_of_const [Fintype I] (hC : C.IsFiniteType) (h : IsGTLFunctor C ħ c g)
    {c' : Bool → I → ℂ}
    (hc' : ∀ i, c' true i * c' false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) :
    ∃ g' : ∀ V, V.obj ≃ₗ[ℂ] Φ.obj V, IsGTLFunctor C ħ c' g' := by
  obtain ⟨hħ, hq, hc⟩ := exists_isGTLFunctor_iff.1 ⟨Φ, g, h⟩
  obtain ⟨T, hT, hT'⟩ := MeromorphicTensor.exists_natural_isGTLAction (q := q) hC hħ hc hc'
  exact ⟨fun V => (T V.obj V.property).trans (g V),
    fun V => hT' _ V.property _ _ (h.isGTLAction V), fun {V W} =>
      ⟨⟨hħ, hq, hc'⟩, fun f v => (map_apply h f _).trans
        (congrArg (g W) (hT _ V.property _ W.property f.hom.hom v))⟩⟩

/-! ### Properties -/

/-- The functor is faithful. -/
theorem faithful (h : IsGTLFunctor C ħ c g) : Φ.Faithful where
  map_injective {V W f f'} e := by
    ext v
    refine (g W).injective ?_
    rw [← map_apply h, ← map_apply h, e]

/-- The functor is additive. -/
theorem additive (h : IsGTLFunctor C ħ c g) : Φ.Additive where
  map_add {V W f f'} := by
    ext w
    obtain ⟨v, rfl⟩ := (g V).surjective w
    refine (map_apply h (f + f') v).trans (((g W).map_add (f.hom v) (f'.hom v)).trans ?_)
    rw [← map_apply h, ← map_apply h]
    rfl

/-- The functor keeps and reflects injective maps. -/
theorem injective_map_iff (h : IsGTLFunctor C ħ c g) {V W} (f : V ⟶ W) :
    Function.Injective (Φ.map f) ↔ Function.Injective f.hom := by
  have e : Φ.map f ∘ g V = g W ∘ f.hom := funext (map_apply h f)
  rw [← Function.Injective.of_comp_iff' _ (g V).bijective, e,
    Function.Injective.of_comp_iff (g W).injective]

/-- The functor keeps and reflects surjective maps. -/
theorem surjective_map_iff (h : IsGTLFunctor C ħ c g) {V W} (f : V ⟶ W) :
    Function.Surjective (Φ.map f) ↔ Function.Surjective f.hom := by
  have e : Φ.map f ∘ g V = g W ∘ f.hom := funext (map_apply h f)
  rw [← Function.Surjective.of_comp_iff _ (g V).surjective, e,
    Function.Surjective.of_comp_iff' (g W).bijective]

/-- The functor is exact, and reflects exactness. -/
theorem exact_map_iff (h : IsGTLFunctor C ħ c g) {U V W} (f : U ⟶ V) (f' : V ⟶ W) :
    Function.Exact (Φ.map f) (Φ.map f') ↔ Function.Exact f.hom f'.hom := by
  refine (g V).surjective.forall.trans (forall_congr' fun v => ?_)
  rw [map_apply h, (g W).map_eq_zero_iff, Set.mem_range, (g U).surjective.exists]
  simp only [map_apply h, (g V).injective.eq_iff, Set.mem_range]

/-- **The functor exponentiates the roots of Drinfeld polynomials**: a highest weight vector with
the polynomials `D_i` becomes a highest l-weight vector, and each root `a` of `D_i` becomes
`exp(2πia)`. -/
theorem isHighestLWeightVector [Fintype I] (h : IsGTLFunctor C ħ c g) {V} {γ : I → ℕ → ℂ}
    {v : V.obj} (hv : Yangian.IsHighestWeightVector C ħ γ v) {D : I → Polynomial ℂ}
    (hD : ∀ i, Yangian.IsDrinfeldPolynomial ħ (C.d i) (γ i) (D i)) :
    QuantumAffine.IsHighestLWeightVector C q (Φ.obj V) (fun i => ((D i).roots.map fun a =>
      1 - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * a) / (q : ℂ) ^ C.d i) *
        Polynomial.X).prod) (g V v) :=
  FurtherTheory.GTLFunctor.isHighestLWeightVector (h.isGTLAction V) hv hD

/-- The functor keeps a simple module simple if the zeros and poles of the eigenvalues of `ξ_i(u)`
form a non-congruent set. -/
theorem isSimpleModule [Fintype I] (h : IsGTLFunctor C ħ c g) {V}
    (hV : Complex.IsNonCongruent (Yangian.eigenvalueZerosPoles C ħ V.obj))
    [IsSimpleModule (Yangian C ħ) V.obj] : IsSimpleModule (QuantumAffine C q) (Φ.obj V) :=
  FurtherTheory.GTLFunctor.isSimpleModule (h.isGTLAction V) hV

/-- The functor is full on the modules for which the zeros and poles of the eigenvalues of `ξ_i(u)`
lie in one non-congruent set. -/
theorem map_surjective [Fintype I] (h : IsGTLFunctor C ħ c g) {S : Set ℂ}
    (hS : Complex.IsNonCongruent S) {V W} (hV : Yangian.eigenvalueZerosPoles C ħ V.obj ⊆ S)
    (hW : Yangian.eigenvalueZerosPoles C ħ W.obj ⊆ S) (k : Φ.obj V ⟶ Φ.obj W) :
    ∃ f : V ⟶ W, Φ.map f = k := by
  let f : V.obj →ₗ[ℂ] W.obj :=
    (g W).symm.toLinearMap ∘ₗ k.hom.restrictScalars ℂ ∘ₗ (g V).toLinearMap
  have hf (v) : k (g V v) = g W (f v) := ((g W).apply_symm_apply _).symm
  have hs := FurtherTheory.GTLFunctor.map_smul_of_eigenvalueZerosPoles (h.isGTLAction V)
    (h.isGTLAction W) hS hV hW hf
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom
    { toFun := f, map_add' := f.map_add, map_smul' := hs }), ?_⟩
  ext w
  obtain ⟨v, rfl⟩ := (g V).surjective w
  exact (map_apply h _ v).trans (hf v).symm

/-- `K_i` acts on `Φ(V)` as `exp(πiħ ξ_{i,0})` does on `V`. -/
theorem k_smul_of_mem_weightSpace [Fintype I] (h : IsGTLFunctor C ħ c g) {V} {μ : I → ℤ}
    {v : V.obj} (hv : v ∈ Yangian.weightSpace C ħ V.obj fun i => (μ i : ℂ)) (i : I) :
    QuantumAffine.k C q 1 i • g V v =
      Complex.exp (Real.pi * Complex.I * ħ * (C.d i * μ i)) • g V v := by
  refine ((mem_weightSpace_iff_of_isGTLAction (h.isGTLAction V)).2 hv i).trans
    (congrArg (· • g V v) ?_)
  rw [QuantumAffine.qPow, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
    (h.isGTLAction V).q_eq, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
  ring_nf

/-- **The functor carries shifts to rotations**: `Φ(V(a)) = Φ(V)(exp(2πia))`. -/
theorem exists_iso_shiftedModule [Fintype I] (h : IsGTLFunctor C ħ c g) (a : ℂ)
    (V : ObjectProperty.FullSubcategory
      (fun V : ModuleCat.{0} (Yangian C ħ) => Yangian.IsNonCongruentModule C ħ V)) :
    ∃ (hV : Yangian.IsNonCongruentModule C ħ ((shiftedModule C ħ a).obj V.obj))
      (k : Φ.obj ⟨(shiftedModule C ħ a).obj V.obj, hV⟩ ≅
        (rotatedModule C q (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * a))
          (Complex.exp_ne_zero _))).obj (Φ.obj V)),
      ∀ v : V.obj, k.hom (g ⟨(shiftedModule C ħ a).obj V.obj, hV⟩ v) = g V v := by
  have hV := isNonCongruentModule_shiftedModule a V.property
  exact ⟨hV, exists_iso_rotatedModule
    (GTL.qPow_sub_inv_ne_zero (h.isGTLAction V).q_eq (h.isGTLAction V).irrational)
    (h.isGTLAction V) (h.isGTLAction ⟨_, hV⟩)⟩

/-! ### Values -/

section SlTwo

open LoopEvalSlTwo Yangian YangianEvalSlTwo

variable {ħ a : ℂ} {c : Bool → Fin 1 → ℂ}
  {Φ : ObjectProperty.FullSubcategory (fun V : ModuleCat.{0} (Yangian CartanDatum.slTwo ħ) =>
    Yangian.IsNonCongruentModule CartanDatum.slTwo ħ V) ⥤
      ModuleCat.{0} (QuantumAffine CartanDatum.slTwo (qOf ħ))}
  {g : ∀ V, V.obj ≃ₗ[ℂ] Φ.obj V}

/-- **Example.** On the evaluation module at `a` the operator `X^±_k` is
`c^± exp(2πika) / Γ(ħ)` times a matrix unit. -/
theorem x_smul_eval (h : IsGTLFunctor CartanDatum.slTwo ħ c g) {M}
    (f : Eval ħ a ≃ₗ[Yangian CartanDatum.slTwo ħ] M.obj) (s : Bool) (k : ℤ) (v : Eval ħ a) :
    QuantumAffine.x CartanDatum.slTwo (qOf ħ) (if s then 1 else -1) 0 k • g M (f v) =
      (c s 0 / Complex.Gamma ħ * Complex.exp (2 * Real.pi * Complex.I * k * a)) •
        g M (f (unitOp ħ a s v)) :=
  FurtherTheory.GTLFunctor.x_smul_of_linearEquiv (h.isGTLAction M) f s k v

/-- **Example.** With the constants `Γ(ħ)` the functor takes the evaluation module at `a` to the
one at `exp(2πia)`. -/
theorem nonempty_linearEquiv_eval
    (h : IsGTLFunctor CartanDatum.slTwo ħ (fun _ _ => Complex.Gamma ħ) g) (hh : ∀ n : ℤ, ħ ≠ n) {M}
    (f : Eval ħ a ≃ₗ[Yangian CartanDatum.slTwo ħ] M.obj) :
    Nonempty (LoopEval hh a ≃ₗ[QuantumAffine CartanDatum.slTwo (qOf ħ)] Φ.obj M) := by
  let e := evalEquiv hh a a
  refine ⟨{ (e.symm.toAddEquiv.trans f.toAddEquiv).trans (g M).toAddEquiv with
    map_smul' := fun y w => ?_ }⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  simpa [e] using apply_symm_smul
    (GTLActionTests.isGTLAction_eval hh (h.isGTLAction M).irrational) (h.isGTLAction M) f y v

/-- On the image of the evaluation module at `a` the ratio of `X^+_1` and `X^+_0` is `exp(2πia)`. -/
theorem x_one_smul (h : IsGTLFunctor CartanDatum.slTwo ħ c g) {M}
    (f : Eval ħ a ≃ₗ[Yangian CartanDatum.slTwo ħ] M.obj) (w : Φ.obj M) :
    QuantumAffine.x CartanDatum.slTwo (qOf ħ) 1 0 1 • w =
      Complex.exp (2 * Real.pi * Complex.I * a) •
        QuantumAffine.x CartanDatum.slTwo (qOf ħ) 1 0 0 • w := by
  obtain ⟨v, rfl⟩ := (f.toEquiv.trans (g M).toEquiv).surjective w
  have h₁ := x_smul_eval h f true 1 v
  have h₀ := x_smul_eval h f true 0 v
  rw [if_pos rfl] at h₁ h₀
  refine h₁.trans (Eq.trans ?_ (congrArg (Complex.exp (2 * Real.pi * Complex.I * a) • ·) h₀).symm)
  simp [smul_smul, mul_comm]

/-- On the image of an evaluation module `X^+_0` is not zero. -/
theorem exists_x_zero_smul_ne_zero (h : IsGTLFunctor CartanDatum.slTwo ħ c g) {M}
    (f : Eval ħ a ≃ₗ[Yangian CartanDatum.slTwo ħ] M.obj) :
    ∃ w : Φ.obj M, QuantumAffine.x CartanDatum.slTwo (qOf ħ) 1 0 0 • w ≠ 0 := by
  refine ⟨g M (f (bottomVector ħ a)), fun h0 => ?_⟩
  have h₀ := (x_smul_eval h f true 0 (bottomVector ħ a)).symm.trans h0
  have hr := (h.isGTLAction M).irrational
  have hΓ : Complex.Gamma ħ ≠ 0 := Complex.Gamma_ne_zero fun n e => hr (-n) (by simp [e])
  have hc : c true 0 ≠ 0 := fun e => by
    have := (h.isGTLAction M).const 0
    rw [e, zero_mul, ← GTLActionTests.const_eval] at this
    exact mul_ne_zero hΓ hΓ this.symm
  rw [MeromorphicTensor.unitOp_true_bottomVector] at h₀
  refine (smul_ne_zero (mul_ne_zero (div_ne_zero hc hΓ) (Complex.exp_ne_zero _)) ?_) h₀
  exact fun e => MeromorphicTensor.topVector_ne_zero ħ a
    (f.map_eq_zero_iff.1 ((g M).map_eq_zero_iff.1 e))

/-- The evaluation modules at `a` and at `b` have isomorphic images only if
`exp(2πia) = exp(2πib)`. -/
theorem exp_eq_of_linearEquiv (h : IsGTLFunctor CartanDatum.slTwo ħ c g) {M N} {b : ℂ}
    (f : Eval ħ a ≃ₗ[Yangian CartanDatum.slTwo ħ] M.obj)
    (f' : Eval ħ b ≃ₗ[Yangian CartanDatum.slTwo ħ] N.obj)
    (t : Φ.obj M ≃ₗ[QuantumAffine CartanDatum.slTwo (qOf ħ)] Φ.obj N) :
    Complex.exp (2 * Real.pi * Complex.I * a) = Complex.exp (2 * Real.pi * Complex.I * b) := by
  obtain ⟨w, hw⟩ := exists_x_zero_smul_ne_zero h f
  refine smul_left_injective ℂ hw (t.injective ?_)
  have h₁ := congrArg t (x_one_smul h f w)
  have h₂ := x_one_smul h f' (t w)
  rw [← t.map_smul, ← t.map_smul] at h₂
  refine h₁.symm.trans (h₂.trans ?_)
  exact ((t.toLinearMap.restrictScalars ℂ).map_smul _ _).symm

/-- **Non-example.** Followed by a rotation other than the identity it is no such functor, whatever
the constants. -/
theorem not_isGTLFunctor_comp_rotatedModule (h : IsGTLFunctor CartanDatum.slTwo ħ c g) {α : ℂˣ}
    (hα : α ≠ 1) {c' : Bool → Fin 1 → ℂ}
    (g' : ∀ V, V.obj ≃ₗ[ℂ] (Φ ⋙ rotatedModule CartanDatum.slTwo (qOf ħ) α).obj V) :
    ¬ IsGTLFunctor CartanDatum.slTwo ħ c' g' := fun h' => by
  have hh (n : ℤ) : ħ ≠ n := by simpa using (exists_isGTLFunctor_iff.1 ⟨Φ, g, h⟩).1 n
  obtain ⟨M, ⟨f⟩⟩ := exists_linearEquiv_eval (by simpa using hh 0) 0
  obtain ⟨w, hw⟩ := exists_x_zero_smul_ne_zero h f
  have h₁ := x_one_smul h f w
  have h₂ : (affineRotation CartanDatum.slTwo (qOf ħ) α).1 (QuantumAffine.x _ _ 1 0 1) • w =
      Complex.exp (2 * Real.pi * Complex.I * 0) •
        (affineRotation CartanDatum.slTwo (qOf ħ) α).1 (QuantumAffine.x _ _ 1 0 0) • w := by
    refine (x_one_smul h' f w).trans ?_
    change (affineRotation CartanDatum.slTwo (qOf ħ) α).1 (algebraMap ℂ _ _) •
      (affineRotation CartanDatum.slTwo (qOf ħ) α).1 (QuantumAffine.x _ _ 1 0 0) • w = _
    rw [AlgEquiv.commutes]
    rfl
  rw [ShiftAutomorphism.affineRotation_x, ShiftAutomorphism.affineRotation_x, zpow_one, zpow_zero,
    one_smul, smul_assoc, h₁, mul_zero, Complex.exp_zero, one_smul] at h₂
  exact hα (Units.ext (smul_left_injective ℂ hw (h₂.trans (one_smul ℂ _).symm)))

end SlTwo

end StatementNotions.GTLFunctor

end
