/-
Proofs of the meromorphic tensor structures on the functor of Gautam and Toledano Laredo.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Canonical
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopAssoc
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopRMatrix
import Canon.Lemmas.QuantumGroup.GTL.Tensor.NonCongruentTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TensorStructure
import Canon.Lemmas.QuantumGroup.TCartanInverse
import Canon.Lemmas.FurtherProofs.GautamToledanoLaredo.Functor
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopPairRMatrix
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Exists
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ShiftMaps
import Canon.Lemmas.StatementNotions.MeromorphicTensor.TypeOne
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Statements

/-!
# The meromorphic tensor equivalence: proofs

The tensor structure is the twist: the regularised solution of the abelian difference equation
whose step is the value of the R-matrix coefficient `A(s)`.  Its two signs are intertwined by the
commutative R-matrices.  The monodromy of the abelian qKZ equations on several modules comes from
that on two modules.

## Main results

* `QuantumGroup.Yangian.exists_meromorphicTensorStructure_proved`
* `QuantumGroup.Yangian.exists_tensorStructures_rMatrix_proved`
-/

noncomputable section

open CategoryTheory Filter StatementNotions TensorProduct
open scoped ModuleCat

namespace QuantumGroup.Yangian

open GTL FurtherNotions FurtherNotions.AbelianQKZ StatementNotions.MeromorphicTensor

-- keep the instances of the statements, which import less
attribute [local instance 2000] FiniteDimensional.rclike_to_real NormedField.toNormedCommRing

open scoped Pointwise in
/-- The functor has a meromorphic tensor structure.

Route: the tensor structure is the twist of the sign for which the step is not a nonpositive real
(`QuantumGroup.GTL.isMeromorphicTensorStructure_twistStructure`), a regularised product that solves
the source's abelian difference equation. Of the source's theorem on the R-matrices `R^{0,±}`, the
factors of this product, it needs that they are meromorphic
(`QuantumGroup.GTL.IsStep.meromorphicAt_stepSolution`); that they are natural and go with the tensor
products of the Yangian is proved for the twists at once
(`QuantumGroup.GTL.RepPair.eventually_twistElt_natural`,
`QuantumGroup.GTL.RepPair.twistElt_tensor_left`, `QuantumGroup.GTL.RepPair.twistElt_tensor_right`).
The proposition on the solution of the equation is `QuantumGroup.GTL.meromorphicOn_twistOp` with
`QuantumGroup.GTL.eventually_isUnit_twistOp`. The twist moves past the currents of either factor by
a regularised product (`QuantumGroup.GTL.IsTensorShift.moves`), so it carries the tensor products of
the loop algebra to those of the Yangian
(`QuantumGroup.GTL.IsTensorShift.exists_isDrinfeldTensor_gamma`), and it satisfies the cocycle
identity (`QuantumGroup.GTL.eventually_twistOp_hexagon`). `QuantumGroup.GTL.exists_isGTLAction` for
the functor; `QuantumGroup.GTL.eventually_isDrinfeldTensor_assoc` and
`QuantumGroup.GTL.eventually_isDrinfeldTensor_loop_assoc` for associativity, the latter through the
twist. The exponents of the product come from the inverse of the Cartan matrix deformed by `T`
(`QuantumGroup.CartanDatum.exists_isTCartanInverse`). The poles of `V ⊗_s W` are those of `V`, moved
by `s`, and of `W` (`QuantumGroup.GTL.xiPoles_of_isDrinfeldTensor`), whence
`QuantumGroup.GTL.isNonCongruentModule_iff_of_isDrinfeldTensor`. Departure: the tensor structure is
checked on the product itself, without the theorem that it is the canonical solution
(`QuantumGroup.GTL.eventually_twistStructure_sub_one`,
`QuantumGroup.GTL.eventually_tendsto_twistStructure_ratio`). -/
theorem exists_meromorphicTensorStructure_proved {I : Type} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (ħ : ℂ) (hħ : ∀ r : ℚ, ħ ≠ r) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (c : Bool → I → ℂ)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) :
    let NC : ObjectProperty (ModuleCat.{0} (Yangian C ħ)) := fun V => IsNonCongruentModule C ħ V
    let ζ : ℂ → ℂˣ := fun s =>
      Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)
    (∀ V, NC V → ∃ (G : ModuleCat.{0} (QuantumAffine C q)) (g : V ≃ₗ[ℂ] G),
      IsGTLAction (q := q) C ħ c g) ∧
    (∀ V W, NC V → NC W →
      (∀ᶠ s in codiscrete ℂ, s ∉ poleSet C ħ W - poleSet C ħ V + Set.range ((↑) : ℤ → ℂ)) ∧
      (∀ s ∉ poleSet C ħ W - poleSet C ħ V + Set.range ((↑) : ℤ → ℂ),
        ∃ (U : ModuleCat.{0} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
          IsDrinfeldTensor C ħ s e ∧ NC U) ∧
      (∀ (s : ℂ) (U : ModuleCat.{0} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
        IsDrinfeldTensor C ħ s e →
        (NC U ↔ ∀ σ i, s ∉ xPoles C ħ W σ i - xPoles C ħ V σ i + Set.range ((↑) : ℤ → ℂ))) ∧
      ∀ᶠ s in codiscrete ℂ,
        ∀ (GV GW : ModuleCat.{0} (QuantumAffine C q)) (gV : V ≃ₗ[ℂ] GV) (gW : W ≃ₗ[ℂ] GW),
          IsGTLAction (q := q) C ħ c gV → IsGTLAction (q := q) C ħ c gW →
          ∃ (T : ModuleCat.{0} (QuantumAffine C q)) (t : GV ⊗[ℂ] GW ≃ₗ[ℂ] T),
            QuantumAffine.IsDrinfeldTensor C q (ζ s) t) ∧
    (∀ U V W, NC U → NC V → NC W → ∀ᶠ s₁ in codiscrete ℂ, ∀ᶠ s₂ in codiscrete ℂ,
      (∀ (A B L R : ModuleCat.{0} (Yangian C ħ)) (t₁ : U ⊗[ℂ] V ≃ₗ[ℂ] A)
          (t₂ : V ⊗[ℂ] W ≃ₗ[ℂ] B) (l : A ⊗[ℂ] W ≃ₗ[ℂ] L) (r : U ⊗[ℂ] B ≃ₗ[ℂ] R),
        IsDrinfeldTensor C ħ s₁ t₁ → IsDrinfeldTensor C ħ s₂ t₂ → IsDrinfeldTensor C ħ s₂ l →
        IsDrinfeldTensor C ħ (s₁ + s₂) r → ∀ (a : Yangian C ħ) (x : (U ⊗[ℂ] V) ⊗[ℂ] W),
          r.symm (a • r (TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ U V W x))) =
            TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ U V W
              ((TensorProduct.congr t₁ (LinearEquiv.refl ℂ W)).symm
                (l.symm (a • l (TensorProduct.map t₁ LinearMap.id x)))))) ∧
      ∀ (GU GV GW A B L R : ModuleCat.{0} (QuantumAffine C q)) (gU : U ≃ₗ[ℂ] GU)
          (gV : V ≃ₗ[ℂ] GV) (gW : W ≃ₗ[ℂ] GW) (t₁ : GU ⊗[ℂ] GV ≃ₗ[ℂ] A)
          (t₂ : GV ⊗[ℂ] GW ≃ₗ[ℂ] B) (l : A ⊗[ℂ] GW ≃ₗ[ℂ] L) (r : GU ⊗[ℂ] B ≃ₗ[ℂ] R),
        IsGTLAction (q := q) C ħ c gU → IsGTLAction (q := q) C ħ c gV →
        IsGTLAction (q := q) C ħ c gW → QuantumAffine.IsDrinfeldTensor C q (ζ s₁) t₁ →
        QuantumAffine.IsDrinfeldTensor C q (ζ s₂) t₂ →
        QuantumAffine.IsDrinfeldTensor C q (ζ s₂) l →
        QuantumAffine.IsDrinfeldTensor C q (ζ (s₁ + s₂)) r →
        ∀ (a : QuantumAffine C q) (x : (GU ⊗[ℂ] GV) ⊗[ℂ] GW),
          r.symm (a • r (TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ GU GV GW x))) =
            TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ GU GV GW
              ((TensorProduct.congr t₁ (LinearEquiv.refl ℂ GW)).symm
                (l.symm (a • l (TensorProduct.map t₁ LinearMap.id x)))))) ∧
    ∃ J, IsMeromorphicTensorStructure C ħ q c J ∧
      ∀ V W, NC V → NC W → IsTrivialModule C ħ V ∨ IsTrivialModule C ħ W → ∀ s, J V W s = 1 := by
  classical
  intro NC ζ
  obtain ⟨l, cT, hcT⟩ := CartanDatum.exists_isTCartanInverse hC
  have hħ0 := ne_zero_of_irrational hħ
  have hω := stepShift_ne_of_ne_zero hcT.1 hħ0
  have hlħ : (l * ħ : ℂ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hcT.1.ne') hħ0
  have hP : ∀ V : ModuleCat.{0} (Yangian C ħ), IsNonCongruentModule C ħ V →
      ∀ i, Complex.IsNonCongruent (xiPoles C ħ V i) := fun V h => isNonCongruent_xiPoles hħ0 h
  refine ⟨fun V hV => have := hV.1; exists_isGTLAction hq hħ hc V (hP V hV), fun V W hV hW => ?_,
    fun U V W hU hV hW => ?_, twistStructure C ħ l cT (decide (0 < ħ.re)),
    isMeromorphicTensorStructure_twistStructure hħ hq hc hcT hω,
    fun V W hV hW h s => have := hV.1; have := hW.1; twistStructure_eq_one V W h s⟩
  · have := hV.1
    have := hW.1
    exact ⟨eventually_notMem_poleSet_sub_add,
      fun s hs => exists_isNonCongruentModule_isDrinfeldTensor hħ0 hV hW hs,
      fun s U e he => isNonCongruentModule_iff_of_isDrinfeldTensor hħ0 hV hW he,
      eventually_exists_loopTensor V W hħ hq hc hcT hω (hP V hV) (hP W hW)⟩
  · have := hU.1
    have := hV.1
    have := hW.1
    filter_upwards [eventually_isDrinfeldTensor_assoc hħ0 U V W,
      eventually_isDrinfeldTensor_loop_assoc (q := q) hħ hq hc hcT hlħ hω U V W (hP U hU) (hP V hV)
        (hP W hW)] with s₁ h₁ h₁'
    filter_upwards [h₁, h₁'] with s₂ h₂ h₂'
    exact ⟨h₂, h₂'⟩

/-- For `Im ħ ≠ 0` the monodromy of the abelian qKZ equations is the R-matrix of the loop algebra,
and the twists of the two signs are meromorphic tensor structures on the functor that the
commutative R-matrices intertwine.

Route: as in the source, the canonical solution of a permutation is the product over the pairs of
factors of the right or the left solution on two modules
(`FurtherNotions.AbelianQKZ.isCanonicalQKZSolution_permSolution`). These have their asymptotics by
`FurtherNotions.AbelianQKZ.tendsto_pairSol` and differ by the R-matrix of the loop algebra
(`FurtherNotions.AbelianQKZ.eventually_pairSol_mul_loop`). The `J^±` are the regularised solutions of
the difference equations with the steps `R^{0,±}`
(`QuantumGroup.GTL.isMeromorphicTensorStructure_twistStructure`): they move past the currents of
either module (`QuantumGroup.GTL.IsTensorShift.moves`) and so are maps of modules over the loop
algebra (`QuantumGroup.GTL.IsTensorShift.exists_isDrinfeldTensor_gamma`). The `R^{0,±}` are
commutative R-matrices of the Yangian (`QuantumGroup.GTL.isCommutativeRMatrix_rMatrixOp`, their
flips being maps of modules by
`StatementNotions.MeromorphicTensor.eventually_exists_hom_shiftedModule`) as the `T`-Cartan matrix has
an inverse (`QuantumGroup.CartanDatum.exists_isTCartanInverse`), and the identity for two modules
compares `R^{0,ε}` and the two twists with the R-matrix of the loop algebra
(`QuantumGroup.GTL.eventually_comm_rMatrixOp_eq_loop`);
`FurtherProofs.GautamToledanoLaredo.exists_functor_isGTLAction` for the functor,
`StatementNotions.MeromorphicTensor.exists_iso_rotatedModule` for its values at shifted modules, and
`QuantumGroup.GTL.eventually_exists_isDrinfeldTensor` for the deformed tensor products over the
Yangian. Departures: on two modules the monodromy is not compared with the R-matrix by a difference
equation; its expansion at `0` is computed and is that of the R-matrix
(`QuantumGroup.GTL.RepPair.exists_windowLim_descend`); canonical solutions agree because their
values at a point are fixed by those at its translates far in the zone
(`FurtherNotions.AbelianQKZ.ae_eq_of_isCanonicalQKZSolution`), without a toric compactification; for
general modules over the loop algebra, which need not be values of the functor, the R-matrix is
continued from its expansion at `0`
(`StatementNotions.MeromorphicTensor.exists_isCommutativeRMatrix`), where also its exchange with the
currents is checked (`StatementNotions.MeromorphicTensor.eventually_comm_commutativeRMatrix`), and the
linear recurrences of the currents give the deformed tensor product
(`StatementNotions.MeromorphicTensor.eventually_exists_isDrinfeldTensor_loop`). -/
theorem exists_tensorStructures_rMatrix_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) (ħ : ℂ) (hħ : ħ.im ≠ 0) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (c : Bool → I → ℂ)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) :
    let ζ : ℂ → ℂˣ := fun s =>
      Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)
    let ε : Bool := decide (‖(q : ℂ)‖ < 1)
    let Y := ModuleCat.{0} (Yangian C ħ)
    let L := ModuleCat.{0} (QuantumAffine C q)
    let shift := fun a => (shiftedModule.{0} C ħ a).obj
    let rotate := fun α => (rotatedModule.{0} C q α).obj
    let NC : ObjectProperty Y := fun V => IsNonCongruentModule C ħ V
    let poles := fun V : Y => ⋃ i, xiPoles C ħ V i
    let o := NC.ι.obj
    (∀ V : Y, FiniteDimensional ℂ V → Complex.IsNonCongruent (poles V) → NC V) ∧
    (∃ (l : ℕ) (b : I → I → LaurentPolynomial ℤ), C.IsTCartanInverse l b) ∧
    ∀ (l : ℕ) (b : I → I → LaurentPolynomial ℤ), C.IsTCartanInverse l b →
    (∀ V W : Y, FiniteDimensional ℂ V → FiniteDimensional ℂ W →
      (∀ᶠ s in codiscrete ℂ, ∃ (U : Y) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
        IsDrinfeldTensor C ħ s e ∧ (NC V → NC W → NC U) ∧
        (Complex.IsNonCongruent (poles V) → Complex.IsNonCongruent (poles W) →
          Complex.IsNonCongruent (poles U)) ∧
        ∀ a, ∃ e' : shift a V ⊗[ℂ] shift a W ≃ₗ[ℂ] shift a U,
          IsDrinfeldTensor C ħ s e' ∧ ∀ (v : V) (w : W), e' (v ⊗ₜ w) = e (v ⊗ₜ w)) ∧
      ∀ σ, ∃ R : ℂ → Module.End ℂ (V ⊗[ℂ] W),
        IsCommutativeRMatrix C ħ l b σ R ∧ ∀ᶠ s in codiscrete ℂ,
          ∀ (U U' : Y) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) (e' : W ⊗[ℂ] V ≃ₗ[ℂ] U'),
            IsDrinfeldTensor C ħ s e → IsDrinfeldTensor C ħ (-s) e' →
            ∃ f : U ⟶ shift s U', ∀ x, f (e x) = e' (TensorProduct.comm ℂ V W (R s x))) ∧
    (∀ V W : L, FiniteDimensional ℂ V → FiniteDimensional ℂ W →
      QuantumAffine.IsTypeOne C q V → QuantumAffine.IsTypeOne C q W →
      (∀ᶠ s in codiscrete ℂ, ∃ (U : L) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
        QuantumAffine.IsDrinfeldTensor C q (ζ s) e ∧
        ∀ α, ∃ e' : rotate α V ⊗[ℂ] rotate α W ≃ₗ[ℂ] rotate α U,
          QuantumAffine.IsDrinfeldTensor C q (ζ s) e' ∧
            ∀ (v : V) (w : W), e' (v ⊗ₜ w) = e (v ⊗ₜ w)) ∧
      ∃ R : ℂ → Module.End ℂ (V ⊗[ℂ] W),
        QuantumAffine.IsCommutativeRMatrix C q ħ l b R ∧ ∀ᶠ s in codiscrete ℂ,
          ∀ (U U' : L) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) (e' : W ⊗[ℂ] V ≃ₗ[ℂ] U'),
            QuantumAffine.IsDrinfeldTensor C q (ζ s) e →
            QuantumAffine.IsDrinfeldTensor C q (ζ s)⁻¹ e' →
            ∃ f : U ⟶ rotate (ζ s) U',
              ∀ x, f (e x) = e' (TensorProduct.comm ℂ V W (R (ζ s) x))) ∧
    ∃ (Φ : NC.FullSubcategory ⥤ L) (g : ∀ V, o V ≃ₗ[ℂ] Φ.obj V)
      (J : Bool → ∀ V W : Y, ℂ → Module.End ℂ (V ⊗[ℂ] W)),
      IsGTLFunctor C ħ c g ∧
      (∀ V, QuantumAffine.IsTypeOne C q (Φ.obj V)) ∧
      (∀ a V, ∃ (h : NC (shift a (o V))) (k : Φ.obj ⟨_, h⟩ ≅ rotate (ζ a) (Φ.obj V)),
        ∀ v, k.hom (g ⟨_, h⟩ v) = g V v) ∧
      (∀ σ, IsMeromorphicTensorStructure C ħ q c (J σ)) ∧
      (∀ V W (RY : ℂ → Module.End ℂ (o V ⊗[ℂ] o W)) (RU : ℂ → Module.End ℂ (Φ.obj V ⊗[ℂ] Φ.obj W)),
        IsCommutativeRMatrix C ħ l b ε RY → QuantumAffine.IsCommutativeRMatrix C q ħ l b RU →
        ∀ᶠ s in codiscrete ℂ,
          (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ RY s ∘ₗ J ε (o V) (o W) s =
            J (!ε) (o W) (o V) (-s) ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ
              (TensorProduct.congr (g V) (g W)).symm.conj (RU (ζ s))) ∧
      ∀ n (V : Fin n → NC.FullSubcategory),
        ∃ F : Equiv.Perm (Fin n) → (Fin n → ℂ) → Module.End ℂ (⨂[ℂ] k, o (V k)),
          (∀ σ, IsCanonicalQKZSolution C ħ l b ε σ (F σ) ∧
            ∀ G, IsCanonicalQKZSolution C ħ l b ε σ G → G =ᵐ[MeasureTheory.volume] F σ) ∧
          ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n) (h : i < j)
            (R : ℂ → Module.End ℂ (Φ.obj (V i) ⊗[ℂ] Φ.obj (V j))),
            (σ.symm j : ℕ) = σ.symm i + 1 → QuantumAffine.IsCommutativeRMatrix C q ħ l b R →
            ∀ᵐ s, Ring.inverse (F σ s) * F (Equiv.swap i j * σ) s =
              onFactors (V := fun k => o (V k)) h.ne
                ((TensorProduct.congr (g (V i)) (g (V j))).symm.conj (R (ζ (s i - s j)))) := by
  classical
  intro ζ ε Y L shift rotate NC poles o
  have hħr : ∀ r : ℚ, ħ ≠ r := fun r e => hħ (by rw [e]; exact Complex.ratCast_im r)
  have hħ0 := ne_zero_of_irrational hħr
  have hP : ∀ V : ModuleCat.{0} (Yangian C ħ), IsNonCongruentModule C ħ V →
      ∀ i, Complex.IsNonCongruent (xiPoles C ħ V i) := fun V h => isNonCongruent_xiPoles hħ0 h
  have hNC : ∀ V : ModuleCat.{0} (Yangian C ħ), FiniteDimensional ℂ V →
      (∀ i, Complex.IsNonCongruent (xiPoles C ħ V i)) → IsNonCongruentModule C ħ V :=
    fun V _ h => let ⟨_, _, hg⟩ := exists_isGTLAction hq hħr hc V h; hg.nonCongruent
  refine ⟨fun V hV h => hNC V hV fun i => isNonCongruent_mono h (Set.subset_iUnion _ i),
    CartanDatum.exists_isTCartanInverse hC, fun l b hb => ?_⟩
  have hω := fun σ t (_ : t ≤ (0 : ℝ)) => stepShift_ne_of_im hb.1 hħ σ t
  have hqn : ‖(q : ℂ)‖ = Real.exp (-(Real.pi * ħ.im)) := by simp [hq, Complex.norm_exp]
  have hq1 : ‖(q : ℂ)‖ ≠ 1 := by simp [hqn, Real.exp_eq_one_iff, Real.pi_ne_zero, hħ]
  have hqi : ∀ i, (QuantumAffine.qPow C q i : ℂ) - ((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) ≠ 0 :=
    fun i => (QuantumAffine.qPow_add_inv_ne_zero_and_sub_inv_ne_zero
      (QuantumAffine.qPow_pow_four_ne_one hq1 i)).2
  refine ⟨fun V W hV hW => ⟨?_, fun σ => ⟨_, isCommutativeRMatrix_rMatrixOp (C := C) (V := V)
      (W := W) (c := b) hb (hω σ), eventually_exists_hom_shiftedModule hb (hω σ) V W
        (isCommutativeRMatrix_rMatrixOp (C := C) (V := V) (W := W) (c := b) hb (hω σ))⟩⟩,
    fun V W hV hW h1V h1W => ⟨?_, ?_⟩, ?_⟩
  · have hi : ∀ᶠ s in codiscrete ℂ, NC V → NC W → ∀ (U : ModuleCat.{0} (Yangian C ħ))
        (e : V ⊗[ℂ] W ≃ₗ[ℂ] U), IsDrinfeldTensor C ħ s e → ∀ i,
          Complex.IsNonCongruent (xiPoles C ħ U i) :=
      eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' =>
        eventually_isNonCongruent_isDrinfeldTensor V W hħ0 (hP V h) (hP W h')
    have hu : ∀ᶠ s in codiscrete ℂ, Complex.IsNonCongruent (poles V) →
        Complex.IsNonCongruent (poles W) → ∀ (U : ModuleCat.{0} (Yangian C ħ))
          (e : V ⊗[ℂ] W ≃ₗ[ℂ] U), IsDrinfeldTensor C ħ s e → Complex.IsNonCongruent (poles U) :=
      eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' =>
        eventually_isNonCongruent_iUnion_isDrinfeldTensor V W hħ0 h h'
    filter_upwards [eventually_exists_isDrinfeldTensor V W hħ0, hi, hu] with s ⟨U, e, he⟩ hi hu
    have := Module.Finite.equiv e
    exact ⟨U, e, he, fun h h' => hNC U this (hi h h' U e he), fun h h' => hu h h' U e he,
      fun a => ⟨_, isDrinfeldTensor_shiftedModule a hħ0 he, fun v w => rfl⟩⟩
  · filter_upwards [eventually_exists_isDrinfeldTensor_loop hq1 V W h1V.1 h1W.1] with s ⟨U, e, he⟩
    exact ⟨U, e, he, fun α => ⟨_, isDrinfeldTensor_rotatedModule α he, fun v w => rfl⟩⟩
  · obtain ⟨R, hR⟩ := exists_isCommutativeRMatrix hq hq1 h1V h1W hb
    exact ⟨R, hR, eventually_exists_hom_rotatedModule hR⟩
  have hpos : 0 < (stepShift ħ l ε).im := by
    have hl : (0 : ℝ) < l := by exact_mod_cast hb.1
    have hε : ε = decide (0 < ħ.im) := by simp [ε, hqn, Real.pi_pos]
    rcases lt_or_gt_of_ne hħ with h | h
    · simpa [stepShift, sgn, hε, h.not_gt] using mul_neg_of_pos_of_neg hl h
    · simpa [stepShift, sgn, hε, h] using mul_pos hl h
  have hbd : ∀ V W : NC.FullSubcategory, ∃ (P : Bool → I → Finset ℂ) (K : ℕ),
      IsPoleBound (Algebra.lsmul ℂ ℂ V.obj : Yangian C ħ →ₐ[ℂ] _) (P true) K ∧
      IsPoleBound (Algebra.lsmul ℂ ℂ W.obj : Yangian C ħ →ₐ[ℂ] _) (P false) K ∧
      ∀ b i, Complex.IsNonCongruent (P b i : Set ℂ) := fun V W => by
    have := V.property.1
    have := W.property.1
    obtain ⟨PV, PW, K, hbV, hbW, hPV, hPW⟩ := exists_isPoleBound_pair hħ0 V.obj W.obj
    refine ⟨fun b => if b then PV else PW, K, hbV, hbW, fun b i => ?_⟩
    cases b
    exacts [isNonCongruent_mono (hP _ W.property i) (hPW i),
      isNonCongruent_mono (hP _ V.property i) (hPV i)]
  obtain ⟨Φ, g, hg, hmap⟩ :=
    FurtherProofs.GautamToledanoLaredo.exists_functor_isGTLAction (C := C) hq hħr hc
  refine ⟨Φ, g, twistStructure C ħ l b, ⟨hg, fun {V W} => hmap V W⟩,
    fun V => isTypeOne_of_isGTLAction (hg V), fun a V => ?_,
    fun σ => isMeromorphicTensorStructure_twistStructure hħr hq hc hb (hω σ),
    fun V W RY RU hY hU => ?_, fun n V => ?_⟩
  · have h := isNonCongruentModule_shiftedModule a V.property
    exact ⟨h, exists_iso_rotatedModule hqi (hg V) (hg ⟨_, h⟩)⟩
  · have := V.property.1
    have := W.property.1
    obtain ⟨P, K, hbV, hbW, hPn⟩ := hbd V W
    filter_upwards [eventually_comm_rMatrixOp_eq_loop hħr hbV hbW hPn (hg V) (hg W) hb hpos hU,
      eventually_eq_of_isCommutativeRMatrix hY
        (isCommutativeRMatrix_rMatrixOp (C := C) (V := V.obj) (W := W.obj) (c := b) hb (hω ε))]
      with s hs hs'
    refine LinearMap.ext fun x => ?_
    change TensorProduct.comm ℂ V.obj W.obj
      (RY s (twistStructure C ħ l b ε V.obj W.obj s x)) = _
    rw [hs', twistStructure_eq]
    refine (hs x).trans ?_
    rw [← twistStructure_eq]
    rfl
  · have : ∀ k, FiniteDimensional ℂ (o (V k)) := fun k => (V k).property.1
    refine ⟨fun σ => permSolution C ħ (fun k => o (V k)) l b ε σ,
      fun σ => ⟨isCanonicalQKZSolution_permSolution hb hħ ε σ, fun G hG =>
        ae_eq_of_isCanonicalQKZSolution hb hG (isCanonicalQKZSolution_permSolution hb hħ ε σ)⟩,
      fun σ i j hij R hσ hR => ?_⟩
    obtain ⟨P, K, hbV, hbW, hPn⟩ := hbd (V i) (V j)
    have := (V i).property.1
    have := (V j).property.1
    filter_upwards [ae_permSolution_mul_onFactors (V := fun k => o (V k)) hij hσ
      (eventually_pairSol_mul_loop hħr hbV hbW hPn (hg _) (hg _) hb hpos hR),
      ae_isUnit_permSolution (C := C) (V := fun k => o (V k)) (c := b) (σ := σ) hpos.ne']
      with s hs hu
    rw [← hs, Ring.inverse_mul_cancel_left _ _ hu]
    rfl

end QuantumGroup.Yangian

end
