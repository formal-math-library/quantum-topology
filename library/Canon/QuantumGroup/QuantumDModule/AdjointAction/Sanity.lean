/-
Tests for the adjoint action in Jordan's algebra of differential operators.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.AdjointCommute
import Canon.Lemmas.QuantumGroup.QuantumDModule.AdjointMoment
import Canon.Lemmas.QuantumGroup.QuantumDModule.FactorizableMoment
import Canon.Lemmas.QuantumGroup.QuantumDModule.FunctionRep
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialCompletion
import Canon.QuantumGroup.QuantumDModule.AdjointAction
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNRibbon
import Canon.Lemmas.StatementNotions.JosephLetzter.LocallyFinite

/-!
# Tests for the adjoint action

* The values that define `∂_▷` determine it, hence `ad`, and its image commutes with `U`.
* The diagonal adjoint action commutes with `A_V` and `B_V`, and the values of `ad` on the matrix
  `R₂₁ R` are `ν² B A⁻¹ B⁻¹ A`.  For `U_t(sl_N)` these values determine it, and for a factorizable
  `U` it is given by a quantum moment map.
* On functions on a finite group it is the action by conjugation.  Central group-like elements act
  trivially.
-/

noncomputable section

universe u v

open TensorProduct Coalgebra Hopf Hopf.RibbonCompletion Hopf.RibbonCompletion.DiffOp
  Hopf.RibbonCompletion.Sanity Supplements.QuantumDModule

namespace Supplements.QuantumDModule.AdjointSanity

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators] {ι : Type*} (s : Finset ι)

/-- The co-adjoint map takes `y` to `∑ fᵢ ⊗ yᵢ` if `x₍₁₎ y S(x₍₂₎) = ∑ fᵢ(x) yᵢ` for all `x`. -/
theorem coadjoint_eq_sum {y : (locallyFinitePart k U).1} (f : ι → 𝓡.coefficientSpace)
    (z : ι → (locallyFinitePart k U).1)
    (h : ∀ x : U, ∑ j ∈ (ℛ k x).index,
      (ℛ k x).left j * y * HopfAlgebra.antipode k ((ℛ k x).right j) =
        ∑ i ∈ s, (f i : Module.Dual k U) x • (z i : U)) :
    coadjoint 𝓡 y = ∑ i ∈ s, f i ⊗ₜ z i := by
  refine ext_of_eval _ fun x => Subtype.ext ?_
  refine ((existsUnique_coadjointMap 𝓡).choose_spec.1 x y).trans ?_
  rw [Hopf.adjoint_eq_sum, h]
  simp

/-- A central element `z` is co-adjoint invariant: the co-adjoint map takes it to `ε ⊗ z`. -/
theorem coadjoint_central {e : 𝓡.coefficientSpace}
    (he : ∀ x : U, (e : Module.Dual k U) x = counit x) {z : (locallyFinitePart k U).1}
    (hz : ∀ x : U, x * (z : U) = z * x) : coadjoint 𝓡 z = e ⊗ₜ z :=
  coadjoint_of_central (existsUnique_coadjointMap 𝓡).choose_spec.1 he hz

/-- The functions in `D_U` have the product of the dual of `U`: the counit is `1`, and the
convolution of `c` and `d` is their product. -/
theorem functions_product {c d e : 𝓡.coefficientSpace} :
    ((∀ x : U, (e : Module.Dual k U) x = counit x) → functions 𝓡 e = 1) ∧
      ((∀ x : U, (e : Module.Dual k U) x = LinearMap.mul' k k
        (TensorProduct.map (c : Module.Dual k U) (d : Module.Dual k U) (comul x))) →
          functions 𝓡 e = functions 𝓡 c * functions 𝓡 d) :=
  ⟨functions_counit (existsUnique_functions 𝓡).choose_spec.1,
    functions_convolution (existsUnique_functions 𝓡).choose_spec.1⟩

/-- The functions and `U` multiply as in the Heisenberg double: `f x = ∑ aᵢ f(bᵢ ·)` if
`Δ x = ∑ aᵢ ⊗ bᵢ`. -/
theorem functions_mul_ofU (f : 𝓡.coefficientSpace) {x : U} {a b : ι → U}
    (h : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul x) {g : ι → 𝓡.coefficientSpace}
    (hg : ∀ i ∈ s, ∀ y, (g i : Module.Dual k U) y = (f : Module.Dual k U) (b i * y)) :
    functions 𝓡 f * ofU 𝓡 x = ∑ i ∈ s, ofU 𝓡 (a i) * functions 𝓡 (g i) :=
  QuantumDModule.functions_mul_ofU (existsUnique_functions 𝓡).choose_spec.1 f h hg

/-- The formula of the source for the right translations: `∂_▷(y)` is the sum of the products of the
functions `fᵢ` and the `S(yᵢ)` if `x₍₁₎ y S(x₍₂₎) = ∑ fᵢ(x) yᵢ` for all `x`. -/
theorem rightTranslation_eq_sum {y : (locallyFinitePart k U).1} (f : ι → 𝓡.coefficientSpace)
    (z : ι → (locallyFinitePart k U).1)
    (h : ∀ x : U, ∑ j ∈ (ℛ k x).index,
      (ℛ k x).left j * y * HopfAlgebra.antipode k ((ℛ k x).right j) =
        ∑ i ∈ s, (f i : Module.Dual k U) x • (z i : U)) :
    rightTranslation 𝓡 y =
      ∑ i ∈ s, functions 𝓡 (f i) * ofU 𝓡 (HopfAlgebra.antipode k (z i : U)) :=
  (congrArg (ofHeisenberg 𝓡) (coadjoint_eq_sum 𝓡 s f z h)).trans (by simp [ofHeisenberg])

/-- Why the `yᵢ` go through the antipode: for a group algebra `∑ fᵢ yᵢ` without it is at `g` the
right translation by `g⁻¹`, so that products are reversed. -/
theorem mul_map_coadjoint_group {k G : Type*} [Field k] [Group G]
    (𝓡 : RibbonCompletion k (MonoidAlgebra k G)) [𝓡.LOperators] {g : G}
    {x y : (locallyFinitePart k (MonoidAlgebra k G)).1} (hx : x = MonoidAlgebra.of k G g)
    (hy : y = MonoidAlgebra.of k G g⁻¹) :
    LinearMap.mul' k 𝓡.DiffOp (TensorProduct.map (functions 𝓡)
      ((ofU 𝓡).toLinearMap ∘ₗ (locallyFinitePart k _).1.val.toLinearMap) (coadjoint 𝓡 x)) =
        rightTranslation 𝓡 y := by
  let i := (locallyFinitePart k (MonoidAlgebra k G)).1.val.toLinearMap
  let S := HopfAlgebra.antipode k (A := MonoidAlgebra k G)
  have hS : ∀ z : MonoidAlgebra k G,
      Hopf.adjoint k z (x : MonoidAlgebra k G) = S (Hopf.adjoint k z (y : MonoidAlgebra k G)) :=
    fun z => by
      induction z using MonoidAlgebra.induction_on with
      | of a =>
        rw [hx, hy, adjoint_of_isGroupLikeElem (MonoidAlgebra.isGroupLikeElem_of a),
          adjoint_of_isGroupLikeElem (MonoidAlgebra.isGroupLikeElem_of a)]
        simp [S, MonoidAlgebra.single_mul_single, mul_assoc]
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
      | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  have e : ∀ (z : MonoidAlgebra k G) (f : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G) w,
      TensorProduct.lid k _ ((Module.Dual.eval k _ z ∘ₗ 𝓡.coefficientSpace.subtype).rTensor _
        ((f ∘ₗ i).lTensor _ (coadjoint 𝓡 w))) = f (Hopf.adjoint k z (w : MonoidAlgebra k G)) :=
    fun z f w => by
      refine Eq.trans ?_ (congrArg f ((existsUnique_coadjointMap 𝓡).choose_spec.1 z w))
      change _ = f (TensorProduct.lid k _ (LinearMap.rTensor _ _ (coadjoint 𝓡 w)) : _)
      induction coadjoint 𝓡 w using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
      | tmul c w => simp [i]
  have h : i.lTensor _ (coadjoint 𝓡 x) = (S ∘ₗ i).lTensor _ (coadjoint 𝓡 y) :=
    ext_of_eval _ fun z => (e z LinearMap.id x).trans ((hS z).trans (e z S y).symm)
  have hm : ∀ (f : (locallyFinitePart k (MonoidAlgebra k G)).1 →ₗ[k] MonoidAlgebra k G) t,
      TensorProduct.map (functions 𝓡) (ofU 𝓡).toLinearMap (f.lTensor _ t) =
        TensorProduct.map (functions 𝓡) ((ofU 𝓡).toLinearMap ∘ₗ f) t := fun f t =>
    LinearMap.congr_fun (LinearMap.map_comp_lTensor ..) t
  exact congrArg (LinearMap.mul' k 𝓡.DiffOp) ((hm i _).symm.trans ((congrArg _ h).trans (hm _ _)))

/-- The formula of the source for the adjoint action: `ad(x) = ∑ aᵢ ∂_▷(bᵢ)` if
`Δ x = ∑ aᵢ ⊗ bᵢ` with all `bᵢ` in `U'`. -/
theorem adjoint_eq_sum {x : (locallyFinitePart k U).1} (a : ι → U)
    (b : ι → (locallyFinitePart k U).1) (h : comul (x : U) = ∑ i ∈ s, a i ⊗ₜ[k] (b i : U)) :
    DiffOp.adjoint 𝓡 x = ∑ i ∈ s, ofU 𝓡 (a i) * rightTranslation 𝓡 (b i) := by
  have hx : (locallyFinitePart k U).2.1.coact x = ∑ i ∈ s, a i ⊗ₜ[k] b i :=
    FurtherTheory.CoidealSubalgebra.map_val_injective _
      ((FurtherTheory.CoidealSubalgebra.map_coact
        FurtherTheory.CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite x).trans (by simp [h]))
  exact (congrArg (Algebra.TensorProduct.lift (ofU 𝓡) (rightTranslation 𝓡)
    (commute_rightTranslation 𝓡)) hx).trans (by simp)

/-- A linear map `φ` from the matrix coefficients `F` to `D_U` makes `D_U` the Heisenberg double of
`F` and `U`: it has the product of the dual of `U`, and `φ(f) x = ∑ aᵢ φ(f(bᵢ ·))` if
`Δ x = ∑ aᵢ ⊗ bᵢ`. -/
structure IsHeisenberg (φ : 𝓡.coefficientSpace →ₗ[k] 𝓡.DiffOp) : Prop where
  /-- The counit of `U` is the unit of `F`. -/
  map_counit {e : 𝓡.coefficientSpace} (he : ∀ x : U, e.1 x = counit x) : φ e = 1
  /-- The product of `F` is the convolution. -/
  map_convolution {c d e : 𝓡.coefficientSpace}
    (he : ∀ x : U, e.1 x = LinearMap.mul' k k (TensorProduct.map c.1 d.1 (comul x))) :
    φ e = φ c * φ d
  /-- The commutation rule of `F` and `U`. -/
  mul_ofU (f : 𝓡.coefficientSpace) {x : U} {n : ℕ} {a b : Fin n → U}
    (h : ∑ i, a i ⊗ₜ[k] b i = comul x) {g : Fin n → 𝓡.coefficientSpace}
    (hg : ∀ i y, (g i).1 y = f.1 (b i * y)) : φ f * ofU 𝓡 x = ∑ i, ofU 𝓡 (a i) * φ (g i)

/-- **The formula of the source.** If `Δ x = ∑ aᵢ ⊗ bᵢ` and `y₍₁₎ bᵢ S(y₍₂₎) = ∑ⱼ fᵢⱼ(y) zᵢⱼ` for
all `y` in `U`, then `ad(x) = ∑ aᵢ fᵢⱼ S(zᵢⱼ)`, a sum of products in the Heisenberg double. -/
theorem exists_isHeisenberg : ∃ φ, IsHeisenberg 𝓡 φ ∧
    ∀ (x : (locallyFinitePart k U).1) {m n : ℕ} (a : Fin m → U)
      (b : Fin m → (locallyFinitePart k U).1) (f : Fin m → Fin n → 𝓡.coefficientSpace)
      (z : Fin m → Fin n → (locallyFinitePart k U).1),
      comul (x : U) = ∑ i, a i ⊗ₜ[k] (b i : U) →
      (∀ i y, Hopf.adjoint k y (b i : U) = ∑ j, (f i j).1 y • (z i j : U)) →
      DiffOp.adjoint 𝓡 x = ∑ i, ∑ j, ofU 𝓡 (a i) * φ (f i j) *
        ofU 𝓡 (HopfAlgebra.antipode k (z i j : U)) := by
  refine ⟨functions 𝓡, ⟨(functions_product 𝓡 (c := 0) (d := 0)).1, (functions_product 𝓡).2,
    fun f _ _ _ _ h _ hg => functions_mul_ofU 𝓡 Finset.univ f h fun i _ => hg i⟩,
    fun x m n a b f z hx h => ?_⟩
  rw [adjoint_eq_sum 𝓡 Finset.univ a b hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rightTranslation_eq_sum 𝓡 Finset.univ (f i) (z i) fun y =>
    (Hopf.adjoint_eq_sum y (b i : U)).symm.trans (h i y), Finset.mul_sum]
  simp only [mul_assoc]

open QuantumGroup in
/-- `U_t(sl_N)`, `t` not a root of unity, has its standard ribbon structure, with L-operators. There
the adjoint action is the only algebra map `U' → D_U` that takes `(ρ_W ⊗ id)(R₂₁ R)` to
`ν_W² B_W A_W⁻¹ B_W⁻¹ A_W` for every module `W`. -/
theorem exists_slN {k : Type u} [Field k] {m : ℕ} {q : kˣ} (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    let U' := (locallyFinitePart k (SlN.Algebra m (q ^ (m + 1)))).1
    ∃ (𝓡 : RibbonCompletion k (SlN.Algebra m (q ^ (m + 1)))) (_ : 𝓡.LOperators),
      SlN.IsStandard m q 𝓡 ∧ ∀ f : U' →ₐ[k] 𝓡.DiffOp, f = DiffOp.adjoint 𝓡 ↔
        ∀ W (hW : 𝓡.category W) (t : Module.End k W.V ⊗[k] U'),
          U'.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW →
            f.toLinearMap.lTensor _ t = 𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW) := by
  intro U'
  obtain ⟨𝓡, ⟨_⟩, h⟩ := SlN.exists_isStandard (m := m) hq
  refine ⟨𝓡, ‹_›, h, fun f => ⟨fun e W hW t ht => e ▸ DiffOp.adjoint_monodromy W hW ht,
    fun H => AlgHom.ext fun y => ?_⟩⟩
  obtain ⟨e, he⟩ := StatementNotions.exists_rossoEquiv_slN h hq
  obtain ⟨c, rfl⟩ := e.surjective y
  obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
  have ht : U'.val.toLinearMap.lTensor _ (e.toLinearMap.lTensor _ (𝓡.canonicalElement W hW)) =
      𝓡.monodromy W hW := lid_rTensor_ext fun ω => by
    rw [← LinearMap.lTensor_comp_apply, lid_rTensor_canonicalElement]
    exact he W hW ω
  have hf : ∀ g : U' →ₐ[k] 𝓡.DiffOp, g (e (𝓡.coefficient W hW ω)) = TensorProduct.lid k _
      (ω.rTensor _ (g.toLinearMap.lTensor _ (e.toLinearMap.lTensor _
        (𝓡.canonicalElement W hW)))) := fun g => by
    rw [← LinearMap.lTensor_comp_apply, lid_rTensor_canonicalElement]
    rfl
  rw [hf f, hf (DiffOp.adjoint 𝓡), H W hW _ ht, DiffOp.adjoint_monodromy W hW ht]

end Supplements.QuantumDModule.AdjointSanity

namespace Hopf.RibbonCompletion.DiffOp.AdjointSanity

section General

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

/-- The values on the images of modules determine the right translations. -/
theorem eq_rightTranslation {E : (locallyFinitePart k U).1 →ₐ[k] 𝓡.DiffOp}
    (h : ∀ (W) (hW : 𝓡.category W) (f : W.V →ₗ[k] (locallyFinitePart k U).1),
      IsRepHom W.ρ (locallyFinitePart k U).2.2.act f → ∀ w : W.V,
        E (f w) = contract 𝓡 ((locallyFinitePart k U).1.val.toLinearMap ∘ₗ f)
          ((LinearMap.applyₗ w).rTensor 𝓡.DiffOp (functionMatrix 𝓡 W hW))) :
    E = rightTranslation 𝓡 := by
  refine AlgHom.ext fun y => ?_
  obtain ⟨W, f, hW, hf, w, rfl⟩ :=
    (LOperators.hasEnoughModules (𝓡 := 𝓡)).exists_image_locallyFinitePart y
  exact (h W hW f hf w).trans (rightTranslation_apply 𝓡 W hW f hf w).symm

/-- The choice of the right translations is harmless: `ad(x) = x₍₁₎ E(x₍₂₎)` for every map `E` to the
commutant of `U` that has the values of `∂_▷` on the images of modules. -/
theorem adjoint_eq_of_values {E : (locallyFinitePart k U).1 →ₐ[k] 𝓡.DiffOp}
    (h : ∀ (W) (hW : 𝓡.category W) (f : W.V →ₗ[k] (locallyFinitePart k U).1),
      IsRepHom W.ρ (locallyFinitePart k U).2.2.act f → ∀ w : W.V,
        E (f w) = contract 𝓡 ((locallyFinitePart k U).1.val.toLinearMap ∘ₗ f)
          ((LinearMap.applyₗ w).rTensor 𝓡.DiffOp (functionMatrix 𝓡 W hW)))
    (hE : ∀ x y, Commute (ofU 𝓡 x) (E y)) :
    adjoint 𝓡 = (Algebra.TensorProduct.lift (ofU 𝓡) E hE).comp
      (locallyFinitePart k U).2.1.coact := by
  obtain rfl := eq_rightTranslation 𝓡 h
  rfl

/-- The right translations by `U'` commute with the left translations by `U`. -/
theorem commute_rightTranslation (x : U) (y : (locallyFinitePart k U).1) :
    Commute (ofU 𝓡 x) (rightTranslation 𝓡 y) :=
  Supplements.QuantumDModule.commute_rightTranslation 𝓡 x y

/-- On a central element the two translations agree, up to the antipode. -/
theorem rightTranslation_central {x : (locallyFinitePart k U).1} (hx : ∀ y, (x : U) * y = y * x) :
    rightTranslation 𝓡 x = ofU 𝓡 (HopfAlgebra.antipode k (x : U)) := by
  let f : k →ₗ[k] (locallyFinitePart k U).1 := LinearMap.toSpanSingleton k _ x
  have hf : IsRepHom (FDRep.trivial k U).ρ (locallyFinitePart k U).2.2.act f := fun y => by
    have e : ((locallyFinitePart k U).2.2.act y (f 1) : U) = Coalgebra.counit (R := k) y • x := by
      rw [show f 1 = x from one_smul k x]
      exact (HopfAlgebra.adjointAction_eq_hopfAdjoint y (x : U)).trans
        ((adjoint_eq_counit_smul_iff_central _).2 (fun z => (hx z).symm) y)
    refine LinearMap.ext_ring (Subtype.ext (Eq.trans ?_ e.symm))
    simp [f, FDRep.trivial, trivialRep_apply]
  refine (congrArg (rightTranslation 𝓡) (one_smul k x).symm).trans
    ((rightTranslation_apply 𝓡 _ 𝓡.trivial_mem f hf (1 : k)).trans ?_)
  rw [functionMatrix_trivial]
  simp [f, Algebra.TensorProduct.one_def, contract]

/-- The action `x₍₁₎ ⊗ ad(x₍₂₎)` commutes with the matrices `A_V` and `B_V`. -/
theorem commute_adjoint (V : FDRep k U) (hV : 𝓡.category V) (x : (locallyFinitePart k U).1) :
    Commute (Algebra.TensorProduct.map V.ρ (adjoint 𝓡) ((locallyFinitePart k U).2.1.coact x))
        (matA 𝓡 V hV) ∧
      Commute (Algebra.TensorProduct.map V.ρ (adjoint 𝓡) ((locallyFinitePart k U).2.1.coact x))
        (matB 𝓡 V hV) :=
  DiffOp.commute_adjoint V hV x

/-- The adjoint action takes `(ρ_W ⊗ id)(R₂₁ R)` to `ν_W² B_W A_W⁻¹ B_W⁻¹ A_W`. -/
theorem adjoint_monodromy (W : FDRep k U) (hW : 𝓡.category W)
    (t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1)
    (ht : (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW) :
    (adjoint 𝓡).toLinearMap.lTensor _ t = 𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW) :=
  DiffOp.adjoint_monodromy W hW ht

end General

/-- If `U` is factorizable of finite dimension, the adjoint action is given by a quantum moment map
to the algebra `D_q(U)`, which maps to `D_U`. -/
theorem exists_momentMap {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U] [Module.Finite k U]
    (𝓡 : RibbonCompletion k U) [𝓡.LOperators] (hF : 𝓡.IsFactorizable) :
    ∃ μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble,
      FurtherTheory.IsQuantumMomentMap (locallyFinitePart k U).2.1 (locallyFinitePart k U).2.2
        𝓡.EllipticDouble.2.1 μ ∧ (ofEllipticDouble 𝓡).comp μ = adjoint 𝓡 :=
  (exists_momentMap_of_isFactorizable hF).imp fun _ h =>
    ⟨h.1, ofEllipticDouble_comp (fun x => exists_eq_entry_monodromy hF (x : U)) h.2⟩

section Group

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

/-- The contraction in a basis. -/
private theorem contract_eq_sum {U : Type v} [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
    [𝓡.LOperators] {W ι : Type*} [AddCommGroup W] [Module k W] [Fintype ι] (b : Module.Basis ι k W)
    (f : W →ₗ[k] U) (t : W ⊗[k] 𝓡.DiffOp) :
    contract 𝓡 f t = ∑ i, TensorProduct.lid k _ ((b.coord i).rTensor _ t) *
      ofU 𝓡 (HopfAlgebra.antipode k (f (b i))) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, add_mul, Finset.sum_add_distrib, hs, ht]
  | tmul w d =>
    refine (congrArg (fun v => d * ofU 𝓡 (HopfAlgebra.antipode k (f v)))
      (b.sum_repr w).symm).trans ?_
    simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    simp

/-- **Conjugation.** The algebra `D_U` of the group algebra of a finite group, with `R = 1`, acts on
the functions on the group. There `g` in `U` translates them from the left, and in the adjoint
action it conjugates them. -/
theorem exists_conjugation :
    ∃ α : (trivialCompletion k (MonoidAlgebra k G)).DiffOp →ₐ[k] Module.End k (G → k),
      (∀ g ψ p, α (ofU _ (MonoidAlgebra.of k G g)) ψ p = ψ (g⁻¹ * p)) ∧
      ∀ (x : (locallyFinitePart k (MonoidAlgebra k G)).1) (g : G),
        (x : MonoidAlgebra k G) = MonoidAlgebra.of k G g →
          ∀ ψ p, α (adjoint _ x) ψ p = ψ (g⁻¹ * p * g) := by
  obtain ⟨α, h₁, h₂⟩ := FunctionRep.exists_functionRep_of_commute
    (trivialCompletion k (MonoidAlgebra k G)) (fun _ => trivial)
    (fun V W _ _ _ => by rw [(trivialCompletion_values V W).1]; exact Commute.one_right _)
    fun W _ y => Commute.one_left ((1 : Module.End k W.V) ⊗ₜ[k] y)
  refine ⟨α, h₁, fun x g hx ψ p => ?_⟩
  let U' := (locallyFinitePart k (MonoidAlgebra k G)).1
  let W : FDRep k (MonoidAlgebra k G) := ⟨U', (locallyFinitePart k (MonoidAlgebra k G)).2.2.act⟩
  have hF : functionMatrix (trivialCompletion k (MonoidAlgebra k G)) W trivial =
      matA (trivialCompletion k (MonoidAlgebra k G)) W trivial := by
    have e : ∀ A : Module.End k W.V ⊗[k] (trivialCompletion k (MonoidAlgebra k G)).DiffOp,
        Algebra.TensorProduct.map (AlgHom.id k _) (ofU _) 1 * A *
          Algebra.TensorProduct.map (AlgHom.id k _) (ofU _) 1 = A := fun A => by
      rw [map_one, one_mul, mul_one]
    exact e _
  have hE : ∀ ψ p, α (rightTranslation _ x) ψ p = ψ (p * g) := fun ψ p => by
    have e := rightTranslation_apply (trivialCompletion k (MonoidAlgebra k G)) W trivial
      LinearMap.id (fun _ => rfl) x
    let b := Module.finBasis k W.V
    let v : W.V := W.ρ (MonoidAlgebra.of k G p) x
    have hv : HopfAlgebra.antipode k (v : MonoidAlgebra k G) =
        MonoidAlgebra.of k G (p * g * p⁻¹)⁻¹ := by
      have h : (v : MonoidAlgebra k G) = MonoidAlgebra.of k G (p * g * p⁻¹) :=
        (HopfAlgebra.adjointAction_eq_hopfAdjoint _ _).trans
          ((adjoint_of_isGroupLikeElem (MonoidAlgebra.isGroupLikeElem_of p) _).trans (by simp [hx]))
      rw [h]
      simp
    refine (congrArg (fun d => α d ψ p) (e.trans (contract_eq_sum b _ _))).trans ?_
    rw [hF, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    have h : ∀ i φ, α (TensorProduct.lid k _ ((b.coord i).rTensor _ ((LinearMap.applyₗ x).rTensor _
        (matA (trivialCompletion k (MonoidAlgebra k G)) W trivial)))) φ p = b.repr v i * φ p :=
      fun i φ => by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        exact h₂ W (b.coord i ∘ₗ LinearMap.applyₗ x) φ p
    simp only [map_mul, Module.End.mul_apply, h]
    let L : W.V →ₗ[k] k := LinearMap.proj p ∘ₗ LinearMap.applyₗ ψ ∘ₗ α.toLinearMap ∘ₗ
      (ofU _).toLinearMap ∘ₗ HopfAlgebra.antipode k ∘ₗ U'.val.toLinearMap
    refine (Eq.trans (by simp only [map_sum, map_smul, smul_eq_mul]; rfl)
      (congrArg L (b.sum_repr v))).trans ?_
    refine (congrArg (fun u => α (ofU _ u) ψ p) hv).trans ((h₁ _ ψ p).trans (by simp))
  have hc : (locallyFinitePart k (MonoidAlgebra k G)).2.1.coact x = MonoidAlgebra.of k G g ⊗ₜ x :=
    FurtherTheory.CoidealSubalgebra.map_val_injective _
      ((FurtherTheory.CoidealSubalgebra.map_coact
        FurtherTheory.CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite x).trans (by
          rw [hx]; simp [hx]))
  have e : adjoint (trivialCompletion k (MonoidAlgebra k G)) x =
      ofU _ (MonoidAlgebra.of k G g) * rightTranslation _ x :=
    (congrArg (Algebra.TensorProduct.lift (ofU _) (rightTranslation _)
      (commute_rightTranslation _)) hc).trans (Algebra.TensorProduct.lift_tmul ..)
  rw [e, map_mul, Module.End.mul_apply]
  exact (h₁ g _ p).trans (hE ψ _)

end Group

end Hopf.RibbonCompletion.DiffOp.AdjointSanity

namespace Supplements.QuantumDModule.AdjointSanity

/-- A central group-like element acts trivially. -/
theorem adjoint_eq_one {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
    [𝓡.LOperators] {x : (locallyFinitePart k U).1} (h : IsGroupLikeElem k (x : U))
    (hx : ∀ y, (x : U) * y = y * x) : DiffOp.adjoint 𝓡 x = 1 := by
  rw [adjoint_eq_sum 𝓡 (Finset.univ : Finset Unit) (fun _ => (x : U)) (fun _ => x)
    (by simp [h.comul_eq_tmul_self]), Finset.univ_unique, Finset.sum_singleton,
    DiffOp.AdjointSanity.rightTranslation_central 𝓡 hx, ← map_mul, h.mul_antipode_cancel, map_one]

end Supplements.QuantumDModule.AdjointSanity

end
