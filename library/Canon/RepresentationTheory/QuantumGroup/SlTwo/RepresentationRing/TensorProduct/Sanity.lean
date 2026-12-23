import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.TensorProduct
import Canon.Hadic.Bialgebra
import Canon.Lemmas.SharedLemmasB.HadicSlTwo
import Canon.Lemmas.Hadic.Bialgebra
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Irreducible.Sanity

/-!
# Tests for the coproduct of `U_h(sl₂)` and for tensor products of representations

* The coproduct: its values on `H`, `E`, `F`, which determine it; `K` is group-like; it is
  coassociative and has a counit; it is the coproduct `QuantumGroup.UhB.comul` of the other
  construction of `U_h(sl₂)`; it is not cocommutative.
* The tensor product: the action of `H`, `E`, `F` and `K` on `x ⊗ y`; the rank; homomorphisms; the
  associativity and unit isomorphisms; in `V_1 ⊗ V_1` the vector `v_0 ⊗ v_1 - v v_1 ⊗ v_0` is
  invariant, and the exchange of the two factors is not a homomorphism.
-/

noncomputable section

open PowerSeries TensorProduct QuantumSl2 QuantumSl2.CartanSeries

universe u v w u' v'

namespace ComparisonTheorems.RepresentationRing.TensorSanity

/-! ### The coproduct -/

/-- Value: `Δ(H) = H ⊗ 1 + 1 ⊗ H`. -/
theorem comul_H : comul (gen 0 .H) =
    Hadic.tmul ℚ (gen 0 .H) 1 + Hadic.tmul ℚ 1 (gen 0 .H) :=
  TensorPower.lift_gen _ evalSeries_comulGen 0 .H

/-- Value: `Δ(E) = E ⊗ 1 + K ⊗ E`. -/
theorem comul_E : comul (gen 0 .E) =
    Hadic.tmul ℚ (gen 0 .E) 1 + Hadic.tmul ℚ (K 0) (gen 0 .E) :=
  TensorPower.lift_gen _ evalSeries_comulGen 0 .E

/-- Value: `Δ(F) = F ⊗ K⁻¹ + 1 ⊗ F`. -/
theorem comul_F : comul (gen 0 .F) =
    Hadic.tmul ℚ (gen 0 .F) (Kinv 0) + Hadic.tmul ℚ 1 (gen 0 .F) :=
  TensorPower.lift_gen _ evalSeries_comulGen 0 .F

/-- The coproduct is the only map of algebras with its values on `H`, `E` and `F`. -/
theorem eq_comul (φ : Uh →ₐ[ℚ⟦X⟧] Hadic.completedTensor ℚ Uh Uh)
    (hH : φ (gen 0 .H) = Hadic.tmul ℚ (gen 0 .H) 1 + Hadic.tmul ℚ 1 (gen 0 .H))
    (hE : φ (gen 0 .E) = Hadic.tmul ℚ (gen 0 .E) 1 + Hadic.tmul ℚ (K 0) (gen 0 .E))
    (hF : φ (gen 0 .F) = Hadic.tmul ℚ (gen 0 .F) (Kinv 0) + Hadic.tmul ℚ 1 (gen 0 .F)) :
    φ = comul :=
  TensorPower.hom_ext fun i g => by
    obtain rfl := Subsingleton.elim 0 i
    cases g
    · exact hH.trans comul_H.symm
    · exact hE.trans comul_E.symm
    · exact hF.trans comul_F.symm

/-- The elements `exp (s h H)` are group-like. -/
theorem comul_expElt (s : ℚ) : comul (expElt s (gen 0 .H)) =
    Hadic.tmul ℚ (expElt s (gen 0 .H)) (expElt s (gen 0 .H)) := by
  have hc : Commute (Hadic.inl ℚ Uh Uh (gen 0 .H)) (Hadic.inr ℚ Uh Uh (gen 0 .H)) := by
    rw [commute_iff_eq, Hadic.inl_mul_inr, Hadic.inr_mul_inl]
  rw [map_expElt, comul_H, ← Hadic.inl_apply, ← Hadic.inr_apply, expElt_add _ hc,
    ← map_expElt, ← map_expElt, Hadic.inl_mul_inr]

/-- Value: `Δ(K) = K ⊗ K`. -/
theorem comul_K : comul (K 0) = Hadic.tmul ℚ (K 0) (K 0) := by
  rw [StructureMaps.K_eq_expElt, comul_expElt]

/-- Value: `Δ(K⁻¹) = K⁻¹ ⊗ K⁻¹`. -/
theorem comul_Kinv : comul (Kinv 0) = Hadic.tmul ℚ (Kinv 0) (Kinv 0) := by
  rw [StructureMaps.Kinv_eq_expElt, comul_expElt]

/-- The coproduct is the one of the `h`-adic quantum group of the Cartan datum of type `A₁` at
`v = exp (h / 2)`, under an isomorphism of the two algebras that preserves `E`, `F` and `H`. -/
theorem exists_algEquiv_comul :
    ∃ e : Uh ≃ₐ[ℚ⟦X⟧] QuantumGroup.UhB ℚ (QuantumGroup.CartanDatum.typeA 1) (C (1 / 2)),
      e (gen 0 .E) = QuantumGroup.UhB.E _ _ _ 0 ∧ e (gen 0 .F) = QuantumGroup.UhB.F _ _ _ 0 ∧
        e (gen 0 .H) = QuantumGroup.UhB.H _ _ _ 0 ∧
          ∀ x, Hadic.completedTensorMap ℚ e.toAlgHom e.toAlgHom (comul x) =
            QuantumGroup.UhB.comul ℚ (QuantumGroup.CartanDatum.typeA 1) (C (1 / 2)) (e x) := by
  obtain ⟨e, hE, hF, hH, hK⟩ : ∃ e : Uh ≃ₐ[ℚ⟦X⟧]
      QuantumGroup.UhB ℚ (QuantumGroup.CartanDatum.typeA 1) (C (1 / 2)),
      e (gen 0 .E) = QuantumGroup.UhB.E _ _ _ 0 ∧ e (gen 0 .F) = QuantumGroup.UhB.F _ _ _ 0 ∧
        e (gen 0 .H) = QuantumGroup.UhB.H _ _ _ 0 ∧
          e (K 0) = QuantumGroup.UhB.K ℚ (QuantumGroup.CartanDatum.typeA 1) (C (1 / 2)) 0 :=
    SharedLemmasB.exists_algEquiv_uhSlTwo
  refine ⟨e, hE, hF, hH, fun x => ?_⟩
  have hK' : e (Kinv 0) = ((QuantumGroup.UhB.K ℚ (QuantumGroup.CartanDatum.typeA 1)
      (C (1 / 2)) 0)⁻¹ : (QuantumGroup.UhB ℚ (QuantumGroup.CartanDatum.typeA 1) (C (1 / 2)))ˣ) := by
    refine Units.eq_inv_of_mul_eq_one_left ?_
    rw [← hK, ← map_mul, UhRibbon.K_mul_Kinv, map_one]
  let φ := Hadic.completedTensorMap ℚ e.toAlgHom e.toAlgHom
  have hφ : ∀ a b a' b' : Uh, φ (Hadic.tmul ℚ a b + Hadic.tmul ℚ a' b') =
      Hadic.tmul ℚ (e a) (e b) + Hadic.tmul ℚ (e a') (e b') := fun a b a' b' => map_add φ _ _
  have h1 : e 1 = 1 := map_one e
  have key : φ.comp comul = (QuantumGroup.UhB.comul ℚ (QuantumGroup.CartanDatum.typeA 1)
      (C (1 / 2))).comp e.toAlgHom := by
    refine TensorPower.hom_ext fun i g => ?_
    obtain rfl := Subsingleton.elim 0 i
    change φ (comul (gen 0 g)) = QuantumGroup.UhB.comul _ _ _ (e (gen 0 g))
    cases g
    · refine ((congrArg φ comul_H).trans (hφ _ _ _ _)).trans (Eq.trans ?_
        ((congrArg _ hH).trans (QuantumGroup.UhB.comul_H ℚ _ _ 0)).symm)
      exact congrArg₂ (· + ·) (congrArg₂ _ hH h1) (congrArg₂ _ h1 hH)
    · refine ((congrArg φ comul_E).trans (hφ _ _ _ _)).trans (Eq.trans ?_
        ((congrArg _ hE).trans (QuantumGroup.UhB.comul_E ℚ _ _ 0)).symm)
      exact congrArg₂ (· + ·) (congrArg₂ _ hE h1) (congrArg₂ _ hK hE)
    · refine ((congrArg φ comul_F).trans (hφ _ _ _ _)).trans (Eq.trans ?_
        ((congrArg _ hF).trans (QuantumGroup.UhB.comul_F ℚ _ _ 0)).symm)
      exact congrArg₂ (· + ·) (congrArg₂ _ hF hK') (congrArg₂ _ h1 hF)
  exact AlgHom.congr_fun key x

/-- Both sides of the coassociativity law agree on an element `x` with `Δ(x) = x ⊗ a + b ⊗ x`, where
`a` and `b` are group-like. -/
theorem coassoc_apply {k A : Type*} [CommRing k] [Ring A] [Algebra k⟦X⟧ A]
    (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A) {x a b : A} (ha : Δ a = Hadic.tmul k a a)
    (hb : Δ b = Hadic.tmul k b b) (hx : Δ x = Hadic.tmul k x a + Hadic.tmul k b x) :
    (Hadic.completedTensorAssoc k A).comp ((Hadic.completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)).comp Δ)
      x = (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ).comp Δ x := by
  simp only [AlgHom.comp_apply, hx, map_add, Hadic.completedTensorMap_tmul, AlgHom.id_apply, ha, hb,
    Hadic.add_tmul, Hadic.tmul_add, Hadic.completedTensorAssoc_tmul, add_assoc]

/-- Both counit laws hold at an element `x` with `Δ(x) = x ⊗ a + b ⊗ x` and `ε(x) = 0`, where
`ε(a) = ε(b) = 1`. -/
theorem counit_apply {k A : Type*} [CommRing k] [Ring A] [Algebra k⟦X⟧ A]
    (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧) {x a b : A} (ha : ε a = 1)
    (hb : ε b = 1) (h0 : ε x = 0) (hx : Δ x = Hadic.tmul k x a + Hadic.tmul k b x) :
    (Hadic.completedTensorMap k ε (AlgHom.id k⟦X⟧ A)).comp Δ x = Hadic.inr k k⟦X⟧ A x ∧
      (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ A) ε).comp Δ x = Hadic.inl k A k⟦X⟧ x := by
  simp only [AlgHom.comp_apply, hx, map_add, Hadic.completedTensorMap_tmul, AlgHom.id_apply, ha, hb,
    h0, Hadic.zero_tmul, Hadic.tmul_zero, zero_add, add_zero, Hadic.inl_apply, Hadic.inr_apply,
    and_self]

/-- The coproduct is coassociative. -/
theorem isCoassociative_comul : Hadic.IsCoassociative ℚ Uh comul := by
  have hr : ∀ (φ ψ : Uh →ₐ[ℚ⟦X⟧] Hadic.completedTensor ℚ Uh (Hadic.completedTensor ℚ Uh Uh)),
      (∀ g, φ (gen 0 g) = ψ (gen 0 g)) → φ = ψ := fun φ ψ h =>
    TensorPower.hom_ext fun i g => Subsingleton.elim 0 i ▸ h g
  have h1 : comul 1 = Hadic.tmul ℚ 1 1 := (map_one comul).trans (Hadic.tmul_one_one ℚ).symm
  refine hr _ _ fun g => ?_
  cases g
  · exact coassoc_apply comul h1 h1 comul_H
  · exact coassoc_apply comul h1 comul_K comul_E
  · exact coassoc_apply comul comul_Kinv h1 comul_F

/-- With the coproduct and the counit that vanishes on `H`, `E` and `F`, the algebra `U_h(sl₂)` is a
topological bialgebra. -/
theorem exists_isBialgebra :
    ∃ ε : Uh →ₐ[ℚ⟦X⟧] ℚ⟦X⟧, (∀ g, ε (gen 0 g) = 0) ∧ Hadic.IsBialgebra ℚ comul ε := by
  obtain ⟨e, hE, hF, hH, -⟩ := exists_algEquiv_comul
  obtain ⟨ε, hε⟩ : ∃ ε : Uh →ₐ[ℚ⟦X⟧] ℚ⟦X⟧, ∀ g, ε (gen 0 g) = 0 := by
    refine ⟨(QuantumGroup.UhB.counit ℚ _ _).comp e.toAlgHom, fun g => ?_⟩
    change QuantumGroup.UhB.counit ℚ _ _ (e (gen 0 g)) = 0
    cases g
    · exact (congrArg _ hH).trans (QuantumGroup.UhB.counit_H ℚ _ _ 0)
    · exact (congrArg _ hE).trans (QuantumGroup.UhB.counit_E ℚ _ _ 0)
    · exact (congrArg _ hF).trans (QuantumGroup.UhB.counit_F ℚ _ _ 0)
  have hexp : ∀ s, ε (expElt s (gen 0 .H)) = 1 := fun s => by
    rw [map_expElt, hε, expElt_apply_zero]
  have hK : ε (K 0) = 1 := by rw [StructureMaps.K_eq_expElt, hexp]
  have hK' : ε (Kinv 0) = 1 := by rw [StructureMaps.Kinv_eq_expElt, hexp]
  have key : ∀ g, (Hadic.completedTensorMap ℚ ε (AlgHom.id ℚ⟦X⟧ Uh)).comp comul (gen 0 g) =
        Hadic.inr ℚ ℚ⟦X⟧ Uh (gen 0 g) ∧
      (Hadic.completedTensorMap ℚ (AlgHom.id ℚ⟦X⟧ Uh) ε).comp comul (gen 0 g) =
        Hadic.inl ℚ Uh ℚ⟦X⟧ (gen 0 g)
    | .H => counit_apply comul ε (map_one ε) (map_one ε) (hε _) comul_H
    | .E => counit_apply comul ε (map_one ε) hK (hε _) comul_E
    | .F => counit_apply comul ε hK' (map_one ε) (hε _) comul_F
  have hl : (Hadic.completedTensorMap ℚ ε (AlgHom.id ℚ⟦X⟧ Uh)).comp comul = Hadic.inr ℚ ℚ⟦X⟧ Uh :=
    TensorPower.hom_ext fun i g => Subsingleton.elim 0 i ▸ (key g).1
  have hr : (Hadic.completedTensorMap ℚ (AlgHom.id ℚ⟦X⟧ Uh) ε).comp comul = Hadic.inl ℚ Uh ℚ⟦X⟧ :=
    TensorPower.hom_ext fun i g => Subsingleton.elim 0 i ▸ (key g).2
  exact ⟨ε, hε, isCoassociative_comul, fun x => AlgHom.congr_fun hl x,
    fun x => AlgHom.congr_fun hr x⟩

/-! ### The tensor product -/

/-- The vector `x ⊗ y` of the representation `V ⊗ W`. -/
def vec {V : FinRep.{u}} {W : FinRep.{v}} (x : V) (y : W) : tensor V W :=
  x ⊗ₜ[ℚ⟦X⟧] y

section Action

variable {U : FinRep.{w}} {V : FinRep.{u}} {W : FinRep.{v}}

/-- The element `b ⊗ c` of the completed tensor square sends `x ⊗ y` to `b x ⊗ c y`. -/
theorem completionLift_tmul (b c : Uh) (x : V) (y : W) :
    Hadic.completionLift ℚ (Hadic.tensorEnd ℚ V W) (Hadic.tmul ℚ b c) (x ⊗ₜ[ℚ⟦X⟧] y) =
      (b • x) ⊗ₜ[ℚ⟦X⟧] (c • y) :=
  LinearMap.congr_fun (Hadic.completionLift_toCompletion ℚ (Hadic.tensorEnd ℚ V W) (b ⊗ₜ c)) _

/-- The action on `x ⊗ y` of an element `a` with `Δ(a) = b ⊗ c`. -/
theorem smul_vec {a b c : Uh} (h : comul a = Hadic.tmul ℚ b c) (x : V) (y : W) :
    a • vec x y = vec (b • x) (c • y) :=
  (congrArg (fun t => Hadic.completionLift ℚ (Hadic.tensorEnd ℚ V W) t (x ⊗ₜ[ℚ⟦X⟧] y)) h).trans
    (completionLift_tmul b c x y)

/-- The action on `x ⊗ y` of an element `a` with `Δ(a) = b ⊗ c + b' ⊗ c'`. -/
theorem smul_vec_add {a b c b' c' : Uh} (h : comul a = Hadic.tmul ℚ b c + Hadic.tmul ℚ b' c')
    (x : V) (y : W) : a • vec x y = vec (b • x) (c • y) + vec (b' • x) (c' • y) := by
  let ρ := Hadic.completionLift ℚ (Hadic.tensorEnd (A := Uh) (B := Uh) ℚ V W)
  refine (congrArg (fun t => ρ t (x ⊗ₜ[ℚ⟦X⟧] y)) h).trans ?_
  rw [map_add]
  exact congrArg₂ (· + ·) (completionLift_tmul b c x y) (completionLift_tmul b' c' x y)

/-- Value: `H (x ⊗ y) = H x ⊗ y + x ⊗ H y`. -/
theorem H_smul_vec (x : V) (y : W) : (gen 0 .H : Uh) • vec x y =
    vec ((gen 0 .H : Uh) • x) y + vec x ((gen 0 .H : Uh) • y) := by
  rw [smul_vec_add comul_H, one_smul, one_smul]

/-- Value: `E (x ⊗ y) = E x ⊗ y + K x ⊗ E y`. -/
theorem E_smul_vec (x : V) (y : W) : (gen 0 .E : Uh) • vec x y =
    vec ((gen 0 .E : Uh) • x) y + vec ((K 0 : Uh) • x) ((gen 0 .E : Uh) • y) := by
  rw [smul_vec_add comul_E, one_smul]

/-- Value: `F (x ⊗ y) = F x ⊗ K⁻¹ y + x ⊗ F y`. -/
theorem F_smul_vec (x : V) (y : W) : (gen 0 .F : Uh) • vec x y =
    vec ((gen 0 .F : Uh) • x) ((Kinv 0 : Uh) • y) + vec x ((gen 0 .F : Uh) • y) := by
  rw [smul_vec_add comul_F, one_smul]

/-- Value: `K (x ⊗ y) = K x ⊗ K y`. -/
theorem K_smul_vec (x : V) (y : W) : (K 0 : Uh) • vec x y = vec ((K 0 : Uh) • x) ((K 0 : Uh) • y) :=
  smul_vec comul_K x y

/-- Value: `K⁻¹ (x ⊗ y) = K⁻¹ x ⊗ K⁻¹ y`. -/
theorem Kinv_smul_vec (x : V) (y : W) :
    (Kinv 0 : Uh) • vec x y = vec ((Kinv 0 : Uh) • x) ((Kinv 0 : Uh) • y) :=
  smul_vec comul_Kinv x y

/-- The rank of a tensor product is the product of the ranks. -/
theorem finrank_tensor (V : FinRep.{u}) (W : FinRep.{v}) : Module.finrank ℚ⟦X⟧ (tensor V W) =
    Module.finrank ℚ⟦X⟧ V * Module.finrank ℚ⟦X⟧ W :=
  Module.finrank_tensorProduct

/-- A linear map of representations that commutes with `H`, `E` and `F` is a homomorphism. -/
theorem map_smul_of_gen (J : V →ₗ[ℚ⟦X⟧] W)
    (h : ∀ g x, J ((gen 0 g : Uh) • x) = (gen 0 g : Uh) • J x) (a : Uh) (x : V) :
    J (a • x) = a • J x :=
  have := SharedLemmasB.HadicSlTwo.isAdicComplete_of_free (V := W)
  UhRibbon.intertwine (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ V) (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ W) J
    (fun i g x => Subsingleton.elim 0 i ▸ h g x) a x

/-- The tensor product of two homomorphisms is a homomorphism. -/
theorem exists_map {V' : FinRep.{u'}} {W' : FinRep.{v'}} (f : V →ₗ[Uh] V') (g : W →ₗ[Uh] W') :
    ∃ k : tensor V W →ₗ[Uh] tensor V' W', ∀ x y, k (vec x y) = vec (f x) (g y) := by
  let J : tensor V W →ₗ[ℚ⟦X⟧] tensor V' W' :=
    TensorProduct.map (f.restrictScalars ℚ⟦X⟧) (g.restrictScalars ℚ⟦X⟧)
  have hJ : ∀ x y, J (vec x y) = vec (f x) (g y) := fun _ _ => rfl
  refine ⟨{ J with map_smul' := map_smul_of_gen J fun a => ?_ }, hJ⟩
  refine LinearMap.congr_fun (f := J.comp (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ (tensor V W) (gen 0 a : Uh)))
    (g := (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ (tensor V' W') (gen 0 a : Uh)).comp J)
    (TensorProduct.ext' fun x y => ?_)
  change J ((gen 0 a : Uh) • vec x y) = (gen 0 a : Uh) • J (vec x y)
  cases a
  · rw [H_smul_vec, map_add, hJ, hJ, hJ, H_smul_vec, map_smul, map_smul]
  · rw [E_smul_vec, map_add, hJ, hJ, hJ, E_smul_vec, map_smul, map_smul, map_smul]
  · rw [F_smul_vec, map_add, hJ, hJ, hJ, F_smul_vec, map_smul, map_smul, map_smul]

/-- The tensor product is associative. -/
theorem exists_assoc (U : FinRep.{w}) (V : FinRep.{u}) (W : FinRep.{v}) :
    ∃ e : tensor (tensor U V) W ≃ₗ[Uh] tensor U (tensor V W),
      ∀ x y z, e (vec (vec x y) z) = vec x (vec y z) := by
  let J : tensor (tensor U V) W ≃ₗ[ℚ⟦X⟧] tensor U (tensor V W) :=
    TensorProduct.assoc ℚ⟦X⟧ U V W
  have hJ : ∀ x y z, J (vec (vec x y) z) = vec x (vec y z) := fun _ _ _ => rfl
  have hl : ∀ (x x' : tensor U V) (z : W), J (vec (x + x') z) = J (vec x z) + J (vec x' z) :=
    fun x x' z => (congrArg J (TensorProduct.add_tmul x x' z)).trans (map_add J _ _)
  have hr : ∀ (x : U) (z z' : tensor V W), vec x (z + z') = vec x z + vec x z' :=
    fun x z z' => TensorProduct.tmul_add x z z'
  refine ⟨{ J with map_smul' := map_smul_of_gen J.toLinearMap fun a => ?_ }, hJ⟩
  refine LinearMap.congr_fun (f := J.toLinearMap.comp
    (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ (tensor (tensor U V) W) (gen 0 a : Uh)))
    (g := (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ (tensor U (tensor V W)) (gen 0 a : Uh)).comp J.toLinearMap)
    (TensorProduct.ext_threefold fun x y z => ?_)
  change J ((gen 0 a : Uh) • vec (vec x y) z) = (gen 0 a : Uh) • J (vec (vec x y) z)
  cases a
  · rw [H_smul_vec, H_smul_vec, map_add, hl, hJ, hJ, hJ, hJ, H_smul_vec, H_smul_vec, hr, add_assoc]
  · rw [E_smul_vec, E_smul_vec, K_smul_vec, map_add, hl, hJ, hJ, hJ, hJ, E_smul_vec, E_smul_vec, hr,
      add_assoc]
  · rw [F_smul_vec, F_smul_vec, map_add, hl, hJ, hJ, hJ, hJ, F_smul_vec, F_smul_vec, Kinv_smul_vec,
      hr, add_assoc]

/-- The elements `K` and `K⁻¹` act trivially on `V_0`. -/
theorem K_smul_irrep_zero (x : irrep 0) : (K 0 : Uh) • x = x ∧ (Kinv 0 : Uh) • x = x := by
  rw [← (IrrepSanity.basis 0).sum_repr x, Fin.sum_univ_one, smul_comm, smul_comm (Kinv 0 : Uh),
    IrrepSanity.basis_apply, IrrepSanity.K_smul_vec, IrrepSanity.Kinv_smul_vec]
  simp

/-- The trivial representation `V_0` is a unit for the tensor product. -/
theorem exists_unit (W : FinRep.{v}) :
    (∃ e : tensor (irrep 0) W ≃ₗ[Uh] W, ∀ y, e (vec (IrrepSanity.vec 0 0) y) = y) ∧
      ∃ e : tensor W (irrep 0) ≃ₗ[Uh] W, ∀ y, e (vec y (IrrepSanity.vec 0 0)) = y := by
  let c : irrep 0 ≃ₗ[ℚ⟦X⟧] ℚ⟦X⟧ := LinearEquiv.funUnique (Fin 1) ℚ⟦X⟧ ℚ⟦X⟧
  have hc : c (IrrepSanity.vec 0 0) = 1 := rfl
  constructor
  · let J : tensor (irrep 0) W ≃ₗ[ℚ⟦X⟧] W :=
      (TensorProduct.congr c (LinearEquiv.refl ℚ⟦X⟧ W)).trans (TensorProduct.lid ℚ⟦X⟧ W)
    have hJ : ∀ x y, J (vec x y) = c x • y := fun _ _ => rfl
    refine ⟨{ J with map_smul' := map_smul_of_gen J.toLinearMap fun a => ?_ }, fun y => ?_⟩
    · refine LinearMap.congr_fun (f := J.toLinearMap.comp
        (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ (tensor (irrep 0) W) (gen 0 a : Uh)))
        (g := (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ W (gen 0 a : Uh)).comp J.toLinearMap)
        (TensorProduct.ext' fun x y => ?_)
      change J ((gen 0 a : Uh) • vec x y) = (gen 0 a : Uh) • J (vec x y)
      cases a
      · rw [H_smul_vec, map_add, hJ, hJ, hJ, IrrepSanity.gen_smul_irrep_zero, map_zero, zero_smul,
          zero_add, smul_comm]
      · rw [E_smul_vec, map_add, hJ, hJ, hJ, IrrepSanity.gen_smul_irrep_zero, map_zero, zero_smul,
          zero_add, (K_smul_irrep_zero x).1, smul_comm]
      · rw [F_smul_vec, map_add, hJ, hJ, hJ, IrrepSanity.gen_smul_irrep_zero, map_zero, zero_smul,
          zero_add, smul_comm]
    · exact (hJ _ y).trans (by rw [hc, one_smul])
  · let J : tensor W (irrep 0) ≃ₗ[ℚ⟦X⟧] W :=
      (TensorProduct.congr (LinearEquiv.refl ℚ⟦X⟧ W) c).trans (TensorProduct.rid ℚ⟦X⟧ W)
    have hJ : ∀ y x, J (vec y x) = c x • y := fun _ _ => rfl
    refine ⟨{ J with map_smul' := map_smul_of_gen J.toLinearMap fun a => ?_ }, fun y => ?_⟩
    · refine LinearMap.congr_fun (f := J.toLinearMap.comp
        (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ (tensor W (irrep 0)) (gen 0 a : Uh)))
        (g := (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ W (gen 0 a : Uh)).comp J.toLinearMap)
        (TensorProduct.ext' fun y x => ?_)
      change J ((gen 0 a : Uh) • vec y x) = (gen 0 a : Uh) • J (vec y x)
      cases a
      · rw [H_smul_vec, map_add, hJ, hJ, hJ, IrrepSanity.gen_smul_irrep_zero, map_zero, zero_smul,
          add_zero, smul_comm]
      · rw [E_smul_vec, map_add, hJ, hJ, hJ, IrrepSanity.gen_smul_irrep_zero, map_zero, zero_smul,
          add_zero, smul_comm]
      · rw [F_smul_vec, map_add, hJ, hJ, hJ, IrrepSanity.gen_smul_irrep_zero, map_zero, zero_smul,
          add_zero, (K_smul_irrep_zero x).2, smul_comm]
    · exact (hJ y _).trans (by rw [hc, one_smul])

end Action

section Square

open IrrepSanity (E_F_smul_vec_one)

/-- The vectors `v_0` and `v_1` of `V_1`. -/
theorem smul_vec_one : (gen 0 .E : Uh) • IrrepSanity.vec 1 0 = 0 ∧
    (gen 0 .F : Uh) • IrrepSanity.vec 1 1 = 0 ∧
    (K 0 : Uh) • IrrepSanity.vec 1 0 = (vUnit : ℚ⟦X⟧) • IrrepSanity.vec 1 0 ∧
    (Kinv 0 : Uh) • IrrepSanity.vec 1 1 = (vUnit : ℚ⟦X⟧) • IrrepSanity.vec 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IrrepSanity.E_smul_vec, IrrepSanity.vec_eq_zero 1 (0 - 1) (by omega), smul_zero]
  · rw [IrrepSanity.F_smul_vec, IrrepSanity.vec_eq_zero 1 (1 + 1) (by omega), smul_zero]
  · rw [IrrepSanity.K_smul_vec]
    simp
  · rw [IrrepSanity.Kinv_smul_vec]
    norm_num

/-- Example: the vector `v_0 ⊗ v_1 - v v_1 ⊗ v_0` of `V_1 ⊗ V_1` is invariant. -/
theorem gen_smul_invariant (g : Generator) : (gen 0 g : Uh) •
    (vec (IrrepSanity.vec 1 0) (IrrepSanity.vec 1 1) -
      (vUnit : ℚ⟦X⟧) • vec (IrrepSanity.vec 1 1) (IrrepSanity.vec 1 0)) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := smul_vec_one
  obtain ⟨h5, h6⟩ := E_F_smul_vec_one
  have h0 : ∀ x : irrep 1, vec (0 : irrep 1) x = 0 ∧ vec x (0 : irrep 1) = 0 := fun x =>
    ⟨TensorProduct.zero_tmul _ x, TensorProduct.tmul_zero _ x⟩
  have hs : ∀ (c : ℚ⟦X⟧) (x y : irrep 1),
      vec (c • x) y = c • vec x y ∧ vec x (c • y) = c • vec x y := fun c x y =>
    ⟨TensorProduct.smul_tmul' c x y, TensorProduct.tmul_smul c x y⟩
  rw [smul_sub, smul_comm]
  cases g
  · rw [H_smul_vec, H_smul_vec, IrrepSanity.H_smul_vec, IrrepSanity.H_smul_vec, (hs _ _ _).1,
      (hs _ _ _).1, (hs _ _ _).2, (hs _ _ _).2]
    simp
  · rw [E_smul_vec, E_smul_vec, h1, h3, h5, (h0 _).1, (h0 _).2, (hs _ _ _).1, zero_add, add_zero,
      sub_self]
  · rw [F_smul_vec, F_smul_vec, h2, h4, h6, (h0 _).1, (h0 _).2, (hs _ _ _).2, zero_add, add_zero,
      sub_self]

/-- The series `v = exp (h / 2)` does not fix the vector `v_0 ⊗ v_0`. -/
theorem vUnit_smul_vec_ne : (vUnit : ℚ⟦X⟧) • vec (IrrepSanity.vec 1 0) (IrrepSanity.vec 1 0) ≠
    vec (IrrepSanity.vec 1 0) (IrrepSanity.vec 1 0) := fun h => by
  let c : irrep 1 →ₗ[ℚ⟦X⟧] ℚ⟦X⟧ := LinearMap.proj (0 : Fin 2)
  let J : tensor (irrep 1) (irrep 1) →ₗ[ℚ⟦X⟧] ℚ⟦X⟧ :=
    (TensorProduct.lid ℚ⟦X⟧ ℚ⟦X⟧).toLinearMap.comp (TensorProduct.map c c)
  have hJ : J (vec (IrrepSanity.vec 1 0) (IrrepSanity.vec 1 0)) = 1 := one_mul 1
  have h1 := congrArg J h
  rw [map_smul, hJ, smul_eq_mul, mul_one] at h1
  have h2 := congrArg (coeff 1) h1
  have h3 : coeff 1 (vUnit : ℚ⟦X⟧) = 1 / 2 := by
    rw [← pow_one (vUnit : ℚ⟦X⟧), UhRibbon.vUnit_pow, coeff_rescale, coeff_exp]
    norm_num
  rw [h3, coeff_one] at h2
  norm_num at h2

/-- The exchange of the two factors of `V_1 ⊗ V_1` is not a homomorphism. -/
theorem not_exists_flip : ¬ ∃ e : tensor (irrep 1) (irrep 1) →ₗ[Uh] tensor (irrep 1) (irrep 1),
    ∀ x y, e (vec x y) = vec y x := by
  rintro ⟨e, he⟩
  obtain ⟨h1, -, h3, -⟩ := smul_vec_one
  have h := map_smul e (gen 0 .E) (vec (IrrepSanity.vec 1 0) (IrrepSanity.vec 1 1))
  have h0 : ∀ x : irrep 1, vec (0 : irrep 1) x = 0 ∧ vec x (0 : irrep 1) = 0 := fun x =>
    ⟨TensorProduct.zero_tmul _ x, TensorProduct.tmul_zero _ x⟩
  rw [E_smul_vec, he, E_smul_vec, h1, h3, E_F_smul_vec_one.1, (h0 _).1, (h0 _).2, zero_add,
    add_zero, he] at h
  exact vUnit_smul_vec_ne ((TensorProduct.tmul_smul _ _ _).symm.trans h)

/-- The coproduct is not cocommutative. -/
theorem completedTensorComm_comul_ne :
    Hadic.completedTensorComm ℚ Uh Uh (comul (gen 0 .E)) ≠ comul (gen 0 .E) := fun h => by
  obtain ⟨h1, -, h3, -⟩ := smul_vec_one
  let ρ := Hadic.completionLift ℚ (Hadic.tensorEnd (A := Uh) (B := Uh) ℚ (irrep 1) (irrep 1))
  have hρ : ∀ (a b a' b' : Uh) (x y : irrep 1), ρ (Hadic.tmul ℚ a b + Hadic.tmul ℚ a' b')
      (x ⊗ₜ[ℚ⟦X⟧] y) = vec (a • x) (b • y) + vec (a' • x) (b' • y) := fun a b a' b' x y => by
    rw [map_add]
    exact congrArg₂ (· + ·) (completionLift_tmul a b x y) (completionLift_tmul a' b' x y)
  have h0 : Hadic.completedTensorComm ℚ Uh Uh (comul (gen 0 .E)) =
      Hadic.tmul ℚ 1 (gen 0 .E) + Hadic.tmul ℚ (gen 0 .E) (K 0) := by
    rw [comul_E, map_add, Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul]
  have key := (hρ _ _ _ _ _ _).symm.trans ((congrArg (fun t => ρ t
    (IrrepSanity.vec 1 1 ⊗ₜ IrrepSanity.vec 1 0)) ((h0.symm.trans h).trans comul_E)).trans
      (hρ _ _ _ _ _ _))
  have h2 : ∀ x : irrep 1, vec x (0 : irrep 1) = 0 := fun x => TensorProduct.tmul_zero _ x
  rw [h1, h2, h2, h3, E_F_smul_vec_one.1, one_smul, zero_add, add_zero] at key
  exact vUnit_smul_vec_ne ((TensorProduct.tmul_smul _ _ _).symm.trans key)

end Square

end ComparisonTheorems.RepresentationRing.TensorSanity

end
