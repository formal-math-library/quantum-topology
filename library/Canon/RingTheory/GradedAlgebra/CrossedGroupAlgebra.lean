import Canon.RingTheory.GradedAlgebra.GroupGraded
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open TensorProduct

universe w

variable {π π' K L L' : Type*} [Group π] [Group π'] [CommRing K]
  [Ring L] [Algebra K L] [Ring L'] [Algebra K L']

def LinearMap.projectiveTrace (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] : (M →ₗ[R] M) →ₗ[R] R :=
  contractLeft R M ∘ₗ (dualTensorHomEquiv R M M).symm.toLinearMap

structure IsCrossedGroupAlgebra (𝒜 : π → Submodule K L) (η : LinearMap.BilinForm K L)
    (φ : π →* L ≃ₐ[K] L) : Prop extends IsGroupGradedFrobenius 𝒜 η where
  map_mem : ∀ (β : π) ⦃α : π⦄ ⦃a : L⦄, a ∈ 𝒜 α → φ β a ∈ 𝒜 (β * α * β⁻¹)
  form_map : ∀ (β : π) (a b : L), η (φ β a) (φ β b) = η a b
  map_eq_self : ∀ ⦃β : π⦄ ⦃a : L⦄, a ∈ 𝒜 β → φ β a = a
  map_mul_eq : ∀ ⦃α β : π⦄ ⦃a b : L⦄, a ∈ 𝒜 α → b ∈ 𝒜 β → φ β a * b = b * a
  trace_eq : ∀ ⦃α β : π⦄ ⦃c : L⦄, c ∈ 𝒜 (α * β * α⁻¹ * β⁻¹) →
    ∀ [Module.Finite K (𝒜 α)] [Module.Projective K (𝒜 α)] [Module.Finite K (𝒜 β)]
      [Module.Projective K (𝒜 β)] (h₁ : ∀ a ∈ 𝒜 α, c * φ β a ∈ 𝒜 α)
      (h₂ : ∀ b ∈ 𝒜 β, φ α⁻¹ (c * b) ∈ 𝒜 β),
      LinearMap.projectiveTrace K (𝒜 α) ((LinearMap.mulLeft K c ∘ₗ (φ β).toLinearMap).restrict h₁) =
        LinearMap.projectiveTrace K (𝒜 β)
          (((φ α⁻¹).toLinearMap ∘ₗ LinearMap.mulLeft K c).restrict h₂)

namespace CrossedGroupAlgebra

def restrictAction (S : Subalgebra K L) (φ : π →* L ≃ₐ[K] L) (hS : ∀ β, ∀ x ∈ S, φ β x ∈ S) :
    π →* S ≃ₐ[K] S where
  toFun β :=
    { toFun := fun x => ⟨φ β x, hS β x x.2⟩
      invFun := fun x => ⟨φ β⁻¹ x, hS β⁻¹ x x.2⟩
      left_inv := fun x => Subtype.ext <| show φ β⁻¹ (φ β x) = x by
        rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
      right_inv := fun x => Subtype.ext <| show φ β (φ β⁻¹ x) = x by
        rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
      map_mul' := fun x y => Subtype.ext <| map_mul (φ β) x.1 y.1
      map_add' := fun x y => Subtype.ext <| map_add (φ β) x.1 y.1
      commutes' := fun r => Subtype.ext <| (φ β).commutes r }
  map_one' := AlgEquiv.ext fun x => Subtype.ext <| show φ 1 x = x by
    rw [map_one, AlgEquiv.one_apply]
  map_mul' β γ := AlgEquiv.ext fun x => Subtype.ext <| show φ (β * γ) x = φ β (φ γ x) by
    rw [map_mul, AlgEquiv.mul_apply]

def carrierAction (𝒜 : π → Submodule K L) (φ : π →* L ≃ₐ[K] L)
    (h : ∀ β α, ∀ x ∈ 𝒜 α, φ β x ∈ 𝒜 (β * α * β⁻¹)) :
    π →* GroupGrading.carrier 𝒜 ≃ₐ[K] GroupGrading.carrier 𝒜 :=
  restrictAction _ φ fun β x hx => by
    have hle : (GroupGrading.carrier 𝒜).map (φ β).toAlgHom ≤ GroupGrading.carrier 𝒜 := by
      rw [GroupGrading.carrier, AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hy
      exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨_, h β α y hα⟩)
    exact hle (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)

def prodForm (η : LinearMap.BilinForm K L) (η' : LinearMap.BilinForm K L') :
    LinearMap.BilinForm K (L × L') :=
  η.compl₁₂ (LinearMap.fst K L L') (LinearMap.fst K L L') +
    η'.compl₁₂ (LinearMap.snd K L L') (LinearMap.snd K L L')

def prodAction (φ : π →* L ≃ₐ[K] L) (φ' : π →* L' ≃ₐ[K] L') : π →* (L × L') ≃ₐ[K] (L × L') where
  toFun β := AlgEquiv.prodCongr (φ β) (φ' β)
  map_one' := AlgEquiv.ext fun x => Prod.ext
    (by simp only [map_one, AlgEquiv.prodCongr_apply, Equiv.prodCongr_apply, EquivLike.coe_coe,
      Prod.map_fst, AlgEquiv.one_apply])
    (by simp only [map_one, AlgEquiv.prodCongr_apply, Equiv.prodCongr_apply, EquivLike.coe_coe,
      Prod.map_snd, AlgEquiv.one_apply])
  map_mul' β γ := AlgEquiv.ext fun x => Prod.ext
    (by simp only [map_mul, AlgEquiv.prodCongr_apply, Equiv.prodCongr_apply, EquivLike.coe_coe,
      Prod.map_fst, AlgEquiv.mul_apply])
    (by simp only [map_mul, AlgEquiv.prodCongr_apply, Equiv.prodCongr_apply, EquivLike.coe_coe,
      Prod.map_snd, AlgEquiv.mul_apply])

def tensorForm (𝒜 : π → Submodule K L) (𝒜' : π → Submodule K L') (η : LinearMap.BilinForm K L)
    (η' : LinearMap.BilinForm K L') :
    LinearMap.BilinForm K (GroupGrading.carrier (GroupGrading.tensorPiece 𝒜 𝒜')) :=
  (LinearMap.BilinForm.tensorDistrib K K (η ⊗ₜ[K] η')).compl₁₂
    (GroupGrading.carrier _).val.toLinearMap (GroupGrading.carrier _).val.toLinearMap

def tensorAmbient (φ : π →* L ≃ₐ[K] L) (φ' : π →* L' ≃ₐ[K] L') :
    π →* (L ⊗[K] L') ≃ₐ[K] (L ⊗[K] L') where
  toFun β := Algebra.TensorProduct.congr (φ β) (φ' β)
  map_one' := by simp only [map_one, AlgEquiv.aut_one, Algebra.TensorProduct.congr_refl]
  map_mul' β γ := by simp only [map_mul, AlgEquiv.aut_mul, Algebra.TensorProduct.congr_trans]

def tensorAction {𝒜 : π → Submodule K L} {𝒜' : π → Submodule K L'} {η : LinearMap.BilinForm K L}
    {η' : LinearMap.BilinForm K L'} {φ : π →* L ≃ₐ[K] L} {φ' : π →* L' ≃ₐ[K] L'}
    (h : IsCrossedGroupAlgebra 𝒜 η φ) (h' : IsCrossedGroupAlgebra 𝒜' η' φ') :
    π →* GroupGrading.carrier (GroupGrading.tensorPiece 𝒜 𝒜') ≃ₐ[K]
      GroupGrading.carrier (GroupGrading.tensorPiece 𝒜 𝒜') :=
  carrierAction _ (tensorAmbient φ φ') fun β α x hx => by
    obtain ⟨t, rfl⟩ := LinearMap.mem_range.1 hx
    refine LinearMap.mem_range.2 ⟨TensorProduct.map
      ((φ β).toLinearMap.restrict (p := 𝒜 α) (q := 𝒜 (β * α * β⁻¹)) fun a ha => h.map_mem β ha)
      ((φ' β).toLinearMap.restrict (p := 𝒜' α) (q := 𝒜' (β * α * β⁻¹))
        fun a ha => h'.map_mem β ha) t, ?_⟩
    clear hx
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a a' =>
      simp only [map_tmul, Submodule.subtype_apply, tensorAmbient, MonoidHom.coe_mk, OneHom.coe_mk,
        Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom]
      rfl
    | add s t hs ht => simp only [map_add, hs, ht]

def dualForm (η : LinearMap.BilinForm K L) : LinearMap.BilinForm K Lᵐᵒᵖ :=
  η.compl₁₂ (MulOpposite.opLinearEquiv K).symm.toLinearMap
    (MulOpposite.opLinearEquiv K).symm.toLinearMap

def dualAction (φ : π →* L ≃ₐ[K] L) : π →* Lᵐᵒᵖ ≃ₐ[K] Lᵐᵒᵖ where
  toFun β := AlgEquiv.op (φ β)
  map_one' := AlgEquiv.ext fun x => by
    simp only [map_one, AlgEquiv.op_apply_apply, AlgEquiv.one_apply, MulOpposite.op_unop]
  map_mul' β γ := AlgEquiv.ext fun x => by
    simp only [map_mul, AlgEquiv.op_apply_apply, AlgEquiv.mul_apply, MulOpposite.unop_op]

def inducedForm (η : LinearMap.BilinForm K L) (π : Type*) [Group π] :
    LinearMap.BilinForm K (MonoidAlgebra L π) :=
  Finsupp.lsum K (fun α : π => η.compl₂
      ((Finsupp.lapply α⁻¹) ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

def pullbackAmbient (q : π' →* π) (φ : π →* L ≃ₐ[K] L) :
    π' →* MonoidAlgebra L π' ≃ₐ[K] MonoidAlgebra L π' where
  toFun β := MonoidAlgebra.mapRangeAlgAut K π' (φ (q β)) *
    MonoidAlgebra.domCongrAut (R := K) (A := L) (MulAut.conj β)
  map_one' := by
    ext x m
    simp only [map_one, MulAut.one_def, MonoidAlgebra.domCongrAut_apply,
      MonoidAlgebra.domCongr_refl, AlgEquiv.mul_apply, AlgEquiv.coe_refl, id_eq, AlgEquiv.one_apply]
  map_mul' β γ := by
    ext x m
    simp only [map_mul, MonoidAlgebra.mapRangeAlgAut_apply, MulAut.mul_def,
      MonoidAlgebra.domCongrAut_apply, AlgEquiv.mul_apply, MonoidAlgebra.mapAlgEquiv_apply,
      AlgHom.toRingHom_eq_coe, MonoidAlgebra.toRingHom_mapAlgHom, AlgEquiv.toAlgHom_toRingHom,
      RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
      MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_domCongr, MulEquiv.symm_trans_apply,
      MulAut.conj_symm_apply, mul_assoc, RingHom.coe_coe]

def pullbackForm (q : π' →* π) (𝒜 : π → Submodule K L) (η : LinearMap.BilinForm K L) :
    LinearMap.BilinForm K (GroupGrading.carrier (GroupGrading.pullbackPiece q 𝒜)) :=
  (inducedForm η π').compl₁₂ (GroupGrading.carrier _).val.toLinearMap
    (GroupGrading.carrier _).val.toLinearMap

def pullbackAction (q : π' →* π) {𝒜 : π → Submodule K L} {η : LinearMap.BilinForm K L}
    {φ : π →* L ≃ₐ[K] L} (h : IsCrossedGroupAlgebra 𝒜 η φ) :
    π' →* GroupGrading.carrier (GroupGrading.pullbackPiece q 𝒜) ≃ₐ[K]
      GroupGrading.carrier (GroupGrading.pullbackPiece q 𝒜) :=
  carrierAction _ (pullbackAmbient q φ) fun β α x hx => by
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hx
    refine Submodule.mem_map.2 ⟨φ (q β) a, ?_, ?_⟩
    · simpa only [map_mul, map_inv] using h.map_mem (q β) ha
    · simp only [MonoidAlgebra.lsingle_apply, pullbackAmbient, MonoidAlgebra.mapRangeAlgAut_apply,
        MonoidAlgebra.domCongrAut_apply, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.mul_apply,
        MonoidAlgebra.domCongr_single, MulAut.conj_apply, MonoidAlgebra.mapAlgEquiv_apply,
        AlgHom.toRingHom_eq_coe, MonoidAlgebra.toRingHom_mapAlgHom, AlgEquiv.toAlgHom_toRingHom,
        RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
        MonoidAlgebra.mapRingHom_single, RingHom.coe_coe]

variable (K) in
def groupAlgebraAction (A : Type*) [Ring A] [Algebra K A] (π : Type*) [Group π] :
    π →* MonoidAlgebra A π ≃ₐ[K] MonoidAlgebra A π :=
  (MonoidAlgebra.domCongrAut (R := K) (A := A)).comp MulAut.conj

variable (K) in
def twistedOp (θ : π × π → Kˣ) (α : π) : Module.End K (π →₀ K) :=
  Finsupp.lsum K fun γ => ((θ (α, γ) : Kˣ) : K) • Finsupp.lsingle (α * γ)

def TwistedAmbient (K π : Type*) [CommRing K] : Type _ := Module.End K (π →₀ K)

omit [Group π] in
instance : Ring (TwistedAmbient K π) := inferInstanceAs (Ring (Module.End K (π →₀ K)))

omit [Group π] in
instance : Algebra K (TwistedAmbient K π) :=
  inferInstanceAs (Algebra K (Module.End K (π →₀ K)))

variable (K) in
def twistedPiece (θ : π × π → Kˣ) (α : π) : Submodule K (TwistedAmbient K π) :=
  Submodule.span K {(twistedOp K θ α : TwistedAmbient K π)}

def twistedForm (θ : π × π → Kˣ) :
    LinearMap.BilinForm K (GroupGrading.carrier (twistedPiece K θ)) :=
  (LinearMap.mul K _).compr₂
    { toFun := fun x => (id (α := Module.End K (π →₀ K)) x.1 (Finsupp.single 1 1)) 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end CrossedGroupAlgebra

namespace groupCohomology

structure IsNormalizedMulCocycle₂ {G M : Type*} [Group G] [CommGroup M] (θ : G × G → M) :
    Prop where
  isMulCocycle₂ : letI : SMul G M := ⟨fun _ m => m⟩; IsMulCocycle₂ θ
  map_one_one : θ (1, 1) = 1

end groupCohomology

namespace CrossedGroupAlgebra

def twistedAction {θ : π × π → Kˣ} (hθ : groupCohomology.IsNormalizedMulCocycle₂ θ) :
    π →* Module.End K (π →₀ K) ≃ₐ[K] Module.End K (π →₀ K) :=
  have hc : ∀ α β γ : π, θ (α * β, γ) * θ (α, β) = θ (β, γ) * θ (α, β * γ) := hθ.1
  have h1 : ∀ γ : π, θ (1, γ) = 1 := fun γ => by
    simpa only [one_mul, mul_one, hθ.2, mul_eq_left] using (hc 1 1 γ).symm
  have h1' : ∀ γ : π, θ (γ, 1) = 1 := fun γ => by
    simpa only [mul_one, hθ.2, one_mul, mul_eq_left] using hc γ 1 1
  have hsym : ∀ β : π, θ (β, β⁻¹) = θ (β⁻¹, β) := fun β => by
    simpa only [mul_inv_cancel, h1, one_mul, inv_mul_cancel, h1', mul_one] using hc β β⁻¹ β
  have hmul : ∀ α β : π, twistedOp K θ α * twistedOp K θ β =
      ((θ (α, β) : Kˣ) : K) • twistedOp K θ (α * β) := fun α β => Finsupp.lhom_ext fun γ k => by
    have := congrArg (fun u : Kˣ => (u : K)) (hc α β γ)
    simp only [Units.val_mul] at this
    simp only [twistedOp, Module.End.mul_apply, LinearMap.smul_apply, Finsupp.lsum_single,
      Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul, mul_assoc]
    congr 1
    linear_combination (-k) * this
  have hone : twistedOp K θ 1 = 1 := Finsupp.lhom_ext fun γ k => by
    simp only [twistedOp, one_mul, Finsupp.coe_lsum, LinearMap.coe_smul, h1 γ, Units.val_one,
      Pi.smul_apply, Finsupp.lsingle_apply, Finsupp.single_zero, smul_zero,
      Finsupp.sum_single_index, one_smul, Module.End.one_apply]
  let u : π → (Module.End K (π →₀ K))ˣ := fun β =>
    { val := twistedOp K θ β
      inv := (((θ (β⁻¹, β))⁻¹ : Kˣ) : K) • twistedOp K θ β⁻¹
      val_inv := by rw [mul_smul_comm, hmul, mul_inv_cancel, hone, smul_smul, hsym,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      inv_val := by rw [smul_mul_assoc, hmul, inv_mul_cancel, hone, smul_smul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] }
  let s : Kˣ →* (Module.End K (π →₀ K))ˣ :=
    Units.map (algebraMap K (Module.End K (π →₀ K))).toMonoidHom
  have hz : ∀ (c : Kˣ) (x : Module.End K (π →₀ K)), ConjAct.toConjAct (s c) • x = x := fun c x => by
    have hcomm : (s c : Module.End K (π →₀ K)) * x = x * s c := Algebra.commutes (c : K) x
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, hcomm, mul_assoc, Units.mul_inv,
      mul_one]
  { toFun := fun β => MulSemiringAction.toAlgAut (ConjAct (Module.End K (π →₀ K))ˣ) K
      (Module.End K (π →₀ K)) (ConjAct.toConjAct (u β))
    map_one' := by simp only [show u 1 = 1 from Units.ext hone, map_one]
    map_mul' := fun β γ => AlgEquiv.ext fun x => by
      have huu : u β * u γ = s (θ (β, γ)) * u (β * γ) := Units.ext <| by
        rw [Units.val_mul, Units.val_mul]; exact (hmul β γ).trans (Algebra.smul_def _ _)
      simp only [AlgEquiv.mul_apply, MulSemiringAction.toAlgAut_apply,
        MulSemiringAction.toAlgEquiv_apply]
      rw [← mul_smul, ← map_mul, huu, map_mul, mul_smul, hz] }

def twistedCarrierAction {θ : π × π → Kˣ} (hθ : groupCohomology.IsNormalizedMulCocycle₂ θ) :
    π →* GroupGrading.carrier (twistedPiece K θ) ≃ₐ[K] GroupGrading.carrier (twistedPiece K θ) :=
  carrierAction (twistedPiece K θ) (twistedAction hθ) fun β α x hx => by
    have hmul : ∀ α β : π, twistedOp K θ α * twistedOp K θ β =
        ((θ (α, β) : Kˣ) : K) • twistedOp K θ (α * β) := fun α β => Finsupp.lhom_ext fun γ k => by
      have := congrArg (fun u : Kˣ => (u : K)) (hθ.1 α β γ)
      simp only [Units.val_mul] at this
      simp only [twistedOp, Module.End.mul_apply, LinearMap.smul_apply, Finsupp.lsum_single,
        Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul, mul_assoc]
      congr 1
      linear_combination (-k) * this
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    refine Submodule.mem_span_singleton.2
      ⟨c * (((θ (β⁻¹, β))⁻¹ * θ (β, α) * θ (β * α, β⁻¹) : Kˣ) : K), ?_⟩
    change ((c * (((θ (β⁻¹, β))⁻¹ * θ (β, α) * θ (β * α, β⁻¹) : Kˣ) : K)) •
        twistedOp K θ (β * α * β⁻¹) : Module.End K (π →₀ K)) =
      twistedOp K θ β * (c • twistedOp K θ α) *
        ((((θ (β⁻¹, β))⁻¹ : Kˣ) : K) • twistedOp K θ β⁻¹)
    simp only [mul_smul_comm, smul_mul_assoc, hmul, smul_smul]
    congr 1
    push_cast
    ring

def rightTranslation : π →* (π → L) ≃ₐ[K] (π → L) where
  toFun β :=
    { toFun := fun F x => F (x * β)
      invFun := fun F x => F (x * β⁻¹)
      left_inv := fun F => funext fun x => show F (x * β⁻¹ * β) = F x by
        rw [inv_mul_cancel_right]
      right_inv := fun F => funext fun x => show F (x * β * β⁻¹) = F x by
        rw [mul_inv_cancel_right]
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_one' := AlgEquiv.ext fun F => funext fun x => show F (x * 1) = F x by rw [mul_one]
  map_mul' β γ := AlgEquiv.ext fun F => funext fun x =>
    show F (x * (β * γ)) = F (x * β * γ) by rw [mul_assoc]

def transferCarrier (G : Subgroup π) (φ : G →* L ≃ₐ[K] L) : Subalgebra K (π → L) where
  carrier := {F | ∀ (g : G) (x : π), F (g * x) = φ g (F x)}
  mul_mem' {F F'} hF hF' := fun g x => by rw [Pi.mul_apply, Pi.mul_apply, hF g x, hF' g x, map_mul]
  add_mem' {F F'} hF hF' := fun g x => by rw [Pi.add_apply, Pi.add_apply, hF g x, hF' g x, map_add]
  algebraMap_mem' r := fun g _ => ((φ g).commutes r).symm

def transferGrading (G : Subgroup π) (𝒜 : G → Submodule K L) (φ : G →* L ≃ₐ[K] L) (α : π) :
    Submodule K (transferCarrier G φ) :=
  ⨅ x : π, (⨆ h : x * α * x⁻¹ ∈ G, 𝒜 ⟨x * α * x⁻¹, h⟩).comap
    ((LinearMap.proj x : (π → L) →ₗ[K] L) ∘ₗ (transferCarrier G φ).val.toLinearMap)

def transferForm (G : Subgroup π) [G.FiniteIndex] (φ : G →* L ≃ₐ[K] L)
    (η : LinearMap.BilinForm K L) : LinearMap.BilinForm K (transferCarrier G φ) :=
  letI := Fintype.ofFinite (π ⧸ G)
  ∑ q : π ⧸ G, η.compl₁₂
    ((LinearMap.proj (Quotient.out q)⁻¹ : (π → L) →ₗ[K] L) ∘ₗ (transferCarrier G φ).val.toLinearMap)
    ((LinearMap.proj (Quotient.out q)⁻¹ : (π → L) →ₗ[K] L) ∘ₗ (transferCarrier G φ).val.toLinearMap)

def transferAction (G : Subgroup π) (φ : G →* L ≃ₐ[K] L) :
    π →* transferCarrier G φ ≃ₐ[K] transferCarrier G φ :=
  restrictAction _ rightTranslation fun β F hF g x =>
    show F (g * x * β) = φ g (F (x * β)) by rw [mul_assoc]; exact hF g (x * β)

end CrossedGroupAlgebra

open CategoryTheory

variable (π K) in
structure CrossedGroupAlgebraCat where
  carrier : Type w
  [isRing : Ring carrier]
  [isAlgebra : Algebra K carrier]
  grading : π → Submodule K carrier
  form : LinearMap.BilinForm K carrier
  action : π →* carrier ≃ₐ[K] carrier
  isCrossed : IsCrossedGroupAlgebra grading form action

namespace CrossedGroupAlgebraCat

attribute [instance] isRing isAlgebra

@[ext]
structure Hom (X Y : CrossedGroupAlgebraCat.{w} π K) where
  hom : X.carrier →ₐ[K] Y.carrier
  map_mem : ∀ ⦃α : π⦄ ⦃x : X.carrier⦄, x ∈ X.grading α → hom x ∈ Y.grading α
  map_form : ∀ x y : X.carrier, Y.form (hom x) (hom y) = X.form x y
  map_action : ∀ (β : π) (x : X.carrier), hom (X.action β x) = Y.action β (hom x)

instance : Category (CrossedGroupAlgebraCat.{w} π K) where
  Hom := Hom
  id X := ⟨AlgHom.id K X.carrier, fun _ _ hx => hx, fun _ _ => rfl, fun _ _ => rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun _ _ hx => g.map_mem (f.map_mem hx),
    fun x y => (g.map_form _ _).trans (f.map_form x y),
    fun β x => (congrArg g.hom (f.map_action β x)).trans (g.map_action β _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end CrossedGroupAlgebraCat
