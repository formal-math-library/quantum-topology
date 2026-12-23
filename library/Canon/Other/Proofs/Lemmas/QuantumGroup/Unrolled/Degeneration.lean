import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ContinuousColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.WeightAdditive

/-!
# Degenerations of weight modules to split ones

A submodule `p` of a weight module `X` has a complement made of weight vectors. Multiplying by `t`
the part of the action that leads from the complement to `p` gives a continuous family of weight
modules on the same space. Its members with `t ≠ 0` are isomorphic to `X`, and the one at `t = 0`
is the direct sum of the submodule and the quotient by it.

## Main definitions

* `Canon.UnrolledWeightModule.degenerate`

## Main results

* `Canon.UnrolledWeightModule.exists_degeneration`
-/

noncomputable section

open CategoryTheory

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- A projection onto a submodule that maps each weight space into itself. -/
def IsStableProjection (X : UnrolledWeightModule r) (P : Module.End ℂ X.obj) : Prop :=
  P * P = P ∧ (∀ u, (1 - P) * X.obj.action u * P = 0) ∧
    ∀ μ, ∀ x ∈ weightSpace X.obj μ, P x ∈ weightSpace X.obj μ

variable {X : UnrolledWeightModule r}

/-- The projection to a weight space maps a submodule into itself. -/
theorem weightProjection_mem_of_stable (p : Submodule ℂ X.obj)
    (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p, X.obj.action u x ∈ p) (μ : ℂ) {x : X.obj}
    (hx : x ∈ p) : weightProjection X μ x ∈ p := by
  let i : (subObject p hp).obj →ₗ[ℂ] X.obj := p.subtype
  have e : weightProjection X μ ∘ₗ i = i ∘ₗ weightProjection (subObject p hp) μ :=
    linearMap_ext_of_iSup (subObject p hp).property.1 fun ν v hv => by
      have hv' : i v ∈ weightSpace X.obj ν :=
        mem_weightSpace.2 ((congrArg i (mem_weightSpace.1 hv)).trans (map_smul i ν v))
      simp only [LinearMap.comp_apply, weightProjection_of_mem hv, weightProjection_of_mem hv']
      split_ifs <;> simp
  have h := LinearMap.congr_fun e (⟨x, hx⟩ : p)
  exact h.symm ▸ (weightProjection (subObject p hp) μ (⟨x, hx⟩ : p) : p).2

/-- A submodule is the range of a projection that maps each weight space into itself. -/
theorem exists_isStableProjection (p : Submodule ℂ X.obj)
    (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p, X.obj.action u x ∈ p) :
    ∃ P : Module.End ℂ X.obj, IsStableProjection X P ∧ (∀ x, P x ∈ p) ∧ ∀ x ∈ p, P x = x := by
  classical
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  set P₀ : Module.End ℂ X.obj := p.subtype ∘ₗ p.projectionOnto q hq with hP₀
  set S := (Module.End.finite_hasEigenvalue (X.obj.action H)).toFinset
  set P : Module.End ℂ X.obj :=
    ∑ μ ∈ S, weightProjection X μ * P₀ * weightProjection X μ with hP
  have happ : ∀ x, P x = ∑ μ ∈ S, weightProjection X μ (P₀ (weightProjection X μ x)) := fun x => by
    simp [hP]
  have h₀ : ∀ x, P₀ x ∈ p := fun x => (p.projectionOnto q hq x).2
  have hmem : ∀ x, P x ∈ p := fun x => happ x ▸
    Submodule.sum_mem _ fun μ _ => weightProjection_mem_of_stable p hp μ (h₀ _)
  have hfix : ∀ x ∈ p, P x = x := fun x hx => by
    have e : ∀ μ, weightProjection X μ (P₀ (weightProjection X μ x)) =
        weightProjection X μ x := fun μ => by
      rw [show P₀ (weightProjection X μ x) = weightProjection X μ x from congrArg Subtype.val
          (Submodule.projectionOnto_apply_left hq
            ⟨_, weightProjection_mem_of_stable p hp μ hx⟩),
        weightProjection_of_mem (weightProjection_mem μ x), if_pos rfl]
    rw [happ, Finset.sum_congr rfl fun μ _ => e μ, ← LinearMap.sum_apply]
    exact LinearMap.congr_fun (sum_eigenMap_single X.property.1) x
  refine ⟨P, ⟨LinearMap.ext fun x => hfix _ (hmem x), fun u => LinearMap.ext fun x => ?_,
    fun μ x hx => ?_⟩, hmem, hfix⟩
  · show X.obj.action u (P x) - P (X.obj.action u (P x)) = 0
    rw [hfix _ (hp u _ (hmem x)), sub_self]
  · rw [happ]
    refine Submodule.sum_mem _ fun ν _ => ?_
    by_cases h : μ = ν
    · exact h ▸ weightProjection_mem μ _
    · rw [weightProjection_of_mem hx, if_neg h, map_zero, map_zero]
      exact zero_mem _

/-- A weight module has a basis of weight vectors. -/
theorem exists_weightBasis (X : UnrolledWeightModule r) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ X.obj) (μ : ι → ℂ),
      ∀ i, b i ∈ weightSpace X.obj (μ i) := by
  set s : Set X.obj := {x | ∃ μ, x ∈ weightSpace X.obj μ}
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent ℂ s
  have : Finite t := LinearIndependent.finite hli
  choose μ hμ using fun i : t => hts i.2
  refine ⟨t, Fintype.ofFinite t, Module.Basis.mk hli ?_, μ, fun i => ?_⟩
  · rw [Subtype.range_coe, hspan, ← X.property.1, iSup_le_iff]
    exact fun ν x hx => Submodule.subset_span ⟨ν, hx⟩
  · rw [Module.Basis.mk_apply]
    exact hμ i

variable {P : Module.End ℂ X.obj}

theorem IsStableProjection.commute_H (h : IsStableProjection X P) :
    Commute P (X.obj.action H) := by
  refine linearMap_ext_of_iSup X.property.1 fun μ x hx => ?_
  simp [mem_weightSpace.1 hx, mem_weightSpace.1 (h.2.2 μ x hx)]

/-- The linear map that gives the degenerate action. -/
def degenerateMap (P : Module.End ℂ X.obj) (t : ℂ) :
    Module.End ℂ X.obj →ₗ[ℂ] Module.End ℂ X.obj :=
  LinearMap.mulLeftRight ℂ (P, P) + LinearMap.mulLeftRight ℂ (1 - P, 1 - P) +
    t • LinearMap.mulLeftRight ℂ (P, 1 - P)

theorem degenerateMap_apply (P : Module.End ℂ X.obj) (t : ℂ) (a : Module.End ℂ X.obj) :
    degenerateMap P t a = P * a * P + (1 - P) * a * (1 - P) + t • (P * a * (1 - P)) := by
  simp [degenerateMap, LinearMap.mulLeftRight_apply, mul_assoc]

theorem IsStableProjection.degenerateMap_one (h : IsStableProjection X P) (t : ℂ) :
    degenerateMap P t 1 = 1 := by
  simp [degenerateMap_apply, mul_sub, sub_mul, h.1]

theorem IsStableProjection.degenerateMap_mul (h : IsStableProjection X P) (t : ℂ)
    (u v : UnrolledQuantumGroup.Carrier r) :
    degenerateMap P t (X.obj.action (u * v)) =
      degenerateMap P t (X.obj.action u) * degenerateMap P t (X.obj.action v) := by
  set a := X.obj.action u
  set b := X.obj.action v
  set Q := 1 - P with hQ
  have hPQ : P * Q = 0 := by rw [hQ, mul_sub, mul_one, h.1, sub_self]
  have hQP : Q * P = 0 := by rw [hQ, sub_mul, one_mul, h.1, sub_self]
  have hQQ : Q * Q = Q := by rw [hQ, mul_sub, mul_one, ← hQ, hQP, sub_zero]
  have hb : b * P = P * b * P := by
    have := h.2.1 v
    rwa [sub_mul, one_mul, sub_mul, sub_eq_zero] at this
  have ha : Q * a = Q * a * Q := by
    have e : Q * a * P = 0 := h.2.1 u
    calc Q * a = Q * a * P + Q * a * Q := by rw [← mul_add, hQ, add_sub_cancel, mul_one]
      _ = Q * a * Q := by rw [e, zero_add]
  have e₁ : P * a * P * (P * b * P) = P * (a * b) * P :=
    calc P * a * P * (P * b * P) = P * a * (P * P) * b * P := by noncomm_ring
      _ = P * a * (P * b * P) := by rw [h.1]; noncomm_ring
      _ = P * (a * b) * P := by rw [← hb]; noncomm_ring
  have e₂ : Q * a * Q * (Q * b * Q) = Q * (a * b) * Q :=
    calc Q * a * Q * (Q * b * Q) = Q * a * (Q * Q) * b * Q := by noncomm_ring
      _ = Q * a * Q * (b * Q) := by rw [hQQ]; noncomm_ring
      _ = Q * (a * b) * Q := by rw [← ha]; noncomm_ring
  have e₃ : P * a * P * (P * b * Q) + P * a * Q * (Q * b * Q) = P * (a * b) * Q :=
    calc P * a * P * (P * b * Q) + P * a * Q * (Q * b * Q)
        = P * a * (P * P) * b * Q + P * a * (Q * Q) * b * Q := by noncomm_ring
      _ = P * a * (P + Q) * b * Q := by rw [h.1, hQQ]; noncomm_ring
      _ = P * (a * b) * Q := by rw [hQ, add_sub_cancel]; noncomm_ring
  have z₁ : ∀ A B : Module.End ℂ X.obj, A * P * (Q * B) = 0 := fun A B => by
    rw [mul_assoc, ← mul_assoc P, hPQ, zero_mul, mul_zero]
  have z₂ : ∀ A B : Module.End ℂ X.obj, A * Q * (P * B) = 0 := fun A B => by
    rw [mul_assoc, ← mul_assoc Q, hQP, zero_mul, mul_zero]
  rw [map_mul, degenerateMap_apply, degenerateMap_apply, degenerateMap_apply, ← hQ]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [← e₁, ← e₂, ← e₃, smul_add]
  simp only [mul_assoc Q b Q, mul_assoc P b P, mul_assoc P b Q, z₁, z₂, smul_zero, add_zero,
    zero_add]
  abel

/-- The action of the degeneration. -/
def degenerateAction (h : IsStableProjection X P) (t : ℂ) :
    UnrolledQuantumGroup.Carrier r →ₐ[ℂ] Module.End ℂ X.obj :=
  AlgHom.ofLinearMap (degenerateMap P t ∘ₗ X.obj.action.toLinearMap)
    (by simp [h.degenerateMap_one]) fun u v => h.degenerateMap_mul t u v

theorem degenerateAction_apply (h : IsStableProjection X P) (t : ℂ)
    (u : UnrolledQuantumGroup.Carrier r) (x : X.obj) :
    degenerateAction h t u x = P (X.obj.action u (P x)) +
      (X.obj.action u (x - P x) - P (X.obj.action u (x - P x))) +
      t • P (X.obj.action u (x - P x)) := by
  show degenerateMap P t (X.obj.action u) x = _
  simp [degenerateMap_apply]

theorem degenerateAction_H (h : IsStableProjection X P) (t : ℂ) :
    degenerateAction h t H = X.obj.action H := by
  refine LinearMap.ext fun x => ?_
  have c : ∀ y, P (X.obj.action H y) = X.obj.action H (P y) := fun y =>
    LinearMap.congr_fun h.commute_H y
  have e : P (x - P x) = 0 := by
    rw [map_sub, ← Module.End.mul_apply P P, h.1, sub_self]
  rw [degenerateAction_apply, c, c, e, ← Module.End.mul_apply P P, h.1, map_zero, smul_zero,
    add_zero, sub_zero, ← map_add, add_sub_cancel]

theorem degenerateAction_K (h : IsStableProjection X P) (t : ℂ) {μ : ℂ} {x : X.obj}
    (hx : x ∈ weightSpace X.obj μ) : degenerateAction h t K x = qPow r μ • x := by
  have hy := h.2.2 μ x hx
  have e : P (x - P x) = 0 := by
    rw [map_sub, ← Module.End.mul_apply P P, h.1, sub_self]
  rw [degenerateAction_apply, X.property.2 _ _ hy, X.property.2 _ _ (sub_mem hx hy), map_smul,
    map_smul, e, ← Module.End.mul_apply P P, h.1, smul_zero, smul_zero, add_zero, sub_zero,
    ← smul_add, add_sub_cancel]

/-- The weight module in which the part of the action that leads into the range of `P` from its
kernel is multiplied by `t`. -/
def degenerate (h : IsStableProjection X P) (t : ℂ) : UnrolledWeightModule r :=
  ⟨{ toFGModuleCat := X.obj.toFGModuleCat, action := degenerateAction h t }, by
    refine ⟨?_, fun μ x hx => degenerateAction_K h t ?_⟩
    · show ⨆ μ, Module.End.eigenspace (degenerateAction h t H) μ = ⊤
      rw [degenerateAction_H]
      exact X.property.1
    · have hx' : x ∈ Module.End.eigenspace (degenerateAction h t H) μ := hx
      rwa [degenerateAction_H] at hx'⟩

/-- The degeneration at a parameter that is not zero is isomorphic to the module. -/
theorem nonempty_degenerate_iso (h : IsStableProjection X P) {t : ℂ} (ht : t ≠ 0) :
    Nonempty (degenerate h t ≅ X) := by
  have idem : ∀ x, P (P x) = P x := fun x => LinearMap.congr_fun h.1 x
  let S : ℂ → Module.End ℂ X.obj := fun c => c • P + (1 - P)
  have hS : ∀ c x, S c x = c • P x + (x - P x) := fun c x => by simp [S]
  have hSS : ∀ {c d : ℂ}, c * d = 1 → ∀ x, S c (S d x) = x := fun {c d} hcd x => by
    simp [hS, map_add, map_sub, map_smul, idem, smul_smul, hcd]
  have hcomm : ∀ u x, S t (X.obj.action u x) = degenerateAction h t u (S t x) := fun u x => by
    have z : X.obj.action u (P x) = P (X.obj.action u (P x)) :=
      sub_eq_zero.1 (LinearMap.congr_fun (h.2.1 u) x)
    have e₁ : P (S t x) = t • P x := by
      rw [hS, map_add, map_smul, map_sub, idem, sub_self, add_zero]
    have e₂ : S t x - P (S t x) = x - P x := by rw [e₁, hS, add_sub_cancel_left]
    have e₃ : X.obj.action u x = X.obj.action u (P x) + X.obj.action u (x - P x) := by
      rw [← map_add, add_sub_cancel]
    rw [degenerateAction_apply, e₂, e₁, map_smul, map_smul, ← z, hS, e₃, map_add, ← z, smul_add]
    abel
  have hcomm' : ∀ u x, S t⁻¹ (degenerateAction h t u x) = X.obj.action u (S t⁻¹ x) := fun u x => by
    conv_lhs => rw [← hSS (mul_inv_cancel₀ ht) x, ← hcomm, hSS (inv_mul_cancel₀ ht)]
  exact ⟨{
    hom := ObjectProperty.homMk ⟨FGModuleCat.ofHom (S t⁻¹), fun u => LinearMap.ext (hcomm' u)⟩
    inv := ObjectProperty.homMk ⟨FGModuleCat.ofHom (S t), fun u => LinearMap.ext (hcomm u)⟩
    hom_inv_id := eq_of_linearMap_eq (LinearMap.ext fun x => hSS (mul_inv_cancel₀ ht) x)
    inv_hom_id := eq_of_linearMap_eq (LinearMap.ext fun x => hSS (inv_mul_cancel₀ ht) x) }⟩

/-- The degenerations form a continuous family of colours. -/
theorem isContinuousColour_degenerate (h : IsStableProjection X P) {ι : Type*}
    (b : Module.Basis ι ℂ X.obj) {μ : ι → ℂ} (hb : ∀ i, b i ∈ weightSpace X.obj (μ i)) :
    IsContinuousColour (0 : ℂ) (degenerate h) fun _ => b := by
  have key : ∀ u, IsContinuousFamily (0 : ℂ) (fun _ => b) (fun _ => b) fun t =>
      degenerateAction h t u := fun u i j => by
    simp only [degenerateAction_apply, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  refine ⟨fun _ => μ, fun i => continuousAt_const, fun t i => ?_, key E, key F⟩
  show b i ∈ Module.End.eigenspace (degenerateAction h t H) (μ i)
  rw [degenerateAction_H]
  exact hb i

/-- **Every extension of weight modules degenerates to a direct sum**: a submodule gives a
continuous family of modules isomorphic to the given one off zero, whose value at zero splits as
the submodule and the quotient. -/
theorem exists_degeneration (p : Submodule ℂ X.obj)
    (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p, X.obj.action u x ∈ p) :
    ∃ (Y : ℂ → UnrolledWeightModule r) (ι : Type) (_ : Fintype ι)
      (b : ∀ t, Module.Basis ι ℂ (Y t).obj),
      IsContinuousColour 0 Y b ∧ (∀ t, t ≠ 0 → Nonempty (Y t ≅ X)) ∧
      ∃ (i : subObject p hp ⟶ Y 0) (q : Y 0 ⟶ subObject p hp)
        (i' : quotientObject p hp ⟶ Y 0) (q' : Y 0 ⟶ quotientObject p hp),
        i ≫ q = 𝟙 _ ∧ i' ≫ q' = 𝟙 _ ∧ i ≫ q' = 0 ∧ i' ≫ q = 0 ∧ q ≫ i + q' ≫ i' = 𝟙 _ := by
  obtain ⟨P, h, hmem, hfix⟩ := exists_isStableProjection p hp
  obtain ⟨ι, hι, b, μ, hb⟩ := exists_weightBasis X
  refine ⟨degenerate h, ι, hι, fun _ => b, isContinuousColour_degenerate h b hb,
    fun t ht => nonempty_degenerate_iso h ht, ?_⟩
  have idem : ∀ x, P (P x) = P x := fun x => hfix _ (hmem x)
  have hd : ∀ u x, degenerateAction h 0 u x = P (X.obj.action u (P x)) +
      (X.obj.action u (x - P x) - P (X.obj.action u (x - P x))) := fun u x => by
    rw [degenerateAction_apply, zero_smul, add_zero]
  have hker : ∀ x ∈ p, (1 - P) x = 0 := fun x hx => sub_eq_zero.2 (hfix x hx).symm
  have hc₁ : ∀ u, ∀ x : p,
      X.obj.action u x = degenerateAction h 0 u (x : X.obj) := fun u x => by
    rw [hd, hfix _ x.2, sub_self, map_zero, map_zero, sub_zero, add_zero,
      hfix _ (hp u _ x.2)]
  have hc₂ : ∀ u x, P (degenerateAction h 0 u x) = X.obj.action u (P x) := fun u x => by
    rw [hd, map_add, map_sub, idem, idem, sub_self, add_zero, hfix _ (hp u _ (hmem x))]
  have hc₃ : ∀ u x, (1 - P) (X.obj.action u x) = degenerateAction h 0 u ((1 - P) x) := fun u x => by
    simp only [LinearMap.sub_apply, Module.End.one_apply]
    rw [hd, map_sub P, idem, sub_self, map_zero, map_zero, zero_add, sub_zero,
      map_sub (X.obj.action u),
      map_sub P, hfix _ (hp u _ (hmem x))]
    abel
  have hc₄ : ∀ u x, quotientMap p hp (degenerateAction h 0 u x) =
      (quotientObject p hp).obj.action u (quotientMap p hp x) := fun u x => by
    rw [← quotientMap_action, hd]
    refine (Submodule.Quotient.eq p).2 ?_
    rw [map_sub (X.obj.action u), map_sub P, hfix _ (hp u _ (hmem x))]
    have : X.obj.action u (P x) - P (X.obj.action u x) ∈ p := sub_mem (hp u _ (hmem x)) (hmem _)
    convert this using 1
    abel
  let i : subObject p hp ⟶ degenerate h 0 :=
    ObjectProperty.homMk ⟨FGModuleCat.ofHom p.subtype, fun u => LinearMap.ext fun x => hc₁ u x⟩
  let q : degenerate h 0 ⟶ subObject p hp :=
    ObjectProperty.homMk ⟨FGModuleCat.ofHom (LinearMap.codRestrict p P hmem),
      fun u => LinearMap.ext fun x => Subtype.ext (hc₂ u x)⟩
  let i' : quotientObject p hp ⟶ degenerate h 0 :=
    ObjectProperty.homMk ⟨FGModuleCat.ofHom (p.liftQ (1 - P) hker),
      fun u => Submodule.linearMap_qext p (LinearMap.ext fun x => hc₃ u x)⟩
  let q' : degenerate h 0 ⟶ quotientObject p hp :=
    ObjectProperty.homMk ⟨FGModuleCat.ofHom p.mkQ, fun u => LinearMap.ext fun x => hc₄ u x⟩
  refine ⟨i, q, i', q', eq_of_linearMap_eq (LinearMap.ext fun x => Subtype.ext (hfix _ x.2)),
    eq_of_linearMap_eq (Submodule.linearMap_qext p (LinearMap.ext fun x =>
      (Submodule.Quotient.eq p).2 (show x - P x - x ∈ p by simpa using hmem x))),
    eq_of_linearMap_eq (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero p).2 x.2),
    eq_of_linearMap_eq (Submodule.linearMap_qext p (LinearMap.ext fun x => Subtype.ext ?_)),
    eq_of_linearMap_eq (LinearMap.ext fun (x : X.obj) => ?_)⟩
  · show P (x - P x) = 0
    rw [map_sub, idem, sub_self]
  · show P x + (x - P x) = x
    exact add_sub_cancel (P x) x

end Canon.UnrolledWeightModule
