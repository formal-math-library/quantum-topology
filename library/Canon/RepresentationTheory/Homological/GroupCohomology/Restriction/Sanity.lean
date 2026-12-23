import Canon.RepresentationTheory.Homological.GroupCohomology.Restriction
import Mathlib.GroupTheory.Torsion

namespace GroupCohomologyRestrictionSanity

open CategoryTheory

universe u

variable {k G G' : Type u} [CommRing k] [Group G] [Group G']

lemma sum_equiv_inst {α β A : Type*} [AddCommMonoid A] (i₁ : Fintype α) (i₂ : Fintype β) (e : α ≃ β)
    (f : α → A) (g : β → A) (h : ∀ x, f x = g (e x)) :
    @Finset.sum α A _ (@Finset.univ α i₁) f = @Finset.sum β A _ (@Finset.univ β i₂) g :=
  Fintype.sum_equiv e f g h

lemma indRes_counit_mk (M : Rep.{u} k G) (S : Subgroup G) (g : G) (a : M) :
    ((Rep.indResAdjunction k S.subtype).counit.app M).hom
      (Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ g a) = M.ρ g⁻¹ a := by
  simp [Rep.indResAdjunction, Rep.indResHomEquiv]

lemma coindNorm_apply_out (M : Rep.{u} k G) (S : Subgroup G) [S.FiniteIndex] [Fintype (G ⧸ S)]
    (φ : Rep.coind S.subtype (Rep.res S.subtype M)) :
    (M.coindNorm S).hom φ = ∑ q : G ⧸ S, M.ρ q.out (φ.1 q.out⁻¹) := by
  classical
  unfold Rep.coindNorm
  rw [Rep.coindResAdjunction_counit_app]
  simp only [Rep.hom_comp]
  have h1 : (Rep.Hom.hom (Rep.res S.subtype M).indCoindIso.inv) φ =
      (Rep.res S.subtype M).coindToInd φ := rfl
  rw [Representation.IntertwiningMap.comp_apply, h1, Rep.coindToInd_apply, map_sum]
  refine sum_equiv_inst _ _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S) _ _ fun q => ?_
  induction q using Quotient.inductionOn with | h g =>
  have hg : (QuotientGroup.quotientRightRelEquivQuotientLeftRel S) (Quotient.mk _ g) =
      ((g⁻¹ : G) : G ⧸ S) := rfl
  rw [hg]
  have h2 : g * (((g⁻¹ : G) : G ⧸ S)).out ∈ S := by
    have := Quotient.out_eq' ((g⁻¹ : G) : G ⧸ S)
    rw [QuotientGroup.eq] at this
    simpa using S.inv_mem this
  obtain ⟨s, hs⟩ : ∃ s : S, (((g⁻¹ : G) : G ⧸ S)).out = g⁻¹ * s := ⟨⟨_, h2⟩, by simp⟩
  rw [hs]
  have h5 := φ.2 s⁻¹ g
  have h3 : (g⁻¹ * (s : G))⁻¹ = S.subtype s⁻¹ * g := by simp
  rw [h3, h5]
  change (Rep.Hom.hom ((Rep.indResAdjunction k S.subtype).counit.app M))
    (Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ g (φ.1 g)) = _
  rw [indRes_counit_mk]
  simp

noncomputable abbrev permRep : Rep.{0} ℤ (Equiv.Perm (Fin 3)) :=
  Rep.ofMulAction ℤ (Equiv.Perm (Fin 3)) (Fin 3)

def threeCycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem isCompatiblePair_iff_isIntertwiningMap (M : Rep.{u} k G) (M' : Rep.{u} k G') (α : G' →* G)
    (β : M →ₗ[k] M') :
    Rep.IsCompatiblePair M M' α β ↔ Representation.IsIntertwiningMap (M.ρ.comp α) M'.ρ β := by
  constructor
  · intro h
    exact ⟨fun g m => h.map_ρ g m⟩
  · intro h
    exact ⟨fun g m => h.isIntertwining g m⟩

theorem isCompatiblePair_conj_near_miss :
    Rep.IsCompatiblePair permRep permRep (MulAut.conj threeCycle).toMonoidHom
        (permRep.ρ threeCycle⁻¹) ∧
      ¬ Rep.IsCompatiblePair permRep permRep (MulAut.conj threeCycle).toMonoidHom
        (permRep.ρ threeCycle) := by
  refine ⟨⟨fun σ m => ?_⟩, fun h => ?_⟩
  · simp [← Module.End.mul_apply, ← map_mul, mul_assoc]
  · have h1 := h.map_ρ (Equiv.swap 0 1) (MonoidAlgebra.single (0 : Fin 3) (1 : ℤ))
    have e : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3),
        permRep.ρ σ (MonoidAlgebra.single x (1 : ℤ)) = MonoidAlgebra.single (σ x) 1 :=
      fun σ x => Representation.ofMulAction_single σ x 1
    rw [e, e, e, e] at h1
    have h2 := (MonoidAlgebra.single_left_inj (one_ne_zero (α := ℤ))).1 h1
    revert h2
    decide

theorem isCompatiblePair_conj_threeCycle :
    Rep.IsCompatiblePair permRep permRep (MulAut.conj threeCycle).toMonoidHom
      (permRep.ρ threeCycle⁻¹) :=
  isCompatiblePair_conj_near_miss.1

theorem coindNorm_eq_sum_section (M : Rep.{u} k G) (S : Subgroup G) [S.FiniteIndex] [Fintype (G ⧸ S)]
    (r : G ⧸ S → G) (hr : ∀ q, (r q : G ⧸ S) = q)
    (φ : Rep.coind S.subtype (Rep.res S.subtype M)) :
    (M.coindNorm S).hom φ = ∑ q : G ⧸ S, M.ρ (r q) (φ.1 (r q)⁻¹) := by
  classical
  rw [coindNorm_apply_out]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h2 : q.out⁻¹ * r q ∈ S := QuotientGroup.eq.1 ((Quotient.out_eq' q).trans (hr q).symm)
  obtain ⟨s, hs⟩ : ∃ s : S, r q = q.out * s := ⟨⟨_, h2⟩, by simp⟩
  have h5 := φ.2 s⁻¹ q.out⁻¹
  have h3 : (q.out * (s : G))⁻¹ = S.subtype s⁻¹ * q.out⁻¹ := by simp
  rw [hs, h3, h5]
  simp

theorem relNorm_eq_sum_section {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (S : Subgroup G) [S.FiniteIndex] [Fintype (G ⧸ S)]
    (r : G ⧸ S → G) (hr : ∀ q, (r q : G ⧸ S) = q)
    (m : Representation.invariants (ρ.comp S.subtype)) :
    (Representation.relNorm ρ S m : V) = ∑ q : G ⧸ S, ρ (r q) (m : V) := by
  have e : ‹Fintype (G ⧸ S)› = S.fintypeQuotientOfFiniteIndex := Subsingleton.elim _ _
  subst e
  simp only [Representation.relNorm, LinearMap.codRestrict_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [← hr q]
  rfl

theorem cochainsMap_principal {M : Rep.{u} k G} {M' : Rep.{u} k G'} {α : G' →* G} {β : M →ₗ[k] M'}
    (h : Rep.IsCompatiblePair M M' α β) (m : M) :
    (groupCohomology.cochainsIso₁ M').hom
        ((h.cochainsMap.f 1).hom ((groupCohomology.cochainsIso₁ M).inv (groupCohomology.d₀₁ M m))) =
      groupCohomology.d₀₁ M' (β m) := by
  funext g
  change β (M.ρ (α g) m - m) = M'.ρ g (β m) - β m
  rw [map_sub, h.map_ρ]

theorem hom_bijective (M : Rep.{u} k G) (M' : Rep.{u} k G') (α : G' →* G) :
    Function.Bijective
      (fun p : {β : M →ₗ[k] M' // Rep.IsCompatiblePair M M' α β} => p.2.hom) := by
  constructor
  · rintro ⟨β, h⟩ ⟨β', h'⟩ e
    have : (h.hom).hom.toLinearMap = (h'.hom).hom.toLinearMap :=
      congrArg (fun f => f.hom.toLinearMap) e
    exact Subtype.ext this
  · intro f
    exact ⟨⟨f.hom.toLinearMap, ⟨fun g m => Rep.hom_comm_apply f g m⟩⟩, rfl⟩

theorem cochainsMap_principal_conj_threeCycle (m : permRep) :
    (groupCohomology.cochainsIso₁ permRep).hom
        ((isCompatiblePair_conj_threeCycle.cochainsMap.f 1).hom
          ((groupCohomology.cochainsIso₁ permRep).inv (groupCohomology.d₀₁ permRep m))) =
      groupCohomology.d₀₁ permRep (permRep.ρ threeCycle⁻¹ m) :=
  cochainsMap_principal isCompatiblePair_conj_threeCycle m

theorem hom_bijective_conj_threeCycle : Function.Bijective
    (fun p : {β : permRep →ₗ[ℤ] permRep //
      Rep.IsCompatiblePair permRep permRep (MulAut.conj threeCycle).toMonoidHom β} => p.2.hom) :=
  hom_bijective permRep permRep (MulAut.conj threeCycle).toMonoidHom

end GroupCohomologyRestrictionSanity

universe u

open CategoryTheory

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

namespace Rep

section CompatiblePair

variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G) (S : Subgroup G)

theorem isCompatiblePair_restriction :
    IsCompatiblePair M (res S.subtype M) S.subtype LinearMap.id :=
  ⟨fun _ _ => rfl⟩

theorem isCompatiblePair_inflation [S.Normal] :
    IsCompatiblePair (M.quotientToInvariants S) M (QuotientGroup.mk' S)
      (Representation.invariants (M.ρ.comp S.subtype)).subtype :=
  ⟨fun _ _ => rfl⟩

theorem IsCompatiblePair.cohomologyMap_zero {G' : Type u} [Group G'] {M' : Rep.{u} k G'}
    {α : G' →* G} {β : M →ₗ[k] M'} (h : IsCompatiblePair M M' α β) :
    h.cohomologyMap 0 ≫ (groupCohomology.H0Iso M').hom ≫ (groupCohomology.shortComplexH0 M').f =
      (groupCohomology.H0Iso M).hom ≫ (groupCohomology.shortComplexH0 M).f ≫
        ModuleCat.ofHom β :=
  groupCohomology.map_H0Iso_hom_f α h.hom

end CompatiblePair

theorem not_isCompatiblePair_one_id {G : Type} [Group G] {g : G} (hg : g ≠ 1) :
    ¬ IsCompatiblePair (Rep.ofMulAction ℤ G G) (Rep.ofMulAction ℤ G G) (1 : G →* G)
      LinearMap.id := by
  intro h
  have h1 := h.map_ρ g (MonoidAlgebra.single (1 : G) (1 : ℤ))
  rw [MonoidHom.one_apply, map_one] at h1
  change MonoidAlgebra.single (1 : G) (1 : ℤ) =
    Representation.ofMulAction ℤ G G g (MonoidAlgebra.single 1 1) at h1
  rw [Representation.ofMulAction_single, smul_eq_mul, mul_one] at h1
  exact hg ((MonoidAlgebra.single_left_inj one_ne_zero).1 h1).symm

end Rep

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

theorem relNorm_top (m : invariants (ρ.comp (⊤ : Subgroup G).subtype)) :
    (ρ.relNorm ⊤ m : V) = m := by
  have := QuotientGroup.subsingleton_quotient_top (G := G)
  simp only [relNorm, LinearMap.codRestrict_apply, LinearMap.sum_apply]
  rw [Fintype.sum_subsingleton _ ((1 : G) : G ⧸ (⊤ : Subgroup G))]
  change ρ 1 m = m
  rw [map_one, Module.End.one_apply]

theorem relNorm_bot [Fintype G] (m : invariants (ρ.comp (⊥ : Subgroup G).subtype)) :
    (ρ.relNorm ⊥ m : V) = ρ.norm m := by
  simp only [relNorm, LinearMap.codRestrict_apply, LinearMap.sum_apply, norm]
  refine Fintype.sum_equiv (QuotientGroup.quotientBot (G := G)).toEquiv _ _ fun q => ?_
  induction q using QuotientGroup.induction_on with
  | H g => rfl

theorem relNorm_trivial (S : Subgroup G) [S.FiniteIndex]
    (m : invariants ((trivial k G V).comp S.subtype)) :
    ((trivial k G V).relNorm S m : V) = S.index • (m : V) := by
  simp only [relNorm, LinearMap.codRestrict_apply, LinearMap.sum_apply]
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using QuotientGroup.induction_on with
  | H g => rfl

end Representation

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G)

open scoped Classical in
theorem coindNorm_apply (S : Subgroup G) [S.FiniteIndex] (φ : coind S.subtype (res S.subtype M)) :
    (M.coindNorm S).hom φ =
      ∑ q : Quotient (QuotientGroup.rightRel S), M.ρ q.out⁻¹ (φ.1 q.out) := by
  change ((indResAdjunction k S.subtype).counit.app M).hom (coindToInd (res S.subtype M) φ) = _
  rw [coindToInd_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [← Quotient.out_eq q]
  rw [Quotient.liftOn_mk]
  change ((indResHomEquiv S.subtype (res S.subtype M) M).symm (𝟙 _)).hom _ = _
  simp only [res_obj_ρ, indResHomEquiv_symm_apply, hom_id,
    Representation.IntertwiningMap.toLinearMap_id, LinearMap.comp_id,
    ConcreteCategory.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.mk_apply, Representation.IntertwiningMap.coe_mk,
    Representation.Coinvariants.lift_mk, TensorProduct.lift.tmul, LinearEquiv.coe_coe,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.lift_apply,
    zero_smul, Finsupp.sum_single_index, one_smul]

theorem isIso_coindNorm_top : IsIso (M.coindNorm ⊤) := by
  have hφ : ∀ (φ : coind (⊤ : Subgroup G).subtype (res (⊤ : Subgroup G).subtype M)) (g : G),
      φ.1 g = M.ρ g (φ.1 1) := fun φ g => by
    simpa only [res_obj_ρ, Subgroup.subtype_apply, mul_one,
      MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply] using
      φ.2 ⟨g, Subgroup.mem_top g⟩ 1
  have key : ∀ φ, (M.coindNorm ⊤).hom φ = φ.1 1 := by
    classical
    intro φ
    have : Subsingleton (Quotient (QuotientGroup.rightRel (⊤ : Subgroup G))) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ =>
        Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.mem_top _))⟩
    rw [coindNorm_apply, Fintype.sum_subsingleton _ (Quotient.mk _ 1), hφ φ, ←
      Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun φ ψ h => ?_, fun m => ?_⟩
  · have h1 : φ.1 1 = ψ.1 1 := by rw [← key, ← key]; exact h
    exact Subtype.ext (funext fun g => by rw [hφ φ, hφ ψ, h1])
  · refine ⟨⟨fun g => M.ρ g m, fun s h => ?_⟩, ?_⟩
    · change M.ρ (s * h) m = M.ρ s (M.ρ h m)
      rw [map_mul, Module.End.mul_apply]
    · change (M.coindNorm ⊤).hom _ = m
      rw [key]
      change M.ρ 1 m = m
      rw [map_one, Module.End.one_apply]

end Rep

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G)

theorem isIso_cores_top (n : ℕ) : IsIso (cores M ⊤ n) := by
  have h1 := Rep.isIso_coindNorm_top M
  exact ((coindIso (Rep.res (⊤ : Subgroup G).subtype M) n).symm ≪≫
    (functor k G n).mapIso (@asIso _ _ _ _ (M.coindNorm ⊤) h1)).isIso_hom

end groupCohomology

namespace Rep

namespace RestrictionPrepWitness

abbrev G4 : Type := Multiplicative (ZMod 4)

abbrev S2 : Subgroup G4 := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))

noncomputable abbrev regRep : Rep ℤ G4 := Rep.ofMulAction ℤ G4 G4

end RestrictionPrepWitness

open RestrictionPrepWitness in
theorem inflationZMod4_prepWitness :
    IsCompatiblePair (regRep.quotientToInvariants S2) regRep (QuotientGroup.mk' S2)
      (Representation.invariants (regRep.ρ.comp S2.subtype)).subtype :=
  ⟨fun _ _ => rfl⟩

end Rep

namespace groupCohomology

section Agreement

variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G) (S : Subgroup G)

theorem infNatTrans_agreement [S.Normal] (r : ℕ) :
    (infNatTrans k S r).app M = (Rep.isCompatiblePair_inflation M S).cohomologyMap r :=
  rfl

theorem resNatTrans_agreement (r : ℕ) :
    (resNatTrans k S.subtype r).app M = (Rep.isCompatiblePair_restriction M S).cohomologyMap r :=
  rfl

end Agreement

end groupCohomology

namespace AddCommGroup

theorem primaryComponent_agreement {A : Type*} [AddCommGroup A] (p : ℕ) (a : A) :
    a ∈ AddCommGroup.primaryComponent A p ↔ ∃ k : ℕ, p ^ k • a = 0 :=
  Iff.rfl

end AddCommGroup
