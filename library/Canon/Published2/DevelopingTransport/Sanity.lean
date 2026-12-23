/-
Tests for the transport of a developing pair.
-/
import Canon.Lemmas.Covering.OrbitSpace
import Canon.Lemmas.Hyperbolic.ConjugateModel
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.DevelopingPairFamilies
import Canon.Published2.DevelopingTransport

/-!
# Tests for the transport of a developing pair

* The developing map and the holonomy at the image of a point and of a covering transformation; the
  hyperbolic structure and its completeness do not change.
* The identity and composites.
* With the same covering and a Möbius transformation, the two holonomies are conjugate in the sense
  of `Hyperbolic.IsHolonomyConj`.
* For a complete hyperbolic structure with the group `Γ`, the transport by an isometry `g` is the
  developing pair of the structure with the group `g Γ g⁻¹`. Example: the translations by the
  integers and the dilation by `2`.
-/

namespace Published2.DevelopingTransportSanity

open Hyperbolic Topology Published2.DevelopingTransport

section General

variable {X E E' E'' Γ Γ' Γ'' : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace E'] [TopologicalSpace E''] [Group Γ] [Group Γ'] [Group Γ''] [MulAction Γ E]
  [MulAction Γ' E'] [MulAction Γ'' E''] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}
  (P : DevelopingPair e) (e' : X ≃ₜ MulAction.orbitRel.Quotient Γ' E') (f : E ≃ₜ E') (φ : Γ ≃* Γ')
  (hf : ∀ γ p, f (γ • p) = φ γ • f p)
  (he : ∀ p, e'.symm (Quotient.mk _ (f p)) = e.symm (Quotient.mk _ p))
  (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)

/-- The developing map at the image of the point `p` is `g` applied to the developed point. -/
theorem transport_dev_apply (p : E) : (transport P e' f φ hf he g).dev (f p) = g (P.dev p) :=
  congrArg (fun q => g (P.dev q)) (f.symm_apply_apply p)

/-- The holonomy of the image of the covering transformation `γ` is the conjugate by `g` of that of
`γ`. -/
theorem transport_hol_apply (γ : Γ) :
    (transport P e' f φ hf he g).hol (φ γ) = g * P.hol γ * g⁻¹ :=
  congrArg (fun δ => g * P.hol δ * g⁻¹) (φ.symm_apply_apply γ)

/-- The hyperbolic structure does not change. -/
theorem transport_toHyperbolicStructure :
    (transport P e' f φ hf he g).toHyperbolicStructure = P.toHyperbolicStructure :=
  rfl

/-- The transported structure is complete exactly when the given one is. -/
theorem isComplete_transport_iff : (transport P e' f φ hf he g).IsComplete ↔ P.IsComplete :=
  (IsCoveringMap.homeomorph_comp_iff (f := P.dev ∘ f.symm) g.toHomeomorph).trans
    (IsCoveringMap.comp_homeomorph_iff f.symm)

/-- The transport by the identities changes nothing. -/
theorem transport_refl :
    transport P e (Homeomorph.refl E) (MulEquiv.refl Γ) (fun _ _ => rfl) (fun _ => rfl) 1 = P :=
  DevelopingPair.eq_of_atlas_eq_of_dev_eq_of_hol_eq rfl rfl <| MonoidHom.ext fun γ => by
    show 1 * P.hol γ * 1⁻¹ = P.hol γ
    rw [one_mul, inv_one, mul_one]

/-- Two transports in succession are the transport by the composites. -/
theorem transport_transport (e'' : X ≃ₜ MulAction.orbitRel.Quotient Γ'' E'') (f' : E' ≃ₜ E'')
    (φ' : Γ' ≃* Γ'') (hf' : ∀ γ p, f' (γ • p) = φ' γ • f' p)
    (he' : ∀ p, e''.symm (Quotient.mk _ (f' p)) = e'.symm (Quotient.mk _ p))
    (g' : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    transport (transport P e' f φ hf he g) e'' f' φ' hf' he' g' =
      transport P e'' (f.trans f') (φ.trans φ')
        (fun γ p => (congrArg f' (hf γ p)).trans (hf' _ _)) (fun p => (he' _).trans (he p))
        (g' * g) :=
  DevelopingPair.eq_of_atlas_eq_of_dev_eq_of_hol_eq rfl rfl <| MonoidHom.ext fun γ => by
    show g' * (g * P.hol (φ.symm (φ'.symm γ)) * g⁻¹) * g'⁻¹ =
      g' * g * P.hol (φ.symm (φ'.symm γ)) * (g' * g)⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc]

end General

/-- Developing maps that correspond under a homeomorphism over the manifold and an isometry induce
the same charts. -/
private theorem devCharts_subset {X E E' : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace E'] {π : E → X} {π' : E' → X} {dev : E → UpperHalfSpace}
    {dev' : E' → UpperHalfSpace} (f : E ≃ₜ E') (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hπ : ∀ p, π' (f p) = π p) (hdev : ∀ p, dev' (f p) = g (dev p)) :
    devCharts π dev ⊆ devCharts π' dev' := by
  intro ψ hψ p' hp'
  have hπ' : ∀ q', π' q' = π (f.symm q') := fun q' => by rw [← hπ, f.apply_symm_apply]
  rw [hπ'] at hp'
  obtain ⟨k, hk⟩ := hψ _ hp'
  refine ⟨k * g⁻¹, (f.symm.continuous.continuousAt.eventually hk).mono fun q' hq' => ?_⟩
  rw [hπ', hq', ← f.apply_symm_apply q', hdev, IsometryEquiv.mul_apply,
    IsometryEquiv.inv_apply_self, f.apply_symm_apply]

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- With the same covering, and a Möbius transformation as the isometry, the holonomy is conjugate
to the given one. -/
theorem isHolonomyConj_transport (P : DevelopingPair S.homeomorph)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    IsHolonomyConj P.hol (transport P S.homeomorph (Homeomorph.refl _) (MulEquiv.refl _)
      (fun _ _ => rfl) (fun _ => rfl) (moebius A)).hol :=
  ⟨A, fun _ => rfl⟩

/-- **The conjugate group**: the group `Γ` of a complete hyperbolic structure on `X` and its
conjugate `g Γ g⁻¹` by an isometry `g` give the same hyperbolic structure on `X`, and the transport
by `g` carries the developing pair of the first, the identity with the inclusion of `Γ`, to that of
the second. -/
theorem exists_transport_developingPair (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ (S' : CompleteStructure X) (φ : S.Γ ≃* S'.Γ)
      (hf : ∀ (γ : S.Γ) (p : UpperHalfSpace), g.toHomeomorph (γ • p) = φ γ • g.toHomeomorph p)
      (he : ∀ p, S'.homeomorph.symm (Quotient.mk _ (g.toHomeomorph p)) =
        S.homeomorph.symm (Quotient.mk _ p)),
      S'.Γ = S.Γ.map (MulAut.conj g).toMonoidHom ∧
        transport S.developingPair S'.homeomorph g.toHomeomorph φ hf he g = S'.developingPair := by
  let φ : S.Γ ≃* S.Γ.map (MulAut.conj g).toMonoidHom :=
    S.Γ.equivMapOfInjective _ (MulAut.conj g).injective
  have hf : ∀ (γ : S.Γ) (p : UpperHalfSpace), g.toHomeomorph (γ • p) = φ γ • g.toHomeomorph p :=
    fun γ p => by
      show g ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = (g * γ * g⁻¹) (g p)
      rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
  have hq := isQuotientCoveringMap_comp_symm S.proj_isQuotientCoveringMap g.toHomeomorph φ hf
  let S' : CompleteStructure X :=
    { S.conjugate g with homeomorph := hq.homeomorphQuotient }
  have he : ∀ p, S'.homeomorph.symm (Quotient.mk _ (g.toHomeomorph p)) =
      S.homeomorph.symm (Quotient.mk _ p) := fun p =>
    (hq.homeomorphQuotient_symm_mk _).trans (congrArg S.proj (g.toHomeomorph.symm_apply_apply p))
  refine ⟨S', φ, hf, he, rfl, DevelopingPair.eq_of_atlas_eq_of_dev_eq_of_hol_eq ?_ ?_ ?_⟩
  · have h1 : (transport S.developingPair S'.homeomorph g.toHomeomorph φ hf he g).atlas =
        devCharts S.proj id := rfl
    have h2 : S'.developingPair.atlas = devCharts S'.proj id := rfl
    rw [h1, h2]
    exact (devCharts_subset (dev := id) (dev' := id) g.toHomeomorph g he fun _ => rfl).antisymm
      (devCharts_subset (dev := id) (dev' := id) g.toHomeomorph.symm g⁻¹
        (fun p => (he _).symm.trans (congrArg S'.proj (g.toHomeomorph.apply_symm_apply p)))
        fun _ => rfl)
  · exact funext fun p => g.toHomeomorph.apply_symm_apply p
  · exact MonoidHom.ext fun γ' => congrArg Subtype.val (φ.apply_symm_apply γ')

/-- **Example.** Let `Γ` be the group of the translations by the integers, and let `D` be the
dilation `(z, t) ↦ (2 z, 2 t)`. The transport of the developing pair of `Γ` by `D` is the developing
pair of the group of the translations by the even integers: the developing map is the identity, and
the covering transformation that corresponds to the translation by `1` has the translation by `2` as
holonomy. -/
theorem exists_transport_rankOneModel :
    ∃ D : UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ p, (D p).z = 2 * p.z ∧ (D p).t = 2 * p.t) ∧
      ∃ (S' : CompleteStructure _) (φ : rankOneModel.Γ ≃* S'.Γ)
        (hf : ∀ (γ : rankOneModel.Γ) (p : UpperHalfSpace),
          D.toHomeomorph (γ • p) = φ γ • D.toHomeomorph p)
        (he : ∀ p, S'.homeomorph.symm (Quotient.mk _ (D.toHomeomorph p)) =
          rankOneModel.homeomorph.symm (Quotient.mk _ p)),
        S'.Γ = Subgroup.zpowers (translation 2) ∧
          (∀ p, (transport rankOneModel.developingPair S'.homeomorph D.toHomeomorph φ hf he
            D).dev p = p) ∧
          (transport rankOneModel.developingPair S'.homeomorph D.toHomeomorph φ hf he D).hol
            (φ ⟨translation 1, Subgroup.mem_zpowers _⟩) = translation 2 := by
  have hD : ∀ p, (moebius (dilationMatrix 2 two_pos) p).z = 2 * p.z ∧
      (moebius (dilationMatrix 2 two_pos) p).t = 2 * p.t := fun p =>
    ⟨(dilationMatrix_smul_z _ _ p).trans (by norm_num), dilationMatrix_smul_t _ _ p⟩
  refine ⟨moebius (dilationMatrix 2 two_pos), hD, ?_⟩
  generalize moebius (dilationMatrix 2 two_pos) = D at hD ⊢
  have h1 : D * translation 1 * D⁻¹ = translation 2 := by
    refine mul_inv_eq_of_eq_mul (IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ ?_)
    · rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, (hD _).1, translation_apply_z,
        translation_apply_z, (hD _).1]
      ring
    · rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, (hD _).2, translation_apply_t,
        translation_apply_t, (hD _).2]
  obtain ⟨S', φ, hf, he, hΓ, h⟩ := exists_transport_developingPair rankOneModel D
  refine ⟨S', φ, hf, he, ?_, fun p => ?_, ?_⟩
  · rw [hΓ]
    exact (MonoidHom.map_zpowers _ _).trans (congrArg Subgroup.zpowers h1)
  · rw [h]
    rfl
  · rw [transport_hol_apply]
    exact h1

end Published2.DevelopingTransportSanity
