/-
Tests and examples for the quantum representation on the space of a Heegaard splitting.
-/
import Canon.WRT.QuantumRepresentation
import Canon.QuantumRep.Basic
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.WRT.SkeinImplementer
import Canon.Lemmas.WRT.SkeinLines
import Canon.Lemmas.WRT.CliffordSpan

/-!
# Tests for `WRT.IsQuantumRepresentation`

* The target is the group of projective automorphisms: two automorphisms have one class exactly
  when they differ by a scalar (`mk_eq_mk_iff`).
* The index is at least three and the parameter has order `2p` (`three_le_and_orderOf`); the index
  two is outside (`not_index_two`).
* Where the operators span all endomorphisms, a homomorphism with the intertwining property is
  the representation (`iff_of_span`); on the Clifford torus they span at every level `k ≥ 2` of
  `SU(2)`, so there the property alone gives the representation of index `p = 2k`
  (`clifford_su2_iff`).
* The link with `QuantumRep.rep`: a homomorphism is the representation exactly when its lifts at
  every class conjugate operators as that representation on operators does (`iff_rep`).
* The mapping cylinder of a diffeomorphism that extends over the handlebody moves the links of the
  handlebody, and its class is the value (`apply_eq_of_extension`).
* The level three of `SO(3)`: on every splitting exactly one representation, the trivial one
  (`existsUnique_level_three`).
* The torus at a primitive twelfth root of unity, `k = 3` of `SU(2)`: there is exactly one
  representation, its value at the Dehn twist `(z, w) ↦ (z w, w)` is the class of `a + b c`, for
  the operator `c` of the curve `(1, 0)` and the twist coefficients `a - b = 1`, `a + b = -A³`, and
  this is not the class of the identity; so the trivial homomorphism is not a representation
  (`exists_torus_twelfth`, `existsUnique_torus_twelfth`, `not_trivial_torus_twelfth`).
-/

namespace WRT.QuantumRepresentationSanity

open scoped Manifold ContDiff
open Skein QuantumRep Set Function

noncomputable section

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) {p : ℕ} {A : ℂˣ}
  {ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
    Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}

/-- The target is the automorphisms modulo scalars. -/
theorem mk_eq_mk_iff (T T' : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) :
    (QuotientGroup.mk T : (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
        Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)) = QuotientGroup.mk T' ↔
      ∃ c : ℂ, ∀ v, T' v = c • T v := by
  rw [QuotientGroup.eq, LinearEquiv.mem_center_iff]
  refine exists_congr fun c => ⟨fun h v => ?_, fun h v => ?_⟩
  · simpa [LinearEquiv.mul_apply] using congrArg T (h v)
  · show T.symm (T' v) = c • v
    rw [h, map_smul, T.symm_apply_apply]

/-- The domain: an index at least three and a parameter of order `2p`. -/
theorem three_le_and_orderOf (h : IsQuantumRepresentation s p A ρ) :
    3 ≤ p ∧ orderOf A = 2 * p :=
  ⟨h.1, h.2.1.eq_orderOf.symm⟩

/-- At the index two, below both series, nothing is a representation. -/
theorem not_index_two : ¬ IsQuantumRepresentation s 2 A ρ := fun h =>
  absurd (three_le_and_orderOf s h).1 (by norm_num)

/-- The value is moved as the diffeomorphism moves links. -/
theorem intertwines (h : IsQuantumRepresentation s p A ρ) (f : Surface.diffeoGroup oF (∅ : Set F))
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) (hT : QuotientGroup.mk T = ρ (QuotientGroup.mk f))
    (L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ))) :
    T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ T.toLinearMap :=
  (h.2.2 ρ).2 rfl f T hT L L' hL

/-- Outside the theory, at `A = 1`, nothing is a representation. -/
theorem not_at_one (ρ : Surface.Mod oF (∅ : Set F) →*
    (BHMVSpace s ℂ (1 : ℂˣ) ≃ₗ[ℂ] BHMVSpace s ℂ (1 : ℂˣ)) ⧸
      Subgroup.center (BHMVSpace s ℂ (1 : ℂˣ) ≃ₗ[ℂ] BHMVSpace s ℂ (1 : ℂˣ))) :
    ¬ IsQuantumRepresentation s p 1 ρ := fun h => by
  have h' := three_le_and_orderOf s h
  rw [orderOf_one] at h'
  omega

/-- Where the operators span all endomorphisms, a homomorphism whose lifts move the operators as
diffeomorphisms move links has, at the class of `f`, the value of every automorphism moving them
as `f` does. -/
theorem apply_eq_of_intertwines [T2Space F]
    (hspan : Submodule.span ℂ (range fun L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) =>
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) = ⊤)
    (hρ : ∀ (f : Surface.diffeoGroup oF (∅ : Set F)) (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
      QuotientGroup.mk T = ρ (QuotientGroup.mk f) →
      ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
          T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
            skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ T.toLinearMap)
    (f : Surface.diffeoGroup oF (∅ : Set F))
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)
    (hT : ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
        T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
          skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ T.toLinearMap) :
    ρ (QuotientGroup.mk f) = QuotientGroup.mk T := by
  obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective (ρ (QuotientGroup.mk f))
  rw [← hU, QuotientGroup.eq, LinearEquiv.mem_center_iff, ← LinearEquiv.conjAlgAut_eq_one_iff,
    map_mul, map_inv, inv_mul_eq_one]
  refine AlgEquiv.toLinearMap_injective (LinearMap.ext_on_range hspan fun L => ?_)
  let L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) := L.map (Prod.map (f : F ≃ₜ F) id)
  have hp := Surface.contMDiff_of_mem_diffeoGroup f.2
  have hL' : (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) :=
    FramedLink.coe_map (hp.prodMap contMDiff_id) ((f : F ≃ₜ F).injective.prodMap injective_id)
      (preserves_prodMap_id_of_contMDiff hp f.2.1.1.2.2) L
  show LinearEquiv.conjAlgAut ℂ _ U _ = LinearEquiv.conjAlgAut ℂ _ T _
  rw [LinearEquiv.conjAlgAut_apply, LinearEquiv.conjAlgAut_apply, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, hρ f U hU L L' hL', hT L L' hL', LinearMap.comp_assoc,
    LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
    LinearEquiv.symm_trans_self]

/-- **Where the operators span all endomorphisms, the intertwining property is enough**: the
homomorphisms with it at an index of the theory are the representation. -/
theorem iff_of_span [T2Space F]
    (hspan : Submodule.span ℂ (range fun L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) =>
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) = ⊤)
    (hp : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p)) :
    IsQuantumRepresentation s p A ρ ↔
      ∀ (f : Surface.diffeoGroup oF (∅ : Set F)) (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
        QuotientGroup.mk T = ρ (QuotientGroup.mk f) →
        ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
          (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
            T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
              skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ
                T.toLinearMap := by
  refine ⟨intertwines s, fun h => ⟨hp, hA, fun ρ' => ⟨fun h' => ?_, fun e => e ▸ h⟩⟩⟩
  refine MonoidHom.ext fun φ => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (ρ (QuotientGroup.mk f))
  rw [← hT]
  exact apply_eq_of_intertwines s hspan h' f T (h f T hT)

/-- **The mapping cylinder of a diffeomorphism that extends over the handlebody.**  If `φ` is `f`
on the collar, gluing the mapping cylinder of `f` to the handlebody with a link `L` gives the
handlebody with the link `φ(L)`; the automorphism doing so has the class `ρ [f]`. -/
theorem apply_eq_of_extension [T2Space F]
    (hspan : Submodule.span ℂ (range fun L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) =>
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) = ⊤)
    (h : IsQuantumRepresentation s p A ρ) {f : Surface.diffeoGroup oF (∅ : Set F)}
    {φ : s.lower → s.lower} (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hφi : Injective φ)
    (hφo : s.lowerOrientation.Preserves s.lowerOrientation φ)
    (hcol : ∀ q : F × ℝ, φ (s.collar q) = s.collar ((f : F ≃ₜ F) q.1, q.2))
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)
    (hT : ∀ L₁, T (BHMVSpace.ofLink s ℂ A L₁) = BHMVSpace.ofLink s ℂ A (L₁.map φ)) :
    ρ (QuotientGroup.mk f) = QuotientGroup.mk T := by
  refine apply_eq_of_intertwines s hspan (intertwines s h) f T fun L L' hLL' => ?_
  have := s.compactSpace
  suffices e : T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)
        ∘ₗ BHMVSpace.mk s ℂ A =
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ T.toLinearMap
        ∘ₗ BHMVSpace.mk s ℂ A by
    refine LinearMap.ext fun q => ?_
    obtain ⟨u, rfl⟩ : ∃ u, BHMVSpace.mk s ℂ A u = q := Submodule.mkQ_surjective _ q
    exact LinearMap.congr_fun e u
  refine SkeinModule.hom_ext _ ℂ A fun L₁ => ?_
  obtain ⟨L₂, hiso, hoff⟩ :=
    s.isSplittingCollar.exists_isotopic_disjoint_collar s.preserves_lower s.coe_collar L₁
  obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar
    L hoff
  have hact := s.isCollarAction_collarAction ℂ A
  have hK' : ((K.map φ : FramedLink (𝓡 3) s.lower) : Set s.lower) =
      s.collar '' (L' : Set (F × ℝ)) ∪ ((L₂.map φ : FramedLink (𝓡 3) s.lower) : Set s.lower) := by
    rw [FramedLink.coe_map hφ hφi hφo, FramedLink.coe_map hφ hφi hφo, hK, image_union, hLL',
      image_image, image_image]
    simp only [hcol, Prod.map, id_eq]
  have hoff' : Disjoint (range s.collar) ((L₂.map φ : FramedLink (𝓡 3) s.lower) : Set s.lower) := by
    rw [FramedLink.coe_map hφ hφi hφo, Set.disjoint_right]
    rintro _ ⟨y, hy, rfl⟩ ⟨q, hq⟩
    refine Set.disjoint_right.1 hoff hy ⟨((f : F ≃ₜ F).symm q.1, q.2), hφi ?_⟩
    rw [hcol, Homeomorph.apply_symm_apply, hq]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    SkeinModule.mk_eq_of_isotopic _ ℂ A hiso, HeegaardSplitting.skeinOperator_mk,
    hact L L₂ K hoff hK]
  change T (BHMVSpace.ofLink s ℂ A K) = skeinOperator s ℂ A _ (T (BHMVSpace.ofLink s ℂ A L₂))
  rw [hT, hT]
  change _ = skeinOperator s ℂ A _ (BHMVSpace.mk s ℂ A _)
  rw [HeegaardSplitting.skeinOperator_mk, hact L' (L₂.map φ) (K.map φ) hoff' hK']
  rfl

/-- **The link with the representation on operators.**  For every linear map `Φ` of the operator
space sending the class of a link to its operator, a homomorphism is the representation exactly
when every lift of its value at every class conjugates `Φ` as `QuantumRep.rep` acts; such a `Φ`
exists. -/
theorem iff_rep [T2Space F] [Nonempty F] [IsEmpty (J.boundary F)]
    (hspan : Submodule.span ℂ (range fun L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) =>
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) = ⊤)
    (hp : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p)) :
    ∃ Φ : OperatorSpace oF (∅ : Set F) A 0 0 →ₗ[ℂ] Module.End ℂ (BHMVSpace s ℂ A),
      (∀ K (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)), shadow K = (L : Set (F × ℝ)) →
        Φ (OperatorSpace.mk oF ∅ A 0 0 K) =
          skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) ∧
      (IsQuantumRepresentation s p A ρ ↔ ∀ φ (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
        QuotientGroup.mk T = ρ φ → ∀ x, T.toLinearMap ∘ₗ Φ x =
          Φ (rep oF ∅ A 0 0 φ (preservesColours_empty 0 _) x) ∘ₗ T.toLinearMap) := by
  obtain ⟨Ψ, hΨ⟩ := s.exists_algHom_radicalQuotient A
  let Φ := Ψ.toLinearMap ∘ₗ (OperatorSpace.toRadicalQuotient oF A 0 0).toLinearMap
  have hΦ : ∀ K (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)), shadow K = (L : Set (F × ℝ)) →
      Φ (OperatorSpace.mk oF ∅ A 0 0 K) =
        skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) := by
    intro K L h
    change Ψ (OperatorSpace.toRadicalQuotient oF A 0 0 (OperatorSpace.mk oF ∅ A 0 0 K)) = _
    rw [OperatorSpace.toRadicalQuotient_mk, hΨ]
    congr 1
    exact SkeinModule.map_mk_of_coe_eq (contMDiff_subtype_val.prodMap contMDiff_id)
      (Subtype.val_injective.prodMap injective_id)
      (preserves_prodMap_id_of_contMDiff contMDiff_subtype_val
        HeegaardSplitting.preserves_val_punctured_empty) h.symm
  refine ⟨Φ, hΦ, fun h φ T hT x => ?_,
    fun h => (iff_of_span s hspan hp hA).2 fun f T hT L L' hLL' => ?_⟩
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    have e : (LinearMap.llcomp ℂ _ _ _ T.toLinearMap) ∘ₗ Φ =
        (LinearMap.lcomp ℂ _ T.toLinearMap) ∘ₗ Φ ∘ₗ
          (rep oF ∅ A 0 0 (QuotientGroup.mk f) (preservesColours_empty 0 _)).toLinearMap := by
      refine LinearMap.ext_on_range (span_range_operatorSpace_mk oF ∅ A 0 0) fun K => ?_
      obtain ⟨K', hK'⟩ := exists_shadow_eq_image f.2 K
      have hs : ∀ K₀ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set F) × ℝ),
          ∃ L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ), shadow K₀ = (L : Set (F × ℝ)) :=
        fun K₀ => ⟨K₀.map (Prod.map Subtype.val id),
          (FramedLink.coe_map (contMDiff_subtype_val.prodMap contMDiff_id)
            (Subtype.val_injective.prodMap injective_id)
            (preserves_prodMap_id_of_contMDiff contMDiff_subtype_val
              (HeegaardSplitting.preserves_val_punctured_empty (oF := oF))) K₀).symm⟩
      obtain ⟨L, hL⟩ := hs K
      obtain ⟨L', hL'⟩ := hs K'
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [rep_mk_of_shadow (preservesColours_empty 0 _) f rfl hK', hΦ K L hL, hΦ K' L' hL']
      exact intertwines s h f T hT L L' (by rw [← hL', hK', hL])
    exact LinearMap.congr_fun e x
  · obtain ⟨K, hK, -⟩ := HeegaardSplitting.exists_lift (oF := oF) (A := A) L
    obtain ⟨K', hK', -⟩ := HeegaardSplitting.exists_lift (oF := oF) (A := A) L'
    have e := h _ T hT (OperatorSpace.mk oF ∅ A 0 0 K)
    rwa [rep_mk_of_shadow (preservesColours_empty 0 _) f rfl (by rw [hK', hK, hLL']),
      hΦ K L hK, hΦ K' L' hK'] at e

/-- **The level three**: at a primitive sixth root of unity every splitting has exactly one
representation, and it is trivial, as the spaces are lines. -/
theorem existsUnique_level_three (hA : IsPrimitiveRoot A (2 * 3)) (hA' : (A : ℂ) ^ 2 = A - 1) :
    IsQuantumRepresentation s 3 A 1 ∧ ∀ ρ', IsQuantumRepresentation s 3 A ρ' → ρ' = 1 := by
  have h1 : ∀ ρ' : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A), ρ' = 1 := fun ρ' => by
    refine MonoidHom.ext fun φ => ?_
    obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (ρ' φ)
    rw [← hT, MonoidHom.one_apply, QuotientGroup.eq_one_iff, LinearEquiv.mem_center_iff]
    obtain ⟨c, hc⟩ := s.eq_smul_of_sixth hA' (T (BHMVSpace.ofLink s ℂ A ∅))
    refine ⟨c, fun v => ?_⟩
    obtain ⟨a, rfl⟩ := s.eq_smul_of_sixth hA' v
    rw [map_smul, hc, smul_comm]
  refine ⟨⟨le_rfl, hA, fun ρ' => ⟨fun _ => h1 ρ', fun _ f T _ L L' _ => ?_⟩⟩,
    fun ρ' _ => h1 ρ'⟩
  rw [s.skeinOperator_eq_one_of_sixth hA', s.skeinOperator_eq_one_of_sixth hA']
  exact (LinearMap.comp_id _).trans (LinearMap.id_comp _).symm

/-- The mapping class group acts on the quotient of the skein algebra by automorphisms of
algebras, through the maps induced by `f × id`. -/
private theorem exists_autHom [T2Space F] [IsEmpty (J.boundary F)] (oF : Manifold.Orientation J F)
    (A : ℂˣ) :
    ∃ α : Surface.Mod oF (∅ : Set F) →*
        ((radicalIdeal (oF.restrictOpens (punctured (∅ : Set F))) A).ringCon.Quotient ≃ₐ[ℂ]
          (radicalIdeal (oF.restrictOpens (punctured (∅ : Set F))) A).ringCon.Quotient),
      ∀ (f : Surface.diffeoGroup oF (∅ : Set F)) y,
        α (QuotientGroup.mk f) y = radicalQuotientAlgHom f.2 A y := by
  let e := OperatorSpace.toRadicalQuotient oF A 0 0
  let R := repHom oF (∅ : Set F) A 0 0 (preservesColours_empty 0)
  have hR : ∀ (f : Surface.diffeoGroup oF (∅ : Set F)) y,
      e (R (QuotientGroup.mk f) (e.symm y)) = radicalQuotientAlgHom f.2 A y := fun f y =>
    (OperatorSpace.toRadicalQuotient_rep oF A 0 0 f (e.symm y)).trans
      (congrArg (radicalQuotientAlgHom f.2 A) (e.apply_symm_apply y))
  have h1 : ∀ φ, e (R φ (e.symm 1)) = 1 := fun φ => by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    rw [hR, map_one]
  have hm : ∀ φ x y, e (R φ (e.symm (x * y))) = e (R φ (e.symm x)) * e (R φ (e.symm y)) :=
    fun φ x y => by
      obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
      rw [hR, hR, hR, map_mul]
  exact ⟨MonoidHom.mk'
    (fun φ => AlgEquiv.ofLinearEquiv (e.symm.trans ((R φ).trans e)) (h1 φ) (hm φ))
    fun φ ψ => AlgEquiv.ext fun y => by
      show e (R (φ * ψ) (e.symm y)) = e (R φ (e.symm (e (R ψ (e.symm y)))))
      rw [map_mul, e.symm_apply_apply]
      rfl, hR⟩

/-- Automorphisms of an algebra of two by two matrices act on a module over it through units,
so projectively. -/
private theorem exists_skolemNoether_hom {V K G : Type*} [AddCommGroup V] [Module ℂ V] [Ring K]
    [Algebra ℂ K] [Group G] (Θ : K ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (Ψ : K →ₐ[ℂ] Module.End ℂ V) (α : G →* (K ≃ₐ[ℂ] K)) :
    ∃ ρ : G →* (V ≃ₗ[ℂ] V) ⧸ Subgroup.center (V ≃ₗ[ℂ] V),
      (∀ φ, ∃ (k : K) (T : V ≃ₗ[ℂ] V), T.toLinearMap = Ψ k ∧ (∀ y, k * y = α φ y * k) ∧
        ρ φ = QuotientGroup.mk T) ∧
      ∀ φ (k : Kˣ) (T : V ≃ₗ[ℂ] V), T.toLinearMap = Ψ (k : K) →
        (∀ y, (k : K) * y = α φ y * k) → ρ φ = QuotientGroup.mk T := by
  let u : GL (Fin 2) ℂ →* (V ≃ₗ[ℂ] V) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V).toMonoidHom.comp
      (Units.map ((Ψ.comp Θ.symm.toAlgHom : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ V) :
        Matrix (Fin 2) (Fin 2) ℂ →* Module.End ℂ V))
  have hu : Subgroup.center (GL (Fin 2) ℂ) ≤ (Subgroup.center (V ≃ₗ[ℂ] V)).comap u := by
    intro M hM
    obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hM
    refine LinearEquiv.mem_center_iff.2 ⟨a, fun v => ?_⟩
    show Ψ (Θ.symm M.1) v = a • v
    rw [← ha, show Matrix.scalar (Fin 2) a = algebraMap ℂ _ a from rfl, AlgEquiv.commutes,
      AlgHom.commutes, Module.algebraMap_end_apply]
  let E := (Matrix.ProjGenLinGroup.equivAlgAut (Fin 2) ℂ).symm
  let ρ := (QuotientGroup.map _ _ u hu).comp
    (E.toMonoidHom.comp ((AlgEquiv.autCongr Θ).toMonoidHom.comp α))
  have hval : ∀ φ (M : GL (Fin 2) ℂ), Matrix.GeneralLinearGroup.conjAlgAut (Fin 2) ℂ M =
      AlgEquiv.autCongr Θ (α φ) → ρ φ = QuotientGroup.mk (u M) := fun φ M hM => by
    show QuotientGroup.map _ _ u hu (E (AlgEquiv.autCongr Θ (α φ))) = _
    rw [← hM, ← Matrix.ProjGenLinGroup.equivAlgAut_mk, MulEquiv.symm_apply_apply]
    rfl
  refine ⟨ρ, fun φ => ?_, fun φ k T hT hk => ?_⟩
  · obtain ⟨M, hM⟩ := Matrix.GeneralLinearGroup.conjAlgAut_surjective (Fin 2) ℂ
      (AlgEquiv.autCongr Θ (α φ))
    refine ⟨Θ.symm M.1, u M, rfl, fun y => Θ.injective ?_, hval φ M hM⟩
    have h := DFunLike.congr_fun hM (Θ y)
    simp only [Matrix.GeneralLinearGroup.conjAlgAut_apply, AlgEquiv.autCongr_apply,
      AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
    rw [map_mul, map_mul, Θ.apply_symm_apply, ← h, mul_assoc, Units.inv_mul, mul_one]
  · let M : GL (Fin 2) ℂ := Units.map (Θ : K →* Matrix (Fin 2) (Fin 2) ℂ) k
    have hTu : T = u M := LinearEquiv.toLinearMap_injective (hT.trans
      (congrArg Ψ (Θ.symm_apply_apply (k : K)).symm))
    rw [hTu]
    refine hval φ M (AlgEquiv.ext fun y => ?_)
    obtain ⟨y, rfl⟩ := Θ.surjective y
    simp only [Matrix.GeneralLinearGroup.conjAlgAut_apply, AlgEquiv.autCongr_apply,
      AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    show Θ (k : K) * Θ y * (M⁻¹).1 = Θ (α φ y)
    rw [← map_mul, hk, map_mul, mul_assoc]
    exact (congrArg _ M.mul_inv).trans (mul_one _)

/-- A model of the skein algebra modulo its radical by two by two matrices gives a
representation. -/
private theorem exists_of_matrixModel [T2Space F] [IsEmpty (J.boundary F)]
    (hspan : Submodule.span ℂ (range fun L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) =>
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) = ⊤)
    (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot A (2 * p))
    (Θ : (radicalIdeal (oF.restrictOpens (punctured (∅ : Set F))) A).ringCon.Quotient ≃ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ)
    {Ψ : (radicalIdeal (oF.restrictOpens (punctured (∅ : Set F))) A).ringCon.Quotient →ₐ[ℂ]
      Module.End ℂ (BHMVSpace s ℂ A)}
    (hΨ : ∀ x, Ψ (radicalQuotientMk _ A x) =
      skeinOperator s ℂ A (HeegaardSplitting.puncturedAlgHom A x)) :
    ∃ ρ, IsQuantumRepresentation s p A ρ ∧
      ∀ (f : Surface.diffeoGroup oF (∅ : Set F))
        (k : ((radicalIdeal (oF.restrictOpens (punctured (∅ : Set F))) A).ringCon.Quotient)ˣ)
        (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A), T.toLinearMap = Ψ k.1 →
        (∀ y, k.1 * y = radicalQuotientAlgHom f.2 A y * k.1) →
          ρ (QuotientGroup.mk f) = QuotientGroup.mk T := by
  obtain ⟨α, hR⟩ := exists_autHom oF A
  obtain ⟨ρ, hlift, hval⟩ := exists_skolemNoether_hom Θ Ψ α
  refine ⟨ρ, (iff_of_span s hspan hp hA).2 fun f T hT' L L' hLL' => ?_,
    fun f k T hT hk => hval _ k T hT fun y => by rw [hR]; exact hk y⟩
  obtain ⟨k, U, hU, hk, hρ⟩ := hlift (QuotientGroup.mk f)
  rw [hρ, eq_comm, mk_eq_mk_iff] at hT'
  obtain ⟨c, hc⟩ := hT'
  have hTU : T.toLinearMap = c • Ψ k := by rw [← hU]; exact LinearMap.ext hc
  rw [hTU, LinearMap.smul_comp, LinearMap.comp_smul,
    s.apply_comp_skeinOperator A hΨ f (fun y => (hk y).trans (congrArg (· * k) (hR f y))) L L' hLL']

end General

section Torus

private theorem map_smul_one_add_smul {K V : Type*} [Ring K] [Algebra ℂ K] [Ring V] [Algebra ℂ V]
    (Ψ : K →ₐ[ℂ] V) (a b : ℂ) (x : K) : Ψ (a • 1 + b • x) = a • 1 + b • Ψ x := by
  simp

/-- An automorphism that is conjugation by a diagonal matrix is conjugation by a combination of
`1` and the diagonal involution. -/
private theorem exists_unit_of_diagonal {K : Type*} [Ring K] [Algebra ℂ K]
    (Θ : K ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) {c : K} (hc : Θ c = !![-1, 0; 0, 1]) {z : ℂ}
    (hz : z ≠ 0) {a b : ℂ} (h₁ : a - b = 1) (h₂ : a + b = z) {Φ : K → K}
    (hΦ : ∀ y, Θ (Φ y) = !![1, 0; 0, z] * Θ y * !![1, 0; 0, z]⁻¹) :
    ∃ k : Kˣ, (k : K) = a • (1 : K) + b • c ∧
      ∀ y, (k : K) * y = Φ y * k := by
  let M : GL (Fin 2) ℂ := ⟨!![1, 0; 0, z], !![1, 0; 0, z⁻¹],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hz],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hz]⟩
  refine ⟨Units.map (Θ.symm : Matrix (Fin 2) (Fin 2) ℂ →* K) M, ?_, fun y => Θ.injective ?_⟩
  · show Θ.symm M.1 = _
    rw [Θ.symm_apply_eq, map_add, map_smul, map_smul, map_one, hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, ← h₂, show b = a - 1 by linear_combination -h₁]
  · show Θ (Θ.symm M.1 * y) = Θ (Φ y * Θ.symm M.1)
    rw [map_mul, map_mul, Θ.apply_symm_apply, hΦ, mul_assoc,
      Matrix.inv_eq_right_inv (B := (M⁻¹).1) M.mul_inv, M.inv_mul, mul_one]

/-- At a primitive twelfth root of unity the skein algebra of the torus modulo its radical is
the algebra of two by two matrices, in which the twist is conjugation by a unit. -/
private theorem exists_unit_twist {A : ℂˣ} (hA2 : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) :
    Nonempty ((radicalIdeal (Surface.torusOrientation.restrictOpens
        (punctured (∅ : Set (Circle × Circle)))) A).ringCon.Quotient ≃ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∃ k : ((radicalIdeal (Surface.torusOrientation.restrictOpens
          (punctured (∅ : Set (Circle × Circle)))) A).ringCon.Quotient)ˣ,
        k.1 = ((1 - (A : ℂ) ^ 3) / 2) • 1 + (-(1 + (A : ℂ) ^ 3) / 2) •
          radicalQuotientMk _ A (puncturedSlopeClass A 1 0) ∧
        ∀ y, k.1 * y = radicalQuotientAlgHom
          (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix).2 A y * k.1 := by
  have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hfam := isInvolutiveFamily_puncturedSlopeClass A hA2
  have := nontrivial_radicalQuotient_torus A (pow_six_eq_neg_one_of_sq_add_sq A hA2)
  obtain ⟨Θ, hc, -, hT, -⟩ :=
    hfam.exists_algEquiv_matrix hAA hA2 (span_radicalQuotientMk_torus A hA2)
  refine ⟨⟨Θ⟩, exists_unit_of_diagonal Θ hc (neg_ne_zero.2 (pow_ne_zero _ A.ne_zero))
    (by ring) (by ring) (hT _ ?_ ?_)⟩
  · exact radicalQuotientAlgHom_slDiffeo_puncturedSlopeClass A Torus.twistMatrix
      isCoprime_one_left (by simp [Torus.twistMatrix]) (by simp [Torus.twistMatrix])
  · exact radicalQuotientAlgHom_slDiffeo_puncturedSlopeClass A Torus.twistMatrix
      isCoprime_one_right (by simp [Torus.twistMatrix]) (by simp [Torus.twistMatrix])

/-- On the Clifford torus the operators span all endomorphisms at every level `k ≥ 2` of `SU(2)`. -/
private theorem span_eq_top (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) {A : ℂˣ} {k : ℕ}
    (hk : 2 ≤ k) (hA : IsPrimitiveRoot A (2 * (2 * k))) :
    Submodule.span ℂ (range fun L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        ((Circle × Circle) × ℝ) =>
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L)) =
      ⊤ :=
  Clifford.span_range_skeinOperator_eq_top s hl hb hk
    (by rw [show 4 * k = 2 * (2 * k) by ring]; exact IsPrimitiveRoot.coe_units_iff.2 hA)

/-- **The `SU(2)` theory `V_k` on the torus**: at the index `p = 2k`, `k ≥ 2`, the representation
is the homomorphism which intertwines the operators of the Clifford splitting. -/
theorem clifford_su2_iff (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) {A : ℂˣ} {k : ℕ}
    (hk : 2 ≤ k) (hA : IsPrimitiveRoot A (4 * k))
    (ρ : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)) →*
      (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
        Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)) :
    IsQuantumRepresentation s (2 * k) A ρ ↔
      ∀ (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
        (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
        QuotientGroup.mk T = ρ (QuotientGroup.mk f) →
        ∀ L L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
          (L' : Set ((Circle × Circle) × ℝ)) =
              Prod.map (f : Circle × Circle ≃ₜ Circle × Circle) id ''
                (L : Set ((Circle × Circle) × ℝ)) →
            T.toLinearMap ∘ₗ skeinOperator s ℂ A
                (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L) =
              skeinOperator s ℂ A
                  (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L') ∘ₗ
                T.toLinearMap := by
  rw [show 4 * k = 2 * (2 * k) by ring] at hA
  exact iff_of_span s (span_eq_top s hl hb hk hA) (by omega) hA

/-- **The torus at a primitive twelfth root of unity.**  The splitting along the Clifford torus
has a representation at `p = 6`, sending the Dehn twist `(z, w) ↦ (z w, w)` to the class of `a + b c`,
with `a = (1 - A³) / 2`, `b = -(1 + A³) / 2` and `c` the operator of the curve of slope `(1, 0)`. -/
theorem exists_torus_twelfth (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (2 * 6)) :
    ∃ ρ, IsQuantumRepresentation s 6 A ρ ∧
      ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A,
        T.toLinearMap = ((1 - (A : ℂ) ^ 3) / 2) • (1 : Module.End ℂ (BHMVSpace s ℂ A)) +
            (-(1 + (A : ℂ) ^ 3) / 2) • skeinOperator s ℂ A
              (HeegaardSplitting.puncturedAlgHom A (puncturedSlopeClass A 1 0)) ∧
        ρ (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix)) =
          QuotientGroup.mk T := by
  have hA2 := (isPrimitiveRoot_twelve_iff_sq_add_sq A).1 hA
  obtain ⟨Ψ, hΨ⟩ := s.exists_algHom_radicalQuotient A
  obtain ⟨⟨Θ⟩, k, hk, hky⟩ := exists_unit_twist hA2
  obtain ⟨ρ, hρ, hval⟩ := exists_of_matrixModel s (p := 6)
    (span_eq_top s hl hb (k := 3) (by norm_num) hA) (by norm_num) hA Θ hΨ
  obtain ⟨C, T₀, rfl, -, -, hT₀, -⟩ := s.exists_twist_intertwiner hA2
  refine ⟨ρ, hρ, T₀, hT₀, hval _ k T₀ ?_ hky⟩
  exact hT₀.trans ((congrArg Ψ hk).trans ((map_smul_one_add_smul Ψ _ _ _).trans
    (congrArg (_ + _ • ·) (hΨ _)))).symm

/-- The level `k = 3` of `SU(2)`: on the Clifford torus exactly one representation. -/
theorem existsUnique_torus_twelfth (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (2 * 6)) : ∃! ρ, IsQuantumRepresentation s 6 A ρ := by
  obtain ⟨ρ, hρ, -⟩ := exists_torus_twelfth s hl hb hA
  exact ⟨ρ, hρ, fun ρ' h => (hρ.2.2 ρ').1 ((h.2.2 ρ').2 rfl)⟩

/-- At a primitive twelfth root of unity the Dehn twist is not sent to the identity. -/
theorem apply_twist_ne_one (s : HeegaardSplitting Surface.torusOrientation 1) {A : ℂˣ} {ρ}
    (h : IsQuantumRepresentation s 6 A ρ) :
    ρ (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix)) ≠ 1 := by
  intro h1
  have hA2 := (isPrimitiveRoot_twelve_iff_sq_add_sq A).1 h.2.1
  obtain ⟨C, T₀, -, -, ⟨L, hL⟩, hT₀, h₀⟩ := s.exists_twist_intertwiner hA2
  let f := Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix
  have hp := Surface.contMDiff_of_mem_diffeoGroup f.2
  obtain ⟨L', hL'⟩ : ∃ L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      ((Circle × Circle) × ℝ), (L' : Set ((Circle × Circle) × ℝ)) =
      Prod.map (f : Circle × Circle ≃ₜ Circle × Circle) id '' (L : Set _) :=
    ⟨_, FramedLink.coe_map (hp.prodMap contMDiff_id)
      ((Homeomorph.injective _).prodMap injective_id)
      (preserves_prodMap_id_of_contMDiff hp f.2.1.1.2.2) L⟩
  have e0 : skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L)
      = skeinOperator s ℂ A
        (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L') :=
    LinearMap.ext fun v => LinearMap.congr_fun
      (intertwines s h f (LinearEquiv.refl ℂ _) h1.symm L L' hL') v
  have e := h₀ L L' hL'
  rw [← e0, hT₀] at e
  have hb : -(1 + (A : ℂ) ^ 3) / 2 ≠ 0 := by
    intro hb
    have h3 : (A : ℂ) ^ 3 = -1 := by linear_combination -2 * hb
    have h6 := pow_six_eq_neg_one_of_sq_add_sq A hA2
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3] at h6
    norm_num at h6
  refine hL (smul_right_injective _ hb ?_)
  simpa [← Module.End.mul_eq_comp, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] using e

/-- **A non-example**: at a primitive twelfth root of unity the trivial homomorphism is not a
representation. -/
theorem not_trivial_torus_twelfth (s : HeegaardSplitting Surface.torusOrientation 1) (A : ℂˣ) :
    ¬ IsQuantumRepresentation s 6 A 1 := fun h => apply_twist_ne_one s h rfl

end Torus

end

end WRT.QuantumRepresentationSanity
