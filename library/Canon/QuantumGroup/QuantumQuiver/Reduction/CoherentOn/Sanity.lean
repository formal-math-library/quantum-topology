/-
Tests for sheaves of algebras that are coherent on an open subset.
-/
import Canon.QuantumGroup.QuantumQuiver.Reduction.CoherentOn
import Canon.ShortProofs.AlgebraSheaf.Sanity
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Tests for coherence on an open subset

A sheaf of algebras is coherent on `V` exactly if it is quasi-coherent and a coherent module over
the affine opens inside `V`; on the whole scheme this is coherence.  The functions on the complement
of a prime number in the spectrum of the integers are coherent on that complement and not on the
whole.
-/

noncomputable section

universe u

namespace ShortProofs.CoherentOnSanity

open CategoryTheory AlgebraicGeometry Opposite AlgebraSheaf AlgebraSheafRestrict
open AlgebraSheafCoherent (CoherentOn)

section General

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] {A : TopCat.Sheaf RingCat.{u} X}
  {ι : X.ringCatSheaf ⟶ A}

/-- What is so for an open equal to the basic open `D(g)` is what `InvertsOn` says. -/
theorem invertsOn_of_eq {U W : X.Opens} {g : Γ(X, U)} (hW : W = X.basicOpen g) (i : W ⟶ U)
    (h : let c : A.presheaf.obj (op U) := ι.hom.app (op U) g
      let res : A.presheaf.obj (op U) →+* A.presheaf.obj (op W) := (A.presheaf.map i.op).hom
      IsUnit (res c) ∧ (∀ y, ∃ (a : A.presheaf.obj (op U)) (n : ℕ), res a = res (c ^ n) * y) ∧
        ∀ a, res a = 0 → ∃ n : ℕ, c ^ n * a = 0) : InvertsOn A ι U g := by
  subst hW
  exact h

/-- The restriction along an open immersion is coherent exactly if the algebra is so over the affine
opens inside its image. -/
theorem isCoherent_restrict_iff (hc : IsCentral A ι) :
    IsCoherent (restrict f A) (restrictMap f ι) ↔
      ∀ U : X.affineOpens, (U : X.Opens) ≤ f.opensRange →
        (∀ g : Γ(X, U), InvertsOn A ι U g) ∧ CoherentOn hc U := by
  have hc' : IsCentral (restrict f A) (restrictMap f ι) := fun V c a =>
    hc (f ''ᵁ V) ((f.appIso V).inv c) a
  constructor
  · rintro ⟨_, hq, hf⟩ U hU
    obtain ⟨V, rfl⟩ : ∃ V : Y.affineOpens, (⟨f ''ᵁ V, V.2.image_of_isOpenImmersion f⟩ :
        X.affineOpens) = U :=
      ⟨⟨f ⁻¹ᵁ U, U.2.preimage_of_isOpenImmersion f hU⟩, Subtype.ext
        ((f.image_preimage_eq_opensRange_inf U).trans (inf_eq_right.2 hU))⟩
    refine ⟨fun g => ?_, ?_⟩
    · obtain ⟨g', rfl⟩ : ∃ g', (f.appIso V).inv g' = g :=
        ⟨(f.appIso V).hom g, (f.appIso V).commRingCatIsoToRingEquiv.symm_apply_apply g⟩
      exact invertsOn_of_eq (Scheme.image_basicOpen f g')
        (f.opensFunctor.map (homOfLE (Y.basicOpen_le g'))) (hq V g')
    · let := sectionsAlgebra A ι hc (f ''ᵁ V)
      let := sectionsAlgebra (restrict f A) (restrictMap f ι) hc' V
      let e : Γ(X, f ''ᵁ V) ≃+* Γ(Y, V) := (f.appIso V).commRingCatIsoToRingEquiv
      let : Module Γ(Y, V) (A.presheaf.obj (op (f ''ᵁ V))) :=
        inferInstanceAs (Module Γ(Y, V) ((restrict f A).presheaf.obj (op V)))
      exact coherent_of_ringEquiv (M := A.presheaf.obj (op (f ''ᵁ V))) e.symm (fun r m => rfl)
        (hf V)
  · intro h
    refine ⟨hc', fun V g => ?_, fun V => ?_⟩
    · exact inverts_of_eq (Scheme.image_basicOpen f g)
        (f.opensFunctor.map (homOfLE (Y.basicOpen_le g)))
        ((h ⟨f ''ᵁ V, V.2.image_of_isOpenImmersion f⟩ (f.image_le_opensRange V)).1
          ((f.appIso V).inv g))
    · let := sectionsAlgebra A ι hc (f ''ᵁ V)
      let := sectionsAlgebra (restrict f A) (restrictMap f ι) hc' V
      let e : Γ(X, f ''ᵁ V) ≃+* Γ(Y, V) := (f.appIso V).commRingCatIsoToRingEquiv
      let : Module Γ(Y, V) (A.presheaf.obj (op (f ''ᵁ V))) :=
        inferInstanceAs (Module Γ(Y, V) ((restrict f A).presheaf.obj (op V)))
      refine coherent_of_ringEquiv (M := A.presheaf.obj (op (f ''ᵁ V))) e (fun r m => ?_)
        (h ⟨f ''ᵁ V, V.2.image_of_isOpenImmersion f⟩ (f.image_le_opensRange V)).2
      exact congrArg (fun c => ι.hom.app (op (f ''ᵁ V)) c * m) (e.symm_apply_apply r)

/-- An algebra is coherent on `V` exactly if over the affine opens inside `V` it is quasi-coherent
and a coherent module. -/
theorem isCoherentOn_iff (hc : IsCentral A ι) (V : X.Opens) :
    IsCoherentOn A ι V ↔ ∀ U : X.affineOpens, (U : X.Opens) ≤ V →
      (∀ g : Γ(X, U), InvertsOn A ι U g) ∧ CoherentOn hc U :=
  (isCoherent_restrict_iff V.ι hc).trans (by rw [Scheme.Opens.opensRange_ι])

/-- An algebra coherent on an open is coherent on every smaller one. -/
theorem isCoherentOn_mono (hc : IsCentral A ι) {V W : X.Opens} (h : W ≤ V)
    (hV : IsCoherentOn A ι V) : IsCoherentOn A ι W :=
  (isCoherentOn_iff hc W).2 fun U hU => (isCoherentOn_iff hc V).1 hV U (hU.trans h)

/-- On the whole scheme the notion is coherence. -/
theorem isCoherentOn_top : IsCoherentOn A ι ⊤ ↔ IsCoherent A ι := by
  refine ⟨fun h => ?_, isCoherent_restrict _⟩
  have hc : IsCentral A ι := fun U c a => by
    obtain ⟨V, rfl⟩ : ∃ V : (⊤ : X.Opens).toScheme.Opens, (⊤ : X.Opens).ι ''ᵁ V = U :=
      ⟨(⊤ : X.Opens).ι ⁻¹ᵁ U, by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, top_inf_eq]⟩
    have h1 := h.choose V (((⊤ : X.Opens).ι.appIso V).hom c) a
    have h2 : ((⊤ : X.Opens).ι.appIso V).inv (((⊤ : X.Opens).ι.appIso V).hom c) = c :=
      ((⊤ : X.Opens).ι.appIso V).commRingCatIsoToRingEquiv.symm_apply_apply c
    exact (congrArg (fun c => ι.hom.app _ c * a) h2).symm.trans
      (h1.trans (congrArg (fun c => a * ι.hom.app _ c) h2))
  have h' := (isCoherentOn_iff hc ⊤).1 h
  exact ⟨hc, fun U => (h' U le_top).1, fun U => (h' U le_top).2⟩

end General

section Example

open AlgebraSheafModels AlgebraSheafSanity

/-- The complement of the prime number `2` in the spectrum of the integers. -/
abbrev awayTwo : Spec (CommRingCat.of (Localization.Away (2 : ℤ))) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))

/-- **The functions on the complement of `2` are coherent there and not on the whole spectrum of the
integers.** -/
theorem awayTwo_coherentOn :
    IsCoherentOn (pushforward awayTwo) (pushforwardMap awayTwo) awayTwo.opensRange ∧
      ¬ IsCoherentOn (pushforward awayTwo) (pushforwardMap awayTwo) ⊤ := by
  constructor
  · have hc : IsCentral (pushforward awayTwo) (pushforwardMap awayTwo) := fun U c a =>
      mul_comm (G := Γ(Spec (CommRingCat.of (Localization.Away (2 : ℤ))), awayTwo ⁻¹ᵁ U)) _ _
    refine (isCoherentOn_iff hc _).2 fun U hU => ⟨pushforward_invertsOn awayTwo U, ?_⟩
    have := IsLocallyNoetherian.component_noetherian U
    let := sectionsAlgebra (pushforward awayTwo) (pushforwardMap awayTwo) hc U
    have := awayTwo.isIso_app U hU
    have hfin : Module.Finite Γ(Spec (CommRingCat.of ℤ), U)
        ((pushforward awayTwo).presheaf.obj (op (U : Scheme.Opens _))) :=
      show (awayTwo.app U).hom.Finite from
        RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (awayTwo.app U)).2
    exact ⟨hfin, fun n φ => IsNoetherian.noetherian _⟩
  · rw [isCoherentOn_top, isCoherent_pushforward_iff]
    intro h
    have h1 : (algebraMap ℤ (Localization.Away (2 : ℤ))).IsIntegral :=
      ((IsFinite.SpecMap_iff _).1 h).to_isIntegral
    have h2 := h1.isLocalHom (IsLocalization.injective _ (Submonoid.powers_le.2
      (mem_nonZeroDivisors_of_ne_zero two_ne_zero)))
    have h3 : IsUnit (2 : ℤ) := isUnit_of_map_unit (algebraMap ℤ (Localization.Away (2 : ℤ))) 2
      (IsLocalization.Away.algebraMap_isUnit 2)
    exact absurd (Int.isUnit_iff.1 h3) (by decide)

end Example

end ShortProofs.CoherentOnSanity

end
