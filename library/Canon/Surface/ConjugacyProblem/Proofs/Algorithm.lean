/-
The algorithm of the conjugacy problem from its certificate, its decider and its small cases.
-/
import Canon.Manifold3.SphereRecognition
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Pair
import Canon.Surface.ConjugacyProblem.Proofs.Double.Program
import Canon.Surface.ExtendedMappingClassGroup
import Canon.TopManifold.Basic
import Canon.TopManifold.Orientation
import Canon.Triangulation.PLEncoding

/-!
# The algorithm

A certificate of the double is searched.  In genus at least two the decider of two automorphisms
with the classes of the rim answers; otherwise the small cases do.

## Main definitions

* `NormalSurfaces.Conjugacy.IsListedSurface`: the inputs of the problem.
* `NormalSurfaces.Conjugacy.ReadsConjugacy`: what a certificate has to say in genus at least two.

## Main results

* `NormalSurfaces.Conjugacy.exists_partrec_isConj_mappingClass`: the algorithm.

This file contains lemmas and auxiliary definitions only.
-/

open Homeomorph
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- The space of the list is a connected orientable surface. -/
def IsListedSurface (c : ℕ × List (List ℕ)) : Prop :=
  TopManifold.IsTopologicalManifold 2 (Manifold3.tetrahedraSpace c) ∧
    ConnectedSpace (Manifold3.tetrahedraSpace c) ∧
      Nonempty (TopManifold.Orientation 2 (Manifold3.tetrahedraSpace c))

/-- The state read from the certificate is that of two automorphisms and an invariant multicurve
in which conjugacy of the mapping classes is seen. -/
def ReadsConjugacy (c : ℕ × List (List ℕ)) (z : DoubleCert) : Prop :=
  ∀ ef eg (f g : Manifold3.tetrahedraSpace c ≃ₜ Manifold3.tetrahedraSpace c),
    PLEncoding.IsEncodingOf c ef f → PLEncoding.IsEncodingOf c eg g →
    ∃ φ ψ : MulAut (SurfaceGroup z.1.1),
      Represents ((doubleState c z ef).1.getD 0 []) φ.toMonoidHom ∧
      Represents ((doubleState c z eg).1.getD 0 []) ψ.toMonoidHom ∧
      let C := fun j : Fin (doubleState c z ef).2.length =>
        surfaceVal z.1.1 ((doubleState c z ef).2.getD j [])
      IsInvariantMulticurve ![φ] C ∧
        (IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g) ↔
          ∃ θ : MulAut (SurfaceGroup z.1.1), SameOuter (θ * φ * θ⁻¹) ψ ∧
            ∀ j, ∃ j' y, θ (C j) = y * C j' * y⁻¹ ∨ θ (C j) = y * (C j')⁻¹ * y⁻¹)

/-- An answer is correct on the input. -/
def AnswersConjugacy (c : ℕ × List (List ℕ)) (ef eg : List (List ℕ) × List (List ℕ) × List (List ℕ))
    (R : Part Bool) : Prop :=
  ∀ f g : Manifold3.tetrahedraSpace c ≃ₜ Manifold3.tetrahedraSpace c,
    PLEncoding.IsEncodingOf c ef f → PLEncoding.IsEncodingOf c eg g →
      ∃ b : Bool, b ∈ R ∧ (b = true ↔ IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g))

/-- The inputs of the algorithm. -/
abbrev ConjugacyInput : Type :=
  (ℕ × List (List ℕ)) × (List (List ℕ) × List (List ℕ) × List (List ℕ)) ×
    (List (List ℕ) × List (List ℕ) × List (List ℕ))

/-- **The algorithm, from the decider, the certificates and the small cases.** -/
theorem exists_partrec_isConj_mappingClass {Φ β : ℕ → ℕ → ℕ} (hΦ : Computable₂ Φ)
    (hβ : Computable₂ β) (hconnect : ConnectBound Φ) (hbound : ConjugatorBound β)
    {A : ℕ → GenWord → Bool} (hA : Computable₂ A)
    (hcert : ∀ c, IsListedSurface c → ∃ z, checksDouble A c z = true)
    (hread : ∀ c z, IsListedSurface c → checksDouble A c z = true → 2 ≤ z.1.1 →
      ReadsConjugacy c z)
    {Q : ConjugacyInput × DoubleCert →. Bool} (hQ : Partrec Q)
    (hsmall : ∀ c z, IsListedSurface c → checksDouble A c z = true → z.1.1 < 2 →
      ∀ ef eg, AnswersConjugacy c ef eg (Q ((c, ef, eg), z))) :
    ∃ R : ConjugacyInput →. Bool, Partrec R ∧
      ∀ c, IsListedSurface c → ∀ ef eg, AnswersConjugacy c ef eg (R (c, ef, eg)) := by
  obtain ⟨P, hP, hPspec⟩ := exists_partrec_conjugate_pair hΦ hβ hconnect hbound
  let cert : ConjugacyInput → ℕ → Option DoubleCert := fun q k =>
    (Encodable.decode (α := DoubleCert) k).bind fun z =>
      bif checksDouble A q.1 z then some z else none
  let body : ConjugacyInput × DoubleCert →. Bool := fun p =>
    bif decide (2 ≤ p.2.1.1) then P (p.2.1.1, (doubleState p.1.1 p.2 p.1.2.1).1.getD 0 [],
      (doubleState p.1.1 p.2 p.1.2.2).1.getD 0 [], (doubleState p.1.1 p.2 p.1.2.1).2) else Q p
  refine ⟨fun q => (Nat.rfindOpt (cert q)).bind fun z => body (q, z), ?_, ?_⟩
  · have hcert : Computable₂ cert := Computable.option_bind
      (Computable.decode.comp Computable.snd) (Computable₂.mk (Computable.cond
        (computable_checksDouble hA (Computable.fst.comp (Computable.fst.comp Computable.fst))
          Computable.snd)
        (Computable.option_some.comp Computable.snd) (Computable.const none)))
    have hc : Computable fun p : ConjugacyInput × DoubleCert => p.1.1 :=
      Computable.fst.comp Computable.fst
    have hG : Computable fun p : ConjugacyInput × DoubleCert => p.2.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.snd)
    have hs := computable_doubleState hc Computable.snd
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
    have ht := computable_doubleState hc Computable.snd
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
    have hbody : Partrec body := Partrec.cond
      (Primrec.nat_le.decide.to_comp.comp (Computable.const 2) hG)
      (hP.comp (hG.pair ((computable_getD [] (Computable.fst.comp hs) (Computable.const 0)).pair
        ((computable_getD [] (Computable.fst.comp ht) (Computable.const 0)).pair
          (Computable.snd.comp hs))))) hQ
    exact (Partrec.rfindOpt hcert).bind hbody.to₂
  intro c hc ef eg f g hf hg
  have hdom : (Nat.rfindOpt (cert (c, ef, eg))).Dom := by
    obtain ⟨z, hz⟩ := hcert c hc
    exact Nat.rfindOpt_dom.2 ⟨Encodable.encode z, z, by
      simp only [cert, Encodable.encodek, Option.bind_some, hz, cond_true, Option.mem_def]⟩
  obtain ⟨z, hz⟩ := Part.dom_iff_mem.1 hdom
  have hcheck : checksDouble A c z = true := by
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hz
    simp only [cert, Option.mem_def, Option.bind_eq_some_iff] at hk
    obtain ⟨w, -, hw⟩ := hk
    rcases h : checksDouble A c w with _ | _ <;> simp [h] at hw
    exact hw ▸ h
  suffices ∃ b, b ∈ body ((c, ef, eg), z) ∧
      (b = true ↔ IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g)) from
    this.imp fun b hb => ⟨Part.mem_bind_iff.2 ⟨z, hz, hb.1⟩, hb.2⟩
  by_cases hG : 2 ≤ z.1.1
  · obtain ⟨φ, ψ, hφ, hψ, hinv, hiff⟩ := hread c z hc hcheck hG ef eg f g hf hg
    obtain ⟨b, hb, hbiff⟩ := hPspec z.1.1 hG φ ψ _ _ _ _ (fun j => rfl) hinv hφ hψ
    exact ⟨b, by simpa [body, hG] using hb, hbiff.trans hiff.symm⟩
  · obtain ⟨b, hb, hbiff⟩ := hsmall c z hc hcheck (by omega) ef eg f g hf hg
    exact ⟨b, by simpa [body, hG] using hb, hbiff⟩

end NormalSurfaces.Conjugacy
