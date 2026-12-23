/-
The small cases of the algorithm: spheres, discs, tori and annuli.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Small.Annulus
import Canon.Surface.ConjugacyProblem.Proofs.Small.Sphere
import Canon.Surface.ConjugacyProblem.Proofs.Small.Torus
import Canon.Surface.ConjugacyProblem.Proofs.Small.WitnessExists

/-!
# The small cases

When the double of a listed surface has genus below two the surface is a sphere, a disc, a torus
or an annulus, and conjugacy is decided by signs and by two by two matrices.

* `smallAnswer`: the program.
* `exists_partrec_smallCases`: it answers correctly on the small cases.

This file contains lemmas and auxiliary definitions only.
-/

open Homeomorph PLEncoding

namespace NormalSurfaces.Conjugacy

/-- The sign of an encoding, from the first witness. -/
def encodedSign (p : (ℕ × List (List ℕ)) × List (List ℕ) × List (List ℕ) × List (List ℕ)) :
    Part Bool :=
  Nat.rfindOpt fun k => (Encodable.decode (α := SignWitness) k).bind fun w =>
    bif checksWitness p.1 p.2 w then some (witnessSign p.2 w) else none

theorem partrec_encodedSign : Partrec encodedSign := by
  refine Partrec.rfindOpt (Computable.option_bind (Computable.decode.comp Computable.snd)
    (Computable₂.mk (Computable.cond ?_ (Computable.option_some.comp ?_) (Computable.const none))))
  · exact computable_checksWitness (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd
  · exact computable_witnessSign (Computable.snd.comp (Computable.fst.comp Computable.fst))
      Computable.snd

/-- The answer of an encoding is the sign of a witness. -/
theorem exists_mem_encodedSign {c : ℕ × List (List ℕ)}
    {e : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {f : Manifold3.tetrahedraSpace c ≃ₜ Manifold3.tetrahedraSpace c} (hc : IsListedSurface c)
    (h : IsEncodingOf c e f) :
    ∃ w, checksWitness c e w = true ∧ witnessSign e w ∈ encodedSign (c, e) := by
  obtain ⟨w, hw⟩ := exists_checksWitness hc h
  have hdom : (encodedSign (c, e)).Dom := Nat.rfindOpt_dom.2 ⟨Encodable.encode w, witnessSign e w,
    by simp only [Encodable.encodek, Option.bind_some, hw, cond_true, Option.mem_def]⟩
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hb
  simp only [Option.mem_def, Option.bind_eq_some_iff] at hk
  obtain ⟨v, -, hv⟩ := hk
  rcases hcheck : checksWitness c e v with _ | _ <;> simp [hcheck] at hv
  exact ⟨v, hcheck, hv ▸ hb⟩

/-- The answer in the small cases. -/
def smallAnswer (A : ℕ → GenWord → Bool) (p : ConjugacyInput × DoubleCert) : Part Bool :=
  bif decide (p.2.1.1 = 0) then
    (encodedSign (p.1.1, p.1.2.1)).bind fun a =>
      (encodedSign (p.1.1, p.1.2.2)).map fun b => decide (a = b)
  else
    Part.some (bif decide ((rimPairs p.1.1).length = 0) then
      torusAnswer ((doubleState p.1.1 p.2 p.1.2.1).1.getD 0 [])
        ((doubleState p.1.1 p.2 p.1.2.2).1.getD 0 [])
      else decide (annulusInvariants A p.1.1 p.2 p.1.2.1 = annulusInvariants A p.1.1 p.2 p.1.2.2))

theorem partrec_smallAnswer {A : ℕ → GenWord → Bool} (hA : Computable₂ A) :
    Partrec (smallAnswer A) := by
  have hc : Computable fun p : ConjugacyInput × DoubleCert => p.1.1 :=
    Computable.fst.comp Computable.fst
  have hf : Computable fun p : ConjugacyInput × DoubleCert => p.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hg : Computable fun p : ConjugacyInput × DoubleCert => p.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hz : Computable fun p : ConjugacyInput × DoubleCert => p.2 := Computable.snd
  refine Partrec.cond (computable_beq (Computable.fst.comp (Computable.fst.comp hz))
    (Computable.const 0)) ?_ (Computable.cond (computable_beq
      (Computable.list_length.comp (computable_rimPairs hc)) (Computable.const 0)) ?_ ?_)
  · exact (partrec_encodedSign.comp (hc.pair hf)).bind (((partrec_encodedSign.comp
      ((hc.pair hg).comp Computable.fst)).map (computable_beq
        (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂)
  · exact computable_torusAnswer
      (computable_getD [] (Computable.fst.comp (computable_doubleState hc hz hf))
        (Computable.const 0))
      (computable_getD [] (Computable.fst.comp (computable_doubleState hc hz hg))
        (Computable.const 0))
  · exact computable_beq (computable_annulusInvariants hA hc hz hf)
      (computable_annulusInvariants hA hc hz hg)

/-- **The small cases**: the binders of the algorithm. -/
theorem exists_partrec_smallCases {A : ℕ → GenWord → Bool} (hA : IsWordTest A)
    (hA' : Computable₂ A) :
    ∃ Q : ConjugacyInput × DoubleCert →. Bool, Partrec Q ∧
      ∀ c z, IsListedSurface c → checksDouble A c z = true → z.1.1 < 2 →
        ∀ ef eg, AnswersConjugacy c ef eg (Q ((c, ef, eg), z)) := by
  refine ⟨smallAnswer A, partrec_smallAnswer hA', fun c z hc hz hlt ef eg f g hf hg => ?_⟩
  by_cases hG : z.1.1 = 0
  · obtain ⟨v, hv, hva⟩ := exists_mem_encodedSign hc hf
    obtain ⟨w, hw, hwb⟩ := exists_mem_encodedSign hc hg
    refine ⟨decide (witnessSign ef v = witnessSign eg w), ?_, decide_eq_true_iff.trans
      (isConj_iff_witnessSign hA hc hz hG hf hg hv hw).symm⟩
    simp only [smallAnswer, hG, decide_true, cond_true, Part.mem_bind_iff, Part.mem_map_iff]
    exact ⟨_, hva, _, hwb, rfl⟩
  · have h1 : z.1.1 = 1 := by omega
    refine ⟨_, by simp only [smallAnswer, hG, decide_false, cond_false]; exact Part.mem_some _, ?_⟩
    by_cases hrim : rimPairs c = []
    · simp only [hrim, List.length_nil, decide_true, cond_true]
      exact (isConj_iff_torusAnswer hA hc hz hf hg h1 hrim).symm
    · simp only [List.length_eq_zero_iff, hrim, decide_false, cond_false, decide_eq_true_eq]
      exact (isConj_iff_annulusInvariants hA hc hz hf hg h1 hrim).symm

end NormalSurfaces.Conjugacy
