import Canon.Lemmas.Quantum.Stabilizer.StringGroup
import Canon.ToricCode.NoisyMemory.Proofs.LatticeBridge
import Canon.Lemmas.ToricCode.Operators
import Canon.ToricCode.NoisyMemory

/-!
# The logical errors of the toric code

A Pauli operator is a logical error exactly when its syndrome vanishes and its `x`-part is no sum
of stars or its `z`-part no sum of boundaries of faces.
-/

open Quantum CombinatorialMapB Finset

namespace ToricCode

variable {L : ℕ} [NeZero L]

/-- The boundaries of the dual lattice are the sums of stars. -/
theorem dual_boundaries_eq_span :
    (squareTorus L).dual.boundaries = Submodule.span (ZMod 2) (Set.range (starVec L)) :=
  congrArg (fun s => Submodule.span (ZMod 2) (Set.range s))
    (squareTorus_dual_dual_star.trans (funext (squareTorus_star (L := L))))

/-- The boundaries are the sums of boundaries of faces. -/
theorem boundaries_eq_span :
    (squareTorus L).boundaries = Submodule.span (ZMod 2) (Set.range (faceVec L)) :=
  congrArg (fun s => Submodule.span (ZMod 2) (Set.range s))
    (funext (squareTorus_dual_star (L := L)))

/-- **The stabilizer group of the toric code** consists of the products of the `x`-string of a sum
of stars and the `z`-string of a sum of boundaries of faces. -/
theorem mem_stabilizerGroup_iff {u : unitary (QubitSpace (ZMod L × ZMod L × Fin 2) →L[ℂ]
      QubitSpace (ZMod L × ZMod L × Fin 2))} :
    u ∈ stabilizerGroup L ↔
      ∃ a ∈ (squareTorus L).dual.boundaries, ∃ b ∈ (squareTorus L).boundaries,
        (u : QubitSpace (ZMod L × ZMod L × Fin 2) →L[ℂ] _) = pauliString a b := by
  rw [dual_boundaries_eq_span, boundaries_eq_span, ← mem_closure_strings_iff fun v f => by
    rw [dotProduct_comm]; exact starVec_dotProduct_faceVec L v f]
  simp only [stabilizerGroup, vertexOp_eq_pauliXString, plaquetteOp_eq_pauliZString]

/-- The product of the strings of a sum of stars and of a sum of boundaries of faces is an element
of the stabilizer group. -/
theorem exists_mem_stabilizerGroup_eq {a b : ZMod L × ZMod L × Fin 2 → ZMod 2}
    (ha : a ∈ (squareTorus L).dual.boundaries) (hb : b ∈ (squareTorus L).boundaries) :
    ∃ u ∈ stabilizerGroup L,
      (u : QubitSpace (ZMod L × ZMod L × Fin 2) →L[ℂ] _) = pauliString a b :=
  ⟨⟨_, pauliXString_mul_pauliZString_mem_unitary a b⟩,
    mem_stabilizerGroup_iff.mpr ⟨a, ha, b, hb, rfl⟩, rfl⟩

/-- A logical error is an operator with zero syndrome whose two parts are not both trivial. -/
theorem isLogicalError_iff (P : EdgeChain L × EdgeChain L) :
    IsLogicalError L P ↔ syndrome L P = 0 ∧
      ¬(P.1 ∈ (squareTorus L).dual.boundaries ∧ P.2 ∈ (squareTorus L).boundaries) := by
  have hsyn : syndrome L P = 0 ↔
      (∀ v, P.2 ⬝ᵥ starVec L v = 0) ∧ ∀ f, P.1 ⬝ᵥ faceVec L f = 0 := by
    simp only [funext_iff, Sum.forall, syndrome, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    refine and_congr (forall_congr' fun v => ?_) (forall_congr' fun f => ?_)
    · change (squareTorus L).star v ⬝ᵥ P.2 = 0 ↔ _
      rw [squareTorus_star, dotProduct_comm]
    · change (squareTorus L).dual.star f ⬝ᵥ P.1 = 0 ↔ _
      rw [squareTorus_dual_star, dotProduct_comm]
  constructor
  · rintro ⟨u, hu, -, hcomm, hnot⟩
    refine ⟨hsyn.mpr ⟨fun v => ?_, fun f => ?_⟩, fun h => hnot ?_⟩
    · obtain ⟨w, hw, hw'⟩ := exists_mem_stabilizerGroup_eq (a := starVec L v)
        (by rw [dual_boundaries_eq_span]; exact Submodule.subset_span ⟨v, rfl⟩) (zero_mem _)
      have h : Commute ((1 : ℂ) • pauliString P.1 P.2) ((1 : ℂ) • pauliString (starVec L v) 0) := by
        rw [one_smul, one_smul, pauliString, ← hu, ← hw']
        exact congrArg Subtype.val (hcomm w hw).eq
      simpa using (commute_smul_pauliString_iff one_ne_zero one_ne_zero _ _ _ _).mp h
    · obtain ⟨w, hw, hw'⟩ := exists_mem_stabilizerGroup_eq (b := faceVec L f) (zero_mem _)
        (by rw [boundaries_eq_span]; exact Submodule.subset_span ⟨f, rfl⟩)
      have h : Commute ((1 : ℂ) • pauliString P.1 P.2) ((1 : ℂ) • pauliString 0 (faceVec L f)) := by
        rw [one_smul, one_smul, pauliString, ← hu, ← hw']
        exact congrArg Subtype.val (hcomm w hw).eq
      simpa [dotProduct_comm] using
        (commute_smul_pauliString_iff one_ne_zero one_ne_zero _ _ _ _).mp h
    · obtain ⟨w, hw, hw'⟩ := exists_mem_stabilizerGroup_eq h.1 h.2
      exact ⟨0, w, hw, by rw [pow_zero, one_smul, hu, hw', pauliString]⟩
  · rintro ⟨h0, hnot⟩
    obtain ⟨hz, hx⟩ := hsyn.mp h0
    refine ⟨⟨_, pauliXString_mul_pauliZString_mem_unitary P.1 P.2⟩, rfl,
      ⟨0, P.1, P.2, by rw [pow_zero, one_smul]⟩, fun w hw => ?_, ?_⟩
    · obtain ⟨a, ha, b, hb, hw'⟩ := mem_stabilizerGroup_iff.mp hw
      refine Subtype.ext ?_
      have h : Commute ((1 : ℂ) • pauliString P.1 P.2) ((1 : ℂ) • pauliString a b) := by
        rw [commute_smul_pauliString_iff one_ne_zero one_ne_zero]
        rw [dual_boundaries_eq_span] at ha
        rw [boundaries_eq_span] at hb
        rw [dotProduct_eq_zero_of_mem_span (z := fun _ : Unit => P.2) (fun v _ => hz v) ha
            (Submodule.subset_span ⟨(), rfl⟩),
          dotProduct_eq_zero_of_mem_span (x := fun _ : Unit => P.1) (z := faceVec L)
            (fun _ f => by rw [dotProduct_comm]; exact hx f) (Submodule.subset_span ⟨(), rfl⟩) hb,
          add_zero]
      rw [one_smul, one_smul, ← hw'] at h
      exact h.eq
    · rintro ⟨k, w, hw, hk⟩
      obtain ⟨a, ha, b, hb, hw'⟩ := mem_stabilizerGroup_iff.mp hw
      have h : (1 : ℂ) • pauliString P.1 P.2 = Complex.I ^ k • pauliString a b := by
        rw [one_smul, ← hw']
        exact hk
      obtain ⟨h1, h2, -⟩ := smul_pauliString_inj one_ne_zero h
      exact hnot ⟨h1 ▸ ha, h2 ▸ hb⟩

end ToricCode
