import Canon.Other.Proofs.TQFT.Extended.BordismComposition

/-!
# Embedded bordisms between compact zero-dimensional manifolds

Concatenation makes composition of Moore bordisms strictly associative and unital.
-/

open Set Filter Topology

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε]

namespace MooreBordism

variable {W X Y Z : BordismPoints ε}

theorem id_comp (M : MooreBordism X Y) : (MooreBordism.id X).comp M = M := by
  refine MooreBordism.ext (zero_add _) (SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_)
  rcases le_or_gt q.1 0 with h | h
  · simpa [comp, compSubmanifold, SignedSubmanifold.ofLocal, MooreBordism.id, h, h.not_gt] using
      (⟨(M.mem_iff_of_neg h).1.symm, fun v a ↦ ((M.mem_iff_of_neg h).2 v a).symm⟩ :
        (q ∈ X.toSubmanifold.cylinder.carrier ↔ q ∈ M.toSubmanifold.carrier) ∧
          ∀ v a, X.toSubmanifold.cylinder.HasSign q v a ↔ M.toSubmanifold.HasSign q v a)
  · simp [comp, compSubmanifold, SignedSubmanifold.ofLocal, MooreBordism.id, h, h.not_ge]

theorem comp_id (M : MooreBordism X Y) : M.comp (MooreBordism.id Y) = M := by
  refine MooreBordism.ext (add_zero _) (SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_)
  rcases le_or_gt q.1 M.length with h | h
  · simp [comp, compSubmanifold, SignedSubmanifold.ofLocal, h, h.not_gt]
  · obtain ⟨h1, h2⟩ := M.mem_iff_of_length_le h.le
    simp only [comp, compSubmanifold, SignedSubmanifold.ofLocal, MooreBordism.id, mem_ofPred_eq,
      h.not_ge, false_and, h, true_and, false_or, ← SignedSubmanifold.mem_translate,
      ← SignedSubmanifold.hasSign_translate, SignedSubmanifold.hasSign_translate_cylinder]
    exact ⟨h1.symm, fun v a ↦ (h2 v a).symm⟩

theorem comp_assoc (M : MooreBordism W X) (N : MooreBordism X Y) (P : MooreBordism Y Z) :
    (M.comp N).comp P = M.comp (N.comp P) := by
  refine MooreBordism.ext (add_assoc _ _ _) (SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_)
  have e1 : ∀ t, t - (M.length + N.length) = t - M.length - N.length := fun t ↦ by ring
  rcases le_or_gt q.1 M.length with h | h
  · have h' : q.1 ≤ M.length + N.length := by linarith [N.length_nonneg]
    simp [comp, compSubmanifold, SignedSubmanifold.ofLocal, h, h.not_gt, h', h'.not_gt]
  · rcases le_or_gt (q.1 - M.length) N.length with h' | h'
    · have h'' : q.1 ≤ M.length + N.length := by linarith
      simp [comp, compSubmanifold, SignedSubmanifold.ofLocal, h, h.not_ge, h'.not_gt, h'',
        h''.not_gt, add_comm N.length]
    · have h'' : M.length + N.length < q.1 := by linarith
      simp [comp, compSubmanifold, SignedSubmanifold.ofLocal, h, h.not_ge, h', h'',
        h''.not_ge, e1, add_comm N.length]

end MooreBordism

end Canon
