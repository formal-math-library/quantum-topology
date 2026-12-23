import Canon.RibbonDiagram.Renormalized.Statements
import Canon.Lemmas.RibbonDiagram.ClosureTrace

/-!
# Proof that the renormalised invariant of closed coloured ribbon graphs is well defined

The proof is algebraic.  To every diagram one attaches the set of factorizations of its
Reshetikhin–Turaev evaluation through objects of the ideal obtained by cutting the diagram along
an admissible row (`RibbonDiagramB.marks`).  Any two of them are equivalent, also across an
isotopy (`RibbonDiagramB.equiv_of_isotopic`, by induction on the moves), and a trace on the ideal
is constant on equivalent factorizations by cyclicity.  The closure of a cutting presentation `T`
has a factorization on which the trace takes the value `t_V (F(T))`
(`RibbonDiagramB.exists_mem_marks_closure`).
-/

universe w v u

namespace RibbonDiagramB

open CategoryTheory MonoidalCategory

/-- The renormalised invariant `F'` of closed coloured ribbon graphs, for a trace on an ideal of
a linear ribbon category, is independent of the cutting presentation and invariant under
isotopy: the trace of the Reshetikhin–Turaev evaluation of a cutting presentation of a closed
graph is equal to every value of `F'` on an isotopic closed graph.

Route: the published proofs (Geer–Patureau-Mirand–Turaev, Geer–Kujawa–Patureau-Mirand,
Geer–Patureau-Mirand–Virelizier Theorem 5) cite the isotopy invariance of the Reshetikhin–Turaev
functor, here `RibbonDiagramB.eval_eq_of_isotopic`, and compare two cutting presentations through a
graph with two open strands, using the cyclicity and the partial trace property of the trace.
Departure: instead of moving the cut geometrically, we prove by induction on the isotopy moves that
all cuts of isotopic diagrams along rows containing a colour of the ideal give equivalent
factorizations (`RibbonDiagramB.equiv_of_isotopic`), on which the trace is constant by cyclicity
(`RibbonDiagramB.Fac.Equiv.val_eq`); the partial trace property enters once, in
`RibbonDiagramB.trace_whiskerRight_comp_twistedEvaluation`. -/
theorem isRenormalizedValue_unique_proved {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
    (I : ObjectProperty C) (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (ht : ModifiedTrace.IsRightTrace θ I t)
    {L L' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hL : IsotopicB L L') {V : C} (hV : I V)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)))
    (hT : IsotopicB (closure T) L) {x' : k} (hx' : IsRenormalizedValue θ I t L' x') :
    t ⟨V, hV⟩ (eval θ T) = x' := by
  obtain ⟨-, V', hV', T', hT', rfl⟩ := hx'
  obtain ⟨φ, hφ, e⟩ := exists_mem_marks_closure ht ⟨V, hV⟩ T
  obtain ⟨φ', hφ', e'⟩ := exists_mem_marks_closure ht ⟨V', hV'⟩ T'
  have h := equiv_of_isotopic hθ (hT.trans (hL.trans hT'.symm)) φ hφ φ' hφ'
  rw [← e, ← e']
  exact h.val_eq ht _

end RibbonDiagramB
