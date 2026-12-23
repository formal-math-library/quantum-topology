import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern

/-!
# Crossings of the handles of a gluing pattern

In the algebra `a_P` of a gluing pattern `P` (Ben-Zvi, Brochier and Jordan, *Integrating quantum
groups over surfaces*, Section 5) each handle contributes a copy of the coend algebra
`F = ∫^V V* ⊗ V` of a braided category, and two copies are exchanged by a crossing morphism of
`F ⊗ F`.  The linked and the nested crossing are given on `(W* ⊗ W) ⊗ (V* ⊗ V)` by braids of the
four strands.

## Main definitions

* `Published2.PatternCrossing.linkedBraid W V`, `Published2.PatternCrossing.nestedBraid W V`: the
  two braids.
* `Published2.PatternCrossing.crossing P A h`: the crossing of two handles that the pattern
  prescribes.
-/

open CategoryTheory MonoidalCategory

namespace Published2.PatternCrossing

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The **linked braid** `(W* ⊗ W) ⊗ (V* ⊗ V) ≅ (V* ⊗ V) ⊗ (W* ⊗ W)`, the diagram of the linked
crossing `L` for the colours `W` and `V`: first `W` crosses `V*`, then `W*` crosses `V*` and `W`
crosses `V`, all by the braiding `σ`, and at last `W*` crosses `V` by the inverse braiding.  In a
formula it is `(id ⊗ σ ⊗ id)⁻¹ ∘ (σ ⊗ σ) ∘ (id ⊗ σ ⊗ id)`.

See more: bzbj-integrating-quantum-groups p.36; bzbj-integrating-quantum-groups p.39
Convention: the picture of the source is read through its formula `J₁₂⁻¹ J₂₁`; the first pair belongs to the second handle, whose element moves past one of the first. -/
def linkedBraid (W V : C) [HasRightDual W] [HasRightDual V] :
    (Wᘁ ⊗ W) ⊗ (Vᘁ ⊗ V) ≅ (Vᘁ ⊗ V) ⊗ (Wᘁ ⊗ W) :=
  BraidedCategory.linkedBraid (Wᘁ) W (Vᘁ) V

/-- The **nested braid** `(W* ⊗ W) ⊗ (V* ⊗ V) ≅ (V* ⊗ V) ⊗ (W* ⊗ W)`, the diagram of the nested
crossing `N` for the colours `W` and `V`: the pair `W* ⊗ W` of the inner handle crosses the first
end `V*` of the outer handle by the braiding and then its second end `V` by the inverse braiding.

See more: bzbj-integrating-quantum-groups p.36; bzbj-integrating-quantum-groups p.37; bzbj-integrating-quantum-groups p.39
Convention: the picture of the source is read as the cross relation `J₁₂⁻¹ J₂₁` of two nested handles; the first pair belongs to the second handle, which is the inner one. -/
def nestedBraid (W V : C) [HasRightDual W] [HasRightDual V] :
    (Wᘁ ⊗ W) ⊗ (Vᘁ ⊗ V) ≅ (Vᘁ ⊗ V) ⊗ (Wᘁ ⊗ W) :=
  BraidedCategory.nestedBraid (Wᘁ) W (Vᘁ) V

/-- The **crossing of two handles** `H_i`, `H_j`, `i < j`, of the gluing pattern `P`: the morphism
`C : F ⊗ F ⟶ F ⊗ F` of the coend algebra `F` by which an element of the `j`-th copy of `F` moves
past one of the `i`-th copy in the algebra `a_P`.  It is `L`, `N` or `U`, the linked crossing, the
nested crossing or the braiding, if the handles are positively linked, nested or unlinked, and
`L⁻¹`, `N⁻¹` or `U⁻¹` if they are negatively linked, nested or unlinked.

See more: bzbj-integrating-quantum-groups p.36; bzbj-integrating-quantum-groups p.37
Convention: stated where tensoring with each object is a left adjoint, as in the setting of the source, so that the diagrams define morphisms of `F ⊗ F`. -/
noncomputable def crossing {n : ℕ} (P : GluingPattern n) (A : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] {i j : Fin n} (_ : i < j) : A.X ⊗ A.X ⟶ A.X ⊗ A.X :=
  P.crossing A.linkedCrossing A.nestedCrossing i j

end Published2.PatternCrossing
