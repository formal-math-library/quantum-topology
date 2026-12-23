import Canon.PrTensor.Presentation.Proofs.Model.Spine.GlueMorphisms
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.HomGlue

/-!
# Gluing morphisms of planes along a spine

Morphisms between planes on `[a + 1]` are glued from those between their fronts on `[a]` and
between their last edges.

## Main results

* `PlaneHom.exists_simplex_glue_planeHom`: the glued morphism.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P P' P'' Q : Type} [Preorder P] [Preorder P'] [Preorder P'']
  [Preorder Q]

namespace PlaneHom

variable {a : ℕ} {A B : Plane k (Fin (a + 2)) Q} (hA : ∀ p q g, (A.row p q g).IsMoritaDiagram)

include hA

/-- Morphisms of the fronts and of the last edges which are equal at vertex `a` are restrictions
of one morphism. -/
theorem exists_simplex_glue_planeHom (hB : ∀ p, (B.row p p le_rfl).IsMoritaDiagram)
    (s : PlaneHom (A.restrict (frontPoints a) OrderHom.id)
      (B.restrict (frontPoints a) OrderHom.id))
    (t : PlaneHom (A.restrict (backPoints a) OrderHom.id) (B.restrict (backPoints a) OrderHom.id))
    (h : HEq (s.restrict (lastVertexPoint a) OrderHom.id)
      (t.restrict firstVertexPoint OrderHom.id)) :
    ∃ F : PlaneHom A B, F.restrict (frontPoints a) OrderHom.id = s ∧
      F.restrict (backPoints a) OrderHom.id = t := by
  have es : (ofSpinePoints a).comp (Tail.oldPoints (Fin a)) =
    (frontPoints a).comp (ofTopLast a) := rfl
  have et := ofSpinePoints_lastPoints a
  obtain ⟨hPs, hHs⟩ := restrict_twice (k := k) (Q := Q) es
  obtain ⟨hPt, hHt⟩ := restrict_twice (k := k) (Q := Q) et
  have hs₀ : HEq (cast (congrArg₂ PlaneHom (hPs A).symm (hPs B).symm)
      (s.restrict (ofTopLast a) OrderHom.id)) (s.restrict (ofTopLast a) OrderHom.id) := cast_heq _ _
  have ht₀ : HEq (cast (congrArg₂ PlaneHom (hPt A).symm (hPt B).symm)
      (t.restrict ofEdgePoints OrderHom.id)) (t.restrict ofEdgePoints OrderHom.id) := cast_heq _ _
  obtain ⟨hPv, -⟩ := restrict_twice (k := k) (Q := Q) (frontPoints_lastVertexPoint a)
  obtain ⟨F₀, h₁, h₂⟩ := exists_glue_planeHom (A := A.restrict (ofSpinePoints a) OrderHom.id)
    (B := B.restrict (ofSpinePoints a) OrderHom.id) (fun p q g ↦ (hA p q g).restrict _ _)
    (fun p ↦ (hB p).restrict _ _) _ _
    (eq_of_heq ((heq_restrict_of_eq (hPs A) (hPs B) hs₀
      (OrderHom.const PUnit.{1} (⊤ : WithTop (Fin a))) OrderHom.id).trans
        ((((restrict_twice (f₁ := ofTopLast a)
            (g₁ := OrderHom.const PUnit.{1} (⊤ : WithTop (Fin a))) (f₂ := lastVertexPoint a)
            (g₂ := OrderHom.const PUnit.{1} (0 : Fin 1)) rfl).2 s).trans
          (heq_restrict_of_eq (hPv A) (hPv B) h
            (OrderHom.const PUnit.{1} (0 : Fin 1)) OrderHom.id)).trans
          (((restrict_twice (f₁ := firstVertexPoint)
            (g₁ := OrderHom.const PUnit.{1} (0 : Fin 1)) (f₂ := ofEdgePoints)
            (g₂ := OrderHom.const PUnit.{1} CollageHom.firstLast) rfl).2 t).trans
            (heq_restrict_of_eq (hPt A) (hPt B) ht₀
              (OrderHom.const PUnit.{1} CollageHom.firstLast) OrderHom.id).symm))))
  obtain ⟨F, hF⟩ := (bijective_restrict (A := A) (B := B) (f := ofSpinePoints a)
    (f' := spinePoints a) (e := OrderHom.id) (e' := OrderHom.id) (ofSpinePoints_spinePoints a)
    (spinePoints_ofSpinePoints a) rfl rfl).2 F₀
  subst hF
  exact ⟨F, (bijective_restrict (f := ofTopLast a) (f' := topLast a) (e := OrderHom.id)
    (e' := OrderHom.id) (ofTopLast_comp_topLast a) (topLast_ofTopLast a) rfl rfl).1
      (eq_of_heq ((hHs F).symm.trans ((heq_of_eq h₁).trans hs₀))),
    (bijective_restrict (f := ofEdgePoints) (f' := edgePoints) (e := OrderHom.id)
      (e' := OrderHom.id) ofEdgePoints_comp_edgePoints edgePoints_ofEdgePoints rfl rfl).1
      (eq_of_heq ((hHt F).symm.trans ((heq_of_eq h₂).trans ht₀)))⟩

end PlaneHom

end BraidedDualizability.BrTensModel

end
