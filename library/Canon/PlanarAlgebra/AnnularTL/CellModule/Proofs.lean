/-
Proof that irreducible unshaded annular Temperley–Lieb representations are quotients of cell
modules.
-/
import Canon.PlanarAlgebra.AnnularTL.CellModule.Statements
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Unshaded

/-!
# Irreducible representations are quotients of cell modules

The map from the cell module sends the class of a diagram to the image of a lowest weight
eigenvector. Diagrams below full through count kill the vector and closed curves act on it by
`z + z⁻¹`, so the map commutes with every diagram, and its image spans by irreducibility.
-/

universe u

namespace AnnularTL

namespace CellModule

variable {δ : ℝ} (V : UnshadedRep.{u} δ) {k : ℕ} {z : ℂˣ}

/-- The image of a vector under combinations of the diagrams that span a cell module. -/
noncomputable def evalFree (ξ : V.space k) (m : ℕ) :
    (CellDiagram (2 * k) (2 * m) →₀ ℂ) →ₗ[ℂ] V.space m :=
  Finsupp.linearCombination ℂ fun D => V.mapDiagram D.diagram ξ

/-- If the rotation by one point multiplies the vector by `z`, evaluation respects the relations of
the cell module. -/
theorem cellRelations_le_ker_evalFree {ξ : V.space k}
    (hρ : 0 < k → V.mapDiagram (Diagram.rotation (2 * k) 1) ξ = (z : ℂ) • ξ) (m : ℕ) :
    cellRelations (2 * k) z (2 * m) ≤ (evalFree V ξ m).ker := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ht, D, D', hD, rfl⟩
  have h := V.mapDiagram_comp D.diagram (Diagram.rotation (2 * k) 1) ξ
  rw [hρ (by omega), map_smul, (Diagram.comp_rotation D.diagram 1).2, pow_zero, one_smul,
    ← hD] at h
  simp only [SetLike.mem_coe, LinearMap.mem_ker, evalFree, map_sub, map_smul,
    Finsupp.linearCombination_single, one_smul, ← h, sub_self]

/-- The map from the cell module to a space of a representation given by a vector. -/
noncomputable def eval (ξ : V.space k)
    (hρ : 0 < k → V.mapDiagram (Diagram.rotation (2 * k) 1) ξ = (z : ℂ) • ξ) (m : ℕ) :
    CellModule (2 * k) z (2 * m) →ₗ[ℂ] V.space m :=
  (cellRelations (2 * k) z (2 * m)).liftQ (evalFree V ξ m)
    (cellRelations_le_ker_evalFree V hρ m)

/-- The map sends the class of a diagram to the image of the vector. -/
theorem eval_classOf (ξ : V.space k)
    (hρ : 0 < k → V.mapDiagram (Diagram.rotation (2 * k) 1) ξ = (z : ℂ) • ξ) {m : ℕ}
    (D : CellDiagram (2 * k) (2 * m)) :
    eval V ξ hρ m (classOf z D) = V.mapDiagram D.diagram ξ :=
  (Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _)

/-- On a lowest weight vector the map sends the value of any diagram to the image of the vector. -/
theorem eval_value (ξ : V.space k)
    (hρ : 0 < k → V.mapDiagram (Diagram.rotation (2 * k) 1) ξ = (z : ℂ) • ξ)
    (hlow : ∀ j < k, Subsingleton (V.space j))
    (hloop : k = 0 → ∀ (m : ℕ) (D : Diagram (2 * k) (2 * m)),
      V.mapDiagram D ξ = ((z : ℂ) + (z⁻¹ : ℂˣ)) ^ D.loops • V.mapDiagram D.deleteLoops ξ)
    {m : ℕ} (D : Diagram (2 * k) (2 * m)) :
    eval V ξ hρ m (value z D) = V.mapDiagram D ξ := by
  by_cases h : D.throughCount = 2 * k
  · rw [value, dif_pos h, map_smul, eval_classOf]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact (hloop hk m D).symm
    · have h0 : D.loops = 0 :=
        D.loops_eq_zero (0, ⟨0, by omega⟩) ((D.throughCount_eq_iff.1 h) _)
      rw [h0, pow_zero, one_smul]
      exact congrArg (fun E => V.mapDiagram E ξ) (Diagram.ext rfl h0.symm)
  · rw [value, dif_neg h, map_zero, V.mapDiagram_eq_zero_of_throughCount_ne hlow D h]
    rfl

end CellModule

/-- **Irreducible annular Temperley–Lieb representations are quotients of Graham–Lehrer cell
modules.**

Route: the eigenvector is taken in the lowest space, whose dimension is not needed
(`HilbertRep.exists_rotation_eigenvector`, `HilbertRep.exists_concentric_eigenvector`); vanishing
below full through count is `HilbertRep.mapDiagram_eq_zero_of_throughCount_ne`, from the cap
factorisation `Diagram.exists_cap_factorisation`; surjectivity is irreducibility
(`HilbertRep.span_mapDiagram_through_eq_top`, `HilbertRep.span_mapDiagram_loopFree_eq_top`).
The hypothesis on `δ` is not used. -/
theorem exists_cellModule_surjection_proved (δ : ℝ)
    (_hδ : 2 < δ ∨ ∃ r : ℕ, 3 ≤ r ∧ δ = 2 * Real.cos (Real.pi / r))
    (V : UnshadedRep.{u} δ)
    (hfin : V.IsFiniteDimensional) (hirr : V.IsIrreducible)
    (k : ℕ) (hk : V.HasLowestWeight k) :
    ∃ (z : ℂˣ) (ξ : V.space k), ξ ≠ 0 ∧ ∀ m, k ≤ m →
      ∃ f : CellModule (2 * k) z (2 * m) →ₗ[ℂ] V.space m,
        (∀ D : CellDiagram (2 * k) (2 * m),
          f (CellModule.classOf z D) = V.map ⟨D.diagram, trivial⟩ ξ) ∧
        Function.Surjective f ∧
        ∀ (a : AffineTL δ (2 * m)) (w : CellModule (2 * k) z (2 * m)),
          f (CellModule.rep δ (2 * k) z (2 * m) a w) = V.affineRep m a (f w) := by
  obtain ⟨⟨x, hx, hnt⟩, hsub⟩ := hk
  obtain rfl : k = x := by simp only [unshadedSize] at hx; omega
  have hlow : ∀ j < k, Subsingleton (V.space j) := fun j hj =>
    hsub j (by simp only [unshadedSize]; omega)
  obtain ⟨z, ξ, hξ, hρ, hloop, hspan⟩ : ∃ (z : ℂˣ) (ξ : V.space k), ξ ≠ 0 ∧
      (0 < k → V.mapDiagram (Diagram.rotation (2 * k) 1) ξ = (z : ℂ) • ξ) ∧
      (k = 0 → ∀ (m : ℕ) (D : Diagram (2 * k) (2 * m)),
        V.mapDiagram D ξ = ((z : ℂ) + (z⁻¹ : ℂˣ)) ^ D.loops • V.mapDiagram D.deleteLoops ξ) ∧
      ∀ m, Submodule.span ℂ (Set.range fun D : CellDiagram (2 * k) (2 * m) =>
        V.mapDiagram D.diagram ξ) = ⊤ := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · obtain ⟨z, ξ, hz, hξ, he⟩ := V.exists_concentric_eigenvector hfin hnt
      have he' : V.mapDiagram (a := 0) (b := 0) (Diagram.concentric 1) ξ =
          (((Units.mk0 z hz : ℂˣ) : ℂ) + ((Units.mk0 z hz)⁻¹ : ℂˣ)) • ξ := by simpa using he
      refine ⟨Units.mk0 z hz, ξ, hξ, fun h => absurd h (lt_irrefl 0),
        fun _ m D => V.mapDiagram_deleteLoops he' D, fun m => ?_⟩
      rw [eq_top_iff, ← V.span_mapDiagram_loopFree_eq_top hfin hirr hξ he' m, Submodule.span_le]
      rintro _ ⟨⟨D, hD⟩, rfl⟩
      refine Submodule.subset_span ⟨⟨D, ?_, hD⟩, rfl⟩
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i => i.elim0)
    · obtain ⟨z, ξ, hz, hξ, he⟩ := V.exists_rotation_eigenvector hfin k hnt
      refine ⟨Units.mk0 z hz, ξ, hξ, fun _ => he, fun h => absurd h hpos.ne', fun m => ?_⟩
      rw [eq_top_iff, ← V.span_mapDiagram_through_eq_top hfin hirr hlow hξ m, Submodule.span_le]
      rintro _ ⟨⟨D, hD⟩, rfl⟩
      exact Submodule.subset_span
        ⟨⟨D, hD, D.loops_eq_zero (0, ⟨0, by omega⟩) ((D.throughCount_eq_iff.1 hD) _)⟩, rfl⟩
  refine ⟨z, ξ, hξ, fun m _ => ⟨CellModule.eval V ξ hρ m, CellModule.eval_classOf V ξ hρ, ?_, ?_⟩⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan m, Submodule.span_le]
    rintro _ ⟨D, rfl⟩
    exact ⟨CellModule.classOf z D, CellModule.eval_classOf V ξ hρ D⟩
  · intro a w
    show CellModule.eval V ξ hρ m (CellModule.repMap δ (2 * k) z (2 * m) a w) =
      V.affineMap m a (CellModule.eval V ξ hρ m w)
    induction a using AffineTL.induction with
    | h0 => simp
    | hadd a a' h h' => simp [h, h']
    | hbasis r a =>
      simp only [map_smul, LinearMap.smul_apply]
      refine congrArg (r • ·) ?_
      rw [CellModule.repMap_basisDiagram, HilbertRep.affineMap_basisDiagram]
      have h : (CellModule.eval V ξ hρ m).comp (CellModule.act (δ : ℂ) z a) =
          (V.mapDiagram (a := m) (b := m) a).toLinearMap.comp (CellModule.eval V ξ hρ m) :=
        CellModule.hom_ext fun D => by
          rw [LinearMap.comp_apply, CellModule.act_classOf, map_smul,
            CellModule.eval_value V ξ hρ hlow hloop, LinearMap.comp_apply,
            CellModule.eval_classOf]
          exact (V.mapDiagram_comp a D.diagram ξ).symm
      exact LinearMap.congr_fun h w

end AnnularTL
