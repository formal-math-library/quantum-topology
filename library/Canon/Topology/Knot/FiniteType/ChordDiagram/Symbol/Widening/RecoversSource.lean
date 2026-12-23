import Canon.Topology.Knot.FiniteType.ChordDiagram.Symbol.Sanity


noncomputable section
open Set Real TangleSkeleton LinearChordDiagram ChordDiagram
open scoped ContDiff
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
namespace ChordDiagramSymbolSanity

def adjacentChords (C : ChordDiagram) : ℕ :=
  Quot.lift adjacentCount (fun D E h => (adjacentCount_eq D E h.1 h.2.1 h.2.2).symm)
    (FramedChordDiagram.ofChordDiagram C)

theorem horizontalFourTerm_fourTerm (R : Type*) [CommRing R] (o : Fin 3 → Bool) :
    ∃ (w : Fin 4 → List (Sym2 (Fin 3))) (D : Fin 4 → LinearChordDiagram),
      IsFourTerm (D 0) (D 1) (D 2) (D 3) ∧
      (∀ t, (D t).pair = closePair o [.inl 0, .inr 0, .inl 1, .inr 0, .inl 2] (w t)) ∧
      horizontalFourTerm R o = (-(-1) ^ ((o 0).toNat + (o 1).toNat + (o 2).toNat) : R) •
        ((List.map (FreeAlgebra.ι R) (w 0)).prod - (List.map (FreeAlgebra.ι R) (w 1)).prod +
          (List.map (FreeAlgebra.ι R) (w 2)).prod - (List.map (FreeAlgebra.ι R) (w 3)).prod) ∧
      ∃ hD : ∀ t, (D t).degree = 3,
        (∀ f : {C : ChordDiagram // C.degree = 3} → R,
          (∃ F : FreeAlgebra R (Sym2 (Fin 3)) →ₗ[R] R,
            ∀ t, F (List.map (FreeAlgebra.ι R) (w t)).prod = f ⟨.mk (D t), hD t⟩) ∧
          ∀ F : FreeAlgebra R (Sym2 (Fin 3)) →ₗ[R] R,
            (∀ t, F (List.map (FreeAlgebra.ι R) (w t)).prod = f ⟨.mk (D t), hD t⟩) →
              (F (horizontalFourTerm R o) = 0 ↔ f ⟨.mk (D 0), hD 0⟩ - f ⟨.mk (D 1), hD 1⟩ +
                f ⟨.mk (D 2), hD 2⟩ - f ⟨.mk (D 3), hD 3⟩ = 0)) ∧
        (Nontrivial R → ∀ F : FreeAlgebra R (Sym2 (Fin 3)) →ₗ[R] R,
          (∀ t, F (List.map (FreeAlgebra.ι R) (w t)).prod = (adjacentChords (.mk (D t)) : R)) →
            F (horizontalFourTerm R o) ≠ 0) := by
  obtain ⟨w, D, h4, hpair, heq, hD, hadj⟩ : ∃ (w : Fin 4 → List (Sym2 (Fin 3)))
      (D : Fin 4 → LinearChordDiagram), IsFourTerm (D 0) (D 1) (D 2) (D 3) ∧
      (∀ t, (D t).pair = closePair o [.inl 0, .inr 0, .inl 1, .inr 0, .inl 2] (w t)) ∧
      horizontalFourTerm R o = (-(-1) ^ ((o 0).toNat + (o 1).toNat + (o 2).toNat) : R) •
        ((List.map (FreeAlgebra.ι R) (w 0)).prod - (List.map (FreeAlgebra.ι R) (w 1)).prod +
          (List.map (FreeAlgebra.ι R) (w 2)).prod - (List.map (FreeAlgebra.ι R) (w 3)).prod) ∧
      (∀ t, (D t).degree = 3) ∧
      adjacentChords (.mk (D 0)) = 0 ∧ adjacentChords (.mk (D 1)) = 0 ∧
        adjacentChords (.mk (D 2)) = 0 ∧ adjacentChords (.mk (D 3)) = 1 := by
    obtain ⟨x, y, z, rfl⟩ : ∃ x y z, o = ![x, y, z] :=
      ⟨o 0, o 1, o 2, by ext i; fin_cases i <;> rfl⟩
    refine ⟨![if y then [s(0, 1), s(1, 2)] else [s(1, 2), s(0, 1)],
      if y then [s(1, 2), s(0, 1)] else [s(0, 1), s(1, 2)],
      if z then [s(0, 2), s(1, 2)] else [s(1, 2), s(0, 2)],
      if z then [s(1, 2), s(0, 2)] else [s(0, 2), s(1, 2)]],
      ![diagramOf 3 ![2, 4, 0, 5, 1, 3] (by decide) (by decide),
        diagramOf 3 ![3, 4, 5, 0, 1, 2] (by decide) (by decide),
        diagramOf 3 ![4, 3, 5, 1, 0, 2] (by decide) (by decide),
        diagramOf 3 ![5, 3, 4, 1, 2, 0] (by decide) (by decide)],
      isFourTerm_chord, fun t => ?_, ?_, fun t => by fin_cases t <;> rfl,
      by decide, by decide, by decide, by decide⟩
    · fin_cases t <;> funext p <;> cases x <;> cases y <;> cases z <;>
        (by_cases hp : p < 6
         · interval_cases p <;> decide
         · rw [closePair_of_le _ _ _ (le_trans (by decide) (not_lt.1 hp))]
           simp [diagramOf]; omega)
    · cases x <;> cases y <;> cases z <;> simp [horizontalFourTerm, List.countP_cons] <;> module
  have hiff : ∀ (f : {C : ChordDiagram // C.degree = 3} → R)
      (F : FreeAlgebra R (Sym2 (Fin 3)) →ₗ[R] R),
      (∀ t, F (List.map (FreeAlgebra.ι R) (w t)).prod = f ⟨.mk (D t), hD t⟩) →
        (F (horizontalFourTerm R o) = 0 ↔ f ⟨.mk (D 0), hD 0⟩ - f ⟨.mk (D 1), hD 1⟩ +
          f ⟨.mk (D 2), hD 2⟩ - f ⟨.mk (D 3), hD 3⟩ = 0) := by
    intro f F hF
    rw [heq, map_smul, map_sub, map_add, map_sub, hF 0, hF 1, hF 2, hF 3, smul_eq_mul]
    exact ((isUnit_neg_one.pow _).neg).mul_right_eq_zero
  have hbad : Nontrivial R → ¬ ((adjacentChords (.mk (D 0)) : R) - adjacentChords (.mk (D 1)) +
      adjacentChords (.mk (D 2)) - adjacentChords (.mk (D 3)) = 0) := by
    intro _
    rw [hadj.1, hadj.2.1, hadj.2.2.1, hadj.2.2.2]
    simp
  refine ⟨w, D, h4, hpair, heq, hD, fun f => ⟨?_, fun F hF => hiff f F hF⟩, fun hR F hF h0 =>
    hbad hR ((hiff (fun C => (adjacentChords C.1 : R)) F hF).1 h0)⟩
  · have hw : ∀ t t', w t = w t' → D t = D t' := by
      intro t t' h
      ext i
      · rw [hD t, hD t']
      · rw [hpair t, hpair t', h]
    have hμ : ∀ l : List (Sym2 (Fin 3)),
        FreeAlgebra.equivMonoidAlgebraFreeMonoid (List.map (FreeAlgebra.ι R) l).prod =
          MonoidAlgebra.single (FreeMonoid.ofList l) (1 : R) := by
      intro l
      induction l with
      | nil => simp [MonoidAlgebra.one_def]
      | cons x l ih =>
        rw [List.map_cons, List.prod_cons, map_mul, ih]
        simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.single_mul_single]
    let g : FreeMonoid (Sym2 (Fin 3)) → R := fun m =>
      if h : ∃ t, w t = FreeMonoid.toList m then f ⟨.mk (D h.choose), hD _⟩ else 0
    refine ⟨(Finsupp.linearCombination R g) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap ∘ₗ
        FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap, fun t => ?_⟩
    have ht : ∃ t', w t' = FreeMonoid.toList (FreeMonoid.ofList (w t)) := ⟨t, rfl⟩
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hμ,
      LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
      Finsupp.linearCombination_single, one_smul, g, dif_pos ht]
    congr 2
    exact congrArg _ (hw _ _ ht.choose_spec)

end ChordDiagramSymbolSanity
end
