import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple

/-!
# Modules of a degree outside the integers are projective

Such a module is a sum of typical modules, which are projective.

## Main results

* `Canon.UnrolledWeightModule.projective_of_weightDegree`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Canon.UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X : UnrolledWeightModule r}

/-- A module of a degree that is the class of no integer is projective. -/
theorem projective_of_weightDegree {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hX : weightDegree g X) : Projective X := by
  obtain ⟨n, a, ha, B, ⟨hB⟩, ⟨e⟩⟩ :=
    exists_decomposition_highestWeightModule (noIntegralWeight_of_weightDegree hg hX)
  have hi : ∀ i, Projective (highestWeightModule r (a i)) := fun i =>
    projective_highestWeightModule (ha i).1
  refine Projective.of_iso e.symm ⟨fun {E _} f p _ => ?_⟩
  let c : Cofan fun i => highestWeightModule r (a i) :=
    Cofan.mk E fun i => Projective.factorThru (B.ι i ≫ f) p
  refine ⟨hB.isColimit.desc c, hB.isColimit.hom_ext fun j => ?_⟩
  refine (hB.isColimit.fac_assoc c j p).trans ?_
  have := hi j.as
  exact Projective.factorThru_comp (P := highestWeightModule r (a j.as)) _ _

end Canon.UnrolledWeightModule

end
