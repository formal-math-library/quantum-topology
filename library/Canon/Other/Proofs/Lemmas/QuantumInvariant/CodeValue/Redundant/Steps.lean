import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.Innermost
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.Swap

/-!
# Neutral steps keep the value

An isotopy of a maximal cut system keeps its value against another family. When one curve
is replaced by a disjoint one, both systems with the extra curve are one family, whose value
is the factor times that of either system.

## Main results

* `CodeValue.IsCurveValue.of_isNeutralStep_lower`: a step of the lower system;
* `CodeValue.IsCurveValue.of_isNeutralStep_upper`: a step of the upper system.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.CodeValue

universe u

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  {o : ManifoldOrientation (𝓡 2) F} {g m : ℕ}
  {k : Type u} [Field k] {E : CodeValue k}

/-- A system with one disjoint curve more has the factor times the value of the
system. -/
theorem IsCurveValue.snoc_system_lower (x : CutVertex g F)
    {b : Fin m → SimpleClosedCurve (𝓡 2) F} {c : SimpleClosedCurve (𝓡 2) F} {z : k}
    (hc : ∀ i, Disjoint (x.curve i).range c.range)
    (hb : Pairwise (Disjoint on fun i => (b i).range))
    (hab : ∀ i j, (x.curve j).IsTransverse (b i)) (hcb : ∀ i, c.IsTransverse (b i))
    (hB : ContainsCutSystem b) (h : IsCurveValue E o x.curve b z) :
    IsCurveValue E o (Fin.snoc x.curve c) b (E.lowerFactor * z) := by
  obtain ⟨p, hp⟩ : ((⋃ i, (x.curve i).range)ᶜ \ c.range).Nonempty :=
    nonempty_iff_ne_empty.2 fun he => x.maximal c hc (he ▸ isPreconnected_empty)
  refine h.snoc_lower x (e := id) (fun _ => rfl) (fun _ _ hne => x.isCutSystem.1 hne) hc hp
    (fun j => disjoint_left.2 fun q hq hqx => ?_) hb hab hcb hB
  exact (connectedComponentIn_subset _ _ hq).1 (mem_iUnion.2 ⟨j, hqx⟩)

/-- Neighbouring cut systems have one value against a family transverse to both. -/
theorem IsCurveValue.of_isNeutralStep_lower {x y : CutVertex g F}
    {b : Fin m → SimpleClosedCurve (𝓡 2) F} {z : k} (h : x.IsNeutralStep y)
    (hb : Pairwise (Disjoint on fun i => (b i).range))
    (hxb : ∀ i j, (x.curve j).IsTransverse (b i)) (hyb : ∀ i j, (y.curve j).IsTransverse (b i))
    (hB : ContainsCutSystem b) (hz : IsCurveValue E o x.curve b z) :
    IsCurveValue E o y.curve b z := by
  rcases h with ⟨f, σ, hf, himg⟩ | ⟨i, σ, hd, hkeep⟩
  · have h' : IsCurveValue E o (y.curve ∘ σ) b z :=
      hz.of_isotopy_lower hf (fun _ _ hne => x.isCutSystem.1 hne) hb x.containsCutSystem hB hxb
        (fun l j => hyb l (σ j)) fun j => (himg j).symm
    simpa [Function.comp_assoc] using h'.comp_equiv σ.symm (Equiv.refl _)
  · have hcx : ∀ j, Disjoint (x.curve j).range (y.curve (σ i)).range := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · exact hd
      · exact hkeep j hj ▸ y.isCutSystem.1 (σ.injective.ne hj)
    have hcy : ∀ j, Disjoint (y.curve j).range (x.curve i).range := fun j => by
      obtain ⟨j, rfl⟩ := σ.surjective j
      rcases eq_or_ne j i with rfl | hj
      · exact hd.symm
      · exact hkeep j hj ▸ x.isCutSystem.1 hj
    obtain ⟨w, hw⟩ := exists_isCurveValue (E := E) o
      (fun _ _ hne => y.isCutSystem.1 hne) hb hyb
    have hA := hz.snoc_system_lower x hcx hb hxb (fun l => hyb l (σ i)) hB
    have hB := hw.snoc_system_lower y hcy hb hyb (fun l => hxb l i) hB
    let τ : Fin (g + 1) ≃ Fin (g + 1) :=
      (Equiv.swap i.castSucc (Fin.last g)).trans
        (finSuccEquivLast.trans (σ.optionCongr.trans finSuccEquivLast.symm))
    have htr : ∀ l j, ((Fin.snoc y.curve (x.curve i) : Fin (g + 1) → _) j).IsTransverse (b l) :=
      fun l j => Fin.lastCases (by simpa using hxb l i) (fun j => by simpa using hyb l j) j
    have hτ : ∀ j, ((Fin.snoc x.curve (y.curve (σ i)) : Fin (g + 1) → _) j).range =
        ((Fin.snoc y.curve (x.curve i) : Fin (g + 1) → _) (τ j)).range := fun j => by
      induction j using Fin.lastCases with
      | last => simp [τ, Equiv.swap_apply_right]
      | cast j =>
        rcases eq_or_ne j i with rfl | hj
        · simp [τ, Equiv.swap_apply_left]
        · simpa [τ, Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective g).ne hj)
            (Fin.castSucc_lt_last j).ne] using hkeep j hj
    have hB' := (hB.comp_equiv τ (Equiv.refl _)).congr_range
      (fun l j => htr l (τ j)) hτ fun _ => rfl
    have he : z = w := mul_left_cancel₀ E.lowerFactor_ne_zero (hA.unique hB')
    exact he ▸ hw

/-- Neighbouring upper cut systems have one value against a family transverse to both. -/
theorem IsCurveValue.of_isNeutralStep_upper {x y : CutVertex g F}
    {a : Fin m → SimpleClosedCurve (𝓡 2) F} {z : k} (h : x.IsNeutralStep y)
    (ha : Pairwise (Disjoint on fun j => (a j).range))
    (hax : ∀ i j, (a j).IsTransverse (x.curve i)) (hay : ∀ i j, (a j).IsTransverse (y.curve i))
    (hA : ContainsCutSystem a) (hz : IsCurveValue E o a x.curve z) :
    IsCurveValue E o a y.curve z :=
  isCurveValue_swap_iff.1 (hz.swap.of_isNeutralStep_lower h ha
    (fun i j => (hax j i).symm) (fun i j => (hay j i).symm) hA)

end Canon.CodeValue

end
