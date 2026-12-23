/-
The canonical class of systems of orientations on a diagram of the product of the sphere and the
circle.
-/
import Canon.HeegaardFloer.PlusHomology.Sanity
import Canon.Models.StatementNotions.SignedStepMap.SphereCircle

/-!
# The canonical systems of `S² × S¹`

On the diagram of genus one with two crossings a system of orientations is canonical when it gives
the discs of the two bigons opposite signs.  Then the hat group over the integers is `ℤ²`, and for
the other systems it is `ℤ/2`.

## Main result

* `StatementNotions.SphereCircle.isCanonicalOrientation_iff`
-/

open scoped Manifold ContDiff
open Set hiding inclusion
open HeegaardFloer FloerAnalysis FurtherTheory.OrientationSystems
open FurtherTheory.OrientationSystems.SphereCircle
open FloerTheory.SphereCircleVertex (based torusBasepoint_notMem)
open FurtherNotions.PlusHomology (classCount exists_sign)

noncomputable section

namespace StatementNotions.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- **The group by the system**: if the diagram has generators of the structure, the group is `ℤ²` for
the canonical systems of orientations and `ℤ/2` for the others. -/
theorem nonempty_equiv {s : based.SpinClass} (hx : ((diagram base).spinGenerators s).Nonempty)
    (o : (vertex s).diagram.Orientations) :
    (vertex s).diagram.IsCanonicalOrientation o s ∧
        Nonempty (integralGroup (vertex s) o ≃+ ℤ × ℤ) ∨
      ¬ (vertex s).diagram.IsCanonicalOrientation o s ∧
        Nonempty (integralGroup (vertex s) o ≃+ ZMod 2) := by
  obtain ⟨x, hx⟩ := hx
  have hs : (diagram base).spinGenerators s = univ := eq_univ_of_forall fun y =>
    SpinClass.mem_spinGenerators_of_whitneyClass (diagram base)
      SphereCircleModel.isLocalFrameOn_frame hx ((nonempty_generator_and_diskClass base).2 x y).some
  obtain ⟨r, ⟨ε, rfl, hε, -⟩, h⟩ := exists_sign base o
  have hc : (vertex s).diagram.IsCanonicalOrientation o s ↔ ε true ≠ ε false :=
    (PlusHomologySanity.isCanonicalOrientation_iff base h hs).trans <| by
      rcases Int.units_eq_one_or (ε true) with h | h <;>
        rcases Int.units_eq_one_or (ε false) with h' | h' <;> simp [h, h']
  choose O hO hO' using exists_orbit base
  have hat := nonempty_hat_equiv base torusBasepoint_notMem.1 torusBasepoint_notMem.2 o hO
    (ε := ε) fun b => ((congrArg (fun S => ∑ᶠ O ∈ S, CoherentOrientation.diskSign o
      (complexPath base) (theta base b) O) (hO b)).trans finsum_mem_singleton).symm.trans (hε b)
  have key : ∀ (G : Set (diagram base).Generator) (_ : G = univ) (A : Type) [AddCommGroup A],
      Nonempty (hatGroup base o ≃+ A) →
        Nonempty ((diagram base).integralHomology o (complexPath base) .hat G ≃+ A) := by
    rintro _ rfl A _ h
    exact h
  rw [hc]
  by_cases he : ε true = ε false
  exacts [.inr ⟨not_not.2 he, key _ hs _ (hat.2 he)⟩, .inl ⟨he, key _ hs _ (hat.1 he)⟩]

/-- **The canonical systems** are those with the group `ℤ²`. -/
theorem isCanonicalOrientation_iff {s : based.SpinClass} (o : (vertex s).diagram.Orientations) :
    (vertex s).diagram.IsCanonicalOrientation o s ↔
      Nonempty (integralGroup (vertex s) o ≃+ ℤ × ℤ) := by
  by_cases hx : ((diagram base).spinGenerators s).Nonempty
  · rcases nonempty_equiv hx o with h | ⟨h, ⟨e⟩⟩
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h fun ⟨e'⟩ => not_finite_iff_infinite.2
        (inferInstanceAs (Infinite (ℤ × ℤ))) (Finite.of_equiv (ZMod 2) (e.symm.trans e').toEquiv)
  · refine iff_of_false (fun h => hx h.2.1) fun ⟨e⟩ => ?_
    have h := (AnalyticDiagram.subsingleton_integralHomology (D := diagram base) o
      (complexPath base) .hat hx).elim (e.symm (0, 0)) (e.symm (1, 0))
    exact zero_ne_one (congrArg Prod.fst (e.symm.injective h))

/-- For the other systems the group has at most one element that is not zero. -/
theorem eq_of_not_isCanonicalOrientation {s : based.SpinClass}
    {o : (vertex s).diagram.Orientations} (h : ¬ (vertex s).diagram.IsCanonicalOrientation o s)
    {a b : integralGroup (vertex s) o} (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  by_cases hx : ((diagram base).spinGenerators s).Nonempty
  · obtain ⟨e⟩ := ((nonempty_equiv hx o).resolve_left fun h' => h h'.1).2
    have key : ∀ c d : ZMod 2, c ≠ 0 → d ≠ 0 → c = d := by decide
    exact e.injective (key _ _ (e.map_ne_zero_iff.2 ha) (e.map_ne_zero_iff.2 hb))
  · exact (AnalyticDiagram.subsingleton_integralHomology (D := diagram base) o
      (complexPath base) .hat hx).elim a b

end StatementNotions.SphereCircle

end
