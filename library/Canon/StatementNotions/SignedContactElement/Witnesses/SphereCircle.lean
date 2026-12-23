/-
The contact diagram of the annulus with a canonical system of orientations.
-/
import Canon.Models.StatementNotions.SignedContactElement.SphereCircle
import Canon.StatementNotions.SignedFloerLimit.Witnesses.SphereCircle

/-!
# The contact diagram of `S² × S¹` with a canonical system of orientations

The open book of `S² × S¹` with annular pages has a contact diagram with two crossings.  For a system
of orientations in the canonical class its group over the integers is `ℤ²`, and the classes of the
two crossings are a basis.

## Main result

* `StatementNotions.SphereCircle.exists_isCanonicalOrientation`
-/

open scoped Manifold ContDiff Polynomial
open Set hiding inclusion
open HeegaardFloer FloerAnalysis FurtherTheory.OrientationSystems
open FloerTheory.SphereCircleVertex (based)
open FurtherProofs.OpenBook (IsHomogeneousModulo)
open StatementNotions.StepParity (parity)

noncomputable section

namespace StatementNotions.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The crossings of the diagram of `S² × S¹` have no differential for a canonical system, also when
the orientation of the manifold is given by another term. -/
theorem exists_isCancelling_and_isCanonicalOrientation (o' : Manifold.Orientation (𝓡 3) based.carrier)
    (ho : o' = based.orientation) :
    ∃ (s : based.SpinClass) (n : FloerVertex { based with orientation := o' } .hat s)
      (o : n.diagram.Orientations) (x y : n.diagram.spinGenerators s)
      (p : Fin (n.diagram.genus + 1 - 1) → n.diagram.Surface),
      (n.diagram.genus = 1 ∧ n.diagram.upperBody = Manifold3.SphereCircle.upper ∧
        n.diagram.lowerBody = Manifold3.SphereCircle.lower ∧
        (∀ i, n.diagram.inclusion '' range (n.diagram.upper i) =
          Manifold3.circleSet SphereCircleFinger.upperCircle) ∧
        (∀ i, n.diagram.inclusion '' range (n.diagram.lower i) =
          Manifold3.circleSet SphereCircleFinger.lowerCircle) ∧
        (∀ i, n.diagram.inclusion (p i) = Manifold3.SphereCircle.equator 1 1) ∧
        SymmetricProductSpace.mk p = y.1.1) ∧ IsCancelling n o x y ∧
      n.diagram.IsCanonicalOrientation o s := by
  subst ho
  obtain ⟨s, o, x, y, hy, h⟩ := exists_crossings
  obtain ⟨e, -⟩ := h.exists_equiv
  have hc : ∀ {c : Fin 1 → Circle → AngleTorus} {c' : Fin 1 → Circle → SphereCircleModel.Space},
      (∀ k, SphereCircleFinger.inclusion ∘ c k = c' k) →
      ∀ i, SphereCircleFinger.inclusion '' range (c i) = Manifold3.circleSet c' := fun h i => by
    rw [← range_comp, h]
    exact (iUnion_const _).symm.trans (iUnion_congr fun j => by rw [Subsingleton.elim j i])
  refine ⟨s, vertex s, o, x, y, fun _ => AngleTorus.mk SphereCircleFinger.half 1,
    ⟨rfl, rfl, rfl, hc SphereCircleFinger.inclusion_comp_upperCurve,
      hc SphereCircleFinger.inclusion_comp_lowerCurve, fun _ => ?_, ?_⟩, h,
    (isCanonicalOrientation_iff o).2 ⟨e⟩⟩
  · show SphereCircleFinger.inclusion (AngleTorus.mk SphereCircleFinger.half 1) = _
    simp [SphereCircleFinger.inclusion, AngleTorus.mk, SphereCircleFinger.half_mul_half]
  · rw [hy]
    rfl

/-- **The group of the contact diagram of the annulus**: for a canonical system of orientations the
classes of the two generators are a basis of the group `ℤ²`, and a disc that misses the basepoint
leads from the other one to the distinguished one. -/
theorem exists_isCanonicalOrientation : ∃ (s : annulusManifold.SpinClass)
    (D : ContactDiagram annulusManifold AnnulusBook.form s)
    (y : D.vertex.diagram.spinGenerators s) (o : D.vertex.diagram.Orientations)
    (e : integralGroup D.vertex o ≃+ ℤ × ℤ)
    (φ : DiskClass D.vertex.diagram y.1 D.generator.1) (f : D.vertex.diagram.Surface → ℤ),
    D.vertex.diagram.IsCanonicalOrientation o s ∧ (∀ h, IsGeneratorClass y h ↔ e h = (1, 0)) ∧
    (∀ h, IsGeneratorClass D.generator h ↔ e h = (0, 1)) ∧
    (∀ h, IsHomogeneousModulo (fun z : D.vertex.diagram.spinGenerators s => parity z.1) 2 h ↔
      (e h).1 = 0 ∨ (e h).2 = 0) ∧
    FloerAnalysis.IsDomain (range ∘ D.vertex.diagram.lower) (range ∘ D.vertex.diagram.upper) φ f ∧
    f D.vertex.diagram.basepoint = 0 ∧ ∀ q ∈ offDiagram D.vertex.diagram, 0 ≤ f q := by
  have ho : - -based.orientation = based.orientation := (Manifold.Orientation.mk.injEq ..).mpr
    (funext fun x => neg_neg (based.orientation.toFun x))
  obtain ⟨s, n, o, x, y, p, ⟨hg, hU, hL, hu, hl, hp, hy⟩, h, hc⟩ :=
    exists_isCancelling_and_isCanonicalOrientation _ ho
  obtain ⟨φ, f, hf⟩ := h.exists_isDomain
  obtain ⟨e, h1, h2, h3⟩ := StepParity.exists_equiv_isHomogeneousModulo_iff
    (M := fun z : n.diagram.spinGenerators s => parity z.1) h.diskCoefficient_eq_zero h.eq_or_eq
    h.not_parity_modEq
  exact ⟨s, ⟨n, y, AnnulusBook.isContactDiagram hg hU hL hu hl n.inclusion_basepoint hp hy⟩, x, o,
    e, φ, f, hc, h1, h2, h3, hf⟩

end StatementNotions.SphereCircle

end
