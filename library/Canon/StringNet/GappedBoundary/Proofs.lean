/-
Proof of the theorem of Kitaev and Kong on gapped boundaries of Levin-Wen models.
-/
import Canon.StringNet.GappedBoundary.Statements
import Canon.Lemmas.StringNet.GappedBoundary.Excitations
import Canon.Lemmas.StringNet.GappedBoundary.OrthogonalTerms
import Canon.Lemmas.TensorCat.IndecomposableGenerator

/-!
# Gapped boundaries of Levin–Wen models: proof

The theorem `StringNet.levinWen_gappedBoundary_proved` is assembled from three parts, each proved
in lemma files of its own.

* The lattice model: the terms commute, are supported near a plaquette and fix a common nonzero
  state (`StringNet.GappedBoundary.latticeModel`). They are orthogonal projectors
  (`StringNet.SurfaceLattice.isSymmetricProjection_term`), so the Hamiltonian is self-adjoint
  (`StringNet.SurfaceLattice.isSymmetric_hamiltonian`).
* The boundary excitations: the opposite dual category is unitary fusion, with the fusion of the
  excitations as its product (`StringNet.GappedBoundary.boundaryExcitations`).
* The bulk excitations: they fuse and braid as the Drinfeld centre, a unitary modular category that
  is also the centre of the boundary category (`StringNet.GappedBoundary.bulkExcitations`).
-/

universe v u u₂

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor
  IsFusion.toIsMultifusion in
/-- **Gapped lattice boundaries of Levin–Wen models** (Kitaev and Kong), proved.

Route: the source (Kitaev–Kong, sections 4 and 5) outlines the argument and cites Levin–Wen for
commuting projectors and the bulk excitations, here `StringNet.GappedBoundary.latticeModel` and
`TensorCat.TubeCat.exists_karoubi_mat_equivalence`; its boundary algebra, a weak Hopf algebra whose
modules are the boundary excitations and whose comultiplication gives fusion, and Ostrik's passage
from such algebras to module functors are here `TensorCat.BoundaryStrip.nonempty_fusionEquivalence`,
with `TensorCat.FullCentre.isFusion_moduleEnd_mop` for the dual category; it cites Müger for Morita
contexts and Etingof–Ostrik for the equivalence of the two centres, here
`TensorCat.BoundaryStrip.isBraidedEquivalent_center_oppositeDualCat`; its identification of the
bulk excitations, as excitations on the trivial wall, with the centre, for which it cites
Etingof–Ostrik too, is here `StringNet.BulkFusion.nonempty_bulkFusionEquivalence`. Departures: the
commutation and idempotence of the plaquette terms come from operators of colourings of all
plaquettes (`StringNet.SurfaceLattice.colourOperator_mul`,
`StringNet.SurfaceLattice.colourOperator_eq_sum`)
in place of moves of diagrams with unitary normalisations; that they are self-adjoint, which the
source also leaves to Levin–Wen, is proved corner by corner, a loop being the adjoint of the loop
with the dual colour (`StringNet.SurfaceLattice.isSymmetricProjection_term`); the state fixed by
all terms, which the source takes for granted, comes from the positivity of a vacuum coefficient
(`StringNet.SurfaceLattice.exists_ne_zero_colour_fixed`); the boundary category and the centre,
which the source takes to be unitary, are shown to be so
(`TensorCat.exists_isCStarFusion_oppositeUnitaryModuleEnd`,
`TensorCat.DrinfeldCenter.exists_isUnitaryModular_unitaryHalfBraiding`). -/
theorem levinWen_gappedBoundary_proved
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
    [IsFusion ℂ C] [IsSpherical C] [DaggerCategory C] [IsCStarFusion C]
    (hdim : ∀ X : C, Simple X →
      ∃ r : ℝ, 0 < r ∧ PivotalCategoryB.dim X = (r : ℂ) • 𝟙 (𝟙_ C))
    {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
    [DaggerCategory M] [IsCStarModuleCategory C M] [IsSemisimple M]
    [Finite (TensorCat.SimpleClass M)]
    (hM : IsIndecomposableModuleCategory C M) :
    (∀ (V W E : Type) (L : SurfaceLattice V W E),
      (∀ i, (L.term ℂ C M i).IsSymmetricProjection) ∧
      (∀ i j, Commute (L.term ℂ C M i) (L.term ℂ C M j)) ∧
      (∀ p, L.IsSupportedNear ℂ C M p (L.term ℂ C M (.inr (.inr p)))) ∧
      (∀ i, ∃ p, L.IsSupportedNear ℂ C M p (L.term ℂ C M i)) ∧
      (∃ ψ : L.Space ℂ C M, ψ ≠ 0 ∧ ∀ i, L.term ℂ C M i ψ = ψ) ∧
      (L.hamiltonian ℂ C M).IsSymmetric ∧
      ∀ z, Module.End.HasEigenvalue (L.hamiltonian ℂ C M) z → ∃ n : ℕ, z = (n : ℂ)) ∧
    (IsFusion ℂ (oppositeDualCat ℂ C M) ∧
      IsUnitarizable (oppositeDualCat ℂ C M) ∧
      Nonempty (BoundaryExcitation.FusionEquivalence (k := ℂ) (C := C) (M := M)
        (oppositeDualCat ℂ C M))) ∧
    Nonempty (BulkExcitation ℂ C ≌ DrinfeldCenter C) ∧
    ∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear ℂ (DrinfeldCenter C))
      (_ : Preadditive (DrinfeldCenter (oppositeDualCat ℂ C M)))
      (_ : Linear ℂ (DrinfeldCenter (oppositeDualCat ℂ C M))),
      DrinfeldCenter.IsInherited ℂ C ∧ DrinfeldCenter.IsInherited ℂ (oppositeDualCat ℂ C M) ∧
        IsFusion ℂ (DrinfeldCenter C) ∧
        Nonempty (BulkFusionEquivalence (k := ℂ) (C := C) (DrinfeldCenter C)) ∧
        IsUnitarizableModular (DrinfeldCenter C) ∧
        IsBraidedEquivalent ℂ (DrinfeldCenter C) (DrinfeldCenter (oppositeDualCat ℂ C M)) := by
  obtain ⟨m, hm⟩ := exists_simple_of_isIndecomposableModuleCategory ℂ hM
  obtain ⟨m₀, -⟩ := TensorCat.SimpleClass.exists_nonempty_iso_out m hm
  refine ⟨fun V W E L => ?_, GappedBoundary.boundaryExcitations hM,
    GappedBoundary.bulkExcitations hM⟩
  have := L.finite_vertex
  have := L.finite_boundaryVertex
  have := L.finite_edge
  obtain ⟨-, hcomm, hplaquette, hlocal, hground, hspectrum⟩ :=
    GappedBoundary.latticeModel hdim m₀ V W E L
  exact ⟨L.isSymmetricProjection_term hdim hM, hcomm, hplaquette, hlocal, hground,
    L.isSymmetric_hamiltonian hdim hM, hspectrum⟩

end StringNet
