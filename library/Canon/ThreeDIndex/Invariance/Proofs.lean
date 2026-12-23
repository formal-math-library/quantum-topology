/-
Topological invariance of the 3D index of cusped hyperbolic 3-manifolds.
-/
import Canon.ThreeDIndex.Invariance.Statements
import Canon.ThreeDIndex.Invariance.Proofs.CompactCore
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.IndexClass
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.BoundaryCase
import Canon.ThreeDIndex.Invariance.Proofs.Classification.BackForth
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.InteriorCase
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.TwoThreeCase
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Pentagon

/-!
# Topological invariance of the 3D index

Subordinate triangulations exist, are 1-efficient, and any two are linked: connected by moves
through 1-efficient triangulations, with equal indices at classes with one image in the manifold.
A homeomorphism carries subordinate triangulations to subordinate ones by rigidity, so the index
is a topological invariant.

## Main results

* `SpineCalculus.exists_isSubordinate`, `SpineCalculus.isMoveConnected_and_index_eq`
* `TuraevViro.GluedTetrahedra.threeDIndex_topological_invariance_proved`
-/

open TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.CompleteStructure
  Hyperbolic.SiteCells
open scoped Manifold MatrixGroups

universe u

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

omit [T2Space M] [CompactSpace M] in
/-- The vertices of a subordinate triangulation fill the cells of every equal-volume system. -/
theorem exists_isFilled_canonicalCell {k : ℕ} {g : Fin k → SL(2, ℂ)} (hS : S.IsOriented)
    (hg : S.IsEqualVolumeSystem g) {T : GluedTetrahedra M} (hT : T.IsSubordinate S) :
    ∃ v : T.Lift S → Fin 4 → OnePoint ℂ,
      (∀ L : T.Lift S, L.HasIdealVertices (v L)) ∧ IsFilled v {P | S.IsCanonicalCell g P} := by
  obtain ⟨k', g', v, hg', hv, hfill⟩ := exists_isFilled_of_isSubordinate hT
  have e : {P | S.IsCanonicalCell g P} = {P | S.IsCanonicalCell g' P} :=
    Set.ext fun P => EpsteinPenner.isCanonicalCell_iff_of_isEqualVolumeSystem hS hg' hg P
  exact ⟨v, hv, e ▸ hfill⟩

omit [T2Space M] in
/-- A compact manifold whose interior is not compact has boundary tori. -/
theorem pos_of_not_compactSpace (hM : Nonempty (Manifold3.BoundaryTori M r))
    (h : ¬ CompactSpace ↥((𝓡∂ 3).interior M)) : 0 < r := by
  refine Nat.pos_of_ne_zero fun hr => h (isCompact_iff_compactSpace.1 ?_)
  subst hr
  simpa [← ModelWithCorners.compl_boundary, ← hM.some.iUnion_range] using isCompact_univ

variable [ConnectedSpace M]

/-- Triangulations subordinate to the canonical decomposition exist. -/
theorem exists_isSubordinate (hr : 0 < r) (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hS : S.IsOriented) (hvol : S.volume < ⊤) : ∃ T : GluedTetrahedra M, T.IsSubordinate S := by
  obtain ⟨k, g, m, l, a, b, hk, hg, h⟩ := exists_equalVolume_cusps hr hM.some S hS hvol
  obtain ⟨R, hR⟩ := exists_isQuadrupleChoice (hΓ := hS) h hk
  obtain ⟨T, v, hT⟩ := exists_isRealised (M := M) hM hg hR
  exact ⟨T, hT.isSubordinate hg⟩

/-- Subordinate triangulations of one manifold are connected by moves and have equal indices at
equal classes. -/
theorem isMoveConnected_and_index_eq (hr : 0 < r) (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hS : S.IsOriented) (hvol : S.volume < ⊤) {T T₁ : GluedTetrahedra M}
    (hT : T.IsSubordinate S) (hT₁ : T₁.IsSubordinate S) :
    T.IsMoveConnected T₁ ∧ ∀ x, (∃! x₁, T.IsImageClass (Homeomorph.refl M) T₁ x x₁) ∧
      ∀ x₁, T.IsImageClass (Homeomorph.refl M) T₁ x x₁ →
        ∃ I, T.IsPeripheralIndex x I ∧ T₁.IsPeripheralIndex x₁ I := by
  let _ := cuspAction hS
  obtain ⟨k, g, m, l, a, b, hk, hg, h⟩ := exists_equalVolume_cusps hr hM.some S hS hvol
  obtain ⟨v, hv, hfill⟩ := exists_isFilled_canonicalCell hS hg hT
  obtain ⟨v₁, hv₁, hfill₁⟩ := exists_isFilled_canonicalCell hS hg hT₁
  have hlink := isIndexLinked_of_steps hg (cuspShift hS h)
    (fun R hR U w U₁ w₁ hU hU₁ => isIndexLinked_of_isRealised hS hM hg h hk hR
      (linksBackForth hS hM hg h hk hR) (linksPentagon hS hM hg h hk) U w U₁ w₁ hU hU₁)
    (fun R R' hR hR' hstep => exists_isIndexLinked_of_cases hM hg
      (exists_isIndexLinked_twoThree hS hM hg h hk) (exists_isIndexLinked_boundary hS hM hg h hk)
      (exists_isIndexLinked_interior hS hM hg h hk) hR hR' hstep)
    hT.1 hT₁.1 hv hv₁ hfill hfill₁
  exact ⟨hlink.1, fun x => exists_index_of_isIndexLinked hS h hM hT.1 hT₁.1
    (isLiftDevelopment_cuspDevelopment hS v hv _) (isLiftDevelopment_cuspDevelopment hS v₁ hv₁ _)
    hlink x⟩

end SpineCalculus

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M']

open SpineCalculus in
/-- The 3D index is a topological invariant of cusped hyperbolic 3-manifolds.

Route: the compact core is `SpineCalculus.exists_compactCore`. The decomposition of Epstein and
Penner for cusps of equal volume, with finitely many orbits of cells, is
`SpineCalculus.exists_equalVolume_cusps`,
`SpineCalculus.exists_finset_forall_isVertex` and
`SpineCalculus.EpsteinPenner.isCanonicalCell_iff_of_isEqualVolumeSystem`. Regular triangulations of
the cells exist by `SpineCalculus.exists_isQuadrupleChoice`. The theorem of Gelfand, Kapranov and
Zelevinsky on regular triangulations is `SpineCalculus.IsQuadrupleChoice.exists_chain`;
departure: it is proved directly for the points at hand, by a segment of height functions crossing
one wall at a time. The flat tetrahedra of a pillow are realised by
`SpineCalculus.exists_unfolding`;
departure: the source takes the layered triangulation to be a triangulation of `M`, here its
homeomorphism to `M` is built. That all of these triangulations are 1-efficient is
`SpineCalculus.properties_of_isSubordinate`; departure: the zero angles are handled by a rule that
spreads from the solid tetrahedra (`SpineCalculus.isOneEfficient_of_forced`) in place of the
source's theorem on semi-angle structures. That two bridges are related is
`SpineCalculus.PolygonFlips.flipHomotopic_of_isChain`; departure: it is proved by retraction onto
fans, not from the cells of the associahedron. For a 1-efficient triangulation the sum of the index
exists by `TuraevViro.GluedTetrahedra.IsTorusCusped.exists_isIndexSum` and depends on the homology
class alone by `TuraevViro.GluedTetrahedra.IsTorusCusped.isIndexSum_of_homologyClass_eq`. The
invariance of the index under the moves is `SpineCalculus.MoveTransport.isIndexLinked_twoThree` and
`SpineCalculus.MoveTransport.isIndexLinked_zeroTwo`; departure: classes of two triangulations are
compared by their holonomy in the parabolic subgroups, which
`SpineCalculus.exists_index_of_isIndexLinked` turns into classes on the boundary. Mostow rigidity,
for the homeomorphism `f`, is `SpineCalculus.exists_lift_tendsto`. -/
theorem threeDIndex_topological_invariance_proved
    {r : ℕ} (hM : Nonempty (Manifold3.BoundaryTori M r))
    (S : Hyperbolic.CompleteStructure ↥((𝓡∂ 3).interior M)) (hS : S.IsCuspedManifold)
    {r' : ℕ} (hM' : Nonempty (Manifold3.BoundaryTori M' r'))
    (S' : Hyperbolic.CompleteStructure ↥((𝓡∂ 3).interior M')) (hS' : S'.IsCuspedManifold) :
    (∀ (X : Type u) [TopologicalSpace X] (R : Hyperbolic.CompleteStructure X),
      R.IsCuspedManifold →
        ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N),
          T2Space N ∧ CompactSpace N ∧ ConnectedSpace N ∧
            Nonempty (↥((𝓡∂ 3).interior N) ≃ₜ X) ∧
              ∃ k, 0 < k ∧ Nonempty (Manifold3.BoundaryTori N k)) ∧
    ((∃ T : GluedTetrahedra M, T.IsSubordinate S) ∧
      ∀ T : GluedTetrahedra M, T.IsSubordinate S → T.IsTorusCusped ∧ T.IsOneEfficient ∧
        Fintype.card T.Edge = Fintype.card T.Tet) ∧
    (∀ T T₁ : GluedTetrahedra M, T.IsSubordinate S → T₁.IsSubordinate S →
      T.IsMoveConnected T₁) ∧
    (∀ T T₁ : GluedTetrahedra M, T.IsSubordinate S → T₁.IsSubordinate S → ∀ x,
      (∃! x₁, T.IsImageClass (Homeomorph.refl M) T₁ x x₁) ∧
        ∀ x₁, T.IsImageClass (Homeomorph.refl M) T₁ x x₁ →
          ∃ I, T.IsPeripheralIndex x I ∧ T₁.IsPeripheralIndex x₁ I) ∧
    ∀ (f : M ≃ₜ M') (f₀ : C(↥((𝓡∂ 3).interior M), ↥((𝓡∂ 3).interior M'))),
      (∀ p : ↥((𝓡∂ 3).interior M), (f₀ p : M') = f p) → S.PreservesOrientation S' f₀ →
      ∀ (T : GluedTetrahedra M) (T' : GluedTetrahedra M'),
        T.IsSubordinate S → T'.IsSubordinate S' → ∀ x,
          (∃! x', T.IsImageClass f T' x x') ∧
            ∀ x', T.IsImageClass f T' x x' →
              ∃ I, T.IsPeripheralIndex x I ∧ T'.IsPeripheralIndex x' I := by
  have hr := pos_of_not_compactSpace hM hS.not_compactSpace
  have hr' := pos_of_not_compactSpace hM' hS'.not_compactSpace
  obtain ⟨hS, hvol, -⟩ := hS
  obtain ⟨hS', hvol', -⟩ := hS'
  refine ⟨fun X _ R hR => exists_compactCore R hR.isOriented hR.volume_lt_top hR.not_compactSpace,
    ⟨exists_isSubordinate hr hM hS hvol, fun T hT => properties_of_isSubordinate hS hM hT⟩,
    fun T T₁ hT hT₁ => (isMoveConnected_and_index_eq hr hM hS hvol hT hT₁).1,
    fun T T₁ hT hT₁ x => (isMoveConnected_and_index_eq hr hM hS hvol hT hT₁).2 x,
    fun f f₀ hf hp T T' hT hT' x => exists_index_image_of_mapHomeo f x
      ((isMoveConnected_and_index_eq hr' hM' hS' hvol'
        (isSubordinate_mapHomeo hS hS' hvol hvol' f f₀ hf hp hT) hT').2 x)⟩

end TuraevViro.GluedTetrahedra
