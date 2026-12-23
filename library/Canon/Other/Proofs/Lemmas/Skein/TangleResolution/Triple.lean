import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Smoothing

/-!
# Every crossing in a column is resolved by a Kauffman triple

The reflection of a chart in its second coordinate keeps the crossing and exchanges the two
smoothings, so with the A-smoothing also the B-smoothing exists. Vertical framing and plus states
are kept.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}
  {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ} {K : Set (FramedPoint F)}
  {E : Set ((F × ℝ) × ℤˣ)} {α β : StatedTangle F} {S : Set (EuclideanSpace ℝ (Fin 3))}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The column over a reflected chart is the mirrored column. -/
lemma columnPiece_reflection (S : Set (EuclideanSpace ℝ (Fin 3))) :
    columnPiece ((ψ ∘ StatedClosed.reflection) ∘ planePoint) c r S =
      columnPiece (ψ ∘ planePoint) c r (mirror '' S) := by
  rw [columnPiece_eq, columnPiece_eq, image_image]
  refine image_congr fun p _ => ?_
  have hp : StatedClosed.reflection (planePoint p) = planePoint (mirror p) := by
    ext i; fin_cases i <;> simp [StatedClosed.reflection, planePoint]
  simp [columnPoint, hp]

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The mirror keeps the cube and the crossing and turns the A-smoothing into the B-smoothing. -/
lemma mirror_image_inter_modelBox :
    mirror '' (crossingModel ∩ modelBox) = crossingModel ∩ modelBox ∧
      mirror '' (smoothingModelA ∩ modelBox) = smoothingModelB ∩ modelBox := by
  constructor
  · conv_lhs => rw [← mirror_preimage_modelBox, ← mirror_preimage_crossingModel, ← preimage_inter]
    exact image_preimage_eq _ mirror.surjective
  · conv_lhs => rw [← mirror_preimage_modelBox, ← mirror_preimage_smoothingModelB, ← preimage_inter]
    exact image_preimage_eq _ mirror.surjective

/-- A stated tangle that is a crossing in a column over a chart has its B-smoothing there. -/
theorem exists_agreesInColumn_smoothingModelB [T2Space F] (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E crossingModel ∅ α) :
    ∃ β : StatedTangle F,
      AgreesInColumn (ψ ∘ planePoint) modelBox c r K E smoothingModelB ∅ β := by
  have hbox : column ((ψ ∘ StatedClosed.reflection) ∘ planePoint) c r '' modelBox =
      column (ψ ∘ planePoint) c r '' modelBox := by
    have h := congrArg (fun U => Bundle.TotalSpace.proj '' U)
      (columnPiece_reflection (ψ := ψ) (c := c) (r := r) modelBox)
    simp only [columnPiece, image_image] at h
    rw [← image_image (column (ψ ∘ planePoint) c r) mirror] at h
    refine h.trans (congrArg _ ?_)
    conv_lhs => rw [← mirror_preimage_modelBox]
    exact image_preimage_eq _ mirror.surjective
  have hends : columnEnds ((ψ ∘ StatedClosed.reflection) ∘ planePoint) c r ∅ =
      columnEnds (ψ ∘ planePoint) c r ∅ := by simp [columnEnds]
  obtain ⟨hKr, hK0, hK1, hKd⟩ := hK
  obtain ⟨β, hβ⟩ := exists_agreesInColumn_smoothingModelA
    (hψ.comp_linear StatedClosed.reflection) (K := K) (E := E) (c := c) (r := r) (α := α)
    ⟨hKr, hK0, hK1, hbox.symm ▸ hKd⟩
    ⟨by rw [columnPiece_reflection, mirror_image_inter_modelBox.1]; exact hα.1,
      hends.symm ▸ hα.2⟩
  exact ⟨β, by rw [← mirror_image_inter_modelBox.2, ← columnPiece_reflection]; exact hβ.1,
    hends ▸ hβ.2⟩

/-- A stated tangle that is a crossing in a column over a positive chart is the first member of a
Kauffman triple in that column. -/
theorem exists_smoothings [T2Space F] (hψ : IsPositivePlaneChart o ψ)
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E crossingModel ∅ α) :
    ∃ αA αB : StatedTangle F,
      AgreesInColumn (ψ ∘ planePoint) modelBox c r K E smoothingModelA ∅ αA ∧
      AgreesInColumn (ψ ∘ planePoint) modelBox c r K E smoothingModelB ∅ αB ∧
      IsStatedKauffmanTriple o α αA αB := by
  obtain ⟨αA, hA⟩ := exists_agreesInColumn_smoothingModelA hψ.isPlaneChartMap hK hα
  obtain ⟨αB, hB⟩ := exists_agreesInColumn_smoothingModelB hψ.isPlaneChartMap hK hα
  exact ⟨αA, αB, hA, hB, ψ, c, r, K, E, hψ, hK, hα, hA, hB⟩

/-- A tangle that is the same as a vertically framed one outside a column is vertically framed. -/
lemma AgreesInColumn.isVertical {S' : Set (EuclideanSpace ℝ (Fin 3))}
    {E' : Set ((F × ℝ) × ℤˣ)} (hr : 0 < r)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E S ∅ α) (hv : α.toTangle.IsVertical)
    (hβ : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E' S' ∅ β) :
    β.toTangle.IsVertical := by
  have hK : ∀ z ∈ K, ∃ d > (0 : ℝ), z.vector = (0, d) := by
    intro z hz
    rcases hα.1.symm.subset (.inl hz) with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · obtain ⟨t, rfl⟩ := hi; exact hv.loop i t
    · obtain ⟨t, ht, rfl⟩ := hi; exact hv.arc i t ht
  have hall : ∀ z ∈ β.support, ∃ d > (0 : ℝ), z.vector = (0, d) := fun z hz => by
    rcases hβ.1.subset hz with h | ⟨p, -, rfl⟩
    exacts [hK z h, ⟨r, hr, rfl⟩]
  exact ⟨fun i t => hall _ (.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)),
    fun i t ht => hall _ (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩))⟩

/-- Tangles that agree outside a column without ends in it have the same signed ends, so one is
plus when the other is. -/
lemma AgreesInColumn.isPlus {π : EuclideanSpace ℝ (Fin 3) → F}
    {box S' : Set (EuclideanSpace ℝ (Fin 3))}
    (hα : AgreesInColumn π box c r K E S ∅ α) (hp : α.IsPlus)
    (hβ : AgreesInColumn π box c r K E S' ∅ β) : β.IsPlus := fun p => by
  obtain ⟨q, hq⟩ := (hβ.2.trans hα.2.symm).subset ⟨p, rfl⟩
  exact (congrArg Prod.snd hq).symm.trans (hp q)

end Canon.Skein

end
