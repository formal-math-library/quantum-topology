/-
Tests for the 4-manifold of a trisection diagram.
-/
import Canon.Lemmas.HandleCalculus.DiagramOfLaws
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Sign
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.DiagramOf
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Trisection.SphereTrisection
import Canon.Trisection.Diagram.Sanity

/-!
# Tests for the 4-manifold of a trisection diagram

* Examples: the diagram of genus zero is a diagram of the 4-sphere, and so is the diagram of
  genus one with parameters `(0, 1, 0)`, whose curves bound meridian discs.
* Value: the slopes `0`, `∞`, `1`, counterclockwise round the surface, give the projective plane
  with the reversed complex orientation, and not with the complex one.
* Laws: the reversed surface gives the reversed manifold; orientation preserving diffeomorphisms
  keep the diagram.
* Laws: diffeomorphic diagrams with equal parameters are diagrams of the same manifolds; a
  manifold with a diagram is connected and compact, so `ℝ⁴` has none.
* Values: the sector of the colour `0` contains the point `(1, 0)` and that of the colour `1`
  does not, the sectors cover the plane; the half disc lies above the horizontal axis.
-/

namespace Trisection.ManifoldSanity

open Set Metric
open scoped Manifold ContDiff Real

noncomputable section


/-- Value. The point `(1, 0)` is in the sector from the angle `0` to `2π/3` and not in the next
one, which contains `(-1, 0)`. -/
theorem one_mem_sector :
    (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ sector 0 ∧
      (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∉ sector 1 ∧
      (!₂[(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ sector 1 := by
  have hpi := Real.pi_pos
  refine ⟨⟨1, 0, zero_le_one, by simp, by simp; positivity, ?_⟩, ?_,
    ⟨1, π, zero_le_one, by simp; linarith, by simp; linarith, ?_⟩⟩
  · refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [polar]
  · rintro ⟨r, θ, hr, h1, h2, h⟩
    simp at h1 h2
    have h0 : (1 : ℝ) = r * Real.cos θ := by
      simpa [polar] using congrArg (fun v => v.ofLp 0) h
    nlinarith [Real.cos_nonpos_of_pi_div_two_le_of_le (show π / 2 ≤ θ by linarith)
      (show θ ≤ π + π / 2 by linarith)]
  · refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [polar]

/-- Value. Every point of the plane is in one of the three sectors, and only the origin in all. -/
theorem iUnion_sector :
    (⋃ c, sector c) = univ ∧ sector 0 ∩ sector 1 ∩ sector 2 = {0} := by
  refine ⟨eq_univ_of_forall fun w => mem_iUnion.2 (SphereTrisection.exists_mem_sector w), ?_⟩
  ext w
  simp only [mem_inter_iff, and_assoc, SphereTrisection.mem_sector_inter_iff, mem_singleton_iff]

/-- Value. The half disc has the point `(0, 1/2)` and not `(0, -1/2)`. -/
theorem mem_halfDisc :
    (!₂[(0 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ halfDisc ∧
      (!₂[(0 : ℝ), -(1 / 2)] : EuclideanSpace ℝ (Fin 2)) ∉ halfDisc := by
  refine ⟨⟨?_, by simp⟩, fun h => ?_⟩
  · rw [← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    norm_num
  · have := h.2
    simp at this
    norm_num at this

/-- Example. The diagram of genus zero is a diagram of the 4-sphere. -/
theorem exists_isDiagramOf_sphere :
    ∃ o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
      IsDiagramOf SphereDiagram.diagram
        { carrier := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1, orientation := o } :=
  SphereTrisection.exists_isDiagramOf

/-- Example. Three curves on the torus, two of them parallel, are a diagram of the 4-sphere. -/
theorem exists_isDiagramOf_curves :
    ∃ o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
      IsDiagramOf HandleCalculus.Stabilising.diagram
        { carrier := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1, orientation := o } :=
  HandleCalculus.Stabilising.exists_isDiagramOf

/-- Law. The diagram on the reversed surface is a diagram of the reversed manifold. -/
theorem of_neg {T : Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)} (h : IsDiagramOf T X) :
    IsDiagramOf
      { T with
        surface := { carrier := T.surface.carrier, orientation := -T.surface.orientation }
        curve := T.curve
        isTrisectionDiagram := T.isTrisectionDiagram }
      { carrier := X.carrier, orientation := -X.orientation } := by
  obtain ⟨Φ, piece, hE, hL, hP, hrest⟩ := h
  refine ⟨Φ, piece, hE, hL, fun p => ?_, hrest⟩
  dsimp only
  rw [Manifold.Orientation.neg_prod]
  exact (hP p).neg_neg

/-- Law. A diagram of `X` is a diagram of every manifold to which `X` is diffeomorphic by an
orientation preserving map. -/
theorem of_diffeomorph {T : Diagram} {X Y : Manifold.OrientedManifold.{0} (𝓡 4)}
    (h : IsDiagramOf T X) (φ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ Y.carrier)
    (hφ : X.orientation.Preserves Y.orientation φ) : IsDiagramOf T Y := by
  obtain ⟨Φ, piece, hE, hL, hP, hu, hpre, htri, hp⟩ := h
  have hinj : Function.Injective φ := φ.injective
  have hI : ∀ a b : Set X.carrier, φ '' a ∩ φ '' b = φ '' (a ∩ b) :=
    fun a b => (image_inter hinj).symm
  refine ⟨φ ∘ Φ, fun c => φ '' piece c, φ.toHomeomorph.isOpenEmbedding.comp hE,
    fun p => IsLocalDiffeomorphAt.comp (𝓡 4) Y.carrier (hL p) (φ.isLocalDiffeomorph _), ?_,
    ?_, fun c => ?_, ?_, fun c => ?_⟩
  · exact fun p => Manifold.Orientation.PreservesAt.comp (hφ (Φ p)) (hP p)
      ((φ.isLocalDiffeomorph _).mdifferentiableAt (by simp)) ((hL p).mdifferentiableAt (by simp))
  · rw [← image_iUnion, hu, image_univ]; exact φ.surjective.range_eq
  · rw [preimage_comp, preimage_image_eq _ hinj, hpre c]
  · rw [hI, hI, htri, ← image_comp]
  · obtain ⟨⟨f, e, hf, hfi, hfe, hfl, hel, hei, hb, hrel⟩, ⟨u, hu'⟩, hd⟩ := hp c
    refine ⟨⟨φ ∘ f, e, φ.continuous.comp_continuousOn hf, hinj.comp_injOn hfi,
      by rw [image_comp, hfe],
      fun q => IsLocalDiffeomorphAt.comp (𝓡 4) Y.carrier (hfl q) (φ.isLocalDiffeomorph _), hel,
      hei, hb, fun x r θ h0 h1 h2 h3 => congrArg φ (hrel x r θ h0 h1 h2 h3)⟩, ?_, fun i => ?_⟩
    · let w : ↥(φ '' piece (c + 2) ∩ φ '' piece c) ≃ₜ ↥(piece (c + 2) ∩ piece c) :=
        (Homeomorph.setCongr (hI _ _)).trans (φ.toHomeomorph.image _).symm
      refine ⟨w.trans u, fun y => ?_⟩
      rw [Homeomorph.trans_apply, ← hu' (w y)]
      have hy : φ (w y : X.carrier) = (y : Y.carrier) :=
        congrArg Subtype.val ((φ.toHomeomorph.image _).apply_symm_apply
          (Homeomorph.setCongr (hI _ _) y))
      rw [← hy, hinj.mem_set_image]
    · obtain ⟨F, hF, hr, hb', hc⟩ := hd i
      refine ⟨φ ∘ F, φ.toHomeomorph.isEmbedding.comp hF, ?_, fun z => ?_,
        fun z a h => congrArg φ (hc z a h)⟩
      · rw [range_comp, hI]; exact image_mono hr
      · rw [Function.comp_apply, hinj.mem_set_image]; exact hb' z

/-- Law. A manifold with a trisection diagram is compact. -/
theorem compactSpace {T : Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (h : IsDiagramOf T X) : CompactSpace X.carrier := by
  obtain ⟨_, piece, -, -, -, hu, -, -, hp⟩ := h
  refine isCompact_univ_iff.1 (hu ▸ isCompact_iUnion fun c => ?_)
  obtain ⟨⟨f, _, hf, -, he, -⟩, -⟩ := hp c
  exact he ▸ (DiagramSanity.isCompact_model _).1.image_of_continuousOn hf

/-- Law. A manifold with a trisection diagram is connected. -/
theorem connectedSpace {T : Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (h : IsDiagramOf T X) : ConnectedSpace X.carrier :=
  HandleCalculus.DiagramOfLaws.connectedSpace_of_isDiagramOf h

/-- Law. A diagram that is diffeomorphic to a diagram of `X` and has its parameters is a diagram
of `X`: the numbering and the parameters of the curves do not matter. -/
theorem of_isDiffeomorphic {T T' : Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (hd : IsDiffeomorphic T T') (hk : T'.k = T.k) (h : IsDiagramOf T X) : IsDiagramOf T' X :=
  HandleCalculus.DiagramOfLaws.isDiagramOf_of_isDiffeomorphic hd hk h

/-- Non-example. The diagram of slopes `0`, `∞`, `1` is a diagram of the projective plane with one
orientation and not with the other. -/
theorem exists_isDiagramOf_and_not_neg :
    ∃ (T : Diagram) (X : Manifold.OrientedManifold.{0} (𝓡 4)), IsDiagramOf T X ∧
      ¬ IsDiagramOf T { carrier := X.carrier, orientation := -X.orientation } := by
  obtain ⟨_, h, hn⟩ := HandleCalculus.ProjectiveTrisection.exists_isDiagramOf_and_not_neg
  exact ⟨_, _, h, hn⟩

/-- Value. The diagram of slopes `0`, `∞`, `1` is a diagram of the projective plane with the
reversed complex orientation and not with the complex one: this fixes the sense in which the
colours go round the surface. -/
theorem isDiagramOf_projectivePlane_reversed :
    have : SecondCountableTopology Kirby.ProjectivePlane :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) _
    IsDiagramOf TorusDiagram.diagram
        { carrier := Kirby.ProjectivePlane, orientation := -Kirby.ProjectivePlane.orientation } ∧
      ¬ IsDiagramOf TorusDiagram.diagram
        { carrier := Kirby.ProjectivePlane, orientation := Kirby.ProjectivePlane.orientation } :=
  ⟨HandleCalculus.ProjectiveTrisection.isDiagramOf_neg_orientation,
    HandleCalculus.ProjectiveTrisection.not_isDiagramOf_orientation⟩

/-- Non-example. Euclidean 4-space has no trisection diagram. -/
theorem not_isDiagramOf_euclidean (T : Diagram) :
    ¬ IsDiagramOf T
      { carrier := EuclideanSpace ℝ (Fin 4)
        orientation := Manifold.Orientation.euclidean 4 } := fun h =>
  not_compactSpace_iff.2 (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 4)))
    (compactSpace h)

end

end Trisection.ManifoldSanity
