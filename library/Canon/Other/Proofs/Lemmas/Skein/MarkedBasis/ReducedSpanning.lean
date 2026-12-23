import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceGluing
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.BoundaryBackPiece
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Reduction

/-!
# Normal links and returning arcs span

A multicurve is isotopic to a link in normal position or to a diagram with an arc that runs along
a half disc with nothing over it to the same boundary edge. As multicurves span the skein algebra,
the classes of normal links span it up to any submodule that contains the classes of these
diagrams, as the common kernel of the trace and of the projection to the reduced algebra does.

## Main results

* `Canon.MarkedSurface.FlatMulticurve.exists_motion_isNormalWithColour_or_returning`
* `Canon.MarkedSurface.FlatMulticurve.exists_isNormalWithColour_or_returning`
* `Canon.MarkedSurface.span_normal_sup_eq_top`
* `Canon.MarkedSurface.exists_mem_span_normal`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein

variable {S : MarkedSurface} {R : Type*} [CommRing R] {A : Rˣ}

/-- The link is a positively ordered diagram without crossings and has an arc that cuts off a half
disc at the boundary with no marked point and nothing else of the link over it. -/
def HasReturningArc (α : StatedTangle S.punctured) : Prop :=
  α.toTangle.IsEmbeddedDiagram ∧ α.toTangle.IsPositivelyOrdered ∧
    ∃ (i : Fin α.numArcs) (g : closedBall (0 : ℂ) 1 → S.carrier), Topology.IsEmbedding g ∧
      (fun t => ((α.arc i t).proj.1 : S.carrier)) '' Icc 0 1 =
        g '' {w | ‖(w : ℂ)‖ = 1 ∧ 0 ≤ (w : ℂ).im} ∧
      g '' {w | ‖(w : ℂ)‖ = 1 ∧ (w : ℂ).im ≤ 0} ⊆ S.boundary ∧
      (∀ x ∈ range g, x ∉ S.marked) ∧
      ∀ k ∈ α.image, (k.1 : S.carrier) ∈ range g → k ∈ (fun t => (α.arc i t).proj) '' Icc 0 1

/-- A returning arc is parallel to the boundary. -/
theorem HasReturningArc.hasBoundaryParallelArc {α : StatedTangle S.punctured}
    (h : HasReturningArc α) : S.HasBoundaryParallelArc α := by
  obtain ⟨hd, hp, i, g, hg, hup, hlow, hm, hover⟩ := h
  exact ⟨α.toTangle, i, g, .refl _, hp, hg, hup, hlow, fun x hx hx' => absurd hx (hm x hx'),
    fun s hs t ht e => (hd.2.2.2.2 i i s hs t ht (Subtype.ext e)).2, hd.2.1 i, hover⟩

/-- A returning arc makes the class vanish in the reduced algebra. -/
theorem HasReturningArc.toReduced_eq_zero {α : StatedTangle S.punctured} (h : HasReturningArc α)
    (hl : S.IsLink α) : S.toReducedSkeinAlgebra R A (MarkedSkeinAlgebra.mk R A α hl) = 0 :=
  (RingQuot.mkAlgHom_rel R (s := S.reducedRelation R A)
    ⟨α, hl, h.hasBoundaryParallelArc, rfl, rfl⟩).trans (map_zero _)

/-- A motion of the surface without its marked points, fixed on the boundary, carries a multicurve
to a diagram with a returning arc or to one that is normal after a change of heights. -/
theorem FlatMulticurve.exists_motion_isNormalWithColour_or_returning (T : IdealTriangulation S)
    (C : S.FlatMulticurve) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ s, Φ s x = x) ∧
      C.link.IsIsotopic (C.link.map (Φ 1)) ∧
      (HasReturningArc (C.link.map (Φ 1)) ∨
        ∃ (H : (C.link.map (Φ 1)).Heights) (hv : (C.link.map (Φ 1)).toTangle.IsVertical),
          (H.tangle hv).IsPositivelyOrdered ∧ ∃ c, T.IsNormalWithColour (H.tangle hv) c) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦb, -, hcase⟩ := SurfaceGluing.exists_isNormal_or_returning
    T.isIdealTriangle_faceGluing T.isCompatible_faceGluing C.isFlat.1 C.isFlat.2.1
  refine ⟨Φ, hΦ, hΦ0, fun x hx s => (hΦb x hx).self_of_nhds s,
    StatedTangle.isIsotopic_map_family hΦ hΦ0 C.link, ?_⟩
  have hflat := C.isFlat.map_family hΦ hΦ0 C.isLink.2 1
  rcases hcase with ⟨H, hH, β, hn⟩ | ⟨i, p, z, hb, hz⟩
  · set α : StatedTangle S.punctured := ⟨H.tangle hflat.1.isVertical, C.link.state⟩
    have hends : α.statedEnds = (C.link.map (Φ 1)).statedEnds :=
      congrArg range (funext fun q : C.link.End => Prod.ext (Prod.ext (by rfl) (by
        show (H.arcStage 1 q.1 (endTime q.2)).height = (C.link.endPoint q).height
        simp [Tangle.Heights.arcStage, hH q])) (by rfl))
    exact .inr ⟨H, hflat.1.isVertical, isPositivelyOrdered_of_statedEnds_eq hflat.2.2 hends,
      hn.exists_isNormalWithColour T.isIdealTriangle_faceGluing T.isCompatible_faceGluing⟩
  · refine .inl ⟨hflat.1, hflat.2.2, ?_⟩
    obtain ⟨j, g, hg, hup, hlow, hm, hover⟩ :=
      hz.exists_halfDisc hflat.1 hflat.2.1 ((T.gluing_isBoundaryEdge_iff _).2 hb)
    exact ⟨j, g, hg, hup, hlow.trans hb, hm, hover⟩

/-- **A multicurve is normal or has a returning arc, up to isotopy.** -/
theorem FlatMulticurve.exists_isNormalWithColour_or_returning (T : IdealTriangulation S)
    (C : S.FlatMulticurve) :
    ∃ α, C.link.IsIsotopic α ∧ α.toTangle.IsPositivelyOrdered ∧
      ((∃ c, T.IsNormalWithColour α.toTangle c) ∨ HasReturningArc α) := by
  obtain ⟨Φ, -, -, -, hiso, hr | ⟨H, hv, hp, hc⟩⟩ :=
    C.exists_motion_isNormalWithColour_or_returning T
  · exact ⟨_, hiso, hr.2.1, .inr hr⟩
  · exact ⟨⟨H.tangle hv, C.link.state⟩,
      hiso.trans _ _ _ (Tangle.Heights.isIsotopic (C.link.map (Φ 1)) H hv), hp, .inl hc⟩

/-- **Normal links span up to returning arcs.** -/
theorem span_normal_sup_eq_top (T : IdealTriangulation S)
    (V : Submodule R (S.MarkedSkeinAlgebra R A))
    (hV : ∀ α h, HasReturningArc α → MarkedSkeinAlgebra.mk R A α h ∈ V) :
    Submodule.span R {x : S.MarkedSkeinAlgebra R A | ∃ α h c,
      α.toTangle.IsPositivelyOrdered ∧ T.IsNormalWithColour α.toTangle c ∧
      x = MarkedSkeinAlgebra.mk R A α h} ⊔ V = ⊤ := by
  refine eq_top_iff.2 (MarkedSkeinAlgebra.span_multicurves_eq_top S R A ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨C, rfl⟩
  obtain ⟨α, hiso, hp, hc⟩ := C.exists_isNormalWithColour_or_returning T
  have h := C.isLink.of_isIsotopic hiso
  show MarkedSkeinAlgebra.mk R A C.link C.isLink ∈ _
  rw [MarkedSkeinAlgebra.mk_eq_of_isIsotopic C.isLink h hiso]
  rcases hc with ⟨c, hc⟩ | hc
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨α, h, c, hp, hc, rfl⟩)
  · exact Submodule.mem_sup_right (hV α h hc)

/-- Every element is one of the span of normal links up to the common kernel of the projection to
the reduced algebra and a map that kills the links with returning arcs. -/
theorem exists_mem_span_normal {K B : Type*} [Semiring B] [SMulZeroClass K B]
    (T : IdealTriangulation S) (φ : R → K) (f : S.MarkedSkeinAlgebra R A →+* B)
    (hf : ∀ (r : R) a, f (r • a) = φ r • f a)
    (hback : ∀ α h, HasReturningArc α → f (MarkedSkeinAlgebra.mk R A α h) = 0)
    (a : S.MarkedSkeinAlgebra R A) :
    ∃ a' ∈ Submodule.span R {x : S.MarkedSkeinAlgebra R A | ∃ α h c,
      α.toTangle.IsPositivelyOrdered ∧ T.IsNormalWithColour α.toTangle c ∧
      x = MarkedSkeinAlgebra.mk R A α h},
      f a' = f a ∧ S.toReducedSkeinAlgebra R A a' = S.toReducedSkeinAlgebra R A a := by
  let V : Submodule R (S.MarkedSkeinAlgebra R A) :=
    { carrier := {v | f v = 0 ∧ S.toReducedSkeinAlgebra R A v = 0}
      add_mem' := fun hv hw => ⟨by rw [map_add, hv.1, hw.1, add_zero],
        by rw [map_add, hv.2, hw.2, add_zero]⟩
      zero_mem' := ⟨map_zero f, map_zero _⟩
      smul_mem' := fun r v hv =>
        ⟨by rw [hf, hv.1, smul_zero], by rw [map_smul, hv.2, smul_zero]⟩ }
  obtain ⟨a', ha', v, hv, rfl⟩ := Submodule.mem_sup.1
    ((span_normal_sup_eq_top T V fun α h hα =>
      ⟨hback α h hα, hα.toReduced_eq_zero h⟩).symm ▸ Submodule.mem_top (x := a))
  exact ⟨a', ha', by rw [map_add, hv.1, add_zero], by rw [map_add, hv.2, add_zero]⟩

end Canon.MarkedSurface

end
