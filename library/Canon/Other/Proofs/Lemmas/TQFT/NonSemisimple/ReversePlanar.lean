import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReverseCobordism
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# Planar cobordisms read backwards through a mirror of space

A map of space that reverses the orientation, keeps the plane and the half space above and takes
the field to the left of a vector of the plane to the field to the right makes a planar cobordism
read backwards planar again, with the same arcs running the other way.

## Main results

* `Canon.DecoratedCobordism.IsPlanarIn.reverseWith_comp`
* `Canon.DecoratedCobordism.exists_strand_reverseWith_comp`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
  {D : Set E3} {ι : M.Carrier → E3}

/-- The velocities of a planar graph lie in the plane. -/
theorem IsPlanarIn.velocity_apply_one (h : M.IsPlanarIn D ι) (e : M.graph.Strand) {t : ℝ}
    (ht : t ∈ M.graph.domain e) :
    differential (collarModel 2) (𝓡 3) ι (M.graph.curve e t) (M.graph.velocity e t) 1 = 0 := by
  have hu : UniqueDiffOn ℝ (M.graph.domain e) := by
    rcases e with e | e
    · exact uniqueDiffOn_univ
    · exact uniqueDiffOn_Icc one_pos
  have hc := mfderiv_comp_mfderivWithin t ((h.1 _).mdifferentiableAt (by simp))
    (M.graph.mdifferentiableWithinAt_curve e ht) (hu t ht).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hc
  have hd : DifferentiableWithinAt ℝ (ι ∘ M.graph.curve e) (M.graph.domain e) t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1
      (((h.1 _).mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt t
        (M.graph.mdifferentiableWithinAt_curve e ht))
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t
    hd.hasDerivWithinAt
  have h0 : HasDerivWithinAt (fun _ ↦ (0 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
        (derivWithin (ι ∘ M.graph.curve e) (M.graph.domain e) t)) (M.graph.domain e) t :=
    h1.congr (fun s hs ↦ ((h.2.2.2.2.2.1 _ (Or.inl (mem_iUnion.2 ⟨e, s, hs, rfl⟩))).1).symm)
      ((h.2.2.2.2.2.1 _ (Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))).1).symm
  have he := (h0.derivWithin (hu t ht)).symm.trans (by simp : _ = (0 : ℝ))
  rw [← fderivWithin_derivWithin] at he
  have h' : fderivWithin ℝ (ι ∘ M.graph.curve e) (M.graph.domain e) t 1 =
      differential (collarModel 2) (𝓡 3) ι (M.graph.curve e t) (M.graph.velocity e t) :=
    DFunLike.congr_fun hc (1 : ℝ)
  rw [← h']
  exact he

variable {Θ : E3 → E3}

theorem differential_comp_planar (hM : M.IsPlanarIn D ι)
    (hs : ∀ y ∈ D, ContDiffAt ℝ ∞ Θ y) (p : M.Carrier)
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (𝓡 3) (Θ ∘ ι) p v =
      fderiv ℝ Θ (ι p) (differential (collarModel 2) (𝓡 3) ι p v) := by
  have hy := hs _ (hM.2.2.2.2.1.subset ⟨p, rfl⟩)
  rw [differential_comp (g := Θ) (hy.contMDiffAt.mdifferentiableAt (by simp))
    (hM.1.mdifferentiableAt (by simp)), Skein.Closure.differential_eq_fderiv]
  rfl

variable {rev : Fin M.graph.numCoupons → CouponLabel (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r))}
  (hb : ∀ c, (rev c).bottom = (M.graph.label c).top)
  (ht : ∀ c, (rev c).top = (M.graph.label c).bottom)
  (h : ∀ x : M.Carrier, Disjoint (connectedComponent x) M.bordism.outBoundary →
    ∃ i, CategoryTheory.Projective (M.graph.edgeColour i) ∧
      (M.graph.edge i 0).proj ∈ connectedComponent x)

/-- A planar cobordism followed by a mirror of space and read backwards is planar. -/
theorem IsPlanarIn.reverseWith_comp (hM : M.IsPlanarIn D ι)
    (hs : ∀ y ∈ D, ContDiffAt ℝ ∞ Θ y) (hinj : InjOn Θ D)
    (hd : ∀ y ∈ D, Injective (fderiv ℝ Θ y))
    (ho : ∀ y ∈ D, PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) Θ y)
    (hplane : ∀ y ∈ D, y 1 = 0 → 0 < y 2 → Θ y 1 = 0 ∧ 0 < Θ y 2 ∧
      ∀ w : E3, w 1 = 0 → fderiv ℝ Θ y (planeFraming w) = -planeFraming (fderiv ℝ Θ y w))
    (hlow : ∀ y ∈ D, Θ y 2 ≤ 0 → y 2 ≤ 0) :
    (M.reverseWith rev hb ht h).IsPlanarIn (Θ '' D) (Θ ∘ ι) := by
  have hmem : ∀ p, ι p ∈ D := fun p ↦ hM.2.2.2.2.1.subset ⟨p, rfl⟩
  refine ⟨fun p ↦ (hs _ (hmem p)).contMDiffAt.comp p (hM.1 p),
    fun p q e ↦ hM.2.1 (hinj (hmem p) (hmem q) e), fun p v w e ↦ ?_, fun p ↦ ?_, ?_, fun x hx ↦ ?_,
    fun e t ht' ↦ ?_, fun p q γ hp hq hγ ↦ ?_⟩
  · exact hM.2.2.1 p (hd _ (hmem p) ((differential_comp_planar hM hs p v).symm.trans
      (e.trans (differential_comp_planar hM hs p w))))
  · refine preservesOrientationAt_neg_left_iff.2 ?_
    exact PreservesOrientationAt.comp (g := Θ) (o' := standardOrientation 3)
      (ho _ (hmem p)) (hM.2.2.2.1 p) ((hs _ (hmem p)).contMDiffAt.mdifferentiableAt (by simp))
      (hM.1.mdifferentiableAt (by simp))
  · exact (range_comp Θ ι).trans (congrArg (Θ '' ·) hM.2.2.2.2.1)
  · have hx' : x ∈ M.graph.image := EmbeddedRibbonGraph.image_reverseWith rev hb ht ▸ hx
    obtain ⟨h1, h2⟩ := hM.2.2.2.2.2.1 x hx'
    exact ⟨(hplane _ (hmem x) h1 h2).1, (hplane _ (hmem x) h1 h2).2.1⟩
  · obtain ⟨t', hmem', hband, hvel⟩ :=
      EmbeddedRibbonGraph.exists_time_reverseWith rev hb ht e ht'
    obtain ⟨a, ha, he⟩ := hM.2.2.2.2.2.2.1 e t' hmem'
    have hcurve : (M.graph.reverseWith rev hb ht).curve e t = M.graph.curve e t' :=
      congrArg (fun q ↦ q.proj) hband
    obtain ⟨h1, h2⟩ := hM.2.2.2.2.2.1 _ (Or.inl (mem_iUnion.2 ⟨e, t', hmem', rfl⟩))
    refine ⟨a, ha, ?_⟩
    show differential (collarModel 2) (𝓡 3) (Θ ∘ ι)
        ((M.graph.reverseWith rev hb ht).curve e t)
        ((M.graph.reverseWith rev hb ht).band e t).2 =
      a • planeFraming (differential (collarModel 2) (𝓡 3) (Θ ∘ ι)
        ((M.graph.reverseWith rev hb ht).curve e t)
        ((M.graph.reverseWith rev hb ht).velocity e t))
    rw [hcurve, hvel, show ((M.graph.reverseWith rev hb ht).band e t).2 =
        (M.graph.band e t').2 from congrArg (fun q : TangentBundle (collarModel 2) M.Carrier ↦
          (q.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) hband,
      differential_comp_planar hM hs]
    refine (differential_comp_planar hM hs _ _).trans ((congrArg (fderiv ℝ Θ _) he).trans ?_)
    rw [map_smul, (hplane _ (hmem _) h1 h2).2.2 _ (hM.velocity_apply_one e hmem')]
    refine congrArg (a • ·) (Eq.trans ?_ (congrArg planeFraming
      ((congrArg (fderiv ℝ Θ _) (map_neg _ _)).trans (map_neg _ _))).symm)
    ext i
    fin_cases i <;> simp [planeFraming]
  · have hbase : ∀ {x}, x ∈ (M.reverseWith rev hb ht h).basePoints → x ∈ M.basePoints :=
      fun hx ↦ M.reverse_basePoints.subset hx
    refine (RelativeCohomologyOne.pathValue_map _ _ γ hp hq M.omega).trans ?_
    exact hM.2.2.2.2.2.2.2 _ _ _ (hbase hp) (hbase hq) fun s ↦ hlow _ (hmem _) (hγ s)

/-- The strands seen in the mirror and read backwards. -/
theorem exists_strand_reverseWith_comp (hM : M.IsPlanarIn D ι)
    (hs : ∀ y ∈ D, ContDiffAt ℝ ∞ Θ y)
    {q : UnrolledWeightModule r × TangentBundle (𝓡 3) E3 × Set E3}
    (hq : q ∈ (M.reverseWith rev hb ht h).graph.strandsAlong (𝓡 3) (Θ ∘ ι) univ) :
    ∃ q₀ ∈ M.graph.strandsAlong (𝓡 3) ι univ, q.1 = q₀.1 ∧ q.2.1.proj = Θ q₀.2.1.proj ∧
      ∀ v ∈ q₀.2.2, -(fderiv ℝ Θ q₀.2.1.proj v) ∈ q.2.2 := by
  obtain ⟨e, t, ht', -, rfl⟩ := hq
  obtain ⟨t', hmem, hband, hvel⟩ := EmbeddedRibbonGraph.exists_time_reverseWith rev hb ht e ht'
  have hcurve : (M.graph.reverseWith rev hb ht).curve e t = M.graph.curve e t' :=
    congrArg (fun q ↦ q.proj) hband
  refine ⟨_, ⟨e, t', hmem, mem_univ _, rfl⟩, rfl, congrArg (Θ ∘ ι) hcurve, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a, ha, ?_⟩
  show a • differential (collarModel 2) (𝓡 3) (Θ ∘ ι)
      ((M.graph.reverseWith rev hb ht).curve e t)
      ((M.graph.reverseWith rev hb ht).velocity e t) =
    -(fderiv ℝ Θ (ι (M.graph.curve e t'))
      (a • differential (collarModel 2) (𝓡 3) ι (M.graph.curve e t') (M.graph.velocity e t')))
  rw [hcurve, hvel, differential_comp_planar hM hs, map_smul, ← smul_neg]
  exact congrArg (a • ·) ((congrArg (fderiv ℝ Θ _) (map_neg _ _)).trans (map_neg _ _))

end Canon.DecoratedCobordism

end
