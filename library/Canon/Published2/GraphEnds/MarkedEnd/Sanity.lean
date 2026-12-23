/-
Tests for the ends of ribbon graphs at marked points.
-/
import Canon.Lemmas.CGP.CylinderEndFigure
import Canon.Published2.GraphEnds.MarkedEnd

/-!
# Tests for the ends of ribbon graphs at marked points

* In the cylinder over a surface the vertical bands over marked points end at these points, at the
  bottom and at the top, and they form a ribbon graph which ends at the bottom exactly there.
* The free ends of a ribbon diagram in the cube are ends at the marked points of its boundaries.
* An edge with the opposite framing, an edge of the wrong direction and an edge inside the surface
  do not end at a marked point; a graph without edges does not end at a set of marked points.
-/

namespace Published2.GraphEnds.MarkedEndSanity

open scoped Manifold Topology ContDiff
open BordismB CGP RibbonGraphB Set TopologicalSpace

section Cylinder

variable {C : Type*} (F : ClosedOrientedManifold 2)

/-- The vertical band over a point of the surface `F` with a tangent vector `ξ`, in the cylinder
`[0, 1] × F`: the segment over the point, framed by the vector `ξ` at every height. -/
noncomputable abbrev verticalBand (ξ : TangentBundle (𝓡 2) F.carrier) (s : ℝ) :
    TangentBundle (𝓡∂ (2 + 1)) (BordismB.cylinder F).carrier :=
  ⟨cylinderPoint F s ξ.proj, mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint F s) ξ.proj ξ.2⟩

/-- At every height the point of the cylinder depends smoothly on the point of the surface. -/
private theorem mdifferentiableAt_cylinderPoint (t : ℝ) (x : F.carrier) :
    MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint F t) x := by
  have h1 : ContMDiff (𝓡 2) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun x : F.carrier => (projIcc (0 : ℝ) 1 zero_le_one t, x)) :=
    contMDiff_const.prodMk contMDiff_id
  exact ((cylinderDiffeomorph F).symm.contMDiff.comp h1).mdifferentiableAt (by simp)

/-- The core of a vertical band is differentiable on `[0, 1]`. -/
private theorem mdifferentiableWithinAt_cylinderPoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : F.carrier) : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint F s x)
      (Icc 0 1) t := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun s : ℝ => (projIcc (0 : ℝ) 1 zero_le_one s, x)) (Icc 0 1) :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).prodMk contMDiffOn_const
  exact ((cylinderDiffeomorph F).symm.contMDiff.comp_contMDiffOn h1 t ht).mdifferentiableWithinAt
    (by simp)

/-- The core of a vertical band is transverse to the surfaces of constant height. -/
private theorem transverse {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : F.carrier)
    (w : TangentSpace (𝓡 2) x) :
    (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint F t) x w : EuclideanSpace ℝ (Fin (2 + 1))) ≠
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint F s x) (Icc 0 1) t (1 : ℝ) := by
  intro h
  have hh : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight F) (cylinderPoint F t x) :=
    (contMDiff_cylinderHeight F).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp x hh (mdifferentiableAt_cylinderPoint F t x)
  have h2 := mfderiv_comp_mfderivWithin t hh (mdifferentiableWithinAt_cylinderPoint F ht x)
    ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
  have e1 : cylinderHeight F ∘ cylinderPoint F t = fun _ => t :=
    funext fun y => cylinderHeight_cylinderPoint F ht y
  have e2 := (mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (f := id)
    (f₁ := cylinderHeight F ∘ fun s => cylinderPoint F s x)
    (fun s hs => cylinderHeight_cylinderPoint F hs x) ht).trans
    (mfderivWithin_id ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht))
  rw [e1, mfderiv_const] at h1
  set L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight F) (cylinderPoint F t x)
  have h3 : (0 : ℝ) = L (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint F t) x w) :=
    congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => A w) h1
  have h4 : (1 : ℝ) = L (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint F s x)
      (Icc 0 1) t (1 : ℝ)) := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) (e2.symm.trans h2)
  exact zero_ne_one (h3.trans ((congrArg L h).trans h4.symm))

/-- Real example of the source: in the cylinder over `F` the vertical band over a framed point `ξ`
of `F`, with any colour, ends at the bottom at this framed point; the sign is `+` exactly when the
band is directed upwards. -/
theorem isMarkedEnd_verticalBand_bottom (ξ : TangentBundle (𝓡 2) F.carrier) (V : C) (d : Bool) :
    IsMarkedEnd (BordismB.cylinder F).inEnd (ξ, V, d) (verticalBand F ξ, V, d) false := by
  rw [show (BordismB.cylinder F).inEnd = cylinderPoint F 0 from funext (cylinder_inEnd_eq F)]
  refine ⟨rfl, by cases d <;> simp, ⟨1, one_pos, ?_⟩, transverse F ⟨le_rfl, zero_le_one⟩ ξ.proj⟩
  rw [one_smul]
  rfl

/-- Real example of the source: at the top the sign is `+` exactly when the vertical band is
directed downwards. -/
theorem isMarkedEnd_verticalBand_top (ξ : TangentBundle (𝓡 2) F.carrier) (V : C) (d : Bool) :
    IsMarkedEnd (BordismB.cylinder F).outEnd (ξ, V, !d) (verticalBand F ξ, V, d) true := by
  rw [show (BordismB.cylinder F).outEnd = cylinderPoint F 1 from funext (cylinder_outEnd_eq F)]
  refine ⟨rfl, by cases d <;> simp, ⟨1, one_pos, ?_⟩, transverse F ⟨zero_le_one, le_rfl⟩ ξ.proj⟩
  rw [one_smul]
  rfl

/-- Real example of the source: the vertical bands over the marked points `P` of `F` form a ribbon
graph in the cylinder over `F` which ends, at the bottom, exactly at the marked points `P`. -/
theorem endsAtMarks_verticalBand (P : SurfaceBoundary (𝓡 2) (⊤ : Opens F.carrier) C) :
    EndsAtMarks (BordismB.cylinder F).inEnd P
      (fun a : P.pts => (verticalBand F a.1.1, a.1.2.1, a.1.2.2)) univ ∅ := by
  refine ⟨?_, fun a ha => ⟨(⟨a, ha⟩, false), mem_univ _,
    isMarkedEnd_verticalBand_bottom F a.1 a.2.1 a.2.2⟩, ?_, empty_disjoint _⟩
  · rintro ⟨a, e⟩ -
    rw [(BordismB.cylinder F).boundary_eq]
    have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    cases e
    · exact Or.inl ⟨(Manifold.halfLineMk 0, a.1.1.proj), h0, cylinder_inEnd_eq F _⟩
    · exact Or.inr ⟨(Manifold.halfLineMk 0, a.1.1.proj), h0, cylinder_outEnd_eq F _⟩
  · rintro a s hs ⟨y, hy⟩
    rw [cylinder_inEnd_eq] at hy
    have h0 : (0 : ℝ) = s := (cylinderPoint_inj F ⟨le_rfl, zero_le_one⟩ hs hy).1
    exact ⟨false, h0.symm, mem_univ _, a.1, a.2,
      isMarkedEnd_verticalBand_bottom F a.1.1 a.1.2.1 a.1.2.2⟩

end Cylinder

section Diagram

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Link with the ribbon diagrams in the cube: the free ends of a diagram end at the marked points
of its two boundaries.  A point of the bottom, which is directed upwards or downwards, has the sign
`+` if it is directed upwards; a point of the top has the sign `+` if it is directed downwards. -/
theorem isMarkedEnd_diagram {A B : Boundary C} (T : Diagram A B) {b : Fin T.graph.ribbons × Bool}
    (hb : T.graph.IsFree b) :
    ∃ top, ∃ a ∈ (if top then B else A).pts,
      IsMarkedEnd (J := 𝓘(ℝ, ℝ × ℝ)) (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (fun q : ℝ × ℝ => ((q.1, q.2, level top) : ℝ × ℝ × ℝ))
        (⟨a.1, a.2.1⟩, a.2.2.1, a.2.2.2 != top)
        (fun s => ⟨T.strand b.1 s, T.framing b.1 s⟩, T.colouring.ribbon b.1, T.graph.dir b.1)
        b.2 := by
  obtain ⟨top, a, ha, h1, h2, h3, h4, h5⟩ := T.free_end b hb
  have hf : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, q.2, level top) : ℝ × ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))) a.1 :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const (level top) a.1))
  refine ⟨top, a, ha, h1, ?_, ⟨1, one_pos, ?_⟩, fun w h => ?_⟩
  · show (a.2.2.2 != top) = true ↔ b.2 ≠ T.graph.dir b.1
    rw [h2, RibbonGraphB.upward]
    generalize b.2 = e, T.graph.dir b.1 = d
    cases e <;> cases d <;> cases top <;> decide
  · show (⟨T.strand b.1 (level b.2), T.framing b.1 (level b.2)⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) = _
    rw [h3, h4, one_smul, mfderiv_eq_fderiv, hf.fderiv]
    rfl
  · have hs : level b.2 ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
    have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) (level b.2) hs
    have hd : HasDerivAt (T.strand b.1) (deriv (T.strand b.1) (level b.2)) (level b.2) :=
      ((T.strand_contDiff b.1).differentiable (by simp)).differentiableAt.hasDerivAt
    have h' : (w.1, w.2, (0 : ℝ)) = deriv (T.strand b.1) (level b.2) := by
      have e1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (T.strand b.1) (Icc 0 1) (level b.2) (1 : ℝ) =
          deriv (T.strand b.1) (level b.2) := by
        rw [mfderivWithin_eq_fderivWithin]
        exact hd.hasDerivWithinAt.derivWithin hu
      rw [← e1]
      refine Eq.trans ?_ h
      rw [mfderiv_eq_fderiv, hf.fderiv]
      rfl
    have hx : HasDerivWithinAt (fun s => (T.strand b.1 s).1) 0 (Icc 0 1) (level b.2) :=
      (hasDerivWithinAt_const _ _ a.1.1).congr_of_eventuallyEq (h5.mono fun s hs => hs.1)
        (congrArg Prod.fst h3)
    have hy : HasDerivWithinAt (fun s => (T.strand b.1 s).2.1) 0 (Icc 0 1) (level b.2) :=
      (hasDerivWithinAt_const _ _ a.1.2).congr_of_eventuallyEq (h5.mono fun s hs => hs.2.1)
        (congrArg (fun p => p.2.1) h3)
    have e2 : w.1 = 0 := by
      have := hu.eq_deriv _ ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt _
        hd).hasDerivWithinAt hx
      rwa [← h'] at this
    have e3 : w.2 = 0 := by
      have := hu.eq_deriv _ (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt _ hd).hasDerivWithinAt hy
      rwa [← h'] at this
    have h0 := (T.framing_independent b.1 (level b.2) hs).ne_zero 0
    rw [Matrix.cons_val_zero, ← h', e2, e3] at h0
    exact h0 rfl

end Diagram

section Plane

/-- The plane of height `0` in space. -/
private theorem hasFDerivAt_plane (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))) q :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const (0 : ℝ) q))

/-- Failing example: the vertical segment over the origin of a plane, framed by `(1, 0, 0)`, does
not end at the origin with the opposite tangent vector `(-1, 0)`. -/
theorem not_isMarkedEnd_of_framing :
    ¬ IsMarkedEnd (J := 𝓘(ℝ, ℝ × ℝ)) (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ))
      (⟨((0, 0) : ℝ × ℝ), ((-1, 0) : ℝ × ℝ)⟩, (), true)
      (fun s => ⟨((0, 0, s) : ℝ × ℝ × ℝ), ((1, 0, 0) : ℝ × ℝ × ℝ)⟩, (), true) false := by
  rintro ⟨-, -, ⟨c, hc, h⟩, -⟩
  rw [mfderiv_eq_fderiv, (hasFDerivAt_plane _).fderiv] at h
  have h1 : (1 : ℝ) = c * -1 := congrArg
    (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) => (z.2 : ℝ × ℝ × ℝ).1) h
  linarith

/-- Failing example: an edge directed away from its end does not end at a marked point with the
sign `-`. -/
theorem not_isMarkedEnd_of_sign :
    ¬ IsMarkedEnd (J := 𝓘(ℝ, ℝ × ℝ)) (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ))
      (⟨((0, 0) : ℝ × ℝ), ((1, 0) : ℝ × ℝ)⟩, (), false)
      (fun s => ⟨((0, 0, s) : ℝ × ℝ × ℝ), ((1, 0, 0) : ℝ × ℝ × ℝ)⟩, (), true) false := by
  rintro ⟨-, h, -⟩
  simp at h

/-- Failing example: an edge whose core runs inside the surface does not end at a marked point. -/
theorem not_isMarkedEnd_of_tangent :
    ¬ IsMarkedEnd (J := 𝓘(ℝ, ℝ × ℝ)) (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ))
      (⟨((0, 0) : ℝ × ℝ), ((1, 0) : ℝ × ℝ)⟩, (), true)
      (fun s => ⟨((0, s, 0) : ℝ × ℝ × ℝ), ((1, 0, 0) : ℝ × ℝ × ℝ)⟩, (), true) false := by
  rintro ⟨-, -, -, h⟩
  have hs : level false ∈ Icc (0 : ℝ) 1 := by simp [level]
  have hc : HasDerivAt (fun s : ℝ => ((0, s, 0) : ℝ × ℝ × ℝ)) (0, 1, 0) (level false) :=
    (hasDerivAt_const (level false) (0 : ℝ)).prodMk
      ((hasDerivAt_id (level false)).prodMk (hasDerivAt_const (level false) (0 : ℝ)))
  refine h ((0, 1) : ℝ × ℝ) ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_plane _).fderiv, mfderivWithin_eq_fderivWithin]
  exact (hc.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hs)).symm

/-- Failing example: a graph without edges does not end at a non-empty set of marked points. -/
theorem not_endsAtMarks_of_isEmpty {C : Type*} (F : ClosedOrientedManifold 2)
    (P : SurfaceBoundary (𝓡 2) (⊤ : Opens F.carrier) C) (hP : P.pts.Nonempty)
    (b : Empty → (ℝ → TangentBundle (𝓡∂ (2 + 1)) (BordismB.cylinder F).carrier) × C × Bool)
    (K : Set (BordismB.cylinder F).carrier) :
    ¬ EndsAtMarks (BordismB.cylinder F).inEnd P b univ K := by
  rintro ⟨-, h, -⟩
  obtain ⟨a, ha⟩ := hP
  obtain ⟨⟨i, -⟩, -⟩ := h a ha
  exact i.elim

end Plane

end Published2.GraphEnds.MarkedEndSanity
