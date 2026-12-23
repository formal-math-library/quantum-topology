import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.StackedCircles
import Canon.Other.Proofs.Lemmas.Manifold.DrawnCircleMeridian
import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Loop.WindingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Draws
import Canon.Other.Proofs.QuantumInvariant.CGP.Presentation
import Canon.Other.Proofs.QuantumInvariant.KirbyColouredValue

/-!
# The sphere with a coloured unknot, drawn by a minimum and a maximum

The circle drawn by a minimum and a maximum, pushed into the sphere, with the class that takes a
given value on its meridians, is a triple presented by that diagram without surgery. When the
colour is typical the diagram is computable and its renormalised value is `d(α)`.

## Main results

* `Canon.RibbonGraphExamples.presents_circleTriple`
* `Canon.RibbonGraphExamples.isProjectiveRenormalizedValue_circle`
-/

noncomputable section

open Set Real CategoryTheory MonoidalCategory Canon.SlicedTangle
open scoped Manifold ContDiff

namespace Canon.RibbonGraphExamples

/-! ### The circle in space and in the sphere -/

lemma periodic_circleBand : Function.Periodic circleBand 1 :=
  isFramedLinkBand_circle.periodic (0 : Fin 1)

/-- An injective linear map keeps two vectors independent. -/
lemma linearIndependent_pair_map {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : Function.Injective L) {x y : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![x, y]) : LinearIndependent ℝ ![L x, L y] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  exact fun a b e => h a b (hL (by simpa using e))

/-- The framed circle pushed into the sphere. -/
def sphereBand (t : ℝ) : TangentBundle (𝓡 3) SphereThree :=
  tangentMap (𝓡 3) (𝓡 3) toSphereThree (circleBand t)

lemma curveVelocity_sphereCircle (t : ℝ) :
    curveVelocity (𝓡 3) sphereCircle t =
      mfderiv (𝓡 3) (𝓡 3) toSphereThree (circleCurve t)
        (curveVelocity (𝓡 3) circleCurve t) := by
  exact DFunLike.congr_fun (mfderiv_comp t
    (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    ((contMDiff_iff_contDiff.2 contDiff_circleCurve).mdifferentiableAt (by simp))) (1 : ℝ)

lemma isFramedLinkBand_sphereBand : IsFramedLinkBand (n := 1) fun _ => sphereBand where
  smooth _ := (contMDiff_toSphereThree.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (isFramedLinkBand_circle.smooth (0 : Fin 1))
  periodic _ t := congrArg (tangentMap (𝓡 3) (𝓡 3) toSphereThree) (periodic_circleBand t)
  injective i j s t h := ⟨Subsingleton.elim i j, circleCurve_injective (toSphereThree_injective h)⟩
  independent _ t := by
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![curveVelocity (𝓡 3) sphereCircle t,
        mfderiv (𝓡 3) (𝓡 3) toSphereThree (circleCurve t) (circleBand t).2]
    rw [curveVelocity_sphereCircle]
    exact linearIndependent_pair_map (mfderiv_toSphereThree_injective (circleCurve t))
      (isFramedLinkBand_circle.independent (0 : Fin 1) t)

variable {r : ℕ} [r.AtLeastTwo]

/-- A graph of one closed strand and no coupon. -/
def loopGraph {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (b : ℝ → TangentBundle (𝓡 3) M)
    (hb : IsFramedLinkBand fun _ : Fin 1 => b) (U : UnrolledWeightModule r) :
    EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) M where
  numLoops := 1
  numEdges := 0
  numCoupons := 0
  numEnds := 0
  loop _ := b
  edge := Fin.elim0
  coupon := Fin.elim0
  loopColour _ := U
  edgeColour := Fin.elim0
  label := Fin.elim0
  endpoint := Equiv.equivOfIsEmpty _ _
  isFramedLinkBand := hb
  smooth_edge i := i.elim0
  independent_edge i := i.elim0
  smooth_coupon i := i.elim0
  immersed_coupon i := i.elim0
  injOn_edge p := p.1.elim0
  injOn_coupon p := p.1.elim0
  loop_ne_edge _ j := j.elim0
  loop_notMem_coupon _ _ c := c.elim0
  edge_notMem_coupon i := i.elim0
  end_notMem_coupon i := i.elim0
  attached i := i.elim0

/-- The coloured circle in space, framed parallel to the plane. -/
def planeGraph (U : UnrolledWeightModule r) :=
  loopGraph circleBand isFramedLinkBand_circle U

/-- The coloured circle in the sphere. -/
def sphereGraph (U : UnrolledWeightModule r) :=
  loopGraph sphereBand isFramedLinkBand_sphereBand U

lemma image_sphereGraph (U : UnrolledWeightModule r) :
    (sphereGraph U).image = range sphereCircle := by
  refine Set.ext fun q => ⟨?_, ?_⟩
  · rintro (h | h)
    · obtain ⟨e, t, -, rfl⟩ := mem_iUnion.1 h
      rcases e with e | e
      · exact mem_range_self t
      · exact e.elim0
    · obtain ⟨c, -⟩ := mem_iUnion.1 h
      exact c.elim0
  · rintro ⟨t, rfl⟩
    exact Or.inl (mem_iUnion.2 ⟨.inl (0 : Fin 1), t, mem_univ _, rfl⟩)

lemma sphereEquation_ne_zero {U : UnrolledWeightModule r} (q : ↥(sphereGraph U).imageᶜ) :
    sphereEquation q.1 ≠ 0 := fun h =>
  q.2 ((image_sphereGraph U).ge ((sphereEquation_eq_zero_iff _).1 h))

/-- The angle round the circle in the sphere. -/
def sphereAngle (U : UnrolledWeightModule r) : C(↥(sphereGraph U).imageᶜ, Circle) :=
  ⟨fun q => ⟨sphereEquation q.1 / (‖sphereEquation q.1‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by simp [sphereEquation_ne_zero q])⟩,
    Continuous.subtype_mk ((continuous_sphereEquation.comp continuous_subtype_val).div₀
      (Complex.continuous_ofReal.comp (continuous_norm.comp
        (continuous_sphereEquation.comp continuous_subtype_val)))
      fun q => by simp [sphereEquation_ne_zero q]) _⟩

/-- The sphere with the coloured circle and the class of value `g` on its meridians. -/
def circleTriple (U : UnrolledWeightModule r) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ColouredTriple r where
  manifold := GreatCircle.sphereManifold
  graph := sphereGraph U
  isClosed := rfl
  omega := (GreatCircle.circleClass g).comp (singularHomologyMap 1 (sphereAngle U))

/-- The class has the value `g` on every meridian of the circle. -/
theorem omega_meridian (U : UnrolledWeightModule r) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {γ : C(Circle, ↥(circleTriple U g).graph.imageᶜ)}
    (h : IsMeridianLoop (ManifoldOrientation.sphere 3) (sphereGraph U).image sphereCircle univ γ) :
    (circleTriple U g).omega (loopHomologyClass γ) = g := by
  show GreatCircle.circleClass g (singularHomologyMap 1 (sphereAngle U) (loopHomologyClass γ)) = g
  rw [class_of_hasLogShift (sphereAngle U)
    (hasLogShift_sphereEquation (image_sphereGraph U) h) (fun _ => rfl),
    GreatCircle.circleClass_turn]

/-- The triple is compatible when the colour has the degree of the class. -/
theorem isCompatible_circleTriple {U : UnrolledWeightModule r}
    {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (h : UnrolledWeightModule.weightDegree g U) :
    (circleTriple U g).IsCompatible := fun e γ hγ => by
  rcases e with e | e
  · rw [omega_meridian U g hγ]
    exact h
  · exact e.elim0

/-! ### The diagram -/

/-- A minimum under a maximum. -/
def circleWord : SlicedTangle Unit (NoCoupon Unit) [] [] :=
  ⟨[⟨[], .cup ((), true), []⟩, ⟨[], .cap ((), true), []⟩], rfl, rfl, rfl⟩

/-- The diagram of the coloured circle, without surgery component. -/
def circleDiagram (U : UnrolledWeightModule r) : SurgeryRibbonDiagram r :=
  ⟨0, circleWord.colourStrands fun _ => Sum.inr U, fun j => j.elim0⟩

lemma pieces_circleDiagram (U : UnrolledWeightModule r) : (circleDiagram U).diagram.pieces =
    [((Sum.inr U : Fin 0 ⊕ UnrolledWeightModule r), fun t => cupCurve 0 1 (1 - t)),
      (Sum.inr U, capCurve 1 1)] := by
  simp [circleDiagram, circleWord, SlicedTangle.colourStrands, Slice.colourStrands,
    Generator.colourStrands, SlicedTangle.pieces, Slice.pieces, Generator.pieces, orientPiece,
    TangleEnd.flip, List.mapIdx_cons]

lemma velocity_planeGraph (U : UnrolledWeightModule r) (i : Fin (planeGraph U).numLoops) (t : ℝ) :
    (planeGraph U).velocity (.inl i) t = deriv circleCurve t := by
  show mfderivWithin 𝓘(ℝ) (𝓡 3) circleCurve univ t (1 : ℝ) = _
  exact mfderivWithin_eq_deriv (contDiff_circleCurve.differentiable (by simp))
    uniqueDiffWithinAt_univ

lemma strand_planeGraph (U : UnrolledWeightModule r) (i : Fin (planeGraph U).numLoops) (t : ℝ) :
    Prod.map (Sum.inr : UnrolledWeightModule r → Fin 0 ⊕ UnrolledWeightModule r) _root_.id
      ((planeGraph U).strandColour (.inl i), (planeGraph U).curve (.inl i) t,
        directionOf ((planeGraph U).velocity (.inl i) t)) =
      (Sum.inr U, circleCurve t, directionOf (deriv circleCurve t)) := by
  rw [velocity_planeGraph]
  rfl

lemma mem_drawnStrands_planeGraph (U : UnrolledWeightModule r) (t : ℝ) :
    ((Sum.inr U : Fin 0 ⊕ UnrolledWeightModule r), circleCurve t,
        directionOf (deriv circleCurve t)) ∈
      Prod.map Sum.inr _root_.id '' (planeGraph U).drawnStrands :=
  ⟨_, ⟨.inl ⟨0, Nat.one_pos⟩, t, mem_univ _, rfl⟩, strand_planeGraph U _ t⟩

/-- The diagram draws the coloured circle. -/
theorem drawnStrands_circleDiagram (U : UnrolledWeightModule r) :
    (circleDiagram U).diagram.drawnStrands =
      Prod.map Sum.inr _root_.id '' (planeGraph U).drawnStrands := by
  have hp : Function.Periodic (deriv circleCurve) 1 := fun u => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f u) (funext periodic_circleCurve)
  have hcap : ∀ v, capCurve 1 1 v = circleCurve ((0 + v) / 2) := fun v => by
    rw [zero_add]
    exact cap_eq v
  rw [SlicedTangle.drawnStrands, pieces_circleDiagram]
  refine Set.ext fun q => ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, u, -, rfl⟩
    rcases List.mem_cons.1 hγ with rfl | hγ'
    · dsimp only
      rw [cup_eq, direction_reparam u cup_eq]
      exact mem_drawnStrands_planeGraph U _
    · obtain rfl := List.mem_singleton.1 hγ'
      dsimp only
      rw [hcap, direction_reparam u hcap]
      exact mem_drawnStrands_planeGraph U _
  · rintro ⟨_, ⟨e | e, t, -, rfl⟩, rfl⟩
    swap; · exact e.elim0
    have hd : deriv circleCurve (Int.fract t) = deriv circleCurve t := by
      have := hp.sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one, Int.self_sub_floor] at this
    have hc : circleCurve (Int.fract t) = circleCurve t := by
      have := periodic_circleCurve.sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one, Int.self_sub_floor] at this
    have h0 := Int.fract_nonneg t
    have h1 := Int.fract_lt_one t
    refine Eq.mpr (congrArg (fun x => x ∈ _) (strand_planeGraph U e t)) ?_
    rw [← hc, ← hd]
    rcases le_total (Int.fract t) (1 / 2) with h | h
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        2 * Int.fract t, ⟨by linarith, by linarith⟩, ?_⟩
      have he : (0 + 2 * Int.fract t) / 2 = Int.fract t := by ring
      dsimp only
      rw [hcap, direction_reparam _ hcap, he]
      rfl
    · refine ⟨_, List.mem_cons_self, 2 * Int.fract t - 1, ⟨by linarith, by linarith⟩, ?_⟩
      have he : (1 + (2 * Int.fract t - 1)) / 2 = Int.fract t := by ring
      dsimp only
      rw [cup_eq, direction_reparam _ cup_eq, he]
      rfl

/-- The diagram depicts the coloured circle. -/
theorem depicts_circleDiagram (U : UnrolledWeightModule r) :
    (circleDiagram U).Depicts SurgeryExamples.emptyLink (Equiv.refl (Fin 0)) (planeGraph U) := by
  refine SurgeryRibbonDiagram.Draws.depicts ⟨rfl, ?_, fun i => i.elim0, ?_, ?_⟩
  · rintro (e | e) t -
    · exact (congrArg planeFraming (velocity_planeGraph U e t)).symm
    · exact e.elim0
  · rw [drawnStrands_circleDiagram]
    refine union_eq_right.2 ?_
    rintro q ⟨i, -⟩
    exact i.elim0
  · refine Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨c, -⟩, -⟩
      exact c.elim0
    · rintro ⟨k, x, hx, hg, -⟩
      rcases k with _ | _ | k
      · cases hx; cases hg
      · cases hx; cases hg
      · cases hx

/-- The diagram presents the triple, with no surgery. -/
theorem presents_circleTriple (U : UnrolledWeightModule r)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (g₀ : Fin 0 → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (circleDiagram U).Presents (circleTriple U g) g₀ SurgeryExamples.emptyLink := by
  refine ⟨Equiv.refl (Fin 0), planeGraph U, fun i => i.elim0, _root_.id,
    fun i => i.elim0, depicts_circleDiagram U,
    ⟨Link.isOpenTubeFamily_of_numComponents_eq_zero rfl _, fun i => i.elim0⟩,
    Link.isSurgeryGluing_id_of_numComponents_eq_zero rfl _ _, ?_, fun i => i.elim0⟩
  · refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun i => i.elim0,
      fun c => c.elim0, fun c => c.elim0, fun i => ?_, fun i => i.elim0⟩
    refine ⟨CircleReparam.id, fun p => sphereBand p.2, ⟨fun t _ => rfl,
      ((isFramedLinkBand_sphereBand.smooth (0 : Fin 1)).comp
        (contMDiff_iff_contDiff.2 contDiff_snd)).contMDiffOn,
      fun u _ t _ => ⟨rfl, ?_⟩, fun t _ => ⟨rfl, rfl⟩, fun u _ t h => h.elim⟩,
      fun u t => congrArg (tangentMap (𝓡 3) (𝓡 3) toSphereThree) (periodic_circleBand t)⟩
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![mfderivWithin 𝓘(ℝ) (𝓡 3) sphereCircle univ t (1 : ℝ), _]
    rw [mfderivWithin_univ]
    exact isFramedLinkBand_sphereBand.independent (0 : Fin 1) t

open UnrolledWeightModule

/-- A typical colour makes the presentation computable. -/
theorem isComputable_circleTriple {α : ℂ} (hα : α ∈ typicalParameters r)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (g₀ : Fin 0 → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (circleDiagram (highestWeightModule r α)).IsComputable
      (circleTriple (highestWeightModule r α) g) g₀ :=
  ⟨⟨_, presents_circleTriple _ _ _⟩,
    Or.inr ⟨rfl, .inl (0 : Fin 1), projective_of_iso_typical hα (Iso.refl _)⟩⟩

/-- The coloured circle has the value `d(α)`. -/
theorem isProjectiveRenormalizedValue_circle {α : ℂ} (hα : α ∈ typicalParameters r)
    (c : Fin 0 → UnrolledWeightModule r) :
    IsProjectiveRenormalizedValue r ((circleDiagram (highestWeightModule r α)).colour c)
      (modifiedDim r α) := by
  refine ⟨projectiveTrace r, isModifiedTrace_projectiveTrace,
    fun β hβ h => projectiveTrace_highestWeightModule hβ h, highestWeightModule r α,
    projective_of_iso_typical hα (Iso.refl _), SlicedTangle.id [(highestWeightModule r α, true)],
    Relation.EqvGen.refl _, ?_⟩
  rw [show cutEndomorphism (SlicedTangle.id [(highestWeightModule r α, true)]) = 𝟙 _ from by
    change (ρ_ _).inv ≫ 𝟙 (_ ⊗ 𝟙_ (UnrolledWeightModule r)) ≫ (ρ_ _).hom = _
    rw [Category.id_comp]
    exact (ρ_ _).inv_hom_id]
  exact (projectiveTrace_highestWeightModule hα _).symm

end Canon.RibbonGraphExamples

end
