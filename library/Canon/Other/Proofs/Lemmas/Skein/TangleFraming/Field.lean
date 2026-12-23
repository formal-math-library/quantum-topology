import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Twist.CrossField
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Twist.Coordinates
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Twist.Fields
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.GeneralFamily
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Windows
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Horizontal normals along a tangle with immersed shadow

On an oriented surface a tangle with immersed shadow carries, up to the ends of its arcs, a smooth
horizontal field transverse to its shadow: the horizontal part of the cross product of its
velocity with the vertical vector.
-/

noncomputable section

open Set Filter Bundle Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- The thickening has dimension three. -/
lemma finrank_thickening : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_self]

/-- The times of a component have unique derivatives. -/
lemma uniqueDiffOn_times {n m : ℕ} (k : Fin n ⊕ Fin m) : UniqueDiffOn ℝ (times k) := by
  cases k
  exacts [uniqueDiffOn_univ, uniqueDiffOn_Icc zero_lt_one]

/-- The velocity of a component at one of its times, taken within them. -/
def Tangle.compVelocity (T : Tangle F) (k : Fin T.numLoops ⊕ Fin T.numArcs) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderivWithin 𝓘(ℝ) thickeningModel (fun u => (T.compPath k u).proj) (times k) t (1 : ℝ)

namespace Tangle

variable (T) in
/-- A component is smooth at its times. -/
lemma contMDiffOn_compPath (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (T.compPath k) (times k) := by
  rcases k with i | i
  exacts [(T.isTangleBand.loops.smooth i).contMDiffOn, T.isTangleBand.smooth i]

variable (T) in
/-- The curve of a component is smooth at its times. -/
lemma contMDiffOn_compCurve (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun u => (T.compPath k u).proj) (times k) :=
  (Bundle.contMDiff_proj _).comp_contMDiffOn (T.contMDiffOn_compPath k)

variable (T) in
/-- The velocities of a component form a smooth field along it. -/
lemma contMDiffOn_compVelocity (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨(T.compPath k t).proj, T.compVelocity k t⟩ : FramedPoint F)) (times k) := by
  have hone : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ fun t : ℝ => atPoint 𝓘(ℝ) t (1 : ℝ) := fun t =>
    Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_id, by simpa using contMDiffAt_const⟩
  exact ((T.contMDiffOn_compCurve k).contMDiffOn_tangentMapWithin (by simp)
    (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_times k))).comp hone.contMDiffOn fun t ht => ht

variable (T) in
/-- The framing is nowhere tangent, the velocity being taken within the times. -/
lemma linearIndependent_compVelocity (k : Fin T.numLoops ⊕ Fin T.numArcs) {t : ℝ}
    (ht : t ∈ times k) :
    LinearIndependent ℝ ![T.compVelocity k t, (T.compPath k t).vector] := by
  rcases k with i | i
  · have := T.isTangleBand.loops.independent i t
    rw [compVelocity, show times (Sum.inl i : Fin T.numLoops ⊕ Fin T.numArcs) = univ from rfl,
      mfderivWithin_univ]
    exact this
  · exact T.isTangleBand.independent i t ht

/-- Where the shadow is immersed, the velocities have non-zero horizontal parts. -/
lemma HasImmersedShadow.compVelocity_fst_ne_zero (hT : T.HasImmersedShadow)
    {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ} (ht : t ∈ times k) :
    (T.compVelocity k t).1 ≠ 0 := by
  have hc := T.contMDiffOn_compCurve k
  rcases k with i | i
  · rw [show times (Sum.inl i : Fin T.numLoops ⊕ Fin T.numArcs) = univ from rfl,
      contMDiffOn_univ] at hc
    rw [compVelocity, show times (Sum.inl i : Fin T.numLoops ⊕ Fin T.numArcs) = univ from rfl,
      mfderivWithin_univ]
    have e := curveVelocity_prodMk_fst (t := t)
      ((contMDiff_fst.comp hc).mdifferentiableAt (by simp))
      ((contMDiff_snd.comp hc).mdifferentiableAt (by simp))
    exact fun h0 => hT.loop i t (e.symm.trans h0)
  · have e := arcVelocity_prodMk_fst (t := t) ht
      ((contMDiff_fst.comp_contMDiffOn hc t ht).mdifferentiableWithinAt (by simp))
      ((contMDiff_snd.comp_contMDiffOn hc t ht).mdifferentiableWithinAt (by simp))
    exact fun h0 => hT.arc i t ht (e.symm.trans h0)

/-- Velocity, vertical vector and a horizontal vector off the shadow span. -/
lemma spaceVolume_ne_zero {v : EuclideanSpace ℝ (Fin 2) × ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![v.1, u]) :
    spaceVolume finrank_thickening ![v, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)), (u, 0)] ≠ 0 := by
  have hli : LinearIndependent ℝ
      ![v, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)), (u, 0)] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fin.sum_univ_three] at hg
    have h1 := congrArg Prod.fst hg
    have h2 := congrArg Prod.snd hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_zero, add_zero] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, mul_one, mul_zero,
      add_zero] at h2
    obtain ⟨a, b⟩ := LinearIndependent.pair_iff.1 h _ _ h1
    rw [a, zero_mul, zero_add] at h2
    intro j
    fin_cases j
    exacts [a, h2, b]
  exact ((finBasisOfFinrankEq ℝ _ finrank_thickening).is_basis_iff_det.1
    ⟨hli, hli.span_eq_top_of_card_eq_finrank (by simp)⟩).ne_zero

variable [T2Space F] [SecondCountableTopology F]

/-- A tangle with immersed shadow on an oriented surface has a smooth horizontal field along its
components, transverse to the shadow and periodic on the loops. -/
theorem HasImmersedShadow.exists_normal (hT : T.HasImmersedShadow)
    (o : ManifoldOrientation (𝓡∂ 2) F) :
    ∃ ν : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ k, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
        (fun t => (⟨(T.compPath k t).proj, (ν k t, (0 : ℝ))⟩ : FramedPoint F)) (times k)) ∧
      (∀ k, ∀ t ∈ times k, LinearIndependent ℝ ![(T.compVelocity k t).1, ν k t]) ∧
      ∀ i t, ν (.inl i) (t + 1) = ν (.inl i) t := by
  obtain ⟨K, hK⟩ := exists_isCrossField (J := thickeningModel) (M := F × ℝ) finrank_thickening
    (o.prod ManifoldOrientation.real)
  let w : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun k t =>
    K (T.compPath k t).proj (T.compVelocity k t) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
  refine ⟨fun k t => (w k t).1, fun k => ?_, fun k t ht => ?_, fun i t => ?_⟩
  · have hg := T.contMDiffOn_compCurve k
    have hV : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
        (fun t => (⟨(T.compPath k t).proj, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ :
          FramedPoint F)) (times k) :=
      contMDiffOn_vertPoint (contMDiff_fst.comp_contMDiffOn hg)
        (contMDiff_snd.comp_contMDiffOn hg) contMDiffOn_const
    have hw : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
        (fun t => (⟨(T.compPath k t).proj, w k t⟩ : FramedPoint F)) (times k) := fun t ht =>
      ContMDiffWithinAt.clm_bundle_apply₂ ((hK.smooth _).comp_contMDiffWithinAt t (hg t ht))
        (T.contMDiffOn_compVelocity k t ht) (hV t ht)
    exact (contMDiff_equivTangentBundleProd_symm.comp
      (((contMDiff_fst.comp contMDiff_equivTangentBundleProd)).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp
          (contMDiff_snd.comp (Bundle.contMDiff_proj _))))).comp_contMDiffOn hw
  · set v := T.compVelocity k t
    have hv := hT.compVelocity_fst_ne_zero ht
    obtain ⟨f, -, -, hf⟩ := hK.positive (T.compPath k t).proj v
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) (linearIndependent_vertical hv one_ne_zero)
    have hli : LinearIndependent ℝ ![v, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)), w k t] :=
      (linearIndependent_equiv (finCongr finrank_thickening)
        (f := ![v, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)), w k t])).1
        (by_contra fun hn => hf.ne' (AlternatingMap.map_linearDependent f _ hn))
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h := Fintype.linearIndependent_iff.1 hli ![a, -(a * v.2 + b * (w k t).2), b] (by
      rw [Fin.sum_univ_three]
      refine Prod.ext ?_ ?_
      · simpa using hab
      · simp)
    exact ⟨h 0, h 2⟩
  · have hp : Function.Periodic (fun u => (T.compPath (.inl i) u).proj) 1 := fun u =>
      congrArg Bundle.TotalSpace.proj (T.isTangleBand.loops.periodic i u)
    have hv : T.compVelocity (.inl i) (t + 1) = T.compVelocity (.inl i) t := by
      simp only [compVelocity, show times (Sum.inl i : Fin T.numLoops ⊕ Fin T.numArcs) = univ from
        rfl, mfderivWithin_univ]
      have h := curveVelocity_add_intCast (contMDiffOn_univ.1
        (T.contMDiffOn_compCurve (.inl i))) hp t 1
      rwa [Int.cast_one] at h
    show (w (.inl i) (t + 1)).1 = (w (.inl i) t).1
    simp only [w, hv]
    exact congrArg (fun y => (K y (T.compVelocity (.inl i) t)
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ).1) (hp t)

end Tangle

end Canon.Skein

end
