import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Skein.Stated.Tangle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Tangles inside an open piece of a surface

A framed point over an open subset of a surface is a framed point of the surface with its base
there, with the same vector. So a tangle over the surface that runs inside an open subset is a
tangle over that subset.

## Main results

* `Canon.Skein.Tangle.restrictOpens`: the tangle over the open subset.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  (U : TopologicalSpace.Opens F)

/-- The inclusion of the thickened open subset. -/
def opensThickening (z : U × ℝ) : F × ℝ := (z.1, z.2)

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
lemma injective_opensThickening : Injective (opensThickening U) := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

lemma contMDiff_opensThickening :
    ContMDiff thickeningModel thickeningModel ∞ (opensThickening U) :=
  (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd

lemma mfderiv_opensThickening (z : U × ℝ) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    mfderiv thickeningModel thickeningModel (opensThickening U) z v = v := by
  have hval : mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → F) z.1 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    refine HasMFDerivAt.mfderiv ⟨continuous_subtype_val.continuousAt, ?_⟩
    have h : ∀ w ∈ (extChartAt (𝓡∂ 2) z.1).target,
        writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) z.1 (Subtype.val : U → F) w = w := fun w hw => by
      refine Eq.trans ?_ ((extChartAt (𝓡∂ 2) z.1).right_inv hw)
      simp [writtenInExtChartAt, extChartAt, TopologicalSpace.Opens.chartAt_eq]
    exact ((hasFDerivAt_id _).hasFDerivWithinAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin z.1) h)
      (h _ ((extChartAt (𝓡∂ 2) z.1).map_source (mem_extChartAt_source z.1)))
  rw [show opensThickening U = Prod.map (Subtype.val : U → F) id from rfl,
    mfderiv_prodMap (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      mdifferentiableAt_id, mfderiv_id, hval]
  rfl

/-- A framed point whose base lies in the open subset, as a framed point over it. -/
def FramedPoint.restrictOpens (k : FramedPoint F) (h : k.proj.1 ∈ U) : FramedPoint U :=
  ⟨((⟨k.proj.1, h⟩ : U), k.proj.2), k.vector⟩

variable [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma tangentMap_restrictOpens (k : FramedPoint F) (h : k.proj.1 ∈ U) :
    tangentMap thickeningModel thickeningModel (opensThickening U)
      (FramedPoint.restrictOpens U k h) = k := by
  exact congrArg (Bundle.TotalSpace.mk (k.proj : F × ℝ)) (mfderiv_opensThickening U _ _)

/-- A family of framed points over the open subset is smooth if it is so in the surface. -/
lemma contMDiffOn_of_tangentMap_opensThickening {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {g : P → FramedPoint U} {s : Set P}
    (hg : ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞
      (fun q => tangentMap thickeningModel thickeningModel (opensThickening U) (g q)) s) :
    ContMDiffOn 𝓘(ℝ, P) thickeningModel.tangent ∞ g s := by
  intro q hq
  have : Nonempty U := ⟨(g q).proj.1⟩
  set j' : F × ℝ → U × ℝ := fun z => (invFun (Subtype.val : U → F) z.1, z.2)
  have hj' : j' ∘ opensThickening U = id := funext fun z =>
    Prod.ext (leftInverse_invFun Subtype.val_injective z.1) rfl
  have hrange : range (opensThickening U) = Prod.fst ⁻¹' (U : Set F) :=
    Subset.antisymm (range_subset_iff.2 fun z => z.1.2) fun z hz => ⟨(⟨z.1, hz⟩, z.2), rfl⟩
  have hO : IsOpen (range (opensThickening U)) := hrange ▸ U.isOpen.preimage continuous_fst
  have hs : ContMDiffOn thickeningModel thickeningModel ∞ j' (range (opensThickening U)) := by
    rintro _ ⟨z, rfl⟩
    have hg : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFun (Subtype.val : U → F)) (z.1 : F) := by
      refine contMDiffAt_subtype_iff.1 (contMDiffAt_id.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => leftInverse_invFun Subtype.val_injective y))
    exact ((ContMDiffAt.comp (I' := 𝓡∂ 2) (opensThickening U z) hg contMDiffAt_fst).prodMk
      (contMDiffAt_snd (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ)))).contMDiffWithinAt
  have hV : IsOpen (Bundle.TotalSpace.proj ⁻¹' range (opensThickening U) : Set (FramedPoint F)) :=
    hO.preimage (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : F × ℝ → Type _))
  have hw := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hO.uniqueMDiffOn
  refine (((hw.contMDiffAt (hV.mem_nhds ⟨(g q).proj, rfl⟩)).comp_contMDiffWithinAt q
    (hg q hq)).congr_of_eventuallyEq_of_mem (Filter.Eventually.of_forall fun r => ?_) hq)
  have hi := (hs.contMDiffAt (hO.mem_nhds ⟨(g r).proj, rfl⟩)).mdifferentiableAt
    (n := ∞) (by simp)
  have hcomp := tangentMap_comp_at (I := thickeningModel) (I' := thickeningModel)
    (I'' := thickeningModel) (g r) hi
    ((contMDiff_opensThickening U).mdifferentiableAt (by simp))
  rw [hj', tangentMap_id] at hcomp
  show g r = tangentMapWithin thickeningModel thickeningModel j' (range (opensThickening U))
      (tangentMap thickeningModel thickeningModel (opensThickening U) (g r))
  refine hcomp.trans ?_
  unfold tangentMapWithin tangentMap
  rw [mfderivWithin_of_isOpen hO (mem_range_self (g r).proj)]

/-- Curves over the open subset whose images in the surface form a band of a tangle form one. -/
lemma IsTangleBand.of_opensThickening {n m : ℕ} {l : Fin n → ℝ → FramedPoint U}
    {a : Fin m → ℝ → FramedPoint U}
    (h : IsTangleBand
      (fun i t => tangentMap thickeningModel thickeningModel (opensThickening U) (l i t))
      fun i t => tangentMap thickeningModel thickeningModel (opensThickening U) (a i t)) :
    IsTangleBand l a := by
  have hsl : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (l i) := fun i =>
    contMDiffOn_univ.1 (contMDiffOn_of_tangentMap_opensThickening U (h.loops.smooth i).contMDiffOn)
  have hsa := fun i => contMDiffOn_of_tangentMap_opensThickening U (h.smooth i)
  have hcurve : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun u => (a i u).proj) (Icc 0 1) t :=
    fun i t ht => (((Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : U × ℝ → Type _)).comp_contMDiffOn (hsa i))
        t ht).mdifferentiableWithinAt (by simp)
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      arcVelocity (fun u => (tangentMap thickeningModel thickeningModel (opensThickening U)
        (a i u)).proj) t = arcVelocity (fun u => (a i u).proj) t := by
    intro i t ht
    show mfderivWithin 𝓘(ℝ) thickeningModel (opensThickening U ∘ fun u => (a i u).proj)
      (Icc 0 1) t (1 : ℝ) = _
    rw [mfderiv_comp_mfderivWithin t ((contMDiff_opensThickening U).mdifferentiableAt (by simp))
      (hcurve i t ht) ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]
    exact mfderiv_opensThickening U _ _
  have hvec : ∀ k : FramedPoint U, FramedPoint.vector
      (tangentMap thickeningModel thickeningModel (opensThickening U) k) = k.vector := fun k =>
    mfderiv_opensThickening U k.proj k.vector
  have hbd : ∀ z : U, (𝓡∂ 2).IsBoundaryPoint z ↔ (𝓡∂ 2).IsBoundaryPoint (z : F) := fun z =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (x := z)
  have hint : ∀ z : U, (𝓡∂ 2).IsInteriorPoint (z : F) → (𝓡∂ 2).IsInteriorPoint z := fun z hz => by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hz ⊢
    exact fun hb => hz ((hbd z).1 hb)
  refine ⟨IsFramedLinkBand.of_map hsl (contMDiff_opensThickening U) (injective_opensThickening U)
      (fun z v w e => (mfderiv_opensThickening U z v).symm.trans
        (e.trans (mfderiv_opensThickening U z w))) h.loops,
    hsa, fun i j s hs t ht e => h.injective i j s hs t ht (congrArg (opensThickening U) e),
    fun i j s t ht e => h.disjoint i j s t ht (congrArg (opensThickening U) e),
    h.loop_height, h.arc_height, fun i t => hint _ (h.loop_interior i t),
    fun i t ht => hint _ (h.arc_interior i t ht), fun i b => (hbd _).2 (h.end_boundary i b),
    fun i b => ?_, fun i t ht => ?_, fun i b => ?_, fun p q hpq e => h.heights_ne p q hpq ?_⟩
  · rw [← hvel i _ (endTime_mem b)]
    exact h.transverse i b
  · rw [← hvel i t ht, ← hvec (a i t)]
    exact h.independent i t ht
  · rw [← hvec (a i (endTime b))]
    exact h.vertical i b
  · exact (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
      ).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn
          ((hbd _).2 (h.end_boundary p.1 p.2))))
        (F := (𝓡∂ 2).boundary F) (image_subset_iff.2 fun z hz => (hbd z).1
          (connectedComponentIn_subset ((𝓡∂ 2).boundary U) _ hz))
        (mem_image_of_mem _ e)

/-- The values of the arcs outside the unit interval are irrelevant to a band. -/
lemma IsTangleBand.congr_arc {n m : ℕ} {l : Fin n → ℝ → FramedPoint F}
    {a a' : Fin m → ℝ → FramedPoint F} (h : IsTangleBand l a)
    (e : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, a' i t = a i t) : IsTangleBand l a' := by
  have hv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun u => (a' i u).proj) t =
      arcVelocity (fun u => (a i u).proj) t := fun i t ht => by
    have e' : EqOn (fun u => (a' i u).proj) (fun u => (a i u).proj) (Icc 0 1) := fun u hu =>
      congrArg (·.proj) (e i u hu)
    simp only [arcVelocity, mfderivWithin_congr e' (e' ht)]
    rfl
  have he : ∀ i b, a' i (endTime b) = a i (endTime b) := fun i b => e i _ (endTime_mem b)
  exact {
    loops := h.loops
    smooth := fun i => (h.smooth i).congr (e i)
    injective := fun i j s hs t ht hst => h.injective i j s hs t ht (by rwa [e i s hs, e j t ht] at hst)
    disjoint := fun i j s t ht => by rw [e j t ht]; exact h.disjoint i j s t ht
    loop_height := h.loop_height
    arc_height := fun i t ht => by rw [e i t ht]; exact h.arc_height i t ht
    loop_interior := h.loop_interior
    arc_interior := fun i t ht => by rw [e i t (Ioo_subset_Icc_self ht)]; exact h.arc_interior i t ht
    end_boundary := fun i b => by rw [he]; exact h.end_boundary i b
    transverse := fun i b => by rw [hv i _ (endTime_mem b)]; exact h.transverse i b
    independent := fun i t ht => by rw [hv i t ht, e i t ht]; exact h.independent i t ht
    vertical := fun i b => by rw [he]; exact h.vertical i b
    heights_ne := fun p q hpq hs => by
      rw [he, he] at hs ⊢
      exact h.heights_ne p q hpq hs }

/-- A tangle that runs inside an open subset, as a tangle over it. -/
@[reducible] def Tangle.restrictOpens (T : Tangle F) (hl : ∀ i t, (T.loop i t).proj.1 ∈ U)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).proj.1 ∈ U) : Tangle U where
  numLoops := T.numLoops
  numArcs := T.numArcs
  loop i t := FramedPoint.restrictOpens U (T.loop i t) (hl i t)
  arc i t := FramedPoint.restrictOpens U (T.arc i (projIcc 0 1 zero_le_one t))
    (ha i _ (projIcc 0 1 zero_le_one t).2)
  isTangleBand := IsTangleBand.of_opensThickening U <| by
    simp only [tangentMap_restrictOpens]
    exact T.isTangleBand.congr_arc fun i t ht => by rw [projIcc_of_mem _ ht]

end Canon.Skein
