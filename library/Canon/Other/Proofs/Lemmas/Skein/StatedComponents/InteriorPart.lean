import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Part
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.LayeredMap
import Canon.Other.Proofs.Lemmas.Skein.Stated.TangleOpens

/-!
# Parts of a surface that contain its interior

An open part that contains the interior of the surface and every boundary edge it meets contains a
whole tangle as soon as it contains the ends, and then it contains every isotopy of the tangle. So
such tangles have a part over it, and isotopic ones have isotopic parts.

## Main results

* `Canon.Skein.exists_isOpensPart_of_interior_subset`: the part exists;
* `Canon.Skein.IsOpensPart.isIsotopic_of_interior_subset`: it respects isotopy.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {U : Opens F}

/-- A band whose ends lie in a part that contains the interior runs in that part. -/
lemma IsTangleBand.mem_of_interior_subset {n m : ℕ} {l : Fin n → ℝ → FramedPoint F}
    {a : Fin m → ℝ → FramedPoint F} (hb : IsTangleBand l a)
    (hI : (𝓡∂ 2).interior F ⊆ U) (he : ∀ i b, (a i (endTime b)).proj.1 ∈ U) :
    (∀ i t, (l i t).proj.1 ∈ U) ∧ ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (a i t).proj.1 ∈ U := by
  refine ⟨fun i t => hI (hb.loop_interior i t), fun i t ht => ?_⟩
  rcases Tangle.exists_endTime_eq ht with ht' | ⟨b, rfl⟩
  exacts [hI (hb.arc_interior i t ht'), he i b]

/-- A tangle whose ends lie in a part that contains the interior lies in that part. -/
lemma Tangle.mem_of_interior_subset (T : Tangle F) (hI : (𝓡∂ 2).interior F ⊆ U)
    (he : ∀ p, (T.endPoint p).proj.1 ∈ U) {z : FramedPoint F} (hz : z ∈ T.support) :
    z.proj.1 ∈ U := by
  obtain ⟨hl, ha⟩ := T.isTangleBand.mem_of_interior_subset hI fun i b => he (i, b)
  rcases hz with hz | hz
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    exact hl i t
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hz
    exact ha i t ht

/-- A stated tangle inside an open part, as a stated tangle over it. -/
lemma isOpensPart_restrictOpens (α : StatedTangle F) (hl : ∀ i t, (α.loop i t).proj.1 ∈ U)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 ∈ U) :
    IsOpensPart α ⟨α.toTangle.restrictOpens U hl ha, α.state⟩ := by
  have hproj : ∀ t ∈ Icc (0 : ℝ) 1, (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t := fun t ht => by
    rw [projIcc_of_mem _ ht]
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun q => ⟨?_, ?_⟩⟩
  · rintro (h | h)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      exact .inl (mem_iUnion.2 ⟨i, t, framedPoint_ext rfl rfl⟩)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
      refine .inr (mem_iUnion.2 ⟨i, t, ht, ?_⟩)
      conv_lhs => rw [← hproj t ht]
      exact framedPoint_ext rfl rfl
  · rintro (h | h)
    · obtain ⟨i, t, e⟩ := mem_iUnion.1 h
      exact .inl (mem_iUnion.2 ⟨i, t, opensFramed_injective (Eq.trans (framedPoint_ext rfl rfl) e)⟩)
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
      refine .inr (mem_iUnion.2 ⟨i, t, ht, opensFramed_injective (Eq.trans ?_ e)⟩)
      conv_rhs => rw [← hproj t ht]
      exact framedPoint_ext rfl rfl
  · rintro ⟨⟨i, b⟩, rfl⟩
    refine ⟨(i, b), ?_⟩
    conv_lhs => simp only [Tangle.endPoint]; rw [← hproj _ (endTime_mem b)]
    rfl
  · rintro ⟨⟨i, b⟩, e⟩
    refine ⟨(i, b), opensEnd_injective (Eq.trans ?_ e)⟩
    conv_rhs => simp only [Tangle.endPoint]; rw [← hproj _ (endTime_mem b)]
    rfl

/-- A tangle with its ends in a part that contains the interior has a part there. -/
theorem exists_isOpensPart_of_interior_subset (hI : (𝓡∂ 2).interior F ⊆ U) (α : StatedTangle F)
    (he : ∀ p, (α.endPoint p).proj.1 ∈ U) : ∃ β : StatedTangle U, IsOpensPart α β :=
  have h := α.isTangleBand.mem_of_interior_subset hI fun i b => he (i, b)
  ⟨_, isOpensPart_restrictOpens α h.1 h.2⟩

/-- Isotopic tangles with their ends in a part that contains the interior and the edges it meets
have isotopic parts there. -/
theorem IsOpensPart.isIsotopic_of_interior_subset [T2Space F] (hI : (𝓡∂ 2).interior F ⊆ U)
    (hU : IsEdgeSaturated U) {α α' : StatedTangle F} (h : α.IsIsotopic α')
    (he : ∀ p, (α.endPoint p).proj.1 ∈ U) {β β' : StatedTangle U} (hβ : IsOpensPart α β)
    (hβ' : IsOpensPart α' β') : β.IsIsotopic β' := by
  have key : ∀ {x y : StatedTangle F}, x.IsIsotopic y →
      ((∀ p, (x.endPoint p).proj.1 ∈ U) ↔ ∀ p, (y.endPoint p).proj.1 ∈ U) ∧
      ((∀ p, (x.endPoint p).proj.1 ∈ U) → ∀ {A B : StatedTangle U}, IsOpensPart x A →
        IsOpensPart y B → A.IsIsotopic B) := by
    intro x y hxy
    induction hxy with
    | refl x => exact ⟨Iff.rfl, fun _ _ _ hA hB => hA.isIsotopic hB⟩
    | symm x y _ ih =>
      exact ⟨ih.1.symm, fun hy _ _ hA hB => .symm _ _ (ih.2 (ih.1.2 hy) hB hA)⟩
    | trans x y z _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun hx A B hA hB => ?_⟩
      obtain ⟨C, hC⟩ := exists_isOpensPart_of_interior_subset hI y (ih.1.1 hx)
      exact .trans _ C _ (ih.2 hx hA hC) (ih'.2 (ih.1.1 hx) hC hB)
    | rel x y hxy =>
      obtain ⟨e, r, ⟨e', r', Φ, Ψ, hΦ, hΨ, hb, h0, h0', h1, h1'⟩, hs⟩ := hxy
      have hedge : ∀ i b s, SameBoundaryEdge (Ψ i (0, endTime b)).proj.1
          (Ψ i (s, endTime b)).proj.1 := fun i b s => by
        have hc : Continuous fun u => (Ψ i (u, endTime b)).proj.1 :=
          continuous_fst.comp ((Bundle.contMDiff_proj (IB := thickeningModel) (n := ∞)
            (TangentSpace thickeningModel : F × ℝ → Type _)).continuous.comp
              ((hΨ i).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
                fun u => ⟨trivial, endTime_mem b⟩))
        exact (isPreconnected_range hc).subset_connectedComponentIn ⟨0, rfl⟩
          (range_subset_iff.2 fun u => (hb u).end_boundary i b) ⟨s, rfl⟩
      have hend : ∀ i b, (y.endPoint (e i, xor (r i) b)) = Ψ i (1, endTime b) := fun i b => by
        rw [h1' i _ (endTime_mem b), Tangle.endPoint]
        cases r i <;> cases b <;> simp [endTime]
      have hmem : ∀ i b s, (x.endPoint (i, b)).proj.1 ∈ U ↔ (Ψ i (s, endTime b)).proj.1 ∈ U :=
        fun i b s => by
        rw [Tangle.endPoint, ← h0' i _ (endTime_mem b)]
        exact ⟨fun h => hU (hedge i b s) h, fun h => hU (hedge i b s).symm h⟩
      refine ⟨⟨fun hx q => ?_, fun hy p => ?_⟩, fun hx A B hA hB => ?_⟩
      · obtain ⟨i, hi⟩ := e.surjective q.1
        have := (hmem i (xor (r i) q.2) 1).1 (hx _)
        rw [← hend, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hi] at this
        exact this
      · exact (hmem p.1 p.2 1).2 (hend p.1 p.2 ▸ hy _)
      have hin := fun s => (hb s).mem_of_interior_subset hI fun i b => (hmem i b s).1 (hx _)
      set Φ' : Fin x.numLoops → ℝ × ℝ → FramedPoint U := fun i p =>
        FramedPoint.restrictOpens U (Φ i p) ((hin p.1).1 i p.2)
      set Ψ' : Fin x.numArcs → ℝ × ℝ → FramedPoint U := fun i p =>
        FramedPoint.restrictOpens U (Ψ i (p.1, projIcc (0 : ℝ) 1 zero_le_one p.2))
          ((hin p.1).2 i _ (projIcc (0 : ℝ) 1 zero_le_one p.2).2)
      have hΨ' : ∀ i, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1,
          tangentMap thickeningModel thickeningModel (opensThickening U) (Ψ' i p) = Ψ i p :=
        fun i p hp => by simp only [Ψ', tangentMap_restrictOpens, projIcc_of_mem _ hp.2]
      have hsl : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ' i) := fun i =>
        contMDiffOn_univ.1 (contMDiffOn_of_tangentMap_opensThickening U
          ((hΦ i).contMDiffOn.congr fun p _ => tangentMap_restrictOpens U _ _))
      have hsa : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ' i)
          (univ ×ˢ Icc 0 1) := fun i =>
        contMDiffOn_of_tangentMap_opensThickening U ((hΨ i).congr (hΨ' i))
      have hband : ∀ s, IsTangleBand (fun i t => Φ' i (s, t)) fun i t => Ψ' i (s, t) := fun s => by
        refine IsTangleBand.of_opensThickening U ?_
        have h1 : (fun i t => tangentMap thickeningModel thickeningModel (opensThickening U)
            (Φ' i (s, t))) = fun i t => Φ i (s, t) :=
          funext fun i => funext fun t => tangentMap_restrictOpens U _ _
        rw [h1]
        exact (hb s).congr_arc fun i t ht => hΨ' i (s, t) ⟨trivial, ht⟩
      let M : ℝ → StatedTangle U := fun s =>
        ⟨⟨_, _, fun i t => Φ' i (s, t), fun i t => Ψ' i (s, t), hband s⟩, x.state⟩
      have hM : ∀ s, IsOpensPart
          ⟨⟨_, _, fun i t => Φ i (s, t), fun i t => Ψ i (s, t), hb s⟩, x.state⟩ (M s) := fun s =>
        isOpensPart_restrictOpens _ (hin s).1 (hin s).2
      obtain ⟨⟨e₀, f₀⟩, e₁, f₁⟩ := StatedTangle.family_eq_ends h0 h0' h1 h1' hb hs
      exact .trans _ (M 0) _
        (hA.isIsotopic ⟨(hM 0).1.trans (congrArg _ e₀), (hM 0).2.trans (congrArg _ f₀)⟩)
        (.trans _ (M 1) _ (.rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
            Φ', Ψ', hsl, hsa, hband, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
            fun _ _ _ => rfl⟩, fun _ _ => by simp [M]⟩)
          (.symm _ _ (hB.isIsotopic
            ⟨(hM 1).1.trans (congrArg _ e₁), (hM 1).2.trans (congrArg _ f₁)⟩)))
  exact (key h).2 he hβ hβ'

end Canon.Skein

end
