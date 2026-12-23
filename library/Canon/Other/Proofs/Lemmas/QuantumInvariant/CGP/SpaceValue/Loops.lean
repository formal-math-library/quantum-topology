import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# Numbering and grouping of loops added to a graph in space

Loops may be added to a graph in space in one step or in two, in any numbering: the graphs
obtained are isotopic, and the values with loops coloured by formal combinations split accordingly.

## Main results

* `Canon.SpaceRibbonGraph.withLoops_withLoops_isIsotopic`: adding loops in two steps.
* `Canon.SpaceRibbonGraph.withLoops_isIsotopic_reindex`: renumbering the loops.
* `Canon.SpaceRibbonGraph.valueWithLoops_eq_sum`: the value splits along a splitting of the loops.
* `Canon.SpaceRibbonGraph.valueWithLoops_eq_sum_single`: one component is split off.
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

open EmbeddedRibbonGraph

namespace FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L L₁ L₂ : FramedLink I M}

/-- Links with the same components in another numbering cover the same points. -/
lemma image_eq_of_band_equiv (e : Fin L.numComponents ≃ Fin L₁.numComponents)
    (hb : ∀ i, L₁.band (e i) = L.band i) : L₁.image = L.image := by
  refine congrArg (Bundle.TotalSpace.proj '' ·) ((e.surjective.iUnion_comp _).symm.trans ?_)
  exact iUnion_congr fun i => congrArg Set.range (hb i)

/-- A link whose components are those of two links covers what these cover. -/
lemma image_eq_union (e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents)
    (hb : ∀ i, L.band i = Sum.elim L₁.band L₂.band (e i)) : L.image = L₁.image ∪ L₂.image := by
  refine (congrArg (Bundle.TotalSpace.proj '' ·) ?_).trans (Set.image_union _ _ _)
  refine (iUnion_congr fun i => congrArg Set.range (hb i)).trans ?_
  exact (e.surjective.iUnion_comp fun x => Set.range (Sum.elim L₁.band L₂.band x)).trans iUnion_sum

/-- Two parts of a link do not meet. -/
lemma disjoint_image_parts (e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents)
    (hb : ∀ i, L.band i = Sum.elim L₁.band L₂.band (e i)) : Disjoint L₂.image L₁.image := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, hp, rfl⟩ ⟨_, hq, he⟩
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hq
  have hi : L.band (e.symm (.inl i)) = L₁.band i := by
    rw [hb, Equiv.apply_symm_apply]; rfl
  have hj : L.band (e.symm (.inr j)) = L₂.band j := by
    rw [hb, Equiv.apply_symm_apply]; rfl
  have := (L.isFramedLinkBand.injective (e.symm (.inl i)) (e.symm (.inr j)) s t
    (by rw [hi, hj]; exact he)).1
  exact Sum.inl_ne_inr (e.symm.injective this)

end FramedLink

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

variable {G : SpaceRibbonGraph r}
  {L L' L₁ L₂ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- Isotopic graphs have the same value. -/
lemma value_eq_value_of_isIsotopic {G' : SpaceRibbonGraph r} (h : G.IsIsotopic G') :
    G.value = G'.value := by
  have hiff : G.HasValue = G'.HasValue := funext fun x => propext
    ⟨fun ⟨K, d, hK, hd⟩ => ⟨K, d, (h.symm _ _).trans _ _ _ hK, hd⟩,
      fun ⟨K, d, hK, hd⟩ => ⟨K, d, h.trans _ _ _ hK, hd⟩⟩
  unfold value
  rw [hiff]

/-- A graph with loops covers the loops and the graph. -/
lemma image_withLoops (c : Fin L.numComponents → UnrolledWeightModule r)
    (hd : Disjoint L.image G.1.image) :
    (G.withLoops L c hd).1.image = L.image ∪ G.1.image := by
  show ((L.toRibbonGraph c).1.union G.1 (by rwa [FramedLink.image_toRibbonGraph])).image = _
  rw [EmbeddedRibbonGraph.image_union, FramedLink.image_toRibbonGraph]

/-- Renumbering the loops gives an isotopic graph. -/
theorem withLoops_isIsotopic_reindex (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hb : ∀ i, L'.band (e i) = L.band i) (c : Fin L.numComponents → UnrolledWeightModule r)
    (hd : Disjoint L.image G.1.image) (hd' : Disjoint L'.image G.1.image) :
    (G.withLoops L c hd).IsIsotopic (G.withLoops L' (c ∘ e.symm) hd') := by
  refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_)
  have h : ((L'.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
      (c ∘ e.symm)).1).HasPieces (L.toRibbonGraph c).1 (L.toRibbonGraph c).1.loop
      (L.toRibbonGraph c).1.edge (L.toRibbonGraph c).1.coupon :=
    ⟨e, Equiv.refl _, Equiv.refl _, fun i => congrArg c (e.symm_apply_apply i), fun i => i.elim0,
      fun i => i.elim0, fun i t => congrFun (hb i) t, fun i => i.elim0, fun i => i.elim0⟩
  exact h.union (hasPieces_self G.1) (by rwa [FramedLink.image_toRibbonGraph])
    (by rwa [FramedLink.image_toRibbonGraph])

/-- Adding loops in two steps is, up to isotopy, adding all of them at once. -/
theorem withLoops_withLoops_isIsotopic
    (e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents)
    (hb : ∀ i, L.band i = Sum.elim L₁.band L₂.band (e i))
    (c₁ : Fin L₁.numComponents → UnrolledWeightModule r)
    (c₂ : Fin L₂.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image G.1.image)
    (h₁ : Disjoint L₁.image G.1.image)
    (h₂ : Disjoint L₂.image (G.withLoops L₁ c₁ h₁).1.image) :
    (G.withLoops L (fun i => Sum.elim c₁ c₂ (e i)) hd).IsIsotopic
      ((G.withLoops L₁ c₁ h₁).withLoops L₂ c₂ h₂) := by
  let A := (L₂.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) c₂).1
  let B := (L₁.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) c₁).1
  let C := (L.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
    fun i => Sum.elim c₁ c₂ (e i)).1
  have hA : A.image = L₂.image := FramedLink.image_toRibbonGraph L₂ c₂
  have hB : B.image = L₁.image := FramedLink.image_toRibbonGraph L₁ c₁
  have hC : C.image = L.image := FramedLink.image_toRibbonGraph L _
  have hAB : Disjoint A.image B.image := by
    rw [hA, hB]; exact FramedLink.disjoint_image_parts e hb
  have hABG : Disjoint (A.union B hAB).image G.1.image := by
    rw [EmbeddedRibbonGraph.image_union, hA, hB, Set.union_comm,
      ← FramedLink.image_eq_union e hb]; exact hd
  let σ : Fin L.numComponents ≃ Fin (L₂.numComponents + L₁.numComponents) :=
    (e.trans (Equiv.sumComm _ _)).trans finSumFinEquiv
  have h : (A.union B hAB).HasPieces C C.loop C.edge C.coupon := by
    refine ⟨σ, (finCongr (Nat.zero_add 0)).symm, (finCongr (Nat.zero_add 0)).symm, fun i => ?_,
      fun i => i.elim0, fun i => i.elim0, fun i t => ?_, fun i => i.elim0, fun i => i.elim0⟩
    · show Fin.append c₂ c₁ (finSumFinEquiv (Sum.swap (e i))) = Sum.elim c₁ c₂ (e i)
      rcases e i with j | j <;> simp
    · show Fin.append L₂.band L₁.band (finSumFinEquiv (Sum.swap (e i))) t = L.band i t
      rw [hb i]
      rcases e i with j | j <;> simp
  refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_)
  exact (h.union (hasPieces_self G.1) hABG (by rwa [hC])).trans
    (hasPieces_union_assoc A B G.1 hAB hABG (by rwa [hB]) (by rw [hA]; exact h₂))

/-- The value with loops does not depend on their numbering. -/
theorem valueWithLoops_reindex (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hb : ∀ i, L'.band (e i) = L.band i)
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ) :
    G.valueWithLoops L' (Ω ∘ e.symm) = G.valueWithLoops L Ω := by
  classical
  have him := FramedLink.image_eq_of_band_equiv e hb
  by_cases hd : Disjoint L.image G.1.image
  · have hd' : Disjoint L'.image G.1.image := him.symm ▸ hd
    simp only [valueWithLoops, dif_pos hd, dif_pos hd']
    refine Finset.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) ?_ ?_
    · intro c
      simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq,
        Function.comp_apply,
        Equiv.symm_symm]
      exact ⟨fun h i => by simpa using h (e i), fun h i => by simpa using h (e.symm i)⟩
    · intro c _
      refine congrArg₂ (· * ·) ?_ ?_
      · refine (Fintype.prod_equiv e _ _ fun i => ?_).symm
        simp [Equiv.arrowCongr_apply]
      · refine (value_eq_value_of_isIsotopic ?_).symm
        have hc : Equiv.arrowCongr e.symm (Equiv.refl _) c = c ∘ e := funext fun i => by simp
        have hiso := withLoops_isIsotopic_reindex (G := G) e hb (c ∘ e) hd hd'
        rw [hc]
        simpa [comp_assoc] using hiso
  · simp only [valueWithLoops, dif_neg hd, dif_neg (him.symm ▸ hd)]

/-- The value with the loops of two links is the value with those of the second, summed over the
colours of the first. -/
theorem valueWithLoops_eq_sum
    (e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents)
    (hb : ∀ i, L.band i = Sum.elim L₁.band L₂.band (e i)) (h₁ : Disjoint L₁.image G.1.image)
    (h₂ : Disjoint L₂.image G.1.image)
    (Ω₁ : Fin L₁.numComponents → UnrolledWeightModule r →₀ ℂ)
    (Ω₂ : Fin L₂.numComponents → UnrolledWeightModule r →₀ ℂ) :
    G.valueWithLoops L (fun i => Sum.elim Ω₁ Ω₂ (e i)) =
      ∑ c₁ ∈ Fintype.piFinset fun i => (Ω₁ i).support,
        (∏ i, Ω₁ i (c₁ i)) * (G.withLoops L₁ c₁ h₁).valueWithLoops L₂ Ω₂ := by
  classical
  have hd : Disjoint L.image G.1.image := by
    rw [FramedLink.image_eq_union e hb]; exact h₁.union_left h₂
  have hd₂ : ∀ c₁, Disjoint L₂.image (G.withLoops L₁ c₁ h₁).1.image := fun c₁ => by
    rw [image_withLoops]
    exact (FramedLink.disjoint_image_parts e hb).union_right h₂
  simp only [valueWithLoops, dif_pos hd, hd₂, dif_pos, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_equiv
    ((Equiv.arrowCongr e (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)) ?_ ?_
  · intro c
    simp only [Fintype.mem_piFinset, Finset.mem_product, Equiv.trans_apply,
      Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq,
      Function.comp_apply]
    refine ⟨fun h => ⟨fun i => by simpa using h (e.symm (.inl i)),
      fun i => by simpa using h (e.symm (.inr i))⟩, fun h i => ?_⟩
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    rcases i with i | i
    exacts [by simpa using h.1 i, by simpa using h.2 i]
  · intro c _
    rw [← mul_assoc]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← e.symm.prod_comp, Fintype.prod_sum_type]
      simp [Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr_apply]
    · set d : Fin L.numComponents → UnrolledWeightModule r := c with hdef
      have hc : d = fun i => Sum.elim (fun j => d (e.symm (.inl j))) (fun j => d (e.symm (.inr j)))
          (e i) := by
        funext i
        obtain ⟨i, rfl⟩ := e.symm.surjective i
        rcases i with i | i <;> simp
      refine (congrArg (fun x => (G.withLoops L x hd).value) hc).trans
        (value_eq_value_of_isIsotopic ?_)
      exact withLoops_withLoops_isIsotopic e hb _ _ hd h₁ (hd₂ _)

/-- One component may be summed over first. -/
theorem valueWithLoops_eq_sum_single
    (e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents)
    (hb : ∀ i, L.band i = Sum.elim L₁.band L₂.band (e i)) (hL₁ : L₁.numComponents = 1)
    (i₀ : Fin L₁.numComponents) (h₁ : Disjoint L₁.image G.1.image)
    (h₂ : Disjoint L₂.image G.1.image)
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ) :
    G.valueWithLoops L Ω =
      ∑ V ∈ (Ω (e.symm (.inl i₀))).support, Ω (e.symm (.inl i₀)) V *
        (G.withLoops L₁ (fun _ => V) h₁).valueWithLoops L₂ fun j => Ω (e.symm (.inr j)) := by
  classical
  have huniq : ∀ i, i = i₀ := fun i => Fin.ext (by omega)
  have : Subsingleton (Fin L₁.numComponents) := ⟨fun i j => (huniq i).trans (huniq j).symm⟩
  have hΩ : Ω = fun i => Sum.elim (fun j => Ω (e.symm (.inl j))) (fun j => Ω (e.symm (.inr j)))
      (e i) := by
    funext i
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    rcases i with i | i <;> simp
  refine (congrArg (G.valueWithLoops L) hΩ).trans
    ((valueWithLoops_eq_sum e hb h₁ h₂ _ _).trans ?_)
  refine Finset.sum_nbij' (fun c => c i₀) (fun V _ => V) ?_ ?_ ?_ ?_ ?_
  · exact fun c hc => Fintype.mem_piFinset.1 hc i₀
  · exact fun V hV => Fintype.mem_piFinset.2 fun i => by rw [huniq i]; exact hV
  · exact fun c _ => funext fun i => congrArg c (huniq i).symm
  · exact fun V _ => rfl
  · intro c _
    have hc : c = fun _ => c i₀ := funext fun i => congrArg c (huniq i)
    rw [Fintype.prod_subsingleton _ i₀, ← hc]

end SpaceRibbonGraph

end Canon

end
