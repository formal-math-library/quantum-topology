import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Line
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LineValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Recolour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationErase
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.Erase
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.LoopColour

/-!
# A loop coloured by the unit

A loop coloured by the trivial line does not change the value of a graph with a projective
strand: in a drawing it may be erased.

## Main results

* `Canon.SpaceRibbonGraph.value_withLoops_trivialLine`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule SlicedTangle RenormalizedInvariant ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

variable (R : SpaceRibbonGraph r) {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {δ : UnrolledWeightModule r} (hδ : ∀ e, δ ≠ R.1.strandColour e)

include hδ in
/-- The graph with loops of a placeholder colour, without this colour, is the graph, also when
the colours of the graph are substituted for themselves. -/
lemma substitute_eraseColour_withLoops_isIsotopic (hd : Disjoint L.image R.1.image)
    {σ : UnrolledWeightModule r → UnrolledWeightModule r} (hσ : ∀ c, c ≠ δ → σ c = c) :
    (((R.withLoops L (fun _ => δ) hd).eraseColour δ).substitute σ
      (substituteBox σ)).IsIsotopic R := by
  let G₀ := R.withLoops L (fun _ => δ) hd
  have hfix : ∀ e, σ (R.1.strandColour e) = R.1.strandColour e := fun e => hσ _ (hδ e).symm
  have hloop : ∀ i, G₀.1.loopColour (Fin.natAdd L.numComponents i) = R.1.loopColour i :=
    fun i => Fin.append_right (fun _ => δ) R.1.loopColour i
  let f : Fin R.1.numLoops → {i // G₀.1.loopColour i ≠ δ} := fun i =>
    ⟨Fin.natAdd L.numComponents i, fun h => hδ (.inl i) ((hloop i).symm.trans h).symm⟩
  have hf : Bijective f := by
    refine ⟨fun i j h => Fin.ext (Nat.add_left_cancel
      (congrArg (fun x => (x.1 : Fin (L.numComponents + R.1.numLoops)).val) h)), ?_⟩
    rintro ⟨i, hi⟩
    revert hi
    refine Fin.addCases (m := L.numComponents) (n := R.1.numLoops) (fun j hj => ?_)
      (fun j _ => ⟨j, rfl⟩) i
    exact absurd (Fin.append_left (fun _ => δ) R.1.loopColour j) hj
  refine Relation.EqvGen.symm _ _ (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
    ⟨(Equiv.ofBijective f hf).trans (G₀.1.keptLoops δ).symm,
      (Equiv.emptySum (Fin 0) _).symm.trans finSumFinEquiv,
      (Equiv.emptySum (Fin 0) _).symm.trans finSumFinEquiv,
      fun i => ?_, fun i => ?_, fun j => ?_, fun i t => ?_, fun i t _ => ?_, fun j p _ => ?_⟩))
  · show σ (G₀.1.loopColour (G₀.1.keptLoops δ ((G₀.1.keptLoops δ).symm (f i)))) = _
    rw [Equiv.apply_symm_apply, hloop]
    exact hfix (.inl i)
  · show σ (Sum.elim (fun i => i.elim0) R.1.edgeColour
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))) = _
    rw [Equiv.symm_apply_apply]
    exact hfix (.inr i)
  · show CouponLabel.mapColours σ (substituteBox σ) (Sum.elim (fun j => j.elim0) R.1.label
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))) = _
    rw [Equiv.symm_apply_apply]
    exact CouponLabel.mapColours_substituteBox _ fun a ha => by
      obtain ⟨i, hi⟩ := R.1.exists_edgeColour_eq j ha
      rw [← hi]
      exact hfix (.inr i)
  · show G₀.1.loop (G₀.1.keptLoops δ ((G₀.1.keptLoops δ).symm (f i))) t = _
    rw [Equiv.apply_symm_apply]
    exact congrFun (Fin.append_right (L.toRibbonGraph _).1.loop R.1.loop i) t
  · show Sum.elim (fun i => i.elim0) R.1.edge
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) t = _
    rw [Equiv.symm_apply_apply]
    rfl
  · show Sum.elim (fun j => j.elim0) R.1.coupon
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) p = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- **A loop coloured by the trivial line changes nothing.** -/
theorem value_withLoops_trivialLine (hR : R.HasProjectiveStrand) (U : SpatialFramedLink)
    (hU : U.numComponents = 1) (hd : Disjoint U.toFramedLink.image R.1.image) :
    (R.withLoops U.toFramedLink (fun _ => lineModule r 0) hd).value = R.value := by
  classical
  obtain ⟨c₀, -, hc₀⟩ := R.exists_placeholders 1
  let δ := c₀ 0
  have hδ : ∀ e, δ ≠ R.1.strandColour e := hc₀ 0
  have : Subsingleton (Fin U.toFramedLink.numComponents) :=
    (show U.toFramedLink.numComponents = 1 from hU) ▸ inferInstance
  have i₀ : Fin U.toFramedLink.numComponents :=
    ⟨0, (show U.toFramedLink.numComponents = 1 from hU) ▸ Nat.one_pos⟩
  let c : Fin U.toFramedLink.numComponents → UnrolledWeightModule r := fun _ => δ
  have hc : Function.Injective c := fun i j _ => Subsingleton.elim i j
  obtain ⟨G', d, hiso, hdraw, hflat, hq⟩ :=
    Skein.RibbonTangle.exists_isIsotopic_isDrawing (R.withLoops U.toFramedLink c hd)
  obtain ⟨eL, eE, hcol⟩ := hiso.exists_strandEquiv
  have hedge : ∀ i, G'.1.edgeColour i ≠ δ := fun i h => by
    obtain ⟨i, rfl⟩ := eE.surjective i
    have h' : Sum.elim (fun j => j.elim0) R.1.edgeColour (finSumFinEquiv.symm i) = δ :=
      (hcol (.inr i)).symm.trans h
    revert h'
    rcases finSumFinEquiv.symm i with j | j
    · exact j.elim0
    · exact fun h' => hδ (.inr j) h'.symm
  have hav : CouponsAvoid δ d.slices :=
    hdraw.forall_couponLabel (fun l => ∀ a ∈ l.bottom ++ l.top, a.1 ≠ δ) fun j a ha e => by
      obtain ⟨i, hi⟩ := G'.1.exists_edgeColour_eq j ha
      exact hedge i (hi.trans e)
  -- a line through a projective colour
  obtain ⟨e₁, he₁⟩ := hR
  obtain ⟨e, he⟩ : ∃ e, G'.1.strandColour e = R.1.strandColour e₁ := by
    rcases e₁ with i | i
    · exact ⟨.inl (eL (Fin.natAdd _ i)), (hcol (.inl _)).trans (Fin.append_right c _ i)⟩
    · refine ⟨.inr (eE (finSumFinEquiv (.inr i))), (hcol (.inr _)).trans ?_⟩
      show Sum.elim (fun i => i.elim0) R.1.edgeColour
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = R.1.edgeColour i
      rw [Equiv.symm_apply_apply]
      rfl
  obtain ⟨x, hx, a, ha, hae⟩ := Skein.RibbonLevel.exists_end_of_isDrawing hdraw e
  obtain ⟨s, p, q, hp, hq', hpq, has⟩ := d.exists_line_of_end hx ha
  have haV : a.1 = R.1.strandColour e₁ := hae.trans he
  have haδ : a.1 ≠ δ := fun h => hδ e₁ (h.symm.trans haV)
  let σ := extend c (fun _ => lineModule r 0) id
  have hσ : σ δ = lineModule r 0 := hc.extend_apply _ _ i₀
  have hfix : ∀ b, b ≠ δ → σ b = b := fun b hb =>
    extend_apply' _ _ _ fun ⟨_, h⟩ => hb h.symm
  have hP : Projective (σ a.1) := by rw [hfix _ haδ, haV]; exact he₁
  -- the two drawings
  obtain ⟨G'', hiso', hdraw'⟩ :=
    R.exists_isDrawing_substitute hc (fun _ => hδ) hd hiso hdraw fun _ => lineModule r 0
  have herase : Skein.IsDrawing
      (Skein.RibbonPicture.ofGraph ((G'.eraseColour δ).substitute σ (substituteBox σ)).1)
      ((⟨_, IsPath.erase d.isPath hav⟩ : SlicedTangle _ _ (eraseEnds δ [])
        (eraseEnds δ [])).mapColours σ (substituteBox σ)) := by
    rw [Skein.RibbonPicture.ofGraph_substitute]
    exact (hdraw.eraseColour G'.2 hflat hq hedge hav).mapColours
  have hisoR : R.IsIsotopic ((G'.eraseColour δ).substitute σ (substituteBox σ)) :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (R.substitute_eraseColour_withLoops_isIsotopic hδ hd hfix))
      ((hiso.eraseColour δ).substitute (f := σ) (g := substituteBox σ))
  have hpav : CouponsAvoid δ p := fun y hy => hav y (hpq ▸ List.mem_append_left q hy)
  have hqav : CouponsAvoid δ q := fun y hy => hav y (hpq ▸ List.mem_append_right p hy)
  have hs : ∃ b ∈ s, Projective (σ b.1) := ⟨a, has, hP⟩
  have hs' : ∃ b ∈ eraseEnds δ s, Projective (σ b.1) :=
    ⟨a, List.mem_filter.2 ⟨has, by simpa using haδ⟩, hP⟩
  have hp' : IsPath [] (p.filterMap (eraseSlice δ)) (eraseEnds δ s) := IsPath.erase hp hpav
  have hq'' : IsPath (eraseEnds δ s) (q.filterMap (eraseSlice δ)) [] := IsPath.erase hq' hqav
  rw [value_eq_trace hiso' hdraw' hp hq' hpq hs (generated_endsObject_comp hs),
    value_eq_trace hisoR herase hp' hq''
      ((congrArg (List.filterMap _) hpq).trans List.filterMap_append) hs'
      (generated_endsObject_comp hs')]
  -- the erasure
  let e₀ : σ δ ≅ 𝟙_ (UnrolledWeightModule r) := eqToIso hσ ≪≫ lineModuleZeroIso
  let ι := (Erasure.canonical (δ := δ) s).iso (F := id ∘ σ) e₀
  let G := fun {l m : List (TangleEnd (UnrolledWeightModule r))}
    (b : CouponColour (UnrolledWeightModule r) l m) =>
      pullCoupon (id : _ → UnrolledWeightModule r) σ couponColour (substituteBox σ) b
  have hQ : evalPath (id ∘ σ) @G q hq' =
      ι.hom ≫ evalPath (id ∘ σ) @G (q.filterMap (eraseSlice δ)) hq'' :=
    (Category.comp_id _).symm.trans
      (evalPath_erase (F := id ∘ σ) e₀ @G hq' hqav hq'' (Erasure.canonical s) .nil)
  have hP' : evalPath (id ∘ σ) @G p hp ≫ ι.hom =
      evalPath (id ∘ σ) @G (p.filterMap (eraseSlice δ)) hp' :=
    (evalPath_erase (F := id ∘ σ) e₀ @G hp hpav hp' .nil (Erasure.canonical s)).trans
      (Category.id_comp _)
  show typicalTrace r _ _ (evalPath (id ∘ σ) @G q hq' ≫ evalPath (id ∘ σ) @G p hp) =
    typicalTrace r _ _ (evalPath (id ∘ σ) @G _ hq'' ≫ evalPath (id ∘ σ) @G _ hp')
  rw [hQ, ← hP', Category.assoc, isModifiedTrace_typicalTrace.cyclic _
    (generated_endsObject_comp hs') ι.hom, Category.assoc]

end SpaceRibbonGraph

end Canon

end
