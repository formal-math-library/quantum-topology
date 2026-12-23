import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Loops
import Canon.Other.Proofs.Knot.Framed.FramingNumber

/-!
# Splitting off a component of a link in space

A component of a framed link in space is a link by itself with the same framing number, and the
graph with all loops is the graph with the others, with that component added last.

## Main results

* `Canon.SpatialFramedLink.exists_split_component`
* `Canon.SpaceRibbonGraph.value_withLoops_update`
* `Canon.SpaceRibbonGraph.value_withLoops_of_numComponents_eq_zero`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

open EmbeddedRibbonGraph

/-- Any component of a link in space is a framed knot, the others forming a second link. -/
lemma SpatialFramedLink.exists_split_component (L : SpatialFramedLink)
    (i : Fin L.numComponents) :
    ∃ (L' U : SpatialFramedLink)
      (e : Fin L.numComponents ≃ Fin L'.numComponents ⊕ Fin U.numComponents)
      (u : Fin U.numComponents), U.numComponents = 1 ∧ L'.numComponents + 1 = L.numComponents ∧
      (∀ j, L.toFramedLink.band j = Sum.elim L'.toFramedLink.band U.toFramedLink.band (e j)) ∧
      e i = .inr u ∧ U.curve u = L.curve i ∧ U.framingNumber u = L.framingNumber i := by
  obtain ⟨⟨n, γ, hs, hp, hd, he⟩, v, hv⟩ := L
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; dsimp only at this; omega⟩
  let e : Fin (m + 1) ≃ Fin m ⊕ Fin 1 := (finSuccEquiv' i).trans
    ((Equiv.optionEquivSumPUnit.{0} _).trans ((Equiv.refl _).sumCongr finOneEquiv.symm))
  have hi : e i = .inr 0 := by simp [e, eq_iff_true_of_subsingleton]
  refine ⟨⟨⟨m, fun j => γ (e.symm (.inl j)), fun _ => hs _, fun _ => hp _, fun _ => hd _,
      fun a b s t h => (he _ _ s t h).imp (fun h' => Sum.inl_injective (e.symm.injective h')) id⟩,
      fun j => v (e.symm (.inl j)), fun _ => hv _⟩,
    ⟨⟨1, fun _ => γ i, fun _ => hs i, fun _ => hp i, fun _ => hd i,
      fun a b s t h => ⟨Subsingleton.elim a b, (he i i s t h).2⟩⟩, fun _ => v i, fun _ => hv i⟩,
    e, 0, rfl, rfl, fun j => ?_, hi, rfl, rfl⟩
  obtain ⟨j, rfl⟩ := e.symm.surjective j
  rcases j with j | j
  · rw [Equiv.apply_symm_apply]
    rfl
  · rw [show Sum.inr j = e i from hi.symm ▸ congrArg Sum.inr (Subsingleton.elim j 0),
      Equiv.symm_apply_apply, hi]
    rfl

namespace SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo] {G : SpaceRibbonGraph r}
  {L L' U : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- The parts of a link split off a graph miss it, and the last misses the graph with the first. -/
lemma disjoint_withLoops_parts
    (e : Fin L.numComponents ≃ Fin L'.numComponents ⊕ Fin U.numComponents)
    (hb : ∀ j, L.band j = Sum.elim L'.band U.band (e j)) (hd : Disjoint L.image G.1.image) :
    ∃ h' : Disjoint L'.image G.1.image,
      ∀ c, Disjoint U.image (G.withLoops L' c h').1.image := by
  rw [FramedLink.image_eq_union e hb, disjoint_union_left] at hd
  refine ⟨hd.1, fun c => ?_⟩
  rw [image_withLoops]
  exact (FramedLink.disjoint_image_parts e hb).union_right hd.2

/-- Recolouring one component is recolouring that knot beside the other components. -/
lemma value_withLoops_update
    (e : Fin L.numComponents ≃ Fin L'.numComponents ⊕ Fin U.numComponents)
    (hb : ∀ j, L.band j = Sum.elim L'.band U.band (e j)) (hU : U.numComponents = 1)
    {i : Fin L.numComponents} {u : Fin U.numComponents} (hi : e i = .inr u)
    (c : Fin L.numComponents → UnrolledWeightModule r) (W : UnrolledWeightModule r)
    (hd : Disjoint L.image G.1.image) (h' : Disjoint L'.image G.1.image)
    (h₂ : Disjoint U.image (G.withLoops L' (fun k => c (e.symm (.inl k))) h').1.image) :
    (G.withLoops L (Function.update c i W) hd).value =
      ((G.withLoops L' (fun k => c (e.symm (.inl k))) h').withLoops U (fun _ => W) h₂).value := by
  rw [← value_eq_value_of_isIsotopic (withLoops_withLoops_isIsotopic e hb _ _ hd h' h₂)]
  refine congrArg (fun c => (G.withLoops L c hd).value) (funext fun j => ?_)
  obtain ⟨x, rfl⟩ := e.symm.surjective j
  rcases x with k | k
  · have hne : e.symm (.inl k) ≠ i := fun h => by
      have := congrArg e h; simp [hi] at this
    simp [hne]
  · rw [show e.symm (.inr k) = i from e.symm_apply_eq.2 (hi.symm ▸ congrArg Sum.inr
      (Fin.ext (by omega))), hi, Function.update_self]
    rfl

/-- No loops change nothing. -/
lemma value_withLoops_of_numComponents_eq_zero (hL : L.numComponents = 0)
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image G.1.image) :
    (G.withLoops L c hd).value = G.value := by
  refine (value_eq_value_of_isIsotopic
    (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_))).symm
  let σ : Fin G.1.numLoops ≃ Fin (L.numComponents + G.1.numLoops) := finCongr (by omega)
  have hσ : ∀ j, σ j = Fin.natAdd L.numComponents j := fun j => Fin.ext (by simp [σ, hL])
  have hE : ∀ {n : ℕ} (j : Fin n),
      finSumFinEquiv.symm ((finCongr (Nat.zero_add n)).symm j) = (Sum.inr j : Fin 0 ⊕ Fin n) :=
    fun {n} j => finSumFinEquiv.symm_apply_eq.2 (Fin.ext (by simp))
  refine ⟨σ, (finCongr (Nat.zero_add _)).symm, (finCongr (Nat.zero_add _)).symm, fun j => ?_,
    fun j => ?_, fun j => ?_, fun j t => ?_, fun j t _ => ?_, fun j p _ => ?_⟩
  · show Fin.append c G.1.loopColour (σ j) = _
    rw [hσ, Fin.append_right]
  · show Sum.elim _ G.1.edgeColour (finSumFinEquiv.symm _) = _
    erw [hE]; rfl
  · show Sum.elim _ G.1.label (finSumFinEquiv.symm _) = _
    erw [hE]; rfl
  · show Fin.append L.band G.1.loop (σ j) t = _
    rw [hσ, Fin.append_right]
  · show Sum.elim _ G.1.edge (finSumFinEquiv.symm _) t = _
    erw [hE]; rfl
  · show Sum.elim _ G.1.coupon (finSumFinEquiv.symm _) p = _
    erw [hE]; rfl

end SpaceRibbonGraph

end Canon

end
