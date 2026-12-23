/-
Tests for virtual links given by Gauss diagrams.
-/
import Canon.Published2.VirtualLink.GaussDiagram
import Canon.GaussDiagram.Realizable.Sanity
import Canon.Virtual.VirtualLink.Sanity

/-!
# Tests for virtual links given by Gauss diagrams

The virtual links of two Gauss diagrams are equal exactly if a chain of moves joins the diagrams,
and every virtual link is the virtual link of each of its diagrams.  The virtual Hopf link is no
classical link, its two linking numbers are the sign of its crossing and zero, and its two versions
differ.  Changing all signs is the effect of a reflection of the plane; it is compatible with the
moves, exchanges the two virtual Hopf links, and is not the exchange of over and under.
-/

namespace Published2.VirtualLinkSanity

open Published2.VirtualLink GaussDiagramB Diagram

variable {n : ℕ}

/-! ### The virtual link of a Gauss diagram -/

/-- Property. The diagrams of the virtual link of `G` are those that the moves join to `G`. -/
theorem mem_diagrams_ofGaussDiagram (G G' : GaussDiagramB n) :
    G' ∈ (ofGaussDiagram G).diagrams ↔ G.VirtualEquiv G' :=
  Iff.rfl

/-- Property. A Gauss diagram is a diagram of its virtual link. -/
theorem self_mem_diagrams (G : GaussDiagramB n) : G ∈ (ofGaussDiagram G).diagrams :=
  VirtualEquiv.refl G

/-- Property. Every virtual link is the virtual link of each of its diagrams. -/
theorem ofGaussDiagram_eq_iff_mem (G : GaussDiagramB n) (L : Virtual.VirtualLink n) :
    ofGaussDiagram G = L ↔ G ∈ L.diagrams :=
  ⟨fun h => h ▸ self_mem_diagrams G,
    fun h => Virtual.VirtualLink.eq_of_mem_diagrams _ L G (self_mem_diagrams G) h⟩

/-- Property. Two Gauss diagrams have the same virtual link exactly if the moves join them. -/
theorem ofGaussDiagram_eq_iff (G G' : GaussDiagramB n) :
    ofGaussDiagram G = ofGaussDiagram G' ↔ G.VirtualEquiv G' := by
  rw [ofGaussDiagram_eq_iff_mem]
  exact ⟨fun h => VirtualEquiv.symm h, fun h => VirtualEquiv.symm h⟩

/-- Link. The class of a Gauss diagram that the tests of virtual links use is the same. -/
theorem ofGaussDiagram_eq_ofDiagram (G : GaussDiagramB n) :
    ofGaussDiagram G = Virtual.VirtualLink.ofDiagram G :=
  rfl

/-- Example. A circle with one loop represents the unknot. -/
theorem ofGaussDiagram_kink (s : ℤˣ) :
    ofGaussDiagram (kinkDiagram s) = ofGaussDiagram unknotDiagram :=
  (ofGaussDiagram_eq_iff _ _).2 (virtualEquiv_kink_unknot s)

/-- Non-example. Two crossed arrows of the same sign, the virtual trefoil, do not represent the
unknot. -/
theorem ofGaussDiagram_crossed_ne (s : ℤˣ) :
    ofGaussDiagram (crossedDiagram s) ≠ ofGaussDiagram unknotDiagram :=
  fun h => not_virtualEquiv_crossed_unknot s ((ofGaussDiagram_eq_iff _ _).1 h)

/-! ### The virtual Hopf link -/

/-- Link. The diagram is the one of the tests of realizable Gauss diagrams. -/
theorem virtualHopfDiagram_eq_oneBridge (s : ℤˣ) : virtualHopfDiagram s = oneBridge s :=
  rfl

/-- Value. In the virtual Hopf link the first component passes once over the second, with the given
sign, and the second component never passes over the first. -/
theorem directedLinking_virtualHopfDiagram (s : ℤˣ) :
    (virtualHopfDiagram s).directedLinking 0 1 = s ∧
      (virtualHopfDiagram s).directedLinking 1 0 = 0 :=
  directedLinking_oneBridge s

/-- Example. The virtual Hopf link is not classical: no diagram of it comes from the plane. -/
theorem not_isRealizable_of_mem (s : ℤˣ) (G : GaussDiagramB 2)
    (h : G ∈ (ofGaussDiagram (virtualHopfDiagram s)).diagrams) : ¬ G.IsRealizable :=
  Virtual.VirtualLink.not_isRealizable_of_mem_diagrams_oneBridge _ s
    (self_mem_diagrams (virtualHopfDiagram s)) G h

/-- Non-example. The positive and the negative virtual Hopf link differ. -/
theorem ofGaussDiagram_virtualHopfDiagram_injective :
    Function.Injective fun s => ofGaussDiagram (virtualHopfDiagram s) := by
  intro s t h
  have e := ((ofGaussDiagram_eq_iff _ _).1 h).mixedWrithe_eq
  have key : ∀ s : ℤˣ, (virtualHopfDiagram s).mixedWrithe = s := by decide
  rw [key, key] at e
  exact Units.ext e

/-- Property. The crossing that remains when one of the two crossings of a Hopf link is made virtual
is the crossing of a virtual Hopf link. -/
theorem isSubdiagram_virtualHopfDiagram_clasp : ∀ s t : ℤˣ,
    IsSubdiagram (virtualHopfDiagram s) (claspDiagram s t) fun _ => 0 := by
  decide

/-! ### Changing all signs -/

/-- Property. Changing the signs twice gives the diagram back. -/
theorem reflect_reflect (G : GaussDiagramB n) : reflect (reflect G) = G := by
  cases G
  simp [reflect]

/-- Value. The writhe changes its sign. -/
theorem writhe_reflect (G : GaussDiagramB n) : (reflect G).writhe = -G.writhe :=
  (Finset.sum_congr rfl fun _ _ => Units.val_neg _).trans (Finset.sum_neg_distrib _)

/-- Value. The positive and the negative virtual Hopf link are exchanged. -/
theorem reflect_virtualHopfDiagram (s : ℤˣ) :
    reflect (virtualHopfDiagram s) = virtualHopfDiagram (-s) :=
  rfl

/-- Value. The linking numbers, from each component to each other one, change their signs. -/
theorem directedLinking_reflect (G : GaussDiagramB n) (i j : Fin n) :
    (reflect G).directedLinking i j = -G.directedLinking i j := by
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_neg_distrib _)
  change (if _ then ((-G.sign a : ℤˣ) : ℤ) else 0) = _
  rw [Units.val_neg, ← neg_zero, ← apply_ite Neg.neg, neg_zero]
  rfl

/-- Property. The moves join two Gauss diagrams exactly if they join their reflections, so a virtual
link has a reflection. -/
theorem virtualEquiv_reflect_iff (G G' : GaussDiagramB n) :
    (reflect G).VirtualEquiv (reflect G') ↔ G.VirtualEquiv G' := by
  have key (G G' : GaussDiagramB n) (h : G.VirtualEquiv G') :
      (reflect G).VirtualEquiv (reflect G') := by
    induction h with
    | refl G => exact VirtualEquiv.refl _
    | symm G G' _ ih => exact VirtualEquiv.symm ih
    | trans G G' G'' _ _ ih ih' => exact VirtualEquiv.trans ih ih'
    | rel G G' h =>
      have hsub {A B : GaussDiagramB n} {ι : Fin A.arrows → Fin B.arrows}
          (h : IsSubdiagram A B ι) : IsSubdiagram (reflect A) (reflect B) ι :=
        ⟨h.1, h.2.1, fun b => congrArg Neg.neg (h.2.2 b)⟩
      refine Relation.EqvGen.rel _ _ ?_
      rcases h with ⟨ρ, σ, hc, hs⟩ | ⟨a, ι, h1, h2, h3⟩ | ⟨a, b, ι, hab, h1, hs, h2, h3, h4⟩ |
        ⟨a, b, c, o, σ, hab, hac, hbc, h1, h2, h3, h4, hs⟩
      · exact Or.inl ⟨ρ, σ, hc, fun a => congrArg Neg.neg (hs a)⟩
      · exact Or.inr (Or.inl ⟨a, ι, h1, h2, hsub h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a, b, ι, hab, h1, (neg_mul_neg _ _).trans hs, h2, h3,
          hsub h4⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨a, b, c, o, σ, hab, hac, hbc, ?_, ?_, h3, h4,
          fun x => congrArg Neg.neg (hs x)⟩))
        · change G.Follows (o * -G.sign a * -G.sign c) (tail a) (tail b)
          rwa [mul_neg, mul_neg, neg_mul, neg_neg]
        · change G.Follows (o * -G.sign a * -G.sign b) (head a) (tail c)
          rwa [mul_neg, mul_neg, neg_mul, neg_neg]
  exact ⟨fun h => by simpa only [reflect_reflect] using key _ _ h, key G G'⟩

/-- The reflection of the plane in the first coordinate axis. -/
noncomputable def planeReflection : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0, -p 1]
      map_add' := fun p q => by ext k; fin_cases k <;> simp [add_comm]
      map_smul' := fun c p => by ext k; fin_cases k <;> simp }

/-- The reflection is injective. -/
theorem planeReflection_injective : Function.Injective planeReflection := fun p q h => by
  ext k
  fin_cases k
  · exact congrFun (congrArg WithLp.ofLp h) 0
  · exact neg_injective (congrFun (congrArg WithLp.ofLp h) 1)

/-- The reflection changes the sign of the determinant of two vectors. -/
theorem planeDet_planeReflection (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (planeReflection u) (planeReflection v) = -planeDet u v := by
  change u 0 * -v 1 - -u 1 * v 0 = -(u 0 * v 1 - u 1 * v 0)
  ring

/-- The tangent vectors of the reflected curves are the reflected tangent vectors. -/
theorem deriv_planeReflection_comp (D : PlaneDiagram n) (i : Fin n) (t : ℝ) :
    deriv (planeReflection ∘ D i) t = planeReflection (deriv (D i) t) :=
  (planeReflection.hasFDerivAt.comp_hasDerivAt t
    ((D.contDiff i).differentiable (by simp) t).hasDerivAt).deriv

/-- The mirror image of a plane diagram in the first coordinate axis: the reflected curves with the
same overcrossings. -/
noncomputable def mirrorImage (D : PlaneDiagram n) : PlaneDiagram n where
  toFun i := planeReflection ∘ D i
  contDiff' i := planeReflection.contDiff.comp (D.contDiff i)
  periodic' i := (D.periodic i).comp planeReflection
  deriv_ne_zero' i t h := D.deriv_ne_zero i t (planeReflection_injective
    ((deriv_planeReflection_comp D i t).symm.trans (h.trans (map_zero planeReflection).symm)))
  transversal' i j s t h hne := by
    have h1 := (D.transversal (planeReflection_injective h) hne).map' planeReflection.toLinearMap
      (LinearMap.ker_eq_bot.2 planeReflection_injective)
    have h2 : planeReflection.toLinearMap ∘ ![deriv (D i) s, deriv (D j) t] =
        ![deriv (planeReflection ∘ D i) s, deriv (planeReflection ∘ D j) t] := by
      rw [deriv_planeReflection_comp, deriv_planeReflection_comp]
      exact funext fun k => by fin_cases k <;> rfl
    exact h2 ▸ h1
  no_triple' _ _ _ _ _ _ h h' :=
    D.no_triple (planeReflection_injective h) (planeReflection_injective h')
  IsOver := D.IsOver
  isOver_periodic' := D.isOver_periodic
  isOver_crossing' i s h := by
    obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing h
    exact ⟨j, t, congrArg planeReflection h1, h2⟩
  isOver_xor' _ _ _ _ h hne := D.isOver_xor (planeReflection_injective h) hne

/-- Property. The reflection of a Gauss diagram of a plane diagram is a Gauss diagram of its mirror
image in a line of the plane. -/
theorem hasGaussDiagram_mirrorImage {D : PlaneDiagram n} {G : GaussDiagramB n}
    (h : D.HasGaussDiagram G) : (mirrorImage D).HasGaussDiagram (reflect G) := by
  obtain ⟨ends, θ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨ends, θ, h1, h2, h3, fun a i j ha hb => ?_, fun i s j t hs hs' ht ht' hc =>
    h5 i s j t hs hs' ht ht' ⟨planeReflection_injective hc.1, hc.2⟩⟩
  obtain ⟨⟨e, ho, hu⟩, hsign⟩ := h4 a i j ha hb
  have hne := D.not_sameParam_of_over ho hu
  have e' : mirrorImage D i (θ (a, false)) = mirrorImage D j (θ (a, true)) :=
    congrArg planeReflection e
  refine ⟨⟨e', ho, hu⟩, ?_⟩
  have h0 := D.planeDet_deriv_ne_zero e hne
  have h6 : planeDet (deriv (mirrorImage D i) (θ (a, false)))
      (deriv (mirrorImage D j) (θ (a, true))) = _ :=
    (congrArg₂ planeDet (deriv_planeReflection_comp D i _) (deriv_planeReflection_comp D j _)).trans
      (planeDet_planeReflection _ _)
  have h7 := (mirrorImage D).localWrithe_of_over e' hne ho
  change -G.sign a = 1 ↔ (mirrorImage D).localWrithe (mirrorImage D i (θ (a, false))) = 1
  change G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1 at hsign
  rw [D.localWrithe_of_over e hne ho] at hsign
  rw [h7, h6]
  have hs : -G.sign a = 1 ↔ ¬ G.sign a = 1 := by
    rcases Int.units_eq_one_or (G.sign a) with h | h <;> rw [h] <;> decide
  rw [hs, hsign]
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [if_neg (by linarith), if_pos (by linarith)]
    decide
  · rw [if_pos h, if_neg (by linarith)]
    decide

/-- Property. A Gauss diagram comes from the plane exactly if its reflection does. -/
theorem isRealizable_reflect_iff (G : GaussDiagramB n) :
    (reflect G).IsRealizable ↔ G.IsRealizable := by
  have key (G : GaussDiagramB n) : G.IsRealizable → (reflect G).IsRealizable :=
    fun ⟨D, h⟩ => ⟨mirrorImage D, hasGaussDiagram_mirrorImage h⟩
  exact ⟨fun h => by simpa only [reflect_reflect] using key _ h, key G⟩

/-- Non-example. The reflection is not the exchange of the two branches at every crossing, which
also turns the arrows around: for two circles of which the first passes twice over the second, the
first still does after the reflection. -/
theorem reflect_ne_mirror :
    (reflect (overlapDiagram 1 1)).directedLinking 0 1 = -2 ∧
      (mirror (overlapDiagram 1 1)).directedLinking 0 1 = 0 := by
  decide

end Published2.VirtualLinkSanity
