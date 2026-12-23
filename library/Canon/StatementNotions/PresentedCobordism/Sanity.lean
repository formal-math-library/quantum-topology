/-
Tests for the cobordism presented by a Kirby tangle.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery.Sanity
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Exists
import Canon.Lemmas.SingularHomology.UniverseCongr
import Canon.Lemmas.StatementNotions.EncircledArc.Presents
import Canon.Lemmas.StatementNotions.FrontSurgery.Presents
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugComposite
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugExists
import Canon.Lemmas.StatementNotions.RelativeCobordism.HandlebodyDiagrams
import Canon.Lemmas.StatementNotions.RelativeCobordism.IdentityDiagram
import Canon.Lemmas.StatementNotions.RelativeCobordism.MirrorSurgery
import Canon.Lemmas.StatementNotions.RelativeCobordism.TradedDots
import Canon.Lemmas.StatementNotions.RelativeCobordism.Values
import Canon.Lemmas.StatementNotions.RelativeHandlebody.CubeBody
import Canon.StatementNotions.PresentedCobordism
import Canon.StatementNotions.PresentedCobordism.Witnesses.Circles

/-!
# Tests for the cobordism presented by a Kirby tangle

The diagrams that present a cobordism are those of 2-handlebodies, and each of them presents one
class of cobordisms: what surgery on its closed components and digging along its arcs make from the
cube.  Diagrams on top of each other present the composite, diagrams side by side the sum, the
identity diagrams the identities.

The front boundary of a collar without handles is its front.  The empty diagram presents the cube,
one arc the cube with one tunnel, an arc through a dotted unknot `M_{0,1}`.  A circle with one curl
presents the cube too, a dotted unknot does not.  Dotted unknots may be traded for undotted circles.
-/

noncomputable section

open CategoryTheory FiniteTypeFoundations Kirby Metric MonoidalCategory TangleB Topology

namespace StatementNotions.PresentedCobordismSanity

/-- **The diagrams that present a cobordism are those of 2-handlebodies**: the diagrams with one arc
on every pair of ends. -/
theorem exists_presents_iff {s t : ℕ} (D : KirbyDiagram (2 * s) (2 * t)) :
    (∃ x, PresentsCobordism D x) ↔ ∃ f : HandlebodyCat.mk s ⟶ HandlebodyCat.mk t,
      HandlebodyCat.tangle f = KirbyTangleCat.homMk D :=
  exists_presentsCobordism_iff.trans exists_tangle_eq_iff.symm

/-- **A diagram presents at most one class of cobordisms.** -/
theorem presents_unique {s t : ℕ} {D : KirbyDiagram (2 * s) (2 * t)} {x y : CobordismClass t s}
    (hx : PresentsCobordism D x) (hy : PresentsCobordism D y) : x = y :=
  hx.unique hy

/-- **Surgery on the closed components and digging along the arcs** of a diagram without its dots
make what it presents from the cube. -/
theorem presents_iff_surgery {s t : ℕ} {D : KirbyDiagram (2 * s) (2 * t)} {x : CobordismClass t s} :
    PresentsCobordism D x ↔ ∃ (c m : ℕ) (K : KirbyTangle (t + s) c m)
      (S : FramedTangleB (t + s) (c + m)) (B : BottomTopTangle t s) (M : Cobordism t s),
      Draws D K ∧ K.eraseDots.FreeEndIsotopic S ∧ IsSurgeryOn S B ∧ IsDugFrom M B ∧
        CobordismClass.mk M = x :=
  presentsCobordism_iff_surgery

/-- **Diagrams on top of each other present the composite of the cobordisms.** -/
theorem presents_comp {r s t : ℕ} {D : KirbyDiagram (2 * r) (2 * s)}
    {E : KirbyDiagram (2 * s) (2 * t)} {x : CobordismClass s r} {y : CobordismClass t s}
    (hx : PresentsCobordism D x) (hy : PresentsCobordism E y) :
    PresentsCobordism (D.comp E) (CobordismClass.comp y x) :=
  hx.comp hy

/-- **Diagrams side by side present the sum of the cobordisms.** -/
theorem presents_tensor {s t s' t' : ℕ} {D : KirbyDiagram (2 * s) (2 * t)}
    {D' : KirbyDiagram (2 * s') (2 * t')} {x : CobordismClass t s} {x' : CobordismClass t' s'}
    (h : PresentsCobordism D x) (h' : PresentsCobordism D' x')
    {E : KirbyDiagram (2 * (s + s')) (2 * (t + t'))} (e : D.tensor D' ≍ E) :
    PresentsCobordism E (CobordismClass.tensor x x') :=
  h.tensor h' e

/-- **The identity diagram presents the product** of `F_s` and an interval, and nothing else: `s`
pairs of an arc at the bottom and one at the top, each pair through a dotted unknot. -/
theorem presents_idDiagram_iff (s : ℕ) (x : CobordismClass s s) :
    PresentsCobordism (idDiagram s) x ↔ x = CobordismClass.mk (Cobordism.identity s) :=
  ⟨fun h => h.unique (presentsCobordism_idDiagram s), fun h => h ▸ presentsCobordism_idDiagram s⟩

/-- **`M_{0,0}` is the cube.** -/
theorem baseHandlebody_zero_zero : baseHandlebody 0 0 = standardCube := by
  rw [baseHandlebody, image_standardHandlebody_zero]
  exact (congrArg (standardCube ∪ ·) image_mirror_standardHandlebody_zero).trans (Set.union_self _)

/-- **The front boundary of a collar without handles** is its front, a copy of the 3-manifold. -/
theorem exists_homeomorph_frontBoundary_of_isEmpty {M ι : Type} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [TopologicalSpace ι] [IsEmpty ι]
    (τ : ι × Circle × closedBall (0 : ℂ) 1 → M) :
    ∃ e : M ≃ₜ RelativeHandlebody.frontBoundary τ,
      ∀ q, (e q : RelativeHandlebody τ) = RelativeHandlebody.front τ q := by
  have hf : IsEmbedding (RelativeHandlebody.front τ) := by
    refine (GluedSpace.isClosedEmbedding_inl ?_ ?_).isEmbedding.comp (isEmbedding_prodMkLeft _) <;>
      exact Continuous.isClosedEmbedding (continuous_of_const fun x => isEmptyElim x.1)
        fun x => isEmptyElim x.1
  have h : Set.range (RelativeHandlebody.front τ) = RelativeHandlebody.frontBoundary τ := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun q =>
      Or.inl ⟨q, fun i => isEmptyElim i, rfl⟩) (Set.union_subset (Set.image_subset_range _ _) ?_)
    rintro _ ⟨p, -, -⟩
    exact isEmptyElim p.1
  exact ⟨hf.toHomeomorph.trans (.setCongr h), fun _ => rfl⟩

/-- **The empty diagram presents the cube**, the identity of genus zero, and nothing else. -/
theorem presents_empty_iff (x : CobordismClass 0 0) :
    PresentsCobordism (s := 0) (t := 0) (KirbyDiagram.id 0) x ↔
      x = CobordismClass.mk (Cobordism.identity 0) :=
  ⟨fun h => h.unique presentsCobordism_id_zero, fun h => h ▸ presentsCobordism_id_zero⟩

/-- **The empty diagram presents `M_{0,0}`**, the front boundary of its collar without handles, and
nothing else. -/
theorem presents_empty_iff_homeomorph {M : Cobordism 0 0} :
    PresentsCobordism (s := 0) (t := 0) (KirbyDiagram.id 0) (CobordismClass.mk M) ↔
      ∃ e : M.carrier ≃ₜ baseHandlebody 0 0, ∀ p, (e (M.param p) : Space) = p := by
  rw [presents_empty_iff, ← mk_emptyTangle]
  constructor
  · intro h
    obtain ⟨E, hE, -⟩ := Cobordism.equivalent_of_mk_eq h
    exact ⟨E.trans (.setCongr baseHandlebody_zero_zero.symm), fun p => congrArg Subtype.val (hE p)⟩
  · rintro ⟨e, he⟩
    exact Quot.sound (Cobordism.equivalent_of_homeomorph
      (e.trans (.setCongr baseHandlebody_zero_zero)) fun p => Subtype.ext (he p))

/-- **An arc at the bottom presents the cube with one tunnel**, over the surface of genus one. -/
theorem presents_cap {M : Cobordism 0 1}
    (h : PresentsCobordism (s := 1) (t := 0) KirbyDiagram.cap (CobordismClass.mk M)) :
    ∃ e : M.carrier ≃ₜ tunnelCube 1, ∀ q, (e (M.bottom q) : Space) = q := by
  obtain ⟨N, hN⟩ := exists_digging (twistedBottomTangle 0)
  obtain ⟨E, hE, -⟩ := Cobordism.equivalent_of_mk_eq (h.unique (presentsCobordism_iff.2
    ⟨_, _, _, .cap false, 0, _, _, N, isMember_halfArc,
      (SurgerySanity.arc_isSurgeryPresentation 0).2, hN, rfl⟩))
  obtain ⟨e, he⟩ := exists_homeomorph_tunnelCube_bottom hN
  exact ⟨E.trans e, fun q => (congrArg (fun x => (e x : Space)) (hE _)).trans (he q)⟩

/-- **An arc at the top presents the cube with one tunnel**, under the surface of genus one. -/
theorem presents_cup {M : Cobordism 1 0}
    (h : PresentsCobordism (s := 0) (t := 1) KirbyDiagram.cup (CobordismClass.mk M)) :
    ∃ e : M.carrier ≃ₜ tunnelCube 1, ∀ q, (e (M.top q) : Space) = q :=
  h.exists_homeomorph_of_cup

/-- **An arc through a dotted unknot presents `M_{0,1}`**, with the boundary that it has in space,
and nothing else: the handles of the arc and of the dot cancel. -/
theorem presents_arc_through_ring_iff {M : Cobordism 1 0} :
    PresentsCobordism (s := 0) (t := 1)
        (KirbyDiagram.cup.comp ((KirbyDiagram.ring 1).tensor (KirbyDiagram.id 1)))
        (CobordismClass.mk M) ↔
      ∃ e : M.carrier ≃ₜ baseHandlebody 0 1, ∀ p, (e (M.param p) : Space) = p :=
  presentsCobordism_encircledArc

/-- **A circle with one curl presents the cube**: its framing is `-1`. -/
theorem presents_curl_iff (x : CobordismClass 0 0) :
    PresentsCobordism (s := 0) (t := 0)
        (KirbyDiagram.cup.comp ((KirbyDiagram.crossing 1 1).comp KirbyDiagram.cap)) x ↔
      x = CobordismClass.mk (Cobordism.identity 0) := by
  have h1 : IsSurgeryOn (g := 0) (f := 0) (FramedTangleB.twistedRing (-1)) emptyTangle :=
    isSurgeryOn_mirror (S := FramedTangleB.twistedRing 1) rfl rfl (fun j t => by simp)
      (fun j t => by simp [FramedTangleB.twistedRing])
      SurgerySanity.ring_one_isSurgeryPresentation.2
  have h := presentsCobordism_of_isSurgeryOn
    ((DrawsClass.cup true).comp ((DrawsClass.crossing [true] [false]).comp (.cap true)))
    isMember_curl h1
  rw [mk_emptyTangle] at h
  exact ⟨fun hx => hx.unique h, fun e => e ▸ h⟩

/-- **A circle with one curl of the other sign presents the cube**: its framing is `1`. -/
theorem presents_curl_inv_iff (x : CobordismClass 0 0) :
    PresentsCobordism (s := 0) (t := 0)
        (KirbyDiagram.cup.comp ((KirbyDiagram.crossingInv 1 1).comp KirbyDiagram.cap)) x ↔
      x = CobordismClass.mk (Cobordism.identity 0) := by
  have h := presentsCobordism_of_isSurgeryOn
    ((DrawsClass.cup true).comp ((DrawsClass.crossingInv [false] [true]).comp (.cap true)))
    isMember_curl_inv SurgerySanity.ring_one_isSurgeryPresentation.2
  rw [mk_emptyTangle] at h
  exact ⟨fun hx => hx.unique h, fun e => e ▸ h⟩

/-- **A dotted unknot presents no cube**: it stands for a 1-handle, and what it presents has not the
homology of the cube. -/
theorem not_isHomologyCube_of_presents_ring {M : Cobordism 0 0}
    (h : PresentsCobordism (s := 0) (t := 0) (KirbyDiagram.ring 0) (CobordismClass.mk M)) :
    ¬ M.IsHomologyCube := by
  intro hM
  obtain ⟨B, hB⟩ := SurgerySanity.areTubesOf_ring_zero.exists_isFilledBy
  have hS : IsSurgeryOn (FramedTangleB.twistedRing 0) B :=
    ⟨_, _, SurgerySanity.areTubesOf_ring_zero, hB⟩
  obtain ⟨E, -⟩ := Cobordism.equivalent_of_mk_eq (h.unique
    (presentsCobordism_of_isSurgeryOn (drawsClass_meridianCircle []).ring isMember_ring hS))
  exact SurgerySanity.ring_zero_not_isSurgeryPresentation B
    ⟨AlgebraicTopology.HasHomologyOfPoint.of_homeomorph ℤ E hM, hS⟩

/-- **A dotted unknot round strands may be traded** for an undotted circle without curls round the
same strands, whatever the rest of the diagram. -/
theorem presents_trade {s t a n b : ℕ} (L : KirbyDiagram (2 * s) (a + n + b))
    (U : KirbyDiagram (a + n + b) (2 * t)) (x : CobordismClass t s) :
    PresentsCobordism (L.comp ((((KirbyDiagram.id a).tensor (KirbyDiagram.ring n)).tensor
        (KirbyDiagram.id b)).comp U)) x ↔
      PresentsCobordism (L.comp ((((KirbyDiagram.id a).tensor
        (KirbyDiagram.meridianCircle n)).tensor (KirbyDiagram.id b)).comp U)) x :=
  have key {D E : KirbyDiagram n n} (h : DrawsMore D E) :=
    (DrawsMore.refl L).comp ((((DrawsMore.refl (KirbyDiagram.id a)).tensor h).tensor
      (.refl (KirbyDiagram.id b))).comp (.refl U))
  ⟨(key drawsMore_ring).presentsCobordism, (key drawsMore_meridianCircle).presentsCobordism⟩

end StatementNotions.PresentedCobordismSanity

end
