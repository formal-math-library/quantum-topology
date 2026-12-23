/-
Tests for the moves between diagrams of links.
-/
import Canon.FloerAnalysis.Moves.Sanity
import Canon.Lemmas.Links2.LinkFloer.CrossedBasepoint
import Canon.Lemmas.Links2.LinkFloer.MoveExamples
import Canon.Lemmas.Links2.LinkFloer.Renumber
import Canon.Lemmas.Links2.LinkFloer.SphereAutomorphism
import Canon.Published2.HeegaardStabilisation.Sanity
import Canon.Published2.LinkFloer.Diagram.Sanity
import Canon.Published2.LinkFloer.Moves

/-!
# Tests for the moves between diagrams of links

* Without the numbers: two diagrams are related by a move of the library that carries the basepoints
  of either kind to each other exactly when a move leads from one to the other with its basepoints
  renumbered.  The same holds for each kind of move.
* Properties: a move keeps the number of basepoints, a diffeomorphism keeps the arcs of the link,
  and a stabilisation can be undone.
* Examples: an isotopy on the torus, a handleslide and a stabilisation on the sphere.
* No isotopy: on the sphere a circle does not move across a basepoint of either kind.
* The numbers matter: with two basepoints exchanged, a diagram of the unlink is not diffeomorphic to
  itself, and the stabilised diagram is not a stabilisation any more.
-/

namespace Published2.LinkFloer.MovesSanity

open Set FloerAnalysis LinkDiagram
open scoped Manifold ContDiff

variable {D D' : LinkDiagram}

/-! ### The moves without numbers -/

/-- A map that matches the numbered basepoints carries the sets of basepoints to each other. -/
theorem image_eq_of_matches {f : D.Surface → D'.Surface} (h : MatchesBasepoints D D' f) :
    f '' range D.w = range D'.w ∧ f '' range D.z = range D'.z := by
  obtain ⟨hk, h⟩ := h
  constructor <;> rw [← range_comp]
  · rw [← (finCongr hk).surjective.range_comp D'.w]
    exact congrArg range (funext fun i => (h i).1)
  · rw [← (finCongr hk).surjective.range_comp D'.z]
    exact congrArg range (funext fun i => (h i).2)

/-- A map that carries the sets of basepoints to each other matches them after a renumbering. -/
theorem exists_matches {f : D.Surface → D'.Surface} (hf : InjOn f (range D.w ∪ range D.z))
    (hw : f '' range D.w = range D'.w) (hz : f '' range D.z = range D'.z) :
    ∃ σ τ, MatchesBasepoints D (D'.renumberBasepoints σ τ) f := by
  obtain ⟨hk, σ, hσ⟩ := exists_perm_of_image_eq D.w_injective D'.w_injective
    (hf.mono subset_union_left) hw
  obtain ⟨_, τ, hτ⟩ := exists_perm_of_image_eq D.z_injective D'.z_injective
    (hf.mono subset_union_right) hz
  exact ⟨σ, τ, hk, fun i => ⟨hσ i, hτ i⟩⟩

/-- Renumbering does not change the sets of basepoints. -/
theorem range_renumber (D : LinkDiagram) (σ τ : Equiv.Perm (Fin D.k)) :
    range (D.renumberBasepoints σ τ).w = range D.w ∧
      range (D.renumberBasepoints σ τ).z = range D.z :=
  ⟨σ.surjective.range_comp D.w, τ.surjective.range_comp D.z⟩

/-- Without the numbers the diffeomorphisms are those of the library. -/
theorem areDiffeomorphic_iff (D D' : LinkDiagram) :
    PointedDiagram.AreDiffeomorphic D.toPointedDiagram (range D.z) D'.toPointedDiagram
      (range D'.z) ↔ ∃ σ τ, AreDiffeomorphic D (D'.renumberBasepoints σ τ) := by
  constructor
  · rintro ⟨e, he, hz⟩
    obtain ⟨σ, τ, h⟩ := exists_matches e.injective.injOn he.2.2.2 hz
    exact ⟨σ, τ, e, ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.trans (range_renumber D' σ τ).1.symm⟩, h⟩
  · rintro ⟨σ, τ, e, he, h⟩
    have h' := image_eq_of_matches h
    exact ⟨e, ⟨he.1, he.2.1, he.2.2.1, h'.1.trans (range_renumber D' σ τ).1⟩,
      h'.2.trans (range_renumber D' σ τ).2⟩

/-- Without the numbers the isotopies are those of the library. -/
theorem isIsotopic_iff (D D' : LinkDiagram) :
    PointedDiagram.IsIsotopic D.toPointedDiagram (range D.z) D'.toPointedDiagram (range D'.z) ↔
      ∃ σ τ, IsIsotopic D (D'.renumberBasepoints σ τ) := by
  constructor
  · rintro ⟨e, hw, hz, h⟩
    obtain ⟨σ, τ, he⟩ := exists_matches e.injective.injOn hw hz
    refine ⟨σ, τ, e, he, ?_⟩
    rw [(range_renumber D' σ τ).1, (range_renumber D' σ τ).2]
    exact h
  · rintro ⟨σ, τ, e, he, h⟩
    have h' := image_eq_of_matches he
    rw [(range_renumber D' σ τ).1, (range_renumber D' σ τ).2] at h h'
    exact ⟨e, h'.1, h'.2, h⟩

/-- Without the numbers the handleslides are those of the library. -/
theorem isHandleslide_iff (D D' : LinkDiagram) :
    PointedDiagram.IsHandleslide D.toPointedDiagram (range D.z) D'.toPointedDiagram (range D'.z) ↔
      ∃ σ τ, IsHandleslide D (D'.renumberBasepoints σ τ) := by
  constructor
  · rintro ⟨e, hw, hz, h⟩
    obtain ⟨σ, τ, he⟩ := exists_matches e.injective.injOn hw hz
    refine ⟨σ, τ, e, he, ?_⟩
    rw [(range_renumber D' σ τ).1, (range_renumber D' σ τ).2]
    exact h
  · rintro ⟨σ, τ, e, he, h⟩
    have h' := image_eq_of_matches he
    rw [(range_renumber D' σ τ).1, (range_renumber D' σ τ).2] at h h'
    exact ⟨e, h'.1, h'.2, h⟩

/-- Without the numbers the stabilisations at a point are those of pointed diagrams with further
points. -/
theorem isStabilisationAt_iff (D D' : LinkDiagram) (p : D.Surface) :
    HeegaardStabilisation.IsStabilisationAt D.toPointedDiagram (range D.z) D'.toPointedDiagram
        (range D'.z) p ↔ ∃ σ τ, IsStabilisationAt D (D'.renumberBasepoints σ τ) p := by
  constructor
  · rintro ⟨f, hf⟩
    have hinj : InjOn f (range D.w ∪ range D.z) := f.injOn.mono fun x hx => by
      rw [hf.source_eq]
      rintro rfl
      exact hf.notMem (hx.imp (fun h => Or.inr h) id)
    obtain ⟨σ, τ, h⟩ := exists_matches hinj hf.image_w hf.image_further
    exact ⟨σ, τ, f, ⟨hf.notMem, hf.source_eq, hf.image_further.trans (range_renumber D' σ τ).2.symm,
      hf.image_w.trans (range_renumber D' σ τ).1.symm, hf.contMDiffOn, hf.contMDiffOn_symm,
      hf.isOrientationPreservingOn, hf.exists_circles⟩, h⟩
  · rintro ⟨σ, τ, f, hf, h⟩
    exact ⟨f, hf.notMem, hf.source_eq, hf.image_further.trans (range_renumber D' σ τ).2,
      hf.image_w.trans (range_renumber D' σ τ).1, hf.contMDiffOn, hf.contMDiffOn_symm,
      hf.isOrientationPreservingOn, hf.exists_circles⟩

/-- If a map matches the basepoints after a renumbering in the target, it does so after one in the
source. -/
theorem exists_matches_source {f : D.Surface → D'.Surface} {σ τ : Equiv.Perm (Fin D'.k)}
    (h : MatchesBasepoints D (D'.renumberBasepoints σ τ) f) :
    ∃ σ' τ', MatchesBasepoints (D.renumberBasepoints σ' τ') D' f := by
  obtain ⟨hk, h⟩ := h
  change D.k = D'.k at hk
  have key : ∀ (ρ : Equiv.Perm (Fin D'.k)) (j : Fin D.k),
      ρ (Fin.cast hk ((finCongr hk).symm.permCongr ρ⁻¹ j)) = Fin.cast hk j := fun ρ j =>
    ρ.apply_symm_apply _
  refine ⟨(finCongr hk).symm.permCongr σ⁻¹, (finCongr hk).symm.permCongr τ⁻¹, hk, fun j => ⟨?_, ?_⟩⟩
  · exact ((h _).1).trans (congrArg D'.w (key σ j))
  · exact ((h _).2).trans (congrArg D'.z (key τ j))

/-- Without the numbers the moves are those of the library. -/
theorem isMove_iff (D D' : LinkDiagram) :
    PointedDiagram.IsMove D.toPointedDiagram (range D.z) D'.toPointedDiagram (range D'.z) ↔
      ∃ σ τ, IsMove D (D'.renumberBasepoints σ τ) := by
  have stab : ∀ D D' : LinkDiagram, PointedDiagram.IsStabilisation D.toPointedDiagram (range D.z)
      D'.toPointedDiagram (range D'.z) ↔ ∃ σ τ, IsStabilisation D (D'.renumberBasepoints σ τ) := by
    intro D D'
    rw [HeegaardStabilisation.Sanity.isStabilisation_iff]
    constructor
    · rintro ⟨p, h⟩
      obtain ⟨σ, τ, h⟩ := (isStabilisationAt_iff D D' p).1 h
      exact ⟨σ, τ, p, h⟩
    · rintro ⟨σ, τ, p, h⟩
      exact ⟨p, (isStabilisationAt_iff D D' p).2 ⟨σ, τ, h⟩⟩
  have back : PointedDiagram.IsStabilisation D'.toPointedDiagram (range D'.z) D.toPointedDiagram
      (range D.z) ↔ ∃ σ τ, IsStabilisation (D'.renumberBasepoints σ τ) D := by
    constructor
    · intro h
      obtain ⟨σ, τ, p, f, hf, h⟩ := (stab D' D).1 h
      obtain ⟨σ', τ', h'⟩ := exists_matches_source h
      refine ⟨σ', τ', p, f, ?_, h'⟩
      refine ⟨?_, hf.source_eq, ?_, ?_, hf.contMDiffOn, hf.contMDiffOn_symm,
        hf.isOrientationPreservingOn, hf.exists_circles⟩
      · rw [(range_renumber D' σ' τ').1, (range_renumber D' σ' τ').2]
        exact hf.notMem
      · exact (image_eq_of_matches h').2
      · exact (image_eq_of_matches h').1
    · rintro ⟨σ, τ, p, f, hf, h⟩
      rw [HeegaardStabilisation.Sanity.isStabilisation_iff]
      refine ⟨p, f, ?_, hf.source_eq, ?_, ?_, hf.contMDiffOn, hf.contMDiffOn_symm,
        hf.isOrientationPreservingOn, hf.exists_circles⟩
      · have := hf.notMem
        rwa [(range_renumber D' σ τ).1, (range_renumber D' σ τ).2] at this
      · rw [← (range_renumber D' σ τ).2]
        exact hf.image_further
      · rw [← (range_renumber D' σ τ).1]
        exact hf.image_w
  rw [PointedDiagram.IsMove, areDiffeomorphic_iff, isIsotopic_iff, isHandleslide_iff, stab, back]
  simp only [IsMove, exists_or]

/-! ### Properties -/

/-- Property. The inverse of a map that matches the basepoints matches them. -/
theorem matches_symm {f : D.Surface → D'.Surface} {g : D'.Surface → D.Surface}
    (hg : ∀ x, g (f x) = x) (h : MatchesBasepoints D D' f) : MatchesBasepoints D' D g := by
  obtain ⟨hk, h⟩ := h
  exact ⟨hk.symm, fun i => ⟨by rw [← hg (D.w _), (h _).1]; rfl, by rw [← hg (D.z _), (h _).2]; rfl⟩⟩

/-- Property. A map matches the basepoints as soon as it does so with the numbers written from one
and the same set. -/
theorem matches_of_eq {n : ℕ} (h : D.k = n) (h' : D'.k = n) {f : D.Surface → D'.Surface}
    (H : ∀ i : Fin n, f (D.w (Fin.cast h.symm i)) = D'.w (Fin.cast h'.symm i) ∧
      f (D.z (Fin.cast h.symm i)) = D'.z (Fin.cast h'.symm i)) : MatchesBasepoints D D' f := by
  subst h
  exact ⟨h'.symm, H⟩

/-- Property. For isotopies the two kinds of basepoints play the same role. -/
theorem isIsotopic_exchange : IsIsotopic D.exchange D'.exchange ↔ IsIsotopic D D' := by
  have key : ∀ {f : D.Surface → D'.Surface},
      MatchesBasepoints D.exchange D'.exchange f ↔ MatchesBasepoints D D' f :=
    ⟨fun ⟨h, h'⟩ => ⟨h, fun i => (h' i).symm⟩, fun ⟨h, h'⟩ => ⟨h, fun i => (h' i).symm⟩⟩
  refine exists_congr fun e => and_congr key ?_
  change IsSmoothCircleIsotopy (range D'.z ∪ range D'.w) _ _ ∧
    IsSmoothCircleIsotopy (range D'.z ∪ range D'.w) _ _ ↔ _
  rw [union_comm]
  exact Iff.rfl

/-- Property. The identity is a diffeomorphism of every diagram. -/
theorem areDiffeomorphic_refl (D : LinkDiagram) : AreDiffeomorphic D D :=
  ⟨Diffeomorph.refl _ _ _, PointedDiagram.isPointedDiffeomorphism_refl _, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Property. A move keeps the number of basepoints. -/
theorem k_eq_of_isMove (h : IsMove D D') : D.k = D'.k := by
  rcases h with ⟨_, _, h, _⟩ | ⟨_, ⟨h, _⟩, _⟩ | ⟨_, ⟨h, _⟩, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
  exacts [h, h, h, h, h.symm]

/-- Property. A diffeomorphism carries the arcs of the link to the arcs of the link: the same
numbered basepoints are joined. -/
theorem isJoined_iff_of_areDiffeomorphic (h : AreDiffeomorphic D D') :
    ∃ hk : D.k = D'.k, ∀ i j, D.IsJoined i j ↔ D'.IsJoined (Fin.cast hk i) (Fin.cast hk j) := by
  obtain ⟨e, he, hk, h⟩ := h
  have hU : ∀ (γ : Fin D.d → Circle → D.Surface) (γ' : Fin D'.d → Circle → D'.Surface),
      (range fun i => range (e ∘ γ i)) = range (range ∘ γ') →
        e '' (⋃ i, range (γ i))ᶜ = (⋃ i, range (γ' i))ᶜ := fun γ γ' hγ => by
    rw [image_compl_eq (f := e) e.bijective, image_iUnion]
    simp_rw [← range_comp]
    rw [← sUnion_range, hγ, sUnion_range]
    rfl
  have key : ∀ (A : Set D.Surface) (A' : Set D'.Surface), e '' A = A' → ∀ i, D.w i ∈ A → ∀ j,
      (D.z j ∈ connectedComponentIn A (D.w i) ↔
        D'.z (Fin.cast hk j) ∈ connectedComponentIn A' (D'.w (Fin.cast hk i))) := by
    rintro A _ rfl i hi j
    rw [← (h i).1, ← (h j).2]
    have := e.toHomeomorph.image_connectedComponentIn hi
    exact (e.injective.mem_set_image.symm.trans (Set.ext_iff.1 this _) :)
  exact ⟨hk, fun i j => or_congr
    (key _ _ (hU _ _ he.2.1) i (fun hi => D.w_notMem i (Or.inl hi)) j)
    (key _ _ (hU _ _ he.2.2.1) i (fun hi => D.w_notMem i (Or.inr hi)) j)⟩

/-- Property. A stabilisation carries a connected set off the lower circles and off the point of the
sum into one component of the new surface cut along the new lower circles. -/
theorem mem_component_of_isSumMap {p : D.Surface} {f : OpenPartialHomeomorph D.Surface D'.Surface}
    (hf : HeegaardStabilisation.IsSumMap D.toPointedDiagram (range D.z) D'.toPointedDiagram
      (range D'.z) p f) {N : Set D.Surface} (hN : IsPreconnected N)
    (hN' : N ⊆ (⋃ i, range (D.lower i))ᶜ \ {p}) {x y : D.Surface} (hx : x ∈ N) (hy : y ∈ N) :
    f y ∈ connectedComponentIn (⋃ i, range (D'.lower i))ᶜ (f x) := by
  have hs : N ⊆ f.source := fun q hq => hf.source_eq ▸ (hN' hq).2
  obtain ⟨a, b, -, ht, hl, -⟩ := hf.exists_circles
  refine (hN.image f (f.continuousOn.mono hs)).subset_connectedComponentIn
    (mem_image_of_mem f hx) ?_ (mem_image_of_mem f hy)
  rintro _ ⟨q, hq, rfl⟩ hmem
  obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
  rcases (hl.subset (mem_range_self i) : range (D'.lower i) ∈ _) with h | ⟨j, h⟩
  · exact ht.subset (f.map_source (hs hq)) (Or.inl (h ▸ hi))
  · obtain ⟨u, hu⟩ := h.superset hi
    refine (hN' hq).1 (mem_iUnion.2 ⟨j, u, f.injOn ?_ (hs hq) hu⟩)
    rw [hf.source_eq]
    rintro rfl
    exact hf.notMem (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨j, u, rfl⟩))))

/-- Property. A stabilisation is a move, and so is undoing it. -/
theorem isMove_of_isStabilisation (h : IsStabilisation D D') : IsMove D D' ∧ IsMove D' D :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h)))⟩

/-! ### Examples -/

section Examples

open Moves Canon.Models.RiemannSphereOnePoint GenusOneDiagrams PlaneCircles Metric
open scoped Real

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- Example. On the torus the upper circle of a diagram of the unknot moves to another place, off
the two basepoints: this is an isotopy. -/
theorem isIsotopic_crossed :
    IsIsotopic (crossed π exp_pi_ne_one secondPoint_ne_exp_pi)
      (crossed (3 * π / 4) exp_three_quarters_ne_one secondPoint_ne_exp_three_quarters) := by
  have h := isIsotopic_crossDiagram
  rw [← range_const (ι := Fin 1) (c := secondPoint)] at h
  obtain ⟨σ, τ, h⟩ := (isIsotopic_iff (crossed π exp_pi_ne_one secondPoint_ne_exp_pi)
    (crossed (3 * π / 4) exp_three_quarters_ne_one secondPoint_ne_exp_three_quarters)).1 h
  rwa [Subsingleton.elim σ 1, Subsingleton.elim τ 1] at h

/-- Non-example. An isotopy crosses no basepoint: the lower circle about `1` that separates `0` and
`2` from `-2` and `∞` does not move to the one about `-1` that separates `0` and `-2` from `2` and
`∞`, whether `2` and `-2` are the basepoints of the first kind or those of the second kind. -/
theorem not_isIsotopic_across :
    ¬ IsIsotopic right left ∧ ¬ IsIsotopic right.exchange left.exchange := by
  rw [isIsotopic_exchange, and_self]
  rintro ⟨e, ⟨hk, he⟩, h, -⟩
  have hid : ∀ x : OnePoint ℂ, e x = x := eq_self_of_fixed e (he (1 : Fin 2)).2 (he (0 : Fin 2)).2
    two_ne_zero (he (0 : Fin 2)).1
  have hl : (fun i => e ∘ right.lower i) = fun _ : Fin 1 => planeCircle 1 (3 / 2) :=
    funext fun i => funext fun u => hid _
  rw [hl] at h
  exact not_isSmoothCircleIsotopy_across (Or.inl ⟨(1 : Fin 2), rfl⟩) (Or.inr ⟨(1 : Fin 2), rfl⟩) h

/-- Example. On the sphere a lower circle slides over another one, off all basepoints: this is a
handleslide. -/
theorem isHandleslide_slide : IsHandleslide slideBefore slideAfter := by
  refine ⟨Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞,
    matches_of_eq slideBefore_eq.1 slideAfter_eq.1 fun i =>
      ⟨(slideBefore_eq.2.2 i).1.trans (slideAfter_eq.2.2 i).1.symm,
        (slideBefore_eq.2.2 i).2.trans (slideAfter_eq.2.2 i).2.symm⟩,
    Or.inr ⟨slideBefore_eq.2.1.trans slideAfter_eq.2.1.symm, Equiv.refl _, 0, 1, by decide,
      fun l hl => ?_, univ, ((↑) : ℂ → OnePoint ℂ), isOpen_univ, subset_univ _,
      OnePoint.coe_injective.injOn, contMDiff_coe.contMDiffOn, fun ζ _ => injective_mfderiv_coe ζ,
      ?_, fun l h1 h2 => ?_, ?_⟩⟩
  · fin_cases l
    · rfl
    · exact absurd rfl hl
  · rw [disjoint_right]
    rintro x (⟨m, rfl⟩ | ⟨m, rfl⟩) ⟨z, hz, hz'⟩ <;>
      rw [OnePoint.coe_injective hz', Manifold3.mem_discWithHoles_two_iff] at hz <;>
      change Fin 3 at m <;> fin_cases m <;> norm_num [SphereDiagrams.threePoints] at hz
  · fin_cases l <;> simp_all
  · rw [image_sphere_eq (by norm_num), image_sphere_eq (by norm_num),
      image_sphere_eq (by norm_num)]
    ext A
    simp [SphereDiagrams.slideLower, SphereDiagrams.slideLower']
    tauto

/-- Example. On the sphere with a diagram of the unlink a torus with two new circles replaces the
point `∞`: this is a stabilisation, and it is a move in both directions. -/
theorem isStabilisation_stabilised : IsStabilisationAt base stabilised OnePoint.infty ∧
    IsStabilisation base stabilised ∧ IsMove base stabilised ∧ IsMove stabilised base :=
  have h : IsStabilisationAt base stabilised OnePoint.infty :=
    ⟨_, isSumMap_stabilised.1, rfl, isSumMap_stabilised.2⟩
  ⟨h, ⟨_, h⟩, isMove_of_isStabilisation ⟨_, h⟩⟩

/-- Non-example. The numbers matter: the diagram of the unlink is not diffeomorphic to the same
diagram with the second basepoints exchanged, in which `w 0` and `z 0` lie on different components
of the link. -/
theorem not_areDiffeomorphic_renumber :
    ¬ AreDiffeomorphic Sphere.unlink
      (Sphere.unlink.renumberBasepoints 1 (Equiv.swap (0 : Fin 2) (1 : Fin 2))) := by
  intro h
  obtain ⟨hk, h⟩ := isJoined_iff_of_areDiffeomorphic h
  obtain ⟨hσ, hτ⟩ : _ ∧ _ := Sphere.linkDiagram_mem (hσ := _) (hτ := _)
  have key : ∀ i j : Fin 2, Sphere.unlink.IsJoined i j ↔ i = j := fun i j =>
    (DiagramSanity.isJoined_iff (D := Sphere.unlink) hσ hτ).trans (or_self_iff)
  have h0 := (h (0 : Fin 2) (0 : Fin 2)).1 ((key 0 0).2 rfl)
  exact absurd ((key 0 1).1 h0) (by decide)

/-- Non-example. A stabilisation keeps the numbers: with the second basepoints exchanged the torus
is no stabilisation of the diagram on the sphere. -/
theorem not_isStabilisationAt_renumber : ¬ IsStabilisationAt base
    (stabilised.renumberBasepoints 1 (Equiv.swap (0 : Fin 2) (1 : Fin 2))) OnePoint.infty := by
  rintro ⟨f, hf, hk, h⟩
  have hN : ∀ m : Fin 2, ((↑) : ℂ → OnePoint ℂ) '' ball (twoPoints m) (1 / 8) ⊆
      (⋃ i, range (base.lower i))ᶜ \ {OnePoint.infty} := by
    rintro m _ ⟨ζ, hζ, rfl⟩
    refine ⟨fun h => ?_, OnePoint.coe_ne_infty _⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact notMem_circle m false hζ ((coe_mem_range_planeCircle one_pos).1 hi)
  have key : ∀ {D' : LinkDiagram} {g : OpenPartialHomeomorph base.Surface D'.Surface}
      {i j : Fin D'.k}, HeegaardStabilisation.IsSumMap base.toPointedDiagram (range base.z)
        D'.toPointedDiagram (range D'.z) OnePoint.infty g → g (base.w (0 : Fin 2)) = D'.w i →
      g (base.z (0 : Fin 2)) = D'.z j →
      D'.z j ∈ connectedComponentIn (⋃ i, range (D'.lower i))ᶜ (D'.w i) := fun hg hi hj =>
    hi ▸ hj ▸ mem_component_of_isSumMap hg (isPreconnected_image_ball (twoPoints 0) (1 / 8)) (hN 0)
      (mem_image_of_mem _ (mem_ball_self (by norm_num))) (mem_image_of_mem _ (add_mem_ball 0))
  have h1 := key hf (h (0 : Fin 2)).1 (h (0 : Fin 2)).2
  have h2 := key isSumMap_stabilised.1 (isSumMap_stabilised.2 0).1 (isSumMap_stabilised.2 0).2
  exact absurd ((stabilised.lower_component_z (stabilised.w (0 : Fin 2)) fun h =>
    stabilised.w_notMem (0 : Fin 2) (Or.inl h)).unique h1 h2) (one_ne_zero (α := Fin 2))

end Examples

end Published2.LinkFloer.MovesSanity
