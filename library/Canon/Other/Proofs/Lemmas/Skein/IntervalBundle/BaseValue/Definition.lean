import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChange
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents
import Canon.Other.Proofs.Skein.IntervalBundle
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The value of a link without crossing

The shadow of a link without crossing on the surface is a family of disjoint simple closed curves.
Its value is the multicurve of those that bound no disc, times one loop value for each that does
and one framing value for each full turn.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

/-- The set is the image of the circle under an embedding of the closed disc. -/
def IsDiscBoundary (S : Set F) : Prop :=
  ∃ f : Metric.closedBall (0 : ℂ) 1 → F, IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = S

omit [ChartedSpace H F] in
/-- A homeomorphism carries boundaries of discs to boundaries of discs. -/
lemma IsDiscBoundary.image {G : Type*} [TopologicalSpace G] {S : Set F} (h : IsDiscBoundary S)
    (e : F ≃ₜ G) : IsDiscBoundary (e '' S) := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨e ∘ f, e.isEmbedding.comp hf, image_comp _ _ _⟩

omit [ChartedSpace H F] in
/-- A homeomorphism keeps being the boundary of a disc. -/
lemma isDiscBoundary_image_iff {G : Type*} [TopologicalSpace G] {S : Set F} (e : F ≃ₜ G) :
    IsDiscBoundary (e '' S) ↔ IsDiscBoundary S :=
  ⟨fun h => by simpa [image_image] using h.image e.symm, fun h => h.image e⟩

/-- A curve bounds a disc when its range is the boundary of one. -/
lemma SimpleClosedCurve.boundsDisc_iff (γ : SimpleClosedCurve I F) :
    γ.BoundsDisc ↔ IsDiscBoundary γ.range := Iff.rfl

/-- Simple diagrams with the same points are isotopic. -/
lemma SimpleDiagram.isIsotopic_of_support_eq {D D' : SimpleDiagram I F}
    (h : D.support = D'.support) : D.IsIsotopic D' :=
  ⟨fun i _ => D.component i, fun i => (D.component i).contMDiff_toFun.comp contMDiff_snd,
    fun _ => D.disjoint, fun _ => rfl, h⟩

namespace FramedLink

variable {R : Type*} [CommRing R] {p : M → F} {L : FramedLink J M}

/-- The points of the shadow of a component. -/
def shadowRange (L : FramedLink J M) (p : M → F) (i : Fin L.numComponents) : Set F :=
  range fun t => p (L.curve i t)

/-- The number of components whose shadow bounds a disc. -/
def numTrivial (L : FramedLink J M) (p : M → F) : ℕ :=
  {i | IsDiscBoundary (L.shadowRange p i)}.ncard

/-- The shadow of the components whose shadow bounds no disc. -/
def essentialShadow (L : FramedLink J M) (p : M → F) : Set F :=
  ⋃ i ∈ {i | ¬IsDiscBoundary (L.shadowRange p i)}, L.shadowRange p i

open Classical in
variable (I) in
/-- The multicurve of a diagram with the points of the essential shadow, the empty one if there
is no such diagram. -/
def shadowMulticurve (L : FramedLink J M) (p : M → F) : Multicurve I F :=
  if h : ∃ D : SimpleDiagram I F, D.support = L.essentialShadow p then Multicurve.mk h.choose
  else Multicurve.mk (SimpleDiagram.empty I F)

/-- The multicurve of the shadow is that of every diagram with its points. -/
lemma shadowMulticurve_eq {D : SimpleDiagram I F} (h : D.support = L.essentialShadow p) :
    L.shadowMulticurve I p = Multicurve.mk D := by
  have h' : ∃ D : SimpleDiagram I F, D.support = L.essentialShadow p := ⟨D, h⟩
  rw [shadowMulticurve, dif_pos h']
  exact Quot.sound (SimpleDiagram.isIsotopic_of_support_eq (h'.choose_spec.trans h.symm))

omit [TopologicalSpace F] [ChartedSpace H F] in
/-- Where no two points of the link lie over one point, the projection is injective on it. -/
lemma injOn_of_shadowCrossings_eq_empty (h : L.shadowCrossings p = ∅) : InjOn p L.image :=
  fun y hy z hz e => by_contra fun hne =>
    (h.subset ⟨y, hy, z, hz, hne, rfl, e.symm⟩ : p y ∈ (∅ : Set F)).elim

/-- The shadow of a component of a link without crossing, as a simple closed curve. -/
def shadowCurve (L : FramedLink J M) (hp : ContMDiff J I ∞ p) (hr : L.IsRegularShadow I p)
    (h : L.shadowCrossings p = ∅) (i : Fin L.numComponents) : SimpleClosedCurve I F where
  toFun t := p (L.curve i t)
  contMDiff_toFun := hp.comp (L.contMDiff_curve i)
  periodic t := congrArg p (L.periodic_curve i t)
  injective_mod s t e := (L.isFramedLinkBand.injective i i s t
    (injOn_of_shadowCrossings_eq_empty h (mem_image_iff.2 ⟨i, s, rfl⟩)
      (mem_image_iff.2 ⟨i, t, rfl⟩) e)).2
  immersion := hr.immersed i

omit [TopologicalSpace F] [ChartedSpace H F] in
/-- Different components of a link without crossing have disjoint shadows. -/
lemma disjoint_shadowRange (h : L.shadowCrossings p = ∅) {i j : Fin L.numComponents}
    (hij : i ≠ j) : Disjoint (L.shadowRange p i) (L.shadowRange p j) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, rfl⟩ ⟨t, ht⟩
  exact hij (L.isFramedLinkBand.injective i j s t (injOn_of_shadowCrossings_eq_empty h
    (mem_image_iff.2 ⟨i, s, rfl⟩) (mem_image_iff.2 ⟨j, t, rfl⟩) ht.symm)).1

/-- The essential shadow of a link without crossing is that of a simple diagram, whose components
are the shadows of the components that bound no disc. -/
theorem exists_essentialDiagram (hp : ContMDiff J I ∞ p) (hr : L.IsRegularShadow I p)
    (h : L.shadowCrossings p = ∅) :
    ∃ (D : SimpleDiagram I F)
      (e : Fin D.numComponents ≃ {i // ¬IsDiscBoundary (L.shadowRange p i)}),
      D.support = L.essentialShadow p ∧ ∀ k t, D.component k t = p (L.curve (e k) t) := by
  classical
  let e := (Fintype.equivFin {i // ¬IsDiscBoundary (L.shadowRange p i)}).symm
  refine ⟨⟨_, fun k => L.shadowCurve hp hr h (e k), fun k l hkl =>
    disjoint_shadowRange h fun he => hkl (e.injective (Subtype.ext he)), fun k => (e k).2⟩,
    e, ?_, fun _ _ => rfl⟩
  ext x
  simp only [SimpleDiagram.support, essentialShadow, mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨e k, (e k).2, hk⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨e.symm ⟨i, hi⟩, by rw [e.apply_symm_apply]; exact hx⟩

variable [FiniteDimensional ℝ E'] {o : ManifoldOrientation J M}

variable (I) in
/-- The value of a link without crossing: the multicurve of its essential shadow, times one loop
value for each other component and one framing value for each full turn. -/
def baseValue (A : Rˣ) (w : Skein.TurnForms o) (p : M → F) (L : FramedLink J M) :
    Multicurve I F →₀ R :=
  Finsupp.single (L.shadowMulticurve I p)
    ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ L.numTrivial p *
      ↑((-(A ^ 3)) ^ (Skein.halfTurns I w p L / 2) : Rˣ))

/-- A framed lift of a simple diagram has a unit multiple of the basis element of its class. -/
theorem exists_baseValue_framedLift (A : Rˣ) (w : Skein.TurnForms o) {s : F → M}
    (hs : ∀ x, p (s x) = x) {D : SimpleDiagram I F} (hL : D.IsFramedLift s L) :
    ∃ u : Rˣ, L.baseValue I A w p = Finsupp.single (Multicurve.mk D) (u : R) := by
  obtain ⟨-, e, he⟩ := hL
  have hrange : ∀ k, L.shadowRange p (e k) = (D.component k).range := fun k => by
    simp only [shadowRange, he, hs]
    rfl
  have hess : ∀ i, ¬IsDiscBoundary (L.shadowRange p i) := fun i => by
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [hrange]
    exact D.not_boundsDisc k
  have hD : D.support = L.essentialShadow p := by
    simp only [SimpleDiagram.support, essentialShadow, ← hrange]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨e k, hess _, hk⟩, fun ⟨i, _, hx⟩ => ⟨e.symm i, by simpa using hx⟩⟩
  refine ⟨(-(A ^ 3)) ^ (Skein.halfTurns I w p L / 2), ?_⟩
  rw [baseValue, shadowMulticurve_eq hD, numTrivial,
    show {i | IsDiscBoundary (L.shadowRange p i)} = ∅ from eq_empty_of_forall_notMem hess,
    ncard_empty, pow_zero, one_mul]

end FramedLink

end Canon
