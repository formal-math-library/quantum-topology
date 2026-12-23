/-
Tests for the Khovanov spectrum of a framed flow category.
-/
import Canon.Khovanov.SpectrumLeft.Sanity
import Canon.Lemmas.StatementNotions.KhovanovFlow.Spectrum
import Canon.Lemmas.StatementNotions.KhovanovFlow.Wedge
import Canon.StatementNotions.FlowSpectrum
import Canon.StatementNotions.Permutohedron.Sanity

/-!
# Tests for the Khovanov spectrum of a framed flow category

The tests use the Khovanov spectra `KhovanovB.IsSpectrum` that Lawson, Lipshitz and Sarkar make from
spatial refinements, the round circle, the diagrams of the unknot with one positive and with one
negative crossing, and the sphere spectrum `(S⁰, 0)`.

* Examples: every oriented diagram has Khovanov spectra for every set of quantum gradings, with
  either ladybug matching.
* Link with the other model: every spectrum is stably equivalent to one made from a spatial
  refinement, and conversely.
* The Khovanov flow category: its objects are the Khovanov generators, and its morphisms of one step
  are the terms of the Khovanov differential.
* Values: the Khovanov spectra of the three diagrams of the unknot in the quantum gradings `1` and
  `-1` are the sphere spectrum, up to stable equivalence; their reduced cohomology is Khovanov
  homology in every bidegree. If there is no generator, then the space is a point.
* The quantum gradings: the spectrum of all quantum gradings is the wedge of spectra in the single
  ones; for the round circle it is a wedge of two spheres.
* Values: the degree of a spectrum is at most minus the number of the negative crossings.
* The left pair: on a diagram without ladybug configurations there is no difference, and in general
  the spectra made with the left pair are those of the diagram turned over. Their reduced cohomology
  is Khovanov homology too.
* Non-examples: a point, and the formal suspensions `(S⁰, m)` for `m ≠ 0`, for the unknot.
-/

namespace StatementNotions.FlowSpectrumSanity

open CategoryTheory Diagram KhovanovB

variable {D : PD} {o : D.Orientation} {J : Set ℤ} {X X' : Topology.FormalSuspension.{0}}

/-! ### Examples and the link with the other model -/

/-- Example. Every oriented diagram has Khovanov spectra for every set of quantum gradings, with
either ladybug matching. -/
theorem exists_isFlowSpectrum (D : PD) (o : D.Orientation) (J : Set ℤ) :
    (∃ X, IsFlowSpectrum D o J X) ∧ ∃ X, IsFlowSpectrumLeft D o J X :=
  ⟨StatementNotions.exists_isFlowSpectrum D o J, exists_isFlowSpectrumLeft D o J⟩

/-- Property. A Khovanov spectrum is stably equivalent to one made from a spatial refinement of a
Khovanov functor. -/
theorem exists_isSpectrum_stablyEquivalent (h : IsFlowSpectrum D o J X) :
    ∃ X', IsSpectrum D o J X' ∧ X.StablyEquivalent X' :=
  h.exists_isSpectrum

/-- Property. A Khovanov spectrum made from a spatial refinement is stably equivalent to one made
from a framed flow category. -/
theorem exists_isFlowSpectrum_stablyEquivalent (h : IsSpectrum D o J X') :
    ∃ X, IsFlowSpectrum D o J X ∧ X.StablyEquivalent X' := by
  obtain ⟨F, hF, k, R, rfl⟩ := h
  obtain ⟨Y, hY⟩ := KhovanovFlow.exists_isFlowRealization F
  exact ⟨_, ⟨F, Y, hF, hY, rfl⟩, (hY.stablyEquivalent_realization R).suspend _⟩

/-! ### The Khovanov flow category -/

/-- Property. The objects of the Khovanov flow category are the Khovanov generators of the diagram
in the given quantum gradings, each over the vertex of its state. Let the vertex of `x` be that of
`y` with one coordinate changed from `0` to `1`. Then there is one morphism from `x` to `y` if the
generator of `x` occurs in the Khovanov differential of that of `y`, and none otherwise. -/
theorem exists_equiv_generators
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}} (hF : IsBurnsideFunctor D o J F) :
    ∃ e : FlowCategory F ≃ {x : EnhancedState D // x.qDegree +
        (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J},
      (∀ x, (e x).1.state = x.vertex.vertex) ∧
      ∀ (x y : FlowCategory F) (c : D.Crossing), y.vertex.vertex c = false →
        x.vertex.vertex = Function.update y.vertex.vertex c true →
          Nat.card (x ⟶ y) = if differentialCoeff D (e x).1 (e y).1 = 0 then 0 else 1 := by
  obtain ⟨e, he, -⟩ := hF
  refine ⟨⟨fun x => ⟨⟨x.vertex.vertex, (e _ x.element).1⟩, (e _ x.element).2⟩,
    fun z => ⟨⟨z.1.state⟩, (e _).symm ⟨z.1.label, z.2⟩⟩,
    fun x => congrArg (Sigma.mk x.vertex) ((e _).symm_apply_apply _),
    fun z => Subtype.ext (congrArg (EnhancedState.mk z.1.state)
      (congrArg Subtype.val ((e _).apply_symm_apply _)))⟩, fun x => rfl, ?_⟩
  rintro ⟨⟨_⟩, a⟩ ⟨⟨s⟩, b⟩ c hc rfl
  have f : (⟨Function.update s c true⟩ : Burnside.Cube D.numCrossings) ⟶ ⟨s⟩ :=
    ⟨⟨le_update_iff.2 ⟨Bool.le_true _, fun _ _ => le_rfl⟩⟩⟩
  have : Unique ((⟨Function.update s c true⟩ : Burnside.Cube D.numCrossings) ⟶ ⟨s⟩) :=
    ⟨⟨f⟩, fun g => Subsingleton.elim g f⟩
  have hd : dropped (⟨Function.update s c true⟩ : Burnside.Cube D.numCrossings) ⟨s⟩ = {c} := by
    ext i
    by_cases hi : i = c
    · subst hi
      simp [dropped, show s i = false from hc]
    · simp [dropped, hi]
  have hp : Nat.card (permutohedron
      (dropped (⟨Function.update s c true⟩ : Burnside.Cube D.numCrossings) ⟨s⟩)) = 1 := by
    rw [hd, PermutohedronSanity.permutohedron_singleton]
    exact Nat.card_unique
  refine (Nat.card_prod _ _).trans ?_
  rw [hp, mul_one]
  exact (Nat.card_congr (Equiv.uniqueSigma _)).trans (he s c hc _ a b)

/-! ### The quantum gradings -/

/-- Property. A Khovanov spectrum for all quantum gradings is the wedge of Khovanov spectra in the
single quantum gradings: the source's `X_Kh` is the wedge of its `X^j_Kh`. -/
theorem exists_isColimit (h : IsFlowSpectrum D o Set.univ X) :
    ∃ (Y : ℤ → PointedTopCat.{0}) (f : ∀ j, Y j ⟶ X.space),
      (∀ j, IsFlowSpectrum D o {j} ⟨Y j, X.degree⟩) ∧
        Nonempty (Limits.IsColimit (Limits.Cofan.mk X.space f)) :=
  IsFlowSpectrum.exists_isColimit (fun _ _ h => Set.disjoint_singleton.2 h)
    (by rwa [Set.iUnion_of_singleton])

/-! ### Values -/

/-- Value. The degree of a Khovanov spectrum of a diagram with `n₋` negative crossings is at most
`-n₋`. -/
theorem degree_le (h : IsFlowSpectrum D o J X) :
    X.degree ≤ -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) := by
  obtain ⟨F, Y, -, ⟨N, b, d, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, rfl⟩ := h
  simp only [Topology.FormalSuspension.suspend]
  omega

/-- Value. In the quantum gradings `1` and `-1` every Khovanov spectrum of the round circle is
stably equivalent to the sphere spectrum. -/
theorem stablyEquivalent_sphereSpectrum_unknot {o : Example.unknot.Orientation} {j : ℤ}
    (hj : j = 1 ∨ j = -1) (h : IsFlowSpectrum Example.unknot o {j} X) :
    X.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0) := by
  obtain ⟨X', h', hX⟩ := h.exists_isSpectrum
  exact hX.trans (SpectrumSanity.stablyEquivalent_sphereSpectrum_of_isSpectrum_unknot o hj h')

/-- Value. In the other quantum gradings the round circle has no Khovanov generator, and the space
of a Khovanov spectrum is a point. -/
theorem subsingleton_unknot {o : Example.unknot.Orientation} {j : ℤ} (hj : ¬ (j = 1 ∨ j = -1))
    (h : IsFlowSpectrum Example.unknot o {j} X) : Subsingleton X.space.right := by
  obtain ⟨F, Y, hF, ⟨N, b, d, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, rfl⟩ := h
  have hE := SpectrumSanity.isEmpty_vertex_unknot hj hF
  have : IsEmpty (FlowCategory F) := ⟨fun x => by
    obtain ⟨v, a⟩ := x
    obtain rfl : v = SpectrumSanity.vertexZero :=
      congrArg Burnside.Cube.mk (funext fun i => i.elim0)
    exact hE.elim a⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨a | a, rfl⟩ := Quot.exists_rep a
  · obtain ⟨b | b, rfl⟩ := Quot.exists_rep b
    · rfl
    · exact isEmptyElim b.1
  · exact isEmptyElim a.1

/-- Value. For all quantum gradings every Khovanov spectrum of the round circle is stably equivalent
to the `k`-fold desuspension of a wedge of two `k`-dimensional spheres, for some `k`: the wedge of
the spectra in the quantum gradings `1` and `-1`. -/
theorem stablyEquivalent_wedge_unknot {o : Example.unknot.Orientation}
    (h : IsFlowSpectrum Example.unknot o Set.univ X) :
    ∃ (X' : Topology.FormalSuspension.{0}) (k : ℕ) (e : X'.space.right ≃ₜ BoxMap.Wedge Bool k),
      X.StablyEquivalent X' ∧ X'.degree = -(k : ℤ) ∧ e X'.space.pt = BoxMap.Wedge.base := by
  obtain ⟨X', h', hX⟩ := h.exists_isSpectrum
  obtain ⟨k, hk, e, he⟩ := SpectrumSanity.isSpectrum_unknot_univ h'
  exact ⟨X', k, e, hX, hk, he⟩

/-- Value. The Khovanov spectra of the diagram of the unknot with one positive crossing in the
quantum grading `-1`, and of the diagram with one negative crossing in the quantum grading `1`, are
stably equivalent to the sphere spectrum. The second ones have a cell of dimension one, because the
generator lies over the vertex `1` of the cube, and are desuspended once. -/
theorem stablyEquivalent_sphereSpectrum_kink :
    (IsFlowSpectrum Example.kink Example.kinkOrientation {-1} X →
        X.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0)) ∧
      (IsFlowSpectrum Example.kinkNeg Example.kinkNegOrientation {1} X →
        X.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨X', h', hX⟩ := h.exists_isSpectrum
    exact hX.trans (SpectrumSanity.stablyEquivalent_sphereSpectrum_of_isSpectrum_kink h')
  · obtain ⟨X', h', hX⟩ := h.exists_isSpectrum
    exact hX.trans (SpectrumSanity.stablyEquivalent_sphereSpectrum_of_isSpectrum_kinkNeg h')

/-- Value. In the quantum grading `3` the diagram with one positive crossing has two generators with
a morphism between them, and the two cells of a Khovanov spectrum cancel: it is stably equivalent to
a point. The same holds for the diagram with one negative crossing in the quantum grading `-3`. -/
theorem stablyEquivalent_point_kink :
    (IsFlowSpectrum Example.kink Example.kinkOrientation {3} X →
        X.StablyEquivalent ⟨FormalSuspensionSanity.point, 0⟩) ∧
      (IsFlowSpectrum Example.kinkNeg Example.kinkNegOrientation {-3} X →
        X.StablyEquivalent ⟨FormalSuspensionSanity.point, 0⟩) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨X', h', hX⟩ := h.exists_isSpectrum
    exact hX.trans (SpectrumSanity.stablyEquivalent_point_of_isSpectrum_kink h')
  · obtain ⟨X', h', hX⟩ := h.exists_isSpectrum
    exact hX.trans (SpectrumSanity.stablyEquivalent_point_of_isSpectrum_kinkNeg h')

/-- Value. The reduced cohomology of a Khovanov spectrum in the quantum grading `j` is Khovanov
homology: in degree `i` it is the homology in the bidegree `(i, j)`, for every oriented diagram and
over every commutative ring. -/
theorem nonempty_reducedCohomology_linearEquiv_homology (S : Type) [CommRing S] {j : ℤ}
    (h : IsFlowSpectrum D o {j} X) (i : ℤ) :
    Nonempty (X.reducedCohomology S S i ≃ₗ[S] homology S D o i j) := by
  obtain ⟨X', h', hX⟩ := h.exists_isSpectrum
  exact ⟨(h.nonempty_reducedCohomology_linearEquiv h' hX S S i).some.trans
    (h'.nonempty_reducedCohomology_linearEquiv_homology S i).some⟩

/-! ### Non-examples -/

/-- Non-example. In the quantum gradings `1` and `-1` a formal suspension of a point is not a
Khovanov spectrum of the round circle, and neither is a formal suspension `(S⁰, m)` of the sphere
spectrum with `m ≠ 0`. -/
theorem not_isFlowSpectrum_unknot (o : Example.unknot.Orientation) {j : ℤ} (hj : j = 1 ∨ j = -1)
    (m : ℤ) : ¬ IsFlowSpectrum Example.unknot o {j} ⟨FormalSuspensionSanity.point, m⟩ ∧
      (m ≠ 0 → ¬ IsFlowSpectrum Example.unknot o {j} (FormalSuspensionSanity.sphereSpectrum m)) :=
  ⟨fun h => FormalSuspensionSanity.not_stablyEquivalent_sphereSpectrum_point 0 m
      (stablyEquivalent_sphereSpectrum_unknot hj h).symm,
    fun hm h => hm ((FormalSuspensionSanity.stablyEquivalent_sphereSpectrum_iff m 0).1
      (stablyEquivalent_sphereSpectrum_unknot hj h))⟩

/-- Non-example. A formal suspension of degree `0` is not a Khovanov spectrum of the diagram of the
unknot with one negative crossing. -/
theorem not_isFlowSpectrum_kinkNeg (hX : X.degree = 0) :
    ¬ IsFlowSpectrum Example.kinkNeg Example.kinkNegOrientation J X := fun h => by
  have h₁ := degree_le h
  have h₂ : ((Finset.univ.filter fun c : Fin Example.kinkNeg.numCrossings =>
      Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card : ℤ) = 1 := by
    decide
  omega

/-! ### The left pair -/

/-- Property. The spectra made with the left pair are the Khovanov spectra of the diagram seen from
the other side, where right and left are exchanged. -/
theorem isFlowSpectrumLeft_iff_turnOver (D : PD) (o : D.Orientation) (J : Set ℤ)
    (X : Topology.FormalSuspension.{0}) :
    IsFlowSpectrumLeft D o J X ↔ IsFlowSpectrum D.turnOver o.turnOver J X := by
  unfold IsFlowSpectrumLeft IsFlowSpectrum
  simp only [PD.turnOver_sign]
  exact exists_congr fun F => exists_congr fun Y =>
    and_congr_left fun _ => isBurnsideFunctorLeft_iff_turnOver D o J F

/-- Property. A spectrum for all quantum gradings made with the left pair is the wedge of such
spectra in the single quantum gradings. -/
theorem exists_isColimit_left (h : IsFlowSpectrumLeft D o Set.univ X) :
    ∃ (Y : ℤ → PointedTopCat.{0}) (f : ∀ j, Y j ⟶ X.space),
      (∀ j, IsFlowSpectrumLeft D o {j} ⟨Y j, X.degree⟩) ∧
        Nonempty (Limits.IsColimit (Limits.Cofan.mk X.space f)) := by
  simp only [isFlowSpectrumLeft_iff_turnOver] at h ⊢
  exact exists_isColimit h

/-- Property. On a diagram without ladybug configurations the spectra made with the left pair are
the Khovanov spectra. -/
theorem isFlowSpectrumLeft_iff_of_forall_not_isLadybug
    (hD : ∀ (s : D.State) (a b : D.Crossing), ¬ IsLadybug D s a b) :
    IsFlowSpectrumLeft D o J X ↔ IsFlowSpectrum D o J X :=
  exists_congr fun F => exists_congr fun _ => and_congr_left fun _ =>
    LadybugLeftSanity.isBurnsideFunctorLeft_iff_isBurnsideFunctor_of_forall_not_isLadybug hD o J F

/-- Property. A spectrum made with the left pair is stably equivalent to one made from a spatial
refinement with the left pair. -/
theorem exists_isSpectrumLeft_stablyEquivalent (h : IsFlowSpectrumLeft D o J X) :
    ∃ X', IsSpectrumLeft D o J X' ∧ X.StablyEquivalent X' :=
  h.exists_isSpectrumLeft

/-- Value. In the quantum gradings `1` and `-1` the spectra of the round circle made with the left
pair are stably equivalent to the sphere spectrum. -/
theorem stablyEquivalent_sphereSpectrum_unknot_left {o : Example.unknot.Orientation} {j : ℤ}
    (hj : j = 1 ∨ j = -1) (h : IsFlowSpectrumLeft Example.unknot o {j} X) :
    X.StablyEquivalent (FormalSuspensionSanity.sphereSpectrum 0) :=
  stablyEquivalent_sphereSpectrum_unknot hj
    ((isFlowSpectrumLeft_iff_of_forall_not_isLadybug fun _ a _ => a.elim0).1 h)

/-- Value. In the quantum gradings in which the round circle has no Khovanov generator, the space of
a spectrum made with the left pair is a point. -/
theorem subsingleton_unknot_left {o : Example.unknot.Orientation} {j : ℤ} (hj : ¬ (j = 1 ∨ j = -1))
    (h : IsFlowSpectrumLeft Example.unknot o {j} X) : Subsingleton X.space.right :=
  subsingleton_unknot hj ((isFlowSpectrumLeft_iff_of_forall_not_isLadybug fun _ a _ => a.elim0).1 h)

/-- Value. The degree of a spectrum made with the left pair is at most `-n₋` for a diagram with `n₋`
negative crossings. -/
theorem degree_le_left (h : IsFlowSpectrumLeft D o J X) :
    X.degree ≤ -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) := by
  obtain ⟨F, Y, -, ⟨N, b, d, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, rfl⟩ := h
  simp only [Topology.FormalSuspension.suspend]
  omega

/-- Value. The reduced cohomology of a spectrum made with the left pair is Khovanov homology too,
for every oriented diagram, in every bidegree and over every commutative ring. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_left (S : Type) [CommRing S] {j : ℤ}
    (h : IsFlowSpectrumLeft D o {j} X) (i : ℤ) :
    Nonempty (X.reducedCohomology S S i ≃ₗ[S] homology S D o i j) := by
  obtain ⟨F, Y, hF, hY, rfl⟩ := h
  obtain ⟨R⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F _ le_rfl
  have h' : IsSpectrumLeft D o {j} (R.realization.suspend _) := ⟨F, hF, _, R, rfl⟩
  obtain ⟨e⟩ := SpectrumLeftSanity.nonempty_reducedCohomology_linearEquiv_homology S h' i
  obtain ⟨e'⟩ := nonempty_reducedCohomology_linearEquiv_of_cofibred (X := Y.suspend _)
    (X' := R.realization.suspend _) S S hY.cofibred_pt R.cofibred_realization_pt
      ((hY.stablyEquivalent_realization R).suspend _) i
  exact ⟨e'.trans e⟩

/-- Non-example. A formal suspension of degree `0` is not a spectrum, made with the left pair, of
the diagram of the unknot with one negative crossing. -/
theorem not_isFlowSpectrumLeft_kinkNeg (hX : X.degree = 0) :
    ¬ IsFlowSpectrumLeft Example.kinkNeg Example.kinkNegOrientation J X := fun h =>
  not_isFlowSpectrum_kinkNeg hX
    ((isFlowSpectrumLeft_iff_of_forall_not_isLadybug (by decide)).1 h)

end StatementNotions.FlowSpectrumSanity
