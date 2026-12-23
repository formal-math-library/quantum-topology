/-
Tests for maps of graphs that represent mapping classes.
-/
import Canon.Lemmas.Links2.Graph.LoopMaps
import Canon.Lemmas.Topology.CircleDegree
import Canon.Published2.GraphMap.Represents
import Canon.Published2.GraphRealization.Map.Sanity
import Canon.Published2.GraphRealization.Thickening.Sanity

/-!
# Tests for maps of graphs that represent mapping classes

The identity represents the identity.  Every homeomorphism in a mapping class is homotopic on the
graph to the maps that represent the class.  When a homeomorphism moves the graph to another
position in the surface, the maps represent the conjugate classes.  They are homotopy equivalences
of the graph.

On the open annulus, the surface of a loop, the reversal of the loop represents the half turn, but
not the identity.  The map that runs along the loop, back, and along it again represents the
identity, and the map that collapses the loop represents nothing. -/

namespace Published2.GraphMap.RepresentsSanity

open Published2.FatGraph Published2.Graph Surface Manifold ContinuousMap

section

variable {V L : Type*} {Γ : FatGraph V L} {f : GraphMap Γ.toLinkGraph Γ.toLinkGraph}
  {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] {e : Thickening Γ ≃ₜ S} {o : Manifold.Orientation I S}
  {c : HomeoMod o (∅ : Set S)}

/-- The identity of a fat graph represents the identity of its surface. -/
theorem represents_id (e : Thickening Γ ≃ₜ S) :
    (GraphMap.id Γ.toLinkGraph).Represents e (1 : HomeoMod o (∅ : Set S)) := by
  refine ⟨1, rfl, ?_⟩
  rw [RealizeSanity.realize_id]
  exact .refl _

/-- The choice of the homeomorphism in the mapping class does not matter. -/
theorem represents_mk_iff {φ : homeoGroup o (∅ : Set S)} :
    f.Represents e (HomeoMod.mk φ) ↔
      ((e : C(Thickening Γ, S)).comp ((spine Γ).comp f.realize)).Homotopic
        ((φ.1 : C(S, S)).comp ((e : C(Thickening Γ, S)).comp (spine Γ))) :=
  ⟨fun ⟨_, hψ, h⟩ => h.trans (.comp ((HomeoMod.mk_eq_mk_iff.1 hψ).map (·.toHomotopy)) (.refl _)),
    fun h => ⟨φ, rfl, h⟩⟩

/-- Moving the graph in the surface by a homeomorphism conjugates the mapping classes that a map
of the graph represents. -/
theorem represents_conj (h : f.Represents e c) (ψ : homeoGroup o (∅ : Set S)) :
    f.Represents (e.trans ψ.1) (HomeoMod.mk ψ * c * (HomeoMod.mk ψ)⁻¹) := by
  obtain ⟨φ, rfl, h⟩ := h
  refine ⟨ψ * φ * ψ⁻¹, rfl, ?_⟩
  convert (Homotopic.refl (ψ.1 : C(S, S))).comp h using 1
  · rfl
  · ext p
    exact congrArg (ψ.1 ∘ φ.1) (ψ.1.symm_apply_apply _)

/-- A map that represents a mapping class is a **homotopy equivalence**. -/
theorem exists_homotopic_id (h : f.Represents e c) :
    ∃ g : C(Realization Γ.toLinkGraph, Realization Γ.toLinkGraph),
      (g.comp f.realize).Homotopic (.id _) ∧ (f.realize.comp g).Homotopic (.id _) := by
  obtain ⟨φ, -, h⟩ := h
  let ψ : Thickening Γ ≃ₜ Thickening Γ := (e.trans φ.1).trans e.symm
  have hψ : ((spine Γ).comp f.realize).Homotopic ((ψ : C(_, _)).comp (spine Γ)) := by
    convert (Homotopic.refl (e.symm : C(S, Thickening Γ))).comp h using 1
    · ext p
      exact (e.symm_apply_apply _).symm
    · rfl
  have hr : ((spine Γ).comp (retraction Γ)).Homotopic (.id _) :=
    ThickeningSanity.homotopicRel_retraction.homotopic
  refine ⟨(retraction Γ).comp ((ψ.symm : C(_, _)).comp (spine Γ)), ?_, ?_⟩
  · convert (Homotopic.refl ((retraction Γ).comp (ψ.symm : C(_, _)))).comp hψ using 1
    · rfl
    · ext p
      exact ((congrArg (retraction Γ) (ψ.symm_apply_apply _)).trans (retraction_spine p)).symm
  · have h1 : f.realize.Homotopic ((retraction Γ).comp ((ψ : C(_, _)).comp (spine Γ))) :=
      (Homotopic.refl (retraction Γ)).comp hψ
    refine (h1.comp (.refl _)).trans ?_
    convert ((Homotopic.refl ((retraction Γ).comp (ψ : C(_, _)))).comp hr).comp
      (.refl ((ψ.symm : C(_, _)).comp (spine Γ))) using 1
    · rfl
    · ext p
      exact ((congrArg (retraction Γ) (ψ.apply_symm_apply _)).trans (retraction_spine p)).symm

end

/-! ### The annulus -/

open GraphHomology Realization unitInterval

/-- **Example.**  The map that runs along a loop, back, and along it once more represents the
identity of the open annulus. -/
theorem represents_spurLoop (e : Thickening sphereLoop ≃ₜ Circle × ℝ)
    (o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)) :
    spurLoop.Represents e (1 : HomeoMod o (∅ : Set (Circle × ℝ))) :=
  ⟨1, rfl, (Homotopic.refl
    ((e : C(Thickening sphereLoop, Circle × ℝ)).comp (spine sphereLoop))).comp homotopic_spurLoop⟩

/-- **Example.**  The map that reverses a loop represents the half turn `(z, t) ↦ (z⁻¹, -t)` of the
open annulus. -/
theorem represents_reverseLoop : ∃ e : Thickening sphereLoop ≃ₜ Circle × ℝ,
    ∀ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ),
      reverseLoop.Represents e (HomeoMod.mk (⟨halfTurn, halfTurn_mem o⟩ : homeoGroup o ∅)) := by
  obtain ⟨e, he⟩ := exists_annulus
  refine ⟨e, fun o => ⟨_, rfl, ?_⟩⟩
  convert Homotopic.refl _ using 1
  ext1 p
  exact (he p).symm

/-- Test helper: maps from and to the circle. -/
theorem exists_circle : ∃ (i : C(Circle, Realization sphereLoop.toLinkGraph))
    (q : C(Thickening sphereLoop, Circle)),
      (q.comp ((spine sphereLoop).comp i)).Homotopic (.id Circle) ∧
      ∀ p, q (spine sphereLoop (reverseLoop.realize p)) = (q (spine sphereLoop p))⁻¹ := by
  obtain ⟨e, he⟩ := exists_annulus
  let j : C(Circle, Thickening sphereLoop) :=
    (e.symm : C(Circle × ℝ, _)).comp (.prodMk (.id _) (.const _ 0))
  refine ⟨(retraction sphereLoop).comp j, ContinuousMap.fst.comp (e : C(_, Circle × ℝ)), ?_,
    fun p => ?_⟩
  swap
  · exact congrArg Prod.fst (he p)
  convert ((Homotopic.refl (ContinuousMap.fst.comp (e : C(_, Circle × ℝ)))).comp
    ThickeningSanity.homotopicRel_retraction.homotopic).comp (.refl j) using 1
  · rfl
  · ext1 z
    exact congrArg Prod.fst (e.apply_symm_apply (z, 0)).symm

/-- The map that reverses a loop does not represent the identity of the annulus. -/
theorem not_represents_reverseLoop (e : Thickening sphereLoop ≃ₜ Circle × ℝ)
    (o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)) :
    ¬ reverseLoop.Represents e (1 : HomeoMod o (∅ : Set (Circle × ℝ))) := by
  intro h
  obtain ⟨i, q, h1, h2⟩ := exists_circle
  have h3 : ((spine sphereLoop).comp reverseLoop.realize).Homotopic (spine sphereLoop) := by
    convert (Homotopic.refl (e.symm : C(Circle × ℝ, Thickening sphereLoop))).comp
      (represents_mk_iff.1 h) using 1
    · ext1 p
      exact (e.symm_apply_apply _).symm
    · ext1 p
      exact (e.symm_apply_apply _).symm
  have h4 := Circle.degree_eq_of_homotopic (((Homotopic.refl q).comp h3).comp (.refl i))
  have h5 : (q.comp ((spine sphereLoop).comp reverseLoop.realize)).comp i =
      (⟨fun z => z ^ (-1 : ℤ), continuous_zpow _⟩ : C(Circle, Circle)).comp
        (q.comp ((spine sphereLoop).comp i)) := by
    ext1 z
    exact (h2 (i z)).trans (zpow_neg_one _).symm
  have h6 : Circle.degree (q.comp ((spine sphereLoop).comp i)) = 1 :=
    (Circle.degree_eq_of_homotopic h1).trans Circle.degree_id
  rw [h5, Circle.degree_comp, Circle.degree_zpow, h6] at h4
  exact absurd (h4.trans h6) (by decide)

/-- The map that collapses a loop represents no mapping class of any surface. -/
theorem not_represents_collapseLoop {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold J 1 S] (e : Thickening sphereLoop ≃ₜ S)
    {o : Manifold.Orientation J S} (c : HomeoMod o (∅ : Set S)) :
    ¬ collapseLoop.Represents e c := by
  intro h
  obtain ⟨g, hg, -⟩ := exists_homotopic_id h
  obtain ⟨i, q, h1, -⟩ := exists_circle
  have h2 := ((Homotopic.refl (q.comp (spine sphereLoop))).comp hg).comp (.refl i)
  have h3 : ((q.comp (spine sphereLoop)).comp (g.comp collapseLoop.realize)).comp i =
      .const Circle (q (spine sphereLoop (g (vertex _ ())))) := by
    ext1 z
    refine congrArg (fun p => q (spine sphereLoop (g p))) ?_
    rcases Realization.exists_eq (i z) with ⟨v, hv⟩ | ⟨b, t, hv⟩
    · exact hv ▸ rfl
    · exact hv ▸ RealizeSanity.realize_of_eq_nil collapseLoop rfl t
  rw [h3] at h2
  have h4 := Circle.degree_eq_of_homotopic (h2.trans h1)
  rw [Circle.degree_const, Circle.degree_id] at h4
  exact zero_ne_one h4

end Published2.GraphMap.RepresentsSanity
