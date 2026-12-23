import Canon.Other.Proofs.Lemmas.Manifold.Relative.CohomologyPoints
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Model
import Canon.Other.Proofs.Lemmas.Topology.ArchWinding
import Canon.Other.Proofs.Lemmas.Topology.LogClassLift
import Mathlib.Topology.Separation.Connected

/-!
# The class on a tube with arches

On the complement of the vertical arcs and the arches over planes of a decorated surface: the
class of the surface pulled back along the projection, plus a multiple of the winding round the
arches. At the top it is the class of the surface, and it is zero on vertical paths at the base
points.

## Main definitions

* `Canon.DecoratedSurface.IsFingerPlanes.fingerClass`.

## Main results

* `Canon.DecoratedSurface.IsFingerPlanes.map_fingerClass_top`;
* `Canon.DecoratedSurface.IsFingerPlanes.pathValue_fingerClass`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon

namespace CircleWinding

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {s : Set X}
  (a : C(X, {z : ℂ // z ≠ 0})) (χ : ℂ →+ A)

/-- A function off the negative real axis, one on the set, has the class zero. -/
theorem mk_logCocycle_eq_zero (hs : IsTotallyDisconnected s)
    (ha : ∀ x, (a x : ℂ) ∈ Complex.slitPlane) (h1 : ∀ x ∈ s, (a x : ℂ) = 1) :
    RelativeCohomologyOne.mk (logCocycle a χ hs) = 0 := by
  have hq : Continuous fun x ↦ Complex.log (a x : ℂ) :=
    (continuous_subtype_val.comp a.continuous).clog ha
  rw [RelativeCohomologyOne.mk_eq_zero]
  refine ⟨fun τ ↦ χ (Complex.log (a (τ (simplexVertex 0)) : ℂ)),
    mem_relativeCochains.2 fun τ hτ ↦ ?_, funext fun τ ↦ ?_⟩
  · show χ _ = 0
    rw [h1 _ (hτ ⟨_, rfl⟩), Complex.log_one, map_zero]
  · have hb := logIncrement_eq a τ ⟨fun p ↦ Complex.log (a (τ p) : ℂ), hq.comp τ.continuous⟩
      (fun p ↦ Complex.exp_log (a (τ p)).2) 0 1
    simp [singularCoboundary, SingularSimplex.face, Fin.sum_univ_two, stdSimplex.map_vertex,
      simplexVertex, logCocycle, logIncrement]
    rw [← sub_eq_add_neg, ← map_sub, ← map_sub]
    refine congrArg χ ?_
    simp only [logIncrement, simplexVertex, ContinuousMap.coe_mk] at hb
    exact hb.symm

end CircleWinding

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} {n : ℕ}
  {κ : Fin n → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}

namespace IsFingerPlanes

variable (hκ : S.IsFingerPlanes κ) (V : UnrolledWeightModule r)

lemma winding_ne_zero {p : S.Tube} (hp : p ∉ (hκ.fingerGraph V).image) :
    Arch.winding κ p ≠ 0 := fun h ↦ hp <| by
  rw [hκ.image_fingerGraph]
  exact Or.inr ((Arch.winding_eq_zero_iff hκ.isOpenEmbedding hκ.pairwise_disjoint).1 h)

/-- The winding function round the arches, off the graph. -/
def fingerUnit : C(↥(hκ.fingerGraph V).imageᶜ, {z : ℂ // z ≠ 0}) :=
  ⟨fun p ↦ ⟨Arch.winding κ p.1, hκ.winding_ne_zero V p.2⟩,
    ((Arch.continuous_winding hκ.isOpenEmbedding hκ.pairwise_disjoint).comp
      continuous_subtype_val).subtype_mk _⟩

/-- The projection of the complement of the graph to the surface less its points. -/
def fingerProjection : C(↥(hκ.fingerGraph V).imageᶜ, S.Punctured) :=
  ⟨fun p ↦ ⟨(p.1 : S.Tube).1, fun h ↦ p.2
    ((hκ.image_fingerGraph V).symm.subset (Or.inl ⟨h, trivial⟩))⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

variable (S) in
/-- The base points at the bottom and at the top of the tube. -/
abbrev tubeBasePoints : Set S.Tube :=
  S.identityBordism.inFace '' range S.basePoint ∪ S.identityBordism.outFace '' range S.basePoint

omit hκ in
lemma fst_mem_of_mem_tubeBasePoints {p : S.Tube} (hp : p ∈ tubeBasePoints S) :
    p.1 ∈ range S.basePoint := by
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · rwa [identityBordism_inFace]
  · rwa [identityBordism_outFace]

lemma mapsTo_fingerProjection : MapsTo (hκ.fingerProjection V)
    (Subtype.val ⁻¹' tubeBasePoints S) S.baseSet :=
  fun _ hp ↦ fst_mem_of_mem_tubeBasePoints hp

include hκ in
lemma winding_eq_one_of_basePoint {p : S.Tube} (hp : p.1 ∈ range S.basePoint) :
    Arch.winding κ p = 1 :=
  Arch.winding_of_notMem fun i h ↦ (hκ.disjoint_basePoints i).notMem_of_mem_left h hp

omit hκ in
lemma isTotallyDisconnected_baseSet : IsTotallyDisconnected S.baseSet := fun _ ht hc ↦
  not_nontrivial_iff.1 fun hn ↦ hc.infinite_of_nontrivial hn
    (((finite_range S.basePoint).preimage Subtype.val_injective.injOn).subset ht)

lemma isTotallyDisconnected_tubeBasePoints : IsTotallyDisconnected
    (Subtype.val ⁻¹' tubeBasePoints S : Set ↥(hκ.fingerGraph V).imageᶜ) := fun _ ht hc ↦
  not_nontrivial_iff.1 fun hn ↦ hc.infinite_of_nontrivial hn
    (((((finite_range S.basePoint).image _).union ((finite_range S.basePoint).image _)).preimage
      Subtype.val_injective.injOn).subset ht)

/-- The class: that of the surface, and `a` round each arch. -/
def fingerClass (a : ℂ) : RelativeCohomologyOne ↥(hκ.fingerGraph V).imageᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' tubeBasePoints S) :=
  RelativeCohomologyOne.map (hκ.fingerProjection V) (hκ.mapsTo_fingerProjection V) S.omega +
    RelativeCohomologyOne.mk (CircleWinding.logCocycle (hκ.fingerUnit V)
      (CircleWinding.turnDegree a)
      (hκ.isTotallyDisconnected_tubeBasePoints V))

/-- The value on a loop. -/
lemma fingerClass_loop (a : ℂ) (γ : C(Circle, ↥(hκ.fingerGraph V).imageᶜ)) :
    RelativeCohomologyOne.toHomologyHom (hκ.fingerClass V a) (loopHomologyClass γ) =
      RelativeCohomologyOne.toHomologyHom S.omega
          (loopHomologyClass ((hκ.fingerProjection V).comp γ)) +
        CircleWinding.turnDegree a (CircleWinding.increment ((hκ.fingerUnit V).comp γ)) := by
  rw [fingerClass, map_add, AddMonoidHom.add_apply, RelativeCohomologyOne.toHomologyHom_map,
    singularHomologyMap_loopHomologyClass, CircleWinding.toHomologyHom_mk_logCocycle]

/-- At the top the class is that of the surface. -/
theorem map_fingerClass_top (a : ℂ) (f : C(S.Punctured, ↥(hκ.fingerGraph V).imageᶜ))
    (h : MapsTo f S.baseSet (Subtype.val ⁻¹' tubeBasePoints S))
    (hf : ∀ x, (f x : S.Tube) = (x.1, 1)) :
    RelativeCohomologyOne.map f h (hκ.fingerClass V a) = S.omega := by
  rw [fingerClass, map_add, RelativeCohomologyOne.map_map,
    RelativeCohomologyOne.map_congr (g := ContinuousMap.id S.Punctured)
      (ContinuousMap.ext fun x ↦ Subtype.ext (congrArg Prod.fst (hf x))) _ (mapsTo_id _),
    RelativeCohomologyOne.map_id,
    CircleWinding.map_mk_logCocycle' _ _ _ f h isTotallyDisconnected_baseSet,
    CircleWinding.mk_logCocycle_eq_zero]
  · exact add_zero S.omega
  · intro x
    show Arch.winding κ (f x).1 ∈ _
    rw [hf]
    exact Arch.winding_top_mem_slitPlane hκ.isOpenEmbedding hκ.pairwise_disjoint x.1
  · intro x hx
    exact hκ.winding_eq_one_of_basePoint (p := (f x).1)
      (fst_mem_of_mem_tubeBasePoints (h hx))

/-- The class is zero on paths over the base points. -/
theorem pathValue_fingerClass (a : ℂ) {p q : ↥(hκ.fingerGraph V).imageᶜ} (γ : Path p q)
    (hp : p ∈ Subtype.val ⁻¹' tubeBasePoints S) (hq : q ∈ Subtype.val ⁻¹' tubeBasePoints S)
    (hγ : ∀ t, (γ t : S.Tube).1 ∈ range S.basePoint) :
    RelativeCohomologyOne.pathValue γ hp hq (hκ.fingerClass V a) = 0 := by
  obtain ⟨f, hf⟩ := RelativeCohomologyOne.mk_surjective S.omega
  rw [fingerClass, map_add, RelativeCohomologyOne.pathValue_map, ← hf,
    RelativeCohomologyOne.pathValue_mk, RelativeCohomologyOne.pathValue_mk]
  have hsub : range (Hurewicz.pathSimplex (γ.map (hκ.fingerProjection V).continuous)) ⊆
      S.baseSet := by
    rintro _ ⟨u, rfl⟩
    exact hγ _
  rw [mem_relativeCochains.1 f.2.1 _ hsub, zero_add]
  show CircleWinding.turnDegree a (logIncrement _ _ 0 1) = 0
  rw [logIncrement_eq _ _ (ContinuousMap.const _ 0) fun u ↦ ?_]
  · simp
  · show Complex.exp 0 = Arch.winding κ _
    rw [Complex.exp_zero]
    exact (hκ.winding_eq_one_of_basePoint (hγ _)).symm

end IsFingerPlanes

end DecoratedSurface

end Canon

end
