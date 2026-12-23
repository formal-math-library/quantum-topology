/-
Piecewise-linear structures on manifolds: the structure groupoid of local
piecewise-linear homeomorphisms of a model with corners.
-/
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The piecewise-linear structure groupoid

A local homeomorphism of a model space `H`, read in the coordinates of a model with corners
`I : H → E`, is *piecewise linear* when near every point it agrees, point by point, with one of
finitely many affine maps of `E`.  Such local homeomorphisms form a structure groupoid
`PL.plGroupoid I`.  A piecewise-linear manifold modelled on `I` is a charted space `M` with
`HasGroupoid M (PL.plGroupoid I)`, the class `PL.IsPLManifold I M`; with `I = 𝓡∂ n` this is a PL
`n`-manifold with boundary, with boundary `(𝓡∂ n).boundary M`, and with `I = 𝓘(ℝ, E)` one without
boundary.

## Main definitions

* `PL.IsAffineSelectionAt ι f x`: near `x` the map `f` is a selection among finitely many affine
  maps of the coordinate `ι`.
* `PL.plGroupoid I`: the structure groupoid of local piecewise-linear homeomorphisms.
* `PL.IsPLManifold I M`: the charted space `M` is a piecewise-linear manifold modelled on `I`.
-/

open Set Filter Topology

namespace PL

section Selection

variable {X V W : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

section

variable (ι : X → V) (f : X → W) (x : X)

/-- `f : X → W` is, near `x`, a selection among finitely many affine maps `V → W` applied to the
coordinate `ι : X → V`: there are a neighbourhood `u` of `x` and a finite set `A` of affine maps
such that every `y ∈ u` has `f y = a (ι y)` for some `a ∈ A`.  For a continuous `f` on a
polyhedron this says that `f` is piecewise linear near `x`. -/
def IsAffineSelectionAt : Prop :=
  ∃ u ∈ 𝓝 x, ∃ A : Finset (V →ᵃ[ℝ] W), ∀ y ∈ u, ∃ a ∈ A, f y = a (ι y)

end

/-- The property depends only on the germ of `f` at `x`. -/
theorem IsAffineSelectionAt.congr_of_eventuallyEq {ι : X → V} {f g : X → W} {x : X}
    (hf : IsAffineSelectionAt ι f x) (h : g =ᶠ[𝓝 x] f) : IsAffineSelectionAt ι g x := by
  obtain ⟨u, hu, A, hA⟩ := hf
  refine ⟨u ∩ {y | g y = f y}, inter_mem hu h, A, fun y hy => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA y hy.1
  exact ⟨a, ha, hy.2.trans hfa⟩

/-- A single affine map of the coordinate is an affine selection. -/
theorem isAffineSelectionAt_of_eventually_eq_affine {ι : X → V} {f : X → W} {x : X}
    (a : V →ᵃ[ℝ] W) (h : ∀ᶠ y in 𝓝 x, f y = a (ι y)) : IsAffineSelectionAt ι f x :=
  ⟨{y | f y = a (ι y)}, h, {a}, fun _ hy => ⟨a, Finset.mem_singleton_self a, hy⟩⟩

/-- Affine selections compose: if `f` is one near `x` in the coordinate `ι`, the map `κ ∘ f'`
is the coordinate of `f' x` and `g` is one near `f' x` in the coordinate `κ`, then `g ∘ f'` is one
near `x`. -/
theorem IsAffineSelectionAt.comp {Y U : Type*} [TopologicalSpace Y] [AddCommGroup U] [Module ℝ U]
    {ι : X → V} {κ : Y → W} {f' : X → Y} {g : Y → U} {x : X}
    (hg : IsAffineSelectionAt κ g (f' x)) (hf : IsAffineSelectionAt ι (κ ∘ f') x)
    (hc : ContinuousAt f' x) : IsAffineSelectionAt ι (g ∘ f') x := by
  classical
  obtain ⟨u, hu, A, hA⟩ := hf
  obtain ⟨v, hv, B, hB⟩ := hg
  refine ⟨u ∩ f' ⁻¹' v, inter_mem hu (hc hv), Finset.image₂ (fun b a => b.comp a) B A,
    fun y hy => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA y hy.1
  obtain ⟨b, hb, hgb⟩ := hB (f' y) hy.2
  refine ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, ?_⟩
  simp only [Function.comp_apply] at hfa
  simp [hgb, hfa]

end Selection

section Groupoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The piecewise-linear structure groupoid of a model with corners `I : H → E`: a local
homeomorphism `e` of `H` belongs to it when, near every point of its source, `I ∘ e` is a selection
among finitely many affine maps of `E` applied to the coordinate `I`, and likewise for the inverse
near every point of the target.  A charted space `M` with `HasGroupoid M (PL.plGroupoid I)` is a
piecewise-linear manifold; for the half-space model it is a PL manifold with boundary.

See more: thurston-gt3m-notes p.37 ; clay-rolfsen-ordered-groups p.105 ; fnop-foundations-four-manifolds p.17
Convention: piecewise linear means locally a selection among finitely many affine maps; the number of pieces may be infinite globally. -/
def plGroupoid (I : ModelWithCorners ℝ E H) : StructureGroupoid H where
  members := {e | (∀ x ∈ e.source, IsAffineSelectionAt I (I ∘ e) x) ∧
    ∀ x ∈ e.target, IsAffineSelectionAt I (I ∘ e.symm) x}
  trans' := by
    rintro e e' ⟨he, hes⟩ ⟨he', hes'⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [OpenPartialHomeomorph.trans_source] at hx
      exact (he' (e x) hx.2).comp (he x hx.1) (e.continuousAt hx.1)
    · rw [OpenPartialHomeomorph.trans_target] at hx
      exact (hes (e'.symm x) hx.2).comp (hes' x hx.1) (e'.symm.continuousAt hx.1)
  symm' := by
    rintro e ⟨he, hes⟩
    exact ⟨fun x hx => hes x hx, fun x hx => by simpa using he x hx⟩
  id_mem' := by
    refine ⟨fun x _ => ?_, fun x _ => ?_⟩ <;>
    exact isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ E)
      (Eventually.of_forall fun _ => rfl)
  locality' := by
    intro e he
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨s, hs, hxs, hes⟩ := he x hx
      exact hes.1 x (by rw [e.restr_source' s hs]; exact ⟨hx, hxs⟩)
    · obtain ⟨s, hs, hxs, hes⟩ := he (e.symm x) (e.map_target hx)
      refine hes.2 x ?_
      rw [OpenPartialHomeomorph.restr_target, hs.interior_eq]
      exact ⟨hx, hxs⟩
  mem_of_eqOnSource' := by
    rintro e e' ⟨he, hes⟩ hee'
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [hee'.source_eq] at hx
      refine (he x hx).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      simp only [Function.comp_apply]
      rw [hee'.eqOn (by rw [hee'.source_eq]; exact hy)]
    · rw [hee'.target_eq] at hx
      refine (hes x hx).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hx] with y hy
      simp only [Function.comp_apply]
      rw [hee'.symm'.eqOn (by rw [OpenPartialHomeomorph.symm_source, hee'.target_eq]; exact hy)]

/-- The restriction of a piecewise-linear local homeomorphism to an open set is piecewise linear,
so open subsets of a piecewise-linear manifold are piecewise-linear manifolds. -/
instance instClosedUnderRestrictionPlGroupoid (I : ModelWithCorners ℝ E H) :
    ClosedUnderRestriction (plGroupoid I) where
  closedUnderRestriction := by
    rintro e ⟨he, hes⟩ s hs
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [e.restr_source' s hs] at hx
      exact he x hx.1
    · rw [OpenPartialHomeomorph.restr_target] at hx
      exact hes x hx.1

/-- Membership in the piecewise-linear groupoid, unfolded. -/
theorem mem_plGroupoid {I : ModelWithCorners ℝ E H} {e : OpenPartialHomeomorph H H} :
    e ∈ plGroupoid I ↔ (∀ x ∈ e.source, IsAffineSelectionAt I (I ∘ e) x) ∧
      ∀ x ∈ e.target, IsAffineSelectionAt I (I ∘ e.symm) x :=
  Iff.rfl

end Groupoid

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A charted space `M` over `H` is a *piecewise-linear manifold* modelled on `I : H → E` when the
coordinate change between any two charts of its atlas is piecewise linear: it belongs to
`PL.plGroupoid I`.

Over the model `𝓘(ℝ, E)` of a normed space this is a piecewise-linear manifold without boundary.
Over the model `𝓡∂ n` of the closed half-space it is a piecewise-linear `n`-manifold with
boundary, and its boundary is `(𝓡∂ n).boundary M`.  As for Mathlib's `IsManifold`, the Hausdorff
property and second countability are separate hypotheses.

See more: clay-rolfsen-ordered-groups p.105 ; thurston-gt3m-notes p.37
Convention: charts take values in the model space of any model with corners over a real normed space; the source's case of charts into ℝ^n is the model 𝓘(ℝ, ℝ^n), and the closed half-space gives manifolds with boundary. The Hausdorff property and second countability are not part of the definition. -/
class IsPLManifold (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Prop extends HasGroupoid M (plGroupoid I)

end Manifold

end PL
