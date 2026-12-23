/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/IsManifold/Basic.lean
  Copyright (c) 2019 Sébastien Gouëzel. Authors: Sébastien Gouëzel
-/
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# The piecewise-linear category

Piecewise-affine maps between subsets of real vector spaces, the structure groupoid that they
generate on a model with corners, piecewise-linear manifolds, and piecewise-linear maps and
embeddings of polyhedra into such manifolds.
-/

open Set Topology
open scoped Manifold

namespace Canon

section Affine

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map is piecewise linear on a set if it is continuous there and near each point of the set it
agrees, point by point, with one of finitely many affine maps.



-/
def IsPiecewiseAffineOn (f : E → F) (s : Set E) : Prop :=
  ContinuousOn f s ∧ ∀ x ∈ s, ∃ U ∈ 𝓝[s] x, ∃ A : Set (E →ᴬ[ℝ] F),
    A.Finite ∧ ∀ y ∈ U, ∃ g ∈ A, f y = g y

variable {f f' : E → F} {g : F → G} {s t : Set E} {u : Set F}

theorem IsPiecewiseAffineOn.mono (hf : IsPiecewiseAffineOn f s) (h : t ⊆ s) :
    IsPiecewiseAffineOn f t :=
  ⟨hf.1.mono h, fun x hx ↦
    let ⟨U, hU, A, hA, hUA⟩ := hf.2 x (h hx)
    ⟨U, nhdsWithin_mono x h hU, A, hA, hUA⟩⟩

theorem IsPiecewiseAffineOn.congr (hf : IsPiecewiseAffineOn f s) (h : EqOn f' f s) :
    IsPiecewiseAffineOn f' s := by
  refine ⟨hf.1.congr h, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  refine ⟨U ∩ s, Filter.inter_mem hU self_mem_nhdsWithin, A, hA, fun y hy ↦ ?_⟩
  rw [h hy.2]
  exact hUA y hy.1

theorem isPiecewiseAffineOn_continuousAffineMap (g : E →ᴬ[ℝ] F) (s : Set E) :
    IsPiecewiseAffineOn g s :=
  ⟨g.continuous.continuousOn, fun _ _ ↦
    ⟨univ, Filter.univ_mem, {g}, finite_singleton g, fun _ _ ↦ ⟨g, rfl, rfl⟩⟩⟩

theorem IsPiecewiseAffineOn.comp (hg : IsPiecewiseAffineOn g u) (hf : IsPiecewiseAffineOn f s)
    (h : MapsTo f s u) : IsPiecewiseAffineOn (g ∘ f) s := by
  refine ⟨hg.1.comp hf.1 h, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  obtain ⟨V, hV, B, hB, hVB⟩ := hg.2 (f x) (h hx)
  refine ⟨U ∩ f ⁻¹' V, Filter.inter_mem hU ?_, image2 (fun b a ↦ b.comp a) B A,
    hB.image2 _ hA, fun y hy ↦ ?_⟩
  · exact (hf.1 x hx).tendsto_nhdsWithin h hV
  · obtain ⟨a, ha, hya⟩ := hUA y hy.1
    obtain ⟨b, hb, hyb⟩ := hVB (f y) hy.2
    exact ⟨b.comp a, mem_image2_of_mem hb ha, by simp [← hya, hyb]⟩

theorem isPiecewiseAffineOn_of_locally
    (h : ∀ x ∈ s, ∃ v, IsOpen v ∧ x ∈ v ∧ IsPiecewiseAffineOn f (s ∩ v)) :
    IsPiecewiseAffineOn f s := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨v, hv, hxv, hf⟩ := h x hx
    exact (hf.1 x ⟨hx, hxv⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin s (hv.mem_nhds hxv))
  · obtain ⟨v, hv, hxv, hf⟩ := h x hx
    obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x ⟨hx, hxv⟩
    refine ⟨U, ?_, A, hA, hUA⟩
    rwa [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hv.mem_nhds hxv))] at hU

end Affine

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

/-- The pregroupoid of maps of the model space which are piecewise linear when read in the vector
space through `I`. -/
def plPregroupoid : Pregroupoid H where
  property f s := IsPiecewiseAffineOn (I ∘ f ∘ I.symm) (I.symm ⁻¹' s ∩ range I)
  comp {f g u v} hf hg _ _ _ := by
    have hfun : I ∘ (g ∘ f) ∘ I.symm = (I ∘ g ∘ I.symm) ∘ I ∘ f ∘ I.symm := by ext x; simp
    rw [hfun]
    refine hg.comp (hf.mono fun x ⟨hx₁, hx₂⟩ ↦ ⟨hx₁.1, hx₂⟩) fun x ⟨hx₁, _⟩ ↦ ?_
    simp only [mfld_simps] at hx₁ ⊢
    exact hx₁.2
  id_mem := by
    refine (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _).congr ?_
    rintro x ⟨-, y, rfl⟩
    simp
  locality {f u} _ H' := by
    refine isPiecewiseAffineOn_of_locally ?_
    rintro y ⟨hy₁, x, rfl⟩
    simp only [mfld_simps] at hy₁
    obtain ⟨v, hv, hxv, hf⟩ := H' x hy₁
    refine ⟨I.symm ⁻¹' v, hv.preimage I.continuous_symm, by simpa, hf.mono ?_⟩
    exact fun z hz ↦ ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩
  congr {f g u} _ hfg hf := by
    refine hf.congr ?_
    rintro y ⟨hy, x, rfl⟩
    simp only [mfld_simps] at hy
    simp [hfg x hy]

/-- The structure groupoid of piecewise-linear homeomorphisms between open subsets of a model
space: those which are piecewise linear in both directions. -/
def plGroupoid : StructureGroupoid H :=
  (plPregroupoid I).groupoid

variable (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A piecewise-linear manifold modelled on `I`: a Hausdorff, second countable space with an atlas
whose changes of charts are piecewise linear. The model `𝓡∂ n` gives PL `n`-manifolds with
(possibly empty) boundary, the model `𝓡 n` those without boundary.



-/
class IsPLManifold : Prop
    extends T2Space M, SecondCountableTopology M, HasGroupoid M (plGroupoid I)

variable {M} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A map of a polyhedron, or another subset of a vector space, into a piecewise-linear manifold
is piecewise linear if it is continuous and becomes piecewise linear when read in the charts.



-/
def IsPLMapOn (f : E' → M) (s : Set E') : Prop :=
  ContinuousOn f s ∧ ∀ x ∈ s,
    IsPiecewiseAffineOn (extChartAt I (f x) ∘ f) (s ∩ f ⁻¹' (chartAt H (f x)).source)

/-- A piecewise-linear embedding of a polyhedron into a piecewise-linear manifold: a piecewise
linear map which is a homeomorphism from the polyhedron onto its image.

-/
def IsPLEmbeddingOn (f : E' → M) (s : Set E') : Prop :=
  IsPLMapOn I f s ∧ IsEmbedding (s.domRestrict f)

end Manifold

/-- The standard piecewise-linear `n`-ball: the cube `[-1, 1]ⁿ`.

-/
def plBall (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, |x i| ≤ 1}

/-- The standard piecewise-linear `n`-sphere: the boundary of the cube `[-1, 1]ⁿ⁺¹`.

-/
def plSphere (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ plBall (n + 1) ∧ ∃ i, |x i| = 1}

end Canon
