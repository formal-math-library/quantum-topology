import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscLevel
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Straight
import Canon.Other.Proofs.Manifold.Surgery.FullTwist

/-!
# Bundles of vertical strands through the disc of an unknot

A ribbon graph in space is a bundle over the disc when, in the closed cylinder of some radius
greater than one over the levels from `-2` to `2`, it consists of vertical segments at equally
spaced places on the first axis, each framed along that axis to the left of its direction, seen
with the height upwards.

## Main definitions

* `Canon.bundleCylinder`
* `Canon.EmbeddedRibbonGraph.IsDiscBundle`

## Main results

* `Canon.EmbeddedRibbonGraph.IsDiscBundle.disjoint_twistWall`
* `Canon.EmbeddedRibbonGraph.IsDiscBundle.of_map_map`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

/-- The closed vertical cylinder of radius `R` over the levels from `-2` to `2`. -/
def bundleCylinder (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ |x 2| ≤ 2}

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace EmbeddedRibbonGraph

/-- In the cylinder of radius `R > 1` the graph consists of vertical segments at the equally
spaced places of the first axis, from left to right of the colours and directions `s`, an end
that points upwards standing for increasing height, framed along the axis to the left. -/
structure IsDiscBundle
    (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (R : ℝ)
    (s : List (TangleEnd κ)) : Prop where
  one_lt : 1 < R
  coupon_notMem : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ∉ bundleCylinder R
  exists_place : ∀ a, ∀ u ∈ T.domain a, T.curve a u ∈ bundleCylinder R →
    ∃ j : Fin s.length, T.curve a u 0 = Skein.lanePlace s.length j ∧ T.curve a u 1 = 0 ∧
      T.strandColour a = (s.get j).1 ∧ ∃ v b : ℝ, v * b < 0 ∧
        0 < (bif (s.get j).2 then v else -v) ∧
        T.velocity a u = v • EuclideanSpace.single 2 1 ∧
        ((T.band a u).2 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 1
  exists_param : ∀ j : Fin s.length, ∀ z ∈ Icc (-2 : ℝ) 2, ∃ a, ∃ u ∈ T.domain a,
    T.curve a u = !₂[Skein.lanePlace s.length j, 0, z]

variable {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {R : ℝ}
  {s : List (TangleEnd κ)}

/-- A bundle over the disc misses the wall of the twist around it. -/
lemma IsDiscBundle.disjoint_twistWall (h : T.IsDiscBundle R s) :
    Disjoint T.image twistWall := by
  refine Set.disjoint_left.2 fun x hx hw => ?_
  have hxC : x ∈ bundleCylinder R :=
    ⟨by rw [hw.1]; exact one_le_pow₀ h.one_lt.le, hw.2.trans one_le_two⟩
  rcases hx with hx | hx
  · obtain ⟨a, u, hu, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, h0, h1, -⟩ := h.exists_place a u hu hxC
    have hl := abs_lt.1 (Skein.abs_lanePlace_lt s.length j)
    have := hw.1
    rw [h0, h1] at this
    nlinarith
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact h.coupon_notMem c p hp hxC

/-- A graph moved by two maps in turn is a bundle where the graph moved by their composite is. -/
lemma IsDiscBundle.of_map_map {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
    (hfm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (hgi : Injective g) (hgm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) g x))
    (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (g ∘ f)) (hinj : Injective (g ∘ f))
    (himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (g ∘ f) x))
    (h : ((T.map hf hfi hfm).map hg hgi hgm).IsDiscBundle R s) :
    (T.map hs hinj himm).IsDiscBundle R s := by
  have hcurve : ∀ (a : T.Strand) u,
      (T.map hs hinj himm).curve a u = ((T.map hf hfi hfm).map hg hgi hgm).curve a u :=
    fun a u => by rcases a with i | i <;> rfl
  have hdg : MDifferentiable (𝓡 3) (𝓡 3) g := hg.mdifferentiable (by simp)
  have hdf : MDifferentiable (𝓡 3) (𝓡 3) f := hf.mdifferentiable (by simp)
  refine ⟨h.one_lt, h.coupon_notMem, fun (a : T.Strand) u hu hmem => ?_, fun j z hz => ?_⟩
  · obtain ⟨j, h0, h1, hcol, v, b, hvb, hv', hv, hb⟩ :=
      h.exists_place a u hu ((hcurve a u) ▸ hmem)
    refine ⟨j, (congrArg (fun x => x 0) (hcurve a u)).trans h0,
      (congrArg (fun x => x 1) (hcurve a u)).trans h1, hcol, v, b, hvb, hv', Eq.trans ?_ hv,
      Eq.trans ?_ hb⟩
    · refine (T.velocity_map hs hinj himm a hu).trans ?_
      refine Eq.trans ?_ ((T.map hf hfi hfm).velocity_map hg hgi hgm a hu).symm
      rw [mfderiv_comp (T.curve a u) (hdg _) (hdf _)]
      exact congr_arg₂ (fun x w => mfderiv (𝓡 3) (𝓡 3) g x w) (T.curve_map hf hfi hfm a u).symm
        (T.velocity_map hf hfi hfm a hu).symm
    · refine congrArg (fun z => z.2) ((T.band_map hs hinj himm a u).trans ?_)
      refine Eq.trans ?_ ((T.map hf hfi hfm).band_map hg hgi hgm a u).symm
      refine Eq.trans ?_ (congrArg (tangentMap (𝓡 3) (𝓡 3) g) (T.band_map hf hfi hfm a u).symm)
      exact congrFun (tangentMap_comp hdg hdf) _
  · obtain ⟨a, u, hu, hau⟩ := h.exists_param j z hz
    exact ⟨a, u, hu, (hcurve a u).trans hau⟩

end EmbeddedRibbonGraph

end Canon
