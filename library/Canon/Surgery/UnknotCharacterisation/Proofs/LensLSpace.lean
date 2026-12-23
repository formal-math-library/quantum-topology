/-
Positive integral surgeries on the unknot are L-spaces.
-/
import Canon.HeegaardFloer.LSpace
import Canon.Knot.Framing
import Canon.Lemmas.HeegaardFloer.CellCodeTransport
import Canon.Lemmas.HeegaardFloer.LensTorusSquares
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumUnknot
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.Surgery.Witnesses.UnknotLensSpace

/-!
# Positive integral surgeries on the unknot are L-spaces

For `p ≥ 1` the surgery with slope `p` on the unknot is the lens space `L(p, 1)`, which has a
diagram of genus one with `p` squares and vanishing differential, so its hat Heegaard Floer
homology has dimension `p = |H₁|`.

## Main results

* `Knot.isLSpace_lensSpace_of_homeomorph`: a space homeomorphic to a lens space is an L-space.
* `Knot.isLSpace_of_surgery_unknot`: the surgery with slope `p ≥ 1` on the unknot is an L-space;
  `Knot.isLSpace_of_homeomorph_surgery_unknot`: so is any space homeomorphic to it.
-/

universe u

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace Knot

/-- The hat Floer homology is carried along homeomorphisms, in any universes. -/
theorem isHatHomology_of_homeomorph {Y Z V : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] [AddCommGroup V] [Module (ZMod 2) V]
    (h : HeegaardFloer.IsHatHomology Y V) (e : Y ≃ₜ Z) : HeegaardFloer.IsHatHomology Z V := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h1, h2, h3, h4, h5⟩ := h
  refine ⟨g, e '' H₁, e '' H₂, fun i => e ∘ a i, fun i => e ∘ b i, e w, m, edge, circ, P,
    h1.image e, ?_, h3, h4, h5⟩
  have h2' := h2.image e.isEmbedding
  rw [Set.image_inter e.injective] at h2'
  exact h2'

/-- L-spaces are preserved by homeomorphisms. -/
theorem isLSpace_of_homeomorph {Y Z : Type u} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] (h : HeegaardFloer.IsLSpace Y) (e : Y ≃ₜ Z) :
    HeegaardFloer.IsLSpace Z := by
  obtain ⟨hpos, V, iV, mV, hV, heq⟩ := h
  have hord : Manifold3.firstHomologyOrder Y = Manifold3.firstHomologyOrder Z :=
    Nat.card_congr (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of Y)
        (Y := TopCat.of Z) e)).toLinearEquiv.toEquiv
  exact ⟨hord ▸ hpos, V, iV, mV, isHatHomology_of_homeomorph hV e, hord ▸ heq⟩

/-- A Hausdorff space homeomorphic to a lens space `L(p, q)`, `p ≥ 1` and `q` coprime, is an
L-space. -/
theorem isLSpace_lensSpace_of_homeomorph {p : ℕ} (hp : 0 < p) {q : ℤ}
    (hq : IsCoprime (p : ℤ) q) {M : Type u} [TopologicalSpace M] [T2Space M]
    (e : Manifold3.LensSpace p q ≃ₜ M) : HeegaardFloer.IsLSpace M := by
  have : NeZero p := ⟨hp.ne'⟩
  have := HeegaardFloer.LensTorus.t2Space_lensSpace (p := p) (q := q)
  have hd : Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => (p : ℤ)) (fun _ => q) M :=
    (Surgery.Unknot.isDehnSurgery_tube_zero_lensSpace_iff p hp q hq).2 ⟨e⟩
  obtain ⟨f⟩ := Surgery.Unknot.nonempty_homologyOne_linearEquiv_of_isDehnSurgery hd
    (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
  have hord : Manifold3.firstHomologyOrder M = p := by
    rw [Manifold3.firstHomologyOrder, Nat.card_congr f.toEquiv, Nat.card_zmod, Int.natAbs_natCast]
  obtain ⟨V, _, _, hV, hV'⟩ := HeegaardFloer.exists_isHatHomology_lensSpace p q hq
  exact ⟨hord.symm ▸ hp, V, inferInstance, inferInstance, isHatHomology_of_homeomorph hV e,
    hV'.trans hord.symm⟩

/-- **Lens space surgeries on the unknot.** Every manifold obtained from the three-sphere by the
surgery with integral slope `p ≥ 1` along a zero-framed tube of the unknot is an L-space.

Route: the surgery is `L(p, 1)`
(`Manifold3.TorusKnotSurgery.nonempty_homeomorph_lensSpace_and_card_of_unknot`), whose standard
diagram has vanishing differential (`HeegaardFloer.hatDifferential_squareBase`). -/
theorem isLSpace_of_surgery_unknot (U : Tube unknot.toSphere) (hU : U.IsZeroFramed) {p : ℤ}
    (hp : 1 ≤ p) {N : Type u} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![1] oN) :
    HeegaardFloer.IsLSpace N := by
  obtain ⟨⟨e⟩, -⟩ := Manifold3.TorusKnotSurgery.nonempty_homeomorph_lensSpace_and_card_of_unknot
    (by omega) hN hU
  exact isLSpace_lensSpace_of_homeomorph (p := p.natAbs) (by omega) isCoprime_one_right e.symm

/-- A Hausdorff space homeomorphic to a surgery with slope `p ≥ 1` on the unknot is an L-space. -/
theorem isLSpace_of_homeomorph_surgery_unknot (U : Tube unknot.toSphere) (hU : U.IsZeroFramed)
    {p : ℤ} (hp : 1 ≤ p) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![1] oN)
    {M : Type u} [TopologicalSpace M] [T2Space M] (f : M ≃ₜ N) : HeegaardFloer.IsLSpace M := by
  obtain ⟨⟨e⟩, -⟩ := Manifold3.TorusKnotSurgery.nonempty_homeomorph_lensSpace_and_card_of_unknot
    (by omega) hN hU
  exact isLSpace_lensSpace_of_homeomorph (p := p.natAbs) (by omega) isCoprime_one_right
    (f.trans e).symm

end Knot

end
