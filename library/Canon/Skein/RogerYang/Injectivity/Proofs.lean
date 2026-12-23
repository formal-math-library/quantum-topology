/-
The injectivity of the Roger–Yang map: proofs of the statements.
-/
import Canon.Bridge.Proofs.RogerYang.SpanReduced
import Canon.Lemmas.Skein.RogerYang.Classical.PointValues
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit
import Canon.Lemmas.Skein.RogerYang.Independence.Values
import Canon.Lemmas.Skein.RogerYang.Quantum.Free
import Canon.Lemmas.Surface.LocallyPlanarSphere
import Canon.Lemmas.FurtherTheory.RogerYang.Projection
import Canon.Skein.RogerYang.Injectivity.Statements
import Canon.Skein.RogerYang.Proofs

/-!
# Injectivity of the Roger–Yang map

## Main results

* `Skein.RogerYang.rogerYangMap_injective_of_locallyPlanar_proved`.

The map for all punctured surfaces is in
`Canon.Skein.RogerYang.Injectivity.Proofs.AllSurfaces`.
-/

open scoped Manifold ContDiff
open Teichmuller Set

noncomputable section

universe u

namespace Skein.RogerYang

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- At every point of decorated space there are values of links with the four relations, the
stacking law and the generalized traces as values of crossingless links. -/
theorem linkValues_of_isPuncturedSurface (o : Manifold.Orientation (𝓡 2) Sbar)
    {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n) (x : DecoratedSpace ι) :
    ∃ W : Link (range ι)ᶜ → ℂ,
      (∀ L L', L.IsotopicB L' → W L = W L') ∧
      (∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) ∧
      (∀ (v : ↥(range ι)ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr) ∧
      (∀ L L', IsTrivialLoopUnion o L L' → W L' = -2 * W L) ∧
      (∀ (v : ↥(range ι)ᶜ) L L', IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) ∧
      (∀ α β, W (α.stack β) = W α * W β) ∧ W (Link.empty _) = 1 ∧
      ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → W L = classicalValue x c a :=
  let ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, _⟩ := Classical.exists_linkValue o hS hn x
  ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-- Monomials in the horocycle lengths times the values of reduced links are independent. -/
theorem independent_values_of_isPuncturedSurface (o : Manifold.Orientation (𝓡 2) Sbar)
    {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) :
    ∀ (N : ℕ) (L : Fin N → Link (range (Subtype.val : U → Sbar))ᶜ) (p q : Fin N → ℕ)
      (k : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (w : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ)
      (α : Fin N → ↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ),
      (∀ i, (L i).IsCrossingless (k i) (w i)) →
      (∀ i, IsEssentialParam (L i) (k i) (w i)) →
      (∀ i, Span.HasSimpleEnds (w i)) →
      Function.Injective (fun i => (LinkClass.mk (L i), α i)) →
      ∀ c : Fin N → ℂ, (∀ x : DecoratedSpace (Subtype.val : U → Sbar), ∑ i, c i *
        ((α i).prod fun v z => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ z) *
          classicalValue x (k i) (w i) = 0) → c = 0 :=
  let u : ↥(range (Subtype.val : U → Sbar))ᶜ →
      (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ := fun v =>
    ⟨AddMonoidAlgebra.single (Finsupp.single v 1) 1,
      AddMonoidAlgebra.single (Finsupp.single v (-1)) 1,
      by simp [AddMonoidAlgebra.one_def], by simp [AddMonoidAlgebra.one_def]⟩
  linearIndependent_values_of_span o hS hn hgn (u := u) (fun _ => rfl)
    (linkValues_of_isPuncturedSurface o hS hn)
    (Span.span_reduced_of_isPuncturedSurface o _ 1 u hS)

variable (Sbar)

/-- **The Roger–Yang conjecture for locally planar surfaces, in particular for spheres.**

Route: a departure from Moon–Wong, whose proof needs local planarity. The cited homomorphism of
Roger and Yang is built point by point from lifts to the hyperbolic plane with spinors
(`Skein.RogerYang.Classical.exists_linkValue`). Of the cited basis of reduced links, that they span
is `Skein.RogerYang.Span.span_reduced_of_isPuncturedSurface`, by resolving crossings and merging
ends. In place of edges that are no zero divisors, which the source shows by corner coordinates and
two extreme resolutions, and of the localisation at them by the cited Laurent formula, the values of
reduced links are shown independent (`Skein.RogerYang.linearIndependent_values_of_span`): a reduced
link is determined by its ends and the leading exponent of the square of its value, which is that
of its doubled system of loops (`Skein.RogerYang.linearIndependent_values_of_loopSystems`,
`Skein.RogerYang.exists_loopFunctions`). This works for every punctured surface of negative Euler
characteristic, so the hypothesis on triangulations, in either of its two senses, is not used.
Spheres with four punctures are locally planar by the tetrahedron, those with more by the double
cone over a polygon (`Surface.IsPuncturedSurface.isLocallyPlanar_sphere`). -/
theorem rogerYangMap_injective_of_locallyPlanar_proved (o : Manifold.Orientation (𝓡 2) Sbar)
    (U : TopologicalSpace.Opens Sbar) (g n : ℕ)
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) :
    let ι : U → Sbar := Subtype.val
    let V : Set Sbar := (Set.range ι)ᶜ
    (g = 0 → 4 ≤ n → Surface.IsLocallyPlanar ι) ∧
    (Surface.IsLocallyPlanar ι ∨ Surface.IsWeaklyLocallyPlanar ι →
      ∀ (u : V → (AddMonoidAlgebra ℤ (V →₀ ℤ))ˣ),
      (∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
    let R := AddMonoidAlgebra ℤ (V →₀ ℤ)
    let C := ClassicalLimit o R u
    (∀ a b : C, a * b = b * a) ∧
    (∃ (ev : R →+* DecoratedSpace ι → ℂ) (Φ : C →+* DecoratedSpace ι → ℂ),
      Published2.RogerYang.IsClassicalMap ev Φ) ∧
    ∀ (ev : R →+* DecoratedSpace ι → ℂ) (Φ : C →+* DecoratedSpace ι → ℂ),
      Published2.RogerYang.IsClassicalMap ev Φ →
        (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧ Function.Injective Φ) := by
  intro ι V
  refine ⟨?_, fun _ u hu => ?_⟩
  · rintro rfl hn4
    exact hU.isLocallyPlanar_sphere hn4
  intro R C
  obtain ⟨mul, ⟨hmul, hassoc, hunit, -⟩, -⟩ :=
    existsUnique_stacking_product_proved o (V := V) hU.2.2.1 R 1 u
  have hspan := Span.span_reduced_of_isPuncturedSurface o R 1 u hU
  have hcomm : ∀ α β : Link V, SkeinModule.mk o R 1 u (α.stack β) =
      SkeinModule.mk o R 1 u (β.stack α) := by
    obtain ⟨Φ, hz, hv, hm, -, -, hval, -⟩ := exists_classicalMap (o := o) hU (Int.castRingHom ℂ)
      (c₀ := 1) (s := 1) (by simp [AddMonoidAlgebra.one_def]) (by simp) hu
      (linkValues_of_isPuncturedSurface o hU hn)
      (Quantum.span_essential_of_span_reduced hspan)
    intro α β
    refine injective_of_span_reduced (Int.castRingHom ℂ) Int.cast_injective hu hspan
      (independent_values_of_isPuncturedSurface o hU hn hgn) Φ hz hv
      (fun L p q c a h _ => hval L p q c a h) ?_
    rw [← hmul, ← hmul, hm mul hmul, hm mul hmul, mul_comm]
  obtain ⟨hc, ⟨Φ, ⟨hv, hm, h1, hsm, hess⟩, hval⟩, hinj⟩ :=
    exists_integralMap_injective (o := o) hU hu
      (linkValues_of_isPuncturedSurface o hU hn) hspan hcomm
      (independent_values_of_isPuncturedSurface o hU hn hgn) mul hmul
  obtain ⟨e, he⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R u
  have hem : ∀ a b, e (a * b) = mul (e a) (e b) :=
    ClassicalLimit.map_mul_of_mk o R u e.toLinearMap mul fun α β => by
      simp only [LinearEquiv.coe_coe, he, hmul]
  have he1 : e 1 = SkeinModule.mk o R 1 u (Link.empty V) := by
    rw [← ClassicalLimit.mk_empty o R u, he]
  let Φ₁ : C →+* DecoratedSpace ι → ℂ :=
    { toFun := fun a => Φ (e a)
      map_one' := by rw [he1, h1]
      map_mul' := fun a b => by rw [hem, hm]
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have h₁ : Published2.RogerYang.IsClassicalMap (Φ₁.comp (algebraMap R C)) Φ₁ := fun x => by
    refine ⟨fun r => rfl, fun v => ?_, fun L p q c a h => ?_⟩
    · show Φ (e (algebraMap R C _)) x = _
      rw [Algebra.algebraMap_eq_smul_one, map_smul, he1, hv, h1]
      simp
    · show Φ (e _) x = _
      rw [he]
      exact hval L p q c a h x
  refine ⟨fun a b => e.injective (by rw [hem, hem, hc]), ⟨_, Φ₁, h₁⟩, fun ev Ψ hΨ => ?_⟩
  -- the map is determined by its values on punctures and crossingless links
  obtain ⟨χ, hχ, hχv⟩ := exists_ringHom_horocycle ι (Int.castRingHom ℂ)
  have hs : ∀ {ev : R →+* DecoratedSpace ι → ℂ} {Θ : C →+* DecoratedSpace ι → ℂ},
      Published2.RogerYang.IsClassicalMap ev Θ → ∀ r a,
        Θ.toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom (r • a) =
          χ r * Θ.toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom a := fun {ev Θ} h =>
    map_smul_of_smul hχ hχv _
      (fun c a x => by
        show Θ (e.symm (_ • a)) x = _ * Θ (e.symm a) x
        rw [map_smul, Algebra.smul_def, map_mul, Pi.mul_apply,
          show (AddMonoidAlgebra.single 0 c : R) = (c : R) by
            simp [R, AddMonoidAlgebra.intCast_def], map_intCast, map_intCast]
        simp)
      (fun v a x => by
        show Θ (e.symm (_ • a)) x = _ * Θ (e.symm a) x
        rw [map_smul, Algebra.smul_def, map_mul, Pi.mul_apply, ← hu]
        exact congrArg (· * _) (((h x).1 _).trans ((h x).2.1 v)))
  have hcl : Submodule.span R (SkeinModule.mk o R 1 u '' {L | ∃ (p q : ℕ)
      (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a}) = ⊤ :=
    eq_top_iff.2 <| hspan.ge.trans <| Submodule.span_mono <| by
      rintro _ ⟨L, p, q, c, a, h, -, -, rfl⟩
      exact ⟨L, ⟨p, q, c, a, h⟩, rfl⟩
  obtain rfl : Ψ = Φ₁ := RingHom.ext fun a => by
    have h := addMonoidHom_eq_of_span (hs h₁) hcl _ (hs hΨ) fun L ⟨p, q, c, a, hL⟩ =>
      funext fun x => by
        show Ψ (e.symm _) x = Φ₁ (e.symm _) x
        rw [← he, e.symm_apply_apply]
        exact ((hΨ x).2.2 L p q c a hL).trans ((h₁ x).2.2 L p q c a hL).symm
    rw [← e.symm_apply_apply a]
    exact DFunLike.congr_fun h (e a)
  exact ⟨fun a => hsm _, (hinj Φ ⟨hv, hm, h1, hsm, hess⟩).comp e.injective⟩

end Skein.RogerYang
