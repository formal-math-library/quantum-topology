import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CurveValue
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Orientation-preserving maps keep values

Curves carried by a map which is injective on their points and preserves orientation there have
the same crossings, times and signs, hence the same value.

## Main results

* `CodeValue.IsCurveValue.of_map`: a map carrying both families;
* `CodeValue.IsCurveValue.mapDiffeomorph`: an orientation-preserving diffeomorphism.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon.CodeValue

open Kuperberg

universe u

variable {k : Type u} [Field k] {E : CodeValue k}
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G]
  [IsManifold (𝓡 2) ∞ G]
  {o : ManifoldOrientation (𝓡 2) F} {o' : ManifoldOrientation (𝓡 2) G}

omit [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 2) ∞ G] in
/-- The velocity of a curve carried by a map is the image of the velocity. -/
theorem velocity_of_map {f : F → G} {c : SimpleClosedCurve (𝓡 2) F}
    {c' : SimpleClosedCurve (𝓡 2) G} (hc : ∀ t, c' t = f (c t)) {t : ℝ}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f (c t)) :
    c'.velocity t = differential (𝓡 2) (𝓡 2) f (c t) (c.velocity t) := by
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c'.toFun t (1 : ℝ) = _
  rw [show c'.toFun = f ∘ c.toFun from funext hc,
    mfderiv_comp t hf (c.contMDiff_toFun.mdifferentiableAt (by simp))]
  rfl

/-- A map, injective on the points of both families and preserving orientation there, keeps the
crossing code. -/
theorem _root_.Canon.Kuperberg.IsCrossingCode.of_map {m m' n : ℕ} {a : Fin m →
    SimpleClosedCurve (𝓡 2) F}
    {b : Fin m' → SimpleClosedCurve (𝓡 2) F} {upper : Fin m' → List (Fin n)}
    {lower : Fin m → List (Fin n)} {isPositive : Fin n → Bool} {tA tB : Fin n → ℝ}
    (h : IsCrossingCode o a b upper lower isPositive tA tB) {f : F → G}
    {a' : Fin m → SimpleClosedCurve (𝓡 2) G} {b' : Fin m' → SimpleClosedCurve (𝓡 2) G}
    (ha : ∀ j t, a' j t = f (a j t)) (hb : ∀ i t, b' i t = f (b i t))
    (hinj : InjOn f ((⋃ j, (a j).range) ∪ ⋃ i, (b i).range))
    (hd : ∀ x ∈ (⋃ j, (a j).range) ∪ ⋃ i, (b i).range, MDifferentiableAt (𝓡 2) (𝓡 2) f x)
    (ho : ∀ x ∈ (⋃ j, (a j).range) ∪ ⋃ i, (b i).range,
      PreservesOrientation (differential (𝓡 2) (𝓡 2) f x).toLinearMap (o.orient x)
        (o'.orient (f x))) :
    IsCrossingCode o' a' b' upper lower isPositive tA tB := by
  have hmemA : ∀ j t, a j t ∈ (⋃ j, (a j).range) ∪ ⋃ i, (b i).range := fun j t =>
    .inl (mem_iUnion.2 ⟨j, t, rfl⟩)
  have hmemB : ∀ i t, b i t ∈ (⋃ j, (a j).range) ∪ ⋃ i, (b i).range := fun i t =>
    .inr (mem_iUnion.2 ⟨i, t, rfl⟩)
  refine ⟨h.mem_Ico, h.existsUnique_upper, h.existsUnique_lower, h.pairwise_upper,
    h.pairwise_lower, fun i j p hi hj => ?_, fun i j s hs t ht hst => ?_, fun i j p hi hj => ?_⟩
  · rw [ha, hb, h.eq_point i j p hi hj]
  · rw [ha, hb] at hst
    exact h.existsUnique_crossing i j s hs t ht (hinj (hmemB i s) (hmemA j t) hst)
  · rw [h.isPositive_iff i j p hi hj, velocity_of_map (ha j) (hd _ (hmemA j _)),
      velocity_of_map (hb i) (hd _ (hmemB i _)), h.eq_point i j p hi hj, ha]
    obtain ⟨e, he⟩ := ho _ (hmemA j (tA p))
    rw [he]
    refine iff_of_eq (congrArg _ (funext fun r => ?_))
    simp only [frameMap, comp_apply]
    rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast e r) =
      Fin.cast finrank_euclideanSpace_fin r from Fin.ext rfl]
    generalize Fin.cast finrank_euclideanSpace_fin r = u
    fin_cases u <;> rfl

/-- Carried families have the same value. -/
theorem IsCurveValue.of_map {m m' : ℕ} {a : Fin m → SimpleClosedCurve (𝓡 2) F}
    {b : Fin m' → SimpleClosedCurve (𝓡 2) F} {z : k} (h : IsCurveValue E o a b z)
    {f : F → G} {a' : Fin m → SimpleClosedCurve (𝓡 2) G}
    {b' : Fin m' → SimpleClosedCurve (𝓡 2) G} (ha : ∀ j t, a' j t = f (a j t))
    (hb : ∀ i t, b' i t = f (b i t)) (hinj : InjOn f ((⋃ j, (a j).range) ∪ ⋃ i, (b i).range))
    (hd : ∀ x ∈ (⋃ j, (a j).range) ∪ ⋃ i, (b i).range, MDifferentiableAt (𝓡 2) (𝓡 2) f x)
    (ho : ∀ x ∈ (⋃ j, (a j).range) ∪ ⋃ i, (b i).range,
      PreservesOrientation (differential (𝓡 2) (𝓡 2) f x).toLinearMap (o.orient x)
        (o'.orient (f x))) :
    IsCurveValue E o' a' b' z := by
  obtain ⟨n, upper, lower, s, tA, tB, hc, hz⟩ := h
  exact ⟨n, upper, lower, s, tA, tB, hc.of_map ha hb hinj hd ho, hz⟩

/-- An orientation-preserving diffeomorphism keeps the value. -/
theorem IsCurveValue.mapDiffeomorph {m m' : ℕ} {a : Fin m → SimpleClosedCurve (𝓡 2) F}
    {b : Fin m' → SimpleClosedCurve (𝓡 2) F} {z : k} (h : IsCurveValue E o a b z)
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ G) (hφ : IsOrientationPreserving o o' φ) :
    IsCurveValue E o' (fun j => (a j).mapDiffeomorph φ) (fun i => (b i).mapDiffeomorph φ)
      z :=
  h.of_map (fun _ _ => rfl) (fun _ _ => rfl) φ.injective.injOn
    (fun _ _ => φ.mdifferentiable (by simp) _) fun x _ => hφ x

end Canon.CodeValue

end
