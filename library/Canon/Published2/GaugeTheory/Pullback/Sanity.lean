/-
Tests for the pullback of connections.
-/
import Canon.Published2.GaugeTheory.Pullback
import Canon.Lemmas.Gauge.PlaneConnection

/-!
# Tests for the pullback of connections

The pullback has the pulled back curvature.  A connection on the torus `ℝᵈ / ℤᵈ` is given by a
periodic map on `ℝᵈ`, and this map is its pullback.
-/

namespace Published2.GaugeTheory.PullbackSanity

open Gauge
open scoped Manifold ContDiff

variable {E H E' H' M N 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- Connections with the same form are equal. -/
theorem connection_ext {A B : Connection I M G} (h : ∀ x v, A x ![v] = B x ![v]) : A = B := by
  obtain ⟨A, hA, hA'⟩ := A
  obtain ⟨B, hB, hB'⟩ := B
  obtain rfl : A = B := funext fun x => ContinuousAlternatingMap.ext fun v => by
    have := h x (v 0)
    rwa [show ![v 0] = v from List.ofFn_inj.1 rfl] at this
  rfl

/-- A connection on the trivial bundle over the torus is a periodic form on `ℝᵈ`, and this form is
its pullback. -/
theorem pullback_torus {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] 𝔸)
    (ha : ContDiff ℝ ∞ a) (hper : ∀ z z' : EuclideanSpace ℝ (Fin d),
      Manifold.FlatTorus.proj z = Manifold.FlatTorus.proj z' → a z = a z')
    (hG : ∀ z v, a z v ∈ lieAlgebra G) (z v : EuclideanSpace ℝ (Fin d)) :
    pullback (I := 𝓡 d) ⟨Manifold.FlatTorus.proj, Manifold.FlatTorus.contMDiff_proj ∞⟩
      (Connection.ofPeriodic a ha hper hG) z ![v] = a z v := by
  rw [← Connection.ofPeriodic_apply a ha hper hG]
  show Connection.ofPeriodic a ha hper hG (Manifold.FlatTorus.proj z)
    (fun i => mfderiv (𝓡 d) (𝓡 d) Manifold.FlatTorus.proj z (![v] i)) = _
  rw [Manifold.FlatTorus.mfderiv_proj]
  rfl

/-- The curvature of the pullback is the pullback of the curvature. -/
theorem curvature_pullback (f : C^∞⟮I, M; J, N⟯) (A : Connection J N G) :
    (pullback f A).curvature = Manifold.pullback I J f A.curvature := by
  rw [Connection.curvature, Connection.curvature, Manifold.pullback_add,
    Manifold.pullback_wedgeOne, ← Manifold.extDeriv_pullback A.smooth' f.contMDiff]
  rfl

/-- The pullback of a flat connection is flat. -/
theorem isFlat_pullback (f : C^∞⟮I, M; J, N⟯) {A : Connection J N G} (hA : A.IsFlat) :
    (pullback f A).IsFlat := fun x => by
  rw [curvature_pullback]
  ext v
  rw [Manifold.pullback_apply, hA]
  rfl

/-- The pullback along the identity is the connection itself. -/
theorem pullback_id (A : Connection I M G) : pullback ContMDiffMap.id A = A :=
  connection_ext fun x v => by
    refine congrArg (A x) (funext fun i => ?_)
    show mfderiv I I id x _ = _
    rw [mfderiv_id]
    rfl

/-- The pullback along a composite map is the pullback of the pullback. -/
theorem pullback_comp {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P]
    [ChartedSpace H'' P] [IsManifold K ∞ P] (f : C^∞⟮I, M; J, N⟯) (g : C^∞⟮J, N; K, P⟯)
    (A : Connection K P G) : pullback (g.comp f) A = pullback f (pullback g A) :=
  connection_ext fun x v => by
    refine congrArg (A (g (f x))) (funext fun i => ?_)
    show mfderiv I K (g ∘ f) x _ = _
    rw [mfderiv_comp x (g.contMDiff.mdifferentiable (by simp) _)
      (f.contMDiff.mdifferentiable (by simp) _)]
    rfl

/-- The pullback along a constant map is trivial. -/
theorem pullback_const (y : N) (A : Connection J N G) :
    pullback (ContMDiffMap.const y) A = Connection.trivial I M G :=
  connection_ext fun x v => by
    refine (congrArg (A y) (funext fun i => ?_)).trans (A y).map_zero
    show mfderiv I J (fun _ => y) x _ = _
    rw [mfderiv_const]
    rfl

end Published2.GaugeTheory.PullbackSanity
