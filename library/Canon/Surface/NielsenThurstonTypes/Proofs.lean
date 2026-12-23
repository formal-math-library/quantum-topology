/-
Proofs that pseudo-Anosov classes are neither periodic nor reducible.
-/
import Canon.Surface.NielsenThurstonTypes.Statements
import Canon.Bridge.Proofs.Surface.FlatCover.Unkept
import Canon.Lemmas.Surface.CurveGraph.MulticurvePeriodic
import Canon.Surface.CurveGraph.MappingClassAction
import Canon.Surface.NielsenThurstonTypes.Proofs.InfiniteOrder

/-!
# The exclusions of pseudo-Anosov classes: proofs

* `Surface.pow_ne_one_of_isPseudoAnosovClass_proved`: infinite order.
* `Surface.not_isReducibleClass_of_isPseudoAnosovClass_proved`: no multicurve is fixed.
-/

open Function Set
open scoped Manifold

namespace Surface

/-- Pseudo-Anosov mapping classes fix no multicurve.

Route: the survey takes from Farb and Margalit (their Theorem 14.23) that a pseudo-Anosov class
lengthens curves exponentially, which a reducible class does not. Departure: this growth is not
used; a preserved multicurve gives a class of curves fixed by a power
(`IsEssentialMulticurve.exists_pow_fixed`), whose deck transformations a power of a lift then keeps
up to conjugacy and inversion (`exists_conj_eq_of_mem_deckSet`), against
`IsPuncturedSurface.exists_unkept_deck`. -/
theorem not_isReducibleClass_of_isPseudoAnosovClass_proved {S Sbar : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [TopologicalSpace Sbar] (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar) (g n : ℕ)
    (hS : IsPuncturedSurface ι g n) (f : HomeoMod o (∅ : Set S))
    (hf : IsPseudoAnosovClass ι f) : ¬ IsReducibleClass f := by
  obtain ⟨-, φ', rfl, -, c, F, hc, hφ⟩ := hf
  rintro ⟨ψ, hψ, 𝒞, h𝒞, hiso⟩
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  obtain ⟨v, m, hm, hv⟩ := h𝒞.exists_pow_fixed ψ.1 hiso
  obtain ⟨X, tX, G, gG, act, p, hp, -, -, Φ, θ, hΦ, hθ, Q, -, hsub, hQ⟩ :=
    hS.exists_unkept_deck hc hφ
  have hact : curveGraphMap S ψ.1 = curveGraphMap S φ'.1 := congrArg (curveGraphAction o) hψ
  rw [hact] at hv
  have hv2 : curveGraphMap S ((φ'.1 * φ'.1) ^ m) v = v := by
    rw [map_pow, map_mul, ← sq, ← pow_mul, mul_comm, pow_mul, pow_two, RelIso.mul_apply, hv, hv]
  obtain ⟨γ, hγ⟩ := deckSet_nonempty hp v
  have hγ' := map_mem_deckSet (θ := θ ^ m)
    (Homeomorph.map_pow_apply (ψ := φ'.1 * φ'.1) hΦ m) (hθ m) hγ
  rw [hv2] at hγ'
  obtain ⟨j, hj⟩ := exists_conj_eq_of_mem_deckSet hp hγ hγ'
  exact hQ γ (hsub v hγ) m hm j hj

end Surface
