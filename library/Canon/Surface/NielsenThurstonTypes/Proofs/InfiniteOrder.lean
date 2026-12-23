import Canon.Surface.NielsenThurstonTypes.Statements
import Canon.Bridge.Proofs.Surface.FlatCover.Unkept
import Canon.Lemmas.Surface.CurveGraph.MulticurvePeriodic
import Canon.Surface.CurveGraph.MappingClassAction

/-!
# The proof of `Surface.pow_ne_one_of_isPseudoAnosovClass_proved`

## Main results

* `Surface.pow_ne_one_of_isPseudoAnosovClass_proved`
-/

open Function Set
open scoped Manifold

namespace Surface

/-- Pseudo-Anosov mapping classes have infinite order.

Route: the survey cites the exponential growth of the lengths of all curves under the powers of a
pseudo-Anosov map (Farb and Margalit, Theorem 14.23), which fails for periodic maps.  Departure:
in place of that theorem stands `IsPuncturedSurface.exists_unkept_deck`: no power of a lift of a
stretched map keeps a deck transformation without fixed cusp up to conjugacy and inversion, as it
would be long by every length (`FlatCover.eq_one_of_conj`).  A power isotopic to the identity has
lifts inner on the deck group (`IsQuotientCoveringMap.exists_forall_eq_conj_of_homotopy`), and
spheres with at most two punctures carry no stretched pair
(`IsPuncturedSurface.not_isStretchedBy_of_sphere`). -/
theorem pow_ne_one_of_isPseudoAnosovClass_proved {S Sbar : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [TopologicalSpace Sbar] (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar) (g n : ℕ)
    (hS : IsPuncturedSurface ι g n) (f : HomeoMod o (∅ : Set S))
    (hf : IsPseudoAnosovClass ι f) (m : ℕ) (hm : 1 ≤ m) : f ^ m ≠ 1 := by
  obtain ⟨-, φ', rfl, -, c, F, hc, hφ⟩ := hf
  intro hfm
  obtain ⟨X, tX, G, gG, act, p, hp, hpre, hne, Φ, θ, hΦ, hθ, Q, ⟨γ, hγ⟩, -, hQ⟩ :=
    hS.exists_unkept_deck hc hφ
  have h1 : (QuotientGroup.mk ((φ' * φ') ^ m) : HomeoMod o (∅ : Set S)) = QuotientGroup.mk 1 := by
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_mul, ← sq, ← pow_mul, mul_comm, pow_mul]
    exact (congrArg (· ^ 2) hfm).trans (one_pow 2)
  obtain ⟨H, h0, h1', -⟩ := Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 h1.symm)
  obtain ⟨a, ha⟩ := hp.exists_forall_eq_conj_of_homotopy H (fun y => h0 y) (Φ ^ m).continuous
    (θ := fun γ => (θ ^ m) γ)
    (fun x => (Homeomorph.map_pow_apply (ψ := φ'.1 * φ'.1) hΦ m x).trans
      (by rw [h1' (p x)]; simp)) (hθ m)
  exact hQ γ hγ m hm a (Or.inl (ha γ))

end Surface
