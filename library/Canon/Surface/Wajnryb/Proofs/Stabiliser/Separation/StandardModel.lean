/-
The fundamental group of the standard surface and the centralisers of its rims.
-/
import Canon.Lemmas.FurtherNotions.Hopfian
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveCentraliser
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.InnerAction
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType
import Canon.Surface.ConjugacyProblem.Proofs.ResidualFinite

/-!
# The loops of the standard surface

The loops of the standard surface present its fundamental group, and in genus at least two only
the powers of the loop round a hole commute with it.

## Main results

* `Canon.StandardSurface.bijective_presentation`
* `Canon.StandardSurface.mem_zpowers_of_commute_loops`
* `Surface.Wajnryb.mem_zpowers_of_commute_rim`
-/

noncomputable section

open Function
open scoped Manifold
open Canon.CharacterVariety Canon.CharacterVariety.CharacterRigidity Canon.SurfaceWord
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile

/-- The loops of the standard surface present its fundamental group. -/
theorem bijective_presentation (g : ℕ) : Bijective (presentation g) := by
  obtain ⟨e⟩ := QuantumRep.nonempty_mulEquiv_surfaceGroup (S := StandardCollar.surface g)
    (isSurfaceOfType g) (base g)
  have := NormalSurfaces.Conjugacy.residuallyFinite_orientableWord g
  have : Group.FG (SurfaceGroup g) := QuotientGroup.fg _
  have h := FurtherNotions.injective_of_surjective_endomorphism
    (f := e.toMonoidHom.comp (presentation g)) (e.surjective.comp presentation_surjective)
  exact ⟨fun a b hab => h (congrArg e hab), presentation_surjective⟩

/-- In genus at least two only the powers of the loop round a hole commute with it. -/
theorem mem_zpowers_of_commute_loops {g k : ℕ} (hg : 2 ≤ g) (hk : k < g)
    {c : FundamentalGroup (Surface g) (base g)} (hc : Commute c ((loops g).x k)) :
    c ∈ Subgroup.zpowers ((loops g).x k) := by
  obtain ⟨f, hf⟩ := exists_commHom (g := g)
    (fun _ => Multiplicative.ofAdd (1 : ℤ)) (fun _ => 1)
  have hfx : Multiplicative.toAdd (f ((loops g).x k)) = 1 := by simp [(hf k hk).1]
  have hna : ∃ a b : FundamentalGroup (Surface g) (base g), ¬Commute a b := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    rw [eq_one_of_forall_commute hg (z := (loops g).x k) fun δ => hall _ δ, map_one] at hfx
    simp at hfx
  have : ConnectedSpace (StandardCollar.surface g).carrier := (isSurfaceOfType g).connectedSpace
  obtain ⟨d, ⟨i, hi⟩, ⟨j, hj⟩⟩ := inCyclic_of_commute_of_not_commute
    (S := StandardCollar.surface g) (x := base g) hna hc
  simp only at hi hj
  rw [← hi]
  refine Subgroup.zpow_mem _ ?_ i
  have hfd : j * Multiplicative.toAdd (f d) = 1 := by
    rw [← hfx, ← hj]
    exact (congrArg Multiplicative.toAdd (map_zpow f d j)).trans (toAdd_zpow _ _) |>.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hfd with rfl | rfl
  · exact ⟨1, ((zpow_one _).trans hj.symm).trans (zpow_one d)⟩
  · exact ⟨-1, (congrArg (· ^ (-1 : ℤ)) hj.symm).trans ((zpow_mul d _ _).symm.trans (zpow_one d))⟩

/-- The universal tuple goes to the loops. -/
theorem map_presentation_tuple {g k : ℕ} (hk : k < g) :
    presentation g ((universalTuple g).x k) = (loops g).x k ∧
      presentation g ((universalTuple g).s k) = (loops g).s k :=
  ⟨(universalTuple_map (loops g) relation_loops).1 k hk,
    (universalTuple_map (loops g) relation_loops).2 k hk⟩

end Canon.StandardSurface

namespace Surface.Wajnryb

open Canon.StandardSurface

/-- In genus at least two only powers commute with the loop of a rim in the surface group. -/
theorem mem_zpowers_of_commute_rim {g k : ℕ} (hg : 2 ≤ g) (hk : k < g) {c : SurfaceGroup g}
    (hc : Commute c ((universalTuple g).x k)) :
    c ∈ Subgroup.zpowers ((universalTuple g).x k) := by
  have hx : presentation g ((universalTuple g).x k) = (loops g).x k :=
    (map_presentation_tuple hk).1
  obtain ⟨n, hn⟩ := mem_zpowers_of_commute_loops hg hk (c := presentation g c)
    (hx ▸ hc.map (presentation g))
  exact ⟨n, (bijective_presentation g).1 ((map_zpow _ _ _).trans (by rw [hx]; exact hn))⟩

end Surface.Wajnryb

end
