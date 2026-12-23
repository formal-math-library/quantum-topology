/-
Homomorphisms of surface groups which respect planar models: proof.
-/
import Canon.Lemmas.Surface.PlanarMatching.Injective
import Canon.Port.PlanarModel.Statements

/-!
# Homomorphisms of surface groups which respect planar models: proof

## Main results

* `Port.PlanarModel.exists_matched_proved`
-/

open Set Function
open scoped Manifold ContDiff
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open PlanarMatching PlanarMatching.AxisPunctures

namespace Port.PlanarModel

/-- **Realisation by a plane move.**

Route: in planar models with the same ends the homomorphism becomes an endomorphism of the free
group of the punctured plane taking each end element to a conjugate of its power by a sign
(`PlanarMatching.PlanarModel.exists_endHom`), the models being injective on fundamental
groups (`PlanarMatching.PlanarModel.injective_hom`); the signs agree at all ends, so reflecting the
second model makes them one; by Artin's theorem the endomorphism is then, up to an inner
automorphism, a product of half twists, each realised by a plane move
(`PlanarMatching.AxisPunctures.exists_planeMove`), and the inner automorphism is absorbed in the
path to the second base point. -/
theorem exists_matched_proved {S S' : Type*}
    [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    [TopologicalSpace S'] [T2Space S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
    [IsManifold (𝓡 2) ∞ S']
    {g n : ℕ} {e : Fin g → Circle × ℝ → S} {e' : Fin g → Circle × ℝ → S'}
    (he : ∀ i, Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i)))
    (hc : IsConnected (Surface.coreComplement e))
    (he' : ∀ i, Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (e' i))
    (hd' : Pairwise (Disjoint on fun i => range (e' i)))
    (hc' : IsConnected (Surface.coreComplement e'))
    (M : Surface.PlanarModel (𝓡 2) e n) (M₀ : Surface.PlanarModel (𝓡 2) e' n)
    (hends : M₀.endEquiv = M.endEquiv)
    {x : S} {x' : S'} (hx : x ∈ Surface.coreComplement e)
    (hx' : x' ∈ Surface.coreComplement e')
    (θ : FundamentalGroup S x →* FundamentalGroup S' x')
    (hloops : ∀ p : Path x x, (∀ t, p t ∈ Surface.coreComplement e) →
      ∃ p' : Path x' x', (∀ t, p' t ∈ Surface.coreComplement e') ∧
        θ (fromPath (Path.Homotopic.Quotient.mk p)) = fromPath (Path.Homotopic.Quotient.mk p'))
    {η : Fin g × Bool → ℤˣ}
    (hsides : ∀ k : Fin g × Bool,
      ∃ (r : Path x (e k.1 (1, bif k.2 then 1 else -1)))
        (r' : Path x' (e' k.1 (1, bif k.2 then 1 else -1))),
        (∀ t, r t ∈ Surface.coreComplement e) ∧ (∀ t, r' t ∈ Surface.coreComplement e') ∧
        θ (fundamentalGroupMulEquivOfPath r.symm (fromPath (Path.Homotopic.Quotient.mk
            (Surface.sideLoop (he k.1).contMDiff.continuous k.2)))) =
          fundamentalGroupMulEquivOfPath r'.symm (fromPath (Path.Homotopic.Quotient.mk
            (Surface.sideLoop (he' k.1).contMDiff.continuous k.2))) ^ (η k : ℤ)) :
    ∃ (M' : Surface.PlanarModel (𝓡 2) e' n) (h : Surface.PlaneMove n)
      (u : Path (M.chart (-Complex.I)) x) (u' : Path (M'.chart (-Complex.I)) x'),
      M'.endEquiv = M.endEquiv ∧ (∀ k, M'.sign k = η k * M.sign k) ∧
      (∀ j, h.perm j = j ∧ h.rotation j = 1) ∧
      (∀ t, u t ∈ Surface.coreComplement e) ∧ (∀ t, u' t ∈ Surface.coreComplement e') ∧
      ∀ c, θ (fundamentalGroupMulEquivOfPath u (M.comparisonHom c)) =
        fundamentalGroupMulEquivOfPath u' (M'.comparisonHom (h.hom c)) := by
  have hcc : ∀ i, IsAnnularBand (𝓡 2) (bandOf (e i)) := fun i => isAnnularBand_bandOf (he i)
  have hcc' : ∀ i, IsAnnularBand (𝓡 2) (bandOf (e' i)) := fun i => isAnnularBand_bandOf (he' i)
  have hC : ∀ k : Fin g × Bool, ∃ (r : Path x (bandOf (e k.1) (0, coreSide k.2)))
      (r' : Path x' (bandOf (e' k.1) (0, coreSide k.2))),
      (∀ t, r t ∈ coreCompl fun i => bandOf (e i)) ∧
      (∀ t, r' t ∈ coreCompl fun i => bandOf (e' i)) ∧
        θ (tie (Path.Homotopic.Quotient.mk r)
            (Path.Homotopic.Quotient.mk (bandEdge (hcc k.1) (coreSide k.2)))) =
          tie (Path.Homotopic.Quotient.mk r')
            (Path.Homotopic.Quotient.mk (bandEdge (hcc' k.1) (coreSide k.2))) ^ (η k : ℤ) := by
    intro k
    obtain ⟨r, r', hr, hr', hθ⟩ := hsides k
    refine ⟨r.cast rfl (by simp [bandOf, annulusCover, coreSide]),
      r'.cast rfl (by simp [bandOf, annulusCover, coreSide]), ?_, ?_, ?_⟩
    · simpa [coreCompl_bandOf_eq] using hr
    · simpa [coreCompl_bandOf_eq] using hr'
    rw [fundamentalGroupMulEquivOfPath_eq, fundamentalGroupMulEquivOfPath_eq, Path.symm_symm,
      Path.symm_symm, tieHom_apply, tieHom_apply] at hθ
    exact (congrArg θ (tie_mk_congr (fun _ => rfl) fun _ => rfl)).trans
      (hθ.trans (congrArg (· ^ (η k : ℤ)) (tie_mk_congr (fun _ => rfl) fun _ => rfl)))
  obtain ⟨M', h, u, u', G, hE, hsign, hps, hu, hu', hG, hθ⟩ :=
    PlanarMatching.PlanarModel.exists_matched (PlanarModel.ofSurface M)
      (PlanarModel.ofSurface M₀) hends
      (fun N => N.injective_hom he' hd') hcc
      (fun i j hij => by
        show Disjoint (range (bandOf (e i))) (range (bandOf (e j)))
        rw [range_bandOf, range_bandOf]; exact hd hij)
      ((coreCompl_bandOf_eq e).symm ▸ hc) hcc'
      (fun i j hij => by
        show Disjoint (range (bandOf (e' i))) (range (bandOf (e' j)))
        rw [range_bandOf, range_bandOf]; exact hd' hij)
      ((coreCompl_bandOf_eq e').symm ▸ hc')
      ((coreCompl_bandOf_eq e).symm ▸ hx) ((coreCompl_bandOf_eq e').symm ▸ hx') θ
      (by simpa only [coreCompl_bandOf_eq] using hloops) hC
  obtain ⟨q, hq, rfl⟩ := M'.mem_range_hom_iff.1 hG
  refine ⟨M'.toSurface, PlaneMove.toSurface h, u, q.trans u', hE, hsign,
    fun j => ⟨(hps j).1, (congrArg unitRotation (hps j).2).trans unitRotation_one⟩,
    ?_, ?_, fun c => ?_⟩
  · exact fun t => coreCompl_bandOf_eq e ▸ hu t
  · exact fun t => coreCompl_bandOf_eq e' ▸ trans_apply_mem hq hu' t
  · refine eq_of_tieHom_eq_conj u' q _ _ ?_
    have h₁ : fundamentalGroupMulEquivOfPath u (M.comparisonHom c) =
        tieHom (Path.Homotopic.Quotient.mk u.symm)
          ((PlanarModel.ofSurface M).hom (toComplementHom n c)) :=
      (fundamentalGroupMulEquivOfPath_eq u _).trans (congrArg _ (comparisonHom_eq M c))
    have h₂ : M'.toSurface.comparisonHom ((PlaneMove.toSurface h).hom c) =
        M'.hom (h.hom (toComplementHom n c)) :=
      (comparisonHom_toSurface M' _).trans (congrArg _ (toComplementHom_hom h c))
    exact (congrArg (fun z => tieHom _ (θ z)) h₁).trans ((hθ _).trans
      (congrArg (fun z : FundamentalGroup S' (M'.chart (base n)) => _ * z * _) h₂.symm))

end Port.PlanarModel
