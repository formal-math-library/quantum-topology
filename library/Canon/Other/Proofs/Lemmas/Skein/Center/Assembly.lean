import Canon.Other.Proofs.Lemmas.Manifold.FiniteTypeSurfaceConnected
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.FiniteType
import Canon.Other.Proofs.Lemmas.Skein.Center.OfSurface
import Canon.Other.Proofs.Lemmas.Skein.Center.SmallSurfaces
import Canon.Other.Proofs.Lemmas.Skein.Center.Transport
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.SmallCentre
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.EndLoops
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Noncommuting

/-!
# The centre of the skein algebra of every surface of finite type

The types `(0, p)` with `p ≤ 3` and `(1, 0)` are treated separately; for the others the peripheral
loops and a system of disjoint loops with partners meeting them once or twice give the centre.

## Main results

* `Canon.SkeinAlgebra.center_eq_adjoin_of_loopSystem`: a surface with such a system;
* `Canon.SkeinAlgebra.center_eq_adjoin_of_genus_one`: the torus, in any universe.
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff

namespace Canon.SkeinAlgebra

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F)

/-- **The centre theorem from a loop system**: on a surface of negative Euler characteristic, for
disjoint loops with partners, of which `g` meet their loops once and the others twice with opposite
signs, such that the two smoothings are essential and different. -/
theorem center_eq_adjoin_of_loopSystem [T2Space F] {g p : ℕ} (hgp : 3 ≤ 2 * g + p)
    (hF : IsPuncturedClosedSurface g p F) {ζ : ℂˣ} (hζ : IsOfFinOrder ζ)
    (c d : Fin g ⊕ Fin (2 * g + p - 3) → SimpleClosedCurve (𝓡 2) F)
    (hc : Pairwise fun i j => Disjoint (c i).range (c j).range) (hcb : ∀ i, ¬(c i).BoundsDisc)
    (hdb : ∀ i, ¬(d (.inl i)).BoundsDisc)
    (hcd : ∀ i j, i ≠ j → Disjoint (c i).range (d j).range)
    (honce : ∀ i, (c (.inl i)).IsTransverse (d (.inl i)) ∧
      ((c (.inl i)).range ∩ (d (.inl i)).range).ncard = 1)
    (htwice : ∀ i, let γ := c (.inr i); let δ := d (.inr i)
      γ.IsTransverse δ ∧ ∃ s₀ s₁ t₀ t₁ : ℝ, s₁ ∈ Ioo s₀ (s₀ + 1) ∧ t₁ ∈ Ioo t₀ (t₀ + 1) ∧
        γ s₀ = δ t₀ ∧ γ s₁ = δ t₁ ∧ γ.range ∩ δ.range = {γ s₀, γ s₁} ∧
        (γ.IsPositiveSide o Skein.Torus.planeOrientation s₀ (δ.velocity t₀) ↔
          ¬γ.IsPositiveSide o Skein.Torus.planeOrientation s₁ (δ.velocity t₁)) ∧
        ∃ y₀ : (univ : Set F),
          let a₁ := segmentValue y₀ γ.toFun s₁ s₀
          let a₂ := segmentValue y₀ γ.toFun (s₀ + 1) s₁
          let b₁ := segmentValue y₀ δ.toFun t₁ t₀
          let b₂ := segmentValue y₀ δ.toFun (t₀ + 1) t₁
          let w := b₂ * a₂⁻¹ * b₁⁻¹ * a₁
          let w' := b₁⁻¹ * a₂⁻¹ * b₂ * a₁
          w ≠ 1 ∧ w' ≠ 1 ∧ ¬IsConj w w' ∧ ¬IsConj w w'⁻¹)
    {Ch : SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) →ₐ[ℂ] SkeinAlgebra o ℂ ζ}
    (hCh : IsChebyshevThreading (orderOf (ζ ^ 4)) Ch) :
    (¬4 ∣ orderOf ζ → Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) =
      Algebra.adjoin ℂ (Set.range Ch ∪ peripheralSkeins o ℂ ζ)) ∧
    (4 ∣ orderOf ζ → Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) =
      Algebra.adjoin ℂ
        (Ch '' evenSkeins o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) ∪ peripheralSkeins o ℂ ζ)) := by
  have hfin := hF.isFiniteTypeSurface
  have := hF.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hχ : surfaceEulerChar g p < 0 := by
    rw [surfaceEulerChar]
    omega
  obtain ⟨P, hPp, hP, hPloop, hPb⟩ := hF.exists_peripheralLoops o hχ
  obtain ⟨b, hb⟩ := Skein.BandModel.exists_basis_flatLift_of_isFiniteTypeSurface o hfin ℂ ζ
  have hind : LinearIndependent ℂ fun q : Multicurve (𝓡 2) F =>
      SkeinAlgebra.mk o ℂ ζ (Quot.out q).flatLift := by
    rw [show (fun q : Multicurve (𝓡 2) F => SkeinAlgebra.mk o ℂ ζ (Quot.out q).flatLift) = b from
      funext fun q => (hb (Quot.out q)).symm.trans (congrArg b (Quot.out_eq q))]
    exact b.linearIndependent
  refine center_eq_adjoin_of_surface hfin hgp hF hζ P hPp hP hPloop hPb c hc hcb
    (fun i => (d i).skein o ℂ ζ)
    (fun i => QuantumCommutation.skein_ne_zero_and_exists_quadratic o hind (hdb i) (honce i).1
      (honce i).2)
    (fun i => ?_) (fun i j hij => (commute_skein_of_disjoint (hcd i j hij)).eq) hCh
  obtain ⟨ht, s₀, s₁, t₀, t₁, hs, htt, h₀, h₁, hI, hsign, y₀, hw⟩ := htwice i
  exact QuantumCommutation.skein_mul_ne_and_exists_commute_quadratic o hind ht hs htt h₀ h₁ hI
    hsign hw

/-- **The centre theorem of the torus**, in any universe. -/
theorem center_eq_adjoin_of_genus_one (hF : IsPuncturedClosedSurface 1 0 F) {ζ : ℂˣ}
    (hζ : IsOfFinOrder ζ)
    {Ch : SkeinAlgebra o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) →ₐ[ℂ] SkeinAlgebra o ℂ ζ}
    (hCh : IsChebyshevThreading (orderOf (ζ ^ 4)) Ch) :
    (¬4 ∣ orderOf ζ → Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) =
      Algebra.adjoin ℂ (Set.range Ch ∪ peripheralSkeins o ℂ ζ)) ∧
    (4 ∣ orderOf ζ → Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) =
      Algebra.adjoin ℂ
        (Ch '' evenSkeins o ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) ∪ peripheralSkeins o ℂ ζ)) := by
  obtain ⟨X, _, _, _, _, _, o₀, f, g, -, hf, hg, hgf, hfg, hfo, -⟩ :=
    hF.isFiniteTypeSurface.exists_plane_model.{0, 0, _, 0} o
  obtain ⟨S₀, _, hS₀, V, hV, ⟨e⟩⟩ := hF
  let Θ : X ≃ₜ S₀ := (Homeomorph.mk ⟨f, g, hgf, hfg⟩ hf.continuous hg.continuous).trans
    (e.trans ((Homeomorph.setCongr (by simp [Finset.card_eq_zero.1 hV])).trans
      (Homeomorph.Set.univ S₀)))
  have := hS₀.compactSpace
  have : CompactSpace X := Θ.symm.compactSpace
  let S : ClosedOrientedManifold 2 := { carrier := X, orientation := o₀ }
  have hT := fun (Ch' : SkeinAlgebra o₀ ℂ (ζ ^ (orderOf (ζ ^ 4) ^ 2)) →ₐ[ℂ] SkeinAlgebra o₀ ℂ ζ)
    (h' : IsChebyshevThreading (orderOf (ζ ^ 4)) Ch') =>
    center_skeinAlgebra_of_genus_one (S := S) (hS₀.of_homeomorph Θ.symm) hζ h'
  have hgo := hfo.of_inverse hf hg hfg
  refine ⟨fun h4 => ?_, fun h4 => ?_⟩
  · rw [← image_univ]
    refine center_eq_adjoin_of_diffeomorph hg hf hgo hfg hgf ℂ univ univ
      (image_univ_of_surjective (AlgEquiv.surjective _)) (fun Ch' h' hn => ?_) hCh h4
    rw [image_univ]
    exact (hT Ch' h').1 hn
  · exact center_eq_adjoin_of_diffeomorph hg hf hgo hfg hgf ℂ _ _
      (mapEquiv_image_evenSkeins hg hf hgo hfg hgf ℂ _) (fun Ch' h' hn => (hT Ch' h').2 hn) hCh h4

end Canon.SkeinAlgebra

end
