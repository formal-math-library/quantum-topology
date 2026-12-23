import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentationExistence
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationVanishing

/-!
# The pair values of a connected manifold are the values of one functional

A diagram that presents a framed link in a manifold gives a surgery presentation whose functional
takes the pair value of the diagram on the link. As all presentations give one functional, so
does every pair value of the manifold.

## Main results

* `Canon.ClosedOrientedManifold.IsLinkPresentedBy.exists_presentation`
* `Canon.ClosedOrientedManifold.IsPairValue.eq_apply`
* `Canon.ClosedOrientedManifold.exists_pairFunctional`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {p : ℕ} {a : ℂˣ}

/-- A diagram of a framed link in a manifold gives a presentation whose functionals take the pair
value of the diagram on the link. -/
theorem IsLinkPresentedBy.exists_presentation (hp : 3 ≤ p) {L : FramedLink (𝓡 3) M.carrier}
    {D : LinkDiagram} {S : Finset D.Component} (h : M.IsLinkPresentedBy L D S) :
    ∃ (G : SpatialFramedLink) (τ : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → M.carrier) (σ : Fin G.numComponents → ℝ × ℂ → M.carrier),
      G.toLink.HasTubeFramings τ G.framingNumber ∧
        G.toLink.IsSurgeryGluing M.orientation τ ψ σ ∧
          ∀ Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ, G.IsPresentationFunctional ψ p Φ →
            Φ (SkeinModule.mk M.orientation ℂ a L) = D.pairValue p a S := by
  obtain ⟨F, hF, strand, e, hproj, he, τ, ψ, σ, ht, g, L', hiso, ι, hband⟩ := h
  let C := S.map e.toEmbedding
  let B := F.blackboard hF.immersed
  let G : SpatialFramedLink := ⟨F.sublink C, fun i => B.framing (C.orderEmbOfFin rfl i),
    fun i => B.isFraming (C.orderEmbOfFin rfl i)⟩
  have hfr : G.framingNumber = fun i => B.framingNumber (C.orderEmbOfFin rfl i) := funext fun i =>
    SpatialFramedLink.framingNumber_eq_of_curve_eq (fun _ => rfl) fun _ => rfl
  let κ : Fin G.numComponents ≃ {x // x ∈ S} :=
    (C.orderIsoOfFin rfl).toEquiv.trans (e.subtypeEquiv fun x => by simp [C]).symm
  refine ⟨G, τ, ψ, σ, hfr ▸ ht, g, fun Φ hΦ => ?_⟩
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso]
  refine hΦ.apply_eq_pairValue hp g hF hproj e he κ (fun i => ?_) ι hband
  rw [show e (κ i) = C.orderEmbOfFin rfl i from e.apply_symm_apply _]
  rfl

/-- The functional of a presentation takes every pair value on its link. -/
theorem IsPairValue.eq_apply [ConnectedSpace M.carrier] (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) {G : SpatialFramedLink}
    {τ : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
    {σ : Fin G.numComponents → ℝ × ℂ → M.carrier}
    {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ} (ht : G.toLink.HasTubeFramings τ G.framingNumber)
    (g : G.toLink.IsSurgeryGluing M.orientation τ ψ σ) (hΦ : G.IsPresentationFunctional ψ p Φ)
    {K : FramedLink (𝓡 3) M.carrier} {v : ℂ} (hv : M.IsPairValue p a K v) :
    v = Φ (SkeinModule.mk M.orientation ℂ a K) := by
  obtain ⟨-, D, S, hD, rfl⟩ := hv
  obtain ⟨G', τ', ψ', σ', ht', g', hval⟩ := hD.exists_presentation (a := a) hp
  obtain ⟨Φ', hΦ'⟩ := g'.exists_presentationFunctional hp ha ht'
  rw [hΦ.eq hp ha ht g ht' g' hΦ']
  exact (hval Φ' hΦ').symm

/-- The pair values of a connected closed oriented manifold are the values of one functional on
its skein module, zero on threaded links with the colour `r - 1` on a component, `r` the order of
`a ^ 4`. -/
theorem exists_pairFunctional (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) :
    ∃ Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ,
      (∀ (K : FramedLink (𝓡 3) M.carrier) v,
        M.IsPairValue p a K v → v = Φ (SkeinModule.mk M.orientation ℂ a K)) ∧
      ∀ (L : FramedLink (𝓡 3) M.carrier) (R : Fin L.numComponents → Polynomial ℂ) i,
        R i = Polynomial.Chebyshev.S ℂ ((orderOf (a ^ 4) : ℤ) - 1) →
          Φ (SkeinModule.threadEach M.orientation a L R) = 0 := by
  obtain ⟨D₀, S₀, h₀⟩ := M.exists_isLinkPresentedBy (FramedLink.emptyLink (𝓡 3) M.carrier)
  obtain ⟨G, τ, ψ, σ, ht, g, -⟩ := h₀.exists_presentation (a := a) hp
  obtain ⟨Φ, hΦ⟩ := g.exists_presentationFunctional hp ha ht
  exact ⟨Φ, fun K v hv => hv.eq_apply hp ha ht g hΦ,
    hΦ.apply_threadEach_eq_zero hp ha ht g rfl⟩

end Canon.ClosedOrientedManifold

end
