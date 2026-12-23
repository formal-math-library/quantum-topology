import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyKappa
import Canon.Other.Proofs.Lemmas.QuantumInvariant.OddColourVanishing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique

/-!
# The normalised trace as a ratio of values of the functional of a manifold

The normalised trace of a diagram presenting a banded link in a connected manifold is the value of
the functional of the manifold on the link threaded by the colour over its value on the empty link.

## Main results

* `Canon.TraceClosure.isNormalisedTrace_mul_apply_empty`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.TraceClosure

open Skein

variable {M : ClosedOrientedManifold 3}

/-- Threading one along a link erases it. -/
theorem threadEach_one_eq_mk_emptyLink {a : ℂˣ} (K : FramedLink (𝓡 3) M.carrier) :
    SkeinModule.threadEach M.orientation a K (fun _ => (1 : ℂ[X])) =
      SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _) := by
  rw [show (fun _ : Fin K.numComponents => (1 : ℂ[X])) = fun _ => X ^ 0 from
    funext fun _ => (pow_zero _).symm,
    SkeinModule.threadEach_X_pow (K.isParallelCopies_parallel fun _ => 0)]
  obtain ⟨e, δ, -, -, -, f, -⟩ := K.isParallelCopies_parallel fun _ => 0
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  have : IsEmpty (Fin (K.parallel fun _ => 0).numComponents) := ⟨fun x => (f x).2.elim0⟩
  rw [FramedLink.support, iUnion_of_empty]
  simp [FramedLink.support, FramedLink.emptyLink]

/-- The normalised trace of a diagram presenting a banded link times the value of a connected
manifold is its value on the link threaded by the colour, and the value of the manifold is not
zero. -/
theorem isNormalisedTrace_mul_apply_empty [ConnectedSpace M.carrier]
    {L : FramedLink (𝓡 3) M.carrier} {D : LinkDiagram} {S : Finset D.Component}
    (hD : M.IsLinkPresentedBy L D S) {n r : ℕ} {a : ℂˣ} {t : ℂ}
    (h : D.IsNormalisedTrace S n (2 * r) a t) (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) M.carrier) v, M.IsPairValue (2 * r) a K v →
      v = Φ (SkeinModule.mk M.orientation ℂ a K)) :
    Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) ≠ 0 ∧
      t * Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) =
        Φ (SkeinModule.threadEach M.orientation a L
          fun _ => Chebyshev.S ℂ ((n - 1 : ℕ) : ℤ)) := by
  classical
  obtain ⟨⟨-, h4, -, ha⟩, hne, rfl⟩ := h
  have hp : 3 ≤ 2 * r := by omega
  obtain ⟨F, hF, strand, e, hproj, he, τ, ψ, σ, ht, g, L', hiso, ι, hband⟩ := hD
  let C := S.map e.toEmbedding
  let B := F.blackboard hF.immersed
  let G : SpatialFramedLink := ⟨F.sublink C, fun i => B.framing (C.orderEmbOfFin rfl i),
    fun i => B.isFraming (C.orderEmbOfFin rfl i)⟩
  have hfr : G.framingNumber = fun i => B.framingNumber (C.orderEmbOfFin rfl i) := funext fun i =>
    SpatialFramedLink.framingNumber_eq_of_curve_eq (fun _ => rfl) fun _ => rfl
  have ht' : G.toLink.HasTubeFramings τ G.framingNumber := hfr ▸ ht
  let κ : Fin G.numComponents ≃ {x // x ∈ S} :=
    (C.orderIsoOfFin rfl).toEquiv.trans (e.subtypeEquiv fun x => by simp [C]).symm
  have hG : ∀ i, G.toFramedLink.band i = B.toFramedLink.band (e (κ i)) := fun i => by
    rw [show e (κ i) = C.orderEmbOfFin rfl i from e.apply_symm_apply _]
    rfl
  obtain ⟨Φ', hΦ'⟩ := g.exists_presentationFunctional hp ha ht'
  have hΦΦ' : Φ = Φ' := SkeinModule.hom_ext fun K => by
    obtain ⟨D₁, S₁, h₁⟩ := M.exists_isLinkPresentedBy K
    have hv : M.IsPairValue (2 * r) a K (D₁.pairValue (2 * r) a S₁) :=
      ⟨⟨hp, ha⟩, D₁, S₁, h₁, rfl⟩
    exact (hΦ K _ hv).symm.trans (hv.eq_apply hp ha ht' g hΦ')
  subst hΦΦ'
  set N := LinkDiagram.so3Eta (2 * r) a ^ (1 + S.card) *
    LinkDiagram.bhmvKappa (2 * r) a ^ (-(D.subSignature S)) with hN
  have hN0 : N ≠ 0 := mul_ne_zero (pow_ne_zero _ (LinkDiagram.eta_ne_zero ha hp))
    (zpow_ne_zero _ (LinkDiagram.bhmvKappa_ne_zero ha hp))
  have hval : ∀ j : ℕ, Φ (SkeinModule.threadEach M.orientation a L'
      fun _ => Chebyshev.S ℂ (j : ℤ)) =
        N * bracketEval a (D.partialKirbyBracket S (2 * r / 2 - 1) fun _ => j) := fun j => by
    rw [Nat.mul_div_cancel_left r two_pos,
      hproj.bracketEval_partialKirbyBracket_eq hF e he S a r j]
    exact hΦ'.apply_threadEach_eq_threadValue g hF hproj e he κ hG ι hband _
  have h0 : Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) =
      N * bracketEval a (D.partialKirbyBracket S (2 * r / 2 - 1) fun _ => 0) := by
    rw [← hval 0, ← threadEach_one_eq_mk_emptyLink L']
    simp
  refine ⟨h0 ▸ mul_ne_zero hN0 hne, ?_⟩
  rw [SkeinModule.threadEach_eq_of_isIsotopic hiso, hval, h0]
  field_simp

end Canon.TraceClosure

end
