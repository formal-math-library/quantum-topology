import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ConnectedFiniteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Theta
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.JoinSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Span
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Values
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RelativeSurgery
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ReverseValue
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaExistence
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaInvariance
import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# Assembly of the topological field theory of `θ_p`

The invariants of connected closed manifolds are linear in the skein class of the link, surgeries
along tubes lead from any connected filling of a non-empty surface to any other, and two non-empty
surfaces side by side have a connected filling whose links give fillings side by side. With the
surgery axiom these give the topological field theory.

## Main results

* `Canon.exists_bhmv_tqft_of`
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Canon

/-- The field theory of `θ_p` from the surgery axiom. -/
theorem exists_bhmv_tqft_of (p : ℕ) (hp : 3 ≤ p) (a : ℂˣ)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (haxiom : ∀ θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ,
      (∀ W, LinkedBordism.IsThetaValue p a W (θ W)) →
      ∀ (S : ExtendedSurface) (H H' : WeightedBordism ExtendedSurface.empty S) (n : ℕ)
        (τ : Fin n → Circle × ℂ → H.bordism.carrier)
        (σ : Fin n → Circle × ℂ → H'.bordism.carrier)
        (ψ : H.bordism.carrier → H'.bordism.carrier),
        H.bordism.IsSurgeryAlong H'.bordism τ σ ψ → ConnectedSpace H.bordism.carrier →
        ∀ L hL, bhmvSpace.vector θ (H'.withLink L hL) ∈ bhmvSpace.linkSpan θ H) :
    (∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
        ∃! x, W.IsThetaValue p a x) ∧
      ∀ θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ,
        (∀ W, LinkedBordism.IsThetaValue p a W (θ W)) →
        (∀ S, Module.Finite ℂ (bhmvSpace θ S)) ∧
        (∃ F : LinkedFieldTheory ℂ (bhmvSpace θ),
          (∀ {S T} (M : LinkedBordism S T) (x : LinkedBordism ExtendedSurface.empty S),
            F.map M (bhmvSpace.vector θ x) = bhmvSpace.vector θ (x.comp M)) ∧
          (∀ W, F.unit (bhmvSpace.vector θ W) = θ W) ∧
          (∀ {S} (x : LinkedBordism ExtendedSurface.empty S),
            F.map x (F.unit.symm 1) = bhmvSpace.vector θ x) ∧
          (∀ {S S'} (x : LinkedBordism ExtendedSurface.empty S)
            (y : LinkedBordism ExtendedSurface.empty S'),
            F.tensor S S' (bhmvSpace.vector θ x ⊗ₜ bhmvSpace.vector θ y) =
              bhmvSpace.vector θ (x.join y))) ∧
        (∀ (S : ExtendedSurface) (g : ℕ) (H : WeightedBordism ExtendedSurface.empty S),
          IsHandlebody g H.bordism.carrier →
          ∃ q : SkeinModule (I := (𝓡 2).prod (𝓡∂ 1)) H.bordism.orientation ℂ a →ₗ[ℂ]
              bhmvSpace θ S,
            Function.Surjective q ∧
            ∀ (L : FramedLink ((𝓡 2).prod (𝓡∂ 1)) H.bordism.carrier)
              (hL : ∀ i t, (L.band i t).proj ∈
                ((𝓡 2).prod (𝓡∂ 1)).interior H.bordism.carrier),
              q (SkeinModule.mk (I := (𝓡 2).prod (𝓡∂ 1)) H.bordism.orientation ℂ a L) =
                bhmvSpace.vector θ (H.withLink L hL)) ∧
        (∀ S : ExtendedSurface, ∃ B : bhmvSpace θ S →ₗ[ℂ] bhmvSpace θ S →ₗ⋆[ℂ] ℂ,
          ∀ x y : LinkedBordism ExtendedSurface.empty S,
            B (bhmvSpace.vector θ x) (bhmvSpace.vector θ y) = θ (x.comp y.reverse)) := by
  have hκ := LinkDiagram.bhmvKappa_ne_zero ha hp
  have hvanish := fun (A : ClosedOrientedManifold 3) (_ : ConnectedSpace A.carrier) =>
    A.exists_pairFunctional hp ha
  have hlin := fun A hA => (hvanish A hA).imp fun _ h => h.1
  have hr : 2 ≤ orderOf (a ^ 4) := by
    have h1 : a ^ 4 ≠ 1 := fun h => ha.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by omega)
      (by simpa using congrArg Units.val h)
    have h0 : 0 < orderOf (a ^ 4) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
      ⟨2 * p, by omega, Units.ext (by
        push_cast
        rw [← pow_mul, mul_comm, pow_mul, ha.pow_eq_one, one_pow])⟩)
    have := mt orderOf_eq_one_iff.1 h1
    omega
  have huniq : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) (x y : ℂ),
      W.IsThetaValue p a x → W.IsThetaValue p a y → x = y := fun W x y =>
    LinkedBordism.IsThetaValue.unique fun A hA L s t hs ht => by
      obtain ⟨Φ, hΦ⟩ := hlin A hA
      exact (hΦ L s hs).trans (hΦ L t ht).symm
  refine ⟨fun W => (W.exists_isThetaValue hp ha).elim fun x hx =>
    ⟨x, hx, fun y hy => huniq W y x hy hx⟩, fun θ hval => ?_⟩
  have hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W' := fun {W W'} h =>
    huniq W' _ _ ((hval W).of_isEquivalent h) (hval W')
  have hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ (W.comp V) = θ W * θ V := fun W V => huniq _ _ _ (hval _) ((hval W).comp hκ (hval V))
  have hweight : ∀ k : ℤ, ∃ c : ℂ,
      ∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
        θ { W with weight := W.weight + k } = c * θ W := fun k =>
    ⟨_, fun W => huniq _ _ _ (hval _) ((hval W).add_weight hκ k)⟩
  have hconn : ∀ (S : ExtendedSurface) (H : WeightedBordism ExtendedSurface.empty S)
      (x : LinkedBordism ExtendedSurface.empty S), ConnectedSpace H.bordism.carrier →
      ConnectedSpace x.bordism.carrier → Nonempty S.surface.carrier →
      bhmvSpace.vector θ x ∈ bhmvSpace.linkSpan θ H := fun S H x hH hx hS =>
    bhmvSpace.vector_mem_linkSpan_of_reflTransGen (haxiom θ hval S) H x
      (Bordism.reflTransGen_isSurgeryAlong _ _) hθ hweight
  have hfill : ∀ P Q : ExtendedSurface, Nonempty P.surface.carrier →
      Nonempty Q.surface.carrier →
      ∀ x : LinkedBordism ExtendedSurface.empty (P.disjointUnion Q),
        ConnectedSpace x.bordism.carrier →
        bhmvSpace.vector θ x ∈ bhmvSpace.joinSpan θ P Q := fun P Q hP hQ x hx => by
    obtain ⟨H, hH, hle⟩ := Neck.exists_connectedSpace_linkSpan_le_joinSpan (P := P) (Q := Q) hr rfl
      hval hθ hvanish (Neck.exists_vector_shellFilling hp ha hval hlin hconn)
    exact hle (hconn _ H x hH hx (hP.map Sum.inl))
  have hconj := LinkedBordism.thetaValue_reverse ha hp hval huniq
  have hfinite : ∀ S, Module.Finite ℂ (bhmvSpace θ S) :=
    bhmvSpace.finite_of_forall_connected hθ hweight hfill hmul fun S hS =>
      bhmvSpace.finite_of_connected hp ha hval (fun _ _ h => hθ h) hlin hconj
        (fun T hT H hH => bhmvSpace.linkSpan_eq_top hθ hmul H fun x hx =>
          hconn T H x hH hx inferInstance) S
  exact ⟨hfinite, bhmvSpace.exists_fieldTheory_of_isThetaValue hp ha hval
      (fun W x hx => huniq W x _ hx (hval W)) hθ hfinite
      (bhmvSpace.joinSpan_eq_top hθ hweight hfill),
    fun S g H hH => bhmvSpace.exists_surjective_skeinVector hval (fun _ _ h => hθ h) hmul hlin
      (fun H x hH hx _ => hconn S H x hH hx inferInstance) H hH,
    fun S => bhmvSpace.exists_form hθ hconj⟩

end Canon

end
