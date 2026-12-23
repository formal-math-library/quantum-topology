/-
Two lasagna algebras of foam homology on the cables of a link.
-/
import Canon.Bridge.Proofs.KhRTwo.Clauses.Reading
import Canon.Bridge.Proofs.Lasagna.Flips.Tube

/-!
# Two lasagna algebras of foam homology on the cables of a link

In every lasagna algebra of the homology of `gl₂` foams a cobordism in a shell acts by the map of
the movies that present it.  So two such algebras have isomorphic spaces on the mirror images of
drawn links, and the isomorphisms commute with the maps of shells, without any sign.  An isotopy
carries a tube to a model tube, whose cables are such mirror images.  So the same holds on the
cables of every link, for the diagrams in the cone over its tube.

## Main results

* `Supplements.exists_mirrorEquiv`: mirror images of drawn links.
* `Supplements.exists_cableEquiv`: cables of a link.
-/

open BarNatan FoamCat KhRTwo Lasagna
open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter

noncomputable section

namespace Supplements

/-- The value of a graded isomorphism at a homogeneous element. -/
theorem congrLinearEquiv_of {ι : Type} [DecidableEq ι] {R : Type} [Semiring R]
    {M M' : ι → Type} [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M i)]
    [∀ i, Module R (M' i)] (e : ∀ i, M i ≃ₗ[R] M' i) (i : ι) (x : M i) :
    DirectSum.congrLinearEquiv e (DirectSum.of M i x) = DirectSum.of M' i (e i x) :=
  DirectSum.lmap_lof (fun i => (e i).toLinearMap) i x

variable {k : Type} [Field k] {A A' : Theory.{0} k 2}

/-- **Two algebras of foam homology on the mirror images of drawn links**: their spaces are
isomorphic, and the isomorphisms commute with the maps of the shells of cobordisms. -/
theorem exists_mirrorEquiv (hA : IsFoamKhRAlgebra A) (hA' : IsFoamKhRAlgebra A') :
    ∃ θ : ∀ (X : DrawnRecord) (K : SphereLink), IsVerticalMirror K X.link → ∀ p,
        A.space K p ≃ₗ[k] A'.space K p,
      ∀ (X Y : DrawnRecord) (K M : SphereLink) (hK : IsVerticalMirror K X.link)
        (hM : IsVerticalMirror M Y.link) (S : Knot.LinkCobordism X.link Y.link)
        (E : Diagram (fun _ : Unit => K) M), E.IsShellOf S → ∀ p (x : A.space K p),
          A'.evaluate E (fun _ => p) (fun _ => θ X K hK p x) =
            θ Y M hM _ (A.evaluate E (fun _ => p) fun _ => x) := by
  obtain ⟨e, -, -, he⟩ := hA
  obtain ⟨e', -, -, he'⟩ := hA'
  refine ⟨fun X K hK p => (e (drawnMirror X) K hK p).trans (e' (drawnMirror X) K hK p).symm,
    fun X Y K M hK hM S E hE p x => ?_⟩
  obtain ⟨R, -, hR⟩ := exists_isOrientedShellOver (L := (drawnMirror X).link)
    (L' := (drawnMirror Y).link) hK hM (isShellOf_iff_isShellOver.1 hE)
  obtain ⟨_, _, _, hG, -⟩ := hasAgreeingMap (X := drawnMirror X) (Y := drawnMirror Y) R
  refine (e' (drawnMirror Y) M hM _).injective (Subtype.ext ?_)
  refine (he' (drawnMirror X) (drawnMirror Y) K M hK hM R _ E hR (hG k) p _).trans ?_
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact (he (drawnMirror X) (drawnMirror Y) K M hK hM R _ E hR (hG k) p x).symm

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **Two algebras of foam homology on the cables of a link**: their spaces are isomorphic, and the
isomorphisms commute with the maps of the collared diagrams in the cone over the tube. -/
theorem exists_cableEquiv (hA : IsFoamKhRAlgebra A) (hA' : IsFoamKhRAlgebra A')
    (T : Knot.Tube L) :
    ∃ θ : ∀ c p, A.space (cable T c) p ≃ₗ[k] A'.space (cable T c) p,
      ∀ c c' (E : Diagram (fun _ : Unit => cable T c) (cable T c')), E.IsTubularShell T →
        ∀ v, A'.totalMap E (DirectSum.congrLinearEquiv (θ c) v) =
          DirectSum.congrLinearEquiv (θ c') (A.totalMap E v) := by
  obtain ⟨W, hW, hgen, hev⟩ := CableBraid.exists_isModelTube_carried T
  obtain ⟨ε₀, hε₀, hrec⟩ := W.exists_record_placed hgen hW
  obtain ⟨ε, ⟨L', T', Ξ, hi, hmod, hT⟩, hε⟩ := (hev.and (Ioo_mem_nhdsGT hε₀)).exists
  have hdata : ∀ c, ∃ X : DrawnRecord, IsVerticalMirror (cable T' c) X.link := fun c => by
    obtain ⟨X, -, -, hX⟩ := hrec ε hε T' hmod (cable T' c) _ _ _ (Shape.isPlaced_cable T' c)
      (Shape.point_im c)
    exact ⟨X, hX⟩
  choose X hX using hdata
  obtain ⟨θ, hθ⟩ := exists_mirrorEquiv hA hA'
  have hΞ := preserves_of_isotopicRefl hi
  let t (B : Theory.{0} k 2) (c) := B.transportSum Ξ hΞ _ _ (isMappedTo_cable hT c)
  let Θ (c) := DirectSum.congrLinearEquiv (θ (X c) _ (hX c))
  let ψ (c) (p) := (A.transport Ξ hΞ _ _ (isMappedTo_cable hT c) p).trans
    ((θ (X c) _ (hX c) p).trans (A'.transport Ξ hΞ _ _ (isMappedTo_cable hT c) p).symm)
  have key : ∀ c v, t A' c (DirectSum.congrLinearEquiv (ψ c) v) = Θ c (t A c v) := fun c =>
    LinearMap.congr_fun
      (f := (t A' c).toLinearMap ∘ₗ (DirectSum.congrLinearEquiv (ψ c)).toLinearMap)
      (g := (Θ c).toLinearMap ∘ₗ (t A c).toLinearMap)
      (DirectSum.linearMap_ext k fun p => LinearMap.ext fun x => by
        simp [t, Θ, ψ, DirectSum.lof_eq_of, congrLinearEquiv_of, Theory.transportSum_of])
  refine ⟨ψ, fun c c' E hE v => (t A' c').injective ?_⟩
  obtain ⟨S, E₁, hS, -, hsq⟩ := hE.exists_shell hmod hi hT (isMappedTo_cable hT c)
    (isMappedTo_cable hT c') (hX c) (hX c')
  have hnat : ∀ w, A'.totalMap E₁ (Θ c w) = Θ c' (A.totalMap E₁ w) :=
    LinearMap.congr_fun (f := A'.totalMap E₁ ∘ₗ (Θ c).toLinearMap)
      (g := (Θ c').toLinearMap ∘ₗ A.totalMap E₁)
      (DirectSum.linearMap_ext k fun p => LinearMap.ext fun x => by
        simp [Θ, DirectSum.lof_eq_of, congrLinearEquiv_of, Theory.totalMap_of,
          hθ _ _ _ _ (hX c) (hX c') S E₁ hS])
  exact (LinearMap.congr_fun (hsq A') _).symm.trans ((congrArg _ (key c v)).trans ((hnat _).trans
    ((congrArg (Θ c') (LinearMap.congr_fun (hsq A) v)).trans (key c' _).symm)))

end Supplements

end
