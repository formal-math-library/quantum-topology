import Canon.Other.Proofs.Lemmas.Knot.FramedMirror
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Mirror
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UpsideDown
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PairMirror
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Reverse
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction

/-!
# The invariant of a reversed bordism

A mirrored diagram presents the manifold with the opposite orientation and the same link, so the
invariants of pairs and the values of `θ_p` are conjugated by reversal.

## Main results

* `Canon.ClosedOrientedManifold.IsPairValue.reverse`;
* `Canon.LinkedBordism.IsThetaValue.reverse`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {L : FramedLink (𝓡 3) M.carrier} {D : LinkDiagram}
  {S : Finset D.Component}

/-- The mirror image of a presentation presents the opposite orientation. -/
theorem IsLinkPresentedBy.reverse (h : M.IsLinkPresentedBy L D S)
    {κ : D.Component ≃ D.mirror.Component}
    (hκ : ∀ v, κ (D.componentAt v) =
      D.mirror.componentAt ((LinkDiagram.Symmetry.ofMirror D).visitMap v)) :
    M.reverse.IsLinkPresentedBy L D.mirror (S.map κ.toEmbedding) := by
  obtain ⟨F, hF, strand, e, hv, hcomp, τ, ψ, σ, hτ, g, L', hL, ι, hband⟩ := h
  refine ⟨F.mirror, hF.mirror, fun x => strand (x.1, !x.2), κ.symm.trans e, hv.mirror hF,
    fun ⟨c, b⟩ => ?_, ?_⟩
  · exact (congrArg e ((congrArg κ.symm (LinkDiagram.componentAt_mirror hκ c b)).trans
      (κ.symm_apply_apply _))).trans (hcomp _)
  have hS : (S.map κ.toEmbedding).map (κ.symm.trans e).toEmbedding = S.map e.toEmbedding := by
    rw [Finset.map_map]
    refine congrArg (fun f => S.map f) ?_
    ext x
    simp
  obtain ⟨R, hR⟩ := Link.zReflection_eq_linear
  have hbb : ∀ (i : Fin F.numComponents) (t : ℝ),
      blackboardField (F.mirror.curve i) t = Link.zReflection (blackboardField (F.curve i) t) := by
    intro i t
    have hd : deriv (F.mirror.curve i) t = Link.zReflection (deriv (F.curve i) t) := by
      rw [← hR, show F.mirror.curve i = R ∘ F.curve i from funext fun u => by rw [hR]; rfl]
      exact (R.hasFDerivAt.comp_hasDerivAt t
        (((F.smooth i).differentiable (by simp)) t).hasDerivAt).deriv
    ext j
    rw [blackboardField, hd]
    fin_cases j <;> simp [blackboardField, Link.coe_zReflection]
  have hfr : ∀ i : Fin F.numComponents, (F.mirror.blackboard hF.mirror.immersed).framingNumber i =
      -(F.blackboard hF.immersed).framingNumber i := by
    have hcongr : ∀ G G' : SpatialFramedLink, G = G' → ∀ (i : Fin G.numComponents)
        (i' : Fin G'.numComponents), (i : ℕ) = i' → G.framingNumber i = G'.framingNumber i' := by
      rintro G _ rfl i i' h
      rw [Fin.ext h]
    have he : F.mirror.blackboard hF.mirror.immersed = (F.blackboard hF.immersed).mirrorImage :=
      SpatialFramedLink.mk_congr (fun _ _ => rfl) hbb ..
    intro i
    exact (hcongr _ _ he i i rfl).trans
      (congrFun (SpatialFramedLink.framingNumber_mirrorImage (F.blackboard hF.immersed)) i)
  have key : ∀ C : Finset (Fin F.numComponents), C = S.map e.toEmbedding → ∃ τ' σ',
      (F.mirror.sublink C).HasTubeFramings τ' (fun j =>
        (F.mirror.blackboard hF.mirror.immersed).framingNumber (C.orderEmbOfFin rfl j)) ∧
      (F.mirror.sublink C).IsSurgeryGluing (-M.orientation) τ' (ψ ∘ sphereFlip) σ' := by
    rintro C rfl
    exact ⟨_, _,
      ⟨hτ.mirror.1, fun j => (hτ.mirror.2 j).imp fun _ h => h.trans (hfr _).symm⟩, g.mirror⟩
  obtain ⟨τ', σ', hτ', g'⟩ := key _ hS
  refine ⟨τ', ψ ∘ sphereFlip, σ', hτ', g', L', hL, ι.trans (κ.subtypeEquiv fun i => by simp),
    fun j t => ?_⟩
  · refine (hband j t).trans ?_
    show tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        ⟨F.curve (e (ι j)) t, blackboardField (F.curve (e (ι j))) t⟩ =
      tangentMap (𝓡 3) (𝓡 3) ((ψ ∘ sphereFlip) ∘ toSphereThree)
        ⟨F.mirror.curve (e (κ.symm (κ (ι j)))) t,
          blackboardField (F.mirror.curve (e (κ.symm (κ (ι j))))) t⟩
    have hinv : ∀ q, R (R q) = q := fun q => by rw [hR, Link.zReflection_zReflection]
    have e₁ : (ψ ∘ sphereFlip) ∘ toSphereThree = (ψ ∘ toSphereThree) ∘ R := by
      funext q
      simp [hR, sphereFlip_toSphereThree]
    have hq : toSphereThree (F.curve (e (ι j)) t) ∉
        (F.sublink (S.map e.toEmbedding)).sphereImage :=
      fun ⟨y, hy, h⟩ => Link.notMem_sublink_image (by simpa using (ι j).2) t
        (toSphereThree_injective h ▸ hy)
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (R (R (F.curve (e (ι j)) t))) := by
      rw [hinv]
      exact ((g.exterior_localDiffeomorph _ hq).mdifferentiableAt (by simp)).comp _
        ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
    rw [κ.symm_apply_apply, hbb, e₁,
      show F.mirror.curve (e (ι j)) t = R (F.curve (e (ι j)) t) by rw [hR]; rfl, ← hR,
      tangentMap_comp_at _ hd R.mdifferentiableAt]
    refine congrArg _ ?_
    refine Bundle.TotalSpace.ext (hinv _).symm (heq_of_eq ?_)
    show _ = mfderiv (𝓡 3) (𝓡 3) R _ (R _)
    rw [R.hasMFDerivAt.mfderiv]
    exact (hinv _).symm

/-- Reversing the orientation conjugates the invariant of a pair. -/
theorem IsPairValue.reverse {p : ℕ} {a : ℂˣ} {x : ℂ} (h : M.IsPairValue p a L x) :
    M.reverse.IsPairValue p a L (conj x) := by
  obtain ⟨hpa, D, S, hD, rfl⟩ := h
  obtain ⟨κ, hκ⟩ := (LinkDiagram.Symmetry.ofMirror D).exists_componentEquiv
  exact ⟨hpa, _, _, hD.reverse hκ, (LinkDiagram.pairValue_mirror hpa.2 hpa.1 hκ S).symm⟩

end ClosedOrientedManifold

namespace LinkedBordism

variable {p : ℕ} {a : ℂˣ} {W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty} {x : ℂ}

/-- Reversal conjugates the values of `θ_p`. -/
theorem IsThetaValue.reverse (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p)
    (h : W.IsThetaValue p a x) : W.reverse.IsThetaValue p a (conj x) := by
  obtain ⟨n, M, f, L, v, hf, hfd, hfu, hfs, hv, rfl⟩ := h
  refine ⟨n, fun i => (M i).reverse, f, L, fun i => conj (v i), fun i => ?_, hfd, hfu, hfs,
    fun i => (hv i).reverse, ?_⟩
  · obtain ⟨hc, hi, hd, ho⟩ := hf i
    exact ⟨hc, hi, hd, isOrientationPreserving_neg_neg_iff.2 ho⟩
  · rw [map_mul, map_zpow₀, map_prod, conj_bhmvKappa ha hp, inv_zpow, ← zpow_neg]
    rfl

/-- Where `θ_p` has at most one value, reversal conjugates it. -/
theorem thetaValue_reverse {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p) (hθ : ∀ W, IsThetaValue p a W (θ W))
    (hunique : ∀ W x y, IsThetaValue p a W x → IsThetaValue p a W y → x = y)
    (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) :
    θ W.reverse = conj (θ W) :=
  hunique _ _ _ (hθ _) ((hθ W).reverse ha hp)

end LinkedBordism

end Canon

end
