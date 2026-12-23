import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationComparison
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationFunctional

/-!
# All surgery presentations of a manifold give one functional

The functionals that two surgery presentations of a closed oriented manifold give on its skein
module agree.

## Main results

* `Canon.SpatialFramedLink.IsPresentationFunctional.eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {M : ClosedOrientedManifold 3}

/-- A link whose points all come from space off the surgery link is carried by the gluing from a
link in space off it. -/
theorem Link.IsSurgeryGluing.exists_reading {F : Link}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
    {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}
    (g : F.IsSurgeryGluing M.orientation τ ψ σ) (L : FramedLink (𝓡 3) M.carrier)
    (hL : ∀ i t, ∃ x ∉ F.image, ψ (toSphereThree x) = (L.band i t).proj) :
    ∃ (R : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (ι : Fin L.numComponents ≃ Fin R.numComponents), Disjoint R.image F.image ∧
      ∀ j t, L.band j t = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.band (ι j) t) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨F.imageᶜ, (show IsClosed F.image from isClosed_iUnion_of_finite fun i =>
      ((F.periodic i).compact_of_continuous one_ne_zero
        (F.smooth i).continuous).isClosed).isOpen_compl⟩
  by_cases hne : Nonempty U
  · have hs : ∀ x : U, toSphereThree x.1 ∉ F.sphereImage := fun x hm =>
      x.2 (toSphereThree_injective.mem_set_image.1 hm)
    have hd₀ := contMDiff_toSphereThree.mdifferentiable (by simp)
    have hjl : ∀ x : U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x.1 := fun x =>
      (isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
        toSphereThree_injective.injOn
        (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ x.1)).comp _ _
        (g.exterior_localDiffeomorph _ (hs x))
    have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : U => ψ (toSphereThree x.1) := fun x =>
      (hjl x).contMDiffAt.comp x (contMDiff_subtype_val x)
    have hji : Injective fun x : U => ψ (toSphereThree x.1) := fun x y h =>
      Subtype.ext (toSphereThree_injective (g.exterior_injective (hs x) (hs y) h))
    have hjd : ∀ x : U, Bijective (mfderiv (𝓡 3) (𝓡 3) (fun x : U => ψ (toSphereThree x.1)) x) :=
      fun x => by
      rw [show (fun x : U => ψ (toSphereThree x.1)) =
          (ψ ∘ toSphereThree) ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) from rfl,
        mfderiv_comp x ((hjl x).mdifferentiableAt (by simp))
          ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
      exact (bijective_differential (hjl x) (by simp)).comp
        (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) U x)
    obtain ⟨R₀, e, he⟩ := L.exists_pull hj hji hjd fun y hy => by
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hy
      obtain ⟨x, hx, hxy⟩ := hL i t
      exact ⟨⟨x, hx⟩, hxy⟩
    have hval : ∀ x : U, Injective (mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) x) := fun x =>
      (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) U x).1
    refine ⟨R₀.map contMDiff_subtype_val Subtype.val_injective hval, e,
      disjoint_left.2 fun y hy hy' => ?_, fun j t => ?_⟩
    · obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hy
      exact (R₀.band i t).proj.2 hy'
    · rw [← he j t]
      exact tangentMap_comp_at _ ((hjl _).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  · have h0 : L.numComponents = 0 := Nat.eq_zero_of_not_pos fun h => by
      obtain ⟨x, hx, -⟩ := hL ⟨0, h⟩ 0
      exact hne ⟨⟨x, hx⟩⟩
    exact ⟨FramedLink.emptyLink _ _, finCongr h0, disjoint_left.2 fun y hy => by
      obtain ⟨i, -⟩ := FramedLink.mem_image.1 hy
      exact i.elim0, fun j => absurd j.isLt (by omega)⟩

namespace SpatialFramedLink.IsPresentationFunctional

variable {p : ℕ} {a : ℂˣ} {G G₂ : SpatialFramedLink}
  {τ : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
  {σ : Fin G.numComponents → ℝ × ℂ → M.carrier}
  {τ₂ : Fin G₂.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ₂ : SphereThree → M.carrier}
  {σ₂ : Fin G₂.numComponents → ℝ × ℂ → M.carrier}
  {Φ Φ₂ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}

/-- Two presentations of a manifold have one functional. -/
theorem eq (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (ht : G.toLink.HasTubeFramings τ G.framingNumber)
    (g : G.toLink.IsSurgeryGluing M.orientation τ ψ σ) (hΦ : G.IsPresentationFunctional ψ p Φ)
    (ht₂ : G₂.toLink.HasTubeFramings τ₂ G₂.framingNumber)
    (g₂ : G₂.toLink.IsSurgeryGluing M.orientation τ₂ ψ₂ σ₂)
    (hΦ₂ : G₂.IsPresentationFunctional ψ₂ p Φ₂) : Φ = Φ₂ := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun c r => ?_)
  obtain ⟨L, rfl⟩ := Quot.exists_rep c
  suffices h : Φ (SkeinModule.mk M.orientation ℂ a L) = Φ₂ (SkeinModule.mk M.orientation ℂ a L) by
    have hr : ∀ Ψ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ,
        Ψ (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) r)) =
          r * Ψ (SkeinModule.mk M.orientation ℂ a L) := fun Ψ => by
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, smul_eq_mul]
      rfl
    exact (hr Φ).trans ((congrArg (r * ·) h).trans (hr Φ₂).symm)
  obtain ⟨L₁, hiso₁, hoff₁⟩ := g.exists_isIsotopic_spatial L
  obtain ⟨D, hiso, g₂', hcores, hoff₂⟩ :=
    g₂.exists_general_position g.isSurgeryExchange.target_tubes L₁
  have hi : ∀ E : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier, ∀ x,
      Injective (mfderiv (𝓡 3) (𝓡 3) E x) := fun E x =>
    (bijective_differential (E.isLocalDiffeomorph x) (by simp)).injective
  set L₂ := L₁.map D.symm.contMDiff D.symm.injective (hi D.symm)
  have hD : ∀ i t, tangentMap (𝓡 3) (𝓡 3) D (L₂.band i t) = L₁.band i t := fun i t => by
    show tangentMap (𝓡 3) (𝓡 3) D (tangentMap (𝓡 3) (𝓡 3) D.symm (L₁.band i t)) = _
    rw [← tangentMap_comp_at _ (D.contMDiff.mdifferentiableAt (by simp))
      (D.symm.contMDiff.mdifferentiableAt (by simp)),
      show D ∘ D.symm = id from funext D.apply_symm_apply, tangentMap_id, id]
  have he : L₂.map D.contMDiff D.injective (hi D) = L₁ := by
    have h : (fun i t => tangentMap (𝓡 3) (𝓡 3) D
        (tangentMap (𝓡 3) (𝓡 3) D.symm (L₁.band i t))) = L₁.band := funext₂ hD
    show FramedLink.mk L₁.numComponents (fun i t => tangentMap (𝓡 3) (𝓡 3) D
      (tangentMap (𝓡 3) (𝓡 3) D.symm (L₁.band i t))) _ = _
    simp only [h]
  have hiso₂ : L₂.IsIsotopic L₁ := he ▸ hiso L₂ (hi D)
  obtain ⟨R₁, ι₁, hd₁, hR₁⟩ := g.exists_reading L₁ hoff₁
  obtain ⟨R₂, ι₂, hd₂, hR₂⟩ := g₂.exists_reading L₂ fun i t => by
    obtain ⟨x, hx, hxy⟩ := hoff₂ i t
    exact ⟨x, hx, (D.symm_apply_apply _).symm.trans (congrArg D.symm hxy)⟩
  have hd₁' : Disjoint R₁.image G.toFramedLink.image := G.image_toFramedLink.symm ▸ hd₁
  have hd₂' : Disjoint R₂.image G₂.toFramedLink.image := G₂.image_toFramedLink.symm ▸ hd₂
  have h₁ := hΦ.apply_threadEach_of_band_eq g R₁ hd₁' L₁ ι₁ hR₁ fun _ => Polynomial.X
  have h₂ := hΦ₂.apply_threadEach_of_band_eq g₂ R₂ hd₂' L₂ ι₂ hR₂ fun _ => Polynomial.X
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso₁]
  conv_rhs => rw [← SkeinModule.mk_eq_mk_of_isIsotopic hiso₂]
  rw [← SkeinModule.threadEach_X, ← SkeinModule.threadEach_X]
  refine h₁.trans ((?_ : _ = _).trans h₂.symm)
  refine threadedValue_eq_of_presentations hp ha ht g ht₂ g₂'
    hcores R₁ R₂ hd₁' hd₂' (ι₂.symm.trans ι₁) (fun i t => ?_) fun _ => Polynomial.X
  obtain ⟨j, rfl⟩ := ι₂.surjective i
  show tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R₁.band (ι₁ (ι₂.symm (ι₂ j))) t) = _
  rw [ι₂.symm_apply_apply]
  refine (hR₁ j t).symm.trans ((hD j t).symm.trans ?_)
  rw [hR₂ j t]
  have hs : toSphereThree (R₂.band (ι₂ j) t).proj ∉ G₂.toLink.sphereImage := fun hm =>
    hd₂.notMem_of_mem_left (R₂.proj_band_mem_image _ _)
      (toSphereThree_injective.mem_set_image.1 hm)
  exact (tangentMap_comp_at _ (D.contMDiff.mdifferentiableAt (by simp))
    (((g₂.exterior_localDiffeomorph _ hs).mdifferentiableAt (by simp)).comp _
      (contMDiff_toSphereThree.mdifferentiableAt (by simp)))).symm

end SpatialFramedLink.IsPresentationFunctional

end Canon

end
