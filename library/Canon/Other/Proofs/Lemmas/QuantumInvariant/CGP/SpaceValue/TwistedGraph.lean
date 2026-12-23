import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Numbering

/-!
# Graphs off the wall turned by the full twist

A closed graph in space that misses the wall of the twist has an image under the twist, with the
moved picture. Every graph that the twist carries it onto is isotopic to this image.

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.exists_fullTwisted`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The image of a graph off the wall under the twist, and its uniqueness up to isotopy. -/
theorem ClosedEmbeddedRibbonGraph.exists_fullTwisted
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hw : Disjoint T.1.image twistWall) (k : ℤ) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Skein.RibbonPicture.ofGraph T'.1 =
          (Skein.RibbonPicture.ofGraph T.1).map (fullTwist k) ∧
        EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) T.1 T'.1 ∧
        ∀ T'' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
          EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) T.1 T''.1 → T'.IsIsotopic T'' := by
  have hWo : IsOpen twistWallᶜ :=
    ((isClosed_eq
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2)
      continuous_const).inter (isClosed_le
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => |x 2|)
        continuous_const)).isOpen_compl
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨twistWallᶜ, hWo⟩
  have hTU : T.1.image ⊆ U := fun p hp => Set.disjoint_left.1 hw hp
  obtain ⟨x, eL, eE, eC, hLc, hEc, hCl, hL, hE, hC⟩ := T.exists_map_val U hTU
  have hsm : ∀ (j : ℤ) (p : EuclideanSpace ℝ (Fin 3)), p ∈ twistWallᶜ →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fullTwist j) p :=
    fun j p hp => (contDiffAt_fullTwist j hp).contMDiffAt
  have hmd : ∀ p : U, MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → _) p := fun p =>
    (contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp)
  have hfd : ∀ p : U, MDifferentiableAt (𝓡 3) (𝓡 3) (fullTwist k) p.1 := fun p =>
    (hsm k p.1 p.2).mdifferentiableAt (by simp)
  have hdinj : ∀ (j : ℤ) (p : EuclideanSpace ℝ (Fin 3)), p ∈ twistWallᶜ →
      Injective (mfderiv (𝓡 3) (𝓡 3) (fullTwist j) p) := fun j p hp => by
    rw [mfderiv_eq_fderiv]
    exact fderiv_fullTwist_injective j hp
  set g : U → EuclideanSpace ℝ (Fin 3) := fullTwist k ∘ Subtype.val
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g := fun p =>
    (hsm k p.1 p.2).comp p (contMDiff_subtype_val p)
  have hgi : Injective g := (fullTwist_injective k).comp Subtype.val_injective
  have hgm : ∀ p, Injective (mfderiv (𝓡 3) (𝓡 3) g p) := fun p => by
    rw [mfderiv_comp p (hfd p) (hmd p)]
    exact (hdinj k p.1 p.2).comp (injective_mfderiv_opens_val_of_isManifold U p)
  set T' := x.map hg hgi hgm
  have htm : ∀ p : TangentBundle (𝓡 3) U, tangentMap (𝓡 3) (𝓡 3) g p =
      tangentMap (𝓡 3) (𝓡 3) (fullTwist k) (tangentMap (𝓡 3) (𝓡 3) Subtype.val p) := fun p =>
    tangentMap_comp_at p (hfd _) (hmd _)
  have hcar : EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) T.1 T'.1 := by
    exact .of_tangentMap_eq eL eE eC hLc hEc hCl
      (fun i t => ((htm _).trans (congrArg _ (hL i t))).symm)
      (fun i t ht => ((htm _).trans (congrArg _ (hE i t ht))).symm)
      fun c p hp => congrArg (fullTwist k) (hC c p hp).symm
  refine ⟨T', ?_, hcar, ?_⟩
  · rw [(EmbeddedRibbonGraph.HasPieces.ofGraph_eq
      ⟨eL, eE, eC, hLc, hEc, hCl, hL, hE, hC⟩).symm]
    refine (x.1.ofGraph_map hg hgi hgm).trans ?_
    refine Eq.trans ?_ (congrArg _ (x.1.ofGraph_map contMDiff_subtype_val Subtype.val_injective
      (injective_mfderiv_opens_val_of_isManifold U)).symm)
    refine Prod.ext ?_ ?_
    · simp only [Skein.RibbonPicture.map, Skein.RibbonPicture.ribbons, image_image]
      exact image_congr fun d _ => Prod.ext (htm _) (Prod.ext (htm _) rfl)
    · simp only [Skein.RibbonPicture.map, Skein.RibbonPicture.coupons, image_image]
      rfl
  · intro T'' h''
    have hback : ∀ S : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) T.1 S →
        S.image ⊆ twistWallᶜ ∧ EmbeddedRibbonGraph.IsCarriedBy (fullTwist (-k)) S T.1 :=
      fun S hS => by
        have hSU : S.image ⊆ twistWallᶜ := by
          rw [← hS.image_eq]
          rintro _ ⟨p, hp, rfl⟩
          exact (fullTwist_mem_twistWall_iff k p).not.2 (hTU hp)
        refine ⟨hSU, hS.symm_of_leftInverse hWo hSU
          (fun p hp => (hsm (-k) p hp).contMDiffWithinAt) (fun p hp => hdinj (-k) p (hSU hp))
          fun p hp => ⟨hfd ⟨p, hTU hp⟩, Eventually.of_forall fun q => ?_⟩⟩
        simp [fullTwist_fullTwist]
    obtain ⟨h₁U, h₁⟩ := hback _ hcar
    obtain ⟨h₂U, h₂⟩ := hback _ h''
    refine EmbeddedRibbonGraph.IsCarriedBy.isIsotopic
      (EmbeddedRibbonGraph.isCarriedBy_id_of_injOn hWo (fun a _ b _ e => fullTwist_injective _ e)
        (fun p hp => ?_) h₁U h₂U h₁ h₂)
    exact isLocalDiffeomorphAt_of_bijective_mfderiv hWo
      (fun q hq => (hsm (-k) q hq).contMDiffWithinAt) hp ⟨hdinj (-k) p hp, by
        rw [mfderiv_eq_fderiv]
        exact LinearMap.surjective_of_injective
          (f := (fderiv ℝ (fullTwist (-k)) p).toLinearMap) (fderiv_fullTwist_injective (-k) hp)⟩

end Canon

end
