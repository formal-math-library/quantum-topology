import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.TubeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubesOffCompact
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.SphereCircle
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.TubeColours

/-!
# A skein of the solid torus in a thin tube beside a skein outside

A tube squeezed into its unit discs keeps the framed core, and an open set off the tube of radius
two is disjoint from it.

## Main definitions

* `Canon.SolidTorus.intoUnitTube`: the solid torus squeezed into its unit discs.
* `Canon.TubeExterior.outer`: the complement of the closed tube of radius two.
* `Canon.TubeExterior.tubeSkein`: skeins outside beside skeins in the thin tube.

## Main results

* `Canon.TubeExterior.exists_apply_tubeSkein_eq_sum`
-/

noncomputable section

open Set Function TopologicalSpace Polynomial
open scoped Manifold ContDiff Topology

namespace Canon

namespace SolidTorus

/-- The solid torus squeezed into its unit discs. -/
def intoUnitTube (p : Circle × ℂ) : Circle × ℂ := (p.1, Canon.squeeze 1 p.2)

theorem isLocalDiffeomorph_intoUnitTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ intoUnitTube := fun p => by
  have e : Canon.squeeze 1 = BorromeanTubes.squeeze 1 :=
    funext (Canon.squeeze_eq_borromeanTubes_squeeze one_pos)
  refine SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _) ?_
  rw [e]
  exact BorromeanTubes.isLocalDiffeomorph_squeeze one_ne_zero p.2

theorem intoUnitTube_injective : Injective intoUnitTube := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :) (Canon.squeeze_injective (congrArg Prod.snd h :))

theorem range_intoUnitTube : range intoUnitTube = {p | ‖p.2‖ < 1} := by
  refine Subset.antisymm (range_subset_iff.2 fun p => Canon.norm_squeeze_lt one_pos p.2)
      fun p hp => ?_
  have ht : p.2 ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) 1).target := by
    rw [OpenPartialHomeomorph.univBall_target _ one_pos]
    exact mem_ball_zero_iff.2 hp
  exact ⟨(p.1, (OpenPartialHomeomorph.univBall (0 : ℂ) 1).symm p.2),
    Prod.ext rfl ((OpenPartialHomeomorph.univBall (0 : ℂ) 1).right_inv ht)⟩

/-- Squeezing does not move the framed core. -/
theorem tangentMap_comp_intoUnitTube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {τ : Circle × ℂ → M}
    (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (t : ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((τ ∘ intoUnitTube) ∘ Link.tubeCover)
        ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  let q : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, Canon.squeeze 1 p.2)
  have hsq : HasFDerivAt (Canon.squeeze 1) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    rw [show Canon.squeeze 1 = fun z : ℂ => (√(1 + ‖z‖ ^ 2))⁻¹ • z from funext fun z => by
      rw [Canon.squeeze_eq one_pos, one_mul]]
    have hc : DifferentiableAt ℝ (fun z : ℂ => (√(1 + ‖z‖ ^ 2))⁻¹) 0 :=
      (((differentiableAt_id.norm_sq ℝ).const_add 1).sqrt (by simp)).inv (by simp)
    simpa using hc.hasFDerivAt.fun_smul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))
  have hq : HasFDerivAt q (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (t, 0) :=
    HasFDerivAt.congr_fderiv (hasFDerivAt_fst.prodMk (hsq.comp (t, (0 : ℂ)) hasFDerivAt_snd))
      (ContinuousLinearMap.ext fun v => rfl)
  rw [show (τ ∘ intoUnitTube) ∘ Link.tubeCover = (τ ∘ Link.tubeCover) ∘ q from rfl,
    tangentMap_comp_at _ ((hτ.comp CircleSurgery.isLocalDiffeomorph_tubeCover.contMDiff
      ).mdifferentiableAt (by simp)) hq.differentiableAt.mdifferentiableAt]
  refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ ∘ Link.tubeCover))
    (Bundle.TotalSpace.ext (Prod.ext rfl (Canon.squeeze_zero 1)) (heq_of_eq ?_))
  show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) q (t, 0) ((0 : ℝ), (1 : ℂ)) = _
  rw [hq.hasMFDerivAt.mfderiv]
  rfl

end SolidTorus

namespace TubeExterior

open SolidTorus (coreLink intoUnitTube)

variable {M : ClosedOrientedManifold 3} {t : Circle × ℂ → M.carrier}
  (h : IsFramedLinkTubes M.orientation fun _ : Fin 1 => t) {a : ℂˣ}

/-- The complement of the closed tube of radius two. -/
def outer : Opens M.carrier :=
  ⟨(t '' {p | ‖p.2‖ ≤ 2})ᶜ, by
    have hK : IsCompact {p : Circle × ℂ | ‖p.2‖ ≤ 2} := by
      convert (isCompact_univ (X := Circle)).prod (isCompact_closedBall (0 : ℂ) 2) using 1
      ext p
      simp
    exact (hK.image (h.tube (0 : Fin 1)).isOpenEmbedding.continuous).isClosed.isOpen_compl⟩

include h in
theorem isOrientedTube_thin :
    IsOrientedTube M.orientation (coreCircle t) (t ∘ intoUnitTube) :=
  (h.tube (0 : Fin 1)).comp_squeeze one_pos

include h in
theorem contMDiff_thin : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (t ∘ intoUnitTube) :=
  (isOrientedTube_thin h).isLocalDiffeomorph.contMDiff

theorem disjoint_outer_thin :
    Disjoint (range (Subtype.val : outer h → M.carrier)) (range (t ∘ intoUnitTube)) := by
  rw [Subtype.range_coe, disjoint_left]
  rintro _ hx ⟨p, rfl⟩
  have hp : ‖(intoUnitTube p).2‖ < 1 := SolidTorus.range_intoUnitTube.subset (mem_range_self p)
  exact hx ⟨intoUnitTube p, hp.le.trans one_le_two, rfl⟩

/-- A skein outside the tube beside one in the thin tube. -/
def tubeSkein : SkeinModule (M.orientation.restrict (outer h)) ℂ a →ₗ[ℂ]
    SkeinModule SolidTorus.orientation ℂ a →ₗ[ℂ] SkeinModule M.orientation ℂ a :=
  SkeinModule.union₂ ℂ a contMDiff_subtype_val Subtype.val_injective
    (M.orientation.isOrientationPreserving_restrict (outer h)) (contMDiff_thin h)
    (isOrientedTube_thin h).isOpenEmbedding.injective
    (SolidTorus.isOrientationPreserving_of_isOrientedTube (isOrientedTube_thin h))
    (disjoint_outer_thin h)

/-- The core of the solid torus threaded by a polynomial. -/
def coreSkein (P : ℂ[X]) : SkeinModule SolidTorus.orientation ℂ a :=
  SkeinModule.threadEach SolidTorus.orientation a (coreLink 0) fun _ => P

/-- A threaded link outside and the threaded core are the threaded union. -/
theorem tubeSkein_threadEach (K : FramedLink (𝓡 3) (outer h))
    (P : Fin K.numComponents → ℂ[X]) (Q : ℂ[X]) (C : FramedLink (𝓡 3) M.carrier)
    (hC : C.numComponents = 1)
    (hb : ∀ u, C.band (Fin.cast hC.symm 0) u = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t ∘ Link.tubeCover)
      ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (hd : Disjoint (K.map contMDiff_subtype_val Subtype.val_injective
      (M.orientation.isOrientationPreserving_restrict (outer h)).injective_mfderiv).image C.image) :
    tubeSkein (a := a) h (SkeinModule.threadEach _ a K P) (coreSkein Q) =
      SkeinModule.threadEach M.orientation a ((K.map contMDiff_subtype_val Subtype.val_injective
        (M.orientation.isOrientationPreserving_restrict (outer h)).injective_mfderiv).union C hd)
        (Fin.append P fun _ => Q) := by
  set K' := K.map contMDiff_subtype_val Subtype.val_injective
    (M.orientation.isOrientationPreserving_restrict (outer h)).injective_mfderiv
  set C' := (coreLink 0).map (contMDiff_thin h) (isOrientedTube_thin h).isOpenEmbedding.injective
    (SolidTorus.isOrientationPreserving_of_isOrientedTube (isOrientedTube_thin h)).injective_mfderiv
  have hd' : Disjoint K'.image C'.image := (disjoint_outer_thin h).mono
    ((FramedLink.image_map ..).subset.trans (image_subset_range _ _))
    ((FramedLink.image_map ..).subset.trans (image_subset_range _ _))
  rw [tubeSkein, coreSkein, ← SkeinModule.threadEach_union_map (hd := hd')]
  let e : Fin (K'.union C' hd').numComponents ≃ Fin (K'.union C hd).numComponents :=
    finCongr (congrArg (K'.numComponents + ·) hC.symm)
  have hl : ∀ i, e (Fin.castAdd C'.numComponents i) = Fin.castAdd C.numComponents i :=
    fun i => Fin.ext rfl
  let z : Fin C'.numComponents := ⟨0, Nat.one_pos⟩
  have hr : e (Fin.natAdd K'.numComponents z) =
      Fin.natAdd K'.numComponents (Fin.cast hC.symm 0) := Fin.ext rfl
  refine (SkeinModule.threadEach_of_band_eq (K := K'.union C' hd') (K' := K'.union C hd) e
    (fun _ => false) (fun i u => ?_) _).symm.trans (congrArg _ (funext fun i => ?_))
  · induction i using Fin.addCases with
    | left i =>
      show Fin.append K'.band C.band (e (Fin.castAdd C'.numComponents i)) u =
        Fin.append K'.band C'.band (Fin.castAdd C'.numComponents i) u
      exact (congrArg (fun j => Fin.append K'.band C.band j u) (hl i)).trans
        ((congrFun (Fin.append_left _ _ i) u).trans (congrFun (Fin.append_left _ _ i) u).symm)
    | right i =>
      obtain rfl : i = z := Subsingleton.elim (α := Fin 1) i _
      refine (congrArg (fun j => Fin.append K'.band C.band j u) hr).trans
        ((congrFun (Fin.append_right _ _ _) u).trans
          ((hb u).trans (Eq.trans ?_ (congrFun (Fin.append_right K'.band C'.band z) u).symm)))
      exact (SolidTorus.tangentMap_comp_intoUnitTube
        (h.tube (0 : Fin 1)).isLocalDiffeomorph.contMDiff u).symm.trans
        ((tangentMap_comp_at ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ (g := t ∘ intoUnitTube)
          (f := Link.tubeCover) ((contMDiff_thin h).mdifferentiableAt (by simp))
          (CircleSurgery.isLocalDiffeomorph_tubeCover.contMDiff.mdifferentiableAt (by simp))).trans
          (congrArg (tangentMap _ _ (t ∘ intoUnitTube))
            (SolidTorus.coreLink_band u (0 : Fin 1)).symm))
  · induction i using Fin.addCases with
    | left i =>
      exact ((congrArg (Fin.append P fun _ => Q) ((e.symm_apply_eq).2 (hl i).symm)).trans
        (Fin.append_left _ _ i)).trans (Fin.append_left _ _ i).symm
    | right i =>
      obtain rfl : i = Fin.cast hC.symm 0 := (finCongr hC).injective (Subsingleton.elim _ _)
      exact ((congrArg (Fin.append P fun _ => Q) ((e.symm_apply_eq).2 hr.symm)).trans
        (Fin.append_right _ _ z)).trans (Fin.append_right P (fun _ => Q) _).symm

/-- A functional of pair values reads any colour in the thin tube as a combination, the same in
all manifolds, of the colours up to `r - 2`. -/
theorem exists_apply_tubeSkein_eq_sum {p r : ℕ} (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hr : orderOf (a ^ 4) = r) (hr1 : 1 ≤ r) (P : ℂ[X]) :
    ∃ b : ℕ → ℂ, ∀ (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
      (s : Circle × ℂ → N.carrier) (hs : IsFramedLinkTubes N.orientation fun _ : Fin 1 => s)
      (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ),
      (∀ (K : FramedLink (𝓡 3) N.carrier) v,
        N.IsPairValue p a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K)) →
      ∀ z, Φ (tubeSkein hs z (coreSkein P)) =
        ∑ n ∈ Finset.range (r - 1), b n *
          Φ (tubeSkein hs z (coreSkein (Chebyshev.S ℂ (n : ℤ)))) := by
  obtain ⟨b, hb⟩ := ClosedOrientedManifold.exists_colour_expansion hp ha hr hr1 P
  refine ⟨b, fun N _ s hs Φ hΦ z => ?_⟩
  refine LinearMap.congr_fun (f := Φ.comp ((tubeSkein hs).flip (coreSkein P)))
    (g := ∑ n ∈ Finset.range (r - 1),
      b n • Φ.comp ((tubeSkein hs).flip (coreSkein (Chebyshev.S ℂ (n : ℤ)))))
    (SkeinModule.hom_ext fun K => ?_) z |>.trans (by simp)
  let K' := K.map contMDiff_subtype_val Subtype.val_injective
    (N.orientation.isOrientationPreserving_restrict (outer hs)).injective_mfderiv
  let C' := (coreLink 0).map (contMDiff_thin hs) (isOrientedTube_thin hs).isOpenEmbedding.injective
    (SolidTorus.isOrientationPreserving_of_isOrientedTube
      (isOrientedTube_thin hs)).injective_mfderiv
  have hd : Disjoint K'.image C'.image := (disjoint_outer_thin hs).mono
    ((FramedLink.image_map ..).subset.trans (image_subset_range _ _))
    ((FramedLink.image_map ..).subset.trans (image_subset_range _ _))
  let c : Fin (K'.union C' hd).numComponents :=
    Fin.natAdd K'.numComponents (⟨0, Nat.one_pos⟩ : Fin 1)
  have key : ∀ Q : ℂ[X], tubeSkein hs (SkeinModule.mk _ ℂ a K) (coreSkein Q) =
      SkeinModule.threadEach N.orientation a (K'.union C' hd) (update (fun _ => X) c Q) := by
    intro Q
    rw [← SkeinModule.threadEach_X, tubeSkein, coreSkein,
      ← SkeinModule.threadEach_union_map (hd := hd)]
    refine congrArg _ (funext fun i => ?_)
    induction i using Fin.addCases with
    | left i =>
      refine (Fin.append_left _ _ i).trans (Eq.symm ?_)
      refine Function.update_of_ne ?_ _ _
      exact fun e => Nat.ne_of_lt i.2 (congrArg Fin.val e)
    | right i =>
      refine (Fin.append_right _ _ i).trans ?_
      obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) i _
      exact (Function.update_self (β := fun _ => ℂ[X]) c Q _).symm
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, key, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  exact hb N Φ hΦ _ c

end TubeExterior

end Canon

end
