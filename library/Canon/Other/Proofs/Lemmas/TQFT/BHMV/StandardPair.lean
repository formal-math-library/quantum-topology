import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Push
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Union
import Canon.Other.Proofs.TQFT.BHMV.StateSpace
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The standard pair of a surface

A surface that bounds standard handlebodies through a collar bounds, at height one half, a compact
domain of space inside them. Moved so that a point away from the collar is the origin, this domain
and its complement in the sphere are a standard pair: the complement is a bordism from the empty
surface to the surface, the handlebodies one back to the empty surface, and their composite is
the three-sphere.

## Main definitions

* `Canon.StandardPair.domain`: the handlebodies below height one half, moved;
* `Canon.StandardPair.complement`, `Canon.StandardPair.handlebodies`: the two bordisms.

## Main results

* `Canon.StandardPair.exists_notMem_range`: there is a point away from the collar;
* `Canon.StandardPair.exists_collar`: every non-empty surface has what a standard pair needs;
* `Canon.StandardPair.exists_diffeomorph_sphere`: the composite is the three-sphere.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.StandardPair

/-- The heights read on the line, decreasing and equal to one half at the origin. -/
def height (s : ℝ) : openUnitInterval :=
  ⟨Real.sigmoid (-s), Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

theorem height_le_iff {s t : ℝ} : height s ≤ height t ↔ t ≤ s :=
  Real.sigmoid_le_iff.trans neg_le_neg_iff

theorem height_lt_iff {s t : ℝ} : height s < height t ↔ t < s :=
  Real.sigmoid_lt_iff.trans neg_lt_neg_iff

theorem height_injective : Injective height := fun _ _ h =>
  neg_injective (Real.sigmoid_injective (congrArg Subtype.val h))

theorem contMDiff_height : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ height :=
  Skein.contMDiff_iff_val.2
    ((contDiff_sigmoid.of_le le_top).comp contDiff_neg).contMDiff

/-- The heights reverse the orientation of the line. -/
theorem isOrientationReversing_height :
    IsOrientationReversing ManifoldOrientation.real Skein.heightOrientation height := fun s => by
  refine PreservesOrientationAt.of_comp_left (g := (Subtype.val : openUnitInterval → ℝ))
    (o'' := -ManifoldOrientation.real)
    (preservesOrientationAt_neg_neg_iff.2
      (ManifoldOrientation.real.isOrientationPreserving_restrict _ _))
    (preservesOrientationAt_line_of_deriv_neg (g := fun s : ℝ => Real.sigmoid (-s)) ?_)
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (contMDiff_height.mdifferentiableAt (by simp))
  rw [deriv_comp_neg, Real.deriv_sigmoid]
  exact neg_neg_of_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)))

variable {genera : List ℕ}

section Collar

variable {S : ClosedOrientedManifold 2}
  {c : S.carrier × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.orientation)
    (standardHandlebodyOrientation genera) c)

include hc in
/-- A collar of a non-empty surface misses some point of the handlebodies. -/
theorem exists_notMem_range [Nonempty S.carrier] :
    ∃ p : standardHandlebodyUnion genera, p ∉ range c := by
  by_contra! h
  set t := height 0
  have he : c ⁻¹' (c '' (univ ×ˢ Ioi t))ᶜ = univ ×ˢ Iic t := by
    ext q
    simp [hc.injective.mem_set_image]
  have hcpt : IsCompact (univ ×ˢ Iic t : Set (S.carrier × openUnitInterval)) := by
    rw [← he, hc.isOpenEmbedding.isEmbedding.isCompact_iff, image_preimage_eq _ h]
    exact hc.isCompact_compl t
  have h2 : IsCompact (Subtype.val '' (Iic t) : Set ℝ) := by
    have := (hcpt.image continuous_snd).image continuous_subtype_val
    rwa [snd_image_prod univ_nonempty] at this
  have h3 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) t) := by
    rw [closure_Ioc t.2.1.ne]
    exact left_mem_Icc.2 t.2.1.le
  have hsub : Ioc (0 : ℝ) t ⊆ Subtype.val '' Iic t := fun u hu =>
    ⟨⟨u, hu.1, hu.2.trans_lt t.2.2⟩, hu.2, rfl⟩
  obtain ⟨⟨v, hv⟩, -, hv0⟩ := closure_minimal hsub h2.isClosed h3
  exact hv.1.ne' hv0

/-- Every non-empty surface has a collar in standard handlebodies that reverses it, and a point
of them away from the collar. -/
theorem exists_collar (S : ClosedOrientedManifold 2) [Nonempty S.carrier] :
    ∃ (genera : List ℕ)
      (c : S.reverse.carrier × openUnitInterval → standardHandlebodyUnion genera)
      (p₀ : standardHandlebodyUnion genera),
      IsBoundaryCollar (Skein.thickeningOrientation S.reverse.orientation)
        (standardHandlebodyOrientation genera) c ∧ p₀ ∉ range c := by
  obtain ⟨genera, c, hc⟩ := StandardCollar.exists_isBoundaryCollar_closedSurface S.reverse
  have : Nonempty S.reverse.carrier := ‹Nonempty S.carrier›
  obtain ⟨p₀, hp₀⟩ := exists_notMem_range hc
  exact ⟨genera, c, p₀, hc, hp₀⟩

variable (p₀ : standardHandlebodyUnion genera)

/-- The collar read on the whole line in space, moved so that `p₀` is the origin. -/
def spaceCollar (c : S.carrier × openUnitInterval → standardHandlebodyUnion genera)
    (p₀ : standardHandlebodyUnion genera) (q : S.carrier × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (c (q.1, height q.2) : EuclideanSpace ℝ (Fin 3)) - p₀

include hc in
theorem contMDiff_spaceCollar :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (spaceCollar c p₀) :=
  ((contDiff_id.sub contDiff_const).contMDiff).comp (contMDiff_subtype_val.comp (hc.contMDiff.comp
    (contMDiff_fst.prodMk (contMDiff_height.comp contMDiff_snd))))

include hc in
/-- The moved collar reverses orientation. -/
theorem isOrientationReversing_spaceCollar :
    IsOrientationReversing (S.orientation.prod ManifoldOrientation.real) (standardOrientation 3)
      (spaceCollar c p₀) := fun q => by
  have hh : PreservesOrientationAt (S.orientation.prod ManifoldOrientation.real)
      (-Skein.thickeningOrientation S.orientation) (Prod.map id height) q := by
    rw [Skein.thickeningOrientation, ManifoldOrientation.neg_prod_right]
    exact (isOrientationPreserving_id S.orientation).prodMap isOrientationReversing_height
      mdifferentiable_id (contMDiff_height.mdifferentiable (by simp)) q
  have hv : PreservesOrientationAt (-Skein.thickeningOrientation S.orientation)
      (-standardOrientation 3) (Subtype.val ∘ c) (Prod.map id height q) :=
    PreservesOrientationAt.comp
      (preservesOrientationAt_neg_neg_iff.2
        (isOrientationPreserving_standardHandlebodyOrientation genera _))
      (preservesOrientationAt_neg_neg_iff.2 (hc.isOrientationPreserving _))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))
  have ht : ∀ v, PreservesOrientationAt (-standardOrientation 3) (-standardOrientation 3)
      (fun p : EuclideanSpace ℝ (Fin 3) => p - p₀) v := fun v => by
    refine preservesOrientationAt_neg_neg_iff.2 ?_
    show PreservesOrientation (differential (𝓡 3) (𝓡 3) _ v).toLinearMap _ _
    rw [differential, mfderiv_eq_fderiv, show fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
        p - p₀) v = ContinuousLinearMap.id ℝ _ from ((hasFDerivAt_id v).sub_const _).fderiv]
    exact preservesOrientation_id _
  exact (ht _).comp (hv.comp hh
      ((contMDiff_subtype_val.comp hc.contMDiff).mdifferentiableAt (n := ∞) (by simp))
      (mdifferentiableAt_id.prodMap (contMDiff_height.mdifferentiableAt (by simp))))
    ((contDiff_id.sub contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (((contMDiff_subtype_val.comp hc.contMDiff).comp
      (contMDiff_fst.prodMk (contMDiff_height.comp contMDiff_snd))).mdifferentiableAt
        (n := ∞) (by simp))

/-- The handlebodies below height one half, moved so that `p₀` is the origin. -/
def domain : Manifold.CollaredDomain 2 S.carrier where
  carrier := (fun p : standardHandlebodyUnion genera =>
    (p : EuclideanSpace ℝ (Fin 3)) - p₀) '' (c '' (univ ×ˢ Ioi (height 0)))ᶜ
  collarMap := spaceCollar c p₀
  isCompact_carrier := (hc.isCompact_compl _).image (continuous_subtype_val.sub continuous_const)
  injective_collarMap q q' h := by
    have h' := Prod.mk.inj (hc.injective (Subtype.ext (sub_left_injective h)))
    exact Prod.ext h'.1 (height_injective h'.2)
  isLocalDiffeomorph_collarMap :=
    isLocalDiffeomorph_of_bijective_mfderiv (contMDiff_spaceCollar hc p₀) fun q =>
      (isOrientationReversing_spaceCollar hc p₀ q).bijective
  mem_carrier_iff q := by
    rw [show spaceCollar c p₀ q = (fun p : standardHandlebodyUnion genera =>
      (p : EuclideanSpace ℝ (Fin 3)) - p₀) (c (q.1, height q.2)) from rfl,
      Injective.mem_set_image (f := fun p : standardHandlebodyUnion genera =>
        (p : EuclideanSpace ℝ (Fin 3)) - p₀) (sub_left_injective.comp Subtype.val_injective),
      mem_compl_iff,
      hc.injective.mem_set_image, mem_prod, mem_Ioi, height_lt_iff, not_and, not_lt]
    simp
  isOpen_diff := by
    have hinj : Injective fun p : standardHandlebodyUnion genera =>
        (p : EuclideanSpace ℝ (Fin 3)) - p₀ := sub_left_injective.comp Subtype.val_injective
    have e : spaceCollar c p₀ '' {q | q.2 = 0} = (fun p : standardHandlebodyUnion genera =>
        (p : EuclideanSpace ℝ (Fin 3)) - p₀) '' (c '' (univ ×ˢ {height 0})) := by
      rw [image_image]
      ext v
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, s⟩, hs, rfl⟩
        obtain rfl : s = 0 := hs
        exact ⟨(x, height 0), ⟨mem_univ _, rfl⟩, rfl⟩
      · rintro ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩
        obtain rfl : u = height 0 := hu
        exact ⟨(x, 0), rfl, rfl⟩
    rw [e, ← image_sdiff hinj, Set.sdiff_eq, ← compl_union, ← image_union, ← prod_union,
      union_singleton, insert_eq, union_comm, Ioi_union_left]
    exact ((Homeomorph.subRight (p₀ : EuclideanSpace ℝ (Fin 3))).isOpenMap.comp
      (standardHandlebodyUnion genera).isOpen.isOpenMap_subtype_val) _
      (hc.isClosed_image_Ici _).isOpen_compl

variable {p₀} (hp₀ : p₀ ∉ range c)

include hp₀ in
theorem zero_mem_carrier : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (domain hc p₀).carrier :=
  ⟨p₀, fun h => hp₀ (image_subset_range _ _ h), sub_self _⟩

include hp₀ in
theorem zero_notMem_range :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ range (domain hc p₀).collarMap := fun ⟨q, hq⟩ =>
  hp₀ ⟨_, Subtype.ext (sub_eq_zero.1 hq)⟩

end Collar

variable {S : ClosedOrientedManifold 2} {p₀ : standardHandlebodyUnion genera}
  {c : S.reverse.carrier × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.reverse.orientation)
    (standardHandlebodyOrientation genera) c) (hp₀ : p₀ ∉ range c)

/-- The domain with its collar read on the surface instead of the reversed surface. -/
abbrev reverseDomain : Manifold.CollaredDomain 2 S.carrier :=
  domain (S := S.reverse) hc p₀

include hc in
theorem isOrientationPreserving_collarMap :
    IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real) (standardOrientation 3)
      (reverseDomain (p₀ := p₀) hc).collarMap := fun q => by
  have h := isOrientationReversing_spaceCollar hc p₀ q
  rw [show S.reverse.orientation.prod ManifoldOrientation.real =
      -(S.orientation.prod ManifoldOrientation.real) from
        ManifoldOrientation.ext (funext fun _ => prodOrientation_neg_left _ _)] at h
  exact preservesOrientationAt_neg_neg_iff.1 h

/-- The complement of the moved handlebodies as a bordism from the empty surface. -/
def complement : Bordism (ClosedOrientedManifold.empty 2) S :=
  (reverseDomain hc).filling (isOrientationPreserving_collarMap hc) (zero_mem_carrier hc hp₀)
    (zero_notMem_range hc hp₀)

/-- The moved handlebodies as a bordism to the empty surface. -/
def handlebodies : Bordism S (ClosedOrientedManifold.empty 2) :=
  (reverseDomain (p₀ := p₀) hc).cofilling (isOrientationPreserving_collarMap hc)

/-- The standard pair glues to the three-sphere. -/
theorem exists_diffeomorph_sphere :
    ∃ Ψ : ((complement hc hp₀).comp (handlebodies (p₀ := p₀) hc)).carrier
        ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ SphereThree,
      ⇑Ψ = (reverseDomain hc).glueMap (isOrientationPreserving_collarMap hc)
        (zero_mem_carrier hc hp₀) (zero_notMem_range hc hp₀) ∧
      IsOrientationPreserving ((complement hc hp₀).comp (handlebodies (p₀ := p₀) hc)).orientation
        (ManifoldOrientation.sphere 3) Ψ :=
  Manifold.CollaredDomain.exists_diffeomorph_sphere _ _ _ _

end Canon.StandardPair
