import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CylinderBandTube
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder

/-!
# Surgery on a band in the middle of the identity cylinder

A band of a decorated surface off the points and the base points gives a framed knot in the middle
of the identity cylinder and, by surgery on it, a bordism of the surface with itself.

## Main definitions

* `Canon.DecoratedSurface.BandSurgery`

## Main results

* `Canon.DecoratedSurface.BandSurgery.exists_of_band`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface

open Link (tubeCover)

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r)

/-- A band off the points and the base points, its tube at time `1 / 2` of the identity cylinder,
and surgery inside the cylinder along that tube, with the collars carried over from times that the
tube misses. -/
structure BandSurgery where
  /-- The band. -/
  band : ℝ × ℝ → S.surface.carrier
  isAnnularBand : IsAnnularBand (𝓡 2) band
  range_band : range band ⊆ (S.points ∪ range S.basePoint)ᶜ
  /-- The tube. -/
  tube : Circle × ℂ → S.Tube
  /-- The sense of the time in the tube. -/
  sign : ℤˣ
  tube_apply : ∀ p : ℝ × ℂ,
    tube (tubeCover p) = (band (p.1, p.2.re), middleTime (((sign : ℤ) : ℝ) * p.2.im))
  /-- The surgered cylinder. -/
  manifold : Bordism S.surface S.surface
  /-- The new tube. -/
  newTube : Fin 1 → Circle × ℂ → manifold.carrier
  /-- The gluing map off the core. -/
  glue : S.Tube → manifold.carrier
  isSurgery : S.identityBordism.IsSurgeryAlong manifold (fun _ => tube) newTube glue
  /-- How far the collars of the cylinder are shrunk before they are carried over. -/
  shrink : ℝ
  shrink_pos : 0 < shrink
  shrink_le : shrink ≤ 1 / 16
  inCollar_eq : manifold.inCollar =
    glue ∘ S.identityBordism.inCollar ∘ Prod.map id (Manifold.shrinkCoord shrink)
  outCollar_eq : manifold.outCollar =
    glue ∘ S.identityBordism.outCollar ∘ Prod.map id (Manifold.shrinkCoord shrink)

namespace BandSurgery

variable {S}

/-- Every band off the points and the base points has a surgery. -/
theorem exists_of_band {e : ℝ × ℝ → S.surface.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hsub : range e ⊆ (S.points ∪ range S.basePoint)ᶜ) : ∃ B : S.BandSurgery, B.band = e := by
  obtain ⟨τ, hτ, hint, -, ε, hε⟩ := exists_cylinderBandTube he
  obtain ⟨δ₀, hδ₀, hex⟩ := S.identityBordism.exists_isSurgeryAlong hτ fun _ => hint
  obtain ⟨X, σ, ψ, h, hi, ho⟩ := hex (min δ₀ (1 / 16)) ⟨by positivity, min_le_left _ _⟩
  exact ⟨⟨e, he, hsub, τ, ε, hε, X, σ, ψ, h, _, by positivity, min_le_right _ _, hi, ho⟩, rfl⟩

variable (B : S.BandSurgery)

/-- The tube of the new core, oriented, with the meridian of the old tube as longitude. -/
def coreTube : Circle × ℂ → B.manifold.carrier := B.newTube 0 ∘ discConj

/-- The complement of the old core. -/
def exterior : Set S.Tube := (coreCircle B.tube)ᶜ

theorem exterior_eq : B.exterior = (⋃ _ : Fin 1, coreCircle B.tube)ᶜ := by
  rw [exterior, iUnion_const]

theorem isOpen_exterior : IsOpen B.exterior :=
  (isCompact_range ((B.isSurgery.gluing.link.tube 0).isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl

theorem coreCircle_coreTube : coreCircle B.coreTube = coreCircle (B.newTube 0) :=
  congrArg range (funext fun _ =>
    congrArg (B.newTube 0) (Prod.ext rfl (map_zero Complex.conjCLE)))

theorem isFramedLinkTubes_coreTube :
    IsFramedLinkTubes B.manifold.orientation fun _ : Fin 1 => B.coreTube := by
  have h : (fun i => B.newTube i ∘ discConj) = fun _ : Fin 1 => B.coreTube := funext fun i => by
    rw [Subsingleton.elim i 0]; rfl
  exact h ▸ B.isSurgery.isFramedLinkTubes_newTube

theorem image_glue : B.glue '' B.exterior = (coreCircle B.coreTube)ᶜ := by
  rw [exterior_eq, coreCircle_coreTube]
  refine B.isSurgery.gluing.image_compl.trans ?_
  exact congrArg compl ((iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans
    (iUnion_const _))

theorem glue_notMem_core {p : S.Tube} (hp : p ∈ B.exterior) :
    B.glue p ∉ coreCircle B.coreTube :=
  B.image_glue.le (mem_image_of_mem _ hp)

/-- The inverse of the gluing map off the cores. -/
def unglue : B.manifold.carrier → S.Tube := B.isSurgery.symm.choose

theorem isSurgeryAlong_unglue : B.manifold.IsSurgeryAlong S.identityBordism
    (fun i => B.newTube i ∘ discConj) (fun _ => B.tube ∘ coreReversal) B.unglue :=
  B.isSurgery.symm.choose_spec.1

theorem unglue_glue {p : S.Tube} (hp : p ∈ B.exterior) :
    B.unglue (B.glue p) = p :=
  B.isSurgery.symm.choose_spec.2 p (B.exterior_eq ▸ hp)

theorem injOn_glue : InjOn B.glue B.exterior := B.exterior_eq ▸ B.isSurgery.gluing.injOn

theorem isLocalDiffeomorphAt_glue {p : S.Tube} (hp : p ∈ B.exterior) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ B.glue p :=
  B.isSurgery.isLocalDiffeomorphAt (B.exterior_eq ▸ hp)

theorem isLocalDiffeomorphAt_unglue {p : B.manifold.carrier}
    (hp : p ∈ (coreCircle B.coreTube)ᶜ) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ B.unglue p := by
  refine B.isSurgeryAlong_unglue.isLocalDiffeomorphAt fun hm => hp ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  rwa [Subsingleton.elim i 0] at hi

theorem glue_unglue {p : B.manifold.carrier} (hp : p ∈ (coreCircle B.coreTube)ᶜ) :
    B.unglue p ∈ B.exterior ∧ B.glue (B.unglue p) = p := by
  obtain ⟨q, hq, rfl⟩ := B.image_glue.ge hp
  rw [B.unglue_glue hq]
  exact ⟨hq, rfl⟩

/-- A point of the tube lies over the band, strictly inside the middle half of the times. -/
theorem tube_mem (q : Circle × ℂ) :
    (B.tube q).1 ∈ range B.band ∧ ((B.tube q).2 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨p, rfl⟩ := Link.surjective_tubeCover q
  rw [B.tube_apply]
  exact ⟨mem_range_self _, middleTime_mem_Ioo _⟩

/-- The core lies over the core of the band at time `1 / 2`. -/
theorem mem_coreCircle_tube {p : S.Tube} :
    p ∈ coreCircle B.tube ↔ ∃ t : ℝ, p = (B.band (t, 0), middleTime 0) := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨q, hq⟩ := Link.surjective_tubeCover (z, (0 : ℂ))
    have h2 : q.2 = 0 := congrArg Prod.snd hq
    refine ⟨q.1, ?_⟩
    show B.tube (z, 0) = _
    rw [← hq, B.tube_apply, h2]
    simp
  · rintro ⟨t, rfl⟩
    refine ⟨Circle.exp (2 * Real.pi * t), ?_⟩
    show B.tube (tubeCover (t, 0)) = _
    rw [B.tube_apply]
    simp

theorem mem_exterior_of_notMem_band {p : S.Tube} (h : p.1 ∉ range B.band) :
    p ∈ B.exterior := fun ⟨z, hz⟩ => h (hz ▸ (B.tube_mem (z, 0)).1)

theorem mk_mem_exterior_of_eq {x : S.surface.carrier} {t : Icc (0 : ℝ) 1}
    (h : (t : ℝ) = 0 ∨ (t : ℝ) = 1) : (x, t) ∈ B.exterior := fun ⟨z, hz⟩ => by
  have h' := (B.tube_mem (z, 0)).2
  rw [show B.tube (z, 0) = (x, t) from hz] at h'
  rcases h with h | h <;> rw [h] at h' <;> norm_num at h'

/-- The gluing map keeps the incoming surface. -/
theorem glue_inFace (x : S.surface.carrier) : B.glue (x, 0) = B.manifold.inFace x := by
  rw [← S.identityBordism_inFace x]
  exact (B.isSurgery.comp_inCollar x).self_of_nhds

/-- The gluing map keeps the outgoing surface. -/
theorem glue_outFace (x : S.surface.carrier) : B.glue (x, 1) = B.manifold.outFace x := by
  rw [← S.identityBordism_outFace x]
  exact (B.isSurgery.comp_outCollar x).self_of_nhds

theorem unglue_inFace (x : S.surface.carrier) : B.unglue (B.manifold.inFace x) = (x, 0) := by
  rw [← B.glue_inFace, B.unglue_glue (B.mk_mem_exterior_of_eq (.inl rfl))]

theorem unglue_outFace (x : S.surface.carrier) : B.unglue (B.manifold.outFace x) = (x, 1) := by
  rw [← B.glue_outFace, B.unglue_glue (B.mk_mem_exterior_of_eq (.inr rfl))]

end BandSurgery

end Canon.DecoratedSurface

end
