/-
Tests for signed bands.
-/
import Canon.Published2.DehnTwist.SignedBand
import Canon.Published2.DehnTwist.Band.Sanity
import Canon.Surface.PositiveDehnTwist

/-!
# Tests for signed bands

* `torusBand a ε`: the band around the circle `S¹ × {exp (i a)}` of the torus with the sign `ε`. Its
  twist has the mapping class of `(z, w) ↦ (z w^ε, w)`, so the two signs give different classes.
* The inverse signed band has the same core and the inverse twist, and is another signed band.
* Along a band that preserves the orientation the sign `1` gives the right-handed Dehn twist
  `Surface.IsDehnTwist` about the core, and the sign `-1` the left-handed one
  `Surface.IsPositiveDehnTwist`.
-/

namespace Published2.DehnTwist.SignedBandSanity

open scoped Manifold ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The twist turns the circle at height `t` of the band by the angle `2π f(t)`, in the direction of
the sign. -/
theorem twist_apply (b : SignedBand I S) (f : Profile) (z : Circle) (t : Icc (0 : ℝ) 1) :
    b.twist f (b.toAnnularBand (z, t)) =
      b.toAnnularBand (z * Circle.exp ((b.sign : ℤ) * (2 * Real.pi * f t)), t) := by
  rw [Circle.exp_intCast_mul]
  exact b.toAnnularBand.twist_apply f b.sign (z, t)

/-- The twist of the inverse signed band is the inverse homeomorphism. -/
theorem twist_inverse (b : SignedBand I S) (f : Profile) : b.inverse.twist f = (b.twist f)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, SignedBand.twist, SignedBand.twist]
  change b.toAnnularBand.twist f (-b.sign : ℤˣ) * b.toAnnularBand.twist f b.sign = 1
  rw [← BandSanity.twist_add, Units.val_neg, neg_add_cancel, BandSanity.twist_zero]

/-- Turning the sign over twice gives the signed band back. -/
theorem inverse_inverse (b : SignedBand I S) : b.inverse.inverse = b := by
  cases b
  simp [SignedBand.inverse]

/-- A signed band differs from its inverse. -/
theorem inverse_ne (b : SignedBand I S) : b.inverse ≠ b := by
  intro h
  have h1 : -b.sign = b.sign := congrArg SignedBand.sign h
  exact units_ne_neg_self b.sign h1.symm

/-- The inverse signed band has the same core. -/
theorem core_inverse (b : SignedBand I S) : b.inverse.core = b.core := rfl

variable (b : AnnularBand I S) (o : Manifold.Orientation I S) {P : Set S}
  (hP : Disjoint (range b) P)
  (ho : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b) (f : Profile)

include ho

/-- Along a band that preserves the orientation, the sign `1` gives the right-handed Dehn twist. -/
theorem isDehnTwist_twist_one :
    Surface.IsDehnTwist o P (range b.core)
      (QuotientGroup.mk ⟨(SignedBand.mk b 1).twist f, b.twist_mem_diffeoGroup o hP f 1⟩) :=
  BandSanity.isDehnTwist_twist b o hP ho f

/-- Along a band that preserves the orientation, the sign `-1` gives the left-handed Dehn twist. -/
theorem isPositiveDehnTwist_twist_neg_one :
    Surface.IsPositiveDehnTwist o P (range b.core)
      (QuotientGroup.mk ⟨(SignedBand.mk b (-1)).twist f, b.twist_mem_diffeoGroup o hP f (-1)⟩) := by
  have h := BandSanity.isDehnTwist_twist b o hP ho f
  rw [Surface.IsPositiveDehnTwist, ← QuotientGroup.mk_inv]
  convert h using 2
  refine Subtype.ext ?_
  change ((SignedBand.mk b (-1)).twist f)⁻¹ = (SignedBand.mk b 1).twist f
  rw [← twist_inverse, SignedBand.inverse, neg_neg]

end General

/-- The band around the circle `S¹ × {exp (i a)}` of the torus with the sign `ε`. -/
noncomputable def torusBand (a : ℝ) (ε : ℤˣ) : SignedBand ((𝓡 1).prod (𝓡 1)) (Circle × Circle) where
  toAnnularBand := BandSanity.torusBand a
  sign := ε

/-- The mapping class of the twist of the torus with the sign `ε`. -/
theorem mk_twist_torusBand (a : ℝ) (ε : ℤˣ) (f : Profile) :
    (QuotientGroup.mk ⟨(torusBand a ε).twist f, (BandSanity.torusBand a).twist_mem_diffeoGroup
        Surface.torusOrientation (disjoint_empty _) f ε⟩ :
      Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) =
      Torus.modHom Surface.torusOrientation (Surface.TorusShear.shearMatrix ε) :=
  BandSanity.mk_twist_torusBand a f ε

/-- On the torus the two signs give different homeomorphisms, even up to isotopy. -/
theorem mk_twist_torusBand_ne (a : ℝ) (f : Profile) :
    (QuotientGroup.mk ⟨(torusBand a 1).twist f, (BandSanity.torusBand a).twist_mem_diffeoGroup
        Surface.torusOrientation (disjoint_empty _) f 1⟩ :
      Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) ≠
      QuotientGroup.mk ⟨(torusBand a (-1)).twist f, (BandSanity.torusBand a).twist_mem_diffeoGroup
        Surface.torusOrientation (disjoint_empty _) f (-1)⟩ := by
  intro h
  have h1 := (mk_twist_torusBand a 1 f).symm.trans (h.trans (mk_twist_torusBand a (-1) f))
  have h2 := Torus.modHom_injective Surface.torusOrientation h1
  have h3 : (1 : ℤ) = -1 := congrFun (congrFun (congrArg Subtype.val h2) 0) 1
  norm_num at h3

end Published2.DehnTwist.SignedBandSanity
