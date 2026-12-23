/-
Tests of the twisted interval bundle of a free involution.
-/
import Canon.Bordism.PositivePoint
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Published2.FreeInvolution.IntervalBundle

/-!
# Tests of `Canon.Published2.FreeInvolution.IntervalBundle`

The two ends of the cylinder are identified through the involution, so that the boundary is one copy
of `X`.  The bundle projects to the quotient of `X`, and its fibres are intervals.  The bundle of
the exchange of two points is an interval, and that of the deck involution of the orientation double
cover of a closed manifold `S` is the twisted `I`-bundle over `S` of the library.
-/

namespace Published2.FreeInvolutionIntervalBundleSanity

open scoped Manifold ContDiff
open Set Unoriented.BordismB FreeInvolution

variable {m : ℕ} {X : ClosedManifold m} (ν : FreeInvolution X)

/-- The end `{0} × X` is identified with the end `{1} × X` through the involution. -/
theorem mk_zero (x : X.carrier) :
    IntervalBundle.mk ν (⟨0, by simp⟩, x) = IntervalBundle.mk ν (⟨1, by simp⟩, ν.toFun x) :=
  (IntervalBundle.mk_eq_mk_iff ν).2 (Or.inr (Prod.ext (Subtype.ext (by simp)) rfl))

/-- The boundary is a copy of `X`: the image of `{1} × X`, on which the quotient map is
injective. -/
theorem boundary_eq :
    (𝓡∂ (m + 1)).boundary ν.IntervalBundle =
        range (fun x => IntervalBundle.mk ν (⟨1, by simp⟩, x)) ∧
      Function.Injective fun x => IntervalBundle.mk ν (⟨1, by simp⟩, x) := by
  constructor
  · refine ((IntervalBundle.isLocalDiffeomorph_mk ν).image_boundary (by simp)
      Quot.mk_surjective).symm.trans ?_
    rw [BordismB.boundary_cylinder_halfSpace]
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩
      · have h : BordismB.cylinderInCollar X.carrier p = (⟨0, by simp⟩, p.2) :=
          Prod.ext (Subtype.ext ((BordismB.cylinderInCollar_fst_eq_zero_iff p).2 hp)) rfl
        exact ⟨ν.toFun p.2, (mk_zero ν p.2).symm.trans (congrArg _ h.symm)⟩
      · have h : BordismB.cylinderOutCollar X.carrier p = (⟨1, by simp⟩, p.2) :=
          Prod.ext (Subtype.ext ((BordismB.cylinderOutCollar_fst_eq_one_iff p).2 hp)) rfl
        exact ⟨p.2, congrArg _ h.symm⟩
    · rintro ⟨x, rfl⟩
      have h : BordismB.cylinderOutCollar X.carrier (Manifold.halfLineMk 0, x) =
          (⟨1, by simp⟩, x) := Prod.ext (Subtype.ext ((BordismB.cylinderOutCollar_fst_eq_one_iff _).2
          (by simp [Manifold.halfLineMk, Manifold.halfLineCoord]))) rfl
      exact ⟨_, Or.inr ⟨(Manifold.halfLineMk 0, x), by simp [Manifold.halfLineMk], rfl⟩,
        congrArg _ h⟩
  · intro x y h
    rcases (IntervalBundle.mk_eq_mk_iff ν).1 h with h | h
    · exact (congrArg Prod.snd h).symm
    · have := congrArg (fun p => (p.1 : ℝ)) h
      simp at this

/-- The bundle projects to the quotient of `X` by the involution, and the fibre over the class of
`x` is an interval, the injective image of `[0, 1] × {x}`. -/
theorem exists_projection :
    ∃ π : ν.IntervalBundle → Quot fun x y : X.carrier => y = ν.toFun x, Continuous π ∧
      (∀ t x, π (IntervalBundle.mk ν (t, x)) = Quot.mk _ x) ∧
      ∀ x, π ⁻¹' {Quot.mk _ x} = range (fun t => IntervalBundle.mk ν (t, x)) ∧
        Function.Injective fun t => IntervalBundle.mk ν (t, x) := by
  have hr (p q : Icc (0 : ℝ) 1 × X.carrier) (h : q = (unitInterval.symm p.1, ν.toFun p.2)) :
      Quot.mk (fun x y => y = ν.toFun x) p.2 = Quot.mk (fun x y => y = ν.toFun x) q.2 :=
    Quot.sound (congrArg Prod.snd h)
  refine ⟨Quot.lift _ hr, continuous_quot_lift _ (continuous_quot_mk.comp continuous_snd),
    fun _ _ => rfl, fun x => ⟨?_, ?_⟩⟩
  · ext y
    constructor
    · obtain ⟨⟨t, z⟩, rfl⟩ := Quot.mk_surjective y
      intro h
      rcases (InvolutionQuotient.mk_eq_mk_iff ν.involutive).1
        (show Quot.mk _ z = Quot.mk _ x from h) with rfl | rfl
      · exact ⟨t, rfl⟩
      · exact ⟨unitInterval.symm t, ((IntervalBundle.mk_eq_mk_iff ν (p := (t, z))).2
          (Or.inr rfl)).symm⟩
    · rintro ⟨t, rfl⟩
      rfl
  · intro s t h
    rcases (IntervalBundle.mk_eq_mk_iff ν).1 h with h | h
    · exact (congrArg Prod.fst h).symm
    · exact (ν.ne_self x (congrArg Prod.snd h).symm).elim

/-- For the exchange of two copies of a closed manifold `Y` the bundle is the product
`[0, 1] × Y`. -/
theorem exists_homeomorph_prod (Y : ClosedManifold m) (ν : FreeInvolution (Y.sum Y))
    (hν : ∀ y : Y.carrier, ν.toFun (Sum.inl y) = Sum.inr y) :
    ∃ e : Icc (0 : ℝ) 1 × Y.carrier ≃ₜ ν.IntervalBundle,
      ∀ t y, e (t, y) = IntervalBundle.mk ν (t, Sum.inl y) := by
  let f (p : Icc (0 : ℝ) 1 × Y.carrier) : ν.IntervalBundle := IntervalBundle.mk ν (p.1, Sum.inl p.2)
  have hf : Continuous f :=
    continuous_quot_mk.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨s, x⟩ ⟨t, y⟩ h
      rcases (IntervalBundle.mk_eq_mk_iff ν).1 h with h | h
      · exact Prod.ext (congrArg Prod.fst h).symm (Sum.inl_injective (congrArg Prod.snd h)).symm
      · exact (Sum.inl_ne_inr ((congrArg Prod.snd h).trans (hν x))).elim
    · intro z
      obtain ⟨⟨t, y | y⟩, rfl⟩ := Quot.mk_surjective z
      · exact ⟨(t, y), rfl⟩
      · refine ⟨(unitInterval.symm t, y), (IntervalBundle.mk_eq_mk_iff ν).2 (Or.inr ?_)⟩
        exact Prod.ext (unitInterval.symm_symm t).symm (hν y).symm
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf, fun _ _ => rfl⟩

open Manifold Manifold.TwistedIBundle in
/-- For the deck involution of the orientation double cover of a closed manifold `S` it is the
twisted `I`-bundle over `S`. -/
theorem exists_homeomorph_twistedIBundle (S : ClosedManifold m) :
    ∃ (X : ClosedManifold m) (ν : FreeInvolution X) (c : X.carrier ≃ₜ Cover (𝓡 m) S.carrier)
      (e : ν.IntervalBundle ≃ₜ TwistedIBundle (𝓡 m) S.carrier),
      (∀ x, c (ν.toFun x) = Cover.deck (c x)) ∧
        ∀ t x, e (IntervalBundle.mk ν (t, x)) = TwistedIBundle.mk (c x, t) := by
  have : CompactSpace (Cover (𝓡 m) S.carrier) := ⟨Cover.isCompact_preimage_proj isCompact_univ⟩
  let X : ClosedManifold m := { carrier := Cover (𝓡 m) S.carrier }
  let ν : FreeInvolution X := ⟨Cover.deck, Cover.contMDiff_deck, Cover.deck_deck, Cover.deck_ne⟩
  have hs (a b : Cover (𝓡 m) S.carrier × unitInterval)
      (h : b = (Cover.deck a.1, unitInterval.symm a.2)) :
      IntervalBundle.mk ν (a.2, a.1) = IntervalBundle.mk ν (b.2, b.1) :=
    (IntervalBundle.mk_eq_mk_iff ν).2 (Or.inr (by rw [h]))
  have ht (p q : Icc (0 : ℝ) 1 × X.carrier) (h : q = (unitInterval.symm p.1, ν.toFun p.2)) :
      (TwistedIBundle.mk (p.2, p.1) : TwistedIBundle (𝓡 m) S.carrier) =
        TwistedIBundle.mk (q.2, q.1) := by
    rw [h]
    exact Quot.sound rfl
  refine ⟨X, ν, Homeomorph.refl _, ⟨⟨Quot.lift _ ht, Quot.lift _ hs, ?_, ?_⟩, ?_, ?_⟩,
    fun _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨p⟩
    rfl
  · rintro ⟨a⟩
    rfl
  · exact continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap)
  · exact continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap)

end Published2.FreeInvolutionIntervalBundleSanity
