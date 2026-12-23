/-
Tests of changes of the analytic choices over the integers.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage.Sanity
import Canon.Lemmas.FloerApplications.ContactIndependence.TimeFreeSign
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.Value
import Canon.Lemmas.FloerAnalysis.Naturality.InducedReduction
import Canon.Lemmas.Links2.HatFloer.PlaneOrientation
import Canon.Lemmas.FurtherNotions.JoinedChoices.Agreement
import Canon.Lemmas.StatementNotions.SignedPerturbation.PlaneStrips
import Canon.Lemmas.StatementNotions.SignedPerturbation.PointMaps
import Canon.Lemmas.StatementNotions.SignedPerturbation.SmallChanges
import Canon.Lemmas.StatementNotions.StepMap.PointDiagram
import Canon.Models.StatementNotions.SignedPerturbation.LowDiscs
import Canon.Models.StatementNotions.SignedStepMap.SphereCircle
import Canon.StatementNotions.SignedPerturbation
import Canon.StatementNotions.SignedPerturbation.Witnesses.StripSum
import Canon.Models.StatementNotions.SignedPerturbation.ReducedCount
import Canon.Lemmas.FloerAnalysis.BasepointMove
import Canon.Models.StatementNotions.SignedPerturbation.Reversal

/-!
# Tests for `IsTransportAlong`, `IsSignedStripCount` and `IsSignedPerturbation`

* Between the real axis and the unit circle the discs that are not constant have Maslov index one.
  For the conjugate complex structure they have index minus one.
* The basepoint matters for the strips of the hat flavour alone, and a deformation by small changes
  for some flavour is one for the hat flavour.
* Choices that regular ones join are joined by small changes for every flavour, and the constant
  choices at every vertex are a deformation by small changes.  Small changes run backwards and join
  records of one embedded diagram.
* Along a constant path the transports of a system of orientations are those with the same signs.
  Along a continuous path of its own tamed structures a system is its own transport.  Along every
  path two transports of one system orient the operators at the end alike.
* An identification matches every tuple away from the diagonal with the tuple of the same points of
  the embedded surface, the generators among them, as the deformation itself does.
* The orientations are carried along almost complex structures.
* Signed counts of strips of a family in `U` join nearly symmetric paths in `U`.  Where the strips
  are finitely many, as they are for the hat flavour of an admissible diagram, the counts are the
  sums of the source, and for that flavour they lift the counts modulo two.
* From a generic path to itself the identity is a signed count of strips, in genus zero the only
  one.  Between two different paths on the torus of the three-sphere there is one, an isomorphism.
* The identity of the group of every vertex is a map `Φ`.  On the three-sphere its negative is none.
* On the torus of the three-sphere the complex structure moves, to one for which the identity of the
  embedded surface is not holomorphic: every system of orientations is carried along.
* Every `Φ` joins records of one embedded diagram and carries even classes and odd classes to such
  classes.  On `S² × S¹` an automorphism of `ℤ²` is no `Φ`.
-/

namespace StatementNotions.SignedPerturbationSanity

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-! ### Discs of low index -/

section Plane

open FloerAnalysis.BigonSymmetric PlaneStrips

/-- **The discs of the plane between the real axis and the unit circle** are constant or have Maslov
index one, so none of them is low. -/
theorem hasNoLowDiscs_bigon (f : Flavour) :
    HasNoLowDiscs f axisCurve circleCurve (2 * Complex.I) (torus axisCurve ∩ torus circleCurve)
      (complexStructurePath (SymmetricProductSpace ℂ 1)) := by
  rintro x hx y hy φ μ hμ hφ - u ⟨-, hW, -, hu⟩
  refine (eq_or_of_isHolomorphicDisk (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hW hu).resolve_right ?_
  rintro ⟨h1, h2⟩
  have h := maslov_eq ⟨x, hx⟩ ⟨y, hy⟩ φ μ hφ
  rw [h1, h2, height_minusGen, height_plusGen] at h
  omega

/-- Non-example: for the conjugate of the complex structure the bigon has Maslov index minus one,
and its multiplicities are not greater than those of a strip that misses the basepoint. -/
theorem not_hasNoLowDiscs_conj (f : Flavour) :
    ¬ HasNoLowDiscs f axisCurve circleCurve (2 * Complex.I) (torus axisCurve ∩ torus circleCurve)
      conjStructure := fun h => by
  obtain ⟨φ, hφ, u, hu⟩ := exists_bigon_conj
  obtain ⟨ψ, hψ, h0, -⟩ := exists_bigon
  obtain ⟨i, hi⟩ : f.levels.Nonempty := by
    rcases f.levels_eq with h | h | h | h <;> rw [h]
    exacts [singleton_nonempty 0, nonempty_Ici, nonempty_Iio, univ_nonempty]
  have hc := h _ plusGen.2 _ minusGen.2 φ (-1) (by norm_num) hφ ⟨_, minusGen.2, _, plusGen.2, ψ,
    Or.inr hψ, ⟨i, hi, i, hi, by rwa [sub_self]⟩, fun p hp m n hm hn => by
      rw [multiplicity_eq hp hm, multiplicity_eq hp hn]
      split_ifs <;> simp⟩ u hu ⟨Complex.I, by simp⟩
  exact minusGen_ne_plusGen (Subtype.ext ((hu.2.1.2.1 _ rfl).symm.trans hc))

end Plane

section Flavours

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z z' : S} {G : Set (SymmetricProductSpace S d)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The basepoint** plays no part for the flavours other than hat, which count all strips. -/
theorem hasNoLowDiscs_of_ne_hat (hf : f ≠ .hat) (hz' : z' ∉ ⋃ i, a i ∪ b i)
    (h : HasNoLowDiscs f a b z' G J) : HasNoLowDiscs f a b z G J := by
  rintro x hx y hy φ μ hμ hφ ⟨x', hx', y', hy', ψ, hψ, -, hle⟩
  simp only [mem_iUnion, mem_union, not_exists, not_or] at hz'
  obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity (fun i => (hz' i).1) (fun i => (hz' i).2) ψ
  refine h x hx y hy φ μ hμ hφ ⟨x', hx', y', hy', ψ, hψ, ?_, hle⟩
  obtain ⟨i, hi, j, hj, rfl⟩ : ∃ i ∈ f.levels, ∃ j ∈ f.levels, k = i - j := by
    rcases f.levels_eq with h | h | h | h
    · exact absurd (by cases f; cases h; rfl) hf
    · exact h ▸ ⟨max k 0, mem_Ici.2 (by omega), max (-k) 0, mem_Ici.2 (by omega), by omega⟩
    · exact h ▸ ⟨min k 0 - 1, mem_Iio.2 (by omega), min (-k) 0 - 1, mem_Iio.2 (by omega), by omega⟩
    · exact h ▸ ⟨k, trivial, 0, trivial, (sub_zero k).symm⟩
  exact ⟨i, hi, j, hj, hk⟩

/-- The strips of the hat flavour count for every flavour. -/
theorem hasNoLowDiscs_hat (h : HasNoLowDiscs f a b z G J) : HasNoLowDiscs .hat a b z G J := by
  rintro x hx y hy φ μ hμ hφ ⟨x', hx', y', hy', ψ, hψ, ⟨i, hi, j, hj, hk⟩, hle⟩
  obtain rfl : i = 0 := hi
  obtain rfl : j = 0 := hj
  obtain ⟨i, hi⟩ : f.levels.Nonempty := by
    rcases f.levels_eq with h | h | h | h <;> rw [h]
    exacts [singleton_nonempty 0, nonempty_Ici, nonempty_Iio, univ_nonempty]
  exact h x hx y hy φ μ hμ hφ ⟨x', hx', y', hy', ψ, hψ, ⟨i, hi, i, hi, by rwa [sub_self]⟩, hle⟩

end Flavours

/-- The discs of index at most zero of every vertex are constant. -/
theorem hasNoLowDiscs (n : FloerVertex X f s) :
    HasNoLowDiscs f (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint
      (Subtype.val '' n.diagram.spinGenerators s) n.path :=
  hasNoLowDiscs_of_hasRegularLowDiscs n.mem_generic.1 (by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ φ - - -
    exact n.mem_generic.2.2 x y φ) _

/-! ### Small changes -/

section Deformation

variable {E : ℝ → AnalyticDiagram X.orientation} {K : ∀ t, (E t).StructurePath}
  {h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface}

/-- **At the ends of a deformation** by small changes are the choices that such changes join. -/
theorem areJoinedBySmallChanges_iff : AreJoinedBySmallChanges f s J J' ↔
    ∃ (E : ℝ → AnalyticDiagram X.orientation) (K : ∀ t, (E t).StructurePath)
      (h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface),
      (⟨E 0, K 0⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D, J⟩ ∧
      (⟨E 1, K 1⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D', J'⟩ ∧
      IsSmallDeformation f s K h := by
  constructor
  · rintro ⟨E, K, h, F, V, hV, hdiag, h0, h1, H⟩
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h0
    exact ⟨E, K, h, h0, h1, F, V, hV, hdiag, H⟩
  · rintro ⟨E, K, h, h0, h1, F, V, hV, hdiag, H⟩
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h0
    exact ⟨E, K, h, F, V, hV, hdiag, h0, h1, H⟩

/-- **Choices that regular ones join** are joined by small changes for every flavour. -/
theorem areJoinedBySmallChanges_of_regular (H : AreJoinedByRegularChoices s D J D' J') :
    AreJoinedBySmallChanges f s J J' := by
  obtain ⟨-, E, K, h, F, h0, h1, hE, -, hh, hK⟩ := H
  obtain ⟨hV, hdiag, -⟩ : IsNearlySymmetricData SymmetricProductSpace.mk D.marked
      (torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∪
        torus.model SymmetricProductSpace.mk (range ∘ D.upper)) D.nearDiagonal D.metric :=
    D.exists_isNearlySymmetric.choose_spec.1.2.2
  refine ⟨E, K, h, F, D.nearDiagonal, hV, hdiag, h0, h1, fun t ht => ?_, hh, hK⟩
  obtain ⟨hA, hn, hr⟩ := hE t ht
  exact ⟨hA.1, (FurtherNotions.identityDiffeo hA.1).isLocalDiffeomorph, hA.2.1,
    fun x => (FurtherNotions.isLocalDiffeomorphAt_of_agree hA x.2).2, fun x hx => hA.2.2.2.1.ge hx,
    fun r hr => ⟨(E t).exists_isNearlySymmetric.choose_spec.1,
      isNearlySymmetricPathFor_const hn hr⟩, hasNoLowDiscs_of_hasRegularLowDiscs hn hr _⟩

/-- Small changes for some flavour are such changes for the hat flavour. -/
theorem isSmallDeformation_hat (H : IsSmallDeformation f s K h) : IsSmallDeformation .hat s K h :=
  let ⟨F, V, hV, hdiag, H, hh, hK⟩ := H
  ⟨F, V, hV, hdiag, fun t ht =>
    have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H t ht
    ⟨h1, h2, h3, h4, h5, h6, hasNoLowDiscs_hat h7⟩, hh, hK⟩

/-- **Without a change**: the constant choices at a vertex are a deformation by small changes. -/
theorem isSmallDeformation_const (n : FloerVertex X f s) :
    IsSmallDeformation f s (E := fun _ => n.diagram) (fun _ => n.path) fun _ => Homeomorph.refl _ :=
  StatementNotions.isSmallDeformation_const n (hasNoLowDiscs n)

/-- **All along** small changes the discs into which a strip that counts can break are constant or
have positive index. -/
theorem hasNoLowDiscs_of_isSmallDeformation (H : IsSmallDeformation f s K h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasNoLowDiscs f (range ∘ (E t).lower) (range ∘ (E t).upper) (E t).basepoint
      (Subtype.val '' (E t).spinGenerators s) (K t) :=
  let ⟨_, _, _, _, H, _⟩ := H
  (H t ht).2.2.2.2.2.2

/-- **Backwards** small changes are small changes too. -/
theorem areJoinedBySmallChanges_symm (H : AreJoinedBySmallChanges f s J J') :
    AreJoinedBySmallChanges f s J' J :=
  StatementNotions.isSmallChange_symm H

/-- Small changes join records of one embedded diagram. -/
theorem exists_isImageDiagram_of_areJoinedBySmallChanges (H : AreJoinedBySmallChanges f s J J') :
    ∃ h, IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h := by
  obtain ⟨E, K, h, F, V, -, -, -, h1, H, -⟩ := H
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 h1
  exact ⟨h 1, (H 1 ⟨zero_le_one, le_rfl⟩).1⟩

/-- Non-example: small changes never pass through the path of zero maps, which is no choice. -/
theorem not_isSmallDeformation_of_eq_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hg : 0 < (E t).genus) (h0 : K t = 0) : ¬ IsSmallDeformation f s K h := by
  rintro ⟨F, V, -, -, H, -⟩
  have hn : Nonempty (Fin ((E t).genus + 1 - 1)) := ⟨⟨0, hg⟩⟩
  have h2 := ((H t ht).2.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩).2.1.1 0 ⟨le_rfl, zero_le_one⟩
    (SymmetricProductSpace.mk fun _ => (E t).basepoint) (fun _ => (1 : ℂ))
  rw [h0] at h2
  have h3 := congrFun (show (0 : Fin ((E t).genus + 1 - 1) → ℂ) = -fun _ => (1 : ℂ) from h2) hn.some
  simp at h3

end Deformation

/-! ### Transport -/

section Transport

open FloerAnalysis.Orientation FurtherProofs.ContactClass SingularInstanton

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {𝒥 𝒥' 𝒥'' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)}
  {Tα Tβ : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation 𝒥' Tα Tβ} {o'' : CoherentOrientation 𝒥'' Tα Tβ}

/-- **Along a constant path** the transports of a system are those that orient the operators as it
does. -/
theorem isTransportAlong_const_iff (hJ : IsTamedPath Tα Tβ J) (h : J ∈ 𝒥) :
    IsTransportAlong (fun _ => J) o o' ↔
      ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : M) y) (r : StripRep d M)
        (b : StripBorder d), r.IsOver φ →
        b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
          o'.sign φ J r b = o.sign φ J r b := by
  refine ⟨fun H x y φ r b hr hb => ?_, fun H => ⟨continuousOn_const,
    fun _ _ => isFormTamed_of_isTamedPath hJ, fun x y φ r b b' σ hr hσ => ?_⟩⟩
  · simpa using H.2.2 x y φ r b b 1 hr (transportSign_const_one (isLinearMap_operator r J) hb)
  · obtain ⟨hb, hb'⟩ := hσ.isFraming σ.ne_zero
    exact (H x y φ r b' hr hb').trans (o.sign_transport φ (fun _ => J) (fun _ => r) b b' σ
      (fun _ _ => ⟨h, hr⟩) continuousOn_const (isContinuousFamily_const hr) hb hb' hσ)

/-- **Within one system** of orientations nothing changes: along a continuous path of its tamed
structures it is its own transport. -/
theorem isTransportAlong_self (hL : ∀ τ ∈ Icc (0 : ℝ) 1, L τ ∈ 𝒥 ∧ IsTamedPath Tα Tβ (L τ))
    (hc : ContinuousOn L (Icc 0 1)) : IsTransportAlong L o o := by
  refine ⟨hc, fun τ hτ => isFormTamed_of_isTamedPath (hL τ hτ).2, fun x y φ r b b' σ hr hσ => ?_⟩
  obtain ⟨hb, hb'⟩ := hσ.isFraming σ.ne_zero
  exact o.sign_transport φ L (fun _ => r) b b' σ (fun τ hτ => ⟨(hL τ hτ).1, hr⟩) hc
    (isContinuousFamily_const hr) hb hb' hσ

/-- Non-example: nothing is transported along structures of which two, at one time, are opposite at
a point: no form tames both. -/
theorem not_isTransportAlong_of_eq_neg (hd : 0 < d) {τ r r' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) {x : M} (h : L τ r x = -L τ r' x) :
    ¬ IsTransportAlong L o o' := fun H => by
  obtain ⟨β, -, hβ, -⟩ := (H.2.1 τ hτ).2 x
  have hv : (fun _ => 1 : Fin d → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hd⟩)
  have h1 := hβ r hr _ hv
  rw [h] at h1
  exact (neg_pos.1 (h1.trans_eq (map_neg (β _) (L τ r' x fun _ => 1)))).not_gt (hβ r' hr' _ hv)

/-- **Transport is unique**: two transports of one system orient the operators at the end alike. -/
theorem sign_eq_of_isTransportAlong (H : IsTransportAlong L o o') (H' : IsTransportAlong L o o'')
    (h : L 1 ∈ 𝒥') (h' : L 1 ∈ 𝒥'') {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : M) y}
    {r : StripRep d M} (hr : r.IsOver φ) {f c b : StripBorder d} {σ : ℤˣ}
    (hσ : TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d)
      (stripForms d) f c σ)
    (hb : b.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d)) :
    o'.sign φ (L 1) r b = o''.sign φ (L 1) r b := by
  have hc := (hσ.isFraming σ.ne_zero).2
  rw [o'.sign_mul_relSign φ (L 1) r c b h hr hc hb, o''.sign_mul_relSign φ (L 1) r c b h' hr hc hb,
    H.2.2 x y φ r f c σ hr hσ, H'.2.2 x y φ r f c σ hr hσ]

open HeegaardFloer.PlaneModel in
/-- Example: between the real axis and the unit circle every system is its own transport along the
constant path at the complex structure. -/
theorem isTransportAlong_plane (o : CoherentOrientation
    ({standardStructure} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))) realAxisTorus
      puncturedCircleTorus) : IsTransportAlong (fun _ => standardStructure) o o :=
  (isTransportAlong_const_iff (o := o) (o' := o)
    Published2.HatFloer.isTamedPath_standardStructure rfl).2 fun _ _ _ _ _ _ _ => rfl

end Transport

section Torus

open FurtherTheory.MovingTorus
open StabilisationExample (baseSphere)

/-- The identity of the embedded torus is not holomorphic between two of its complex structures. -/
theorem not_mdifferentiable_record {h : (record 0).Surface ≃ₜ (record 1).Surface}
    (hh : IsImageDiagram (X := baseSphere) (X' := baseSphere)
      (Diffeomorph.refl (𝓡 3) baseSphere.carrier ∞) (record 0) (record 1) h) :
    ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := by
  obtain rfl : h = (FloerTheory.TorusTwist.twistDiffeo 1).symm.toHomeomorph :=
    Homeomorph.ext fun p => (record 1).isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hh.2.2.2.1 p).trans (congrFun (agreeUpToStructure_record 1).1.2.2.2.1 p).symm)
  exact FloerTheory.TorusTwist.not_mdifferentiable_twist (neg_ne_zero.2 one_ne_zero)

/-- **The complex structure moves** by small changes, to one for which the identity of the embedded
torus is not holomorphic. -/
theorem exists_areJoinedBySmallChanges_not_holomorphic (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ (D D' : AnalyticDiagram baseSphere.orientation) (J : D.StructurePath)
      (J' : D'.StructurePath), AreJoinedBySmallChanges (X := baseSphere) f s J J' ∧
        ∀ h, IsImageDiagram (X := baseSphere) (X' := baseSphere)
          (Diffeomorph.refl (𝓡 3) baseSphere.carrier ∞) D D' h → ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h :=
  ⟨record 0, record 1, recordPath 0, recordPath 1, areJoinedBySmallChanges_iff.2
    ⟨record, recordPath, _, rfl, rfl, isSmallDeformation_record s⟩,
    fun _ => not_mdifferentiable_record⟩

end Torus

open ConjugateTorus (cliffordSphere) in
/-- Non-example: diagrams of the three-sphere that differ in the basepoint alone. -/
theorem exists_not_areJoinedBySmallChanges_basepoint :
    ∃ D D' : AnalyticDiagram cliffordSphere.orientation,
      ∀ f s J J', ¬ AreJoinedBySmallChanges (X := cliffordSphere) (D := D) (D' := D') f s J J' := by
  obtain ⟨D, D', h, -, -, -, -, hc, -, -, hne⟩ := exists_diagrams_ne_basepoint
  refine ⟨D, D', fun f s J J' H => hne ?_⟩
  obtain ⟨k, hk⟩ := exists_isImageDiagram_of_areJoinedBySmallChanges (X := cliffordSphere) H
  rw [← hk.2.2.2.2.2.2]
  exact D'.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun hc D.basepoint).trans (congrFun hk.2.2.2.1 D.basepoint).symm)

/-! ### Identifications -/

/-- **Away from the diagonal** an identification matches the tuples of the same points of the
embedded surface. -/
theorem carries_of_isIdentificationOver {h : D.Surface ≃ₜ D'.Surface}
    {Φ : D.SymProduct → D'.SymProduct} (H : IsIdentificationOver h Φ) {x : D.SymProduct}
    (hx : x ∉ D.nearDiagonal) : Carries h x (Φ x) := by
  obtain ⟨G, -, hG, -, hΦ⟩ := H
  have h1 := hΦ x
  rwa [(hG 1 ⟨zero_le_one, le_rfl⟩).2 x
    (connectedComponentIn_eq_empty hx ▸ Set.empty_disjoint _)] at h1

/-- **The identification moves with the deformation**: at tuples away from the diagonal it is the
map of tuples along which the structures of the deformation depend smoothly on the time. -/
theorem eq_of_isIdentificationOver {E : ℝ → AnalyticDiagram X.orientation}
    {K : ∀ t, (E t).StructurePath} {h : ∀ t, D.Surface ≃ₜ (E t).Surface}
    {F : ∀ t, D.SymProduct → (E t).SymProduct} {V : Set D.SymProduct}
    (H : AreSmallChanges f s K h F V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {Φ : D.SymProduct → (E t).SymProduct} (hΦ : IsIdentificationOver (h t) Φ) {x : D.SymProduct}
    (hx : x ∉ D.nearDiagonal) : Φ x = F t x :=
  (carries_of_isIdentificationOver hΦ hx).unique ((H.1 t ht).2.2.1 x)

open FurtherTheory.MovingTorus in
open StabilisationExample (baseSphere) in
/-- Example: the identity of the embedded torus carries every system of orientations along to a
complex structure for which it is not holomorphic. -/
theorem exists_isCarriedAlong_record (o : (record 0).Orientations) :
    ∃ o', IsCarriedAlong (X := baseSphere) (E := record) recordPath
      (fun t => (FloerTheory.TorusTwist.twistDiffeo t).symm.toHomeomorph) o o' := by
  apply StatementNotions.exists_isCarriedAlong_record

/-! ### Signed counts of strips -/

section Strips

variable {f : Flavour} {J J' : D.StructurePath} {o : D.Orientations}
  {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
    D.integralHomology o J' f (D.spinGenerators s)}

/-- Only nearly symmetric paths are joined. -/
theorem isNearlySymmetricPathFor_of_isSignedStripCount (h : IsSignedStripCount o J J' m) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J' :=
  let ⟨_, _, hK, _⟩ := h
  ⟨NaturalityContinuationSanity.isNearlySymmetricPathFor_left hK,
    NaturalityContinuationSanity.isNearlySymmetricPathFor_right hK⟩

/-- **The family lies in the set** `U`, so both paths do. -/
theorem mem_of_isSignedStripCount
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (h : IsSignedStripCount o J J' m U) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : J r ∈ U ∧ J' r ∈ U := by
  obtain ⟨T, K, hK, -⟩ := h
  have h := fun t => hK.2 r hr t
  exact ⟨(h (-T - 1)).2.1 (by linarith) ▸ (h (-T - 1)).1.2,
    (h (T + 1)).2.2 (by linarith) ▸ (h (T + 1)).1.2⟩

/-- A family in a set lies in every larger one. -/
theorem isSignedStripCount_mono
    {U U' : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (h : IsSignedStripCount o J J' m U) (hU : U ⊆ U') : IsSignedStripCount o J J' m U' :=
  let ⟨T, K, hK, h⟩ := h
  ⟨T, K, NaturalityContinuationSanity.isStripFamily_mono_set hK hU, h⟩

/-- **From a generic path to itself** the identity is a signed count of strips. -/
theorem isSignedStripCount_refl (hJ : J ∈ GenericPaths D) (o : D.Orientations) (f : Flavour) :
    IsSignedStripCount (s := s) (f := f) o J J LinearMap.id :=
  ConstantStrips.isSignedStripCount_id hJ o f

/-- `K` is a regular family of complex structures from `J` to `J'`: it is `J` before the time `-T`
and `J'` after `T`. -/
def IsRegularFrom (J J' : D.StructurePath) (T : ℝ)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) : Prop :=
  IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ J J' T K ∧
    IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K

/-- Discs from `x` to `y` with their classes. -/
abbrev Discs (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ×
    C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)

/-- `N` consists of the strips of index zero of the family `K` from `x` to `y` that have
multiplicity `k` at the basepoint, and `σ` gives their signs. -/
def AreSignedStrips (o : D.Orientations) (J : D.StructurePath) (T : ℝ)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) {x y : D.Generator} (k : ℤ)
    (N : Finset (Discs x y)) (σ : Discs x y → ℤˣ) : Prop :=
  (∀ p, p ∈ N ↔ p ∈ ConstantStrips.strips D K x y k) ∧ ∀ p ∈ N, HasStripSign o J K T p.1 p.2 (σ p)

/-- **The formula of the source** for every flavour, where finitely many strips of index zero lead
from one generator to another: `[x, i]` goes to the sum over the strips from `x` to `y` of the
`± [y, i - n]`, with `n` the multiplicity of the strip at the basepoint. -/
theorem isSignedStripCount_iff_sum [Fintype (D.spinGenerators s)]
    (hfin : ∀ T K, IsRegularFrom J J' T K → ∀ x y : D.spinGenerators s,
      (⋃ k, ConstantStrips.strips D K x.1 y.1 k).Finite) :
    IsSignedStripCount o J J' m ↔ ∃ T K, IsRegularFrom J J' T K ∧
      ∃ (N : ∀ x y : D.spinGenerators s, Finset (Discs x.1 y.1))
        (n : ∀ x y : D.spinGenerators s, Discs x.1 y.1 → ℤ)
        (σ : ∀ x y : D.spinGenerators s, Discs x.1 y.1 → ℤˣ),
        (∀ x y k, AreSignedStrips o J T K k {u ∈ N x y | n x y u = k} (σ x y)) ∧
        InducesOnHomology (Finsupp.linearCombination ℤ fun p : D.spinGenerators s × f.levels =>
          ∑ y, ∑ u ∈ N p.1 y, (σ p.1 y u : ℤ) •
            ConstantStrips.atLevel f.levels y (p.2 - n p.1 y u)) m := by
  have key : ∀ T K (N : ∀ x y : D.spinGenerators s, Finset (Discs x.1 y.1))
      (n : ∀ x y : D.spinGenerators s, Discs x.1 y.1 → ℤ)
      (σ : ∀ x y : D.spinGenerators s, Discs x.1 y.1 → ℤˣ), IsRegularFrom J J' T K →
      (∀ x y k, AreSignedStrips o J T K k {u ∈ N x y | n x y u = k} (σ x y)) →
      levelMap (fun x y : D.spinGenerators s => signedStripCount D.basepoint o J K T x.1 y.1)
        f.levels = Finsupp.linearCombination ℤ fun p : D.spinGenerators s × f.levels =>
          ∑ y, ∑ u ∈ N p.1 y, (σ p.1 y u : ℤ) •
            ConstantStrips.atLevel f.levels y (p.2 - n p.1 y u) := fun T K N n σ hK hN =>
    ConstantStrips.levelMap_eq_sum (fun x y k => ConstantStrips.signedStripCount_eq_sum o hK.1
      (NaturalityContinuationSanity.isNearlySymmetricPathFor_left hK.1) hK.2 (hN x y k).1
      (hN x y k).2) _
  refine isSignedStripCount_iff.trans ⟨?_, ?_⟩
  · rintro ⟨T, K, hK, hR, hm⟩
    have hJ := NaturalityContinuationSanity.isNearlySymmetricPathFor_left hK
    choose! n hn using fun (x y : D.spinGenerators s) (p : Discs x.1 y.1)
      (hp : p ∈ ⋃ k, ConstantStrips.strips D K x.1 y.1 k) => mem_iUnion.1 hp
    choose! σ hσ using fun (x y : D.spinGenerators s) (p : Discs x.1 y.1)
      (hp : p ∈ ⋃ k, ConstantStrips.strips D K x.1 y.1 k) =>
      ConstantStrips.exists_setOf_hasStripSign_of_mem o hK hJ hR (hn x y p hp)
    have hN : ∀ x y k, AreSignedStrips o J T K k
        {u ∈ (hfin T K ⟨hK, hR⟩ x y).toFinset | n x y u = k} (σ x y) := fun x y k =>
      ⟨fun p => by
        rw [Finset.mem_filter, Finite.mem_toFinset]
        refine ⟨fun h => h.2 ▸ hn x y p h.1, fun h => ?_⟩
        have hp := mem_iUnion.2 ⟨k, h⟩
        exact ⟨hp, ((ConstantStrips.multiplicity_iff.2 h.2.1) _).1 (hn x y p hp).2.1⟩,
      fun p hp => (hσ x y p ((Finite.mem_toFinset _).1 (Finset.mem_filter.1 hp).1)).ge rfl⟩
    exact ⟨T, K, ⟨hK, hR⟩, _, n, _, hN, key T K _ _ _ ⟨hK, hR⟩ hN ▸ hm⟩
  · rintro ⟨T, K, hK, N, n, σ, hN, hm⟩
    exact ⟨T, K, hK.1, hK.2, key T K N n σ hK hN ▸ hm⟩

/-- **The formula of the source** for the hat flavour: on an admissible diagram finitely many strips
count, each has a sign, and `[x]` goes to the finite sum of the `[y]` with the sums of the signs of
the strips from `x` to `y` as coefficients. -/
theorem isSignedStripCount_hat_iff [Fintype (D.spinGenerators s)] (hadm : D.IsAdmissible)
    {m : D.integralHomology o J .hat (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J' .hat (D.spinGenerators s)} :
    IsSignedStripCount o J J' m ↔ ∃ T K, IsRegularFrom J J' T K ∧
      ∃ (N : ∀ x y : D.spinGenerators s, Finset (Discs x.1 y.1))
        (σ : ∀ x y : D.spinGenerators s, Discs x.1 y.1 → ℤˣ),
        (∀ x y, AreSignedStrips o J T K 0 (N x y) (σ x y)) ∧
        InducesOnHomology (Finsupp.linearCombination ℤ fun p : D.spinGenerators s × _ =>
          ∑ y, Finsupp.single (y, p.2) (∑ u ∈ N p.1 y, (σ p.1 y u : ℤ))) m := by
  have key : ∀ T K (N : ∀ x y : D.spinGenerators s, Finset (Discs x.1 y.1))
      (σ : ∀ x y : D.spinGenerators s, Discs x.1 y.1 → ℤˣ), IsRegularFrom J J' T K →
      (∀ x y, AreSignedStrips o J T K 0 (N x y) (σ x y)) →
      levelMap (fun x y : D.spinGenerators s => signedStripCount D.basepoint o J K T x.1 y.1)
        Flavour.hat.levels =
        Finsupp.linearCombination ℤ fun p : D.spinGenerators s × _ =>
          ∑ y, Finsupp.single (y, p.2) (∑ u ∈ N p.1 y, (σ p.1 y u : ℤ)) := by
    intro T K N σ hK hN
    have : Unique Flavour.hat.levels := inferInstanceAs (Unique ({0} : Set ℤ))
    refine congrArg (Finsupp.linearCombination ℤ) (funext fun p => ?_)
    rw [← finsum_comp_equiv (Equiv.prodUnique _ _).symm, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← ConstantStrips.signedStripCount_eq_sum o hK.1
      (NaturalityContinuationSanity.isNearlySymmetricPathFor_left hK.1) hK.2 (hN p.1 y).1
      (hN p.1 y).2, show (Equiv.prodUnique _ _).symm y = (y, p.2) from
      Prod.ext rfl (Subsingleton.elim _ _), sub_self]
  refine isSignedStripCount_iff.trans ⟨?_, ?_⟩
  · rintro ⟨T, K, hK, hR, hm⟩
    have hJ := NaturalityContinuationSanity.isNearlySymmetricPathFor_left hK
    choose! σ hσ using fun (x y : D.spinGenerators s) (p : Discs x.1 y.1) =>
      ConstantStrips.exists_setOf_hasStripSign_of_mem (p := p) o hK hJ hR
    have hfin := fun x y : D.spinGenerators s => ConstantStrips.finite_strips hadm hK hR x.1 y.1
    have hN : ∀ x y, AreSignedStrips o J T K 0 (hfin x y).toFinset (σ x y) := fun x y =>
      ⟨fun p => (hfin x y).mem_toFinset, fun p hp =>
        (hσ x y p ((hfin x y).mem_toFinset.1 hp)).ge rfl⟩
    exact ⟨T, K, ⟨hK, hR⟩, _, _, hN, key T K _ _ ⟨hK, hR⟩ hN ▸ hm⟩
  · rintro ⟨T, K, hK, N, σ, hN, hm⟩
    exact ⟨T, K, hK.1, hK.2, key T K N σ hK hN ▸ hm⟩

/-- `m` lifts the map that the count of the strips of `K` induces over the field with two elements:
it carries the lifts of a class modulo two to lifts of its image. -/
def LiftsCount (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)
    (m : D.integralHomology o J .hat (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J' .hat (D.spinGenerators s)) : Prop :=
  ∀ m₂ : D.homology J .hat (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J' .hat (D.spinGenerators s),
    InducesOnHomology (continuationChainMap D .hat s K) m₂ →
      ∀ a b, IsModTwoReduction a b → IsModTwoReduction (m a) (m₂ b)

/-- **Modulo two** the signed count for a family lifts the count for the same family. -/
theorem exists_isModTwoReduction (hadm : D.IsAdmissible)
    {m : D.integralHomology o J .hat (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J' .hat (D.spinGenerators s)} (h : IsSignedStripCount o J J' m) :
    ∃ T K, IsRegularFrom J J' T K ∧ LiftsCount K m := by
  obtain ⟨T, K, hK, hR, hm⟩ := isSignedStripCount_iff.1 h
  refine ⟨T, K, ⟨hK, hR⟩, fun m₂ hm₂ a b hab => ?_⟩
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have key : ∀ x y : D.spinGenerators s,
      ((signedStripCount D.basepoint o J K T x.1 y.1 0 : ℤ) : ZMod 2) = continuationCount
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1.1 y.1.1 0 := fun x y =>
    ConstantStrips.signedStripCount_mod_two hadm o hK
      (NaturalityContinuationSanity.isNearlySymmetricPathFor_left hK) hR x.1 y.1
  exact isModTwoReduction_of_inducesOnHomology key hm hm₂ hab

end Strips

open StabilisationExample (base baseSphere) in
/-- Value: on the diagram of genus zero of the three-sphere the signed count of strips from a path
to itself is the identity, for every flavour. -/
theorem isSignedStripCount_sphere_iff (f : Flavour) (s : baseSphere.SpinClass)
    (o : base.Orientations)
    (m : base.integralHomology o (sphereVertex f s).path f (base.spinGenerators s) →ₗ[ℤ[X]]
      base.integralHomology o (sphereVertex f s).path f (base.spinGenerators s)) :
    IsSignedStripCount (X := baseSphere) o (sphereVertex f s).path (sphereVertex f s).path m ↔
      m = LinearMap.id := by
  have := subsingleton_spinGenerators (s := s) (D := base) rfl
  have key : ∀ T K, levelMap (fun x y : base.spinGenerators s =>
      signedStripCount base.basepoint o (sphereVertex f s).path K T x.1 y.1) f.levels =
        (1 : ℤ) • LinearMap.id := fun T K => ScalarMaps.levelMap_eq_smul _ _ fun x y =>
    signedStripCount_of_eq_zero rfl _ _ _ o (sphereVertex f s).mem_generic.1 K T x.1 y.1
  refine (isSignedStripCount_iff (X := baseSphere) (D := base)).trans ⟨?_, ?_⟩
  · rintro ⟨T, K, -, -, hm⟩
    rw [key] at hm
    exact (LevelMapSanity.inducesOnHomology_unique hm
      (ScalarMaps.inducesOnHomology_smul_id 1)).trans (one_smul ℤ _)
  · rintro rfl
    exact isSignedStripCount_refl (sphereVertex f s).mem_generic o f

open FloerTheory.StripExamples FloerAnalysis.NaturalityContinuationSanity in
open StabilisationExample (baseSphere) in
/-- **Between two different paths** on the torus of the three-sphere the signed count of strips is
the isomorphism that the identity of the chains induces. -/
theorem isSignedStripCount_shear_iff (f : Flavour) (s : baseSphere.SpinClass)
    (o : shearDiagram.Orientations) :
    shearPath 0 ≠ shearPath 1 ∧
      ∃ e : shearDiagram.integralHomology o (shearPath 0) f (shearDiagram.spinGenerators s) ≃ₗ[ℤ[X]]
          shearDiagram.integralHomology o (shearPath 1) f (shearDiagram.spinGenerators s),
        InducesOnHomology LinearMap.id e.toLinearMap ∧
          ∀ m, IsSignedStripCount (X := baseSphere) o (shearPath 0) (shearPath 1) m ↔
            m = e.toLinearMap := by
  obtain ⟨m, hb, hm⟩ := ConstantStrips.exists_bijective_isSignedStripCount_shear f s o
  have h := (ConstantStrips.isSignedStripCount_shear_iff f s o m).1 hm
  exact ⟨(exists_bijective_isContinuationMap_moving f s).1, .ofBijective m hb, h, fun m' =>
    (ConstantStrips.isSignedStripCount_shear_iff f s o m').trans
      ⟨fun h' => LevelMapSanity.inducesOnHomology_unique h' h, fun h' => h' ▸ h⟩⟩

/-! ### The maps -/

variable {n n' : FloerVertex X f s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}

/-- **The identity** of the group of every vertex is a map `Φ`. -/
theorem isSignedPerturbation_refl (n : FloerVertex X f s) (o : n.diagram.Orientations) :
    IsSignedPerturbation o o (.refl ℤ[X] (integralGroup n o)) :=
  StatementNotions.isSignedPerturbation_refl n (hasNoLowDiscs n) o

/-- **Composites** of maps `Φ` are maps `Φ`. -/
theorem isSignedPerturbation_trans {n'' : FloerVertex X f s} {o'' : n''.diagram.Orientations}
    {e' : integralGroup n' o' ≃ₗ[ℤ[X]] integralGroup n'' o''} (h : IsSignedPerturbation o o' e)
    (h' : IsSignedPerturbation o' o'' e') : IsSignedPerturbation o o'' (e.trans e') :=
  h.trans _ _ h'

/-- A map `Φ` joins records of one embedded diagram. -/
theorem exists_isImageDiagram (H : IsSignedPerturbation o o' e) :
    ∃ h, IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h := by
  induction H with
  | count => exact ⟨_, isImageDiagram_refl _⟩
  | unchanged small => exact ⟨_, small.isImageDiagram (right_mem_Icc.2 zero_le_one)⟩
  | trans _ _ _ _ ih ih' =>
    obtain ⟨h, hh⟩ := ih
    obtain ⟨k, hk⟩ := ih'
    exact ⟨h.trans k, DiagramImageSanity.isImageDiagram_comp hh hk⟩

/-- The choices `(D, J)` with the system of orientations `o`. -/
abbrev Choices (X : BasedThreeManifold) : Type 1 :=
  (D : AnalyticDiagram X.orientation) × D.StructurePath × D.Orientations

/-- **The orientations are carried along**: a map `Φ` leads to the system of orientations that is
`o` carried along in finitely many steps.  Each keeps the system and its diagram or deforms the
choices by small changes and carries the system along the same choices. -/
theorem reflTransGen_isCarriedAlong (H : IsSignedPerturbation o o' e) :
    Relation.ReflTransGen (fun p q : Choices X =>
        (⟨p.1, p.2.2⟩ : (D : AnalyticDiagram X.orientation) × D.Orientations) = ⟨q.1, q.2.2⟩ ∨
          ∃ (E : ℝ → AnalyticDiagram X.orientation) (K : ∀ t, (E t).StructurePath)
            (h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface) (a : (E 0).Orientations)
            (b : (E 1).Orientations), IsSmallDeformation f s K h ∧ IsCarriedAlong K h a b ∧
              p = ⟨E 0, K 0, a⟩ ∧ q = ⟨E 1, K 1, b⟩)
      ⟨n.diagram, n.path, o⟩ ⟨n'.diagram, n'.path, o'⟩ := by
  induction H with
  | count => exact .single (Or.inl rfl)
  | unchanged small ho => exact .single (Or.inr ⟨_, _, _, _, _, small, ho, rfl, rfl⟩)
  | trans _ _ _ _ ih ih' => exact ih.trans ih'

open FurtherProofs.OpenBook StepParity in
/-- Non-example: an automorphism of the group of a vertex need not be a map `Φ`.  On `S² × S¹` one
is not. -/
theorem exists_not_isSignedPerturbation : ∃ (X : BasedThreeManifold) (s : X.SpinClass)
    (n : FloerVertex X .hat s) (o : n.diagram.Orientations)
    (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o), ¬ IsSignedPerturbation o o e := by
  obtain ⟨s, o, h, e, h₁, h₂⟩ := SphereCircle.exists_equiv_not_isHomogeneousModulo
  exact ⟨_, s, SphereCircle.vertex s, o, e, fun he =>
    h₂ ((keepsParts_of_isSignedPerturbation he).isHomogeneousModulo h₁)⟩

open StabilisationExample (base baseSphere) in
/-- Non-example: on the three-sphere the negative of the identity is no map `Φ`. -/
theorem not_isSignedPerturbation_neg (s : baseSphere.SpinClass) (o : base.Orientations) :
    ¬ IsSignedPerturbation (n := sphereVertex .hat s) (n' := sphereVertex .hat s) o o (.neg _) := by
  intro h
  obtain ⟨⟨x⟩, -⟩ := FloerTheory.StabilisationValue.nonempty_spinGenerators s
  obtain ⟨v, hv⟩ := exists_isClassAt (n := sphereVertex .hat s) (o := o) rfl x
  obtain ⟨-, y, hy⟩ := exists_isClassAt_of_isSignedPerturbation h rfl hv
  exact not_isClassAt_neg (n := sphereVertex .hat s) rfl hv hy

open FurtherTheory.MovingTorus in
open ConjugateTorus (cliffordSphere) in
/-- **The complex structure moves**: on the torus of the three-sphere every system of orientations
is carried along to a complex structure for which the identity of the embedded torus is not
holomorphic. -/
theorem exists_isSignedPerturbation_not_holomorphic (f : Flavour) (s : cliffordSphere.SpinClass) :
    ∃ n n' : FloerVertex cliffordSphere f s,
      (∀ h, IsImageDiagram (Diffeomorph.refl (𝓡 3) cliffordSphere.carrier ∞) n.diagram n'.diagram
        h → ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) ∧
      ∀ o : n.diagram.Orientations, ∃ (o' : n'.diagram.Orientations)
        (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'), IsSignedPerturbation o o' e :=
  ⟨movingVertex f s 0, movingVertex f s 1, fun _ => not_mdifferentiable_record,
    exists_isSignedPerturbation_record s⟩

end StatementNotions.SignedPerturbationSanity
