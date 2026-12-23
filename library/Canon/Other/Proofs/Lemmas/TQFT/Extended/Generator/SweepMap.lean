import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Sweep

/-!
# Sweeps from maps of cylinders

Signed maps glue along a band on which they are the identity, and a signed map between cylinders
which is a product gives one between the bases. So a diffeomorphism from a cylinder which is the
identity below and a product above gives a sweep.

## Main results

* `TwoCell.isSweep_of_hasBoundary`: maps from cylinders which are products far up give sweeps.
-/

open Set Filter Topology CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

universe u

section Slice

variable {ε : Type*} [InvolutiveNeg ε] {d : ℕ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A signed map between submanifolds which are cylinders above a height and on which it is a
product there gives a signed map between the bases. -/
theorem SignedSubmanifold.IsSignedMap.of_cylinder {A : SignedSubmanifold ε d V}
    {B : SignedSubmanifold ε d W} {A' : SignedSubmanifold ε (d + 1) (ℝ × V)}
    {B' : SignedSubmanifold ε (d + 1) (ℝ × W)} {F : ℝ × V → ℝ × W} {f : V → W} {b : ℝ}
    (hF : IsSignedMap F A' B') (hA : AgreeOn (Ioi b ×ˢ univ) A' A.cylinder)
    (hB : AgreeOn (Ioi b ×ˢ univ) B' B.cylinder)
    (he : ∀ q ∈ A'.carrier, b < q.1 → F q = (q.1, f q.2)) : IsSignedMap f A B := by
  have hs : b < b + 1 := lt_add_one b
  have hi : ∀ p ∈ A.carrier, ((b + 1, p) : ℝ × V) ∈ A'.carrier := fun p hp ↦
    (hA (b + 1, p) ⟨hs, trivial⟩).1.2 ⟨trivial, hp⟩
  have hmaps : MapsTo f A.carrier B.carrier := fun p hp ↦ by
    have h := hF.1 (hi p hp)
    rw [he _ (hi p hp) hs] at h
    exact ((hB (b + 1, f p) ⟨hs, trivial⟩).1.1 h).2
  have hcd : ContDiffOn ℝ ∞ f A.carrier :=
    ((hF.2.1.comp ((contDiff_const (c := b + 1)).prodMk contDiff_id).contDiffOn hi).snd).congr
      fun p hp ↦ by simp [he _ (hi p hp) hs]
  refine ⟨hmaps, hcd, fun p v a hv ↦ ?_⟩
  have hp := (A.isTangentFrame hv).1
  set q : ℝ × V := (b + 1, p)
  have hq := ((hA q ⟨hs, trivial⟩).2 _ _).2 (A.hasSign_cylinderFrame hv (b + 1))
  have h1 := hF.2.2 _ _ _ hq
  set L := fderivWithin ℝ f A.carrier p
  have hL : HasFDerivWithinAt f L A.carrier p :=
    ((hcd p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hprod : HasFDerivWithinAt F
      ((ContinuousLinearMap.fst ℝ ℝ V).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ V)))
      A'.carrier q := by
    have h2 : HasFDerivWithinAt (fun r ↦ (r.1, f r.2))
        ((ContinuousLinearMap.fst ℝ ℝ V).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ V)))
        (A'.carrier ∩ Ioi b ×ˢ univ) q :=
      hasFDerivAt_fst.hasFDerivWithinAt.prodMk
        (hL.comp q hasFDerivAt_snd.hasFDerivWithinAt fun r hr ↦ ((hA r hr.2).1.1 hr.1).2)
    refine (hasFDerivWithinAt_inter ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show q ∈ Ioi b ×ˢ univ from ⟨hs, trivial⟩))).1 (h2.congr (fun r hr ↦ ?_) ?_)
    · exact he r hr.1 hr.2.1
    · exact he q (hi p hp) hs
  have himg : fderivWithin ℝ F A'.carrier q ∘ cylinderFrame v = cylinderFrame (L ∘ v) :=
    funext fun i ↦ by
      rw [Function.comp_apply,
        HasFDerivWithinAt.fderivWithin_apply hprod ((A'.isTangentFrame hq).2.2 i)]
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [cylinderFrame]
  rw [himg, he q (hi p hp) hs] at h1
  have h3 := ((hB (b + 1, f p) ⟨hs, trivial⟩).2 _ _).1 h1
  have hw := B.cylinder.isTangentFrame h3
  have hframe : IsTangentFrame B.carrier (f p) (L ∘ v) := by
    refine ⟨hmaps hp, ?_, fun i ↦ ?_⟩
    · have h4 := hw.2.1.comp Fin.succ (Fin.succ_injective _)
      refine LinearIndependent.of_comp (LinearMap.inr ℝ ℝ W) ?_
      simpa [cylinderFrame, Function.comp_def] using h4
    · simpa [cylinderFrame] using snd_mem_span (hw.2.2 i.succ)
  obtain ⟨c, hc, -⟩ := B.existsUnique_hasSign hframe
  rwa [B.cylinder.hasSign_unique h3 (B.hasSign_cylinderFrame hc (b + 1))]

open scoped Classical in
/-- Two signed maps which, with their inverses, are the identity on a band glue along it. -/
theorem SignedSubmanifold.exists_glue_of_eqOn_id {P P' A A' B B' : SignedSubmanifold ε d V}
    {U O : Set V} (hU : IsOpen U) (hO : IsOpen O) (hcov : ∀ q, q ∈ U ∨ q ∈ O)
    (hA : AgreeOn U P A) (hB : AgreeOn O P B) (hA' : AgreeOn U P' A') (hB' : AgreeOn O P' B')
    {f f' g g' : V → V} (hf : IsSignedMap f A A') (hf' : IsSignedMap f' A' A)
    (hg : IsSignedMap g B B') (hg' : IsSignedMap g' B' B) (hff : LeftInvOn f' f A.carrier)
    (hff' : LeftInvOn f f' A'.carrier) (hgg : LeftInvOn g' g B.carrier)
    (hgg' : LeftInvOn g g' B'.carrier) (kf : EqOn f id (A.carrier ∩ O))
    (kf' : EqOn f' id (A'.carrier ∩ O)) (kg : EqOn g id (B.carrier ∩ U))
    (kg' : EqOn g' id (B'.carrier ∩ U)) :
    ∃ F G, IsSignedMap F P P' ∧ IsSignedMap G P' P ∧ LeftInvOn G F P.carrier ∧
      LeftInvOn F G P'.carrier ∧
      (∀ q ∈ P.carrier, (q ∈ U → F q = f q) ∧ (q ∈ O → F q = g q)) ∧
      ∀ q ∈ P'.carrier, (q ∈ U → G q = f' q) ∧ (q ∈ O → G q = g' q) := by
  have keep : ∀ {C C' : SignedSubmanifold ε d V} {h h' : V → V} {S S' : Set V},
      (∀ q, q ∈ S ∨ q ∈ S') → MapsTo h C.carrier C'.carrier → LeftInvOn h' h C.carrier →
      EqOn h' id (C'.carrier ∩ S') → ∀ q ∈ C.carrier, q ∈ S → h q ∈ S := by
    intro C C' h h' S S' hc hm hl hk q hq hqS
    by_contra hne
    have e := hk ⟨hm hq, (hc _).resolve_left hne⟩
    rw [hl hq, id] at e
    exact hne (e ▸ hqS)
  have hcov' : ∀ q, q ∈ O ∨ q ∈ U := fun q ↦ (hcov q).symm
  have mA : ∀ q ∈ P.carrier, q ∈ U → q ∈ A.carrier := fun q hq h ↦ (hA q h).1.1 hq
  have mB : ∀ q ∈ P.carrier, q ∈ O → q ∈ B.carrier := fun q hq h ↦ (hB q h).1.1 hq
  have mA' : ∀ q ∈ P'.carrier, q ∈ U → q ∈ A'.carrier := fun q hq h ↦ (hA' q h).1.1 hq
  have mB' : ∀ q ∈ P'.carrier, q ∈ O → q ∈ B'.carrier := fun q hq h ↦ (hB' q h).1.1 hq
  have hb : ∀ q ∈ P.carrier, q ∈ U → q ∈ O → f q = g q := fun q hq h₁ h₂ ↦
    (kf ⟨mA q hq h₁, h₂⟩).trans (kg ⟨mB q hq h₂, h₁⟩).symm
  have hb' : ∀ q ∈ P'.carrier, q ∈ U → q ∈ O → f' q = g' q := fun q hq h₁ h₂ ↦
    (kf' ⟨mA' q hq h₁, h₂⟩).trans (kg' ⟨mB' q hq h₂, h₁⟩).symm
  set F := fun q ↦ if q ∈ U then f q else g q
  set G := fun q ↦ if q ∈ U then f' q else g' q
  have hF : ∀ q ∈ P.carrier, (q ∈ U → F q = f q) ∧ (q ∈ O → F q = g q) := fun q hq ↦
    ⟨fun h ↦ if_pos h, fun h ↦ by
      by_cases h' : q ∈ U
      · exact (if_pos h').trans (hb q hq h' h)
      · exact if_neg h'⟩
  have hG : ∀ q ∈ P'.carrier, (q ∈ U → G q = f' q) ∧ (q ∈ O → G q = g' q) := fun q hq ↦
    ⟨fun h ↦ if_pos h, fun h ↦ by
      by_cases h' : q ∈ U
      · exact (if_pos h').trans (hb' q hq h' h)
      · exact if_neg h'⟩
  have hFs : IsSignedMap F P P' := IsSignedMap.piecewise hU hO (fun q _ ↦ hcov q) hA hB hA' hB'
    hf hg (fun q hq ↦ keep hcov hf.1 hff kf' q (mA q hq.1 hq.2) hq.2)
    (fun q hq ↦ keep hcov' hg.1 hgg kg' q (mB q hq.1 hq.2) hq.2) fun q hq ↦ hb q hq.1 hq.2.1 hq.2.2
  have hGs : IsSignedMap G P' P := IsSignedMap.piecewise hU hO (fun q _ ↦ hcov q) hA' hB' hA hB
    hf' hg' (fun q hq ↦ keep hcov hf'.1 hff' kf q (mA' q hq.1 hq.2) hq.2)
    (fun q hq ↦ keep hcov' hg'.1 hgg' kg q (mB' q hq.1 hq.2) hq.2)
    fun q hq ↦ hb' q hq.1 hq.2.1 hq.2.2
  refine ⟨F, G, hFs, hGs, fun q hq ↦ ?_, fun q hq ↦ ?_, hF, hG⟩
  · rcases hcov q with h | h
    · have hk := keep hcov hf.1 hff kf' q (mA q hq h) h
      rw [(hF q hq).1 h, (hG _ ((hF q hq).1 h ▸ hFs.1 hq)).1 hk]
      exact hff (mA q hq h)
    · have hk := keep hcov' hg.1 hgg kg' q (mB q hq h) h
      rw [(hF q hq).2 h, (hG _ ((hF q hq).2 h ▸ hFs.1 hq)).2 hk]
      exact hgg (mB q hq h)
  · rcases hcov q with h | h
    · have hk := keep hcov hf'.1 hff' kf q (mA' q hq h) h
      rw [(hG q hq).1 h, (hF _ ((hG q hq).1 h ▸ hGs.1 hq)).1 hk]
      exact hff' (mA' q hq h)
    · have hk := keep hcov' hg'.1 hgg' kg q (mB' q hq h) h
      rw [(hG q hq).2 h, (hF _ ((hG q hq).2 h ▸ hGs.1 hq)).2 hk]
      exact hgg' (mB' q hq h)

end Slice

variable {ε : Type u} [InvolutiveNeg ε] {X Y Z : BordismPoints ε}

namespace TwoCell

/-- A diffeomorphism from a cylinder, the identity below and a product above, gives a sweep if
the map above keeps positions far out. -/
theorem isSweep_of_hasBoundary {K K' : X ⟶ Y} {U : TwoBordism K K'}
    {F G : SurfaceAmbient → SurfaceAmbient} {a b : ℝ × BordismAmbient → ℝ × BordismAmbient}
    (hF : IsSignedMap F (TwoBordism.id K).toSubmanifold U.toSubmanifold)
    (hG : IsSignedMap G U.toSubmanifold (TwoBordism.id K).toSubmanifold)
    (hGF : LeftInvOn G F (TwoBordism.id K).toSubmanifold.carrier)
    (hFG : LeftInvOn F G U.toSubmanifold.carrier)
    (bF : TwoBordism.HasBoundary F (TwoBordism.id K).toSubmanifold.carrier id a)
    (bG : TwoBordism.HasBoundary G U.toSubmanifold.carrier id b)
    (hfix : ∃ R, ∀ p ∈ (MooreBordism.toSubmanifold K).carrier, R < |p.1| → (a p).2 = p.2) :
    IsSweep (K := K) (K' := K') (TwoCell.mk U) := by
  obtain ⟨R₁, h₁⟩ := bF.top
  obtain ⟨R₂, h₂⟩ := bG.top
  obtain ⟨r, hr⟩ := U.exists_top
  set s := max (max R₁ R₂) r + 1
  have hs : R₁ < s ∧ R₂ < s ∧ r < s := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [s] <;>
      linarith [le_max_left (max R₁ R₂) r, le_max_right (max R₁ R₂) r, le_max_left R₁ R₂,
        le_max_right R₁ R₂]
  set c := max (max R₁ R₂) r
  have hc : R₁ ≤ c ∧ R₂ ≤ c ∧ r ≤ c :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  have hU : AgreeOn (Ioi c ×ˢ univ) U.toSubmanifold (MooreBordism.toSubmanifold K').cylinder :=
    hr.mono fun q hq ↦ ⟨hc.2.2.trans_lt hq.1, trivial⟩
  have ha : IsSignedMap a (MooreBordism.toSubmanifold K) (MooreBordism.toSubmanifold K') :=
    hF.of_cylinder (.refl _ _) hU fun q hq h ↦ h₁ ⟨hq, hc.1.trans_lt h⟩
  have hb : IsSignedMap b (MooreBordism.toSubmanifold K') (MooreBordism.toSubmanifold K) :=
    hG.of_cylinder hU (.refl _ _) fun q hq h ↦ h₂ ⟨hq, hc.2.1.trans_lt h⟩
  have hK' : ∀ p ∈ (MooreBordism.toSubmanifold K').carrier,
      ((s, p) : SurfaceAmbient) ∈ U.toSubmanifold.carrier := fun p hp ↦
    (hr (s, p) ⟨hs.2.2, trivial⟩).1.2 ⟨trivial, hp⟩
  have heF : ∀ p ∈ (MooreBordism.toSubmanifold K).carrier, F (s, p) = (s, a p) := fun p hp ↦
    h₁ ⟨⟨trivial, hp⟩, hs.1⟩
  have heG : ∀ p ∈ (MooreBordism.toSubmanifold K').carrier, G (s, p) = (s, b p) := fun p hp ↦
    h₂ ⟨hK' p hp, hs.2.1⟩
  have hadd : ∀ (p : ℝ × BordismAmbient) (x : ℝ),
      ((s, p) : SurfaceAmbient) + x • (0, (1, 0)) = (s, p + x • (1, 0)) := fun p x ↦ by
    simp
  have hshift : ∀ {A B : MooreBordism X Y} {C : Set SurfaceAmbient}
      {H : SurfaceAmbient → SurfaceAmbient} {h : ℝ × BordismAmbient → ℝ × BordismAmbient},
      (∀ p ∈ A.toSubmanifold.carrier, (s, p) ∈ C) →
      (∀ p ∈ A.toSubmanifold.carrier, H (s, p) = (s, h p)) →
      IsShiftAtEnds (fun q : SurfaceAmbient ↦ q.2.1) (0, (1, 0)) H C →
      IsShiftAtEnds Prod.fst (1, 0) h A.toSubmanifold.carrier := by
    intro A B C H h hm he hH R'
    obtain ⟨R, hR⟩ := hH R'
    refine ⟨max R A.length, fun p hp ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩⟩
    · have h' : R < p.1 := (le_max_left _ _).trans_lt ht
      obtain ⟨e₁, e₂⟩ := (hR _ (hm p hp)).1 h'
      rw [he p hp] at e₁ e₂
      refine ⟨e₁, fun x hx ↦ ?_⟩
      have hl := (le_max_right R A.length).trans ht.le
      have hpx : p + x • ((1, 0) : ℝ × BordismAmbient) ∈ A.toSubmanifold.carrier :=
        (A.mem_iff_of_length_le (show A.length ≤ _ by simp; linarith)).1.2
          ⟨trivial, by simpa using ((A.mem_iff_of_length_le hl).1.1 hp).2⟩
      have e := e₂ x hx
      rw [hadd, hadd, he _ hpx] at e
      exact (Prod.ext_iff.1 e).2
    · have h' : p.1 < -R := ht.trans_le (neg_le_neg (le_max_left _ _))
      obtain ⟨e₁, e₂⟩ := (hR _ (hm p hp)).2 h'
      rw [he p hp] at e₁ e₂
      refine ⟨e₁, fun x hx ↦ ?_⟩
      have hl : p.1 ≤ 0 := by linarith [le_max_right R A.length, A.length_nonneg]
      have hpx : p + x • ((1, 0) : ℝ × BordismAmbient) ∈ A.toSubmanifold.carrier :=
        (A.mem_iff_of_neg (show _ ≤ (0 : ℝ) by simp; linarith)).1.2
          ⟨trivial, by simpa using ((A.mem_iff_of_neg hl).1.1 hp).2⟩
      have e := e₂ x hx
      rw [hadd, hadd, he _ hpx] at e
      exact (Prod.ext_iff.1 e).2
  let φ : MooreBordism.Diffeo K K' :=
    { toFun := a
      invFun := b
      isSignedMap_toFun := ha
      isSignedMap_invFun := hb
      left_inv := fun p hp ↦ by
        have e := hGF (show ((s, p) : SurfaceAmbient) ∈ (TwoBordism.id K).toSubmanifold.carrier
          from ⟨trivial, hp⟩)
        rw [heF p hp, heG _ (ha.1 hp)] at e
        exact (Prod.ext_iff.1 e).2
      right_inv := fun p hp ↦ by
        have e := hFG (hK' p hp)
        rw [heG p hp, heF _ (hb.1 hp)] at e
        exact (Prod.ext_iff.1 e).2
      shift_toFun := hshift (A := K) (B := K') (C := (TwoBordism.id K).toSubmanifold.carrier)
        (fun p hp ↦ ⟨trivial, hp⟩) heF bF.shift
      shift_invFun := hshift (A := K') (B := K) hK' heG bG.shift }
  have hA : TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl K) φ (TwoBordism.id K) U :=
    ⟨F, G, hF, hG, hGF, hFG, bF, bG⟩
  exact isSweep_of_along hfix hA

end TwoCell

end Canon
