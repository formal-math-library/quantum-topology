import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.SweepStretch
import Canon.Other.Proofs.Lemmas.TQFT.Extended.WhiskerAlong

/-!
# Sweeps beside sweeps

Horizontal composites of sweeps are sweeps: after a lengthening of the first bordism they are
glued along a seam near which both are the identity. In particular sweeps are closed under
whiskering.

## Main results

* `TwoCell.isSweep_hcomp`: a horizontal composite of sweeps is a sweep.
-/

open Set Filter Topology CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X Y Z : BordismPoints ε}

namespace TwoCell

/-- The maps of the sweep of a diffeomorphism which is the identity far out are the identity
below and far out in time and the diffeomorphism and its inverse above. -/
theorem exists_sweep_maps {K K' : MooreBordism X Y} {φ : K.Diffeo K'} {S : TwoBordism K K'}
    (hφ : ∃ R, ∀ p ∈ K.toSubmanifold.carrier, R < |p.1| → φ.toFun p = p)
    (hS : TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl K) φ (TwoBordism.id K) S) :
    ∃ R f g, IsSignedMap f K.toSubmanifold.cylinder S.toSubmanifold ∧
      IsSignedMap g S.toSubmanifold K.toSubmanifold.cylinder ∧
      LeftInvOn g f K.toSubmanifold.cylinder.carrier ∧ LeftInvOn f g S.toSubmanifold.carrier ∧
      0 ≤ R ∧ K.length ≤ R ∧ K'.length ≤ R ∧
      AgreeOn (univ ×ˢ (Ioi R ×ˢ univ)) S.toSubmanifold Y.sheet ∧
      (∀ q ∈ K.toSubmanifold.cylinder.carrier,
        (q.1 < -R ∨ R < |q.2.1| → f q = q) ∧ (R < q.1 → f q = (q.1, φ.toFun q.2))) ∧
      ∀ q ∈ S.toSubmanifold.carrier,
        (q.1 < -R ∨ R < |q.2.1| → g q = q) ∧ (R < q.1 → g q = (q.1, φ.invFun q.2)) := by
  obtain ⟨R₀, hR₀⟩ := hφ
  obtain ⟨R, f, g, hf, hg, hgf, hfg, e₁, e₂⟩ := hS.exists_exact (R₁ := R₀) (fun _ _ _ ↦ rfl)
    fun p hp h ↦ by rw [hR₀ p hp h]
  obtain ⟨RS, hS0, hK, hK', hmem⟩ := S.exists_mem_ends
  obtain ⟨Rr, hr⟩ := S.exists_right
  set R' := max (max R RS) Rr
  have hR : R ≤ R' ∧ RS ≤ R' ∧ Rr ≤ R' :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  refine ⟨R', f, g, hf, hg, hgf, hfg, hS0.trans hR.2.1, hK.trans hR.2.1, hK'.trans hR.2.1,
    hr.mono fun q hq ↦ ⟨trivial, hR.2.2.trans_lt hq.2.1, trivial⟩,
    fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact e₁ ⟨hq, h.imp (fun h ↦ show q.1 < -R by linarith)
      fun h ↦ show R < |q.2.1| by linarith⟩
  · exact e₂ ⟨hq, Or.inl (show R < q.1 by linarith)⟩
  · have hm : q.2 ∈ K.toSubmanifold.carrier := (hmem q hq).1 (h.imp
      (fun h ↦ show q.1 < -RS by linarith) fun h ↦ show RS < |q.2.1| by linarith)
    have e : f q = q := e₁ ⟨⟨trivial, hm⟩, h.imp (fun h ↦ show q.1 < -R by linarith)
      fun h ↦ show R < |q.2.1| by linarith⟩
    calc g q = g (f q) := by rw [e]
      _ = q := hgf ⟨trivial, hm⟩
  · have hm : q.2 ∈ K'.toSubmanifold.carrier :=
      (hmem q hq).2 (Or.inl (show RS < q.1 by linarith))
    have hp : ((q.1, φ.invFun q.2) : SurfaceAmbient) ∈ K.toSubmanifold.cylinder.carrier :=
      ⟨trivial, φ.isSignedMap_invFun.1 hm⟩
    have e : f (q.1, φ.invFun q.2) = q :=
      (e₂ ⟨hp, Or.inl (show R < q.1 by linarith)⟩).trans (Prod.ext rfl (φ.right_inv hm))
    calc g q = g (f (q.1, φ.invFun q.2)) := by rw [e]
      _ = _ := hgf hp

open scoped Classical in
/-- A horizontal composite of sweeps is a sweep. -/
theorem isSweep_hcomp {K K' : MooreBordism X Y} {L L' : MooreBordism Y Z} (η : K ⟶ K')
    (θ : L ⟶ L') [h : IsSweep η] [h' : IsSweep θ] :
    IsSweep (X := X) (Y := Z) (K := K.comp L) (K' := K'.comp L') (TwoCell.hcomp η θ) := by
  obtain ⟨φ, S, hφ, rfl, hS⟩ := h.exists_along
  obtain ⟨ψ, T, hψ, rfl, hT⟩ := h'.exists_along
  obtain ⟨R, f, f', hf, hf', hff, hff', hR0, hKR, hKR', hSY, ef, ef'⟩ := exists_sweep_maps hφ hS
  obtain ⟨R', g, g', hg, hg', hgg, hgg', hR0', -, -, -, eg, eg'⟩ := exists_sweep_maps hψ hT
  set c := R + 2
  set D := c + 2 + R'
  have hD : K.length ≤ D ∧ K'.length ≤ D := ⟨by simp only [D, c]; linarith,
    by simp only [D, c]; linarith⟩
  set K₁ := K.withLength D hD.1
  set K₁' := K'.withLength D hD.2
  set S₁ : TwoBordism K₁ K₁' := S.reshape rfl rfl
  -- lengthen the first bordisms
  have e₁ : TwoCell.mk S = ofShapeEq (M := K) (N := K₁) rfl ≫ TwoCell.mk S₁ ≫
      ofShapeEq (M := K₁') (N := K') rfl := by
    have h1 : TwoCell.mk S₁ ≫ ofShapeEq (M := K₁') (N := K') rfl =
        TwoCell.mk (S.reshape (M' := K₁) (N' := K') rfl rfl) := by
      refine TwoCell.vcomp_mk ?_
      exact TwoBordism.isVertComp_id_right S
    rw [h1]
    exact (TwoCell.vcomp_mk (TwoBordism.isVertComp_reshape_left (M' := K)
      (S.reshape (M' := K₁) (N' := K') rfl rfl) rfl)).symm
  have e₂ : @Eq (K.comp L ⟶ K'.comp L') (TwoCell.hcomp (TwoCell.mk S) (TwoCell.mk T))
      ((TwoCell.hcomp (ofShapeEq (M := K) (N := K₁) rfl) (𝟙 L) : K.comp L ⟶ K₁.comp L) ≫
        ((TwoCell.hcomp (TwoCell.mk S₁) (TwoCell.mk T) : K₁.comp L ⟶ K₁'.comp L') ≫
          (TwoCell.hcomp (ofShapeEq (M := K₁') (N := K') rfl) (𝟙 L') :
            K₁'.comp L' ⟶ K'.comp L'))) := by
    conv_lhs => rw [e₁, show (TwoCell.mk T : L ⟶ L') = 𝟙 L ≫ (TwoCell.mk T : L ⟶ L') ≫ 𝟙 L' by simp]
    exact (TwoCell.hcomp_comp _ _ _ _).trans
      (congrArg (TwoCell.vcomp _) (TwoCell.hcomp_comp _ _ _ _))
  rw [e₂]
  have hfst := isSweep_stretch (K := K) (K' := K₁) rfl hD.1 L
  have hlast : IsSweep (X := X) (Y := Z) (K := K₁'.comp L') (K' := K'.comp L')
      (TwoCell.hcomp (ofShapeEq (M := K₁') (N := K') rfl) (𝟙 L')) := by
    have := isSweep_stretch (K := K') (K' := K₁') rfl hD.2 L'
    exact @isSweep_inv ε _ X Z (K'.comp L') (K₁'.comp L')
      (@whiskerRightIso (BordismPoints ε) _ X Y Z K' K₁' (shapeIso rfl) L') this
  suffices hmid : IsSweep (X := X) (Y := Z) (K := K₁.comp L) (K' := K₁'.comp L')
      (TwoCell.hcomp (TwoCell.mk S₁) (TwoCell.mk T)) from
    @isSweep_comp _ _ _ _ _ _ _ _ _ hfst (@isSweep_comp _ _ _ _ _ _ _ _ _ hmid hlast)
  -- glue the maps along a seam beyond which both are the identity
  obtain ⟨δ, hδ, hl, hr⟩ := K₁.comp_agreeOn_left L
  obtain ⟨δK, hδK, -, hKY⟩ := K.exists_collar
  obtain ⟨δL, hδL, hL⟩ := (TwoBordism.id L).exists_leftOfCurve_shear
  obtain ⟨δT, hδT, hTs⟩ := T.exists_leftOfCurve_shear
  set w := min (min δ 1) (min δL δT)
  have hw : 0 < w ∧ w ≤ δ ∧ w ≤ 1 ∧ w ≤ δL ∧ w ≤ δT :=
    ⟨lt_min (lt_min hδ one_pos) (lt_min hδL hδT), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hcD : c + 2 ≤ D ∧ R < c - 1 := ⟨by simp only [D]; linarith, by simp only [c]; linarith⟩
  have hD0 : 0 ≤ D := K.length_nonneg.trans hD.1
  have hℓ : TwoBordism.IsProfile K₁ K₁' fun _ ↦ D :=
    ⟨contDiff_const, fun _ ↦ hD0, 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  set U₁ := {q : SurfaceAmbient | q.2.1 < c + 1}
  set O := {q : SurfaceAmbient | c - 1 < q.2.1}
  have hA : AgreeOn O K.toSubmanifold.cylinder Y.sheet :=
    (hKY.cylinder (isOpen_Ioi.prod isOpen_univ)).mono fun q (hq : c - 1 < q.2.1) ↦
      ⟨trivial, show K.length - δK < q.2.1 by linarith, trivial⟩
  have hA' : AgreeOn O S.toSubmanifold Y.sheet :=
    hSY.mono fun q (hq : c - 1 < q.2.1) ↦ ⟨trivial, show R < q.2.1 by linarith, trivial⟩
  have hB := (hL _ (contDiff_const (c := D))).mono (U' := leftOfCurve fun _ ↦ D + w)
    fun q (hq : q.2.1 < D + w) ↦ show q.2.1 < D + δL by linarith
  have hB' := (hTs _ (contDiff_const (c := D))).mono (U' := leftOfCurve fun _ ↦ D + w)
    fun q (hq : q.2.1 < D + w) ↦ show q.2.1 < D + δT by linarith
  have hsub : (rightOfCurve fun _ ↦ D - w) ⊆ O := fun q (hq : D - w < q.2.1) ↦
    show c - 1 < q.2.1 by linarith
  obtain ⟨W, hW₁, hW₂⟩ := TwoBordism.exists_glue_profile S₁ T hℓ hw.1 (hA'.mono hsub) hB'
  rw [TwoCell.hcomp_mk (U := W) ⟨_, hℓ, w, hw.1, hA'.mono hsub, hB', hW₁, hW₂⟩]
  set P := TwoBordism.id (K₁.comp L)
  have hP₁ : AgreeOn (leftOfCurve fun _ ↦ D + w) P.toSubmanifold K.toSubmanifold.cylinder :=
    (hl.cylinder (isOpen_Iio.prod isOpen_univ)).mono fun q (hq : q.2.1 < D + w) ↦
      ⟨trivial, show q.2.1 < D + δ by linarith, trivial⟩
  have hP₂ : AgreeOn (rightOfCurve fun _ ↦ D - w) P.toSubmanifold
      (L.toSubmanifold.cylinder.shear (fun _ ↦ D) contDiff_const) := by
    rw [shear_cylinder_const]
    exact (hr.cylinder (isOpen_Ioi.prod isOpen_univ)).mono fun q (hq : D - w < q.2.1) ↦
      ⟨trivial, show D - δ < q.2.1 by linarith, trivial⟩
  have hwide : ∀ {P A B : SignedSubmanifold ε 2 SurfaceAmbient},
      AgreeOn (leftOfCurve fun _ ↦ D + w) P A → AgreeOn (rightOfCurve fun _ ↦ D - w) P B →
      AgreeOn O A Y.sheet → AgreeOn (leftOfCurve fun _ ↦ D + w) B Y.sheet → AgreeOn O P B := by
    intro P A B hPA hPB hAY hBY q hq
    rcases lt_or_ge (D - w) q.2.1 with hqD | hqD
    · exact hPB q hqD
    · exact (((hPA.mono inter_subset_left).trans (hAY.mono inter_subset_right)).trans
        (hBY.mono inter_subset_left).symm) q ⟨show q.2.1 < D + w by linarith, hq⟩
  have hU₁ : U₁ ⊆ leftOfCurve fun _ ↦ D + w := fun q (hq : q.2.1 < c + 1) ↦
    show q.2.1 < D + w by linarith
  have habs : ∀ x : ℝ, c - 1 < x → R < |x| := fun x hx ↦
    (show R < x by linarith).trans_le (le_abs_self x)
  have habs' : ∀ x : ℝ, x < c + 1 → R' < |x - D| := fun x hx ↦
    (show R' < -(x - D) by simp only [D]; linarith).trans_le (neg_le_abs _)
  have hsc : ∀ {A : SignedSubmanifold ε 2 SurfaceAmbient} {g : SurfaceAmbient → SurfaceAmbient},
      (∀ q ∈ A.carrier, R' < |q.2.1| → g q = q) →
      ∀ q ∈ (A.shear (fun _ ↦ D) contDiff_const).carrier,
      R' < |q.2.1 - D| → shearConj (fun _ ↦ D) g q = q := by
    intro A g hg q hq hq'
    simp [shearConj, hg _ ((A.mem_shear contDiff_const q).1 hq) hq']
  obtain ⟨F, G, hF, hG, hGF, hFG, eF, eG⟩ := SignedSubmanifold.exists_glue_of_eqOn_id
    (U := U₁) (O := O) (isOpen_lt continuous_snd.fst continuous_const)
    (isOpen_lt continuous_const continuous_snd.fst)
    (fun q ↦ (lt_or_ge q.2.1 (c + 1)).imp (fun h ↦ h) fun h ↦ show c - 1 < q.2.1 by linarith)
    (hP₁.mono hU₁) (hwide hP₁ hP₂ hA hB) (hW₁.mono hU₁) (hwide hW₁ hW₂ hA' hB') hf hf'
    (isSignedMap_shearConj hg contDiff_const) (isSignedMap_shearConj hg' contDiff_const) hff hff'
    (leftInvOn_shearConj hgg contDiff_const) (leftInvOn_shearConj hgg' contDiff_const)
    (fun q hq ↦ (ef q hq.1).1 (Or.inr (habs _ hq.2)))
    (fun q hq ↦ (ef' q hq.1).1 (Or.inr (habs _ hq.2)))
    (fun q hq ↦ hsc (fun r hr h ↦ (eg r hr).1 (Or.inr h)) q hq.1 (habs' _ hq.2))
    (fun q hq ↦ hsc (fun r hr h ↦ (eg' r hr).1 (Or.inr h)) q hq.1 (habs' _ hq.2))
  set B := max (max R R') (D + R')
  have hBR : R ≤ B ∧ R' ≤ B ∧ D + R' ≤ B :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  let a : ℝ × BordismAmbient → ℝ × BordismAmbient := fun p ↦
    if p.1 < c + 1 then φ.toFun p else ψ.toFun (p - (D, 0)) + (D, 0)
  let b : ℝ × BordismAmbient → ℝ × BordismAmbient := fun p ↦
    if p.1 < c + 1 then φ.invFun p else ψ.invFun (p - (D, 0)) + (D, 0)
  have hbd : ∀ {M M' : MooreBordism X Z} {V : TwoBordism M M'} {A A' : Set SurfaceAmbient}
      {H k k' : SurfaceAmbient → SurfaceAmbient} {φ₁ ψ₁ : ℝ × BordismAmbient → ℝ × BordismAmbient},
      (∀ q ∈ V.toSubmanifold.carrier, (q ∈ U₁ → H q = k q ∧ q ∈ A) ∧
        (q ∈ O → H q = shearConj (fun _ ↦ D) k' q ∧ (q.1, (q.2.1 - D, q.2.2)) ∈ A')) →
      (∀ q ∈ A, (q.1 < -R ∨ R < |q.2.1| → k q = q) ∧ (R < q.1 → k q = (q.1, φ₁ q.2))) →
      (∀ q ∈ A', (q.1 < -R' ∨ R' < |q.2.1| → k' q = q) ∧ (R' < q.1 → k' q = (q.1, ψ₁ q.2))) →
      TwoBordism.HasBoundary H V.toSubmanifold.carrier id
        (fun p ↦ if p.1 < c + 1 then φ₁ p else ψ₁ (p - (D, 0)) + (D, 0)) ∧
      ∀ q ∈ V.toSubmanifold.carrier, B < |q.2.1| → H q = q := by
    intro M M' V A A' H k k' φ₁ ψ₁ hH hk hk'
    have hin : ∀ q : SurfaceAmbient, q ∉ U₁ → q ∈ O := fun q hq ↦
      show c - 1 < q.2.1 by linarith [not_lt.1 (show ¬q.2.1 < c + 1 from hq)]
    have hid : ∀ q ∈ V.toSubmanifold.carrier, (q.1 < -B ∨ B < |q.2.1|) → H q = q := by
      intro q hq hqB
      by_cases hU : q ∈ U₁
      · obtain ⟨e, hm⟩ := (hH q hq).1 hU
        exact e.trans ((hk q hm).1 (hqB.imp (fun h ↦ by linarith) fun h ↦ by linarith))
      · obtain ⟨e, hm⟩ := (hH q hq).2 (hin q hU)
        rw [e]
        simp only [shearConj]
        rw [(hk' _ hm).1 (hqB.imp (fun h ↦ show q.1 < -R' by linarith) fun h ↦ ?_)]
        · simp
        · have := abs_sub_abs_le_abs_sub q.2.1 D
          rw [abs_of_nonneg hD0] at this
          show R' < |q.2.1 - D|
          linarith
    refine ⟨⟨⟨-B, fun q hq ↦ hid q hq.1 (Or.inl hq.2)⟩, ⟨B, fun q hq ↦ ?_⟩,
      ⟨B, fun q hq h ↦ by rw [hid q hq (Or.inr h)]⟩, fun R₁ ↦ ?_⟩, fun q hq h ↦ hid q hq (Or.inr h)⟩
    · have hs : B < q.1 := hq.2
      by_cases hU : q ∈ U₁
      · obtain ⟨e, hm⟩ := (hH q hq.1).1 hU
        rw [e, (hk q hm).2 (by linarith)]
        simp [Prod.map, show q.2.1 < c + 1 from hU]
      · obtain ⟨e, hm⟩ := (hH q hq.1).2 (hin q hU)
        rw [e]
        simp only [shearConj]
        rw [(hk' _ hm).2 (show R' < q.1 by linarith)]
        have hp : q.2 - (D, 0) = (q.2.1 - D, q.2.2) := by simp [Prod.ext_iff]
        simp [Prod.map, show ¬q.2.1 < c + 1 from hU, hp, Prod.ext_iff]
    · obtain ⟨R₀, h₀⟩ := V.exists_add_mem
      refine ⟨max B (max R₀ R₁), fun q hq ↦ ?_⟩
      have hle := And.intro (le_max_left B (max R₀ R₁))
        (And.intro ((le_max_left R₀ R₁).trans (le_max_right B _))
          ((le_max_right R₀ R₁).trans (le_max_right B _)))
      refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
      · rw [hid q hq (Or.inr (lt_abs.2 (Or.inl (by linarith))))]
        refine ⟨show R₁ < q.2.1 by linarith, fun x hx ↦ ?_⟩
        exact hid _ ((h₀ q hq x).1 (by linarith) hx)
          (Or.inr (lt_abs.2 (Or.inl (by simp; linarith))))
      · rw [hid q hq (Or.inr (lt_abs.2 (Or.inr (by linarith))))]
        refine ⟨show q.2.1 < -R₁ by linarith, fun x hx ↦ ?_⟩
        exact hid _ ((h₀ q hq x).2 (by linarith) hx)
          (Or.inr (lt_abs.2 (Or.inr (by simp; linarith))))
  have hmem : ∀ (A : SignedSubmanifold ε 2 SurfaceAmbient) (q : SurfaceAmbient),
      q ∈ (A.shear (fun _ ↦ D) contDiff_const).carrier → (q.1, (q.2.1 - D, q.2.2)) ∈ A.carrier :=
    fun A q hq ↦ (A.mem_shear contDiff_const q).1 hq
  obtain ⟨bF, hFfar⟩ := hbd (V := P) (H := F) (fun q hq ↦
    ⟨fun hU ↦ ⟨(eF q hq).1 hU, (hP₁ q (hU₁ hU)).1.1 hq⟩,
      fun hO ↦ ⟨(eF q hq).2 hO, hmem _ q ((hwide hP₁ hP₂ hA hB q hO).1.1 hq)⟩⟩) ef eg
  obtain ⟨bG, -⟩ := hbd (V := W) (H := G) (fun q hq ↦
    ⟨fun hU ↦ ⟨(eG q hq).1 hU, (hW₁ q (hU₁ hU)).1.1 hq⟩,
      fun hO ↦ ⟨(eG q hq).2 hO, hmem _ q ((hwide hW₁ hW₂ hA' hB' q hO).1.1 hq)⟩⟩) ef' eg'
  obtain ⟨Rt, htop⟩ := bF.top
  refine isSweep_of_hasBoundary hF hG hGF hFG bF bG ⟨B, fun p hp hpB ↦ ?_⟩
  have hq : ((Rt + 1, p) : SurfaceAmbient) ∈ P.toSubmanifold.carrier := ⟨trivial, hp⟩
  exact congrArg Prod.snd (congrArg Prod.snd
    ((htop ⟨hq, lt_add_one Rt⟩).symm.trans (hFfar _ hq hpB)))

instance isSweep_whiskerLeft (f : X ⟶ Y) {K K' : Y ⟶ Z} (η : K ⟶ K') [IsSweep η] :
    IsSweep (f ◁ η) :=
  isSweep_hcomp (𝟙 f) η

instance isSweep_whiskerRight {K K' : X ⟶ Y} (η : K ⟶ K') [IsSweep η] (g : Y ⟶ Z) :
    IsSweep (η ▷ g) :=
  isSweep_hcomp η (𝟙 g)

end TwoCell

end Canon
