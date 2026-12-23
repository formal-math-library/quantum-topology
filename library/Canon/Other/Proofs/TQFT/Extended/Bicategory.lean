import Canon.Other.Proofs.TQFT.Extended.HorizontalComp
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The bicategory of two-dimensional bordisms

Compact zero-manifolds with signs in `ε`, Moore bordisms and classes of 2-bordisms form a
bicategory. For `ε = ℤˣ` it is the oriented, for a one-point `ε` the unoriented 2-dimensional
bordism bicategory. Composition of 1-morphisms is strictly associative and unital, and associators
and unitors are the identities.

## Main definitions

* `MooreBordism.category`: the category of bordisms between two objects.
* `BordismPoints.bicategory`: the bordism bicategory.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace Canon

universe u

variable {ε : Type u} [InvolutiveNeg ε] {W X Y Z : BordismPoints ε}

namespace SignedSubmanifold

theorem translate_eq_transport (A : SignedSubmanifold ε 2 SurfaceAmbient) (c : ℝ) :
    A.translate c = A.transport ((Homeomorph.addRight c).prodCongr (Homeomorph.refl _))
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd) :=
  (eq_of_agreeOn_univ (agreeOn_transport_translate _ _ A c isOpen_univ fun q _ => by
    simp [sub_eq_add_neg, Prod.ext_iff, Homeomorph.addRight])).symm

theorem shear_zero (A : SignedSubmanifold ε 2 SurfaceAmbient) :
    A.shear (fun _ => 0) contDiff_const = A :=
  eq_of_agreeOn_univ (agreeOn_transport_self _ _ A isOpen_univ fun q _ => by
    simp [planeProd_symm, planeProd_apply, timeShearPlane])

theorem shear_shear (A : SignedSubmanifold ε 2 SurfaceAmbient) {ℓ ℓ' : ℝ → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) (hℓ' : ContDiff ℝ ∞ ℓ') (h : ContDiff ℝ ∞ fun s => ℓ' s + ℓ s) :
    (A.shear ℓ hℓ).shear ℓ' hℓ' = A.shear (fun s => ℓ' s + ℓ s) h :=
  eq_of_agreeOn_univ (A.agreeOn_transport_shear hℓ h _ _ _ isOpen_univ fun q _ => by
    simp [planeProd_symm, planeProd_apply, timeShearPlane, sub_sub])

theorem shear_translate (A : SignedSubmanifold ε 2 SurfaceAmbient) {ℓ : ℝ → ℝ} {c : ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) (hc : ContDiff ℝ ∞ fun s => ℓ (s - c)) :
    (A.translate c).shear (fun s => ℓ (s - c)) hc = (A.shear ℓ hℓ).translate c := by
  have h₁ : ContDiff ℝ ∞ ((Homeomorph.addRight c).prodCongr
      (Homeomorph.refl (ℝ × BordismAmbient))) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have h₂ : ContDiff ℝ ∞ ((Homeomorph.addRight c).prodCongr
      (Homeomorph.refl (ℝ × BordismAmbient))).symm :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have h₃ := contDiff_planeProd (V := BordismAmbient) (contDiff_timeShearPlane hℓ)
  have h₄ := contDiff_planeProd_symm (V := BordismAmbient) (contDiff_timeShearPlane_symm hℓ)
  have h₅ := contDiff_planeProd (V := BordismAmbient) (contDiff_timeShearPlane hc)
  have h₆ := contDiff_planeProd_symm (V := BordismAmbient) (contDiff_timeShearPlane_symm hc)
  have h₇ : ContDiff ℝ ∞ (((Homeomorph.addRight c).prodCongr
      (Homeomorph.refl (ℝ × BordismAmbient))).trans
        (planeProd BordismAmbient (timeShearPlane (fun s => ℓ (s - c)) hc))) := h₅.comp h₁
  have h₈ : ContDiff ℝ ∞ (((Homeomorph.addRight c).prodCongr
      (Homeomorph.refl (ℝ × BordismAmbient))).trans
        (planeProd BordismAmbient (timeShearPlane (fun s => ℓ (s - c)) hc))).symm := h₂.comp h₆
  have h₉ : ContDiff ℝ ∞ ((planeProd BordismAmbient (timeShearPlane ℓ hℓ)).trans
      ((Homeomorph.addRight c).prodCongr (Homeomorph.refl (ℝ × BordismAmbient)))) := h₁.comp h₃
  have h₁₀ : ContDiff ℝ ∞ ((planeProd BordismAmbient (timeShearPlane ℓ hℓ)).trans
      ((Homeomorph.addRight c).prodCongr (Homeomorph.refl (ℝ × BordismAmbient)))).symm :=
    h₄.comp h₂
  rw [translate_eq_transport, translate_eq_transport]
  refine (transport_transport _ h₁ h₂ _ h₅ h₆ h₇ h₈ A).trans (Eq.trans ?_
    (transport_transport _ h₃ h₄ _ h₁ h₂ h₉ h₁₀ A).symm)
  exact eq_of_agreeOn_univ (agreeOn_transport_congr _ _ _ A _ _ _ isOpen_univ fun q _ => by
    simp [Homeomorph.symm_trans_apply, planeProd_symm, planeProd_apply, timeShearPlane,
      Homeomorph.addRight, sub_eq_add_neg])

end SignedSubmanifold

namespace TwoBordism

variable {M M' N N' P Q : MooreBordism X Y}

/-- A 2-bordism read between equal bordisms. -/
def copy (S : TwoBordism M N) (hM : M = M') (hN : N = N') : TwoBordism M' N' := hM ▸ hN ▸ S

theorem copy_toSubmanifold (S : TwoBordism M N) (hM : M = M') (hN : N = N') :
    (S.copy hM hN).toSubmanifold = S.toSubmanifold := by
  subst hM hN
  rfl

theorem isVertComp_id_left (S : TwoBordism M N) : IsVertComp (TwoBordism.id M) S S := by
  obtain ⟨a, ha⟩ := S.exists_below
  refine ⟨0, a - 1, a, sub_one_lt a, .refl _ _, ?_, ha, ?_⟩
  · rwa [SignedSubmanifold.translate_zero]
  · rw [SignedSubmanifold.translate_zero]
    exact .refl _ _

theorem isVertComp_id_right (S : TwoBordism M N) : IsVertComp S (TwoBordism.id N) S := by
  obtain ⟨b, hb⟩ := S.exists_above
  refine ⟨0, b, b + 1, lt_add_one b, hb, ?_, .refl _ _, ?_⟩
  · rw [SignedSubmanifold.translate_zero]
    exact .refl _ _
  · rw [SignedSubmanifold.translate_zero]
    exact hb

/-- A surface which is a composite in both ways of bracketing three 2-bordisms. -/
theorem exists_isVertComp_assoc (S : TwoBordism M N) (T : TwoBordism N P) (R : TwoBordism P Q) :
    ∃ U₁ U₂ V, IsVertComp S T U₁ ∧ IsVertComp T R U₂ ∧ IsVertComp U₁ R V ∧
      IsVertComp S U₂ V := by
  obtain ⟨U₁, hU₁⟩ := exists_isVertComp S T
  obtain ⟨c, k₁, k₂, hk, hS, hT, h₁, h₂⟩ := hU₁
  obtain ⟨bT, hbT⟩ := T.exists_above
  obtain ⟨aR, haR⟩ := R.exists_below
  set m₁ := max bT (k₂ - c)
  set m₂ := m₁ + 1
  have hm : bT ≤ m₁ ∧ k₂ - c ≤ m₁ := ⟨le_max_left _ _, le_max_right _ _⟩
  have hT₁ : SignedSubmanifold.AgreeOn (aboveHeight m₁) T.toSubmanifold P.toSubmanifold.cylinder :=
    hbT.mono fun q (hq : m₁ < q.1) => hm.1.trans_lt hq
  set d := m₂ - aR
  have hR := agreeOn_translate_below haR d
  rw [show aR + d = m₂ by simp [d]] at hR
  obtain ⟨U₂, g₁, g₂⟩ := exists_glue_heights T R (lt_add_one m₁) hT₁ hR
  have hU₁P : SignedSubmanifold.AgreeOn (aboveHeight (m₁ + c)) U₁.toSubmanifold
      P.toSubmanifold.cylinder :=
    (h₂.mono fun q (hq : m₁ + c < q.1) => show k₁ < q.1 by linarith).trans
      (agreeOn_translate_above hT₁ c)
  have hR' := hR.translate c
  rw [SignedSubmanifold.translate_translate, SignedSubmanifold.hasSign_translate_cylinder] at hR'
  have hR'' : SignedSubmanifold.AgreeOn (belowHeight (m₂ + c))
      (R.toSubmanifold.translate (d + c)) P.toSubmanifold.cylinder :=
    hR'.mono fun q (hq : q.1 < m₂ + c) => show q.1 - c < m₂ by linarith
  obtain ⟨V, v₁, v₂⟩ := exists_glue_heights U₁ R (show m₁ + c < m₂ + c by simp [m₂]) hU₁P hR''
  have hU₂T : SignedSubmanifold.AgreeOn (belowHeight (m₂ + c))
      (U₂.toSubmanifold.translate c) (T.toSubmanifold.translate c) :=
    (g₁.translate c).mono fun q (hq : q.1 < m₂ + c) => show q.1 - c < m₂ by linarith
  refine ⟨U₁, U₂, V, ⟨c, k₁, k₂, hk, hS, hT, h₁, h₂⟩, ⟨d, m₁, m₂, lt_add_one m₁, hT₁, hR, g₁, g₂⟩,
    ⟨d + c, _, _, show m₁ + c < m₂ + c by simp [m₂], hU₁P, hR'', v₁, v₂⟩,
    ⟨c, k₁, k₂, hk, hS, ?_, ?_, ?_⟩⟩
  · exact (hU₂T.mono fun q (hq : q.1 < k₂) => show q.1 < m₂ + c by linarith).trans hT
  · exact (v₁.mono fun q (hq : q.1 < k₂) => show q.1 < m₂ + c by linarith).trans h₁
  · intro q hq
    rcases lt_or_ge q.1 (m₂ + c) with h | h
    · exact (((v₁.mono inter_subset_left).trans (h₂.mono inter_subset_right)).trans
        (hU₂T.mono inter_subset_left).symm) q ⟨h, hq⟩
    · have hg := g₂.translate c
      rw [SignedSubmanifold.translate_translate] at hg
      exact ((v₂.mono inter_subset_left).trans (hg.mono inter_subset_right).symm) q
        ⟨show m₁ + c < q.1 by linarith, show m₁ < q.1 - c by linarith⟩

variable {A A' A'' : MooreBordism X Y} {B B' B'' : MooreBordism Y Z}

/-- The cylinder on a composite is a horizontal composite of cylinders. -/
theorem isHorizComp_id (A : MooreBordism X Y) (B : MooreBordism Y Z) :
    IsHorizComp (TwoBordism.id A) (TwoBordism.id B) (TwoBordism.id (A.comp B)) := by
  obtain ⟨δ, hδ, hl, hr⟩ := A.comp_agreeOn_left B
  obtain ⟨δ₁, hδ₁, -, hA⟩ := A.exists_collar
  obtain ⟨δ₂, hδ₂, hT⟩ := (TwoBordism.id B).exists_leftOfCurve_shear
  set η := min δ (min δ₁ δ₂)
  have hη : η ≤ δ ∧ η ≤ δ₁ ∧ η ≤ δ₂ := ⟨min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨fun _ => A.length, ⟨contDiff_const, fun _ => A.length_nonneg, 0, fun _ _ => rfl,
    fun _ _ => rfl⟩, η, lt_min hδ (lt_min hδ₁ hδ₂), ?_, ?_, ?_, ?_⟩
  · exact (hA.cylinder (isOpen_Ioi.prod isOpen_univ)).mono
      fun q (hq : A.length - η < q.2.1) =>
        ⟨trivial, show A.length - δ₁ < q.2.1 by linarith, trivial⟩
  · exact (hT _ contDiff_const).mono fun q (hq : q.2.1 < A.length + η) =>
      show q.2.1 < A.length + δ₂ by linarith
  · exact (hl.cylinder (isOpen_Iio.prod isOpen_univ)).mono
      fun q (hq : q.2.1 < A.length + η) =>
        ⟨trivial, show q.2.1 < A.length + δ by linarith, trivial⟩
  · show SignedSubmanifold.AgreeOn _ _ (B.toSubmanifold.cylinder.shear _ _)
    rw [SignedSubmanifold.shear_cylinder_const]
    exact (hr.cylinder (isOpen_Ioi.prod isOpen_univ)).mono
      fun q (hq : A.length - η < q.2.1) =>
        ⟨trivial, show A.length - δ < q.2.1 by linarith, trivial⟩

/-- A surface which is both a vertical composite of horizontal composites and a horizontal
composite of vertical ones. -/
theorem exists_isHorizComp_interchange (S : TwoBordism A A') (S' : TwoBordism A' A'')
    (T : TwoBordism B B') (T' : TwoBordism B' B'') :
    ∃ U U' V V' G, IsHorizComp S T U ∧ IsHorizComp S' T' U' ∧ IsVertComp S S' V ∧
      IsVertComp T T' V' ∧ IsVertComp U U' G ∧ IsHorizComp V V' G := by
  obtain ⟨U, hU⟩ := exists_isHorizComp S T
  obtain ⟨U', hU'⟩ := exists_isHorizComp S' T'
  obtain ⟨ℓ, hℓ, η, hη, hS, hT, h₁, h₂⟩ := hU
  obtain ⟨ℓ', hℓ', η', hη', hS', hT', h₁', h₂'⟩ := hU'
  obtain ⟨K, hKl, hKr⟩ := hℓ.eventually_eq
  obtain ⟨K', hKl', hKr'⟩ := hℓ'.eventually_eq
  obtain ⟨bS, hbS⟩ := S.exists_above
  obtain ⟨bT, hbT⟩ := T.exists_above
  obtain ⟨bU, hbU⟩ := U.exists_above
  obtain ⟨aS, haS⟩ := S'.exists_below
  obtain ⟨aT, haT⟩ := T'.exists_below
  obtain ⟨aU, haU⟩ := U'.exists_below
  set k₁ := max (max K bS) (max bT bU)
  set k₂ := k₁ + 1
  set c := k₂ + max (max K' (-aS)) (max (-aT) (-aU))
  have hk₁ : K ≤ k₁ ∧ bS ≤ k₁ ∧ bT ≤ k₁ ∧ bU ≤ k₁ :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hc : k₂ - c ≤ -K' ∧ k₂ ≤ aS + c ∧ k₂ ≤ aT + c ∧ k₂ ≤ aU + c := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [c] <;>
      linarith [le_max_left (max K' (-aS)) (max (-aT) (-aU)),
        le_max_right (max K' (-aS)) (max (-aT) (-aU)), le_max_left K' (-aS),
        le_max_right K' (-aS), le_max_left (-aT) (-aU), le_max_right (-aT) (-aU)]
  obtain ⟨V, v₁, v₂⟩ := exists_glue_heights S S' (lt_add_one k₁)
    (hbS.mono fun q (hq : k₁ < q.1) => hk₁.2.1.trans_lt hq)
    ((agreeOn_translate_below haS c).mono fun q (hq : q.1 < k₂) => hq.trans_le hc.2.1)
  obtain ⟨V', w₁, w₂⟩ := exists_glue_heights T T' (lt_add_one k₁)
    (hbT.mono fun q (hq : k₁ < q.1) => hk₁.2.2.1.trans_lt hq)
    ((agreeOn_translate_below haT c).mono fun q (hq : q.1 < k₂) => hq.trans_le hc.2.2.1)
  obtain ⟨G, g₁, g₂⟩ := exists_glue_heights U U' (lt_add_one k₁)
    (hbU.mono fun q (hq : k₁ < q.1) => hk₁.2.2.2.trans_lt hq)
    ((agreeOn_translate_below haU c).mono fun q (hq : q.1 < k₂) => hq.trans_le hc.2.2.2)
  set ℓ₂ := fun s => ℓ s + ℓ' (s - c) - A'.length
  have hlow : ∀ s, s < k₂ → ℓ₂ s = ℓ s := fun s hs => by
    simp only [ℓ₂, hKl' (s - c) (by linarith)]
    ring
  have hhigh : ∀ s, k₁ < s → ℓ₂ s = ℓ' (s - c) := fun s hs => by
    simp only [ℓ₂, hKr s (by linarith)]
    ring
  have hshift : ContDiff ℝ ∞ fun s => ℓ' (s - c) :=
    hℓ'.contDiff.comp (contDiff_id.sub contDiff_const)
  have hℓ₂ : IsProfile A A'' ℓ₂ := by
    refine ⟨(hℓ.contDiff.add hshift).sub contDiff_const, fun s => ?_,
      max (max |K| |K' + c|) (max |k₁| |k₂|) + 1, fun s hs => ?_, fun s hs => ?_⟩
    · rcases lt_or_ge s k₂ with h | h
      · rw [hlow s h]; exact hℓ.nonneg s
      · rw [hhigh s ((lt_add_one k₁).trans_le h)]; exact hℓ'.nonneg _
    all_goals
      have e₁ := (le_max_left |K| |K' + c|).trans (le_max_left _ (max |k₁| |k₂|))
      have e₂ := (le_max_right |K| |K' + c|).trans (le_max_left _ (max |k₁| |k₂|))
      have e₃ := (le_max_left |k₁| |k₂|).trans (le_max_right (max |K| |K' + c|) _)
      have e₄ := (le_max_right |k₁| |k₂|).trans (le_max_right (max |K| |K' + c|) _)
    · rw [hlow s (by linarith [neg_le_abs k₂]), hKl s (by linarith [le_abs_self K])]
    · rw [hhigh s (by linarith [le_abs_self k₁]),
        hKr' (s - c) (by linarith [le_abs_self (K' + c)])]
  set ζ := min η η'
  have hζ : ζ ≤ η ∧ ζ ≤ η' := ⟨min_le_left _ _, min_le_right _ _⟩
  have hsh₁ : SignedSubmanifold.AgreeOn (belowHeight k₂)
      (V'.toSubmanifold.shear ℓ₂ hℓ₂.contDiff) (T.toSubmanifold.shear ℓ hℓ.contDiff) :=
    ((SignedSubmanifold.AgreeOn.shear _ w₁ hℓ₂.contDiff).mono fun q hq => hq).trans
      (T.toSubmanifold.agreeOn_shear_congr _ _ (isOpen_belowHeight k₂) fun q hq => hlow q.1 hq)
  have hsh₂ : SignedSubmanifold.AgreeOn (aboveHeight k₁)
      (V'.toSubmanifold.shear ℓ₂ hℓ₂.contDiff)
      ((T'.toSubmanifold.shear ℓ' hℓ'.contDiff).translate c) := by
    rw [← SignedSubmanifold.shear_translate T'.toSubmanifold hℓ'.contDiff hshift]
    exact ((SignedSubmanifold.AgreeOn.shear _ w₂ hℓ₂.contDiff).mono fun q hq => hq).trans
      (SignedSubmanifold.agreeOn_shear_congr _ _ _ (isOpen_aboveHeight k₁)
        fun q hq => hhigh q.1 hq)
  have hcases : ∀ q : SurfaceAmbient, q ∈ belowHeight k₂ ∨ q ∈ aboveHeight k₁ := fun q =>
    (lt_or_ge q.1 k₂).imp id fun h => show k₁ < q.1 from (lt_add_one k₁).trans_le h
  refine ⟨U, U', V, V', G, ⟨ℓ, hℓ, η, hη, hS, hT, h₁, h₂⟩,
    ⟨ℓ', hℓ', η', hη', hS', hT', h₁', h₂'⟩, ⟨c, k₁, k₂, lt_add_one k₁, ?_, ?_, v₁, v₂⟩,
    ⟨c, k₁, k₂, lt_add_one k₁, ?_, ?_, w₁, w₂⟩, ⟨c, k₁, k₂, lt_add_one k₁, ?_, ?_, g₁, g₂⟩,
    ⟨ℓ₂, hℓ₂, ζ, lt_min hη hη', ?_, ?_, ?_, ?_⟩⟩
  · exact hbS.mono fun q (hq : k₁ < q.1) => hk₁.2.1.trans_lt hq
  · exact (agreeOn_translate_below haS c).mono fun q (hq : q.1 < k₂) => hq.trans_le hc.2.1
  · exact hbT.mono fun q (hq : k₁ < q.1) => hk₁.2.2.1.trans_lt hq
  · exact (agreeOn_translate_below haT c).mono fun q (hq : q.1 < k₂) => hq.trans_le hc.2.2.1
  · exact hbU.mono fun q (hq : k₁ < q.1) => hk₁.2.2.2.trans_lt hq
  · exact (agreeOn_translate_below haU c).mono fun q (hq : q.1 < k₂) => hq.trans_le hc.2.2.2
  all_goals intro q hq; rcases hcases q with h | h
  · exact ((v₁.mono inter_subset_left).trans (hS.mono inter_subset_right)) q ⟨h, by
      simp only [rightOfCurve, mem_ofPred_eq, hlow q.1 h] at hq ⊢; linarith⟩
  · have e := hS'.translate c
    rw [BordismPoints.sheet, SignedSubmanifold.hasSign_translate_cylinder] at e
    exact ((v₂.mono inter_subset_left).trans (e.mono inter_subset_right)) q ⟨h, by
      simp only [rightOfCurve, mem_ofPred_eq, hhigh q.1 h] at hq ⊢; linarith⟩
  · exact ((hsh₁.mono inter_subset_left).trans (hT.mono inter_subset_right)) q ⟨h, by
      simp only [leftOfCurve, mem_ofPred_eq, hlow q.1 h] at hq ⊢; linarith⟩
  · have e := hT'.translate c
    rw [BordismPoints.sheet, SignedSubmanifold.hasSign_translate_cylinder] at e
    exact ((hsh₂.mono inter_subset_left).trans (e.mono inter_subset_right)) q ⟨h, by
      simp only [leftOfCurve, mem_ofPred_eq, hhigh q.1 h] at hq ⊢; linarith⟩
  · exact (((g₁.mono inter_subset_left).trans (h₁.mono inter_subset_right)).trans
      (v₁.mono inter_subset_left).symm) q ⟨h, by
      simp only [leftOfCurve, mem_ofPred_eq, hlow q.1 h] at hq ⊢; linarith⟩
  · exact (((g₂.mono inter_subset_left).trans ((h₁'.translate c).mono inter_subset_right)).trans
      (v₂.mono inter_subset_left).symm) q ⟨h, by
      simp only [leftOfCurve, mem_ofPred_eq, hhigh q.1 h] at hq ⊢; linarith⟩
  · exact (((g₁.mono inter_subset_left).trans (h₂.mono inter_subset_right)).trans
      (hsh₁.mono inter_subset_left).symm) q ⟨h, by
      simp only [rightOfCurve, mem_ofPred_eq, hlow q.1 h] at hq ⊢; linarith⟩
  · exact (((g₂.mono inter_subset_left).trans ((h₂'.translate c).mono inter_subset_right)).trans
      (hsh₂.mono inter_subset_left).symm) q ⟨h, by
      simp only [rightOfCurve, mem_ofPred_eq, hhigh q.1 h] at hq ⊢; linarith⟩

/-- A 2-bordism is a horizontal composite of it with the identity on either side. -/
theorem isHorizComp_unit_left (S : TwoBordism B B') :
    IsHorizComp (TwoBordism.id (MooreBordism.id Y)) S
      (S.copy (MooreBordism.id_comp B).symm (MooreBordism.id_comp B').symm) := by
  obtain ⟨δ, hδ, h⟩ := S.exists_left
  refine ⟨fun _ => (0 : ℝ), ⟨contDiff_const, fun _ => le_rfl, 0, fun _ _ => rfl, fun _ _ => rfl⟩,
    δ, hδ, .refl _ _, ?_, ?_, ?_⟩
  · rw [SignedSubmanifold.shear_zero]
    exact h.mono fun q (hq : q.2.1 < 0 + δ) => ⟨trivial, show q.2.1 < δ by linarith, trivial⟩
  · rw [copy_toSubmanifold]
    exact h.mono fun q (hq : q.2.1 < 0 + δ) => ⟨trivial, show q.2.1 < δ by linarith, trivial⟩
  · rw [copy_toSubmanifold, SignedSubmanifold.shear_zero]
    exact .refl _ _

theorem isHorizComp_unit_right (S : TwoBordism A A') :
    IsHorizComp S (TwoBordism.id (MooreBordism.id Y))
      (S.copy (MooreBordism.comp_id A).symm (MooreBordism.comp_id A').symm) := by
  obtain ⟨η, B₀, D₀, hη, -, hB₀, hL, hL', hp⟩ := S.exists_adapted_bound
  obtain ⟨k, hk, hkm, hkL, hkR⟩ := exists_plateau_profile hB₀ hL hL'
  have hS := hp B₀ le_rfl k (fun s hs => (hkm s hs).ge) hkL hkR
  have hid : (TwoBordism.id (MooreBordism.id Y)).toSubmanifold.shear k hk.contDiff = Y.sheet :=
    SignedSubmanifold.shear_sheet Y hk.contDiff
  refine ⟨k, hk, η, hη, hS, ?_, ?_, ?_⟩
  · rw [hid]
    exact .refl _ _
  · rw [copy_toSubmanifold]
    exact .refl _ _
  · rw [copy_toSubmanifold, hid]
    exact hS

variable {C C' : MooreBordism W X}

/-- A surface which is a horizontal composite in both ways of bracketing three 2-bordisms. -/
theorem exists_isHorizComp_assoc (S : TwoBordism C C') (T : TwoBordism A A')
    (R : TwoBordism B B') :
    ∃ U₁ U₂, ∃ V : TwoBordism ((C.comp A).comp B) ((C'.comp A').comp B'),
      IsHorizComp S T U₁ ∧ IsHorizComp T R U₂ ∧ IsHorizComp U₁ R V ∧
      IsHorizComp S U₂
        (V.copy (MooreBordism.comp_assoc C A B) (MooreBordism.comp_assoc C' A' B')) := by
  obtain ⟨U₁, hU₁⟩ := exists_isHorizComp S T
  obtain ⟨U₂, hU₂⟩ := exists_isHorizComp T R
  obtain ⟨ℓ, hℓ, η, hη, hS, hT, h₁, h₂⟩ := hU₁
  obtain ⟨ℓ', hℓ', η', hη', hT₂, hR, g₁, g₂⟩ := hU₂
  obtain ⟨K, hKl, hKr⟩ := hℓ.eventually_eq
  obtain ⟨K', hKl', hKr'⟩ := hℓ'.eventually_eq
  set ℓ₂ := fun s => ℓ s + ℓ' s
  have hℓ₂ : IsProfile (C.comp A) (C'.comp A') ℓ₂ := by
    refine ⟨hℓ.contDiff.add hℓ'.contDiff, fun s => add_nonneg (hℓ.nonneg s) (hℓ'.nonneg s),
      max K K', fun s hs => ?_, fun s hs => ?_⟩
    · simp only [ℓ₂, MooreBordism.comp, hKl s (by linarith [le_max_left K K']),
        hKl' s (by linarith [le_max_right K K'])]
    · simp only [ℓ₂, MooreBordism.comp, hKr s ((le_max_left K K').trans hs),
        hKr' s ((le_max_right K K').trans hs)]
  set ζ := min η η'
  have hζ : ζ ≤ η ∧ ζ ≤ η' := ⟨min_le_left _ _, min_le_right _ _⟩
  have hζ0 : 0 < ζ := lt_min hη hη'
  have hT' := SignedSubmanifold.AgreeOn.shear _ hT₂ hℓ.contDiff
  rw [SignedSubmanifold.shear_sheet] at hT'
  have hU₁Z : SignedSubmanifold.AgreeOn (rightOfCurve fun s => ℓ₂ s - ζ) U₁.toSubmanifold
      Y.sheet := fun q hq => by
    simp only [rightOfCurve, mem_ofPred_eq, ℓ₂] at hq
    exact ((h₂.mono inter_subset_left).trans (hT'.mono inter_subset_right)) q
      ⟨show ℓ q.1 - η < q.2.1 by linarith [hℓ'.nonneg q.1],
        show ℓ' q.1 - η' < q.2.1 - ℓ q.1 by linarith⟩
  have hsum : (R.toSubmanifold.shear ℓ' hℓ'.contDiff).shear ℓ hℓ.contDiff =
      R.toSubmanifold.shear ℓ₂ hℓ₂.contDiff := SignedSubmanifold.shear_shear _ _ _ _
  have hR₂ : SignedSubmanifold.AgreeOn (leftOfCurve fun s => ℓ₂ s + ζ)
      (R.toSubmanifold.shear ℓ₂ hℓ₂.contDiff) Y.sheet := by
    have e := SignedSubmanifold.AgreeOn.shear _ hR hℓ.contDiff
    rw [SignedSubmanifold.shear_sheet, hsum] at e
    exact e.mono fun q (hq : q.2.1 < ℓ q.1 + ℓ' q.1 + ζ) =>
      show q.2.1 - ℓ q.1 < ℓ' q.1 + η' by linarith
  obtain ⟨V, v₁, v₂⟩ := exists_glue_profile U₁ R hℓ₂ hζ0 hU₁Z hR₂
  have hU₂T := SignedSubmanifold.AgreeOn.shear _ g₁ hℓ.contDiff
  refine ⟨U₁, U₂, V, ⟨ℓ, hℓ, η, hη, hS, hT, h₁, h₂⟩, ⟨ℓ', hℓ', η', hη', hT₂, hR, g₁, g₂⟩,
    ⟨ℓ₂, hℓ₂, ζ, hζ0, hU₁Z, hR₂, v₁, v₂⟩, ℓ, hℓ, ζ, hζ0, ?_, ?_, ?_, ?_⟩
  · exact hS.mono fun q (hq : ℓ q.1 - ζ < q.2.1) => show ℓ q.1 - η < q.2.1 by linarith
  · intro q hq
    simp only [leftOfCurve, mem_ofPred_eq] at hq
    exact ((hU₂T.mono inter_subset_left).trans (hT.mono inter_subset_right)) q
      ⟨show q.2.1 - ℓ q.1 < ℓ' q.1 + η' by linarith [hℓ'.nonneg q.1],
        show q.2.1 < ℓ q.1 + η by linarith⟩
  · rw [copy_toSubmanifold]
    intro q hq
    simp only [leftOfCurve, mem_ofPred_eq] at hq
    exact ((v₁.mono inter_subset_left).trans (h₁.mono inter_subset_right)) q
      ⟨show q.2.1 < ℓ q.1 + ℓ' q.1 + ζ by linarith [hℓ'.nonneg q.1],
        show q.2.1 < ℓ q.1 + η by linarith⟩
  · rw [copy_toSubmanifold]
    intro q hq
    simp only [rightOfCurve, mem_ofPred_eq] at hq
    rcases lt_or_ge q.2.1 (ℓ₂ q.1 + ζ) with h | h
    · exact (((v₁.mono inter_subset_left).trans (h₂.mono (inter_subset_right.trans
        inter_subset_left))).trans (hU₂T.mono (inter_subset_right.trans inter_subset_right)).symm) q
        ⟨h, show ℓ q.1 - η < q.2.1 by linarith,
          show q.2.1 - ℓ q.1 < ℓ' q.1 + η' by simp only [ℓ₂] at h; linarith⟩
    · have e := SignedSubmanifold.AgreeOn.shear _ g₂ hℓ.contDiff
      rw [hsum] at e
      simp only [ℓ₂] at h
      exact ((v₂.mono inter_subset_left).trans (e.mono inter_subset_right).symm) q
        ⟨show ℓ q.1 + ℓ' q.1 - ζ < q.2.1 by linarith,
          show ℓ' q.1 - η' < q.2.1 - ℓ q.1 by linarith⟩

end TwoBordism

/-- The cylinder is neutral on the left for vertical composition. -/
theorem TwoCell.mk_id_vcomp {X Y : BordismPoints ε} {M N : MooreBordism X Y} (f : TwoCell M N) :
    TwoCell.vcomp (TwoCell.mk (TwoBordism.id M)) f = f := by
  obtain ⟨S, rfl⟩ := f.exists_rep
  exact TwoCell.vcomp_mk (TwoBordism.isVertComp_id_left S)

/-- The cylinder is neutral on the right for vertical composition. -/
theorem TwoCell.vcomp_mk_id {X Y : BordismPoints ε} {M N : MooreBordism X Y} (f : TwoCell M N) :
    f.vcomp (TwoCell.mk (TwoBordism.id N)) = f := by
  obtain ⟨S, rfl⟩ := f.exists_rep
  exact TwoCell.vcomp_mk (TwoBordism.isVertComp_id_right S)

/-- Vertical composition is associative. -/
theorem TwoCell.vcomp_assoc {X Y : BordismPoints ε} {M N P Q : MooreBordism X Y} (f : TwoCell M N)
    (g : TwoCell N P) (h : TwoCell P Q) : (f.vcomp g).vcomp h = f.vcomp (g.vcomp h) := by
  obtain ⟨S, rfl⟩ := f.exists_rep
  obtain ⟨T, rfl⟩ := g.exists_rep
  obtain ⟨R, rfl⟩ := h.exists_rep
  obtain ⟨U₁, U₂, V, h₁, h₂, h₃, h₄⟩ := TwoBordism.exists_isVertComp_assoc S T R
  rw [TwoCell.vcomp_mk h₁, TwoCell.vcomp_mk h₂, TwoCell.vcomp_mk h₃, TwoCell.vcomp_mk h₄]

/-- The category of bordisms between two objects: 2-morphisms are classes of 2-bordisms, composed
vertically; the identities are the cylinders. -/
instance MooreBordism.category (X Y : BordismPoints ε) : Category (MooreBordism X Y) where
  Hom M N := TwoCell M N
  id M := TwoCell.mk (TwoBordism.id M)
  comp f g := f.vcomp g
  id_comp f := TwoCell.mk_id_vcomp f
  comp_id f := TwoCell.vcomp_mk_id f
  assoc f g h := TwoCell.vcomp_assoc f g h

namespace TwoCell

/-- Changing the ends of a 2-bordism along equalities composes its class with those equalities. -/
theorem mk_copy_comp {M M' N N' : MooreBordism X Y} (S : TwoBordism M N) (hM : M = M')
    (hN : N = N') :
    TwoCell.mk (S.copy hM hN) = eqToHom hM.symm ≫ TwoCell.mk S ≫ eqToHom hN := by
  subst hM hN
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The horizontal composite of two identities is an identity. -/
theorem hcomp_id (M : MooreBordism X Y) (N : MooreBordism Y Z) :
    TwoCell.hcomp (𝟙 M) (𝟙 N) = 𝟙 (M.comp N) :=
  TwoCell.hcomp_mk (TwoBordism.isHorizComp_id M N)

/-- Horizontal and vertical composition satisfy the interchange law. -/
theorem hcomp_comp {A A' A'' : MooreBordism X Y} {B B' B'' : MooreBordism Y Z} (f : A ⟶ A')
    (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    TwoCell.hcomp (f ≫ f') (g ≫ g') = (TwoCell.hcomp f g).vcomp (TwoCell.hcomp f' g') := by
  obtain ⟨S, rfl⟩ := TwoCell.exists_rep f
  obtain ⟨S', rfl⟩ := TwoCell.exists_rep f'
  obtain ⟨T, rfl⟩ := TwoCell.exists_rep g
  obtain ⟨T', rfl⟩ := TwoCell.exists_rep g'
  obtain ⟨U, U', V, V', G, hU, hU', hV, hV', hG, hG'⟩ :=
    TwoBordism.exists_isHorizComp_interchange S S' T T'
  show ((TwoCell.mk S).vcomp (TwoCell.mk S')).hcomp ((TwoCell.mk T).vcomp (TwoCell.mk T')) =
    ((TwoCell.mk S).hcomp (TwoCell.mk T)).vcomp ((TwoCell.mk S').hcomp (TwoCell.mk T'))
  rw [TwoCell.vcomp_mk hV, TwoCell.vcomp_mk hV', TwoCell.hcomp_mk hU, TwoCell.hcomp_mk hU',
    TwoCell.hcomp_mk hG', TwoCell.vcomp_mk hG]

/-- The identity of an identity bordism is a left unit for horizontal composition. -/
theorem id_hcomp {B B' : MooreBordism X Y} (f : B ⟶ B') :
    TwoCell.hcomp (𝟙 (MooreBordism.id X)) f =
      eqToHom (MooreBordism.id_comp B) ≫ f ≫ eqToHom (MooreBordism.id_comp B').symm := by
  obtain ⟨S, rfl⟩ := TwoCell.exists_rep f
  exact (TwoCell.hcomp_mk (TwoBordism.isHorizComp_unit_left S)).trans (mk_copy_comp _ _ _)

/-- The identity of an identity bordism is a right unit for horizontal composition. -/
theorem hcomp_id_right {A A' : MooreBordism X Y} (f : A ⟶ A') :
    TwoCell.hcomp f (𝟙 (MooreBordism.id Y)) =
      eqToHom (MooreBordism.comp_id A) ≫ f ≫ eqToHom (MooreBordism.comp_id A').symm := by
  obtain ⟨S, rfl⟩ := TwoCell.exists_rep f
  exact (TwoCell.hcomp_mk (TwoBordism.isHorizComp_unit_right S)).trans (mk_copy_comp _ _ _)

/-- An identification of bordisms composed horizontally with an identity is an identification. -/
theorem eqToHom_hcomp {A A' : MooreBordism X Y} (h : A = A') (B : MooreBordism Y Z) :
    (TwoCell.hcomp (eqToHom h) (𝟙 B) : A.comp B ⟶ A'.comp B) =
      eqToHom (congrArg (fun x => MooreBordism.comp x B) h) := by
  subst h
  exact TwoCell.hcomp_id _ _

/-- An identity composed horizontally with an identification of bordisms is an identification. -/
theorem hcomp_eqToHom (A : MooreBordism X Y) {B B' : MooreBordism Y Z} (h : B = B') :
    (TwoCell.hcomp (𝟙 A) (eqToHom h) : A.comp B ⟶ A.comp B') =
      eqToHom (congrArg (MooreBordism.comp A) h) := by
  subst h
  exact TwoCell.hcomp_id _ _

/-- Horizontal composition is associative. -/
theorem hcomp_assoc {C C' : MooreBordism W X} {A A' : MooreBordism X Y} {B B' : MooreBordism Y Z}
    (f : C ⟶ C') (g : A ⟶ A') (h : B ⟶ B') :
    TwoCell.hcomp f (TwoCell.hcomp g h) =
      eqToHom (MooreBordism.comp_assoc C A B).symm ≫ TwoCell.hcomp (TwoCell.hcomp f g) h ≫
        eqToHom (MooreBordism.comp_assoc C' A' B') := by
  obtain ⟨S, rfl⟩ := TwoCell.exists_rep f
  obtain ⟨T, rfl⟩ := TwoCell.exists_rep g
  obtain ⟨R, rfl⟩ := TwoCell.exists_rep h
  obtain ⟨U₁, U₂, V, h₁, h₂, h₃, h₄⟩ := TwoBordism.exists_isHorizComp_assoc S T R
  rw [TwoCell.hcomp_mk h₁, TwoCell.hcomp_mk h₂, TwoCell.hcomp_mk h₃, TwoCell.hcomp_mk h₄]
  exact mk_copy_comp _ _ _

end TwoCell

/-- The 2-dimensional bordism bicategory with signs in `ε`: compact zero-manifolds, Moore bordisms
composed by concatenation, and classes of 2-bordisms composed vertically and horizontally. For
`ε = ℤˣ` it is the oriented, for a one-point `ε` the unoriented bordism bicategory.



-/
instance BordismPoints.bicategory : Bicategory (BordismPoints ε) where
  Hom X Y := MooreBordism X Y
  id X := MooreBordism.id X
  comp M N := M.comp N
  homCategory X Y := MooreBordism.category X Y
  whiskerLeft M _ _ η := TwoCell.hcomp (𝟙 M) η
  whiskerRight η N := TwoCell.hcomp η (𝟙 N)
  associator M N P := eqToIso (MooreBordism.comp_assoc M N P)
  leftUnitor M := eqToIso (MooreBordism.id_comp M)
  rightUnitor M := eqToIso (MooreBordism.comp_id M)
  whiskerLeft_id M N := TwoCell.hcomp_id M N
  whiskerLeft_comp M _ _ _ η θ :=
    (congrArg (fun x => TwoCell.hcomp x (η ≫ θ)) (Category.id_comp (𝟙 M)).symm).trans
      (TwoCell.hcomp_comp _ _ _ _)
  id_whiskerLeft η := TwoCell.id_hcomp η
  comp_whiskerLeft M N _ _ η := by
    refine (congrArg (fun x => TwoCell.hcomp x η) (TwoCell.hcomp_id M N).symm).trans ?_
    erw [TwoCell.hcomp_assoc]
    simp
  id_whiskerRight M N := TwoCell.hcomp_id M N
  comp_whiskerRight η θ N :=
    (congrArg (TwoCell.hcomp (η ≫ θ)) (Category.id_comp (𝟙 N)).symm).trans
      (TwoCell.hcomp_comp _ _ _ _)
  whiskerRight_id η := TwoCell.hcomp_id_right η
  whiskerRight_comp η N P :=
    (congrArg (TwoCell.hcomp η) (TwoCell.hcomp_id N P).symm).trans (TwoCell.hcomp_assoc _ _ _)
  whisker_assoc M _ _ η P := by
    erw [TwoCell.hcomp_assoc]
    simp
  whisker_exchange η θ :=
    (TwoCell.hcomp_comp _ _ _ _).symm.trans ((congr_arg₂ TwoCell.hcomp
      ((Category.id_comp η).trans (Category.comp_id η).symm)
      ((Category.comp_id θ).trans (Category.id_comp θ).symm)).trans (TwoCell.hcomp_comp _ _ _ _))
  pentagon M N P Q := by
    simp [TwoCell.eqToHom_hcomp, TwoCell.hcomp_eqToHom]
  triangle M N := by
    simp [TwoCell.eqToHom_hcomp, TwoCell.hcomp_eqToHom]

/-- Composition of bordisms is strictly associative and unital. -/
instance : Bicategory.Strict (BordismPoints ε) where
  id_comp := MooreBordism.id_comp
  comp_id := MooreBordism.comp_id
  assoc := MooreBordism.comp_assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

end Canon
