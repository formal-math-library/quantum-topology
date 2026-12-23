import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Elbows
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Interpolation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.SweepMap
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Cells given by surface profiles

Vertical composition and whiskering by curve profiles of the cells of surface profiles are read off
from the functions. Surface profiles can be reversed in height, and one whose function is that of
its source translated in time by an amount depending on the height gives a sweep.

## Main results

* `Bord2.SurfaceProfile.mk_comp_mk`, `Bord2.SurfaceProfile.mk_whiskerRight`,
  `Bord2.SurfaceProfile.mk_whiskerLeft`.
* `Bord2.SurfaceProfile.reverse`, `Bord2.SurfaceProfile.mk_reverse_eq`.
* `Bord2.SurfaceProfile.isSweep_of_shear`.
-/

open Set Filter Topology CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X Y Z : BordismPoints ε} {a : ε} {p q r : ℝ → ℝ}

/-- The time of a surface profile moved by a function of height. -/
theorem isRegularFunction_shear {F : ℝ × ℝ × ℝ → ℝ} (hF : IsRegularFunction F) {ℓ : ℝ → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) (k : ℝ) (hk : k ≠ 0) (c : ℝ) :
    IsRegularFunction fun x : ℝ × ℝ × ℝ ↦ F (k * x.1 + c, x.2.1 - ℓ x.1, x.2.2) := by
  set θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x ↦ (k * x.1 + c, x.2.1 - ℓ x.1, x.2.2)
  have hθ : ContDiff ℝ ∞ θ := ((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk
    (((contDiff_fst.comp contDiff_snd).sub (hℓ.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_snd))
  refine ⟨hF.contDiff.comp hθ, fun x hx h0 ↦ hF.fderiv_ne_zero _ hx ?_⟩
  set η : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun y ↦ (k⁻¹ * (y.1 - c), y.2.1 + ℓ (k⁻¹ * (y.1 - c)), y.2.2)
  have h1 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ ↦ k⁻¹ * (y.1 - c) :=
    contDiff_const.mul (contDiff_fst.sub contDiff_const)
  have hη : ContDiff ℝ ∞ η := h1.prodMk
    (((contDiff_fst.comp contDiff_snd).add (hℓ.comp h1)).prodMk (contDiff_snd.comp contDiff_snd))
  have hinv : η (θ x) = x := by
    simp [θ, η, ← mul_assoc, inv_mul_cancel₀ hk]
  have e : F = (fun z ↦ F (θ z)) ∘ η := funext fun y ↦ by
    simp [θ, η, ← mul_assoc, mul_inv_cancel₀ hk]
  have hFθ : DifferentiableAt ℝ (fun z ↦ F (θ z)) (η (θ x)) :=
    (hF.contDiff.comp hθ).differentiable (by simp) _
  rw [e, fderiv_comp (θ x) hFθ (hη.differentiable (by simp) _), hinv, h0,
    ContinuousLinearMap.zero_comp]

namespace CurveProfile

end CurveProfile

namespace SurfaceProfile

variable {γ γ' γ'' : CurveProfile p q} {δ δ' : CurveProfile q r} {μ μ' : CurveProfile p r}
  {hX : IsLineEnd X p a} {hY : IsLineEnd Y q a} {hZ : IsLineEnd Z r a}

/-- A surface profile with the signs of a second one above and of a first below composes them. -/
theorem mk_comp_mk (S : SurfaceProfile γ γ') (T : SurfaceProfile γ' γ'')
    (R : SurfaceProfile γ γ'') (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a) {c k₁ k₂ : ℝ}
    (hk : k₁ < k₂)
    (hS : ∀ s t y, k₁ < s → SignType.sign (S.fn (s, t, y)) = SignType.sign (γ'.fn (t, y)))
    (hT : ∀ s t y, s < k₂ → SignType.sign (T.fn (s - c, t, y)) = SignType.sign (γ'.fn (t, y)))
    (hRS : ∀ s t y, s < k₂ → SignType.sign (R.fn (s, t, y)) = SignType.sign (S.fn (s, t, y)))
    (hRT : ∀ s t y, k₁ < s →
      SignType.sign (R.fn (s, t, y)) = SignType.sign (T.fn (s - c, t, y))) :
    ((TwoCell.mk (S.bordism hX hY) : (γ.bordism hX hY : X ⟶ Y) ⟶ γ'.bordism hX hY) ≫
      (TwoCell.mk (T.bordism hX hY) : (γ'.bordism hX hY : X ⟶ Y) ⟶ γ''.bordism hX hY)) =
      (show (γ.bordism hX hY : X ⟶ Y) ⟶ γ''.bordism hX hY from TwoCell.mk (R.bordism hX hY)) := by
  have hsh : IsRegularFunction fun x : ℝ × ℝ × ℝ ↦ T.fn (x.1 - c, x.2.1, x.2.2) := by
    have := isRegularFunction_shear T.regular (contDiff_const (c := (0 : ℝ))) 1 one_ne_zero (-c)
    simpa [sub_eq_add_neg] using this
  have e : lineSurface hsh a = (T.bordism hX hY).toSubmanifold.translate c :=
    lineSurface_translate T.regular hsh c (fun x ↦ by simp) a
  have hcyl : lineSurface γ'.regular.comp_snd a = (γ'.bordism hX hY).toSubmanifold.cylinder :=
    lineSurface_comp_snd γ'.regular a
  refine TwoCell.vcomp_mk ⟨c, k₁, k₂, hk, ?_, ?_, ?_, ?_⟩
  · rw [← hcyl]
    exact (agreeOn_lineSurface S.regular γ'.regular.comp_snd a (U := Ioi k₁ ×ˢ univ)
      (isOpen_Ioi.prod isOpen_univ) fun x hx y ↦ hS x.1 x.2 y hx.1).mono fun z hz ↦ ⟨hz, trivial⟩
  · rw [← e, ← hcyl]
    exact (agreeOn_lineSurface hsh γ'.regular.comp_snd a (U := Iio k₂ ×ˢ univ)
      (isOpen_Iio.prod isOpen_univ) fun x hx y ↦ hT x.1 x.2 y hx.1).mono fun z hz ↦ ⟨hz, trivial⟩
  · exact (agreeOn_lineSurface R.regular S.regular a (U := Iio k₂ ×ˢ univ)
      (isOpen_Iio.prod isOpen_univ) fun x hx y ↦ hRS x.1 x.2 y hx.1).mono fun z hz ↦ ⟨hz, trivial⟩
  · rw [← e]
    exact (agreeOn_lineSurface R.regular hsh a (U := Ioi k₁ ×ˢ univ)
      (isOpen_Ioi.prod isOpen_univ) fun x hx y ↦ hRT x.1 x.2 y hx.1).mono fun z hz ↦ ⟨hz, trivial⟩

/-- A horizontal composite read off from functions. -/
theorem isHorizComp (S : SurfaceProfile γ γ') (T : SurfaceProfile δ δ') (R : SurfaceProfile μ μ')
    (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a) (hZ : IsLineEnd Z r a) {ℓ : ℝ → ℝ}
    (hℓ : TwoBordism.IsProfile (γ.bordism hX hY) (γ'.bordism hX hY) ℓ) {η : ℝ} (hη : 0 < η)
    (hS : ∀ s t y, ℓ s - η < t → SignType.sign (S.fn (s, t, y)) = SignType.sign (q y))
    (hT : ∀ s t y, t < ℓ s + η → SignType.sign (T.fn (s, t - ℓ s, y)) = SignType.sign (q y))
    (hRS : ∀ s t y, t < ℓ s + η → SignType.sign (R.fn (s, t, y)) = SignType.sign (S.fn (s, t, y)))
    (hRT : ∀ s t y, ℓ s - η < t →
      SignType.sign (R.fn (s, t, y)) = SignType.sign (T.fn (s, t - ℓ s, y)))
    (h : (γ.bordism hX hY).comp (δ.bordism hY hZ) = μ.bordism hX hZ)
    (h' : (γ'.bordism hX hY).comp (δ'.bordism hY hZ) = μ'.bordism hX hZ) :
    (S.bordism hX hY).IsHorizComp (T.bordism hY hZ) ((R.bordism hX hZ).copy h.symm h'.symm) := by
  have hc := hℓ.contDiff.continuous
  have hU : IsOpen {x : ℝ × ℝ | ℓ x.1 - η < x.2} :=
    isOpen_lt ((hc.sub continuous_const).comp continuous_fst) continuous_snd
  have hV : IsOpen {x : ℝ × ℝ | x.2 < ℓ x.1 + η} :=
    isOpen_lt continuous_snd ((hc.add continuous_const).comp continuous_fst)
  have hsh : IsRegularFunction fun x : ℝ × ℝ × ℝ ↦ T.fn (x.1, x.2.1 - ℓ x.1, x.2.2) := by
    simpa using isRegularFunction_shear T.regular hℓ.contDiff 1 one_ne_zero 0
  have e : lineSurface hsh a = (T.bordism hY hZ).toSubmanifold.shear ℓ hℓ.contDiff :=
    lineSurface_shear T.regular hsh hℓ.contDiff (fun s t y ↦ by simp) a
  refine ⟨ℓ, hℓ, η, hη, ?_, ?_, ?_, ?_⟩
  · rw [hY.sheet_eq]
    exact (agreeOn_lineSurface S.regular hY.regular.comp_snd.comp_snd a hU
      fun x hx y ↦ hS x.1 x.2 y hx).mono fun z hz ↦ hz
  · rw [hY.sheet_eq, ← e]
    exact (agreeOn_lineSurface hsh hY.regular.comp_snd.comp_snd a hV
      fun x hx y ↦ hT x.1 x.2 y hx).mono fun z hz ↦ hz
  · rw [TwoBordism.copy_toSubmanifold]
    exact (agreeOn_lineSurface R.regular S.regular a hV
      fun x hx y ↦ hRS x.1 x.2 y hx).mono fun z hz ↦ hz
  · rw [TwoBordism.copy_toSubmanifold, ← e]
    exact (agreeOn_lineSurface R.regular hsh a hU
      fun x hx y ↦ hRT x.1 x.2 y hx).mono fun z hz ↦ hz

/-- The cell of a surface profile whiskered on the right by the bordism of a curve profile. -/
theorem mk_whiskerRight (S : SurfaceProfile γ γ') (δ : CurveProfile q r) (R : SurfaceProfile μ μ')
    (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a) (hZ : IsLineEnd Z r a) {ℓ : ℝ → ℝ}
    (hℓ : TwoBordism.IsProfile (γ.bordism hX hY) (γ'.bordism hX hY) ℓ) {η : ℝ} (hη : 0 < η)
    (hS : ∀ s t y, ℓ s - η < t → SignType.sign (S.fn (s, t, y)) = SignType.sign (q y))
    (hT : ∀ t y, t < η → SignType.sign (δ.fn (t, y)) = SignType.sign (q y))
    (hRS : ∀ s t y, t < ℓ s + η → SignType.sign (R.fn (s, t, y)) = SignType.sign (S.fn (s, t, y)))
    (hRT : ∀ s t y, ℓ s - η < t →
      SignType.sign (R.fn (s, t, y)) = SignType.sign (δ.fn (t - ℓ s, y)))
    (h : (γ.bordism hX hY).comp (δ.bordism hY hZ) = μ.bordism hX hZ)
    (h' : (γ'.bordism hX hY).comp (δ.bordism hY hZ) = μ'.bordism hX hZ) :
    whiskerRight (B := BordismPoints ε) (f := (γ.bordism hX hY : X ⟶ Y))
        (g := (γ'.bordism hX hY : X ⟶ Y)) (TwoCell.mk (S.bordism hX hY))
        (δ.bordism hY hZ : Y ⟶ Z) =
      (show ((γ.bordism hX hY : X ⟶ Y) ≫ (δ.bordism hY hZ : Y ⟶ Z)) ⟶
          ((γ'.bordism hX hY : X ⟶ Y) ≫ (δ.bordism hY hZ : Y ⟶ Z)) from
        eqToHom (C := X ⟶ Z) h ≫ TwoCell.mk (R.bordism hX hZ) ≫ eqToHom (C := X ⟶ Z) h'.symm) := by
  have := isHorizComp S (SurfaceProfile.id δ) R hX hY hZ hℓ hη hS
    (fun s t y ht ↦ hT (t - ℓ s) y (by linarith)) hRS hRT h h'
  rw [bordism_id] at this
  exact (TwoCell.hcomp_mk this).trans (TwoCell.mk_copy_comp _ _ _)

/-- The cell of a surface profile whiskered on the left by the bordism of a curve profile. -/
theorem mk_whiskerLeft (γ : CurveProfile p q) (T : SurfaceProfile δ δ') (R : SurfaceProfile μ μ')
    (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a) (hZ : IsLineEnd Z r a) {η : ℝ} (hη : 0 < η)
    (hS : ∀ t y, γ.length - η < t → SignType.sign (γ.fn (t, y)) = SignType.sign (q y))
    (hT : ∀ s t y, t < η → SignType.sign (T.fn (s, t, y)) = SignType.sign (q y))
    (hRS : ∀ s t y, t < γ.length + η →
      SignType.sign (R.fn (s, t, y)) = SignType.sign (γ.fn (t, y)))
    (hRT : ∀ s t y, γ.length - η < t →
      SignType.sign (R.fn (s, t, y)) = SignType.sign (T.fn (s, t - γ.length, y)))
    (h : (γ.bordism hX hY).comp (δ.bordism hY hZ) = μ.bordism hX hZ)
    (h' : (γ.bordism hX hY).comp (δ'.bordism hY hZ) = μ'.bordism hX hZ) :
    whiskerLeft (B := BordismPoints ε) (γ.bordism hX hY : X ⟶ Y)
        (g := (δ.bordism hY hZ : Y ⟶ Z)) (h := (δ'.bordism hY hZ : Y ⟶ Z))
        (TwoCell.mk (T.bordism hY hZ)) =
      (show ((γ.bordism hX hY : X ⟶ Y) ≫ (δ.bordism hY hZ : Y ⟶ Z)) ⟶
          ((γ.bordism hX hY : X ⟶ Y) ≫ (δ'.bordism hY hZ : Y ⟶ Z)) from
        eqToHom (C := X ⟶ Z) h ≫ TwoCell.mk (R.bordism hX hZ) ≫ eqToHom (C := X ⟶ Z) h'.symm) := by
  have := isHorizComp (SurfaceProfile.id γ) T R hX hY hZ (ℓ := fun _ ↦ γ.length)
    ⟨contDiff_const, fun _ ↦ γ.length_nonneg, 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ hη
    (fun _ t y ht ↦ hS t y ht) (fun s t y ht ↦ hT s (t - γ.length) y (by linarith)) hRS hRT h h'
  rw [bordism_id] at this
  exact (TwoCell.hcomp_mk this).trans (TwoCell.mk_copy_comp _ _ _)

/-- A surface profile turned upside down about the height `c / 2`. -/
def reverse (S : SurfaceProfile γ γ') (c : ℝ) : SurfaceProfile γ' γ where
  fn x := S.fn (c - x.1, x.2)
  regular := by
    have := isRegularFunction_shear S.regular (contDiff_const (c := (0 : ℝ))) (-1) (by norm_num) c
    simpa [neg_add_eq_sub] using this
  exists_bound := let ⟨B, hB⟩ := S.exists_bound; ⟨B, fun x hx ↦ hB (c - x.1, x.2) hx⟩
  exists_bottom := let ⟨k, hk⟩ := S.exists_top
    ⟨c - k, fun s t y hs ↦ hk (c - s) t y (by linarith)⟩
  exists_top := let ⟨k, hk⟩ := S.exists_bottom
    ⟨c - k, fun s t y hs ↦ hk (c - s) t y (by linarith)⟩
  exists_left := let ⟨δ, hδ, h⟩ := S.exists_left; ⟨δ, hδ, fun s ↦ h (c - s)⟩
  exists_right := let ⟨R, h⟩ := S.exists_right; ⟨R, fun s ↦ h (c - s)⟩

/-- Two surface profiles which interpolate give the same cell turned upside down. -/
theorem mk_reverse_eq (S T : SurfaceProfile γ γ') (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a)
    (c : ℝ)
    (hsign : ∃ R : ℝ, ∀ x : ℝ × ℝ × ℝ, R < |x.1| ∨ R < |x.2.1| ∨ R < |x.2.2| →
      SignType.sign (S.fn x) = SignType.sign (T.fn x))
    (hreg : ∀ k ∈ Icc (0 : ℝ) 1, IsRegularFunction fun x ↦ (1 - k) * S.fn x + k * T.fn x) :
    TwoCell.mk ((S.reverse c).bordism hX hY) = TwoCell.mk ((T.reverse c).bordism hX hY) := by
  obtain ⟨R, hR⟩ := hsign
  refine TwoCell.mk_eq_mk_iff.2 (isEquivalent_of_interpolation _ _ hX hY
    ⟨|R| + |c|, fun x hx ↦ hR (c - x.1, x.2) ?_⟩ fun k hk ↦ ?_)
  · rcases hx with hx | hx
    · refine Or.inl ?_
      have := abs_sub_abs_le_abs_sub x.1 c
      rw [abs_sub_comm] at this
      linarith [le_abs_self R]
    · exact Or.inr (hx.imp (lt_of_le_of_lt (by linarith [le_abs_self R, abs_nonneg c]))
        (lt_of_le_of_lt (by linarith [le_abs_self R, abs_nonneg c])))
  · have := isRegularFunction_shear (hreg k hk) (contDiff_const (c := (0 : ℝ))) (-1) (by norm_num) c
    simpa [neg_add_eq_sub, reverse] using this

/-- A surface profile with the signs of its source translated in time by an amount depending on
the height gives a sweep. -/
theorem isSweep_of_shear (S : SurfaceProfile γ γ') (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ ∞ ℓ)
    (hs : ∀ s t y, SignType.sign (S.fn (s, t + ℓ s, y)) = SignType.sign (γ.fn (t, y)))
    (hend : ∃ K d, (∀ s < -K, ℓ s = 0) ∧ ∀ s, K < s → ℓ s = d)
    (hB : ∃ B, ∀ s, |ℓ s| ≤ B) :
    TwoCell.IsSweep (X := X) (Y := Y) (K := γ.bordism hX hY) (K' := γ'.bordism hX hY)
      (TwoCell.mk (S.bordism hX hY)) := by
  set θ : ℝ × ℝ ≃ₜ ℝ × ℝ := timeShearPlane ℓ hℓ
  set E := planeProd BordismAmbient θ
  set C := (TwoBordism.id (γ.bordism hX hY)).toSubmanifold
  have e : (S.bordism hX hY).toSubmanifold = C.shear ℓ hℓ := by
    show lineSurface S.regular a = (lineCurve γ.regular a).cylinder.shear ℓ hℓ
    rw [← lineSurface_comp_snd γ.regular a]
    exact lineSurface_shear γ.regular.comp_snd S.regular hℓ hs a
  obtain ⟨K, d, hlo, hhi⟩ := hend
  obtain ⟨B, hB⟩ := hB
  have hθ : ∀ x : SurfaceAmbient, E x = (x.1, x.2.1 + ℓ x.1, x.2.2) := fun x ↦ planeProd_apply θ x
  have hθ' : ∀ x : SurfaceAmbient, E.symm x = (x.1, x.2.1 - ℓ x.1, x.2.2) := fun x ↦
    planeProd_apply θ.symm x
  refine TwoCell.isSweep_of_hasBoundary (U := S.bordism hX hY) (F := E) (G := E.symm)
    (a := fun z ↦ (z.1 + d, z.2)) (b := fun z ↦ (z.1 - d, z.2))
    (e ▸ SignedSubmanifold.isSignedMap_map _ (subset_univ _))
    (e ▸ SignedSubmanifold.isSignedMap_map_inv _ (subset_univ _))
    (fun q _ ↦ E.symm_apply_apply q) (fun q _ ↦ E.apply_symm_apply q) ?_ ?_
    ⟨0, fun _ _ _ ↦ rfl⟩
  · refine ⟨⟨-K, fun z hz ↦ ?_⟩, ⟨K, fun z hz ↦ ?_⟩, ⟨0, fun z _ _ ↦ by rw [hθ]⟩, fun R ↦
      ⟨|R| + B, fun z _ ↦ ⟨fun h ↦ ⟨?_, fun x _ ↦ ?_⟩, fun h ↦ ⟨?_, fun x _ ↦ ?_⟩⟩⟩⟩
    · rw [hθ, hlo z.1 hz.2]; simp [Prod.map]
    · rw [hθ, hhi z.1 hz.2]; simp [Prod.map]
    all_goals simp only [hθ]
    · have := abs_le.1 (hB z.1); linarith [le_abs_self R]
    · simp [add_right_comm]
    · have := abs_le.1 (hB z.1); linarith [le_abs_self R]
    · simp [add_right_comm]
  · refine ⟨⟨-K, fun z hz ↦ ?_⟩, ⟨K, fun z hz ↦ ?_⟩, ⟨0, fun z _ _ ↦ by rw [hθ']⟩, fun R ↦
      ⟨|R| + B, fun z _ ↦ ⟨fun h ↦ ⟨?_, fun x _ ↦ ?_⟩, fun h ↦ ⟨?_, fun x _ ↦ ?_⟩⟩⟩⟩
    · rw [hθ', hlo z.1 hz.2]; simp [Prod.map]
    · rw [hθ', hhi z.1 hz.2]; simp [Prod.map]
    all_goals simp only [hθ']
    · have := abs_le.1 (hB z.1); linarith [le_abs_self R]
    · simp [sub_add_eq_add_sub]
    · have := abs_le.1 (hB z.1); linarith [le_abs_self R]
    · simp [sub_add_eq_add_sub]

end SurfaceProfile

end Canon.Bord2
