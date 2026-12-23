import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Line
import Canon.Other.Proofs.TQFT.Extended.Bicategory

/-!
# Bordisms given by profiles

A curve profile is a regular function of time and position which near and beyond the ends has the
signs of functions of position alone; a surface profile between two of them is a regular function
of height, time and position with their signs far below and far above. For ends on the first axis
they give Moore bordisms and 2-bordisms.

## Main definitions

* `Bord2.CurveProfile p q`, `Bord2.CurveProfile.bordism`.
* `Bord2.SurfaceProfile γ γ'`, `Bord2.SurfaceProfile.bordism`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

/-- A regular function of time and position with bounded zeros which has the signs of `p` up to
some positive time and those of `q` from shortly before its length. -/
structure CurveProfile (p q : ℝ → ℝ) where
  /-- The function of time and position. -/
  fn : ℝ × ℝ → ℝ
  /-- The length. -/
  length : ℝ
  length_nonneg : 0 ≤ length
  regular : IsRegularFunction fn
  exists_bound : ∃ B : ℝ, ∀ x, fn x = 0 → |x.2| ≤ B
  exists_collar : ∃ δ > 0, (∀ t y, t < δ → SignType.sign (fn (t, y)) = SignType.sign (p y)) ∧
    ∀ t y, length - δ < t → SignType.sign (fn (t, y)) = SignType.sign (q y)

variable {p q r : ℝ → ℝ}

/-- A regular function of height, time and position with bounded zeros which has the signs of `γ`
far below, of `γ'` far above, and of the ends early and late. -/
structure SurfaceProfile (γ γ' : CurveProfile p q) where
  /-- The function of height, time and position. -/
  fn : ℝ × ℝ × ℝ → ℝ
  regular : IsRegularFunction fn
  exists_bound : ∃ B : ℝ, ∀ x, fn x = 0 → |x.2.2| ≤ B
  exists_bottom : ∃ c : ℝ, ∀ s t y, s < c →
    SignType.sign (fn (s, t, y)) = SignType.sign (γ.fn (t, y))
  exists_top : ∃ c : ℝ, ∀ s t y, c < s →
    SignType.sign (fn (s, t, y)) = SignType.sign (γ'.fn (t, y))
  exists_left : ∃ δ > 0, ∀ s t y, t < δ → SignType.sign (fn (s, t, y)) = SignType.sign (p y)
  exists_right : ∃ R : ℝ, ∀ s t y, R < t → SignType.sign (fn (s, t, y)) = SignType.sign (q y)

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε} {a : ε}

/-- An object made of the zeros of a regular function of position, on the first axis. -/
structure IsLineEnd (X : BordismPoints ε) (p : ℝ → ℝ) (a : ε) : Prop where
  regular : IsRegularFunction p
  isCompact : IsCompact {y | p y = 0}
  eq_linePoints : linePoints regular isCompact a = X

theorem IsLineEnd.cylinder_eq (h : IsLineEnd X p a) :
    X.toSubmanifold.cylinder = lineCurve h.regular.comp_snd a := by
  rw [lineCurve_comp_snd h.regular h.isCompact a, h.eq_linePoints]

theorem IsLineEnd.sheet_eq (h : IsLineEnd X p a) :
    X.sheet = lineSurface h.regular.comp_snd.comp_snd a := by
  rw [BordismPoints.sheet, h.cylinder_eq, ← lineSurface_comp_snd]

/-- The zeros of a function in a box are compact on the line. -/
theorem isCompact_lineImage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] {f : V × ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, f x = 0 → |x.2| ≤ B)
    {K : Set V} (hK : IsCompact K) :
    IsCompact ((fun x : V × ℝ ↦ (x.1, x.2 • firstAxis)) '' ({x | f x = 0} ∩ K ×ˢ univ)) := by
  refine IsCompact.image ?_ (continuous_fst.prodMk (continuous_snd.smul continuous_const))
  refine (hK.prod (isCompact_Icc (a := -B) (b := B))).of_isClosed_subset
    ((isClosed_eq hf continuous_const).inter (hK.isClosed.prod isClosed_univ)) ?_
  exact fun x hx ↦ ⟨hx.2.1, abs_le.1 (hB x hx.1)⟩

namespace CurveProfile

variable (γ : CurveProfile p q)

/-- The Moore bordism of a curve profile between objects on the line. -/
def bordism (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a) : MooreBordism X Y where
  length := γ.length
  toSubmanifold := lineCurve γ.regular a
  length_nonneg := γ.length_nonneg
  isCompact_slab := by
    obtain ⟨B, hB⟩ := γ.exists_bound
    refine (congrArg IsCompact ?_).mp
      (isCompact_lineImage γ.regular.contDiff.continuous hB
        (isCompact_Icc (a := 0) (b := γ.length)))
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hzK, -⟩, rfl⟩
      exact ⟨(mem_lineCurve _).2 (by simpa [firstCoord_firstAxis] using hz), hzK, trivial⟩
    · rintro ⟨hx, hxK, -⟩
      obtain ⟨h1, h2⟩ := (mem_lineCurve _).1 hx
      exact ⟨(x.1, firstCoord x.2), ⟨h1, hxK, trivial⟩, Prod.ext rfl h2⟩
  exists_collar := by
    obtain ⟨δ, hδ, hp, hq⟩ := γ.exists_collar
    refine ⟨δ, hδ, ?_, ?_⟩
    · rw [hX.cylinder_eq]
      exact agreeOn_lineCurve _ _ a isOpen_Iio fun t ht y ↦ hp t y ht
    · rw [hY.cylinder_eq]
      exact agreeOn_lineCurve _ _ a isOpen_Ioi fun t ht y ↦ hq t y ht

theorem bordism_toSubmanifold (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a) :
    (γ.bordism hX hY).toSubmanifold = lineCurve γ.regular a := rfl

end CurveProfile

namespace SurfaceProfile

variable {γ γ' : CurveProfile p q}

/-- The 2-bordism of a surface profile. -/
def bordism (S : SurfaceProfile γ γ') (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a) :
    TwoBordism (γ.bordism hX hY) (γ'.bordism hX hY) where
  toSubmanifold := lineSurface S.regular a
  isCompact_inter K hK := by
    obtain ⟨B, hB⟩ := S.exists_bound
    have hf : Continuous fun x : (ℝ × ℝ) × ℝ ↦ S.fn (x.1.1, x.1.2, x.2) :=
      S.regular.contDiff.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    refine (congrArg IsCompact ?_).mp ((isCompact_lineImage hf (fun x hx ↦ hB _ hx) hK).image
      (f := fun x : (ℝ × ℝ) × BordismAmbient ↦ ((x.1.1, x.1.2, x.2) : SurfaceAmbient))
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    ext x
    constructor
    · rintro ⟨_, ⟨z, ⟨hz, hzK, -⟩, rfl⟩, rfl⟩
      exact ⟨(mem_lineSurface _).2 (by simpa [firstCoord_firstAxis] using hz), hzK⟩
    · rintro ⟨hx, hxK⟩
      obtain ⟨h1, h2⟩ := (mem_lineSurface _).1 hx
      exact ⟨((x.1, x.2.1), x.2.2), ⟨((x.1, x.2.1), firstCoord x.2.2), ⟨h1, hxK, trivial⟩,
        Prod.ext rfl h2⟩, rfl⟩
  exists_bottom := by
    obtain ⟨c, hc⟩ := S.exists_bottom
    refine ⟨c, ?_⟩
    rw [CurveProfile.bordism_toSubmanifold, ← lineSurface_comp_snd]
    exact (agreeOn_lineSurface _ _ a (U := Iio c ×ˢ univ) (isOpen_Iio.prod isOpen_univ)
      fun x hx y ↦ hc x.1 x.2 y hx.1).mono fun q hq ↦ ⟨hq.1, trivial⟩
  exists_top := by
    obtain ⟨c, hc⟩ := S.exists_top
    refine ⟨c, ?_⟩
    rw [CurveProfile.bordism_toSubmanifold, ← lineSurface_comp_snd]
    exact (agreeOn_lineSurface _ _ a (U := Ioi c ×ˢ univ) (isOpen_Ioi.prod isOpen_univ)
      fun x hx y ↦ hc x.1 x.2 y hx.1).mono fun q hq ↦ ⟨hq.1, trivial⟩
  exists_left := by
    obtain ⟨δ, hδ, h⟩ := S.exists_left
    refine ⟨δ, hδ, ?_⟩
    rw [hX.sheet_eq]
    exact (agreeOn_lineSurface _ _ a (U := univ ×ˢ Iio δ) (isOpen_univ.prod isOpen_Iio)
      fun x hx y ↦ h x.1 x.2 y hx.2).mono fun q hq ↦ ⟨trivial, hq.2.1⟩
  exists_right := by
    obtain ⟨R, h⟩ := S.exists_right
    refine ⟨R, ?_⟩
    rw [hY.sheet_eq]
    exact (agreeOn_lineSurface _ _ a (U := univ ×ˢ Ioi R) (isOpen_univ.prod isOpen_Ioi)
      fun x hx y ↦ h x.1 x.2 y hx.2).mono fun q hq ↦ ⟨trivial, hq.2.1⟩

/-- The cylinder on a curve profile. -/
def id (γ : CurveProfile p q) : SurfaceProfile γ γ where
  fn x := γ.fn x.2
  regular := γ.regular.comp_snd
  exists_bound := let ⟨B, hB⟩ := γ.exists_bound; ⟨B, fun x hx ↦ hB x.2 hx⟩
  exists_bottom := ⟨0, fun _ _ _ _ ↦ rfl⟩
  exists_top := ⟨0, fun _ _ _ _ ↦ rfl⟩
  exists_left := let ⟨δ, hδ, h, _⟩ := γ.exists_collar; ⟨δ, hδ, fun _ t y ↦ h t y⟩
  exists_right := let ⟨δ, _, _, h⟩ := γ.exists_collar; ⟨γ.length - δ, fun _ t y ↦ h t y⟩

theorem bordism_id (γ : CurveProfile p q) (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a) :
    (SurfaceProfile.id γ).bordism hX hY = TwoBordism.id (γ.bordism hX hY) :=
  TwoBordism.ext (lineSurface_comp_snd γ.regular a)

end SurfaceProfile

end Canon.Bord2
