import Canon.Other.Proofs.TQFT.Extended.CellUnion

/-!
# Disjoint union and composition of bordisms

Disjoint union respects vertical composition, and horizontal composition where the lengths of
the summands are equal.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {X X' Y Y' Z Z' : BordismPoints ε}

namespace MooreBordism

/-- The disjoint union of two identity bordisms is the identity of the union. -/
theorem id_disjUnion_id (X Y : BordismPoints ε) :
    (MooreBordism.id X).disjUnion (MooreBordism.id Y) = MooreBordism.id (X.disjUnion Y) :=
  MooreBordism.ext (max_self (0 : ℝ)) (pointTags.cylinder_union _ _).symm

/-- Composition distributes over disjoint union where the first two summands have equal
lengths. -/
theorem disjUnion_comp (M : MooreBordism X Y) (N : MooreBordism X' Y') (M' : MooreBordism Y Z)
    (N' : MooreBordism Y' Z') (h : M.length = N.length) :
    (M.disjUnion N).comp (M'.disjUnion N') = (M.comp M').disjUnion (N.comp N') := by
  obtain ⟨δ, hδ, hl, hr⟩ := M.comp_agreeOn_left M'
  obtain ⟨δ', hδ', hl', hr'⟩ := N.comp_agreeOn_left N'
  obtain ⟨ζ, hζ, gl, gr⟩ := (M.disjUnion N).comp_agreeOn_left (M'.disjUnion N')
  have hlen : (M.disjUnion N).length = M.length := by simp [disjUnion, h]
  refine MooreBordism.ext ?_ (eq_of_agreeOn_univ fun q _ => ?_)
  · show max M.length N.length + max M'.length N'.length =
      max (M.length + M'.length) (N.length + N'.length)
    rw [← h, max_self, max_add_add_left]
  rcases le_or_gt q.1 M.length with hq | hq
  · exact ((gl.mono inter_subset_left).trans ((pointTags.prodId.agreeOn_union hl hl').symm.mono
      inter_subset_right)) q ⟨⟨by rw [hlen]; exact show q.1 < M.length + ζ by linarith, trivial⟩,
        ⟨show q.1 < M.length + δ by linarith, trivial⟩,
        ⟨show q.1 < N.length + δ' by linarith, trivial⟩⟩
  · have e := (pointTags.prodId.agreeOn_union hr hr').symm
    rw [← h, ← Tagging.translate_union] at e
    rw [hlen] at gr
    exact ((gr.mono inter_subset_left).trans (e.mono inter_subset_right)) q
      ⟨⟨show M.length - ζ < q.1 by linarith, trivial⟩,
        ⟨show M.length - δ < q.1 by linarith, trivial⟩,
        ⟨show M.length - δ' < q.1 by linarith, trivial⟩⟩

end MooreBordism

namespace TwoBordism

variable {M N P : MooreBordism X Y} {M' N' P' : MooreBordism X' Y'}

/-- The disjoint union of two cylinders is the cylinder on the disjoint union. -/
theorem id_disjUnion_id (M : MooreBordism X Y) (M' : MooreBordism X' Y') :
    (TwoBordism.id M).disjUnion (TwoBordism.id M') = TwoBordism.id (M.disjUnion M') :=
  TwoBordism.ext (M.cylinder_disjUnion M').symm

/-- Vertical composites at a common shift exist for two pairs, and their disjoint union is a
vertical composite of the disjoint unions. -/
theorem exists_isVertComp_disjUnion (S : TwoBordism M N) (T : TwoBordism N P)
    (S' : TwoBordism M' N') (T' : TwoBordism N' P') :
    ∃ U U', IsVertComp S T U ∧ IsVertComp S' T' U' ∧
      IsVertComp (S.disjUnion S') (T.disjUnion T') (U.disjUnion U') := by
  obtain ⟨b, hb⟩ := S.exists_above
  obtain ⟨b', hb'⟩ := S'.exists_above
  obtain ⟨a, ha⟩ := T.exists_below
  obtain ⟨a', ha'⟩ := T'.exists_below
  set k₁ := max b b'
  set c := k₁ + 1 - min a a'
  have hS : AgreeOn (aboveHeight k₁) S.toSubmanifold N.toSubmanifold.cylinder :=
    hb.mono fun q (hq : k₁ < q.1) => (le_max_left b b').trans_lt hq
  have hS' : AgreeOn (aboveHeight k₁) S'.toSubmanifold N'.toSubmanifold.cylinder :=
    hb'.mono fun q (hq : k₁ < q.1) => (le_max_right b b').trans_lt hq
  have hT : AgreeOn (belowHeight (k₁ + 1)) (T.toSubmanifold.translate c)
      N.toSubmanifold.cylinder :=
    (agreeOn_translate_below ha c).mono fun q (hq : q.1 < k₁ + 1) =>
      show q.1 < a + c by linarith [min_le_left a a']
  have hT' : AgreeOn (belowHeight (k₁ + 1)) (T'.toSubmanifold.translate c)
      N'.toSubmanifold.cylinder :=
    (agreeOn_translate_below ha' c).mono fun q (hq : q.1 < k₁ + 1) =>
      show q.1 < a' + c by linarith [min_le_right a a']
  obtain ⟨U, h₁, h₂⟩ := exists_glue_heights S T (lt_add_one k₁) hS hT
  obtain ⟨U', h₁', h₂'⟩ := exists_glue_heights S' T' (lt_add_one k₁) hS' hT'
  refine ⟨U, U', ⟨c, k₁, k₁ + 1, lt_add_one k₁, hS, hT, h₁, h₂⟩,
    ⟨c, k₁, k₁ + 1, lt_add_one k₁, hS', hT', h₁', h₂'⟩,
    ⟨c, k₁, k₁ + 1, lt_add_one k₁, ?_, ?_, ?_, ?_⟩⟩
  · rw [MooreBordism.cylinder_disjUnion]
    exact (pointTags.prodId.prodId.agreeOn_union hS hS').mono fun q hq => ⟨hq, hq⟩
  · rw [MooreBordism.cylinder_disjUnion]
    show AgreeOn _ ((pointTags.prodId.prodId.union _ _).translate c) _
    rw [Tagging.translate_union]
    exact (pointTags.prodId.prodId.agreeOn_union hT hT').mono fun q hq => ⟨hq, hq⟩
  · exact (pointTags.prodId.prodId.agreeOn_union h₁ h₁').mono fun q hq => ⟨hq, hq⟩
  · show AgreeOn _ _ ((pointTags.prodId.prodId.union _ _).translate c)
    rw [Tagging.translate_union]
    exact (pointTags.prodId.prodId.agreeOn_union h₂ h₂').mono fun q hq => ⟨hq, hq⟩

variable {A A₁ : MooreBordism X Y} {B B₁ : MooreBordism Y Z} {A' A₁' : MooreBordism X' Y'}
  {B' B₁' : MooreBordism Y' Z'}

/-- Shears commute with disjoint unions. -/
theorem shear_disjUnion (S : TwoBordism M N) (T : TwoBordism M' N') {ℓ : ℝ → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) : (S.disjUnion T).toSubmanifold.shear ℓ hℓ =
      pointTags.prodId.prodId.union (S.toSubmanifold.shear ℓ hℓ) (T.toSubmanifold.shear ℓ hℓ) :=
  pointTags.transport_planeProd_union _ _ (contDiff_timeShearPlane hℓ)
    (contDiff_timeShearPlane_symm hℓ)

/-- Horizontal composites at a common profile exist for two pairs whose first bordisms have equal
lengths, and their disjoint union is a horizontal composite of the disjoint unions. -/
theorem exists_isHorizComp_disjUnion (S : TwoBordism A A₁) (T : TwoBordism B B₁)
    (S' : TwoBordism A' A₁') (T' : TwoBordism B' B₁') (h : A.length = A'.length)
    (h₁ : A₁.length = A₁'.length) :
    ∃ U U', IsHorizComp S T U ∧ IsHorizComp S' T' U' ∧
      IsHorizComp (S.disjUnion S') (T.disjUnion T')
        ((U.disjUnion U').copy (A.disjUnion_comp A' B B' h).symm
          (A₁.disjUnion_comp A₁' B₁ B₁' h₁).symm) := by
  obtain ⟨η, B₀, D₀, hη, -, hB₀, hL, hL', hp⟩ := S.exists_adapted_bound
  obtain ⟨η', B₀', D₀', hη', -, -, -, -, hp'⟩ := S'.exists_adapted_bound
  obtain ⟨k, hk, hkm, hkL, hkR⟩ := exists_plateau_profile (M := A) (M' := A₁)
    (B := max B₀ B₀') (D := max D₀ D₀') (hB₀.trans (le_max_left _ _))
    (hL.trans (le_max_left _ _)) (hL'.trans (le_max_left _ _))
  obtain ⟨δ, hδ, hδT⟩ := T.exists_leftOfCurve_shear
  obtain ⟨δ', hδ', hδT'⟩ := T'.exists_leftOfCurve_shear
  set ζ := min (min η η') (min δ δ')
  have hζ₀ : 0 < ζ := lt_min (lt_min hη hη') (lt_min hδ hδ')
  have hζ : ζ ≤ η ∧ ζ ≤ η' ∧ ζ ≤ δ ∧ ζ ≤ δ' :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hk' : IsProfile A' A₁' k := by
    obtain ⟨K, hl, hr⟩ := hk.eventually_eq
    exact ⟨hk.contDiff, hk.nonneg, K, fun s hs => h ▸ hl s hs, fun s hs => h₁ ▸ hr s hs⟩
  have hS := (hp _ (le_max_left _ _) k (fun s hs => (le_max_left _ _).trans (hkm s hs).ge)
    hkL hkR).mono (U' := rightOfCurve fun s => k s - ζ)
      fun q (hq : k q.1 - ζ < q.2.1) => show k q.1 - η < q.2.1 by linarith
  have hS' := (hp' _ (le_max_right _ _) k (fun s hs => (le_max_right _ _).trans (hkm s hs).ge)
    (h ▸ hkL) (h₁ ▸ hkR)).mono (U' := rightOfCurve fun s => k s - ζ)
      fun q (hq : k q.1 - ζ < q.2.1) => show k q.1 - η' < q.2.1 by linarith
  have hT := (hδT k hk.contDiff).mono (U' := leftOfCurve fun s => k s + ζ)
    fun q (hq : q.2.1 < k q.1 + ζ) => show q.2.1 < k q.1 + δ by linarith
  have hT' := (hδT' k hk.contDiff).mono (U' := leftOfCurve fun s => k s + ζ)
    fun q (hq : q.2.1 < k q.1 + ζ) => show q.2.1 < k q.1 + δ' by linarith
  obtain ⟨U, g₁, g₂⟩ := exists_glue_profile S T hk hζ₀ hS hT
  obtain ⟨U', g₁', g₂'⟩ := exists_glue_profile S' T' hk' hζ₀ hS' hT'
  have hkm' : IsProfile (A.disjUnion A') (A₁.disjUnion A₁') k := by
    obtain ⟨K, hl, hr⟩ := hk.eventually_eq
    exact ⟨hk.contDiff, hk.nonneg, K,
      fun s hs => by simp [MooreBordism.disjUnion, ← h, hl s hs],
      fun s hs => by simp [MooreBordism.disjUnion, ← h₁, hr s hs]⟩
  refine ⟨U, U', ⟨k, hk, ζ, hζ₀, hS, hT, g₁, g₂⟩, ⟨k, hk', ζ, hζ₀, hS', hT', g₁', g₂'⟩,
    ⟨k, hkm', ζ, hζ₀, ?_, ?_, ?_, ?_⟩⟩
  · rw [BordismPoints.sheet_disjUnion]
    exact (pointTags.prodId.prodId.agreeOn_union hS hS').mono fun q hq => ⟨hq, hq⟩
  · rw [shear_disjUnion, BordismPoints.sheet_disjUnion]
    exact (pointTags.prodId.prodId.agreeOn_union hT hT').mono fun q hq => ⟨hq, hq⟩
  · rw [copy_toSubmanifold]
    exact (pointTags.prodId.prodId.agreeOn_union g₁ g₁').mono fun q hq => ⟨hq, hq⟩
  · rw [copy_toSubmanifold, shear_disjUnion]
    exact (pointTags.prodId.prodId.agreeOn_union g₂ g₂').mono fun q hq => ⟨hq, hq⟩

end TwoBordism

namespace TwoCell

variable {M N P : MooreBordism X Y} {M' N' P' : MooreBordism X' Y'}

/-- The disjoint union of two classes is the class of the union. -/
theorem disjUnion_mk (S : TwoBordism M N) (T : TwoBordism M' N') :
    (TwoCell.mk S).disjUnion (TwoCell.mk T) = TwoCell.mk (S.disjUnion T) :=
  rfl

/-- Disjoint union respects identities. -/
theorem id_disjUnion_id (M : MooreBordism X Y) (M' : MooreBordism X' Y') :
    TwoCell.disjUnion (𝟙 M) (𝟙 M') = 𝟙 (M.disjUnion M') :=
  congrArg TwoCell.mk (TwoBordism.id_disjUnion_id M M')

/-- Disjoint union respects vertical composition. -/
theorem disjUnion_comp (x : M ⟶ N) (y : N ⟶ P) (x' : M' ⟶ N') (y' : N' ⟶ P') :
    TwoCell.disjUnion (x ≫ y) (x' ≫ y') = TwoCell.disjUnion x x' ≫ TwoCell.disjUnion y y' := by
  obtain ⟨S, rfl⟩ := TwoCell.exists_rep x
  obtain ⟨T, rfl⟩ := TwoCell.exists_rep y
  obtain ⟨S', rfl⟩ := TwoCell.exists_rep x'
  obtain ⟨T', rfl⟩ := TwoCell.exists_rep y'
  obtain ⟨U, U', hU, hU', hUU⟩ := TwoBordism.exists_isVertComp_disjUnion S T S' T'
  show ((TwoCell.mk S).vcomp (TwoCell.mk T)).disjUnion ((TwoCell.mk S').vcomp (TwoCell.mk T')) =
    ((TwoCell.mk S).disjUnion (TwoCell.mk S')).vcomp ((TwoCell.mk T).disjUnion (TwoCell.mk T'))
  simp only [disjUnion_mk, TwoCell.vcomp_mk hU, TwoCell.vcomp_mk hU', TwoCell.vcomp_mk hUU]

/-- Horizontal composition distributes over disjoint union where the first summands have equal
lengths. -/
theorem hcomp_disjUnion {A A₁ : MooreBordism X Y} {B B₁ : MooreBordism Y Z}
    {A' A₁' : MooreBordism X' Y'} {B' B₁' : MooreBordism Y' Z'} (a : A ⟶ A₁) (b : B ⟶ B₁)
    (a' : A' ⟶ A₁') (b' : B' ⟶ B₁') (h : A.length = A'.length)
    (h₁ : A₁.length = A₁'.length) :
    TwoCell.hcomp (TwoCell.disjUnion a a') (TwoCell.disjUnion b b') =
      eqToHom (A.disjUnion_comp A' B B' h) ≫
        (TwoCell.disjUnion (TwoCell.hcomp a b) (TwoCell.hcomp a' b') :
          (A.comp B).disjUnion (A'.comp B') ⟶ (A₁.comp B₁).disjUnion (A₁'.comp B₁')) ≫
        eqToHom (A₁.disjUnion_comp A₁' B₁ B₁' h₁).symm := by
  obtain ⟨S, rfl⟩ := TwoCell.exists_rep a
  obtain ⟨T, rfl⟩ := TwoCell.exists_rep b
  obtain ⟨S', rfl⟩ := TwoCell.exists_rep a'
  obtain ⟨T', rfl⟩ := TwoCell.exists_rep b'
  obtain ⟨U, U', hU, hU', hUU⟩ := TwoBordism.exists_isHorizComp_disjUnion S T S' T' h h₁
  simp only [disjUnion_mk, TwoCell.hcomp_mk hU, TwoCell.hcomp_mk hU', TwoCell.hcomp_mk hUU]
  exact mk_copy_comp _ _ _

end TwoCell

end Canon
