import Canon.TangleGeneral.Higher.Proofs.Birth.CoreCharts
import Canon.TangleGeneral.Higher.Proofs.Birth.LegChoices
import Canon.TangleGeneral.Higher.Proofs.Birth.Flatten

/-!
# The margins of the scales of a leg of births

Let the simplices of a simplicial set carry families with birth charts of their members, cores and
parts of the axis, naturally.  The sizes of rows steep on the sides, the multiples steep on rows
and sides of chosen sizes and those flat enough for an open condition on the data along the axis
are margins, so each can be chosen for all families at once, the sizes before the multiples.
Margins closed upwards combine, as the larger of two allowed values is allowed by both.

## Main definitions

* `TangleGeneral.Higher.NaturalFunction`: natural functions on the simplices.
* `TangleGeneral.Higher.SteepSetting`: families, cores and parts of the axis.
* `TangleGeneral.Higher.SteepSetting.sideMargins`, `steepMargins`: the steep sizes and multiples.
* `TangleGeneral.Higher.flatEnoughMargins`: the multiples which are flat enough.
* `TangleGeneral.SmoothMargins.andAbove`: margins closed upwards combined.

## Main results

* `TangleGeneral.Higher.SteepSetting.isUpperSet_hasSteep`, `isUpperSet_flatEnoughMargins`.
-/

open CategoryTheory Opposite Set Filter HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

/-- **Two margins closed upwards combined.** -/
def SmoothMargins.andAbove {X : SSet.{0}} (R R' : SmoothMargins X ℝ)
    (hR : ∀ ⦃L⦄ (x : X.obj L) s, IsUpperSet {r | R.Allows x s r})
    (hR' : ∀ ⦃L⦄ (x : X.obj L) s, IsUpperSet {r | R'.Allows x s r}) : SmoothMargins X ℝ where
  Allows _ x s r := R.Allows x s r ∧ R'.Allows x s r
  map_iff _ _ f x s r := and_congr (R.map_iff f x s r) (R'.map_iff f x s r)
  isOpen _ x := (R.isOpen x).inter (R'.isOpen x)
  convex _ x s := (R.convex x s).inter (R'.convex x s)
  exists_allows _ x s := by
    obtain ⟨r, hr⟩ := R.exists_allows x s
    obtain ⟨r', hr'⟩ := R'.exists_allows x s
    exact ⟨max r r', hR x s (le_max_left r r') hr, hR' x s (le_max_right r r') hr'⟩

namespace Higher

variable {X : SSet.{0}}

/-- A continuous function at the points of the extended simplices, natural in the simplices. -/
structure NaturalFunction (X : SSet.{0}) where
  /-- The values. -/
  value : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → C(ExtSimplex L.unop.len, ℝ)
  /-- They pull back. -/
  value_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len),
    value (X.map f x) s = value x (ExtSimplex.map f.unop.toOrderHom s)

/-- The chosen values of margins. -/
def NaturalFunction.choice (R : SmoothMargins X ℝ) : NaturalFunction X where
  value _ x := ⟨R.choice x, ExtSimplex.IsSmooth.continuous (R.isSmooth_choice x)⟩
  value_map _ _ f x s := R.choice_map f x s

variable {k n : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}

/-- **Families with birth charts of their members, cores and parts of the axis**, natural in the
simplices; the cores meet the families compactly near each parameter. -/
structure SteepSetting (p : Fin (n + 1)) (X : SSet.{0}) (K : Fin (k + (n + 1)) → ℕ) where
  /-- The families. -/
  family : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → PBordSimplex 0 (n + 1) (k + (n + 1)) K L.unop.len
  /-- They pull back. -/
  family_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L),
    (family (X.map f x)).M = Total.map f.unop.toOrderHom ⁻¹' (family x).M
  /-- Their members have birth charts. -/
  hasMemberCharts : ∀ ⦃L⦄ (x : X.obj L), HasMemberCharts (family x) p
  /-- The cores. -/
  core : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L →
    Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len)
  /-- The cores pull back. -/
  core_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L),
    core (X.map f x) = (fun q ↦ (q.1, ExtSimplex.map f.unop.toOrderHom q.2)) ⁻¹' core x
  /-- The cores meet the families compactly near each parameter. -/
  isCompact_core : ∀ ⦃L⦄ (x : X.obj L) (s : ExtSimplex L.unop.len),
    ∃ O ∈ 𝓝 s, IsCompact ((family x).M ∩ Prod.snd ⁻¹' (core x ∩ univ ×ˢ O))
  /-- The start of the part of the axis. -/
  lo : NaturalFunction X
  /-- The end of the part of the axis. -/
  hi : NaturalFunction X
  /-- The width of the window. -/
  width : NaturalFunction X
  /-- It is not negative. -/
  width_nonneg : ∀ ⦃L⦄ (x : X.obj L) s, 0 ≤ width.value x s

namespace SteepSetting

variable (S : SteepSetting p X K) (eps d ρ : NaturalFunction X)

/-- A chart around the core has steep sides over no width. -/
def HasSides {L : SimplexCategoryᵒᵖ} (x : X.obj L) (s : ExtSimplex L.unop.len) (r : ℝ) : Prop :=
  0 < r ∧ HasCoreChart p (S.family x) (S.core x) s
    (IsSideSteep p (S.lo.value x s) (S.hi.value x s) 0 (eps.value x s) r 0)

/-- A chart around the core has rows and sides steep over the width. -/
def HasSteep {L : SimplexCategoryᵒᵖ} (x : X.obj L) (s : ExtSimplex L.unop.len) (Λ : ℝ) : Prop :=
  HasCoreChart p (S.family x) (S.core x) s fun f ↦
    IsRowSteep p (S.lo.value x s) (S.hi.value x s) (S.width.value x s) (d.value x s) Λ f ∧
      IsSideSteep p (S.lo.value x s) (S.hi.value x s) (S.width.value x s) (eps.value x s)
        (ρ.value x s) Λ f

/-- **The sizes of the rows steep on the sides, as margins.** -/
def sideMargins (heps : ∀ ⦃L⦄ (x : X.obj L) s, 0 < eps.value x s) : SmoothMargins X ℝ where
  Allows _ x s r := S.HasSides eps x s r
  map_iff _ _ f x s r := and_congr_right fun _ ↦ by
    rw [S.core_map, S.lo.value_map, S.hi.value_map, eps.value_map]
    exact hasCoreChart_preimage_iff _ (S.family_map f x) s
  isOpen L x := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_setOf_hasCoreChart (V := ℝ) (C := fun s r ↦
        IsSideSteep p (S.lo.value x s) (S.hi.value x s) 0 (eps.value x s) r 0)
      (S.isCompact_core x) fun F hF hA ↦
      ((isOpen_setOf_isSideSteep (p := p)
        (F := fun q : (Fin (n + 1) → ℝ) × ExtSimplex L.unop.len ↦ F (q.1, q.2.1))
        (Canon.Bordism.IsSmoothAlongFibres.of_contDiff_param (g := F) hF continuous_subtype_val
          univ) (S.lo.value x).continuous
        (S.hi.value x).continuous (W := fun _ ↦ 0) continuous_const
        (eps.value x).continuous
        (fun s ↦ hF.comp (contDiff_id.prodMk (contDiff_const (c := s.1))))).preimage
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const) :
            Continuous fun q : ExtSimplex L.unop.len × ℝ ↦ (q.1, q.2, (0 : ℝ)))))
  convex L x s := OrdConnected.convex ⟨fun a ha b hb c hc ↦
    ⟨ha.1.trans_le hc.1, hb.2.mono fun f _ _ h ↦
      IsSteepSides.anti h (ha.1.trans_le hc.1).le hb.1 hc.2⟩⟩
  exists_allows L x s := by
    obtain ⟨dom, φ, F, sh, hc⟩ := S.hasMemberCharts x s
    let o : ExtSimplex 0 := ExtSimplex.vertex 0
    obtain ⟨r, hr, h⟩ := exists_isSteepSides_zero (p := p)
      (F := fun q : (Fin (n + 1) → ℝ) × Unit ↦ F (q.1, o.1))
      (isSmoothAlongFibres_const_slice
        (hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)))
      (fun _ ↦ hc.isAxisFunction o.1) (lo := fun _ ↦ S.lo.value x s)
      (hi := fun _ ↦ S.hi.value x s) (δ := fun _ ↦ eps.value x s) (s := ()) (heps x s)
    exact ⟨r, hr, univ, dom, φ, F, sh, isOpen_univ, by simpa using hc, fun _ _ _ ↦ trivial, h⟩

/-- Steep multiples are closed upwards. -/
theorem isUpperSet_hasSteep {L : SimplexCategoryᵒᵖ} (x : X.obj L) (s : ExtSimplex L.unop.len) :
    IsUpperSet {Λ | S.HasSteep eps d ρ x s Λ} := fun Λ Λ' hle h ↦ by
  simp only [mem_ofPred_eq, HasSteep] at h ⊢
  refine HasCoreChart.mono h fun f hf hA hf' ↦ ?_
  exact ⟨IsSteepRows.mono (isSmoothAlongFibres_const_slice hf) (fun _ ↦ hA) hf'.1 hle,
    IsSteepSides.mono hf'.2 (S.width_nonneg x s) (by linarith [hf'.1.1]) hle⟩

variable (hd : ∀ ⦃L⦄ (x : X.obj L) s, 0 < d.value x s)
  (hρ : ∀ ⦃L⦄ (x : X.obj L) s, S.HasSides eps x s (ρ.value x s))

/-- **The multiples steep on rows and sides, as margins**, once the rows are narrow enough. -/
def steepMargins : SmoothMargins X ℝ where
  Allows _ x s Λ := S.HasSteep eps d ρ x s Λ
  map_iff _ _ f x s Λ := by
    simp only [HasSteep]
    rw [S.core_map, S.lo.value_map, S.hi.value_map, S.width.value_map, eps.value_map, d.value_map,
      ρ.value_map]
    exact hasCoreChart_preimage_iff _ (S.family_map f x) s
  isOpen L x := by
    simp only [HasSteep]
    refine isOpen_setOf_hasCoreChart (V := ℝ) (C := fun s Λ f ↦
      IsRowSteep p (S.lo.value x s) (S.hi.value x s) (S.width.value x s) (d.value x s) Λ f ∧
        IsSideSteep p (S.lo.value x s) (S.hi.value x s) (S.width.value x s) (eps.value x s)
          (ρ.value x s) Λ f) (S.isCompact_core x) fun F hF hA ↦ ?_
    have hsm : Canon.Bordism.IsSmoothAlongFibres
        (fun q : (Fin (n + 1) → ℝ) × ExtSimplex L.unop.len ↦ F (q.1, q.2.1)) univ :=
      Canon.Bordism.IsSmoothAlongFibres.of_contDiff_param (g := F) hF continuous_subtype_val univ
    have hsl : ∀ s : ExtSimplex L.unop.len, ContDiff ℝ ∞ fun u ↦ F (u, s.1) := fun s ↦
      hF.comp (contDiff_id.prodMk contDiff_const)
    exact (isOpen_setOf_isRowSteep (p := p) hsm (S.lo.value x).continuous
      (S.hi.value x).continuous (S.width.value x).continuous (d.value x).continuous hsl).inter
      ((isOpen_setOf_isSideSteep (p := p) hsm (S.lo.value x).continuous
        (S.hi.value x).continuous (S.width.value x).continuous (eps.value x).continuous
        hsl).preimage
        (continuous_fst.prodMk (((ρ.value x).continuous.comp continuous_fst).prodMk
          continuous_snd) :
            Continuous fun q : ExtSimplex L.unop.len × ℝ ↦ (q.1, ρ.value x q.1, q.2)))
  convex L x s := OrdConnected.convex (S.isUpperSet_hasSteep eps d ρ x s).ordConnected
  exists_allows L x s := by
    obtain ⟨W₀, dom, φ, F, sh, hW₀, hc, hZ, hsides⟩ := (hρ x s).2
    let o : ExtSimplex 0 := ExtSimplex.vertex 0
    have hf : ContDiff ℝ ∞ fun u ↦ F (u, o.1) :=
      hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨Λ₁, h₁⟩ := exists_isSteepRows (p := p) (isSmoothAlongFibres_const_slice hf)
      (fun _ ↦ hc.isAxisFunction o.1) (lo := fun _ ↦ S.lo.value x s)
      (hi := fun _ ↦ S.hi.value x s) (W := fun _ ↦ S.width.value x s)
      (δ := fun _ ↦ d.value x s) (s := ()) (hd x s)
    obtain ⟨Λ₂, hΛ₂, h₂⟩ := IsSteepSides.exists_width (W := fun _ ↦ S.width.value x s)
      (isSmoothAlongFibres_const_slice hf) hsides
    exact ⟨max Λ₁ Λ₂, W₀, dom, φ, F, sh, hW₀, hc, hZ,
      IsSteepRows.mono (isSmoothAlongFibres_const_slice hf) (fun _ ↦ hc.isAxisFunction o.1) h₁
        (le_max_left _ _),
      IsSteepSides.mono h₂ (S.width_nonneg x s) (by linarith) (le_max_right _ _)⟩

end SteepSetting

variable (U : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → Set ((ExtSimplex L.unop.len × ℝ) × ℝ))
  (lo hi b : NaturalFunction X)
  (hU : ∀ ⦃L⦄ (x : X.obj L), IsOpen (U x))
  (hmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len)
    (z c : ℝ), ((s, z), c) ∈ U (X.map f x) ↔ ((ExtSimplex.map f.unop.toOrderHom s, z), c) ∈ U x)
  (h₀ : ∀ ⦃L⦄ (x : X.obj L) s, ∀ z ∈ uIcc (lo.value x s) (hi.value x s), ((s, z), 0) ∈ U x)

/-- **The multiples flat enough for an open natural condition along the axis, as margins.** -/
def flatEnoughMargins : SmoothMargins X ℝ where
  Allows _ x s Λ := IsFlatEnough (U x) (lo.value x) (hi.value x) (b.value x) s Λ
  map_iff _ _ f x s Λ := by
    simp only [IsFlatEnough, lo.value_map, hi.value_map, b.value_map, hmap]
  isOpen _ x := isOpen_setOf_isFlatEnough (hU x) (lo.value x).continuous (hi.value x).continuous
    (b.value x).continuous
  convex _ _ s := convex_setOf_isFlatEnough s
  exists_allows _ x s := exists_isFlatEnough (hU x) (h₀ x s)

/-- They are closed upwards. -/
theorem isUpperSet_flatEnoughMargins {L : SimplexCategoryᵒᵖ} (x : X.obj L)
    (s : ExtSimplex L.unop.len) :
    IsUpperSet {Λ | (flatEnoughMargins U lo hi b hU hmap h₀).Allows x s Λ} :=
  fun _ _ hle h ↦ IsFlatEnough.mono h hle

end Higher

end TangleGeneral
