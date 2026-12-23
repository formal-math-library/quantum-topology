import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossRoom
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossStage
import Canon.TangleGeneral.Higher.Proofs.Birth.DataMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenMiddle
import Canon.TangleGeneral.Higher.Proofs.Birth.FormMember
import Canon.TangleGeneral.Higher.Proofs.Birth.StarKeep

/-!
# Contracting across the axis keeps the part at the births

A member contracted across its axis has the contracted chart, whose points, velocities and second
and third derivatives on the axis are those of the member, and whose marks there are those of the
member.  Its fold is that of the member in the new boxes, with the same values.  So in the boxes
at the end of the squeeze of a star fold the contracted families are formed stars, and they are
new in the middle exactly when the squeezed families are.

## Main results

* `TangleGeneral.Higher.IsBirthChart.acrossMember`: the chart of a contracted member.
* `TangleGeneral.Higher.foldPoints_acrossSet_iff`, `foldSet_acrossSet_eq`,
  `foldValue_acrossSet_eq`: its fold.
* `TangleGeneral.Higher.hasBirthForm_acrossFamily`, `acrossFamily_mem_birthPart`: **the form and
  the part are kept.**
* `TangleGeneral.Higher.new_middle_acrossFamily_iff`: **so is being new in the middle.**
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle
open Canon.Bordism (fibreDeriv)
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}

namespace IsBirthChart

variable {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
  {t X : ℝ} {w : Fin (l + 1) → ℝ} (hX : (Pi.single p X, w) ∈ dom)
include h hX

/-- The points of the axis stay. -/
theorem acrossPath_single : acrossPath p φ F t (Pi.single p X, w) = φ (Pi.single p X, w) := by
  have hb : axisBlow p (fun r ↦ horizontal k n (φ r)) (Pi.single p X, w, t) = 0 := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [axisBlow_zero]
    · simp [axisBlow_of_ne p ht]
  rw [acrossPath, hb, add_zero, h.eq_snoc hX,
    show acrossHeight p F t (Pi.single p X, w) = F (Pi.single p X, w) from
      congrFun (axisRestriction_acrossHeight h.contDiff_height t w) X]
  simp

/-- **The velocities on the axis stay.** -/
theorem fderiv_acrossPath_single :
    fderiv ℝ (fun y ↦ acrossPath p φ F t (y, w)) (Pi.single p X) =
      fderiv ℝ (fun y ↦ φ (y, w)) (Pi.single p X) := by
  have hq : ((Pi.single p X : Fin (n + 1) → ℝ), w, t) ∈ blowDom p dom :=
    ⟨by simpa using hX, by simpa using hX⟩
  have hd := h.differentiableAt_acrossPath hq
  have hd₀ := (h.contDiffAt_slice hX).differentiableAt (by simp)
  have haxis : ∀ v : Fin (n + 1) → ℝ, v p = 0 →
      fderiv ℝ (fun y ↦ acrossPath p φ F t (y, w)) (Pi.single p X) v =
        fderiv ℝ (fun y ↦ φ (y, w)) (Pi.single p X) v := fun v hv ↦ by
    refine eq_of_horizontal_eq ?_ ?_
    · simpa using h.horizontal_fderiv_acrossPath hq hv
    · rw [h.fderiv_coord hX _ (fun y hy ↦ h.last_eq _ hy) v, (h.isAxisFunction w).axis _ _ hv]
      refine (DFunLike.congr_fun (((hasFDerivAt_pi'.1 hd.hasFDerivAt (Fin.last (k + n))).unique
        ((((contDiff_acrossHeight (p := p) h.contDiff_height (t := fun _ : Fin (n + 1) → ℝ ↦ t)
          (r := fun y ↦ (y, w)) contDiff_const
          (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
            (Pi.single p X)).hasFDerivAt).congr_of_eventuallyEq
              (.of_forall fun y ↦ by simp [acrossPath])))) v).trans ?_
      exact (isAxisFunction_acrossHeight h.contDiff_height h.isAxisFunction t w).axis _ _ hv
  have hline : fderiv ℝ (fun y ↦ acrossPath p φ F t (y, w)) (Pi.single p X) (Pi.single p 1) =
      fderiv ℝ (fun y ↦ φ (y, w)) (Pi.single p X) (Pi.single p 1) := by
    have hl : HasDerivAt (fun Y : ℝ ↦ (Pi.single p Y : Fin (n + 1) → ℝ))
        (Pi.single p 1) X := by
      have := (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt
        (x := X) |>.hasDerivAt
      exact this
    refine (hd.hasFDerivAt.comp_hasDerivAt X hl).unique
      ((hd₀.hasFDerivAt.comp_hasDerivAt X hl).congr_of_eventuallyEq ?_)
    filter_upwards [hl.continuousAt.eventually (h.eventually_mem hX)] with Y hY
    exact h.acrossPath_single hY
  ext v : 1
  rw [← single_add_axisCross p v, map_add, map_add, haxis _ (axisCross_self p v),
    show (Pi.single p (v p) : Fin (n + 1) → ℝ) = v p • Pi.single p 1 by
      rw [← Pi.single_smul', smul_eq_mul, mul_one],
    map_smul, map_smul, hline]

end IsBirthChart

section Member

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ i, IntSimplex (K' i) l}
  {T : (Fin (l + 1) → ℝ) → ℝ} {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
  (hn : 1 ≤ n)

/-- The coordinates of a member contracted into new boxes. -/
abbrev acrossMemberDom (p : Fin (n + 1)) (J : ∀ i, IntSimplex (K' i) l) (s : ExtSimplex l)
    (t : ℝ) (D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)))
    (ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ)
    (G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ) : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)) :=
  acrossDom p D (fun _ ↦ t) ∩ {q | (acrossPath p ψ G t q, s) ∈ boxFamily J}

variable {s : ExtSimplex l} {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)

include hn g in
/-- **The chart of a contracted member.** -/
theorem IsBirthChart.acrossMember :
    IsBirthChart (l := 0) p (memberOverPoint (acrossSet p σ.M T J) s)
      (acrossMemberDom p J s (T s.1) D ψ G) (fun q ↦ acrossPath p ψ G (T s.1) q)
      (fun q ↦ acrossHeight p G (T s.1) q) sg := by
  let V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin 1 → ℝ)) :=
    (fun z ↦ euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), z.1)) ⁻¹'
      {v | (fun j ↦ v (Sum.inr j), s) ∈ boxFamily J}
  have hV : IsOpen V := (isOpen_setOf_mem_boxFamily 0 J s).preimage
    ((euclid 0 (k + (n + 1))).continuous.comp (continuous_const.prodMk continuous_fst))
  have hVe : ∀ (y : Fin (k + (n + 1)) → ℝ) (w : Fin 1 → ℝ),
      (y, w) ∈ V ↔ (y, s) ∈ boxFamily J := fun y w ↦ Iff.rfl
  let M₀ : Set (Total 0 (k + (n + 1)) 0) := {y | ∃ u, (u, y.2.2.1) ∈ acrossDom p D (fun _ ↦ T s.1) ∧
    acrossPath p ψ G (T s.1) (u, y.2.2.1) = y.2.1}
  have h₀ := (g.across (M' := M₀) hn (contDiff_const (c := T s.1)) fun y o ↦ Iff.rfl).inter_open hV
  refine { h₀ with mem_iff := fun y o ↦ Iff.trans ?_ (h₀.mem_iff y o) }
  obtain rfl : o = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  constructor
  · intro hz
    obtain ⟨M, dom, φ, F, sh, hM, h, x, hx, he⟩ := exists_isBirthChart_acrossPath hn hz
    obtain ⟨x', hx', he', -⟩ := h.exists_acrossPath_member hn hM g hx
    exact ⟨⟨x', hx', he'.trans he⟩, (hVe _ _).2 hz.1⟩
  · rintro ⟨⟨x, hx, he⟩, hy⟩
    exact ⟨(hVe _ _).1 hy, D, ψ, G, sg, g, x, hx, he⟩

include hn g in
/-- **The source of a point of the axis is the point.** -/
theorem IsBirthChart.acrossSource_single {Y : ℝ}
    (hY : ((Pi.single p Y : Fin (n + 1) → ℝ), pointParam) ∈ D)
    (hz : ((0 : Fin 0 → ℝ), ψ (Pi.single p Y, pointParam), s) ∈ acrossSet p σ.M T J) :
    acrossSource p σ.M T ((0 : Fin 0 → ℝ), ψ (Pi.single p Y, pointParam), s) =
      ψ (Pi.single p Y, pointParam) := by
  obtain ⟨M, dom, φ, F, sh, hM, h, x, hx, hxe⟩ := exists_isBirthChart_acrossPath hn hz
  obtain ⟨x', hx', he', hs'⟩ := h.exists_acrossPath_member hn hM g hx
  obtain rfl : x' = Pi.single p Y :=
    g.eq_of_acrossPath_eq hn hx' ⟨by simpa using hY, by simpa using hY⟩
      ((he'.trans hxe).trans (g.acrossPath_single hY).symm)
  rw [acrossSource_eq hn hz h hM hx hxe, ← hs', axisScale_single]

variable (hν : ν.M = acrossSet p σ.M T J)
include hn hν

/-- The contracted members have charts. -/
theorem hasMemberCharts_acrossSet (hc : HasMemberCharts σ p) : HasMemberCharts ν p := fun s ↦ by
  obtain ⟨D, ψ, G, sg, g⟩ := hc s
  exact ⟨_, _, _, _, by rw [hν]; exact g.acrossMember hn⟩

/-- **The fold of a contracted member** is the part of the fold in the new boxes. -/
theorem foldPoints_acrossSet_iff (hc : HasMemberCharts σ p) {Y : ℝ}
    {y : Fin (k + (n + 1)) → ℝ} :
    y ∈ foldPoints ν (Y, s) ↔ y ∈ foldPoints σ (Y, s) ∧ (y, s) ∈ boxFamily J := by
  obtain ⟨D, ψ, G, sg, g⟩ := hc s
  have g' := g.acrossMember (J := J) (T := T) hn
  rw [← hν] at g'
  rw [mem_foldPoints_iff hn g', mem_foldPoints_iff hn g]
  constructor
  · rintro ⟨⟨hx, hb⟩, e⟩
    have hY : ((Pi.single p Y : Fin (n + 1) → ℝ), pointParam) ∈ D := by simpa using hx.1
    rw [g.acrossPath_single hY] at e
    change (acrossPath p ψ G (T s.1) (Pi.single p Y, pointParam), s) ∈ boxFamily J at hb
    rw [g.acrossPath_single hY, e] at hb
    exact ⟨⟨hY, e⟩, hb⟩
  · rintro ⟨⟨hY, e⟩, hb⟩
    refine ⟨⟨⟨by simpa using hY, by simpa using hY⟩, ?_⟩, (g.acrossPath_single hY).trans e⟩
    show (acrossPath p ψ G (T s.1) (Pi.single p Y, pointParam), s) ∈ boxFamily J
    rwa [g.acrossPath_single hY, e]

variable {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
  (hM : τ.M = σ.M ∩ Prod.snd ⁻¹' boxFamily J)

include hM in
/-- It is the fold of the family cut down to them. -/
theorem foldPoints_acrossSet_eq (hc : HasMemberCharts σ p) (z : ℝ × ExtSimplex l) :
    foldPoints ν z = foldPoints τ z := by
  ext y
  refine (foldPoints_acrossSet_iff hn hν hc (s := z.2) (Y := z.1)).trans ?_
  constructor
  · rintro ⟨⟨hy, hf, hX⟩, hb⟩
    exact ⟨hM.ge ⟨hy, hb⟩, by rwa [IsFoldTangent, hM, verticalSpace_inter_box σ.M J
      (x := ((0 : Fin 0 → ℝ), y, z.2)) hb], hX⟩
  · rintro ⟨hy, hf, hX⟩
    obtain ⟨hy', hb⟩ := hM.le hy
    exact ⟨⟨hy', by rwa [IsFoldTangent, hM, verticalSpace_inter_box σ.M J
      (x := ((0 : Fin 0 → ℝ), y, z.2)) hb] at hf, hX⟩, hb⟩

include hM in
/-- The fold sets are equal. -/
theorem foldSet_acrossSet_eq (hc : HasMemberCharts σ p) : foldSet ν = foldSet τ := by
  funext t
  simp only [foldSet, foldPoints_acrossSet_eq hn hν hM hc]

include hM in
/-- **The values on the fold are those of the family cut down.** -/
theorem foldValue_acrossSet_eq (hc : HasMemberCharts σ p) (hI : τ.I = ν.I) :
    foldValue ν = foldValue τ := by
  funext z
  have hs := foldSet_acrossSet_eq hn hν hM hc
  by_cases hz : z.1 ∈ foldSet ν z.2
  · have hz' : z.1 ∈ foldSet τ z.2 := hs ▸ hz
    simp only [foldValue, dif_pos hz, dif_pos hz']
    refine congrArg (fun y : Fin (k + (n + 1)) → ℝ ↦ y (Fin.last (k + n))) ?_
    simp only [Set.Nonempty.some, foldPoints_acrossSet_eq hn hν hM hc]
  · have hz' : z.1 ∉ foldSet τ z.2 := hs ▸ hz
    simp only [foldValue, dif_neg hz, dif_neg hz', hI]

end Member

section Family

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {J : ∀ i, IntSimplex (K i) l} {T : (Fin (l + 1) → ℝ) → ℝ} (hn : 1 ≤ n)
  (hroom : IsAcrossRoom p σ.toPBordSimplex J) (hT : ContDiff ℝ ∞ T)
  (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
  (hcut : HasAcrossCuts p σ.toPBordSimplex T J) (hmiss : MissesVertical p σ T J)

/-- **The marks on the axis of a contracted member are those of the member.** -/
theorem exists_label_acrossFamily {s : ExtSimplex l} {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg) {Y : ℝ}
    (hY : ((Pi.single p Y : Fin (n + 1) → ℝ), pointParam) ∈ D) {z}
    (hz : (simplexMembers (acrossFamily hn hroom hT hT01 hcut hmiss) s).label
      ((0 : ℕ → ℝ), ψ (Pi.single p Y, pointParam)) = some z) :
    ∃ z₀, (simplexMembers σ s).label ((0 : ℕ → ℝ), ψ (Pi.single p Y, pointParam)) = some z₀ ∧
      z.1.1.2 = z₀.1.1.2 := by
  let μ := acrossFamily hn hroom hT hT01 hcut hmiss
  let e : Canon.Bordism.Ambient (k + (n + 1)) := ((0 : ℕ → ℝ), ψ (Pi.single p Y, pointParam))
  have he : e ∈ (simplexMembers μ s).base.union :=
    by_contra fun he ↦ by simp [μ, e, Continuous.label_simplexMembers_of_notMem _ he] at hz
  have he₀ : e ∈ (simplexMembers σ s).base.union :=
    (mem_union_simplexMembers_iff σ).2 ⟨rfl, (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hY, rfl⟩⟩
  rw [Continuous.label_simplexMembers_of_mem μ he, Option.some.injEq] at hz
  refine ⟨_, Continuous.label_simplexMembers_of_mem σ he₀, ?_⟩
  subst hz
  refine (congrArg Prod.snd (value_acrossLabelled hn hroom hT
    (ν := acrossBordism hroom hn hT hT01 hcut) rfl hmiss
      ⟨(toEuclid (k + (n + 1)) e, s), (mem_union_stableTuple.1 he).2⟩)).trans
    (congrArg (fun w ↦ (w : Labels.PathSpace _).1.1.2) (σ.label_congr ?_))
  have hsrc := g.acrossSource_single hn hY
    (((mem_union_simplexMembers_iff μ).1 he).2 :
      ((0 : Fin 0 → ℝ), ψ (Pi.single p Y, pointParam), s) ∈ acrossSet p σ.M T J)
  refine Prod.ext ?_ rfl
  show euclid 0 _ ((0 : Fin 0 → ℝ), acrossSource p σ.M T _) = toEuclid (k + (n + 1)) e
  rw [show (familyPoint (acrossBordism hroom hn hT hT01 hcut)
      ⟨(toEuclid (k + (n + 1)) e, s), (mem_union_stableTuple.1 he).2⟩).1 =
      ((0 : Fin 0 → ℝ), ψ (Pi.single p Y, pointParam), s) from Prod.ext (Subsingleton.elim _ _) rfl,
    hsrc]
  refine PiLp.ext fun i ↦ ?_
  rcases i with i | i
  · exact i.elim0
  · rfl

variable {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- **The contracted members have the form** on their boxes. -/
theorem hasBirthForm_acrossFamily (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    {s : ExtSimplex l}
    (hform : ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧
      HasMemberAxisData p Q (simplexMembers σ s) dom φ F) :
    HasBirthForm p Q (simplexMembers (acrossFamily hn hroom hT hT01 hcut hmiss) s) := by
  obtain ⟨D, ψ, G, sg, g, hdata⟩ := hform
  have g' := g.acrossMember (J := J) (T := T) hn
  refine hasBirthForm_of_memberChart (σ := acrossFamily hn hroom hT hT01 hcut hmiss) hπ g'
    fun Y hY z hz ↦ ?_
  have hY₀ : ((Pi.single p Y : Fin (n + 1) → ℝ), pointParam) ∈ D := by simpa using hY.1.1
  rw [g.acrossPath_single hY₀] at hz
  obtain ⟨z₀, hz₀, hmark⟩ :=
    exists_label_acrossFamily hn hroom hT hT01 hcut hmiss g hY₀ hz
  have hV : sheetVelocity (fun q ↦ acrossPath p ψ G (T s.1) q) (Pi.single p Y, pointParam) =
      sheetVelocity ψ (Pi.single p Y, pointParam) := by
    rw [g'.sheetVelocity_eq_fderiv hY, g.sheetVelocity_eq_fderiv hY₀]
    exact g.fderiv_acrossPath_single hY₀
  have hH : fderiv ℝ (fderiv ℝ fun y ↦ acrossHeight p G (T s.1) (y, pointParam)) (Pi.single p Y) =
      fderiv ℝ (fderiv ℝ fun y ↦ G (y, pointParam)) (Pi.single p Y) := by
    ext u v
    exact hessian_acrossHeight g.contDiff_height g.isAxisFunction _ _ _ u v
  intro M hM c hc
  rw [hmark, hV] at hM ⊢
  rw [axisRestriction_acrossHeight g.contDiff_height] at hc
  simp only [axisJet, axisRestriction_acrossHeight g.contDiff_height, hH]
  exact hdata Y hY₀ z₀ hz₀ M hM c hc

/-- **So they have the form near the centred box.** -/
theorem hasBirthFormNear_acrossFamily (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    {s : ExtSimplex l}
    (hform : ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧
      HasMemberAxisData p Q (simplexMembers σ s) dom φ F) :
    HasBirthFormNear p Q (simplexMembers (acrossFamily hn hroom hT hT01 hcut hmiss) s) :=
  hasBirthFormNear_of_hasBirthForm _ s
    (hasBirthForm_acrossFamily hn hroom hT hT01 hcut hmiss hπ hform)

end Family

section Squeezed

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {T : (Fin (l + 1) → ℝ) → ℝ} (C : FoldStar σ.toPBordSimplex) (hn : 1 ≤ n)
  (hc : HasMemberCharts σ.toPBordSimplex p)
  (hroom : IsAcrossRoom p σ.toPBordSimplex (squeezedEnd σ C)) (hT : ContDiff ℝ ∞ T)
  (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
  (hcut : HasAcrossCuts p σ.toPBordSimplex T (squeezedEnd σ C))
  (hmiss : MissesVertical p σ T (squeezedEnd σ C))

include hc in
/-- The squeezed family has charts. -/
theorem hasMemberCharts_squeezedFamily : HasMemberCharts
    (squeezeFold σ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1).toPBordSimplex p :=
  hasMemberCharts_acrossSet (σ := σ.toPBordSimplex) (J := squeezedEnd σ C) (T := fun _ ↦ 1) hn
    ((isAcrossRoom_squeezed hn hc C).acrossSet_of_eq_one hn fun _ ↦ rfl).symm hc

include hc in
/-- **A contracted star is a star.** -/
theorem isStarMember_acrossFamily (s : ExtSimplex l) :
    IsStarMember (simplexMembers (acrossFamily hn hroom hT hT01 hcut hmiss) s) := by
  set μ := acrossFamily hn hroom hT hT01 hcut hmiss
  let τ := squeezeFold σ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1
  have hν : μ.toPBordSimplex.M = acrossSet p σ.M T (squeezedEnd σ C) := rfl
  refine (isStarMember_simplexMembers_iff μ μ.toPBordSimplex
    (inter_eq_left.2 fun x hx ↦ μ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    (fun _ _ ↦ rfl) hn (hasMemberCharts_acrossSet hn hν hc) s).2 ?_
  have hst := isStarAt_squeezeFold σ C hn (fun _ ↦ 1) (hasMemberCharts_squeezedFamily C hn hc) s
  intro j v hv
  have := hst j v hv
  rwa [RisesAt, ← foldSet_acrossSet_eq hn hν (τ := τ.toPBordSimplex) rfl hc,
    ← foldValue_acrossSet_eq hn hν (τ := τ.toPBordSimplex) rfl hc rfl] at this

variable (hall : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2))
    (simplexMembers (squeezeFold σ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1) s))
  (hallμ : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2))
    (simplexMembers (acrossFamily hn hroom hT hT01 hcut hmiss) s))
include hc hall hallμ

/-- **Contracting keeps the families new in the middle.** -/
theorem new_middle_acrossFamily_iff :
    ((∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1))
        (simplexMembers (acrossFamily hn hroom hT hT01 hcut hmiss) s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1))
        (simplexMembers (acrossFamily hn hroom hT hT01 hcut hmiss) s)) ↔
    (∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1))
        (simplexMembers (squeezeFold σ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1) s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1))
        (simplexMembers (squeezeFold σ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1) s) := by
  set μ := acrossFamily hn hroom hT hT01 hcut hmiss
  set τ := squeezeFold σ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1
  have hν : μ.toPBordSimplex.M = acrossSet p σ.M T (squeezedEnd σ C) := rfl
  have hcμ := hasMemberCharts_acrossSet hn hν hc
  have hcτ := hasMemberCharts_squeezedFamily C hn hc
  have hsμ : ∀ s, IsStarAt μ.toPBordSimplex s := fun s ↦
    (isStarMember_simplexMembers_iff μ μ.toPBordSimplex
      (inter_eq_left.2 fun x hx ↦ μ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl)
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hcμ s).1
      (isStarMember_acrossFamily C hn hc hroom hT hT01 hcut hmiss s)
  rw [new_middle_iff μ hn hcμ hallμ hsμ,
    new_middle_iff τ hn hcτ hall (isStarAt_squeezeFold σ C hn _ hcτ),
    foldSet_acrossSet_eq hn hν (τ := τ.toPBordSimplex) rfl hc,
    foldValue_acrossSet_eq hn hν (τ := τ.toPBordSimplex) rfl hc rfl]

end Squeezed

section Part

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ}

/-- **The contracted families are in the part at the births** over a class of all formed
tangles. -/
theorem acrossFamily_mem_birthPart (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len)
    (hform : ∀ s, HasBirthForm p Q (simplexMembers σ s))
    (C : FoldStar σ.toPBordSimplex) (hn : 1 ≤ n)
    (hroom : IsAcrossRoom p σ.toPBordSimplex (squeezedEnd σ C))
    {T : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hT : ContDiff ℝ ∞ T)
    (hT01 : ∀ s : ExtSimplex L.unop.len, T s.1 ∈ Icc (0 : ℝ) 1)
    (hcut : HasAcrossCuts p σ.toPBordSimplex T (squeezedEnd σ C))
    (hmiss : MissesVertical p σ T (squeezedEnd σ C)) :
    acrossFamily hn hroom hT hT01 hcut hmiss ∈ (birthPart π p Q B IsStarMember d).obj L := by
  have hf := fun s ↦ hasBirthFormNear_acrossFamily hn hroom hT hT01 hcut hmiss hπ
    (exists_memberChart_of_hasBirthForm σ (hform s))
  exact ⟨⟨hf, hB (K := d) (l := L) _ hf⟩, isStarMember_acrossFamily C hn
    (fun s ↦ (exists_memberChart_of_hasBirthForm σ (hform s)).imp
      fun _ ⟨φ, F, sh, h, _⟩ ↦ ⟨φ, F, sh, h⟩) hroom hT hT01 hcut hmiss⟩

end Part

end TangleGeneral.Higher
