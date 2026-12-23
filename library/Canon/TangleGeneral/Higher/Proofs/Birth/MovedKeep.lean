import Canon.TangleGeneral.Higher.Proofs.Birth.Moved
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedTimes
import Canon.TangleGeneral.Higher.Proofs.Birth.StarClasses
import Canon.TangleGeneral.Higher.Proofs.Birth.StarCover
import Canon.TangleGeneral.Higher.Proofs.Birth.StarMember

/-!
# Isotopies which keep the part at the births

Let a chart of a member cover the points which an isotopy takes into new boxes, and let the last
time and the rows of the moved points be read again by a height with a fold along the axis and by
shifted coordinates.  Then the pulled back member has the moved chart.  Families whose members are
stars and have charts with the data in the condition are, in the class, in the part at the births.

## Main results

* `TangleGeneral.Higher.isBirthChart_moveLabelled`: the chart of the pulled back member.
* `TangleGeneral.Higher.mem_birthPart_of_memberCharts`: the part at the births.
-/

open CategoryTheory Opposite Set Filter Canon.Bordism HigherBord
open CobordismGeneral (CriticalData IsAxisFunction axisRestriction ofJet)
open CobordismGeneral.Generation (Coord axisJet)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (AmbientMove positionCoords)
open HigherTangle (basePlane isOpen_setOf_mem_boxFamily)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- **The part at the births from charts of the members**: a family of the class all whose members
are stars and have charts with the data in the condition. -/
theorem mem_birthPart_of_memberCharts (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    {B : Sub (markedTangles π (Mark k n))}
    {S : ∀ {K : Fin (k + (n + 1)) → ℕ}, TangMember (markProj π (Mark k n)) K → Prop}
    {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : ((markedTangles π (Mark k n)).obj d).obj L) (hB : B.Mem σ)
    (hS : σ ∈ (memberwisePart S d).obj L)
    (hform : ∀ s, ∃ dom φ F sh,
      IsBirthChart (l := 0) p
          (memberOverPoint (LabelledSimplex.toPBordSimplex (σ : LabelledSimplex _ _ _)).M s)
          dom φ F sh ∧
        HasMemberAxisData p Q (simplexMembers (σ : LabelledSimplex _ _ _) s) dom φ F) :
    σ ∈ (birthPart π p Q B S d).obj L :=
  ⟨⟨fun s ↦ by
    obtain ⟨dom, φ, F, sh, h, hdata⟩ := hform s
    exact hasBirthFormNear_of_memberChart hπ h hdata, hB⟩, hS⟩

variable {K K' : Fin (k + (n + 1)) → ℕ} (Φ : AmbientMove 0 (k + (n + 1)) l)
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
  (J : ∀ i, IntSimplex (K' i) l)
  (hJ : ∀ x : Total 0 (k + (n + 1)) l, x.2 ∈ boxFamily J → (Φ.pullback x).2 ∈ boxFamily ρ.I)
  (hcut : Φ.IsCutInto ρ.toPBordSimplex J) {s : ExtSimplex l}

/-- The coordinates of a chart whose points the isotopy takes back into new boxes. -/
abbrev movedDomain (s : ExtSimplex l) (dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)))
    (φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ) :
    Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)) :=
  dom ∩ {q | (Φ.invTimesAt s (φ q), s) ∈ boxFamily J}

variable {W₀ : Set (Fin (k + (n + 1)) → ℝ)} {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F F' : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh sh' : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (h : IsBirthChart (l := 0) p (memberOverPoint ρ.M s ∩ {y | y.2.1 ∈ W₀}) dom φ F sh)
  (hcover : ∀ y, (y, s) ∈ boxFamily J → ((0 : Fin 0 → ℝ), Φ.timesAt s y, s) ∈ ρ.M →
    Φ.timesAt s y ∈ W₀)
  (hF' : ContDiff ℝ ∞ F') (haxis : ∀ w, IsAxisFunction (fun x ↦ F' (x, w)) p)
  (hsh : ContDiff ℝ ∞ sh') (hsh₀ : ∀ z, sh' z p = 0)
  (hlast : ∀ q ∈ movedDomain Φ J s dom φ, Φ.invTimesAt s (φ q) (Fin.last (k + n)) = F' q)
  (hrow : ∀ q ∈ movedDomain Φ J s dom φ,
    ∀ i : Fin (n + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i),
      Φ.invTimesAt s (φ q) ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ = q.1 i + sh' (q.1 p, q.2) i)

include h hcover hF' haxis hsh hsh₀ hlast hrow in
/-- **The chart of the pulled back member.** -/
theorem isBirthChart_moveLabelled :
    IsBirthChart (l := 0) p
      (memberOverPoint (Φ.moveLabelled ρ J hJ hcut Φ.followMark).M s)
      (movedDomain Φ J s dom φ) (fun q ↦ Φ.invTimesAt s (φ q)) F' sh' := by
  let V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin 1 → ℝ)) :=
    (fun z ↦ ((positionCoords 0 (k + (n + 1))).symm (0, Φ.invTimesAt s z.1))) ⁻¹'
      {v | (fun j ↦ v (Sum.inr j), s) ∈ boxFamily J}
  have hV : IsOpen V := (isOpen_setOf_mem_boxFamily 0 J s).preimage
    ((positionCoords 0 (k + (n + 1))).symm.continuous.comp (continuous_const.prodMk
      ((Φ.contDiff_invTimesAt s).continuous.comp continuous_fst)))
  have hm := (h.inter_open hV).moved (Θ := fun z ↦ Φ.invTimesAt s z.1)
    ((Φ.contDiff_invTimesAt s).comp contDiff_fst)
    (fun _ y y' e ↦ by simpa [Φ.timesAt_invTimesAt] using congrArg (Φ.timesAt s) e)
    (fun y _ ↦ Φ.injective_fderiv_invTimesAt s y) hF' haxis hsh hsh₀ hlast hrow
  refine { hm with mem_iff := fun y t ↦ Iff.trans ?_ (hm.mem_iff y t) }
  rw [mem_moveSet_iff]
  show Φ.pullback ((0 : Fin 0 → ℝ), y, s) ∈ ρ.M ∧ (y, s) ∈ boxFamily J ↔ _
  rw [Φ.pullback_eq_timesAt]
  constructor
  · rintro ⟨hρ, hy⟩
    refine ⟨Φ.timesAt s y, ⟨⟨hρ, hcover y hy hρ⟩, ?_⟩, Φ.invTimesAt_timesAt s y⟩
    show (Φ.invTimesAt s (Φ.timesAt s y), s) ∈ boxFamily J
    rwa [Φ.invTimesAt_timesAt]
  · rintro ⟨y₀, ⟨⟨hy₀, -⟩, hb⟩, rfl⟩
    exact ⟨by rwa [Φ.timesAt_invTimesAt], hb⟩

end TangleGeneral.Higher
