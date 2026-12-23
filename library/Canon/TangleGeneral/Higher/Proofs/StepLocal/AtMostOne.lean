import Canon.TangleGeneral.Excision.Proofs.Margins.Base
import Canon.TangleGeneral.Excision.Proofs.Margins.Tower

/-!
# Members with at most one new point

In a cut model let some points of the members be new, read in any box around a point.  The
members with at most one new point are kept by new intervals, so their families form a hereditary
subdiagram.  When along families a point which is not new stays so nearby and near a new point
each member has at most one, this property has box margins, so the families give a base with the
margin property for windows and a last stage with margins.

## Main definitions

* `TangleGeneral.Excision.CutModel.HasAtMostOne S μ`.
* `TangleGeneral.Excision.CutModel.IsRegridInvariant S`, `IsSparse S`.
* `TangleGeneral.Excision.CutModel.atMostOneSub M S hS`.

## Main results

* `TangleGeneral.Excision.CutModel.hasBoxMargin_hasAtMostOne`.
* `TangleGeneral.Excision.CutModel.hasMargin_stageTower_atMostOneSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} (M : CutModel n N)
  (S : ∀ {K : Fin N → ℕ}, M.Member K → Canon.Bordism.Ambient N → Prop)

/-- At most one point of the member is new. -/
def HasAtMostOne {K : Fin N → ℕ} (μ : M.Member K) : Prop :=
  ∀ y ∈ (M.base μ).part 0, ∀ y' ∈ (M.base μ).part 0, S μ y → S μ y' → y = y'

/-- Being new is read in any box around a point. -/
def IsRegridInvariant : Prop :=
  ∀ {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K),
    ∀ e ∈ timesInside lo hi, S (M.regrid lo hi μ) e ↔ S μ e

/-- Along families a point which is not new stays so nearby, and near a new point each member
has at most one. -/
def IsSparse : Prop :=
  ∀ {K : Fin N → ℕ} {l : ℕ} (v : (M.level K) _⦋l⦌) (x : Canon.TopologicalSimplex l),
    ∀ e ∈ (M.base (v.1 x)).part 0,
      (¬ S (v.1 x) e → ∀ᶠ p in 𝓝 (e, x), p.1 ∈ (M.base (v.1 p.2)).part 0 → ¬ S (v.1 p.2) p.1) ∧
      (S (v.1 x) e → ∃ U ∈ 𝓝 e, ∀ᶠ q in 𝓝 x, ∀ y ∈ U, ∀ y' ∈ U,
        y ∈ (M.base (v.1 q)).part 0 → y' ∈ (M.base (v.1 q)).part 0 →
          S (v.1 q) y → S (v.1 q) y' → y = y')

variable {M S}

/-- New intervals keep members with at most one new point. -/
theorem HasAtMostOne.regrid (hS : M.IsRegridInvariant S) {K K' : Fin N → ℕ} {μ : M.Member K}
    (h : M.HasAtMostOne S μ) (lo hi : ∀ i, Fin (K' i + 1) → ℝ) :
    M.HasAtMostOne S (M.regrid lo hi μ) := by
  intro y hy y' hy' hs hs'
  rw [M.base_regrid] at hy hy'
  exact h y hy.1 y' hy'.1 ((hS lo hi μ y hy.2).1 hs) ((hS lo hi μ y' hy'.2).1 hs')

/-- In a box around a point of a member, at most one new point is read on the member. -/
theorem HasAtMostOne.eq_of_mem (hS : M.IsRegridInvariant S) {K K' : Fin N → ℕ}
    {μ : M.Member K} {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    (h : M.HasAtMostOne S (M.regrid lo hi μ)) {y y' : Canon.Bordism.Ambient N}
    (hy : y ∈ (M.base μ).part 0 ∩ timesInside lo hi)
    (hy' : y' ∈ (M.base μ).part 0 ∩ timesInside lo hi) (hs : S μ y) (hs' : S μ y') : y = y' :=
  h y (by rw [M.base_regrid]; exact hy) y' (by rw [M.base_regrid]; exact hy')
    ((hS lo hi μ y hy.2).2 hs) ((hS lo hi μ y' hy'.2).2 hs')

/-- **At most one new point has box margins.** -/
theorem hasBoxMargin_hasAtMostOne (hS : M.IsRegridInvariant S) (hsp : M.IsSparse S) :
    M.HasBoxMargin (M.HasAtMostOne S) := by
  intro K K' l v x C hC hCv lo hi hone hCin
  by_cases hex : ∃ p ∈ C, p.2 = x ∧ S (v.1 x) p.1
  · obtain ⟨⟨z₀, x'⟩, hz₀C, hx', hz₀⟩ := hex
    replace hz₀C : (z₀, x) ∈ C := (show x' = x from hx') ▸ hz₀C
    obtain ⟨U, hU, hev⟩ := (hsp v x z₀ (hCv _ hz₀C)).2 hz₀
    have hnear : ∀ᶠ q in 𝓝 x, ∀ p ∈ C, p.2 = q → p.1 ∈ U ∨ ¬ S (v.1 p.2) p.1 :=
      CobordismLow.Tower.eventually_forall_fibre continuous_snd hC fun p hp hpx ↦ by
        rw [show p = (p.1, x) from Prod.ext rfl hpx] at hp ⊢
        by_cases hs : S (v.1 x) p.1
        · have he : p.1 = z₀ := hone.eq_of_mem hS ⟨hCv _ hp, hCin (p.1, x) hp rfl⟩
            ⟨hCv _ hz₀C, hCin _ hz₀C rfl⟩ hs hz₀
          rw [he]
          exact (continuous_fst.continuousAt.eventually (eventually_mem_set.2 hU)).mono
            fun w hw _ ↦ Or.inl hw
        · exact ((hsp v x p.1 (hCv _ hp)).1 hs).mono fun w hw hwC ↦ Or.inr (hw (hCv _ hwC))
    filter_upwards [hnear, hev] with q hq hqU K'' lo' hi' hsub y hy y' hy' hs hs'
    rw [M.base_regrid] at hy hy'
    have hin : ∀ {y}, y ∈ (M.base (v.1 q)).part 0 ∩ timesInside lo' hi' →
        S (M.regrid lo' hi' (v.1 q)) y → y ∈ U ∧ S (v.1 q) y := fun {y} hy hs ↦ by
      have hs₀ := (hS lo' hi' _ y hy.2).1 hs
      exact ⟨(hq _ (hsub y hy.1 hy.2) rfl).resolve_right fun hn ↦ hn hs₀, hs₀⟩
    exact hqU y (hin hy hs).1 y' (hin hy' hs').1 hy.1 hy'.1 (hin hy hs).2 (hin hy' hs').2
  · push Not at hex
    have hnear : ∀ᶠ q in 𝓝 x, ∀ p ∈ C, p.2 = q → ¬ S (v.1 p.2) p.1 :=
      CobordismLow.Tower.eventually_forall_fibre continuous_snd hC fun p hp hpx ↦ by
        rw [show p = (p.1, x) from Prod.ext rfl hpx] at hp ⊢
        exact ((hsp v x p.1 (hCv _ hp)).1 (hex (p.1, x) hp rfl)).mono fun w hw hwC ↦ hw (hCv _ hwC)
    filter_upwards [hnear] with q hq K'' lo' hi' hsub y hy y' hy' hs
    rw [M.base_regrid] at hy
    exact absurd ((hS lo' hi' _ y hy.2).1 hs) (hq _ (hsub y hy.1 hy.2) rfl)

variable (M S) in
/-- The families each member of which has at most one new point. -/
def atMostOneSub (hS : M.IsRegridInvariant S) : Local.Sub M.diagram :=
  M.memberSub (M.HasAtMostOne S) fun lo hi _ h ↦ h.regrid hS lo hi

/-- Pieces of members with at most one new point have at most one. -/
theorem isHereditary_atMostOneSub (hS : M.IsRegridInvariant S) {i : ℕ} :
    IsHereditary (M.atMostOneSub S hS) i :=
  isHereditary_memberSub fun lo hi _ h ↦ h.regrid hS lo hi

/-- **Margins of at most one new point.** -/
theorem hasWindowMargin_atMostOneSub (hS : M.IsRegridInvariant S) (hsp : M.IsSparse S) :
    HasWindowMargin (smallBase (M.atMostOneSub S hS)) 0 :=
  hasWindowMargin_smallBase_of_hasBoxMargin (Y := M.atMostOneSub S hS)
    (fun (_ : Unit) {K} ↦ M.HasAtMostOne S (K := K))
    (fun _ ↦ hasBoxMargin_hasAtMostOne hS hsp) (fun h ↦ ⟨(), h⟩) fun _ h ↦ h

/-- The last stage over the members with at most one new point has margins. -/
theorem hasMargin_stageTower_atMostOneSub (hS : M.IsRegridInvariant S) (hsp : M.IsSparse S) :
    (trimming M).HasMargin (stageTower (smallBase (M.atMostOneSub S hS)) N) :=
  hasMargin_stageTower (hasWindowMargin_atMostOneSub hS hsp)

end TangleGeneral.Excision.CutModel
