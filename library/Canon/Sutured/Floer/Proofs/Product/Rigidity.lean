/-
Without two odd parts a map to the circle of a piece is fixed by its class on the edge.
-/
import Canon.KnotFloer.Proofs.Fibred.BadPart
import Canon.KnotFloer.Proofs.Fibred.GermRigid
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses

/-!
# Classes on a piece without two odd parts

When the cover of a sheet is rigid over the small germs along one part of the edge, a map to the
circle of the side that has a lift on the edge has one on the side: less a map with a lift it is
one next to the edge, and rigidity kills its turns.  So in a piece without two odd parts two
sheets whose classes are opposite on the edge have a product of zero class.

## Main results

* `FarFloer.Sutured.hasLiftOn_side_of_edge_of_rigid`
* `FarFloer.Sutured.isNullSheet_mul_of_not_hasTwoParts`
-/

noncomputable section

open Set Filter Topology Canon Canon.Sutured Canon.Sutured.Piece FarFloer.FibredDetection
open VanKampen (IsCocycleOn)
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {P : Piece N} {φ ψ : N → ℂ}

/-- **Lifts from the edge by rigidity.** When the cover of `φ` is rigid over the small germs along
the part of the edge where the sign is at most zero, a map to the circle of the side with a lift on
the edge has one on the side. -/
theorem hasLiftOn_side_of_edge_of_rigid (hφ : P.IsSheet φ)
    (hrigid : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ q ∈ sideCover P.height φ, ∃ q', q'.1 ∈ sideGerm P.height P.sign η ∧
        JoinedIn (sideCover P.height φ) q q') ∧
      ∀ Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2),
        IsCocycleOn (sideCover P.height φ) Φ →
        (∀ c d (p : Path c d),
          (∀ u, p u ∈ sideCover P.height φ ∧ (p u).1 ∈ sideGerm P.height P.sign η) →
            Φ c d p = 1) →
        ∀ c d (p : Path c d), c.1 ∈ sideGerm P.height P.sign η →
          d.1 ∈ sideGerm P.height P.sign η → (∀ u, p u ∈ sideCover P.height φ) → Φ c d p = 1)
    {g : N → Circle} (hg : ContinuousOn g P.side) (hl : HasLiftOn g P.edge) :
    HasLiftOn g P.side := by
  obtain ⟨θ, hθ, hθe⟩ := hl
  obtain ⟨Θ, hΘ⟩ := ContinuousMap.exists_restrict_eq P.isCompact_edge.isClosed
    ⟨_, hθ.domRestrict⟩
  have hΘe : ∀ x ∈ P.edge, Circle.exp (Θ x) = g x := fun x hx => by
    rw [show Θ x = θ x from DFunLike.congr_fun hΘ ⟨x, hx⟩, hθe x hx]
  set u : N → Circle := fun x => g x / Circle.exp (Θ x) with hu
  have huc : ContinuousOn u P.side :=
    hg.div' (Circle.exp.continuous.comp Θ.continuous).continuousOn
  have hue : ∀ x ∈ P.edge, u x = 1 := fun x hx => by simp [hu, hΘe x hx]
  -- the map is near one near the edge
  have hre : ContinuousOn (fun x => (u x : ℂ).re) P.side :=
    Complex.continuous_re.comp_continuousOn (continuous_subtype_val.comp_continuousOn huc)
  set K := P.side ∩ {x | (u x : ℂ).re ≤ 0}
  have hK : IsCompact K := P.isCompact_side.of_isClosed_subset
    (hre.preimage_isClosed_of_isClosed P.isCompact_side.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (a := 0) P.continuous_height.continuousOn
    fun x hx => lt_of_le_of_ne hx.1 fun h => by
      have h1 : (u x : ℂ).re ≤ 0 := hx.2
      rw [hue x h.symm] at h1
      norm_num at h1
  have hslit : ∀ x ∈ P.side, P.height x < m → (u x : ℂ) ∈ Complex.slitPlane := fun x hx hxm =>
    Or.inl <| not_le.1 fun h => (hmK x ⟨hx, h⟩).not_gt hxm
  set c : N → ℝ := fun x => max 0 (min 1 (2 - 3 * P.height x / m))
  have hc0 : ∀ x, 2 * m / 3 ≤ P.height x → c x = 0 := fun x hx =>
    max_eq_left <| (min_le_right _ _).trans <| by
      rw [sub_nonpos, le_div_iff₀ hm]; linarith
  have hc1 : ∀ x, P.height x ≤ m / 3 → c x = 1 := fun x hx => by
    have h : (1 : ℝ) ≤ 2 - 3 * P.height x / m := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hm]; linarith
    simp [c, min_eq_left h]
  set v : N → ℝ := fun x => c x * (u x : ℂ).arg
  have hv : ContinuousOn v P.side := by
    have hsplit : P.side = P.side ∩ {x | P.height x ≤ 2 * m / 3} ∪
        P.side ∩ {x | 2 * m / 3 ≤ P.height x} := by
      rw [← inter_union_distrib_left]
      exact (inter_eq_left.2 fun x _ => le_total (P.height x) (2 * m / 3)).symm
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (P.isCompact_side.isClosed.inter (isClosed_le P.continuous_height continuous_const))
      (P.isCompact_side.isClosed.inter (isClosed_le continuous_const P.continuous_height))
    · refine ((show Continuous c from continuous_const.max (continuous_const.min
        (continuous_const.sub ((continuous_const.mul P.continuous_height).div_const _)))
          ).continuousOn).mul fun x hx => ?_
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun y => (u y : ℂ))
        (Complex.continuousAt_arg (hslit x hx.1 (lt_of_le_of_lt hx.2 (by linarith))))
        ((continuous_subtype_val.comp_continuousOn (huc.mono inter_subset_left)) x hx)
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun x hx => by simp [v, hc0 x hx.2]
  -- what is left is one on the germ
  obtain ⟨η, ⟨hjoin, hrig⟩, hη⟩ := (hrigid.and (Ioc_mem_nhdsGT (div_pos hm three_pos))).exists
  obtain ⟨χ, hχ, hχe⟩ := hasLiftOn_side_of_rigid P hφ.contMDiff.continuous.continuousOn
    (fun x hx => hφ.norm_eq_one x hx.le) hjoin hrig
    (χ := fun x => u x / Circle.exp (v x))
    (huc.div' (Circle.exp.continuous.comp_continuousOn hv)) fun x hx hx0 => by
      have h : c x = 1 := hc1 x (hx.2.1.le.trans hη.2)
      simp [v, h, Circle.exp_arg]
  refine ⟨fun x => χ x + v x + Θ x, (hχ.add hv).add Θ.continuous.continuousOn, fun x hx => ?_⟩
  rw [Circle.exp_add, Circle.exp_add, hχe x hx, div_mul_cancel, div_mul_cancel]

/-- **Opposite classes on the edge are opposite.**  In a piece without two odd parts the product
of two sheets, the first with reaching rim and children with isolated flows, has zero class when
the product of their classes has a lift on the edge. -/
theorem isNullSheet_mul_of_not_hasTwoParts [PreconnectedSpace N]
    {o : Manifold.Orientation (𝓡 3) N} {ε : ℝ} (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ)
    (hm : P.MeetsEdge φ) (hr : P.HasReachingRim φ) (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → HasIsolatedFlow o P'.height P'.sign)
    (hno : ¬ HasTwoParts o P.height P.sign)
    (hl : HasLiftOn (fun x => sheetClass φ x * sheetClass ψ x) P.edge) :
    IsNullSheet P (φ * ψ) := by
  obtain ⟨θ, hθ, hθe⟩ := hasLiftOn_side_of_edge_of_rigid hφ
    ((eventually_rigid_sideGerm hφ hm hr hε H hno).mono fun η h => h _ (.inl rfl))
    (hφ.continuousOn_sheetClass.mul hψ.continuousOn_sheetClass) hl
  refine ⟨θ, hθ, fun x hx => ?_⟩
  rw [← Circle.coe_exp, hθe x hx, Pi.mul_apply, Circle.coe_mul,
    coe_sheetClass (hφ.norm_eq_one x hx), coe_sheetClass (hψ.norm_eq_one x hx)]
  rfl

end FarFloer.Sutured

end
