import Canon.AlgebraicTopology.TQFT.Gerbe
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section

open scoped Topology Topology.Homotopy unitInterval

namespace QT.Witnesses.AlgebraicTopology.TQFT.Gerbe

/-- The unit interval is locally path-connected (a convex subset of `ℝ`). -/
instance locallyPathConnectedSpace_unitInterval : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

/-- The cube `I^N` is contractible: `(t, y) ↦ (1 - t) y` contracts it to the corner `0`. -/
instance contractibleSpace_cube (N : Type*) : ContractibleSpace (I^N) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨0, ⟨{
    toFun := fun p j => σ p.1 * p.2 j
    continuous_toFun := ?_
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_ }⟩⟩
  · exact continuous_pi fun j => (unitInterval.continuous_symm.comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd)
  · funext j; simp
  · funext j; simp

/-- The boundary of a cube of dimension at least `2` is path-connected: every boundary point is
joined to the corner `0` inside the boundary. -/
theorem isPathConnected_cube_boundary (N : Type*) [DecidableEq N] [Nontrivial N] :
    IsPathConnected (Cube.boundary N) := by
  refine ⟨0, ⟨Classical.arbitrary N, Or.inl rfl⟩, fun {y} hy => ?_⟩
  obtain ⟨i, hi⟩ := hy
  obtain ⟨j, hj⟩ := exists_ne i
  let seg : Path (Function.update (0 : I^N) i (y i)) y :=
    { toFun := fun s k => if k = i then y i else s * y k
      continuous_toFun := continuous_pi fun k => by
        split_ifs
        · exact continuous_const
        · exact continuous_id.mul continuous_const
      source' := by funext k; by_cases hk : k = i <;> simp [hk]
      target' := by funext k; by_cases hk : k = i <;> simp [hk] }
  have hseg : ∀ s, seg s ∈ Cube.boundary N := fun s => ⟨i, by simpa [seg] using hi⟩
  let rise : Path (0 : I^N) (Function.update (0 : I^N) i (y i)) :=
    { toFun := fun s k => if k = i then s * y i else 0
      continuous_toFun := continuous_pi fun k => by
        split_ifs
        · exact continuous_id.mul continuous_const
        · exact continuous_const
      source' := by funext k; by_cases hk : k = i <;> simp [hk]
      target' := by funext k; by_cases hk : k = i <;> simp [hk, Function.update_of_ne] }
  have hrise : ∀ s, rise s ∈ Cube.boundary N := fun s => ⟨j, Or.inl (by simp [rise, hj])⟩
  exact ⟨rise.trans seg, fun s => by
    rw [Path.trans_apply]; split_ifs
    · exact hrise _
    · exact hseg _⟩

/-- The covering `ℝ → ℝ/ℤ` (the circle `AddCircle 1`). -/
abbrev circleCover : ℝ → AddCircle (1 : ℝ) := (↑)

/-- The fibre of `ℝ → ℝ/ℤ` over `0` is `ℤ`. -/
theorem mem_zmultiples_of_coe_eq_zero {r : ℝ} (h : (r : AddCircle (1 : ℝ)) = 0) :
    r ∈ (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  exact ⟨n, hn⟩

theorem genLoop_homotopic_const (N : Type) [DecidableEq N] [Finite N] [Nontrivial N]
    (f : Ω^ N (AddCircle (1 : ℝ)) 0) : GenLoop.Homotopic f GenLoop.const := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts f.1 0 0
    (by rw [f.2 0 ⟨Classical.arbitrary N, Or.inl rfl⟩]; rfl)
  have hFb : ∀ y ∈ Cube.boundary N, F y = 0 := by
    intro y hy
    have hpre := (isPathConnected_cube_boundary N).isConnected.isPreconnected
    have hT : IsDiscrete ((AddSubgroup.zmultiples (1 : ℝ) : Set ℝ)) :=
      isDiscrete_iff_discreteTopology.2
        (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (1 : ℝ))))
    rw [← hF0]
    refine hpre.constant_of_mapsTo hT F.continuous.continuousOn (fun z hz => ?_) (x := y)
      (y := 0) hy ⟨Classical.arbitrary N, Or.inl rfl⟩
    apply mem_zmultiples_of_coe_eq_zero
    have := congrFun hF z
    simp only [Function.comp_apply] at this
    rw [this]
    exact f.2 z hz
  refine ⟨{ toFun := fun p => ((σ p.1 : ℝ) * F p.2 : ℝ)
            continuous_toFun := by fun_prop
            map_zero_left := fun y => ?_
            map_one_left := fun y => ?_
            prop' := fun t y hy => ?_ }⟩
  · have := congrFun hF y
    simp only [Function.comp_apply] at this
    simpa using this
  · simp [GenLoop.const]
  · have := congrFun hF y
    simp only [Function.comp_apply] at this
    simp [hFb y hy, ← this]

/-- `π_k(ℝ/ℤ) = 0` for `k ≥ 2`. -/
theorem subsingleton_homotopyGroup_circle (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (π_ k (AddCircle (1 : ℝ)) 0) := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound ?_⟩
  exact (genLoop_homotopic_const _ f).trans (genLoop_homotopic_const _ g).symm

/-- `ℤ ≃+ zmultiples 1 ⊆ ℝ`, `n ↦ n • 1`. -/
def intEquivZMultiplesOne : ℤ ≃+ AddSubgroup.zmultiples (1 : ℝ) :=
  (AddMonoidHom.ofInjective (f := zmultiplesHom ℝ 1) fun m n h => by
    simpa using h).trans (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom 1))

/-- `π_1(ℝ/ℤ) ≅ ℤ`: the fundamental group of the base of the universal cover `ℝ → ℝ/ℤ` is its
deck group `ℤ` (Mathlib's `IsAddQuotientCoveringMap.fundamentalGroupEquiv`). -/
def circlePiOneEquiv : π_ 1 (AddCircle (1 : ℝ)) 0 ≃* Multiplicative ℤ :=
  HomotopyGroup.pi1MulEquivFundamentalGroup.trans <|
    ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupEquiv
      (⟨0, rfl⟩ : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {0})).trans <|
    MulOpposite.opMulEquiv.symm.trans (AddEquiv.toMultiplicative intEquivZMultiplesOne.symm)

/-- The circle `ℝ/ℤ` as an Eilenberg–MacLane space `K(ℤ, 1)`, based at `0`: path-connected,
`π_1 ≅ ℤ` and `π_k = 0` for `k ≥ 2`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §5.2, p. 20 (`K(A, n)`);
the circle is the standard `K(ℤ, 1)`. -/
def kZOne : EilenbergMacLaneSpace ℤ 1 where
  carrier := TopCat.of (AddCircle (1 : ℝ))
  base := (0 : AddCircle (1 : ℝ))
  subsingleton_homotopyGroup k hk := by
    rcases k with _ | _ | k
    · exact (HomotopyGroup.pi0EquivZerothHomotopy (X := AddCircle (1 : ℝ)) (x := 0)).subsingleton
    · exact absurd rfl hk
    · exact subsingleton_homotopyGroup_circle _ (by omega)
  homotopyGroupEquiv := circlePiOneEquiv

end QT.Witnesses.AlgebraicTopology.TQFT.Gerbe
