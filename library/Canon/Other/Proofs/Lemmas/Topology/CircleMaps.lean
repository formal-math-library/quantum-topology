import Canon.Other.Proofs.Lemmas.Manifold.Circle.Turns
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Subpath
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.FiniteType

/-!
# Maps to the circle and homomorphisms on first homology

On a paracompact space which is locally simply connected, every homomorphism from first homology
to the integers is the turns of a map to the circle, and a map without turns has a real lift.
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval

namespace Canon.CircleMaps

variable {X : Type} [TopologicalSpace X]

open Hurewicz in
/-- Paths with one image in a simply connected subset close up to one class. -/
lemma closeUp_eq_of_range_subset [PathConnectedSpace X] (x₀ : X) {U : Set X}
    (hU : SimplyConnectedSpace U) {a b : X} {p q : Path a b} (hp : range p ⊆ U)
    (hq : range q ⊆ U) :
    closeUp x₀ (Path.Homotopic.Quotient.mk p) = closeUp x₀ (Path.Homotopic.Quotient.mk q) := by
  have ha : a ∈ U := p.source ▸ hp (mem_range_self 0)
  have hb : b ∈ U := p.target ▸ hp (mem_range_self 1)
  let P : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨p t, hp (mem_range_self t)⟩
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let Q : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨q t, hq (mem_range_self t)⟩
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic P Q
  exact congrArg _ (Path.Homotopic.Quotient.eq.2 ⟨(H.map ⟨_, continuous_subtype_val⟩).cast
    (by ext; rfl) (by ext; rfl)⟩)

/-- The class of a first stretch of a path is additive in the stretch. -/
lemma closeUp_subpath_add [PathConnectedSpace X] (x₀ : X) {a b : X} (γ : Path a b) (s t : I) :
    Hurewicz.closeUp x₀ (Path.Homotopic.Quotient.mk (γ.subpath 0 t)) =
      Hurewicz.closeUp x₀ (Path.Homotopic.Quotient.mk (γ.subpath 0 s)) +
        Hurewicz.closeUp x₀ (Path.Homotopic.Quotient.mk (γ.subpath s t)) := by
  rw [← Hurewicz.closeUp_trans, ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg _ (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ 0 s t⟩).symm

/-- Near any point the weighted sum of the values of a homomorphism on short paths from the
centres differs from a function continuous at the point by its value on a short path from the
point. -/
lemma finsum_eventuallyEq [LocallyPathConnectedSpace X] [PathConnectedSpace X] {ι : Type}
    (x₀ : X) (φ : AbelianizedFundamentalGroup X x₀ →+ ℤ) (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (c : ι → X)
    (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U) (n : ι → X → ℤ)
    (hn : ∀ i y, ∀ p : Path (c i) y, range p ⊆ U i →
      n i y = φ (Hurewicz.closeUp x₀ (Path.Homotopic.Quotient.mk p)))
    (hn0 : ∀ i y, y ∈ U i → ∃ p : Path (c i) y, range p ⊆ U i)
    (y₀ : X) : ∃ W ∈ 𝓝 y₀, ∃ S : X → ℝ, ContinuousAt S y₀ ∧
      ∀ y (w : Path y₀ y), range w ⊆ W → ∑ᶠ i, ρ i y * (n i y : ℝ) =
        S y + (φ (Hurewicz.closeUp x₀ (Path.Homotopic.Quotient.mk w)) : ℝ) := by
  classical
  set T := ρ.fintsupport y₀
  have hT : ∀ i ∈ T, y₀ ∈ U i := fun i hi => hρ i ((ρ.mem_fintsupport_iff y₀ i).1 hi)
  refine ⟨{y | ρ.finsupport y ⊆ T} ∩ ⋂ i ∈ T, U i, inter_mem (ρ.eventually_finsupport_subset y₀)
    ((biInter_mem T.finite_toSet).2 fun i hi => (hUo i).mem_nhds (hT i hi)),
    fun y => ∑ i ∈ T, ρ i y * (n i y₀ : ℝ),
    (continuous_finsetSum _ fun i _ => (ρ i).continuous.mul continuous_const).continuousAt,
    fun y w hw => ?_⟩
  have hy : ρ.finsupport y ⊆ T ∧ ∀ i ∈ T, range w ⊆ U i :=
    ⟨(w.target ▸ hw (mem_range_self 1)).1, fun i hi z hz => mem_iInter₂.1 (hw hz).2 i hi⟩
  have hni : ∀ i ∈ T, n i y =
      n i y₀ + φ (Hurewicz.closeUp x₀ (Path.Homotopic.Quotient.mk w)) := fun i hi => by
    obtain ⟨p, hp⟩ := hn0 i y₀ (hT i hi)
    rw [hn i y (p.trans w) ((Path.trans_range p w).trans_subset (union_subset hp (hy.2 i hi))),
      hn i y₀ p hp, Path.Homotopic.Quotient.mk_trans, Hurewicz.closeUp_trans, map_add]
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun i hi => hy.1 <|
    (ρ.mem_finsupport y).2 (left_ne_zero_of_mul hi), Finset.sum_congr rfl fun i hi => by
    rw [hni i hi, Int.cast_add, mul_add], Finset.sum_add_distrib, ← Finset.sum_mul,
    ρ.sum_finsupport' (mem_univ y) hy.1, one_mul]

/-- Every homomorphism from first homology to the integers is given by the turns of a map to the
circle, when the space is paracompact and every point has a simply connected open
neighbourhood. -/
theorem exists_circleMap [T2Space X] [ParacompactSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X]
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SimplyConnectedSpace U)
    (x₀ : X) (φ : AbelianizedFundamentalGroup X x₀ →+ ℤ) :
    ∃ (f : C(X, Circle)) (a : ℝ) (ha : Circle.exp a = f x₀),
      ∀ z, circleTurns f x₀ a ha z = 2 * π * φ z := by
  classical
  choose U hUo hxU hU using hloc
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo
    fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  have hn0 : ∀ i y, y ∈ U i → ∃ p : Path i y, range p ⊆ U i := fun i y hy => by
    have := hU i
    refine ⟨(PathConnectedSpace.somePath (⟨i, hxU i⟩ : U i) ⟨y, hy⟩).map continuous_subtype_val, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact Subtype.prop _
  let n : X → X → ℤ := fun i y => if h : ∃ p : Path i y, range p ⊆ U i then
    φ (Hurewicz.closeUp x₀ (Path.Homotopic.Quotient.mk h.choose)) else 0
  have hn : ∀ i y, ∀ p : Path i y, range p ⊆ U i →
      n i y = φ (Hurewicz.closeUp x₀ (Path.Homotopic.Quotient.mk p)) := fun i y p hp => by
    have h : ∃ p : Path i y, range p ⊆ U i := ⟨p, hp⟩
    simp only [n, dif_pos h]
    rw [closeUp_eq_of_range_subset x₀ (hU i) h.choose_spec hp]
  set F : X → ℝ := fun y => ∑ᶠ i, ρ i y * (n i y : ℝ)
  choose W hW S hS hFS using finsum_eventuallyEq x₀ φ U hUo id ρ hρ n hn hn0
  have hexp : ∀ (k : ℤ), Circle.exp (k * (2 * π)) = 1 := fun k =>
    Circle.exp_eq_one.2 ⟨k, rfl⟩
  have hf : Continuous fun y => Circle.exp (-(F y * (2 * π))) := continuous_iff_continuousAt.2
    fun y₀ =>
      (Circle.exp.continuous.continuousAt.comp ((hS y₀).mul continuousAt_const).neg).congr <| by
      filter_upwards [pathComponentIn_mem_nhds (hW y₀)] with y hy
      show Circle.exp (-(S y₀ y * (2 * π))) = Circle.exp (-(F y * (2 * π)))
      obtain ⟨w, hw⟩ : ∃ w : Path y₀ y, ∀ t, w t ∈ W y₀ := hy
      rw [show F y = _ from hFS y₀ y w (range_subset_iff.2 hw), add_mul, neg_add, Circle.exp_add,
        Circle.exp_neg ((φ (Hurewicz.closeUp x₀ (Path.Homotopic.Quotient.mk w)) : ℝ) * (2 * π)),
          hexp,
        inv_one, mul_one]
  refine ⟨⟨_, hf⟩, -(F x₀ * (2 * π)), rfl, fun z => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, abelianizedClass g = z := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective z.toMul
    exact ⟨g, congrArg Additive.ofMul hg⟩
  obtain ⟨q, rfl⟩ : ∃ q : Path x₀ x₀, FundamentalGroup.fromPath ⟦q⟧ = g := by
    obtain ⟨q, hq⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    exact ⟨q, hq ▸ rfl⟩
  set ψ : I → ℤ := fun t => φ (Hurewicz.closeUp x₀ (Path.Homotopic.Quotient.mk (q.subpath 0 t)))
  have hψ0 : ψ 0 = 0 := by
    have h := congrArg φ (closeUp_subpath_add x₀ q 0 0)
    rw [map_add] at h
    exact left_eq_add.mp h
  have hψ1 : ψ 1 = φ (abelianizedClass (FundamentalGroup.fromPath ⟦q⟧)) := by
    show φ _ = φ _
    rw [← Hurewicz.closeUpMap_path, show (q.subpath 0 1).toContinuousMap = q.toContinuousMap from by
      ext t; simp, Hurewicz.closeUpMap_path, Hurewicz.closeUp_loop]
    rfl
  -- the lift along the loop
  set L : I → ℝ := fun t => ((ψ t : ℝ) - F (q t)) * (2 * π)
  have hL : Continuous L := continuous_iff_continuousAt.2 fun t₀ => by
    refine ContinuousAt.mul ?_ continuousAt_const
    refine ((continuousAt_const (y := (ψ t₀ : ℝ))).sub
      ((hS (q t₀)).comp q.continuous.continuousAt)).congr ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (q.continuous.continuousAt.preimage_mem_nhds (hW (q t₀)))
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    have hrange : range (q.subpath t₀ t) ⊆ W (q t₀) := by
      rw [Path.range_subpath]
      rintro _ ⟨s, hs, rfl⟩
      refine hball ?_
      rw [Metric.mem_ball] at ht ⊢
      refine lt_of_le_of_lt ?_ ht
      rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
      refine abs_sub_left_of_mem_uIcc (a := (t₀ : ℝ)) (b := (t : ℝ)) ?_
      rcases mem_uIcc.1 hs with h | h
      · exact mem_uIcc.2 (Or.inl ⟨h.1, h.2⟩)
      · exact mem_uIcc.2 (Or.inr ⟨h.1, h.2⟩)
    have h := hFS (q t₀) (q t) (q.subpath t₀ t) hrange
    have h' := congrArg φ (closeUp_subpath_add x₀ q t₀ t)
    rw [map_add] at h'
    show (ψ t₀ : ℝ) - S (q t₀) (q t) = (ψ t : ℝ) - F (q t)
    rw [show F (q t) = _ from h, show ψ t = ψ t₀ + _ from h']
    push_cast
    ring
  rw [circleTurns_abelianizedClass _ _ _ _ q ⟨L, hL⟩ (by simp [L, hψ0]) fun t => ?_]
  · simp only [ContinuousMap.coe_mk, L, hψ1, Path.target]
    ring
  · show Circle.exp (((ψ t : ℝ) - F (q t)) * (2 * π)) = Circle.exp (-(F (q t) * (2 * π)))
    rw [sub_mul, sub_eq_add_neg, Circle.exp_add, hexp, one_mul]

end Canon.CircleMaps

namespace Canon.CircleMaps

variable {X : Type} [TopologicalSpace X]

/-- A map to the circle without turns has a real lift. -/
theorem exists_lift_of_circleTurns_eq_zero [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f : C(X, Circle)) (x₀ : X) (a : ℝ) (ha : Circle.exp a = f x₀)
    (h : circleTurns f x₀ a ha = 0) : ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = f x := by
  refine (Circle.isCoveringMap_exp.isLocalHomeomorph.existsUnique_continuousMap_lifts f x₀ a ha
    (fun γ γ0 => ?_) fun γ γ' Γ Γ' γ0 γ'0 Γ0 Γ'0 hΓ hΓ' h1 => ?_).exists.imp
      fun θ hθ x => congrFun hθ.2 x
  · simpa [and_comm] using
      Circle.isCoveringMap_exp.exists_path_lifts (f.comp γ) a (by simp [γ0, ha])
  · -- run along `γ` and back along `γ'`
    let q : Path x₀ x₀ := (⟨γ, γ0, rfl⟩ : Path x₀ (γ 1)).trans
      (⟨γ', γ'0, h1.symm⟩ : Path x₀ (γ 1)).symm
    let M : C(I, ℝ) := ⟨fun t => Γ' t + (Γ 1 - Γ' 1), by fun_prop⟩
    let Q : Path a (M 0) := (⟨Γ, Γ0, rfl⟩ : Path a (Γ 1)).trans
      (⟨M, rfl, by show Γ' 1 + (Γ 1 - Γ' 1) = Γ 1; ring⟩ : Path (M 0) (Γ 1)).symm
    have hd : Circle.exp (Γ 1 - Γ' 1) = 1 := by
      rw [Circle.exp_sub, show Circle.exp (Γ 1) = f (γ 1) from congrFun hΓ 1,
        show Circle.exp (Γ' 1) = f (γ' 1) from congrFun hΓ' 1, h1, div_self']
    have hQ : ∀ t, Circle.exp (Q t) = f (q t) := fun t => by
      simp only [Q, q, Path.trans_apply]
      split_ifs with ht
      · exact congrFun hΓ _
      · show Circle.exp (Γ' _ + (Γ 1 - Γ' 1)) = f (γ' _)
        rw [Circle.exp_add, hd, mul_one]
        exact congrFun hΓ' _
    have := circleTurns_abelianizedClass f x₀ a ha q Q.toContinuousMap Q.source hQ
    rw [h, AddMonoidHom.zero_apply] at this
    have hend : Q 1 = Γ' 0 + (Γ 1 - Γ' 1) := Q.target
    rw [Γ'0] at hend
    linarith [show Q.toContinuousMap 1 = Q 1 from rfl]

/-- The turns along a loop are a multiple of `2π`. -/
lemma exists_circleTurns_eq (f : C(X, Circle)) (x₀ : X) (a : ℝ) (ha : Circle.exp a = f x₀)
    (z : AbelianizedFundamentalGroup X x₀) : ∃ k : ℤ, circleTurns f x₀ a ha z = k * (2 * π) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective z.toMul
  obtain rfl : abelianizedClass g = z := congrArg Additive.ofMul hg
  obtain ⟨q, rfl⟩ := Quotient.exists_rep g
  obtain ⟨L, h0, hL⟩ := Circle.isCoveringMap_exp.exists_path_lifts (f.comp q.toContinuousMap) a
    (by simp [ha])
  have h1 : Circle.exp (L 1 - a) = 1 := by
    rw [Circle.exp_sub, show Circle.exp (L 1) = f (q 1) from congrFun h0 1, q.target, ← ha,
      div_self']
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
  exact ⟨k, (circleTurns_abelianizedClass f x₀ a ha q L hL (fun t => congrFun h0 t)).trans hk⟩

/-- Multiplying maps adds their turns. -/
lemma circleTurns_mul (f g : C(X, Circle)) (x₀ : X) (a b : ℝ) (ha : Circle.exp a = f x₀)
    (hb : Circle.exp b = g x₀) (hab : Circle.exp (a + b) = (f * g) x₀) :
    circleTurns (f * g) x₀ (a + b) hab = circleTurns f x₀ a ha + circleTurns g x₀ b hb := by
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective z.toMul
  obtain rfl : abelianizedClass γ = z := congrArg Additive.ofMul hγ
  obtain ⟨q, rfl⟩ := Quotient.exists_rep γ
  obtain ⟨L, hL, L0⟩ := Circle.isCoveringMap_exp.exists_path_lifts (f.comp q.toContinuousMap) a
    (by simp [ha])
  obtain ⟨M, hM, M0⟩ := Circle.isCoveringMap_exp.exists_path_lifts (g.comp q.toContinuousMap) b
    (by simp [hb])
  show circleTurns (f * g) x₀ (a + b) hab (abelianizedClass (FundamentalGroup.fromPath ⟦q⟧)) =
    circleTurns f x₀ a ha (abelianizedClass (FundamentalGroup.fromPath ⟦q⟧)) +
      circleTurns g x₀ b hb (abelianizedClass (FundamentalGroup.fromPath ⟦q⟧))
  rw [circleTurns_abelianizedClass f x₀ a ha q L L0 fun t => congrFun hL t,
    circleTurns_abelianizedClass g x₀ b hb q M M0 fun t => congrFun hM t,
    circleTurns_abelianizedClass (f * g) x₀ (a + b) hab q (L + M) (by simp [L0, M0]) fun t => by
      simp only [ContinuousMap.add_apply, Circle.exp_add, ContinuousMap.mul_apply]
      exact congrArg₂ (· * ·) (congrFun hL t) (congrFun hM t)]
  simp only [ContinuousMap.add_apply]
  ring

end Canon.CircleMaps

namespace Canon.CircleMaps

variable {X : Type} [TopologicalSpace X]

/-- The turns do not depend on the angle chosen at the base point. -/
lemma circleTurns_eq (f : C(X, Circle)) (x₀ : X) (a b : ℝ) (ha : Circle.exp a = f x₀)
    (hb : Circle.exp b = f x₀) : circleTurns f x₀ a ha = circleTurns f x₀ b hb := by
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective z.toMul
  obtain rfl : abelianizedClass γ = z := congrArg Additive.ofMul hγ
  obtain ⟨q, rfl⟩ := Quotient.exists_rep γ
  obtain ⟨L, hL, L0⟩ := Circle.isCoveringMap_exp.exists_path_lifts (f.comp q.toContinuousMap) a
    (by simp [ha])
  show circleTurns f x₀ a ha (abelianizedClass (FundamentalGroup.fromPath ⟦q⟧)) =
    circleTurns f x₀ b hb (abelianizedClass (FundamentalGroup.fromPath ⟦q⟧))
  rw [circleTurns_abelianizedClass f x₀ a ha q L L0 fun t => congrFun hL t,
    circleTurns_abelianizedClass f x₀ b hb q (L + ContinuousMap.const _ (b - a)) (by simp [L0])
      fun t => by
        rw [ContinuousMap.add_apply, Circle.exp_add, ContinuousMap.const_apply, Circle.exp_sub,
          hb, ha, div_self', mul_one]
        exact congrFun hL t]
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
  ring

/-- A map with a real lift has no turns. -/
lemma circleTurns_eq_zero (θ : C(X, ℝ)) (f : C(X, Circle)) (hθ : ∀ x, Circle.exp (θ x) = f x)
    (x₀ : X) (a : ℝ) (ha : Circle.exp a = f x₀) : circleTurns f x₀ a ha = 0 := by
  rw [circleTurns_eq f x₀ a (θ x₀) ha (hθ x₀)]
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective z.toMul
  obtain rfl : abelianizedClass γ = z := congrArg Additive.ofMul hγ
  obtain ⟨q, rfl⟩ := Quotient.exists_rep γ
  show circleTurns f x₀ _ _ (abelianizedClass (FundamentalGroup.fromPath ⟦q⟧)) = 0
  rw [circleTurns_abelianizedClass f x₀ _ _ q (θ.comp q.toContinuousMap) (by simp) fun t => hθ _]
  simp

/-- The turns as a homomorphism on the group of maps to the circle. -/
def turnsHom (x₀ : X) : C(X, Circle) →* Multiplicative (AbelianizedFundamentalGroup X x₀ →+ ℝ) where
  toFun f := Multiplicative.ofAdd
    (circleTurns f x₀ _ (Circle.exp_surjective (f x₀)).choose_spec)
  map_one' := congrArg Multiplicative.ofAdd
    (circleTurns_eq_zero 0 1 (fun _ => by simp) x₀ _ _)
  map_mul' f g := congrArg Multiplicative.ofAdd <|
    (circleTurns_eq (f * g) x₀ _ _ _ (by
      rw [Circle.exp_add, (Circle.exp_surjective (f x₀)).choose_spec,
        (Circle.exp_surjective (g x₀)).choose_spec]; rfl)).trans
      (circleTurns_mul f g x₀ _ _ (Circle.exp_surjective (f x₀)).choose_spec
        (Circle.exp_surjective (g x₀)).choose_spec _)

/-- A map without turns lifts, and conversely. -/
lemma turnsHom_eq_one_iff [PathConnectedSpace X] [LocallyPathConnectedSpace X] (f : C(X, Circle))
    (x₀ : X) : turnsHom x₀ f = 1 ↔ ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = f x :=
  ⟨fun h => exists_lift_of_circleTurns_eq_zero f x₀ _ _ (congrArg Multiplicative.toAdd h),
    fun ⟨θ, hθ⟩ => congrArg Multiplicative.ofAdd (circleTurns_eq_zero θ f hθ x₀ _ _)⟩

/-- If first homology is free of rank `n`, the turns of the products of a family of maps to the
circle are an integral linear function of the exponents, whose kernel has products with real
lifts. -/
theorem exists_turnsMap [PathConnectedSpace X] [LocallyPathConnectedSpace X] {x₀ : X} {n : ℕ}
    (e : AbelianizedFundamentalGroup X x₀ ≃+ (Fin n → ℤ)) {ι : Type} [Fintype ι]
      (g : ι → C(X, Circle)) :
    ∃ M : (ι → ℤ) →ₗ[ℤ] (Fin n → ℤ), ∀ c, M c = 0 →
      ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = (∏ i, g i ^ c i) x := by
  classical
  choose m hm using fun (i : ι) (j : Fin n) => exists_circleTurns_eq (g i) x₀ _
    (Circle.exp_surjective (g i x₀)).choose_spec (e.symm (Pi.single j 1))
  let M : (ι → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun c j => ∑ i, c i * m i j
      map_add' := fun c d => funext fun j => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => funext fun j => by simp [Finset.mul_sum, mul_assoc] }
  refine ⟨M, fun c hc => (turnsHom_eq_one_iff _ x₀).1 ?_⟩
  have hT : ∀ z, (turnsHom x₀ (∏ i, g i ^ c i)).toAdd z =
      ∑ i, c i • (turnsHom x₀ (g i)).toAdd z := fun z => by
    simp only [map_prod, map_zpow, toAdd_prod, toAdd_zpow, AddMonoidHom.finsetSum_apply]
    rfl
  refine Multiplicative.toAdd.injective (AddMonoidHom.ext fun z => ?_)
  obtain ⟨v, rfl⟩ := e.symm.surjective z
  rw [← Finset.univ_sum_single v, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show Pi.single j (v j) = v j • (Pi.single j 1 : Fin n → ℤ) by
      funext k; simp [Pi.single_apply],
    map_zsmul, map_zsmul, hT, show ∑ i, c i • (turnsHom x₀ (g i)).toAdd
      (e.symm (Pi.single j 1)) = ((M c j : ℤ) : ℝ) * (2 * π) from ?_, hc]
  · simp
  · simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, Int.cast_mul, mul_assoc, ← hm i j]
    rfl

/-- If first homology is free of rank `n`, a family of `k` maps to the circle none of whose
non-trivial products has a real lift has `k ≤ n`. -/
theorem card_le_of_products [PathConnectedSpace X] [LocallyPathConnectedSpace X] {x₀ : X} {n : ℕ}
    (e : AbelianizedFundamentalGroup X x₀ ≃+ (Fin n → ℤ)) {ι : Type} [Fintype ι]
      (g : ι → C(X, Circle))
    (h : ∀ c : ι → ℤ, (∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = (∏ i, g i ^ c i) x) → c = 0) :
    Fintype.card ι ≤ n := by
  obtain ⟨M, hM⟩ := exists_turnsMap e g
  have hi : Function.Injective M := (injective_iff_map_eq_zero M).2 fun c hc => h c (hM c hc)
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- If first homology is free of rank `n` there are `n` maps to the circle with independent
turns. -/
theorem exists_independent [T2Space X] [ParacompactSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X]
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SimplyConnectedSpace U) {x₀ : X} {n : ℕ}
    (e : AbelianizedFundamentalGroup X x₀ ≃+ (Fin n → ℤ)) :
    ∃ g : Fin n → C(X, Circle), ∀ c : Fin n → ℤ,
      (∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = (∏ i, g i ^ c i) x) → c = 0 := by
  classical
  choose g a ha hg using fun j : Fin n => exists_circleMap hloc x₀
    ((Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) j).comp e.toAddMonoidHom)
  refine ⟨g, fun c hc => funext fun j => ?_⟩
  have h1 := congrArg Multiplicative.toAdd ((turnsHom_eq_one_iff (∏ i, g i ^ c i) x₀).2 hc)
  have h2 := DFunLike.congr_fun h1 (e.symm (Pi.single j 1))
  simp only [map_prod, map_zpow, toAdd_prod, toAdd_zpow, toAdd_one, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.zero_apply] at h2
  have h3 : ∀ i, (turnsHom x₀ (g i)).toAdd (e.symm (Pi.single j 1)) =
      2 * π * ((Pi.single j 1 : Fin n → ℤ) i : ℝ) := fun i => by
    show circleTurns (g i) x₀ _ _ _ = _
    rw [circleTurns_eq (g i) x₀ _ (a i) _ (ha i), hg]
    simp
  simp only [AddMonoidHom.smul_apply, h3, Pi.single_apply] at h2
  simpa [Real.pi_ne_zero] using h2

end Canon.CircleMaps
