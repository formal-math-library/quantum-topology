import Canon.Other.Proofs.Lemmas.Topology.CircleMaps

/-!
# Homotopy classes of maps to the circle

Two maps to the circle are homotopic as soon as they agree on loops: in particular the
composites of one map with two maps that carry every loop to loops conjugate along one path are
homotopic. A map on a space with the fundamental group of a larger one extends to it up to
homotopy.

## Main results

* `CircleMaps.homotopic_comp_of_conjugate`
* `CircleMaps.exists_comp_homotopic`
-/

noncomputable section

open Set Function
open scoped unitInterval Real

namespace Canon.CircleMaps

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Lifts of homotopic paths of the circle with one start have one end. -/
theorem lift_one_eq {z w : Circle} {γ δ : Path z w} (h : γ.Homotopic δ) {Γ Δ : C(I, ℝ)}
    (hΓ : ∀ t, Circle.exp (Γ t) = γ t) (hΔ : ∀ t, Circle.exp (Δ t) = δ t) (h0 : Γ 0 = Δ 0) :
    Γ 1 = Δ 1 := by
  have hγ : (γ.toContinuousMap) 0 = Circle.exp (Γ 0) := (hΓ 0).symm
  have hδ : (δ.toContinuousMap) 0 = Circle.exp (Γ 0) := by rw [h0]; exact (hΔ 0).symm
  have e := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel h (Γ 0) hγ hδ
  have e1 : Γ = Circle.isCoveringMap_exp.liftPath γ.toContinuousMap (Γ 0) hγ :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext hΓ, rfl⟩
  have e2 : Δ = Circle.isCoveringMap_exp.liftPath δ.toContinuousMap (Γ 0) hδ :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext hΔ, h0.symm⟩
  rw [e1, e2]
  exact e

/-- Maps to the circle with the same turns are homotopic. -/
theorem homotopic_of_circleTurns_eq [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {f g : C(X, Circle)} {x₀ : X} {a b : ℝ} (ha : Circle.exp a = f x₀) (hb : Circle.exp b = g x₀)
    (h : circleTurns f x₀ a ha = circleTurns g x₀ b hb) : f.Homotopic g := by
  have ht : turnsHom x₀ (g * f⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
    refine congrArg Multiplicative.ofAdd ?_
    rw [circleTurns_eq g x₀ _ b _ hb, circleTurns_eq f x₀ _ a _ ha, h]
  obtain ⟨θ, hθ⟩ := (turnsHom_eq_one_iff _ x₀).1 ht
  refine ⟨{
    toFun := fun q => f q.2 * Circle.exp (q.1 * θ q.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp [hθ] }⟩

/-- Composites of a map to the circle with maps that carry loops to loops conjugate along one path
are homotopic. -/
theorem homotopic_comp_of_conjugate [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (p p' : C(X, Y)) (α : C(Y, Circle)) {x₀ : X} (q : Path (p x₀) (p' x₀))
    (h : ∀ c : Path x₀ x₀,
      ((c.map p.continuous).trans q).Homotopic (q.trans (c.map p'.continuous))) :
    (α.comp p).Homotopic (α.comp p') := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (α (p x₀))
  obtain ⟨K, hK, hK0⟩ := Circle.isCoveringMap_exp.exists_path_lifts (α.comp q.toContinuousMap) a
    (by simp [ha])
  have hK' : ∀ t, Circle.exp (K t) = α (q t) := fun t => congrFun hK t
  have hb : Circle.exp (K 1) = (α.comp p') x₀ := by rw [hK', q.target]; rfl
  refine homotopic_of_circleTurns_eq (a := a) (b := K 1) ha hb (AddMonoidHom.ext fun z => ?_)
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective z.toMul
  obtain rfl : abelianizedClass γ = z := congrArg Additive.ofMul hγ
  obtain ⟨c, rfl⟩ := Quotient.exists_rep γ
  obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ((α.comp p).comp c.toContinuousMap) a (by simp [ha])
  obtain ⟨L', hL', hL'0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ((α.comp p').comp c.toContinuousMap) (K 1) (by simp [hb])
  show circleTurns _ x₀ a ha (abelianizedClass (FundamentalGroup.fromPath ⟦c⟧)) =
    circleTurns _ x₀ (K 1) hb (abelianizedClass (FundamentalGroup.fromPath ⟦c⟧))
  rw [circleTurns_abelianizedClass (α.comp p) x₀ a ha c L hL0 fun t => congrFun hL t,
    circleTurns_abelianizedClass (α.comp p') x₀ (K 1) hb c L' hL'0 fun t => congrFun hL' t]
  have h1 : Circle.exp (L 1 - a) = 1 := by
    rw [Circle.exp_sub, show Circle.exp (L 1) = α (p (c 1)) from congrFun hL 1, c.target, ← ha,
      div_self']
  let K' : C(I, ℝ) := K + ContinuousMap.const I (L 1 - a)
  let Γ : Path a (K' 1) := (⟨L, hL0, rfl⟩ : Path a (L 1)).trans
    (⟨K', by simp [K', hK0], rfl⟩ : Path (L 1) (K' 1))
  let Δ : Path a (L' 1) := (⟨K, hK0, rfl⟩ : Path a (K 1)).trans
    (⟨L', hL'0, rfl⟩ : Path (K 1) (L' 1))
  have e := lift_one_eq (Γ := Γ.toContinuousMap) (Δ := Δ.toContinuousMap)
    ((h c).map α) (fun t => ?_) (fun t => ?_) (Γ.source.trans Δ.source.symm)
  · have e' : K' 1 = L' 1 := Γ.target.symm.trans (e.trans Δ.target)
    simp only [K', ContinuousMap.add_apply, ContinuousMap.const_apply] at e'
    linarith
  · show Circle.exp (Γ t) = α (((c.map p.continuous).trans q) t)
    simp only [Γ, Path.trans_apply]
    split_ifs
    · exact congrFun hL _
    · show Circle.exp (K _ + (L 1 - a)) = _
      rw [Circle.exp_add, h1, mul_one, hK']
  · show Circle.exp (Δ t) = α ((q.trans (c.map p'.continuous)) t)
    simp only [Δ, Path.trans_apply]
    split_ifs
    · exact hK' _
    · exact congrFun hL' _

/-- A map to the circle on a space with the fundamental group of a larger one is, up to homotopy,
the restriction of a map on the larger one. -/
theorem exists_comp_homotopic [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [T2Space Y] [ParacompactSpace Y] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hloc : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ SimplyConnectedSpace U)
    (ι : C(X, Y)) {x₀ : X} (hι : Bijective (FundamentalGroup.map ι x₀)) (f : C(X, Circle)) :
    ∃ α : C(Y, Circle), (α.comp ι).Homotopic f := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (f x₀)
  choose k hk using fun γ : FundamentalGroup X x₀ =>
    exists_circleTurns_eq f x₀ a ha (abelianizedClass γ)
  have hadd : ∀ γ δ, k (γ * δ) = k γ + k δ := fun γ δ => by
    have e : circleTurns f x₀ a ha (abelianizedClass (γ * δ)) =
        circleTurns f x₀ a ha (abelianizedClass γ) + circleTurns f x₀ a ha
          (abelianizedClass δ) := by
      rw [← map_add]
      exact congrArg _ (congrArg Additive.ofMul (map_mul Abelianization.of γ δ))
    rw [hk, hk, hk, ← add_mul] at e
    exact_mod_cast mul_right_cancel₀ (by positivity) e
  let κ : FundamentalGroup X x₀ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun γ => Multiplicative.ofAdd (k γ)) fun γ δ => by rw [hadd]; rfl
  let inv := MulEquiv.ofBijective (FundamentalGroup.map ι x₀) hι
  let φ : AbelianizedFundamentalGroup Y (ι x₀) →+ ℤ :=
    (Abelianization.lift (κ.comp inv.symm.toMonoidHom)).toAdditiveLeft
  obtain ⟨α, b, hb, hα⟩ := exists_circleMap hloc (ι x₀) φ
  refine ⟨α, homotopic_of_circleTurns_eq (f := α.comp ι) hb ha (AddMonoidHom.ext fun z => ?_)⟩
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective z.toMul
  obtain rfl : abelianizedClass γ = z := congrArg Additive.ofMul hγ
  obtain ⟨c, rfl⟩ := Quotient.exists_rep γ
  obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ((α.comp ι).comp c.toContinuousMap) b (by simp [hb])
  show circleTurns _ x₀ b hb (abelianizedClass (FundamentalGroup.fromPath ⟦c⟧)) =
    circleTurns f x₀ a ha (abelianizedClass (FundamentalGroup.fromPath ⟦c⟧))
  rw [circleTurns_abelianizedClass (α.comp ι) x₀ b hb c L hL0 fun t => congrFun hL t,
    ← circleTurns_abelianizedClass α (ι x₀) b hb (c.map ι.continuous) L hL0
      fun t => congrFun hL t, hα, hk]
  have e : φ (abelianizedClass (FundamentalGroup.fromPath ⟦c.map ι.continuous⟧)) =
      k (FundamentalGroup.fromPath ⟦c⟧) := by
    show (κ (inv.symm (inv (FundamentalGroup.fromPath ⟦c⟧)))).toAdd = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  rw [e]
  ring

end Canon.CircleMaps

end
