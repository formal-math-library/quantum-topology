/-
The towers of the combs of boxes and their intertwiners.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxAssociativity
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.CombMaps
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxGauge
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxInputs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.HalfTurnBraid
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PathTower

/-!
# Towers of combs of boxes

The combs of boxes of a modular functor with the inputs of the genus-zero comparison are a tower
of path spaces whose blocks have the relations of the boxes and, by the braid relation of three
neighbouring half turns, the relation of cubes.  So two functors with the same inputs have maps of
the combs, the only ones commuting with the half turns up to a factor for each comb.

## Main results

* `FarTopology.ConformalBlocks.boxTurn_braid`: the braid relation on the combs.
* `FarTopology.ConformalBlocks.HasBoxInputs.isPathTower`,
  `FarTopology.ConformalBlocks.HasBoxInputs.hasBlockRelations`,
  `FarTopology.ConformalBlocks.HasBoxInputs.cube`: the tower and the relations of its blocks.
* `FarTopology.ConformalBlocks.exists_hasCombMaps`: the maps of the combs.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

open Combs (HasCombMaps)

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {β : Λ}

/-- **The braid relation of neighbouring half turns of boxes.** -/
theorem boxTurn_braid (V : BordismB.ModularFunctor Λ) {m i : ℕ} (hi : i + 2 < m) (x : Λ)
    (v : V.obj (boxComb β m x)) :
    boxTurn β V m i x (boxTurn β V m (i + 1) x (boxTurn β V m i x v)) =
      boxTurn β V m (i + 1) x (boxTurn β V m i x (boxTurn β V m (i + 1) x v)) := by
  rw [boxTurn, boxTurn, dif_pos (show i + 1 < m by omega), dif_pos (show i + 1 + 1 < m by omega)]
  have e : (⟨i, by omega⟩ + 1 : Fin (m + 1)) = ⟨i + 1, by omega⟩ := Fin.ext (by
    simp [Fin.val_add, show 1 % (m + 1) = 1 from Nat.one_mod_eq_one.2 (by omega),
      Nat.mod_eq_of_lt (show i + 1 < m + 1 by omega)])
  have hb := halfTurn_braid (n := m + 1) (by omega) (by omega) (⟨i, by omega⟩ : Fin (m + 1))
  rw [e] at hb
  have l₁ := (congrArg _ (map_map_standardHom (V := V)
      (halfTurn_apply (m + 1) (by omega) ⟨i, by omega⟩)
      (halfTurn_apply (m + 1) (by omega) ⟨i + 1, by omega⟩) (combLabel_swap β (by omega) x)
      (combLabel_swap β (by omega) x) v)).trans (map_map_standardHom _
      (halfTurn_apply (m + 1) (by omega) ⟨i, by omega⟩) _ (combLabel_swap β (by omega) x) v)
  have r₁ := (congrArg _ (map_map_standardHom (V := V) (halfTurn_apply (m + 1) (by omega)
      ⟨i + 1, by omega⟩) (halfTurn_apply (m + 1) (by omega) ⟨i, by omega⟩)
      (combLabel_swap β (by omega) x) (combLabel_swap β (by omega) x) v)).trans
      (map_map_standardHom _ (halfTurn_apply (m + 1) (by omega) ⟨i + 1, by omega⟩) _
      (combLabel_swap β (by omega) x) v)
  exact l₁.trans ((congrArg (fun f => V.map f v) (standardHom_congr hb _ _ _ _ 0)).trans r₁.symm)

variable {I : ℕ → Type} {edge : ∀ m, I m → I (m + 1) → Prop} {out : ∀ m, I m → Λ}

variable (β out) in
/-- The scalar of an edge: the quotient of the twists of its ends and of the box. -/
def boxScalar (θ : Λ → ℂ) (m : ℕ) (μ : I m) (ν : I (m + 1)) : ℂ :=
  θ (out (m + 1) ν) / (θ (out m μ) * θ β)

variable {θ : Λ → ℂ} {a b w : ℂ} {V W : BordismB.ModularFunctor Λ} [∀ m, Fintype (I m)]
  {cP : ∀ m, BlockMap m 2} {P : ∀ m, BlockGlueing m 2 (cP m)} {cQ : ∀ m, BlockMap m 3}
  {Q : ∀ m, BlockGlueing m 3 (cQ m)}

/-- **The combs of boxes are a tower of path spaces.** -/
theorem HasBoxInputs.isPathTower (hV : HasBoxInputs β edge out θ a b w V)
    (hP : ∀ m, IsBlockNumbered (P m)) (hQ : ∀ m, IsBlockNumbered (Q m))
    (hL : ∀ m, LiftsLeft (P m)) (hR : ∀ m, LiftsRight (Q m))
    (hcomm : ∀ (m : ℕ) (y : (standardSphere (m + 3)).surface.carrier),
      y ∉ Set.range (P (m + 1)).seam → y ∉ Set.range (Q m).seam →
        Equiv.sumAssoc _ _ _ (Sum.map (P m).collapse id ((P (m + 1)).collapse y)) =
          Sum.map id (P 2).collapse ((Q m).collapse y)) :
    IsPathTower edge (fun m => boxBlock β edge out V (hP 2) m)
      (fun m μ ν => boxStep β edge out V (hP m) μ ν)
      (fun m i ν => boxTurn β V m i (out m ν)) where
  root := hV.paths.root
  step_eq_zero m μ ν h := by
    refine LinearMap.ext fun v => ?_
    have h0 : pantsForm β edge out V m μ ν = (0 : ℂ) • pantsForm β edge out V m μ ν := by
      rw [zero_smul, pantsForm, if_neg h]
    show contract _ _ = _
    rw [h0, contract_smul, zero_smul, LinearMap.zero_apply]
  block_eq_zero _ _ _ _ _ h := boxBlock_eq_zero (hP 2) h
  ext m ν x hx := eq_zero_of_boxStep hV.paths P hP hx
  exists_eq m ν f := exists_boxStep_eq hV.paths (hP m) ν f
  step_turn m i hi μ ν x := boxStep_boxTurn hi (hP m) (hL m) μ ν x
  step_step_turn m σ ρ' ν x :=
    boxStep_boxStep_boxTurn hV.paths (hP m) (hP (m + 1)) (hQ m) (hR m) (hP 2)
      (pairComponent_assoc_boxSteps V (hP m) (hP (m + 1)) (hQ m) (hP 2) (hcomm m)) σ ρ' ν x

/-- **The blocks have the relations of the boxes.** -/
theorem HasBoxInputs.hasBlockRelations [∀ m, DecidableEq (I m)]
    (hV : HasBoxInputs β edge out θ a b w V) (hθ0 : ∀ x, θ x ≠ 0)
    (hθd : ∀ x, θ (LabelSet.dual x) = θ x) (hP : ∀ m, IsBlockNumbered (P m))
    (hL : ∀ m, LiftsLeft (P m)) :
    HasBlockRelations edge a b (boxScalar β out θ) (fun m => boxBlock β edge out V (hP 2) m) where
  eq_zero _ _ _ _ _ h := boxBlock_eq_zero (hP 2) h
  quadratic m σ ρ' ρ'' ν h₁ h₂ :=
    sum_boxBlock_mul hV.paths (hP 2) (hL 2) hV.quadratic m σ ρ' ρ'' ν h₁ h₂
  twist m σ ρ' ρ'' ν h₁ h₂ :=
    sum_boxBlock_twist hV.paths (hP 2) (hL 2) θ hθ0 hθd hV.turn m σ ρ' ρ'' ν h₁ h₂

/-- **The blocks have the relation of cubes.** -/
theorem HasBoxInputs.cube (hV : HasBoxInputs β edge out θ a b w V) {x : ∀ m, I m → I (m + 1) → ℂ}
    (H : IsBoxGraph edge a b x)
    (hP : ∀ m, IsBlockNumbered (P m)) (hQ : ∀ m, IsBlockNumbered (Q m))
    (hL : ∀ m, LiftsLeft (P m)) (hR : ∀ m, LiftsRight (Q m))
    (hcomm : ∀ (m : ℕ) (y : (standardSphere (m + 3)).surface.carrier),
      y ∉ Set.range (P (m + 1)).seam → y ∉ Set.range (Q m).seam →
        Equiv.sumAssoc _ _ _ (Sum.map (P m).collapse id ((P (m + 1)).collapse y)) =
          Sum.map id (P 2).collapse ((Q m).collapse y))
    (m : ℕ) (σ : I m) (p q r : I (m + 1)) (pq qr pr : I (m + 1 + 1)) (ν : I (m + 1 + 1 + 1))
    (hp : edge m σ p) (hq : edge m σ q) (hr : edge m σ r) (hppq : edge _ p pq)
    (hqpq : edge _ q pq) (hqqr : edge _ q qr) (hrqr : edge _ r qr) (hppr : edge _ p pr)
    (hrpr : edge _ r pr) (hpq : edge _ pq ν) (hqr : edge _ qr ν) (hpr : edge _ pr ν)
    (hne : p ≠ r) (hne' : pq ≠ qr) :
    boxBlock β edge out V (hP 2) m σ p q pq * boxBlock β edge out V (hP 2) (m + 1) q pq qr ν *
        boxBlock β edge out V (hP 2) m σ q r qr =
      boxBlock β edge out V (hP 2) (m + 1) p pq pr ν * boxBlock β edge out V (hP 2) m σ p r pr *
        boxBlock β edge out V (hP 2) (m + 1) r pr qr ν :=
  (hV.isPathTower hP hQ hL hR hcomm).cube hV.paths.pred
    (fun k ν' v => boxTurn_braid V (by omega) _ v) hp hq hr hppq hqpq hqqr hrqr hppr hrpr hpq hqr
    hpr (fun u h h' => H.below m u q pq qr h h' hqpq hqqr hne')
    (fun v h h' _ => by_contra fun hv => hne (H.below m p r v pr h hppr h' hrpr hv))

/-- **The spaces of the combs along the graph are not zero.** -/
theorem HasBoxInputs.nontrivial_boxComb (hV : HasBoxInputs β edge out θ a b w V)
    (hF : HasBlockFrames) (m : ℕ) (μ : I m) : Nontrivial (V.obj (boxComb β m (out m μ))) := by
  obtain ⟨cP, P, cQ, Q, cR, R, hnum, hlifts, hcomm⟩ := hF
  exact (hV.isPathTower (fun m => (hnum m).1) (fun m => (hnum m).2.1) (fun m => (hlifts m).1)
    (fun m => (hlifts m).2.2.1) hcomm).nontrivial hV.paths.pred m μ

omit [∀ m, Fintype (I m)] in
/-- **A comb with a space has the label of a vertex at its last point.** -/
theorem HasBoxInputs.exists_out_eq (hV : HasBoxInputs β edge out θ a b w V) (hF : HasBlockFrames)
    {m : ℕ} {x : Λ} (h : Nontrivial (V.obj (boxComb β m x))) : ∃ μ, out m μ = x := by
  obtain ⟨cP, P, cQ, Q, cR, R, hnum, -, -⟩ := hF
  by_contra hx
  push Not at hx
  exact not_subsingleton_iff_nontrivial.2 h
    (subsingleton_boxComb hV.paths P (fun m => (hnum m).1) m x fun μ e => hx μ e.symm)

/-- **Two functors with the inputs of boxes have maps of the combs.** -/
theorem exists_hasCombMaps [Subsingleton (I 0)] (H : IsBoxGraph edge a b (boxScalar β out θ))
    (hθ0 : ∀ x, θ x ≠ 0) (hθd : ∀ x, θ (LabelSet.dual x) = θ x)
    (hV : HasBoxInputs β edge out θ a b w V) (hW : HasBoxInputs β edge out θ a b w W)
    (hF : HasBlockFrames) : ∃ Φ, HasCombMaps β V W Φ := by
  classical
  obtain ⟨cP, P, cQ, Q, cR, R, hnum, hlifts, hcomm⟩ := hF
  have hP := fun m => (hnum m).1
  have hQ := fun m => (hnum m).2.1
  have hL := fun m => (hlifts m).1
  have hR := fun m => (hlifts m).2.2.1
  have := H.subsingleton_one
  have T := hV.isPathTower hP hQ hL hR hcomm
  have T' := hW.isPathTower hP hQ hL hR hcomm
  have rV := hV.hasBlockRelations hθ0 hθd hP hL
  have rW := hW.hasBlockRelations hθ0 hθd hP hL
  obtain ⟨c, hc, hgc⟩ := H.exists_scalars rV rW (by
    rintro f hf m σ p q r pq qr pr ν hp hq hr h1 h2 h3 h4 h5 h6 h7 h8 h9 - - hne hne' - -
    rcases hf with rfl | rfl
    · exact hV.cube H hP hQ hL hR hcomm m σ p q r pq qr pr ν hp hq hr h1 h2 h3 h4 h5 h6 h7 h8 h9
        hne hne'
    · exact hW.cube H hP hQ hL hR hcomm m σ p q r pq qr pr ν hp hq hr h1 h2 h3 h4 h5 h6 h7 h8 h9
        hne hne')
  obtain ⟨Φ₀, hbij, -, hturn⟩ := T.exists_intertwiner T' c hc hgc
  -- a bijection of every comb which commutes with the half turns
  have hex : ∀ m x, ∃ F : V.obj (boxComb β m x) →ₗ[ℂ] W.obj (boxComb β m x),
      Function.Bijective F ∧ ∀ i v, F (boxTurn β V m i x v) = boxTurn β W m i x (F v) := by
    intro m x
    by_cases hx : ∃ μ, out m μ = x
    · obtain ⟨μ, rfl⟩ := hx
      refine ⟨Φ₀ m μ, hbij m μ, fun i v => ?_⟩
      by_cases hi : i + 1 < m
      · exact hturn m i hi μ v
      · simp only [boxTurn, dif_neg hi, LinearMap.id_apply]
    · push Not at hx
      have h1 := subsingleton_boxComb hV.paths P hP m x fun μ e => hx μ e.symm
      have h2 := subsingleton_boxComb hW.paths P hP m x fun μ e => hx μ e.symm
      exact ⟨0, ⟨fun u v _ => Subsingleton.elim u v, fun u => ⟨0, Subsingleton.elim _ _⟩⟩,
        fun i v => Subsingleton.elim _ _⟩
  choose Φ hΦb hΦt using hex
  -- the endomorphisms which commute with the half turns
  have schur : ∀ m μ μ' (S : V.obj (boxComb β m (out m μ)) →ₗ[ℂ] V.obj (boxComb β m (out m μ'))),
      (∀ i, i + 1 < m → ∀ v, S (boxTurn β V m i (out m μ) v) =
        boxTurn β V m i (out m μ') (S v)) →
      (μ ≠ μ' → S = 0) ∧ ∀ h : μ = μ', ∃ k : ℂ, ∀ v, S v = k • (h ▸ v) :=
    T.schur hV.paths.pred (fun m u u' ν h h' hne => (H.meet m u u' ν h h' hne).exists) H.below
      (fun m ρ u u' ν h1 h2 h3 h4 hne =>
        left_ne_zero_of_mul (H.offDiag_ne_zero rV h1 h2 h3 h4 hne))
      (fun m σ ρ ν ν' h1 h2 h3 hne hone => H.diag_ne_diag rV h1 h2 h3 hne hone)
  -- a map commuting with the half turns, followed by the inverse
  have back : ∀ m x y (S : V.obj (boxComb β m x) →ₗ[ℂ] W.obj (boxComb β m y)),
      (∀ i v, S (boxTurn β V m i x v) = boxTurn β W m i y (S v)) →
      ∃ S₀ : V.obj (boxComb β m x) →ₗ[ℂ] V.obj (boxComb β m y), (∀ v, Φ m y (S₀ v) = S v) ∧
        ∀ i v, S₀ (boxTurn β V m i x v) = boxTurn β V m i y (S₀ v) := fun m x y S hS => by
    let E := LinearEquiv.ofBijective (Φ m y) (hΦb m y)
    refine ⟨E.symm.toLinearMap ∘ₗ S, fun v => E.apply_symm_apply (S v), fun i v => ?_⟩
    refine (hΦb m y).1 ((E.apply_symm_apply _).trans ((hS i v).trans ?_))
    exact ((hΦt m y i _).trans (congrArg _ (E.apply_symm_apply _))).symm
  refine ⟨Φ, hΦb, fun m i x v => hΦt m x i v, fun m x S hS => ?_, fun m x y hne S hS => ?_⟩
  · obtain ⟨S₀, h₀, ht⟩ := back m x x S hS
    by_cases hx : ∃ μ, out m μ = x
    · obtain ⟨μ, rfl⟩ := hx
      obtain ⟨k, hk⟩ := (schur m μ μ S₀ fun i _ v => ht i v).2 rfl
      refine ⟨k, LinearMap.ext fun v => ?_⟩
      rw [← h₀, hk, map_smul, LinearMap.smul_apply]
    · push Not at hx
      have := subsingleton_boxComb hW.paths P hP m x fun μ e => hx μ e.symm
      exact ⟨0, LinearMap.ext fun v => Subsingleton.elim _ _⟩
  · obtain ⟨S₀, h₀, ht⟩ := back m x y S hS
    by_cases hy : ∃ μ, out m μ = y
    · by_cases hx : ∃ μ, out m μ = x
      · obtain ⟨μ, rfl⟩ := hx
        obtain ⟨μ', rfl⟩ := hy
        refine LinearMap.ext fun v => ?_
        rw [← h₀, (schur m μ μ' S₀ fun i _ v => ht i v).1 fun e => hne (congrArg _ e),
          LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
      · push Not at hx
        have := subsingleton_boxComb hV.paths P hP m x fun μ e => hx μ e.symm
        exact LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero]
    · push Not at hy
      have := subsingleton_boxComb hW.paths P hP m y fun μ e => hy μ e.symm
      exact LinearMap.ext fun v => Subsingleton.elim _ _

end FarTopology.ConformalBlocks
