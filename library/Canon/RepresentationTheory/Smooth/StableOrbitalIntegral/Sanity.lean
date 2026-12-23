import Canon.RepresentationTheory.Smooth.StableOrbitalIntegral
import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints.GeneralLinear
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity
import Canon.Lemmas.ComplementaryLemmas.AlgebraicGroup.Circle
import Canon.Models.GeneralLinearCorep
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.ValuativeRel

/-!
# Tests of the standing hypotheses on a `p`-adic field and of spherical subgroups

* `ℚ_2` is a field of the fundamental lemma; no field of characteristic `2` is.
* An affine group is spherical in itself, and a closed subgroup that contains a spherical one is
  spherical.
* Every closed subgroup of a commutative group is spherical, over any field: for instance the
  trivial subgroup of the circle group over `ℝ`, whose representation on the real plane is
  irreducible.
* The trivial subgroup of `GL₂` over `ℚ` is not spherical.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AffineGroupScheme TensorProduct ValuativeRel

namespace AlgebraicGeometry.AffineGroupScheme.StableOrbitalIntegralSanity

/-- On `ℚ_[p]` the valuative order is the order of norms. -/
theorem padic_valuation_lt_iff {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]) :
    valuation ℚ_[p] a < valuation ℚ_[p] b ↔ ‖a‖ < ‖b‖ := by
  rw [← (valuation ℚ_[p]).vlt_iff_lt, (Padic.mulValuation (p := p)).vlt_iff_lt]
  have h1p : 1 < (p : ℝ) := mod_cast (Fact.out : p.Prime).one_lt
  by_cases hb : b = 0
  · simp [hb]
  by_cases ha : a = 0
  · simp [ha, hb]
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb,
    zpow_lt_zpow_iff_right₀ h1p]
  simp only [Padic.mulValuation, ha, hb, Valuation.coe_mk, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk, if_false]
  exact WithZero.exp_lt_exp

/-- The metric topology of `ℚ_[p]` is the valuative one. -/
instance padic_isValuativeTopology {p : ℕ} [Fact p.Prime] : IsValuativeTopology ℚ_[p] where
  mem_nhds_iff {s x} := by
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨ε, hε, hs⟩
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
      have hy : ((p : ℚ_[p]) ^ n) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine ⟨Units.mk0 (valuation ℚ_[p] ((p : ℚ_[p]) ^ n)) (by simpa using hy), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      apply hs
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact ((padic_valuation_lt_iff z _).1 hz).trans (by rwa [norm_pow])
    · rintro ⟨γ, hγ⟩
      obtain ⟨y, hy⟩ := valuation_surjective (γ : ValueGroupWithZero ℚ_[p])
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact γ.ne_zero (by rw [← hy, map_zero])
      refine ⟨‖y‖, norm_pos_iff.2 hy0, fun w hw => hγ ⟨w - x, ?_, add_sub_cancel _ _⟩⟩
      show valuation ℚ_[p] (w - x) < γ
      rw [← hy, padic_valuation_lt_iff, ← dist_eq_norm]
      exact hw

/-- `ℚ_[p]` is a nonarchimedean local field. -/
instance padic_isNonarchimedeanLocalField {p : ℕ} [Fact p.Prime] :
    IsNonarchimedeanLocalField ℚ_[p] where

/-- `ℚ_2` satisfies the standing hypotheses: it is a `2`-adic field of characteristic `0 ≠ 2`. The
condition is on `char F`, not on the residue characteristic (which is `2` here). -/
theorem isFundamentalLemmaField_padic_two : IsFundamentalLemmaField ℚ_[2] :=
  ⟨inferInstance, by rw [ringChar.eq_zero]; decide⟩

/-- No field of characteristic `2` satisfies the standing hypotheses. -/
theorem not_isFundamentalLemmaField_of_ringChar_eq_two {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] (h : ringChar F = 2) : ¬ IsFundamentalLemmaField F :=
  fun hF => hF.ringChar_ne_two h

section Spherical

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- Property.  An affine group is spherical in itself: a linear form fixed by the group has a stable
kernel, so an irreducible representation with a nonzero fixed form is a line. -/
theorem isSpherical_selfSub : (TorusExample.selfSub G).IsSpherical := by
  intro V _ _ _ ρ ⟨_, hirr⟩
  by_cases h0 : ∃ l : Module.Dual (AlgebraicClosure K) V, l ≠ 0 ∧
      ∀ (R : CommAlgCat.{u} (AlgebraicClosure K))
        (h : G.obj ((CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)).obj R)) (v : V),
        l.baseChange R (((ρ.app R).hom h).val (1 ⊗ₜ v)) = algebraMap _ R (l v)
  · obtain ⟨l, hl0, hl⟩ := h0
    have hker : LinearMap.ker l = ⊥ := by
      refine (hirr _ fun R g w => ComplementaryLemmas.mem_range_baseChange _ _ fun f => ?_).resolve_right
        fun h => hl0 (LinearMap.ker_eq_top.1 h)
      have key : ∀ x : R ⊗[AlgebraicClosure K] V,
          l (ComplementaryLemmas.contractForm f x) = f (l.baseChange R x) := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul r v => simp [Module.Dual.baseChange_apply_tmul, mul_comm]
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [LinearMap.mem_ker, key, hl, LinearMap.mem_ker.1 w.2, map_zero, map_zero]
    have hV : Module.rank (AlgebraicClosure K) V ≤ 1 := by
      simpa using LinearMap.rank_le_of_injective l (LinearMap.ker_eq_bot.1 hker)
    calc _ ≤ Module.rank (AlgebraicClosure K) (Module.Dual (AlgebraicClosure K) V) :=
          Submodule.rank_le _
      _ ≤ 1 := by rwa [Module.dual_rank_eq, Cardinal.lift_id]
  · push Not at h0
    refine le_trans (Submodule.rank_mono (t := ⊥) (Submodule.span_le.2 fun l hl => ?_)) (by simp)
    by_contra hl0
    obtain ⟨R, h, v, hne⟩ := h0 l hl0
    exact hne (hl R h v)

/-- Property.  A closed subgroup `H'` that contains a spherical subgroup `H` is spherical, as the
forms fixed by `H'` are fixed by `H`. -/
theorem isSpherical_mono {H H' : ClosedSubgroup G} (j : H.group ⟶ H'.group)
    (hj : j ≫ H'.ι = H.ι) (hH : H.IsSpherical) : H'.IsSpherical := by
  intro V _ _ _ ρ hirr
  refine le_trans (Submodule.rank_mono (Submodule.span_mono ?_)) (hH V ρ hirr)
  intro l hl
  rw [Set.mem_ofPred_eq] at hl ⊢
  intro R h v
  have e : (H.ι.app _).hom h = (H'.ι.app _).hom ((j.app _).hom h) :=
    congrArg (fun φ : H.group ⟶ G => (φ.app _).hom h) hj.symm
  rw [e]
  exact hl R ((j.app _).hom h) v

/-- Property.  Every closed subgroup of a commutative affine group is spherical, over any field:
over the algebraic closure the irreducible representations of the group are lines. -/
theorem isSpherical_of_commute (hG : ∀ (R : CommAlgCat.{u} K) (a b : G.obj R), a * b = b * a)
    (H : ClosedSubgroup G) : H.IsSpherical := by
  intro V _ _ _ ρ ⟨_, hirr⟩
  calc _ ≤ Module.rank (AlgebraicClosure K) (Module.Dual (AlgebraicClosure K) V) :=
        Submodule.rank_le _
    _ ≤ 1 := by
      rw [Module.dual_rank_eq, Cardinal.lift_id]
      exact ComplementaryLemmas.rank_le_one_of_commute ρ (fun R => hG _) hirr

/-- Property.  When the trivial subgroup is spherical, the irreducible representations over the
algebraic closure are lines, as the trivial group fixes all linear forms. -/
theorem rank_le_one_of_isSpherical_trivialSubgroup
    (hS : (ComplementaryLemmas.trivialSubgroup G).IsSpherical) {V : Type u} [AddCommGroup V]
    [Module (AlgebraicClosure K) V] [FiniteDimensional (AlgebraicClosure K) V] [Nontrivial V]
    (ρ : Representation (CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K) ⋙ G) V)
    (hirr : ∀ W : Submodule (AlgebraicClosure K) V,
      (∀ (R : CommAlgCat.{u} (AlgebraicClosure K))
        (g : G.obj ((CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)).obj R)) (w : W),
        ((ρ.app R).hom g).val (1 ⊗ₜ (w : V)) ∈ LinearMap.range (W.subtype.baseChange R)) →
      W = ⊥ ∨ W = ⊤) :
    Module.rank (AlgebraicClosure K) V ≤ 1 := by
  have key : ∀ S : Set (Module.Dual (AlgebraicClosure K) V), (∀ l, l ∈ S) →
      Module.rank (AlgebraicClosure K) (Submodule.span (AlgebraicClosure K) S) ≤ 1 →
        Module.rank (AlgebraicClosure K) V ≤ 1 := by
    intro S hS h
    rwa [Set.eq_univ_of_forall hS, Submodule.span_univ, rank_top, Module.dual_rank_eq,
      Cardinal.lift_id] at h
  refine key _ (fun l R h v => ?_) (hS V ρ ⟨inferInstance, hirr⟩)
  have h1 : (ρ.app R).hom (((ComplementaryLemmas.trivialSubgroup G).ι.app _).hom h) = 1 :=
    map_one (ρ.app R).hom
  rw [h1]
  change l.baseChange R (1 ⊗ₜ v) = _
  rw [Module.Dual.baseChange_apply_tmul, Algebra.algebraMap_eq_smul_one]

end Spherical

/-- Value.  The trivial subgroup of the circle group `x ^ 2 + y ^ 2 = 1` over `ℝ` is spherical. -/
theorem isSpherical_trivialSubgroup_circle :
    (ComplementaryLemmas.trivialSubgroup ComplementaryLemmas.circleGroup).IsSpherical :=
  isSpherical_of_commute (fun R (a b : ComplementaryLemmas.CirclePoint R) => mul_comm a b) _

/-- A subspace of a finite-dimensional vector space stable under every linear automorphism is `0`
or everything: an automorphism takes a vector `w ≠ 0` of it to any given vector `y ≠ 0`. -/
theorem eq_bot_or_eq_top_of_forall_linearEquiv {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (W : Submodule L V) (hW : ∀ e : V ≃ₗ[L] V, ∀ w ∈ W, e w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  refine Or.inr (eq_top_iff.2 fun y _ => ?_)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  by_cases hy : y = 0
  · exact hy ▸ W.zero_mem
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.toSpanNonzeroSingleton L V w hw0).symm ≪≫ₗ
      LinearEquiv.toSpanNonzeroSingleton L V y hy)
  have h1 := he (LinearEquiv.toSpanNonzeroSingleton L V w hw0 1)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h1
  simp only [LinearEquiv.toSpanNonzeroSingleton_apply, one_smul] at h1
  exact h1 ▸ hW e w hw

/-- Non-example.  The trivial subgroup of `GL₂` over `ℚ` is not spherical: over `ℚ̄` the standard
representation is irreducible of dimension two, and all its linear forms are fixed. -/
theorem not_isSpherical_trivialSubgroup_gl2 : ¬ (ComplementaryLemmas.trivialSubgroup
    (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ))).IsSpherical := by
  intro hS
  have hirr : ∀ W : Submodule (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[ℚ] (Fin 2 → ℚ)),
      (∀ (R : CommAlgCat.{0} (AlgebraicClosure ℚ))
        (g : (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)).obj
          ((CommAlgCat.restrictScalarsAlgebraMap ℚ (AlgebraicClosure ℚ)).obj R)) (w : W),
        (AlgebraicGroup.glFormEquiv ℚ (Fin 2 → ℚ) R g).val (1 ⊗ₜ w.1) ∈
          LinearMap.range (W.subtype.baseChange R)) → W = ⊥ ∨ W = ⊤ := by
    refine fun W hW => eq_bot_or_eq_top_of_forall_linearEquiv W fun e w hw => ?_
    obtain ⟨g, hg⟩ := (AlgebraicGroup.glFormEquiv ℚ (Fin 2 → ℚ)
      (.of (AlgebraicClosure ℚ) (AlgebraicClosure ℚ))).surjective
        ((LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).symm
          (LinearEquiv.baseChange _ (AlgebraicClosure ℚ) _ _ e))
    have h1 := hW (.of _ (AlgebraicClosure ℚ)) g ⟨w, hw⟩
    rw [hg] at h1
    refine ComplementaryLemmas.mem_of_tmul_mem_range W _ ?_
    have h2 : LinearEquiv.baseChange _ (AlgebraicClosure ℚ) _ _ e (1 ⊗ₜ w) = 1 ⊗ₜ e w := by simp
    exact h2 ▸ h1
  have hle := rank_le_one_of_isSpherical_trivialSubgroup hS
    (AlgebraicGroup.glFormIso ℚ (Fin 2 → ℚ)).hom hirr
  rw [Module.rank_baseChange, Cardinal.lift_id, rank_fin_fun] at hle
  norm_num at hle

end AlgebraicGeometry.AffineGroupScheme.StableOrbitalIntegralSanity
