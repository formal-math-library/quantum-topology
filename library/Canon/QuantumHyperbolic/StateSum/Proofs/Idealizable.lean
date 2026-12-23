/-
Cocycles idealizable at `0`.
-/
import Canon.Lemmas.SpineCalculus.Derived.LinkCurves
import Canon.Lemmas.SpineCalculus.PathCocycle
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.GenericVectors

/-!
# Idealizable cocycles

A representation of the fundamental group is the class of a path holonomy.  Read on the edges of a
triangulation and changed by gauges at the vertices that take `0` to points in general position,
it becomes a cocycle whose values from any vertex of a tetrahedron move `0` to four distinct
points of `ℂ`.

## Main results

* `SpineCalculus.exists_inClass`: every representation is the class of a path holonomy.
* `SpineCalculus.exists_idealizable_cocycle`: every representation has such a cocycle.
-/

noncomputable section

open TuraevViro QuantumHyperbolic
open scoped Matrix MatrixGroups

namespace SpineCalculus

/-- Every representation of the fundamental group is the class of a path holonomy. -/
theorem exists_inClass {W : Type*} [TopologicalSpace W] [PathConnectedSpace W] {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* PSL2) : ∃ P : PathHolonomy W, P.InClass ρ := by
  let base : ∀ p, Path.Homotopic.Quotient x₀ p := fun p =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ p)
  let P : PathHolonomy W :=
    { toFun := fun {x y} γ => (ρ (FundamentalGroup.fromPath
        (((base x).trans (Path.Homotopic.Quotient.mk γ)).trans (base y).symm)))⁻¹
      homotopic := fun h => by rw [Path.Homotopic.Quotient.eq.2 h]
      trans := fun {x y z} γ γ' => by
        rw [← mul_inv_rev, ← map_mul, FundamentalGroup.mul_def, Path.Homotopic.Quotient.mk_trans]
        refine congrArg (fun g => (ρ (FundamentalGroup.fromPath g))⁻¹) ?_
        simp only [Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (base y).symm (base y),
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] }
  refine ⟨P, (ρ (FundamentalGroup.fromPath (base x₀)))⁻¹, fun ℓ => ?_⟩
  have e : FundamentalGroup.fromPath
      (((base x₀).trans (Path.Homotopic.Quotient.mk ℓ)).trans (base x₀).symm) =
      (FundamentalGroup.fromPath (base x₀))⁻¹ *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) *
          FundamentalGroup.fromPath (base x₀) := by
    show _ = (base x₀).trans ((Path.Homotopic.Quotient.mk ℓ).trans (base x₀).symm)
    rw [Path.Homotopic.Quotient.trans_assoc]
  show (ρ (FundamentalGroup.fromPath
      (((base x₀).trans (Path.Homotopic.Quotient.mk ℓ)).trans (base x₀).symm)))⁻¹ = _
  rw [e, map_mul, map_mul, map_inv]
  group

/-- A conjugate by classes of matrices moves a vector as the product of the lifts, up to a
non-zero scalar. -/
theorem exists_moveVec_gauge (A B : SL(2, ℂ)) (g : PSL2) (v : Fin 2 → ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ moveVec ((QuotientGroup.mk A : PSL2)⁻¹ * g * (QuotientGroup.mk B : PSL2)) v =
      c • ((A⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        moveVec g ((B : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) := by
  obtain ⟨ε, hε, e⟩ := exists_sq_eq_one_coe_eq_smul (A := A⁻¹ * Quotient.out g * B)
    (B := Quotient.out ((QuotientGroup.mk A : PSL2)⁻¹ * g * (QuotientGroup.mk B : PSL2))) (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.out_eq', QuotientGroup.out_eq'])
  refine ⟨ε, fun h => by simp [h] at hε, ?_⟩
  rw [moveVec, e]
  simp only [moveVec, Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, mul_assoc]

/-- On a triangulation of a path-connected space whose edges have distinct ends, every
representation of the fundamental group in `PSL(2, ℂ)` is represented by a cocycle whose values
from any vertex of a tetrahedron move `0` to four distinct points of `ℂ`. -/
theorem exists_idealizable_cocycle {W : Type*} [TopologicalSpace W] [PathConnectedSpace W]
    (T : GluedTetrahedra W) (h : ∀ t a, ¬ T.ideal t a)
    (hne : ∀ t a b, a ≠ b → corner T h t a ≠ corner T h t b) {x₀ : W}
    (ρ : FundamentalGroup W x₀ →* PSL2) :
    ∃ z : T.Tet → Fin 4 → Fin 4 → PSL2, IsCocycle T z ∧ Represents T h z ρ ∧
      (∀ t i j, moveVec (z t i j) ![0, 1] 1 ≠ 0) ∧
      ∀ t i j k, j ≠ k → det2 (moveVec (z t i j) ![0, 1]) (moveVec (z t i k) ![0, 1]) ≠ 0 := by
  obtain ⟨P, g₀, hg₀⟩ := exists_inClass ρ
  let A : T.Tet → Fin 4 → Fin 4 → PSL2 := fun t a b => P.toFun (edgePath T h t a b)
  have hA : ∀ t a b c, A t a b * A t b c = A t a c := fun t a b c => by
    simp only [A, ← P.trans]
    exact (P.homotopic (edgePath_homotopic_trans T h t a b c)).symm
  -- vectors in general position: the first coordinates give the gauges, the other the conditions
  obtain ⟨u, hu, hu'⟩ := exists_vectors_det2_ne_zero_avoiding
    (fun i : {x : T.Tet × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2} => corner T h i.1.1 i.1.2.1)
    (fun i => corner T h i.1.1 i.1.2.2) (fun i => hne _ _ _ i.2)
    (fun i => A i.1.1 i.1.2.1 i.1.2.2)
    (fun k : (T.Tet × Fin 4) ⊕ (T.Tet × Fin 4 × Fin 4) =>
      k.elim (fun p => corner T h p.1 p.2) fun p => corner T h p.1 p.2.2)
    (fun k => k.elim (fun _ => ![0, 1]) fun p => moveVec (A p.1 p.2.1 p.2.2)⁻¹ ![0, 1])
    (fun k => by
      rcases k with p | p
      · exact fun h0 => one_ne_zero (congrFun h0 1)
      · intro h0
        have h1 := det2_moveVec (A p.1 p.2.1 p.2.2)⁻¹ ![0, 1] ![1, 0]
        rw [show moveVec (A p.1 p.2.1 p.2.2)⁻¹ ![0, 1] = 0 from h0] at h1
        simp [det2] at h1)
  have hu0 : ∀ t a, u (corner T h t a) 0 ≠ 0 := fun t a h0 =>
    hu' (.inl (t, a)) (by simp [det2, h0])
  classical
  let Γ : W → SL(2, ℂ) := fun p => if hp : u p 0 = 0 then 1 else
    ⟨!![0, u p 0; -1 / u p 0, u p 1], by rw [Matrix.det_fin_two_of]; field_simp; ring⟩
  have hΓ : ∀ t a, (Γ (corner T h t a) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![0, u (corner T h t a) 0; -1 / u (corner T h t a) 0, u (corner T h t a) 1] := fun t a => by
    simp [Γ, hu0 t a]
  have hv : ∀ t a, (Γ (corner T h t a) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![0, 1] =
      u (corner T h t a) := fun t a => by
    rw [hΓ]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let g : W → PSL2 := fun p => QuotientGroup.mk (Γ p)
  let z : T.Tet → Fin 4 → Fin 4 → PSL2 := fun t a b =>
    (g (corner T h t a))⁻¹ * A t a b * g (corner T h t b)
  have hmul : ∀ t a b c, z t a b * z t b c = z t a c := fun t a b c => by
    simp only [z, ← hA t a b c]
    group
  refine ⟨z, ⟨hmul, fun f a b ha hb => ?_⟩,
    ⟨fun p ξ => g₀⁻¹ * Quotient.lift P.toFun (fun _ _ h => P.homotopic h) ξ * g p,
      fun t a b ξ => ?_, fun p ℓ ξ => ?_⟩, fun t i j => ?_, fun t i j k hjk => ?_⟩
  · have e := P.apply_congr (edgePath T h (T.side (f, true)).1 (T.perm f a) (T.perm f b))
      (edgePath T h (T.side (f, false)).1 a b) (edgePath_perm h f ha hb)
    have hc : ∀ c, c ≠ (T.side (f, false)).2 →
        corner T h (T.side (f, true)).1 (T.perm f c) = corner T h (T.side (f, false)).1 c :=
      fun c hc' => by
        have e' := edgePath_perm h f hc' hc' 0
        rwa [Path.source, Path.source] at e'
    simp only [z, A, e, hc a ha, hc b hb]
  · induction ξ using Path.Homotopic.Quotient.ind with | mk ξ =>
    show g₀⁻¹ * P.toFun (ξ.trans (edgePath T h t a b)) * _ = g₀⁻¹ * P.toFun ξ * _ * _
    simp only [z, A, P.trans]
    group
  · induction ξ using Path.Homotopic.Quotient.ind with | mk ξ =>
    induction ℓ using Path.Homotopic.Quotient.ind with | mk ℓ =>
    show g₀⁻¹ * P.toFun (ℓ.trans ξ) * _ = _ * (g₀⁻¹ * P.toFun ξ * _)
    rw [P.trans, hg₀]
    group
  · obtain ⟨c, hc, e⟩ := exists_moveVec_gauge (Γ (corner T h t i)) (Γ (corner T h t j))
      (A t i j) ![0, 1]
    rw [show z t i j = _ from rfl, e, hv, Matrix.SpecialLinearGroup.coe_inv, hΓ,
      Matrix.adjugate_fin_two_of]
    have h1 := hu' (.inr (t, i, j))
    simp only [Sum.elim_inr] at h1
    rw [← det2_moveVec (A t i j)] at h1
    obtain ⟨ε, hε, e'⟩ := moveVec_mul (A t i j) (A t i j)⁻¹ ![0, 1]
    obtain ⟨ε', hε', e''⟩ := moveVec_one ![0, 1]
    rw [mul_inv_cancel, e''] at e'
    have he : moveVec (A t i j) (moveVec (A t i j)⁻¹ ![0, 1]) = (ε * ε') • ![0, 1] := by
      have := congrArg (ε • ·) e'
      simp only [smul_smul, ← sq, hε, one_smul] at this
      exact this.symm
    rw [he] at h1
    simp [det2] at h1
    simp [dotProduct, Fin.sum_univ_two, hc, hu0 t i, h1]
  · obtain ⟨c, hc, e⟩ := exists_moveVec_gauge (Γ (corner T h t i)) (Γ (corner T h t j))
      (A t i j) ![0, 1]
    obtain ⟨d, hd, e'⟩ := exists_moveVec_gauge (Γ (corner T h t i)) (Γ (corner T h t k))
      (A t i k) ![0, 1]
    rw [show z t i j = _ from rfl, show z t i k = _ from rfl, e, e', hv, hv, det2_smul_smul,
      det2_mulVec]
    refine mul_ne_zero (mul_ne_zero hc hd) fun h0 => hu ⟨(t, j, k), hjk⟩ ?_
    obtain ⟨ε, hε, em⟩ := moveVec_mul (A t i j) (A t j k) (u (corner T h t k))
    rw [hA] at em
    rw [em, ← one_smul ℂ (moveVec (A t i j) (u (corner T h t j))), det2_smul_smul,
      det2_moveVec] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by simpa using fun h2 : ε = 0 => by simp [h2] at hε)

end SpineCalculus

end
