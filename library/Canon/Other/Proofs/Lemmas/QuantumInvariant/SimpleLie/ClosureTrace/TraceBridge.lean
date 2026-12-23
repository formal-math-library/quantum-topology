import Canon.Other.Proofs.Lemmas.Braid.Garside.HalfTwistPerm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredConjugation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.Reversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.WeylBasis
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Weyl.Specialisation

/-!
# The coloured trace is a coloured invariant

In a lattice basis a braid generator acts on the tensor power of the Weyl modules by the matrix of
the braiding at the mirrored positions. Hence the coloured trace of a word is the coloured number
of its braid in the Weyl modules at `exp (ℏ / 2)`, conjugation by the half twist undoing the
mirror.

## Main results

* `Canon.FormalQuantumGroup.isColouredInvariant_colouredTrace`
-/

noncomputable section

open Matrix TensorProduct

namespace Canon.FormalQuantumGroup

/-- The matrix of an endomorphism on two neighbouring factors of a tensor power. -/
lemma toMatrix_pairMap {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι K V) (T : Module.End K (V ⊗[K] V)) {n : ℕ}
    (i : Fin (n - 1)) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin n => b)
        (Basis.piTensorProduct fun _ : Fin n => b)
        (pairMap T (EnhancedYangBaxterOperator.left_ne_right i)) =
      positionMatrix (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) T) i := by
  classical
  refine Matrix.ext fun y x => ?_
  rw [positionMatrix_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, pairMap_tprod,
    ← (b.tensorProduct b).sum_repr
      (T (b (x (BraidGroup.left i)) ⊗ₜ[K] b (x (BraidGroup.right i))))]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, Module.Basis.tensorProduct_apply', insertPair_tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : Function.update (Function.update (fun q => b (x q)) (BraidGroup.left i) (b p.1))
      (BraidGroup.right i) (b p.2) = fun q => b (setPair i x p q) := by
    funext q
    simp only [setPair, Function.update_apply]
    split_ifs <;> rfl
  rw [e, ← Basis.piTensorProduct_apply (fun _ : Fin n => b), Module.Basis.repr_self,
    Finsupp.single_apply, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, smul_eq_mul]
  split_ifs with h₁ h₂ h₂
  · rw [mul_one]
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rw [mul_zero]

/-- Positions read from the other end. -/
lemma positionMatrix_rev {R ι : Type*} [CommRing R] [DecidableEq ι] {n : ℕ}
    (B : Matrix (ι × ι) (ι × ι) R) (i : Fin (n - 1)) (y x : Fin n → ι) :
    positionMatrix B (Fin.rev i) (y ∘ Fin.rev) (x ∘ Fin.rev) =
      positionMatrix (B.submatrix Prod.swap Prod.swap) i y x := by
  have hl : Fin.rev (BraidGroup.left (Fin.rev i)) = BraidGroup.right i := by
    ext; simp [BraidGroup.left, BraidGroup.right]; omega
  have hr : Fin.rev (BraidGroup.right (Fin.rev i)) = BraidGroup.left i := by
    ext; simp [BraidGroup.left, BraidGroup.right]; omega
  simp only [positionMatrix, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, hl, hr,
    Prod.swap_prod_mk]
  refine if_congr ⟨fun h p h₁ h₂ => ?_, fun h p h₁ h₂ => h _ (fun e => h₂ ?_) (fun e => h₁ ?_)⟩
    rfl rfl
  · have := h (Fin.rev p) (fun e => h₂ (by rw [← hl, ← e, Fin.rev_rev]))
      (fun e => h₁ (by rw [← hr, ← e, Fin.rev_rev]))
    rwa [Fin.rev_rev] at this
  · rw [← Fin.rev_rev p, e, ← hr, Fin.rev_rev]
  · rw [← Fin.rev_rev p, e, ← hl, Fin.rev_rev]

/-- The half twist mirrors the letters of a word. -/
lemma halfTwist_mul_ofWord {n : ℕ} (u : BraidWord n) :
    BraidGroup.halfTwist n * BraidGroup.ofWord u =
      BraidGroup.ofWord (u.map fun a => (Fin.rev a.1, a.2)) * BraidGroup.halfTwist n := by
  induction u with
  | nil => simp
  | cons a u ih =>
    obtain ⟨i, o⟩ := a
    simp only [BraidGroup.ofWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, show BraidGroup.halfTwist n *
        (cond o (BraidGroup.σ i) (BraidGroup.σ i)⁻¹) =
        cond o (BraidGroup.σ (Fin.rev i)) (BraidGroup.σ (Fin.rev i))⁻¹ * BraidGroup.halfTwist n
      from ?_, mul_assoc, ih, mul_assoc]
    cases o
    · show BraidGroup.halfTwist n * _⁻¹ = _⁻¹ * BraidGroup.halfTwist n
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, BraidGroup.halfTwist_mul_σ, inv_mul_cancel_left]
    · exact BraidGroup.halfTwist_mul_σ i

open LusztigSpecialisation

variable {I : Type*} {k : Type} [Field k] [Algebra ℚ k] [CharZero k] {D : CartanDatum I}
  {d : I → kˣ} {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
  (Λ : ∀ j, LatticeRep D (1 : k) d (size j)) {g : J → I → ℕ} {tops : ∀ j, Fin (size j)}
  (hΛ : ∀ j, IsSimpleLattice (Λ j) (fun i => (g j i : ℤ)) (tops j))
  [Fintype I] [DecidableEq I] {w : List I} (h : IsStandardData D d w)

attribute [local instance] charZero_laurentSeries

omit [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [CharZero k] in
/-- The root `exp (ℏ / 2L)` of `exp (ℏ / 2)`. -/
lemma laurentParam_inv_weightDenominator_pow [CharZero k] [Fintype I] (D : CartanDatum I) :
    laurentParam ((D.weightDenominator : k)⁻¹) ^ D.weightDenominator = genericParam k := by
  rw [genericParam, laurentParam, laurentParam, ← zpow_natCast, ← map_zpow,
    ← QuantumGroup.formalExp_intCast_mul]
  refine congrArg (fun t : k => Units.map _ (QuantumGroup.formalExp t)) ?_
  have : (D.weightDenominator : k) ≠ 0 := Nat.cast_ne_zero.2 D.weightDenominator_pos.ne'
  push_cast
  field_simp

include hΛ in
/-- The coloured trace of a word is the coloured number of its braid in the Weyl modules at
`exp (ℏ / 2)`. -/
theorem isColouredInvariant_colouredTrace {n : ℕ} (u : BraidWord n) (f : Fin n → J)
    (hf : ∀ p, f (BraidGroup.toPerm (BraidGroup.ofWord u) p) = f p) :
    IsColouredInvariant D (genericParam k) (laurentParam ((D.weightDenominator : k)⁻¹))
      (fun j => WeylModule D (genericParam k) (g j)) (BraidGroup.ofWord u) f
      (algebraMap (PowerSeries k) (LaurentSeries k) (colouredTrace Λ h f u)) := by
  classical
  have hD := h.isFiniteType
  have hζ := evalLaurent_genericParam_injective k
  obtain ⟨b, hb⟩ := exists_weylBasis Λ hΛ hD
  set u' : BraidWord n := u.map fun a => (Fin.rev a.1, a.2) with hu'
  have hΔ : BraidGroup.ofWord u' =
      BraidGroup.halfTwist n * BraidGroup.ofWord u * (BraidGroup.halfTwist n)⁻¹ :=
    (mul_inv_eq_of_eq_mul (halfTwist_mul_ofWord u)).symm
  have hsymm : ∀ p, (BraidGroup.toPerm (BraidGroup.halfTwist n)).symm p = Fin.rev p := fun p => by
    rw [Equiv.symm_apply_eq, BraidGroup.toPerm_halfTwist, Fin.rev_rev]
  have hf' : ∀ p, (f ∘ Fin.rev) (BraidGroup.toPerm (BraidGroup.ofWord u') p) =
      (f ∘ Fin.rev) p := fun p => by
    simp only [hΔ, map_mul, map_inv, Equiv.Perm.mul_apply, Function.comp_apply,
      BraidGroup.toPerm_halfTwist, Fin.rev_rev, Equiv.Perm.inv_def, hsymm, hf]
  obtain ⟨x, hx⟩ := exists_isColouredInvariant_weylModule g hD
    (laurentParam_inv_weightDenominator_pow (k := k) D) (BraidGroup.ofWord u') (f ∘ Fin.rev) hf'
  suffices hval : x = algebraMap (PowerSeries k) (LaurentSeries k) (colouredTrace Λ h f u) by
    have hc := hx.conjugate hD (BraidGroup.halfTwist n)⁻¹
    rw [hΔ, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
      inv_mul_cancel_right, hval] at hc
    convert hc using 2
    funext p
    simp [Equiv.Perm.inv_def, BraidGroup.toPerm_halfTwist]
  obtain ⟨-, -, -, -, word, R, ρ, hR, hρ, rfl⟩ := hx.exists_eq_trace
  set V := ∀ j, WeylModule D (genericParam k) (g j)
  set B := Basis.piTensorProduct fun _ : Fin n => b
  set φ : PowerSeries k →+* LaurentSeries k := algebraMap (PowerSeries k) (LaurentSeries k)
  let e : (Fin n → Σ j, Fin (size j)) ≃ (Fin n → Σ j, Fin (size j)) :=
    Equiv.arrowCongr Fin.revPerm (Equiv.refl _)
  have he : ∀ y, e y = y ∘ Fin.rev := fun y => funext fun p => rfl
  let H : Matrix (Fin n → Σ j, Fin (size j)) (Fin n → Σ j, Fin (size j)) (PowerSeries k) →+*
      Matrix (Fin n → Σ j, Fin (size j)) (Fin n → Σ j, Fin (size j)) (LaurentSeries k) :=
    (Matrix.reindexAlgEquiv (LaurentSeries k) (LaurentSeries k) e.symm).toRingEquiv.toRingHom.comp
      φ.mapMatrix
  have hH : ∀ X y z, H X y z = φ (X (e y) (e z)) := fun X y z => rfl
  let Φ := LinearMap.toMatrixAlgEquiv B
  have hgen : ∀ i, Φ (ρ (BraidGroup.σ (Fin.rev i))).val =
      H (letterBraiding Λ h (i, true)) := fun i => by
    refine Matrix.ext fun y z => ?_
    rw [hH, letterBraiding, if_pos rfl, hρ, ← Matrix.map_apply (f := φ), map_positionMatrix, he,
      he, ← Fin.rev_rev i, positionMatrix_rev, Fin.rev_rev]
    change LinearMap.toMatrix B B (pairMap _ _) y z = _
    rw [toMatrix_pairMap]
    refine congrFun (congrFun (congrArg
      (fun M : Matrix ((Σ j, Fin (size j)) × Σ j, Fin (size j))
          ((Σ j, Fin (size j)) × Σ j, Fin (size j)) (LaurentSeries k) =>
        positionMatrix M (Fin.rev i)) ?_) y) z
    refine Matrix.ext fun a' a => ?_
    rw [Matrix.submatrix_apply, Matrix.map_apply, algebraMap_braidingMatrix,
      LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hc : ∀ t, (b.tensorProduct b).repr (TensorProduct.comm (LaurentSeries k) V V t) a' =
        (b.tensorProduct b).repr t (a'.2, a'.1) := fun t => by
      induction t with
      | zero => simp
      | tmul p q =>
        obtain ⟨a₁, a₂⟩ := a'
        simp [mul_comm]
      | add p q hp hq => simp [hp, hq]
    rw [hc, ← LinearMap.toMatrix_apply (b.tensorProduct b) (b.tensorProduct b),
      toMatrix_isRMatrixAction Λ hΛ h hb hR]
    rfl
  have hword : ∀ v : BraidWord n,
      Φ (ρ (BraidGroup.ofWord (v.map fun a => (Fin.rev a.1, a.2)))).val =
        H (v.map (letterBraiding Λ h)).prod := by
    intro v
    induction v with
    | nil => simp
    | cons a v ih =>
      obtain ⟨i, o⟩ := a
      have hl : Φ (ρ (cond o (BraidGroup.σ (Fin.rev i)) (BraidGroup.σ (Fin.rev i))⁻¹)).val =
          H (letterBraiding Λ h (i, o)) := by
        cases o
        · simp only [cond_false, map_inv]
          refine left_inv_eq_right_inv (a := H (letterBraiding Λ h (i, true))) ?_ ?_
          · rw [← hgen, ← map_mul, Units.inv_mul, map_one]
          · rw [← map_mul, letterBraiding, if_pos rfl, letterBraiding, if_neg (by simp),
              Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
                (isUnit_positionMatrix (isUnit_braidingMatrix Λ h) i)), map_one]
        · exact hgen i
      simp only [BraidGroup.ofWord, List.map_cons, List.prod_cons, map_mul, Units.val_mul] at ih ⊢
      rw [hl, ih]
  have hP : Φ (PiTensorProduct.map fun p => colouredPivot D (genericParam k)
      (fun j => WeylModule D (genericParam k) (g j)) ((f ∘ Fin.rev) p)) =
        H (colourPivot Λ f) := by
    refine Matrix.ext fun y z => ?_
    change LinearMap.toMatrix B B _ y z = _
    rw [hH, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
      Basis.piTensorProduct_repr_tprod_apply]
    have hpiv : ∀ (j : J) (c : Σ j, Fin (size j)),
        colouredPivot D (genericParam k) (fun j => WeylModule D (genericParam k) (g j)) j (b c) =
          (if c.1 = j then ((genericParam k ^ D.weightPairing (sumWeight Λ c) D.twoRho :
            (LaurentSeries k)ˣ) : LaurentSeries k) else 0) • b c := by
      intro j c
      have hK : pivotalElement D (genericParam k) • b c = ((genericParam k ^
          D.weightPairing (sumWeight Λ c) D.twoRho : (LaurentSeries k)ˣ) : LaurentSeries k) •
            b c := by
        rw [← genericAction_K_apply hζ (hb.mem_weightSpace c), genericAction_K]
        rfl
      rw [colouredPivot_apply, ← Pi.smul_apply, hK]
      funext l
      by_cases hc : c.1 = j
      · rw [if_pos hc]
        rcases eq_or_ne l j with rfl | hl
        · simp
        · rw [Pi.single_eq_of_ne hl, Pi.smul_apply, hb.apply_of_ne c l (hc ▸ hl), smul_zero]
      · rw [if_neg hc, Pi.smul_apply, hb.apply_of_ne c j (Ne.symm hc), smul_zero]
        simp
    simp only [hpiv, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, Function.comp_apply]
    rw [he, he, colourPivot, Matrix.diagonal_apply]
    by_cases hyz : y = z
    · subst hyz
      rw [if_pos rfl]
      split_ifs with hall
      · rw [map_prod, ← Equiv.prod_comp Fin.revPerm]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [if_pos rfl, mul_one, if_pos (by simpa using hall p)]
        simp only [Fin.revPerm_apply, Function.comp_apply, genericParam, laurentParam,
          ← map_zpow, Units.coe_map]
        rfl
      · push Not at hall
        obtain ⟨p, hp⟩ := hall
        rw [map_zero]
        exact Finset.prod_eq_zero (Finset.mem_univ (Fin.rev p)) (by
          rw [if_neg (by simpa using hp), zero_mul])
    · rw [if_neg (fun hh => hyz (funext fun p => by simpa using congrFun hh (Fin.rev p))),
        map_zero]
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hyz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [if_neg (Ne.symm hp), mul_zero])
  rw [LinearMap.trace_eq_matrix_trace _ B]
  change Matrix.trace (Φ _) = _
  rw [map_mul, hu', hword, hP, ← map_mul, colouredTrace]
  simp only [Matrix.trace, Matrix.diag_apply, hH, map_sum]
  exact e.sum_comp fun y => φ (((u.map (letterBraiding Λ h)).prod * colourPivot Λ f) y y)

end Canon.FormalQuantumGroup

end
