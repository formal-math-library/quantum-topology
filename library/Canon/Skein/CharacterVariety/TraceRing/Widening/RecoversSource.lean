import Canon.Skein.CharacterVariety.TraceRing.Sanity


open MvPolynomial Matrix
open scoped MatrixGroups
noncomputable section

namespace Matrix.GeneralLinearGroup


theorem invariantsToCharacterRing_bijective_unit {n : Type*} [Fintype n] [DecidableEq n]
    {k : Type*} [Field k] (G : Subgroup (GL n k)) :
    Function.Bijective (invariantsToCharacterRing Unit G) ∧
      RingHom.ker (invariantsToCharacterRing Unit G) = nilradical _ := by
  have hρ : ∀ ρ : Unit →* G, ρ = 1 := fun ρ =>
    MonoidHom.ext fun u => by rw [Subsingleton.elim u 1, map_one, MonoidHom.one_apply]
  have hinj : Function.Injective (invariantsToCharacterRing Unit G) := by
    intro a b hab
    obtain ⟨c, hc⟩ := algebraMap_surjective_unit G (a : RepresentationAlgebra Unit G)
    obtain ⟨d, hd⟩ := algebraMap_surjective_unit G (b : RepresentationAlgebra Unit G)
    have h := congrArg (fun y : characterRing Unit G => (y : (Unit →* G) → k) 1) hab
    simp only [invariantsToCharacterRing_apply, ← hc, ← hd, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply] at h
    exact Subtype.ext (by rw [← hc, ← hd, h])
  have hsurj : Function.Surjective (invariantsToCharacterRing Unit G) := by
    rintro ⟨φ, hφ⟩
    refine ⟨⟨algebraMap k _ (φ 1), (invariants_unit G).symm ▸ Algebra.mem_top⟩,
      Subtype.ext (funext fun ρ => ?_)⟩
    rw [invariantsToCharacterRing_apply, hρ ρ]
    exact AlgHom.commutes _ _
  refine ⟨⟨hinj, hsurj⟩, le_antisymm ?_ (nilradical_le_ker_invariantsToCharacterRing Unit G)⟩
  rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]
  exact bot_le

theorem invariantsToCharacterRing_ker_ne_nilradical_zpowers_two {k : Type*} [Field k]
    [CharZero k] :
    RingHom.ker (invariantsToCharacterRing ℤˣ (Subgroup.zpowers
      (Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : k) two_ne_zero)))) ≠
        nilradical _ := by
  set G := Subgroup.zpowers
    (Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : k) two_ne_zero)) with hG
  have hent : ∀ u : kˣ, (fun ij : Fin 1 × Fin 1 =>
      ((Matrix.GeneralLinearGroup.scalar (Fin 1) u : GL (Fin 1) k) :
        Matrix (Fin 1) (Fin 1) k) ij.1 ij.2) = fun _ => (u : k) := by
    intro u
    funext ij
    obtain ⟨i, j⟩ := ij
    rw [Subsingleton.elim j i, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq]
  have hneg : Matrix.GeneralLinearGroup.scalar (Fin 1) (-1 : kˣ) ∈ points G k := by
    intro q hq
    rw [hent]
    have hf : ∀ t : k, Polynomial.eval t
        (aeval (fun _ : Fin 1 × Fin 1 => (Polynomial.X : Polynomial k)) q) =
          aeval (fun _ : Fin 1 × Fin 1 => t) q := by
      intro t
      rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
      simp only [Polynomial.aeval_X]
    have hf0 : aeval (fun _ : Fin 1 × Fin 1 => (Polynomial.X : Polynomial k)) q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _
        (Set.infinite_of_injective_forall_mem (f := fun a : ℕ => (2 : k) ^ a) ?_ fun a => ?_)
      · intro a b hab
        have hc : ((2 ^ a : ℕ) : k) = ((2 ^ b : ℕ) : k) := by
          push_cast
          exact hab
        exact Nat.pow_right_injective le_rfl (Nat.cast_injective hc)
      · show Polynomial.IsRoot _ ((2 : k) ^ a)
        rw [Polynomial.IsRoot, hf]
        refine (mem_vanishingIdeal_iff.1 hq) _ ⟨Matrix.GeneralLinearGroup.scalar (Fin 1)
          (Units.mk0 (2 : k) two_ne_zero) ^ a, Subgroup.npow_mem_zpowers _ _, ?_⟩
        rw [← map_pow, hent, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [← hf, hf0, Polynomial.eval_zero]
  let t : ℤˣ →* GL (Fin 1) k := (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp
    (Units.map (Int.castRingHom k).toMonoidHom)
  have ht : ∀ u : ℤˣ, t u ∈ points G k := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [map_one]; exact one_mem _
    · convert hneg using 2
      ext
      simp [t]
  let ρ' : ℤˣ →* points G k := t.codRestrict _ ht
  let f : RepresentationAlgebra.invariants ℤˣ G :=
    ⟨(RepresentationAlgebra.universalMatrix (G := G) (-1 : ℤˣ)).trace,
      trace_universalMatrix_mem_invariants ℤˣ G (-1)⟩ - 1
  have htr : ∀ σ : ℤˣ →* points G k, RepresentationAlgebra.lift σ
      (RepresentationAlgebra.universalMatrix (G := G) (-1 : ℤˣ)).trace =
        ((σ (-1) : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k).trace := fun σ => by
    simp only [Matrix.trace, Matrix.diag, map_sum]
    exact Finset.sum_congr rfl fun i _ => (aeval_X _ ((-1 : ℤˣ), i, i)).trans rfl
  have hker : f ∈ RingHom.ker (invariantsToCharacterRing ℤˣ G) := by
    refine (RingHom.mem_ker).2 (Subtype.ext (funext fun ρ => ?_))
    change RepresentationAlgebra.lift ((toPoints G).comp ρ)
      ((RepresentationAlgebra.universalMatrix (G := G) (-1 : ℤˣ)).trace - 1) = 0
    rw [map_sub, map_one, htr, sub_eq_zero]
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (ρ (-1)).2
    set a := ((ρ (-1) : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) 0 0 with ha
    have h2 : a * a = 1 := by
      have hsq : (ρ (-1)) ^ 2 = 1 := by rw [← map_pow, Int.units_sq, map_one]
      have := congrArg (fun g : G => ((g : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) 0 0) hsq
      simpa [pow_two, Matrix.mul_apply] using this
    have hpow : a = ((2 : ℚ) ^ m : ℚ) := by
      rw [ha, ← hm, ← map_zpow, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val, Units.val_mk0, Rat.cast_zpow,
        Rat.cast_ofNat]
    change (toPoints G ((ρ (-1)) : G) : GL (Fin 1) k).val.trace = 1
    rw [Matrix.trace_fin_one]
    change a = 1
    rcases mul_self_eq_one_iff.1 h2 with h | h
    · exact h
    · rw [h, show (-1 : k) = ((-1 : ℚ) : k) by push_cast; rfl] at hpow
      have := Rat.cast_injective hpow
      have hpos : (0 : ℚ) < 2 ^ m := zpow_pos (by norm_num) m
      linarith
  have hval : RepresentationAlgebra.lift ρ' (f : RepresentationAlgebra ℤˣ G) = -2 := by
    change RepresentationAlgebra.lift ρ'
      ((RepresentationAlgebra.universalMatrix (G := G) (-1 : ℤˣ)).trace - 1) = -2
    rw [map_sub, map_one, htr, Matrix.trace_fin_one]
    simp [ρ', t]
    norm_num
  intro h
  have hn : f ∈ nilradical _ := h ▸ hker
  obtain ⟨m, hm⟩ := mem_nilradical.1 hn
  have h0 := congrArg (fun y : RepresentationAlgebra.invariants ℤˣ G =>
    RepresentationAlgebra.lift ρ' (y : RepresentationAlgebra ℤˣ G)) hm
  simp only [SubmonoidClass.coe_pow, map_pow, hval, ZeroMemClass.coe_zero, map_zero] at h0
  exact (pow_ne_zero m (by norm_num : (-2 : k) ≠ 0)) h0

end Matrix.GeneralLinearGroup

end
