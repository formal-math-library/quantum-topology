import Canon.Skein.CharacterVariety.Casson

noncomputable section

open scoped MatrixGroups

namespace Skein.SL2CassonWidening

lemma eval_single (q : ℂˣ × ℂˣ) (a : ℤ × ℤ) (c : ℂ) :
    TorusCoverRing.eval q (AddMonoidAlgebra.single a c) =
      c * ((q.1 ^ a.1 * q.2 ^ a.2 : ℂˣ) : ℂ) := by
  simp [TorusCoverRing.eval]

lemma mem_torusVanishingIdeal {V : Set (ℂˣ × ℂˣ)} {f : TorusCoverRing} :
    f ∈ torusVanishingIdeal V ↔ ∀ q ∈ V, TorusCoverRing.eval q f = 0 := by
  simp [torusVanishingIdeal, Submodule.mem_iInf, RingHom.mem_ker]

theorem torusIntersectionNumber_eq_one {V W : Set (ℂˣ × ℂˣ)} (k : ℤ) (hV : ∀ q ∈ V, q.2 = 1)
    (hW : ∀ q ∈ W, q.1 = q.2 ^ k) (hV1 : (1 : ℂˣ × ℂˣ) ∈ V) (hW1 : (1 : ℂˣ × ℂˣ) ∈ W) :
    torusIntersectionNumber V W = 1 := by
  have hJ : torusVanishingIdeal V ⊔ torusVanishingIdeal W =
      RingHom.ker (TorusCoverRing.eval 1) := by
    apply le_antisymm
    · refine sup_le (fun f hf => ?_) (fun f hf => ?_)
      · exact RingHom.mem_ker.2 (mem_torusVanishingIdeal.1 hf 1 hV1)
      · exact RingHom.mem_ker.2 (mem_torusVanishingIdeal.1 hf 1 hW1)
    · intro f hf
      have key : ∀ f : TorusCoverRing, f - AddMonoidAlgebra.single 0 (TorusCoverRing.eval 1 f) ∈
          torusVanishingIdeal V ⊔ torusVanishingIdeal W := by
        intro f
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add f g hf hg =>
          convert Ideal.add_mem _ hf hg using 1
          rw [map_add, AddMonoidAlgebra.single_add]; abel
        | single a c =>
          have h1 : AddMonoidAlgebra.single a c - AddMonoidAlgebra.single (a.1, 0) c ∈
              torusVanishingIdeal V := by
            refine mem_torusVanishingIdeal.2 fun q hq => ?_
            rw [map_sub, eval_single, eval_single, hV q hq]; simp
          have h2 : AddMonoidAlgebra.single (a.1, 0) c - AddMonoidAlgebra.single (0, k * a.1) c ∈
              torusVanishingIdeal W := by
            refine mem_torusVanishingIdeal.2 fun q hq => ?_
            rw [map_sub, eval_single, eval_single, hW q hq]; simp [← zpow_mul]
          have h3 : AddMonoidAlgebra.single (0, k * a.1) c - AddMonoidAlgebra.single 0 c ∈
              torusVanishingIdeal V := by
            refine mem_torusVanishingIdeal.2 fun q hq => ?_
            rw [map_sub, eval_single, eval_single, hV q hq]; simp
          have := Ideal.add_mem _
            (Ideal.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2))
            (Ideal.mem_sup_left h3)
          rw [eval_single]
          convert this using 1
          simp
      simpa [RingHom.mem_ker.1 hf] using key f
  have hs : Function.Surjective (TorusCoverRing.eval 1) := fun c =>
    ⟨AddMonoidAlgebra.single 0 c, by rw [eval_single]; simp⟩
  rw [torusIntersectionNumber, hJ,
    (Ideal.quotientKerAlgEquivOfSurjective hs).toLinearEquiv.rank_eq, Module.rank_self]
  simp

lemma trace_diagonalSL2 (u : ℂˣ) :
    Matrix.trace ((diagonalSL2 u : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = u + (u : ℂ)⁻¹ := by
  change Matrix.trace (Matrix.SpecialLinearGroup.diag2 (u : ℂ) u.ne_zero).1 = _
  rw [Matrix.SpecialLinearGroup.diag2_coe, Matrix.trace_diagonal, Fin.sum_univ_two]

lemma trace_one_SL2 : Matrix.trace ((1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  simp

lemma eq_one_of_add_inv (u : ℂˣ) (h : (u : ℂ) + (u : ℂ)⁻¹ = 2) : u = 1 := by
  have hu := u.ne_zero
  have h2 : ((u : ℂ) - 1) ^ 2 = 0 := by
    field_simp at h; linear_combination h
  ext; simpa [sub_eq_zero] using h2

lemma eq_half_of_add_inv {x t : ℂ} (hx : x ≠ 0) (h : x + x⁻¹ = t) (ht : t ^ 2 = 4) :
    x = t / 2 := by
  have h' : x ^ 2 + 1 = t * x := by
    rw [← h, add_mul, inv_mul_cancel₀ hx]; ring
  have h2 : (x - t / 2) ^ 2 = 0 := by
    linear_combination h' + ht / 4
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

lemma trace_sq_of_mul_self {A : SL(2, ℂ)} (hA : A * A = 1) :
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 4 := by
  have hM : (A : Matrix (Fin 2) (Fin 2) ℂ) * A = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, hA, Matrix.SpecialLinearGroup.coe_one]
  have hd : Matrix.det (A : Matrix (Fin 2) (Fin 2) ℂ) = 1 := A.2
  have e00 := congrFun (congrFun hM 0) 0
  have e11 := congrFun (congrFun hM 1) 1
  rw [Matrix.det_fin_two] at hd
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e11
  rw [Matrix.trace_fin_two]
  linear_combination e00 + e11 + 2 * hd

lemma one_mem_eigenvalueLocus {π : Type*} [Group π] (m ℓ : π) :
    (1 : ℂˣ × ℂˣ) ∈ eigenvalueLocus m ℓ :=
  ⟨1, by
    change torusTraceCoords _ _ =
      torusTraceCoords (diagonalSL2 (1 : ℂˣ × ℂˣ).1) (diagonalSL2 (1 : ℂˣ × ℂˣ).2)
    simp⟩

lemma snd_eq_one_of_mem_solidTorus (q : ℂˣ × ℂˣ)
    (hq : q ∈ eigenvalueLocus (1 : Multiplicative ℤ) (.ofAdd 1)) : q.2 = 1 := by
  obtain ⟨ρ, hρ⟩ := hq
  have h := congrFun hρ 1
  change Matrix.trace ((ρ 1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
    Matrix.trace ((diagonalSL2 q.2 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) at h
  rw [map_one, trace_one_SL2, trace_diagonalSL2] at h
  exact eq_one_of_add_inv _ h.symm

abbrev s3m : Equiv.Perm (Fin 3) := Equiv.swap 0 1

abbrev s3l : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem s3m_mul_s3l_ne : s3m * s3l ≠ s3l * s3m := by
  decide

lemma fst_eq_snd_of_mem_s3 (q : ℂˣ × ℂˣ) (hq : q ∈ eigenvalueLocus s3m s3l) :
    q.1 = q.2 ^ (1 : ℤ) := by
  obtain ⟨ρ, hρ⟩ := hq
  have h0 := congrFun hρ 0
  have h1 := congrFun hρ 1
  change Matrix.trace ((ρ s3l : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
    Matrix.trace ((diagonalSL2 q.1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) at h0
  change Matrix.trace ((ρ s3m : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
    Matrix.trace ((diagonalSL2 q.2 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) at h1
  rw [trace_diagonalSL2] at h0 h1
  have hconj : s3l = Equiv.swap 0 2 * s3m * Equiv.swap 0 2 := by decide
  have hσ : ρ (Equiv.swap 0 2) * ρ (Equiv.swap 0 2) = 1 := by
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have htr : Matrix.trace ((ρ s3l : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace ((ρ s3m : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hconj, map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, hσ, Matrix.SpecialLinearGroup.coe_one, one_mul]
  have hm : ρ s3m * ρ s3m = 1 := by
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have ht := trace_sq_of_mul_self hm
  have hx := eq_half_of_add_inv (Units.ne_zero q.1) (h0.symm.trans htr) ht
  have hy := eq_half_of_add_inv (Units.ne_zero q.2) h1.symm ht
  rw [zpow_one]
  exact Units.ext (hx.trans hy.symm)

lemma fst_eq_one_of_mem_sphereSide (q : ℂˣ × ℂˣ)
    (hq : q ∈ eigenvalueLocus (.ofAdd 1 : Multiplicative ℤ) 1) : q.1 = q.2 ^ (0 : ℤ) := by
  obtain ⟨ρ, hρ⟩ := hq
  have h := congrFun hρ 0
  change Matrix.trace ((ρ 1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
    Matrix.trace ((diagonalSL2 q.1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) at h
  rw [map_one, trace_one_SL2, trace_diagonalSL2] at h
  rw [zpow_zero]
  exact eq_one_of_add_inv _ h.symm

theorem sl2CassonInvariant_s3 :
    sl2CassonInvariant (1 : Multiplicative ℤ) (.ofAdd 1) s3m s3l = 1 :=
  torusIntersectionNumber_eq_one 1 snd_eq_one_of_mem_solidTorus fst_eq_snd_of_mem_s3
    (one_mem_eigenvalueLocus _ _) (one_mem_eigenvalueLocus _ _)

theorem sl2CassonInvariant_s3_noncommuting :
    sl2CassonInvariant (1 : Multiplicative ℤ) (.ofAdd 1) s3m s3l = 1 ∧ s3m * s3l ≠ s3l * s3m :=
  ⟨sl2CassonInvariant_s3, s3m_mul_s3l_ne⟩

theorem sl2CassonInvariant_sphere :
    sl2CassonInvariant (1 : Multiplicative ℤ) (.ofAdd 1) (.ofAdd 1) (1 : Multiplicative ℤ) = 1 :=
  torusIntersectionNumber_eq_one 0 snd_eq_one_of_mem_solidTorus fst_eq_one_of_mem_sphereSide
    (one_mem_eigenvalueLocus _ _) (one_mem_eigenvalueLocus _ _)

end Skein.SL2CassonWidening
