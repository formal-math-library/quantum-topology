import Canon.Skein.Cluster.Ensemble.Lattice


noncomputable section

open Module

namespace ClusterEnsemble

structure LatticeSeed (I : Type*) [Fintype I] (Λ : Type*) [AddCommGroup Λ] where
  basis : Basis I ℤ Λ
  frozen : Set I
  d : I → ℤ
  d_pos : ∀ i, 0 < d i
  gcd_d : Nonempty I → Finset.univ.gcd d = 1
  form : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℚ
  form_skew : ∀ x y, form x y = -form y x
  integral : ∀ i j, ¬(i ∈ frozen ∧ j ∈ frozen) → ∃ n : ℤ, form (basis i) (basis j) * d j = n

/-- A seed in coordinates, the form equivalent to a `LatticeSeed`: frozen vertices, a rational
exchange matrix `ε`, integral outside frozen pairs, and multipliers `d`, positive integers of
greatest common divisor `1`, making `ε i j / d j` skew-symmetric.

See more: fock-goncharov-cluster-ensembles p.7
See more: fock-goncharov-cluster-ensembles p.5
Convention: Definition 1.6's equivalence with 1.4, where the multipliers are positive integers of gcd 1, holds only with that normalisation; so its positive rational multipliers are taken up to their common positive factor, each family scaled to the one in normal form. -/
@[ext] structure Seed (I : Type*) [Fintype I] where
  frozen : Set I
  ε : Matrix I I ℚ
  ε_int : ∀ i j, ¬(i ∈ frozen ∧ j ∈ frozen) → ∃ n : ℤ, ε i j = n
  d : I → ℤ
  d_pos : ∀ i, 0 < d i
  gcd_d : Nonempty I → Finset.univ.gcd d = 1
  skew : ∀ i j, ε i j / d j = -(ε j i / d i)

variable {I : Type*} [Fintype I] [DecidableEq I]

namespace LatticeSeed

variable {Λ : Type*} [AddCommGroup Λ] (s : LatticeSeed I Λ)

def toSeed : Seed I where
  frozen := s.frozen
  ε := Matrix.of fun i j => s.form (s.basis i) (s.basis j) * s.d j
  ε_int := s.integral
  d := s.d
  d_pos := s.d_pos
  gcd_d := s.gcd_d
  skew i j := by
    have hi : (s.d i : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos i).ne'
    have hj : (s.d j : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos j).ne'
    simp only [Matrix.of_apply, mul_div_cancel_right₀ _ hj, mul_div_cancel_right₀ _ hi]
    exact s.form_skew _ _

@[instance_reducible] def quiver (hint : ∀ i j, ∃ n : ℤ, s.form (s.basis i) (s.basis j) = n) :
    Quiver I where
  Hom i j := Fin (hint i j).choose.toNat

def bracket : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℚ := s.form.compl₂ (s.basis.constr ℤ fun j => s.d j • s.basis j)

def leftKernel : Submodule ℤ Λ := LinearMap.ker s.bracket

def quasidual (i : I) : Λ →ₗ[ℤ] ℚ :=
  (s.d i : ℚ)⁻¹ • (Algebra.linearMap ℤ ℚ ∘ₗ s.basis.coord i)

def quasidualLattice : Submodule ℤ (Λ →ₗ[ℤ] ℚ) := Submodule.span ℤ (Set.range s.quasidual)

def quasidualBasis : Basis I ℤ s.quasidualLattice :=
  Basis.span <| linearIndependent_iff'.2 fun t g hg i hi => by
    have h := congrArg (fun φ : Λ →ₗ[ℤ] ℚ => φ (s.basis i)) hg
    have hd : s.d i ≠ 0 := (s.d_pos i).ne'
    simpa only [quasidual, LinearMap.coe_sum, LinearMap.coe_smul, LinearMap.coe_comp,
      zsmul_eq_mul, Algebra.mul_smul_comm, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
      Pi.intCast_apply, Function.comp_apply, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, Algebra.linearMap_apply, algebraMap_int_eq,
      MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero, smul_eq_mul,
      Finset.sum_ite_eq, hi, ↓reduceIte, LinearMap.zero_apply, mul_eq_zero, inv_eq_zero,
      Int.cast_eq_zero, hd, false_or] using h

def delta : Λ ≃ₗ[ℤ] Dual ℤ s.quasidualLattice :=
  s.basis.equiv s.quasidualBasis.dualBasis (Equiv.refl I)

def dualBracket : Dual ℤ s.quasidualLattice →ₗ[ℤ] Dual ℤ s.quasidualLattice →ₗ[ℤ] ℚ :=
  -(s.bracket.flip.compl₁₂ s.delta.symm.toLinearMap s.delta.symm.toLinearMap)

end LatticeSeed

namespace Seed

variable (s : Seed I)

def toLatticeSeed : LatticeSeed I (I → ℤ) where
  basis := Pi.basisFun ℤ I
  frozen := s.frozen
  d := s.d
  d_pos := s.d_pos
  gcd_d := s.gcd_d
  form := LinearMap.mk₂ ℤ (fun v w => ∑ a, ∑ b, ((v a : ℚ) * w b) * (s.ε a b / s.d b))
    (fun _ _ _ => by simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun _ _ _ => by
      simp only [Pi.add_apply, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  form_skew v w := by
    simp only [LinearMap.mk₂_apply]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [s.skew a b]; ring
  integral a b h := by
    obtain ⟨n, hn⟩ := s.ε_int a b h
    refine ⟨n, ?_⟩
    have hb : (s.d b : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos b).ne'
    simp only [Pi.basisFun_apply, LinearMap.mk₂_apply, Pi.single_apply, Int.cast_ite, Int.cast_one,
      Int.cast_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [div_mul_cancel₀ _ hb, hn]

omit [DecidableEq I] in
/-- The row of a vertex outside the frozen subset is integral. -/
theorem integral_row {s : Seed I} {k : I} (hk : k ∉ s.frozen) (i : I) : ∃ n : ℤ, s.ε k i = n :=
  s.ε_int k i fun h => hk h.1

def exchangeExponent (k : I) (hk : ∀ i, ∃ n : ℤ, s.ε k i = n) (i : I) : ℤ :=
  (hk i).choose

omit [DecidableEq I] in
@[simp] theorem exchangeExponent_cast (k : I) (hk : ∀ i, ∃ n : ℤ, s.ε k i = n) (i : I) :
    (s.exchangeExponent k hk i : ℚ) = s.ε k i := (hk i).choose_spec.symm


/-- `A⁺_k`: the product of the `A i ^ ε k i` over the `i` with `0 < ε k i`, for any
`k` with an integral row, in particular every unfrozen one, in any commutative monoid.

See more: fock-goncharov-cluster-ensembles p.17 -/
def aPlus {M : Type*} [CommMonoid M] (k : I) (hk : ∀ i, ∃ n : ℤ, s.ε k i = n) (A : I → M) : M :=
  ∏ i, A i ^ (s.exchangeExponent k hk i).toNat

/-- `A⁻_k`: the product of the `A i ^ (-ε k i)` over the `i` with `ε k i < 0`, for any
`k` with an integral row, in particular every unfrozen one, in any commutative monoid.

See more: fock-goncharov-cluster-ensembles p.17 -/
def aMinus {M : Type*} [CommMonoid M] (k : I) (hk : ∀ i, ∃ n : ℤ, s.ε k i = n) (A : I → M) : M :=
  ∏ i, A i ^ (-s.exchangeExponent k hk i).toNat

def transpose : Seed I :=
  have hdvd (i : I) : s.d i ∣ Finset.univ.lcm s.d := Finset.dvd_lcm (Finset.mem_univ i)
  have hpos : 0 < Finset.univ.lcm s.d := lt_of_le_of_ne
    (Int.nonneg_of_normalize_eq_self Finset.normalize_lcm) fun h => by
      obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.1 h.symm; exact (s.d_pos i).ne' hi
  { frozen := s.frozen
    ε := s.ε.transpose
    ε_int := fun i j h => s.ε_int j i fun h' => h ⟨h'.2, h'.1⟩
    d := fun i => Finset.univ.lcm s.d / s.d i
    d_pos := fun i => Int.ediv_pos_of_pos_of_dvd hpos (s.d_pos i).le (hdvd i)
    gcd_d := fun ⟨i₀⟩ => by
      set D := Finset.univ.lcm s.d
      set g := Finset.univ.gcd fun i => D / s.d i
      have hg (i : I) : g * s.d i ∣ D := by
        simpa only [Int.ediv_mul_cancel (hdvd i)] using
          mul_dvd_mul_right (Finset.gcd_dvd (f := fun i => D / s.d i) (Finset.mem_univ i)) (s.d i)
      obtain ⟨E, hE⟩ := (dvd_mul_right g (s.d i₀)).trans (hg i₀)
      have hg0 : g ≠ 0 := by rintro h; rw [h, zero_mul] at hE; exact hpos.ne' hE
      have hE0 : E ≠ 0 := by rintro rfl; rw [mul_zero] at hE; exact hpos.ne' hE
      obtain ⟨c, hc⟩ : D ∣ E := Finset.lcm_dvd fun i _ =>
        (mul_dvd_mul_iff_left hg0).1 (by rw [← hE]; exact hg i)
      refine Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) ⟨c, ?_⟩
      exact mul_left_cancel₀ hE0 (by linear_combination hc + c * hE)
    skew := fun i j => by
      have hD : ((Finset.univ.lcm s.d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hi : (s.d i : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos i).ne'
      have hj : (s.d j : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos j).ne'
      have h := s.skew i j
      rw [Int.cast_div (hdvd i) hi, Int.cast_div (hdvd j) hj, Matrix.transpose_apply,
        Matrix.transpose_apply]
      field_simp at h ⊢
      linear_combination h }

def chiralDual : Seed I where
  frozen := s.frozen
  ε := -s.ε
  ε_int i j h := (s.ε_int i j h).elim fun n hn =>
    ⟨-n, by simp only [Matrix.neg_apply, hn, Int.cast_neg]⟩
  d := s.d
  d_pos := s.d_pos
  gcd_d := s.gcd_d
  skew i j := by simp only [Matrix.neg_apply, neg_div, s.skew i j]

def langlandsDual : Seed I := s.transpose.chiralDual

end Seed

end ClusterEnsemble
