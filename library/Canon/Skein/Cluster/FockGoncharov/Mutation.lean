import Canon.Skein.Cluster.FockGoncharov.Seed
import Canon.Skein.Cluster.FockGoncharov.Torus


noncomputable section

open AlgebraicGeometry Module

namespace ClusterEnsemble.LatticeSeed

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] (s : LatticeSeed I Λ)
  {K : Type*} [CommRing K]

def mutationAut (k : I) : Λ ≃ₗ[ℤ] Λ :=
  let t := s.basis.constr ℤ fun i =>
    if i = k then -s.basis k else s.basis i + max ⌊s.toSeed.ε i k⌋ 0 • s.basis k
  LinearEquiv.ofInvolutive t fun x => LinearMap.congr_fun
    (show t ∘ₗ t = LinearMap.id from s.basis.ext fun i => by
      by_cases h : i = k
      · subst h
        simp only [LinearMap.comp_apply, LinearMap.id_apply, t, Basis.constr_basis, if_pos, map_neg,
          neg_neg]
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, t, Basis.constr_basis, if_neg h,
          if_pos, map_add, map_smul, smul_neg, add_neg_cancel_right]) x



@[simp] theorem mutationAut_basis (k i : I) : s.mutationAut k (s.basis i) =
    if i = k then -s.basis k else s.basis i + max ⌊s.toSeed.ε i k⌋ 0 • s.basis k :=
  s.basis.constr_basis ℤ _ i


def mutate (k : I) (hk : k ∉ s.frozen) : LatticeSeed I Λ where
  basis := s.basis.map (s.mutationAut k)
  frozen := s.frozen
  d := s.d
  d_pos := s.d_pos
  gcd_d := s.gcd_d
  form := s.form
  form_skew := s.form_skew
  integral i j hij := by
    have h0 := s.form_skew (s.basis k) (s.basis k)
    obtain ⟨nij, hij'⟩ := s.integral i j hij
    obtain ⟨nik, hik⟩ := s.integral i k fun h => hk h.2
    obtain ⟨nkj, hkj⟩ := s.integral k j fun h => hk h.1
    obtain ⟨njk, hjk⟩ := s.integral j k fun h => hk h.2
    have ei : s.toSeed.ε i k = nik := hik; have ej : s.toSeed.ε j k = njk := hjk
    have hc : max (njk : ℚ) 0 * s.d j = max (-(nkj : ℚ)) 0 * s.d k := by
      rw [max_mul_of_nonneg _ _ (by exact_mod_cast (s.d_pos j).le),
        max_mul_of_nonneg _ _ (by exact_mod_cast (s.d_pos k).le), zero_mul, zero_mul, ← hjk, ← hkj,
        s.form_skew (s.basis j)]; congr 1; ring
    simp only [Basis.map_apply, mutationAut_basis, ei, ej, Int.floor_intCast]
    by_cases hi : i = k <;> by_cases hj : j = k
    · refine ⟨0, ?_⟩; rw [if_pos hi, if_pos hj, hj]
      simp only [map_neg, LinearMap.neg_apply, neg_neg]; push_cast
      linear_combination (s.d k : ℚ) / 2 * h0
    · refine ⟨-nkj, ?_⟩; rw [if_pos hi, if_neg hj]
      simp only [map_neg, map_add, map_zsmul, LinearMap.neg_apply, zsmul_eq_mul]
      push_cast; linear_combination -hkj - max (njk : ℚ) 0 * s.d j / 2 * h0
    · refine ⟨-nik, ?_⟩; rw [if_neg hi, if_pos hj, hj]
      simp only [map_neg, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
        zsmul_eq_mul]; push_cast; linear_combination -hik - max (nik : ℚ) 0 * s.d k / 2 * h0
    · refine ⟨nij + max (-nkj) 0 * nik + max nik 0 * nkj, ?_⟩; rw [if_neg hi, if_neg hj]
      simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
      push_cast
      linear_combination hij' + s.form (s.basis i) (s.basis k) * hc + max (-(nkj : ℚ)) 0 * hik +
        max (nik : ℚ) 0 * hkj + max (nik : ℚ) 0 * max (njk : ℚ) 0 * s.d j / 2 * h0

abbrev xTorus (_s : LatticeSeed I Λ) : Scheme := torusScheme ℤ Λ

def xCoordinate (i : I) : s.xTorus ⟶ torusScheme ℤ ℤ := latticeTorus.character ℤ (s.basis i)

def poissonBracket : AddMonoidAlgebra ℚ Λ →ₗ[ℚ] AddMonoidAlgebra ℚ Λ →ₗ[ℚ] AddMonoidAlgebra ℚ Λ :=
  (AddMonoidAlgebra.basis Λ ℚ).constr ℚ fun v =>
    (AddMonoidAlgebra.basis Λ ℚ).constr ℚ fun w => AddMonoidAlgebra.single (v + w) (s.form v w)

abbrev aTorus : Scheme := torusScheme ℤ s.quasidualLattice

def aCoordinate (i : I) : s.aTorus ⟶ torusScheme ℤ ℤ :=
  latticeTorus.character ℤ (s.quasidualBasis i)

def clusterPoissonBracket :
    AddMonoidAlgebra ℚ Λ →ₗ[ℚ] AddMonoidAlgebra ℚ Λ →ₗ[ℚ] AddMonoidAlgebra ℚ Λ :=
  (AddMonoidAlgebra.basis Λ ℚ).constr ℚ fun v => (AddMonoidAlgebra.basis Λ ℚ).constr ℚ fun w =>
    AddMonoidAlgebra.single (v + w)
      (∑ i, ∑ j, (s.basis.repr v i * s.basis.repr w j : ℚ) * (2 * (s.toSeed.ε i j / s.d j)))

/-- The X-mutation at a non-frozen direction `k` on `K`-points: a point `x` of the seed X-torus
of `s`, where `1 + X_k` is invertible, goes to the point of the seed X-torus of `μ_k s` with
`X'_k = X_k⁻¹` and `X'_i = X_i (1 + X_k^(-sgn ε_ik))^(-ε_ik)` for `i ≠ k`.

See more: fock-goncharov-cluster-ensembles p.8
See more: fock-goncharov-moduli-local-systems p.154; fock-goncharov-cluster-ensembles p.8
Convention: as in Fock–Goncharov's cluster ensembles, formula (13), the seed X-torus is `Hom(Λ, Kˣ)` with a coordinate for every index, frozen ones included; the new coordinate at `i` depends on the old ones at `i` and `k` only, so on the non-frozen coordinates it is the map of a seed X-torus that has only those. A rational map is given on the points where it is defined. The exponent `ε_ik` is an integer as `k` is non-frozen. -/
def xMutation (k : I) (hk : k ∉ s.frozen) (x : Λ →+ Additive Kˣ)
    (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) : Λ →+ Additive Kˣ :=
  ((s.mutate k hk).basis.constr ℤ fun i => .ofMul <| if i = k then (x (s.basis k)).toMul⁻¹ else
    (x (s.basis i)).toMul * (if 0 < ⌊s.toSeed.ε i k⌋ then (x (s.basis k)).toMul⁻¹ * hx.unit
      else hx.unit) ^ (-⌊s.toSeed.ε i k⌋)).toAddMonoidHom

def aMutation (k : I) (hk : k ∉ s.frozen) (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) :
    (s.mutate k hk).quasidualLattice →+ Additive Kˣ :=
  ((s.mutate k hk).quasidualBasis.constr ℤ fun i => .ofMul <| if i = k then
    (a (s.quasidualBasis k)).toMul⁻¹ * ha.unit
    else (a (s.quasidualBasis i)).toMul).toAddMonoidHom

def xMutationSharp (k : I) (hk : k ∉ s.frozen) (x : Λ →+ Additive Kˣ)
    (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) : Λ →+ Additive Kˣ :=
  s.xMutation k hk x hx

theorem quasidualLattice_mutate (k : I) (hk : k ∉ s.frozen) :
    (s.mutate k hk).quasidualLattice = s.quasidualLattice := by
  have hm (j : I) : ∃ n : ℤ, (max ⌊s.toSeed.ε j k⌋ 0 : ℤ) * (s.d j : ℚ) = n * s.d k := by
    rcases le_total ⌊s.toSeed.ε j k⌋ 0 with h0 | h0
    · exact ⟨0, by simp only [max_eq_right h0, Int.cast_zero, zero_mul]⟩
    obtain ⟨a, ha⟩ := s.integral j k fun h => hk h.2
    obtain ⟨b, hb⟩ := s.integral k j fun h => hk h.1
    refine ⟨-b, ?_⟩
    rw [max_eq_left h0, show s.toSeed.ε j k = a from ha, Int.floor_intCast]
    push_cast; rw [← ha, ← hb, s.form_skew (s.basis j)]; ring
  have key (t u : LatticeSeed I Λ) (hd : u.d = s.d) (hdt : t.d = s.d)
      (hb : ∀ j, u.basis j = if j = k then -t.basis k else
        t.basis j + max ⌊s.toSeed.ε j k⌋ 0 • t.basis k) :
      t.quasidualLattice ≤ u.quasidualLattice := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
    have hn (j : I) : ∃ n : ℤ, t.quasidual i (u.basis j) * u.d j = n := by
      obtain ⟨n, hn⟩ := hm j
      have hi : (s.d i : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos i).ne'
      rw [hb j, hd]
      by_cases hj : j = k <;> by_cases hik : i = k
      all_goals simp only [quasidual, hj, hik, hdt, if_true, if_false, map_neg, map_add,
        map_zsmul, LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply,
        Basis.repr_self, Finsupp.single_apply, Algebra.linearMap_apply, algebraMap_int_eq]
      · exact ⟨-1, by
          subst hik
          simp only [eq_intCast, Int.cast_one, smul_eq_mul, mul_one, neg_mul, Int.reduceNeg,
            Int.cast_neg, neg_inj]
          field_simp⟩
      · exact ⟨0, by simp only [Ne.symm hik, ↓reduceIte, eq_intCast, Int.cast_zero, smul_eq_mul,
          mul_zero, neg_zero, zero_mul]⟩
      · have hk' : (s.d k : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos k).ne'
        refine ⟨n, ?_⟩
        simp only [map_zero, map_one, smul_eq_mul, mul_one, zsmul_eq_mul]
        field_simp; linear_combination hn
      · by_cases hji : j = i
        · exact ⟨1, by
            subst hji
            simp only [↓reduceIte, eq_intCast, Int.cast_one, smul_eq_mul, mul_one, Ne.symm hik,
              Int.cast_zero, mul_zero, smul_zero, add_zero]
            field_simp⟩
        · exact ⟨0, by simp only [hji, ↓reduceIte, eq_intCast, Int.cast_zero, smul_eq_mul,
            mul_zero, Ne.symm hik, smul_zero, add_zero, zero_mul]⟩
    choose n hn using hn
    have hφ : t.quasidual i = ∑ j, n j • u.quasidual j := by
      refine u.basis.ext fun l => ?_
      have hl : (u.d l : ℚ) ≠ 0 := by exact_mod_cast (u.d_pos l).ne'
      simp only [quasidual, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
        Basis.coord_apply, Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast, smul_eq_mul,
        LinearMap.coe_sum, LinearMap.coe_smul, zsmul_eq_mul, Algebra.mul_smul_comm,
        Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.intCast_apply, Basis.repr_self,
        Finsupp.single_apply, MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← hn l]
      field_simp
    rw [hφ]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hb (j : I) : (s.mutate k hk).basis j = s.mutationAut k (s.basis j) :=
    Basis.map_apply _ _ _
  refine le_antisymm (key _ _ rfl rfl fun j => ?_) (key _ _ rfl rfl fun j => ?_)
  · simp only [hb, mutationAut_basis, ↓reduceIte]
    split_ifs with hj
    · rw [hj, neg_neg]
    · rw [smul_neg, add_neg_cancel_right]
  · rw [hb, mutationAut_basis]

def aMutationPrime (k : I) (hk : k ∉ s.frozen) :
    (s.quasidualLattice →+ Additive Kˣ) ≃ ((s.mutate k hk).quasidualLattice →+ Additive Kˣ) :=
  (LinearEquiv.ofEq _ _ (s.quasidualLattice_mutate k hk)).toAddEquiv.symm.addMonoidHomCongrLeftEquiv

def aMutationSharp (k : I) (hk : k ∉ s.frozen) (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) :
    s.quasidualLattice →+ Additive Kˣ :=
  (s.aMutationPrime k hk).symm (s.aMutation k hk a ha)

end ClusterEnsemble.LatticeSeed
