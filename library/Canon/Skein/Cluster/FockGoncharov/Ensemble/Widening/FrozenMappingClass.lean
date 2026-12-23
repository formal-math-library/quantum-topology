import Canon.Skein.Cluster.FockGoncharov.Ensemble


noncomputable section

namespace ClusterEnsemble.LatticeSeed.EnsembleWideningMappingClass

open CategoryTheory

section General

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

omit [DecidableEq I] in
theorem form_basis_self (s : LatticeSeed I Λ) (k : I) :
    s.form (s.basis k) (s.basis k) = 0 := by
  have := s.form_skew (s.basis k) (s.basis k); linarith

theorem mutate_ε_left (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I) :
    (s.mutate k hk).toSeed.ε i k = -s.toSeed.ε i k := by
  by_cases hi : i = k
  · subst hi
    simp [LatticeSeed.toSeed, mutate, form_basis_self]
  · simp [LatticeSeed.toSeed, mutate, hi, form_basis_self]

theorem mutate_floor_ε (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I) :
    ⌊(s.mutate k hk).toSeed.ε i k⌋ = -⌊s.toSeed.ε i k⌋ := by
  obtain ⟨n, hn⟩ := s.toSeed.ε_int i k fun h => hk h.2
  rw [mutate_ε_left, hn, ← Int.cast_neg, Int.floor_intCast, Int.floor_intCast]

theorem xMutation_basis (s : LatticeSeed I Λ) {K : Type*} [CommRing K] (k : I)
    (hk : k ∉ s.frozen) (x : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K)))
    (i : I) : s.xMutation k hk x hx ((s.mutate k hk).basis i) = .ofMul (if i = k then
      (x (s.basis k)).toMul⁻¹ else (x (s.basis i)).toMul * (if 0 < ⌊s.toSeed.ε i k⌋ then
        (x (s.basis k)).toMul⁻¹ * hx.unit else hx.unit) ^ (-⌊s.toSeed.ε i k⌋)) := by
  simp only [xMutation, LinearMap.toAddMonoidHom_coe]
  exact Module.Basis.constr_basis _ _ _ _

theorem mutate_mutate_basis (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I) :
    ((s.mutate k hk).mutate k hk).basis i =
      s.basis i + (if i = k then 0 else ⌊s.toSeed.ε i k⌋) • s.basis k := by
  have h1 : ∀ j, (s.mutate k hk).basis j = s.mutationAut k (s.basis j) :=
    fun j => Module.Basis.map_apply _ _ _
  have h2 : ((s.mutate k hk).mutate k hk).basis i =
      (s.mutate k hk).mutationAut k ((s.mutate k hk).basis i) := Module.Basis.map_apply _ _ _
  rw [h2, mutationAut_basis, mutate_floor_ε]
  by_cases hi : i = k
  · subst hi
    simp [h1]
  · simp only [if_neg hi, h1, mutationAut_basis, ↓reduceIte, smul_neg]
    rw [← sub_eq_add_neg, add_sub_assoc, ← sub_smul, max_zero_sub_max_neg_zero_eq_self]

theorem form_mutate_mutate_basis (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (a b : I) :
    s.form (((s.mutate k hk).mutate k hk).basis a) (((s.mutate k hk).mutate k hk).basis b) =
      s.form (s.basis a) (s.basis b) := by
  have hm : ∀ i, i ≠ k →
      ((⌊s.toSeed.ε i k⌋ : ℤ) : ℚ) = s.form (s.basis i) (s.basis k) * s.d k := by
    intro i _
    obtain ⟨n, hn⟩ := s.integral i k fun h => hk h.2
    have he : s.toSeed.ε i k = n := hn
    rw [he, Int.floor_intCast, ← hn]
  have hkk := form_basis_self s k
  rw [mutate_mutate_basis, mutate_mutate_basis]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
  by_cases ha : a = k <;> by_cases hb : b = k
  · subst ha; subst hb; simp [hkk]
  · subst ha; simp only [↓reduceIte, if_neg hb, Int.cast_zero, zero_mul, add_zero, hkk, mul_zero]
  · subst hb; simp only [↓reduceIte, if_neg ha, Int.cast_zero, zero_mul, add_zero, hkk,
      mul_zero]
  · simp only [if_neg ha, if_neg hb, hm a ha, hm b hb, hkk, mul_zero, add_zero]
    linear_combination (s.form (s.basis a) (s.basis k) * s.d k) *
      s.form_skew (s.basis k) (s.basis b)

def mutateMutateIso (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    ((s.mutate k hk).mutate k hk).Iso s where
  σ := 1
  frozen_iff := fun _ => Iff.rfl
  d_eq := fun _ => rfl
  form_eq := fun a b => (form_mutate_mutate_basis s k hk a b).symm

def mutateMutateLoop (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    s.ClusterTransformation s :=
  ((Quiver.Path.nil.cons (ClusterStep.mutate k hk : s ⟶ s.mutate k hk)).cons
    (ClusterStep.mutate (s := s.mutate k hk) k hk :
      s.mutate k hk ⟶ (s.mutate k hk).mutate k hk)).cons
    (ClusterStep.iso (mutateMutateIso s k hk) : (s.mutate k hk).mutate k hk ⟶ s)

theorem isXTrivial_mutate_mutate_iso (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (hk' : k ∉ (s.mutate k hk).frozen) (e : ((s.mutate k hk).mutate k hk').Iso s)
    (he : e.σ = 1) :
    ClusterTransformation.IsXTrivial
      (((Quiver.Path.nil.cons (ClusterStep.mutate k hk : s ⟶ s.mutate k hk)).cons
      (ClusterStep.mutate (s := s.mutate k hk) k hk' :
        s.mutate k hk ⟶ (s.mutate k hk).mutate k hk')).cons
      (ClusterStep.iso e : (s.mutate k hk).mutate k hk' ⟶ s) : s.ClusterTransformation s) := by
  intro K _ x y h
  have hσ : ∀ i, e.σ.symm i = i := fun i => by rw [he]; rfl
  simp only [ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap] at h
  split_ifs at h with h1
  simp only [ClusterStep.xMap] at h
  split_ifs at h with h2
  simp only [ClusterStep.xMap, Option.some.injEq] at h
  subst h
  apply AddMonoidHom.toIntLinearMap_injective
  refine s.basis.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply, hσ]
  rw [xMutation_basis]
  have hv2 := IsUnit.unit_spec h2
  generalize h2.unit = U2 at hv2 ⊢
  simp only [xMutation_basis, mutate_floor_ε, if_pos, toMul_ofMul] at hv2 ⊢
  by_cases hi : i = k
  · subst hi; simp
  · set X := (x (s.basis k)).toMul
    have hu : U2 = X⁻¹ * h1.unit := Units.ext <| by
      rw [hv2, Units.val_mul, IsUnit.unit_spec, mul_add, mul_one, Units.inv_mul]; ring
    simp only [hi, if_false, inv_inv, hu]
    set n := ⌊s.toSeed.ε i k⌋
    rw [mul_assoc]
    conv_rhs => rw [← ofMul_toMul (x (s.basis i)), ← mul_one (x (s.basis i)).toMul]
    congr 2
    by_cases hn : 0 < n
    · rw [if_pos hn, if_neg (by omega), neg_neg, zpow_neg, inv_mul_cancel]
    · by_cases hn' : 0 < -n
      · rw [if_neg hn, if_pos hn', neg_neg, ← mul_assoc, mul_inv_cancel, one_mul, zpow_neg,
          inv_mul_cancel]
      · rw [show n = 0 by omega]
        simp

theorem isXTrivial_mutateMutateLoop (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    (mutateMutateLoop s k hk).IsXTrivial :=
  isXTrivial_mutate_mutate_iso s k hk hk (mutateMutateIso s k hk) rfl

theorem mappingClass_mutateMutateLoop (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    (CategoryTheory.Quotient.functor XTrivialHomRel).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath (mutateMutateLoop s k hk))) = 𝟙 _ :=
  (CategoryTheory.Quotient.sound _
    (XTrivialHomRel.of _ (isXTrivial_mutateMutateLoop s k hk))).trans
    (CategoryTheory.Functor.map_id _ _)

end General


abbrev seedFrozenA2 : Seed (Fin 2) where
  frozen := {1}
  ε := !![0, 1; -1, 0]
  ε_int a b _ := ⟨!![0, 1; -1, 0] a b, by fin_cases a <;> fin_cases b <;> simp⟩
  d := fun _ => 1
  d_pos := fun _ => one_pos
  gcd_d := fun _ => by decide
  skew a b := by fin_cases a <;> fin_cases b <;> norm_num

abbrev frozenA2 : LatticeSeed (Fin 2) (Fin 2 → ℤ) := seedFrozenA2.toLatticeSeed

theorem zero_not_mem_frozenA2 : (0 : Fin 2) ∉ frozenA2.frozen :=
  fun h => absurd (Set.mem_singleton_iff.mp h) (by decide)

theorem frozenA2_frozen_ne_empty : frozenA2.frozen ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp ⟨1, Set.mem_singleton 1⟩

theorem frozenA2_ε : frozenA2.toSeed.ε 0 1 = 1 ∧ frozenA2.toSeed.ε 1 0 = -1 := by
  simp [LatticeSeed.toSeed, Seed.toLatticeSeed, Fin.sum_univ_two]

theorem isXTrivial_frozenA2 :
    (mutateMutateLoop frozenA2 0 zero_not_mem_frozenA2).IsXTrivial :=
  isXTrivial_mutateMutateLoop frozenA2 0 zero_not_mem_frozenA2

theorem mappingClass_frozenA2 :
    (CategoryTheory.Quotient.functor XTrivialHomRel).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath
        (mutateMutateLoop frozenA2 0 zero_not_mem_frozenA2))) = 𝟙 _ :=
  mappingClass_mutateMutateLoop frozenA2 0 zero_not_mem_frozenA2

theorem exists_frozen_seed_xTrivial_loop :
    ∃ (s : LatticeSeed (Fin 2) (Fin 2 → ℤ)) (c : s.ClusterTransformation s),
      s.frozen ≠ ∅ ∧ c.length = 3 ∧ c.IsXTrivial :=
  ⟨frozenA2, mutateMutateLoop frozenA2 0 zero_not_mem_frozenA2, frozenA2_frozen_ne_empty, rfl,
    isXTrivial_frozenA2⟩


abbrev seedFreeA2 : Seed (Fin 2) where
  frozen := ∅
  ε := !![0, 1; -1, 0]
  ε_int a b _ := ⟨!![0, 1; -1, 0] a b, by fin_cases a <;> fin_cases b <;> simp⟩
  d := fun _ => 1
  d_pos := fun _ => one_pos
  gcd_d := fun _ => by decide
  skew a b := by fin_cases a <;> fin_cases b <;> norm_num

theorem zero_not_mem_freeA2 : (0 : Fin 2) ∉ seedFreeA2.toLatticeSeed.frozen := fun h => h

theorem isXTrivial_freeA2 :
    seedFreeA2.toLatticeSeed.frozen = ∅ ∧
      (mutateMutateLoop seedFreeA2.toLatticeSeed 0 zero_not_mem_freeA2).IsXTrivial :=
  ⟨rfl, isXTrivial_mutateMutateLoop _ 0 zero_not_mem_freeA2⟩

end ClusterEnsemble.LatticeSeed.EnsembleWideningMappingClass
