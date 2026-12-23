import Canon.Skein.Cluster.FockGoncharov.ElementaryMap
import Canon.Skein.Cluster.FockGoncharov.ModularGroup
import Canon.Skein.Cluster.FockGoncharov.SeedTorus


noncomputable section

open AlgebraicGeometry Module

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] (s : LatticeSeed I Λ)

def xGeneric : Λ →+ Additive ((torusScheme ℚ s.xPositive.Λ).functionField)ˣ where
  toFun v := .ofMul
    (((Units.map (algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ) _).toMonoidHom).comp
      (AddMonoidAlgebra.of ℚ s.xPositive.Λ).toHomUnits) (Multiplicative.ofAdd v))
  map_zero' := congrArg Additive.ofMul (MonoidHom.map_one _)
  map_add' v w := congrArg Additive.ofMul
    (MonoidHom.map_mul _ (Multiplicative.ofAdd v) (Multiplicative.ofAdd w))

def aGeneric : s.quasidualLattice →+ Additive ((torusScheme ℚ s.aPositive.Λ).functionField)ˣ where
  toFun w := .ofMul
    (((Units.map (algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ) _).toMonoidHom).comp
      (AddMonoidAlgebra.of ℚ s.aPositive.Λ).toHomUnits) (Multiplicative.ofAdd w))
  map_zero' := congrArg Additive.ofMul (MonoidHom.map_one _)
  map_add' v w := congrArg Additive.ofMul
    (MonoidHom.map_mul _ (Multiplicative.ofAdd v) (Multiplicative.ofAdd w))

def xMutationIso (k : I) (hk : k ∉ s.frozen) :
    PositiveBirationalIso s.xPositive (s.mutate k hk).xPositive :=
  s.xPositive.elementaryIso (m := s.basis k)
    (n := ((s.mutate k hk).basis.constr ℤ fun i => if i = k then 0
      else -⌊s.toSeed.ε i k⌋).toAddMonoidHom) (by
    have hb : s.basis k = -(s.mutate k hk).basis k := by
      rw [show (s.mutate k hk).basis k = s.mutationAut k (s.basis k) from Basis.map_apply _ _ _,
        mutationAut_basis, if_pos rfl, neg_neg]
    have h : ((s.mutate k hk).basis.constr ℤ fun i => if i = k then (0 : ℤ)
        else -⌊s.toSeed.ε i k⌋) (s.basis k) = 0 := by
      rw [hb, map_neg, Basis.constr_basis, if_pos rfl, neg_zero]
    exact h)

def quasidualMutationEquiv (k : I) (hk : k ∉ s.frozen) :
    (s.mutate k hk).quasidualLattice ≃ₗ[ℤ] s.quasidualLattice :=
  let t := s.quasidualBasis.constr ℤ fun i => if i = k then -s.quasidualBasis k +
    ∑ j, (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat • s.quasidualBasis j else s.quasidualBasis i
  ((s.mutate k hk).quasidualBasis.equiv s.quasidualBasis (Equiv.refl I)).trans <|
    LinearEquiv.ofInvolutive t fun x => LinearMap.congr_fun (show t ∘ₗ t = LinearMap.id from
      s.quasidualBasis.ext fun i => by
        have ha : s.toSeed.exchangeExponent k (Seed.integral_row hk) k = 0 := by
          have h0 : s.form (s.basis k) (s.basis k) = 0 := by
            linarith [s.form_skew (s.basis k) (s.basis k)]
          have h' : s.toSeed.ε k k = 0 := by
            show s.form (s.basis k) (s.basis k) * s.d k = 0
            rw [h0, zero_mul]
          exact_mod_cast (s.toSeed.exchangeExponent_cast k (Seed.integral_row hk) k).trans h'
        have hS (j : I) : (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat • t (s.quasidualBasis j) =
            (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat • s.quasidualBasis j := by
          by_cases hj : j = k
          · rw [hj, ha, neg_zero, Int.toNat_zero, zero_smul, zero_smul]
          · show _ • s.quasidualBasis.constr ℤ _ (s.quasidualBasis j) = _
            rw [Basis.constr_basis, if_neg hj]
        have ht (j : I) : t (s.quasidualBasis j) = if j = k then -s.quasidualBasis k +
            ∑ j, (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat • s.quasidualBasis j
            else s.quasidualBasis j := Basis.constr_basis _ _ _ _
        by_cases h : i = k
        · rw [h, LinearMap.comp_apply, ht, if_pos rfl, map_add, map_neg, map_sum, ht, if_pos rfl,
            LinearMap.id_apply]
          simp only [map_nsmul, hS]
          abel
        · rw [LinearMap.comp_apply, ht, if_neg h, ht, if_neg h, LinearMap.id_apply]) x

def aMutationIso (k : I) (hk : k ∉ s.frozen) :
    PositiveBirationalIso s.aPositive (s.mutate k hk).aPositive :=
  let E := s.aPositive.elementaryIso
    (m := s.quasidualBasis.equivFun.symm fun j => s.toSeed.exchangeExponent k (Seed.integral_row hk) j)
    (n := -(s.quasidualBasis.coord k).toAddMonoidHom) (by
      have h0 : s.form (s.basis k) (s.basis k) = 0 := by
        linarith [s.form_skew (s.basis k) (s.basis k)]
      have h' : s.toSeed.ε k k = 0 := by
        show s.form (s.basis k) (s.basis k) * s.d k = 0
        rw [h0, zero_mul]
      have ha : s.toSeed.exchangeExponent k (Seed.integral_row hk) k = 0 :=
        by exact_mod_cast (s.toSeed.exchangeExponent_cast k (Seed.integral_row hk) k).trans h'
      have h : -(s.quasidualBasis.coord k (s.quasidualBasis.equivFun.symm
          fun j => s.toSeed.exchangeExponent k (Seed.integral_row hk) j)) = 0 := by
        rw [Basis.coord_apply, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply, ha, neg_zero]
      exact h)
  let M := PositiveTorus.monomialIso (H₁ := s.aPositive) (H₂ := (s.mutate k hk).aPositive)
    (s.quasidualMutationEquiv k hk).toAddEquiv
  { pullback := M.pullback.trans E.pullback
    mapsTo_pullback := E.mapsTo_pullback.comp M.mapsTo_pullback
    mapsTo_pullback_symm := M.mapsTo_pullback_symm.comp E.mapsTo_pullback_symm }

def ClusterStep.xIso {s : LatticeSeed I Λ} :
    {t : LatticeSeed I Λ} → s.ClusterStep t → PositiveBirationalIso s.xPositive t.xPositive
  | _, .mutate k hk => s.xMutationIso k hk
  | t, .iso e => PositiveTorus.monomialIso (H₁ := s.xPositive) (H₂ := t.xPositive)
      (t.basis.equiv s.basis e.σ.symm).toAddEquiv

def ClusterStep.aIso {s : LatticeSeed I Λ} :
    {t : LatticeSeed I Λ} → s.ClusterStep t → PositiveBirationalIso s.aPositive t.aPositive
  | _, .mutate k hk => s.aMutationIso k hk
  | t, .iso e => PositiveTorus.monomialIso (H₁ := s.aPositive) (H₂ := t.aPositive)
      (t.quasidualBasis.equiv s.quasidualBasis e.σ.symm).toAddEquiv

end ClusterEnsemble.LatticeSeed
