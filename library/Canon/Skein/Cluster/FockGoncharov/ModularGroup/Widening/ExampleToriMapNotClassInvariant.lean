import Canon.Skein.Cluster.FockGoncharov.ModularGroup

namespace ClusterEnsemble.LatticeSeed.ModularGroupToriMapClass

open CategoryTheory

/-- `μ_k^* X'_k = X_k⁻¹`, evaluated on the basis vector `e'_k`. -/
theorem xMutation_basis_self {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) {K : Type*} [CommRing K] (k : I) (hk : k ∉ s.frozen)
    (x : Λ →+ Additive Kˣ) (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) :
    s.xMutation k hk x hx ((s.mutate k hk).basis k) = Additive.ofMul (x (s.basis k)).toMul⁻¹ := by
  simp [xMutation]

/-- `μ_k^* A'_k = A_k⁻¹ (A_k⁺ + A_k⁻)`, evaluated on the quasidual vector `f'_k`. -/
theorem aMutation_basis_self {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) {K : Type*} [CommRing K] (k : I) (hk : k ∉ s.frozen)
    (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) :
    s.aMutation k hk a ha ((s.mutate k hk).quasidualBasis k) =
      Additive.ofMul ((a (s.quasidualBasis k)).toMul⁻¹ * ha.unit) := by
  simp [aMutation]

/-- A rank-one seed with zero form has `ε_kk = 0`. -/
theorem exchangeExponent_eq_zero (v : LatticeSeed Unit (Unit → ℤ)) (hv : v.form = 0)
    (h : () ∉ v.frozen) (i : Unit) : v.toSeed.exchangeExponent () (Seed.integral_row h) i = 0 := by
  have := v.toSeed.exchangeExponent_cast () (Seed.integral_row h) i
  rw [show v.toSeed.ε () i = 0 by simp [LatticeSeed.toSeed, hv]] at this
  exact_mod_cast this

/-- A rank-one seed with zero form has `A_k⁺ = 1`. -/
theorem aPlus_eq_one (v : LatticeSeed Unit (Unit → ℤ)) (hv : v.form = 0) (h : () ∉ v.frozen)
    {M : Type*} [CommMonoid M] (A : Unit → M) : v.toSeed.aPlus () (Seed.integral_row h) A = 1 := by
  simp [Seed.aPlus, exchangeExponent_eq_zero v hv h]

/-- A rank-one seed with zero form has `A_k⁻ = 1`. -/
theorem aMinus_eq_one (v : LatticeSeed Unit (Unit → ℤ)) (hv : v.form = 0) (h : () ∉ v.frozen)
    {M : Type*} [CommMonoid M] (A : Unit → M) : v.toSeed.aMinus () (Seed.integral_row h) A = 1 := by
  simp [Seed.aMinus, exchangeExponent_eq_zero v hv h]

/-- `(a⁻¹ u)⁻¹ u = a` in a commutative group. -/
theorem inv_mul_inv_mul {G : Type*} [CommGroup G] (a u : G) : (a⁻¹ * u)⁻¹ * u = a := by
  rw [mul_inv_rev, inv_inv, mul_comm u⁻¹ a, mul_assoc, inv_mul_cancel, mul_one]

/-- On a rank-one seed `v` with zero form, `μ μ : v → μμ(v)` followed by any seed isomorphism
`μμ(v) → v` is a trivial seed cluster transformation. -/
theorem isTrivial_mutate_mutate_iso (v : LatticeSeed Unit (Unit → ℤ)) (hv : v.form = 0)
    (hk : () ∉ v.frozen) (hk' : () ∉ (v.mutate () hk).frozen)
    (e : ((v.mutate () hk).mutate () hk').Iso v) :
    ClusterTransformation.IsTrivial
      (((Quiver.Path.nil.cons (ClusterStep.mutate () hk : v ⟶ v.mutate () hk)).cons
        (ClusterStep.mutate (s := v.mutate () hk) () hk' :
          v.mutate () hk ⟶ (v.mutate () hk).mutate () hk')).cons
        (ClusterStep.iso e : (v.mutate () hk).mutate () hk' ⟶ v) :
        v.ClusterTransformation v) := by
  intro K _
  have hσ : e.σ.symm () = () := rfl
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · simp only [ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap] at h
    split_ifs at h with h1
    simp only [ClusterStep.xMap] at h
    split_ifs at h with h2
    simp only [ClusterStep.xMap, Option.some.injEq] at h
    subst h
    apply AddMonoidHom.toIntLinearMap_injective
    refine v.basis.ext fun i => ?_
    obtain ⟨⟩ := i
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply, hσ,
      xMutation_basis_self, toMul_ofMul, inv_inv, ofMul_toMul]
  · simp only [ClusterTransformation.toriMap, Option.bind, ClusterStep.aMap] at h
    split_ifs at h with h1
    simp only [ClusterStep.aMap] at h
    split_ifs at h with h2
    simp only [ClusterStep.aMap, Option.some.injEq] at h
    subst h
    apply AddMonoidHom.toIntLinearMap_injective
    refine v.quasidualBasis.ext fun i => ?_
    obtain ⟨⟩ := i
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply, hσ,
      aMutation_basis_self, toMul_ofMul]
    have key : ∀ u : Kˣ, (u : K) = (h1.unit : K) →
        ((a (v.quasidualBasis ())).toMul⁻¹ * h1.unit)⁻¹ * u =
          (a (v.quasidualBasis ())).toMul :=
      fun u hu => by rw [Units.ext hu, inv_mul_inv_mul]
    refine (congrArg Additive.ofMul (key _ ?_)).trans (ofMul_toMul _)
    rw [IsUnit.unit_spec, IsUnit.unit_spec, aPlus_eq_one (v.mutate () hk) hv hk',
      aMinus_eq_one (v.mutate () hk) hv hk', aPlus_eq_one v hv hk, aMinus_eq_one v hv hk]

/-- On a rank-one seed `v`, the X-map of `μ μ` followed by any seed isomorphism `μμ(v) → v` is
undefined at every point `x` where `1 + X` is no unit. -/
theorem toriMap_fst_mutate_mutate_iso_eq_none (v : LatticeSeed Unit (Unit → ℤ))
    (hk : () ∉ v.frozen) (hk' : () ∉ (v.mutate () hk).frozen)
    (e : ((v.mutate () hk).mutate () hk').Iso v) (K : Type) [CommRing K]
    (x : (Unit → ℤ) →+ Additive Kˣ) (hx : ¬ IsUnit (1 + ((x (v.basis ())).toMul : K))) :
    (ClusterTransformation.toriMap K
      (((Quiver.Path.nil.cons (ClusterStep.mutate () hk : v ⟶ v.mutate () hk)).cons
        (ClusterStep.mutate (s := v.mutate () hk) () hk' :
          v.mutate () hk ⟶ (v.mutate () hk).mutate () hk')).cons
        (ClusterStep.iso e : (v.mutate () hk).mutate () hk' ⟶ v) :
        v.ClusterTransformation v)).1 x = none := by
  simp [ClusterTransformation.toriMap, ClusterStep.xMap, hx]

/-- The X-maps of loops are not constant on classes in the cluster modular groupoid: on the
rank-one seed (`Λ = ℤ`, `e = 1`, `I₀ = ∅`, `d = 1`, zero form), the loop `μ μ` closed up by
`σ = 1` and the empty loop have the same class, but over `ℚ` their X-maps differ at `X = −1`.
Catalogue: qt-def-cluster-modular-group. -/
theorem not_toriMap_fst_eq_of_class_eq :
    ¬ ∀ (s : LatticeSeed Unit (Unit → ℤ)), s.frozen = ∅ →
      ∀ (c c' : s.ClusterTransformation s),
        (Quotient.functor (TrivialHomRel (I := Unit) (Λ := Unit → ℤ))).map
            (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) =
          (Quotient.functor (TrivialHomRel (I := Unit) (Λ := Unit → ℤ))).map
            (composePath ((Quiver.FreeGroupoid.of _).mapPath c')) →
        ∀ (K : Type) [CommRing K], (c.toriMap K).1 = (c'.toriMap K).1 := by
  intro h
  let v : LatticeSeed Unit (Unit → ℤ) :=
    { basis := Pi.basisFun ℤ Unit
      frozen := ∅
      d := fun _ => 1
      d_pos := fun _ => one_pos
      gcd_d := fun _ => by simp
      form := 0
      form_skew := fun _ _ => by simp
      integral := fun _ _ _ => ⟨0, by simp⟩ }
  have hv : v.form = 0 := rfl
  have hk : () ∉ v.frozen := fun h => h
  have hk' : () ∉ (v.mutate () hk).frozen := fun h => h
  have e : ((v.mutate () hk).mutate () hk').Iso v :=
    { σ := 1
      frozen_iff := fun _ => Iff.rfl
      d_eq := fun _ => rfl
      form_eq := fun _ _ => rfl }
  have hcl := CategoryTheory.Quotient.sound _
    (TrivialHomRel.of _ (isTrivial_mutate_mutate_iso v hv hk hk' e))
  let x : (Unit → ℤ) →+ Additive ℚˣ :=
    (v.basis.constr ℤ fun _ => Additive.ofMul (-1 : ℚˣ)).toAddMonoidHom
  have hx : ¬ IsUnit (1 + ((x (v.basis ())).toMul : ℚ)) := by
    rw [show x (v.basis ()) = Additive.ofMul (-1 : ℚˣ) from
      Module.Basis.constr_basis (b := v.basis) (S := ℤ) (fun _ => Additive.ofMul (-1 : ℚˣ)) ()]
    simp
  have hne := congrFun (h v rfl _ Quiver.Path.nil hcl ℚ) x
  rw [toriMap_fst_mutate_mutate_iso_eq_none v hk hk' e ℚ x hx] at hne
  change none = some x at hne
  simp at hne

end ClusterEnsemble.LatticeSeed.ModularGroupToriMapClass
