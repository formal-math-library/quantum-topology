import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Pentagon
import Canon.Lemmas.Cluster.FrozenRankTwo
import Canon.Lemmas.Cluster.SeedClass

noncomputable section

namespace ClusterEnsemble.SpacesAndSchemesSanity

open CategoryTheory AlgebraicGeometry Module LatticeSeed ClusterModularGroupoid.Component

section General

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- Pin (the common coordinate groupoid): the coordinate groupoid of `A_{|i|}` is `G_{|i|}`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem aPositiveSpace_G (s : LatticeSeed I Λ) :
    (aPositiveSpace s).G = ClusterModularGroupoid.Component s :=
  rfl

/-- Pin (the common coordinate groupoid): the coordinate groupoid of `X_{|i|}` is `G_{|i|}`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_G (s : LatticeSeed I Λ) :
    (xPositiveSpace s).G = ClusterModularGroupoid.Component s :=
  rfl

/-- The coordinate groupoids of `A_{|i|}` and `X_{|i|}` are connected: besides being
preconnected they contain the seed they are built from, so neither positive space is empty. -/
theorem isConnected_aPositiveSpace_G (s : LatticeSeed I Λ) :
    IsConnected (aPositiveSpace s).G ∧ IsConnected (xPositiveSpace s).G :=
  ⟨{ (aPositiveSpace s).isPreconnected with is_nonempty := ⟨base s⟩ },
    { (xPositiveSpace s).isPreconnected with is_nonempty := ⟨base s⟩ }⟩

/-- On the object of a seed `t` of `G_{|i|}`, `A_{|i|}` is the seed A-torus `A_t`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem aPositiveSpace_obj (s : LatticeSeed I Λ) (α : ClusterModularGroupoid.Component s) :
    (((aPositiveSpace s).ψ.obj α : PositiveTorus.Birational) : PositiveTorus) =
      α.obj.as.as.aPositive :=
  rfl

/-- On the object of a seed `t` of `G_{|i|}`, `X_{|i|}` is the seed X-torus `X_t`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_obj (s : LatticeSeed I Λ) (α : ClusterModularGroupoid.Component s) :
    (((xPositiveSpace s).ψ.obj α : PositiveTorus.Birational) : PositiveTorus) =
      α.obj.as.as.xPositive :=
  rfl

/-- Same dimension: every chart of `A_{|i|}` has a lattice of rank `|I|`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem aPositiveSpace_finrank (s : LatticeSeed I Λ) (α : ClusterModularGroupoid.Component s) :
    Module.finrank ℤ (((aPositiveSpace s).ψ.obj α : PositiveTorus.Birational) :
      PositiveTorus).Λ = Fintype.card I :=
  Module.finrank_eq_card_basis α.obj.as.as.quasidualBasis

/-- Same dimension: every chart of `X_{|i|}` has a lattice of rank `|I|`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_finrank (s : LatticeSeed I Λ) (α : ClusterModularGroupoid.Component s) :
    Module.finrank ℤ (((xPositiveSpace s).ψ.obj α : PositiveTorus.Birational) :
      PositiveTorus).Λ = Fintype.card I :=
  Module.finrank_eq_card_basis α.obj.as.as.basis

/-- On the class of one step `e` (a mutation or a seed isomorphism), `A_{|i|}` is `e^a`: the
value of the prefunctor `aStep` on `e`, which is `ClusterStep.aIso e` by definition.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem aPositiveSpace_map_step {s t : LatticeSeed I Λ} (e : s.ClusterStep t) :
    (aPositiveSpace s).ψ.map (stepHom e) = aStep.map e :=
  Category.id_comp _

/-- On the class of one step `e` (a mutation or a seed isomorphism), `X_{|i|}` is `e^x`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_map_step {s t : LatticeSeed I Λ} (e : s.ClusterStep t) :
    ((xPositiveSpace s).ψ.map (stepHom e) : PositiveBirationalIso s.xPositive t.xPositive) =
      e.xIso :=
  Category.id_comp _

/-- Empty seed: with `I = ∅` every step is a seed isomorphism.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem step_isIso_of_isEmpty [IsEmpty I] {s t : LatticeSeed I Λ} (e : s.ClusterStep t) :
    ∃ f : s.Iso t, e = .iso f := by
  cases e with
  | mutate k _ => exact (IsEmpty.false k).elim
  | iso f => exact ⟨f, rfl⟩

/-- Empty seed: every chart of `A_{|i|}` has rank `0`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem aPositiveSpace_finrank_of_isEmpty [IsEmpty I] (s : LatticeSeed I Λ)
    (α : ClusterModularGroupoid.Component s) :
    Module.finrank ℤ (((aPositiveSpace s).ψ.obj α : PositiveTorus.Birational) :
      PositiveTorus).Λ = 0 :=
  (aPositiveSpace_finrank s α).trans Fintype.card_eq_zero

/-- Empty seed: every chart of `X_{|i|}` has rank `0`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_finrank_of_isEmpty [IsEmpty I] (s : LatticeSeed I Λ)
    (α : ClusterModularGroupoid.Component s) :
    Module.finrank ℤ (((xPositiveSpace s).ψ.obj α : PositiveTorus.Birational) :
      PositiveTorus).Λ = 0 :=
  (xPositiveSpace_finrank s α).trans Fintype.card_eq_zero

end General

/-- The lattice seed of the seed of rank one: `I = Fin 1`, `I₀ = ∅`, `ε = 0`, `d = 1`. -/
abbrev R : LatticeSeed (Fin 1) (Fin 1 → ℤ) := rankOneSeed.toLatticeSeed

theorem hR : (0 : Fin 1) ∉ R.frozen := Set.notMem_empty 0

/-- The mutation `μ_0 : R → μ_0 R`. -/
abbrev e0 : R.ClusterStep (R.mutate 0 hR) := ClusterStep.mutate 0 hR

/-- Rank one: the class of `μ_0` acts on `X_{|i|}` as the identity, `μ_0^* X^v = X^v`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_mutate_rankOne (v : Fin 1 → ℤ) :
    ((xPositiveSpace R).ψ.map (stepHom e0) :
        PositiveBirationalIso R.xPositive (R.mutate 0 hR).xPositive).pullback
      (algebraMap (AddMonoidAlgebra ℚ (R.mutate 0 hR).xPositive.Λ)
        (torusScheme ℚ (R.mutate 0 hR).xPositive.Λ).functionField
        (AddMonoidAlgebra.single v (1 : ℚ))) =
    algebraMap (AddMonoidAlgebra ℚ R.xPositive.Λ) (torusScheme ℚ R.xPositive.Λ).functionField
      (AddMonoidAlgebra.single v (1 : ℚ)) := by
  rw [xPositiveSpace_map_step]
  have hn : ((R.mutate 0 hR).basis.constr ℤ fun i => if i = 0 then (0 : ℤ)
      else -⌊R.toSeed.ε i 0⌋) v = 0 := by
    have hf : (fun i : Fin 1 => if i = 0 then (0 : ℤ) else -⌊R.toSeed.ε i 0⌋) = 0 := by
      funext i; rw [if_pos (Subsingleton.elim i 0)]; rfl
    rw [hf, map_zero, LinearMap.zero_apply]
  have h := xMutationIso_pullback_single R 0 hR v
  rw [hn, zpow_zero, mul_one] at h
  exact h

/-- Rank one: the class of `μ_0` acts on `A_{|i|}` as `A ↦ 2 / A` (`A⁺ = A⁻ = 1`): `A_{|i|}` sends
it to the value of `aStep` on `μ_0`, which is by definition the A-mutation `μ_0^a`, and `μ_0^a`
pulls `A'_0` back to `2 / A_0`. Here `aStep.map μ_0` is `R.aMutationIso 0 hR` by the definition
of `aStep`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem aPositiveSpace_mutate_rankOne :
    (aPositiveSpace R).ψ.map (stepHom e0) = aStep.map e0 ∧
    (R.aMutationIso 0 hR).pullback
      (algebraMap (AddMonoidAlgebra ℚ (R.mutate 0 hR).aPositive.Λ)
        (torusScheme ℚ (R.mutate 0 hR).aPositive.Λ).functionField
        (AddMonoidAlgebra.single ((R.mutate 0 hR).quasidualBasis 0) (1 : ℚ))) =
    2 / algebraMap (AddMonoidAlgebra ℚ R.aPositive.Λ) (torusScheme ℚ R.aPositive.Λ).functionField
      (AddMonoidAlgebra.single (R.quasidualBasis 0) (1 : ℚ)) := by
  refine ⟨aPositiveSpace_map_step e0, ?_⟩
  have h0 : R.toSeed.exchangeExponent 0 (Seed.integral_row hR) 0 = 0 := exchangeExponent_self_eq_zero R 0 hR
  have hP : (R.toSeed.aPlus 0 (Seed.integral_row hR) fun j => (R.aGeneric (R.quasidualBasis j)).toMul) = 1 := by
    simp only [Seed.aPlus, Fin.prod_univ_one, h0, Int.toNat_zero, pow_zero]
  have hM : (R.toSeed.aMinus 0 (Seed.integral_row hR) fun j => (R.aGeneric (R.quasidualBasis j)).toMul) = 1 := by
    simp only [Seed.aMinus, Fin.prod_univ_one, h0, neg_zero, Int.toNat_zero, pow_zero]
  rw [aMutationIso_pullback_basis R 0 hR (aGeneric_isUnit R 0 hR) 0]
  simp only [LatticeSeed.aMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis,
    toMul_ofMul, hP, hM, Units.val_one]
  rw [div_eq_mul_inv, mul_comm]; norm_num
  left; rfl

/-- Rank one: the class of `μ_0` acts on `X_{|i|}` monomially: every character goes to a
character (it is the identity).
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_mutate_rankOne_monomial
    (v : (((xPositiveSpace R).ψ.obj (stepObj e0) : PositiveTorus.Birational) : PositiveTorus).Λ) :
    ∃ w : (((xPositiveSpace R).ψ.obj (base R) : PositiveTorus.Birational) : PositiveTorus).Λ,
      ((xPositiveSpace R).ψ.map (stepHom e0)).pullback
        (algebraMap (AddMonoidAlgebra ℚ _) (torusScheme ℚ _).functionField
          (AddMonoidAlgebra.single v (1 : ℚ))) =
      algebraMap (AddMonoidAlgebra ℚ _) (torusScheme ℚ _).functionField
        (AddMonoidAlgebra.single w (1 : ℚ)) :=
  ⟨v, xPositiveSpace_mutate_rankOne v⟩

/-- `μ_0 R`. -/
abbrev R1 : LatticeSeed (Fin 1) (Fin 1 → ℤ) := R.mutate 0 hR

theorem hR1 : (0 : Fin 1) ∉ R1.frozen := hR

/-- `μ_0 μ_0 R`. -/
abbrev R2 : LatticeSeed (Fin 1) (Fin 1 → ℤ) := R1.mutate 0 hR1

/-- `e''_i = e_i`: `μ_0 μ_0` gives back the basis of `R`. -/
theorem R2_basis (i : Fin 1) : R2.basis i = R.basis i := by
  rw [mutate_basis_apply, if_pos (Subsingleton.elim i 0), mutate_basis_apply, if_pos rfl, neg_neg,
    Subsingleton.elim i 0]

/-- The seed isomorphism `σ = 1 : μ_0 μ_0 R → R`. -/
def σ1 : R2.Iso R where
  σ := 1
  frozen_iff _ := Iff.rfl
  d_eq _ := rfl
  form_eq a b := by
    rw [R2_basis, R2_basis]
    rfl

/-- The loop `μ_0 μ_0 σ : R → R`, `σ = 1`. -/
abbrev loop : R.ClusterTransformation R :=
  ((Quiver.Path.nil.cons (ClusterStep.mutate (s := R) 0 hR)).cons
    (ClusterStep.mutate (s := R1) 0 hR1)).cons (ClusterStep.iso σ1)

open scoped Classical in
/-- Rank one: where defined, the X-mutation `μ_0` fixes the point (`x(e'_0) = x(−e_0)`). -/
theorem xMap_mutate_rankOne {Λ' : Type} [AddCommGroup Λ'] (s : LatticeSeed (Fin 1) Λ')
    (hk : (0 : Fin 1) ∉ s.frozen) (K : Type) [CommRing K] (x : Λ' →+ Additive Kˣ) :
    (ClusterStep.mutate (s := s) 0 hk).xMap K x = none ∨
      (ClusterStep.mutate (s := s) 0 hk).xMap K x = some x := by
  simp only [ClusterStep.xMap]
  split_ifs with hx
  · right
    refine congrArg some (AddMonoidHom.ext <| LinearMap.congr_fun
      (f := (s.xMutation 0 hk x hx).toIntLinearMap) (g := x.toIntLinearMap)
      ((s.mutate 0 hk).basis.ext fun i => ?_))
    apply Additive.toMul.injective
    simp only [LatticeSeed.xMutation, AddMonoidHom.coe_toIntLinearMap,
      LinearMap.toAddMonoidHom_coe, Basis.constr_basis, toMul_ofMul]
    rw [if_pos (Subsingleton.elim i 0), Subsingleton.elim i 0, mutate_basis_apply, if_pos rfl,
      map_neg, toMul_neg]
  · left
    rfl

open scoped Classical in
/-- Rank one: where defined, the A-mutation `μ_0` is `a(f'_0) = 2 / a(f_0)` (`A⁺ = A⁻ = 1`), the
factor `2` given as a unit `u` of value `1 + 1`. -/
theorem aMap_mutate_rankOne {Λ' : Type} [AddCommGroup Λ'] (s : LatticeSeed (Fin 1) Λ')
    (hk : (0 : Fin 1) ∉ s.frozen) (K : Type) [CommRing K]
    (a : s.quasidualLattice →+ Additive Kˣ) :
    (ClusterStep.mutate (s := s) 0 hk).aMap K a = none ∨
      ∃ (b : (s.mutate 0 hk).quasidualLattice →+ Additive Kˣ) (u : Kˣ),
        (ClusterStep.mutate (s := s) 0 hk).aMap K a = some b ∧ (u : K) = 1 + 1 ∧
        (b ((s.mutate 0 hk).quasidualBasis 0)).toMul = (a (s.quasidualBasis 0)).toMul⁻¹ * u := by
  simp only [ClusterStep.aMap]
  split_ifs with ha
  · right
    have h0 : s.toSeed.exchangeExponent 0 (Seed.integral_row hk) 0 = 0 := exchangeExponent_self_eq_zero s 0 hk
    refine ⟨_, ha.unit, rfl, ?_, ?_⟩
    · rw [IsUnit.unit_spec]
      simp only [Seed.aPlus, Seed.aMinus, Fin.prod_univ_one, h0, neg_zero, Int.toNat_zero,
        pow_zero, Units.val_one]
    · simp only [LatticeSeed.aMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis,
        toMul_ofMul]
      exact if_pos trivial
  · left
    rfl

/-- Rank one: the loop `μ_0 μ_0 σ` (`σ = 1`) is trivial on the seed X-tori AND on the seed A-tori:
on X each `μ_0` fixes the point; on A, `A ↦ 2 / A ↦ 2 / (2 / A) = A`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem loop_isTrivial : loop.IsTrivial := by
  intro K _
  refine ⟨fun x y h => ?_, fun a b h => ?_⟩
  · have e0 : (loop.toriMap K).1 x = (((ClusterStep.mutate (s := R) 0 hR).xMap K x).bind
        ((ClusterStep.mutate (s := R1) 0 hR1).xMap K)).bind ((ClusterStep.iso σ1).xMap K) := rfl
    rw [e0] at h
    rcases xMap_mutate_rankOne R hR K x with h1 | h1 <;> rw [h1] at h
    · cases h
    rw [Option.bind_some] at h
    rcases xMap_mutate_rankOne R1 hR1 K x with h2 | h2 <;> rw [h2] at h
    · cases h
    rw [Option.bind_some] at h
    simp only [ClusterStep.xMap, Option.some.injEq] at h
    subst h
    have hL : (R.basis.equiv R2.basis σ1.σ.symm).toLinearMap = LinearMap.id :=
      R.basis.ext fun i => by
        rw [LinearEquiv.coe_coe, Basis.equiv_apply, Subsingleton.elim (σ1.σ.symm i) i, R2_basis]
        rfl
    exact AddMonoidHom.ext fun v => congrArg x (LinearMap.congr_fun hL v)
  · have e0 : (loop.toriMap K).2 a = (((ClusterStep.mutate (s := R) 0 hR).aMap K a).bind
        ((ClusterStep.mutate (s := R1) 0 hR1).aMap K)).bind ((ClusterStep.iso σ1).aMap K) := rfl
    rw [e0] at h
    rcases aMap_mutate_rankOne R hR K a with h1 | ⟨a1, u1, h1, hu1, hv1⟩ <;> rw [h1] at h
    · cases h
    rw [Option.bind_some] at h
    rcases aMap_mutate_rankOne R1 hR1 K a1 with h2 | ⟨a2, u2, h2, hu2, hv2⟩ <;> rw [h2] at h
    · cases h
    rw [Option.bind_some] at h
    simp only [ClusterStep.aMap, Option.some.injEq] at h
    subst h
    have hu : u2 = u1 := Units.ext (hu2.trans hu1.symm)
    refine AddMonoidHom.ext <| LinearMap.congr_fun
      (f := (a2.comp (R.quasidualBasis.equiv R2.quasidualBasis
        σ1.σ.symm).toLinearMap.toAddMonoidHom).toIntLinearMap)
      (g := a.toIntLinearMap) (R.quasidualBasis.ext fun i => ?_)
    apply Additive.toMul.injective
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Basis.equiv_apply]
    rw [Subsingleton.elim (σ1.σ.symm i) 0, Subsingleton.elim i 0, hv2, hv1, hu, mul_inv_rev,
      inv_inv, mul_comm u1⁻¹, mul_assoc, inv_mul_cancel, mul_one]

/-- The class of the loop in `G_{|i|}`. -/
def loopHom : base R ⟶ base R :=
  ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map
    (composePath ((Quiver.FreeGroupoid.of _).mapPath loop)))

/-- Rank one: the class of the trivial loop is `𝟙` in `G_{|i|}`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem loopHom_eq_id : loopHom = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  change (CategoryTheory.Quotient.functor _).map
    (composePath ((Quiver.FreeGroupoid.of _).mapPath loop)) = 𝟙 _
  rw [CategoryTheory.Quotient.sound _ (TrivialHomRel.of loop loop_isTrivial),
    CategoryTheory.Functor.map_id]

/-- Rank one: `A_{|i|}` sends the class of the trivial loop to `𝟙`, though each `μ_0` is
`A ↦ 2 / A` (`aPositiveSpace_mutate_rankOne`). Follows from `loopHom_eq_id` and `map_id` for
a functor.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem aPositiveSpace_loop : (aPositiveSpace R).ψ.map loopHom = 𝟙 _ :=
  aPathIso_eq_id loop loop_isTrivial

/-- Rank one: `X_{|i|}` sends the class of the trivial loop to `𝟙`. Follows from `loopHom_eq_id`
and `map_id` for a functor.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_loop : (xPositiveSpace R).ψ.map loopHom = 𝟙 _ :=
  xPathIso_eq_id loop loop_isTrivial

/-- Rank two, `ε = 0`: `I = Fin 2`, `I₀ = ∅`, `d = 1`. -/
def zero2 : Seed (Fin 2) where
  frozen := ∅
  ε := 0
  ε_int _ _ _ := ⟨0, by rw [Matrix.zero_apply, Int.cast_zero]⟩
  d _ := 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew _ _ := by rw [Matrix.zero_apply, Matrix.zero_apply, zero_div, neg_zero]

/-- The lattice seed of `zero2`. -/
abbrev Z : LatticeSeed (Fin 2) (Fin 2 → ℤ) := zero2.toLatticeSeed

theorem hZ : (0 : Fin 2) ∉ Z.frozen := Set.notMem_empty 0

/-- The lattice seed of `(I, I₀, ε, d)` has exchange function `ε`. -/
theorem toLatticeSeed_ε {I : Type} [Fintype I] [DecidableEq I] (t : Seed I) (i j : I) :
    t.toLatticeSeed.toSeed.ε i j = t.ε i j := by
  have hj : (t.d j : ℚ) ≠ 0 := by exact_mod_cast (t.d_pos j).ne'
  change t.toLatticeSeed.form (Pi.basisFun ℤ I i) (Pi.basisFun ℤ I j) * t.d j = _
  simp only [Seed.toLatticeSeed, Pi.basisFun_apply, LinearMap.mk₂_apply, Pi.single_apply,
    Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [div_mul_cancel₀ _ hj]

/-- The character `X^v` of the seed X-torus of `s`, in its function field. -/
abbrev chr {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] (s : LatticeSeed I Λ) (v : Λ) :
    (torusScheme ℚ s.xPositive.Λ).functionField :=
  algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ) (torusScheme ℚ s.xPositive.Λ).functionField
    (AddMonoidAlgebra.single v (1 : ℚ))

/-- Rank two, `ε = 0`, `k = 0`: `μ_0^* X'_0 = X_0^{-1}` (formula (13)), not `X_0^{-2}`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_mutate_zero2_basis0 :
    ((xPositiveSpace Z).ψ.map (stepHom (ClusterStep.mutate 0 hZ)) :
        PositiveBirationalIso Z.xPositive (Z.mutate 0 hZ).xPositive).pullback
      (chr Z ((Z.mutate 0 hZ).basis 0)) = chr Z (-Z.basis 0) := by
  rw [xPositiveSpace_map_step]
  refine (xMutationIso_pullback_single Z 0 hZ ((Z.mutate 0 hZ).basis 0)).trans ?_
  rw [Basis.constr_basis, if_pos rfl, zpow_zero, mul_one, mutate_basis_apply, if_pos rfl]

/-- Rank two, `ε = 0`, `k = 0`: `μ_0^* X'_1 = X_1`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_mutate_zero2_basis1 :
    ((xPositiveSpace Z).ψ.map (stepHom (ClusterStep.mutate 0 hZ)) :
        PositiveBirationalIso Z.xPositive (Z.mutate 0 hZ).xPositive).pullback
      (chr Z ((Z.mutate 0 hZ).basis 1)) = chr Z (Z.basis 1) := by
  rw [xPositiveSpace_map_step]
  have h10 : Z.toSeed.ε 1 0 = 0 := by rw [toLatticeSeed_ε]; rfl
  refine (xMutationIso_pullback_single Z 0 hZ ((Z.mutate 0 hZ).basis 1)).trans ?_
  rw [Basis.constr_basis, if_neg (by decide), h10, Int.floor_zero, neg_zero, zpow_zero,
    mul_one, mutate_basis_apply, if_neg (by decide), h10, Int.floor_zero, max_self, zero_smul,
    add_zero]

/-- The object of the target `t` of a step `e` out of the seed of an object `α` of `G_{|s|}`. -/
def stepObjAt {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {s : LatticeSeed I Λ} (α : ClusterModularGroupoid.Component s) {t : LatticeSeed I Λ}
    (e : α.obj.as.as.ClusterStep t) : ClusterModularGroupoid.Component s :=
  ⟨⟨⟨t⟩⟩, (Quotient.sound (Zigzag.of_inv ((CategoryTheory.Quotient.functor _).map
    ((Quiver.FreeGroupoid.of _).map e)))).trans α.property⟩

/-- The class in `G_{|s|}` of the one-step transformation `e` out of the seed of `α`. -/
def stepHomAt {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    {s : LatticeSeed I Λ} (α : ClusterModularGroupoid.Component s) {t : LatticeSeed I Λ}
    (e : α.obj.as.as.ClusterStep t) : α ⟶ stepObjAt α e :=
  ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map ((Quiver.FreeGroupoid.of _).map e))

theorem hZ1 : (0 : Fin 2) ∉ (Z.mutate 0 hZ).frozen := hZ

/-- The form of `zero2` vanishes on the basis. -/
theorem Z_form (i j : Fin 2) : Z.form (Z.basis i) (Z.basis j) = 0 := by
  have hd : (zero2.d j : ℚ) ≠ 0 := by exact_mod_cast (zero2.d_pos j).ne'
  have h := toLatticeSeed_ε zero2 i j
  change Z.form (Z.basis i) (Z.basis j) * (zero2.d j : ℚ) = 0 at h
  exact (mul_eq_zero.1 h).resolve_right hd

/-- `ε = 0`: the basis of `μ_0 Z` is `(−e_0, e_1)`. -/
theorem Z1_basis (i : Fin 2) :
    (Z.mutate 0 hZ).basis i = if i = 0 then -Z.basis 0 else Z.basis i := by
  rw [mutate_basis_apply]
  split_ifs with hi
  · rfl
  · have h : Z.toSeed.ε i 0 = 0 := by
      change Z.form (Z.basis i) (Z.basis 0) * Z.d 0 = 0
      rw [Z_form, zero_mul]
    rw [h, Int.floor_zero, max_self, zero_smul, add_zero]

/-- The exchange function of `μ_0 Z` vanishes. -/
theorem Z1_ε (i j : Fin 2) : (Z.mutate 0 hZ).toSeed.ε i j = 0 := by
  change Z.form ((Z.mutate 0 hZ).basis i) ((Z.mutate 0 hZ).basis j) * Z.d j = 0
  rw [Z1_basis, Z1_basis]
  split_ifs <;> simp only [map_neg, LinearMap.neg_apply, Z_form, neg_zero, zero_mul]

/-- `ε = 0`: the X-mutation at `0` fixes every `X^v` (the exponent of `1 + X_0` vanishes). -/
theorem xMutation_Z_single (v : Fin 2 → ℤ) :
    (Z.xMutationIso 0 hZ).pullback (chr Z v) = chr Z v := by
  have hn : ((Z.mutate 0 hZ).basis.constr ℤ fun i => if i = 0 then (0 : ℤ)
      else -⌊Z.toSeed.ε i 0⌋) v = 0 := by
    have hf : (fun i : Fin 2 => if i = 0 then (0 : ℤ) else -⌊Z.toSeed.ε i 0⌋) = 0 := by
      funext i
      split_ifs
      · rfl
      · change -⌊Z.form (Z.basis i) (Z.basis 0) * Z.d 0⌋ = 0
        rw [Z_form, zero_mul, Int.floor_zero, neg_zero]
    rw [hf, map_zero, LinearMap.zero_apply]
  have h := xMutationIso_pullback_single Z 0 hZ v
  rw [hn, zpow_zero, mul_one] at h
  exact h

/-- The same at `μ_0 Z`, whose exchange function vanishes too. -/
theorem xMutation_Z1_single (v : Fin 2 → ℤ) :
    ((Z.mutate 0 hZ).xMutationIso 0 hZ1).pullback (chr Z v) = chr Z v := by
  have hn : (((Z.mutate 0 hZ).mutate 0 hZ1).basis.constr ℤ fun i => if i = 0 then (0 : ℤ)
      else -⌊(Z.mutate 0 hZ).toSeed.ε i 0⌋) v = 0 := by
    have hf : (fun i : Fin 2 => if i = 0 then (0 : ℤ) else
        -⌊(Z.mutate 0 hZ).toSeed.ε i 0⌋) = 0 := by
      funext i
      split_ifs
      · rfl
      · rw [Z1_ε, Int.floor_zero, neg_zero]
        rfl
    rw [hf, map_zero, LinearMap.zero_apply]
  have h := xMutationIso_pullback_single (Z.mutate 0 hZ) 0 hZ1 v
  rw [hn, zpow_zero, mul_one] at h
  exact h

/-- `X_{|Z|}` on the class of the first `μ_0` is the X-mutation of `Z`. -/
theorem xPositiveSpace_zero2_step1 :
    ((xPositiveSpace Z).ψ.map (stepHom (ClusterStep.mutate 0 hZ)) :
      PositiveBirationalIso Z.xPositive (Z.mutate 0 hZ).xPositive) = Z.xMutationIso 0 hZ :=
  Category.id_comp _

/-- `X_{|Z|}` on the class of the second `μ_0` is the X-mutation of `μ_0 Z`. -/
theorem xPositiveSpace_zero2_step2 :
    ((xPositiveSpace Z).ψ.map (stepHomAt (stepObj (ClusterStep.mutate 0 hZ))
        (ClusterStep.mutate 0 hZ1)) :
      PositiveBirationalIso (Z.mutate 0 hZ).xPositive ((Z.mutate 0 hZ).mutate 0 hZ1).xPositive) =
      (Z.mutate 0 hZ).xMutationIso 0 hZ1 :=
  Category.id_comp _

/-- `X_{|Z|}` on the class of `μ_0` followed by `μ_0` is the composite of the two X-mutations. -/
theorem xPositiveSpace_zero2_twice (x : (torusScheme ℚ Z.xPositive.Λ).functionField) :
    ((xPositiveSpace Z).ψ.map (stepHom (ClusterStep.mutate 0 hZ) ≫
        stepHomAt (stepObj (ClusterStep.mutate 0 hZ)) (ClusterStep.mutate 0 hZ1)) :
        PositiveBirationalIso Z.xPositive ((Z.mutate 0 hZ).mutate 0 hZ1).xPositive).pullback x =
      (Z.xMutationIso 0 hZ).pullback (((Z.mutate 0 hZ).xMutationIso 0 hZ1).pullback x) := by
  refine (congrArg (fun F => PositiveBirationalIso.pullback F x)
    ((xPositiveSpace Z).ψ.map_comp (stepHom (ClusterStep.mutate 0 hZ))
      (stepHomAt (stepObj (ClusterStep.mutate 0 hZ)) (ClusterStep.mutate 0 hZ1)))).trans ?_
  exact (congrArg (fun F : PositiveBirationalIso (Z.mutate 0 hZ).xPositive
      ((Z.mutate 0 hZ).mutate 0 hZ1).xPositive =>
    ((xPositiveSpace Z).ψ.map (stepHom (ClusterStep.mutate 0 hZ)) :
      PositiveBirationalIso Z.xPositive (Z.mutate 0 hZ).xPositive).pullback (F.pullback x))
    xPositiveSpace_zero2_step2).trans (congrArg (fun F : PositiveBirationalIso Z.xPositive
      (Z.mutate 0 hZ).xPositive =>
    F.pullback (((Z.mutate 0 hZ).xMutationIso 0 hZ1).pullback x)) xPositiveSpace_zero2_step1)

/-- Rank two, `ε = 0`: the class of `μ_0` followed by `μ_0` again acts on `X_{|i|}` as the
identity on coordinates, `X''_i ↦ X_i` (a check, not printed).
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_mutate_twice_zero2 (i : Fin 2) :
    ((xPositiveSpace Z).ψ.map (stepHom (ClusterStep.mutate 0 hZ) ≫
        stepHomAt (stepObj (ClusterStep.mutate 0 hZ)) (ClusterStep.mutate 0 hZ1)) :
        PositiveBirationalIso Z.xPositive ((Z.mutate 0 hZ).mutate 0 hZ1).xPositive).pullback
      (chr Z (((Z.mutate 0 hZ).mutate 0 hZ1).basis i)) = chr Z (Z.basis i) := by
  refine (xPositiveSpace_zero2_twice _).trans ?_
  have hb : ((Z.mutate 0 hZ).mutate 0 hZ1).basis i = Z.basis i := by
    rw [mutate_basis_apply]
    split_ifs with hi
    · rw [Z1_basis, if_pos rfl, neg_neg, hi]
    · rw [Z1_ε, Int.floor_zero, max_self, zero_smul, add_zero, Z1_basis, if_neg hi]
  rw [xMutation_Z1_single, xMutation_Z_single, hb]

/-- Rank two, `ε_01 = 1 = −ε_10`, `d = 1`, `I₀ = ∅` (the seed `A₂`). -/
def seedA2 : Seed (Fin 2) where
  frozen := ∅
  ε := !![0, 1; -1, 0]
  ε_int i j _ := ⟨!![0, 1; -1, 0] i j, by fin_cases i <;> fin_cases j <;> norm_num⟩
  d _ := 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The lattice seed of `A₂`. -/
abbrev A2 : LatticeSeed (Fin 2) (Fin 2 → ℤ) := seedA2.toLatticeSeed

theorem hA2 : (0 : Fin 2) ∉ A2.frozen := Set.notMem_empty 0

/-- `A₂`, `k = 0`: `μ_0^* X'_0 = X_0^{-1}`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_mutate_A2_basis0 :
    ((xPositiveSpace A2).ψ.map (stepHom (ClusterStep.mutate 0 hA2)) :
        PositiveBirationalIso A2.xPositive (A2.mutate 0 hA2).xPositive).pullback
      (chr A2 ((A2.mutate 0 hA2).basis 0)) = chr A2 (-A2.basis 0) := by
  rw [xPositiveSpace_map_step]
  refine (xMutationIso_pullback_single A2 0 hA2 ((A2.mutate 0 hA2).basis 0)).trans ?_
  rw [Basis.constr_basis, if_pos rfl, zpow_zero, mul_one, mutate_basis_apply, if_pos rfl]

/-- `A₂`, `k = 0`: `μ_0^* X'_1 = X_1 (1 + X_0)` (`ε_10 = −1`).
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_mutate_A2_basis1 :
    ((xPositiveSpace A2).ψ.map (stepHom (ClusterStep.mutate 0 hA2)) :
        PositiveBirationalIso A2.xPositive (A2.mutate 0 hA2).xPositive).pullback
      (chr A2 ((A2.mutate 0 hA2).basis 1)) =
      (chr A2 (A2.basis 1) * (1 + chr A2 (A2.basis 0)) :
        (torusScheme ℚ A2.xPositive.Λ).functionField) := by
  rw [xPositiveSpace_map_step]
  have h10 : A2.toSeed.ε 1 0 = -1 := by rw [toLatticeSeed_ε]; rfl
  refine (xMutationIso_pullback_single A2 0 hA2 ((A2.mutate 0 hA2).basis 1)).trans ?_
  rw [Basis.constr_basis, if_neg (by decide), h10, show ⌊(-1 : ℚ)⌋ = -1 by norm_num, neg_neg,
    zpow_one, mutate_basis_apply, if_neg (by decide), h10, show ⌊(-1 : ℚ)⌋ = -1 by norm_num,
    show max (-1 : ℤ) 0 = 0 by decide, zero_smul, add_zero]

/-- The seed of an ideal triangulation of the once-punctured torus: `I = Fin 3`, `I₀ = ∅`,
`d = 1`, `ε = [[0, 2, −2], [−2, 0, 2], [2, −2, 0]]`. -/
def torusSeed : Seed (Fin 3) where
  frozen := ∅
  ε := !![0, 2, -2; -2, 0, 2; 2, -2, 0]
  ε_int i j _ := ⟨!![0, 2, -2; -2, 0, 2; 2, -2, 0] i j, by
    fin_cases i <;> fin_cases j <;> norm_num⟩
  d _ := 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The lattice seed of the once-punctured torus. -/
abbrev T : LatticeSeed (Fin 3) (Fin 3 → ℤ) := torusSeed.toLatticeSeed

/-- The once-punctured torus: `A_{|i|}` elaborates. -/
abbrev torusA : PositiveSpace.{0} := aPositiveSpace T

/-- The once-punctured torus: `X_{|i|}` elaborates. -/
abbrev torusX : PositiveSpace.{0} := xPositiveSpace T

/-! ### A seed that is not skew-symmetric

The seed `frozenB2` has `ε_01 = 2`, `ε_10 = -1`, multipliers `(1, 2)` and the index `1` frozen.
The mutation at `0` tells the exchange matrix from its transpose: the exchange binomial of `A'_0`
carries the exponent `ε_01 = 2`, and the factor of `X'_1` the exponent `-ε_10 = 1`. -/

/-- The lattice seed of `frozenB2`. -/
abbrev B : LatticeSeed (Fin 2) (Fin 2 → ℤ) := frozenB2.toLatticeSeed

theorem hB : (0 : Fin 2) ∉ B.frozen := zero_notMem_frozen_frozenB2

/-- The character `A^w` of the seed A-torus of `s`, in its function field. -/
abbrev achr {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (w : s.quasidualLattice) :
    (torusScheme ℚ s.aPositive.Λ).functionField :=
  algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ) (torusScheme ℚ s.aPositive.Λ).functionField
    (AddMonoidAlgebra.single w (1 : ℚ))

theorem exchangeExponent_B_zero : B.toSeed.exchangeExponent 0 (Seed.integral_row hB) 0 = 0 :=
  exchangeExponent_self_eq_zero B 0 hB

theorem exchangeExponent_B_one : B.toSeed.exchangeExponent 0 (Seed.integral_row hB) 1 = 2 := by
  have h := B.toSeed.exchangeExponent_cast 0 (Seed.integral_row hB) 1
  rw [toSeed_toLatticeSeed_ε] at h
  have h1 : frozenB2.ε 0 1 = 2 := by simp [frozenB2]
  rw [h1] at h
  exact_mod_cast h

/-- `frozenB2`, `k = 0`: `A_{|i|}` sends the class of `μ_0` to the `A`-mutation `μ_0^a`, and
`μ_0^a` pulls `A'_0` back to `A_0⁻¹ (1 + A_1²)`, the exchange relation
`A_0 A'_0 = A_1^{ε_01} + 1` with `ε_01 = 2` (the transposed matrix would give `1 + A_1`), and
keeps the frozen coordinate, `A'_1 ↦ A_1`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem aPositiveSpace_mutate_frozenB2 :
    (aPositiveSpace B).ψ.map (stepHom (ClusterStep.mutate 0 hB)) =
      aStep.map (ClusterStep.mutate 0 hB) ∧
    (B.aMutationIso 0 hB).pullback (achr (B.mutate 0 hB) ((B.mutate 0 hB).quasidualBasis 0)) =
      achr B (-B.quasidualBasis 0) * (1 + achr B ((2 : ℤ) • B.quasidualBasis 1)) ∧
    (B.aMutationIso 0 hB).pullback (achr (B.mutate 0 hB) ((B.mutate 0 hB).quasidualBasis 1)) =
      achr B (B.quasidualBasis 1) := by
  refine ⟨aPositiveSpace_map_step _, ?_, ?_⟩
  · rw [aMutationIso_pullback_single, quasidualMutationEquiv_basis, if_pos rfl]
    have hsum : ∑ j, (-B.toSeed.exchangeExponent 0 (Seed.integral_row hB) j).toNat • B.quasidualBasis j = 0 := by
      rw [Fin.sum_univ_two, exchangeExponent_B_zero, exchangeExponent_B_one]
      simp
    have hm : (B.quasidualBasis.equivFun.symm fun j => B.toSeed.exchangeExponent 0 (Seed.integral_row hB) j) =
        (2 : ℤ) • B.quasidualBasis 1 := by
      rw [Basis.equivFun_symm_apply, Fin.sum_univ_two, exchangeExponent_B_zero,
        exchangeExponent_B_one, zero_smul, zero_add]
    rw [hsum, add_zero, hm, map_neg, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
      neg_neg, zpow_one]
  · rw [aMutationIso_pullback_single, quasidualMutationEquiv_basis, if_neg (by decide),
      Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, if_neg (by decide), neg_zero,
      zpow_zero, mul_one]

/-- `frozenB2`, `k = 0`: `μ_0^* X'_1 = X_1 (1 + X_0)`, with the exponent `-ε_10 = 1`; the
transposed matrix would give the exponent `-ε_01 = -2`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_mutate_frozenB2_basis1 :
    ((xPositiveSpace B).ψ.map (stepHom (ClusterStep.mutate 0 hB)) :
        PositiveBirationalIso B.xPositive (B.mutate 0 hB).xPositive).pullback
      (chr B ((B.mutate 0 hB).basis 1)) =
      (chr B (B.basis 1) * (1 + chr B (B.basis 0)) :
        (torusScheme ℚ B.xPositive.Λ).functionField) := by
  rw [xPositiveSpace_map_step]
  have h10 : B.toSeed.ε 1 0 = -1 := by
    rw [toLatticeSeed_ε]
    simp [frozenB2]
  refine (xMutationIso_pullback_single B 0 hB ((B.mutate 0 hB).basis 1)).trans ?_
  rw [Basis.constr_basis, if_neg (by decide), h10, show ⌊(-1 : ℚ)⌋ = -1 by norm_num, neg_neg,
    zpow_one, mutate_basis_apply, if_neg (by decide), h10, show ⌊(-1 : ℚ)⌋ = -1 by norm_num,
    show max (-1 : ℤ) 0 = 0 by decide, zero_smul, add_zero]

/-! ### The pentagon

For the seed `A₂` the composite `σ ∘ μ_1` of the mutation at `1` and the exchange of the two
indices has order five on both spaces: five mutations return every coordinate. -/

/-- The pentagon relation on `A_{|i|}` for the seed `A₂`: the coordinate change of `σ ∘ μ_1` is
not the identity and its fifth power is.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem aPositiveSpace_pentagon_A2 :
    (aPositiveSpace A2Pentagon.lattice).ψ.map A2Pentagon.stepHom ≠ 𝟙 _ ∧
    (aPositiveSpace A2Pentagon.lattice).ψ.map (A2Pentagon.stepHom ≫ A2Pentagon.stepHom ≫
      A2Pentagon.stepHom ≫ A2Pentagon.stepHom ≫ A2Pentagon.stepHom) = 𝟙 _ :=
  ⟨A2Pentagon.aPositiveSpace_map_stepHom_ne_id, A2Pentagon.aPositiveSpace_pentagon⟩

/-- The pentagon relation on `X_{|i|}` for the seed `A₂`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem xPositiveSpace_pentagon_A2 :
    (xPositiveSpace A2Pentagon.lattice).ψ.map A2Pentagon.stepHom ≠ 𝟙 _ ∧
    (xPositiveSpace A2Pentagon.lattice).ψ.map (A2Pentagon.stepHom ≫ A2Pentagon.stepHom ≫
      A2Pentagon.stepHom ≫ A2Pentagon.stepHom ≫ A2Pentagon.stepHom) = 𝟙 _ :=
  ⟨A2Pentagon.xPositiveSpace_map_stepHom_ne_id, A2Pentagon.xPositiveSpace_pentagon⟩

/-! ### The tori of the two spaces

`X_{|i|}` is glued from the `X`-tori and `A_{|i|}` from the `A`-tori.  For the seed of rank one
every coordinate change of the first is monomial (`X ↦ X⁻¹`), and a coordinate change of the
second is not (`A ↦ 2 / A`). -/

/-- Rank one: every coordinate change of `P = X_{|i|}`, between any two of its coordinate
systems, pulls every character back to a character.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem exists_pullback_xPositiveSpace_rankOneSeed (P : PositiveSpace.{0})
    (hP : P = xPositiveSpace rankOneSeed.toLatticeSeed) (α β : P.G) (f : α ⟶ β)
    (v : (P.ψ.obj β).Λ) :
    ∃ w : (P.ψ.obj α).Λ,
      PositiveBirationalIso.pullback (P.ψ.map f)
          (algebraMap (AddMonoidAlgebra ℚ (P.ψ.obj β).Λ)
            (torusScheme ℚ (P.ψ.obj β).Λ).functionField (AddMonoidAlgebra.single v (1 : ℚ))) =
        algebraMap (AddMonoidAlgebra ℚ (P.ψ.obj α).Λ)
          (torusScheme ℚ (P.ψ.obj α).Λ).functionField (AddMonoidAlgebra.single w (1 : ℚ)) := by
  subst hP
  exact exists_pullback_xOnG_eq form_rankOneSeed α β f v

/-- Rank one: some coordinate change of `P = A_{|i|}` pulls a character back to a function that
is not a character; the mutation pulls `A'` back to `2 / A`.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem exists_pullback_aPositiveSpace_rankOneSeed_ne (P : PositiveSpace.{0})
    (hP : P = aPositiveSpace rankOneSeed.toLatticeSeed) :
    ∃ (α β : P.G) (f : α ⟶ β) (v : (P.ψ.obj β).Λ), ∀ w : (P.ψ.obj α).Λ,
      PositiveBirationalIso.pullback (P.ψ.map f)
          (algebraMap (AddMonoidAlgebra ℚ (P.ψ.obj β).Λ)
            (torusScheme ℚ (P.ψ.obj β).Λ).functionField (AddMonoidAlgebra.single v (1 : ℚ))) ≠
        algebraMap (AddMonoidAlgebra ℚ (P.ψ.obj α).Λ)
          (torusScheme ℚ (P.ψ.obj α).Λ).functionField (AddMonoidAlgebra.single w (1 : ℚ)) := by
  subst hP
  exact exists_pullback_aOnG_ne rankOneSeed rfl

/-! ### The spaces of the Langlands dual seed

`A∨` and `X∨` are the spaces of the class of the dual seed.  For `frozenB2` that class differs
from the class of the seed: its seeds have the multiplier `D / d_0 = 2` at the index that is not
frozen, and the seeds of the class of `frozenB2` have the multiplier `1`. -/

/-- The coordinate systems of the `A`-space and of the `X`-space of the Langlands dual of
`frozenB2` are seeds with the multiplier `2` at every index that is not frozen.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem d_eq_two_positiveSpace_langlandsDual_frozenB2 :
    (∀ (α : (aPositiveSpace frozenB2.langlandsDual.toLatticeSeed).G) (a : Fin 2),
      a ∉ α.obj.as.as.frozen → α.obj.as.as.d a = 2) ∧
    ∀ (α : (xPositiveSpace frozenB2.langlandsDual.toLatticeSeed).G) (a : Fin 2),
      a ∉ α.obj.as.as.frozen → α.obj.as.as.d a = 2 :=
  ⟨fun α a ha => of_mem_component _ (multiplier_iff_of_clusterStep 2)
      (forall_d_frozenB2 2 _ d_langlandsDual_frozenB2_zero) α a ha,
    fun α a ha => of_mem_component _ (multiplier_iff_of_clusterStep 2)
      (forall_d_frozenB2 2 _ d_langlandsDual_frozenB2_zero) α a ha⟩

/-- The coordinate systems of the `A`-space and of the `X`-space of `frozenB2` itself are seeds
with the multiplier `1` at every index that is not frozen.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
theorem d_eq_one_positiveSpace_frozenB2 :
    (∀ (α : (aPositiveSpace B).G) (a : Fin 2),
      a ∉ α.obj.as.as.frozen → α.obj.as.as.d a = 1) ∧
    ∀ (α : (xPositiveSpace B).G) (a : Fin 2),
      a ∉ α.obj.as.as.frozen → α.obj.as.as.d a = 1 :=
  ⟨fun α a ha => of_mem_component _ (multiplier_iff_of_clusterStep 1)
      (forall_d_frozenB2 1 _ d_frozenB2_zero) α a ha,
    fun α a ha => of_mem_component _ (multiplier_iff_of_clusterStep 1)
      (forall_d_frozenB2 1 _ d_frozenB2_zero) α a ha⟩

end ClusterEnsemble.SpacesAndSchemesSanity
