import Canon.Skein.Cluster.FockGoncharov.Ensemble.SeedEnsemble
import Canon.Skein.Cluster.FockGoncharov.TropicalCone
import Canon.Lemmas.Cluster.EnsembleNotSquare

noncomputable section

namespace ClusterEnsemble.SeedEnsembleSanity

open CategoryTheory AlgebraicGeometry LatticeSeed

/-!
### The cluster ensemble of a seed

Tests of `ensemble`: its two spaces are `A_{|s|}` and `X_{|s|}` over one coordinate
groupoid, its projection `p` is the identity on that groupoid, and in the chart of a seed `t` of
the class `p_t^* X_a = ∏_b A_b^{ε_ab}`.  Values are computed for the seed of rank one (where
`ε = 0`, so `p` pulls every character back to `1`), for `A₂` at the seed and at its mutation, and
for the seed `frozenB2` of type `B₂`, whose exchange matrix is not skew-symmetric.  For the
same seed with both indices frozen the projection is, at every seed of the class, not the
square of a monomial map.
-/

/-! ### Seeds used in the tests -/

open Module

/-- The lattice seed of `(I, I₀, ε, d)` has exchange function `ε`. -/
theorem toLatticeSeed_ε {I : Type} [Fintype I] [DecidableEq I] (t : Seed I) (i j : I) :
    t.toLatticeSeed.toSeed.ε i j = t.ε i j := by
  have hj : (t.d j : ℚ) ≠ 0 := by exact_mod_cast (t.d_pos j).ne'
  change t.toLatticeSeed.form (Pi.basisFun ℤ I i) (Pi.basisFun ℤ I j) * t.d j = _
  simp only [Seed.toLatticeSeed, Pi.basisFun_apply, LinearMap.mk₂_apply, Pi.single_apply,
    Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [div_mul_cancel₀ _ hj]

/-- The base seed `i` as an object of `G_{|i|}`. -/
def base {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) : ClusterModularGroupoid.Component s :=
  ⟨⟨⟨s⟩⟩, rfl⟩

/-- rank one: `I = I₀ = {0}`, `ε = 0`, `d = 1`. -/
def frozenOne : Seed (Fin 1) where
  frozen := Set.univ
  ε := 0
  ε_int _ _ h := absurd ⟨trivial, trivial⟩ h
  d _ := 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew _ _ := by rw [Matrix.zero_apply, Matrix.zero_apply, zero_div, neg_zero]

/-- rank one: in the regime of `p` (`ε = 0`). -/
theorem frozenOne_integralAll : frozenOne.toLatticeSeed.IntegralAll := fun i j => by
  refine ⟨0, ?_⟩
  rw [toLatticeSeed_ε, Int.cast_zero]
  rfl

/-- `X = A^n`: the lattice maps `n δ_t : Λ → Λ°_t`, `e_0 ↦ n f_0`, at every seed. -/
def powMap (n : ℤ) (t : LatticeSeed (Fin 1) (Fin 1 → ℤ)) : (Fin 1 → ℤ) →+ t.quasidualLattice :=
  n • basisMap t

/-- `X = A^n` is natural under seed isomorphisms. -/
theorem powMap_iso (n : ℤ) {s t : LatticeSeed (Fin 1) (Fin 1 → ℤ)} (e : s.Iso t)
    (v : Fin 1 → ℤ) :
    t.quasidualBasis.equiv s.quasidualBasis e.σ.symm (powMap n t v) =
      powMap n s (t.basis.equiv s.basis e.σ.symm v) := by
  rw [powMap, powMap, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, map_zsmul, basisMap_iso]

/-- `X = A^n` as a morphism `A_{|i|} → X_{|i|}` at rank one. -/
def frozenOnePow (n : ℤ) :
    (aPositiveSpace frozenOne.toLatticeSeed).Hom (xPositiveSpace frozenOne.toLatticeSeed) :=
  homOfFrozen frozenOne.toLatticeSeed rfl (powMap n) (powMap_iso n)

/-- Every seed `t` of type `(Fin 1, Fin 1 → ℤ)` has `p_t^* = 0` (`ε_00 = 0`). -/
theorem pLattice_rankOne (t : LatticeSeed (Fin 1) (Fin 1 → ℤ)) (v : Fin 1 → ℤ) :
    pLattice t v = 0 := by
  have h : pLattice t = 0 := t.basis.ext fun i => by
    rw [pLattice_basis, Fin.sum_univ_one, Subsingleton.elim i 0, toSeed_ε_self, Int.floor_zero,
      zero_smul, LinearMap.zero_apply]
  rw [h, LinearMap.zero_apply]

/-- `X = A^n`, `n ≠ 0`, does not have the chart formula. -/
theorem frozenOnePow_not_isEnsembleMap (n : ℤ) (hn : n ≠ 0) :
    ¬ IsEnsembleMap (frozenOnePow n) := by
  intro h
  have h0 := PositiveTorus.character_injective (base frozenOne.toLatticeSeed).obj.as.as.aPositive
    ((homOfFrozen_app _ _ _ _ (base _) (frozenOne.toLatticeSeed.basis 0)).symm.trans
      (h.2 (base _) (frozenOne.toLatticeSeed.basis 0)))
  change n • basisMap frozenOne.toLatticeSeed (frozenOne.toLatticeSeed.basis 0) =
    pLattice frozenOne.toLatticeSeed (frozenOne.toLatticeSeed.basis 0) at h0
  rw [pLattice_rankOne, basisMap, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
    Basis.equiv_apply, Equiv.refl_apply] at h0
  have h1 := congrArg (fun w => frozenOne.toLatticeSeed.quasidualBasis.repr w 0) h0
  simp only [map_zsmul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  exact hn h1

/-- The seed `A₂`: `I = {0, 1}`, `I₀ = ∅`, `ε_01 = 1 = −ε_10`, `d = 1`. -/
def seedA2 : Seed (Fin 2) where
  frozen := ∅
  ε := !![0, 1; -1, 0]
  ε_int i j _ := ⟨!![0, 1; -1, 0] i j, by fin_cases i <;> fin_cases j <;> norm_num⟩
  d _ := 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

theorem seedA2_hk : (0 : Fin 2) ∉ seedA2.toLatticeSeed.frozen := Set.notMem_empty 0

/-- `A₂`: in the regime, from `I₀ = ∅`. -/
theorem seedA2_integralAll : seedA2.toLatticeSeed.IntegralAll :=
  integralAll_of_frozen_eq_empty _ rfl

/-- `A₂`: `p^* e_0 = f_1`, i.e. `p^* X_0 = A_1`. -/
theorem seedA2_pLattice :
    pLattice seedA2.toLatticeSeed (seedA2.toLatticeSeed.basis 0) =
      seedA2.toLatticeSeed.quasidualBasis 1 := by
  have h00 : seedA2.toLatticeSeed.toSeed.ε 0 0 = 0 := toSeed_ε_self _ 0
  have h01 : seedA2.toLatticeSeed.toSeed.ε 0 1 = 1 := by
    rw [toLatticeSeed_ε]
    rfl
  rw [pLattice_basis, Fin.sum_univ_two, h00, h01, Int.floor_zero, Int.floor_one, zero_smul,
    zero_add, one_smul]

/-- `μ_0(A₂)`. -/
abbrev seedA2' : LatticeSeed (Fin 2) (Fin 2 → ℤ) := seedA2.toLatticeSeed.mutate 0 seedA2_hk

/-- `μ_0(A₂)` as an object of `G_{|A₂|}`. -/
def baseA2' : ClusterModularGroupoid.Component seedA2.toLatticeSeed :=
  ⟨⟨⟨seedA2'⟩⟩, Quotient.sound (Zigzag.of_inv ((CategoryTheory.Quotient.functor _).map
    ((Quiver.FreeGroupoid.of _).map (ClusterStep.mutate 0 seedA2_hk :
      seedA2.toLatticeSeed.ClusterStep seedA2'))))⟩

/-- `μ_0(A₂)`: `p^* e'_0 = −f'_1` (formula (12): `ε'_00 = 0`, `ε'_01 = −1`). -/
theorem seedA2'_pLattice :
    pLattice seedA2' (seedA2'.basis 0) = -seedA2'.quasidualBasis 1 := by
  have h00 : seedA2'.toSeed.ε 0 0 = 0 := toSeed_ε_self _ 0
  have h01 : seedA2'.toSeed.ε 0 1 = -1 := by
    rw [mutate_ε_formula12, if_pos (Or.inl rfl), toLatticeSeed_ε]
    rfl
  rw [pLattice_basis, Fin.sum_univ_two, h00, h01, Int.floor_zero, zero_smul, zero_add]
  rw [show ⌊(-1 : ℚ)⌋ = -1 by norm_num, neg_one_smul]

section General

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- The two spaces of the cluster ensemble of `s` are `A_{|s|}` and `X_{|s|}`, and its projection
is the identity on their common coordinate groupoid. -/
theorem ensemble_spaces (s : LatticeSeed I Λ) (h : IntegralAll s) :
    (ensemble s h).1 = aPositiveSpace s ∧ (ensemble s h).2.1 = xPositiveSpace s ∧
      (ensemble s h).2.2.μ = 𝟭 _ :=
  ⟨rfl, rfl, rfl⟩

/-- The chart formula: at every seed `t` of the class of `s`, the projection pulls the character
`X^v` of the `X`-torus of `t` back to the character `A^(p_t v)` of its `A`-torus. -/
theorem ensemble_pullback_character (s : LatticeSeed I Λ) (h : IntegralAll s)
    (t : ClusterModularGroupoid.Component s) (v : Λ) :
    PositiveMap.pullback ((ensemble s h).2.2.m.app t) ((seedAt t).xPositive.character v) =
      (seedAt t).aPositive.character (pLattice (seedAt t) v) :=
  (isEnsembleMap_ensembleMap s h).2 t v

/-- The chart formula on the coordinates: at every seed `t` of the class of `s`, with exchange
numbers `ε`, the projection pulls `X_a` back to `∏_b A_b^(ε_ab)`, the character of
`∑_b ε_ab f_b`. -/
theorem ensemble_pullback_character_basis (s : LatticeSeed I Λ) (h : IntegralAll s)
    (t : ClusterModularGroupoid.Component s) (a : I) :
    ∃ n : I → ℤ, (∀ b, (n b : ℚ) = (seedAt t).toSeed.ε a b) ∧
      PositiveMap.pullback ((ensemble s h).2.2.m.app t)
          ((seedAt t).xPositive.character ((seedAt t).basis a)) =
        (seedAt t).aPositive.character (∑ b, n b • (seedAt t).quasidualBasis b) := by
  obtain ⟨n, hn, hp⟩ := exists_pLattice_basis_eq (seedAt t) (integralAll_seedAt h t) a
  exact ⟨n, hn, ((isEnsembleMap_ensembleMap s h).2 t _).trans
    (congrArg (seedAt t).aPositive.character hp)⟩

/-- The projection of the cluster ensemble is a monomial morphism of positive spaces. -/
theorem ensemble_isStrict (s : LatticeSeed I Λ) (h : IntegralAll s) :
    (ensemble s h).2.2.IsStrict :=
  (isEnsembleMap_ensembleMap s h).isStrict

/-- The chart formula determines the projection: a morphism `A_{|s|} → X_{|s|}` with that formula
has the charts of the projection of the cluster ensemble. -/
theorem ensemble_unique (s : LatticeSeed I Λ) (h : IntegralAll s)
    (F : (aPositiveSpace s).Hom (xPositiveSpace s)) (hF : IsEnsembleMap F)
    (t : (aPositiveSpace s).G) :
    (F.m.app t).pullback = ((ensemble s h).2.2.m.app t).pullback :=
  by
  obtain rfl := (isEnsembleMap_iff_eq_ensembleMap h).1 hF
  rfl

end General

/-! ### The seed of rank one -/

/-- Rank one: some coordinate change of the first space of the cluster ensemble `E` pulls a
character back to a function that is not a character (the mutation pulls `A'` back to `2 / A`):
the first space is glued from the `A`-tori. -/
theorem exists_pullback_ensemble_fst_ne
    (E : Σ (A : PositiveSpace.{0}) (X : PositiveSpace.{0}), A.Hom X)
    (hE : E = ensemble rankOneSeed.toLatticeSeed integralAll_rankOneSeed) :
    ∃ (α β : E.1.G) (f : α ⟶ β) (v : (E.1.ψ.obj β).Λ), ∀ w : (E.1.ψ.obj α).Λ,
      PositiveBirationalIso.pullback (E.1.ψ.map f)
          (algebraMap (AddMonoidAlgebra ℚ (E.1.ψ.obj β).Λ)
            (torusScheme ℚ (E.1.ψ.obj β).Λ).functionField
            (AddMonoidAlgebra.single v (1 : ℚ))) ≠
        algebraMap (AddMonoidAlgebra ℚ (E.1.ψ.obj α).Λ)
          (torusScheme ℚ (E.1.ψ.obj α).Λ).functionField
          (AddMonoidAlgebra.single w (1 : ℚ)) := by
  subst hE
  exact exists_pullback_aOnG_ne rankOneSeed rfl

/-- Rank one: every coordinate change of the second space of the cluster ensemble `E` pulls
every character back to a character: the second space is glued from the `X`-tori. -/
theorem exists_pullback_ensemble_snd_eq
    (E : Σ (A : PositiveSpace.{0}) (X : PositiveSpace.{0}), A.Hom X)
    (hE : E = ensemble rankOneSeed.toLatticeSeed integralAll_rankOneSeed)
    (α β : E.2.1.G) (f : α ⟶ β) (v : (E.2.1.ψ.obj β).Λ) :
    ∃ w : (E.2.1.ψ.obj α).Λ,
      PositiveBirationalIso.pullback (E.2.1.ψ.map f)
          (algebraMap (AddMonoidAlgebra ℚ (E.2.1.ψ.obj β).Λ)
            (torusScheme ℚ (E.2.1.ψ.obj β).Λ).functionField
            (AddMonoidAlgebra.single v (1 : ℚ))) =
        algebraMap (AddMonoidAlgebra ℚ (E.2.1.ψ.obj α).Λ)
          (torusScheme ℚ (E.2.1.ψ.obj α).Λ).functionField
          (AddMonoidAlgebra.single w (1 : ℚ)) := by
  subst hE
  exact exists_pullback_xOnG_eq form_rankOneSeed α β f v

/-- Rank one (`ε = 0`): in every chart the projection of the cluster ensemble pulls every
character `X^v` back to the constant `1 = A^0`.  So it is not an isomorphism of the tori. -/
theorem ensemble_rankOneSeed_pullback_character
    (t : (ensemble rankOneSeed.toLatticeSeed integralAll_rankOneSeed).1.G)
    (v : ((ensemble rankOneSeed.toLatticeSeed integralAll_rankOneSeed).2.1.ψ.obj
      ((ensemble rankOneSeed.toLatticeSeed integralAll_rankOneSeed).2.2.μ.obj t)).Λ) :
    PositiveMap.pullback
        ((ensemble rankOneSeed.toLatticeSeed integralAll_rankOneSeed).2.2.m.app t)
        (((ensemble rankOneSeed.toLatticeSeed integralAll_rankOneSeed).2.1.ψ.obj
          ((ensemble rankOneSeed.toLatticeSeed integralAll_rankOneSeed).2.2.μ.obj
            t)).character v) =
      ((ensemble rankOneSeed.toLatticeSeed integralAll_rankOneSeed).1.ψ.obj t).character
        0 :=
  ensembleMap_pullback_character_of_form_eq_zero integralAll_rankOneSeed form_rankOneSeed t v

/-! ### The seed `A₂` -/

/-- `A₂`, at the seed: the projection pulls `X_0` back to `A_1` (`ε_01 = 1`). -/
theorem ensemble_seedA2_base :
    PositiveMap.pullback
        ((ensemble seedA2.toLatticeSeed
          seedA2_integralAll).2.2.m.app
            (ClusterModularGroupoid.Component.base _))
        (seedA2.toLatticeSeed.xPositive.character
          (seedA2.toLatticeSeed.basis 0)) =
      seedA2.toLatticeSeed.aPositive.character
        (seedA2.toLatticeSeed.quasidualBasis 1) :=
  ((isEnsembleMap_ensembleMap seedA2.toLatticeSeed seedA2_integralAll).2
    (ClusterModularGroupoid.Component.base _) _).trans
    (congrArg _ seedA2_pLattice)

/-- `A₂`, at the mutated seed `μ_0(A₂)`: the projection pulls `X'_0` back to `A'_1⁻¹`
(`ε'_01 = -1`). -/
theorem ensemble_seedA2_mutate :
    PositiveMap.pullback
        ((ensemble seedA2.toLatticeSeed
          seedA2_integralAll).2.2.m.app baseA2')
        (seedA2'.xPositive.character
          (seedA2'.basis 0)) =
      seedA2'.aPositive.character
        (-seedA2'.quasidualBasis 1) :=
  ((isEnsembleMap_ensembleMap seedA2.toLatticeSeed seedA2_integralAll).2 baseA2' _).trans
    (congrArg _ seedA2'_pLattice)

/-! ### The seed `frozenB2` -/

/-- `frozenB2` (`ε = !![0, 2; -1, 0]`, the index `1` frozen): the projection pulls `X_0` back to
`A_1²`, the exponent being `ε_01 = 2` and not `ε_10 = -1`. -/
theorem ensemble_frozenB2_zero :
    PositiveMap.pullback
        ((ensemble frozenB2.toLatticeSeed integralAll_frozenB2).2.2.m.app
          (ClusterModularGroupoid.Component.base _))
        (frozenB2.toLatticeSeed.xPositive.character (frozenB2.toLatticeSeed.basis 0)) =
      frozenB2.toLatticeSeed.aPositive.character
        ((2 : ℤ) • frozenB2.toLatticeSeed.quasidualBasis 1) :=
  ((isEnsembleMap_ensembleMap frozenB2.toLatticeSeed integralAll_frozenB2).2
    (ClusterModularGroupoid.Component.base _) _).trans
    (congrArg _ pLattice_frozenB2_zero)

/-- `frozenB2`: the projection pulls the frozen coordinate `X_1` back to `A_0⁻¹`
(`ε_10 = -1`). -/
theorem ensemble_frozenB2_one :
    PositiveMap.pullback
        ((ensemble frozenB2.toLatticeSeed integralAll_frozenB2).2.2.m.app
          (ClusterModularGroupoid.Component.base _))
        (frozenB2.toLatticeSeed.xPositive.character (frozenB2.toLatticeSeed.basis 1)) =
      frozenB2.toLatticeSeed.aPositive.character (-frozenB2.toLatticeSeed.quasidualBasis 0) :=
  ((isEnsembleMap_ensembleMap frozenB2.toLatticeSeed integralAll_frozenB2).2
    (ClusterModularGroupoid.Component.base _) _).trans
    (congrArg _ pLattice_frozenB2_one)

/-! ### The seed `allFrozenB2` -/

/-- `allFrozenB2` (`ε = !![0, 2; -1, 0]`, both indices frozen): at every seed `t` of the class
the projection `p` of its cluster ensemble `E` is not the square of a monomial map.  It pulls some
character `X^v` back to a character `A^u` whose weight `u` is not the double `w + w` of a weight,
an exchange number of the seed being `-1`.  So the exponents are the `ε_ab`, not `2 ε_ab` and
not `0`. -/
theorem ensemble_allFrozenB2_not_square
    (E : Σ (A : PositiveSpace.{0}) (X : PositiveSpace.{0}), A.Hom X)
    (hE : E = ensemble allFrozenB2.toLatticeSeed integralAll_allFrozenB2) (t : E.1.G) :
    ∃ v : (E.2.1.ψ.obj (E.2.2.μ.obj t)).Λ, ∀ w : (E.1.ψ.obj t).Λ,
      PositiveMap.pullback (E.2.2.m.app t) ((E.2.1.ψ.obj (E.2.2.μ.obj t)).character v) ≠
        (E.1.ψ.obj t).character (w + w) := by
  subst hE
  exact ensembleMap_allFrozenB2_not_square t

/-- `allFrozenB2` (`ε = !![0, 2; -1, 0]`, no mutable index), at the seed: the projection pulls
`X_0` back to `A_1²`, the exponents of `X_0` being the row `(ε_00, ε_01) = (0, 2)`. -/
theorem ensemble_allFrozenB2_zero :
    PositiveMap.pullback
        ((ensemble allFrozenB2.toLatticeSeed integralAll_allFrozenB2).2.2.m.app
          (ClusterModularGroupoid.Component.base _))
        (allFrozenB2.toLatticeSeed.xPositive.character (allFrozenB2.toLatticeSeed.basis 0)) =
      allFrozenB2.toLatticeSeed.aPositive.character
        ((2 : ℤ) • allFrozenB2.toLatticeSeed.quasidualBasis 1) := by
  refine ((isEnsembleMap_ensembleMap allFrozenB2.toLatticeSeed integralAll_allFrozenB2).2
    (ClusterModularGroupoid.Component.base _) _).trans
    (congrArg _ ?_)
  change pLattice allFrozenB2.toLatticeSeed (allFrozenB2.toLatticeSeed.basis 0) = _
  rw [pLattice_basis, Fin.sum_univ_two, toSeed_toLatticeSeed_ε, toSeed_toLatticeSeed_ε]
  change ⌊(0 : ℚ)⌋ • _ + ⌊(2 : ℚ)⌋ • _ = _
  rw [Int.floor_zero, zero_smul, zero_add, show ⌊(2 : ℚ)⌋ = 2 from Int.floor_ofNat 2]

/-! ### The map of points -/

section Points

variable {P : Type} [ClusterAlgebra.CoefficientSemifield P]

/-- The values of a point at the characters: a group homomorphism from the lattice. -/
def characterValues {H : PositiveTorus} (l : H.Point P) : H.Λ →+ Additive P :=
  .mk' (fun v => .ofMul (l.toFun (H.character v))) fun v w =>
    congrArg Additive.ofMul (l.map_mul' _ _ _ (by
      change algebraMap _ _ _ = algebraMap _ _ _ * algebraMap _ _ _
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]))

/-- The value of a point at a character is a monomial in its coordinates. -/
theorem toFun_character_sum {J : Type} [Fintype J] (H : PositiveTorus) (l : H.Point P) (n : J → ℤ)
    (v : J → H.Λ) :
    l.toFun (H.character (∑ b, n b • v b)) = ∏ b, l.toFun (H.character (v b)) ^ n b := by
  refine (congrArg Additive.toMul (map_sum (characterValues l) _ Finset.univ)).trans ?_
  simp only [map_zsmul]
  rfl

/-- The map of points `A_{|s|}(P) → X_{|s|}(P)` of the cluster ensemble of a seed `s`, over any
semifield `P`: in the coordinates of every seed of the class, `X_a = ∏_b A_b^(ε_ab)`. -/
theorem mapPoints_ensemble {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (h : IntegralAll s) (t : ClusterModularGroupoid.Component s)
    (l : (seedAt t).aPositive.Point P) (a : I) :
    ∃ n : I → ℤ, (∀ b, (n b : ℚ) = (seedAt t).toSeed.ε a b) ∧
      PositiveTorus.Point.toFun ((ensemble s h).2.2.mapPoints t P l)
          ((seedAt t).xPositive.character ((seedAt t).basis a)) =
        ∏ b, l.toFun ((seedAt t).aPositive.character ((seedAt t).quasidualBasis b)) ^ n b := by
  obtain ⟨n, hn, hp⟩ := exists_pLattice_basis_eq (seedAt t) (integralAll_seedAt h t) a
  refine ⟨n, hn, (congrArg l.toFun (((isEnsembleMap_ensembleMap s h).2 t _).trans
    (congrArg (seedAt t).aPositive.character hp))).trans (toFun_character_sum _ l n _)⟩

/-- `frozenB2` (`ε = !![0, 2; -1, 0]`): a point with coordinates `A_0`, `A_1` goes to the point with
`X_0 = A_1²` and `X_1 = A_0⁻¹`. -/
theorem mapPoints_ensemble_frozenB2 (l : frozenB2.toLatticeSeed.aPositive.Point P)
    (m : frozenB2.toLatticeSeed.xPositive.Point P)
    (hm : (ensemble frozenB2.toLatticeSeed integralAll_frozenB2).2.2.mapPoints
      (ClusterModularGroupoid.Component.base _) P l = m) :
    m.toFun (frozenB2.toLatticeSeed.xPositive.character (frozenB2.toLatticeSeed.basis 0)) =
        l.toFun (frozenB2.toLatticeSeed.aPositive.character
          (frozenB2.toLatticeSeed.quasidualBasis 1)) ^ 2 ∧
      m.toFun (frozenB2.toLatticeSeed.xPositive.character (frozenB2.toLatticeSeed.basis 1)) =
        (l.toFun (frozenB2.toLatticeSeed.aPositive.character
          (frozenB2.toLatticeSeed.quasidualBasis 0)))⁻¹ := by
  subst hm
  have key : ∀ v, PositiveTorus.Point.toFun ((ensemble frozenB2.toLatticeSeed
      integralAll_frozenB2).2.2.mapPoints (ClusterModularGroupoid.Component.base _) P l)
        (frozenB2.toLatticeSeed.xPositive.character v) =
      (characterValues l (pLattice frozenB2.toLatticeSeed v)).toMul :=
    fun v => congrArg l.toFun ((isEnsembleMap_ensembleMap _ integralAll_frozenB2).2
      (ClusterModularGroupoid.Component.base _) v)
  refine ⟨(key _).trans ?_, (key _).trans ?_⟩
  · rw [pLattice_frozenB2_zero]
    exact (congrArg Additive.toMul (map_zsmul (characterValues l) 2 _)).trans (zpow_ofNat _ 2)
  · rw [pLattice_frozenB2_one]
    exact congrArg Additive.toMul (map_neg (characterValues l) _)

end Points

/-! ### A morphism that is not the projection -/

/-- Rank one with the index frozen: the monomial morphism `X = A^n`, `n ≠ 0`, over the identity
of the groupoid is not the projection of the cluster ensemble, which is `X = A^0`. -/
theorem ensemble_ne_frozenOnePow (n : ℤ) (hn : n ≠ 0) :
    (ensemble frozenOne.toLatticeSeed
      frozenOne_integralAll).2.2 ≠
        frozenOnePow n := fun h =>
  frozenOnePow_not_isEnsembleMap n hn
    (h ▸ isEnsembleMap_ensembleMap _ _)

end ClusterEnsemble.SeedEnsembleSanity

end
