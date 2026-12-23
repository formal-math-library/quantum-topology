import Canon.Tilting.QuantumGroupIntegerWeight
import Canon.Tilting.QuantumGroupCategory.Sanity
import Canon.Lemmas.Tilting.RankOneWeights
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.LevelParameter
import Canon.Lemmas.Tilting.RankOneAndersen
import Canon.Lemmas.Tilting.LowRank.IntegerWeight
import Canon.Lemmas.Tilting.LowRank.Rank
import Canon.Lemmas.Tilting.LowRank.IntegerWeightRank
import Canon.Lemmas.Tilting.LowRank.IntegerWeightDual
import Canon.Tilting.QuantumGroupRibbon.Sanity

/-!
# Tests for the objects with integer weights of the category of a quantum group

* Generation: a tilting module all of whose weights lie in the root lattice gives an object with
  integer weights; the unit object has integer weights, and so have the tensor product of two
  objects with integer weights and every object isomorphic to one with integer weights; the
  objects with integer weights form the smallest class of objects with these closure
  properties.
* When the simple roots generate all integer vectors, every object has integer weights.
* Quantum `sl₂`: the root lattice consists of the even integers; the class of the Weyl module of
  an even highest weight `n` has integer weights; when `ζ ^ m = -1` for some `m`, as for
  `ζ = exp (π i / m)`, and `ζ + ζ⁻¹ ≠ 0`, the class of the natural module, of highest weight
  `1`, has not.
* In finite type the generators are the tilting modules with weights in the root lattice, and
  the tensor products of such modules are again of this kind.
* Quantum `sl₂` at the level `k`, with the parameter `q = exp (π i / (k + 2))`: the class of the
  Weyl module of highest weight `n ≤ k` has integer weights exactly when `n` is even; the
  subcategory of the objects with integer weights has `⌊k / 2⌋ + 1` simple objects up to
  isomorphism, half as many as the whole category when `k` is odd, and four at the level `7`.
* Quantum `sl₃`: the root lattice consists of the weights `a ϖ₁ + b ϖ₂` with `a ≡ b` modulo
  `3`; at the level `4` the subcategory of the objects with integer weights has five simple
  objects up to isomorphism, and one of them is not isomorphic to its dual, while at every level
  all the simple objects with integer weights of quantum `sl₂` are isomorphic to their duals.
* The property for which the source introduces the subcategory: for the Cartan datum of a simple
  Lie algebra with all symmetrizers `1`, at a level `k` with `d (k + h^∨)` prime to the
  determinant `D` of the Cartan matrix, as for `sl_{r+1}` at a level prime to `r + 1`, and with
  the braiding of the R-matrix, a simple object with integer weights whose double braiding with
  every object with integer weights is the identity is isomorphic to the unit object; for
  quantum `sl₂` at an odd level such a braiding is shown to exist.
* Type `G₂`, where the root lattice is the weight lattice: every object has integer weights.
-/

namespace Tilting

namespace QuantumGroupIntegerWeightSanity

open QuantumGroup CategoryTheory MonoidalCategory

universe v u

section Representation

variable {I : Type v} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- A tilting module all of whose weights lie in the root lattice is a tensor product of tilting
modules with integer weights. -/
theorem representation_of_isTilting
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hT : isTilting C ζ T)
    (hw : ∀ y : I → ℤ, RestrictedUq.weightSpace T.ρ y ≠ ⊥ →
      y ∈ AddSubgroup.closure (Set.range C.simpleRoot)) :
    quantumGroupCategory.integerWeight.representation C ζ T :=
  fun _ _ h => h T hT hw

/-- The tensor products of tilting modules with integer weights form the smallest class of
representations that contains the tilting modules with weights in the root lattice and the
trivial representation and is closed under tensor products. -/
theorem representation_le
    (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)))
    [P.IsMonoidal]
    (h : ∀ T, isTilting C ζ T →
      (∀ y : I → ℤ, RestrictedUq.weightSpace T.ρ y ≠ ⊥ →
        y ∈ AddSubgroup.closure (Set.range C.simpleRoot)) → P T) :
    quantumGroupCategory.integerWeight.representation C ζ ≤ P :=
  fun _ hM => hM P inferInstance h

/-- A tensor product of tilting modules with integer weights is a tensor product of tilting
modules. -/
theorem representation_le_tilting :
    quantumGroupCategory.integerWeight.representation C ζ ≤ quantumGroupCategory.tilting C ζ :=
  representation_le C ζ _ fun _ hT _ _ _ hle => hle _ hT

/-- When the simple roots generate all integer vectors, the tensor products of tilting modules
with integer weights are all the tensor products of tilting modules. -/
theorem representation_eq_tilting (h : AddSubgroup.closure (Set.range C.simpleRoot) = ⊤) :
    quantumGroupCategory.integerWeight.representation C ζ = quantumGroupCategory.tilting C ζ :=
  le_antisymm (representation_le_tilting C ζ) fun _ hM =>
    hM _ inferInstance fun _ hT => representation_of_isTilting C ζ hT fun y _ => by
      rw [h]
      exact AddSubgroup.mem_top y

end Representation

section Objects

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- The class of a tilting module all of whose weights lie in the root lattice is an object
with integer weights of the category of the quantum group. -/
theorem integerWeight_obj_of_isTilting
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hT : isTilting C ζ T)
    (hw : ∀ y : I → ℤ, RestrictedUq.weightSpace T.ρ y ≠ ⊥ →
      y ∈ AddSubgroup.closure (Set.range C.simpleRoot)) :
    ∃ h : quantumGroupCategory.tilting C ζ T,
      quantumGroupCategory.integerWeight C ζ ((quantumGroupCategory.functor C ζ).obj ⟨T, h⟩) :=
  ⟨fun _ _ hle => hle _ hT, _, representation_of_isTilting C ζ hT hw, ⟨Iso.refl _⟩⟩

/-- The unit object of the category of the quantum group has integer weights. -/
theorem integerWeight_unit :
    quantumGroupCategory.integerWeight C ζ (𝟙_ (quantumGroupCategory C ζ)) :=
  (quantumGroupCategory.integerWeight C ζ).prop_unit

/-- The tensor product of two objects with integer weights has integer weights. -/
theorem integerWeight_tensor {X Y : quantumGroupCategory C ζ}
    (hX : quantumGroupCategory.integerWeight C ζ X)
    (hY : quantumGroupCategory.integerWeight C ζ Y) :
    quantumGroupCategory.integerWeight C ζ (X ⊗ Y) :=
  (quantumGroupCategory.integerWeight C ζ).prop_tensor hX hY

/-- An object isomorphic to an object with integer weights has integer weights. -/
theorem integerWeight_of_iso {X Y : quantumGroupCategory C ζ} (e : X ≅ Y)
    (hX : quantumGroupCategory.integerWeight C ζ X) :
    quantumGroupCategory.integerWeight C ζ Y :=
  (quantumGroupCategory.integerWeight C ζ).prop_of_iso e hX

/-- The objects with integer weights form the smallest class of objects of the category of the
quantum group that contains the classes of the tilting modules with weights in the root lattice
and the unit object and is closed under tensor products and under isomorphisms. -/
theorem integerWeight_le (Q : ObjectProperty (quantumGroupCategory C ζ)) [Q.IsMonoidal]
    [Q.IsClosedUnderIsomorphisms]
    (hQ : ∀ (T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
      (h : quantumGroupCategory.tilting C ζ T), isTilting C ζ T →
      (∀ y : I → ℤ, RestrictedUq.weightSpace T.ρ y ≠ ⊥ →
        y ∈ AddSubgroup.closure (Set.range C.simpleRoot)) →
      Q ((quantumGroupCategory.functor C ζ).obj ⟨T, h⟩)) :
    quantumGroupCategory.integerWeight C ζ ≤ Q := by
  rintro Y ⟨Z, hZ, ⟨e⟩⟩
  let P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :=
    fun M => ∃ h : quantumGroupCategory.tilting C ζ M,
      Q ((quantumGroupCategory.functor C ζ).obj ⟨M, h⟩)
  have hP : P.IsMonoidal :=
    { prop_unit := ⟨(quantumGroupCategory.tilting C ζ).prop_unit, Q.prop_unit⟩
      prop_tensor := fun X₁ X₂ ⟨h₁, q₁⟩ ⟨h₂, q₂⟩ =>
        ⟨(quantumGroupCategory.tilting C ζ).prop_tensor h₁ h₂, Q.prop_tensor q₁ q₂⟩ }
  obtain ⟨_, q⟩ := representation_le C ζ P
    (fun T hT hw => ⟨fun _ _ hle => hle _ hT, hQ T _ hT hw⟩) _ hZ
  exact Q.prop_of_iso e.symm q

/-- When the simple roots generate all integer vectors, every object of the category of the
quantum group has integer weights. -/
theorem integerWeight_of_closure_eq_top
    (h : AddSubgroup.closure (Set.range C.simpleRoot) = ⊤) (X : quantumGroupCategory C ζ) :
    quantumGroupCategory.integerWeight C ζ X := by
  refine ⟨X, ?_, ⟨Iso.refl _⟩⟩
  rw [representation_eq_tilting C ζ h]
  exact X.as.property

end Objects

section RankOne

variable {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The root lattice of type `A₁` consists of the even integers. -/
theorem mem_closure_simpleRoot_typeA_one_iff (y : Fin 1 → ℤ) :
    y ∈ AddSubgroup.closure (Set.range (CartanDatum.typeA 1).simpleRoot) ↔ Even (y 0) := by
  have hr : Set.range (CartanDatum.typeA 1).simpleRoot = {fun _ => (2 : ℤ)} := by
    ext z
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      funext j
      fin_cases i
      fin_cases j
      rfl
    · rintro rfl
      refine ⟨0, ?_⟩
      funext j
      fin_cases j
      rfl
  rw [hr, AddSubgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp [mul_two]⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    funext j
    fin_cases j
    simp [hn, mul_two]

/-- For quantum `sl₂` the class of the Weyl module of an even highest weight `n` is an object
with integer weights, when the quantum factorial `[n]!` at `ζ` is not zero: its weights
`n, n - 2, …, -n` are even. -/
theorem integerWeight_obj_rankOneWeyl_even (n : ℕ) (hn : Even n) (h : qFactorial ζ n ≠ 0) :
    ∃ h' : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
        (rankOneWeyl (CartanDatum.typeA 1) ζ n),
      quantumGroupCategory.integerWeight (CartanDatum.typeA 1) ζ
        ((quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
          ⟨rankOneWeyl (CartanDatum.typeA 1) ζ n, h'⟩) := by
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  refine integerWeight_obj_of_isTilting (CartanDatum.typeA 1) ζ
    ⟨isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) k ζ _ n rfl,
      isTilting_weylModule_of_qFactorial_ne_zero (CartanDatum.typeA 1) k ζ _ n rfl
        (by rwa [hd, pow_one])⟩ fun y hy => ?_
  obtain ⟨j, hj⟩ := exists_eq_of_weightSpace_weylModule_ne_bot (CartanDatum.typeA 1) k ζ
    (fun _ => (n : ℤ)) n rfl hy
  rw [mem_closure_simpleRoot_typeA_one_iff]
  have hj' : y 0 = (n : ℤ) - 2 * ((j : ℕ) : ℤ) := hj
  rw [hj']
  exact ((Int.even_coe_nat n).2 hn).sub (even_two_mul _)

/-- For quantum `sl₂` at a parameter `ζ` with `ζ ^ m = -1`, as `ζ = exp (π i / m)`, and with
`[2] = ζ + ζ⁻¹ ≠ 0`, the class of the natural module, the Weyl module of highest weight `1`, has
not integer weights: the element `K_{mα}` acts as the identity on every tensor product of
tilting modules with even weights and as `-1` on the natural module, so that every homomorphism
from the natural module to such a tensor product is zero, while the class of the natural module
is not a zero object. -/
theorem not_integerWeight_obj_rankOneWeyl_one (m : ℕ) (hζ : (ζ : k) ^ m = -1)
    (h2 : (ζ : k) + ((ζ⁻¹ : kˣ) : k) ≠ 0)
    (h : quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ
      (rankOneWeyl (CartanDatum.typeA 1) ζ 1)) :
    ¬ quantumGroupCategory.integerWeight (CartanDatum.typeA 1) ζ
      ((quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj
        ⟨rankOneWeyl (CartanDatum.typeA 1) ζ 1, h⟩) := by
  rintro ⟨Z, hZ, ⟨e⟩⟩
  have : CharZero k := algebraRat.charZero k
  have hK : ∀ n : ℕ, RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
      (n • (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) =
      RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
        ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) ^ n := by
    intro n
    induction n with
    | zero => rw [zero_smul, RestrictedUq.K_zero, pow_zero]
    | succ n ih => rw [succ_nsmul, ← RestrictedUq.K_mul_K, ih, pow_succ]
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hu : (ζ ^ m : kˣ) = -1 := Units.ext (by simpa using hζ)
  let P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice
      (CartanDatum.typeA 1)) k ζ)) := fun M =>
    M.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
      (m • (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) = 1
  have hP : P.IsMonoidal :=
    { prop_unit := by
        apply LinearMap.ext
        intro r
        change Hopf.trivialRep k _ _ r = r
        rw [Hopf.trivialRep_apply, RestrictedUq.counit_K, one_mul]
      prop_tensor := fun X Y hX hY => by
        change Hopf.tensorRep X.ρ Y.ρ _ = 1
        rw [Hopf.tensorRep_of_isGroupLikeElem _ _ (RestrictedUq.isGroupLikeElem_K _ k ζ _)]
        have hX' : X.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
          (m • (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) = 1 := hX
        have hY' : Y.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
          (m • (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) = 1 := hY
        rw [hX', hY']
        exact TensorProduct.map_id }
  have hgen : ∀ T, isTilting (CartanDatum.typeA 1) ζ T →
      (∀ y : Fin 1 → ℤ, RestrictedUq.weightSpace T.ρ y ≠ ⊥ →
        y ∈ AddSubgroup.closure (Set.range (CartanDatum.typeA 1).simpleRoot)) → P T := by
    intro T hT hw
    have htop : ⨆ y : Fin 1 → ℤ, RestrictedUq.weightSpace T.ρ y = ⊤ := hT.1
    apply LinearMap.ext
    intro v
    have hv : v ∈ ⨆ y : Fin 1 → ℤ, RestrictedUq.weightSpace T.ρ y := htop ▸ Submodule.mem_top
    refine Submodule.iSup_induction (fun y => RestrictedUq.weightSpace T.ρ y)
      (motive := fun v => T.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
        (m • (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) v = v) hv ?_ ?_ ?_
    · intro y u hu'
      by_cases hbot : RestrictedUq.weightSpace T.ρ y = ⊥
      · rw [hbot, Submodule.mem_bot] at hu'
        rw [hu', map_zero]
      · obtain ⟨c, hc⟩ := (mem_closure_simpleRoot_typeA_one_iff y).1 (hw y hbot)
        have h1 := (hu' 0).1
        have h2 : ∀ n : ℕ, (T.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
            ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) ^ n) u =
            ((((ζ ^ (CartanDatum.typeA 1).d 0) ^ y 0 : kˣ) : k)) ^ n • u := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, Module.End.mul_apply, h1, map_smul, ih, smul_smul, pow_succ']
        have h3 : ((((ζ ^ 1) ^ (c + c) : kˣ) : k)) ^ m = 1 := by
          rw [pow_one, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
            zpow_natCast, hu, ← two_mul, (even_two_mul c).neg_one_zpow, Units.val_one]
        rw [hK, map_pow, h2, hd, hc, h3, one_smul]
    · rw [map_zero]
    · intro a b ha hb
      rw [map_add, ha, hb]
  have hZg : Z.as.obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
      (m • (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) = 1 := hZ P hP hgen
  have hx : (fun _ => ((1 : ℕ) : ℤ) : Fin 1 → ℤ) default = 1 := Nat.cast_one
  have hd' : (CartanDatum.typeA 1).d default = 1 := rfl
  have h3 : ∀ n : ℕ, (WeylModule.action (CartanDatum.typeA 1) k ζ (fun _ => ((1 : ℕ) : ℤ))
      (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
        ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) ^ n)
      (WeylModule.highestWeightVector (CartanDatum.typeA 1) k ζ (fun _ => ((1 : ℕ) : ℤ))) =
      (ζ : k) ^ n • WeylModule.highestWeightVector (CartanDatum.typeA 1) k ζ
        (fun _ => ((1 : ℕ) : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply,
        WeylModule.action_K_root_highestWeightVector _ k ζ _ hx 0, map_smul, ih, smul_smul,
        pow_succ', hd', pow_one]
  have h4 : ∀ n : ℕ, (WeylModule.action (CartanDatum.typeA 1) k ζ (fun _ => ((1 : ℕ) : ℤ))
      (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
        ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) ^ n)
      (WeylModule.lowVector (CartanDatum.typeA 1) k ζ (fun _ => ((1 : ℕ) : ℤ))) =
      (((ζ⁻¹ : kˣ) : k)) ^ n • WeylModule.lowVector (CartanDatum.typeA 1) k ζ
        (fun _ => ((1 : ℕ) : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply,
        WeylModule.action_K_root_lowVector _ k ζ _ hx 0, map_smul, ih, smul_smul,
        pow_succ', hd', pow_one]
  have hinv : (((ζ⁻¹ : kˣ) : k)) ^ m = -1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hu, inv_neg_one, Units.val_neg, Units.val_one]
  have hneg : ∀ w : WeylModule (CartanDatum.typeA 1) k ζ (fun _ => ((1 : ℕ) : ℤ)),
      (WeylModule.action (CartanDatum.typeA 1) k ζ (fun _ => ((1 : ℕ) : ℤ))
        (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
          (m • (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))) w = -w := by
    intro w
    obtain ⟨a, b, hab⟩ : ∃ a b : k, w =
        a • WeylModule.highestWeightVector (CartanDatum.typeA 1) k ζ (fun _ => ((1 : ℕ) : ℤ)) +
          b • WeylModule.lowVector (CartanDatum.typeA 1) k ζ (fun _ => ((1 : ℕ) : ℤ)) :=
      ⟨_, _, WeylModule.eq_smul_add_smul _ k ζ _ hx w⟩
    rw [hab, map_add, map_smul, map_smul, hK, map_pow, h3, h4, hζ, hinv, neg_smul, one_smul,
      neg_smul, one_smul, smul_neg, smul_neg, neg_add]
  obtain ⟨f, hf⟩ := QuantumGroupCategorySanity.functor_map_surjective (CartanDatum.typeA 1) ζ
    ⟨rankOneWeyl (CartanDatum.typeA 1) ζ 1, h⟩ Z.as e.hom
  have hf0 : f = 0 := by
    ext : 1
    apply Hopf.FDRep.hom_ext
    apply LinearMap.ext
    intro w
    have hcomm := LinearMap.congr_fun (f.hom.2 (RestrictedUq.K (RootDatum.rootLattice
      (CartanDatum.typeA 1)) k ζ (m • (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))) w
    have e1 : f.hom.1 (-w) = f.hom.1 w :=
      (congrArg f.hom.1 (hneg w).symm).trans
        (hcomm.trans (LinearMap.congr_fun hZg (f.hom.1 w)))
    have e2 : f.hom.1 (-w) = -(f.hom.1 w) := map_neg _ _
    have h5 : (2 : k) • f.hom.1 w = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← e1]
      rw [e2]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  obtain ⟨h', ht⟩ := QuantumGroupCategorySanity.trace_id_rankOneWeyl_one ζ
  refine QuantumGroupCategorySanity.not_isZero_obj_of_trace_ne_zero (CartanDatum.typeA 1) ζ
    (X := ⟨rankOneWeyl (CartanDatum.typeA 1) ζ 1, h⟩) (by rw [ht]; exact h2)
    ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
  have : (quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).Additive :=
    TensorIdeal.quotientFunctor_additive _
  rw [← e.hom_inv_id, ← hf, hf0, Functor.map_zero]
  exact Limits.zero_comp

end RankOne

section FiniteType

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- For a Cartan datum of finite type the tensor products of tilting modules with integer weights
are the tilting modules all of whose weights lie in the root lattice. -/
theorem representation_iff_of_isFiniteType (hC : C.IsFiniteType)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    quantumGroupCategory.integerWeight.representation C ζ M ↔
      isTilting C ζ M ∧ ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        y ∈ AddSubgroup.closure (Set.range C.simpleRoot) :=
  quantumGroupCategory.integerWeight.representation_iff C ζ hC M

end FiniteType

section Level

open CartanDatum

/-- At the level `k` the square of the parameter `q` of quantum `sl₂` has the order `k + 2`. -/
theorem orderOf_levelRMatrixRoot_typeA_one_zpow_index_sq (k : ℕ) :
    orderOf (((typeA 1).levelRMatrixRoot k ^ (typeA 1).index) ^ 2) = k + 2 := by
  rw [(isSimple_typeA (n := 1) le_rfl).orderOf_levelRMatrixRoot_zpow_index_sq k,
    typeA_lacingNumber le_rfl, typeA_dualCoxeterNumber, one_mul]

/-- Quantum `sl₂` at the level `k`: for `n ≤ k` the Weyl module of highest weight `n` is an
object of the category of the quantum group, and its class has integer weights exactly when `n`
is even.  At the level `7` the classes with integer weights are those of the highest weights
`0`, `2`, `4` and `6`. -/
theorem integerWeight_obj_rankOneWeyl_level_iff (k n : ℕ) (hn : n ≤ k) :
    ∃ h : quantumGroupCategory.tilting (typeA 1)
        ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)
        (rankOneWeyl (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index) n),
      quantumGroupCategory.integerWeight (typeA 1)
          ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)
          ((quantumGroupCategory.functor (typeA 1)
            ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).obj
            ⟨rankOneWeyl (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index) n, h⟩) ↔
        Even n := by
  have ho := orderOf_levelRMatrixRoot_typeA_one_zpow_index_sq k
  have hd : (typeA 1).d default = 1 := rfl
  have hq : qFactorial (((typeA 1).levelRMatrixRoot k ^ (typeA 1).index) ^ (typeA 1).d default) n
      ≠ 0 := by
    rw [hd, pow_one]
    exact qFactorial_ne_zero_of_lt_orderOf _ (by rw [ho]; omega) (by rw [ho]; omega)
  have hT := isIndecomposableTilting_rankOneWeyl_of_qFactorial_ne_zero
    ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index) n hq
  refine ⟨fun _ _ hle => hle _ hT.1, ?_⟩
  have hx : (fun _ => (n : ℤ) : Fin 1 → ℤ) ∈
      (typeA 1).alcove (orderOf (((typeA 1).levelRMatrixRoot k ^ (typeA 1).index) ^ 2)) := by
    rw [ho, mem_alcove_typeA le_rfl]
    refine ⟨fun _ => Int.natCast_nonneg n, ?_⟩
    simp only [Fin.sum_univ_one]
    push_cast
    omega
  rw [quantumGroupCategory.integerWeight_functor_obj_iff (typeA 1) _ (isSimple_typeA le_rfl)
    (fun h => absurd (by rw [typeA_lacingNumber le_rfl]; exact one_dvd _) h)
    (fun _ => by rw [typeA_lacingNumber le_rfl, typeA_dualCoxeterNumber, ho, Nat.div_one]; omega)
    hx ⟨_, fun _ _ hle => hle _ hT.1⟩ hT, mem_closure_simpleRoot_typeA_one_iff]
  exact Int.even_coe_nat n

/-- The weights of the Weyl alcove of type `A₁` at `ℓ` that lie in the root lattice are the even
numbers `0, 2, …` below `ℓ - 1`; there are `⌊ℓ / 2⌋` of them. -/
theorem setOf_mem_alcove_typeA_one_and_mem_closure (ℓ : ℕ) :
    {x : Fin 1 → ℤ | x ∈ (typeA 1).alcove ℓ ∧
        x ∈ AddSubgroup.closure (Set.range (typeA 1).simpleRoot)} =
      (fun (j : ℕ) (_ : Fin 1) => (2 * j : ℤ)) '' ((Finset.range (ℓ / 2) : Finset ℕ) : Set ℕ) := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_alcove_typeA le_rfl, mem_closure_simpleRoot_typeA_one_iff,
    Fin.forall_fin_one, Fin.sum_univ_one, Set.mem_image, Finset.coe_range, Set.mem_Iio]
  constructor
  · rintro ⟨⟨h0, hlt⟩, c, hc⟩
    refine ⟨c.toNat, ?_, funext fun i => ?_⟩
    · push_cast at hlt
      omega
    · rw [Fin.fin_one_eq_zero i, hc]
      have : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
      rw [this]
      ring
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨by positivity, ?_⟩, j, by ring⟩
    push_cast
    omega

/-- Quantum `sl₂` at the level `k`: the full subcategory on the objects with integer weights has
`⌊k / 2⌋ + 1` simple objects up to isomorphism, one for each even highest weight
`0, 2, …` up to `k`. -/
theorem rank_integerWeight_typeA_one_level (k : ℕ) :
    TensorCat.rank (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).FullSubcategory = k / 2 + 1 := by
  have ho := orderOf_levelRMatrixRoot_typeA_one_zpow_index_sq k
  have hinj : Function.Injective fun (j : ℕ) (_ : Fin 1) => (2 * j : ℤ) := fun a b hab => by
    have := congrFun hab 0
    simp only at this
    omega
  rw [quantumGroupCategory.rank_integerWeight (typeA 1) _ (isSimple_typeA le_rfl)
    (fun h => absurd (by rw [typeA_lacingNumber le_rfl]; exact one_dvd _) h)
    (fun _ => by rw [typeA_lacingNumber le_rfl, typeA_dualCoxeterNumber, ho, Nat.div_one]; omega),
    ho, setOf_mem_alcove_typeA_one_and_mem_closure, Set.ncard_image_of_injective _ hinj,
    Set.ncard_coe_finset, Finset.card_range]
  omega

/-- Quantum `sl₂` at an odd level `k`: the objects with integer weights account for half of the
simple objects of the category of the quantum group, as they must if this category is the
product of their subcategory with a category of rank two. -/
theorem two_mul_rank_integerWeight_typeA_one_level (k : ℕ) (hk : Odd k) :
    2 * TensorCat.rank (quantumGroupCategory.integerWeight (typeA 1)
        ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).FullSubcategory =
      TensorCat.rank
        (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)) := by
  rw [rank_integerWeight_typeA_one_level, quantumGroupCategory.rank_typeA_one_levelRMatrixRoot]
  obtain ⟨m, rfl⟩ := hk
  omega

/-- Quantum `sl₂` at the level `7`: the subcategory of the objects with integer weights has four
simple objects up to isomorphism. -/
theorem rank_integerWeight_typeA_one_level_seven :
    TensorCat.rank (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)).FullSubcategory = 4 :=
  rank_integerWeight_typeA_one_level 7

/-- Quantum `sl₂` at the level `k`: every simple object with integer weights is isomorphic to its
dual, whatever duals the subcategory of the objects with integer weights is given. -/
theorem nonempty_iso_rightDual_typeA_one_level (k : ℕ)
    [RightRigidCategory (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).FullSubcategory]
    (X : (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).FullSubcategory)
    (hX : Simple X) : Nonempty (X ≅ Xᘁ) :=
  quantumGroupCategory.integerWeight.nonempty_iso_rightDual_typeA_one_levelRMatrixRoot k X hX

/-- Type `A₂`: a weight `a ϖ₁ + b ϖ₂` lies in the root lattice exactly when `a ≡ b` modulo
`3`. -/
theorem mem_closure_simpleRoot_typeA_two_iff (x : Fin 2 → ℤ) :
    x ∈ AddSubgroup.closure (Set.range (typeA 2).simpleRoot) ↔ 3 ∣ x 0 - x 1 :=
  mem_closure_range_simpleRoot_typeA_two_iff x

/-- Quantum `sl₃` at the level `4`: the subcategory of the objects with integer weights has five
simple objects up to isomorphism. -/
theorem rank_integerWeight_typeA_two_level_four :
    TensorCat.rank (quantumGroupCategory.integerWeight (typeA 2)
      ((typeA 2).levelRMatrixRoot 4 ^ (typeA 2).index)).FullSubcategory = 5 :=
  quantumGroupCategory.rank_integerWeight_typeA_two_levelRMatrixRoot_four

/-- Quantum `sl₃` at the level `4`: some simple object with integer weights is not isomorphic to
its dual, whatever duals the subcategory of the objects with integer weights is given; so this
subcategory, of rank five, is not the one of quantum `sl₂` at the level `9`. -/
theorem exists_simple_isEmpty_iso_rightDual_typeA_two_level_four
    [RightRigidCategory (quantumGroupCategory.integerWeight (typeA 2)
      ((typeA 2).levelRMatrixRoot 4 ^ (typeA 2).index)).FullSubcategory] :
    ∃ X : (quantumGroupCategory.integerWeight (typeA 2)
        ((typeA 2).levelRMatrixRoot 4 ^ (typeA 2).index)).FullSubcategory,
      Simple X ∧ IsEmpty (X ≅ Xᘁ) :=
  quantumGroupCategory.integerWeight.exists_simple_isEmpty_iso_rightDual_typeA_two_four

/-- The Cartan datum of a simple Lie algebra with all symmetrizers `1`, at a level `k` with
`d (k + h^∨)` prime to the determinant `D` of the Cartan matrix, the category of the quantum
group carrying the braiding of the R-matrix: a simple object with integer weights that
centralizes every object with integer weights is isomorphic to the unit object.  So the
subcategory of the objects with integer weights has no transparent simple object but the unit
object, which is what makes it modular. -/
theorem nonempty_iso_unit_of_centralizer_integerWeight_level {I : Type v} [Fintype I]
    [DecidableEq I] (C : CartanDatum I) (hC : C.IsSimple) (hd : ∀ i, C.d i = 1) (k : ℕ)
    (hco : (C.lacingNumber * (k + C.dualCoxeterNumber)).Coprime C.index.natAbs)
    [BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅
      𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))}
    (hR : quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) θ)
    {X : quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)} (hX : Simple X)
    (hP : quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index) X)
    (hcen : TensorCat.centralizer
      (quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index)) X) :
    Nonempty (X ≅ 𝟙_ (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))) :=
  quantumGroupCategory.nonempty_iso_unit_of_centralizer_integerWeight C hC hd
    (Nat.le_add_left _ _) hco
    (by rw [levelRMatrixRoot_val, Nat.cast_add]) hR hX hP hcen

/-- Quantum `sl₂` at an odd level `k`, with the braiding of the R-matrix: a simple object with
integer weights that centralizes every object with integer weights is isomorphic to the unit
object. -/
theorem nonempty_iso_unit_of_centralizer_integerWeight_typeA_one_level (k : ℕ) (hk : Odd k)
    [BraidedCategory (quantumGroupCategory (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index))]
    {θ : 𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)) ≅
      𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index))}
    (hR : quantumGroupCategory.IsRMatrixRibbon (typeA 1) ((typeA 1).levelRMatrixRoot k) θ)
    {X : quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)}
    (hX : Simple X)
    (hP : quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index) X)
    (hcen : TensorCat.centralizer (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)) X) :
    Nonempty (X ≅ 𝟙_ (quantumGroupCategory (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index))) := by
  refine nonempty_iso_unit_of_centralizer_integerWeight_level (typeA 1) (isSimple_typeA le_rfl)
    (fun _ => rfl) k ?_ hR hX hP hcen
  rw [typeA_lacingNumber le_rfl, typeA_dualCoxeterNumber, typeA1_index, one_mul]
  exact Nat.coprime_two_right.mpr (hk.add_even even_two)

/-- Quantum `sl₂` at an odd level `k`: the category of the quantum group has a braiding and a
twist that are those of the R-matrix, and for them the only simple objects with integer weights
that centralize every object with integer weights are those isomorphic to the unit object. -/
theorem exists_isRMatrixRibbon_forall_centralizer_typeA_one_level (k : ℕ) (hk : Odd k) :
    ∃ (b : BraidedCategory (quantumGroupCategory (typeA 1)
        ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)))
      (θ : 𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)) ≅
        𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index))),
      @quantumGroupCategory.IsRMatrixRibbon (Fin 1) _ _ (typeA 1) ℂ _ _
        ((typeA 1).levelRMatrixRoot k) b θ ∧
      ∀ X : quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index),
        Simple X →
        quantumGroupCategory.integerWeight (typeA 1)
          ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index) X →
        @TensorCat.centralizer _ _ _ b (quantumGroupCategory.integerWeight (typeA 1)
          ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)) X →
        Nonempty (X ≅ 𝟙_ (quantumGroupCategory (typeA 1)
          ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index))) := by
  obtain ⟨b, θ, hR⟩ := QuantumGroupRibbonSanity.exists_isRMatrixRibbon_of_isFiniteType (typeA 1)
    ((typeA 1).levelRMatrixRoot k) (isFiniteType_typeA 1)
  exact ⟨b, θ, hR, fun X hX hP hcen =>
    nonempty_iso_unit_of_centralizer_integerWeight_typeA_one_level k hk hR hX hP hcen⟩

end Level

section TypeG2

open CartanDatum

variable {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- In type `G₂` the simple roots generate all integer vectors: the root lattice is the weight
lattice. -/
theorem closure_range_simpleRoot_typeG2 :
    AddSubgroup.closure (Set.range typeG2.simpleRoot) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have h0 : typeG2.simpleRoot 0 ∈ AddSubgroup.closure (Set.range typeG2.simpleRoot) :=
    AddSubgroup.subset_closure ⟨0, rfl⟩
  have h1 : typeG2.simpleRoot 1 ∈ AddSubgroup.closure (Set.range typeG2.simpleRoot) :=
    AddSubgroup.subset_closure ⟨1, rfl⟩
  have e : y = (2 * y 0 + 3 * y 1) • typeG2.simpleRoot 0 +
      (y 0 + 2 * y 1) • typeG2.simpleRoot 1 := by
    funext i
    fin_cases i
    · change y 0 = (2 * y 0 + 3 * y 1) * 2 + (y 0 + 2 * y 1) * (-3)
      ring
    · change y 1 = (2 * y 0 + 3 * y 1) * (-1) + (y 0 + 2 * y 1) * 2
      ring
  rw [e]
  exact add_mem (AddSubgroup.zsmul_mem _ h0 _) (AddSubgroup.zsmul_mem _ h1 _)

/-- In type `G₂` every object of the category of the quantum group has integer weights. -/
theorem integerWeight_typeG2 (X : quantumGroupCategory typeG2 ζ) :
    quantumGroupCategory.integerWeight typeG2 ζ X :=
  integerWeight_of_closure_eq_top typeG2 ζ closure_range_simpleRoot_typeG2 X

end TypeG2

end QuantumGroupIntegerWeightSanity

end Tilting
