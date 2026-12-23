/-
Tests for the quantum dimension of a Weyl module.
-/
import Canon.Export.Invariant.ColouredBraidInvariant.Sanity
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Export.Invariant.ColouredQuantumTrace
import Canon.Lemmas.Export.Invariant.QuantumDimensionTrace
import Canon.Lemmas.Export.QuantumGroup.WeylFinite
import Canon.Lemmas.Links3.Tilting.RankOneRootTrace
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval
import Canon.Lemmas.Tilting.Character.QuantumDimension
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.PivotalElement
import Canon.Lemmas.Tilting.RankOneTrace
import Canon.Published3.QuantumInvariant.WeylQuantumDimension
import Canon.RootSystem.QuantumDimension

/-!
# Tests for the quantum dimension of a Weyl module

For `sl₂` the quantum dimension of the Weyl module of highest weight `n` is the quantum integer
`[n + 1]` at the value of the parameter.  For every datum of finite type Weyl's formula holds; at
the parameter `1` the quantum dimension is the dimension, and at the variable of `ℚ(v)` it is the
rational function `QuantumGroup.CartanDatum.quantumDimension`.  It is the quantum dimension
`Hopf.quantumDim` at the pivotal element `K_{2ρ}`, and the invariant of the unknot whose colour is
the Weyl module.
-/

namespace Published3.WeylQuantumDimSanity

open QuantumGroup Tilting

section RankOne

variable {k : Type} [CommRing k]

/-- The quantum dimension of the module of `sl₂` of highest weight `n` is `[n + 1]`. -/
theorem weylQuantumDim_typeA_one (ζ : kˣ) (n : ℕ) :
    weylQuantumDim (CartanDatum.typeA 1) ζ ![(n : ℤ)] = qInt ζ ((n : ℤ) + 1) := by
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [weylQuantumDim, CartanDatum.twoRho_typeA_one]
  exact (trace_K_root_weylModule (CartanDatum.typeA 1) k ζ ![(n : ℤ)] n rfl 0).trans
    (by rw [hd, pow_one])

end RankOne

section FiniteType

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type} [Field k]

/-- **Weyl's formula.** The quantum dimension times the product of the `[(ρ, α)]` over the
positive roots `α` is the product of the `[(x + ρ, α)]`. -/
theorem weylQuantumDim_mul_qWeylProduct (hC : C.IsFiniteType) (ζ : kˣ) {x : I → ℤ}
    (hx : C.IsDominant x) :
    weylQuantumDim C ζ x * C.qWeylProduct ζ C.rho = C.qWeylProduct ζ (x + C.rho) :=
  trace_K_twoRho_weylModule_mul_qWeylProduct_of_character_eq C ζ hC hx
    (character_weylModule C ζ hC hx)

/-- The quantum dimension is the value of the Weyl character at `e^μ ↦ ζ ^ (2ρ, μ)`. -/
theorem weylQuantumDim_eq_sum (hC : C.IsFiniteType) (ζ : kˣ) {x : I → ℤ} (hx : C.IsDominant x) :
    weylQuantumDim C ζ x = ∑ μ ∈ (C.weylCharacter x).coeff.support,
      ((C.weylCharacter x).coeff μ : k) * ((ζ ^ C.weight μ C.twoRho : kˣ) : k) := by
  rw [weylQuantumDim,
    trace_K_weylModule_of_character_eq C ζ hC hx (character_weylModule C ζ hC hx)]
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h
  rw [Function.mem_support, h, Int.cast_zero, zero_mul] at hμ
  exact hμ rfl

/-- At the variable of `ℚ(v)` the quantum dimension is the rational function given by Weyl's
product. -/
theorem weylQuantumDim_X (hC : C.IsSimple) {x : I → ℤ} (hx : C.IsDominant x) :
    weylQuantumDim C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) x =
      C.quantumDimension x := by
  set v := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
  have hne : C.qWeylProduct v C.rho ≠ 0 := by
    rw [C.qWeylProduct_ne_zero_iff _ hC.1]
    intro β hβ hdvd
    have h0 : orderOf (v ^ 2) = 0 := orderOf_eq_zero fun h => by
      obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      exact QuantumInvariant.not_isOfFinOrder_ratFuncX (F := ℚ)
        (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * n, by omega, by rw [pow_mul, hn1]⟩)
    rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
    exact (C.form_pos hβ.2 (C.ne_zero_of_mem_roots hβ.1) fun _ => zero_lt_one).ne' hdvd
  refine mul_right_cancel₀ hne ?_
  rw [weylQuantumDim_mul_qWeylProduct hC.1 v hx, CartanDatum.quantumDimension,
    if_pos ⟨hC, hx⟩, finprod_mem_eq_finite_toFinset_prod _ hC.1.finite_positiveRoots,
    C.qWeylProduct_eq_prod _ hC.1, C.qWeylProduct_eq_prod _ hC.1,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β hβ => ?_
  rw [C.qWeylProduct_eq_prod _ hC.1, Finset.prod_ne_zero_iff] at hne
  have h := hne β hβ
  simp only [v, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h ⊢
  rw [div_mul_cancel₀ _ h]

/-- The value at `v = ζ` of the rational function is the quantum dimension at `ζ`. -/
theorem eval_quantumDimension [Algebra ℚ k] (hC : C.IsSimple) (ζ : kˣ) {x : I → ℤ}
    (hx : C.IsDominant x) :
    RatFunc.eval (algebraMap ℚ k) (ζ : k) (C.quantumDimension x) = weylQuantumDim C ζ x := by
  have hne : ∀ {y : RatFunc ℚ}, y ∈ QuantumInvariant.laurentRing ℚ →
      Polynomial.eval₂ (algebraMap ℚ k) (ζ : k) (RatFunc.denom y) ≠ 0 := fun hy h => by
    obtain ⟨m, q, hq⟩ := QuantumInvariant.exists_denom_dvd_X_pow hy
    have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ k) (ζ : k)) hq
    rw [Polynomial.eval₂_mul, h, zero_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at h1
    exact pow_ne_zero m ζ.ne_zero h1
  let ev : QuantumInvariant.laurentRing ℚ →+* k :=
    { toFun := fun y => RatFunc.eval (algebraMap ℚ k) (ζ : k) (y : RatFunc ℚ)
      map_one' := RatFunc.eval_one _ _
      map_zero' := RatFunc.eval_zero _ _
      map_mul' := fun y z => RatFunc.eval_mul _ _ (hne y.2) (hne z.2)
      map_add' := fun y z => RatFunc.eval_add _ _ (hne y.2) (hne z.2) }
  let u : (QuantumInvariant.laurentRing ℚ)ˣ :=
    ⟨⟨RatFunc.X ^ (1 : ℤ), QuantumInvariant.zpow_mem_laurentRing 1⟩,
      ⟨RatFunc.X ^ (-1 : ℤ), QuantumInvariant.zpow_mem_laurentRing (-1)⟩,
      Subtype.ext (by simp [RatFunc.X_ne_zero]), Subtype.ext (by simp [RatFunc.X_ne_zero])⟩
  have hu : Units.map (ev : QuantumInvariant.laurentRing ℚ →* k) u = ζ := Units.ext (by
    change RatFunc.eval (algebraMap ℚ k) (ζ : k) (RatFunc.X ^ (1 : ℤ)) = ζ
    rw [zpow_one, RatFunc.eval_X])
  have hX : Units.map ((QuantumInvariant.laurentRing ℚ).subtype : _ →* RatFunc ℚ) u =
      Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero := Units.ext (zpow_one _)
  have key : ∀ {R : Type} [Field R] (f : QuantumInvariant.laurentRing ℚ →+* R),
      weylQuantumDim C (Units.map (f : QuantumInvariant.laurentRing ℚ →* R) u) x =
        f (∑ μ ∈ (C.weylCharacter x).coeff.support, ((C.weylCharacter x).coeff μ : _) *
          ((u ^ C.weight μ C.twoRho : (QuantumInvariant.laurentRing ℚ)ˣ) : _)) := by
    intro R _ f
    rw [weylQuantumDim_eq_sum hC.1 _ hx, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_mul, map_intCast, ← map_zpow]
    rfl
  have h := key ev
  rw [hu] at h
  rw [← weylQuantumDim_X hC hx, ← hX, key, h]
  rfl

omit [DecidableEq I] in
/-- At the parameter `1` the quantum dimension is the dimension. -/
theorem weylQuantumDim_one (hC : C.IsFiniteType) {x : I → ℤ} (hx : C.IsDominant x) :
    weylQuantumDim C (1 : kˣ) x = Module.finrank k (WeylModule C k 1 x) := by
  have := finite_weylModule C hC (1 : kˣ) hx
  have h : WeylModule.action C k 1 x (RestrictedUq.K (RootDatum.rootLattice C) k 1 C.twoRho) =
      LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    refine (WeylModule.isTypeOne C k 1 x).induction
      (p := fun v => WeylModule.action C k 1 x
        (RestrictedUq.K (RootDatum.rootLattice C) k 1 C.twoRho) v = LinearMap.id v)
      (by simp only [map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb])
      (fun y u hu => ?_) v
    rw [RestrictedUq.K_apply_of_mem_weightSpace hu, one_zpow, Units.val_one, one_smul,
      LinearMap.id_apply]
  rw [weylQuantumDim, h, LinearMap.trace_id]

omit [DecidableEq I] in
/-- The quantum dimension is the one at the pivotal element `K_{2ρ}`. -/
theorem weylQuantumDim_eq_quantumDim [Algebra ℚ k] (hC : C.IsFiniteType) (ζ : kˣ) {x : I → ℤ}
    (hx : C.IsDominant x) :
    Hopf.IsPivotalElem k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) ∧
      have := finite_weylModule C hC ζ hx
      weylQuantumDim C ζ x = Hopf.quantumDim (WeylModule.action C k ζ x)
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) :=
  ⟨RestrictedUq.isPivotalElem_K_twoRho C ζ hC, rfl⟩

end FiniteType

section Unknot

/-- The quantum dimension is the invariant of the unknot, the closure of the braid on one strand,
coloured by the Weyl module. -/
theorem isColouredBraidInvariant_unknot_iff {I : Type} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {k : Type} [CommRing k] (hC : C.IsFiniteType) {ζ s : kˣ}
    (hs : s ^ C.formDenominator = ζ) {x : I → ℤ} (hx : C.IsDominant x) (β : Braid.BraidGroup 1)
    (y : k) :
    Export.IsColouredBraidInvariant C ζ s β (fun _ => x) y ↔ y = weylQuantumDim C ζ x := by
  classical
  have hl : ∀ (c : Set.range fun _ : Fin 1 => x) i, 0 ≤ (c : I → ℤ) i := by
    rintro ⟨_, p, rfl⟩ i
    exact hx i
  have := Fintype.ofFinite (Set.range fun _ : Fin 1 => x)
  have (c : Set.range fun _ : Fin 1 => x) : Module.Free k (WeylModule C k ζ (c : I → ℤ)) :=
    have := Export.ColouredBraid.free_weylModules hC (k := k) ζ
      (g := fun _ : Unit => (c : I → ℤ)) fun _ => hl c
    Module.Free.of_equiv (LinearEquiv.funUnique Unit k (WeylModule C k ζ (c : I → ℤ)))
  have (c : Set.range fun _ : Fin 1 => x) : Module.Finite k (WeylModule C k ζ (c : I → ℤ)) :=
    Export.finite_weylModule hC k ζ (hl c)
  have hu : ∀ w, C.IsLongestWord w → IsUnit (Export.ColouredBraid.crossing C s
      (fun c : Set.range fun _ : Fin 1 => x => WeylModule.action C k ζ (c : I → ℤ)) w) := by
    intro w hw
    obtain ⟨_, h⟩ := Export.exists_isBraidQuantumTrace (k := k)
      (g := fun c : Set.range fun _ : Fin 1 => x => (c : I → ℤ)) hC hl hs β
      (Set.rangeFactorization _) fun p => Subtype.ext rfl
    exact (h.2.2.2 w hw).1
  have key := Export.ColouredBraidSanity.isBraidQuantumTrace_one_strand_iff hC hu hs β
    (Set.rangeFactorization fun _ : Fin 1 => x) y
  exact ⟨fun ⟨_, _, h⟩ => key.1 h, fun h => ⟨hC, hl, key.2 h⟩⟩

end Unknot

end Published3.WeylQuantumDimSanity
