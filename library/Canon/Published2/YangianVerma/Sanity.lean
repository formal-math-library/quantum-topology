import Canon.Lemmas.Links2.Yangian.VermaQuotient
import Canon.Published2.YangianVerma

/-!
# Tests of the Verma modules of the Yangian
-/

namespace Published2.YangianVerma.Test

open QuantumGroup QuantumGroup.Yangian Published2.Links.Yangian YangianEvalSlTwo

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {c : I → ℕ → ℂ}

/-! ### The Verma module -/

/-- The Verma module is the universal module with a vector that all `x⁺_{i,r}` kill and that is an
eigenvector of the `ξ_{i,r}` with the eigenvalues `c_{i,r}`. -/
theorem existsUnique_map {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] {v : V} (hx : ∀ i r, x C ħ true i r • v = 0)
    (hxi : ∀ i r, xi C ħ i r • v = c i r • v) :
    ∃! f : Verma C ħ c →ₗ[Yangian C ħ] V, f (generator C ħ c) = v := by
  obtain ⟨f, hf⟩ := exists_map rfl hx hxi
  refine ⟨f, hf, fun g hg => Submodule.linearMap_qext _ (LinearMap.ext_ring ?_)⟩
  exact Eq.trans hg hf.symm

/-- The raising generators kill the vector `generator`. -/
theorem x_smul_generator (i : I) (r : ℕ) : x C ħ true i r • generator C ħ c = 0 :=
  x_smul_mk_one rfl i r

/-- The eigenvalues of the `ξ_{i,r}` on it are `c_{i,r}`. -/
theorem xi_smul_generator (i : I) (r : ℕ) :
    xi C ħ i r • generator C ħ c = c i r • generator C ħ c :=
  xi_smul_mk_one rfl i r

/-- It is a highest weight vector of the Verma module, if that is not zero. -/
theorem isHighestWeightVector_generator [Nontrivial (Verma C ħ c)] :
    IsHighestWeightVector C ħ c (generator C ħ c) := by
  refine isHighestWeightVector_mk_one rfl fun h => ?_
  obtain ⟨m, hm⟩ := exists_ne (0 : Verma C ħ c)
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hy : (Submodule.Quotient.mk y : Verma C ħ c) = y • generator C ħ c :=
    congrArg Submodule.Quotient.mk (mul_one y).symm
  exact hm (hy.trans ((congrArg (y • ·) h).trans (smul_zero y)))

/-! ### The irreducible quotient -/

section Radical

variable [Fintype I]

/-- In finite type the radical is the largest proper submodule of the Verma module. -/
theorem le_radical_iff (hC : C.IsFiniteType) [Nontrivial (Verma C ħ c)]
    (N : Submodule (Yangian C ħ) (Verma C ħ c)) : N ≤ radical C ħ c ↔ N ≠ ⊤ := by
  refine ⟨fun h hN => ?_, fun h => le_sSup h⟩
  exact notMem_sSup_ne_top hC isHighestWeightVector_generator (h (hN ▸ Submodule.mem_top))

/-- In finite type `L(c)` is irreducible. -/
theorem isSimpleModule_irreducible (hC : C.IsFiniteType) [Nontrivial (Verma C ħ c)] :
    IsSimpleModule (Yangian C ħ) (Irreducible C ħ c) := by
  refine isSimpleModule_iff_isCoatom.2 ⟨(le_radical_iff hC _).1 le_rfl, fun N hN => ?_⟩
  by_contra h
  exact hN.not_ge ((le_radical_iff hC N).2 h)

/-- The vector `highest` is a highest weight vector of `L(c)` with the eigenvalues `c`. -/
theorem isHighestWeightVector_highest (hC : C.IsFiniteType) [Nontrivial (Verma C ħ c)] :
    IsHighestWeightVector C ħ c (highest C ħ c) := by
  have := isSimpleModule_irreducible (ħ := ħ) (c := c) hC
  have h := isHighestWeightVector_generator (C := C) (ħ := ħ) (c := c)
  have h0 : highest C ħ c ≠ 0 := fun h0 =>
    notMem_sSup_ne_top hC h ((Submodule.Quotient.mk_eq_zero _).1 h0)
  refine ⟨h0, fun i r => ?_, fun i r => ?_, IsSimpleModule.span_singleton_eq_top _ h0⟩
  · exact (congrArg (Submodule.Quotient.mk (p := radical C ħ c)) (h.2.1 i r)).trans
      (Submodule.Quotient.mk_zero _)
  · exact congrArg (Submodule.Quotient.mk (p := radical C ħ c)) (h.2.2.1 i r)

/-- In finite type every irreducible highest weight module of highest weight `c` is `L(c)`. -/
theorem exists_equiv (hC : C.IsFiniteType) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [IsSimpleModule (Yangian C ħ) V]
    {v : V} (hv : IsHighestWeightVector C ħ c v) :
    ∃ e : Irreducible C ħ c ≃ₗ[Yangian C ħ] V, e (highest C ħ c) = v :=
  Links.Yangian.exists_equiv rfl hC hv rfl

end Radical

/-! ### The operators -/

/-- The raising operators kill the highest weight vector. -/
theorem raising_highest (i : I) (r : ℕ) : raising C ħ c i r (highest C ħ c) = 0 :=
  (congrArg (Submodule.Quotient.mk (p := radical C ħ c)) (x_smul_generator i r)).trans
    (Submodule.Quotient.mk_zero _)

/-- The Cartan operators multiply the highest weight vector by `c`. -/
theorem cartan_highest (i : I) (r : ℕ) :
    cartan C ħ c i r (highest C ħ c) = c i r • highest C ħ c :=
  congrArg (Submodule.Quotient.mk (p := radical C ħ c)) (xi_smul_generator i r)

/-- The commutator of a raising and a lowering operator of one node is a Cartan operator. -/
theorem raising_lowering (i : I) (r s : ℕ) :
    raising C ħ c i r * lowering C ħ c i s - lowering C ħ c i s * raising C ħ c i r =
      cartan C ħ c i (r + s) := by
  have h := congrArg (Algebra.lsmul ℂ ℂ (Irreducible C ħ c))
    (RingQuot.mkAlgHom_rel ℂ (Rel.xPlus_xMinus (C := C) (ħ := ħ) i r s))
  simp only [Ring.lie_def, map_sub, map_mul] at h
  exact h

/-! ### Examples -/

/-- The Cartan datum of `𝔰𝔩₂` is of finite type. -/
private theorem isFiniteType_slTwo : CartanDatum.slTwo.IsFiniteType :=
  CartanDatum.isFiniteType_typeA 1

/-- For `𝔰𝔩₂` and the eigenvalues `a ^ r`, `L(c)` is the two-dimensional evaluation module. -/
theorem finrank_slTwo (a : ℂ) :
    Module.finrank ℂ (Irreducible CartanDatum.slTwo ħ fun _ r => a ^ r) = 2 := by
  obtain ⟨e, -⟩ := exists_equiv isFiniteType_slTwo (isHighestWeightVector_topVector (ħ := ħ))
  exact (e.restrictScalars ℂ).finrank_eq.trans (Module.finrank_fin_fun ℂ)

/-- The Verma module with these eigenvalues is not irreducible: the class of `x⁻_0 x⁻_0` lies in the
radical and is not zero. -/
theorem radical_slTwo_ne_bot (a : ℂ) :
    radical CartanDatum.slTwo ħ (fun _ r => a ^ r) ≠ ⊥ := by
  set y := x CartanDatum.slTwo ħ false 0 0 * x CartanDatum.slTwo ħ false 0 0
  set v := generator CartanDatum.slTwo ħ fun _ r => a ^ r
  have hv : y • v ≠ 0 := fun h => lower_mul_lower_notMem (ħ := ħ) (a := a) rfl
    ((Submodule.Quotient.mk_eq_zero _).1
      ((congrArg Submodule.Quotient.mk (mul_one y).symm).trans h))
  obtain ⟨e, he⟩ := exists_equiv isFiniteType_slTwo
    (isHighestWeightVector_topVector (ħ := ħ) (a := a))
  have hy : y • highest CartanDatum.slTwo ħ (fun _ r => a ^ r) = 0 := e.injective (by
    rw [map_smul, he, map_zero, lower_mul_lower_smul])
  exact (Submodule.ne_bot_iff _).2 ⟨y • v, (Submodule.Quotient.mk_eq_zero _).1 hy, hv⟩

/-- For the eigenvalues `0` the module `L(c)` is the trivial one, of dimension one. -/
theorem finrank_zero [Fintype I] (hC : C.IsFiniteType) :
    Module.finrank ℂ (Irreducible C ħ 0) = 1 := by
  set φ := FreeAlgebra.lift ℂ fun _ : Gen I => (0 : ℂ)
  have hφ : ∀ g, φ (free g) = 0 := fun g => FreeAlgebra.lift_ι_apply _ g
  have hrel : ∀ ⦃p q⦄, Rel C ħ p q → φ p = φ q := by
    intro p q h
    cases h with
    | serre e i j hij rs s =>
      have hfold : ∀ l : List (FreeAlgebra ℂ (Gen I)),
          φ (l.foldr (fun a b => ⁅a, b⁆) (free (.x e j s))) = 0 := fun l => by
        induction l with
        | nil => exact hφ _
        | cons a l ih => rw [List.foldr_cons, Ring.lie_def, map_sub, map_mul, map_mul, ih]; ring
      rw [map_sum, map_zero]
      exact Finset.sum_eq_zero fun π _ => hfold _
    | _ => simp [Ring.lie_def, hφ]
  set ε := RingQuot.liftAlgHom ℂ ⟨φ, hrel⟩
  have hε : ∀ g, ε (RingQuot.mkAlgHom ℂ (Rel C ħ) (free g)) = 0 := fun g =>
    (RingQuot.liftAlgHom_mkAlgHom_apply ℂ φ hrel _).trans (hφ g)
  let : Module (Yangian C ħ) ℂ := Module.compHom ℂ ε.toRingHom
  have hs : ∀ (y : Yangian C ħ) (v : ℂ), y • v = ε y * v := fun _ _ => rfl
  have : IsScalarTower ℂ (Yangian C ħ) ℂ :=
    ⟨fun t y v => by rw [hs, hs, map_smul, smul_mul_assoc]⟩
  have htop : ∀ (N : Submodule (Yangian C ħ) ℂ) (v : ℂ), v ∈ N → v ≠ 0 → N = ⊤ :=
    fun N v hv hv0 => Submodule.eq_top_iff'.2 fun w => by
      have h := N.smul_of_tower_mem (w / v) hv
      rwa [smul_eq_mul, div_mul_cancel₀ _ hv0] at h
  have hsimple : IsSimpleModule (Yangian C ħ) ℂ :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h => one_ne_zero (α := ℂ) ((Submodule.mem_bot _).1
        (h ▸ Submodule.mem_top : (1 : ℂ) ∈ (⊥ : Submodule (Yangian C ħ) ℂ)))⟩
      eq_bot_or_eq_top := fun N => or_iff_not_imp_left.2 fun h => by
        obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
        exact htop N v hv hv0 }
  have hv : IsHighestWeightVector C ħ 0 (1 : ℂ) :=
    ⟨one_ne_zero, fun i r => by rw [hs]; exact mul_eq_zero_of_left (hε _) _,
      fun i r => by rw [hs]; exact (mul_eq_zero_of_left (hε _) _).trans (zero_smul ℂ (1 : ℂ)).symm,
      htop _ _ (Submodule.mem_span_singleton_self _) one_ne_zero⟩
  obtain ⟨e, -⟩ := exists_equiv hC hv
  exact (e.restrictScalars ℂ).finrank_eq.trans (Module.finrank_self ℂ)

/-! ### The series of a highest weight -/

/-- The coefficients of the series are the eigenvalues of those of `ξ_i(u)` on the highest weight
vector. -/
theorem coeff_weightSeries (i : I) (r : ℕ) :
    (PowerSeries.coeff 0 (weightSeries ħ (c i)) = 1) ∧
      (ħ • cartan C ħ c i r) (highest C ħ c) =
        PowerSeries.coeff (r + 1) (weightSeries ħ (c i)) • highest C ħ c := by
  refine ⟨by simp [weightSeries], ?_⟩
  rw [LinearMap.smul_apply, cartan_highest, smul_smul, weightSeries, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero r), zero_add]

/-- The equation of a Drinfeld polynomial `P` is one between this series and `P`. -/
theorem isDrinfeldPolynomial_iff (d : ℂ) (c : ℕ → ℂ) (P : Polynomial ℂ) :
    IsDrinfeldPolynomial ħ d c P ↔ P.Monic ∧ weightSeries ħ c * (P.reverse : PowerSeries ℂ) =
      ((P.comp (Polynomial.X + Polynomial.C (d * ħ))).reverse : PowerSeries ℂ) := by
  have h : PowerSeries.mk (fun n => if n = 0 then 1 else ħ * c (n - 1)) = weightSeries ħ c := by
    ext (_ | n) <;> simp [weightSeries, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
  rw [IsDrinfeldPolynomial, h]

/-- For the eigenvalues `a ^ r` the series is the expansion of `(u - a + ħ) / (u - a)`. -/
theorem weightSeries_pow_mul (a : ℂ) :
    weightSeries ħ (fun r => a ^ r) * (1 - PowerSeries.C a * PowerSeries.X) =
      1 + PowerSeries.C (ħ - a) * PowerSeries.X := by
  have h : PowerSeries.mk (fun r => a ^ r) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
    ext (_ | n)
    · simp
    · rw [mul_sub, mul_one, mul_left_comm, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← pow_succ',
        sub_self, PowerSeries.coeff_one, if_neg n.succ_ne_zero]
  rw [weightSeries, map_sub]
  linear_combination (PowerSeries.C ħ * PowerSeries.X) * h

end Published2.YangianVerma.Test
