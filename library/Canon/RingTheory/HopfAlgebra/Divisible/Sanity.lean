import Canon.RingTheory.HopfAlgebra.Divisible
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory Limits TensorProduct Coalgebra

namespace HopfAlgebra.DivisibleSanity

variable (κ : Type u) [Field κ]

section Frobenius

variable (p : ℕ) [Fact p.Prime] [CharP κ p] (H : Type u) [CommRing H] [HopfAlgebra κ H]

/-- `F(x^(p)) = x^p`. -/
private theorem frobeniusMap_twist (x : H) :
    frobeniusMap κ p H (FrobeniusTwist.twist κ p H x) = x ^ p := by
  have : CharP H p := charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := κ) H) p
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (PushoutCocone.IsColimit.inr_desc (Algebra.frobeniusTwistIsColimit κ p H)
      (CommRingCat.ofHom (algebraMap κ H)) (CommRingCat.ofHom (frobenius H p))
      (CommRingCat.hom_ext ((algebraMap κ H).frobenius_comm p)))) x

/-- `(λ · 1)^(p) = λ^p · 1` in `H^(p)`. -/
private theorem twist_algebraMap (c : κ) :
    FrobeniusTwist.twist κ p H (algebraMap κ H c) =
      algebraMap κ (FrobeniusTwist κ p H) (c ^ p) :=
  (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Algebra.frobeniusTwist κ p H).condition) c).symm

/-- `ε(x^(p)) = ε(x)^p`. -/
private theorem counit_twist (x : H) :
    Coalgebra.counit (R := κ) (FrobeniusTwist.twist κ p H x) =
      Coalgebra.counit (R := κ) x ^ p :=
  (mul_one _).trans (frobenius_def (R := κ) (p := p) _)

/-- If `x ^ p = (ε x)^p · 1` for every `x ∈ H`, then `F = η ∘ ε` on `H^(p)`. -/
private theorem frobeniusMap_eq_algebraMap_counit
    (h : ∀ x : H, x ^ p = algebraMap κ H (Coalgebra.counit (R := κ) x) ^ p)
    (z : FrobeniusTwist κ p H) :
    frobeniusMap κ p H z = algebraMap κ H (Coalgebra.counit (R := κ) z) := by
  let f : FrobeniusTwist κ p H →+* H := (frobeniusMap κ p H : FrobeniusTwist κ p H →+* H)
  let g : FrobeniusTwist κ p H →+* H :=
    (algebraMap κ H).comp (Bialgebra.counitAlgHom κ (FrobeniusTwist κ p H) : _ →+* κ)
  have key : f = g := congrArg CommRingCat.Hom.hom <|
    PushoutCocone.IsColimit.hom_ext (Algebra.frobeniusTwistIsColimit κ p H)
      (k := CommRingCat.ofHom f) (l := CommRingCat.ofHom g)
      (CommRingCat.hom_ext <| RingHom.ext fun c => by
        change frobeniusMap κ p H (algebraMap κ (FrobeniusTwist κ p H) c) =
          algebraMap κ H (Coalgebra.counit (R := κ) (algebraMap κ (FrobeniusTwist κ p H) c))
        rw [AlgHomClass.commutes, Bialgebra.counit_algebraMap])
      (CommRingCat.hom_ext <| RingHom.ext fun x => by
        change frobeniusMap κ p H (FrobeniusTwist.twist κ p H x) =
          algebraMap κ H (Coalgebra.counit (R := κ) (FrobeniusTwist.twist κ p H x))
        rw [frobeniusMap_twist, counit_twist, map_pow, h])
  exact DFunLike.congr_fun key z

/-- On `κ^(p) = κ ⊗_{φ,κ} κ` the structure map undoes the Frobenius map. -/
private theorem algebraMap_frobeniusMap_self (z : FrobeniusTwist κ p κ) :
    algebraMap κ (FrobeniusTwist κ p κ) (frobeniusMap κ p κ z) = z := by
  let f : FrobeniusTwist κ p κ →+* FrobeniusTwist κ p κ :=
    (algebraMap κ (FrobeniusTwist κ p κ)).comp (frobeniusMap κ p κ : FrobeniusTwist κ p κ →+* κ)
  have key : f = RingHom.id _ := congrArg CommRingCat.Hom.hom <|
    PushoutCocone.IsColimit.hom_ext (Algebra.frobeniusTwistIsColimit κ p κ)
      (k := CommRingCat.ofHom f) (l := CommRingCat.ofHom (RingHom.id _))
      (CommRingCat.hom_ext <| RingHom.ext fun c =>
        congrArg (algebraMap κ (FrobeniusTwist κ p κ)) (AlgHomClass.commutes
          (frobeniusMap κ p κ) c))
      (CommRingCat.hom_ext <| RingHom.ext fun c => by
        change algebraMap κ (FrobeniusTwist κ p κ)
          (frobeniusMap κ p κ (FrobeniusTwist.twist κ p κ c)) = FrobeniusTwist.twist κ p κ c
        rw [frobeniusMap_twist, ← twist_algebraMap, Algebra.algebraMap_self, RingHom.id_apply])
  exact DFunLike.congr_fun key z

/-- `F : κ^(p) → κ` is bijective. -/
private theorem frobeniusMap_self_bijective : Function.Bijective (frobeniusMap κ p κ) :=
  Function.bijective_iff_has_inverse.2 ⟨algebraMap κ (FrobeniusTwist κ p κ),
    algebraMap_frobeniusMap_self κ p,
    fun c => (AlgHomClass.commutes (frobeniusMap κ p κ) c).trans (Algebra.algebraMap_self_apply c)⟩

end Frobenius

section GroupAlgebra

/-- The grouplike `1 ∈ ℤ/p`, as an element of `κ[ℤ/p]`, is not a scalar. -/
private theorem single_one_ne_algebraMap (p : ℕ) [Fact p.Prime] (c : κ) :
    AddMonoidAlgebra.single (1 : ZMod p) (1 : κ) ≠ algebraMap κ (AddMonoidAlgebra κ (ZMod p)) c := by
  intro h
  have h1 := congrArg (fun x : AddMonoidAlgebra κ (ZMod p) => x.coeff 1) h
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply] at h1
  rw [Finsupp.single_eq_of_ne (one_ne_zero (α := ZMod p))] at h1
  exact one_ne_zero h1

end GroupAlgebra

section Torsion

variable {G : Type} [AddCommGroup G]

/-- Characterisation in its easiest instance: on a group algebra `κ[G]`, multiplication by `n`
sends the grouplike element `g` to `n • g` (so `[0] = η ∘ ε`, `[1] = id`). -/
theorem nsmulHom_single (n : ℕ) (g : G) :
    Bialgebra.nsmulHom κ (AddMonoidAlgebra κ G) n (AddMonoidAlgebra.single g 1) =
      AddMonoidAlgebra.single (n • g) 1 := by
  unfold Bialgebra.nsmulHom
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AddMonoidAlgebra.convMul_bialgHom_single_one, ih]
    change AddMonoidAlgebra.single (n • g) 1 * AddMonoidAlgebra.single g 1 = _
    rw [AddMonoidAlgebra.single_mul_single, succ_nsmul, one_mul]

/-- `[n](c · g) = c · (n • g)` on `κ[G]`. -/
private theorem nsmulHom_single' (n : ℕ) (g : G) (c : κ) :
    Bialgebra.nsmulHom κ (AddMonoidAlgebra κ G) n (AddMonoidAlgebra.single g c) =
      AddMonoidAlgebra.single (n • g) c := by
  calc Bialgebra.nsmulHom κ (AddMonoidAlgebra κ G) n (AddMonoidAlgebra.single g c)
      = Bialgebra.nsmulHom κ (AddMonoidAlgebra κ G) n (c • AddMonoidAlgebra.single g 1) := by
        rw [AddMonoidAlgebra.smul_single', mul_one]
    _ = AddMonoidAlgebra.single (n • g) c := by
        rw [map_smul, nsmulHom_single, AddMonoidAlgebra.smul_single', mul_one]

/-- Applying `id ⊗ (coefficient of n • g₀) ∘ [n]` to `Δ x` and reading off the coefficient of
`g₀` returns the coefficient of `g₀` in `x`. -/
private theorem coeff_lTensor_nsmulHom_comul (n : ℕ) (g₀ : G) (x : AddMonoidAlgebra κ G) :
    (TensorProduct.rid κ (AddMonoidAlgebra κ G)
      ((((Finsupp.lapply (n • g₀)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv κ).toLinearMap) ∘ₗ
        (Bialgebra.nsmulHom κ (AddMonoidAlgebra κ G) n : _ →ₗ[κ] _)).lTensor _
          (comul (R := κ) x))).coeff g₀ = x.coeff g₀ := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
  | single m c =>
    rw [AddMonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    simp only [AddMonoidAlgebra.lsingle_apply, LinearMap.coe_comp, Function.comp_apply,
      AddMonoidAlgebra.smul_single', mul_one, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp_all [nsmulHom_single']

/-- Every `g` in the support of an element of the Hopf kernel of `[n]` is `n`-torsion. -/
private theorem nsmul_eq_zero_of_mem_hopfKernel (n : ℕ) {b : AddMonoidAlgebra κ G}
    (hb : b ∈ (Bialgebra.nsmulHom κ (AddMonoidAlgebra κ G) n).hopfKernel) {g₀ : G}
    (hg : g₀ ∈ b.coeff.support) : n • g₀ = 0 := by
  classical
  rw [BialgHom.mem_hopfKernel] at hb
  have h := congrArg (fun t => (TensorProduct.rid κ (AddMonoidAlgebra κ G)
    (((Finsupp.lapply (n • g₀)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv κ).toLinearMap).lTensor _
      t)).coeff g₀) hb
  simp only [← LinearMap.lTensor_comp_apply] at h
  rw [coeff_lTensor_nsmulHom_comul] at h
  by_contra hne
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, Finsupp.lapply_apply, AddMonoidAlgebra.coeffLinearEquiv_apply,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne,
    zero_mul] at h
  exact (Finsupp.mem_support_iff.1 hg) h

/-- If the `n`-torsion of `G` is finite, the Hopf kernel of `[n]` on `κ[G]` is
finite-dimensional: it lies in the span of the torsion elements. -/
private theorem finiteDimensional_hopfKernel (n : ℕ) (hT : {g : G | n • g = 0}.Finite) :
    FiniteDimensional κ (Bialgebra.nsmulHom κ (AddMonoidAlgebra κ G) n).hopfKernel := by
  have := FiniteDimensional.span_of_finite κ (hT.image (AddMonoidAlgebra.of' κ G))
  refine Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span κ (AddMonoidAlgebra.of' κ G '' {g : G | n • g = 0})) fun b hb => ?_
  refine Submodule.span_mono (Set.image_mono fun g hg => ?_)
    (AddMonoidAlgebra.mem_span_support_coeff b)
  exact nsmul_eq_zero_of_mem_hopfKernel κ n hb hg

/-- If `n • ·` is surjective on `G`, then `[n]` is surjective on `κ[G]`. -/
private theorem nsmulHom_surjective (n : ℕ) (hG : Function.Surjective fun g : G => n • g) :
    Function.Surjective (Bialgebra.nsmulHom κ (AddMonoidAlgebra κ G) n) := by
  intro y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | single m c =>
    obtain ⟨g, rfl⟩ := hG m
    refine ⟨c • AddMonoidAlgebra.single g 1, ?_⟩
    rw [map_smul, nsmulHom_single, AddMonoidAlgebra.smul_single', mul_one]

end Torsion

section FDivisible

variable (p : ℕ) [Fact p.Prime] [CharP κ p]

/-- Degenerate case: the trivial Hopf algebra `κ` is F-divisible (`F : κ^(p) → κ` is an
isomorphism and `κ^(p)` is one-dimensional). -/
theorem isFDivisible_self : HopfAlgebra.IsFDivisible κ p κ where
  surjective_frobeniusMap := (frobeniusMap_self_bijective κ p).2
  finiteDimensional_hopfKernel := by
    have : FiniteDimensional κ (FrobeniusTwist κ p κ) := Module.Finite.equiv
      (LinearEquiv.ofBijective (frobeniusMap κ p κ : FrobeniusTwist κ p κ →ₗ[κ] κ)
        (frobeniusMap_self_bijective κ p)).symm
    infer_instance

/-- Non-instance: the group algebra `κ[ℤ/p]` is not F-divisible. Its kernels are finite
(it is finite-dimensional), but `F` lands in `κ · 1`, since `x^p = ε(x)^p` for every `x`. -/
theorem not_isFDivisible_zmod :
    ¬ HopfAlgebra.IsFDivisible κ p (AddMonoidAlgebra κ (ZMod p)) := by
  intro hF
  have : CharP (AddMonoidAlgebra κ (ZMod p)) p :=
    charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := κ) _) p
  have hpow : ∀ x : AddMonoidAlgebra κ (ZMod p),
      x ^ p = algebraMap κ _ (Coalgebra.counit (R := κ) x) ^ p := by
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | add x y hx hy => rw [add_pow_char, hx, hy, map_add, map_add, add_pow_char]
    | single m c =>
      rw [AddMonoidAlgebra.counit_single, CommSemiring.counit_apply,
        AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
        RingHom.id_apply, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
        smul_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨z, hz⟩ := hF.surjective_frobeniusMap (AddMonoidAlgebra.single 1 1)
  rw [frobeniusMap_eq_algebraMap_counit κ p _ hpow] at hz
  exact single_one_ne_algebraMap κ p _ hz.symm

end FDivisible

section PDivisible

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
/-- Degenerate case: the trivial Hopf algebra `κ` is p-divisible (`[p] = id`, kernel `κ`). -/
theorem isPDivisible_self : HopfAlgebra.IsPDivisible κ p κ where
  surjective_nsmulHom x := ⟨x, by
    conv_lhs => rw [← mul_one x, ← smul_eq_mul]
    rw [map_smul, map_one, smul_eq_mul, mul_one]⟩
  finiteDimensional_hopfKernel := inferInstance

/-- Non-instance: the group algebra `κ[ℤ/p]` is not p-divisible. Its kernels are finite, but
`[p] = η ∘ ε` lands in `κ · 1`. -/
theorem not_isPDivisible_zmod : ¬ HopfAlgebra.IsPDivisible κ p (AddMonoidAlgebra κ (ZMod p)) := by
  intro hP
  have hp : ∀ x : AddMonoidAlgebra κ (ZMod p), Bialgebra.nsmulHom κ _ p x =
      algebraMap κ _ (Coalgebra.counit (R := κ) x) := by
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
    | single m c =>
      rw [nsmulHom_single', AddMonoidAlgebra.counit_single, CommSemiring.counit_apply,
        AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
        RingHom.id_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨z, hz⟩ := hP.surjective_nsmulHom (AddMonoidAlgebra.single 1 1)
  rw [hp] at hz
  exact single_one_ne_algebraMap κ p _ hz.symm

/-- `ℚ/ℤ`, a divisible group whose `p`-torsion `ℤ/p` is finite. -/
private abbrev RatModInt : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- The `n`-torsion of `ℚ/ℤ` is finite: it is `{k/n | 0 ≤ k < n}`. -/
private theorem ratModInt_torsion_finite (n : ℕ) (hn : n ≠ 0) :
    {g : RatModInt | n • g = 0}.Finite := by
  refine (Set.finite_range fun k : Fin n => ((k / n : ℚ) : RatModInt)).subset ?_
  rintro g hg
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective g
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hg' : n • (q : RatModInt) = 0 := hg
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hg'
  obtain ⟨m, hm⟩ := hg'
  rw [zsmul_one, nsmul_eq_mul] at hm
  have hq : q = (m : ℚ) / n := by rw [hm, mul_div_cancel_left₀ _ hn']
  have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.2 hn)
  refine ⟨⟨(m % (n : ℤ)).toNat, ?_⟩, ?_⟩
  · have := Int.emod_lt_of_pos m (Int.natCast_pos.2 (Nat.pos_of_ne_zero hn))
    omega
  · show ((((m % (n : ℤ)).toNat : ℕ) : ℚ) / n : ℚ) = (q : RatModInt)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨m / (n : ℤ), ?_⟩
    have hr : (((m % (n : ℤ)).toNat : ℕ) : ℚ) = ((m % (n : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hdiv : (m : ℚ) = ((m % (n : ℤ) : ℤ) : ℚ) + ((m / (n : ℤ) : ℤ) : ℚ) * n := by
      exact_mod_cast (Int.emod_add_ediv_mul m n).symm
    rw [zsmul_one, hr, hq, hdiv, add_div, mul_div_cancel_right₀ _ hn']
    ring

/-- The group algebra `κ[ℚ/ℤ]` (over any field) is p-divisible: `[p]` is induced by the
surjection `p • ·` of `ℚ/ℤ`, and its Hopf kernel is `κ[ℤ/p]`. Its linear kernel is
infinite-dimensional, so this fails if `A[p]` is read as the kernel of the linear map `[p]`. -/
theorem isPDivisible_ratModInt : HopfAlgebra.IsPDivisible κ p (AddMonoidAlgebra κ RatModInt) where
  surjective_nsmulHom := nsmulHom_surjective κ p fun g => by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective g
    refine ⟨((q / p : ℚ) : RatModInt), ?_⟩
    show p • ((q / p : ℚ) : RatModInt) = q
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
  finiteDimensional_hopfKernel :=
    finiteDimensional_hopfKernel κ p (ratModInt_torsion_finite p (Fact.out : p.Prime).ne_zero)

end PDivisible

section FDivisiblePlumbing

variable (p : ℕ) [Fact p.Prime] [CharP κ p]

/-- `H^(p) = κ ⊗_{φ,κ} H` is spanned over `κ` by the `x^(p) = 1 ⊗ x`. -/
theorem twist_mem_span_prepWitness (H : Type u) [CommRing H] [HopfAlgebra κ H]
    (z : HopfAlgebra.FrobeniusTwist κ p H) :
    z ∈ Submodule.span κ (Set.range (HopfAlgebra.FrobeniusTwist.twist κ p H)) := by
  let alg : Algebra κ κ := (frobenius κ p).toAlgebra
  change @TensorProduct κ _ κ H _ _ alg.toModule _ at z
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul a x =>
    have : (@TensorProduct.tmul κ _ κ H _ _ alg.toModule _ a x :
        HopfAlgebra.FrobeniusTwist κ p H) = a • HopfAlgebra.FrobeniusTwist.twist κ p H x := by
      change _ = @TensorProduct.tmul κ _ κ H _ _ alg.toModule _ (a * 1) x
      rw [mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- The twist of a grouplike element is grouplike. -/
theorem comul_twist_of_grouplike_prepWitness (H : Type u) [CommRing H] [HopfAlgebra κ H]
    (x : H) (hx : comul (R := κ) x = x ⊗ₜ[κ] x) :
    comul (R := κ) (HopfAlgebra.FrobeniusTwist.twist κ p H x) =
      HopfAlgebra.FrobeniusTwist.twist κ p H x ⊗ₜ[κ]
        HopfAlgebra.FrobeniusTwist.twist κ p H x := by
  let alg : Algebra κ κ := (frobenius κ p).toAlgebra
  change Coalgebra.comul (R := κ) (A := HopfAlgebra.FrobeniusTwist κ p H)
    (@TensorProduct.tmul κ _ κ H _ _ alg.toModule _ 1 x : HopfAlgebra.FrobeniusTwist κ p H) = _
  erw [@TensorProduct.comul_tmul κ κ κ H _ _ _ _ alg alg.toModule _ _
    (@IsScalarTower.right κ κ _ _ alg) _ _ 1 x]
  rw [CommSemiring.comul_apply, hx]
  rfl

/-- `F(g^(p)) = p • g` on grouplikes of `κ[G]`. -/
theorem frobeniusMap_twist_single_prepWitness {G : Type} [AddCommGroup G] (g : G) :
    frobeniusMap κ p (AddMonoidAlgebra κ G)
        (FrobeniusTwist.twist κ p (AddMonoidAlgebra κ G) (AddMonoidAlgebra.single g 1)) =
      AddMonoidAlgebra.single (p • g) 1 := by
  rw [frobeniusMap_twist, AddMonoidAlgebra.single_pow, one_pow]

/-- `(c · g)^(p) = c^p · g^(p)`. -/
theorem twist_single_prepWitness {G : Type} [AddCommGroup G] (g : G) (c : κ) :
    FrobeniusTwist.twist κ p (AddMonoidAlgebra κ G) (AddMonoidAlgebra.single g c) =
      (c ^ p) • FrobeniusTwist.twist κ p (AddMonoidAlgebra κ G) (AddMonoidAlgebra.single g 1) := by
  rw [← mul_one c, ← AddMonoidAlgebra.smul_single', Algebra.smul_def, map_mul,
    twist_algebraMap, ← Algebra.smul_def, mul_one]

end FDivisiblePlumbing

section FDivisibleRatModInt

variable (p : ℕ) [Fact p.Prime] [CharP κ p] {G : Type} [AddCommGroup G]

local notation "tw" => FrobeniusTwist.twist κ p (AddMonoidAlgebra κ G)

/-- The Hopf kernel `A[F]` of the Frobenius of a group algebra `κ[G]` lies in the span of the
`g^(p)` with `p • g = 0`: the map `(id ⊗ coeff₀ ∘ F) ∘ Δ` fixes `A[F]` and kills every `g^(p)`
with `p • g ≠ 0`.
Catalogue: ht-def-f-divisible-hopf-algebra. -/
theorem mem_span_of_mem_hopfKernel_frobeniusMap_prepWitness
    {b : FrobeniusTwist κ p (AddMonoidAlgebra κ G)}
    (hb : b ∈ (frobeniusMap κ p (AddMonoidAlgebra κ G)).hopfKernel) :
    b ∈ Submodule.span κ
      ((fun g : G => tw (AddMonoidAlgebra.single g 1)) '' {g : G | p • g = 0}) := by
  classical
  let c : AddMonoidAlgebra κ G →ₗ[κ] κ :=
    Finsupp.lapply 0 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv κ).toLinearMap
  let P : FrobeniusTwist κ p (AddMonoidAlgebra κ G) →ₗ[κ]
      FrobeniusTwist κ p (AddMonoidAlgebra κ G) :=
    (TensorProduct.rid κ _).toLinearMap ∘ₗ
      ((c ∘ₗ (frobeniusMap κ p (AddMonoidAlgebra κ G) : _ →ₗ[κ] AddMonoidAlgebra κ G)).lTensor
        _) ∘ₗ comul
  have hP : P b = b := by
    rw [BialgHom.mem_hopfKernel] at hb
    simp only [P, LinearMap.comp_apply, LinearMap.lTensor_comp_apply, hb,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    simp [c, AddMonoidAlgebra.one_def]
  have hspan : b ∈ Submodule.span κ (Set.range fun g : G => tw (AddMonoidAlgebra.single g 1)) := by
    refine Submodule.span_le.2 ?_ (twist_mem_span_prepWitness κ p _ b)
    rintro _ ⟨x, rfl⟩
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single g a =>
      rw [twist_single_prepWitness]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have key : ∀ z, z ∈ Submodule.span κ (Set.range fun g : G => tw (AddMonoidAlgebra.single g 1)) →
      P z ∈ Submodule.span κ
        ((fun g : G => tw (AddMonoidAlgebra.single g 1)) '' {g : G | p • g = 0}) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      have hg : comul (R := κ) (AddMonoidAlgebra.single g (1 : κ)) =
          AddMonoidAlgebra.single g 1 ⊗ₜ[κ] AddMonoidAlgebra.single g 1 := by
        rw [AddMonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
        simp
      simp only [P, LinearMap.comp_apply, comul_twist_of_grouplike_prepWitness κ p _ _ hg,
        LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
      change c (frobeniusMap κ p (AddMonoidAlgebra κ G) (tw (AddMonoidAlgebra.single g 1))) • _ ∈ _
      rw [frobeniusMap_twist_single_prepWitness]
      by_cases h : p • g = 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, h, rfl⟩)
      · simp only [c, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
          AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single]
        rw [Finsupp.single_apply, if_neg h, zero_smul]
        exact Submodule.zero_mem _
  rw [← hP]
  exact key b hspan

/-- If the `p`-torsion of `G` is finite, the Hopf kernel `A[F]` of the Frobenius of `κ[G]` is
finite-dimensional.
Catalogue: ht-def-f-divisible-hopf-algebra. -/
theorem finiteDimensional_hopfKernel_frobeniusMap_prepWitness
    (hT : {g : G | p • g = 0}.Finite) :
    FiniteDimensional κ (frobeniusMap κ p (AddMonoidAlgebra κ G)).hopfKernel := by
  have := FiniteDimensional.span_of_finite κ
    (hT.image fun g : G => tw (AddMonoidAlgebra.single g 1))
  exact Submodule.finiteDimensional_of_le (S₂ := Submodule.span κ
    ((fun g : G => tw (AddMonoidAlgebra.single g 1)) '' {g : G | p • g = 0}))
    fun _ hb => mem_span_of_mem_hopfKernel_frobeniusMap_prepWitness κ p hb

/-- Over any field `κ` of characteristic `p`, the group algebra `κ[ℚ/ℤ]` is F-divisible: `F`
sends `x^(p)` to `x^p = p • x`, which is onto since `ℚ/ℤ` is divisible, and `A[F]` lies in the
span of the `x^(p)` with `x ∈ ℚ/ℤ[p] ≅ ℤ/p`, of dimension at most `p`. It is infinite-dimensional,
and its Frobenius is not injective (`F` identifies `x^(p)` and `y^(p)` whenever `p • x = p • y`).
Catalogue: ht-def-f-divisible-hopf-algebra. -/
theorem isFDivisible_qz_prepWitness :
    HopfAlgebra.IsFDivisible κ p (AddMonoidAlgebra κ RatModInt) where
  surjective_frobeniusMap := by
    intro y
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ a b⟩
    | single m a =>
      obtain ⟨g, rfl⟩ : ∃ g : RatModInt, p • g = m := by
        obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective m
        refine ⟨((q / p : ℚ) : RatModInt), ?_⟩
        show p • ((q / p : ℚ) : RatModInt) = q
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
      refine ⟨a • FrobeniusTwist.twist κ p _ (AddMonoidAlgebra.single g 1), ?_⟩
      rw [map_smul, frobeniusMap_twist_single_prepWitness, AddMonoidAlgebra.smul_single',
        mul_one]
  finiteDimensional_hopfKernel := finiteDimensional_hopfKernel_frobeniusMap_prepWitness κ p
    (ratModInt_torsion_finite p (Fact.out : p.Prime).ne_zero)

end FDivisibleRatModInt

end HopfAlgebra.DivisibleSanity

