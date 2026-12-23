import Canon.RingTheory.HopfAlgebra.Dieudonne

noncomputable section

universe u

open CategoryTheory Limits TensorProduct

/-- `Δ^[n](1) = 1^{⊗n}` in the trivial coalgebra `κ`. -/
theorem Coalgebra.iterComul_self_one (κ : Type u) [Field κ] (n : ℕ) :
    Coalgebra.iterComul κ κ n (1 : κ) = PiTensorProduct.tprod κ fun _ : Fin n => (1 : κ) := by
  induction n with
  | zero =>
    simp only [Coalgebra.iterComul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.isEmptyEquiv_symm_apply]
    rw [show Coalgebra.counit (R := κ) (1 : κ) = 1 from rfl, one_smul]
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    simp only [Coalgebra.iterComul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show Coalgebra.comul (R := κ) (1 : κ) = 1 ⊗ₜ[κ] 1 from rfl,
      _root_.TensorProduct.map_tmul, ih]
    simp only [LinearEquiv.coe_coe, PiTensorProduct.subsingletonEquiv_symm_apply']
    refine (TensorPower.tprod_mul_tprod κ (fun _ : Fin n => (1 : κ))
      (fun _ : Fin 1 => (1 : κ))).trans ?_
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

namespace HopfAlgebra

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (H : Type u) [CommRing H]
  [HopfAlgebra κ H]

/-- In `H^(p)` the structure map is Frobenius-twisted: `(λ · 1)^(p) = λ^p · 1`. -/
theorem FrobeniusTwist.twist_algebraMap (c : κ) :
    FrobeniusTwist.twist κ p H (algebraMap κ H c) =
      algebraMap κ (FrobeniusTwist κ p H) (c ^ p) :=
  (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Algebra.frobeniusTwist κ p H).condition) c).symm

/-- The defining relation of `H^(p)`: `λ^p x^(p) = (λx)^(p)`. -/
theorem FrobeniusTwist.algebraMap_pow_mul_twist (c : κ) (x : H) :
    algebraMap κ (FrobeniusTwist κ p H) (c ^ p) * FrobeniusTwist.twist κ p H x =
      FrobeniusTwist.twist κ p H (c • x) := by
  rw [Algebra.smul_def, map_mul, FrobeniusTwist.twist_algebraMap]

/-- The Hopf structure of `H^(p)` is the base change along Frobenius: `ε(x^(p)) = ε(x)^p`. -/
theorem FrobeniusTwist.counit_twist (x : H) :
    Coalgebra.counit (R := κ) (FrobeniusTwist.twist κ p H x) =
      Coalgebra.counit (R := κ) x ^ p :=
  (mul_one _).trans (frobenius_def (R := κ) (p := p) _)

/-- The Frobenius map sends `x^(p)` to `x^p`. -/
theorem frobeniusMap_twist (x : H) :
    frobeniusMap κ p H (FrobeniusTwist.twist κ p H x) = x ^ p := by
  have : CharP H p := charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := κ) H) p
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (PushoutCocone.IsColimit.inr_desc (Algebra.frobeniusTwistIsColimit κ p H)
      (CommRingCat.ofHom (algebraMap κ H)) (CommRingCat.ofHom (frobenius H p))
      (CommRingCat.hom_ext ((algebraMap κ H).frobenius_comm p)))) x

/-- On the additive group `G_a = Wtκ_1 = κ[X_0]`, `F(X_0^(p)) = X_0^p ≠ 0`. -/
theorem frobeniusMap_twist_X_ne_zero :
    frobeniusMap κ p (TruncatedWittVector.PTypicalHopf p 1 κ)
      (FrobeniusTwist.twist κ p _ (MvPolynomial.X 0)) ≠ 0 := by
  intro h
  rw [frobeniusMap_twist κ p (TruncatedWittVector.PTypicalHopf p 1 κ) (MvPolynomial.X 0)] at h
  exact pow_ne_zero _ (MvPolynomial.X_ne_zero (R := κ) (0 : Fin 1)) h

/-- On `κ^(p) = κ ⊗_{φ,κ} κ`, the structure map undoes the Frobenius map. -/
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
        rw [frobeniusMap_twist, ← FrobeniusTwist.twist_algebraMap, Algebra.algebraMap_self,
          RingHom.id_apply])
  exact DFunLike.congr_fun key z

/-- Degenerate case `H = κ`: `κ^(p) = κ ⊗_{φ,κ} κ` is `κ` itself, through its structure map. -/
theorem FrobeniusTwist.algebraMap_self_bijective :
    Function.Bijective (algebraMap κ (FrobeniusTwist κ p κ)) :=
  Function.bijective_iff_has_inverse.2 ⟨frobeniusMap κ p κ,
    fun c => (AlgHomClass.commutes (frobeniusMap κ p κ) c).trans (Algebra.algebraMap_self_apply c),
    algebraMap_frobeniusMap_self κ p⟩

/-- Degenerate case `H = κ`: the Frobenius map `κ^(p) → κ` is bijective. -/
theorem frobeniusMap_self_bijective : Function.Bijective (frobeniusMap κ p κ) :=
  Function.bijective_iff_has_inverse.2 ⟨algebraMap κ (FrobeniusTwist κ p κ),
    algebraMap_frobeniusMap_self κ p,
    fun c => (AlgHomClass.commutes (frobeniusMap κ p κ) c).trans (Algebra.algebraMap_self_apply c)⟩

/-- Degenerate case: the unit `κ → κ^(p)` is a Verschiebung of the trivial Hopf algebra `κ`. -/
theorem Verschiebung.exists_unit_self :
    ∃ V : Verschiebung κ p κ,
      V.toBialgHom = Bialgebra.unitBialgHom κ (FrobeniusTwist κ p κ) := by
  refine ⟨⟨Bialgebra.unitBialgHom κ _, fun x => ⟨[(x, 1)], ?_, ?_⟩⟩, rfl⟩
  · simp [Bialgebra.unitBialgHom, Algebra.algebraMap_eq_smul_one]
  · have h : Coalgebra.iterComul κ κ p x =
        x • PiTensorProduct.tprod κ fun _ : Fin p => (1 : κ) := by
      rw [← Coalgebra.iterComul_self_one, ← LinearMap.map_smul, smul_eq_mul, mul_one]
    simp [h]

end HopfAlgebra

namespace HopfAlgebra.Verschiebung

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

local notation "Ga" => TruncatedWittVector.PTypicalHopf p 1 κ

/-- The coordinate `X_0` of `G_a`. -/
private def gaX : Ga := MvPolynomial.X 0

/-- The coefficient of the monomial `m` in `G_a = κ[X_0]`. -/
private def gaCoeff (m : Fin 1 →₀ ℕ) : Ga →ₗ[κ] κ := MvPolynomial.lcoeff κ m

/-- The monomial `m` of `G_a = κ[X_0]`. -/
private def gaMono (m : Fin 1 →₀ ℕ) : Ga := MvPolynomial.monomial m 1

/-- The diagonal-coefficient functional `⊗ yᵢ ↦ ∏ coeff_m yᵢ` on `G_a^{⊗n}`. -/
private def diagCoeff (n : ℕ) (m : Fin 1 →₀ ℕ) : ⨂[κ]^n Ga →ₗ[κ] κ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra κ (Fin n) κ).compLinearMap
    fun _ => gaCoeff κ p m)

omit [Fact p.Prime] [CharP κ p] in
private theorem diagCoeff_tprod (n : ℕ) (m : Fin 1 →₀ ℕ) (f : Fin n → Ga) :
    diagCoeff κ p n m (PiTensorProduct.tprod κ f) = ∏ i, gaCoeff κ p m (f i) := by
  rw [diagCoeff, PiTensorProduct.lift.tprod]
  rfl

omit [Fact p.Prime] [CharP κ p] in
private theorem diagCoeff_reindex (n : ℕ) (m : Fin 1 →₀ ℕ) (σ : Equiv.Perm (Fin n))
    (t : ⨂[κ]^n Ga) :
    diagCoeff κ p n m (PiTensorProduct.reindex κ (fun _ : Fin n => Ga) σ t) =
      diagCoeff κ p n m t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [LinearEquiv.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      PiTensorProduct.reindex_tprod, diagCoeff_tprod, diagCoeff_tprod]
    congr 1
    exact Equiv.prod_comp σ.symm (fun i => gaCoeff κ p m (f i))
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]

private theorem diagCoeff_symmetrization (m : Fin 1 →₀ ℕ) (t : ⨂[κ]^p Ga) :
    diagCoeff κ p p m (TensorPower.symmetrization κ p Ga t) = 0 := by
  simp only [TensorPower.symmetrization, LinearMap.coe_sum, Finset.sum_apply, map_sum,
    LinearEquiv.coe_coe, diagCoeff_reindex, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [(CharP.cast_eq_zero_iff κ p _).2 (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl),
    zero_mul]

omit [Fact p.Prime] [CharP κ p] in
private theorem diagCoeff_mulEquiv (n : ℕ) (m : Fin 1 →₀ ℕ) (s : ⨂[κ]^n Ga)
    (t : ⨂[κ]^1 Ga) :
    diagCoeff κ p (n + 1) m (TensorPower.mulEquiv (s ⊗ₜ[κ] t)) =
      diagCoeff κ p n m s * diagCoeff κ p 1 m t := by
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r' g =>
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      simp only [map_smul, smul_eq_mul]
      rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, diagCoeff_tprod, diagCoeff_tprod,
        diagCoeff_tprod, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      ring
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb, map_add, mul_add]
  | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb, map_add, add_mul]

omit [CharP κ p] in
private theorem diagCoeff_iterComul_zero (m : Fin 1 →₀ ℕ) (x : Ga) :
    diagCoeff κ p 0 m (Coalgebra.iterComul κ Ga 0 x) = Coalgebra.counit (R := κ) x := by
  have e0 : ∀ r : κ, (PiTensorProduct.isEmptyEquiv (R := κ) (s := fun _ : Fin 0 => Ga)
      (Fin 0)).symm r = r • PiTensorProduct.tprod κ Fin.elim0 := fun r => by
    rw [LinearEquiv.symm_apply_eq, map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod,
      smul_eq_mul, mul_one]
  change diagCoeff κ p 0 m ((PiTensorProduct.isEmptyEquiv (R := κ) (s := fun _ : Fin 0 => Ga)
      (Fin 0)).symm (Coalgebra.counit (R := κ) x)) = _
  rw [e0, map_smul, diagCoeff_tprod, Finset.univ_eq_empty, Finset.prod_empty, smul_eq_mul,
    mul_one]

omit [CharP κ p] in
private theorem diagCoeff_iterComul_succ_tmul (n : ℕ) (m : Fin 1 →₀ ℕ) (a b : Ga) :
    diagCoeff κ p (n + 1) m (TensorPower.mulEquiv (TensorProduct.map
      (Coalgebra.iterComul κ Ga n)
      (PiTensorProduct.subsingletonEquiv (R := κ) (s := fun _ : Fin 1 => Ga) 0).symm.toLinearMap
      (a ⊗ₜ[κ] b))) =
      diagCoeff κ p n m (Coalgebra.iterComul κ Ga n a) * gaCoeff κ p m b := by
  rw [TensorProduct.map_tmul, diagCoeff_mulEquiv, LinearEquiv.coe_coe,
    PiTensorProduct.subsingletonEquiv_symm_apply', diagCoeff_tprod, Fin.prod_univ_one]

omit [CharP κ p] in
private theorem diagCoeff_iterComul_one (n : ℕ) (m : Fin 1 →₀ ℕ) :
    diagCoeff κ p n m (Coalgebra.iterComul κ Ga n 1) = gaCoeff κ p m 1 ^ n := by
  induction n with
  | zero => rw [diagCoeff_iterComul_zero, Bialgebra.counit_one, pow_zero]
  | succ n ih =>
    change diagCoeff κ p (n + 1) m (TensorPower.mulEquiv (TensorProduct.map _ _
      (Coalgebra.comul (R := κ) (1 : Ga)))) = _
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, diagCoeff_iterComul_succ_tmul, ih,
      pow_succ]

omit [CharP κ p] in
private theorem diagCoeff_iterComul_X (m : Fin 1 →₀ ℕ) (hp : 2 ≤ p) :
    diagCoeff κ p p m (Coalgebra.iterComul κ Ga p (gaX κ p)) = 0 := by
  have hΔ : Coalgebra.comul (R := κ) (gaX κ p) =
      gaX κ p ⊗ₜ[κ] (1 : Ga) + (1 : Ga) ⊗ₜ[κ] gaX κ p := by
    refine (MvPolynomial.aeval_X _ _).trans ?_
    rw [Fin.val_zero, WittVector.add_coeff_zero]
    simp only [WittVector.extendByZero, Nat.lt_one_iff, ↓reduceDIte,
      Fin.zero_eta, WittVector.coeff_mk]
    rfl
  have h1X : gaCoeff κ p m 1 * gaCoeff κ p m (gaX κ p) = 0 := by
    change MvPolynomial.coeff m (1 : MvPolynomial (Fin 1) κ) *
      MvPolynomial.coeff m (MvPolynomial.X 0 : MvPolynomial (Fin 1) κ) = 0
    rw [MvPolynomial.coeff_one, MvPolynomial.coeff_X]
    split_ifs with h h'
    · exact absurd (h'.trans h.symm) (Finsupp.single_ne_zero.2 one_ne_zero)
    all_goals simp only [mul_zero, zero_mul]
  have hrec : ∀ n, diagCoeff κ p (n + 1) m (Coalgebra.iterComul κ Ga (n + 1) (gaX κ p)) =
      diagCoeff κ p n m (Coalgebra.iterComul κ Ga n (gaX κ p)) * gaCoeff κ p m 1 +
        gaCoeff κ p m 1 ^ n * gaCoeff κ p m (gaX κ p) := by
    intro n
    change diagCoeff κ p (n + 1) m (TensorPower.mulEquiv (TensorProduct.map _ _
      (Coalgebra.comul (R := κ) (gaX κ p)))) = _
    rw [hΔ, map_add, map_add, map_add, diagCoeff_iterComul_succ_tmul,
      diagCoeff_iterComul_succ_tmul, diagCoeff_iterComul_one]
  have h2 : ∀ n, diagCoeff κ p (n + 2) m (Coalgebra.iterComul κ Ga (n + 2) (gaX κ p)) = 0 := by
    intro n
    induction n with
    | zero =>
      rw [hrec, hrec, diagCoeff_iterComul_zero,
        show Coalgebra.counit (R := κ) (gaX κ p) = 0 from MvPolynomial.aeval_X _ _]
      linear_combination (2 : κ) * h1X
    | succ n ih =>
      rw [hrec, ih, zero_mul, zero_add, pow_succ, mul_assoc, h1X, mul_zero]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
  exact h2 n

private theorem twist_eq_sum (S : Finset (Fin 1 →₀ ℕ)) (y : Ga)
    (hS : ∀ m ∉ S, gaCoeff κ p m y = 0) :
    FrobeniusTwist.twist κ p Ga y =
      ∑ m ∈ S, gaCoeff κ p m y ^ p • FrobeniusTwist.twist κ p Ga (gaMono κ p m) := by
  have hy : y = ∑ m ∈ S, gaCoeff κ p m y • gaMono κ p m := by
    change (y : MvPolynomial (Fin 1) κ) =
      ∑ m ∈ S, MvPolynomial.coeff m y • MvPolynomial.monomial m (1 : κ)
    refine (MvPolynomial.as_sum (y : MvPolynomial (Fin 1) κ)).trans ?_
    refine (Finset.sum_subset (fun m hm => by_contra fun h => MvPolynomial.mem_support_iff.1 hm
      (hS m h)) fun m _ hm => ?_).trans (Finset.sum_congr rfl fun m _ => ?_)
    · rw [MvPolynomial.notMem_support_iff.1 hm, MvPolynomial.monomial_zero]
    · rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← FrobeniusTwist.algebraMap_pow_mul_twist, Algebra.smul_def]

private theorem list_sum_twist (S : Finset (Fin 1 →₀ ℕ)) (l : List (κ × Ga))
    (hS : ∀ q ∈ l, ∀ m ∉ S, gaCoeff κ p m q.2 = 0) :
    (l.map fun q => q.1 • FrobeniusTwist.twist κ p Ga q.2).sum = ∑ m ∈ S,
      (l.map fun q => q.1 * gaCoeff κ p m q.2 ^ p).sum •
        FrobeniusTwist.twist κ p Ga (gaMono κ p m) := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, zero_smul, Finset.sum_const_zero]
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons, ih fun q' hq' => hS q' (List.mem_cons_of_mem _ hq'),
      twist_eq_sum κ p S q.2 (hS q List.mem_cons_self), Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [List.map_cons, List.sum_cons, add_smul, smul_smul]

/-- The law excludes maps: every Verschiebung of `G_a = Wtκ_1 = κ[X_0]` kills `X_0`
(`Δ^[p] X_0` is a sum of non-diagonal tensors, so `V X_0 = ∑ aᵢ yᵢ^(p)` must vanish). -/
theorem toBialgHom_X_eq_zero (V : Verschiebung κ p Ga) :
    V.toBialgHom (MvPolynomial.X 0) = 0 := by
  classical
  obtain ⟨l, hV, t, ht⟩ := V.exists_sub_mem_range (gaX κ p)
  have hcoeff : ∀ m, (l.map fun q => q.1 * gaCoeff κ p m q.2 ^ p).sum = 0 := by
    intro m
    have h := congrArg (diagCoeff κ p p m) ht
    rw [diagCoeff_symmetrization, map_sub,
      diagCoeff_iterComul_X κ p m (Fact.out : p.Prime).two_le, zero_sub, map_list_sum,
      List.map_map, eq_comm, neg_eq_zero] at h
    refine Eq.trans ?_ h
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [Function.comp_apply, map_smul, diagCoeff_tprod, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  change V.toBialgHom (gaX κ p) = 0
  rw [hV, list_sum_twist κ p (l.toFinset.biUnion fun q => MvPolynomial.support q.2) l
    fun q hq m hm => MvPolynomial.notMem_support_iff.1 fun h' =>
      hm (Finset.mem_biUnion.2 ⟨q, List.mem_toFinset.2 hq, h'⟩)]
  simp only [hcoeff, zero_smul, Finset.sum_const_zero]

end HopfAlgebra.Verschiebung

namespace TruncatedWittVector

variable (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]

/-- Degenerate case: `Wtκ_0 = κ`, every element is a scalar `ε(x) · 1`. -/
theorem PTypicalHopf.eq_algebraMap_counit_of_zero (x : PTypicalHopf p 0 κ) :
    x = algebraMap κ _ (Coalgebra.counit (R := κ) (A := PTypicalHopf p 0 κ) x) := by
  obtain ⟨a, rfl⟩ : ∃ a : κ, x = MvPolynomial.C a := ⟨_, MvPolynomial.eq_C_of_isEmpty x⟩
  have h0 : Coalgebra.counit (R := κ) (A := PTypicalHopf p 0 κ) (MvPolynomial.C a) = a :=
    MvPolynomial.aeval_C _ a
  rw [h0]
  rfl

/-- In `Wtκ_1 = G_a` the Witt coordinate `X_0` is primitive. -/
theorem PTypicalHopf.comul_X_zero :
    Coalgebra.comul (R := κ) (A := PTypicalHopf p 1 κ) (MvPolynomial.X 0) =
      (MvPolynomial.X 0 ⊗ₜ[κ] 1 : PTypicalHopf p 1 κ ⊗[κ] PTypicalHopf p 1 κ) +
        (1 ⊗ₜ[κ] MvPolynomial.X 0 : PTypicalHopf p 1 κ ⊗[κ] PTypicalHopf p 1 κ) := by
  refine (MvPolynomial.aeval_X _ _).trans ?_
  rw [Fin.val_zero, WittVector.add_coeff_zero]
  simp [WittVector.extendByZero]

end TruncatedWittVector
