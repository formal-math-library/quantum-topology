import Canon.Skein.Cluster.QuantumEnsemble.Positive


noncomputable section

namespace ClusterAlgebra.PositiveWidening

open LinearMap.BilinForm LaurentPolynomial

section MonomialMul

variable {R : Type} [CommRing R] {E : Type} [AddCommGroup E] {ω : Rˣ} {B : LinearMap.BilinForm ℤ E}

theorem monomial_mul' (a b : E) : QuantumTorus.monomial R ω B a * QuantumTorus.monomial R ω B b =
    algebraMap R _ ↑(ω ^ B a b) * QuantumTorus.monomial R ω B (a + b) := by
  simp only [QuantumTorus.monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

end MonomialMul

section CommFrac

variable {R E E' G G' : Type} [CommRing R] [AddCommGroup E] [AddCommGroup E'] [AddCommGroup G]
  [AddCommGroup G'] {ω ω' : Rˣ} {B : LinearMap.BilinForm ℤ E} {B' : LinearMap.BilinForm ℤ E'}

theorem monomial_zero : QuantumTorus.monomial R ω B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

theorem basis_eq (a : E) : QuantumTorus.basis ω B a = QuantumTorus.monomial R ω B a := by
  simp only [QuantumTorus.basis, Module.Basis.mk_apply]

theorem map_monomial (f : E →+ E') (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b) (a : E) :
    QuantumTorus.map f hf (QuantumTorus.monomial R ω B a) =
      QuantumTorus.monomial R ω' B' (f a) := by
  simp only [QuantumTorus.map, QuantumTorus.monomial, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

theorem injective_of_basis {ι M N : Type} [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] (L : M →ₗ[R] N) (b : Module.Basis ι R M) (hv : LinearIndependent R (L ∘ b)) :
    Function.Injective L := by
  have h : L = Finsupp.linearCombination R (L ∘ b) ∘ₗ b.repr.toLinearMap :=
    b.ext fun i => by simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]
  rw [h, LinearMap.coe_comp]
  exact Function.Injective.comp hv b.repr.injective

theorem map_injective (f : E →+ E') (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b)
    (hfi : Function.Injective f) : Function.Injective (QuantumTorus.map f hf) := by
  refine injective_of_basis (QuantumTorus.map f hf).toLinearMap (QuantumTorus.basis ω B) ?_
  have e : ⇑(QuantumTorus.map f hf).toLinearMap ∘ ⇑(QuantumTorus.basis ω B) =
      ⇑(QuantumTorus.basis ω' B') ∘ f := funext fun a => by
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, basis_eq, map_monomial]
  rw [e]; exact (QuantumTorus.basis ω' B').linearIndependent.comp f hfi

end CommFrac

theorem ε_unit (j : Feed Unit) : j.ε () () = 0 := by
  have h := j.skew () (); have hd := j.d_pos ()
  exact (mul_eq_zero.1 (by linarith : j.ε () () * j.d () = 0)).resolve_right hd.ne'

theorem doubleQuantumForm_skew {I : Type} [Fintype I] [DecidableEq I] (i : Feed I)
    (a b : i.toFeedLattice.DoubleLattice) :
    i.doubleQuantumForm b a = -i.doubleQuantumForm a b := by
  simp only [Feed.doubleQuantumForm, LinearMap.compl₁₂_apply, Matrix.toBilin'_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_comm.trans
    (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  have h : ∀ x y, -i.ε y x * i.integralLanglandsDual.d x = -(-i.ε x y * i.integralLanglandsDual.d y) :=
    fun x y => i.integralLanglandsDual.skew x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.neg_apply, Matrix.diagonal_apply,
      Matrix.zero_apply, eq_comm (a := x)]
  · let g := Finsupp.lcoeFun ∘ₗ
      (i.toFeedLattice.doubleBasis.repr : i.toFeedLattice.DoubleLattice →ₗ[ℤ] I ⊕ I →₀ ℤ)
    linear_combination (-(g b (Sum.inl y) * g a (Sum.inl x))) * h x y
  all_goals by_cases hxy : y = x <;> (try simp only [hxy, ↓reduceIte]) <;> ring

theorem basisChangeD_inl_unit (j : Feed Unit) :
    j.basisChangeD () ((j.mutate ()).toFeedLattice.doubleBasis (.inl ())) =
      -j.toFeedLattice.doubleBasis (.inl ()) := by
  rw [Feed.basisChangeD, Module.Basis.equiv_apply, Equiv.refl_apply]
  simp only [FeedLattice.mutatedBasis, FeedLattice.mutationAut, ↓reduceIte, Module.Basis.prod_apply,
      LinearMap.coe_inl, LinearMap.coe_inr, Sum.elim_inl, Function.comp_apply,
      Module.Basis.map_apply, LinearEquiv.coe_ofInvolutive, Module.Basis.constr_apply_fintype,
      Finset.univ_unique, PUnit.default_eq_unit, Module.Basis.equivFun_self, smul_neg, one_smul,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton, FeedLattice.doubleBasis,
      Prod.neg_mk, neg_zero]

theorem basisChangeD_inr_unit (j : Feed Unit) :
    j.basisChangeD () ((j.mutate ()).toFeedLattice.doubleBasis (.inr ())) =
      -j.toFeedLattice.doubleBasis (.inr ()) := by
  rw [Feed.basisChangeD, Module.Basis.equiv_apply, Equiv.refl_apply]
  simp only [FeedLattice.dualMutationAut, ↓reduceIte, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, ε_unit, neg_zero, max_self, zero_smul, add_zero,
      Module.Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr, Sum.elim_inr,
      Function.comp_apply, Module.Basis.map_apply, LinearEquiv.coe_ofInvolutive,
      Module.Basis.constr_apply_fintype, Module.Basis.equivFun_self, smul_neg, one_smul,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton, FeedLattice.doubleBasis,
      Prod.neg_mk]

section SkewFrac

variable {R E ι : Type} [CommRing R] [AddCommGroup E] {ω : Rˣ} {B : LinearMap.BilinForm ℤ E}

theorem reprMul [DecidableEq E] (x y : QuantumTorus R ω B) (c : E) :
    (QuantumTorus.basis ω B).repr (x * y) c =
      ∑ a ∈ ((QuantumTorus.basis ω B).repr x).support,
        ∑ b ∈ ((QuantumTorus.basis ω B).repr y).support,
          if a + b = c then (QuantumTorus.basis ω B).repr x a *
            (QuantumTorus.basis ω B).repr y b * ↑(ω ^ B a b) else 0 := by
  set P := QuantumTorus.basis ω B
  conv_lhs => rw [← P.linearCombination_repr x, ← P.linearCombination_repr y]
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, basis_eq, basis_eq, monomial_mul', ← Algebra.smul_def, smul_smul,
    map_smul, ← basis_eq, P.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp only [mul_comm, one_mul, zero_mul]

variable [Fintype ι]

theorem noZeroDivisorsOfBasis [IsDomain R] (b : Module.Basis ι ℤ E) :
    NoZeroDivisors (QuantumTorus R ω B) := by
  classical
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra hne
  obtain ⟨hx, hy⟩ := not_or.1 hne
  set P := QuantumTorus.basis ω B
  let g : E →+ (ι → ℤ) := b.equivFun.toLinearMap.toAddMonoidHom
  have hg : Function.Injective g := b.equivFun.injective
  have hxs : (P.repr x).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => hx (P.repr.injective (h.trans (map_zero _).symm))
  have hys : (P.repr y).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => hy (P.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨a0', ha0, b0', hb0, hu⟩ :=
    UniqueSums.uniqueAdd_of_nonempty (hxs.image g) (hys.image g)
  obtain ⟨a0, ha0s, rfl⟩ := Finset.mem_image.1 ha0
  obtain ⟨b0, hb0s, rfl⟩ := Finset.mem_image.1 hb0
  have hmem : ∀ {a b}, a ∈ (P.repr x).support → b ∈ (P.repr y).support → a + b = a0 + b0 →
      a = a0 ∧ b = b0 := fun {a b} ha hb hab => by
    have := hu (Finset.mem_image_of_mem g ha) (Finset.mem_image_of_mem g hb)
      (by rw [← map_add, ← map_add, hab])
    exact ⟨hg this.1, hg this.2⟩
  have h := reprMul x y (a0 + b0)
  rw [hxy, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_eq_single_of_mem a0 ha0s
    (fun a ha hne => Finset.sum_eq_zero fun b hb => if_neg fun hab => hne (hmem ha hb hab).1),
    Finset.sum_eq_single_of_mem b0 hb0s
      (fun b hb hne => if_neg fun hab => hne (hmem ha0s hb hab).2), if_pos rfl] at h
  exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.1 ha0s)
    (Finsupp.mem_support_iff.1 hb0s)) (Units.ne_zero _) h.symm

theorem nontrivialTorus [Nontrivial R] : Nontrivial (QuantumTorus R ω B) :=
  ⟨⟨1, 0, by rw [← monomial_zero, ← basis_eq]; exact (QuantumTorus.basis ω B).ne_zero 0⟩⟩

theorem zpow_two_smul (hB : ∀ a b, B b a = -B a b) (hω : ω ^ 4 = 1) (w v : E) :
    ω ^ B ((2 : ℤ) • w) v = ω ^ B v ((2 : ℤ) • w) := by
  have h2 : B ((2 : ℤ) • w) v = 2 * B w v := by
    rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  rw [hB ((2 : ℤ) • w) v, h2, zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add,
    show 2 * B w v + 2 * B w v = ((4 : ℕ) : ℤ) * B w v by push_cast; ring, zpow_mul, zpow_natCast,
    hω, one_zpow]

theorem mem_center_two_smul (hB : ∀ a b, B b a = -B a b) (hω : ω ^ 4 = 1) (c : R) (w : E) :
    algebraMap R _ c * QuantumTorus.monomial R ω B ((2 : ℤ) • w) ∈
      Subring.center (QuantumTorus R ω B) := by
  rw [Subring.mem_center_iff]
  intro z
  have key : LinearMap.mulRight R (algebraMap R _ c * QuantumTorus.monomial R ω B ((2 : ℤ) • w)) =
      LinearMap.mulLeft R (algebraMap R _ c * QuantumTorus.monomial R ω B ((2 : ℤ) • w)) :=
    (QuantumTorus.basis ω B).ext fun v => by
      rw [LinearMap.mulRight_apply, LinearMap.mulLeft_apply, basis_eq, Algebra.left_comm,
        mul_assoc, monomial_mul', monomial_mul', add_comm v, zpow_two_smul hB hω]
  exact LinearMap.congr_fun key z

def twoRep (b : Module.Basis ι ℤ E) (ε : ι → Bool) : E :=
  ∑ x, (if ε x then (1 : ℤ) else 0) • b x

theorem exists_two_smul_add (b : Module.Basis ι ℤ E) (v : E) :
    ∃ w ε, v = (2 : ℤ) • w + twoRep b ε := by
  refine ⟨∑ x, (b.repr v x / 2) • b x, fun x => decide (b.repr v x % 2 = 1), ?_⟩
  conv_lhs => rw [← b.sum_repr v]
  rw [twoRep, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul, ← add_smul]
  congr 1
  rcases Int.emod_two_eq_zero_or_one (b.repr v x) with h | h <;> simp only [h, zero_ne_one,
      decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, decide_true] <;> omega

theorem finiteCenter (hB : ∀ a b, B b a = -B a b) (hω : ω ^ 4 = 1) (b : Module.Basis ι ℤ E) :
    Module.Finite (Subring.center (QuantumTorus R ω B)) (QuantumTorus R ω B) := by
  classical
  refine ⟨⟨Finset.univ.image fun ε => QuantumTorus.monomial R ω B (twoRep b ε), ?_⟩⟩
  refine eq_top_iff.2 fun z _ => ?_
  rw [← (QuantumTorus.basis ω B).linearCombination_repr z, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun v _ => ?_
  obtain ⟨w, ε, rfl⟩ := exists_two_smul_add b v
  set u := ω ^ B ((2 : ℤ) • w) (twoRep b ε)
  set c := (QuantumTorus.basis ω B).repr z ((2 : ℤ) • w + twoRep b ε)
  have hc := mem_center_two_smul hB hω (↑u⁻¹ * c) w
  have e : c • QuantumTorus.basis ω B ((2 : ℤ) • w + twoRep b ε) =
      (⟨_, hc⟩ : Subring.center (QuantumTorus R ω B)) •
        QuantumTorus.monomial R ω B (twoRep b ε) := by
    rw [Subring.smul_def, smul_eq_mul, mul_assoc, monomial_mul', ← mul_assoc, ← map_mul,
      Algebra.smul_def, basis_eq, mul_right_comm, Units.inv_mul, one_mul]
  change c • QuantumTorus.basis ω B ((2 : ℤ) • w + twoRep b ε) ∈ _
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end SkewFrac

section CentralMultiple

variable {A : Type} [Ring A] [NoZeroDivisors A] [Module.Finite (Subring.center A) A]

theorem exists_central_multiple (s : A) (hs : s ≠ 0) :
    ∃ u c : A, c ∈ Subring.center A ∧ c ≠ 0 ∧ u * s = c := by
  let C := Subring.center A
  obtain ⟨p, hp, hps⟩ := LinearMap.exists_monic_and_aeval_eq_zero C (Algebra.lmul C A s)
  have h1 : Polynomial.aeval s p = 0 := by
    rw [Polynomial.aeval_algHom_apply] at hps
    simpa only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply_apply, mul_one,
        LinearMap.zero_apply] using LinearMap.congr_fun hps 1
  have : Nontrivial A := nontrivial_of_ne s 0 hs
  have : Nontrivial C := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  set k := p.natTrailingDegree
  obtain ⟨q, hq⟩ : Polynomial.X ^ k ∣ p := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hq0 : q.coeff 0 ≠ 0 := by
    have h := congrArg (fun r => Polynomial.coeff r k) hq
    simp only [Polynomial.coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at h
    rw [← h]
    exact mt Polynomial.trailingCoeff_eq_zero.1 hp0
  have hqs : Polynomial.aeval s q = 0 := by
    rw [hq, map_mul, map_pow, Polynomial.aeval_X] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hs)
  refine ⟨-Polynomial.aeval s q.divX, algebraMap C A (q.coeff 0), (q.coeff 0).2, ?_, ?_⟩
  · exact fun h => hq0 (Subtype.ext h)
  · have h2 := congrArg (Polynomial.aeval s) (Polynomial.divX_mul_X_add q)
    rw [hqs, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h2
    rw [neg_mul, neg_eq_iff_eq_neg]
    exact eq_neg_of_add_eq_zero_left h2

variable [Nontrivial A]

@[instance_reducible]
def oreSetOfFiniteCenter : OreLocalization.OreSet (nonZeroDivisors A) := by
  classical
  have H : ∀ s : nonZeroDivisors A, ∃ u c : A, c ∈ Subring.center A ∧ c ≠ 0 ∧ u * s = c :=
    fun s => exists_central_multiple (s : A) (nonZeroDivisors.coe_ne_zero s)
  choose u c hcC hc0 hus using H
  exact OreLocalization.oreSetOfNoZeroDivisors (fun r s => r * u s)
    (fun _ s => ⟨c s, mem_nonZeroDivisors_of_ne_zero (hc0 s)⟩) fun r s => by
      show c s * r = r * u s * s
      rw [mul_assoc, hus, Subring.mem_center_iff.1 (hcC s) r]

end CentralMultiple

theorem one_add_smul_ne_zero {R E : Type} [CommRing R] [Nontrivial R] [AddCommGroup E] {ω : Rˣ}
    {B : LinearMap.BilinForm ℤ E} {e : E} (he : e ≠ 0) (c : R) :
    (1 : QuantumTorus R ω B) + algebraMap R _ c * QuantumTorus.monomial R ω B e ≠ 0 := by
  classical
  intro h
  have h1 : (1 : QuantumTorus R ω B) = QuantumTorus.basis ω B 0 := by
    rw [basis_eq, monomial_zero]
  have h2 : algebraMap R _ c * QuantumTorus.monomial R ω B e = c • QuantumTorus.basis ω B e := by
    rw [Algebra.smul_def, basis_eq]
  rw [h1, h2] at h
  have h0 := congrArg (fun x => (QuantumTorus.basis ω B).repr x 0) h
  simp only [map_add, Module.Basis.repr_self, map_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq, he, not_false_eq_true,
      Finsupp.single_eq_of_ne', add_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply,
      one_ne_zero] at h0

section Lift

variable {R A T : Type} [CommRing R] [Ring A] [Algebra R A] [Nontrivial A] [NoZeroDivisors A]
  [OreLocalization.OreSet (nonZeroDivisors A)] [DivisionRing T]

def liftFrac (f : A →+* T) (hf : Function.Injective f) :
    OreLocalization (nonZeroDivisors A) A →+* T :=
  OreLocalization.universalHom f
    { toFun := fun s => Units.mk0 (f ↑s) ((map_ne_zero_iff f hf).2 (nonZeroDivisors.coe_ne_zero s))
      map_one' := Units.ext (map_one f)
      map_mul' := fun s t => Units.ext (by
        simp only [Units.val_mul, Units.val_mk0, Submonoid.coe_mul, map_mul]) } fun _ => rfl

omit [NoZeroDivisors A] in
theorem liftFrac_numerator (f : A →+* T) (hf : Function.Injective f) (z : A) :
    liftFrac f hf (OreLocalization.numeratorRingHom z) = f z :=
  OreLocalization.universalHom_commutes _ _ _

def fracAlgHom {A' : Type} [Ring A'] [Algebra R A'] (F : SkewFractionField R A')
    (φ : A →ₐ[R] A') (hφ : Function.Injective φ) :
    (SkewFractionField.oreLocalization R A).K →ₐ[R] F.K :=
  { liftFrac (F.ι.toRingHom.comp φ.toRingHom) (F.injective.comp hφ) with
    commutes' := fun c => by
      show liftFrac _ _ (OreLocalization.numeratorRingHom (algebraMap R A c)) = _
      rw [liftFrac_numerator]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
          AlgHom.commutes] }

theorem fracAlgHom_ι {A' : Type} [Ring A'] [Algebra R A'] (F : SkewFractionField R A')
    (φ : A →ₐ[R] A') (hφ : Function.Injective φ) (z : A) :
    fracAlgHom F φ hφ ((SkewFractionField.oreLocalization R A).ι z) = F.ι (φ z) :=
  liftFrac_numerator (F.ι.toRingHom.comp φ.toRingHom) (F.injective.comp hφ) z

end Lift

def tI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem tI_pow_four : tI ^ 4 = 1 :=
  Units.ext (by simp only [tI, Units.val_pow_eq_pow_val, Units.val_mk0, Complex.I_pow_four,
      Units.val_one])

theorem dualD_unit (j : Feed Unit) (x : Unit) : j.integralLanglandsDual.d x = 1 := by
  cases x
  have h : Finset.univ.lcm j.d = j.d () := by
    rw [show (Finset.univ : Finset Unit) = {()} from rfl, Finset.lcm_singleton,
      Int.normalize_of_nonneg (j.d_pos ()).le]
  show Finset.univ.lcm j.d / j.d () = 1
  rw [h, Int.ediv_self (j.d_pos ()).ne']

def dMat : Unit ⊕ Unit → Unit ⊕ Unit → ℤ
  | .inl _, .inr _ => 1
  | .inr _, .inl _ => -1
  | _, _ => 0

theorem dForm_basis (j : Feed Unit) (x y : Unit ⊕ Unit) :
    j.doubleQuantumForm (j.toFeedLattice.doubleBasis x) (j.toFeedLattice.doubleBasis y) =
      dMat x y := by
  rcases x with ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | ⟨⟩ <;>
    simp only [Feed.doubleQuantumForm, dualD_unit, mul_one, Matrix.diagonal_neg, Int.reduceNeg,
        LinearMap.compl₁₂_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Module.Basis.repr_self, Finsupp.lcoeFun_apply, Matrix.toBilin'_apply, Fintype.sum_sum_type,
        Finset.univ_unique, PUnit.default_eq_unit, Finsupp.single_eq_same, Finset.sum_singleton,
        ne_eq, reduceCtorEq, not_false_eq_true, Finsupp.single_eq_of_ne, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, one_mul,
        ε_unit, Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply_eq, mul_neg, neg_zero, dMat,
        zero_add, Matrix.fromBlocks_apply₁₂, Finset.sum_const, Finset.card_singleton,
        Int.nsmul_eq_mul, Nat.cast_one, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul]

theorem dForm_compat {j j' : Feed Unit}
    (f : j'.toFeedLattice.DoubleLattice →ₗ[ℤ] j.toFeedLattice.DoubleLattice) (s : ℤ)
    (hs : s * s = 1)
    (hf : ∀ x, f (j'.toFeedLattice.doubleBasis x) = s • j.toFeedLattice.doubleBasis x)
    (a b : j'.toFeedLattice.DoubleLattice) :
    j.doubleQuantumForm (f a) (f b) = j'.doubleQuantumForm a b := by
  have h : j.doubleQuantumForm.compl₁₂ f f = j'.doubleQuantumForm :=
    LinearMap.BilinForm.ext_basis j'.toFeedLattice.doubleBasis fun x y => by
      simp only [LinearMap.compl₁₂_apply, hf, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
        dForm_basis]
      rw [← mul_assoc, hs, one_mul]
  exact LinearMap.congr_fun₂ h a b

instance (j : Feed Unit) : NoZeroDivisors (j.doubleQuantumTorus ℂ tI) :=
  noZeroDivisorsOfBasis j.toFeedLattice.doubleBasis

instance (j : Feed Unit) : Nontrivial (j.doubleQuantumTorus ℂ tI) :=
  nontrivialTorus

instance (j : Feed Unit) :
    Module.Finite (Subring.center (j.doubleQuantumTorus ℂ tI)) (j.doubleQuantumTorus ℂ tI) :=
  finiteCenter (doubleQuantumForm_skew j) tI_pow_four j.toFeedLattice.doubleBasis

instance (j : Feed Unit) : OreLocalization.OreSet (nonZeroDivisors (j.doubleQuantumTorus ℂ tI)) :=
  oreSetOfFiniteCenter

def dFracI (j : Feed Unit) : SkewFractionField ℂ (j.doubleQuantumTorus ℂ tI) :=
  SkewFractionField.oreLocalization ℂ _

def dMapI {j j' : Feed Unit}
    (f : j'.toFeedLattice.DoubleLattice ≃ₗ[ℤ] j.toFeedLattice.DoubleLattice) (s : ℤ)
    (hs : s * s = 1)
    (hf : ∀ x, f (j'.toFeedLattice.doubleBasis x) = s • j.toFeedLattice.doubleBasis x) :
    (dFracI j').K →ₐ[ℂ] (dFracI j).K :=
  fracAlgHom (dFracI j) (QuantumTorus.map f.toLinearMap.toAddMonoidHom fun a b =>
    congrArg (tI ^ ·) (dForm_compat f.toLinearMap s hs hf a b)) (map_injective _ _ f.injective)

theorem dMapI_ι {j j' : Feed Unit}
    (f : j'.toFeedLattice.DoubleLattice ≃ₗ[ℤ] j.toFeedLattice.DoubleLattice) (s : ℤ)
    (hs : s * s = 1)
    (hf : ∀ x, f (j'.toFeedLattice.doubleBasis x) = s • j.toFeedLattice.doubleBasis x)
    (v : j'.toFeedLattice.DoubleLattice) :
    dMapI f s hs hf ((dFracI j').ι (QuantumTorus.monomial ℂ tI _ v)) =
      (dFracI j).ι (QuantumTorus.monomial ℂ tI _ (f v)) :=
  (fracAlgHom_ι _ _ _ _).trans (congrArg _ (map_monomial _ _ _))

theorem basisChangeD_basis_unit (j : Feed Unit) (k : Unit) (x : Unit ⊕ Unit) :
    j.basisChangeD k ((j.mutate k).toFeedLattice.doubleBasis x) =
      (-1 : ℤ) • j.toFeedLattice.doubleBasis x := by
  cases k
  rcases x with ⟨⟩ | ⟨⟩
  · rw [basisChangeD_inl_unit, neg_one_smul]
  · rw [basisChangeD_inr_unit, neg_one_smul]

def dMutI (j : Feed Unit) (k : Unit) :
    Feed.QuantumDoubleMutation ℂ tI j k (dFracI j) (dFracI (j.mutate k)) where
  sharp := AlgEquiv.refl
  prime := dMapI (j.basisChangeD k) (-1) (by norm_num) (basisChangeD_basis_unit j k)
  prime_ι v := dMapI_ι _ _ _ _ v
  sharp_B a := by
    cases a; cases k
    rw [if_pos rfl]
    show (dFracI j).ι _ = _
    simp only [Fintype.sum_unique]
    rw [show j.ε () default = 0 from ε_unit j, zero_smul, add_zero]
    have hne : 1 + algebraMap ℂ (dFracI j).K ↑(tI ^ j.integralLanglandsDual.d ()) *
        (dFracI j).ι (j.doubleX ℂ tI ()) ≠ 0 := by
      have e : (dFracI j).ι (1 + algebraMap ℂ _ ↑(tI ^ j.integralLanglandsDual.d ()) *
          j.doubleX ℂ tI ()) = 1 + algebraMap ℂ (dFracI j).K ↑(tI ^ j.integralLanglandsDual.d ()) *
            (dFracI j).ι (j.doubleX ℂ tI ()) := by
        rw [map_add, map_mul, map_one, AlgHom.commutes]
      rw [← e]
      exact (map_ne_zero_iff _ (dFracI j).injective).2
        (one_add_smul_ne_zero (j.toFeedLattice.doubleBasis.ne_zero (.inl ())) _)
    exact (mul_inv_cancel_right₀ hne _).symm
  sharp_X a := by cases a; cases k; simp only [AlgEquiv.coe_refl, id_eq, quantumDilogRatio, ε_unit,
      Std.le_refl, ↓reduceIte, Units.val_zpow_eq_zpow_val, map_zpow₀, neg_zero, Int.toNat_zero,
      List.range_zero, List.map_nil, List.prod_nil, mul_one]

def dRelI (j : Feed Unit) (σ : Equiv.Perm Unit) : (dFracI (j.relabel σ)).K →ₐ[ℂ] (dFracI j).K :=
  dMapI ((j.relabel σ).toFeedLattice.doubleBasis.equiv j.toFeedLattice.doubleBasis
    (Equiv.sumCongr σ.symm σ.symm)) 1 (by norm_num) fun x => by
      rw [Module.Basis.equiv_apply, one_smul]
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl

def feedOne : Feed Unit where
  ε := 0
  d := fun _ => 1
  d_pos _ := one_pos
  skew _ _ := by norm_num


theorem tI_zpow_two : ((tI ^ (2 : ℤ) : ℂˣ) : ℂ) = -1 := by
  rw [zpow_two, Units.val_mul, tI, Units.val_mk0, Complex.I_mul_I]

theorem formalQ_zpow_ne_neg_one (n : ℤ) :
    ((QuantumTorus.formalQ ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ≠ -1 := by
  intro h
  let ev : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
  have h1 : Units.map ev.toMonoidHom QuantumTorus.formalQ = 1 := Units.ext (by
    simp only [RingHom.toMonoidHom_eq_coe, QuantumTorus.formalQ, Int.reduceNeg, Units.map_mk,
      MonoidHom.coe_coe, eval₂_T, zpow_ofNat, one_pow, Units.val_one, zpow_neg, inv_one, ev])
  have h2 := Units.coe_map ev.toMonoidHom (QuantumTorus.formalQ ^ n)
  rw [map_zpow, h1, one_zpow, Units.val_one, h] at h2
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_neg, map_one] at h2
  omega


theorem neg_one_mem_positivePart {E : Type} [AddCommGroup E] (B : LinearMap.BilinForm ℤ E) :
    (-1 : QuantumTorus ℂ tI B) ∈ QuantumTorus.positivePart ℂ tI B := by
  have h : algebraMap ℂ (QuantumTorus ℂ tI B) ↑(tI ^ (2 : ℤ)) = -1 := by
    rw [tI_zpow_two, map_neg, map_one]
  rw [← h]
  exact Subsemiring.subset_closure (Or.inr ⟨2, rfl⟩)


theorem neg_one_not_mem_positivePart_formal {E : Type} [AddCommGroup E]
    (B : LinearMap.BilinForm ℤ E) :
    (-1 : QuantumTorus ℤ[T;T⁻¹] QuantumTorus.formalQ B) ∉
      QuantumTorus.positivePart ℤ[T;T⁻¹] QuantumTorus.formalQ B := by
  let ev : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
  let _ : Algebra ℤ[T;T⁻¹] ℤ := ev.toAlgebra
  have hq : ∀ n : ℤ, algebraMap ℤ[T;T⁻¹] ℤ ↑(QuantumTorus.formalQ ^ n) = 1 := fun n => by
    have h1 : Units.map ev.toMonoidHom QuantumTorus.formalQ = 1 := Units.ext (by
      simp only [RingHom.toMonoidHom_eq_coe, QuantumTorus.formalQ, Int.reduceNeg, Units.map_mk,
        MonoidHom.coe_coe, eval₂_T, zpow_ofNat, one_pow, Units.val_one, zpow_neg, inv_one, ev])
    have := Units.coe_map ev.toMonoidHom (QuantumTorus.formalQ ^ n)
    rw [map_zpow, h1, one_zpow, Units.val_one] at this
    exact this.symm
  let φ : QuantumTorus ℤ[T;T⁻¹] QuantumTorus.formalQ B →ₐ[ℤ[T;T⁻¹]] ℤ :=
    RingQuot.liftAlgHom ℤ[T;T⁻¹] ⟨FreeAlgebra.lift ℤ[T;T⁻¹] fun _ => (1 : ℤ), by
      rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, hq, mul_one]
      · simp only [FreeAlgebra.lift_ι_apply, map_one]⟩
  have hsub : Set.range (QuantumTorus.monomial ℤ[T;T⁻¹] QuantumTorus.formalQ B) ∪
      Set.range (fun n : ℤ => algebraMap ℤ[T;T⁻¹] (QuantumTorus ℤ[T;T⁻¹] QuantumTorus.formalQ B)
        ↑(QuantumTorus.formalQ ^ n)) ⊆ ((⊥ : Subsemiring ℤ).comap φ.toRingHom : Set _) := by
    rintro _ (⟨a, rfl⟩ | ⟨n, rfl⟩)
    · change φ (QuantumTorus.monomial _ _ _ a) ∈ (⊥ : Subsemiring ℤ)
      rw [QuantumTorus.monomial, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      exact one_mem _
    · change φ (algebraMap _ _ _) ∈ (⊥ : Subsemiring ℤ)
      rw [AlgHom.commutes, hq]
      exact one_mem _
  intro h
  obtain ⟨n, hn⟩ := Subsemiring.mem_bot.1 (Subsemiring.closure_le.2 hsub h)
  have h1 : φ.toRingHom (-1) = -1 := by
    simp only [AlgHom.toRingHom_eq_coe, map_neg, map_one, Int.reduceNeg]
  omega

end ClusterAlgebra.PositiveWidening
