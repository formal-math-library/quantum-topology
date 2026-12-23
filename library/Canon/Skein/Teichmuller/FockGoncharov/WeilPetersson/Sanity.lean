import Canon.Skein.Teichmuller.FockGoncharov.WeilPetersson
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

noncomputable section

open AlgebraicGeometry CategoryTheory Order TensorProduct Additive AddCommGroup

universe u

namespace WeilPeterssonSanity

/-- `(𝟙_X)^* = id` on `Q(X)`. -/
theorem functionFieldPullback_one (X : Scheme.{u}) [IrreducibleSpace X] :
    (𝟙 X : X ⟶ X).functionFieldPullback.hom = RingHom.id X.functionField := by
  ext z
  simp only [Scheme.Hom.functionFieldPullback, Scheme.Hom.stalkMap_id]
  simp [TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl]

/-- The pullback along the identity automorphism fixes every function. -/
theorem functionFieldPullback_one_apply (X : Scheme.{u}) [IrreducibleSpace X] (g : Aut X)
    (hg : g = 1) (z : X.functionField) :
    (haveI := Iso.isIso_hom g; g.hom.functionFieldPullback.hom z) = z := by
  subst hg
  exact DFunLike.congr_fun (functionFieldPullback_one X) z

/-- A field endomorphism fixing every element acts trivially on `K₂`. -/
theorem milnorK2_map_eq_self {F : Type*} [Field F] (σ : F →+* F) (hσ : ∀ x, σ x = x)
    (w : MilnorK2 F) : MilnorK2.map σ w = w := by
  induction w using QuotientAddGroup.induction_on with
  | H t =>
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul a b =>
      have hu : ∀ c : Additive Fˣ, ofMul (Units.map (σ : F →* F) (toMul c)) = c :=
        fun c => congrArg ofMul (Units.ext (hσ _))
      show QuotientAddGroup.mk (ofMul (Units.map (σ : F →* F) (toMul a)) ⊗ₜ[ℤ]
        ofMul (Units.map (σ : F →* F) (toMul b))) = _
      rw [hu, hu]
    | add x y hx hy => rw [QuotientAddGroup.mk_add, map_add, hx, hy]

/-- A group endomorphism fixing every element acts trivially on `Λ²`. -/
theorem exteriorSquare_map_eq_self {A : Type*} [AddCommGroup A] (f : A →+ A) (hf : ∀ a, f a = a)
    (w : ExteriorSquare A) : ExteriorSquare.map f w = w := by
  induction w using QuotientAddGroup.induction_on with
  | H t =>
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul a b =>
      show QuotientAddGroup.mk (f a ⊗ₜ[ℤ] f b) = _
      rw [hf, hf]
    | add x y hx hy => rw [QuotientAddGroup.mk_add, map_add, hx, hy]

/-- A field endomorphism fixing every element acts trivially on `B₂`. -/
theorem blochGroup_map_eq_self {F : Type*} [Field F] (σ : F →+* F) (hσ : ∀ x, σ x = x)
    (w : BlochGroup F) : BlochGroup.map σ w = w := by
  induction w using QuotientAddGroup.induction_on with
  | H t =>
    induction t using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add f g hf hg => rw [QuotientAddGroup.mk_add, map_add, hf, hg]
    | single x n =>
      show QuotientAddGroup.mk (Finsupp.liftAddHom _ (Finsupp.single x n)) = _
      have hx : ((x : Fˣ) : F) ≠ 0 ∧ ((x : Fˣ) : F) ≠ 1 :=
        ⟨(x : Fˣ).ne_zero, fun e => x.2 (Units.ext e)⟩
      rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, hσ, BlochGroup.freeSymbol,
        dif_pos hx, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact congrArg _ (congrArg (Finsupp.single · n) (Subtype.ext (Units.mk0_val _ hx.1)))

/-- ... and so does its base change on `ℚ ⊗ B₂`. -/
theorem baseChange_blochGroup_map_eq_self {F : Type*} [Field F] (σ : F →+* F)
    (hσ : ∀ x, σ x = x) (v : ℚ ⊗[ℤ] BlochGroup F) :
    (AddMonoidHom.toIntLinearMap (BlochGroup.map σ)).baseChange ℚ v = v := by
  induction v using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul q w =>
    rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, blochGroup_map_eq_self σ hσ]
  | add x y hx hy => rw [map_add, hx, hy]

/-- `H²(X, ℚ_M(2)) → K₂(Q(X)) ⊗ ℚ` is injective (`ℚ` is flat over `ℤ`). -/
theorem toK2_injective (X : Scheme.{u}) [IsIntegral X]
    (hX : ∀ z : X, coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z)) :
    Function.Injective (Scheme.weightTwoMotivicH2Rat.toK2 X hX) := by
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  rw [Scheme.weightTwoMotivicH2Rat.toK2, LinearMap.baseChange_eq_ltensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) _ Subtype.val_injective

section Generic

variable {X : Scheme.{u}} [IsIntegral X]
  {hX : ∀ z : X, coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z)}
  {Γ : Type*} [Group Γ] {ρ : Γ →* Aut X} {ι : Type*} [Nonempty ι] {I : Type} [Fintype I]
  [DecidableEq I] {feed : ι → ClusterAlgebra.Feed I} {A : ι → I → X.functionFieldˣ}

omit [DecidableEq I] in
/-- Characterisation: the cluster coordinates pin `W` — two Weil–Petersson classes on the same
seeds are equal. -/
theorem weilPeterssonClass_toClass_eq (W W' : X.WeilPeterssonClass hX ρ feed A) :
    W.toClass = W'.toClass := by
  obtain ⟨t⟩ := ‹Nonempty ι›
  exact toK2_injective X hX ((W.toK2_eq t).trans (W'.toK2_eq t).symm)

omit [DecidableEq I] in
/-- Characterisation: the transition of the avatar from a seed to itself vanishes. -/
theorem WeilPeterssonAvatar.transition_self [IsNoetherian X] {C : X.WeightTwoMotivicComplex hX}
    [MulAction Γ ι] (𝒲 : X.WeilPeterssonAvatar hX ρ feed A C) (t : ι) :
    𝒲.transition t t = 0 :=
  add_left_cancel ((𝒲.transition_trans t t t).symm.trans (add_zero _).symm)

omit [DecidableEq I] in
/-- Characterisation: the transitions of the avatar are antisymmetric, `b_st = -b_ts`. -/
theorem WeilPeterssonAvatar.transition_symm [IsNoetherian X] {C : X.WeightTwoMotivicComplex hX}
    [MulAction Γ ι] (𝒲 : X.WeilPeterssonAvatar hX ρ feed A C) (s t : ι) :
    𝒲.transition s t = -𝒲.transition t s :=
  eq_neg_of_add_eq_zero_left ((𝒲.transition_trans s t s).symm.trans
    (WeilPeterssonAvatar.transition_self 𝒲 s))

end Generic

/-- `ℚ(x, y)`. -/
abbrev K : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The point `P = Spec ℚ(x, y)`. -/
abbrev P : Scheme.{0} := Spec (.of K)

/-- `ℚ(x, y) → Q(P)`, Mathlib's instance (not found through `.of`). -/
instance : Algebra K P.functionField := instAlgebraCarrierFunctionFieldSpec (.of K)

/-- `ℚ → ℚ(x, y) → Q(P)`. -/
instance : Algebra ℚ P.functionField :=
  ((algebraMap K P.functionField).comp (algebraMap ℚ K)).toAlgebra

/-- `P` has no point of codimension one. -/
instance : IsEmpty {z : P // coheight z = 1} :=
  ⟨fun z => by
    have : Subsingleton P := ⟨fun x y ↦ PrimeSpectrum.ext <| by
      have hx : x.asIdeal = ⊥ := by have := x.isPrime; exact Ideal.eq_bot_of_prime _
      have hy : y.asIdeal = ⊥ := by have := y.isPrime; exact Ideal.eq_bot_of_prime _
      rw [hx, hy]⟩
    have h0 : coheight z.1 = 0 := coheight_eq_zero.mpr fun y _ ↦ (Subsingleton.elim y z.1).le
    exact zero_ne_one (h0.symm.trans z.2)⟩

/-- The (vacuous) DVR hypothesis on `P`. -/
theorem hP : ∀ z : P, coheight z = 1 → IsDiscreteValuationRing (P.presheaf.stalk z) :=
  fun z h => isEmptyElim (⟨z, h⟩ : {z : P // coheight z = 1})

/-- The coordinates `x, y ∈ Q(P)ˣ`. -/
def coord (j : Fin 2) : P.functionFieldˣ :=
  Units.mk0 (algebraMap K P.functionField
      (algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X j)))
    ((map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ K)).2
      (MvPolynomial.X_ne_zero j)))

/-- The seed `ε = [[0, 1], [-1, 0]]`, `d = 1` (type `A₁ × A₁`-free rank two, `ε̃ = ε`). -/
def feed2 : ClusterAlgebra.Feed (Fin 2) where
  ε := !![0, 1; -1, 0]
  d := 1
  d_pos _ := one_pos
  skew a b := by fin_cases a <;> fin_cases b <;> decide

/-- The weight-two complex of `P`: no codimension-one or -two points, so `Res = div = 0`. -/
def trivialComplex : P.WeightTwoMotivicComplex hP where
  res := 0
  res_apply _ y := isEmptyElim y
  div := 0
  div_single y := isEmptyElim y
  div_single_of_not y := isEmptyElim y

section RankTwo

variable {X : Scheme.{u}} [IsIntegral X]
  {hX : ∀ z : X, coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z)}

/-- For the seed `ε = [[0, 1], [-1, 0]]`, `d = 1` in coordinates `(x, y)` (with `{x, y}`
regular), every Weil–Petersson class has `Ω = 2 d log x ∧ d log y` (`∑_{a,b} ε̃_ab`, both
orders). -/
theorem form_eq_rankTwo {Γ : Type*} [Group Γ] {ρ : Γ →* Aut X} (k : Type*) [Field k]
    [Algebra k X.functionField] [Algebra ℚ X.functionField] (x y : X.functionFieldˣ)
    (hw : feed2.weilPeterssonK2 ![x, y] ∈ X.weightTwoMotivicH2 hX)
    (W : X.WeilPeterssonClass hX ρ (fun _ : Unit => feed2) fun _ => ![x, y]) :
    W.form k = (2 : ℤ) • exteriorPower.ιMulti X.functionField 2
      ![KaehlerDifferential.dlog k _ (ofMul x), KaehlerDifferential.dlog k _ (ofMul y)] := by
  have hW : W.toClass = (1 : ℚ) ⊗ₜ[ℤ] ⟨_, hw⟩ :=
    toK2_injective X hX <| by
      rw [W.toK2_eq (), Scheme.weightTwoMotivicH2Rat.toK2, LinearMap.baseChange_tmul,
        AddMonoidHom.coe_toIntLinearMap, AddSubgroup.coe_subtype]
  have hreg : ∀ a b : Additive X.functionFieldˣ, MilnorK2.regulator k _ (MilnorK2.symbol a b) =
      exteriorPower.ιMulti X.functionField 2
        ![KaehlerDifferential.dlog k _ a, KaehlerDifferential.dlog k _ b] := fun _ _ => rfl
  have hswap : exteriorPower.ιMulti X.functionField 2
      ![KaehlerDifferential.dlog k _ (ofMul y), KaehlerDifferential.dlog k _ (ofMul x)] =
      -exteriorPower.ιMulti X.functionField 2
      ![KaehlerDifferential.dlog k _ (ofMul x), KaehlerDifferential.dlog k _ (ofMul y)] := by
    rw [← (exteriorPower.ιMulti X.functionField 2).map_swap _ (i := 0) (j := 1) (by decide)]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [Scheme.WeilPeterssonClass.form, hW, Scheme.weightTwoMotivicH2Rat.dlog,
    TensorProduct.liftAddHom_tmul]
  simp only [AddMonoidHom.mk'_apply, map_one, one_smul, Scheme.weightTwoMotivicH2.dlog,
    AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, ClusterAlgebra.Feed.weilPeterssonK2,
    Fin.sum_univ_two, ClusterAlgebra.Feed.twoFormCoeff, feed2, Pi.one_apply, one_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, zero_smul, zero_add, add_zero, neg_smul, map_add,
    map_neg, hreg, hswap, neg_neg]
  rw [two_smul]

variable [IsEmpty {z : X // coheight z = 1}]

/-- Non-vacuity: on a scheme without codimension-one points, with trivial `Γ`, every seed carries
a Weil–Petersson class. -/
theorem nonempty_weilPeterssonClass {I : Type} [Fintype I] [DecidableEq I]
    (i : ClusterAlgebra.Feed I) (a : I → X.functionFieldˣ) :
    Nonempty (X.WeilPeterssonClass hX (1 : Unit →* Aut X) (fun _ : Unit => i) fun _ => a) :=
  ⟨{ toClass := (1 : ℚ) ⊗ₜ[ℤ] ⟨_, AddMonoidHom.mem_ker.2 (funext fun y => isEmptyElim y)⟩
     mem_invariants := by
       simp only [Scheme.weightTwoMotivicH2Rat.invariants, Submodule.mem_iInf,
         LinearMap.mem_eqLocus, LinearMap.comp_apply]
       intro γ
       generalize Scheme.weightTwoMotivicH2Rat.toK2 X hX _ = v
       induction v using TensorProduct.induction_on with
       | zero => exact map_zero _
       | tmul q w =>
         rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
           milnorK2_map_eq_self _ (functionFieldPullback_one_apply X _ (MonoidHom.one_apply γ))]
       | add x y hx hy => rw [map_add, hx, hy]
     toK2_eq := fun _ => by
       rw [Scheme.weightTwoMotivicH2Rat.toK2, LinearMap.baseChange_tmul,
         AddMonoidHom.coe_toIntLinearMap, AddSubgroup.coe_subtype] }⟩

/-- Non-vacuity: on a scheme without codimension-one points, with trivial `Γ`, every seed carries
a motivic avatar (one seed, `b = 0`), for every weight-two complex `C`. -/
theorem nonempty_weilPeterssonAvatar [IsNoetherian X] (C : X.WeightTwoMotivicComplex hX)
    {I : Type} [Fintype I] [DecidableEq I] (i : ClusterAlgebra.Feed I)
    (a : I → X.functionFieldˣ) :
    Nonempty (X.WeilPeterssonAvatar hX (1 : Unit →* Aut X) (fun _ : Unit => i) (fun _ => a) C) :=
  ⟨{ transition := fun _ _ => 0
     d₂_lift := fun _ => by
       rw [Scheme.WeightTwoMotivicComplex.d₂, LinearMap.baseChange_tmul,
         AddMonoidHom.coe_toIntLinearMap, show C.res _ = 0 from DFinsupp.ext isEmptyElim,
         tmul_zero]
     d₁_transition := fun _ _ => by rw [map_zero, sub_self]
     transition_trans := fun _ _ _ => (add_zero 0).symm
     map_lift := fun γ t => by
       rw [exteriorSquare_map_eq_self _ fun b => congrArg ofMul (Units.ext
         (functionFieldPullback_one_apply X _ (MonoidHom.one_apply γ⁻¹)
           ((toMul b : X.functionFieldˣ) : _)))]
     map_transition := fun _ _ _ => (map_zero _).symm }⟩

end RankTwo

/-- Non-vacuity on a scheme: `Spec ℚ(x, y)` with the rank-two seed in `(x, y)` carries a
Weil–Petersson class. -/
theorem nonempty_weilPeterssonClass_spec : Nonempty (P.WeilPeterssonClass hP (1 : Unit →* Aut P)
    (fun _ : Unit => feed2) fun _ => ![coord 0, coord 1]) :=
  nonempty_weilPeterssonClass feed2 _

/-- Non-vacuity on a scheme: `Spec ℚ(x, y)` with the rank-two seed carries a motivic avatar. -/
theorem nonempty_weilPeterssonAvatar_spec : Nonempty (P.WeilPeterssonAvatar hP
    (1 : Unit →* Aut P) (fun _ : Unit => feed2) (fun _ => ![coord 0, coord 1]) trivialComplex) :=
  nonempty_weilPeterssonAvatar trivialComplex feed2 _

/-- `ℚ[x, y] → ℚ(x, y) → Q(P)`. -/
instance : Algebra (MvPolynomial (Fin 2) ℚ) P.functionField :=
  ((algebraMap K P.functionField).comp (algebraMap (MvPolynomial (Fin 2) ℚ) K)).toAlgebra

instance : IsScalarTower (MvPolynomial (Fin 2) ℚ) K P.functionField :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) P.functionField :=
  IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ _)
    ((algebraMap (MvPolynomial (Fin 2) ℚ) P.functionField).comp (algebraMap ℚ _))) x

/-- `ℚ(x, y) → Q(P)` is an isomorphism. -/
theorem algebraMap_bijective : Function.Bijective (algebraMap K P.functionField) := by
  refine ⟨(algebraMap K P.functionField).injective, fun z => ?_⟩
  have : IsFractionRing K P.functionField := functionField_isFractionRing_of_affine (.of K)
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors K) z
  exact ⟨a / s, by rw [map_div₀]; exact (IsFractionRing.mk'_eq_div _).symm⟩

instance : IsFractionRing (MvPolynomial (Fin 2) ℚ) P.functionField :=
  IsLocalization.isLocalization_of_algEquiv _
    (AlgEquiv.ofBijective (IsScalarTower.toAlgHom _ K P.functionField) algebraMap_bijective)

/-- The basis `dx, dy` of `Ω_{Q(P)/ℚ}`, from Mathlib's basis of `Ω_{ℚ[x, y]/ℚ}`. -/
def omegaBasis : Module.Basis (Fin 2) P.functionField Ω[P.functionField⁄ℚ] :=
  (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2)).ofIsLocalizedModule P.functionField
    (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
    (KaehlerDifferential.map ℚ ℚ (MvPolynomial (Fin 2) ℚ) P.functionField)

theorem omegaBasis_apply (j : Fin 2) :
    omegaBasis j = KaehlerDifferential.D ℚ P.functionField (coord j : P.functionField) := by
  rw [omegaBasis, Module.Basis.ofIsLocalizedModule_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D]
  rfl

/-- `d log xⱼ = xⱼ⁻¹ dxⱼ`. -/
theorem repr_dlog_coord (i j : Fin 2) :
    omegaBasis.repr (KaehlerDifferential.dlog ℚ _ (ofMul (coord j))) i =
      if i = j then (coord j : P.functionField)⁻¹ else 0 := by
  rw [KaehlerDifferential.dlog, AddMonoidHom.mk'_apply, toMul_ofMul, ← omegaBasis_apply,
    map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs with h h' h' <;> simp_all [eq_comm]

section Pairing

variable {F : Type*} [Field F] [Algebra ℚ F] (b : Module.Basis (Fin 2) F Ω[F⁄ℚ])

/-- The functional `⋀² Ω_{F/ℚ} → F`, `ω ∧ ω' ↦ det` in the basis `b`. -/
def detForm : ⋀[F]^2 Ω[F⁄ℚ] →ₗ[F] F :=
  exteriorPower.alternatingMapLinearEquiv b.det

theorem detForm_ιMulti (u v : Ω[F⁄ℚ]) :
    detForm b (exteriorPower.ιMulti F 2 ![u, v]) =
      b.repr u 0 * b.repr v 1 - b.repr v 0 * b.repr u 1 := by
  rw [detForm, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_apply,
    Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply]

/-- The `j`-th coordinate of `d log f` in the basis `b`. -/
def dlogCoord (j : Fin 2) : Additive Fˣ →+ F :=
  (b.coord j).toAddMonoidHom.comp (KaehlerDifferential.dlog ℚ F)

/-- `(f, g) ↦ c₀(f) c₁(g) - c₁(f) c₀(g)`, `cⱼ = dlogCoord b j`: biadditive and alternating. -/
def jacobianPairing : Additive Fˣ →+ Additive Fˣ →+ F :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
      (fun c => dlogCoord b 0 a * dlogCoord b 1 c - dlogCoord b 1 a * dlogCoord b 0 c)
      fun c c' => by simp only [map_add]; ring)
    fun a a' => AddMonoidHom.ext fun c => by
      simp only [map_add, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]; ring

/-- The functional `Λ² F* → F`, `f ∧ g ↦ c₀(f) c₁(g) - c₁(f) c₀(g)`. -/
def wedgePairing : ExteriorSquare (Additive Fˣ) →+ F :=
  QuotientAddGroup.lift _ (TensorProduct.liftAddHom (jacobianPairing b) fun r a c => by
      show dlogCoord b 0 (r • a) * dlogCoord b 1 c - dlogCoord b 1 (r • a) * dlogCoord b 0 c =
        dlogCoord b 0 a * dlogCoord b 1 (r • c) - dlogCoord b 1 a * dlogCoord b 0 (r • c)
      simp only [map_zsmul, zsmul_eq_mul]; ring) <|
    (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨a, c, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, liftAddHom_tmul, jacobianPairing,
        AddMonoidHom.mk'_apply]
      ring

theorem wedgePairing_wedge (a c : Additive Fˣ) :
    wedgePairing b (ExteriorSquare.wedge a c) =
      dlogCoord b 0 a * dlogCoord b 1 c - dlogCoord b 1 a * dlogCoord b 0 c := by
  show QuotientAddGroup.lift _ _ _ (QuotientAddGroup.mk (a ⊗ₜ c)) = _
  rw [QuotientAddGroup.lift_mk, liftAddHom_tmul]
  rfl

end Pairing

/-- `d log x ∧ d log y = (xy)⁻¹ dx ∧ dy`. -/
theorem detForm_dlog : detForm omegaBasis (exteriorPower.ιMulti P.functionField 2
    ![KaehlerDifferential.dlog ℚ _ (ofMul (coord 0)),
      KaehlerDifferential.dlog ℚ _ (ofMul (coord 1))]) =
      ((coord 0 : P.functionField) * coord 1)⁻¹ := by
  rw [detForm_ιMulti]
  simp [repr_dlog_coord, mul_comm]

theorem two_ne_zero' : (2 : P.functionField) ≠ 0 := by
  rw [← map_ofNat (algebraMap ℚ P.functionField) 2]
  exact (map_ne_zero _).2 two_ne_zero

theorem dlogCoord_coord (i j : Fin 2) :
    dlogCoord omegaBasis i (ofMul (coord j)) =
      if i = j then (coord j : P.functionField)⁻¹ else 0 := by
  rw [dlogCoord, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
    repr_dlog_coord]

section RankTwoAlgebra

variable {F : Type*} [Field F]

theorem weilPeterssonK2_rankTwo (A : Fin 2 → Fˣ) : feed2.weilPeterssonK2 A =
    MilnorK2.symbol (ofMul (A 0)) (ofMul (A 1)) - MilnorK2.symbol (ofMul (A 1)) (ofMul (A 0)) := by
  simp only [ClusterAlgebra.Feed.weilPeterssonK2, Fin.sum_univ_two,
    ClusterAlgebra.Feed.twoFormCoeff, feed2, Pi.one_apply, one_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, zero_smul, zero_add, add_zero, neg_smul, one_smul, sub_eq_add_neg]

theorem weilPeterssonWedge_rankTwo (A : Fin 2 → Fˣ) : feed2.weilPeterssonWedge A =
    ExteriorSquare.wedge (ofMul (A 0)) (ofMul (A 1)) -
      ExteriorSquare.wedge (ofMul (A 1)) (ofMul (A 0)) := by
  simp only [ClusterAlgebra.Feed.weilPeterssonWedge, Fin.sum_univ_two,
    ClusterAlgebra.Feed.twoFormCoeff, feed2, Pi.one_apply, one_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, zero_smul, zero_add, add_zero, neg_smul, one_smul, sub_eq_add_neg]

theorem ofMul_neg_eq (b : Fˣ) : ofMul (-b) = ofMul (-1 : Fˣ) + ofMul b := by
  rw [← ofMul_mul, neg_one_mul]

theorem ofMul_neg_one_add_self : ofMul (-1 : Fˣ) + ofMul (-1) = 0 := by
  rw [← ofMul_mul]; simp only [mul_neg, mul_one, neg_neg, ofMul_one]

theorem wedge_add_wedge_swap (x y : Additive Fˣ) :
    ExteriorSquare.wedge x y + ExteriorSquare.wedge y x = 0 := by
  show QuotientAddGroup.mk' _ (x ⊗ₜ y) + QuotientAddGroup.mk' _ (y ⊗ₜ x) = 0
  rw [← map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨x, y, rfl⟩

theorem preDelta_freeSymbol_eq (x : F) (h0 : x ≠ 0) (h1 : 1 - x ≠ 0) :
    BlochGroup.preDelta (BlochGroup.freeSymbol x) =
      ExteriorSquare.wedge (ofMul (Units.mk0 (1 - x) h1)) (ofMul (Units.mk0 x h0)) := by
  have hx1 : x ≠ 1 := fun e => h1 (by rw [e, sub_self])
  rw [BlochGroup.freeSymbol, dif_pos ⟨h0, hx1⟩, BlochGroup.preDelta,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul,
    dif_pos (by exact ⟨h0, h1⟩)]
  rfl

/-- FG §14 in `Λ² ⊗ ℚ`: under the mutation `(a, b) ↦ (b, (1 + b)/a)` of the rank-two seed,
`W` changes by `δ` of `-2 {-b}₂`. -/
theorem wedge_mutation (A A' : Fin 2 → Fˣ) (hc : (1 : F) + A 1 ≠ 0) (h0 : A' 0 = A 1)
    (h1 : (A' 1 : F) = (1 + A 1) / A 0) :
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge A' - (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge A =
      (-2 : ℚ) • TensorProduct.comm ℤ _ ℚ (BlochGroup.delta (BlochGroup.symbol (-(A 1 : F)))) := by
  set c := Units.mk0 _ hc
  set m := ofMul (-1 : Fˣ)
  have hb : ofMul (A' 1) = ofMul c - ofMul (A 0) := by
    rw [← ofMul_div]
    exact congrArg ofMul (Units.ext (by rw [h1, Units.val_div_eq_div_val, Units.val_mk0]))
  have hw : ∀ h h', ExteriorSquare.wedge (ofMul (Units.mk0 (1 - -(A 1 : F)) h))
      (ofMul (Units.mk0 (-(A 1 : F)) h')) =
      ExteriorSquare.wedge (ofMul c) m + ExteriorSquare.wedge (ofMul c) (ofMul (A 1)) := by
    intro h h'
    rw [← map_add, ← ofMul_neg_eq]
    congr 2 <;> exact Units.ext (by simp [c])
  have e2 : ExteriorSquare.wedge (ofMul c) m + ExteriorSquare.wedge (ofMul c) m = 0 := by
    rw [← map_add, ofMul_neg_one_add_self, map_zero]
  rw [show BlochGroup.delta (BlochGroup.symbol (-(A 1 : F))) =
      BlochGroup.preDelta (BlochGroup.freeSymbol (-(A 1 : F))) ⊗ₜ 1 from rfl,
    preDelta_freeSymbol_eq _ (neg_ne_zero.2 (A 1).ne_zero) (by rwa [sub_neg_eq_add]), hw,
    comm_tmul, TensorProduct.smul_tmul',
    show (-2 : ℚ) • (1 : ℚ) = ((-2 : ℤ) • (1 : ℚ)) by norm_num, TensorProduct.smul_tmul,
    weilPeterssonWedge_rankTwo, weilPeterssonWedge_rankTwo, h0, hb]
  simp only [map_sub, AddMonoidHom.sub_apply]
  rw [← tmul_sub]
  congr 1
  rw [eq_neg_of_add_eq_zero_left (wedge_add_wedge_swap (ofMul (A 1)) (ofMul c))]
  have : (-2 : ℤ) • (ExteriorSquare.wedge (ofMul c) m +
      ExteriorSquare.wedge (ofMul c) (ofMul (A 1))) =
      -(ExteriorSquare.wedge (ofMul c) m + ExteriorSquare.wedge (ofMul c) m) +
        (-2 : ℤ) • ExteriorSquare.wedge (ofMul c) (ofMul (A 1)) := by abel
  rw [this, e2]
  abel

/-- `wedge_mutation` for the seeds `(a, b)` and `(b, b')`, `b' = (1 + b)/a`. -/
theorem wedge_mutation_pair (a b b' : Fˣ) (hc : (1 : F) + b ≠ 0) (h1 : (b' : F) = (1 + b) / a) :
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge ![b, b'] -
        (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge ![a, b] =
      (-2 : ℚ) • TensorProduct.comm ℤ _ ℚ (BlochGroup.delta (BlochGroup.symbol (-(b : F)))) :=
  wedge_mutation ![a, b] ![b, b'] hc rfl h1

theorem milnorK2_map_rankTwo (σ : F →+* F) (A : Fin 2 → Fˣ) :
    MilnorK2.map σ (feed2.weilPeterssonK2 A) =
      feed2.weilPeterssonK2 (fun j => Units.map (σ : F →* F) (A j)) := by
  rw [weilPeterssonK2_rankTwo, weilPeterssonK2_rankTwo, map_sub]
  rfl

theorem exteriorSquare_map_rankTwo (σ : F →+* F) (A : Fin 2 → Fˣ) :
    ExteriorSquare.map (Units.map (σ : F →* F)).toAdditive (feed2.weilPeterssonWedge A) =
      feed2.weilPeterssonWedge (fun j => Units.map (σ : F →* F) (A j)) := by
  rw [weilPeterssonWedge_rankTwo, weilPeterssonWedge_rankTwo, map_sub]
  rfl

end RankTwoAlgebra

/-- A field endomorphism swapping the coordinates sends the rank-two class `{x, y} - {y, x}` to
its negative in `K₂ ⊗ ℚ`. -/
theorem milnorK2_swap (σ : P.functionField →+* P.functionField)
    (hσ : ∀ j, σ (coord j) = coord (Equiv.swap 0 1 j)) :
    (AddMonoidHom.toIntLinearMap (MilnorK2.map σ)).baseChange ℚ
      ((1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 ![coord 0, coord 1]) =
      -((1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 ![coord 0, coord 1]) := by
  have hu : ∀ j, Units.map (σ : P.functionField →* P.functionField) (coord j) =
      coord (Equiv.swap 0 1 j) := fun j => Units.ext (hσ j)
  have e : feed2.weilPeterssonK2 (fun j => Units.map (σ : P.functionField →* P.functionField)
      (![coord 0, coord 1] j)) = -feed2.weilPeterssonK2 ![coord 0, coord 1] := by
    simp only [weilPeterssonK2_rankTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hu, Equiv.swap_apply_left, Equiv.swap_apply_right, neg_sub]
  rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, milnorK2_map_rankTwo, e,
    tmul_neg]

/-- ... and the seed component `x ∧ y - y ∧ x` to its negative in `Λ² ⊗ ℚ`. -/
theorem exteriorSquare_swap (σ : P.functionField →+* P.functionField)
    (hσ : ∀ j, σ (coord j) = coord (Equiv.swap 0 1 j)) :
    (1 : ℚ) ⊗ₜ[ℤ] ExteriorSquare.map (Units.map (σ : P.functionField →* P.functionField)).toAdditive
      (feed2.weilPeterssonWedge ![coord 0, coord 1]) =
      -((1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge ![coord 0, coord 1]) := by
  have hu : ∀ j, Units.map (σ : P.functionField →* P.functionField) (coord j) =
      coord (Equiv.swap 0 1 j) := fun j => Units.ext (hσ j)
  have e : feed2.weilPeterssonWedge (fun j => Units.map (σ : P.functionField →* P.functionField)
      (![coord 0, coord 1] j)) = -feed2.weilPeterssonWedge ![coord 0, coord 1] := by
    simp only [weilPeterssonWedge_rankTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hu, Equiv.swap_apply_left, Equiv.swap_apply_right, neg_sub]
  rw [exteriorSquare_map_rankTwo, e, tmul_neg]

/-- `W = x ∧ y - y ∧ x` pairs to `2 / xy`. -/
theorem wedgePairing_rankTwo :
    wedgePairing omegaBasis (feed2.weilPeterssonWedge ![coord 0, coord 1]) =
      2 * ((coord 0 : P.functionField) * coord 1)⁻¹ := by
  simp only [weilPeterssonWedge_rankTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, AddMonoidHom.map_sub, wedgePairing_wedge, dlogCoord_coord]
  norm_num
  ring

/-- `v = -v` forces `v = 0` in a `ℚ`-module. -/
theorem eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℚ M] {v : M} (h : v = -v) :
    v = 0 := by
  have h2 : (2 : ℚ) • v = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel v
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The swap `x ↔ y` of `ℚ(x, y)`. -/
def swapK : K ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv
    (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv

theorem swapK_X (j : Fin 2) :
    swapK (algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X j)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X (Equiv.swap 0 1 j)) := by
  rw [swapK, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

theorem swapK_symm_X (j : Fin 2) :
    swapK.symm (algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X j)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X (Equiv.swap 0 1 j)) := by
  rw [RingEquiv.symm_apply_eq, swapK_X, Equiv.swap_apply_self]

/-- The automorphism `Spec (x ↔ y)` of `P`. -/
def swapIso : P ≅ P where
  hom := Spec.map (CommRingCat.ofHom swapK.toRingHom)
  inv := Spec.map (CommRingCat.ofHom swapK.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    convert Spec.map_id (CommRingCat.of K)
    ext a
    exact swapK.apply_symm_apply a
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    convert Spec.map_id (CommRingCat.of K)
    ext a
    exact swapK.symm_apply_apply a

/-- `Spec (x ↔ y)` as an element of `Aut P`. -/
def swapAut : Aut P := swapIso

/-- `(Spec φ)^* = φ` on `ℚ(x, y) ⊆ Q(P)`. -/
theorem functionFieldPullback_spec (f : P ⟶ P) [IsOpenImmersion f] (φ : K →+* K)
    (hf : f = Spec.map (CommRingCat.ofHom φ)) (a : K) :
    f.functionFieldPullback.hom (algebraMap K P.functionField a) =
      algebraMap K P.functionField (φ a) := by
  subst hf
  unfold Scheme.Hom.functionFieldPullback
  rw [RingHom.algebraMap_toAlgebra]
  erw [← CommRingCat.comp_apply]
  erw [StructureSheaf.toStalk_stalkSpecializes_assoc]
  erw [stalkMap_toStalk]
  · rfl
  · exact specializes_of_eq (genericPoint_eq_of_isOpenImmersion _)

/-- Exclusion (exercises `mem_invariants`): with `Γ = Aut P`, which contains the swap `x ↔ y`,
the rank-two seed in `(x, y)` carries no Weil–Petersson class on `Spec ℚ(x, y)`: the swap sends
`W` to `-W`, while `Ω = 2 d log x ∧ d log y ≠ 0`. -/
theorem isEmpty_weilPeterssonClass_swap :
    IsEmpty (P.WeilPeterssonClass hP (MonoidHom.id (Aut P)) (fun _ : Unit => feed2)
      fun _ => ![coord 0, coord 1]) := by
  refine ⟨fun W => ?_⟩
  have hinv := W.mem_invariants
  simp only [Scheme.weightTwoMotivicH2Rat.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.comp_apply] at hinv
  have h := hinv swapAut
  rw [W.toK2_eq (), milnorK2_swap _ fun j => ?_] at h
  · have h0 : W.toClass = 0 := by
      apply toK2_injective P hP
      exact ((W.toK2_eq ()).trans (eq_zero_of_eq_neg h.symm)).trans (LinearMap.map_zero _).symm
    have hw : feed2.weilPeterssonK2 ![coord 0, coord 1] ∈ P.weightTwoMotivicH2 hP :=
      AddMonoidHom.mem_ker.2 (funext fun y => isEmptyElim y)
    have hf := form_eq_rankTwo ℚ (coord 0) (coord 1) hw W
    simp only [Scheme.WeilPeterssonClass.form, h0, map_zero] at hf
    have h2 := congrArg (detForm omegaBasis) hf
    simp only [LinearMap.map_zero, map_zsmul, detForm_dlog, zsmul_eq_mul, Int.cast_ofNat] at h2
    exact mul_ne_zero two_ne_zero' (inv_ne_zero (mul_ne_zero (coord 0).ne_zero
      (coord 1).ne_zero)) h2.symm
  · exact (functionFieldPullback_spec swapIso.hom swapK.toRingHom rfl _).trans
      (congrArg _ (swapK_X j))

/-- Exclusion (exercises `map_lift`): with `Γ = Aut P` acting trivially on a single seed, the
rank-two seed in `(x, y)` carries no motivic avatar: the swap sends `W_t` to `-W_t` in `Λ² ⊗ ℚ`,
and `W_t ≠ 0` there (its image under `f ∧ g ↦ (∂₀f ∂₁g - ∂₁f ∂₀g) / fg` is `2 / xy`). -/
theorem isEmpty_weilPeterssonAvatar_swap :
    IsEmpty (P.WeilPeterssonAvatar hP (MonoidHom.id (Aut P)) (fun _ : Unit => feed2)
      (fun _ => ![coord 0, coord 1]) trivialComplex) := by
  refine ⟨fun 𝒲 => ?_⟩
  have h := 𝒲.map_lift swapAut ()
  beta_reduce at h
  rw [exteriorSquare_swap _ fun j => ?_] at h
  · have h0 : LinearMap.liftBaseChange ℚ (AddMonoidHom.toIntLinearMap (wedgePairing omegaBasis))
        ((1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge ![coord 0, coord 1]) = 0 := by
      rw [eq_zero_of_eq_neg h]; exact LinearMap.map_zero _
    simp only [LinearMap.liftBaseChange_tmul, one_smul, AddMonoidHom.coe_toIntLinearMap,
      wedgePairing_rankTwo] at h0
    exact mul_ne_zero two_ne_zero' (inv_ne_zero (mul_ne_zero (coord 0).ne_zero
      (coord 1).ne_zero)) h0
  · exact (functionFieldPullback_spec swapIso.inv swapK.symm.toRingHom rfl _).trans
      (congrArg _ (swapK_symm_X j))

theorem one_add_coord_ne_zero : (1 : P.functionField) + (coord 1 : P.functionField) ≠ 0 := by
  have : (1 + (coord 1 : P.functionField)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) P.functionField (1 + MvPolynomial.X 1) := by
    rw [map_add, map_one]; rfl
  rw [this, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  intro h
  simpa using congrArg (MvPolynomial.eval 0) h

/-- The coordinate `(1 + y)/x` of the mutated seed. -/
def mutCoord : P.functionFieldˣ :=
  Units.mk0 (1 + (coord 1 : P.functionField)) one_add_coord_ne_zero / coord 0

theorem mutCoord_val : ((mutCoord : P.functionFieldˣ) : P.functionField) =
    (1 + (coord 1 : P.functionField)) / coord 0 := by
  simp only [mutCoord, Units.val_div_eq_div_val, Units.val_mk0]

section Mutation

attribute [local irreducible] coord mutCoord

/-- The seeds: the rank-two seed in `(x, y)` and its mutation in `(y, (1 + y)/x)`. -/
def mutSeeds : Fin 2 → Fin 2 → P.functionFieldˣ := ![![coord 0, coord 1], ![coord 1, mutCoord]]

/-- The cochain `c₀ = 0`, `c₁ = -2 ⊗ {-y}₂`, whose differences are the transitions. -/
def mutCochain : Fin 2 → ℚ ⊗[ℤ] BlochGroup P.functionField :=
  ![0, (-2 : ℚ) ⊗ₜ[ℤ] BlochGroup.symbol (-((coord 1 : P.functionFieldˣ) : P.functionField))]

theorem mutCochain_one : mutCochain 1 =
    (-2 : ℚ) ⊗ₜ[ℤ] BlochGroup.symbol (-((coord 1 : P.functionFieldˣ) : P.functionField)) := by
  simp only [mutCochain, Matrix.cons_val_one, Matrix.cons_val_fin_one]

theorem d₁_mutCochain_one : Scheme.WeightTwoMotivicComplex.d₁ (X := P) (mutCochain 1) =
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge ![coord 1, mutCoord] -
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge ![coord 0, coord 1] := by
  refine Eq.trans ?_ (wedge_mutation_pair (coord 0) (coord 1) mutCoord one_add_coord_ne_zero
    mutCoord_val).symm
  simp only [mutCochain_one, Scheme.WeightTwoMotivicComplex.d₁, LinearMap.liftBaseChange_tmul]
  rfl

theorem d₁_mutCochain (t : Fin 2) :
    Scheme.WeightTwoMotivicComplex.d₁ (X := P) (mutCochain t) =
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (mutSeeds t) -
        (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (mutSeeds 0) := by
  fin_cases t
  · exact (LinearMap.map_zero _).trans (sub_self _).symm
  · exact d₁_mutCochain_one

/-- Two-seed proposition (exercises `d₁_transition` and its sign): on `Spec ℚ(x, y)`, the rank-two
seed in `(x, y)` and its mutation in `(y, (1 + y)/x)` carry a motivic avatar whose transition from
the first seed to the second is `-2 ⊗ {-y}₂` (FG §14: `δ b_st = W_t - W_s`). -/
theorem exists_weilPeterssonAvatar_mutation :
    ∃ 𝒲 : P.WeilPeterssonAvatar hP (1 : Unit →* Aut P) (fun _ : Fin 2 => feed2) mutSeeds
      trivialComplex,
      𝒲.transition 0 1 =
        (-2 : ℚ) ⊗ₜ[ℤ] BlochGroup.symbol (-((coord 1 : P.functionFieldˣ) : P.functionField)) :=
  ⟨{ transition := fun s t => mutCochain t - mutCochain s
     d₂_lift := fun _ => by
       rw [Scheme.WeightTwoMotivicComplex.d₂, LinearMap.baseChange_tmul,
         AddMonoidHom.coe_toIntLinearMap,
         show trivialComplex.res _ = 0 from DFinsupp.ext isEmptyElim, tmul_zero]
     d₁_transition := fun s t => by
       simp only [LinearMap.map_sub, d₁_mutCochain]
       abel
     transition_trans := fun _ _ _ => by abel
     map_lift := fun γ t => by
       rw [exteriorSquare_map_eq_self _ fun b => congrArg ofMul (Units.ext
         (functionFieldPullback_one_apply P _ (MonoidHom.one_apply γ⁻¹)
           ((toMul b : P.functionFieldˣ) : _)))]
       rfl
     map_transition := fun γ s t => by
       rw [baseChange_blochGroup_map_eq_self _
         (functionFieldPullback_one_apply P _ (MonoidHom.one_apply γ⁻¹))]
       rfl }, sub_zero _⟩

end Mutation

end WeilPeterssonSanity

namespace WeilPeterssonSanity.Pentagon

/-- `x, y ∈ ℚ(x, y)`. -/
abbrev gen (j : Fin 2) : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X j)

theorem algebraMap_ne_zero {p : MvPolynomial (Fin 2) ℚ} (hp : MvPolynomial.eval 0 p ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℚ) K p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ K)).2 fun h => hp (by rw [h, map_zero])

theorem gen_ne_zero (j : Fin 2) : gen j ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ K)).2 (MvPolynomial.X_ne_zero j)

theorem one_add_gen_ne_zero (j : Fin 2) : 1 + gen j ≠ 0 := by
  have := algebraMap_ne_zero (p := 1 + MvPolynomial.X j) (by simp)
  simpa using this

theorem one_add_gen_add_gen_ne_zero : 1 + gen 0 + gen 1 ≠ 0 := by
  have := algebraMap_ne_zero (p := 1 + MvPolynomial.X 0 + MvPolynomial.X 1) (by simp)
  simpa using this

/-- `x, y` are algebraically independent in `ℚ(x, y)`. -/
theorem algebraicIndependent_gen : AlgebraicIndependent ℚ gen :=
  (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) K) (IsFractionRing.injective _ K)

/-- The Lyness images `y, (1 + y)/x`. -/
abbrev lynessImage : Fin 2 → K := ![gen 1, (1 + gen 1) / gen 0]

/-- `{j : Fin 2 // j ≠ 1} = {0}`. -/
instance uniqueNeOne : Unique {j : Fin 2 // j ≠ 1} where
  default := ⟨0, zero_ne_one⟩
  uniq := fun ⟨j, hj⟩ => Subtype.ext (by fin_cases j; rfl; exact (hj rfl).elim)

theorem algebraicIndependent_lynessImage : AlgebraicIndependent ℚ lynessImage := by
  have himg : ∀ f : Fin 2 → K, f '' {(0 : Fin 2)}ᶜ = {f 1} ∧ f '' {(1 : Fin 2)}ᶜ = {f 0} := by
    intro f
    constructor <;> ext z <;> simp [Fin.exists_fin_two, eq_comm]
  have h0 := (AlgebraicIndependent.iff_transcendental_adjoin_image (i := 0)).1
    algebraicIndependent_gen
  rw [(himg gen).1] at h0
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image (i := 1), (himg _).2]
  refine ⟨?_, ?_⟩
  · rw [algebraicIndependent_unique_type_iff]
    show Transcendental ℚ (gen 1)
    exact algebraicIndependent_gen.transcendental 1
  · intro halg
    apply h0.2
    set A := Algebra.adjoin ℚ {gen 1}
    have h1 : IsAlgebraic A ((1 + gen 1) / gen 0 * gen 0) := by
      rw [div_mul_cancel₀ _ (gen_ne_zero 0)]
      exact isAlgebraic_algebraMap (⟨1 + gen 1, A.add_mem A.one_mem
        (Algebra.subset_adjoin rfl)⟩ : A)
    exact halg.of_mul (mem_nonZeroDivisors_of_ne_zero
      (div_ne_zero (one_add_gen_ne_zero 1) (gen_ne_zero 0))) h1

theorem lynessImage_injective :
    Function.Injective (MvPolynomial.aeval (R := ℚ) lynessImage).toRingHom :=
  algebraicIndependent_lynessImage

/-- The Lyness map `(x, y) ↦ (y, (1 + y)/x)` on `ℚ(x, y)`: the mutation of the `A₂` seed
followed by the swap of its two vertices. -/
def lynessHom : K →+* K :=
  IsFractionRing.lift (A := MvPolynomial (Fin 2) ℚ) (K := K) lynessImage_injective

theorem lynessHom_gen (j : Fin 2) : lynessHom (gen j) = lynessImage j := by
  exact (IsFractionRing.lift_algebraMap lynessImage_injective _).trans
    (MvPolynomial.aeval_X _ _)

theorem lynessHom_gen0 : lynessHom (gen 0) = gen 1 := lynessHom_gen 0

theorem lynessHom_gen1 : lynessHom (gen 1) = (1 + gen 1) / gen 0 := lynessHom_gen 1

/-- The Lyness map has order five: the five seeds of `A₂` form a pentagon. -/
theorem lynessHom_five (a : K) :
    lynessHom (lynessHom (lynessHom (lynessHom (lynessHom a)))) = a := by
  have hx := gen_ne_zero 0
  have hy := gen_ne_zero 1
  have h1y := one_add_gen_ne_zero 1
  have h1x := one_add_gen_ne_zero 0
  have h1xy := one_add_gen_add_gen_ne_zero
  have hz : lynessHom ((1 + gen 1) / gen 0) = (1 + gen 0 + gen 1) / (gen 0 * gen 1) := by
    rw [map_div₀, map_add, map_one, lynessHom_gen0, lynessHom_gen1]
    field_simp
    try ring
  have hw : lynessHom ((1 + gen 0 + gen 1) / (gen 0 * gen 1)) = (1 + gen 0) / gen 1 := by
    rw [map_div₀, map_add, map_add, map_one, map_mul, lynessHom_gen0, lynessHom_gen1]
    field_simp
    try ring
  have hv : lynessHom ((1 + gen 0) / gen 1) = gen 0 := by
    rw [map_div₀, map_add, map_one, lynessHom_gen0, lynessHom_gen1]
    field_simp
    try ring
  have key : (lynessHom.comp (lynessHom.comp (lynessHom.comp (lynessHom.comp lynessHom)))) =
      RingHom.id K := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) ?_
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, eq_ratCast, map_ratCast]
    · fin_cases j
      · show lynessHom (lynessHom (lynessHom (lynessHom (lynessHom (gen 0))))) = gen 0
        rw [lynessHom_gen0, lynessHom_gen1, hz, hw, hv]
      · show lynessHom (lynessHom (lynessHom (lynessHom (lynessHom (gen 1))))) = gen 1
        rw [lynessHom_gen1, hz, hw, hv, lynessHom_gen0]
  exact congrArg (fun f : K →+* K => f a) key

/-- The Lyness automorphism of `ℚ(x, y)`. -/
def lyness : K ≃+* K :=
  RingEquiv.ofRingHom lynessHom (lynessHom.comp (lynessHom.comp (lynessHom.comp lynessHom)))
    (RingHom.ext lynessHom_five) (RingHom.ext lynessHom_five)

theorem lyness_apply (a : K) : lyness a = lynessHom a := rfl

/-- The automorphism `Spec e` of `P = Spec ℚ(x, y)` (so that `(Spec e)^* = e` on `ℚ(x, y)`). -/
def specIso (e : K ≃+* K) : P ≅ P where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    convert Spec.map_id (CommRingCat.of K)
    ext a
    exact e.apply_symm_apply a
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    convert Spec.map_id (CommRingCat.of K)
    ext a
    exact e.symm_apply_apply a

/-- `Spec e` as an element of `Aut P`. -/
def specAut (e : K ≃+* K) : Aut P := specIso e

/-- `(Spec e)^* = e` on `ℚ(x, y) ⊆ Q(P)`. -/
theorem functionFieldPullback_specIso (e : K ≃+* K) (a : K) :
    (specIso e).hom.functionFieldPullback.hom (algebraMap K P.functionField a) =
      algebraMap K P.functionField (e a) := by
  unfold Scheme.Hom.functionFieldPullback
  rw [RingHom.algebraMap_toAlgebra]
  erw [← CommRingCat.comp_apply]
  erw [StructureSheaf.toStalk_stalkSpecializes_assoc]
  erw [stalkMap_toStalk]
  · rfl
  · exact specializes_of_eq (genericPoint_eq_of_isOpenImmersion _)

/-- A commutative group acting on `ℚ(x, y)` acts on `P` by `γ ↦ Spec (φ γ)`. -/
def specAction {Γ : Type*} [CommGroup Γ] (φ : Γ →* RingAut K) : Γ →* Aut P where
  toFun γ := specAut (φ γ)
  map_one' := by
    refine Iso.ext ?_
    show Spec.map (CommRingCat.ofHom (φ 1).toRingHom) = 𝟙 P
    rw [map_one]
    exact Spec.map_id (CommRingCat.of K)
  map_mul' γ δ := by
    refine Iso.ext ?_
    rw [Aut.Aut_mul_def]
    show Spec.map (CommRingCat.ofHom (φ (γ * δ)).toRingHom) =
      Spec.map (CommRingCat.ofHom (φ δ).toRingHom) ≫ Spec.map (CommRingCat.ofHom (φ γ).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, mul_comm, map_mul]
    rfl

theorem functionFieldPullback_specAction {Γ : Type*} [CommGroup Γ] (φ : Γ →* RingAut K) (γ : Γ)
    (a : K) : (haveI := Iso.isIso_hom (specAction φ γ)
      (specAction φ γ).hom.functionFieldPullback.hom) (algebraMap K P.functionField a) =
      algebraMap K P.functionField (φ γ a) :=
  functionFieldPullback_specIso (φ γ) a

theorem lyness_pow_five : lyness ^ 5 = 1 :=
  RingEquiv.ext fun a => lynessHom_five a

/-- `ℤ/5` acting on `ℚ(x, y)` through the Lyness automorphism (the cluster modular group of the
pentagon, FG's `Γ_S` for the disc with five marked points). -/
def lynessZMod : Multiplicative (ZMod 5) →* RingAut K where
  toFun γ := lyness ^ (Multiplicative.toAdd γ).val
  map_one' := by simp
  map_mul' γ δ := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (_ + _) 5]
    rw [pow_add, pow_mul, lyness_pow_five, one_pow, mul_one]

/-- `ℤ` acting on `ℚ(x, y)` by `n ↦ lyness^{-n}` (so that `γ` pushes seeds forward). -/
def lynessInt : Multiplicative ℤ →* RingAut K := zpowersHom (RingAut K) lyness⁻¹

theorem symbol_steinberg {F : Type*} [Field F] (x : Fˣ) (h : (1 : F) - x ≠ 0) :
    MilnorK2.symbol (ofMul (Units.mk0 (1 - (x : F)) h)) (ofMul x) = 0 := by
  show QuotientAddGroup.mk _ = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨x, h, rfl⟩

theorem ofMul_neg {F : Type*} [Field F] (b : Fˣ) : ofMul (-b) = ofMul (-1 : Fˣ) + ofMul b := by
  rw [← ofMul_mul, neg_one_mul]

theorem ofMul_neg_one_two {F : Type*} [Field F] : ofMul (-1 : Fˣ) + ofMul (-1) = 0 := by
  rw [← ofMul_mul]; simp only [mul_neg, mul_one, neg_neg, ofMul_one]

/-- The seed `(a', b') = (b, (1 + b)/a)` obtained from `(a, b)` by the Lyness step. -/
theorem ofMul_lyness {F : Type*} [Field F] {a b b' : Fˣ} (hc : (1 : F) + b ≠ 0)
    (h1 : (b' : F) = (1 + b) / a) : ofMul b' = ofMul (Units.mk0 _ hc) - ofMul a := by
  rw [← ofMul_div]
  exact congrArg ofMul (Units.ext (by rw [h1, Units.val_div_eq_div_val, Units.val_mk0]))

theorem wedge_add_wedge {F : Type*} [Field F] (x y : Additive Fˣ) :
    ExteriorSquare.wedge x y + ExteriorSquare.wedge y x = 0 := by
  show QuotientAddGroup.mk' _ (x ⊗ₜ y) + QuotientAddGroup.mk' _ (y ⊗ₜ x) = 0
  rw [← map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨x, y, rfl⟩

theorem delta_symbol {F : Type*} [Field F] (x : F) :
    BlochGroup.delta (BlochGroup.symbol x) = BlochGroup.preDelta (BlochGroup.freeSymbol x) ⊗ₜ 1 :=
  rfl

theorem preDelta_freeSymbol {F : Type*} [Field F] (x : F) (h0 : x ≠ 0) (h1 : 1 - x ≠ 0) :
    BlochGroup.preDelta (BlochGroup.freeSymbol x) =
      ExteriorSquare.wedge (ofMul (Units.mk0 (1 - x) h1)) (ofMul (Units.mk0 x h0)) := by
  have hx1 : x ≠ 1 := fun e => h1 (by rw [e, sub_self])
  rw [BlochGroup.freeSymbol, dif_pos ⟨h0, hx1⟩, BlochGroup.preDelta,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul,
    dif_pos (by exact ⟨h0, h1⟩)]
  rfl

/-- The cluster coordinates `(xₙ, xₙ₊₁) = lynessⁿ (x, y)` of the `n`-th seed,
`xₙ₋₁xₙ₊₁ = 1 + xₙ`. -/
def lcoord (n : ℤ) (j : Fin 2) : P.functionFieldˣ :=
  Units.mk0 (algebraMap K P.functionField ((lyness ^ n) (gen j)))
    ((map_ne_zero _).2 ((map_ne_zero _).2 (gen_ne_zero j)))

theorem lcoord_val (n : ℤ) (j : Fin 2) :
    (lcoord n j : P.functionField) = algebraMap K P.functionField ((lyness ^ n) (gen j)) := rfl

theorem lcoord_succ0 (n : ℤ) : lcoord (n + 1) 0 = lcoord n 1 := Units.ext <| by
  rw [lcoord_val, lcoord_val, zpow_add_one, RingAut.mul_apply, lyness_apply,
    lynessHom_gen0]

theorem lcoord_succ1 (n : ℤ) :
    (lcoord (n + 1) 1 : P.functionField) = (1 + lcoord n 1) / lcoord n 0 := by
  rw [lcoord_val, lcoord_val, lcoord_val, zpow_add_one, RingAut.mul_apply, lyness_apply,
    lynessHom_gen1, map_div₀, map_add, map_one, map_div₀, map_add, map_one]

theorem one_add_lcoord (n : ℤ) : (1 : P.functionField) + lcoord n 1 ≠ 0 := by
  have := (map_ne_zero (algebraMap K P.functionField)).2
    ((map_ne_zero (lyness ^ n)).2 (one_add_gen_ne_zero 1))
  rwa [map_add, map_one, map_add, map_one] at this

theorem pull_lcoord {Γ : Type*} [CommGroup Γ] (φ : Γ →* RingAut K) (γ : Γ) (n : ℤ) (j : Fin 2) :
    ((Units.map ((haveI := Iso.isIso_hom (specAction φ γ)
      (specAction φ γ).hom.functionFieldPullback.hom) : P.functionField →* P.functionField)
      (lcoord n j) : P.functionFieldˣ) : P.functionField) =
      algebraMap K P.functionField (φ γ ((lyness ^ n) (gen j))) :=
  functionFieldPullback_specAction φ γ _

theorem pull_lcoord_zmod (γ : Multiplicative (ZMod 5)) (n : ℤ) (j : Fin 2) :
    Units.map ((haveI := Iso.isIso_hom (specAction lynessZMod γ)
      (specAction lynessZMod γ).hom.functionFieldPullback.hom) :
      P.functionField →* P.functionField) (lcoord n j) =
      lcoord ((Multiplicative.toAdd γ).val + n) j := Units.ext <| by
  rw [pull_lcoord, lcoord_val, zpow_add, RingAut.mul_apply, zpow_natCast]
  rfl

theorem pull_lcoord_int (γ : Multiplicative ℤ) (n : ℤ) (j : Fin 2) :
    Units.map ((haveI := Iso.isIso_hom (specAction lynessInt γ⁻¹)
      (specAction lynessInt γ⁻¹).hom.functionFieldPullback.hom) :
      P.functionField →* P.functionField) (lcoord n j) =
      lcoord (Multiplicative.toAdd γ + n) j := Units.ext <| by
  rw [pull_lcoord, lcoord_val, zpow_add, RingAut.mul_apply, lynessInt, zpowersHom_apply, toAdd_inv,
    inv_zpow', neg_neg]

/-- Partial sums over `ℤ`: `zsum β (n + 1) = zsum β n + β n`, `zsum β 0 = 0`. -/
def zsum {M : Type*} [AddCommGroup M] (β : ℤ → M) : ℤ → M
  | (n : ℕ) => ∑ k ∈ Finset.range n, β k
  | Int.negSucc n => -∑ k ∈ Finset.range (n + 1), β (-((k + 1 : ℕ) : ℤ))

theorem zsum_succ {M : Type*} [AddCommGroup M] (β : ℤ → M) (n : ℤ) :
    zsum β (n + 1) = zsum β n + β n := by
  rcases n with n | n
  · show zsum β ((n + 1 : ℕ) : ℤ) = zsum β (n : ℕ) + β n
    simp only [zsum, Finset.sum_range_succ]
  · rcases n with _ | n
    · show zsum β ((0 : ℕ) : ℤ) = -∑ k ∈ Finset.range 1, β (-((k + 1 : ℕ) : ℤ)) + β (-1)
      simp [zsum]
    · show zsum β (Int.negSucc n) = zsum β (Int.negSucc (n + 1)) + β (-((n + 2 : ℕ) : ℤ))
      simp only [zsum, Finset.sum_range_succ]
      abel

theorem zsum_pred {M : Type*} [AddCommGroup M] (β : ℤ → M) (n : ℤ) :
    zsum β (n - 1) = zsum β n - β (n - 1) := by
  rw [eq_sub_iff_add_eq, ← zsum_succ, sub_add_cancel]

theorem zsum_shift_gen {M : Type*} [AddCommGroup M] (β : ℤ → M) (L : M →+ M) (m : ℤ)
    (hL : ∀ k, L (β k) = β (m + k)) (k : ℤ) : zsum β (m + k) - zsum β m = L (zsum β k) := by
  induction k using Int.induction_on with
  | zero => rw [add_zero, sub_self]; exact (map_zero _).symm
  | succ k ih => rw [← add_assoc, zsum_succ, zsum_succ, map_add, ← ih, hL]; abel
  | pred k ih =>
    rw [← add_sub_assoc, zsum_pred, zsum_pred, map_sub, ← ih, hL, add_sub_assoc]
    abel

section Step

variable {F : Type*} [Field F]

theorem weilPeterssonK2_feed2 (A : Fin 2 → Fˣ) : feed2.weilPeterssonK2 A =
    MilnorK2.symbol (ofMul (A 0)) (ofMul (A 1)) - MilnorK2.symbol (ofMul (A 1)) (ofMul (A 0)) := by
  simp only [ClusterAlgebra.Feed.weilPeterssonK2, Fin.sum_univ_two,
    ClusterAlgebra.Feed.twoFormCoeff, feed2, Pi.one_apply, one_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, zero_smul, zero_add, add_zero, neg_smul, one_smul, sub_eq_add_neg]

theorem weilPeterssonWedge_feed2 (A : Fin 2 → Fˣ) : feed2.weilPeterssonWedge A =
    ExteriorSquare.wedge (ofMul (A 0)) (ofMul (A 1)) -
      ExteriorSquare.wedge (ofMul (A 1)) (ofMul (A 0)) := by
  simp only [ClusterAlgebra.Feed.weilPeterssonWedge, Fin.sum_univ_two,
    ClusterAlgebra.Feed.twoFormCoeff, feed2, Pi.one_apply, one_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, zero_smul, zero_add, add_zero, neg_smul, one_smul, sub_eq_add_neg]

/-- FG (1.29) in `K₂ ⊗ ℚ`: the class `∑ ε̃_ab {A_a, A_b}` does not change under the step. -/
theorem k2_step (A A' : Fin 2 → Fˣ) (hc : (1 : F) + A 1 ≠ 0) (h0 : A' 0 = A 1)
    (h1 : (A' 1 : F) = (1 + A 1) / A 0) :
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 A' = (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 A := by
  set c := Units.mk0 _ hc
  set m := ofMul (-1 : Fˣ)
  have s1 : MilnorK2.symbol (ofMul c) m + MilnorK2.symbol (ofMul c) (ofMul (A 1)) = 0 := by
    rw [← map_add, ← ofMul_neg]
    have : c = Units.mk0 (1 - ((-A 1 : Fˣ) : F)) (by simpa using hc) :=
      Units.ext (by simp [c])
    rw [this]
    exact symbol_steinberg _ _
  have s2 : MilnorK2.symbol m (ofMul c) + MilnorK2.symbol (ofMul (A 1)) (ofMul c) = 0 := by
    rw [← AddMonoidHom.add_apply, ← map_add, ← ofMul_neg]
    have h' : (1 : F) - c ≠ 0 := by simp [c]
    have : -A 1 = Units.mk0 (1 - (c : F)) h' := Units.ext (by simp [c])
    rw [this]
    exact symbol_steinberg _ _
  have hm1 : MilnorK2.symbol (ofMul c) m + MilnorK2.symbol (ofMul c) m = 0 := by
    rw [← map_add, ofMul_neg_one_two, map_zero]
  have hm2 : MilnorK2.symbol m (ofMul c) + MilnorK2.symbol m (ofMul c) = 0 := by
    rw [← AddMonoidHom.add_apply, ← map_add, ofMul_neg_one_two, map_zero, AddMonoidHom.zero_apply]
  have hD : (2 : ℤ) • (MilnorK2.symbol (ofMul (A 1)) (ofMul c) -
      MilnorK2.symbol (ofMul c) (ofMul (A 1))) = 0 := by
    rw [two_zsmul]
    have e : ∀ X Y Smc Scm : MilnorK2 F, (X - Y) + (X - Y) = (Smc + X) + (Smc + X) - (Scm + Y) -
        (Scm + Y) - (Smc + Smc) + (Scm + Scm) := fun _ _ _ _ => by abel
    rw [e _ _ (MilnorK2.symbol m (ofMul c)) (MilnorK2.symbol (ofMul c) m), s2, s1, hm2, hm1]
    simp
  rw [weilPeterssonK2_feed2, weilPeterssonK2_feed2, h0, ofMul_lyness hc h1]
  simp only [map_sub, AddMonoidHom.sub_apply]
  rw [← sub_eq_zero, ← tmul_sub]
  have : MilnorK2.symbol (ofMul (A 1)) (ofMul c) - MilnorK2.symbol (ofMul (A 1)) (ofMul (A 0)) -
      (MilnorK2.symbol (ofMul c) (ofMul (A 1)) - MilnorK2.symbol (ofMul (A 0)) (ofMul (A 1))) -
      (MilnorK2.symbol (ofMul (A 0)) (ofMul (A 1)) - MilnorK2.symbol (ofMul (A 1)) (ofMul (A 0)))
      = MilnorK2.symbol (ofMul (A 1)) (ofMul c) - MilnorK2.symbol (ofMul c) (ofMul (A 1)) := by
    abel
  rw [this, show (1 : ℚ) = (2 : ℤ) • (1 / 2 : ℚ) by norm_num, TensorProduct.smul_tmul, hD,
    tmul_zero]

/-- FG §14 in `Λ² ⊗ ℚ`: under the step, `W` changes by `δ` of `-2 {-b}₂`. -/
theorem wedge_step (A A' : Fin 2 → Fˣ) (hc : (1 : F) + A 1 ≠ 0) (h0 : A' 0 = A 1)
    (h1 : (A' 1 : F) = (1 + A 1) / A 0) :
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge A' - (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge A =
      (-2 : ℚ) • TensorProduct.comm ℤ _ ℚ (BlochGroup.delta (BlochGroup.symbol (-(A 1 : F)))) := by
  set c := Units.mk0 _ hc
  set m := ofMul (-1 : Fˣ)
  have hw : ∀ h h', ExteriorSquare.wedge (ofMul (Units.mk0 (1 - -(A 1 : F)) h))
      (ofMul (Units.mk0 (-(A 1 : F)) h')) =
      ExteriorSquare.wedge (ofMul c) m + ExteriorSquare.wedge (ofMul c) (ofMul (A 1)) := by
    intro h h'
    rw [← map_add, ← ofMul_neg]
    congr 2 <;> exact Units.ext (by simp [c])
  have e2 : ExteriorSquare.wedge (ofMul c) m + ExteriorSquare.wedge (ofMul c) m = 0 := by
    rw [← map_add, ofMul_neg_one_two, map_zero]
  rw [delta_symbol, preDelta_freeSymbol _ (neg_ne_zero.2 (A 1).ne_zero)
    (by rwa [sub_neg_eq_add]), hw, comm_tmul, TensorProduct.smul_tmul',
    show (-2 : ℚ) • (1 : ℚ) = ((-2 : ℤ) • (1 : ℚ)) by norm_num, TensorProduct.smul_tmul,
    weilPeterssonWedge_feed2, weilPeterssonWedge_feed2, h0, ofMul_lyness hc h1]
  simp only [map_sub, AddMonoidHom.sub_apply]
  rw [← tmul_sub]
  congr 1
  rw [eq_neg_of_add_eq_zero_left (wedge_add_wedge (ofMul (A 1)) (ofMul c))]
  have : (-2 : ℤ) • (ExteriorSquare.wedge (ofMul c) m +
      ExteriorSquare.wedge (ofMul c) (ofMul (A 1))) =
      -(ExteriorSquare.wedge (ofMul c) m + ExteriorSquare.wedge (ofMul c) m) +
        (-2 : ℤ) • ExteriorSquare.wedge (ofMul c) (ofMul (A 1)) := by abel
  rw [this, e2]
  abel

/-- `σ_* {x}₂ = {σ x}₂`. -/
theorem blochGroup_map_symbol {F' : Type*} [Field F'] (σ : F →+* F') (x : F) :
    BlochGroup.map σ (BlochGroup.symbol x) = BlochGroup.symbol (σ x) := by
  show QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  congr 1
  by_cases hy : x ≠ 0 ∧ x ≠ 1
  · rw [BlochGroup.freeSymbol, dif_pos hy, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
      one_zsmul]
    rfl
  · have h' : ¬(σ x ≠ 0 ∧ σ x ≠ 1) := fun h => hy
      ⟨fun e => h.1 (by rw [e, map_zero]), fun e => h.2 (by rw [e, map_one])⟩
    rw [BlochGroup.freeSymbol, dif_neg hy, map_zero, BlochGroup.freeSymbol, dif_neg h']

theorem milnorK2_map_feed2 (σ : F →+* F) (A : Fin 2 → Fˣ) :
    MilnorK2.map σ (feed2.weilPeterssonK2 A) =
      feed2.weilPeterssonK2 (fun j => Units.map (σ : F →* F) (A j)) := by
  rw [weilPeterssonK2_feed2, weilPeterssonK2_feed2, map_sub]
  rfl

theorem exteriorSquare_map_feed2 (σ : F →+* F) (A : Fin 2 → Fˣ) :
    ExteriorSquare.map (Units.map (σ : F →* F)).toAdditive (feed2.weilPeterssonWedge A) =
      feed2.weilPeterssonWedge (fun j => Units.map (σ : F →* F) (A j)) := by
  rw [weilPeterssonWedge_feed2, weilPeterssonWedge_feed2, map_sub]
  rfl

end Step

/-- The class `∑ ε̃ {A_a, A_b}` in `K₂ ⊗ ℚ` is the same in all seeds. -/
theorem k2_lcoord (n : ℤ) : (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 (lcoord n) =
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 (lcoord 0) := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    exact (k2_step _ _ (one_add_lcoord k) (lcoord_succ0 k) (lcoord_succ1 k)).trans ih
  | pred k ih =>
    have h := k2_step _ _ (one_add_lcoord (-(k : ℤ) - 1)) (lcoord_succ0 _) (lcoord_succ1 _)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

/-- `W₀ = {x, y} - {y, x} ∈ K₂(Q(P))` lies in `H²(P, ℤ_M(2))` (no codimension-one points). -/
def classZero : P.weightTwoMotivicH2 hP :=
  ⟨feed2.weilPeterssonK2 (lcoord 0), AddMonoidHom.mem_ker.2 (funext fun y => isEmptyElim y)⟩

theorem toK2_tmul {X : Scheme.{0}} [IsIntegral X]
    {hX : ∀ z : X, coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z)}
    (w : X.weightTwoMotivicH2 hX) :
    Scheme.weightTwoMotivicH2Rat.toK2 X hX ((1 : ℚ) ⊗ₜ[ℤ] w) =
      (1 : ℚ) ⊗ₜ[ℤ] (w : MilnorK2 X.functionField) := by
  rw [Scheme.weightTwoMotivicH2Rat.toK2, LinearMap.baseChange_tmul,
    AddMonoidHom.coe_toIntLinearMap, AddSubgroup.coe_subtype]

theorem toK2_classZero : Scheme.weightTwoMotivicH2Rat.toK2 P hP ((1 : ℚ) ⊗ₜ[ℤ] classZero) =
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 (lcoord 0) :=
  toK2_tmul classZero

theorem pentagon_invariant (γ : Multiplicative (ZMod 5)) :
    (1 : ℚ) ⊗ₜ[ℤ] MilnorK2.map (haveI := Iso.isIso_hom (specAction lynessZMod γ)
      (specAction lynessZMod γ).hom.functionFieldPullback.hom)
      (feed2.weilPeterssonK2 (lcoord 0)) = (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 (lcoord 0) := by
  rw [milnorK2_map_feed2, funext fun j => pull_lcoord_zmod γ 0 j]
  exact k2_lcoord _

theorem pentagon_mem_invariants : (1 : ℚ) ⊗ₜ[ℤ] classZero ∈
    Scheme.weightTwoMotivicH2Rat.invariants P hP (specAction lynessZMod) := by
  simp only [Scheme.weightTwoMotivicH2Rat.invariants, Submodule.mem_iInf,
    LinearMap.mem_eqLocus, LinearMap.comp_apply]
  intro γ
  rw [toK2_classZero, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap]
  exact pentagon_invariant γ

theorem pentagon_toK2_eq (t : Multiplicative (ZMod 5)) :
    Scheme.weightTwoMotivicH2Rat.toK2 P hP ((1 : ℚ) ⊗ₜ[ℤ] classZero) =
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 (lcoord ((Multiplicative.toAdd t).val : ℤ)) := by
  rw [toK2_classZero]
  exact (k2_lcoord _).symm

section Seq

variable {F : Type*} [Field F] (c : ℤ → Fin 2 → Fˣ)

/-- `b_k = -2 ⊗ {-xₖ₊₁}₂`, the transition across the `k`-th mutation. -/
def blochSeq (k : ℤ) : ℚ ⊗[ℤ] BlochGroup F := (-2 : ℚ) ⊗ₜ[ℤ] BlochGroup.symbol (-(c k 1 : F))

/-- `δ ⊗ ℚ` on `ℚ ⊗ B₂(F)`. -/
abbrev deltaRat : ℚ ⊗[ℤ] BlochGroup F →ₗ[ℚ] ℚ ⊗[ℤ] ExteriorSquare (Additive Fˣ) :=
  LinearMap.liftBaseChange ℚ
    ((TensorProduct.comm ℤ _ ℚ).toLinearMap ∘ₗ (BlochGroup.delta (F := F)).toIntLinearMap)

variable {c} (h1 : ∀ n, (1 : F) + c n 1 ≠ 0) (h0 : ∀ n, c (n + 1) 0 = c n 1)
  (hs : ∀ n, (c (n + 1) 1 : F) = (1 + c n 1) / c n 0)
include h1 h0 hs

theorem deltaRat_blochSeq (k : ℤ) : deltaRat (blochSeq c k) =
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c (k + 1)) -
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c k) := by
  rw [deltaRat, blochSeq, LinearMap.liftBaseChange_tmul]
  exact (wedge_step _ _ (h1 k) (h0 k) (hs k)).symm

theorem deltaRat_zsum (n : ℤ) : deltaRat (zsum (blochSeq c) n) =
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c n) -
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c 0) := by
  induction n using Int.induction_on with
  | zero => rw [sub_self]; exact map_zero _
  | succ k ih => rw [zsum_succ, map_add, ih, deltaRat_blochSeq h1 h0 hs]; abel
  | pred k ih =>
    rw [zsum_pred, map_sub, ih, deltaRat_blochSeq h1 h0 hs, sub_add_cancel]
    abel

theorem deltaRat_zsum_sub (s t : ℤ) :
    deltaRat (zsum (blochSeq c) t - zsum (blochSeq c) s) =
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c t) -
        (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c s) := by
  rw [map_sub, deltaRat_zsum h1 h0 hs, deltaRat_zsum h1 h0 hs]
  abel

end Seq

/-- `b_k` for the pentagon. -/
abbrev bloch (k : ℤ) : ℚ ⊗[ℤ] BlochGroup P.functionField := blochSeq lcoord k

/-- `γ` acting on `ℚ ⊗ B₂(Q(P))` by `(ρ γ⁻¹)^*`. -/
abbrev blochAct (γ : Multiplicative ℤ) :
    ℚ ⊗[ℤ] BlochGroup P.functionField →ₗ[ℚ] ℚ ⊗[ℤ] BlochGroup P.functionField :=
  (AddMonoidHom.toIntLinearMap
    (BlochGroup.map (haveI := Iso.isIso_hom (specAction lynessInt γ⁻¹)
      (specAction lynessInt γ⁻¹).hom.functionFieldPullback.hom))).baseChange ℚ

theorem blochAct_bloch (γ : Multiplicative ℤ) (k : ℤ) :
    blochAct γ (bloch k) = bloch (Multiplicative.toAdd γ + k) := by
  rw [blochAct, bloch, bloch, blochSeq, blochSeq, LinearMap.baseChange_tmul,
    AddMonoidHom.coe_toIntLinearMap,
    blochGroup_map_symbol, map_neg, ← congrArg Units.val (pull_lcoord_int γ k 1), Units.coe_map]
  rfl

theorem zsum_shift (γ : Multiplicative ℤ) (k : ℤ) :
    zsum bloch (Multiplicative.toAdd γ + k) - zsum bloch (Multiplicative.toAdd γ) =
      blochAct γ (zsum bloch k) :=
  zsum_shift_gen bloch (blochAct γ).toAddMonoidHom _ (blochAct_bloch γ) k

theorem avatar_d₂_lift (t : Multiplicative ℤ) :
    trivialComplex.d₂ ((1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (lcoord (Multiplicative.toAdd t))) =
      0 := by
  rw [Scheme.WeightTwoMotivicComplex.d₂, LinearMap.baseChange_tmul,
    AddMonoidHom.coe_toIntLinearMap, show trivialComplex.res _ = 0 from DFinsupp.ext isEmptyElim,
    tmul_zero]

theorem avatar_d₁_transition (s t : Multiplicative ℤ) :
    Scheme.WeightTwoMotivicComplex.d₁ (X := P)
      (zsum bloch (Multiplicative.toAdd t) - zsum bloch (Multiplicative.toAdd s)) =
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (lcoord (Multiplicative.toAdd t)) -
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (lcoord (Multiplicative.toAdd s)) :=
  deltaRat_zsum_sub one_add_lcoord lcoord_succ0 lcoord_succ1 _ _

theorem avatar_map_lift (γ t : Multiplicative ℤ) :
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (lcoord (Multiplicative.toAdd (γ • t))) =
      (1 : ℚ) ⊗ₜ[ℤ] ExteriorSquare.map (Units.map
        ((haveI := Iso.isIso_hom (specAction lynessInt γ⁻¹)
          (specAction lynessInt γ⁻¹).hom.functionFieldPullback.hom) :
          P.functionField →* P.functionField)).toAdditive
        (feed2.weilPeterssonWedge (lcoord (Multiplicative.toAdd t))) := by
  rw [exteriorSquare_map_feed2, funext fun j => pull_lcoord_int γ _ j, smul_eq_mul, toAdd_mul]

theorem avatar_map_transition (γ s t : Multiplicative ℤ) :
    zsum bloch (Multiplicative.toAdd (γ • t)) - zsum bloch (Multiplicative.toAdd (γ • s)) =
      blochAct γ (zsum bloch (Multiplicative.toAdd t) - zsum bloch (Multiplicative.toAdd s)) := by
  rw [map_sub, ← zsum_shift, ← zsum_shift, smul_eq_mul, smul_eq_mul, toAdd_mul, toAdd_mul]
  abel

end WeilPeterssonSanity.Pentagon

namespace WeilPeterssonSanity

open Pentagon

/-- The Weil–Petersson class of the pentagon (FG §14, (1.29)), a copy of the witness module's
`weilPeterssonClassPentagon`. `X = Spec ℚ(x, y)`, the generic point of the `A₂` cluster variety
`A_{SL₂, Ŝ}` of the disc with five marked points; the seeds (triangulations of the pentagon)
`t ∈ ℤ/5` with coordinates `(xₜ, xₜ₊₁)`, `xₜ₋₁xₜ₊₁ = 1 + xₜ`, exchange matrix `[[0, 1], [-1, 0]]`;
`Γ_S = ℤ/5` acting by the Lyness (cluster modular) automorphism `(x, y) ↦ (y, (1 + y)/x)`;
`W = 1 ⊗ ({x, y} - {y, x})`.
Catalogue: qt-def-weil-petersson-form. -/
def weilPeterssonClass_prepWitness : P.WeilPeterssonClass hP (specAction lynessZMod)
    (fun _ : Multiplicative (ZMod 5) => feed2)
    (fun t => lcoord ((Multiplicative.toAdd t).val : ℤ)) where
  toClass := (1 : ℚ) ⊗ₜ[ℤ] classZero
  mem_invariants := pentagon_mem_invariants
  toK2_eq := pentagon_toK2_eq

/-- The motivic avatar of the pentagon (FG §14), a copy of the witness module's
`weilPeterssonAvatarPentagon`. `X = Spec ℚ(x, y)` (generic point of the `A₂` cluster variety),
the seeds of the pentagon indexed by `ℤ` (seed `n` has coordinates `(xₙ, xₙ₊₁)`,
`xₙ₋₁xₙ₊₁ = 1 + xₙ`, period five), `Γ = ℤ` acting by powers of the Lyness automorphism and by
translation on seeds; `W_n = (xₙ ∧ xₙ₊₁ - xₙ₊₁ ∧ xₙ) ⊗ 1`, transitions
`b_{s,t} = ∑_{s ≤ k < t} -2 ⊗ {-xₖ₊₁}₂` (the dilogarithm symbols of the mutations).
Catalogue: qt-def-motivic-avatar-of-the-weil-petersson-form. -/
def weilPeterssonAvatar_prepWitness : P.WeilPeterssonAvatar hP (specAction lynessInt)
    (fun _ : Multiplicative ℤ => feed2) (fun t => lcoord (Multiplicative.toAdd t))
    trivialComplex where
  transition s t := zsum bloch (Multiplicative.toAdd t) - zsum bloch (Multiplicative.toAdd s)
  d₂_lift := avatar_d₂_lift
  d₁_transition := avatar_d₁_transition
  transition_trans _ _ _ := (sub_add_sub_cancel' _ _ _).symm
  map_lift := avatar_map_lift
  map_transition := avatar_map_transition

end WeilPeterssonSanity

