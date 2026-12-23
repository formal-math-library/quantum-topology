import Canon.RepresentationTheory.GeometricLanglands.Relative.Hyperspherical

noncomputable section

open CategoryTheory Polynomial

namespace HypersphericalSanity

/-- The symplectic plane `ω((a, b), (c, d)) = ad - bc` on `ℚ²`. -/
def planeForm : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

lemma planeForm_apply (x y : ℚ × ℚ) : planeForm x y = x.1 * y.2 - x.2 * y.1 := rfl

lemma dual_apply_pair (ξ : Module.Dual ℚ (ℚ × ℚ)) (c d : ℚ) :
    ξ (c, d) = c * ξ (1, 0) + d * ξ (0, 1) := by
  rw [show ((c, d) : ℚ × ℚ) = c • ((1 : ℚ), (0 : ℚ)) + d • ((0 : ℚ), (1 : ℚ)) by
    ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The plane form is symplectic. -/
theorem planeForm_isSymplectic : planeForm.IsSymplectic := by
  refine ⟨fun x => by simp only [planeForm_apply]; ring, fun v w h => ?_, fun ξ => ?_⟩
  · have h1 := congrArg (fun f : Module.Dual ℚ (ℚ × ℚ) => f (0, 1)) h
    have h2 := congrArg (fun f : Module.Dual ℚ (ℚ × ℚ) => f (1, 0)) h
    simp only [planeForm_apply, mul_one, mul_zero, sub_zero, zero_sub, neg_inj] at h1 h2
    exact Prod.ext h1 h2
  · refine ⟨(ξ (0, 1), -ξ (1, 0)), LinearMap.ext fun y => ?_⟩
    rw [planeForm_apply, dual_apply_pair ξ y.1 y.2]
    ring

/-- The Hamiltonian vector of the coordinate covector `(c, d) ↦ d` in the symplectic plane is
`(1, 0)`: contraction is in the first variable (in the second it would be `(-1, 0)`). -/
theorem hamiltonianVector_snd :
    planeForm_isSymplectic.hamiltonianVector (LinearMap.snd ℚ ℚ ℚ) = (1, 0) := by
  rw [LinearMap.IsSymplectic.hamiltonianVector, LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun y => ?_
  change y.2 = planeForm (1, 0) y
  rw [planeForm_apply]; ring

/-- A line carries no symplectic form. -/
theorem not_isSymplectic_line (ω : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) : ¬ ω.IsSymplectic := by
  rintro ⟨halt, hbij⟩
  obtain ⟨v, hv⟩ := hbij.2 LinearMap.id
  have h1 := congrArg (fun f : Module.Dual ℚ ℚ => f 1) hv
  have h0 : ω v 1 = v * ω 1 1 := by
    rw [show v = v • (1 : ℚ) by simp, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_one]
  simp only [LinearMap.id_apply] at h1
  rw [h0, halt 1, mul_zero] at h1
  exact zero_ne_one h1

/-- The Hamiltonian vector field satisfies `ω(X_H, Y) = dH(Y) = Y(H)`. -/
theorem hamiltonianVectorField_spec {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {ω : Derivation k A A →ₗ[A] Derivation k A A →ₗ[A] A} (hω : ω.IsSymplectic) (H : A)
    (Y : Derivation k A A) : ω (Derivation.hamiltonianVectorField hω H) Y = Y H := by
  have := congrArg (fun f : Module.Dual A (Derivation k A A) => f Y)
    (hω.toDual.apply_symm_apply (Derivation.differential H))
  exact this

/-- A symplectic form is exactly an alternating perfect pairing in Mathlib's sense
(`LinearMap.IsPerfPair`): for alternating `ω`, `ω.flip = -ω` is bijective when `ω` is. -/
theorem isSymplectic_iff_isAlt_isPerfPair {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (ω : M →ₗ[R] M →ₗ[R] R) : ω.IsSymplectic ↔ ω.IsAlt ∧ ω.IsPerfPair := by
  refine ⟨fun hω => ⟨hω.1, ⟨hω.2, ?_⟩⟩, fun h => ⟨h.1, ?_⟩⟩
  · rw [show ω.flip = -ω from LinearMap.ext₂ fun v w => (hω.1.neg v w).symm]
    exact (LinearEquiv.neg R).bijective.comp hω.2
  · have := h.2
    exact LinearMap.IsPerfPair.bijective_left ω

/-- The contraction `toDual` of a symplectic form is Mathlib's `LinearMap.toPerfPair`. -/
theorem toDual_eq_toPerfPair {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ω : M →ₗ[R] M →ₗ[R] R} (hω : ω.IsSymplectic) [ω.IsPerfPair] :
    hω.toDual = ω.toPerfPair :=
  LinearEquiv.ext fun _ => rfl

open AlgebraicGeometry.AffineGroupScheme

/-- `SL₂` over `ℚ`. -/
abbrev sl2F : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := specialLinearGroupFunctor ℚ (Fin 2)

/-- The trivial group functor. -/
abbrev trivF : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- The trivial morphism out of the trivial group functor. -/
def trivHom (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) : trivF ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (G.map f).hom).symm)

lemma sl2Diag_coe {R : Type*} [CommRing R] (t : Rˣ) :
    ((sl2Diag R t : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)] := rfl

/-- `diag(-1, -1)` is central in `SL₂(R)`. -/
theorem sl2Diag_neg_one_comm {R : Type*} [CommRing R] (y : Matrix.SpecialLinearGroup (Fin 2) R) :
    sl2Diag R (-1) * y = y * sl2Diag R (-1) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, sl2Diag_coe]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The datum `(1 → SL₂, id : SL₂ → SL₂, 0)`. -/
def sl2Datum : PolarizedHypersphericalDatum sl2F trivF PUnit where
  ι := trivHom sl2F
  ι_injective _ _ _ _ := rfl
  sl2 := 𝟙 _
  commute _ _ _ := (one_mul _).trans (mul_one _).symm
  even x := (congrArg (· * (sl2Diag (DualNumber ℚ) (-1))⁻¹)
    (sl2Diag_neg_one_comm (R := DualNumber ℚ) x.1)).trans (mul_inv_cancel_right _ _)
  rhoPlus := trivHom _

/-- The identity `SL₂ → SL₂` is even (`sl₂` is the odd-dimensional adjoint representation): a
polarized hyperspherical datum with `φ = id` exists. -/
theorem nonempty_datum_sl2 : Nonempty (PolarizedHypersphericalDatum sl2F trivF PUnit) := ⟨sl2Datum⟩

/-- The dual numbers `ℚ[ε]` as a `ℚ`-algebra. -/
abbrev dualQ : CommAlgCat.{0} ℚ := .of ℚ (DualNumber ℚ)

lemma sl2LowerEps_coe : ((sl2LowerEps ℚ : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℚ)) :
    Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) = !![1, 0; DualNumber.eps, 1] := rfl

/-- `ϖ` and `f` form an sl₂-pair: `Ad ϖ(t) f = t⁻² f`, i.e. `ϖ(t) (1 + ε e₂₁) ϖ(t)⁻¹ =
1 + t⁻² ε e₂₁`. -/
theorem cocharacter_conj_nilpotent (t : (DualNumber ℚ)ˣ) :
    (show Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℚ) from
      sl2Datum.cocharacter dualQ t * sl2Datum.nilpotent.1 *
        (sl2Datum.cocharacter dualQ t)⁻¹).1 =
      !![1, 0; ((t⁻¹ : (DualNumber ℚ)ˣ) : DualNumber ℚ) ^ 2 * DualNumber.eps, 1] := by
  change ((sl2Diag (DualNumber ℚ) t * sl2LowerEps ℚ * (sl2Diag (DualNumber ℚ) t)⁻¹ :
    Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℚ)) : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, sl2Diag_coe, sl2LowerEps_coe, Matrix.adjugate_fin_two_of]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring1

/-- `GL₁ = G_m` over `ℚ`, as `GL_V` for `V = ℚ`. -/
abbrev gl1F : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := Module.generalLinearGroupFunctor ℚ ℚ

/-- The trivial morphism `SL₂ → GL₁` (every `SL₂ → G_m` is trivial). -/
def sl2ToGl1 : sl2F ⟶ gl1F where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (gl1F.map f).hom).symm)

/-- Tate's datum `(id : G_m → G_m, trivial sl₂-pair, ρ₊ = standard character on S₊ = ℚ)`, whose
hyperspherical variety is `T^*𝔸¹` for `G_m` acting on `𝔸¹ = S₊` by scaling. -/
def tateDatum : PolarizedHypersphericalDatum gl1F gl1F ℚ where
  ι := 𝟙 _
  ι_injective _ _ _ h := h
  sl2 := sl2ToGl1
  commute _ _ _ := (mul_one _).trans (one_mul _).symm
  even x := by change 1 * x.1 * 1⁻¹ = x.1; rw [one_mul, inv_one, mul_one]
  rhoPlus := 𝟙 _

/-- Tate's polarized hyperspherical datum exists. -/
theorem nonempty_tateDatum : Nonempty (PolarizedHypersphericalDatum gl1F gl1F ℚ) := ⟨tateDatum⟩

/-- An upper unipotent element of `SL₂(ℚ)`. -/
def upperOne : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- A lower unipotent element of `SL₂(ℚ)`. -/
def lowerOne : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two_of]⟩

lemma upperOne_coe : (upperOne : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1] := rfl

lemma lowerOne_coe : (lowerOne : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 1, 1] := rfl

/-- `ι(H)` must commute with `φ(SL₂)`: `H = SL₂ → SL₂` by the identity is not allowed. -/
theorem not_commute_id : ¬ ∃ D : PolarizedHypersphericalDatum sl2F sl2F PUnit,
    D.ι = 𝟙 _ ∧ D.sl2 = 𝟙 _ := by
  rintro ⟨D, hι, hs⟩
  have h := D.commute (.of ℚ ℚ) upperOne lowerOne
  rw [hι, hs] at h
  have h' : upperOne * lowerOne = lowerOne * upperOne := h
  have h2 : ((upperOne * lowerOne : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) 0 0 = ((lowerOne * upperOne : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) 0 0 := by rw [h']
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, upperOne_coe,
    lowerOne_coe] at h2
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h2

/-- `H` is a subgroup of `G`: for no datum is `ι : SL₂ → SL₂` the trivial homomorphism. -/
theorem not_ι_trivial (D : PolarizedHypersphericalDatum sl2F sl2F PUnit) :
    ¬ ∀ h : Matrix.SpecialLinearGroup (Fin 2) ℚ, (D.ι.app (.of ℚ ℚ)).hom h = 1 := by
  intro h
  have h1 : upperOne = lowerOne := D.ι_injective (.of ℚ ℚ) ((h upperOne).trans (h lowerOne).symm)
  have h2 := congrArg (fun s : Matrix.SpecialLinearGroup (Fin 2) ℚ => s.1 0 1) h1
  simp [upperOne, lowerOne] at h2

/-- `GL(V) → Sp(V ⊕ V^*)` preserves the standard symplectic form. -/
theorem glToSymplectic_preserves {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (g : V ≃ₗ[R] V) (x y : V × Module.Dual R V) :
    LinearMap.standardSymplecticForm R V (LinearMap.glToSymplectic R V g x)
      (LinearMap.glToSymplectic R V g y) = LinearMap.standardSymplecticForm R V x y := by
  change x.2 (g.symm (g y.1)) - y.2 (g.symm (g x.1)) = x.2 y.1 - y.2 x.1
  simp only [LinearEquiv.symm_apply_apply]

/-- The standard form on `V ⊕ V^*` is alternating. -/
theorem standardSymplecticForm_self {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (x : V × Module.Dual R V) : LinearMap.standardSymplecticForm R V x x = 0 :=
  sub_self _

/-- `(t, λ) ∈ ℚˣ × ℚˣ` acts on `ℚ[x]` by `p(x) ↦ p(t⁻¹ x)` (functions of `x ↦ t x`). -/
instance actA1 : MulSemiringAction (ℚˣ × ℚˣ) ℚ[X] where
  smul g p := p.comp (C ((g.1⁻¹ : ℚˣ) : ℚ) * X)
  one_smul p := by change p.comp _ = p; simp
  mul_smul g h p := by
    change p.comp _ = (p.comp _).comp _
    rw [comp_assoc, mul_comp, C_comp, X_comp, Prod.fst_mul, mul_inv_rev, Units.val_mul, C_mul,
      mul_assoc]
  smul_zero _ := zero_comp
  smul_add _ _ _ := add_comp
  smul_one _ := one_comp
  smul_mul _ p q := mul_comp p q _

instance : SMulCommClass (ℚˣ × ℚˣ) ℚ ℚ[X] where
  smul_comm _ c p := smul_comp c p _

lemma smul_X_eq (g : ℚˣ × ℚˣ) : g • (X : ℚ[X]) = ((g.1⁻¹ : ℚˣ) : ℚ) • X := by
  change X.comp _ = _; rw [X_comp, C_mul']

/-- The volume form `dx` on `𝔸¹`. -/
def dx : Derivation ℚ ℚ[X] ℚ[X] [⋀^Fin 1]→ₗ[ℚ[X]] ℚ[X] :=
  AlternatingMap.ofSubsingleton (R := ℚ[X]) (M := Derivation ℚ ℚ[X] ℚ[X]) (N := ℚ[X]) (ι := Fin 1)
    0 (Derivation.differential X)

/-- Test (Tate's thesis): `dx` on `𝔸¹` is an eigenmeasure with eigencharacter `η = id` and
`γ = 0`: `t^* dx = t dx` for `x ↦ t x` (the inverse convention would give `η(t) = t⁻¹`). -/
theorem dx_isEigenmeasure : AlternatingMap.IsEigenmeasure 1 dx (MonoidHom.id ℚˣ) 0 where
  top_degree ω' := by
    refine AlternatingMap.ext fun v => ?_
    have hv : v = fun i => v i X • (derivative' : Derivation ℚ ℚ[X] ℚ[X]) :=
      funext fun i => derivation_ext (by simp [derivative'])
    have h := ω'.toMultilinearMap.map_smul_univ (fun i => v i X) (fun _ => derivative')
    rw [AlternatingMap.coe_multilinearMap] at h
    rw [AlternatingMap.zero_apply, hv, h,
      ω'.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide), smul_zero]
  nowhere_vanishing := (Ideal.eq_top_iff_one _).2 (Ideal.subset_span
    ⟨fun _ => derivative', by simp [dx, Derivation.differential, derivative']⟩)
  eigen g c Y := by
    simp only [dx, AlternatingMap.ofSubsingleton_apply_apply, Derivation.differential,
      LinearMap.coe_mk, AddHom.coe_mk, Derivation.conjAct, Derivation.coe_mk',
      LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      MulSemiringAction.toAlgHom_apply, Derivation.coeFn_coe, inv_smul_smul, smul_X_eq,
      Prod.fst_inv, inv_inv, zpow_zero, mul_one, MonoidHom.id_apply]
    exact (Y 0).map_smul _ _

/-- Over an infinite field the powers of units separate the exponents. -/
theorem zpow_separates {k : Type*} [Field k] [Infinite k] {γ γ' : ℤ}
    (h : ∀ c : kˣ, c ^ γ = c ^ γ') : γ = γ' := by
  have h1 (c : k) (hc : c ∈ ({0}ᶜ : Set k)) : c ^ (γ - γ').natAbs = 1 := by
    have h2 : (Units.mk0 c hc) ^ (γ - γ') = 1 := by rw [zpow_sub, h, mul_inv_cancel]
    exact congrArg Units.val (pow_natAbs_eq_one.2 h2)
  have h4 : (X ^ (γ - γ').natAbs : k[X]) = 1 :=
    eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun c hc => by
      rw [Set.mem_ofPred_eq, eval_pow, eval_X, eval_one, h1 c hc])
  have h5 := congrArg natDegree h4
  rw [natDegree_X_pow, natDegree_one, Int.natAbs_eq_zero, sub_eq_zero] at h5
  exact h5

/-- The eigencharacter and the weight are determined by the eigenmeasure (`A ≠ 0`): if `ω` is an
eigenmeasure for `(η, γ)` and for `(η', γ')`, then `η = η'` and `γ = γ'`. -/
theorem IsEigenmeasure.unique {k A G : Type*} [Field k] [Infinite k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Group G] [MulSemiringAction (G × kˣ) A] [SMulCommClass (G × kˣ) k A] {n : ℕ}
    {ω : Derivation k A A [⋀^Fin n]→ₗ[A] A} {η η' : G →* kˣ} {γ γ' : ℤ}
    (h : AlternatingMap.IsEigenmeasure n ω η γ) (h' : AlternatingMap.IsEigenmeasure n ω η' γ') :
    η = η' ∧ γ = γ' := by
  have key : ∀ g c, η g * c ^ γ = η' g * c ^ γ' := by
    intro g c
    set d : A := algebraMap k A ((η g * c ^ γ : kˣ) : k) -
      algebraMap k A ((η' g * c ^ γ' : kˣ) : k) with hd
    have hY : ∀ Y, d * ω Y = 0 := by
      intro Y
      have e := h'.eigen g c Y
      rw [h.eigen g c Y] at e
      rw [hd, sub_mul, ← Algebra.smul_def, ← Algebra.smul_def, e, sub_self]
    have hz : ∀ x ∈ Ideal.span (Set.range ω), d * x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨Y, rfl⟩ := hx; exact hY Y
      | zero => rw [mul_zero]
      | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
    have h1 := hz 1 (by rw [h.nowhere_vanishing]; exact Submodule.mem_top)
    rw [mul_one, hd, sub_eq_zero] at h1
    exact Units.ext ((algebraMap k A).injective h1)
  refine ⟨MonoidHom.ext fun g => ?_, zpow_separates (k := k) fun c => ?_⟩
  · simpa only [one_zpow, mul_one] using key g 1
  · simpa only [map_one, one_mul] using key 1 c

section Point

/-- The trivial action of `Unit × ℚˣ` on the point `Spec ℚ` (local: globally it would induce a
coefficientwise action on `ℚ[X]`). -/
local instance actPoint : MulSemiringAction (Unit × ℚˣ) ℚ where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

local instance : SMulCommClass (Unit × ℚˣ) ℚ ℚ := ⟨fun _ _ _ => rfl⟩

/-- The constant `0`-form `1` on the point. -/
def pointForm : Derivation ℚ ℚ ℚ [⋀^Fin 0]→ₗ[ℚ] ℚ :=
  AlternatingMap.constOfIsEmpty ℚ _ (Fin 0) 1

/-- Non-instance: on the point with `G_gr` acting trivially, the top form `1` is not an
eigenmeasure of nonzero weight `γ = 1` (the eigen equation would force `λ = 1` for all `λ`). -/
theorem pointForm_not_isEigenmeasure_one :
    ¬ AlternatingMap.IsEigenmeasure 0 pointForm (1 : Unit →* ℚˣ) 1 := by
  intro h
  have := h.eigen () (Units.mk0 2 two_ne_zero) ![]
  change (1 : ℚ) = _ at this
  norm_num [pointForm] at this

end Point

/-- `G = 1` and `λ ∈ G_gr = ℚˣ` act on `ℚ[x]` by `p(x) ↦ p(λ⁻¹ x)` (functions of `x ↦ λ x`). -/
instance actGr : MulSemiringAction (Unit × ℚˣ) ℚ[X] where
  smul g p := p.comp (C ((g.2⁻¹ : ℚˣ) : ℚ) * X)
  one_smul p := by change p.comp _ = p; simp
  mul_smul g h p := by
    change p.comp _ = (p.comp _).comp _
    rw [comp_assoc, mul_comp, C_comp, X_comp, Prod.snd_mul, mul_inv_rev, Units.val_mul, C_mul,
      mul_assoc]
  smul_zero _ := zero_comp
  smul_add _ _ _ := add_comp
  smul_one _ := one_comp
  smul_mul _ p q := mul_comp p q _

instance : SMulCommClass (Unit × ℚˣ) ℚ ℚ[X] where
  smul_comm _ c p := smul_comp c p _

lemma smul_X_eq_gr (g : Unit × ℚˣ) : g • (X : ℚ[X]) = ((g.2⁻¹ : ℚˣ) : ℚ) • X := by
  change X.comp _ = _; rw [X_comp, C_mul']

/-- `G_gr` acting nontrivially: with `G_gr` scaling `𝔸¹`, `dx` is an eigenmeasure of weight
`γ = 1` (`λ^* dx = λ dx`), and not of weight `0`. -/
theorem dx_isEigenmeasure_gr : AlternatingMap.IsEigenmeasure 1 dx (1 : Unit →* ℚˣ) 1 ∧
    ¬ AlternatingMap.IsEigenmeasure 1 dx (1 : Unit →* ℚˣ) 0 := by
  have hdx : AlternatingMap.IsEigenmeasure 1 dx (1 : Unit →* ℚˣ) 1 :=
    { top_degree := dx_isEigenmeasure.top_degree
      nowhere_vanishing := dx_isEigenmeasure.nowhere_vanishing
      eigen := fun g c Y => by
        simp only [dx, AlternatingMap.ofSubsingleton_apply_apply, Derivation.differential,
          LinearMap.coe_mk, AddHom.coe_mk, Derivation.conjAct, Derivation.coe_mk',
          LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
          MulSemiringAction.toAlgHom_apply, Derivation.coeFn_coe, inv_smul_smul, smul_X_eq_gr,
          Prod.snd_inv, inv_inv, zpow_one, one_mul, MonoidHom.one_apply]
        exact (Y 0).map_smul _ _ }
  exact ⟨hdx, fun h0 => one_ne_zero (IsEigenmeasure.unique hdx h0).2⟩

/-- `ker η` acts trivially on `X̃`: the action of `P` on `X̃` factors through `P / ker η`. -/
theorem gmCover_ker_smul {k P Y : Type*} [Field k] [Group P] [MulAction P Y] (η : P →* kˣ)
    (n : P) (hn : n ∈ η.ker) (x : MulAction.GmCover Y η) : n • x = x := by
  induction x using Quotient.inductionOn' with
  | h y => exact Quotient.sound' ⟨⟨n, hn⟩, rfl⟩

/-- For trivial `η` the cover is `X` itself: `X̃ → X` is bijective. -/
theorem gmCover_proj_bijective_one {k P Y : Type*} [Field k] [Group P] [MulAction P Y] :
    Function.Bijective (MulAction.GmCover.proj (Y := Y) (1 : P →* kˣ)) := by
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · induction a using Quotient.inductionOn' with | h a => ?_
    induction b using Quotient.inductionOn' with | h b => ?_
    have h' : (Quotient.mk'' a : MulAction.orbitRel.Quotient P Y) = Quotient.mk'' b := h
    obtain ⟨p, hp⟩ := Quotient.exact' h'
    exact Quotient.sound' ⟨⟨p, by simp⟩, hp⟩
  · induction x using Quotient.inductionOn' with | h y => exact ⟨Quotient.mk'' y, rfl⟩

/-- For `P = G_m` acting on `Y = 𝔸¹` and `η = id`, the cover separates `1` and `2`, which lie in
one `P`-orbit. -/
theorem gmCover_one_ne_two :
    (Quotient.mk'' (1 : ℚ) : MulAction.GmCover ℚ (MonoidHom.id ℚˣ)) ≠ Quotient.mk'' 2 := by
  intro h
  obtain ⟨⟨n, hn⟩, h2⟩ := Quotient.exact' h
  have hn1 : n = 1 := hn
  subst hn1
  norm_num at h2

/-- `X̃ → X` is equivariant for the group `Q` (`= G`) acting on both. -/
theorem gmCover_proj_smul {k P Q Y : Type*} [Field k] [Group P] [Group Q] [MulAction P Y]
    [MulAction Q Y] [SMulCommClass P Q Y] (η : P →* kˣ) (q : Q) (x : MulAction.GmCover Y η) :
    MulAction.GmCover.proj η (q • x) = q • MulAction.GmCover.proj η x := by
  induction x using Quotient.inductionOn' with
  | h y => rfl

/-- `ker η` acts trivially on `O(X̃) = O(Y)^{ker η}`: the residual action of `P` on the
coordinate ring factors through `P / ker η`. -/
theorem gmCover_coordRing_ker_smul {k P Q B : Type*} [Field k] [Group P] [Group Q] [CommRing B]
    [Algebra k B] [MulSemiringAction ((P × Q) × kˣ) B] [SMulCommClass ((P × Q) × kˣ) k B]
    (η : P →* kˣ) (n : P) (hn : n ∈ η.ker) (a : MulAction.GmCover.coordRing η Q B) :
    (((n, 1), 1) : (P × Q) × kˣ) • a = a :=
  Subtype.ext (a.2 n hn)

/-- `(t, g, λ) ∈ (ℚˣ × 1) × ℚˣ` acts on `ℚ[x]` by `p(x) ↦ p(t⁻¹ x)` (`P = G_m` scaling `𝔸¹`). -/
instance actCover : MulSemiringAction ((ℚˣ × Unit) × ℚˣ) ℚ[X] where
  smul g p := p.comp (C ((g.1.1⁻¹ : ℚˣ) : ℚ) * X)
  one_smul p := by change p.comp _ = p; simp
  mul_smul g h p := by
    change p.comp _ = (p.comp _).comp _
    rw [comp_assoc, mul_comp, C_comp, X_comp, Prod.fst_mul, Prod.fst_mul, mul_inv_rev,
      Units.val_mul, C_mul, mul_assoc]
  smul_zero _ := zero_comp
  smul_add _ _ _ := add_comp
  smul_one _ := one_comp
  smul_mul _ p q := mul_comp p q _

instance : SMulCommClass ((ℚˣ × Unit) × ℚˣ) ℚ ℚ[X] where
  smul_comm _ c p := smul_comp c p _

/-- For `P = G_m` scaling `𝔸¹` and `η(t) = t²` (`ker η = {±1}`), `O(X̃) = ℚ[x]^{±1}` is the ring
of even polynomials: `x² ∈ O(X̃)` and `x ∉ O(X̃)` (with `ker η` replaced by `1` it would contain
`x`). -/
theorem gmCover_coordRing_sq :
    (X ^ 2 : ℚ[X]) ∈ MulAction.GmCover.coordRing (powMonoidHom 2 : ℚˣ →* ℚˣ) Unit ℚ[X] ∧
      (X : ℚ[X]) ∉ MulAction.GmCover.coordRing (powMonoidHom 2 : ℚˣ →* ℚˣ) Unit ℚ[X] := by
  refine ⟨fun n hn => ?_, fun h => ?_⟩
  · have hn' : (n : ℚ) ^ 2 = 1 := by
      have := congrArg Units.val (MonoidHom.mem_ker.1 hn)
      simpa using this
    change (X ^ 2 : ℚ[X]).comp _ = X ^ 2
    rw [pow_comp, X_comp, mul_pow, ← C_pow, Units.val_inv_eq_inv_val, inv_pow, hn', inv_one,
      C_1, one_mul]
  · have hm : (-1 : ℚˣ) ∈ (powMonoidHom 2 : ℚˣ →* ℚˣ).ker := by
      rw [MonoidHom.mem_ker, powMonoidHom_apply, neg_one_sq]
    have h1 := congrArg (eval 1) (h (-1) hm)
    change eval 1 ((X : ℚ[X]).comp _) = eval 1 X at h1
    norm_num [X_comp] at h1

/-- `Sp₂ = SL₂`: a `2 × 2` matrix is symplectic iff its determinant is `1`. -/
theorem mem_symplecticGroup_one_iff (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) :
    A ∈ Matrix.symplecticGroup (Fin 1) ℚ ↔
      A (.inl 0) (.inl 0) * A (.inr 0) (.inr 0) - A (.inl 0) (.inr 0) * A (.inr 0) (.inl 0) =
        1 := by
  rw [SymplecticGroup.mem_iff]
  constructor
  · intro h
    have := congrFun (congrFun h (.inr 0)) (.inl 0)
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type] at this
    linear_combination this
  · intro h
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type] <;>
      first | linear_combination h | linear_combination -h | linear_combination

/-- `Sp₀` has no metaplectic cover: every extension of the trivial group splits. -/
theorem isEmpty_metaplecticCover_zero (F : Type) [Field F] [TopologicalSpace F] :
    IsEmpty (MetaplecticCover.{0, 0} F 0) :=
  ⟨fun M => M.not_split ⟨1, continuous_const, fun g => Subtype.ext (Matrix.ext fun i => by
    rcases i with i | i <;> exact i.elim0)⟩⟩

/-- The kernel element `ε` has order two. -/
theorem MetaplecticCover.ε_mul_self {F : Type} [Field F] [TopologicalSpace F] {r : ℕ}
    (M : MetaplecticCover.{0, 0} F r) : M.ε * M.ε = 1 := by
  rcases (M.mem_ker (M.ε * M.ε)).1 (by rw [map_mul, (M.mem_ker M.ε).2 (Or.inr rfl), one_mul])
    with h | h
  · exact h
  · exact absurd (mul_left_cancel (h.trans (mul_one _).symm)) M.ε_ne_one

/-- The kernel `{1, ε}` of a metaplectic cover is discrete (`E` is Hausdorff), so `π` is a
topological double cover; a non-Hausdorff coarsening of Weil's `Mp₂(ℝ)` is excluded. -/
theorem MetaplecticCover.discreteTopology_ker {F : Type} [Field F] [TopologicalSpace F] {r : ℕ}
    (M : MetaplecticCover.{0, 0} F r) : DiscreteTopology M.π.ker := by
  have : Finite M.π.ker := Set.Finite.to_subtype
    ((Set.toFinite ({1, M.ε} : Set M.E)).subset fun e he => (M.mem_ker e).1 he)
  infer_instance

/-- The root datum of `G_m`: `X = ℤ`, no roots. -/
def gmRootDatum : RootDatum Empty ℤ (Module.Dual ℤ ℤ) where
  toLinearMap := Module.Dual.eval ℤ ℤ
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the `G_m` root datum. -/
def gmBase : gmRootDatum.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- Test (Tate's thesis): `X = 𝔸¹`, `G = G_m`, `η = id`, `ρ = 0`: `z_X = -1 ∈ Ǧ = G_m`. -/
theorem parityElement_gm :
    gmRootDatum.parityElement gmBase ℚ 1 (Multiplicative.ofAdd LinearMap.id) = -1 := by
  have h2 : gmBase.twoRho = 0 := by simp [RootPairing.Base.twoRho]
  rw [RootPairing.parityElement, h2]
  simp [gmRootDatum]

/-- The root datum of `PGL₂`: `X = ℤα`, `Y = Hom(ℤ, ℤ)`, roots `±α`, coroots `±α^∨`,
`α^∨ = 2 id`. -/
def pgl2RootDatum : RootDatum (Fin 2) ℤ (Module.Dual ℤ ℤ) where
  toLinearMap := Module.Dual.eval ℤ ℤ
  root := ⟨![1, -1], by decide⟩
  coroot := ⟨![2 • LinearMap.id, -(2 • LinearMap.id)], fun i j h => by
    have h1 := LinearMap.congr_fun h 1
    fin_cases i <;> fin_cases j <;> simp at h1 ⊢⟩
  root_coroot_two i := by fin_cases i <;> simp
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> simp
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> ext <;> simp

/-- The base `{α}` of the `PGL₂` root datum. -/
def pgl2Base : pgl2RootDatum.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]; simp [pgl2RootDatum]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    intro h
    simpa [pgl2RootDatum] using LinearMap.congr_fun h 1
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (by
        simpa [pgl2RootDatum] using AddSubmonoid.subset_closure (s := pgl2RootDatum.root '' {0})
          ⟨0, by simp, rfl⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (by
        simpa [pgl2RootDatum] using
          AddSubmonoid.subset_closure (s := pgl2RootDatum.coroot '' {0}) ⟨0, by simp, rfl⟩)

/-- Rank one (`G = PGL₂`, `Ǧ = SL₂`, `η = 0`): `2ρ = α`, and `z_X = (-1)^{⟨α, ϖ⟩} = -1` at the
generator `ϖ = id` of `Y = X_*(T)`, i.e. `z_X = -1 ∈ SL₂`. Summing over all roots (`α + (-α) = 0`)
or dropping `2ρ` would give `1`. -/
theorem parityElement_pgl2 : pgl2Base.twoRho = 1 ∧
    pgl2RootDatum.parityElement pgl2Base ℚ 0 (Multiplicative.ofAdd LinearMap.id) = -1 := by
  have h0 : pgl2Base.IsPos 0 := RootPairing.Base.isPos_of_mem_support (by simp [pgl2Base])
  have h1 : ¬ pgl2Base.IsPos 1 := by
    rw [RootPairing.Base.isPos_iff, pgl2Base.height_add_zsmul (i := 0) (j := 0) (z := -2)
      (by simp [pgl2RootDatum]), RootPairing.Base.height_one_of_mem_support (by simp [pgl2Base])]
    norm_num
  have h2 : pgl2Base.twoRho = 1 := by
    rw [RootPairing.Base.twoRho, Finset.sum_filter, Fin.sum_univ_two, if_pos h0, if_neg h1]
    simp [pgl2RootDatum]
  refine ⟨h2, ?_⟩
  rw [RootPairing.parityElement, h2]
  simp [pgl2RootDatum]

end HypersphericalSanity
