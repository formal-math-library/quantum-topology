import Canon.RepresentationTheory.GeometricLanglands.Relative.HypersphericalDatum

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HypersphericalDatumSanity

open AlgebraicGeometry.AffineGroupScheme

/-- The trivial group functor. -/
abbrev trivGrp (K : Type) [CommRing K] : CommAlgCat.{0} K ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of PUnit)

/-- `GL_2` over `ℚ`, as `GL(ℚ²)`. -/
abbrev glTwo : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := Module.generalLinearGroupFunctor ℚ (ℚ × ℚ)

/-- `SL_2` over `ℚ`. -/
abbrev slTwo : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := specialLinearGroupFunctor ℚ (Fin 2)

/-- The symplectic plane `ω((a, b), (c, d)) = ad - bc` on `K²`. -/
def planeForm (K : Type) [CommRing K] : (K × K) →ₗ[K] (K × K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

lemma planeForm_apply (K : Type) [CommRing K] (x y : K × K) :
    planeForm K x y = x.1 * y.2 - x.2 * y.1 := rfl

lemma dual_apply_pair (K : Type) [CommRing K] (ξ : Module.Dual K (K × K)) (c d : K) :
    ξ (c, d) = c * ξ (1, 0) + d * ξ (0, 1) := by
  rw [show ((c, d) : K × K) = c • ((1 : K), (0 : K)) + d • ((0 : K), (1 : K)) by
    ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma planeForm_isSymplectic (K : Type) [CommRing K] : (planeForm K).IsSymplectic := by
  refine ⟨fun x => by simp only [planeForm_apply]; ring, fun v w h => ?_, fun ξ => ?_⟩
  · have h1 := congrArg (fun f : Module.Dual K (K × K) => f (0, 1)) h
    have h2 := congrArg (fun f : Module.Dual K (K × K) => f (1, 0)) h
    simp only [planeForm_apply, mul_one, mul_zero, sub_zero, zero_sub, neg_inj] at h1 h2
    exact Prod.ext h1 h2
  · refine ⟨(ξ (0, 1), -ξ (1, 0)), LinearMap.ext fun y => ?_⟩
    rw [planeForm_apply, dual_apply_pair K ξ y.1 y.2]
    ring

/-- The trivial representation of the trivial group. -/
def trivRep (K : Type) [CommRing K] (S : Type) [AddCommGroup S] [Module K S] :
    Representation (trivGrp K) S where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ =>
    (map_one ((Module.generalLinearGroupFunctor K S).map f).hom).symm)

lemma punit_isSymplectic (K : Type) [CommRing K] :
    (0 : PUnit.{1} →ₗ[K] PUnit.{1} →ₗ[K] K).IsSymplectic :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun f => ⟨0, LinearMap.ext fun x => by
    rw [show x = 0 from rfl, map_zero, map_zero]⟩⟩

/-- The unipotent `(1 1; 0 1)`. -/
def unipUpper : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The unipotent `(1 0; 1 1)`. -/
def unipLower : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two_of]⟩

lemma tensor_punit_eq_zero {R M : Type} [CommRing R] [AddCommGroup M] {_ : Module R M}
    (x : M ⊗[R] PUnit.{1}) : x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul a b => exact TensorProduct.tmul_zero PUnit a
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The zero equivalence between tensor products with `0`. -/
def punitTensorEquiv (R R' M N : Type) [CommRing R] [CommRing R'] [AddCommGroup M]
    {_ : Module R M} [AddCommGroup N] {_ : Module R' N} :
    M ⊗[R] PUnit.{1} ≃+ N ⊗[R'] PUnit.{1} where
  toFun _ := 0
  invFun _ := 0
  left_inv x := (tensor_punit_eq_zero x).symm
  right_inv x := (tensor_punit_eq_zero x).symm
  map_add' _ _ := (add_zero 0).symm

section Refl

universe u

variable {k : Type u} [CommRing k]

/-- A ring isomorphism compatible with `algebraMap` (instances named, to be passed explicitly). -/
def algEquivOfRingEquiv {A B : Type u} [CommRing A] [CommRing B] [iA : Algebra k A]
    [iB : Algebra k B] (e : A ≃+* B) (h : ∀ c, e (algebraMap k A c) = algebraMap k B c) :
    A ≃ₐ[k] B :=
  AlgEquiv.ofRingEquiv h

/-- `A ⊗ S ≅ B ⊗ S` from `A ≅ B`. -/
def tensorCongrAlgEquiv {A B S : Type u} [CommRing A] [CommRing B] [iA : Algebra k A]
    [iB : Algebra k B] [AddCommGroup S] [Module k S] (e : A ≃ₐ[k] B) : A ⊗[k] S ≃+ B ⊗[k] S :=
  (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl k S)).toAddEquiv

lemma tensorCongrAlgEquiv_natural {A₁ A₂ B₁ B₂ S : Type u} [CommRing A₁] [CommRing A₂]
    [CommRing B₁] [CommRing B₂] [iA₁ : Algebra k A₁] [iA₂ : Algebra k A₂] [iB₁ : Algebra k B₁]
    [iB₂ : Algebra k B₂] [AddCommGroup S] [Module k S] (eA : A₁ ≃ₐ[k] A₂) (eB : B₁ ≃ₐ[k] B₂)
    (f₁ : A₁ →ₐ[k] B₁) (f₂ : A₂ →ₐ[k] B₂) (hf : ∀ a, eB (f₁ a) = f₂ (eA a)) (x : A₁ ⊗[k] S) :
    tensorCongrAlgEquiv eB (f₁.toLinearMap.rTensor S x) =
      f₂.toLinearMap.rTensor S (tensorCongrAlgEquiv eA x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
    simp [tensorCongrAlgEquiv, hf]

lemma tensorCongrAlgEquiv_smul {A B S : Type u} [CommRing A] [CommRing B] [iA : Algebra k A]
    [iB : Algebra k B] [AddCommGroup S] [Module k S] (e : A ≃ₐ[k] B) (a : A) (x : A ⊗[k] S) :
    tensorCongrAlgEquiv e (a • x) = e a • tensorCongrAlgEquiv e x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul b s =>
    change TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl k S) (a • (b ⊗ₜ s)) =
      e a • TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl k S) (b ⊗ₜ s)
    rw [TensorProduct.smul_tmul', TensorProduct.congr_tmul, TensorProduct.congr_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, AlgEquiv.toLinearEquiv_apply,
      AlgEquiv.toLinearEquiv_apply, map_mul]

lemma baseChange_tensorCongrAlgEquiv {A₁ A₂ S : Type u} [CommRing A₁] [CommRing A₂]
    [iA₁ : Algebra k A₁] [iA₂ : Algebra k A₂] [AddCommGroup S] [Module k S]
    (ω : LinearMap.BilinForm k S) (e : A₁ ≃ₐ[k] A₂) (x y : A₁ ⊗[k] S) :
    LinearMap.BilinForm.baseChange A₂ ω (tensorCongrAlgEquiv e x) (tensorCongrAlgEquiv e y) =
      e (LinearMap.BilinForm.baseChange A₁ ω x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a s =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b t => simp [tensorCongrAlgEquiv, LinearMap.BilinForm.baseChange_tmul]

lemma baseChangeAlgHom_rTensor {R R' S : Type u} [CommRing R] [CommRing R'] [iR : Algebra k R]
    [iR' : Algebra k R'] [AddCommGroup S] [Module k S] (φ : R →ₐ[k] R')
    (T : Module.End R (R ⊗[k] S)) (x : R ⊗[k] S) :
    Module.End.baseChangeAlgHom φ T (φ.toLinearMap.rTensor S x) =
      φ.toLinearMap.rTensor S (T x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r s =>
    have hsmul : ∀ y : R ⊗[k] S,
        φ.toLinearMap.rTensor S (r • y) = φ r • φ.toLinearMap.rTensor S y := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
      | tmul a t => simp [TensorProduct.smul_tmul']
    have h1 : Module.End.baseChangeAlgHom φ T (φ.toLinearMap.rTensor S (r ⊗ₜ s)) =
        φ r • φ.toLinearMap.rTensor S (T (1 ⊗ₜ s)) := rfl
    rw [h1, show r ⊗ₜ[k] s = r • ((1 : R) ⊗ₜ[k] s) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], LinearMap.map_smul, hsmul]

/-- `A`, with the algebra structure of `restrictScalarsFunctor k k`, is `A`. -/
def restrictSelfAlgEquiv (A : CommAlgCat.{u} k) :
    @AlgEquiv k ((restrictScalarsFunctor k k).obj A) A _ _ _ (CommAlgCat.algebra _)
      (CommAlgCat.algebra A) :=
  algEquivOfRingEquiv (iA := CommAlgCat.algebra ((restrictScalarsFunctor k k).obj A))
    (iB := CommAlgCat.algebra A) (RingEquiv.refl A) fun _ => rfl

/-- `restrictScalarsFunctor k k ≅ 𝟭`. -/
def restrictSelfIso : restrictScalarsFunctor k k ≅ 𝟭 (CommAlgCat.{u} k) :=
  NatIso.ofComponents (fun A => CommAlgCat.isoMk (restrictSelfAlgEquiv A)) (fun _ => rfl)

end Refl

/-- The root datum of the trivial group: no roots, `X = Y = 0`. -/
def trivRootDatum : RootDatum Empty PUnit.{1} PUnit.{1} where
  toLinearMap := 0
  isPerfPair_toLinearMap := ⟨⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩, ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩⟩
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm _ := Equiv.refl _
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of `trivRootDatum`. -/
def trivRootDatumBase : trivRootDatum.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

lemma addMonoidAlgebra_punit_eq (K : Type) [CommRing K] (x : AddMonoidAlgebra K PUnit.{1}) :
    x = algebraMap K _ (x.coeff PUnit.unit) := by
  ext
  simp [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def]

lemma algHom_punit_apply {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (m : AddMonoidAlgebra K PUnit.{1} →ₐ[K] A) (x : AddMonoidAlgebra K PUnit.{1}) :
    m x = algebraMap K A (x.coeff PUnit.unit) := by
  conv_lhs => rw [addMonoidAlgebra_punit_eq K x]
  exact m.commutes _

/-- The trivial group `Spec K[0]` is split reductive: its own maximal torus, with no roots. -/
def trivSplitReductiveGroup (K : Type) [CommRing K] :
    HopfAlgebra.SplitReductiveGroup K (AddMonoidAlgebra K PUnit.{1}) Empty PUnit.{1} PUnit.{1} where
  rootDatum := trivRootDatum
  torus := BialgHom.id K _
  torus_surjective := Function.surjective_id
  exists_rootHom := ⟨isEmptyElim, isEmptyElim, isEmptyElim, trivRootDatumBase, [], [],
    List.nodup_nil, List.nodup_nil, isEmptyElim, isEmptyElim, by
      refine ⟨fun x y h => ?_, 1, by simp, fun a => ?_⟩
      · rw [algHom_punit_apply, algHom_punit_apply] at h
        have h' := congrArg (fun q => (MvPolynomial.coeff 0 q).coeff PUnit.unit) h
        simp only [MvPolynomial.algebraMap_apply, MvPolynomial.coeff_C, if_true] at h'
        rw [addMonoidAlgebra_punit_eq K x, addMonoidAlgebra_punit_eq K y]
        simpa [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def] using
          congrArg (algebraMap K (AddMonoidAlgebra K PUnit.{1})) h'
      · obtain ⟨b, rfl⟩ := MvPolynomial.C_surjective Empty a
        exact ⟨b, 0, by rw [pow_zero, mul_one, algHom_punit_apply, MvPolynomial.algebraMap_apply,
          ← addMonoidAlgebra_punit_eq]⟩⟩

instance (K R : Type) [CommRing K] [CommRing R] [Algebra K R] :
    Subsingleton (HopfAlgebra.Points K (AddMonoidAlgebra K PUnit.{1}) R) :=
  ⟨fun a b => Units.ext (congrArg WithConv.toConv (AlgHom.ext fun x => by
    rw [algHom_punit_apply, algHom_punit_apply]))⟩

/-- The trivial group functor is split reductive. -/
theorem isSplitReductiveHopf_trivGrp (K : Type) [CommRing K] : IsSplitReductiveHopf (trivGrp K) :=
  ⟨AddMonoidAlgebra K PUnit.{1}, inferInstance, inferInstance, Empty, PUnit, PUnit, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ⟨trivSplitReductiveGroup K⟩,
    ⟨NatIso.ofComponents (fun R => MulEquiv.toGrpIso
      { toFun := fun _ => 1
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ =>
          Subsingleton.elim (α := HopfAlgebra.Points K (AddMonoidAlgebra K PUnit.{1}) R) _ _
        map_mul' := fun _ _ => (mul_one 1).symm })
      (fun {_ Y} _ => GrpCat.hom_ext (MonoidHom.ext fun _ =>
        Subsingleton.elim (α := HopfAlgebra.Points K (AddMonoidAlgebra K PUnit.{1}) Y) _ _))⟩⟩

/-- The constant group functor at `ℤ/2`. -/
abbrev constTwo (K : Type) [CommRing K] : CommAlgCat.{0} K ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2)))

/-- The constant functor at `ℤ/2` is not split reductive: it is not the points functor of any Hopf
algebra (a points functor sends `k × k` to a product, so the two projections separate points). -/
theorem not_isSplitReductiveHopf_const (K : Type) [Field K] :
    ¬ IsSplitReductiveHopf (constTwo K) := by
  rintro ⟨O, iO, hO, -, -, -, -, -, -, -, -, -, ⟨e⟩⟩
  let R1 : CommAlgCat.{0} K := CommAlgCat.of K K
  let R2 : CommAlgCat.{0} K := CommAlgCat.of K (K × K)
  have hnat : ∀ (f : R2 ⟶ R1) (y : Multiplicative (ZMod 2)),
      (e.hom.app R1).hom y = HopfAlgebra.pointsMap K O f.hom ((e.hom.app R2).hom y) :=
    fun f y => congrArg (fun φ => GrpCat.Hom.hom φ y) (e.hom.naturality f)
  have hinv1 : ∀ y, (e.inv.app R1).hom ((e.hom.app R1).hom y) = y :=
    fun y => congrArg (fun φ => GrpCat.Hom.hom φ y) (e.hom_inv_id_app R1)
  have hinv2 : ∀ x, (e.hom.app R2).hom ((e.inv.app R2).hom x) = x :=
    fun x => congrArg (fun φ => GrpCat.Hom.hom φ x) (e.inv_hom_id_app R2)
  let g0 : Multiplicative (ZMod 2) := 1
  let g1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hne : g0 ≠ g1 := by decide
  let a : HopfAlgebra.Points K O K := (e.hom.app R1).hom g0
  let b : HopfAlgebra.Points K O K := (e.hom.app R1).hom g1
  have hab : a ≠ b := fun h =>
    hne ((hinv1 g0).symm.trans ((congrArg (e.inv.app R1).hom h).trans (hinv1 g1)))
  let x : HopfAlgebra.Points K O (K × K) :=
    HopfAlgebra.Points.ofAlgHom K O ((WithConv.ofConv a.val).prod (WithConv.ofConv b.val))
  have h1 : HopfAlgebra.pointsMap K O (AlgHom.fst K K K) x = a :=
    Units.ext (congrArg WithConv.toConv (AlgHom.ext fun _ => rfl))
  have h2 : HopfAlgebra.pointsMap K O (AlgHom.snd K K K) x = b :=
    Units.ext (congrArg WithConv.toConv (AlgHom.ext fun _ => rfl))
  have h12 := (hnat (CommAlgCat.ofHom (AlgHom.fst K K K)) ((e.inv.app R2).hom x)).symm.trans
    (hnat (CommAlgCat.ofHom (AlgHom.snd K K K)) ((e.inv.app R2).hom x))
  exact hab (h1.symm.trans
    ((congrArg (HopfAlgebra.pointsMap K O (AlgHom.fst K K K)) (hinv2 x)).symm.trans
      (h12.trans ((congrArg (HopfAlgebra.pointsMap K O (AlgHom.snd K K K)) (hinv2 x)).trans h2))))

/-- The trivial representation of any group functor. -/
def oneRep (K : Type) [CommRing K] (G : CommAlgCat.{0} K ⥤ GrpCat.{0}) (S : Type)
    [AddCommGroup S] [Module K S] : Representation G S where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ =>
    (map_one ((Module.generalLinearGroupFunctor K S).map f).hom).symm)

/-- The trivial `SL_2 → 1`. -/
def slTwoToTriv : slTwo ⟶ trivGrp ℚ where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- The polarized datum `(1 ↪ 1, trivial sl₂, ρ₊ = 1)` on `S₊ = ℚ`. -/
def lineDatumPlus : PolarizedHypersphericalDatum (trivGrp ℚ) (trivGrp ℚ) ℚ where
  ι := 𝟙 _
  ι_injective _ _ _ h := h
  sl2 := slTwoToTriv
  commute _ _ _ := rfl
  even _ := rfl
  rhoPlus := trivRep ℚ ℚ

/-- `G_m = GL(ℚ)` over `ℚ`. -/
abbrev gmRat : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := Module.generalLinearGroupFunctor ℚ ℚ

/-- The trivial `SL_2 → G_m`. -/
def slTwoToGm : slTwo ⟶ gmRat where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (gmRat.map f).hom).symm)

/-- The polarized datum `(G_m ↪ G_m, trivial sl₂, ρ₊ = id)`: `G_m` scaling `S₊ = ℚ`. -/
def gmDatumPlus : PolarizedHypersphericalDatum gmRat gmRat ℚ where
  ι := 𝟙 _
  ι_injective _ _ _ h := h
  sl2 := slTwoToGm
  commute _ _ _ := (mul_one _).trans (one_mul _).symm
  even _ := by
    change 1 * _ * 1⁻¹ = _
    rw [one_mul, inv_one, mul_one]
  rhoPlus := 𝟙 _

/-- The scalar `c ∈ ℚˣ` as a point of `G_m(ℚ) = GL(ℚ ⊗ ℚ)`. -/
def scalarUnit (c : ℚˣ) : gmRat.obj (CommAlgCat.of ℚ ℚ) :=
  Units.map (algebraMap ℚ (Module.End ℚ (ℚ ⊗[ℚ] ℚ))).toMonoidHom c

end HypersphericalDatumSanity

namespace SphericalVariety.Sanity

open SphericalVariety

variable (k K : Type*) {G : Type*} [Field k] [Field K] [Algebra k K] [Group G]
  [MulSemiringAction G K] (A : Type*) [CommRing A] [Algebra A K] (B : Subgroup G)

/-- `c_X^D ⊆ c_X`: colors have nonnegative valuations on regular functions. -/
theorem colorCone_le_toricCone : colorCone k K A B ≤ toricCone k K A B := by
  refine (AddSubmonoid.closure_le).2 ?_
  rintro φ ⟨v, hv, -, -, hφ⟩ f ⟨a, ha⟩
  have h1 := hv.2.1 a
  rw [ha, hφ f, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  linarith

/-- `c_X` is saturated: `n • φ ∈ c_X` with `n > 0` implies `φ ∈ c_X`. -/
theorem mem_toricCone_of_nsmul_mem {φ : CocharacterLattice k K B} {n : ℕ} (hn : 0 < n)
    (h : n • φ ∈ toricCone k K A B) : φ ∈ toricCone k K A B := fun f hf => by
  have h' := h f hf
  rw [AddMonoidHom.nsmul_apply, nsmul_eq_mul] at h'
  exact nonneg_of_mul_nonneg_right (by linarith) (by exact_mod_cast hn : (0 : ℤ) < n)

/-- A `φ` negative on a regular eigenfunction is not in `c_X`. -/
theorem not_mem_toricCone {φ : CocharacterLattice k K B} (f : eigenfunctions k K B)
    (hf : ∃ a : A, algebraMap A K a = ((f : Kˣ) : K)) (hφ : φ (Additive.ofMul ↑f) < 0) :
    φ ∉ toricCone k K A B := fun h => absurd (h f hf) (not_le.2 hφ)

/-- With no simple coroots, `c_X^- = c_X`. -/
theorem antidominantToricCone_empty :
    antidominantToricCone k K A B (fun i : Empty => i.elim) = toricCone k K A B :=
  AddSubmonoid.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim⟩⟩

/-- A `φ` with `⟨φ, γ i⟩ > 0` is not antidominant. -/
theorem not_mem_antidominantToricCone {ι : Type*} (γ : ι → Additive (WeightLattice k K B))
    {φ : CocharacterLattice k K B} (i : ι) (hi : 0 < φ (γ i)) :
    φ ∉ antidominantToricCone k K A B γ := fun h => absurd (h.2 i) (not_le.2 hi)

/-- No nonzero element of `c_X^D` lies in `D^G_sat(X)` (condition (ii) with `θ = 0`). -/
theorem not_mem_saturatedWeights_of_mem_colorCone {ι : Type*}
    (γ : ι → Additive (WeightLattice k K B)) {φ : CocharacterLattice k K B}
    (hφ : φ ∈ colorCone k K A B) (h0 : φ ≠ 0) : φ ∉ saturatedWeights k K A B γ :=
  fun h => h.2.2.2 0 (zero_mem _) φ hφ h0 (zero_add φ)

/-- The monoid `ℕ ⊆ ℤ`. -/
def nonnegInt : AddSubmonoid ℤ where
  carrier := {x | 0 ≤ x}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; omega

lemma mem_nonnegInt (x : ℤ) : x ∈ nonnegInt ↔ 0 ≤ x := by simp [nonnegInt]

/-- `A^1` under `G_m` (`c^- = ℕ`, no colors): the saturated set is `{1}`, the valuation of the
`G`-stable divisor `{0}` (Proposition 4.4.9). -/
theorem saturatedSet_nonnegInt_bot : saturatedSet nonnegInt ⊥ = {1} := by
  ext x
  simp only [saturatedSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, AddSubmonoid.mem_bot,
    mem_nonnegInt]
  constructor
  · rintro ⟨hx, hx0, hprim, -⟩
    by_contra h1
    exact hprim 1 (by norm_num) (x - 1) (by omega) one_ne_zero (by omega) (by ring)
  · rintro rfl
    exact ⟨by norm_num, one_ne_zero, fun a ha b hb ha0 hb0 => by omega,
      fun θ _ v hv hv0 => absurd hv hv0⟩

/-- With `c^D = c^- = ℕ` nothing is saturated: every `x = 0 + x` with `x ∈ c^D`. -/
theorem saturatedSet_nonnegInt_self : saturatedSet nonnegInt nonnegInt = ∅ := by
  ext x
  simp only [saturatedSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, mem_nonnegInt]
  rintro ⟨hx, hx0, -, hcol⟩
  exact hcol 0 le_rfl x hx hx0 (zero_add x)

end SphericalVariety.Sanity
