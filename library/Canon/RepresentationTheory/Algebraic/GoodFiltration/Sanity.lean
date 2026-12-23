import Canon.RepresentationTheory.Algebraic.GoodFiltration
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

noncomputable section

open CategoryTheory TensorProduct HopfAlgebra HopfAlgebra.SplitReductiveGroup
  AlgebraicGeometry.AffineGroupScheme

namespace GoodFiltrationSanity

/-- Multiplication `R × R → R` is a perfect pairing. -/
instance mulIsPerfPair (R : Type*) [CommRing R] : (LinearMap.mul R R).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The empty root pairing on `(R, R)`: the root datum of `𝔾_m` when `R = ℤ`. -/
def emptyPairing (R : Type*) [CommRing R] : RootPairing Empty R R R where
  toLinearMap := LinearMap.mul R R
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the empty root pairing. -/
def emptyBase (R : Type*) [CommRing R] : (emptyPairing R).Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- With no roots the big cell is the torus: `H → k[X] → k[X][x_α : α ∈ ∅]`. -/
lemma bigCellMap_nil {k H X ι : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (torus : H →ₐ[k] AddMonoidAlgebra k X) (u : ι → (H →ₐ[k] Polynomial k))
    (h : H) : bigCellMap torus u [] [] h = MvPolynomial.C (torus h) := by
  simp only [bigCellMap, List.map_nil, List.prod_nil, one_mul, mul_one]
  change AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
    ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X))
    (torus h) = _
  have key : AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
      ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X)) =
      IsScalarTower.toAlgHom k (AddMonoidAlgebra k X) (MvPolynomial ι (AddMonoidAlgebra k X)) :=
    AddMonoidAlgebra.algHom_ext (fun x => by
      rw [AddMonoidAlgebra.lift_single, one_smul, IsScalarTower.toAlgHom_apply,
        MvPolynomial.algebraMap_eq]
      rfl) (Subsingleton.elim _ _)
  rw [key, IsScalarTower.toAlgHom_apply, MvPolynomial.algebraMap_eq]

/-- The split torus `𝔾_m = Spec k[ℤ]`, split reductive with no roots. -/
def splitTorus (k : Type) [CommRing k] :
    SplitReductiveGroup k (AddMonoidAlgebra k ℤ) Empty ℤ ℤ where
  rootDatum := emptyPairing ℤ
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, emptyBase ℤ, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil _ _ x).symm.trans (hxy.trans (bigCellMap_nil _ _ y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]; rfl⟩⟩

/-- `𝔾_m` over `ℚ`. -/
abbrev Gm := splitTorus ℚ

/-- `ℚ[ℤ]`, the coordinate ring of `𝔾_m`. -/
abbrev Hm := AddMonoidAlgebra ℚ ℤ

/-- `g ↦ g(tⁿ)`, a character of `𝔾_m(R)` (`tⁿ` is grouplike). -/
def evalSingle (n : ℤ) (R : Type) [CommRing R] [Algebra ℚ R] : WithConv (Hm →ₐ[ℚ] R) →* R where
  toFun f := f.ofConv (AddMonoidAlgebra.single n 1)
  map_one' := (AlgHom.convOne_apply _).trans (by rw [AddMonoidAlgebra.counit_single]; simp)
  map_mul' f g := AddMonoidAlgebra.convMul_algHom_single_one f g n

/-- The character `t ↦ tⁿ` of `𝔾_m`, acting by scalars on the `ℚ`-module `V`. -/
def charRep (n : ℤ) (V : Type) [AddCommGroup V] [Module ℚ V] :
    Representation (convPointsFunctor ℚ Hm) V where
  app R := GrpCat.ofHom ((Units.map (algebraMap R (Module.End R (R ⊗[ℚ] V))).toMonoidHom).comp
    (Units.map (evalSingle n R)))
  naturality R S φ := GrpCat.hom_ext <| MonoidHom.ext fun g => Units.ext <| LinearMap.ext
    fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s v =>
      change (algebraMap S (Module.End S (S ⊗[ℚ] V))
          (φ.hom (g.val.ofConv (AddMonoidAlgebra.single n 1)))) (s ⊗ₜ v) =
        Module.End.baseChangeAlgHom φ.hom (algebraMap R (Module.End R (R ⊗[ℚ] V))
          (g.val.ofConv (AddMonoidAlgebra.single n 1))) (s ⊗ₜ v)
      simp [Module.End.baseChangeAlgHom, smul_tmul', mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The universal point `t ∈ T(ℚ[ℤ])` acts on `V` through `tⁿ`. -/
lemma charRep_univ (n : ℤ) {V : Type} [AddCommGroup V] [Module ℚ V] (v : V) :
    Units.val (α := Module.End Hm (Hm ⊗[ℚ] V)) (((charRep n V).app (CommAlgCat.of ℚ Hm)).hom
      (torusPoint (Gm.torus : Hm →ₐ[ℚ] Hm) (AddMonoidAlgebra.of ℚ ℤ))) (1 ⊗ₜ v) =
        AddMonoidAlgebra.single n 1 ⊗ₜ v := by
  change AddMonoidAlgebra.lift ℚ Hm ℤ (AddMonoidAlgebra.of ℚ ℤ) (AddMonoidAlgebra.single n 1) •
    ((1 : Hm) ⊗ₜ[ℚ] v) = _
  rw [AddMonoidAlgebra.lift_single, one_smul, smul_tmul', smul_eq_mul, mul_one]
  rfl

/-- Every vector of `charRep n V` has weight `n`. -/
lemma charRep_mem (n : ℤ) {V : Type} [AddCommGroup V] [Module ℚ V] (v : V) :
    v ∈ Gm.weightSpace (charRep n V) n :=
  LinearMap.mem_ker.mpr (sub_eq_zero.mpr (charRep_univ n v))

/-- `n` is the only weight of `charRep n V`. -/
lemma charRep_weight {n μ : ℤ} {V : Type} [AddCommGroup V] [Module ℚ V]
    (h : Gm.weightSpace (charRep n V) μ ≠ ⊥) : μ = n := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h2 := (charRep_univ n v).symm.trans (sub_eq_zero.mp (LinearMap.mem_ker.mp hv))
  by_contra hne
  let L : Hm →ₗ[ℚ] ℚ := Finsupp.lapply n ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have key : ∀ a : ℤ, L (AddMonoidAlgebra.single a 1) = if a = n then 1 else 0 := fun a => by
    rw [← Finsupp.single_apply]; rfl
  have h3 := congrArg (fun z => TensorProduct.lid ℚ V (L.rTensor V z)) h2
  simp only [TensorProduct.mk_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, key] at h3
  simp only [↓reduceIte, if_neg hne, one_smul, zero_smul] at h3
  exact hv0 h3

/-- The weights of `charRep n V` are `≤ n` (no roots: `= n`). -/
lemma charRep_le (n : ℤ) {V : Type} [AddCommGroup V] [Module ℚ V] (μ : ℤ)
    (h : Gm.weightSpace (charRep n V) μ ≠ ⊥) : (emptyBase ℤ).RationalDominanceLE μ n := by
  rw [charRep_weight h, RootPairing.Base.RationalDominanceLE, sub_self, tmul_zero]
  exact zero_mem _

/-- Between scalar representations with the same character every linear map is
equivariant. -/
lemma charRep_equivariant (n : ℤ) {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (f : V →ₗ[ℚ] W) : IsEquivariant (charRep n V) (charRep n W) f :=
  fun R g => LinearMap.ext fun x => by
    change g.val.ofConv (AddMonoidAlgebra.single n 1) • f.baseChange R x =
      f.baseChange R (g.val.ofConv (AddMonoidAlgebra.single n 1) • x)
    exact (map_smul _ _ _).symm

/-- `(a, b)` acting on `R ⊗ ℚ²` by `a` on the first factor and `b` on the second. -/
def twoScalar (R : Type) [CommRing R] [Algebra ℚ R] :
    R × R →* Module.End R (R ⊗[ℚ] (ℚ × ℚ)) where
  toFun a := a.1 • (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ).baseChange R +
    a.2 • (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ).baseChange R
  map_one' := LinearMap.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r p => simp [← tmul_add]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_mul' a b := LinearMap.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r p => simp [smul_tmul', mul_smul, Prod.mk_zero_zero, tmul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma twoScalar_tmul {R : Type} [CommRing R] [Algebra ℚ R] (a : R × R) (r : R) (p : ℚ × ℚ) :
    twoScalar R a (r ⊗ₜ p) = (a.1 * r) ⊗ₜ (p.1, 0) + (a.2 * r) ⊗ₜ (0, p.2) := by
  simp [twoScalar, smul_tmul']

/-- `ℚ² = k_n ⊕ k_m`, `𝔾_m` acting by `tⁿ` on the first factor and `tᵐ` on the second. -/
def twoCharRep (n m : ℤ) : Representation (convPointsFunctor ℚ Hm) (ℚ × ℚ) where
  app R := GrpCat.ofHom ((Units.map (twoScalar R)).comp
    (Units.map ((evalSingle n R).prod (evalSingle m R))))
  naturality R S φ := GrpCat.hom_ext <| MonoidHom.ext fun g => Units.ext <| LinearMap.ext
    fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s v =>
      change twoScalar S (φ.hom (g.val.ofConv (AddMonoidAlgebra.single n 1)),
          φ.hom (g.val.ofConv (AddMonoidAlgebra.single m 1))) (s ⊗ₜ v) =
        Module.End.baseChangeAlgHom φ.hom (twoScalar R (g.val.ofConv (AddMonoidAlgebra.single n 1),
          g.val.ofConv (AddMonoidAlgebra.single m 1))) (s ⊗ₜ v)
      simp [twoScalar_tmul, Module.End.baseChangeAlgHom, smul_tmul', mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The universal point `t ∈ T(ℚ[ℤ])` acts on `k_n ⊕ k_m` by `(tⁿ, tᵐ)`. -/
lemma twoCharRep_univ (n m : ℤ) (p : ℚ × ℚ) :
    Units.val (α := Module.End Hm (Hm ⊗[ℚ] (ℚ × ℚ))) (((twoCharRep n m).app
      (CommAlgCat.of ℚ Hm)).hom (torusPoint (Gm.torus : Hm →ₐ[ℚ] Hm) (AddMonoidAlgebra.of ℚ ℤ)))
        (1 ⊗ₜ p) =
      AddMonoidAlgebra.single n 1 ⊗ₜ (p.1, 0) + AddMonoidAlgebra.single m 1 ⊗ₜ (0, p.2) := by
  change twoScalar Hm (AddMonoidAlgebra.lift ℚ Hm ℤ (AddMonoidAlgebra.of ℚ ℤ)
    (AddMonoidAlgebra.single n 1), AddMonoidAlgebra.lift ℚ Hm ℤ (AddMonoidAlgebra.of ℚ ℤ)
    (AddMonoidAlgebra.single m 1)) (1 ⊗ₜ p) = _
  rw [twoScalar_tmul, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, one_smul,
    one_smul, mul_one, mul_one]
  rfl

/-- A point `g ∈ 𝔾_m(R)` acts on `1 ⊗ m` through the universal point, by naturality. -/
lemma action_univ {M : Type} [AddCommGroup M] [Module ℚ M]
    (σ : Representation (convPointsFunctor ℚ Hm) M) (R : CommAlgCat.{0} ℚ) (g : Points ℚ Hm R)
    (m : M) :
    Units.val (α := Module.End R (R ⊗[ℚ] M)) ((σ.app R).hom g) (1 ⊗ₜ m) =
      g.val.ofConv.toLinearMap.rTensor M (Units.val (α := Module.End Hm (Hm ⊗[ℚ] M))
        ((σ.app (CommAlgCat.of ℚ Hm)).hom (torusPoint (Gm.torus : Hm →ₐ[ℚ] Hm)
          (AddMonoidAlgebra.of ℚ ℤ))) (1 ⊗ₜ m)) := by
  let t : Points ℚ Hm (CommAlgCat.of ℚ Hm) :=
    torusPoint (Gm.torus : Hm →ₐ[ℚ] Hm) (AddMonoidAlgebra.of ℚ ℤ)
  have ht : pointsMap ℚ Hm g.val.ofConv t = g :=
    Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext (fun x => by
      change g.val.ofConv (AddMonoidAlgebra.lift ℚ Hm ℤ (AddMonoidAlgebra.of ℚ ℤ)
        (AddMonoidAlgebra.single x 1)) = _
      rw [AddMonoidAlgebra.lift_single, one_smul]
      rfl) (Subsingleton.elim _ _)))
  have hnat := congrArg (fun F => Units.val (α := Module.End R (R ⊗[ℚ] M)) (F.hom t) (1 ⊗ₜ m))
    (σ.naturality (CommAlgCat.ofHom g.val.ofConv))
  calc Units.val (α := Module.End R (R ⊗[ℚ] M)) ((σ.app R).hom g) (1 ⊗ₜ m)
      = Units.val (α := Module.End R (R ⊗[ℚ] M)) ((σ.app R).hom (pointsMap ℚ Hm g.val.ofConv t))
          (1 ⊗ₜ m) := by rw [ht]
    _ = Module.End.baseChangeAlgHom g.val.ofConv (Units.val (α := Module.End Hm (Hm ⊗[ℚ] M))
          ((σ.app (CommAlgCat.of ℚ Hm)).hom t)) (1 ⊗ₜ m) := hnat
    _ = _ := by
      change LinearMap.liftBaseChange R _ (1 ⊗ₜ m) = _
      rw [LinearMap.liftBaseChange_tmul, one_smul]
      rfl

/-- The identity is equivariant. -/
lemma isEquivariant_id {k H V : Type} [CommRing k] [CommRing H] [HopfAlgebra k H] [AddCommGroup V]
    [Module k V] (ρ : Representation (convPointsFunctor k H) V) :
    IsEquivariant ρ ρ LinearMap.id :=
  fun R g => by rw [LinearMap.baseChange_id, LinearMap.comp_id, LinearMap.id_comp]

/-- The zero map is equivariant. -/
lemma isEquivariant_zero {k H V W : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation (convPointsFunctor k H) V) (σ : Representation (convPointsFunctor k H) W) :
    IsEquivariant ρ σ 0 :=
  fun R g => by rw [LinearMap.baseChange_zero, LinearMap.comp_zero, LinearMap.zero_comp]

/-- The squaring map `𝔾_m → 𝔾_m`, comorphism `tⁿ ↦ t^{2n}`. -/
def sq : Hm →ₐc[ℚ] Hm := AddMonoidAlgebra.mapDomainBialgHom ℚ (AddMonoidHom.mulLeft (2 : ℤ))

/-- On `k_n`, every functional is a `T`-map to `k_n`. -/
lemma charRep_wf (n : ℤ) {V : Type} [AddCommGroup V] [Module ℚ V] (ψ : V →ₗ[ℚ] ℚ) :
    Gm.IsWeightFunctional (charRep n V) n ψ := fun v => by
  rw [charRep_univ n v, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    AddMonoidAlgebra.smul_single', mul_one]

/-- A `T`-map `ψ : M → k_n` is `G`-equivariant to `k_n` (on `𝔾_m`, `B = T`). -/
lemma functional_equivariant {M : Type} [AddCommGroup M] [Module ℚ M]
    (σ : Representation (convPointsFunctor ℚ Hm) M) {n : ℤ} {ψ : M →ₗ[ℚ] ℚ}
    (hψ : Gm.IsWeightFunctional σ n ψ) : IsEquivariant σ (charRep n ℚ) ψ := fun R g => by
  have key : ∀ z : Hm ⊗[ℚ] M, TensorProduct.rid ℚ R (ψ.baseChange R
      (g.val.ofConv.toLinearMap.rTensor M z)) =
        g.val.ofConv (TensorProduct.rid ℚ Hm (ψ.lTensor Hm z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a m => simp [LinearMap.baseChange_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r m =>
    have e : (r ⊗ₜ[ℚ] m : R ⊗[ℚ] M) = r • ((1 : R) ⊗ₜ[ℚ] m) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [e]
    simp only [LinearMap.comp_apply, map_smul]
    congr 1
    apply (TensorProduct.rid ℚ R).injective
    rw [action_univ σ R g m, key, hψ m, LinearMap.baseChange_tmul]
    change TensorProduct.rid ℚ R (g.val.ofConv (AddMonoidAlgebra.single n 1) •
      ((1 : R) ⊗ₜ[ℚ] ψ m)) = _
    rw [smul_tmul', TensorProduct.rid_tmul, smul_eq_mul, mul_one,
      show AddMonoidAlgebra.single n (ψ m) = ψ m • AddMonoidAlgebra.single n (1 : ℚ) by
        rw [AddMonoidAlgebra.smul_single', mul_one], map_smul]

/-- `id : k_2 → k` is a `T`-map to `k_2` and not to `k_3`. Fails if the functional is
required to have weight `-λ` (the weight of `φ` in `V^*`) rather than to be a map to `k_λ`. -/
theorem isWeightFunctional_charRep :
    Gm.IsWeightFunctional (charRep 2 ℚ) 2 LinearMap.id ∧
      ¬ Gm.IsWeightFunctional (charRep 2 ℚ) 3 LinearMap.id := by
  refine ⟨charRep_wf 2 LinearMap.id, fun h => ?_⟩
  have h1 := (charRep_wf 2 LinearMap.id 1).symm.trans (h 1)
  have := congrArg (fun p : Hm => p.coeff 2) h1
  simp at this

/-- The character `k_n` of `𝔾_m` with `φ = id` is `∇_n = H^0(n)` (every `n` dominant). -/
theorem charRep_isCostandard (n : ℤ) :
    Gm.IsCostandardModule (emptyBase ℤ) n (charRep n ℚ) LinearMap.id :=
  ⟨fun i => i.elim, charRep_wf n LinearMap.id, charRep_le n, fun _ _ _ σ _ ψ hψ =>
    ⟨ψ, ⟨functional_equivariant σ hψ, LinearMap.id_comp ψ⟩,
      fun f hf => (LinearMap.id_comp f).symm.trans hf.2⟩⟩

/-- Non-instance: `k_n ⊕ k_n` with `φ = pr₁` is not `∇_n`: `Hom_G(V, V) → Hom_T(V, k_n)`,
`f ↦ φ ∘ f`, is not injective (`id` and `inl ∘ pr₁` agree after `pr₁`). -/
theorem not_isCostandardModule_sum (n : ℤ) :
    ¬ Gm.IsCostandardModule (emptyBase ℤ) n (charRep n (ℚ × ℚ)) (LinearMap.fst ℚ ℚ ℚ) := by
  intro h
  obtain ⟨f, -, huniq⟩ := h.2.2.2 (ℚ × ℚ) (charRep n (ℚ × ℚ)) (charRep_le n)
    (LinearMap.fst ℚ ℚ ℚ) (charRep_wf n _)
  have e1 := huniq LinearMap.id ⟨charRep_equivariant n _, LinearMap.comp_id _⟩
  have e2 := huniq (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)
    ⟨charRep_equivariant n _, by ext <;> simp⟩
  have := congrArg (fun F : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ => (F (0, 1)).2) (e1.trans e2.symm)
  simp at this

/-- Degenerate non-instance: the zero module is not `∇_n` (`Hom_T(k_n, k_n) ≠ 0`). -/
theorem not_isCostandardModule_zero (n : ℤ) :
    ¬ Gm.IsCostandardModule (emptyBase ℤ) n (charRep n PUnit) 0 := by
  intro h
  obtain ⟨f, ⟨-, hf⟩, -⟩ := h.2.2.2 ℚ (charRep n ℚ) (charRep_le n) LinearMap.id (charRep_wf n _)
  have := LinearMap.congr_fun hf 1
  simp at this

/-- Weight clause: `k_n ⊕ k_m`, `m ≠ n`, with `φ = pr₁` is not `∇_n` (its weight `m` is not `≤ n`).
This would fail without the condition bounding the weights of the module by `n`. -/
theorem not_isCostandardModule_two_chars (n m : ℤ) (hnm : m ≠ n) :
    ¬ Gm.IsCostandardModule (emptyBase ℤ) n (twoCharRep n m) (LinearMap.fst ℚ ℚ ℚ) := by
  intro h
  have h2 : ((0 : ℚ), (1 : ℚ)) ∈ Gm.weightSpace (twoCharRep n m) m :=
    LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((twoCharRep_univ n m (0, 1)).trans
      (by simp only [Prod.mk_zero_zero, tmul_zero, zero_add]; rfl)))
  have hne : Gm.weightSpace (twoCharRep n m) m ≠ ⊥ := fun hb => by
    rw [hb, Submodule.mem_bot] at h2
    exact one_ne_zero (Prod.ext_iff.mp h2).2
  have hle : (1 : ℚ) ⊗ₜ[ℤ] (n - m) ∈ PointedCone.hull ℚ ((fun i => (1 : ℚ) ⊗ₜ[ℤ]
      (emptyPairing ℤ).root i) '' ((emptyBase ℤ).support : Set Empty)) := h.2.2.1 m hne
  have h0 : (1 : ℚ) ⊗ₜ[ℤ] (n - m) = 0 := by
    have hs : ((fun i => (1 : ℚ) ⊗ₜ[ℤ] (emptyPairing ℤ).root i) ''
        ((emptyBase ℤ).support : Set Empty)) = ∅ :=
      Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty _)
    rw [hs] at hle
    simpa only [PointedCone.hull, Submodule.span_empty, Submodule.mem_bot] using hle
  have := congrArg (TensorProduct.rid ℤ ℚ) h0
  rw [TensorProduct.rid_tmul, map_zero, zsmul_eq_mul, mul_one, Int.cast_eq_zero,
    sub_eq_zero] at this
  exact hnm this.symm

/-- Test (node): `∇_2 = k_2` has the one-step good filtration `0 = F 0 ⊂ F 1 = ∇_2`. Fails if the
filtration is required to be strictly increasing (`0 = V_{-1} ⊊ V_0 ⊊ …`). -/
theorem nonempty_goodFiltration_charRep :
    Nonempty (Gm.GoodFiltration (emptyBase ℤ) (charRep 2 ℚ)) :=
  ⟨{ step := fun i => if i = 0 then ⊥ else ⊤
     step_zero := if_pos rfl
     monotone := by
       intro i j hij
       dsimp only
       split_ifs <;> simp_all
     exhaustive := eq_top_iff.2 (le_iSup_of_le 1 (by simp))
     index := fun i => {_u : Unit // i = 0}
     piece := fun _ _ => ModuleCat.of ℚ ℚ
     pieceRep := fun _ _ => charRep 2 ℚ
     weight := fun _ _ => 2
     pieceFunctional := fun _ _ => LinearMap.id
     isCostandard := fun _ _ => charRep_isCostandard 2
     lift := fun _ _ => LinearMap.id
     lift_equivariant := fun i j R g w => by
       simp only [LinearMap.baseChange_id, LinearMap.id_apply, sub_self]
       exact zero_mem _
     injective := fun i j => by
       obtain ⟨_, rfl⟩ := j
       simp
     independent := fun _ => iSupIndep_subsingleton _
     iSup_eq := fun i => by
       rcases i with _ | i
       · have : Nonempty {_u : Unit // 0 = 0} := ⟨⟨(), rfl⟩⟩
         simp [Submodule.range_mkQ]
       · have : IsEmpty {_u : Unit // i + 1 = 0} := ⟨fun u => Nat.succ_ne_zero i u.2⟩
         rw [iSup_of_empty]
         refine (eq_bot_iff.2 ?_).symm
         rintro _ ⟨x, -, rfl⟩
         exact (Submodule.mem_bot ℚ).2 ((Submodule.Quotient.mk_eq_zero _).2 (by simp)) }⟩

/-- Degenerate: the zero module has the empty good filtration (all `J i` empty). -/
theorem nonempty_goodFiltration_zero :
    Nonempty (Gm.GoodFiltration (emptyBase ℤ) (charRep 2 PUnit)) :=
  ⟨{ step := fun _ => ⊥
     step_zero := rfl
     monotone := fun _ _ _ => le_rfl
     exhaustive := eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _
     index := fun _ => PEmpty
     piece := fun _ e => e.elim
     pieceRep := fun _ e => e.elim
     weight := fun _ e => e.elim
     pieceFunctional := fun _ e => e.elim
     isCostandard := fun _ e => e.elim
     lift := fun _ e => e.elim
     lift_equivariant := fun _ e => e.elim
     injective := fun _ e => e.elim
     independent := fun _ => iSupIndep_subsingleton _
     iSup_eq := fun _ => by simp }⟩

/-- `∇_2` admits a good filtration. -/
theorem hasGoodFiltration_charRep : Gm.HasGoodFiltration (emptyBase ℤ) (charRep 2 ℚ) :=
  nonempty_goodFiltration_charRep

/-- The terms `k_2, 0, 0, …` of the trivial coresolution of `k_2`. -/
def cresTerm : ℕ → ModuleCat.{0} ℚ
  | 0 => ModuleCat.of ℚ ℚ
  | _ + 1 => ModuleCat.of ℚ PUnit

/-- The `𝔾_m`-actions on `cresTerm`. -/
def cresRep : ∀ i, Representation (convPointsFunctor ℚ Hm) (cresTerm i)
  | 0 => charRep 2 ℚ
  | _ + 1 => charRep 2 PUnit

/-- Every term of `cresTerm` has a good filtration. -/
theorem hasGoodFiltration_cresRep : ∀ i, Gm.HasGoodFiltration (emptyBase ℤ) (cresRep i)
  | 0 => nonempty_goodFiltration_charRep
  | _ + 1 => nonempty_goodFiltration_zero

/-- `0 → k_2 → k_2 → 0` is a good-filtration coresolution of length `0` (degenerate: `n = 0`,
augmentation `id`, differentials `0`). -/
theorem nonempty_coresolution_charRep :
    Nonempty (Gm.GoodFiltrationCoresolution (emptyBase ℤ) (charRep 2 ℚ) 0) :=
  ⟨{ term := cresTerm
     termRep := cresRep
     hasGoodFiltration := hasGoodFiltration_cresRep
     subsingleton := fun i hi => match i, hi with
       | _ + 1, _ => inferInstanceAs (Subsingleton PUnit)
     augmentation := LinearMap.id
     differential := fun _ => 0
     augmentation_equivariant := isEquivariant_id (charRep 2 ℚ)
     differential_equivariant := fun i => isEquivariant_zero (cresRep i) (cresRep (i + 1))
     ker_augmentation := LinearMap.ker_id
     exact_zero := by
       rw [LinearMap.ker_zero]
       exact LinearMap.range_eq_top.2 fun y => ⟨y, rfl⟩
     exact_succ := fun i => by
       have : Subsingleton (cresTerm (i + 1)) := inferInstanceAs (Subsingleton PUnit)
       rw [LinearMap.range_zero, LinearMap.ker_zero]
       refine eq_top_iff.2 ?_
       intro x _
       rw [Subsingleton.elim x 0]
       exact zero_mem _ }⟩

/-- `∇_2` has good filtration dimension `0` (not the empty infimum `⊤`). Fails if the
dimension counts the terms `M 0, …, M n` of the coresolution instead of its length `n`. -/
theorem goodFiltrationDim_charRep : Gm.goodFiltrationDim (emptyBase ℤ) (charRep 2 ℚ) = 0 :=
  le_antisymm ((iInf₂_le 0 nonempty_coresolution_charRep).trans (by simp)) zero_le

/-- `0 → 0 → 0 → …`, the length-`0` coresolution of the zero representation. -/
theorem nonempty_coresolution_zero :
    Nonempty (Gm.GoodFiltrationCoresolution (emptyBase ℤ) (charRep 2 PUnit) 0) :=
  ⟨{ term := fun _ => ModuleCat.of ℚ PUnit
     termRep := fun _ => charRep 2 PUnit
     hasGoodFiltration := fun _ => nonempty_goodFiltration_zero
     subsingleton := fun _ _ => inferInstanceAs (Subsingleton PUnit)
     augmentation := LinearMap.id
     differential := fun _ => 0
     augmentation_equivariant := isEquivariant_id (charRep 2 PUnit)
     differential_equivariant := fun _ => isEquivariant_zero _ _
     ker_augmentation := LinearMap.ker_id
     exact_zero := Subsingleton.elim _ _
     exact_succ := fun _ => Subsingleton.elim _ _ }⟩

/-- Degenerate: the zero representation has good filtration dimension `0` (the all-zero
coresolution), not the empty infimum `⊤`. Fails if the dimension counts the terms `M 0, …, M n`
instead of the length `n`, or if the coresolution is required to have a nonzero term. -/
theorem goodFiltrationDim_zero : Gm.goodFiltrationDim (emptyBase ℤ) (charRep 2 PUnit) = 0 :=
  le_antisymm ((iInf₂_le 0 nonempty_coresolution_zero).trans (by simp)) zero_le

/-- `inl : k_n → k_n ⊕ k_m` is equivariant. -/
lemma inl_equivariant (n m : ℤ) :
    IsEquivariant (charRep n ℚ) (twoCharRep n m) (LinearMap.inl ℚ ℚ ℚ) :=
  fun R g => LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r v =>
      change twoScalar R (g.val.ofConv (AddMonoidAlgebra.single n 1),
          g.val.ofConv (AddMonoidAlgebra.single m 1)) (r ⊗ₜ (v, 0)) =
        (LinearMap.inl ℚ ℚ ℚ).baseChange R (g.val.ofConv (AddMonoidAlgebra.single n 1) • (r ⊗ₜ v))
      rw [twoScalar_tmul, smul_tmul', LinearMap.baseChange_tmul]
      simp only [Prod.mk_zero_zero, tmul_zero, add_zero, smul_eq_mul, LinearMap.inl_apply]

/-- `inr : k_m → k_n ⊕ k_m` is equivariant. -/
lemma inr_equivariant (n m : ℤ) :
    IsEquivariant (charRep m ℚ) (twoCharRep n m) (LinearMap.inr ℚ ℚ ℚ) :=
  fun R g => LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r v =>
      change twoScalar R (g.val.ofConv (AddMonoidAlgebra.single n 1),
          g.val.ofConv (AddMonoidAlgebra.single m 1)) (r ⊗ₜ (0, v)) =
        (LinearMap.inr ℚ ℚ ℚ).baseChange R (g.val.ofConv (AddMonoidAlgebra.single m 1) • (r ⊗ₜ v))
      rw [twoScalar_tmul, smul_tmul', LinearMap.baseChange_tmul]
      simp only [Prod.mk_zero_zero, tmul_zero, zero_add, smul_eq_mul, LinearMap.inr_apply]

/-- `fst : k_n ⊕ k_m → k_n` is equivariant. -/
lemma fst_equivariant (n m : ℤ) :
    IsEquivariant (twoCharRep n m) (charRep n ℚ) (LinearMap.fst ℚ ℚ ℚ) :=
  fun R g => LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r v =>
      change g.val.ofConv (AddMonoidAlgebra.single n 1) •
          (LinearMap.fst ℚ ℚ ℚ).baseChange R (r ⊗ₜ v) =
        (LinearMap.fst ℚ ℚ ℚ).baseChange R (twoScalar R (g.val.ofConv
          (AddMonoidAlgebra.single n 1), g.val.ofConv (AddMonoidAlgebra.single m 1)) (r ⊗ₜ v))
      rw [twoScalar_tmul, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, smul_tmul']
      simp only [LinearMap.fst_apply, tmul_zero, add_zero, smul_eq_mul]

/-- The lifts `inl`, `inr` of the two summands of `k_n ⊕ k_m`. -/
def twoLift (j : Bool) : ModuleCat.of ℚ ℚ →ₗ[ℚ] ℚ × ℚ :=
  if j then LinearMap.inr ℚ ℚ ℚ else LinearMap.inl ℚ ℚ ℚ

/-- `k_n ⊕ k_m = ∇_n ⊕ ∇_m` has the one-step good filtration with two summands, lifted by
`inl` and `inr`. -/
theorem nonempty_goodFiltration_twoCharRep (n m : ℤ) :
    Nonempty (Gm.GoodFiltration (emptyBase ℤ) (twoCharRep n m)) :=
  ⟨{ step := fun i => if i = 0 then ⊥ else ⊤
     step_zero := if_pos rfl
     monotone := by
       intro i j hij
       dsimp only
       split_ifs <;> simp_all
     exhaustive := eq_top_iff.2 (le_iSup_of_le 1 (by simp))
     index := fun i => {_j : Bool // i = 0}
     piece := fun _ _ => ModuleCat.of ℚ ℚ
     pieceRep := fun _ j => charRep (if j.1 then m else n) ℚ
     weight := fun _ j => if j.1 then m else n
     pieceFunctional := fun _ _ => LinearMap.id
     isCostandard := fun _ _ => charRep_isCostandard _
     lift := fun _ j => twoLift j.1
     lift_equivariant := fun i j R g w => by
       obtain ⟨b, rfl⟩ := j
       have he : IsEquivariant (charRep (if b then m else n) ℚ) (twoCharRep n m) (twoLift b) := by
         cases b
         · exact inl_equivariant n m
         · exact inr_equivariant n m
       rw [← LinearMap.comp_apply, he R g, LinearMap.comp_apply, sub_self]
       exact zero_mem _
     injective := fun i j => by
       obtain ⟨b, rfl⟩ := j
       change LinearMap.ker ((⊥ : Submodule ℚ (ℚ × ℚ)).mkQ ∘ₗ twoLift b) = ⊥
       rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_bot]
       cases b
       · exact Submodule.ker_inl
       · exact Submodule.ker_inr
     independent := fun i => by
       rcases i with _ | i
       · change iSupIndep fun j : {_j : Bool // 0 = 0} =>
           LinearMap.range ((⊥ : Submodule ℚ (ℚ × ℚ)).mkQ ∘ₗ twoLift j.1)
         rw [iSupIndep_pair (i := ⟨false, rfl⟩) (j := ⟨true, rfl⟩) (by simp)
           (fun ⟨b, _⟩ => by cases b <;> simp)]
         rw [Submodule.disjoint_def]
         rintro _ ⟨a, rfl⟩ ⟨c, hc⟩
         have h := (Submodule.Quotient.eq _).1 hc
         rw [Submodule.mem_bot] at h
         have ha : a = 0 := by simpa [twoLift] using congrArg Prod.fst h
         simp [ha]
       · have : IsEmpty {_j : Bool // i + 1 = 0} := ⟨fun u => Nat.succ_ne_zero i u.2⟩
         exact iSupIndep_subsingleton _
     iSup_eq := fun i => by
       rcases i with _ | i
       · change ⨆ j : {_j : Bool // 0 = 0},
             LinearMap.range ((⊥ : Submodule ℚ (ℚ × ℚ)).mkQ ∘ₗ twoLift j.1) =
           (⊤ : Submodule ℚ (ℚ × ℚ)).map (⊥ : Submodule ℚ (ℚ × ℚ)).mkQ
         refine le_antisymm (iSup_le fun j => ?_) ?_
         · rintro _ ⟨a, rfl⟩
           exact ⟨twoLift j.1 a, by simp, rfl⟩
         · rintro _ ⟨⟨a, c⟩, -, rfl⟩
           have e : (⊥ : Submodule ℚ (ℚ × ℚ)).mkQ (a, c) =
               (⊥ : Submodule ℚ (ℚ × ℚ)).mkQ (twoLift false a) +
                 (⊥ : Submodule ℚ (ℚ × ℚ)).mkQ (twoLift true c) := by
             rw [← map_add]; simp [twoLift]
           rw [e]
           exact add_mem (Submodule.mem_iSup_of_mem ⟨false, rfl⟩ ⟨a, rfl⟩)
             (Submodule.mem_iSup_of_mem ⟨true, rfl⟩ ⟨c, rfl⟩)
       · have : IsEmpty {_j : Bool // i + 1 = 0} := ⟨fun u => Nat.succ_ne_zero i u.2⟩
         rw [iSup_of_empty]
         refine (eq_bot_iff.2 ?_).symm
         rintro _ ⟨x, -, rfl⟩
         exact (Submodule.mem_bot ℚ).2 ((Submodule.Quotient.mk_eq_zero _).2 (by simp)) }⟩

/-- The terms `k_2 ⊕ k_3, k_2, 0, 0, …` of a length-`1` coresolution of `k_3`. -/
def cresTwoTerm : ℕ → ModuleCat.{0} ℚ
  | 0 => ModuleCat.of ℚ (ℚ × ℚ)
  | 1 => ModuleCat.of ℚ ℚ
  | _ + 2 => ModuleCat.of ℚ PUnit

/-- The `𝔾_m`-actions on `cresTwoTerm`. -/
def cresTwoRep : ∀ i, Representation (convPointsFunctor ℚ Hm) (cresTwoTerm i)
  | 0 => twoCharRep 2 3
  | 1 => charRep 2 ℚ
  | _ + 2 => charRep 2 PUnit

/-- The differentials `pr₁ : k_2 ⊕ k_3 → k_2`, then `0`. -/
def cresTwoDiff : ∀ i, cresTwoTerm i →ₗ[ℚ] cresTwoTerm (i + 1)
  | 0 => LinearMap.fst ℚ ℚ ℚ
  | _ + 1 => 0

/-- Every term of `cresTwoTerm` has a good filtration. -/
theorem hasGoodFiltration_cresTwoRep : ∀ i, Gm.HasGoodFiltration (emptyBase ℤ) (cresTwoRep i)
  | 0 => nonempty_goodFiltration_twoCharRep 2 3
  | 1 => nonempty_goodFiltration_charRep
  | _ + 2 => nonempty_goodFiltration_zero

/-- `0 → k_3 → k_2 ⊕ k_3 → k_2 → 0` (augmentation `inr`, differential `pr₁`) is a good-filtration
coresolution of `k_3` of length `1`, with two summands in its first term. -/
theorem nonempty_coresolution_charRep_three :
    Nonempty (Gm.GoodFiltrationCoresolution (emptyBase ℤ) (charRep 3 ℚ) 1) :=
  ⟨{ term := cresTwoTerm
     termRep := cresTwoRep
     hasGoodFiltration := hasGoodFiltration_cresTwoRep
     subsingleton := fun i hi => match i, hi with
       | _ + 2, _ => inferInstanceAs (Subsingleton PUnit)
     augmentation := LinearMap.inr ℚ ℚ ℚ
     differential := cresTwoDiff
     augmentation_equivariant := inr_equivariant 2 3
     differential_equivariant := fun i => match i with
       | 0 => fst_equivariant 2 3
       | _ + 1 => isEquivariant_zero _ _
     ker_augmentation := Submodule.ker_inr
     exact_zero := LinearMap.range_inr ℚ ℚ ℚ
     exact_succ := fun i => match i with
       | 0 => by
         change LinearMap.range (LinearMap.fst ℚ ℚ ℚ) = LinearMap.ker (0 : ℚ →ₗ[ℚ] PUnit)
         rw [Submodule.range_fst, LinearMap.ker_zero]
       | j + 1 => by
         have : Subsingleton (cresTwoTerm (j + 2)) := inferInstanceAs (Subsingleton PUnit)
         exact Subsingleton.elim _ _ }⟩

/-- Restriction along the squaring map `𝔾_m → 𝔾_m` sends `k_n` to `k_{2n}`. -/
theorem pointsRestriction_sq_charRep (n : ℤ) :
    pointsRestriction sq ≫ charRep n ℚ = charRep (2 * n) ℚ :=
  NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g => Units.ext (by
    change algebraMap R (Module.End R (R ⊗[ℚ] ℚ)) (g.val.ofConv (sq (AddMonoidAlgebra.single n 1)))
      = algebraMap R (Module.End R (R ⊗[ℚ] ℚ)) (g.val.ofConv (AddMonoidAlgebra.single (2 * n) 1))
    simp only [sq, AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidHom.coe_mulLeft])))

/-- Test (non-instance): the squaring map is not a Donkin subgroup: `tⁿ ↦ t^{2n}` is not
surjective (not a closed embedding). Fails if ⸢closed⸣ is dropped or read as injectivity of the
comorphism. -/
theorem not_isDonkinSubgroup_sq : ¬ Gm.IsDonkinSubgroup (emptyBase ℤ) Gm (emptyBase ℤ) sq := by
  rintro ⟨-, hs⟩
  obtain ⟨x, hx⟩ := hs (AddMonoidAlgebra.single 1 1)
  have h0 : ∀ y : Hm, (sq y).coeff 1 = 0 := fun y => by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a c ha hc => simp [AddMonoidAlgebra.coeff_add, ha, hc]
    | single a r =>
      simp only [sq, AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidHom.coe_mulLeft,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [if_neg (by omega)]
  have := h0 x
  rw [hx] at this
  simp at this

/-- Every split reductive group is a Donkin subgroup of itself (`π = id`). -/
theorem isDonkinSubgroup_self {k H ι X Y : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (G : SplitReductiveGroup k H ι X Y) (b : G.rootDatum.Base) :
    G.IsDonkinSubgroup b G b (BialgHom.id k H) := by
  refine ⟨fun W _ _ ρ h => ?_, fun x => ⟨x, rfl⟩⟩
  have e : pointsRestriction (BialgHom.id k H) ≫ ρ = ρ :=
    NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g =>
      congrArg (fun x => (ρ.app R).hom x) (Units.ext rfl)))
  rw [e]
  exact h

/-- Weight profiles are rational: every `ν ∈ X^*_ℚ(A_0)` of `𝔾_m` is halvable. Fails for the
integral characters `X^*(A_0)`. -/
theorem weightProfile_halvable : ∀ ν : Gm.WeightProfile, ∃ μ, μ + μ = ν :=
  fun ν => ⟨(2⁻¹ : ℚ) • ν, by rw [← add_smul]; norm_num⟩

/-- The weight profile `1/2 ∈ ℚ ⊗ X^*(𝔾_m)` is not a character. -/
theorem halfProfile_ne_character (χ : ℤ) :
    ((1 : ℚ) ⊗ₜ[ℤ] χ : Gm.WeightProfile) ≠ (2⁻¹ : ℚ) ⊗ₜ[ℤ] (1 : ℤ) := by
  intro h
  have := congrArg (TensorProduct.rid ℤ ℚ) h
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul, zsmul_eq_mul, mul_one] at this
  have h2 : (2 * χ : ℚ) = 1 := by rw [this]; norm_num
  norm_cast at h2
  omega

/-- Agreement: the `2`-weight space of `k_2` is everything, `LinearMap.ker 0`. Fails if weight
spaces are taken for `-μ` (the contragredient convention). -/
theorem torusWeightSpace_charRep :
    torusWeightSpace (charRep 2 ℚ) 2 = LinearMap.ker (0 : ℚ →ₗ[ℚ] ℚ) := by
  rw [LinearMap.ker_zero]
  exact eq_top_iff.2 fun v _ => (charRep_mem 2 v : v ∈ Gm.weightSpace (charRep 2 ℚ) 2)

/-- With `Δ = {1}`, `C^{≥0}` of `k_2` is all of `k_2` (`2 - 0 ≥ 0`). -/
theorem weightTruncation_charRep_top :
    weightTruncation {1} ((1 : ℚ) ⊗ₜ[ℤ] (0 : ℤ)) (charRep 2 ℚ) = ⊤ := by
  have hmem : (1 : ℚ) ⊗ₜ[ℤ] (2 : ℤ) - (1 : ℚ) ⊗ₜ[ℤ] (0 : ℤ) ∈
      PointedCone.hull ℚ ((fun α : ℤ => (1 : ℚ) ⊗ₜ[ℤ] α) '' {1}) := by
    have h := Submodule.smul_mem (PointedCone.hull ℚ ((fun α : ℤ => (1 : ℚ) ⊗ₜ[ℤ] α) '' {1}))
      (⟨2, by norm_num⟩ : {c : ℚ // 0 ≤ c}) (Submodule.subset_span ⟨1, rfl, rfl⟩)
    convert h using 1
    apply (TensorProduct.rid ℤ ℚ).injective
    simp [smul_tmul']
  refine eq_top_iff.2 (le_iSup₂_of_le 2 hmem fun v _ => ?_)
  exact (charRep_mem 2 v : v ∈ Gm.weightSpace (charRep 2 ℚ) 2)

/-- With `Δ = {1}`, `C^{≥3}` of `k_2` is `0` (`2 - 3 ∉ ℚ_{≥0}`). Fails under the reversed
order `ν - μ ∈ ℚ_{≥0} Δ`. -/
theorem weightTruncation_charRep_bot :
    weightTruncation {1} ((1 : ℚ) ⊗ₜ[ℤ] (3 : ℤ)) (charRep 2 ℚ) = ⊥ := by
  have key : ∀ x : ℚ ⊗[ℤ] ℤ, x ∈ PointedCone.hull ℚ ((fun α : ℤ => (1 : ℚ) ⊗ₜ[ℤ] α) '' {1}) →
      0 ≤ TensorProduct.rid ℤ ℚ x := by
    intro x hx
    rw [Set.image_singleton, Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    change 0 ≤ TensorProduct.rid ℤ ℚ ((a : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)))
    rw [smul_tmul', TensorProduct.rid_tmul, one_smul, smul_eq_mul, mul_one]
    exact a.2
  refine eq_bot_iff.2 (iSup₂_le fun μ hμ => le_of_eq ?_)
  by_contra hne
  have h2 : μ = 2 := charRep_weight (V := ℚ) hne
  subst h2
  have := key _ hμ
  norm_num [TensorProduct.rid_tmul] at this

section TStructure

variable {k H ι X Y : Type} [CommRing k] [CommRing H] [HopfAlgebra k H] [Finite ι]
  [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  (G : SplitReductiveGroup k H ι X Y) (b : G.rootDatum.Base)
  {C : Type*} [Category C] [Preadditive C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Easiest instance of the connective clause: `Hom(Δ_μ, M[1]) = 0` for `M ∈ D^{≤0}`, `μ`
dominant. Fails if the connective clause tests negative shifts. -/
theorem isGoodFiltrationTStructure_hom_shift_one {t : Triangulated.TStructure C}
    {weyl costd : X → C} (h : G.IsGoodFiltrationTStructure b t weyl costd) {M : C}
    (hM : t.le 0 M) {μ : X} (hμ : b.IsDominant μ) (f : weyl μ ⟶ M⟦(1 : ℤ)⟧) : f = 0 :=
  (h.1 M).1 hM μ hμ 1 one_pos f

/-- The objects `Δ_λ, ∇_λ` determine the good filtration t-structure: two such have the same
halves. Fails if the clauses are only necessary conditions. -/
theorem isGoodFiltrationTStructure_unique {t₁ t₂ : Triangulated.TStructure C}
    {weyl costd : X → C} (h₁ : G.IsGoodFiltrationTStructure b t₁ weyl costd)
    (h₂ : G.IsGoodFiltrationTStructure b t₂ weyl costd) (M : C) :
    (t₁.le 0 M ↔ t₂.le 0 M) ∧ (t₁.ge 0 M ↔ t₂.ge 0 M) :=
  ⟨(h₁.1 M).trans (h₂.1 M).symm, (h₁.2 M).trans (h₂.2 M).symm⟩

open ZeroObject in
/-- Degenerate families: with `Δ_μ = ∇_μ = 0` both halves are everything, so orthogonality
`Hom(D^{≤0}, D^{≥1}) = 0` kills `𝟙 M` and every object is zero. Fails if the clauses are only
necessary conditions (`→` for `↔`). -/
theorem isZero_of_isGoodFiltrationTStructure_zero {t : Triangulated.TStructure C}
    (h : G.IsGoodFiltrationTStructure b t (fun _ => 0) (fun _ => 0)) (M : C) :
    Limits.IsZero M := by
  have hle : ∀ N, t.le 0 N := fun N =>
    (h.1 N).2 fun _ _ _ _ _ => (Limits.isZero_zero C).eq_of_src _ _
  have hge : ∀ N, t.ge 0 N := fun N =>
    (h.2 N).2 fun _ _ _ _ _ => (Limits.isZero_zero C).eq_of_src _ _
  have hge1 : t.ge 1 M := by
    rw [← t.shift_ge 1 0 1 (by simp)]
    exact hge _
  exact (Limits.IsZero.iff_id_eq_zero M).2 (t.zero' (𝟙 M) (hle M) hge1)

end TStructure

section Derived

open ZeroObject

attribute [local instance] HasDerivedCategory.standard

/-- On `D(ℚ)` with its canonical t-structure the zero families `Δ_μ = ∇_μ = 0` do not give
the good filtration t-structure (`ℚ[0] ≠ 0`). Fails if the clauses are only necessary conditions
(`→` for `↔`), under which this input satisfies the predicate. -/
theorem not_isGoodFiltrationTStructure_zero_derived :
    ¬ Gm.IsGoodFiltrationTStructure (emptyBase ℤ)
      (DerivedCategory.TStructure.t :
        Triangulated.TStructure (DerivedCategory (ModuleCat.{0} ℚ)))
      (fun _ => 0) (fun _ => 0) := by
  intro h
  have hz := isZero_of_isGoodFiltrationTStructure_zero Gm (emptyBase ℤ) h
    ((DerivedCategory.singleFunctor (ModuleCat ℚ) 0).obj (ModuleCat.of ℚ ℚ))
  have hz' : Limits.IsZero (ModuleCat.of ℚ ℚ) :=
    ((DerivedCategory.homologyFunctor (ModuleCat ℚ) 0).map_isZero hz).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat ℚ) 0).app _).symm
  exact one_ne_zero ((ModuleCat.isZero_iff_subsingleton.1 hz').elim (1 : ℚ) 0)

end Derived

end GoodFiltrationSanity
