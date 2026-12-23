import Canon.RepresentationTheory.GeometricLanglands.Satake.RepWeightsBounded

universe u

noncomputable section

open CategoryTheory TensorProduct HopfAlgebra HopfAlgebra.SplitReductiveGroup
  AlgebraicGeometry.AffineGroupScheme

namespace RepWeightsBoundedSanity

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

/-- With no roots, the order `b.flip.DominanceLE` on the weights `ℤ` of `𝔾_m` is equality. -/
lemma gm_flip_dominanceLE_iff (b : Gm.rootDatum.Base) (μ l : ℤ) :
    b.flip.DominanceLE μ l ↔ μ = l := by
  have hs : ({i | b.flip.IsPos i} : Set Empty) = ∅ := Set.ext fun i => i.elim
  rw [RootPairing.Base.DominanceLE, hs, Set.image_empty, AddSubmonoid.closure_empty,
    AddSubmonoid.mem_bot, sub_eq_zero, eq_comm]

/-- A root positive for the base `b` is a sum of simple roots. -/
lemma root_mem_closure_of_isPos {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {i : ι} (hi : b.IsPos i) :
    P.root i ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι)) := by
  obtain ⟨f, -, h | h⟩ := b.exists_root_eq_sum_nat_or_neg i
  · rw [h]
    exact AddSubmonoid.sum_mem _ fun j hj =>
      AddSubmonoid.nsmul_mem _
        (AddSubmonoid.subset_closure (Set.mem_image_of_mem P.root (Finset.mem_coe.mpr hj))) _
  · exfalso
    have h' : P.root i = ∑ j ∈ b.support, (-(f j : ℤ)) • P.root j := by
      rw [h, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [neg_smul, natCast_zsmul]
    rw [RootPairing.Base.IsPos, RootPairing.Base.height_eq_sum h', Finset.sum_neg_distrib] at hi
    have : 0 ≤ ∑ j ∈ b.support, (f j : ℤ) := Finset.sum_nonneg fun j _ => by positivity
    linarith

/-- A sum of simple roots lies in the `ℚ_{≥0}`-cone of the simple roots in `ℚ ⊗ M`. -/
lemma one_tmul_mem_hull {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {x : M}
    (hx : x ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι))) :
    (1 : ℚ) ⊗ₜ[ℤ] x ∈
      PointedCone.hull ℚ ((fun i => (1 : ℚ) ⊗ₜ[ℤ] P.root i) '' (b.support : Set ι)) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    exact PointedCone.subset_hull
      (Set.mem_image_of_mem (fun i => (1 : ℚ) ⊗ₜ[ℤ] P.root i) hj)
  | zero => rw [tmul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [tmul_add]; exact add_mem hy hz

section General

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) {V : Type u} [AddCommGroup V]
  [Module k V]

/-- Degenerate case: a representation on a zero space has no weights, so it lies in every
`Rep^{≤λ}`. -/
theorem weightsBoundedBy_of_subsingleton [Subsingleton V] (b : G.rootDatum.Base) (l : X)
    (ρ : Representation (convPointsFunctor k H) V) : G.WeightsBoundedBy b l ρ :=
  fun _ hμ => (hμ Submodule.eq_bot_of_subsingleton).elim

/-- Agreement with `IsWeylModule`'s third conjunct: the weights of a representation in
`Rep^{≤λ}` are `≤ λ` in the rational order `RationalDominanceLE`, provided the `b.flip`-positive
indices (positive coroots) are `b`-positive (positive roots), as for any reduced root datum. -/
theorem weightsBoundedBy_rationalDominanceLE (b : G.rootDatum.Base) (l : X)
    (ρ : Representation (convPointsFunctor k H) V) (hpos : ∀ i, b.flip.IsPos i → b.IsPos i)
    (h : G.WeightsBoundedBy b l ρ) :
    ∀ μ, G.weightSpace ρ μ ≠ ⊥ → b.RationalDominanceLE μ l := by
  intro μ hμ
  suffices ∀ x ∈ AddSubmonoid.closure (G.rootDatum.flip.coroot '' {i | b.flip.IsPos i}),
      (1 : ℚ) ⊗ₜ[ℤ] x ∈ PointedCone.hull ℚ
        ((fun i => (1 : ℚ) ⊗ₜ[ℤ] G.rootDatum.root i) '' (b.support : Set ι)) from
    this _ (h μ hμ)
  intro x hx
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact one_tmul_mem_hull b (root_mem_closure_of_isPos b (hpos i hi))
  | zero => rw [tmul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [tmul_add]; exact add_mem hy hz

end General

/-- On the torus `𝔾_m` (no roots, so `≤` is `=`): for the (empty) base `b`, the character
`t ↦ tⁿ` on `ℚ` lies in `Rep^{≤λ}` iff `n = λ`. -/
theorem charRep_weightsBoundedBy_iff (b : Gm.rootDatum.Base) (n l : ℤ) :
    Gm.WeightsBoundedBy b l (charRep n ℚ) ↔ n = l := by
  refine ⟨fun h => (gm_flip_dominanceLE_iff b n l).mp (h n ?_), fun h μ hμ => ?_⟩
  · exact (Submodule.ne_bot_iff _).mpr ⟨1, charRep_mem n 1, one_ne_zero⟩
  · rw [gm_flip_dominanceLE_iff, charRep_weight hμ, h]

/-- Non-instance: the character `t ↦ t` of `𝔾_m` (weight `1`, not `≤ 0`) is not in `Rep^{≤0}`. -/
theorem not_charRep_one_weightsBoundedBy_zero (b : Gm.rootDatum.Base) :
    ¬ Gm.WeightsBoundedBy b 0 (charRep 1 ℚ) := fun h => by
  have h1 := h 1 ((Submodule.ne_bot_iff _).mpr ⟨1, charRep_mem 1 1, one_ne_zero⟩)
  exact one_ne_zero ((gm_flip_dominanceLE_iff b 1 0).mp h1)

section Oracle

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y)

/-- For every
representation `ρ` of `G` on `S(λ) = G.inducedModule b λ` that is left translation,
`ρ(g)(1 ⊗ f) = ∑ g(S f₍₁₎) ⊗ f₍₂₎` in `R ⊗ H` for `g ∈ G(R)`, `Δf = ∑ f₍₁₎ ⊗ f₍₂₎`, every weight
of `ρ` is `≤ λ`. Such `ρ` exists since `S(λ)` is cut out by right conditions (`Δ(S(λ)) ⊆ H ⊗ S(λ)`).
See more: (reference incomplete), 13.1.
Catalogue: rt-def-subcategory-rep-k-representations-weights-bounded. -/
def schurModule_weightsBoundedBy_statement (b : G.rootDatum.Base) (l : X) : Prop :=
  ∀ ρ : Representation (convPointsFunctor k H) (G.inducedModule b l),
    (∀ (R : CommAlgCat.{u} k) (g : Points k H R) (f : G.inducedModule b l),
      (G.inducedModule b l).subtype.baseChange R
          (Units.val (α := Module.End R (R ⊗[k] G.inducedModule b l)) ((ρ.app R).hom g)
            (1 ⊗ₜ f)) =
        TensorProduct.map (g.val.ofConv.toLinearMap ∘ₗ HopfAlgebraStruct.antipode k)
          LinearMap.id (CoalgebraStruct.comul (R := k) (f : H))) →
    G.WeightsBoundedBy b l ρ

end Oracle

section TestField

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y)

/-- The Schur-type statement for the induced module `G.inducedModule b l`: if it is nonzero, then
this condition is imposed on every representation `ρ` of `convPointsFunctor k H` on it, stated
through base change along `R` for points `g : Points k H R`. The name indicates that the
conclusion is that the relevant endomorphisms act by scalars.
See more: 13.1.
Catalogue: rt-def-subcategory-rep-k-representations-weights-bounded. -/
def schurModule_endScalar_statement (b : G.rootDatum.Base) (l : X) : Prop :=
  G.inducedModule b l ≠ ⊥ →
  ∀ ρ : Representation (convPointsFunctor k H) (G.inducedModule b l),
    (∀ (R : CommAlgCat.{u} k) (g : Points k H R) (f : G.inducedModule b l),
      (G.inducedModule b l).subtype.baseChange R
          (Units.val (α := Module.End R (R ⊗[k] G.inducedModule b l)) ((ρ.app R).hom g)
            (1 ⊗ₜ f)) =
        TensorProduct.map (g.val.ofConv.toLinearMap ∘ₗ HopfAlgebraStruct.antipode k)
          LinearMap.id (CoalgebraStruct.comul (R := k) (f : H))) →
    ∀ φ : G.inducedModule b l →ₗ[k] G.inducedModule b l, IsEquivariant ρ ρ φ →
      ∃ c : k, φ = c • LinearMap.id

end TestField

end RepWeightsBoundedSanity
