import Canon.RepresentationTheory.GeometricLanglands.Relative.DualGroup
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Canon.Lemmas.ComplementaryLemmas.HamiltonianSpace.StandardGL2

noncomputable section

universe u

open CategoryTheory HopfAlgebra HopfAlgebra.SplitReductiveGroup ReductivePinningSanity.GL2
  WithConv

namespace DualGroupSanity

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

/-- With no roots the big cell is the torus. -/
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

/-- The pinning of `𝔾_m` (no simple roots). -/
def gmPinning (k : Type) [CommRing k] : (splitTorus k).Pinning :=
  ⟨emptyBase ℤ, fun i => i.1.elim, fun i => i.1.elim⟩

/-- The empty root datum of `𝔾_m` is its own dual. -/
def torusEquivFlip : RootPairing.Equiv (emptyPairing ℤ) (emptyPairing ℤ).flip where
  weightMap := LinearMap.id
  coweightMap := LinearMap.id
  indexEquiv := Equiv.refl Empty
  weight_coweight_transpose := by
    ext
    simp [RootPairing.flip, emptyPairing]
  root_weightMap := funext fun i => i.elim
  coroot_coweightMap := funext fun i => i.elim
  bijective_weightMap := Function.bijective_id
  bijective_coweightMap := Function.bijective_id

/-- The dual `𝔾_m` over `E` of the split torus `𝔾_m` over `k`. -/
def torusDual (E : Type) [CommRing E] (k : Type) [CommRing k] :
    (splitTorus k).LanglandsDualGroup E Empty ℤ ℤ where
  coord := AddMonoidAlgebra E ℤ
  split := splitTorus E
  equiv := torusEquivFlip

/-- `χ ↦ (χ(1, 0), χ(0, 1))`, `X^*(T) ≅ ℤ²` for `GL₂`. -/
def evalBasis : Module.Dual ℤ (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ where
  toFun χ := (χ (1, 0), χ (0, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalBasis_apply (χ : Module.Dual ℤ (ℤ × ℤ)) :
    evalBasis χ = (χ (1, 0), χ (0, 1)) :=
  rfl

lemma bijective_evalBasis : Function.Bijective evalBasis := by
  refine ⟨fun χ ψ h => ?_, fun v => ⟨v.1 • LinearMap.fst ℤ ℤ ℤ + v.2 • LinearMap.snd ℤ ℤ ℤ, ?_⟩⟩
  · simp only [evalBasis_apply, Prod.mk.injEq] at h
    exact LinearMap.prod_ext (LinearMap.ext_ring h.1) (LinearMap.ext_ring h.2)
  · simp

lemma dual_apply_pair (χ : Module.Dual ℤ (ℤ × ℤ)) (a b : ℤ) :
    χ (a, b) = a * χ (1, 0) + b * χ (0, 1) := by
  have : ((a, b) : ℤ × ℤ) = a • ((1 : ℤ), (0 : ℤ)) + b • ((0 : ℤ), (1 : ℤ)) := by simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The root datum of `GL₂` is isomorphic to its dual. -/
def gl2DatumEquivFlip : RootPairing.Equiv gl2Datum gl2Datum.flip where
  weightMap := evalBasis
  coweightMap := evalBasis
  indexEquiv := Equiv.refl Bool
  weight_coweight_transpose := by
    ext χ ψ
    simp only [RootPairing.flip, LinearMap.coe_comp, Function.comp_apply]
    simp
    rw [dual_apply_pair χ (ψ (1, 0)) (ψ (0, 1)), dual_apply_pair ψ (χ (1, 0)) (χ (0, 1))]
    ring
  root_weightMap := by
    ext b <;> cases b <;> simp [gl2Datum_root]
  coroot_coweightMap := by
    ext b <;> cases b <;> simp [gl2Datum_root]
  bijective_weightMap := bijective_evalBasis
  bijective_coweightMap := bijective_evalBasis

/-- `GL₂` over `ℂ` as the Langlands dual of `GL₂` over `ℂ`. -/
def gl2Dual : (gl2Split (k := ℂ)).LanglandsDualGroup ℂ Bool XG (ℤ × ℤ) :=
  ⟨GL2 ℂ, gl2Split, gl2DatumEquivFlip⟩

/-- `j : X_*(Ť) = ℤ² → X^*(T)`, the inverse of `evalBasis`. -/
def gl2Coweight : ℤ × ℤ →+ XG :=
  (LinearEquiv.ofBijective evalBasis bijective_evalBasis).symm.toLinearMap.toAddMonoidHom

lemma evalBasis_gl2Coweight (l : ℤ × ℤ) : evalBasis (gl2Coweight l) = l :=
  (LinearEquiv.ofBijective evalBasis bijective_evalBasis).apply_symm_apply l

/-- `f ↦ f ∘ id` is the identity of `G(R)`. -/
lemma comap_id {E A : Type*} [CommRing E] [CommRing A] [HopfAlgebra E A] (R : Type*)
    [CommRing R] [Algebra E R] : Points.comap E (BialgHom.id E A) R = MonoidHom.id _ :=
  MonoidHom.ext fun _ => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))

/-- For the identity embedding `Ǧ_X = Ǧ`, `Ǧ_X(R) ∩ K` is the image of `K`. -/
lemma range_comap_id_inf {E A : Type*} [CommRing E] [CommRing A] [HopfAlgebra E A] (R : Type*)
    [CommRing R] [Algebra E R] (K : Subgroup (Points E A R)) :
    (Points.comap E (BialgHom.id E A) R).range ⊓ K =
      K.map (Points.comap E (BialgHom.id E A) R) := by
  rw [comap_id, Subgroup.map_id, MonoidHom.range_eq_top.2 fun x => ⟨x, rfl⟩, top_inf_eq]

/-- The points of a split torus `Spec E[M]` commute. -/
lemma points_comm {E M : Type*} [CommRing E] [AddCommGroup M] {R : Type*} [CommRing R]
    [Algebra E R] (p q : Points E (AddMonoidAlgebra E M) R) : p * q = q * p :=
  Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext (fun x => by
    rw [Units.val_mul, Units.val_mul]
    exact (AddMonoidAlgebra.convMul_algHom_single_one _ _ x).trans ((mul_comm _ _).trans
      (AddMonoidAlgebra.convMul_algHom_single_one _ _ x).symm)) (Subsingleton.elim _ _)))

lemma toLaurent_comp_C (E R : Type) [CommRing E] [CommRing R] [Algebra E R] :
    ((Polynomial.toLaurentAlg (R := R)).restrictScalars E).comp
      (IsScalarTower.toAlgHom E R (Polynomial R)) =
      IsScalarTower.toAlgHom E R (LaurentPolynomial R) := by
  ext r; simp [Polynomial.toLaurent_C, LaurentPolynomial.algebraMap_apply]

/-- On a split torus every dynamic parabolic is everything (conjugation is trivial). -/
lemma dynamicParabolic_torus_eq_top {E M : Type} [CommRing E] [AddCommGroup M]
    (l : AddMonoidAlgebra E M →ₐc[E] LaurentPolynomial E) (R : Type) [CommRing R] [Algebra E R] :
    dynamicParabolic l R = ⊤ := by
  rw [eq_top_iff]
  intro g _
  unfold dynamicParabolic
  refine ⟨pointsMap E _ (IsScalarTower.toAlgHom E R (Polynomial R)) g, ?_⟩
  change pointsMap E _ (((Polynomial.toLaurentAlg (R := R)).restrictScalars E).comp
    (IsScalarTower.toAlgHom E R (Polynomial R))) g = _
  rw [toLaurent_comp_C]
  unfold conjByCocharacter
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [points_comm _ (pointsMap E _ (IsScalarTower.toAlgHom E R (LaurentPolynomial R)) g),
    mul_inv_cancel_right]

/-- With no roots the Borel is everything. -/
lemma borelSubgroup_torus_eq_top {E M Y ι : Type} [CommRing E] [AddCommGroup M] [AddCommGroup Y]
    [Finite ι] [Module.Finite ℤ M] [Module.Finite ℤ Y]
    (G' : SplitReductiveGroup E (AddMonoidAlgebra E M) ι M Y) (b : G'.rootDatum.Base)
    (R : Type) [CommRing R] [Algebra E R] : G'.borelSubgroup b R = ⊤ :=
  dynamicParabolic_torus_eq_top _ R

section DualGroup

variable (E : Type) [CommRing E] (k : Type) [CommRing k]

/-- Degenerate case (`X = A = 𝔾_m`, a torus acting on itself): `Ǧ_X = Ǧ`, `Λ_X = X^*(A)`,
and `V_X` is the whole space `Hom(Λ_X, ℚ)` (no spherical roots).
Catalogue: rt-def-dual-group-spherical-variety. -/
theorem nonempty_sphericalDualGroup_torus :
    Nonempty ((torusDual E k).SphericalDualGroup (gmPinning E) ℤ (AddMonoidHom.id ℤ) Set.univ
      Empty ℤ) :=
  ⟨{ coord := AddMonoidAlgebra E ℤ
     split := splitTorus E
     incl := BialgHom.id E _
     incl_surjective := fun x => ⟨x, rfl⟩
     res := AddMonoidHom.id ℤ
     torus_comp := by rw [AddMonoidAlgebra.mapDomainBialgHom_id]; rfl
     pairing_res := fun _ _ => rfl
     base := emptyBase ℤ
     range_inf_borelSubgroup := fun R => range_comap_id_inf R _
     valuationCone := (Set.eq_univ_of_forall fun _ i => i.elim).symm }⟩

/-- Non-instance: for the torus `𝔾_m` with `Ǧ_X` a torus (no roots), a proper half-line
`{v | v(1) ≤ 0}` is not a valuation cone (the negative chamber of a torus is everything).
Catalogue: rt-def-dual-group-spherical-variety. -/
theorem isEmpty_sphericalDualGroup_torus_halfLine (XX : Type) [AddCommGroup XX]
    [Module.Finite ℤ XX] :
    IsEmpty ((torusDual E k).SphericalDualGroup (gmPinning E) ℤ (AddMonoidHom.id ℤ)
      {v | v 1 ≤ 0} Empty XX) := by
  refine ⟨fun S => ?_⟩
  have h : Int.castAddHom ℚ ∈ ({v | v 1 ≤ 0} : Set (ℤ →+ ℚ)) := by
    rw [S.valuationCone]; exact fun i => i.elim
  have h' : (Int.castAddHom ℚ) 1 ≤ 0 := h
  norm_num at h'

/-- Characterisation (`Ǧ_X = Ǧ = GL₂`, `Ǧ_X ∩ B̌ = B̌` upper triangular): `V_X` is the
antidominant half-plane `{v | v(α^∨) ≤ 0}`, `α^∨ = (1, -1)`.
Catalogue: rt-def-dual-group-spherical-variety. -/
theorem nonempty_sphericalDualGroup_gl2 :
    Nonempty (gl2Dual.SphericalDualGroup (gl2Pinning (k := ℂ)) (ℤ × ℤ) gl2Coweight
      {v | v (1, -1) ≤ 0} Bool XG) :=
  ⟨{ coord := GL2 ℂ
     split := gl2Split
     incl := BialgHom.id ℂ _
     incl_surjective := fun x => ⟨x, rfl⟩
     res := AddMonoidHom.id XG
     torus_comp := by rw [AddMonoidAlgebra.mapDomainBialgHom_id]; rfl
     pairing_res := fun χ l => by
       show χ l = χ (evalBasis (gl2Coweight l))
       rw [evalBasis_gl2Coweight]
     base := gl2Base
     range_inf_borelSubgroup := fun R => range_comap_id_inf R _
     valuationCone := by
       ext v
       refine ⟨fun hv i hi => ?_, fun hv => hv true ((gl2Base_isPos_iff true).2 rfl)⟩
       obtain rfl := (gl2Base_isPos_iff i).1 hi
       exact hv }⟩

/-- Non-instance (`X = 𝔾_m / μ₂`, generic stabiliser `μ₂` not connected): for `j = 2`, the dual
of `A → A_X` is the isogeny `z ↦ z²`, not a subtorus, and there is no dual group `Ǧ_X ⊆ Ǧ`.
Catalogue: rt-def-dual-group-spherical-variety. -/
theorem isEmpty_sphericalDualGroup_torus_sq [Nontrivial E] (ιX XX : Type) [Finite ιX]
    [AddCommGroup XX] [Module.Finite ℤ XX] (V : Set (ℤ →+ ℚ)) :
    IsEmpty ((torusDual E k).SphericalDualGroup (gmPinning E) ℤ (AddMonoidHom.mulLeft 2) V
      ιX XX) := by
  refine ⟨fun S => ?_⟩
  let _i₁ := S.commRing
  let _i₂ := S.hopfAlgebra
  obtain ⟨x, hx⟩ :=
    (LinearMap.IsPerfPair.bijective_left S.split.rootDatum.toLinearMap).2 LinearMap.id
  obtain ⟨h, hh⟩ :=
    (S.split.torus_surjective.comp S.incl_surjective) (AddMonoidAlgebra.single x (1 : E))
  have key : AddMonoidAlgebra.single x (1 : E) =
      AddMonoidAlgebra.mapDomainBialgHom E S.res ((torusDual E k).split.torus h) :=
    hh.symm.trans (DFunLike.congr_fun S.torus_comp h)
  have hmem : x ∈ Set.range S.res := by
    by_contra hx'
    have h1 := congrArg (fun y : AddMonoidAlgebra E XX => y.coeff x) key
    change (Finsupp.single x (1 : E)) x =
      Finsupp.mapDomain S.res ((torusDual E k).split.torus h).coeff x at h1
    rw [Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range _ _ hx'] at h1
    exact one_ne_zero h1
  obtain ⟨χ, hχ⟩ := hmem
  have hp := S.pairing_res χ 1
  rw [hχ, hx] at hp
  change (1 : ℤ) = χ * (2 * 1) at hp
  omega

end DualGroup

section Borel

/-- `GL₂` over `ℚ` as the Langlands dual of `GL₂` over `ℚ`. -/
def gl2DualRat : (gl2Split (k := ℚ)).LanglandsDualGroup ℚ Bool XG (ℤ × ℤ) :=
  ⟨GL2 ℚ, gl2Split, gl2DatumEquivFlip⟩

/-- The base `{e₂ - e₁}` of `GL₂`, opposite to `gl2Base`. -/
def gl2BaseOpp : gl2Datum.Base where
  support := {false}
  linearIndepOn_root := by
    simpa using LinearIndepOn.singleton (R := ℤ) (v := gl2Datum.root) (i := false)
      (gl2Datum.ne_zero false)
  linearIndepOn_coroot := by
    simpa using LinearIndepOn.singleton (R := ℤ) (v := gl2Datum.coroot) (i := false)
      (gl2Datum.ne_zero' false)
  root_mem_or_neg_mem i := by
    cases i
    · left; exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp))
    · right; simpa [gl2Datum] using AddSubmonoid.subset_closure (Set.mem_image_of_mem
        gl2Datum.root (by simp : false ∈ (({false} : Finset Bool) : Set Bool)))
  coroot_mem_or_neg_mem i := by
    cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨false, Finset.mem_singleton_self false, rfl⟩)
    · have h : -gl2Datum.coroot true = gl2Datum.coroot false := by
        show -((1 : ℤ), (-1 : ℤ)) = ((-1 : ℤ), (1 : ℤ)); simp
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨false, Finset.mem_singleton_self false, rfl⟩)

lemma gl2BaseOpp_isPos_iff (i : Bool) : gl2BaseOpp.IsPos i ↔ i = false := by
  have h1 : gl2BaseOpp.IsPos false :=
    RootPairing.Base.isPos_of_mem_support (by simp only [gl2BaseOpp, Finset.mem_singleton])
  cases i
  · simpa only [iff_true] using h1
  · refine ⟨fun hn => ((RootPairing.Base.IsPos.neg_iff_not gl2BaseOpp false).mp ?_ h1).elim,
      fun h => absurd h (by decide)⟩
    exact hn

/-- `2ρ^∨ = (1, -1)` for the base `{e₁ - e₂}`. -/
lemma twoRhoCheck_gl2 : ∑ᶠ (i) (_ : gl2Base.IsPos i), gl2Datum.coroot i = ((1 : ℤ), (-1 : ℤ)) := by
  have h : (fun i => ∑ᶠ (_ : gl2Base.IsPos i), gl2Datum.coroot i) =
      fun i => ∑ᶠ (_ : i = true), gl2Datum.coroot i := by
    funext i; rw [gl2Base_isPos_iff]
  rw [show (∑ᶠ (i) (_ : gl2Base.IsPos i), gl2Datum.coroot i) =
    ∑ᶠ (i) (_ : i = true), gl2Datum.coroot i from congrArg finsum h, finsum_cond_eq_left]
  rfl

/-- `2ρ^∨ = (-1, 1)` for the opposite base `{e₂ - e₁}`. -/
lemma twoRhoCheck_gl2Opp :
    ∑ᶠ (i) (_ : gl2BaseOpp.IsPos i), gl2Datum.coroot i = ((-1 : ℤ), (1 : ℤ)) := by
  have h : (fun i => ∑ᶠ (_ : gl2BaseOpp.IsPos i), gl2Datum.coroot i) =
      fun i => ∑ᶠ (_ : i = false), gl2Datum.coroot i := by
    funext i; rw [gl2BaseOpp_isPos_iff]
  rw [show (∑ᶠ (i) (_ : gl2BaseOpp.IsPos i), gl2Datum.coroot i) =
    ∑ᶠ (i) (_ : i = false), gl2Datum.coroot i from congrArg finsum h, finsum_cond_eq_left]
  rfl

/-- The cocharacter `t ↦ diag(t^{y₁}, t^{y₂})` of `GL₂`. -/
def lamGL2 (y : ℤ × ℤ) : GL2 ℚ →ₐc[ℚ] LaurentPolynomial ℚ :=
  ((gl2Split (k := ℚ)).cocharacter y).comp (gl2Split (k := ℚ)).torus

/-- `λ_y(t) ∈ GL₂(ℚ[t^±])`. -/
def lamPoint (y : ℤ × ℤ) : Points ℚ (GL2 ℚ) (LaurentPolynomial ℚ) :=
  pointsMap ℚ (GL2 ℚ) (AddMonoidAlgebra.lift ℚ (LaurentPolynomial ℚ) ℤ (AddMonoidAlgebra.of ℚ ℤ))
    (Points.ofAlgHom ℚ (GL2 ℚ) (lamGL2 y : GL2 ℚ →ₐ[ℚ] LaurentPolynomial ℚ))

lemma pointsMap_val {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (p : Points ℚ (GL2 ℚ) A) (h : GL2 ℚ) :
    (pointsMap ℚ (GL2 ℚ) φ p).val.ofConv h = φ (p.val.ofConv h) := rfl

lemma coch_single (y : ℤ × ℤ) (χ : XG) : (gl2Split (k := ℚ)).cocharacter y
    (AddMonoidAlgebra.single χ 1) = AddMonoidAlgebra.single (χ y) 1 :=
  AddMonoidAlgebra.mapDomainBialgHom_single _ _ _

lemma lift_single' (a : ℤ) : AddMonoidAlgebra.lift ℚ (LaurentPolynomial ℚ) ℤ
    (AddMonoidAlgebra.of ℚ ℤ) (AddMonoidAlgebra.single a 1) = LaurentPolynomial.T a := by
  rw [AddMonoidAlgebra.lift_single, one_smul]; rfl

lemma lamPoint_val (y : ℤ × ℤ) (i j : Fin 2) : (lamPoint y).val.ofConv (x i j) =
    ![![LaurentPolynomial.T y.1, 0], ![0, LaurentPolynomial.T y.2]] i j := by
  change AddMonoidAlgebra.lift ℚ (LaurentPolynomial ℚ) ℤ (AddMonoidAlgebra.of ℚ ℤ)
    ((gl2Split (k := ℚ)).cocharacter y (torusAlgHom ℚ (x i j))) = _
  rw [torusAlgHom_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero, coch_single, lift_single'] <;> rfl

/-- The Borel of a base with `2ρ^∨ = y` is `P(λ_y)`. -/
lemma borelSubgroup_gl2_eq (b : gl2Datum.Base) (y : ℤ × ℤ)
    (hy : ∑ᶠ (i) (_ : b.IsPos i), gl2Datum.coroot i = y) :
    (gl2Split (k := ℚ)).borelSubgroup b ℚ = dynamicParabolic (lamGL2 y) ℚ := by
  change dynamicParabolic (((gl2Split (k := ℚ)).cocharacter
    (∑ᶠ (i) (_ : b.IsPos i), gl2Datum.coroot i)).comp (gl2Split (k := ℚ)).torus) ℚ = _
  rw [hy]
  rfl

/-- `u_α(1) = [[1, 1], [0, 1]]`. -/
def uPlus : Points ℚ (GL2 ℚ) ℚ :=
  Points.ofAlgHom ℚ (GL2 ℚ) (liftGL2 ![![1, 1], ![0, 1]] (by simp))

/-- `[[1, t²], [0, 1]] ∈ GL₂(ℚ[t])`, the extension of `λ(t) u_α(1) λ(t)⁻¹` to `t = 0`. -/
def qPlus : Points ℚ (GL2 ℚ) (Polynomial ℚ) :=
  Points.ofAlgHom ℚ (GL2 ℚ) (liftGL2 ![![1, Polynomial.X ^ 2], ![0, 1]] (by simp))

lemma uPlus_val (i j : Fin 2) : uPlus.val.ofConv (x i j) = ![![(1 : ℚ), 1], ![0, 1]] i j := by
  rw [uPlus, ofAlgHom_val, liftGL2_x]

lemma qPlus_val (i j : Fin 2) :
    qPlus.val.ofConv (x i j) = ![![(1 : Polynomial ℚ), Polynomial.X ^ 2], ![0, 1]] i j := by
  rw [qPlus, ofAlgHom_val, liftGL2_x]

/-- `u_α(1)` lies in the upper triangular Borel `B̌(ℚ)` of the base `{e₁ - e₂}`. -/
lemma uPlus_mem_borelSubgroup : uPlus ∈ (gl2Split (k := ℚ)).borelSubgroup gl2Base ℚ := by
  rw [borelSubgroup_gl2_eq gl2Base _ twoRhoCheck_gl2, dynamicParabolic, Subgroup.mem_comap,
    MonoidHom.mem_range]
  refine ⟨qPlus, ?_⟩
  show _ = lamPoint (1, -1) * _ * (lamPoint (1, -1))⁻¹
  rw [eq_mul_inv_iff_mul_eq]
  refine point_ext fun i j => ?_
  rw [mul_val, mul_val]
  simp only [Fin.sum_univ_two, pointsMap_val, uPlus_val, qPlus_val, lamPoint_val]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
      AlgHom.restrictScalars_apply, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X_pow,
      ← LaurentPolynomial.T_add]
  norm_num

open LaurentPolynomial in
/-- `f · t = t⁻¹ · a` with `f ∈ ℚ[t]`, `a ∈ ℚ` forces `a = 0`. -/
lemma laurent_lower {a : ℚ} {f : Polynomial ℚ}
    (h : Polynomial.toLaurent f * T 1 = T (-1) * C a) : a = 0 := by
  have e1 : (T 2 : LaurentPolynomial ℚ) = T 1 * T 1 := by rw [← T_add]; rfl
  have e2 : (T (-1) * T 1 : LaurentPolynomial ℚ) = 1 := by rw [← T_add]; rfl
  have h2 : Polynomial.toLaurent (f * Polynomial.X ^ 2) =
      Polynomial.toLaurent (Polynomial.C a) := by
    rw [map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C]
    linear_combination T 1 * h + Polynomial.toLaurent f * e1 + C a * e2
  have h3 := congrArg (fun p : Polynomial ℚ => p.coeff 0) (Polynomial.toLaurent_injective h2)
  simpa only [Polynomial.coeff_C_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow,
    OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero] using h3.symm

/-- `p ∈ P(λ)(ℚ)`, `λ = 2ρ^∨ = (-1, 1)`, is lower triangular: `p₀₁ = 0` (the `(0, 1)`
entry of `λ(t) p λ(t)⁻¹` is `t⁻² p₀₁`). -/
lemma x01_eq_zero_of_mem_dynamicParabolic {p : Points ℚ (GL2 ℚ) ℚ}
    (hp : p ∈ dynamicParabolic (lamGL2 (-1, 1)) ℚ) : p.val.ofConv (x 0 1) = 0 := by
  rw [dynamicParabolic, Subgroup.mem_comap, MonoidHom.mem_range] at hp
  obtain ⟨q, hq⟩ := hp
  change _ = lamPoint (-1, 1) * _ * (lamPoint (-1, 1))⁻¹ at hq
  rw [eq_mul_inv_iff_mul_eq] at hq
  have := congrArg (fun z : Points ℚ (GL2 ℚ) (LaurentPolynomial ℚ) => z.val.ofConv (x 0 1)) hq
  simp only [mul_val, Fin.sum_univ_two, pointsMap_val, lamPoint_val, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, zero_mul, add_zero, zero_add, AlgHom.restrictScalars_apply,
    Polynomial.toLaurentAlg_apply, IsScalarTower.toAlgHom_apply] at this
  exact laurent_lower (by rw [this, ← LaurentPolynomial.C_eq_algebraMap])

/-- The Borel condition of a datum with `Ǧ_X = Ǧ = GL₂` over `ℚ` (identity embedding), pinning
base `{e₁ - e₂}` and base `b` of `Ǧ_X`, at `R`. -/
abbrev Gl2BorelCondition (b : gl2Datum.Base) (R : Type) [CommRing R] [Algebra ℚ R] : Prop :=
  (Points.comap ℚ (BialgHom.id ℚ (GL2 ℚ)) R).range ⊓
      (gl2Split (k := ℚ)).borelSubgroup gl2Base R =
    ((gl2Split (k := ℚ)).borelSubgroup b R).map (Points.comap ℚ (BialgHom.id ℚ (GL2 ℚ)) R)

/-- The datum `Ǧ_X = Ǧ = GL₂` over `ℚ` with the opposite base `{e₂ - e₁}` and its antidominant
half-plane `{v | v(-1, 1) ≤ 0}`: every field but the Borel one holds (the Borel field is the
hypothesis `h`). -/
def gl2OppositeDatum (h : ∀ (R : Type) [CommRing R] [Algebra ℚ R], Gl2BorelCondition gl2BaseOpp R) :
    gl2DualRat.SphericalDualGroup gl2Pinning (ℤ × ℤ) gl2Coweight {v | v (-1, 1) ≤ 0} Bool XG where
  coord := GL2 ℚ
  split := gl2Split
  incl := BialgHom.id ℚ _
  incl_surjective := fun x => ⟨x, rfl⟩
  res := AddMonoidHom.id XG
  torus_comp := by rw [AddMonoidAlgebra.mapDomainBialgHom_id]; rfl
  pairing_res := fun χ l => by
    show χ l = χ (evalBasis (gl2Coweight l))
    rw [evalBasis_gl2Coweight]
  base := gl2BaseOpp
  range_inf_borelSubgroup := h
  valuationCone := by
    ext v
    refine ⟨fun hv i hi => ?_, fun hv => hv false ((gl2BaseOpp_isPos_iff false).2 rfl)⟩
    obtain rfl := (gl2BaseOpp_isPos_iff i).1 hi
    exact hv

/-- Non-instance (the Borel field): for `Ǧ_X = Ǧ = GL₂` over `ℚ` with the base `{e₂ - e₁}`
opposite to the pinning, `Ǧ_X ∩ B̌ = B̌` is not the Borel `B⁻` of that base
(`[[1, 1], [0, 1]] ∈ B̌(ℚ) \ B⁻(ℚ)`), so `gl2OppositeDatum` cannot be built.
Catalogue: rt-def-dual-group-spherical-variety. -/
theorem not_gl2BorelCondition_opposite : ¬ Gl2BorelCondition gl2BaseOpp ℚ := by
  intro h
  unfold Gl2BorelCondition at h
  rw [range_comap_id_inf] at h
  have hmap := Subgroup.mem_map_of_mem (Points.comap ℚ (BialgHom.id ℚ (GL2 ℚ)) ℚ)
    uPlus_mem_borelSubgroup
  rw [h, comap_id, Subgroup.map_id, borelSubgroup_gl2_eq gl2BaseOpp _ twoRhoCheck_gl2Opp] at hmap
  have h01 := x01_eq_zero_of_mem_dynamicParabolic (by simpa only [MonoidHom.id_apply] using hmap)
  rw [uPlus_val] at h01
  exact one_ne_zero h01

/-- Agreement (the Borel field): for `Ǧ_X = Ǧ = GL₂` over `ℚ` with the pinning's own base, the
Borel condition holds at every `ℚ`-algebra (as used in `nonempty_sphericalDualGroup_gl2`).
Catalogue: rt-def-dual-group-spherical-variety. -/
theorem gl2BorelCondition_base (R : Type) [CommRing R] [Algebra ℚ R] :
    Gl2BorelCondition gl2Base R :=
  range_comap_id_inf R _

end Borel

section LGroup

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup k H ι X Y} {E : Type u} [CommRing E] {ι' X' Y' : Type u} [Finite ι']
  [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y']
  {Gv : G.LanglandsDualGroup E ι' X' Y'} {pv : Gv.split.Pinning} {Λ : Type u}
  [AddCommGroup Λ] [Module.Finite ℤ Λ] {j : Λ →+ X} {V : Set (Λ →+ ℚ)} {ιX XX : Type u}
  [Finite ιX] [AddCommGroup XX] [Module.Finite ℤ XX]
  (S : Gv.SphericalDualGroup pv Λ j V ιX XX) {Γ : Type*} [Group Γ] (D : Gv.DualAction pv Γ)
  (hS : ∀ (γ : Γ) (R : CommAlgCat.{u} E) (g : Points E Gv.coord R),
    g ∈ S.points R → ((D.act γ).hom.app R).hom g ∈ S.points R) (R : CommAlgCat.{u} E)

/-- Characterisation (the Borel field, `Ǧ_X = Ǧ`): when `Ǧ_X ↪ Ǧ` is an isomorphism, the Borel of
the base of `Ǧ_X` maps onto the Borel `B̌(R)` of the pinning.
Catalogue: rt-def-dual-group-spherical-variety. -/
theorem map_borelSubgroup_of_bijective (h : Function.Bijective S.incl) (R : Type u) [CommRing R]
    [Algebra E R] :
    (S.split.borelSubgroup S.base R).map (S.pointsHom R) = Gv.split.borelSubgroup pv.base R := by
  change (S.split.borelSubgroup S.base R).map (Points.comap E S.incl R) = _
  rw [← S.range_inf_borelSubgroup R]
  have htop : (Points.comap E S.incl R).range = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    let e := AlgEquiv.ofBijective (S.incl : Gv.coord →ₐ[E] S.coord) h
    refine ⟨Points.ofAlgHom E S.coord ((ofConv g.val).comp e.symm.toAlgHom), Units.ext ?_⟩
    apply WithConv.ofConv_injective
    refine AlgHom.ext fun x => ?_
    change (ofConv g.val) (e.symm (e x)) = (ofConv g.val) x
    rw [e.symm_apply_apply]
  rw [htop, top_inf_eq]

/-- `γ ∈ Γ` acting on `Ǧ_X(R)` by restriction of its action on `Ǧ(R)`. -/
def restrictAct (γ : Γ) : MulAut (S.points R) where
  toFun g := ⟨((D.act γ).hom.app R).hom (g : Points E Gv.coord R), hS γ R g g.2⟩
  invFun g := ⟨((D.act γ⁻¹).hom.app R).hom (g : Points E Gv.coord R), hS γ⁻¹ R g g.2⟩
  left_inv g := Subtype.ext (by
    have h := congrArg (fun a : Aut (convPointsFunctor E Gv.coord) =>
      (a.hom.app R).hom (g : Points E Gv.coord R))
      (show D.act γ⁻¹ * D.act γ = 1 by rw [← map_mul, inv_mul_cancel, map_one])
    exact h)
  right_inv g := Subtype.ext (by
    have h := congrArg (fun a : Aut (convPointsFunctor E Gv.coord) =>
      (a.hom.app R).hom (g : Points E Gv.coord R))
      (show D.act γ * D.act γ⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
    exact h)
  map_mul' a b := Subtype.ext (map_mul _ _ _)

/-- Characterisation (formula (4.21)): `ᴸG_X(R) ≅ Ǧ_X(R) ⋊ Γ`, `Γ` acting on `Ǧ_X(R)` by
restriction of its action on `Ǧ(R)`.
Catalogue: rt-def-l-group-spherical-variety. -/
theorem lGroup_mulEquiv_semidirect :
    ∃ φ : Γ →* MulAut (S.points R), Nonempty (S.lGroup D hS R ≃* S.points R ⋊[φ] Γ) := by
  refine ⟨{ toFun := restrictAct S D hS R, map_one' := ?_, map_mul' := ?_ },
    ⟨{ toFun := fun x => ⟨⟨x.1.left, x.2⟩, x.1.right⟩
       invFun := fun y => ⟨⟨y.left.1, y.right⟩, y.left.2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_mul' := fun _ _ => SemidirectProduct.ext (Subtype.ext rfl) rfl }⟩⟩
  · refine MulEquiv.ext fun g => Subtype.ext ?_
    show ((D.act 1).hom.app R).hom g.1 = g.1
    rw [map_one]
    rfl
  · intro γ δ
    refine MulEquiv.ext fun g => Subtype.ext ?_
    show ((D.act (γ * δ)).hom.app R).hom g.1 =
      ((D.act γ).hom.app R).hom (((D.act δ).hom.app R).hom g.1)
    rw [map_mul]
    rfl

/-- Characterisation: `ᴸG_X → Γ` is surjective (every `γ` lifts to `(1, γ) ∈ ᴸG_X`).
Catalogue: rt-def-l-group-spherical-variety. -/
theorem exists_mem_lGroup_right_eq (γ : Γ) : ∃ g ∈ S.lGroup D hS R, g.right = γ :=
  ⟨SemidirectProduct.inr γ, (S.points R).one_mem, rfl⟩

/-- Agreement (`Ǧ_X = Ǧ`, e.g. `X = A` a torus): when `Ǧ_X ↪ Ǧ` is an isomorphism, `ᴸG_X` is all
of `ᴸG = Ǧ ⋊ Γ`.
Catalogue: rt-def-l-group-spherical-variety. -/
theorem lGroup_eq_top_of_bijective (h : Function.Bijective S.incl) : S.lGroup D hS R = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  let e := AlgEquiv.ofBijective (S.incl : Gv.coord →ₐ[E] S.coord) h
  refine ⟨Points.ofAlgHom E S.coord ((ofConv g.left.val).comp e.symm.toAlgHom), Units.ext ?_⟩
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun x => ?_
  change (ofConv g.left.val) (e.symm (e x)) = (ofConv g.left.val) x
  rw [e.symm_apply_apply]

end LGroup

section Antidiagonal

/-- The empty root pairing on `(Hom(ℤ², ℤ), ℤ²)`: the root datum of `𝔾_m²`. -/
def emptyPairing2 : RootPairing Empty ℤ XG (ℤ × ℤ) where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of `emptyPairing2`. -/
def emptyBase2 : emptyPairing2.Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- The split torus `𝔾_m² = Spec k[Hom(ℤ², ℤ)]`, split reductive with no roots. -/
def splitTorus2 (k : Type) [CommRing k] :
    SplitReductiveGroup k (AddMonoidAlgebra k XG) Empty XG (ℤ × ℤ) where
  rootDatum := emptyPairing2
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, emptyBase2, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil _ _ x).symm.trans (hxy.trans (bigCellMap_nil _ _ y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]; rfl⟩⟩

/-- The pinning of `𝔾_m²` (no simple roots). -/
def gm2Pinning (k : Type) [CommRing k] : (splitTorus2 k).Pinning :=
  ⟨emptyBase2, fun i => i.1.elim, fun i => i.1.elim⟩

/-- The root datum of `𝔾_m²` is its own dual. -/
def torus2EquivFlip : RootPairing.Equiv emptyPairing2 emptyPairing2.flip where
  weightMap := evalBasis
  coweightMap := evalBasis
  indexEquiv := Equiv.refl Empty
  weight_coweight_transpose := by
    ext χ ψ
    simp only [RootPairing.flip, LinearMap.coe_comp, Function.comp_apply]
    simp [emptyPairing2]
    rw [dual_apply_pair χ (ψ (1, 0)) (ψ (0, 1)), dual_apply_pair ψ (χ (1, 0)) (χ (0, 1))]
    ring
  root_weightMap := funext fun i => i.elim
  coroot_coweightMap := funext fun i => i.elim
  bijective_weightMap := bijective_evalBasis
  bijective_coweightMap := bijective_evalBasis

/-- The dual `𝔾_m²` over `E` of the split torus `𝔾_m²` over `k`. -/
def torus2Dual (E : Type) [CommRing E] (k : Type) [CommRing k] :
    (splitTorus2 k).LanglandsDualGroup E Empty XG (ℤ × ℤ) where
  coord := AddMonoidAlgebra E XG
  split := splitTorus2 E
  equiv := torus2EquivFlip

/-- Restriction of characters along `𝔾_m → 𝔾_m²`, `t ↦ (t, t⁻¹)`: `χ ↦ χ(1, -1)`. -/
def antiRes : XG →+ ℤ where
  toFun χ := χ (1, -1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `j : ℤ → X^*(T) ≅ ℤ²`, `l ↦ (l, -l)` (the cocharacters of the antidiagonal). -/
def antiCoweight : ℤ →+ XG :=
  gl2Coweight.comp ((AddMonoidHom.id ℤ).prod (-AddMonoidHom.id ℤ))

lemma antiRes_comp_zmultiplesHom : antiRes.comp (zmultiplesHom XG e₁) = AddMonoidHom.id ℤ :=
  AddMonoidHom.ext fun n => by simp [antiRes]

lemma mapDomain_antiRes_surjective (E : Type) [CommRing E] (y : AddMonoidAlgebra E ℤ) :
    AddMonoidAlgebra.mapDomainBialgHom E antiRes
      (AddMonoidAlgebra.mapDomainBialgHom E (zmultiplesHom XG e₁) y) = y := by
  rw [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, antiRes_comp_zmultiplesHom,
    AddMonoidAlgebra.mapDomainBialgHom_id]
  rfl

/-- The datum `Ǧ_X = 𝔾_m ↪ Ǧ = 𝔾_m²`, `g ↦ (g, g⁻¹)` (Example 4.8.2 at `n = 1`), with no roots
and `V_X` everything. -/
def antidiagonalDatum (E : Type) [CommRing E] (k : Type) [CommRing k] :
    (torus2Dual E k).SphericalDualGroup (gm2Pinning E) ℤ antiCoweight Set.univ Empty ℤ where
  coord := AddMonoidAlgebra E ℤ
  split := splitTorus E
  incl := AddMonoidAlgebra.mapDomainBialgHom E antiRes
  incl_surjective y := ⟨AddMonoidAlgebra.mapDomainBialgHom E (zmultiplesHom XG e₁) y,
    mapDomain_antiRes_surjective E y⟩
  res := antiRes
  torus_comp := rfl
  pairing_res χ l := by
    show χ (1, -1) * l = χ (evalBasis (antiCoweight l))
    rw [antiCoweight, AddMonoidHom.comp_apply, evalBasis_gl2Coweight]
    simp only [AddMonoidHom.prod_apply, AddMonoidHom.id_apply, AddMonoidHom.neg_apply]
    rw [dual_apply_pair χ l (-l), dual_apply_pair χ 1 (-1)]
    ring
  base := emptyBase ℤ
  range_inf_borelSubgroup R := by
    intro _ _
    have h1 : (torus2Dual E k).split.borelSubgroup (gm2Pinning E).base R = ⊤ :=
      borelSubgroup_torus_eq_top (splitTorus2 E) _ R
    have h2 : (splitTorus E).borelSubgroup (emptyBase ℤ) R = ⊤ :=
      borelSubgroup_torus_eq_top (splitTorus E) _ R
    rw [h1, h2, inf_top_eq]
    exact MonoidHom.range_eq_map _
  valuationCone := (Set.eq_univ_of_forall fun _ i => i.elim).symm

/-- Test (the group case `X = H` under `H × H`, at `H = 𝔾_m`): for `G = 𝔾_m × 𝔾_m`,
`A → A_X` is `(a, b) ↦ ab⁻¹` and `j(l) = (l, -l)`, so `Ǎ_X → Ť` is `t ↦ (t, t⁻¹)`, the
diagonal `Ȟ` under this action convention (the Chevalley involution of `𝔾_m` is inversion);
there are no spherical roots, so `V_X` is everything.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.2, unnumbered prose, p. 83-84.
Catalogue: rt-def-dual-group-spherical-variety. -/
theorem nonempty_sphericalDualGroup_groupCase (E : Type) [CommRing E] (k : Type)
    [CommRing k] :
    Nonempty ((torus2Dual E k).SphericalDualGroup (gm2Pinning E) ℤ antiCoweight Set.univ
      Empty ℤ) :=
  ⟨antidiagonalDatum E k⟩

section Values

variable {E R M : Type} [CommRing E] [CommRing R] [Algebra E R] [AddCommGroup M]
  (p : Points E (AddMonoidAlgebra E M) R)

lemma val_single_add (a b : M) :
    p.val.ofConv (AddMonoidAlgebra.single (a + b) 1) =
      p.val.ofConv (AddMonoidAlgebra.single a 1) * p.val.ofConv (AddMonoidAlgebra.single b 1) := by
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

lemma val_single_zero : p.val.ofConv (AddMonoidAlgebra.single (0 : M) (1 : E)) = 1 := by
  rw [← AddMonoidAlgebra.one_def, map_one]

lemma val_single_zsmul_eq_one (v : M) (hv : p.val.ofConv (AddMonoidAlgebra.single v 1) = 1)
    (m : ℤ) : p.val.ofConv (AddMonoidAlgebra.single (m • v) 1) = 1 := by
  induction m using Int.induction_on with
  | zero => rw [zero_smul, val_single_zero]
  | succ n ih => rw [add_smul, one_smul, val_single_add, ih, hv, one_mul]
  | pred n ih =>
    have h := val_single_add p ((-(n : ℤ) - 1) • v) v
    rw [show (-(n : ℤ) - 1) • v + v = -(n : ℤ) • v by rw [sub_smul, one_smul, sub_add_cancel],
      ih, hv, mul_one] at h
    exact h.symm

end Values

/-- The points of `𝔾_m ↪ 𝔾_m²`, `g ↦ (g, g⁻¹)`, are the `(a, b)` with `ab = 1`. -/
lemma mem_points_antidiagonal_iff (E k R : Type) [CommRing E] [CommRing k] [CommRing R]
    [Algebra E R] (p : Points E (AddMonoidAlgebra E XG) R) :
    p ∈ (antidiagonalDatum E k).points R ↔
      p.val.ofConv (AddMonoidAlgebra.single e₁ 1) *
        p.val.ofConv (AddMonoidAlgebra.single e₂ 1) = 1 := by
  constructor
  · rintro ⟨h, rfl⟩
    refine (show ∀ h' : Points E (AddMonoidAlgebra E ℤ) R,
        h'.val.ofConv (AddMonoidAlgebra.mapDomainBialgHom E antiRes
            (AddMonoidAlgebra.single e₁ 1)) *
          h'.val.ofConv (AddMonoidAlgebra.mapDomainBialgHom E antiRes
            (AddMonoidAlgebra.single e₂ 1)) = 1 from fun h' => ?_) h
    rw [AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.mapDomainBialgHom_single,
      ← val_single_add, show antiRes e₁ + antiRes e₂ = 0 from rfl, val_single_zero]
  · intro hp
    refine ⟨Points.comap E (AddMonoidAlgebra.mapDomainBialgHom E (zmultiplesHom XG e₁)) R p, ?_⟩
    refine Units.ext (WithConv.ofConv_injective
      (AddMonoidAlgebra.algHom_ext (fun χ => ?_) (Subsingleton.elim _ _)))
    change p.val.ofConv (AddMonoidAlgebra.mapDomainBialgHom E (zmultiplesHom XG e₁)
      (AddMonoidAlgebra.mapDomainBialgHom E antiRes (AddMonoidAlgebra.single χ 1))) =
        p.val.ofConv (AddMonoidAlgebra.single χ 1)
    rw [AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.mapDomainBialgHom_single]
    have hχ : χ = zmultiplesHom XG e₁ (antiRes χ) + χ (0, 1) • (e₁ + e₂) := by
      refine LinearMap.ext fun ⟨a, b⟩ => ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zmultiplesHom_apply,
        LinearMap.fst_apply, LinearMap.snd_apply]
      rw [dual_apply_pair χ a b, show antiRes χ = χ (1, -1) from rfl, dual_apply_pair χ 1 (-1)]
      ring
    conv_rhs => rw [hχ]
    rw [val_single_add, val_single_zsmul_eq_one p _ (by rw [val_single_add]; exact hp), mul_one]

/-- The generator of `ℤ/2`, written multiplicatively. -/
abbrev gen2 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

lemma eq_one_or_eq_gen2 (γ : Multiplicative (ZMod 2)) : γ = 1 ∨ γ = gen2 := by
  revert γ; decide

open Classical in
/-- The homomorphism `ℤ/2 → M` sending the generator to an element `x` with `x² = 1`. -/
def zmod2Hom {M : Type*} [Group M] (x : M) (hx : x * x = 1) : Multiplicative (ZMod 2) →* M where
  toFun γ := if γ = 1 then 1 else x
  map_one' := if_pos rfl
  map_mul' γ δ := by
    rcases eq_one_or_eq_gen2 γ with rfl | rfl <;> rcases eq_one_or_eq_gen2 δ with rfl | rfl <;>
      simp [hx, show gen2 ≠ 1 by decide, show gen2 * gen2 = 1 by decide]

lemma zmod2Hom_gen2 {M : Type*} [Group M] (x : M) (hx : x * x = 1) : zmod2Hom x hx gen2 = x := by
  exact ite_cond_eq_false (1 : M) x (eq_false (show gen2 ≠ 1 by decide))

/-- `χ ↦ χ ∘ swap` on `X^*(𝔾_m²) = Hom(ℤ², ℤ)`. -/
def swapX : XG →+ XG :=
  (LinearEquiv.prodComm ℤ ℤ ℤ).dualMap.toLinearMap.toAddMonoidHom

lemma swapX_swapX : swapX.comp swapX = AddMonoidHom.id XG :=
  AddMonoidHom.ext fun _ => LinearMap.ext fun _ => rfl

/-- The swap of the factors of the root datum of `𝔾_m²`. -/
def swapRootAut : emptyPairing2.Aut where
  weightMap := (LinearEquiv.prodComm ℤ ℤ ℤ).dualMap.toLinearMap
  coweightMap := (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
  indexEquiv := Equiv.refl Empty
  weight_coweight_transpose := by
    ext χ <;> simp [RootPairing.flip, emptyPairing2]
  root_weightMap := funext fun i => i.elim
  coroot_coweightMap := funext fun i => i.elim
  bijective_weightMap := (LinearEquiv.prodComm ℤ ℤ ℤ).dualMap.bijective
  bijective_coweightMap := (LinearEquiv.prodComm ℤ ℤ ℤ).bijective

lemma swapRootAut_mul_self : swapRootAut * swapRootAut = 1 := by
  ext x <;> rfl

/-- The bialgebra automorphism of `E[Hom(ℤ², ℤ)]` swapping the factors of `𝔾_m²`. -/
def swapBialg (E : Type) [CommRing E] : AddMonoidAlgebra E XG →ₐc[E] AddMonoidAlgebra E XG :=
  AddMonoidAlgebra.mapDomainBialgHom E swapX

lemma comap_swapBialg_comap_swapBialg (E R : Type) [CommRing E] [CommRing R] [Algebra E R]
    (g : Points E (AddMonoidAlgebra E XG) R) :
    Points.comap E (swapBialg E) R (Points.comap E (swapBialg E) R g) = g :=
  Units.ext (congrArg WithConv.toConv (AlgHom.ext fun h => congrArg g.val.ofConv (by
    change AddMonoidAlgebra.mapDomainBialgHom E swapX (AddMonoidAlgebra.mapDomainBialgHom E swapX h)
      = h
    rw [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, swapX_swapX,
      AddMonoidAlgebra.mapDomainBialgHom_id]
    rfl)))

/-- The swap `(a, b) ↦ (b, a)` as an automorphism of the group functor `𝔾_m²`. -/
def swapAut (E : Type) [CommRing E] : Aut (convPointsFunctor E (AddMonoidAlgebra E XG)) :=
  NatIso.ofComponents
    (fun R => MulEquiv.toGrpIso
      { Points.comap E (swapBialg E) R with
        invFun := Points.comap E (swapBialg E) R
        left_inv := comap_swapBialg_comap_swapBialg E R
        right_inv := comap_swapBialg_comap_swapBialg E R })
    (fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl))

lemma swapAut_mul_self (E : Type) [CommRing E] : swapAut E * swapAut E = 1 :=
  Iso.ext (NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g =>
    comap_swapBialg_comap_swapBialg E R g)))

lemma isDualPinnedAut_one_torus2 (E k : Type) [CommRing E] [CommRing k] :
    (torus2Dual E k).IsDualPinnedAut (gm2Pinning E) 1 1 := by
  refine ⟨fun R t => ?_, Equiv.refl _, fun i => i.1.elim⟩
  change torusPoint _ t = torusPoint _ _
  congr 1
  refine MonoidHom.ext fun x => congrArg t ?_
  change x = Multiplicative.ofAdd ((RootPairing.Equiv.weightEquiv _ _ (torus2Dual E k).equiv).symm
    ((RootPairing.Equiv.weightEquiv _ _ (torus2Dual E k).equiv) (Multiplicative.toAdd x)))
  simp

/-- The swap on the dual `𝔾_m²` is the pinned automorphism dual to the swap of the root datum. -/
lemma isDualPinnedAut_swap (E k : Type) [CommRing E] [CommRing k] :
    (torus2Dual E k).IsDualPinnedAut (gm2Pinning E) swapRootAut (swapAut E) := by
  refine ⟨fun R t => ?_, Equiv.refl _, fun i => i.1.elim⟩
  refine Units.ext (congrArg WithConv.toConv
    (AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)))
  change AddMonoidAlgebra.lift E R XG t (swapBialg E (AddMonoidAlgebra.single n 1)) =
    AddMonoidAlgebra.lift E R XG (t.comp _) (AddMonoidAlgebra.single n 1)
  rw [swapBialg, AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.lift_single,
    AddMonoidAlgebra.lift_single, MonoidHom.comp_apply]
  refine congrArg (fun x => (1 : E) • t x) ?_
  change Multiplicative.ofAdd (swapX n) = Multiplicative.ofAdd
    ((RootPairing.Equiv.weightEquiv _ _ torus2EquivFlip).symm (RootPairing.Equiv.coweightEquiv _ _
      swapRootAut (RootPairing.Equiv.weightEquiv _ _ torus2EquivFlip n)))
  congr 1
  exact ((RootPairing.Equiv.weightEquiv _ _ torus2EquivFlip).eq_symm_apply).mpr rfl

/-- `ℤ/2` acting on `𝔾_m²` (root datum and dual group) by swapping the factors: the dual action
of the quadratic Weil restriction `Res_{F'/F} 𝔾_m`. -/
def swapDualAction (E k : Type) [CommRing E] [CommRing k] :
    (torus2Dual E k).DualAction (gm2Pinning E) (Multiplicative (ZMod 2)) where
  onRootDatum := zmod2Hom swapRootAut swapRootAut_mul_self
  act := zmod2Hom (swapAut E) (swapAut_mul_self E)
  isDualPinnedAut γ := by
    rcases eq_one_or_eq_gen2 γ with rfl | rfl
    · rw [map_one, map_one]
      exact isDualPinnedAut_one_torus2 E k
    · erw [zmod2Hom_gen2, zmod2Hom_gen2]
      exact isDualPinnedAut_swap E k

/-- The swap preserves `Ǧ_X = {(a, a⁻¹)}`. -/
lemma antidiagonal_stable (E k : Type) [CommRing E] [CommRing k] (γ : Multiplicative (ZMod 2))
    (R : CommAlgCat.{0} E) (g : Points E (torus2Dual E k).coord R)
    (hg : g ∈ (antidiagonalDatum E k).points R) :
    (((swapDualAction E k).act γ).hom.app R).hom g ∈ (antidiagonalDatum E k).points R := by
  rcases eq_one_or_eq_gen2 γ with rfl | rfl
  · rw [map_one]
    exact hg
  · change (((zmod2Hom (swapAut E) (swapAut_mul_self E)) gen2).hom.app R).hom g ∈ _
    rw [zmod2Hom_gen2]
    replace hg := (mem_points_antidiagonal_iff E k R g).1 hg
    refine (mem_points_antidiagonal_iff E k R _).2 ?_
    change g.val.ofConv (swapBialg E (AddMonoidAlgebra.single e₁ 1)) *
      g.val.ofConv (swapBialg E (AddMonoidAlgebra.single e₂ 1)) = 1
    rw [swapBialg, AddMonoidAlgebra.mapDomainBialgHom_single,
      AddMonoidAlgebra.mapDomainBialgHom_single, mul_comm]
    exact hg

/-- Test (Example 4.8.2 at `n = 1`, `X = 𝔾_m \ Res_{F'/F} 𝔾_m`): for `Ǧ = 𝔾_m²` with `ℤ/2`
swapping the factors and `Ǧ_X = 𝔾_m ↪ Ǧ`, `g ↦ (g, g⁻¹)`, `ᴸG_X(R)` is the set of
`((a, b), γ)` with `ab = 1`: `Ǧ_X(R) ⋊ Γ` embedded by `(g, γ) ↦ ((g, g⁻¹), γ)`.
Catalogue: rt-def-l-group-spherical-variety. -/
theorem mem_lGroup_antidiagonal_iff (E k : Type) [CommRing E] [CommRing k] (R : CommAlgCat.{0} E)
    (x : LanglandsDual.SemidirectLGroup (swapDualAction E k).act R) :
    x ∈ (antidiagonalDatum E k).lGroup (swapDualAction E k) (antidiagonal_stable E k) R ↔
      (x.left : Points E (AddMonoidAlgebra E XG) R).val.ofConv (AddMonoidAlgebra.single e₁ 1) *
        (x.left : Points E (AddMonoidAlgebra E XG) R).val.ofConv
          (AddMonoidAlgebra.single e₂ 1) = 1 :=
  mem_points_antidiagonal_iff E k R x.left

end Antidiagonal

section Pinned

variable (k : Type) [Field k]

/-- An `ε`-derivation kills `1`. -/
theorem apply_one_eq_zero {H : Type*} [CommRing H] [HopfAlgebra k H] (ξ : tangentAtOne k H) :
    (ξ : H →ₗ[k] k) 1 = 0 := by
  have h := (mem_tangentAtOne k H).1 ξ.2 1 1
  simp only [mul_one, Bialgebra.counit_one, one_mul] at h
  linear_combination -h

/-- The point `Spec k` with trivial action, zero bracket and zero moment map. -/
def pointSpace (H : Type*) [CommRing H] [HopfAlgebra k H] : HamiltonianSpace k H k where
  coaction := Algebra.TensorProduct.includeRight
  coassoc := by ext; simp [Algebra.TensorProduct.one_def]
  counit := by ext; simp
  poisson :=
    { bracket := 0
      bracket_self _ := rfl
      jacobi _ _ _ := by simp
      leibniz _ _ _ := by simp }
  nondegenerate := by
    refine ⟨fun a b _ => Subsingleton.elim a b, fun D => ⟨0, ?_⟩⟩
    rw [map_zero]
    ext x
    exact (D.map_algebraMap x).symm
  symplectic _ _ := by
    have h : LinearMap.BilinMap.baseChange H (0 : k →ₗ[k] k →ₗ[k] k) = 0 := by ext; simp
    rw [h]
    simp
  comoment := 0
  isMoment ξ f := by simp [apply_one_eq_zero]
  equivariant _ _ _ _ := by simp
  equivariant_point _ _ _ _ _ _ _ := by simp

/-- Degenerate (`G` a torus): the canonical nilpotent of the (empty) pinning of `𝔾_m` is `0`.
Catalogue: rt-def-pinned-hyperspherical-g-space. -/
theorem isPrincipalNilpotent_gm_iff (f : Module.Dual k (tangentAtOne k (AddMonoidAlgebra k ℤ))) :
    (gmPinning k).IsPrincipalNilpotent f ↔ f = 0 := by
  constructor
  · intro hf
    exact LinearMap.ext fun ξ => hf.1 ξ ξ.1 rfl
  · rintro rfl
    exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun i => i.1.elim⟩

/-- Degenerate: the point, with zero moment map, is a pinned Hamiltonian `𝔾_m`-space.
Catalogue: rt-def-pinned-hyperspherical-g-space. -/
theorem nonempty_pinnedHamiltonianSpace_gm :
    Nonempty (PinnedHamiltonianSpace (splitTorus k) (gmPinning k) k) :=
  ⟨{ toHamiltonianSpace := pointSpace k _
     point := AlgHom.id k k
     isPrincipalNilpotent := (isPrincipalNilpotent_gm_iff k _).2 (LinearMap.comp_zero _) }⟩

/-- The cotangent bundle of the standard representation of `GL₂`, with the point
`((0, 1), (1, 0))`, is a pinned Hamiltonian `GL₂`-space.
Catalogue: rt-def-pinned-hyperspherical-g-space. -/
theorem nonempty_pinnedHamiltonianSpace_gl2 : Nonempty (PinnedHamiltonianSpace
    (gl2Split (k := ℚ)) gl2Pinning (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)) :=
  ⟨ComplementaryLemmas.StandardGL2.stdPinnedSpace⟩

/-- `u_α(y)(0) = ε`: the root homomorphism of `GL₂` is pointed. -/
lemma coeff_zero_rootHomGL2 (a : GL2 k) :
    (rootHomGL2 k true a).coeff 0 = Coalgebra.counit (R := k) a := by
  have hc : (Polynomial.aeval (0 : k)).comp (rootHomGL2 k true) =
      Bialgebra.counitAlgHom k (GL2 k) := by
    refine algHom_ext fun i j => ?_
    rw [AlgHom.comp_apply, rootHomGL2_true_x, counit_x]
    fin_cases i <;> fin_cases j <;> simp
  rw [Polynomial.coeff_zero_eq_aeval_zero, ← AlgHom.comp_apply, hc,
    Bialgebra.counitAlgHom_apply]

/-- The tangent vector `e_α = du_α(∂_y)` of the simple root homomorphism of `GL₂`. -/
def eAlpha : tangentAtOne k (GL2 k) :=
  ⟨Polynomial.lcoeff k 1 ∘ₗ (rootHomGL2 k true).toLinearMap, (mem_tangentAtOne k _).2 fun a b => by
    have hanti : (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by
      decide
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.lcoeff_apply, map_mul,
      Polynomial.coeff_mul, hanti]
    rw [Finset.sum_pair (by decide), coeff_zero_rootHomGL2, coeff_zero_rootHomGL2]
    ring⟩

/-- Non-instance: `0 ∈ 𝔤^*` is not the canonical nilpotent of the pinning of `GL₂`.
Catalogue: rt-def-pinned-hyperspherical-g-space. -/
theorem not_isPrincipalNilpotent_gl2_zero : ¬ (gl2Pinning (k := k)).IsPrincipalNilpotent 0 := by
  rintro ⟨-, -, h⟩
  exact zero_ne_one (α := k) (h ⟨true, Finset.mem_singleton_self true⟩ (eAlpha k) rfl)

/-- Non-instance: a pinned Hamiltonian `GL₂`-space has a nonzero moment map (so the point, with
the zero moment map, is not one).
Catalogue: rt-def-pinned-hyperspherical-g-space. -/
theorem comoment_ne_zero_gl2 {A : Type*} [CommRing A] [Algebra k A]
    (P : PinnedHamiltonianSpace (gl2Split (k := k)) gl2Pinning A) : P.comoment ≠ 0 := by
  intro h
  apply not_isPrincipalNilpotent_gl2_zero k
  have := P.isPrincipalNilpotent
  rwa [h, LinearMap.comp_zero] at this

end Pinned

section SplitForm

/-- The ring-valued functor `R ↦ R / 3R`. -/
def modThreeRing : CommRingCat.{0} ⥤ CommRingCat.{0} where
  obj R := .of (R ⧸ Ideal.span {(3 : R)})
  map {R S} f := CommRingCat.ofHom (Ideal.quotientMap (I := Ideal.span {(3 : R)})
    (Ideal.span {(3 : S)}) f.hom (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_ofNat]
      exact Ideal.mem_span_singleton_self 3))
  map_id R := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

/-- The functor `R ↦ R / 3R` of sets. -/
def modThree : CommRingCat.{0} ⥤ Type := modThreeRing ⋙ forget CommRingCat

/-- Base change `ℤ[1/N] → F` of `R ↦ R` sends the integer `b` to `b`. -/
lemma forget_map_awayNatHom (N : ℕ) (F : Type) [Field F] (hF : (N : F) ≠ 0) (b : ℤ) :
    (forget CommRingCat.{0}).map (CommRingCat.awayNatHom N F hF)
      (algebraMap ℤ (Localization.Away (N : ℤ)) b) = (b : F) := by
  change IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom F) (by simpa using hF)
    (algebraMap ℤ (Localization.Away (N : ℤ)) b) = _
  rw [IsLocalization.Away.lift_eq]
  simp

/-- Every element of `ℤ[1/1]` is an integer. -/
lemma exists_eq_algebraMap (d : Localization.Away ((1 : ℕ) : ℤ)) :
    ∃ b : ℤ, d = algebraMap ℤ _ b := by
  obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers ((1 : ℕ) : ℤ)) d
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
  have hs1 : (s : ℤ) = 1 := by rw [← hn, Nat.cast_one, one_pow]
  refine ⟨b, ?_⟩
  simpa only [hs1, map_one, mul_one] using hs

/-- Computation (`N = 1`, data `R ↦ R`): the distinguished split form over `F` of an
integral datum `a ∈ ℂ` is its reduction `a ∈ F`.
Catalogue: rt-def-distinguished-split-form-hyperspherical-variety. -/
theorem isDistinguishedSplitForm_intCast (F : Type) [Field F] (a : ℤ) :
    (forget CommRingCat.{0}).IsDistinguishedSplitForm 1 Set.univ (a : ℂ) (F := F) (by simp)
      (a : F) := by
  refine ⟨⟨algebraMap ℤ (Localization.Away ((1 : ℕ) : ℤ)) a, trivial,
    forget_map_awayNatHom _ _ _ a, forget_map_awayNatHom _ _ _ a⟩, fun d _ hd => ?_⟩
  obtain ⟨b, rfl⟩ := exists_eq_algebraMap d
  rw [forget_map_awayNatHom] at hd ⊢
  rw [Int.cast_injective hd]

/-- Non-instance (existence): the datum `1/2 ∈ ℂ` has no form over `ℤ[1/1] = ℤ`, hence no
distinguished split form over any `F`.
Catalogue: rt-def-distinguished-split-form-hyperspherical-variety. -/
theorem not_isDistinguishedSplitForm_half (F : Type) [Field F] (dF : F) :
    ¬ (forget CommRingCat.{0}).IsDistinguishedSplitForm 1 Set.univ (1 / 2 : ℂ) (F := F) (by simp)
      dF := by
  rintro ⟨⟨d, -, hd, -⟩, -⟩
  obtain ⟨b, rfl⟩ := exists_eq_algebraMap d
  rw [forget_map_awayNatHom] at hd
  have h2 : ((2 * b : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [hd]
    norm_num
  have h3 := Int.cast_injective h2
  omega

/-- Non-instance (uniqueness): for data `R ↦ R/3R` over `ℤ[1/1]`, all data become equal over
`ℂ` but not over `𝔽₃`, so no datum over `𝔽₃` is a distinguished split form.
Catalogue: rt-def-distinguished-split-form-hyperspherical-variety. -/
theorem not_isDistinguishedSplitForm_modThree (dC : modThree.obj (.of ℂ))
    (dF : modThree.obj (.of (ZMod 3))) :
    ¬ modThree.IsDistinguishedSplitForm 1 Set.univ dC (F := ZMod 3) (by simp) dF := by
  rintro ⟨-, huniq⟩
  have hC : Subsingleton (modThree.obj (.of ℂ)) := by
    change Subsingleton (ℂ ⧸ Ideal.span {(3 : ℂ)})
    rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]
    exact (by norm_num : (3 : ℂ) ≠ 0).isUnit
  have h0 := huniq
    (Ideal.Quotient.mk (Ideal.span {(3 : Localization.Away ((1 : ℕ) : ℤ))}) 0) trivial
    (Subsingleton.elim _ _)
  have h1 := huniq
    (Ideal.Quotient.mk (Ideal.span {(3 : Localization.Away ((1 : ℕ) : ℤ))}) 1) trivial
    (Subsingleton.elim _ _)
  have h : Ideal.Quotient.mk (Ideal.span {(3 : ZMod 3)})
      ((CommRingCat.awayNatHom 1 (ZMod 3) (by simp)).hom 1) =
      Ideal.Quotient.mk (Ideal.span {(3 : ZMod 3)})
        ((CommRingCat.awayNatHom 1 (ZMod 3) (by simp)).hom 0) :=
    h1.trans h0.symm
  rw [map_one, map_zero, Ideal.Quotient.eq, sub_zero, Ideal.mem_span_singleton] at h
  change (3 : ZMod 3) ∣ 1 at h
  obtain ⟨c, hc⟩ := h
  revert c
  decide

/-- The forms of `𝔾_m` split by a square root: `R ↦ Rˣ / (Rˣ)²`, the class of `u` being the norm one
torus of `R[√u]` and the class of `1` the split torus. -/
def quadraticTori : CommRingCat.{0} ⥤ Type where
  obj R := Rˣ ⧸ (powMonoidHom 2 : Rˣ →* Rˣ).range
  map {R S} f := TypeCat.ofHom (QuotientGroup.map _ _ (Units.map f.hom.toMonoidHom) (by
    rintro _ ⟨u, rfl⟩
    exact ⟨Units.map f.hom.toMonoidHom u, by simp⟩))
  map_id R := by ext x; induction x using QuotientGroup.induction_on; rfl
  map_comp f g := by ext x; induction x using QuotientGroup.induction_on; rfl

/-- Over `ℂ` every torus of rank one is split. -/
lemma quadraticTori_complex (x y : quadraticTori.obj (.of ℂ)) : x = y := by
  induction x using QuotientGroup.induction_on with | H x =>
  induction y using QuotientGroup.induction_on with | H y =>
  refine QuotientGroup.eq.2 ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) ((x⁻¹ * y : ℂˣ) : ℂ) (n := 2)
    (by norm_num)
  have hz0 : z ≠ 0 := by rintro rfl; exact (x⁻¹ * y).ne_zero (by rw [← hz]; simp)
  exact ⟨Units.mk0 z hz0, Units.ext hz⟩

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The distinguished split form of `𝔾_m` over `𝔽₃` is `𝔾_m`.
Catalogue: rt-def-distinguished-split-form-hyperspherical-variety. -/
theorem isDistinguishedSplitForm_splitTorus (dC : quadraticTori.obj (.of ℂ)) :
    quadraticTori.IsDistinguishedSplitForm 2 {QuotientGroup.mk 1} dC (F := ZMod 3) (by decide)
      (QuotientGroup.mk 1) :=
  have h : quadraticTori.map (CommRingCat.awayNatHom 2 (ZMod 3) (by decide))
      (QuotientGroup.mk 1) = QuotientGroup.mk 1 := congrArg QuotientGroup.mk (map_one (Units.map _))
  ⟨⟨QuotientGroup.mk 1, rfl, quadraticTori_complex _ _, h⟩, fun _ hd _ => hd ▸ h⟩

/-- The split data must be singled out: among all tori over `ℤ[1/2]` the norm one torus of
`ℤ[1/2, √-1]` agrees with `𝔾_m` over `ℂ` and differs from it over `𝔽₃`.
Catalogue: rt-def-distinguished-split-form-hyperspherical-variety. -/
theorem not_isDistinguishedSplitForm_quadraticTori (dC : quadraticTori.obj (.of ℂ))
    (dF : quadraticTori.obj (.of (ZMod 3))) :
    ¬ quadraticTori.IsDistinguishedSplitForm 2 Set.univ dC (F := ZMod 3) (by decide) dF := by
  rintro ⟨-, h⟩
  have h1 := h (QuotientGroup.mk 1) trivial (quadraticTori_complex _ _)
  have h2 := h (QuotientGroup.mk (-1)) trivial (quadraticTori_complex _ _)
  obtain ⟨u, hu⟩ := QuotientGroup.eq.1 (h1.trans h2.symm)
  have hu := congrArg Units.val hu
  have key : ∀ a : ZMod 3, a ^ 2 ≠ -1 := by decide
  refine key (u : ZMod 3) ?_
  simpa using hu

end SplitForm

end DualGroupSanity

end
