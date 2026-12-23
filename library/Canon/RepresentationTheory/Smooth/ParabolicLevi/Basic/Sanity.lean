import Canon.RepresentationTheory.Smooth.ParabolicLevi.Basic
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Canon.AlgebraicGeometry.Group.Cocharacter.Sanity

universe u w

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGroup

namespace ParabolicLevi

/-- `𝔾_m = Res_{ℚ/ℚ} 𝔾_m` over `ℚ`, the group of the cocharacters `μ`. -/
abbrev Gm : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  AlgebraicTorus.weilRestrictionGm (F := ℚ) ℚ ⋙ forget₂ CommGrpCat GrpCat

/-- Inversion `t ↦ t⁻¹` on `𝔾_m = Res_{k/k} 𝔾_m` (natural, as `𝔾_m` is commutative). -/
def gmInv {k : Type u} [Field k] :
    AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶
      AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat where
  app S := GrpCat.ofHom
    { toFun := fun t => t⁻¹
      map_one' := inv_one
      map_mul' := fun a b => mul_inv a b }
  naturality S S' f := by
    ext x
    exact map_inv ((AlgebraicTorus.weilRestrictionGm (F := k) k).map f).hom x

end ParabolicLevi

open ParabolicLevi

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The Levi component lies in the parabolic: `P ∈ P(M) → M ≤ P`. Catches a Levi condition
`M = Z_G(λ)` replaced by something not contained in `P_G(λ)` (e.g. `Z_G(-λ)` read as `P_G(-λ)`).
Catalogue: nt-not-set-of-parabolic-subgroups-with-a-given-levi-factor. -/
theorem le_of_mem_parabolicsWithLevi {M P : ∀ R : CommAlgCat.{u} k, Subgroup (G.obj R)}
    (hP : P ∈ parabolicsWithLevi M) (R : CommAlgCat.{u} k) : M R ≤ P R := by
  obtain ⟨μ, rfl, rfl⟩ := hP
  intro g hg
  have hc : Commute _ _ := hg (CommAlgCat.of k (LaurentPolynomial R))
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (LaurentPolynomial R)))
    (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
      (B := LaurentPolynomial R)).toMonoidHom (LaurentPolynomial.isUnit_T 1).unit)
  have hfac : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R)) ≫
      CommAlgCat.ofHom ((Polynomial.toLaurentAlg (R := R)).restrictScalars k) =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => (Polynomial.toLaurentAlg (R := R)).commutes r)
  show cocharacterConj μ R g ∈ (G.map (CommAlgCat.ofHom
    ((Polynomial.toLaurentAlg (R := R)).restrictScalars k))).hom.range
  refine ⟨(G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R)))).hom g, ?_⟩
  have hconj : cocharacterConj μ R g =
      (G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (LaurentPolynomial R)))).hom g := by
    simp only [cocharacterConj, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [hc.symm.eq, mul_inv_cancel_right]
  rw [hconj, ← hfac, G.map_comp]
  rfl

private theorem cocharacterLevi_Gm (μ : Gm ⟶ Gm) (R : CommAlgCat.{0} ℚ) :
    cocharacterLevi μ R = ⊤ :=
  eq_top_iff.2 fun _ _ S _ _ => @mul_comm (ℚ ⊗[ℚ] S)ˣ _ _ _

/-- `G ∈ P(G)` for `G = 𝔾_m` (degenerate: a torus is its own Levi and its own parabolic).
Catches a `P(M)` requiring a proper parabolic or a nontrivial cocharacter.
Catalogue: nt-not-set-of-parabolic-subgroups-with-a-given-levi-factor. -/
theorem top_mem_parabolicsWithLevi_Gm :
    (fun _ => ⊤) ∈ parabolicsWithLevi (G := Gm) (fun _ => ⊤) :=
  ⟨𝟙 _, funext fun R => (top_le_iff.1 ((cocharacterLevi_Gm (𝟙 _) R).symm.le.trans
    (le_of_mem_parabolicsWithLevi (M := cocharacterLevi (𝟙 _))
      (P := cocharacterParabolic (𝟙 _)) ⟨𝟙 _, rfl, rfl⟩ R))).symm,
    funext fun R => (cocharacterLevi_Gm (𝟙 _) R).symm⟩

/-- `P(1) = ∅` in `𝔾_m`: the trivial subgroup is not a Levi component of `𝔾_m` (non-instance).
Catches a `P(M)` that forgets the Levi condition `M = Z_G(λ)` (all parabolics).
Catalogue: nt-not-set-of-parabolic-subgroups-with-a-given-levi-factor. -/
theorem parabolicsWithLevi_bot_Gm : parabolicsWithLevi (G := Gm) (fun _ => ⊥) = ∅ := by
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨μ, _, hM⟩
  have h := congrFun hM (CommAlgCat.of ℚ ℚ)
  rw [cocharacterLevi_Gm] at h
  have h1 : ((-1 : (ℚ ⊗[ℚ] ℚ)ˣ) : Gm.obj (CommAlgCat.of ℚ ℚ)) ∈
      (fun _ => (⊥ : Subgroup (Gm.obj (CommAlgCat.of ℚ ℚ)))) (CommAlgCat.of ℚ ℚ) := by
    rw [h]; exact Subgroup.mem_top _
  have h1' : (-1 : (ℚ ⊗[ℚ] ℚ)ˣ) = 1 := (Subgroup.mem_bot).1 h1
  have h2 := congrArg (fun x : (ℚ ⊗[ℚ] ℚ)ˣ => Algebra.TensorProduct.lid ℚ ℚ (x : ℚ ⊗[ℚ] ℚ)) h1'
  simp only [Units.val_neg, Units.val_one, map_neg, map_one] at h2
  norm_num at h2

/-- For `G = M = P = 𝔾_m`, `P̄ = G` (degenerate case). Catches an opposite-parabolic predicate
demanding `P ≠ Q` or a nontrivial unipotent radical.
Catalogue: nt-def-opposite-parabolic-subgroup-2. -/
theorem isOppositeParabolic_top_Gm :
    IsOppositeParabolic (G := Gm) (fun _ => ⊤) (fun _ => ⊤) (fun _ => ⊤) :=
  ⟨top_mem_parabolicsWithLevi_Gm, top_mem_parabolicsWithLevi_Gm, fun _ => inf_idem _⟩

/-- A parabolic opposite to itself is its Levi component: `P̄ = P` forces `P = M`. Catches a
predicate that drops `P ∩ Q = M` (any two members of `P(M)` would be opposite).
Catalogue: nt-def-opposite-parabolic-subgroup-2. -/
theorem eq_of_isOppositeParabolic_self {M P : ∀ R : CommAlgCat.{u} k, Subgroup (G.obj R)}
    (h : IsOppositeParabolic M P P) : P = M :=
  funext fun R => (inf_idem (P R)).symm.trans (h.2.2 R)

section Opposite

open LaurentPolynomial CocharacterExample

private theorem cocharacterConj_gmInv_comp
    (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
    (R : CommAlgCat.{u} k) (g : G.obj R) :
    cocharacterConj (gmInv ≫ μ) R g =
      (G.map (CommAlgCat.ofHom ((invert (R := R)).toAlgHom.restrictScalars k))).hom
        (cocharacterConj μ R g) := by
  let X := CommAlgCat.of k R[T;T⁻¹]
  let j : X ⟶ X := CommAlgCat.ofHom ((invert (R := R)).toAlgHom.restrictScalars k)
  let t : (AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat).obj X :=
    Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
    (B := R[T;T⁻¹])).toMonoidHom (isUnit_T 1).unit
  have h1 : ∀ x, (G.map j).hom ((G.map (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom k R R[T;T⁻¹]))).hom x) =
      (G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[T;T⁻¹]))).hom x := fun x => by
    have e : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[T;T⁻¹]) ≫ j =
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[T;T⁻¹]) :=
      CommAlgCat.hom_ext (AlgHom.ext fun r => (invert (R := R)).commutes r)
    rw [← GrpCat.comp_apply, ← G.map_comp, e]
  have ht : ((AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat).map j).hom t
      = t⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
    show Algebra.TensorProduct.map (AlgHom.id k k) j.hom (1 ⊗ₜ T 1) * (1 ⊗ₜ T 1) = 1
    have hj : j.hom (T 1) = T (-1) := invert_T 1
    rw [Algebra.TensorProduct.map_tmul, hj, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← T_add, neg_add_cancel, T_zero, Algebra.TensorProduct.one_def]
    rfl
  have h2 : (G.map j).hom ((μ.app X).hom t) = ((gmInv ≫ μ).app X).hom t := by
    rw [← GrpCat.comp_apply, ← μ.naturality j, GrpCat.comp_apply, ht]
    rfl
  simp only [cocharacterConj, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]
  exact congrArg₂ (fun a b => a * b * a⁻¹) h2.symm (h1 g).symm

private theorem cocharacterParabolic_gmInv_comp
    (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
    (R : CommAlgCat.{u} k) :
    cocharacterParabolic (gmInv ≫ μ) R = cocharacterParabolicStd μ R := by
  let j : CommAlgCat.of k R[T;T⁻¹] ⟶ CommAlgCat.of k R[T;T⁻¹] :=
    CommAlgCat.ofHom ((invert (R := R)).toAlgHom.restrictScalars k)
  let p : CommAlgCat.of k (Polynomial R) ⟶ CommAlgCat.of k R[T;T⁻¹] :=
    CommAlgCat.ofHom ((Polynomial.toLaurentAlg (R := R)).restrictScalars k)
  have hjj : ∀ x, (G.map j).hom ((G.map j).hom x) = x := fun x => by
    have e : j ≫ j = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext fun f => involutive_invert f)
    rw [← GrpCat.comp_apply, ← G.map_comp, e, G.map_id, GrpCat.id_apply]
  have hpj : ∀ x, (G.map (CommAlgCat.ofHom (((invert (R := R)).toAlgHom.comp
      (Polynomial.toLaurentAlg (R := R))).restrictScalars k))).hom x =
      (G.map j).hom ((G.map p).hom x) := fun x => by
    rw [← GrpCat.comp_apply, ← G.map_comp]
    rfl
  ext g
  simp only [cocharacterParabolic, cocharacterParabolicStd, Subgroup.mem_comap,
    MonoidHom.mem_range, cocharacterConj_gmInv_comp, hpj]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (congrArg (G.map j).hom hx).trans (hjj _)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (hjj _).symm.trans (congrArg (G.map j).hom hx)⟩

private theorem cocharacterLevi_gmInv_comp
    (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
    (R : CommAlgCat.{u} k) :
    cocharacterLevi (gmInv ≫ μ) R = cocharacterLevi μ R := by
  ext g
  refine ⟨fun h S f t => ?_, fun h S f t => ?_⟩
  · have := h S f t⁻¹
    change Commute _ ((μ.app S).hom t⁻¹⁻¹) at this
    exact (congrArg (fun x => Commute ((G.map f).hom g) ((μ.app S).hom x)) (inv_inv t)).mp this
  · change Commute _ ((μ.app S).hom t⁻¹)
    exact (map_inv (μ.app S).hom t).symm ▸ (h S f t).inv_right

/-- `P_G(-λ) ∈ P(Z_G(λ))` for every group functor `G` and cocharacter `λ`, witnessed by `λ⁻¹`:
`P_G(λ⁻¹) = P_G^std(λ)` (the orbit map of `λ⁻¹` is that of `λ` followed by `t ↦ t⁻¹`) and
`Z_G(λ⁻¹) = Z_G(λ)`. With `⟨λ, rfl, rfl⟩`: the first non-degenerate member of `P(M)`. Catches a `P(M)` admitting only the
`P_G(λ)` of one sign of cocharacter, and an opposite-parabolic predicate that requires `Q = P`.
Catalogue: nt-def-opposite-parabolic-subgroup-2.
Catalogue: nt-not-set-of-parabolic-subgroups-with-a-given-levi-factor. -/
theorem std_mem_parabolicsWithLevi
    (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G) :
    cocharacterParabolicStd μ ∈ parabolicsWithLevi (cocharacterLevi μ) :=
  ⟨gmInv ≫ μ, funext fun R => (cocharacterParabolic_gmInv_comp μ R).symm,
    funext fun R => (cocharacterLevi_gmInv_comp μ R).symm⟩

private theorem b_eq_zero_of_mem_cocharacterParabolicStd_aff (R : CommAlgCat.{u} k) {x : Aff R}
    (hx : x ∈ cocharacterParabolicStd (affCocharacter k) R) : x.b = 0 := by
  obtain ⟨y, hy⟩ := hx
  rw [cocharacterConj_aff] at hy
  have hb : invert (Polynomial.toLaurentAlg (Aff.b y)) = T 1 * algebraMap R R[T;T⁻¹] x.b :=
    congrArg Aff.b hy
  rw [Polynomial.toLaurentAlg_apply, ← C_eq_algebraMap] at hb
  have h2 : Polynomial.toLaurent (Aff.b y) = C x.b * T (-1) := by
    rw [← involutive_invert (Polynomial.toLaurent (Aff.b y)), hb, map_mul, invert_T, invert_C,
      mul_comm]
  have h3 := congrArg trunc h2
  rw [Polynomial.trunc_toLaurent, trunc_C_mul_T, if_neg (by norm_num)] at h3
  rw [h3, map_zero] at h2
  have h4 : C x.b = 0 := by
    simpa only [(isUnit_T (R := R) (-1)).mul_left_eq_zero] using h2.symm
  exact Polynomial.C_eq_zero.1 (Polynomial.toLaurent_injective (by
    rw [Polynomial.toLaurent_C, map_zero, h4]))

/-- For `λ(t) = (t, 0)` on `𝔾_m ⋉ 𝔾_a` (the Borel of `PGL₂`): `P_G(λ) = G` and
`P_G(-λ) = Z_G(λ)` (the linear maps), so `P_G(-λ)` is opposite to `P_G(λ)` relative to `Z_G(λ)`,
and `P_G(λ) ≠ P_G(-λ)`. Catches an opposite-parabolic predicate collapsed to `P = Q = M`.
Catalogue: nt-def-opposite-parabolic-subgroup-2. -/
theorem isOppositeParabolic_aff :
    IsOppositeParabolic (cocharacterLevi (affCocharacter k)) (cocharacterParabolic
      (affCocharacter k)) (cocharacterParabolicStd (affCocharacter k)) ∧
      cocharacterParabolic (affCocharacter k) ≠ cocharacterParabolicStd (affCocharacter k) := by
  refine ⟨⟨⟨_, rfl, rfl⟩, std_mem_parabolicsWithLevi _, fun R => ?_⟩, fun h => ?_⟩
  · refine le_antisymm (fun x hx => ?_) (le_inf (cocharacterLevi_le_cocharacterParabolic _ R)
      (cocharacterLevi_le_cocharacterParabolicStd _ R))
    have hx' : x = ⟨x.a, 0⟩ := Aff.ext rfl (b_eq_zero_of_mem_cocharacterParabolicStd_aff R hx.2)
    rw [hx']
    exact linear_mem_cocharacterLevi R x.a
  · exact translation_not_mem_cocharacterParabolicStd (k := k)
      (congrFun h _ ▸ cocharacterParabolic_aff (CommAlgCat.of k k) _)

end Opposite

/-- `M₀ = G₀` when `M = G` (degenerate). Catches `M₀` taken as the preimage of `M^der` or of
the image of `π` rather than of `M`.
Catalogue: nt-con-simply-connected-cover-of-the-derived-group. -/
theorem leviPreimage_top {G₀ : CommAlgCat.{u} k ⥤ GrpCat.{u}} (π : G₀ ⟶ G)
    (R : CommAlgCat.{u} k) : leviPreimage π (fun _ => ⊤) R = ⊤ :=
  Subgroup.comap_top _

/-- `M₀ ⊇ ker(G₀ → G)`. Catches `M₀` taken as the image-side subgroup or a complement of the
kernel instead of the full inverse image.
Catalogue: nt-con-simply-connected-cover-of-the-derived-group. -/
theorem ker_le_leviPreimage {G₀ : CommAlgCat.{u} k ⥤ GrpCat.{u}} (π : G₀ ⟶ G)
    (M : ∀ R : CommAlgCat.{u} k, Subgroup (G.obj R)) (R : CommAlgCat.{u} k) :
    (π.app R).hom.ker ≤ leviPreimage π M R := fun g hg => by
  show (π.app R).hom g ∈ M R
  rw [MonoidHom.mem_ker.1 hg]
  exact (M R).one_mem

/-- `M₀ = ker(G₀ → G)` when `M = 1` (degenerate). Catches `M₀` not cut down by `M`, e.g. the
constant `M₀ = G₀`, or `M₀` taken as the preimage of a subgroup containing `M`.
Catalogue: nt-con-simply-connected-cover-of-the-derived-group. -/
theorem leviPreimage_bot {G₀ : CommAlgCat.{u} k ⥤ GrpCat.{u}} (π : G₀ ⟶ G)
    (R : CommAlgCat.{u} k) : leviPreimage π (fun _ => ⊥) R = (π.app R).hom.ker :=
  MonoidHom.comap_bot _

variable {K : Type u} [Field K] (L : Type u) [CommRing L] [Algebra K L]

/-- For split `T` (trivial Galois action on `X`), `T → S` is bijective on points,
`S = T`. Catches a map to the trivial torus or restriction along a proper sublattice.
Catalogue: nt-con-maximal-split-quotient-torus. -/
theorem toMaximalSplitQuotient_bijective (X : Rep.{w} ℤ (L ≃ₐ[K] L)) (hX : ∀ σ, X.ρ σ = 1)
    (R : CommAlgCat.{u} K) : Function.Bijective ((toMaximalSplitQuotient L X).app R).hom := by
  let _ : Module ℤ X := X.hV2
  have hmem : ∀ a : X, a ∈ X.ρ.invariants := fun a σ => by rw [hX σ]; rfl
  constructor
  · intro f g hfg
    refine Subtype.ext (MonoidHom.ext fun a => ?_)
    exact congrArg (fun s => s.1 (Multiplicative.ofAdd ⟨a.toAdd, hmem a.toAdd⟩)) hfg
  · intro s
    refine ⟨⟨s.1.comp (AddMonoidHom.toMultiplicative
      (LinearMap.codRestrict X.ρ.invariants LinearMap.id hmem).toAddMonoidHom), fun σ a => ?_⟩,
      Subtype.ext (MonoidHom.ext fun a => rfl)⟩
    have h := s.2 σ ⟨a, hmem a⟩
    rw [hX σ]
    exact h

/-- Anisotropic `T` (no nonzero Galois-fixed character): `T → S` is trivial, `S = 1`. Catches
`S = T` with the identity map (the whole lattice `X` instead of `X^Γ`).
Catalogue: nt-con-maximal-split-quotient-torus. -/
theorem toMaximalSplitQuotient_eq_one (X : Rep.{w} ℤ (L ≃ₐ[K] L))
    (hX : ∀ a : X, (∀ σ, X.ρ σ a = a) → a = 0) (R : CommAlgCat.{u} K)
    (f : (torusOfCharacters L X).obj R) : ((toMaximalSplitQuotient L X).app R).hom f = 1 := by
  let _ : Module ℤ X := X.hV2
  refine Subtype.ext (MonoidHom.ext fun a => ?_)
  have h0 : ((Multiplicative.toAdd a : X.ρ.invariants) : X) = 0 :=
    hX _ (Multiplicative.toAdd a).2
  show f.1 (Multiplicative.ofAdd ((Multiplicative.toAdd a : X.ρ.invariants) : X)) = 1
  rw [h0, ofAdd_zero, map_one]

end AlgebraicGroup

namespace AlgebraicTorus.SplitTorusRep

/-- The line `ℚ` on which `𝔾_m` acts through `t ↦ t^n`: coaction `v ↦ z^n ⊗ v`. -/
def weightLine (n : ℤ) : SplitTorusRep ℚ ℤ ℚ where
  coaction := TensorProduct.mk ℚ (AddMonoidAlgebra ℚ ℤ) ℚ (AddMonoidAlgebra.single n 1)
  counit_comp := by
    ext
    simp only [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, mk_apply, LinearMap.rTensor_tmul,
      LaurentPolynomial.counit_T, lid_tmul, smul_eq_mul, mul_one, LinearMap.id_coe, id_eq]
  coassoc := by
    ext
    simp only [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, mk_apply, LinearMap.rTensor_tmul,
      LaurentPolynomial.comul_T, assoc_tmul, LinearMap.lTensor_comp_mk]

private theorem weightSpace_weightLine_self (n : ℤ) : (weightLine n).weightSpace n = ⊤ := by
  exact LinearMap.ker_eq_top.2 ((sub_eq_zero (a := (weightLine n).coaction)).2 rfl)

private theorem weightSpace_weightLine_ne {n χ : ℤ} (h : χ ≠ n) :
    (weightLine n).weightSpace χ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  have hv' : AddMonoidAlgebra.single n (1 : ℚ) ⊗ₜ[ℚ] v - AddMonoidAlgebra.single χ 1 ⊗ₜ[ℚ] v = 0 :=
    hv
  have h2 := congrArg (TensorProduct.rid ℚ (AddMonoidAlgebra ℚ ℤ)) hv'
  rw [map_sub, TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_zero, ← smul_sub,
    smul_eq_zero] at h2
  exact h2.resolve_right fun h3 =>
    h ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 (sub_eq_zero.1 h3)).symm

/-- `𝔾_m` acting on `g = ℚ` by weight `1`: `m = 0`, `u = g`, `ū = 0` (`Lie P_G(λ) = g_{≥ 0}`).
Catches `u` and `ū` swapped (the sign convention of `P_G(λ)`) and `m` not the weight-0 space.
Catalogue: nt-con-ad-m-stable-decomposition-g-m-u. -/
theorem leviDecomposition_weightLine_one :
    (weightLine 1).leviDecomposition 0 = ⊥ ∧ (weightLine 1).leviDecomposition 1 = ⊤ ∧
      (weightLine 1).leviDecomposition 2 = ⊥ := by
  refine ⟨weightSpace_weightLine_ne (by norm_num), ?_, ?_⟩
  · show (weightLine 1).ascendingFiltration (-1) = ⊤
    rw [ascendingFiltration]
    exact eq_top_iff.2 ((weightSpace_weightLine_self 1).ge.trans
      (le_iSup₂_of_le (f := fun (n : ℤ) (_ : -(-1 : ℤ) ≤ n) => (weightLine 1).weightSpace n)
        1 (by norm_num) le_rfl))
  · show (weightLine 1).descendingFiltration 1 = ⊥
    rw [descendingFiltration]
    exact iSup₂_eq_bot.2 fun n hn => weightSpace_weightLine_ne (by omega)

/-- `𝔾_m` acting trivially on `g = ℚ` (`M = G`, degenerate): `m = g`, `u = ū = 0`. Catches
`u = g_{≥ 0}` or `ū = g_{≤ 0}` (weight 0 counted in the unipotent parts).
Catalogue: nt-con-ad-m-stable-decomposition-g-m-u. -/
theorem leviDecomposition_weightLine_zero :
    (weightLine 0).leviDecomposition 0 = ⊤ ∧ (weightLine 0).leviDecomposition 1 = ⊥ ∧
      (weightLine 0).leviDecomposition 2 = ⊥ := by
  refine ⟨weightSpace_weightLine_self 0, ?_, ?_⟩
  · show (weightLine 0).ascendingFiltration (-1) = ⊥
    rw [ascendingFiltration]
    exact iSup₂_eq_bot.2 fun n hn => weightSpace_weightLine_ne (by omega)
  · show (weightLine 0).descendingFiltration 1 = ⊥
    rw [descendingFiltration]
    exact iSup₂_eq_bot.2 fun n hn => weightSpace_weightLine_ne (by omega)

/-- `𝔾_m` acting on `g = ℚ` by weight `-1`: `m = 0`, `u = 0`, `ū = g` (`Lie P_G(-λ) = g_{≤ 0}`).
Catches `ū = 0` or `ū` cut off below weight `-1`, and `u` and `ū` swapped.
Catalogue: nt-con-ad-m-stable-decomposition-g-m-u. -/
theorem leviDecomposition_weightLine_neg_one :
    (weightLine (-1)).leviDecomposition 0 = ⊥ ∧ (weightLine (-1)).leviDecomposition 1 = ⊥ ∧
      (weightLine (-1)).leviDecomposition 2 = ⊤ := by
  refine ⟨weightSpace_weightLine_ne (by norm_num), ?_, ?_⟩
  · show (weightLine (-1)).ascendingFiltration (-1) = ⊥
    rw [ascendingFiltration]
    exact iSup₂_eq_bot.2 fun n hn => weightSpace_weightLine_ne (by omega)
  · show (weightLine (-1)).descendingFiltration 1 = ⊤
    rw [descendingFiltration]
    exact eq_top_iff.2 ((weightSpace_weightLine_self (-1)).ge.trans
      (le_iSup₂_of_le (f := fun (n : ℤ) (_ : n ≤ -(1 : ℤ)) => (weightLine (-1)).weightSpace n)
        (-1) (by norm_num) le_rfl))

end AlgebraicTorus.SplitTorusRep

namespace LieSubalgebra

/-- `D^G_G(X) = 1`: for `M = G` the quotient `g/m` is zero (degenerate). Catches `det(ad X)`
taken on `g` instead of `g/m`, and a trace in place of the determinant (`tr = 0` on `g/m = 0`).
Catalogue: nt-def-the-relative-discriminant-d-g-m-x. -/
theorem relativeDiscriminant_top {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (X : (⊤ : LieSubalgebra k L)) : (⊤ : LieSubalgebra k L).relativeDiscriminant X = 1 := by
  have : Subsingleton (L ⧸ (⊤ : LieSubalgebra k L).toSubmodule) := by
    rw [LieSubalgebra.top_toSubmodule]; infer_instance
  unfold relativeDiscriminant
  exact LinearMap.det_eq_one_of_subsingleton _

/-- For `m = 0` in a nonzero finite-dimensional `g`: `D(0) = 0` (a degenerate instance: `g_0 = g ⊄ m`). Catches `det(ad X)` on `m` (which would be `1`). It does not catch a trace
in place of the determinant (`tr 0 = 0 = det 0`); `relativeDiscriminant_top` does.
Catalogue: nt-def-the-relative-discriminant-d-g-m-x. -/
theorem relativeDiscriminant_bot_zero {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Nontrivial L] [FiniteDimensional k L] :
    (⊥ : LieSubalgebra k L).relativeDiscriminant 0 = 0 := by
  have : Nontrivial (L ⧸ (⊥ : LieSubalgebra k L).toSubmodule) := by
    rw [LieSubalgebra.bot_toSubmodule, Submodule.Quotient.nontrivial_iff]; exact bot_ne_top
  have h0 : (⊥ : LieSubalgebra k L).toSubmodule.mapQ (⊥ : LieSubalgebra k L).toSubmodule
      (LieAlgebra.ad k L ((0 : (⊥ : LieSubalgebra k L)) : L))
      (fun _ hy => (⊥ : LieSubalgebra k L).lie_mem (0 : (⊥ : LieSubalgebra k L)).2 hy) = 0 := by
    ext
    simp only [bot_toSubmodule, ZeroMemClass.coe_zero, map_zero, Submodule.mapQ_zero,
      LinearMap.zero_comp, LinearMap.zero_apply]
  rw [relativeDiscriminant, h0, LinearMap.det_zero]
  exact zero_pow Module.finrank_pos.ne'

/-- For finite-dimensional `g = m ⊕ n` with `n` `ad(m)`-stable (`n = u ⊕ ū`) and
`X ∈ m`, `g_X ⊆ m ↔ D^G_M(X) ≠ 0` (`ad X` preserves `m` and `n`, so its kernel on `g/m` is that
of `ad X` on `n`). Catches `det(ad X)` taken on `m` or on `g` instead of `g/m`, and a trace in
place of the determinant.
Catalogue: nt-def-the-relative-discriminant-d-g-m-x. -/
theorem test_relativeDiscriminant {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (m : LieSubalgebra k L) (n : Submodule k L)
    (hc : IsCompl m.toSubmodule n) (hn : ∀ X : m, ∀ y ∈ n, ⁅(X : L), y⁆ ∈ n) (X : m) :
    (∀ y : L, ⁅(X : L), y⁆ = 0 → y ∈ m) ↔ m.relativeDiscriminant X ≠ 0 := by
  rw [relativeDiscriminant, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
    LinearMap.ker_eq_bot']
  constructor
  · intro h q hq
    induction q using Submodule.Quotient.induction_on with | _ y => ?_
    change (Submodule.Quotient.mk ⁅(X : L), y⁆ : L ⧸ m.toSubmodule) = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    have hy : y ∈ m.toSubmodule ⊔ n := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    have hb' : ⁅(X : L), b⁆ ∈ m.toSubmodule ⊓ n := by
      refine ⟨?_, hn X b hb⟩
      have := m.toSubmodule.sub_mem hq (m.lie_mem X.2 ha)
      rwa [lie_add, add_sub_cancel_left] at this
    rw [hc.inf_eq_bot, Submodule.mem_bot] at hb'
    exact m.toSubmodule.add_mem ha (h b hb')
  · intro h y hy
    have := h (Submodule.Quotient.mk y) (by
      change (Submodule.Quotient.mk ⁅(X : L), y⁆ : L ⧸ m.toSubmodule) = 0
      rw [Submodule.Quotient.mk_eq_zero, hy]
      exact m.toSubmodule.zero_mem)
    exact (Submodule.Quotient.mk_eq_zero _).1 this

end LieSubalgebra

namespace Subgroup

variable {G Λ : Type*} [Group G] [AddCommGroup Λ] {M U K : Subgroup G}
  (H : M →* Multiplicative Λ)

/-- `H_P(muk) = H_M(m)`, when `M` normalises `U` and `H_M` kills `M ∩ UK` (characterisation).
Catches a sign flip `H_P = -H_M(m)` or `H_M` evaluated on the wrong factor.
Catalogue: nt-con-harish-chandra-h-p-map. -/
theorem harishChandraMap_mul_mul (hU : ∀ m : M, ∀ u ∈ U, (m : G) * u * (m : G)⁻¹ ∈ U)
    (hK : ∀ m : M, ∀ u ∈ U, ∀ k ∈ K, (m : G) = u * k → H m = 1)
    (m : M) {u k : G} (hu : u ∈ U) (hk : k ∈ K) :
    harishChandraMap M U K H (m * u * k) = (H m).toAdd := by
  have hex : ∃ m' : M, ∃ u' ∈ U, ∃ k' ∈ K, (m : G) * u * k = m' * u' * k' :=
    ⟨m, u, hu, k, hk, rfl⟩
  rw [harishChandraMap, dif_pos hex]
  obtain ⟨u', hu', k', hk', he⟩ := hex.choose_spec
  generalize hex.choose = m' at he ⊢
  have e : u' = (m' : G)⁻¹ * ((m : G) * u * k) * k'⁻¹ := by rw [he]; group
  have h1 : H (m'⁻¹ * m) = 1 := by
    refine hK (m'⁻¹ * m) ((((m'⁻¹ * m : M) : G) * u * ((m'⁻¹ * m : M) : G)⁻¹)⁻¹ * u')
      (U.mul_mem (U.inv_mem (hU _ u hu)) hu') (k' * k⁻¹) (K.mul_mem hk' (K.inv_mem hk)) ?_
    push_cast
    rw [e]
    group
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  rw [h1]

/-- `H_P(k) = 0` for `k ∈ K` (under the same hypotheses). Catches an `H_P` with a nonzero
constant offset or one that reads the `K`-component.
Catalogue: nt-con-harish-chandra-h-p-map. -/
theorem harishChandraMap_of_mem (hU : ∀ m : M, ∀ u ∈ U, (m : G) * u * (m : G)⁻¹ ∈ U)
    (hK : ∀ m : M, ∀ u ∈ U, ∀ k ∈ K, (m : G) = u * k → H m = 1) {k : G} (hk : k ∈ K) :
    harishChandraMap M U K H k = 0 := by
  simpa only [OneMemClass.coe_one, mul_one, one_mul, map_one, toAdd_one] using
    harishChandraMap_mul_mul H hU hK 1 U.one_mem hk

end Subgroup

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

omit [CharZero R] in
/-- `P = G` (`Ψ = Φ`): `R_U = ∅` (degenerate). Catches `R_U = Ψ ∩ -Ψ` (the Levi roots).
Catalogue: nt-not-simple-roots-split-by-a-parabolic-subgroup-roots-occurring-i. -/
theorem unipotentRadicalRootSet_univ_eq_empty : P.unipotentRadicalRootSet Set.univ = ∅ := by
  ext i
  simp only [unipotentRadicalRootSet, leviRootSet, negRootSet, Set.mem_univ, Set.ofPred_true,
    Set.inter_self, sdiff_self, Set.bot_eq_empty, Set.mem_empty_iff_false]

/-- `P = B` (`Ψ = Φ⁺`): `R_U = Φ⁺`, the roots of `N`. Catches `R_U = Ψ ∩ -Ψ` or `R_U = -Ψ`.
Catalogue: nt-not-simple-roots-split-by-a-parabolic-subgroup-roots-occurring-i. -/
theorem unipotentRadicalRootSet_setOf_isPos :
    P.unipotentRadicalRootSet {i | b.IsPos i} = {i | b.IsPos i} := by
  ext i
  simp only [unipotentRadicalRootSet, leviRootSet, negRootSet, Set.mem_sdiff, Set.mem_inter_iff,
    Set.mem_ofPred_eq, not_and, and_iff_left_iff_imp]
  exact fun hi _ h => (Base.IsPos.neg_iff_not b i).1 h hi

namespace Base

/-- `P = B`: `Δ_M = ∅`. Catches `Δ_M = Δ ∩ Ψ` (the condition `-α ∈ Ψ` dropped).
Catalogue: nt-not-simple-roots-split-by-a-parabolic-subgroup-roots-occurring-i. -/
theorem leviSimpleRoots_pos : b.leviSimpleRoots {i | b.IsPos i} = ∅ := by
  ext i
  simp only [leviSimpleRoots, leviRootSet, negRootSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false]
  exact fun ⟨_, hi, h⟩ => (IsPos.neg_iff_not b i).1 h hi

omit [CharZero R] in
/-- `P = G`: `Δ_M = Δ` (degenerate). Catches `Δ_M` taken as `Δ ∖ Ψ` or `Δ ∩ R_U`.
Catalogue: nt-not-simple-roots-split-by-a-parabolic-subgroup-roots-occurring-i. -/
theorem leviSimpleRoots_univ : b.leviSimpleRoots Set.univ = b.support := by
  ext i
  simp only [leviSimpleRoots, leviRootSet, negRootSet, Set.mem_univ, Set.ofPred_true,
    Set.inter_self, Set.inter_univ, SetLike.mem_coe]

/-- `P = B`: `Δ_U = Δ`. Catches `Δ_U = Δ ∩ -Ψ` or `Δ_U` built from the Levi roots.
Catalogue: nt-not-simple-roots-split-by-a-parabolic-subgroup-roots-occurring-i. -/
theorem unipotentSimpleRoots_pos : b.unipotentSimpleRoots {i | b.IsPos i} = b.support := by
  ext i
  simp only [unipotentSimpleRoots, unipotentRadicalRootSet_setOf_isPos, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Finset.mem_coe, and_iff_left_iff_imp]
  exact fun hi => b.isPos_of_mem_support hi

omit [CharZero R] in
/-- `P = G`: `Δ_U = ∅` (degenerate). Catches `Δ_U = Δ ∩ Ψ` (all simple roots of `P`).
Catalogue: nt-not-simple-roots-split-by-a-parabolic-subgroup-roots-occurring-i. -/
theorem unipotentSimpleRoots_univ : b.unipotentSimpleRoots Set.univ = ∅ := by
  ext i
  simp only [unipotentSimpleRoots, unipotentRadicalRootSet_univ_eq_empty, Set.inter_empty,
    Set.mem_empty_iff_false]

/-- `P ⊇ B`: `Δ = Δ_M ⊔ Δ_U` (characterisation). Catches overlapping or non-exhaustive
definitions of `Δ_M`, `Δ_U`.
Catalogue: nt-not-simple-roots-split-by-a-parabolic-subgroup-roots-occurring-i. -/
theorem leviSimpleRoots_union_unipotentSimpleRoots {Ψ : Set ι} (hΨ : {i | b.IsPos i} ⊆ Ψ) :
    b.leviSimpleRoots Ψ ∪ b.unipotentSimpleRoots Ψ = b.support ∧
      Disjoint (b.leviSimpleRoots Ψ) (b.unipotentSimpleRoots Ψ) := by
  refine ⟨?_, Set.disjoint_left.2 fun i h1 h2 => h2.2.2 h1.2⟩
  ext i
  simp only [leviSimpleRoots, unipotentSimpleRoots, unipotentRadicalRootSet, leviRootSet,
    negRootSet, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe]
  refine ⟨fun h => h.elim (·.1) (·.1), fun hi => ?_⟩
  have := hΨ (b.isPos_of_mem_support hi)
  by_cases h : P.reflectionPerm i i ∈ Ψ
  · exact Or.inl ⟨hi, this, h⟩
  · exact Or.inr ⟨hi, this, fun h' => h h'.2⟩

end Base

end RootPairing

namespace RootPairing.Base

section FundamentalWeight

variable {ι 𝕜 M N : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup M] [Module 𝕜 M]
  [AddCommGroup N] [Module 𝕜 N] {P : RootPairing ι 𝕜 M N} (b : P.Base)

omit [CharZero 𝕜] in
open Classical in
private theorem toLinearMap_rootSpanFundamentalWeight (i j : b.support) :
    P.toLinearMap (b.rootSpanFundamentalWeight i) (P.coroot j) =
      ((b.cartanMatrixIn 𝕜)⁻¹ * b.cartanMatrixIn 𝕜) i j := by
  have hp : ∀ l : b.support, P.toLinearMap (P.root l) (P.coroot j) = b.cartanMatrixIn 𝕜 l j :=
    fun l => by
      rw [cartanMatrixIn_def, root_coroot_eq_pairing]
      exact (P.algebraMap_pairingIn (S := 𝕜) l j).symm
  simp only [rootSpanFundamentalWeight, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, hp, Matrix.mul_apply]

open Classical in
/-- `⟨ϖ_α, α^∨⟩ = 1` (characterisation, finite root system). Catches the Cartan matrix `C` in
place of `C⁻¹` (type `A₁`: `⟨2α, α^∨⟩ = 4`) or a missing normalisation.
Catalogue: nt-def-fundamental-weight. -/
theorem toLinearMap_rootSpanFundamentalWeight_coroot_self [Fintype ι] [P.IsRootSystem]
    [P.IsAnisotropic] (i : b.support) :
    P.toLinearMap (b.rootSpanFundamentalWeight i) (P.coroot i) = 1 := by
  rw [toLinearMap_rootSpanFundamentalWeight, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2
    (Matrix.nondegenerate_iff_det_ne_zero.1 (b.cartanMatrixIn_nondegenerate 𝕜))),
    Matrix.one_apply_eq]

open Classical in
/-- `⟨ϖ_α, β^∨⟩ = 0` for simple `β ≠ α` (characterisation). Catches `C` or `Cᵀ` in place of
`C⁻¹`, and `ϖ_α = α / 2`-type normalisations that ignore the other simple coroots.
Catalogue: nt-def-fundamental-weight. -/
theorem toLinearMap_rootSpanFundamentalWeight_coroot_of_ne [Fintype ι] [P.IsRootSystem]
    [P.IsAnisotropic] {i j : b.support} (h : i ≠ j) :
    P.toLinearMap (b.rootSpanFundamentalWeight i) (P.coroot j) = 0 := by
  rw [toLinearMap_rootSpanFundamentalWeight, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2
    (Matrix.nondegenerate_iff_det_ne_zero.1 (b.cartanMatrixIn_nondegenerate 𝕜))),
    Matrix.one_apply_ne h]

open Classical in
/-- Agreement with the fundamental weight of a finite root system (`qt-def-fundamental-weight`,
`Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum`): `ϖ_α` is the vector dual to the
simple coroots. Catches any `ϖ_α` other than the dual basis to `Δ^∨` (`C` for `C⁻¹`, `Cᵀ`).
Catalogue: nt-def-fundamental-weight. -/
theorem rootSpanFundamentalWeight_eq_fundamentalWeight [Fintype ι] [P.IsRootSystem]
    [P.IsAnisotropic] (i : b.support) :
    b.rootSpanFundamentalWeight i = b.fundamentalWeight i := by
  refine P.toPerfPair.injective (b.toCoweightBasis.ext fun j => ?_)
  change P.toLinearMap (b.rootSpanFundamentalWeight i) (b.toCoweightBasis j) =
    P.toPerfPair (P.toPerfPair.symm (b.toCoweightBasis.coord i)) (b.toCoweightBasis j)
  rw [LinearEquiv.apply_symm_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Base.toCoweightBasis_apply]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, toLinearMap_rootSpanFundamentalWeight_coroot_self]
  · rw [if_neg (Ne.symm h), toLinearMap_rootSpanFundamentalWeight_coroot_of_ne b h]

omit [CharZero 𝕜] in
/-- `ϖ_α ∈ (a/a_G)^* = span(Φ)` (characterisation). Catches `ϖ_α` built from coroots or a
dual basis of the whole `a^*` (outside `span(Φ)` for non-semisimple `G`).
Catalogue: nt-def-fundamental-weight. -/
theorem rootSpanFundamentalWeight_mem_rootSpan (i : b.support) :
    b.rootSpanFundamentalWeight i ∈ P.rootSpan 𝕜 := by
  unfold rootSpanFundamentalWeight
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end FundamentalWeight

section DepthSet

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (b : P.Base) {F : Type*} [Field F] (ν : Fˣ →* Multiplicative ℤ)

/-- The point `ϖ^λ ∈ A(F) = Hom(X, F^×)`, `χ ↦ ϖ^{⟨χ, λ⟩}`. -/
def powCocharacter (ϖ : Fˣ) (l : Y) : X →+ Additive Fˣ :=
  AddMonoidHom.mk' (fun χ => Additive.ofMul (ϖ ^ P.toLinearMap χ l)) fun χ ψ => by
    simp only [map_add, LinearMap.add_apply, zpow_add, ofMul_mul, ofMul_zpow]

/-- `ν_{ϖ^λ} = λ`: `ϖ^λ ∈ A(d)` iff `⟨α, λ⟩ ≥ 0` on `Δ_M` and `≥ d` on `Δ_U`.
Catches the sign convention `ν_a = -ν(a)` (`A(d)` pushed towards `Ū`) and `Δ_M`, `Δ_U` swapped.
Catalogue: nt-not-the-sets-a-d-of-elements-pushed-far-into-a-parabolic-s-unipo. -/
theorem powCocharacter_mem_parabolicDepthSet (Ψ : Set ι) (ϖ : Fˣ)
    (hν : ν ϖ = Multiplicative.ofAdd 1) (l : Y) (d : ℕ) :
    powCocharacter (P := P) ϖ l ∈ b.parabolicDepthSet Ψ ν d ↔
      (∀ i ∈ b.leviSimpleRoots Ψ, 0 ≤ P.toLinearMap (P.root i) l) ∧
        ∀ i ∈ b.unipotentSimpleRoots Ψ, (d : ℤ) ≤ P.toLinearMap (P.root i) l := by
  simp only [parabolicDepthSet, powCocharacter, ofMul_zpow, Set.mem_ofPred_eq,
    AddMonoidHom.mk'_apply, toMul_zsmul, toMul_ofMul, map_zpow, hν, toAdd_zpow, toAdd_ofAdd,
    Int.zsmul_eq_mul, mul_one]

/-- `P = B`: `A(d) = {a | ⟨α, ν_a⟩ ≥ d for all α ∈ Δ}`. Catches the bound `d` imposed on `Δ_M`
instead of `Δ_U`, and the sign convention `ν_a = -ν(a)`.
Catalogue: nt-not-the-sets-a-d-of-elements-pushed-far-into-a-parabolic-s-unipo. -/
theorem parabolicDepthSet_pos (d : ℕ) :
    b.parabolicDepthSet {i | b.IsPos i} ν d =
      {a | ∀ i ∈ b.support, (d : ℤ) ≤ (ν (a (P.root i)).toMul).toAdd} := by
  simp only [parabolicDepthSet, leviSimpleRoots_pos, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, unipotentSimpleRoots_pos, SetLike.mem_coe, true_and]

end DepthSet

end RootPairing.Base
