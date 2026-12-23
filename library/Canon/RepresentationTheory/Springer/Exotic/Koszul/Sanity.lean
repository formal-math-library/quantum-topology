import Canon.RepresentationTheory.Springer.Exotic.Koszul
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.CategoryTheory.GradedObject.Single
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.TensorProduct.Free

universe u

open AlgebraicGeometry CategoryTheory Limits

open scoped TensorProduct

namespace ExoticKoszulSanity

section Fiber

variable {X Z : Scheme.{u}}

/-- Functions vanishing at `e` act by zero on `A⁰_e`. Catches `A⁰` in place of its fibre and
the localization `A⁰_e` at `e` (the stalk) in place of the fibre.
Catalogue: rt-def-algebra-a0e. -/
theorem noncommutativeSpringerFiber_algebraMap_eq_zero (E : X.Modules) (i : Z ⟶ X)
    (e : Ideal Γ(Z, ⊤)) [e.IsPrime] {r : Γ(Z, ⊤)} (hr : r ∈ e) :
    algebraMap Γ(Z, ⊤) (E.noncommutativeSpringerFiber i e) r = 0 := by
  rw [Algebra.TensorProduct.algebraMap_apply,
    (Ideal.algebraMap_residueField_eq_zero (I := e)).mpr hr, TensorProduct.zero_tmul]

/-- For the zero bundle `E = 0`, `A⁰_e` is the zero ring. Catches a carrier that does not depend
on `E` (functions `κ(e)` or `Γ(Ñ, 𝒪)` in place of the fibre of `End(E|_Ñ)ᵐᵒᵖ`).
Catalogue: rt-def-algebra-a0e. -/
theorem noncommutativeSpringerFiber_subsingleton_of_isZero (E : X.Modules) (hE : IsZero E)
    (i : Z ⟶ X) (e : Ideal Γ(Z, ⊤)) [e.IsPrime] :
    Subsingleton (E.noncommutativeSpringerFiber i e) := by
  have hZ : IsZero ((AlgebraicGeometry.Scheme.Modules.pullback i).obj E) :=
    (AlgebraicGeometry.Scheme.Modules.pullback i).map_isZero hE
  have h1 : (1 : E.noncommutativeSpringerResolution i) = 0 :=
    MulOpposite.unop_injective (hZ.eq_of_src _ _)
  have h : (1 : E.noncommutativeSpringerFiber i e) = 0 := by
    rw [Algebra.TensorProduct.one_def, h1, TensorProduct.tmul_zero]
  exact subsingleton_of_zero_eq_one h.symm

/-- If `A⁰` is nonzero and free over `Γ(Ñ, 𝒪)`, then `A⁰_e` is not the zero ring (a basis of `A⁰`
base-changes to a basis of `A⁰_e` over `κ(e)`). Catches the zero ring in place of the fibre (the
fibre modulo the unit ideal, or `PUnit`).
Catalogue: rt-def-algebra-a0e. -/
theorem noncommutativeSpringerFiber_nontrivial (E : X.Modules) (i : Z ⟶ X)
    (e : Ideal Γ(Z, ⊤)) [e.IsPrime] [Nontrivial (E.noncommutativeSpringerResolution i)]
    [Module.Free Γ(Z, ⊤) (E.noncommutativeSpringerResolution i)] :
    Nontrivial (E.noncommutativeSpringerFiber i e) := by
  let b := Algebra.TensorProduct.basis e.ResidueField
    (Module.Free.chooseBasis Γ(Z, ⊤) (E.noncommutativeSpringerResolution i))
  obtain ⟨j⟩ := (Module.Free.chooseBasis Γ(Z, ⊤)
    (E.noncommutativeSpringerResolution i)).index_nonempty
  exact nontrivial_of_ne (b j) 0 (b.ne_zero j)

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (p : Ideal R) [p.IsPrime]

/-- An element of degree `n` of `A` gives an element `1 ⊗ a` of degree `n` of the fibre.
Catches the opposite sign convention for the induced weights.
Catalogue: rt-def-algebra-a0e. -/
theorem one_tmul_mem_fiberGrading (𝒜 : ℤ → AddSubgroup A) {n : ℤ} {a : A} (ha : a ∈ 𝒜 n) :
    (1 : p.ResidueField) ⊗ₜ[R] a ∈ p.fiberGrading 𝒜 n :=
  Submodule.subset_span ⟨a, ha, rfl⟩

/-- A degree in which `A` vanishes is a degree in which the fibre vanishes. Catches a grading of
the fibre not induced from that of `A` (e.g. the whole fibre in every degree).
Catalogue: rt-def-algebra-a0e. -/
theorem fiberGrading_eq_bot (𝒜 : ℤ → AddSubgroup A) {n : ℤ} (h : 𝒜 n = ⊥) :
    p.fiberGrading 𝒜 n = ⊥ := by
  simp [Ideal.fiberGrading, h]

end Fiber

section Positive

/-- The degree grading of the polynomial ring `ℚ[ℕ]`, as a `ℤ`-grading. -/
abbrev polyGrading : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℕ) :=
  AddMonoidAlgebra.gradeBy ℚ ⇑(Nat.castAddMonoidHom ℤ)

/-- The polynomial ring `ℚ[t]`, graded by degree, is positively graded. Catches the opposite
sign (vanishing of the positive degrees).
Catalogue: rt-def-slice-algebra. -/
theorem isPositive_polyGrading : GradedRing.IsPositive polyGrading := by
  refine ⟨fun n hn a ha => ?_, ?_⟩
  · rw [← AddMonoidAlgebra.coeff_inj, AddMonoidAlgebra.coeff_zero]
    refine Finsupp.ext fun m => ?_
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hm
    have := (AddMonoidAlgebra.mem_gradeBy_iff _ _ _ _).mp ha (Finsupp.mem_support_iff.mpr hm)
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Nat.coe_castAddMonoidHom] at this
    omega
  · refine RingHom.isSemisimpleRing_of_surjective (algebraMap ℚ (polyGrading 0)) fun x => ?_
    refine ⟨x.1.coeff 0, Subtype.ext ?_⟩
    change AddMonoidAlgebra.single 0 (x.1.coeff 0) = x.1
    rw [← AddMonoidAlgebra.coeff_inj, AddMonoidAlgebra.coeff_single]
    refine Finsupp.ext fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (by omega)]
      by_contra hx
      have := (AddMonoidAlgebra.mem_gradeBy_iff _ _ _ _).mp x.2
        (Finsupp.mem_support_iff.mpr (Ne.symm hx))
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Nat.coe_castAddMonoidHom] at this
      omega

/-- The Laurent polynomial ring `ℚ[t, t⁻¹]`, graded by degree, is not positively graded.
Catches a positivity that only asks for a semisimple degree-zero part.
Catalogue: rt-def-slice-algebra. -/
theorem not_isPositive_laurent :
    ¬ GradedRing.IsPositive (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ)) :=
  fun h => one_ne_zero (AddMonoidAlgebra.single_eq_zero.mp
    (h.1 (-1) (by norm_num) _ (AddMonoidAlgebra.single_mem_grade (-1) (1 : ℚ))))

/-- The trivial `ℤ`-grading (everything in degree `0`) of the group algebra `𝔽₂[ℤ/2]`. -/
abbrev trivialGrading : ℤ → Submodule (ZMod 2) (AddMonoidAlgebra (ZMod 2) (ZMod 2)) :=
  AddMonoidAlgebra.gradeBy (ZMod 2) ⇑(0 : ZMod 2 →+ ℤ)

/-- `𝔽₂[ℤ/2]` concentrated in degree `0` is not positively graded: no negative degrees, but the
degree-zero part `𝔽₂[ℤ/2]` is not semisimple (`1 + g` is a nonzero nilpotent). Catches positivity
without the semisimplicity of the degree-zero part.
Catalogue: rt-def-slice-algebra. -/
theorem not_isPositive_trivialGrading : ¬ GradedRing.IsPositive trivialGrading := by
  rintro ⟨-, h⟩
  let x : trivialGrading 0 :=
    ⟨AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1, fun _ _ => rfl⟩
  have hx2 : x * x = 0 := by
    apply Subtype.ext
    change (AddMonoidAlgebra.single (0 : ZMod 2) (1 : ZMod 2) + AddMonoidAlgebra.single 1 1) *
      (AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1) = 0
    rw [← AddMonoidAlgebra.coeff_inj]
    refine Finsupp.ext fun m => ?_
    simp only [add_mul, mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.coe_add, Pi.add_apply,
      Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
    fin_cases m <;> decide
  have hx0 : x ≠ 0 := fun h0 => by
    have := congrArg (fun y : trivialGrading 0 => y.1.coeff 0) h0
    simp only [x, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_apply, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at this
    exact absurd this (by decide)
  obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
    (hspan ▸ Ideal.subset_span rfl : e ∈ Ideal.span {x})
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp
    (hspan.symm ▸ Ideal.subset_span rfl : x ∈ Ideal.span {e})
  have he0 : e = 0 := by
    rw [← he.eq, ← ha, mul_mul_mul_comm, hx2, mul_zero]
  exact hx0 (by rw [← hb, he0, mul_zero])

end Positive

section FiberGradingExample

/-- Over `R = ℚ` at `p = ⊥` (so `κ(p) = ℚ`), the unit of the fibre `ℚ ⊗_ℚ ℚ[t]` is not of degree
`1` for the degree grading of `ℚ[t]`: the degree-`1` piece is proper although `𝒜 1 ≠ ⊥` (the
constant-term functional kills it and not `1`). Catches the whole fibre in every degree in which
`A` is nonzero.
Catalogue: rt-def-algebra-a0e. -/
theorem one_notMem_fiberGrading_polyGrading_one :
    (1 : (⊥ : Ideal ℚ).Fiber (AddMonoidAlgebra ℚ ℕ)) ∉
      (⊥ : Ideal ℚ).fiberGrading (fun n => (polyGrading n).toAddSubgroup) 1 := by
  let κ := (⊥ : Ideal ℚ).ResidueField
  let c : AddMonoidAlgebra ℚ ℕ →ₗ[ℚ] ℚ :=
    Finsupp.lapply 0 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  let φ : (⊥ : Ideal ℚ).Fiber (AddMonoidAlgebra ℚ ℕ) →ₗ[κ] κ :=
    (TensorProduct.AlgebraTensorModule.rid ℚ κ κ).toLinearMap ∘ₗ c.baseChange κ
  have hle : (⊥ : Ideal ℚ).fiberGrading (fun n => (polyGrading n).toAddSubgroup) 1 ≤
      LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    have h0 : a.coeff 0 = 0 := by
      by_contra h
      have := (AddMonoidAlgebra.mem_gradeBy_iff _ _ _ _).mp ha (Finsupp.mem_support_iff.mpr h)
      simp at this
    simp [φ, c, AddMonoidAlgebra.coeffLinearEquiv, h0]
  intro h
  have := hle h
  simp [φ, c, AddMonoidAlgebra.coeffLinearEquiv, Algebra.TensorProduct.one_def] at this

end FiberGradingExample

section Bundles

variable {D : Type*} [Category D] [HasZeroMorphisms D] [HasBinaryBiproducts D]

/-- The zero object has the empty family of indecomposable summands. Catches a family required
to be nonempty, or to contain `E` itself.
Catalogue: rt-con-gm-equivariant-bundles-i-b-k-e-i-s-s-k-e. -/
theorem nonempty_indecomposableSummands_of_isZero {E : D} (hE : IsZero E) :
    Nonempty (IndecomposableSummands E PEmpty) :=
  ⟨{ obj := PEmpty.elim
     indecomposable := fun i => i.elim
     isSummand := fun i => i.elim
     injective := fun i => i.elim
     exhaustive := fun F hF ⟨s, r, h⟩ => (hF.1 ((IsZero.iff_id_eq_zero F).mpr (by
       rw [← h, hE.eq_of_tgt s 0, zero_comp]))).elim }⟩

/-- The zero object has no indecomposable summand: no family indexed by a point. Catches
representatives not required to be indecomposable.
Catalogue: rt-con-gm-equivariant-bundles-i-b-k-e-i-s-s-k-e. -/
theorem isEmpty_indecomposableSummands_punit_of_isZero {E : D} (hE : IsZero E) :
    IsEmpty (IndecomposableSummands E PUnit) :=
  ⟨fun S => by
    obtain ⟨s, r, h⟩ := S.isSummand PUnit.unit
    exact (S.indecomposable PUnit.unit).1 ((IsZero.iff_id_eq_zero _).mpr (by
      rw [← h, hE.eq_of_tgt s 0, zero_comp]))⟩

/-- An indecomposable object is its own indecomposable summand: the empty family does not
exhaust it. Catches a family without the exhaustion law.
Catalogue: rt-con-gm-equivariant-bundles-i-b-k-e-i-s-s-k-e. -/
theorem isEmpty_indecomposableSummands_pempty_of_indecomposable {E : D} (hE : Indecomposable E) :
    IsEmpty (IndecomposableSummands E PEmpty) :=
  ⟨fun S => (S.exhaustive E hE ⟨𝟙 E, 𝟙 E, Category.comp_id _⟩).elim fun i _ => i.elim⟩

variable {CB CS CF : Type*} [Category CB] [Category CS] [Category CF]

/-- The underlying bundle of `Ẽ_i` is an indecomposable direct summand of `E`. Catches `Ẽ_i`
lifting the whole `E|_{B̂_{k,e}}` instead of its summand `E_i`.
Catalogue: rt-con-gm-equivariant-bundles-i-b-k-e-i-s-s-k-e. -/
theorem GmEquivariantSliceBundles.indecomposable_summand {forget : CB ⥤ D} {resB : CB ⥤ CF}
    {resS : CS ⥤ CF} {E : D} {I : Type*} (B : GmEquivariantSliceBundles forget resB resS E I)
    (i : I) : Indecomposable (forget.obj (B.lift i)) ∧
      ∃ (s : forget.obj (B.lift i) ⟶ E) (r : E ⟶ forget.obj (B.lift i)), s ≫ r = 𝟙 _ := by
  obtain ⟨s, r, h⟩ := B.summands.isSummand i
  refine ⟨⟨fun hZ => (B.summands.indecomposable i).1 (hZ.of_iso (B.liftIso i).symm),
    fun Y W f => (B.summands.indecomposable i).2 Y W ((B.liftIso i).symm ≪≫ f)⟩,
    (B.liftIso i).hom ≫ s, r ≫ (B.liftIso i).inv, ?_⟩
  simp [reassoc_of% h]

/-- When the slice is its own formal neighbourhood (both restrictions the identity), `Ẽ_i^S`
is `Ẽ_i`. Catches `Ẽ_i^S` related to `Ẽ_i` by a mere morphism, not an isomorphism.
Catalogue: rt-con-gm-equivariant-bundles-i-b-k-e-i-s-s-k-e. -/
theorem GmEquivariantSliceBundles.nonempty_sliceLift_iso {forget : CB ⥤ D} {E : D} {I : Type*}
    (B : GmEquivariantSliceBundles forget (𝟭 CB) (𝟭 CB) E I) (i : I) :
    Nonempty (B.sliceLift i ≅ B.lift i) :=
  ⟨B.sliceIso i⟩

/-- Distinct indices give non-isomorphic equivariant bundles `Ẽ_i`. Catches `Ẽ_i` lifting all
of `E`, and a family of summands with repetitions.
Catalogue: rt-con-gm-equivariant-bundles-i-b-k-e-i-s-s-k-e. -/
theorem GmEquivariantSliceBundles.eq_of_iso {forget : CB ⥤ D} {resB : CB ⥤ CF}
    {resS : CS ⥤ CF} {E : D} {I : Type*} (B : GmEquivariantSliceBundles forget resB resS E I)
    {i j : I} (e : B.lift i ≅ B.lift j) : i = j :=
  B.summands.injective i j
    ⟨(B.liftIso i).symm ≪≫ forget.mapIso e ≪≫ B.liftIso j⟩

end Bundles

section SliceModel

variable (k : Type) [Field k]

/-- The structure sheaf of the point `Spec k`: the line `k`. -/
abbrev line : ModuleCat.{0} k := ModuleCat.of k k

variable {k}

/-- Every indecomposable `k`-vector space is a line. -/
theorem nonempty_iso_line_of_indecomposable {F : ModuleCat.{0} k} (hF : Indecomposable F) :
    Nonempty (F ≅ line k) := by
  have hnt : Nontrivial F := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hF.1 (ModuleCat.isZero_of_subsingleton F)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  obtain ⟨Z, hYZ⟩ := Submodule.exists_isCompl (Submodule.span k {v})
  let e : F ≅ ModuleCat.of k (Submodule.span k {v}) ⊞ ModuleCat.of k Z :=
    (Submodule.prodEquivOfIsCompl _ _ hYZ).symm.toModuleIso ≪≫ (ModuleCat.biprodIsoProd
      (ModuleCat.of k (Submodule.span k {v})) (ModuleCat.of k Z)).symm
  rcases hF.2 _ _ e with hY | hZ
  · exfalso
    rw [ModuleCat.isZero_of_iff_subsingleton] at hY
    have h0 : (⟨v, Submodule.mem_span_singleton_self v⟩ : Submodule.span k {v}) = 0 :=
      Subsingleton.elim _ _
    exact hv (congrArg Subtype.val h0)
  · rw [ModuleCat.isZero_of_iff_subsingleton] at hZ
    have hY : Submodule.span k {v} = ⊤ :=
      eq_top_of_isCompl_bot (Submodule.eq_bot_of_subsingleton (p := Z) ▸ hYZ)
    exact ⟨((LinearEquiv.ofTop _ hY).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton k F v hv).symm).toModuleIso⟩

/-- The line `k` is indecomposable. -/
theorem indecomposable_line : Indecomposable (line k) := by
  refine ⟨fun h => ?_, fun Y Z e => ?_⟩
  · rw [ModuleCat.isZero_of_iff_subsingleton] at h
    exact one_ne_zero (Subsingleton.elim (1 : k) 0)
  · let f : k ≃ₗ[k] (Y × Z) := (e ≪≫ ModuleCat.biprodIsoProd Y Z).toLinearEquiv
    have : FiniteDimensional k (Y × Z) := Module.Finite.equiv f
    have : Module.Finite k Y :=
      Module.Finite.of_surjective (LinearMap.fst k Y Z) LinearMap.fst_surjective
    have : Module.Finite k Z :=
      Module.Finite.of_surjective (LinearMap.snd k Y Z) LinearMap.snd_surjective
    have h := f.symm.finrank_eq
    rw [Module.finrank_self, Module.finrank_prod] at h
    rcases Nat.eq_zero_or_pos (Module.finrank k Y) with hY | hY
    · left
      rw [ModuleCat.isZero_iff_subsingleton]
      exact (Module.finrank_zero_iff (R := k)).mp hY
    · right
      rw [ModuleCat.isZero_iff_subsingleton]
      exact (Module.finrank_zero_iff (R := k)).mp (by omega)

variable (k)

/-- The bundle `E = 𝒪 ⊕ 𝒪` on the point: the plane `k ⊞ k`. -/
noncomputable abbrev plane : ModuleCat.{0} k := line k ⊞ line k

/-- The indecomposable summands of `E = k ⊞ k` in `k`-vector spaces: the single isomorphism class
of the line `k`, summand through the first inclusion and projection. -/
noncomputable def planeSummands : IndecomposableSummands (plane k) Unit where
  obj _ := line k
  indecomposable _ := indecomposable_line
  isSummand _ := ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  injective _ _ _ := rfl
  exhaustive _ hF _ := ⟨(), nonempty_iso_line_of_indecomposable hF⟩

/-- The `Gm`-equivariant sheaves on the point: `ℤ`-graded `k`-vector spaces. -/
abbrev GradedVect : Type 1 := GradedObject ℤ (ModuleCat.{0} k)

/-- The total space of the line in weight `0` is the line: the coproduct of a family that is `k`
in degree `0` and initial elsewhere. -/
noncomputable def totalSingleIso (X : ModuleCat.{0} k) :
    (GradedObject.total ℤ (ModuleCat.{0} k)).obj ((GradedObject.single 0).obj X) ≅ X :=
  let c : Cofan (fun i : ℤ => (GradedObject.single 0).obj X i) :=
    Cofan.mk X fun i => if h : i = 0 then (GradedObject.singleObjApplyIsoOfEq 0 X i h).hom
      else (GradedObject.isInitialSingleObjApply 0 X i h).to X
  have h0 : c.inj 0 = (GradedObject.singleObjApplyIso 0 X).hom := by
    change (if h : (0 : ℤ) = 0 then (GradedObject.singleObjApplyIsoOfEq 0 X 0 h).hom
      else (GradedObject.isInitialSingleObjApply 0 X 0 h).to X) = _
    rw [dif_pos rfl]
  have hc : IsColimit c := Cofan.IsColimit.mk c
    (fun s => (GradedObject.singleObjApplyIso 0 X).inv ≫ s.inj 0)
    (fun s i => by
      by_cases h : i = 0
      · subst h
        rw [h0, Iso.hom_inv_id_assoc]
      · exact (GradedObject.isInitialSingleObjApply 0 X i h).hom_ext _ _)
    (fun s m hm => by
      rw [← hm 0, h0, Iso.inv_hom_id_assoc])
  colimit.isoColimitCocone ⟨c, hc⟩

/-- The graded fibre at `t = 0` of a graded `k[t]`-module `M` (a functor `(ℤ, ≤) ⥤ ModuleCat k`,
`t : M_{n-1} → M_n`): `(M / tM)_n = coker (t : M_{n-1} → M_n)`. -/
noncomputable def gradedFibreAtZero :
    (ℤ ⥤ ModuleCat.{0} k) ⥤ GradedObject ℤ (ModuleCat.{0} k) where
  obj F n := cokernel (F.map (homOfLE (show n - 1 ≤ n by omega)))
  map α n := cokernel.map _ _ (α.app (n - 1)) (α.app n) (α.naturality _)
  map_id F := by
    funext n
    apply coequalizer.hom_ext
    simp
  map_comp α β := by
    funext n
    apply coequalizer.hom_ext
    simp

/-- The subspaces of `k`, ordered by inclusion, as `k`-modules. -/
def submoduleFunctor : Submodule k k ⥤ ModuleCat.{0} k where
  obj p := ModuleCat.of k p
  map h := ModuleCat.ofHom (Submodule.inclusion h.le)

/-- The degree-`n` part of `k[t]`, `k tⁿ` for `n ≥ 0` and `0` for `n < 0`, as a subspace of `k`
(the identification `k tⁿ ≅ k` makes multiplication by `t` an inclusion). -/
def nonnegPart (n : ℤ) : Submodule k k := if 0 ≤ n then ⊤ else ⊥

/-- Multiplication by `t` maps each degree of `k[t]` into the next. -/
theorem monotone_nonnegPart : Monotone (nonnegPart k) := fun a b h => by
  unfold nonnegPart
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The structure sheaf `𝒪 = k[t]` of the line, `Gm`-equivariant with `t` of degree `1`. -/
noncomputable def gradedPolynomial : ℤ ⥤ ModuleCat.{0} k :=
  (monotone_nonnegPart k).functor ⋙ submoduleFunctor k

/-- `k[t]` is `k` in each degree `n ≥ 0`. -/
theorem nonnegPart_of_nonneg {n : ℤ} (h : 0 ≤ n) : nonnegPart k n = ⊤ := if_pos h

/-- `k[t]` vanishes in each degree `n < 0`. -/
theorem nonnegPart_of_neg {n : ℤ} (h : n < 0) : nonnegPart k n = ⊥ := if_neg (by omega)

/-- `k[t]` vanishes in each degree `n < 0`. -/
theorem isZero_gradedPolynomial_obj {n : ℤ} (h : n < 0) :
    IsZero ((gradedPolynomial k).obj n) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  change Subsingleton (nonnegPart k n)
  rw [nonnegPart_of_neg k h]
  infer_instance

/-- The graded fibre of `k[t]` at `t = 0` is `k` in degree `0`: in degree `0` it is
`coker (0 → k) ≅ k`, and in degree `n ≠ 0` both sides vanish. -/
noncomputable def gradedFibreIso (n : ℤ) :
    ((gradedFibreAtZero k).obj (gradedPolynomial k)) n ≅
      (GradedObject.single 0).obj (line k) n := by
  by_cases hn : n = 0
  · subst hn
    have hf : (gradedPolynomial k).map (homOfLE (show (0 : ℤ) - 1 ≤ 0 by omega)) = 0 :=
      (isZero_gradedPolynomial_obj k (by omega)).eq_of_src _ _
    have := cokernel.π_of_zero hf
    exact (asIso (cokernel.π _)).symm ≪≫
      (LinearEquiv.ofTop _ (nonnegPart_of_nonneg k le_rfl)).toModuleIso ≪≫
      (GradedObject.singleObjApplyIso 0 (line k)).symm
  · refine IsZero.iso ?_ (GradedObject.isInitialSingleObjApply 0 _ n hn).isZero
    rcases lt_or_gt_of_ne hn with h | h
    · have := (isZero_gradedPolynomial_obj k h).epi
        ((gradedPolynomial k).map (homOfLE (show n - 1 ≤ n by omega)))
      exact isZero_cokernel_of_epi _
    · have : Epi ((gradedPolynomial k).map (homOfLE (show n - 1 ≤ n by omega))) := by
        rw [ModuleCat.epi_iff_surjective]
        rintro ⟨y, -⟩
        refine ⟨⟨y, ?_⟩, rfl⟩
        change y ∈ nonnegPart k (n - 1)
        rw [nonnegPart_of_nonneg k (by omega)]
        trivial
      exact isZero_cokernel_of_epi _

/-- The `Gm`-equivariant bundles for `E = k ⊞ k` on a `Gm`-line contracted onto the point: `Ẽ = k`
in weight `0`, `Ẽ^S = k[t]` graded with `t` of degree `1`, and its graded fibre at `t = 0` is
`k` in degree `0`, the graded `resB Ẽ = Ẽ`. -/
noncomputable def gradedLineSliceBundles :
    GmEquivariantSliceBundles (GradedObject.total ℤ (ModuleCat.{0} k))
      (𝟭 (GradedObject ℤ (ModuleCat.{0} k))) (gradedFibreAtZero k) (plane k) Unit where
  summands := planeSummands k
  lift _ := (GradedObject.single 0).obj (line k)
  liftIso _ := totalSingleIso k (line k)
  sliceLift _ := gradedPolynomial k
  sliceIso _ := GradedObject.isoMk _ _ (gradedFibreIso k)

/-- The `Gm`-equivariant bundles over `ℚ` on the contracted `Gm`-line `S̃_{k,e} = S ×_𝔤 𝔤̃` of
`G = SL₂`, `e` regular nilpotent (not the source's `S̃'_{k,e}`, which is a point there): one class
`I_e = Unit`, `Ẽ = ℚ` in weight `0` over the point `B_{k,e}`, and `Ẽ^S = ℚ[t]` graded with `t` of
degree `1`, whose graded fibre at `t = 0` is `ℚ` in degree `0`.
Catalogue: rt-con-gm-equivariant-bundles-i-b-k-e-i-s-s-k-e. -/
noncomputable def gmLineSliceBundles :
    GmEquivariantSliceBundles (GradedObject.total ℤ (ModuleCat.{0} ℚ))
      (𝟭 (GradedObject ℤ (ModuleCat.{0} ℚ))) (gradedFibreAtZero ℚ) (plane ℚ) Unit :=
  gradedLineSliceBundles ℚ

end SliceModel

end ExoticKoszulSanity
