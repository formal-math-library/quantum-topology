import Canon.AlgebraicGeometry.IndCoh.Singularities
import Canon.AlgebraicGeometry.IndCoh.Singularities.Sanity
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.LinearAlgebra.Basis.VectorSpace

open CategoryTheory Limits MvPolynomial DirectSum AlgebraicGeometry.QuasiSmooth

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.Singularities

variable (k : Type) [Field k]

/-- The homotopy category `K(Vect_k)` of cochain complexes of `k`-vector spaces. -/
abbrev KVect := HomotopyCategory (ModuleCat.{0} k) (ComplexShape.up ℤ)

/-- The coherent objects of `K(Vect_k)`, those isomorphic to a bounded complex of
finite-dimensional vector spaces. -/
def isCohKVect : ObjectProperty (KVect k) := fun M =>
  ∃ (C : CochainComplex (ModuleCat.{0} k) ℤ) (S : Finset ℤ),
    (∀ i, Module.Finite k (C.X i)) ∧ (∀ i ∉ S, IsZero (C.X i)) ∧
      Nonempty (M ≅ (HomotopyCategory.quotient _ _).obj C)

instance : (isCohKVect k).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨C, S, h₁, h₂, ⟨e'⟩⟩
    exact ⟨C, S, h₁, h₂, ⟨e.symm ≪≫ e'⟩⟩

/-- The point `(x, y) = (0, 0)` of `Sing(Z)` for the smooth point, the ring map
`𝒪(Sing Z) → k`. -/
noncomputable def singEval : SingRing (smoothPoint (k := k)) →+* k :=
  evalPoint _ 0 (fun _ => by simp) (fun _ => by simp)

lemma singEval_rename (a : MvPolynomial Unit k) :
    singEval k (algebraMap (MvPolynomial (Unit ⊕ Unit) k) _ (rename Sum.inl a)) = eval 0 a := by
  change aeval 0 (rename Sum.inl a) = _
  rw [aeval_rename]
  rfl

lemma singEval_X (j : Unit) :
    singEval k (algebraMap (MvPolynomial (Unit ⊕ Unit) k) _ (X (Sum.inr j))) = 0 := by
  change aeval 0 (X (Sum.inr j) : MvPolynomial (Unit ⊕ Unit) k) = _
  simp

lemma singEval_surjective : Function.Surjective (singEval k) := fun c =>
  ⟨algebraMap (MvPolynomial (Unit ⊕ Unit) k) _ (MvPolynomial.C c), by
    change aeval 0 (MvPolynomial.C c : MvPolynomial (Unit ⊕ Unit) k) = _
    simp⟩

variable {k}

/-- Chain maps out of a bounded complex into a degreewise finite-dimensional complex form a
finite-dimensional space. -/
lemma finite_hom_of_bounded (C D : CochainComplex (ModuleCat.{0} k) ℤ) (S : Finset ℤ)
    [∀ i, Module.Finite k (C.X i)] [∀ i, Module.Finite k (D.X i)]
    (hS : ∀ i ∉ S, IsZero (C.X i)) : Module.Finite k (C ⟶ D) := by
  let L : (C ⟶ D) →ₗ[k] ((i : S) → (C.X i →ₗ[k] D.X i)) :=
    { toFun := fun g i => (g.f i).hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    ext i : 1
    by_cases hi : i ∈ S
    · exact ModuleCat.hom_ext (congrFun hg ⟨i, hi⟩)
    · exact (hS i hi).eq_of_src _ _
  exact FiniteDimensional.of_injective L hL

/-- A complex concentrated in `S` has no non-zero chain maps to its shift by `n` unless `n`
is a difference of two elements of `S`. -/
lemma subsingleton_hom_shift (C : CochainComplex (ModuleCat.{0} k) ℤ) (S : Finset ℤ)
    (hS : ∀ i ∉ S, IsZero (C.X i)) (n : ℤ) (hn : n ∉ (S ×ˢ S).image fun p => p.2 - p.1) :
    Subsingleton (C ⟶ C⟦n⟧) := by
  constructor
  intro g g'
  ext i : 1
  by_cases hi : i ∈ S
  · have h : i + n ∉ S := fun h =>
      hn (Finset.mem_image.2 ⟨(i, i + n), Finset.mem_product.2 ⟨hi, h⟩, by ring⟩)
    exact (show IsZero ((C⟦n⟧).X i) from hS _ h).eq_of_tgt _ _
  · exact (hS i hi).eq_of_src _ _

/-- For `e : M ≅ [C]`, every shifted endomorphism of `M` comes from a chain map
`C ⟶ C[n]`. -/
noncomputable def homShiftOfComplex {M : KVect k} (C : CochainComplex (ModuleCat.{0} k) ℤ)
    (e : M ≅ (HomotopyCategory.quotient _ _).obj C) (n : ℤ) :
    (C ⟶ C⟦n⟧) →ₗ[k] (M ⟶ M⟦n⟧) where
  toFun g := e.hom ≫ (HomotopyCategory.quotient _ _).map g ≫
    ((HomotopyCategory.quotient _ _).commShiftIso n).hom.app C ≫ e.inv⟦n⟧'
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma homShiftOfComplex_surjective {M : KVect k} (C : CochainComplex (ModuleCat.{0} k) ℤ)
    (e : M ≅ (HomotopyCategory.quotient _ _).obj C) (n : ℤ) :
    Function.Surjective (homShiftOfComplex C e n) := by
  intro ψ
  obtain ⟨g, hg⟩ := (HomotopyCategory.quotient (ModuleCat.{0} k) (ComplexShape.up ℤ)).map_surjective
    (e.inv ≫ ψ ≫ e.hom⟦n⟧' ≫ ((HomotopyCategory.quotient _ _).commShiftIso n).inv.app C)
  refine ⟨g, ?_⟩
  simp only [homShiftOfComplex, LinearMap.coe_mk, AddHom.coe_mk, hg, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp, e.hom_inv_id]
  simp

/-- A direct sum of finite-dimensional spaces, almost all zero, is finite-dimensional. -/
lemma finite_directSum (V : ℤ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
    [∀ n, Module.Finite k (V n)] (T : Finset ℤ) (hT : ∀ n ∉ T, Subsingleton (V n)) :
    Module.Finite k (⨁ n, V n) := by
  let L : ((n : T) → V n) →ₗ[k] ⨁ n, V n := ∑ n : T, (lof k ℤ V n).comp (LinearMap.proj n)
  refine Module.Finite.of_surjective L ?_
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro x hx
  clear hx
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of n v =>
    by_cases hn : n ∈ T
    · refine ⟨Pi.single ⟨n, hn⟩ v, ?_⟩
      simp only [L, LinearMap.sum_apply]
      rw [Finset.sum_eq_single ⟨n, hn⟩ (fun m _ hm => by
        rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hm, map_zero])
        (by simp)]
      rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, lof_eq_of]
    · rw [(hT n hn).elim v 0, map_zero]
      exact zero_mem _
  | add x y hx hy => exact add_mem hx hy

lemma finite_gradedEnd {M : KVect k} (hM : isCohKVect k M) : Module.Finite k (GradedEnd M) := by
  obtain ⟨C, S, hfin, hS, ⟨e⟩⟩ := hM
  have : ∀ n : ℤ, Module.Finite k (ShiftedHom M M n) := fun n =>
    have : ∀ i, Module.Finite k ((C⟦n⟧).X i) := fun i => hfin (i + n)
    have := finite_hom_of_bounded C (C⟦n⟧) S hS
    Module.Finite.of_surjective _ (homShiftOfComplex_surjective C e n)
  refine finite_directSum _ ((S ×ˢ S).image fun p => p.2 - p.1) fun n hn => ?_
  have := subsingleton_hom_shift C S hS n hn
  exact (homShiftOfComplex_surjective C e n).subsingleton

variable (k)

/-- `𝒪(Sing Z) = k` acting on `End^*(M)` through the point `(0, 0)`. -/
noncomputable abbrev endModuleK (M : KVect k) :
    Module (SingRing (smoothPoint (k := k))) (GradedEnd M) :=
  Module.compHom _ (singEval k)

lemma finite_endModuleK {M : KVect k} (hM : isCohKVect k M) :
    letI := endModuleK k M
    Module.Finite (SingRing (smoothPoint (k := k))) (GradedEnd M) := by
  let := endModuleK k M
  let : Algebra (SingRing (smoothPoint (k := k))) k := (singEval k).toAlgebra
  have : IsScalarTower (SingRing (smoothPoint (k := k))) k (GradedEnd M) :=
    ⟨fun r a m => mul_smul (singEval k r) a m⟩
  have : Module.Finite (SingRing (smoothPoint (k := k))) k :=
    Module.Finite.of_surjective (Algebra.linearMap _ k) (singEval_surjective k)
  have := finite_gradedEnd hM
  exact Module.Finite.trans k (GradedEnd M)

/-- The cohomological operators of the point `Z = {x = 0} ⊆ 𝔸¹` on `K(Vect_k)`: `Coh(Z)` the
bounded complexes of finite-dimensional spaces, `x` acting by evaluation at `0`, `y` by zero,
`𝒪(Sing Z) = k` acting on `End^*(M)` through `(x, y) = (0, 0)`. -/
noncomputable def pointOperators : CohomologicalOperators (smoothPoint (k := k)) (KVect k) where
  isCoh := isCohKVect k
  isClosedUnderIsomorphisms_isCoh := inferInstance
  scalar p := eval 0 p • 𝟙 (𝟭 (KVect k))
  scalar_app_shift p X a := by simp
  op _ := 0
  op_app_shift _ _ _ := by simp
  endModule M := endModuleK k M
  smul_C M a n φ := by
    change singEval k (algebraMap (MvPolynomial (Unit ⊕ Unit) k) _ (rename Sum.inl a)) •
      (of (fun n : ℤ => ShiftedHom M M n) n φ) = _
    rw [singEval_rename]
    simp [← lof_eq_of k]
  smul_X M j n φ := by
    change singEval k (algebraMap (MvPolynomial (Unit ⊕ Unit) k) _ (X (Sum.inr j))) •
      (of (fun n : ℤ => ShiftedHom M M n) n φ) = _
    rw [singEval_X]
    simp
  finite_endModule M hM _ _ := finite_endModuleK k hM

/-- The cohomological operators of the point `Z = {x = 0} ⊆ 𝔸¹_ℚ` on `K(Vect_ℚ)`
(`pointOperators ℚ`): `IndCoh(pt) = Vect_ℚ`, `Coh(pt)` the bounded complexes of finite-dimensional
spaces, `Sing(pt) = pt`. -/
noncomputable def pointOperatorsRat :
    CohomologicalOperators (smoothPoint (k := ℚ)) (KVect ℚ) :=
  pointOperators ℚ

section Generates

variable {k}

/-- A generalized inverse `g` of a linear map `f` over a field, `f g f = f`. -/
lemma exists_genInverse {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) : ∃ g : W →ₗ[k] V, f ∘ₗ g ∘ₗ f = f := by
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range f).subtype
    (Submodule.ker_subtype _)
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  refine ⟨r ∘ₗ q, LinearMap.ext fun x => ?_⟩
  have h1 : q (f x) = f.rangeRestrict x := LinearMap.congr_fun hq (f.rangeRestrict x)
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict x))
  simp only [LinearMap.comp_apply, h1]
  simpa using h2

variable (F : CochainComplex (ModuleCat.{0} k) ℤ)

/-- Generalized inverses of the differentials of `F`. -/
noncomputable def sInv (i j : ℤ) : F.X j →ₗ[k] F.X i :=
  Classical.choose (exists_genInverse (F.d i j).hom)

lemma d_sInv_d (i j : ℤ) (x : F.X i) :
    (F.d i j).hom (sInv F i j ((F.d i j).hom x)) = (F.d i j).hom x :=
  LinearMap.congr_fun (Classical.choose_spec (exists_genInverse (F.d i j).hom)) x

lemma d_d_apply (i j l : ℤ) (x : F.X i) : (F.d j l).hom ((F.d i j).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, F.d_comp_d]
  rfl

/-- The chain map `e = 1 - (d s + s d)`, homotopic to the identity, with image in the
cycles and killing the boundaries. -/
noncomputable def eMap : F ⟶ F :=
  𝟙 F - Homotopy.nullHomotopicMap' (fun i j _ => ModuleCat.ofHom (sInv F j i))

lemma eMap_f_apply (n : ℤ) (x : F.X n) : ((eMap F).f n).hom x =
    x - (sInv F n (n + 1) ((F.d n (n + 1)).hom x) + (F.d (n - 1) n).hom (sInv F (n - 1) n x)) := by
  rw [eMap, HomologicalComplex.sub_f_apply, Homotopy.nullHomotopicMap'_f
    (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)
    (show (ComplexShape.up ℤ).Rel n (n + 1) by simp)]
  simp

lemma d_eMap (n : ℤ) (x : F.X n) : (F.d n (n + 1)).hom (((eMap F).f n).hom x) = 0 := by
  rw [eMap_f_apply, map_sub, map_add, d_sInv_d, d_d_apply]
  simp

lemma eMap_d (n : ℤ) (x : F.X n) : ((eMap F).f (n + 1)).hom ((F.d n (n + 1)).hom x) = 0 := by
  have := congrArg (fun f => f.hom x) ((eMap F).comm n (n + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  rw [← this, d_eMap]

lemma quotient_map_eMap : (HomotopyCategory.quotient _ _).map (eMap F) = 𝟙 _ := by
  rw [eMap, Functor.map_sub, HomotopyCategory.eq_of_homotopy _ _ (Homotopy.nullHomotopy' _),
    Functor.map_zero, sub_zero, CategoryTheory.Functor.map_id]

/-- The cycles of `F` in degree `n`. -/
abbrev cyc (n : ℤ) : Submodule k (F.X n) := LinearMap.ker (F.d n (n + 1)).hom

/-- The boundaries of `F` in degree `n`. -/
abbrev bdry (n : ℤ) : Submodule k (F.X n) := LinearMap.range (F.d (n - 1) n).hom

lemma bdry_le_cyc (n : ℤ) : bdry F n ≤ cyc F n := by
  rintro _ ⟨y, rfl⟩
  exact d_d_apply F _ _ _ y

/-- The cohomology `Z^n / B^n` of `F`. -/
abbrev homol (n : ℤ) := cyc F n ⧸ (bdry F n).comap (cyc F n).subtype

/-- The index set of a basis of the cohomology in degree `n`. -/
abbrev idx (n : ℤ) := Module.Basis.ofVectorSpaceIndex k (homol F n)

/-- The basis of the cohomology. -/
noncomputable abbrev bas (n : ℤ) : Module.Basis (idx F n) k (homol F n) :=
  Module.Basis.ofVectorSpace k _

/-- A cycle representing a basis vector of the cohomology. -/
noncomputable def lift (n : ℤ) (b : idx F n) : cyc F n :=
  (Submodule.Quotient.mk_surjective _ (bas F n b)).choose

lemma mk_lift (n : ℤ) (b : idx F n) : Submodule.Quotient.mk (lift F n b) = bas F n b :=
  (Submodule.Quotient.mk_surjective _ (bas F n b)).choose_spec

/-- The representing cycles, in `F.X n`. -/
noncomputable def rep (n : ℤ) (b : idx F n) : F.X n := (lift F n b : F.X n)

lemma d_rep (n : ℤ) (b : idx F n) : (F.d n (n + 1)).hom (rep F n b) = 0 := (lift F n b).2

/-- A retraction of `F.X n` onto the cycles. -/
noncomputable def ret (n : ℤ) : F.X n →ₗ[k] cyc F n :=
  (LinearMap.exists_leftInverse_of_injective (cyc F n).subtype (Submodule.ker_subtype _)).choose

lemma ret_apply (n : ℤ) (z : cyc F n) : ret F n z = z :=
  LinearMap.congr_fun
    (LinearMap.exists_leftInverse_of_injective (cyc F n).subtype
      (Submodule.ker_subtype _)).choose_spec z

/-- The coordinates in the cohomology basis. -/
noncomputable def coord (n : ℤ) : F.X n →ₗ[k] (idx F n →₀ k) :=
  (bas F n).repr.toLinearMap ∘ₗ ((bdry F n).comap (cyc F n).subtype).mkQ ∘ₗ ret F n

lemma coord_rep (n : ℤ) (b : idx F n) : coord F n (rep F n b) = Finsupp.single b 1 := by
  have := ret_apply F n (lift F n b)
  simp only [coord, LinearMap.comp_apply, rep] at this ⊢
  rw [this, Submodule.mkQ_apply, mk_lift]
  exact (bas F n).repr_self b

lemma coord_bdry (n : ℤ) (y : F.X n) (hy : y ∈ bdry F n) : coord F n y = 0 := by
  have := ret_apply F n ⟨y, bdry_le_cyc F n hy⟩
  simp only [coord, LinearMap.comp_apply] at this ⊢
  rw [this, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero _ (x := (⟨y, bdry_le_cyc F n hy⟩ : cyc F n))).2 hy, map_zero]

lemma sub_mem_bdry (n : ℤ) (z : F.X n) (hz : z ∈ cyc F n) :
    z - Finsupp.linearCombination k (rep F n) (coord F n z) ∈ bdry F n := by
  have hr := ret_apply F n ⟨z, hz⟩
  have key : Submodule.Quotient.mk (p := (bdry F n).comap (cyc F n).subtype)
      (⟨z, hz⟩ - Finsupp.linearCombination k (lift F n) (coord F n z)) = 0 := by
    rw [Submodule.Quotient.mk_sub, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply,
      Finsupp.apply_linearCombination]
    have : (((bdry F n).comap (cyc F n).subtype).mkQ ∘ lift F n) = bas F n :=
      funext fun b => mk_lift F n b
    rw [this]
    simp only [coord, LinearMap.comp_apply, hr, LinearEquiv.coe_coe,
      Module.Basis.linearCombination_repr]
    exact sub_self _
  have := (Submodule.Quotient.mk_eq_zero _).1 key
  rw [Submodule.mem_comap, map_sub, Finsupp.apply_linearCombination] at this
  exact this

variable (k) in
/-- The complex `k[-n]`, the line `k` in degree `n`. -/
noncomputable abbrev sing (n : ℤ) : CochainComplex (ModuleCat.{0} k) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} k) (ComplexShape.up ℤ) n).obj (ModuleCat.of k k)

variable (k) in
/-- The generator `1` of `k[-n]` in degree `n`. -/
noncomputable def one (n : ℤ) : (sing k n).X n :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (ModuleCat.of k k)).inv.hom (1 : k)

lemma sing_hom_ext {T : CochainComplex (ModuleCat.{0} k) ℤ} {n : ℤ} {α β : sing k n ⟶ T}
    (h : (α.f n).hom (one k n) = (β.f n).hom (one k n)) : α = β := by
  apply HomologicalComplex.from_single_hom_ext
  rw [← cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n
    (ModuleCat.of k k)).inv]
  ext
  exact h

lemma d_sing_hom {T : CochainComplex (ModuleCat.{0} k) ℤ} {n : ℤ} (α : sing k n ⟶ T) :
    (T.d n (n + 1)).hom ((α.f n).hom (one k n)) = 0 := by
  have h := α.comm n (n + 1)
  rw [(HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n (ModuleCat.of k k) (n + 1)
    (by omega)).eq_of_tgt ((sing k n).d n (n + 1)) 0, zero_comp] at h
  rw [← ModuleCat.comp_apply, h]
  rfl

lemma isCohKVect_sing (n : ℤ) :
    isCohKVect k ((HomotopyCategory.quotient _ _).obj (sing k n)) := by
  refine ⟨sing k n, {n}, fun i => ?_, fun i hi => ?_, ⟨Iso.refl _⟩⟩
  · by_cases hi : i = n
    · subst hi
      exact Module.Finite.equiv (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i
        (ModuleCat.of k k)).symm.toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n (ModuleCat.of k k) i hi)
      infer_instance
  · exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simpa using hi)

/-- The inclusion `k[-n] ⟶ F` of the representing cycle of a cohomology basis vector. -/
noncomputable def incl (p : Σ n, idx F n) : sing k p.1 ⟶ F :=
  HomologicalComplex.mkHomFromSingle
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (rep F p.1 p.2)))
    (by
      rintro j (rfl : p.1 + 1 = j)
      ext
      simp [d_rep])

lemma incl_f_one (p : Σ n, idx F n) : ((incl F p).f p.1).hom (one k p.1) = rep F p.1 p.2 := by
  simp [incl, HomologicalComplex.mkHomFromSingle_f, one]

/-- The chain map `F ⟶ T` sending each representing cycle to a given cycle of `T`. -/
noncomputable def descMap (T : CochainComplex (ModuleCat.{0} k) ℤ)
    (α : ∀ p : Σ n, idx F n, sing k p.1 ⟶ T) : F ⟶ T where
  f n := ModuleCat.ofHom (Finsupp.linearCombination k (fun b => ((α ⟨n, b⟩).f n).hom (one k n)) ∘ₗ
    coord F n ∘ₗ ((eMap F).f n).hom)
  comm' i j := by
    rintro (rfl : i + 1 = j)
    ext x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, eMap_d, map_zero,
      Finsupp.apply_linearCombination]
    have h0 : (⇑(T.d i (i + 1)).hom ∘ fun b => ((α ⟨i, b⟩).f i).hom (one k i)) = 0 :=
      funext fun b => d_sing_hom _
    rw [h0]
    simp

lemma incl_descMap (T : CochainComplex (ModuleCat.{0} k) ℤ)
    (α : ∀ p : Σ n, idx F n, sing k p.1 ⟶ T) (p : Σ n, idx F n) :
    incl F p ≫ descMap F T α = α p := by
  apply sing_hom_ext
  obtain ⟨n, b⟩ := p
  change ((descMap F T α).f n).hom (((incl F ⟨n, b⟩).f n).hom (one k n)) = _
  rw [incl_f_one]
  simp only [descMap, ModuleCat.hom_ofHom, LinearMap.comp_apply, eMap_f_apply, d_rep, map_zero,
    zero_add]
  rw [map_sub, coord_rep, coord_bdry F n _ ⟨_, rfl⟩, sub_zero, Finsupp.linearCombination_single,
    one_smul]

lemma incl_f_one' (n : ℤ) (b : idx F n) :
    ((incl F ⟨n, b⟩).f n).hom (one k n) = rep F n b :=
  incl_f_one F ⟨n, b⟩

/-- The homotopy class of a chain map out of `F` is determined by its restrictions to the
representing cycles. -/
lemma quotient_map_ext {T : CochainComplex (ModuleCat.{0} k) ℤ} (u v : F ⟶ T)
    (h : ∀ p : Σ n, idx F n, (HomotopyCategory.quotient _ _).map (incl F p ≫ u) =
      (HomotopyCategory.quotient _ _).map (incl F p ≫ v)) :
    (HomotopyCategory.quotient _ _).map u = (HomotopyCategory.quotient _ _).map v := by
  let hp := fun p => HomotopyCategory.homotopyOfEq _ _ (h p)
  let g := u - v
  let σ : ∀ (p : Σ n, idx F n) (j : ℤ), T.X j := fun p j => ((hp p).hom p.1 j).hom (one k p.1)
  have hσ : ∀ (n : ℤ) (b : idx F n),
      (g.f n).hom (rep F n b) = (T.d (n - 1) n).hom (σ ⟨n, b⟩ (n - 1)) := by
    intro n b
    have := congrArg (fun f => f.hom (one k n)) ((hp ⟨n, b⟩).comm n)
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp),
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n (ModuleCat.of k k) (n + 1)
        (by omega)).eq_of_tgt ((sing k n).d n (n + 1)) 0, zero_comp, zero_add] at this
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_add, LinearMap.add_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [incl_f_one'] at this
    simp only [g, HomologicalComplex.sub_f_apply, ModuleCat.hom_sub, LinearMap.sub_apply, σ]
    rw [this]
    abel
  let β : ∀ i, F.X i →ₗ[k] F.X i := fun i => ((eMap F).f i).hom -
    Finsupp.linearCombination k (rep F i) ∘ₗ coord F i ∘ₗ ((eMap F).f i).hom
  let H : ∀ i j, (ComplexShape.up ℤ).Rel j i → (F.X i ⟶ T.X j) := fun i j _ => ModuleCat.ofHom
    (Finsupp.linearCombination k (fun b => σ ⟨i, b⟩ j) ∘ₗ coord F i ∘ₗ ((eMap F).f i).hom +
      (g.f j).hom ∘ₗ sInv F j i ∘ₗ β i)
  have key : eMap F ≫ g = Homotopy.nullHomotopicMap' H := by
    ext n x
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)
      (show (ComplexShape.up ℤ).Rel n (n + 1) by simp)]
    simp only [H, β, HomologicalComplex.comp_f, ModuleCat.hom_comp, ModuleCat.hom_add,
      ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      eMap_d, map_zero, sub_zero, zero_add]
    set z := ((eMap F).f n).hom x
    obtain ⟨y, hy⟩ := sub_mem_bdry F n z (d_eMap F n x)
    have h1 : (T.d (n - 1) n).hom ((g.f (n - 1)).hom (sInv F (n - 1) n
        (z - Finsupp.linearCombination k (rep F n) (coord F n z)))) =
        (g.f n).hom (z - Finsupp.linearCombination k (rep F n) (coord F n z)) := by
      have := congrArg (fun f => f.hom (sInv F (n - 1) n ((F.d (n - 1) n).hom y)))
        (g.comm (n - 1) n)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, d_sInv_d] at this
      rw [← hy, this]
    have h2 : (T.d (n - 1) n).hom (Finsupp.linearCombination k (fun b => σ ⟨n, b⟩ (n - 1))
        (coord F n z)) = (g.f n).hom (Finsupp.linearCombination k (rep F n) (coord F n z)) := by
      rw [Finsupp.apply_linearCombination, Finsupp.apply_linearCombination]
      rw [show (⇑(T.d (n - 1) n).hom ∘ fun b => σ ⟨n, b⟩ (n - 1)) = ⇑(g.f n).hom ∘ rep F n from
        funext fun b => (hσ n b).symm]
    rw [map_add, h2, h1, ← map_add, add_sub_cancel]
  have hQ : (HomotopyCategory.quotient _ _).map g = 0 := by
    rw [← Category.id_comp ((HomotopyCategory.quotient _ _).map g), ← quotient_map_eMap F,
      ← Functor.map_comp, key, HomotopyCategory.eq_of_homotopy _ _ (Homotopy.nullHomotopy' H),
      Functor.map_zero]
  rw [← sub_eq_zero, ← Functor.map_sub]
  exact hQ

/-- `F`, in `K(Vect_k)`, as the coproduct of the lines `k[-n]` spanned by the
representatives of a basis of its cohomology. -/
noncomputable def cofanF :
    Cofan (fun p : Σ n, idx F n => (HomotopyCategory.quotient _ _).obj (sing k p.1)) :=
  Cofan.mk ((HomotopyCategory.quotient _ _).obj F) fun p =>
    (HomotopyCategory.quotient _ _).map (incl F p)

/-- Chain-map representatives of a family of maps out of the lines `k[-n]`. -/
noncomputable def liftInj (T : KVect k)
    (x : ∀ p : Σ n, idx F n, (HomotopyCategory.quotient _ _).obj (sing k p.1) ⟶ T)
    (p : Σ n, idx F n) : sing k p.1 ⟶ T.as :=
  ((HomotopyCategory.quotient _ _).map_surjective (X := sing k p.1) (Y := T.as) (x p)).choose

lemma map_liftInj (T : KVect k)
    (x : ∀ p : Σ n, idx F n, (HomotopyCategory.quotient _ _).obj (sing k p.1) ⟶ T)
    (p : Σ n, idx F n) : (HomotopyCategory.quotient _ _).map (liftInj F T x p) = x p :=
  ((HomotopyCategory.quotient _ _).map_surjective (X := sing k p.1) (Y := T.as) (x p)).choose_spec

/-- `cofanF F` is a coproduct in `K(Vect_k)`. -/
noncomputable def isColimitCofanF : IsColimit (cofanF F) :=
  Cofan.IsColimit.mk _
    (fun t => (HomotopyCategory.quotient _ _).map (descMap F t.pt.as (liftInj F t.pt t.inj)))
    (fun t p => by
      change (HomotopyCategory.quotient _ _).map (incl F p) ≫ _ = _
      refine (Functor.map_comp _ _ _).symm.trans ?_
      refine (congrArg (HomotopyCategory.quotient _ _).map
        (incl_descMap F t.pt.as (liftInj F t.pt t.inj) p)).trans ?_
      exact map_liftInj F t.pt t.inj p)
    (fun t m hm => by
      obtain ⟨m', hm'⟩ := (HomotopyCategory.quotient _ _).map_surjective (X := F) (Y := t.pt.as) m
      rw [← hm']
      apply quotient_map_ext
      intro p
      rw [Functor.map_comp, Functor.map_comp, hm']
      refine (hm p).trans ?_
      refine (map_liftInj F t.pt t.inj p).symm.trans ?_
      refine (congrArg (HomotopyCategory.quotient _ _).map
        (incl_descMap F t.pt.as (liftInj F t.pt t.inj) p).symm).trans ?_
      exact Functor.map_comp _ _ _)

variable (k) in
/-- `Coh(pt)` generates `K(Vect_k)`: every complex is, in the homotopy category, the coproduct of
the lines `k[-n]` spanned by a basis of its cohomology. -/
theorem pointOperators_cohGenerates : (pointOperators k).CohGenerates := by
  refine ⟨fun P _ _ hcolim hcoh F => ?_⟩
  have := hcolim (Σ n, idx F.as n)
  exact ObjectProperty.IsClosedUnderColimitsOfShape.colimitsOfShape_le (P := P)
    (J := Discrete (Σ n, idx F.as n)) _ ⟨{
      diag := Discrete.functor fun p : Σ n, idx F.as n =>
        (HomotopyCategory.quotient _ _).obj (sing k p.1)
      ι := (cofanF F.as).ι
      isColimit := isColimitCofanF F.as
      prop_diag_obj := fun p => hcoh _ (isCohKVect_sing p.as.1) }⟩

end Generates

/-- `Coh(pt)` generates `K(Vect_ℚ)`, for the cohomological operators `pointOperatorsRat` of the
point `Z = {x = 0} ⊆ 𝔸¹_ℚ`. -/
theorem pointOperatorsRat_cohGenerates : pointOperatorsRat.CohGenerates :=
  pointOperators_cohGenerates ℚ

end RT.Witnesses.AlgebraicGeometry.IndCoh.Singularities
