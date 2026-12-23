import Canon.RingTheory.RouquierComplex
import Canon.Lemmas.RingTheory.GradedBimodCat.Link
import Canon.RepresentationTheory.Soergel.PolynomialRing
import Canon.RingTheory.BottSamelsonBimodule.Sanity
import Canon.RepresentationTheory.Coxeter.Realization.Sanity
import Mathlib.Algebra.Homology.Homotopy

/-!
# Tests for the Bott–Samelson bimodule `B_s` and the Rouquier complex `F_s`

Tests for the graded bimodules `GradedBimodCat`, for `BottSamelsonBimodule.gradedBimod`, the
graded bimodule `B_s = (R ⊗ R)(1)` of a simple reflection of a realization, and for
`BottSamelsonBimodule.rouquierComplex`, the complex `0 → B_s → R(1) → 0`.

* Graded bimodules: an element of two different degrees is zero (`eq_zero_of_mem_of_mem`), so a
  bimodule that is its own piece in every degree is no graded bimodule unless it is zero
  (`not_forall_piece_eq_top`); every element is a sum of homogeneous ones (`iSup_piece`); acting
  on the two sides adds the degrees (`smul_op_smul_mem`). The morphisms are the additive maps of
  degree zero that commute with both actions (`exists_hom_iff`, `hom_ext`); an isomorphism is a
  bijection matching actions and degrees (`exists_addEquiv_of_iso`); the zero objects are the
  bimodules with one element (`isZero_iff_subsingleton`).
* The shift: the piece of degree `d` of `R(n)` is the piece of degree `d + n` of `R`
  (`mem_piece_ofRing_iff`), so `1` has degree `-n` in `R(n)` (`one_mem_piece_ofRing_iff`), and
  the morphisms from `R` to `R(n)` are the multiplications by the elements of degree `n`
  (`hom_ofRing`, `exists_hom_ofRing`).
* The two-term complex of any endomorphism `s` of a graded ring such that the parts of `R ⊗ R`
  decompose it: in the category of graded bimodules the term of degree `0` is `(R ⊗ R)(1)`, the
  term of degree `1` is `R(1)` and the differential is the multiplication map (`exists_iso`); the
  same without the category, through additive bijections that respect the two actions and the
  degrees, the differential being `f ⊗ g ↦ fg` (`exists_addEquiv`); the term of degree `1` is a
  free left module on one generator of degree `-1` (`exists_generator_X_one`); all other terms
  and differentials are zero (`isZero_X`, `subsingleton_X`, `d_eq_zero`); the differential is
  onto (`d_surjective`) and not zero (`d_ne_zero`, `not_isZero_X_one`); for a reflection with a
  root of degree `2` its kernel is a free left module on one generator of degree `1`
  (`exists_kernel_generator`); the complex is not contractible when `s` moves an element
  (`not_contractible`). In `(R ⊗ R)(1)` the element `1 ⊗ 1` has degree `-1`
  (`cId_mem_piece_ofGrading_iff`).
* `B_s` for a simple reflection `s` of a realization: the two actions are on the two factors
  (`smul_op_smul_tmul`); the tensor product is over the elements fixed by `s`, no more and no
  less (`smul_cId_eq_op_smul_cId_iff`), a linear form passes across the tensor sign exactly when
  it vanishes on the coroot of `s` (`ι_smul_cId_eq_op_smul_cId_iff`), and the root does not
  (`simpleRoot_smul_cId_ne`); `c_id` has degree `-1` and `c_s` degree `1`, and no other
  (`cId_mem_piece_iff`, `cSimple_mem_piece_iff`); `a ⊗ b` has degree `deg a + deg b - 1`
  (`tmul_mem_piece_iff`); the relations (3.2) `r · c_s = c_s · r` and (3.3)
  `r · c_id = c_id · s(r) + ∂_s(r) · c_s` hold (`smul_cSimple`, `smul_cId`); `c_id`, `c_s` is a
  basis as a left and as a right module (`existsUnique_left`, `existsUnique_right`), also degree
  by degree (`mem_piece_iff`), and `B_s` vanishes below the degree `-1` (`piece_eq_bot`).
* `F_s` for a simple reflection of a realization: its terms and its differential
  (`exists_addEquiv_rouquierComplex`); it vanishes outside the degrees `0` and `1`, has no
  cohomology in degree `1`, its cohomology in degree `0` is free of rank one, generated in
  degree `1`, and it is not contractible (`rouquierComplex_cohomology`).
* The category of graded bimodules is abelian (`exists_abelian`): the kernel of a morphism is
  the sub-bimodule of the elements sent to zero (`exists_kernel`) and its cokernel the quotient
  by its image (`exists_cokernel`), both with the degrees of the bimodule; the monomorphisms are
  the injective morphisms, the epimorphisms the surjective ones and the isomorphisms the
  bijective ones (`mono_iff_injective`, `epi_iff_surjective`, `isIso_iff_bijective`); the direct
  sum is the product, degree by degree (`exists_biproduct`).
* The shift `M(n)` of any graded bimodule: the same bimodule with the piece of degree `d + n` in
  degree `d` (`exists_addEquiv_shift`); `R(n)` is the shift of `R` (`shift_ofRing`); shifting by
  `0` changes nothing and shifts add up (`nonempty_shift_iso`); the shift is an equivalence of
  categories (`isEquivalence_shiftFunctor`); `B_s` shifted back by one is `R ⊗ R` with the total
  degree (`tmul_mem_piece_shift`). The morphisms from `M` to `N(i)` are the bimodule maps of
  degree `i` (`exists_hom_shift_iff`), and `Hom•(M, N)` is the direct sum of these groups
  (`exists_gradedHom_addEquiv`).
* Finite generation, which the source asks and the definition does not: a graded bimodule is
  finitely generated when every element is a sum of elements `a · s · b` with `s` in a finite
  set (`finitelyGenerated_iff`); `R(n)` and `B_s` are (`finitelyGenerated_ofRing`,
  `finitelyGenerated_ofGrading`, `finitelyGenerated_gradedBimod`); quotients, isomorphic copies,
  shifts and direct sums of finitely generated graded bimodules are finitely generated
  (`finitelyGenerated_of_surjective`, `finitelyGenerated_of_iso`, `finitelyGenerated_shift_iff`,
  `finitelyGenerated_biprod_iff`); the finitely supported sequences of elements of `R` are a
  graded bimodule that is not finitely generated (`exists_not_finitelyGenerated`). When
  `R ⊗ Rᵐᵒᵖ` is Noetherian, as for the polynomial functions on a vector space of finite
  dimension over a field, the kernel of a morphism from a finitely generated graded bimodule on
  which the scalars act in the same way on the two sides is finitely generated
  (`finitelyGenerated_kernel`, `finitelyGenerated_kernel_poly`).
* The graded modules over `R ⊗ Rᵐᵒᵖ` of `GradedBimodule` are these graded bimodules: `r` acts on
  the left as `r ⊗ 1` and on the right as `1 ⊗ r` (`exists_addEquiv_ofGradedBimodule`), by a full
  and faithful functor (`full_faithful_ofGradedBimoduleFunctor`) whose image consists of the
  graded bimodules on which the ground ring acts in the same way on the two sides
  (`essImage_ofGradedBimoduleFunctor_iff`), such as `B_s` (`essImage_gradedBimod`,
  `smul_eq_op_smul_of_fixed`), and which is an equivalence over the integers
  (`isEquivalence_ofGradedBimoduleFunctor`); it matches finite generation with finite generation
  as a module (`finitelyGenerated_iff_finite`) and the two shifts (`ofGradedBimodule_shift`).
* The source's case in rank one, Soergel's realization of `A₁` on the real line (`a1_real`).
* A model with coordinates: for the polynomial functions on `k^τ`, graded with the linear forms
  in degree `2`, and a reflection, the parts of `R ⊗ R` decompose it (`reflection_isInternal`)
  and the two-term complex has these properties (`reflection_rouquierComplex`).
-/

namespace BottSamelsonBimodule

namespace RouquierSanity

universe u

open CategoryTheory TensorProduct MulOpposite

section Category

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- Two morphisms of graded bimodules with the same values are equal. -/
theorem hom_ext {M N : GradedBimodCat 𝒜} {f g : M ⟶ N} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (AddMonoidHom.ext h)

/-- A graded bimodule is a zero object exactly when it has one element. -/
theorem isZero_iff_subsingleton (M : GradedBimodCat 𝒜) :
    Limits.IsZero M ↔ Subsingleton M.carrier := by
  rw [Limits.IsZero.iff_id_eq_zero]
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx : x = 0 := congrArg (fun f : M ⟶ M => f.1 x) h
    have hy : y = 0 := congrArg (fun f : M ⟶ M => f.1 y) h
    rw [hx, hy]
  · intro h
    exact hom_ext fun x => Subsingleton.elim _ _

/-- An isomorphism of graded bimodules is an additive bijection that commutes with both actions
and matches the pieces of each degree. -/
theorem exists_addEquiv_of_iso {M N : GradedBimodCat 𝒜} (e : M ≅ N) :
    ∃ φ : M.carrier ≃+ N.carrier, (∀ y, φ y = e.hom.1 y) ∧ (∀ y, φ.symm y = e.inv.1 y) ∧
      (∀ (r : R) y, φ (r • y) = r • φ y) ∧ (∀ (r : R) y, φ (op r • y) = op r • φ y) ∧
      ∀ d y, y ∈ M.piece d ↔ φ y ∈ N.piece d := by
  refine ⟨{ e.hom.1 with
    invFun := e.inv.1
    left_inv := fun x => congrArg (fun f : M ⟶ M => f.1 x) e.hom_inv_id
    right_inv := fun x => congrArg (fun f : N ⟶ N => f.1 x) e.inv_hom_id }, fun y => rfl,
    fun y => rfl, e.hom.2.1, e.hom.2.2.1, fun d y => ⟨e.hom.2.2.2 d y, fun hy => ?_⟩⟩
  have h1 := e.inv.2.2.2 d _ hy
  have h2 : e.inv.1 (e.hom.1 y) = y := congrArg (fun f : M ⟶ M => f.1 y) e.hom_inv_id
  exact h2 ▸ h1

/-- The morphisms of graded bimodules are exactly the additive maps that commute with both
actions and preserve the degree. -/
theorem exists_hom_iff {M N : GradedBimodCat 𝒜} (φ : M.carrier →+ N.carrier) :
    (∃ f : M ⟶ N, ∀ x, f.1 x = φ x) ↔ (∀ (r : R) m, φ (r • m) = r • φ m) ∧
      (∀ (r : R) m, φ (op r • m) = op r • φ m) ∧ ∀ j, ∀ m ∈ M.piece j, φ m ∈ N.piece j := by
  constructor
  · rintro ⟨f, hf⟩
    have h : f.1 = φ := AddMonoidHom.ext hf
    exact h ▸ f.2
  · intro h
    exact ⟨⟨φ, h⟩, fun x => rfl⟩

/-- In a graded bimodule an element of two different degrees is zero. -/
theorem eq_zero_of_mem_of_mem (M : GradedBimodCat 𝒜) {i j : ℤ} (hij : i ≠ j) {x : M.carrier}
    (hi : x ∈ M.piece i) (hj : x ∈ M.piece j) : x = 0 :=
  AddSubgroup.disjoint_def.mp (M.isGrading.1.addSubgroup_iSupIndep.pairwiseDisjoint hij) hi hj

/-- A graded bimodule with more than one element is not the piece of every degree at once. -/
theorem not_forall_piece_eq_top (M : GradedBimodCat 𝒜) [Nontrivial M.carrier] :
    ¬ ∀ d, M.piece d = ⊤ := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
  exact hx (eq_zero_of_mem_of_mem M (by decide : (0 : ℤ) ≠ 1) (h 0 ▸ AddSubgroup.mem_top x)
    (h 1 ▸ AddSubgroup.mem_top x))

/-- Every element of a graded bimodule is a sum of homogeneous elements. -/
theorem iSup_piece (M : GradedBimodCat 𝒜) : ⨆ d, M.piece d = ⊤ := by
  classical
  refine (AddSubgroup.eq_top_iff' _).mpr fun x => ?_
  obtain ⟨y, rfl⟩ := M.isGrading.1.2 x
  rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
  exact sum_mem fun i _ => AddSubgroup.mem_iSup_of_mem i (y i).2

/-- Acting on the two sides by homogeneous elements adds the degrees. -/
theorem smul_op_smul_mem (M : GradedBimodCat 𝒜) {i j k : ℤ} {r r' : R} {m : M.carrier}
    (hr : r ∈ 𝒜 i) (hr' : r' ∈ 𝒜 k) (hm : m ∈ M.piece j) :
    r • op r' • m ∈ M.piece (i + (k + j)) :=
  M.isGrading.2.1 hr (M.isGrading.2.2 hr' hm)

/-- The shift: the piece of degree `d` of `R(n)` is the piece of degree `d + n` of `R`. -/
theorem mem_piece_ofRing_iff (n d : ℤ) (r : R) :
    r ∈ (GradedBimodCat.ofRing 𝒜 n).piece d ↔ r ∈ 𝒜 (d + n) :=
  Iff.rfl

/-- In `R(n)` the element `1` has degree `-n` and no other, unless `R` is zero. -/
theorem one_mem_piece_ofRing_iff [Nontrivial R] (n d : ℤ) :
    (1 : R) ∈ (GradedBimodCat.ofRing 𝒜 n).piece d ↔ d = -n := by
  rw [mem_piece_ofRing_iff]
  constructor
  · intro h
    by_contra hd
    have h0 : d + n ≠ 0 := fun h0 => hd (eq_neg_of_add_eq_zero_left h0)
    have h1 := DirectSum.decompose_of_mem_ne 𝒜 h h0
    rw [DirectSum.decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)] at h1
    exact one_ne_zero h1
  · rintro rfl
    rw [neg_add_cancel]
    exact SetLike.one_mem_graded 𝒜

/-- The morphisms from `R` to `R(n)` are the multiplications by the elements of degree `n` of
`R`: such a morphism is determined by its value at `1`, which lies in the piece of degree `0` of
`R(n)`. -/
theorem hom_ofRing (n : ℤ) (f : GradedBimodCat.ofRing 𝒜 0 ⟶ GradedBimodCat.ofRing 𝒜 n) :
    f.1 (1 : R) ∈ (GradedBimodCat.ofRing 𝒜 n).piece 0 ∧ ∀ x : R, f.1 x = x • f.1 (1 : R) := by
  refine ⟨f.2.2.2 0 (1 : R) (SetLike.one_mem_graded 𝒜), fun x => ?_⟩
  have h := f.2.1 x (1 : R)
  have e : x • (1 : R) = x := mul_one x
  rw [← h]
  exact congrArg f.1 e.symm

/-- Every element of degree `n` of `R` is the value at `1` of a morphism from `R` to `R(n)`. -/
theorem exists_hom_ofRing (n : ℤ) {a : R} (ha : a ∈ 𝒜 n) :
    ∃ f : GradedBimodCat.ofRing 𝒜 0 ⟶ GradedBimodCat.ofRing 𝒜 n, f.1 (1 : R) = a := by
  have key : (∀ (r m : R), r * m * a = r * (m * a)) ∧ (∀ (r m : R), m * r * a = m * a * r) ∧
      ∀ j : ℤ, ∀ m ∈ 𝒜 (j + 0), m * a ∈ 𝒜 (j + n) :=
    ⟨fun r m => mul_assoc r m a, fun r m => mul_right_comm m r a, fun j m hm => by
      rw [add_zero] at hm
      exact SetLike.mul_mem_graded hm ha⟩
  obtain ⟨f, hf⟩ := (exists_hom_iff (M := GradedBimodCat.ofRing 𝒜 0)
    (N := GradedBimodCat.ofRing 𝒜 n) (AddMonoidHom.mulRight a)).mpr key
  exact ⟨f, (hf (1 : R)).trans (one_mul a)⟩

/-- Conjugating by two isomorphisms and back gives the morphism again. -/
theorem inv_comp_hom_comp_inv_comp_hom {C : Type*} [Category C] {A B X Y : C} (e₀ : A ≅ B)
    (e₁ : X ≅ Y) (f : B ⟶ Y) : e₀.inv ≫ (e₀.hom ≫ f ≫ e₁.inv) ≫ e₁.hom = f := by
  simp

end Category

section Complex

variable {R : Type u} [CommRing R] (s : R →+* R) {σ : Type*} [SetLike σ R]
  [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜] (h : DirectSum.IsInternal (piece s 𝒜))

/-- The terms and the differential of `F_s` in the category of graded bimodules: the term of
degree `0` is isomorphic to `B_s` and the term of degree `1` to `R(1)`, in such a way that the
differential becomes the multiplication map. -/
theorem exists_iso :
    ∃ (e₀ : (rouquierComplex.ofGrading s 𝒜 h).X 0 ≅ gradedBimod.ofGrading s 𝒜 h)
      (e₁ : (rouquierComplex.ofGrading s 𝒜 h).X 1 ≅ GradedBimodCat.ofRing 𝒜 1),
      e₀.inv ≫ (rouquierComplex.ofGrading s 𝒜 h).d 0 1 ≫ e₁.hom = rouquierComplex.mulMap s 𝒜 h := by
  refine ⟨HomologicalComplex.doubleXIso₀ (rouquierComplex.mulMap s 𝒜 h)
      (ComplexShape.up_mk 0 1 (zero_add 1)),
    HomologicalComplex.doubleXIso₁ (rouquierComplex.mulMap s 𝒜 h)
      (ComplexShape.up_mk 0 1 (zero_add 1))
      (by decide), ?_⟩
  have hd : (rouquierComplex.ofGrading s 𝒜 h).d 0 1 = _ :=
    HomologicalComplex.double_d (rouquierComplex.mulMap s 𝒜 h)
    (ComplexShape.up_mk 0 1 (zero_add 1)) (by decide)
  exact (congrArg (fun d => _ ≫ d ≫ _) hd).trans (inv_comp_hom_comp_inv_comp_hom _ _ _)

/-- The terms and the differential of `F_s`, without the category: the term of degree `0` is
`B_s` with its two actions and its grading, the term of degree `1` is `R` with its two actions
and with the piece of degree `d + 1` of `R` in degree `d`, and the differential is the
multiplication `f ⊗ g ↦ fg`. -/
theorem exists_addEquiv :
    ∃ (φ₀ : ((rouquierComplex.ofGrading s 𝒜 h).X 0).carrier ≃+ BottSamelsonBimodule s)
      (φ₁ : ((rouquierComplex.ofGrading s 𝒜 h).X 1).carrier ≃+ R),
      (∀ (r : R) y, φ₀ (r • y) = r • φ₀ y) ∧ (∀ (r : R) y, φ₀ (op r • y) = op r • φ₀ y) ∧
      (∀ d y, y ∈ ((rouquierComplex.ofGrading s 𝒜 h).X 0).piece d ↔ φ₀ y ∈ piece s 𝒜 d) ∧
      (∀ (r : R) y, φ₁ (r • y) = r * φ₁ y) ∧ (∀ (r : R) y, φ₁ (op r • y) = φ₁ y * r) ∧
      (∀ d y, y ∈ ((rouquierComplex.ofGrading s 𝒜 h).X 1).piece d ↔ φ₁ y ∈ 𝒜 (d + 1)) ∧
      (∀ x, φ₁ (((rouquierComplex.ofGrading s 𝒜 h).d 0 1).1 (φ₀.symm x)) = mu s x) ∧
      ∀ f g : R, φ₁ (((rouquierComplex.ofGrading s 𝒜 h).d 0 1).1
        (φ₀.symm (f ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] g))) = f * g := by
  obtain ⟨e₀, e₁, he⟩ := exists_iso s 𝒜 h
  obtain ⟨φ₀, h0, h0', h0l, h0r, h0p⟩ := exists_addEquiv_of_iso e₀
  obtain ⟨φ₁, h1, h1', h1l, h1r, h1p⟩ := exists_addEquiv_of_iso e₁
  have hd : ∀ x, φ₁ (((rouquierComplex.ofGrading s 𝒜 h).d 0 1).1 (φ₀.symm x)) = mu s x := fun x =>
    ((h1 _).trans (congrArg (fun y => e₁.hom.1 (((rouquierComplex.ofGrading s 𝒜 h).d 0 1).1 y))
      (h0' x))).trans
        (congrArg (fun f : gradedBimod.ofGrading s 𝒜 h ⟶ GradedBimodCat.ofRing 𝒜 1 => f.1 x) he)
  exact ⟨φ₀, φ₁, h0l, h0r, h0p, h1l, h1r, h1p, hd,
    fun f g => (hd _).trans (FixedTensor.mulHom_tmul s f g)⟩

/-- The term of degree `1` of `F_s` is a free left module of rank one over `R`, generated by an
element of degree `-1`: it is `R(1)`, not `R`. -/
theorem exists_generator_X_one :
    ∃ u : ((rouquierComplex.ofGrading s 𝒜 h).X 1).carrier,
      u ∈ ((rouquierComplex.ofGrading s 𝒜 h).X 1).piece (-1) ∧
      ∀ y, ∃! r : R, y = r • u := by
  obtain ⟨φ₀, φ₁, -, -, -, h1l, -, h1p, -, -⟩ := exists_addEquiv s 𝒜 h
  have hu : ∀ r : R, φ₁ (r • φ₁.symm 1) = r := fun r => by
    rw [h1l, φ₁.apply_symm_apply, mul_one]
  refine ⟨φ₁.symm 1, (h1p (-1) _).mpr ?_, fun y => ⟨φ₁ y, φ₁.injective (hu _).symm,
    fun r hr => ?_⟩⟩
  · rw [φ₁.apply_symm_apply]
    exact SetLike.one_mem_graded 𝒜
  · rw [hr, hu]

/-- All terms of `F_s` other than those of the degrees `0` and `1` are zero. -/
theorem isZero_X (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    Limits.IsZero ((rouquierComplex.ofGrading s 𝒜 h).X n) :=
  HomologicalComplex.isZero_double_X _ _ n h0 h1

/-- All terms of `F_s` other than those of the degrees `0` and `1` have one element. -/
theorem subsingleton_X (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    Subsingleton ((rouquierComplex.ofGrading s 𝒜 h).X n).carrier :=
  (isZero_iff_subsingleton _).mp (isZero_X s 𝒜 h n h0 h1)

/-- All differentials of `F_s` other than the one from degree `0` to degree `1` are zero. -/
theorem d_eq_zero (i j : ℤ) (hij : ¬ (i = 0 ∧ j = 1)) :
    (rouquierComplex.ofGrading s 𝒜 h).d i j = 0 := by
  by_cases hi : i = 0
  · exact HomologicalComplex.double_d_eq_zero₁ _ _ i j fun hj => hij ⟨hi, hj⟩
  · exact HomologicalComplex.double_d_eq_zero₀ _ _ i j hi

/-- The differential of `F_s` is onto: the cohomology of `F_s` in degree `1` vanishes. -/
theorem d_surjective : Function.Surjective ((rouquierComplex.ofGrading s 𝒜 h).d 0 1).1 := by
  obtain ⟨φ₀, φ₁, -, -, -, -, -, -, -, hd⟩ := exists_addEquiv s 𝒜 h
  intro y
  exact ⟨φ₀.symm (φ₁ y ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] 1),
    φ₁.injective ((hd _ _).trans (mul_one _))⟩

/-- The differential of `F_s` is not zero, unless `R` is. -/
theorem d_ne_zero [Nontrivial R] : (rouquierComplex.ofGrading s 𝒜 h).d 0 1 ≠ 0 := by
  obtain ⟨φ₀, φ₁, -, -, -, -, -, -, -, hd⟩ := exists_addEquiv s 𝒜 h
  intro h0
  have h1 := hd 1 1
  rw [h0] at h1
  exact one_ne_zero ((mul_one (1 : R)).symm.trans (h1.symm.trans (map_zero φ₁)))

/-- The term of degree `1` of `F_s` is not zero, unless `R` is. -/
theorem not_isZero_X_one [Nontrivial R] :
    ¬ Limits.IsZero ((rouquierComplex.ofGrading s 𝒜 h).X 1) := by
  obtain ⟨φ₀, φ₁, -⟩ := exists_addEquiv s 𝒜 h
  intro hz
  have := (isZero_iff_subsingleton _).mp hz
  exact one_ne_zero (φ₁.symm.injective (Subsingleton.elim (φ₁.symm 1) (φ₁.symm 0)))

/-- When `s` moves an element, `F_s` is not contractible: the identity of `F_s` is not homotopic
to zero, since the differential kills `r ⊗ 1 - 1 ⊗ r`. -/
theorem not_contractible {r : R} (hr : s r ≠ r) :
    ¬ Nonempty (Homotopy (𝟙 (rouquierComplex.ofGrading s 𝒜 h)) 0) := by
  rintro ⟨H⟩
  obtain ⟨φ₀, φ₁, -, -, -, -, -, -, hd, -⟩ := exists_addEquiv s 𝒜 h
  have hc := H.comm 0
  rw [dNext_eq H.hom (ComplexShape.up_mk (0 : ℤ) 1 (zero_add 1)),
    prevD_eq H.hom (ComplexShape.up_mk (-1 : ℤ) 0 (neg_add_cancel 1)),
    d_eq_zero s 𝒜 h (-1) 0 (by decide), Limits.comp_zero, add_zero,
    HomologicalComplex.zero_f, add_zero, HomologicalComplex.id_f] at hc
  have hinj : ∀ z, ((rouquierComplex.ofGrading s 𝒜 h).d 0 1).1 z = 0 → z = 0 := fun z hz => by
    have h1 := congrArg (fun f : (rouquierComplex.ofGrading s 𝒜 h).X 0 ⟶
        (rouquierComplex.ofGrading s 𝒜 h).X 0 =>
      f.1 z) hc
    have h2 : z = (H.hom 1 0).1 (((rouquierComplex.ofGrading s 𝒜 h).d 0 1).1 z) := h1
    rw [h2, hz, map_zero]
  have h3 := hinj (φ₀.symm (r ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) - 1 ⊗ₜ r))
    (φ₁.injective ((hd _).trans ((mulHom_tmul_one_sub_one_tmul s r).trans (map_zero φ₁).symm)))
  have h4 : r ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) - 1 ⊗ₜ r = 0 :=
    φ₀.symm.injective (h3.trans (map_zero φ₀.symm).symm)
  exact hr ((FixedTensor.tmul_one_eq_one_tmul_iff s r).mp (sub_eq_zero.mp h4))

/-- For a reflection `s` with root `α` of degree `2`, the kernel of the differential of `F_s`,
its cohomology in degree `0`, is a free left module of rank one over `R`, generated by an element
of degree `1`. -/
theorem exists_kernel_generator [Invertible (2 : R)] {α : R} (hs : ∀ r, s (s r) = r)
    (hα : s α = -α) (hreg : ∀ r, α * r = 0 → r = 0) (hdiv : ∀ r, α ∣ r - s r) (hαg : α ∈ 𝒜 2) :
    ∃ z : ((rouquierComplex.ofGrading s 𝒜 h).X 0).carrier,
      z ∈ ((rouquierComplex.ofGrading s 𝒜 h).X 0).piece 1 ∧
      ∀ y, ((rouquierComplex.ofGrading s 𝒜 h).d 0 1).1 y = 0 ↔ ∃! b : R, y = b • z := by
  obtain ⟨φ₀, φ₁, h0l, -, h0p, -, -, -, hd, -⟩ := exists_addEquiv s 𝒜 h
  have hsymm : ∀ (b : R) x, φ₀.symm (b • x) = b • φ₀.symm x := fun b x =>
    φ₀.injective ((φ₀.apply_symm_apply _).trans
      ((congrArg (b • ·) (φ₀.apply_symm_apply x).symm).trans (h0l b _).symm))
  have hker : ∀ y, ((rouquierComplex.ofGrading s 𝒜 h).d 0 1).1 y = 0 ↔ mu s (φ₀ y) = 0 := by
    intro y
    have h2 := hd (φ₀ y)
    rw [φ₀.symm_apply_apply] at h2
    rw [← h2]
    exact ⟨fun hy => by rw [hy, map_zero], fun hy => φ₁.injective (hy.trans (map_zero φ₁).symm)⟩
  refine ⟨φ₀.symm (cRoot s α - α • cId s), (h0p 1 _).mpr ?_, fun y => ?_⟩
  · rw [φ₀.apply_symm_apply]
    exact cRoot_sub_smul_cId_mem_piece 𝒜 hαg
  · rw [hker]
    refine (mulHom_eq_zero_iff hs hα hreg hdiv (φ₀ y)).trans ?_
    have hiff : ∀ b : R, φ₀ y = b • (cRoot s α - α • cId s) ↔
        y = b • φ₀.symm (cRoot s α - α • cId s) := fun b =>
      ⟨fun hb => φ₀.injective (hb.trans ((φ₀.apply_symm_apply _).symm.trans
        (congrArg φ₀ (hsymm b _)))),
        fun hb => (congrArg φ₀ (hb.trans (hsymm b _).symm)).trans (φ₀.apply_symm_apply _)⟩
    exact ⟨fun ⟨b, hb, hu⟩ => ⟨b, (hiff b).mp hb, fun b' hb' => hu b' ((hiff b').mpr hb')⟩,
      fun ⟨b, hb, hu⟩ => ⟨b, (hiff b).mpr hb, fun b' hb' => hu b' ((hiff b').mp hb')⟩⟩

end Complex

section BottSamelson

variable {R : Type u} [CommRing R] (s : R →+* R) {σ : Type*} [SetLike σ R]
  [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜] (h : DirectSum.IsInternal (piece s 𝒜))

/-- The shift: in `(R ⊗ R)(1)` the element `c_id = 1 ⊗ 1` has degree `-1` and no other, unless
`R` is zero. -/
theorem cId_mem_piece_ofGrading_iff [Nontrivial R] (d : ℤ) :
    cId s ∈ (gradedBimod.ofGrading s 𝒜 h).piece d ↔ d = -1 :=
  Sanity.cId_mem_piece_iff s 𝒜

end BottSamelson

section Realization

open Module

attribute [local instance] invertibleTwo

/-- The ring `R` of the polynomial functions on `h`: the symmetric algebra of the dual of `h`. -/
abbrev Poly (k h : Type*) [CommRing k] [AddCommGroup h] [Module k h] : Type _ :=
  SymmetricAlgebra k (Dual k h)

/-- The grading of `R` with the linear forms in degree two. -/
abbrev polyGrading (k h : Type*) [CommRing k] [AddCommGroup h] [Module k h] :
    ℤ → Submodule k (Poly k h) :=
  SymmetricAlgebra.doubledIntGrading k (Dual k h)

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [Field k] [Invertible (2 : k)]
  [AddCommGroup h] [Module k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W) (s : B)

/-- The two actions of `R` on `B_s`: `a · (f ⊗ g) · b = af ⊗ gb`, the left action on the left
factor and the right action on the right factor. -/
theorem smul_op_smul_tmul (a b f g : Poly k h) (x : (gradedBimod P cs s).carrier)
    (hx : x = f ⊗ₜ[RingHom.eqLocus (simpleReflection P cs s) (RingHom.id (Poly k h))] g) :
    a • op b • x =
      (a * f) ⊗ₜ[RingHom.eqLocus (simpleReflection P cs s) (RingHom.id (Poly k h))] (g * b) := by
  subst hx
  change a • (((1 : Poly k h) ⊗ₜ[RingHom.eqLocus (simpleReflection P cs s)
      (RingHom.id (Poly k h))] b) *
    (f ⊗ₜ[RingHom.eqLocus (simpleReflection P cs s) (RingHom.id (Poly k h))] g)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', smul_eq_mul, one_mul,
    mul_comm b g]

/-- The tensor product is taken over the elements fixed by `s`, no more and no less: `c` passes
across the tensor sign, `c · c_id = c_id · c`, exactly when `s c = c`. -/
theorem smul_cId_eq_op_smul_cId_iff (c : Poly k h) (x : (gradedBimod P cs s).carrier)
    (hx : x = cId (simpleReflection P cs s)) :
    c • x = op c • x ↔ simpleReflection P cs s c = c := by
  subst hx
  exact Sanity.smul_cId_eq_op_smul_cId_iff _ c

/-- The reflection is the one of `s`: a linear form `γ` passes across the tensor sign of `B_s`
exactly when it vanishes on the coroot `α_s^∨`. -/
theorem ι_smul_cId_eq_op_smul_cId_iff (γ : Dual k h) (x : (gradedBimod P cs s).carrier)
    (hx : x = cId (simpleReflection P cs s)) :
    SymmetricAlgebra.ι k (Dual k h) γ • x = op (SymmetricAlgebra.ι k (Dual k h) γ) • x ↔
      γ (P.coroot s) = 0 := by
  rw [smul_cId_eq_op_smul_cId_iff P cs s _ x hx, simpleReflection_ι, sub_eq_self, smul_eq_zero]
  exact or_iff_left (simpleRoot_ne_zero P s)

/-- `B_s` is not a bimodule on which the two actions agree, as they do on `R(1)`: the root `α_s`
does not pass across the tensor sign. -/
theorem simpleRoot_smul_cId_ne (x : (gradedBimod P cs s).carrier)
    (hx : x = cId (simpleReflection P cs s)) : simpleRoot P s • x ≠ op (simpleRoot P s) • x :=
  fun h0 => simpleReflection_simpleRoot_ne P cs s
    ((smul_cId_eq_op_smul_cId_iff P cs s _ x hx).mp h0)

/-- `c_id = 1 ⊗ 1` has degree `-1` in `B_s`, and no other degree. -/
theorem cId_mem_piece_iff (d : ℤ) :
    cId (simpleReflection P cs s) ∈ (gradedBimod P cs s).piece d ↔ d = -1 :=
  Sanity.cId_mem_piece_iff _ _

/-- `c_s = ½(α_s ⊗ 1 + 1 ⊗ α_s)` has degree `1` in `B_s`, and no other degree. -/
theorem cSimple_mem_piece_iff (d : ℤ) : cSimple P cs s ∈ (gradedBimod P cs s).piece d ↔ d = 1 :=
  Sanity.cRoot_mem_piece_iff _ _ (simpleRoot_mem P s) (simpleRoot_ne_zero P s)

/-- A pure tensor `a ⊗ b` of homogeneous elements has degree `deg a + deg b - 1` in `B_s`, and
no other degree when `a * b ≠ 0`: the degrees of `R ⊗ R` are lowered by one. -/
theorem tmul_mem_piece_iff {i j d : ℤ} {a b : Poly k h} (ha : a ∈ polyGrading k h i)
    (hb : b ∈ polyGrading k h j)
    (hab : a * b ≠ 0) :
    a ⊗ₜ[RingHom.eqLocus (simpleReflection P cs s) (RingHom.id (Poly k h))] b ∈
      (gradedBimod P cs s).piece d ↔ d = i + j - 1 := by
  rw [← Sanity.smul_op_smul_cId]
  exact Sanity.smul_op_smul_cId_mem_piece_iff _ _ ha hb hab

/-- Relation (3.2): `r · c_s = c_s · r` in `B_s`. -/
theorem smul_cSimple (r : Poly k h) (x : (gradedBimod P cs s).carrier) (hx : x = cSimple P cs s) :
    r • x = op r • x := by
  subst hx
  exact Sanity.smul_cRoot_eq_op_smul_cRoot (simpleReflection_simpleReflection P cs s)
    (simpleReflection_simpleRoot P cs s) (simpleRoot_mul_eq_zero P s)
    (simpleRoot_dvd_sub P cs s) r

/-- Relation (3.3): `r · c_id = c_id · s(r) + ∂_s(r) · c_s` in `B_s`, where the Demazure quotient
`∂_s(r)` is the polynomial function `q` with `r - s(r) = α_s q`. -/
theorem smul_cId (r : Poly k h) (x y : (gradedBimod P cs s).carrier)
    (hx : x = cId (simpleReflection P cs s)) (hy : y = cSimple P cs s) :
    ∃ q : Poly k h, r - simpleReflection P cs s r = simpleRoot P s * q ∧
      r • x = op (simpleReflection P cs s r) • x + q • y := by
  subst hx hy
  obtain ⟨q, hq⟩ := simpleRoot_dvd_sub P cs s r
  exact ⟨q, hq, Sanity.smul_cId_eq (simpleReflection_simpleReflection P cs s)
    (simpleReflection_simpleRoot P cs s) (simpleRoot_mul_eq_zero P s) hq⟩

/-- `c_id`, `c_s` is a basis of `B_s` as a left module. -/
theorem existsUnique_left (x : (gradedBimod P cs s).carrier) :
    ∃! p : Poly k h × Poly k h, x = p.1 • cId (simpleReflection P cs s) + p.2 • cSimple P cs s :=
  Sanity.existsUnique_left (simpleReflection_simpleReflection P cs s)
    (simpleReflection_simpleRoot P cs s) (simpleRoot_mul_eq_zero P s)
    (simpleRoot_dvd_sub P cs s) x

/-- `c_id`, `c_s` is a basis of `B_s` as a right module. -/
theorem existsUnique_right (x : (gradedBimod P cs s).carrier) :
    ∃! p : Poly k h × Poly k h,
      x = op p.1 • cId (simpleReflection P cs s) + op p.2 • cSimple P cs s :=
  Sanity.existsUnique_right (simpleReflection_simpleReflection P cs s)
    (simpleReflection_simpleRoot P cs s) (simpleRoot_mul_eq_zero P s)
    (simpleRoot_dvd_sub P cs s) x

/-- The graded basis: the piece of degree `d` of `B_s` consists of the `a · c_id + b · c_s` with
`a` of degree `d + 1` and `b` of degree `d - 1`. -/
theorem mem_piece_iff (d : ℤ) (x : (gradedBimod P cs s).carrier) :
    x ∈ (gradedBimod P cs s).piece d ↔
      ∃ a ∈ polyGrading k h (d + 1), ∃ b ∈ polyGrading k h (d - 1),
        x = a • cId (simpleReflection P cs s) + b • cSimple P cs s :=
  Sanity.mem_piece_iff _ (simpleReflection_simpleReflection P cs s)
    (simpleReflection_simpleRoot P cs s) (simpleRoot_mul_eq_zero P s)
    (simpleRoot_dvd_sub P cs s) (simpleReflection_mem P cs s) (simpleRoot_mem P s)

/-- `B_s` vanishes in the degrees below `-1`. -/
theorem piece_eq_bot {d : ℤ} (hd : d < -1) : (gradedBimod P cs s).piece d = ⊥ :=
  Sanity.piece_eq_bot _ (simpleReflection_simpleReflection P cs s)
    (simpleReflection_simpleRoot P cs s) (simpleRoot_mul_eq_zero P s)
    (simpleRoot_dvd_sub P cs s) (simpleReflection_mem P cs s)
    fun _ hr => SymmetricAlgebra.eq_zero_of_mem_doubledIntGrading_of_neg (by omega) hr

/-- The terms and the differential of `F_s`: the term of degree `0` is `B_s` with its two actions
and its grading, the term of degree `1` is `R` with its two actions and with the piece of degree
`d + 1` of `R` in degree `d`, and the differential is the multiplication `f ⊗ g ↦ fg`. -/
theorem exists_addEquiv_rouquierComplex :
    ∃ (φ₀ : ((rouquierComplex P cs s).X 0).carrier ≃+ (gradedBimod P cs s).carrier)
      (φ₁ : ((rouquierComplex P cs s).X 1).carrier ≃+ Poly k h),
      (∀ (r : Poly k h) y, φ₀ (r • y) = r • φ₀ y) ∧
      (∀ (r : Poly k h) y, φ₀ (op r • y) = op r • φ₀ y) ∧
      (∀ d y, y ∈ ((rouquierComplex P cs s).X 0).piece d ↔
        φ₀ y ∈ (gradedBimod P cs s).piece d) ∧
      (∀ (r : Poly k h) y, φ₁ (r • y) = r * φ₁ y) ∧ (∀ (r : Poly k h) y, φ₁ (op r • y) = φ₁ y * r) ∧
      (∀ d y, y ∈ ((rouquierComplex P cs s).X 1).piece d ↔ φ₁ y ∈ polyGrading k h (d + 1)) ∧
      ∀ f g : Poly k h, φ₁ (((rouquierComplex P cs s).d 0 1).1 (φ₀.symm
        (f ⊗ₜ[RingHom.eqLocus (simpleReflection P cs s) (RingHom.id (Poly k h))] g))) = f * g := by
  have key := exists_addEquiv (simpleReflection P cs s) (polyGrading k h)
    (isInternal_piece_simpleReflection P cs s)
  obtain ⟨φ₀, φ₁, h1, h2, h3, h4, h5, h6, _, h8⟩ := key
  refine ⟨φ₀, φ₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h8

/-- The complex `F_s`: its terms outside the degrees `0` and `1` are zero, its differential is
onto, so that it has no cohomology in degree `1`, the kernel of the differential, its cohomology
in degree `0`, is a free left module of rank one generated by an element of degree `1`, and
`F_s` is not contractible. -/
theorem rouquierComplex_cohomology :
    (∀ n : ℤ, n ≠ 0 → n ≠ 1 → Subsingleton ((rouquierComplex P cs s).X n).carrier) ∧
    Function.Surjective ((rouquierComplex P cs s).d 0 1).1 ∧
    (∃ z : ((rouquierComplex P cs s).X 0).carrier, z ∈ ((rouquierComplex P cs s).X 0).piece 1 ∧
      ∀ y, ((rouquierComplex P cs s).d 0 1).1 y = 0 ↔ ∃! b : Poly k h, y = b • z) ∧
    ¬ Nonempty (Homotopy (𝟙 (rouquierComplex P cs s)) 0) :=
  ⟨subsingleton_X _ _ _, d_surjective _ _ _,
    exists_kernel_generator _ _ _ (simpleReflection_simpleReflection P cs s)
      (simpleReflection_simpleRoot P cs s) (simpleRoot_mul_eq_zero P s)
      (simpleRoot_dvd_sub P cs s) (simpleRoot_mem P s),
    not_contractible _ _ _ (simpleReflection_simpleRoot_ne P cs s)⟩

end Realization

section Example

open CoxeterMatrix.Realization.Sanity

/-- The source's case in rank one: the realization of `A₁` on the real line, with coroot `1` and
root `2`, is Soergel's; for it `c_id` and `c_s` have the degrees `-1` and `1` in `B_s` and form a
basis of it as a left module, `B_s` vanishes in degree `-2`, and `F_s` is not contractible. -/
theorem a1_real :
    (a1 ℝ).IsSoergelGeometric ∧
    (∀ d : ℤ, cId (simpleReflection (a1 ℝ) csA1 0) ∈ (gradedBimod (a1 ℝ) csA1 0).piece d ↔
      d = -1) ∧
    (∀ d : ℤ, cSimple (a1 ℝ) csA1 0 ∈ (gradedBimod (a1 ℝ) csA1 0).piece d ↔ d = 1) ∧
    (∀ x : (gradedBimod (a1 ℝ) csA1 0).carrier,
      ∃! p : SymmetricAlgebra ℝ (Module.Dual ℝ ℝ) × SymmetricAlgebra ℝ (Module.Dual ℝ ℝ),
        x = p.1 • cId (simpleReflection (a1 ℝ) csA1 0) + p.2 • cSimple (a1 ℝ) csA1 0) ∧
    (gradedBimod (a1 ℝ) csA1 0).piece (-2) = ⊥ ∧
    ¬ Nonempty (Homotopy (𝟙 (rouquierComplex (a1 ℝ) csA1 0)) 0) :=
  ⟨isSoergelGeometric_a1, cId_mem_piece_iff _ _ _, cSimple_mem_piece_iff _ _ _,
    existsUnique_left _ _ _, piece_eq_bot _ _ _ (by norm_num),
    (rouquierComplex_cohomology _ _ _).2.2.2⟩

end Example

section Polynomial

open MvPolynomial

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {τ k : Type*} [Fintype τ] [CommRing k] [IsDomain k] [Invertible (2 : MvPolynomial τ k)]
  {a c : τ → k}

/-- A model with coordinates: for the polynomial functions on `k^τ`, graded with the linear forms
in degree `2`, and the reflection with root `α = ∑ a_l x_l` and coroot `c`, the parts of `R ⊗ R`
of given total degree decompose it. -/
theorem reflection_isInternal (h : ∑ l, a l * c l = 2) :
    DirectSum.IsInternal (piece (PolynomialReflection.hom a c).toRingHom
      (weightedHomogeneousSubmodule k (fun _ : τ => (2 : ℤ)))) :=
  isInternal_piece_polynomialReflection h

/-- A model with coordinates: for the polynomial functions on `k^τ`, graded with the linear forms
in degree `2`, and a reflection `s`, the two-term complex has no cohomology in degree `1`, its
cohomology in degree `0` is a free left module of rank one generated in degree `1`, and it is not
contractible. -/
theorem reflection_rouquierComplex (h : ∑ l, a l * c l = 2) :
    Function.Surjective ((rouquierComplex.ofGrading (PolynomialReflection.hom a c).toRingHom
      (weightedHomogeneousSubmodule k (fun _ : τ => (2 : ℤ))) (reflection_isInternal h)).d 0 1).1 ∧
    (∃ z : ((rouquierComplex.ofGrading (PolynomialReflection.hom a c).toRingHom
        (weightedHomogeneousSubmodule k (fun _ : τ => (2 : ℤ))) (reflection_isInternal h)).X
          0).carrier,
      z ∈ ((rouquierComplex.ofGrading (PolynomialReflection.hom a c).toRingHom
        (weightedHomogeneousSubmodule k (fun _ : τ => (2 : ℤ))) (reflection_isInternal h)).X
          0).piece 1 ∧
      ∀ y, ((rouquierComplex.ofGrading (PolynomialReflection.hom a c).toRingHom
        (weightedHomogeneousSubmodule k (fun _ : τ => (2 : ℤ))) (reflection_isInternal h)).d
          0 1).1 y = 0 ↔ ∃! b : MvPolynomial τ k, y = b • z) ∧
    ¬ Nonempty (Homotopy (𝟙 (rouquierComplex.ofGrading (PolynomialReflection.hom a c).toRingHom
      (weightedHomogeneousSubmodule k (fun _ : τ => (2 : ℤ))) (reflection_isInternal h))) 0) := by
  have h2 : (2 : k) ≠ 0 := PolynomialReflection.two_ne_zero_of_invertible (σ := τ)
  refine ⟨d_surjective _ _ _, exists_kernel_generator _ _ _ (PolynomialReflection.hom_hom h)
    (PolynomialReflection.hom_root h) (PolynomialReflection.root_mul_eq_zero h h2)
    PolynomialReflection.root_dvd PolynomialReflection.root_mem,
    not_contractible _ _ _ (r := PolynomialReflection.root a) fun h0 => ?_⟩
  have h1 : PolynomialReflection.hom a c (PolynomialReflection.root a) =
      PolynomialReflection.root a := h0
  rw [PolynomialReflection.hom_root h] at h1
  have h3 : (2 : MvPolynomial τ k) * PolynomialReflection.root a = 0 := by
    linear_combination -h1
  have h4 : PolynomialReflection.root a = 0 := by
    have h5 := congrArg (fun p => ⅟(2 : MvPolynomial τ k) * p) h3
    simpa [← mul_assoc] using h5
  exact PolynomialReflection.root_ne_zero h h2 h4

end Polynomial

section Abelian

open Limits

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The graded bimodules form an abelian category, whose sum of morphisms is the pointwise
sum. -/
theorem exists_abelian :
    ∃ A : Abelian (GradedBimodCat 𝒜),
      A.toPreadditive = (inferInstance : Preadditive (GradedBimodCat 𝒜)) :=
  ⟨GradedBimodCat.abelian, rfl⟩

/-- The kernel of a morphism `f : M ⟶ N` of graded bimodules: the elements of `M` that `f` sends
to zero, with the degrees they have in `M`. -/
theorem exists_kernel {M N : GradedBimodCat 𝒜} (f : M ⟶ N) :
    ∃ (K : GradedBimodCat 𝒜) (ι : K ⟶ M) (w : ι ≫ f = 0),
      Nonempty (IsLimit (KernelFork.ofι ι w)) ∧ Function.Injective ι.1 ∧
      (∀ x, x ∈ ι.1.range ↔ f.1 x = 0) ∧ ∀ d x, x ∈ K.piece d ↔ ι.1 x ∈ M.piece d :=
  ⟨GradedBimodCat.kernel f, GradedBimodCat.kernelι f, GradedBimodCat.kernelι_comp f,
    ⟨GradedBimodCat.kernelIsLimit f⟩, GradedBimodCat.kernelι_injective f,
    GradedBimodCat.range_kernelι f, fun _ _ => Iff.rfl⟩

/-- The cokernel of a morphism `f : M ⟶ N` of graded bimodules: the quotient of `N` by the image
of `f`, whose piece of degree `d` is the image of the piece of degree `d` of `N`. -/
theorem exists_cokernel {M N : GradedBimodCat 𝒜} (f : M ⟶ N) :
    ∃ (Q : GradedBimodCat 𝒜) (π : N ⟶ Q) (w : f ≫ π = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ π w)) ∧ Function.Surjective π.1 ∧
      (∀ y, π.1 y = 0 ↔ y ∈ f.1.range) ∧ ∀ d, Q.piece d = (N.piece d).map π.1 :=
  ⟨GradedBimodCat.cokernel f, GradedBimodCat.cokernelπ f, GradedBimodCat.comp_cokernelπ f,
    ⟨GradedBimodCat.cokernelIsColimit f⟩, GradedBimodCat.cokernelπ_surjective f,
    GradedBimodCat.cokernelπ_eq_zero_iff f, fun _ => rfl⟩

/-- The monomorphisms of graded bimodules are the injective morphisms. -/
theorem mono_iff_injective {M N : GradedBimodCat 𝒜} (f : M ⟶ N) :
    Mono f ↔ Function.Injective f.1 :=
  ⟨fun _ => GradedBimodCat.injective_of_mono f, GradedBimodCat.mono_of_injective f⟩

/-- The epimorphisms of graded bimodules are the surjective morphisms. -/
theorem epi_iff_surjective {M N : GradedBimodCat 𝒜} (f : M ⟶ N) :
    Epi f ↔ Function.Surjective f.1 :=
  ⟨fun _ => GradedBimodCat.surjective_of_epi f, GradedBimodCat.epi_of_surjective f⟩

/-- The isomorphisms of graded bimodules are the bijective morphisms: the inverse of a bijective
morphism of degree zero has degree zero. -/
theorem isIso_iff_bijective {M N : GradedBimodCat 𝒜} (f : M ⟶ N) :
    IsIso f ↔ Function.Bijective f.1 := by
  constructor
  · intro hf
    exact ⟨(mono_iff_injective f).1 inferInstance, (epi_iff_surjective f).1 inferInstance⟩
  · intro hf
    have h1 := (mono_iff_injective f).2 hf.1
    have h2 := (epi_iff_surjective f).2 hf.2
    exact isIso_of_mono_of_epi f

/-- The direct sum of two graded bimodules: the pairs of an element of `M` and an element of
`N`; a pair has degree `d` when both its terms have. -/
theorem exists_biproduct (M N : GradedBimodCat 𝒜) :
    ∃ b : BinaryBicone M N, Nonempty b.IsBilimit ∧
      (∀ x y, ∃! z : b.pt.carrier, b.fst.1 z = x ∧ b.snd.1 z = y) ∧
      ∀ d z, z ∈ b.pt.piece d ↔ b.fst.1 z ∈ M.piece d ∧ b.snd.1 z ∈ N.piece d :=
  ⟨GradedBimodCat.prodBicone M N,
    ⟨isBinaryBilimitOfTotal _ (GradedBimodCat.prodBicone_total M N)⟩,
    fun x y => ⟨(x, y), ⟨rfl, rfl⟩, fun _ hz => Prod.ext hz.1 hz.2⟩, fun _ _ => Iff.rfl⟩

end Abelian

section Shift

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The shifted bimodule `M(n)` of a graded bimodule `M`: the same group with the same two
actions, and the piece of degree `d` of `M(n)` is the piece of degree `d + n` of `M`. -/
theorem exists_addEquiv_shift (M : GradedBimodCat 𝒜) (n : ℤ) :
    ∃ φ : (M.shift n).carrier ≃+ M.carrier, (∀ (r : R) y, φ (r • y) = r • φ y) ∧
      (∀ (r : R) y, φ (op r • y) = op r • φ y) ∧
      ∀ d y, y ∈ (M.shift n).piece d ↔ φ y ∈ M.piece (d + n) :=
  ⟨AddEquiv.refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- The bimodule `R(n)` is the shift by `n` of the bimodule `R`. -/
theorem shift_ofRing (n : ℤ) : (GradedBimodCat.ofRing 𝒜 0).shift n = GradedBimodCat.ofRing 𝒜 n :=
  GradedBimodCat.shift_ofRing n

/-- Shifting by `0` changes nothing, and shifting by `n` and then by `m` is shifting by
`n + m`. -/
theorem nonempty_shift_iso (M : GradedBimodCat 𝒜) (n m : ℤ) :
    Nonempty (M.shift 0 ≅ M) ∧ Nonempty ((M.shift n).shift m ≅ M.shift (n + m)) :=
  ⟨⟨M.shiftZeroIso⟩, ⟨M.shiftShiftIso n m⟩⟩

/-- The shift by `n` is an equivalence of the category of graded bimodules with itself. -/
theorem isEquivalence_shiftFunctor (n : ℤ) :
    (GradedBimodCat.shiftFunctor (𝒜 := 𝒜) n).IsEquivalence ∧
      ∀ M : GradedBimodCat 𝒜, (GradedBimodCat.shiftFunctor n).obj M = M.shift n :=
  ⟨{ }, fun _ => rfl⟩

/-- The morphisms from `M` to the shift `N(i)` are the additive maps from `M` to `N` that commute
with both actions and raise the degree by `i`. -/
theorem exists_hom_shift_iff {M N : GradedBimodCat 𝒜} (i : ℤ) (φ : M.carrier →+ N.carrier) :
    (∃ f : M ⟶ N.shift i, ∀ x, f.1 x = φ x) ↔ (∀ (r : R) m, φ (r • m) = r • φ m) ∧
      (∀ (r : R) m, φ (op r • m) = op r • φ m) ∧ ∀ j, ∀ m ∈ M.piece j, φ m ∈ N.piece (j + i) :=
  exists_hom_iff (N := N.shift i) φ

/-- The group `Hom•(M, N)` is the direct sum over `i` of the groups of the morphisms from `M` to
the shift `N(i)`. -/
theorem exists_gradedHom_addEquiv (M N : GradedBimodCat 𝒜) :
    ∃ e : GradedBimod.GradedHom R M.piece N.piece ≃+ DirectSum ℤ fun i => (M ⟶ N.shift i),
      ∀ x i, (e x i).1 = x.component i :=
  ⟨GradedBimodCat.gradedHomEquiv M N, GradedBimodCat.gradedHomEquiv_apply M N⟩

end Shift

section ShiftBottSamelson

variable {R : Type u} [CommRing R] (s : R →+* R) {σ : Type*} [SetLike σ R]
  [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜] (h : DirectSum.IsInternal (piece s 𝒜))

/-- The bimodule `(R ⊗ R)(1)` shifted back by one is `R ⊗ R` with the total degree: `a ⊗ b` has
the degree `deg a + deg b`. -/
theorem tmul_mem_piece_shift {i j : ℤ} {a b : R} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j)
    (x : ((gradedBimod.ofGrading s 𝒜 h).shift (-1)).carrier)
    (hx : x = a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] b) :
    x ∈ ((gradedBimod.ofGrading s 𝒜 h).shift (-1)).piece (i + j) := by
  subst hx
  exact AddSubgroup.subset_closure ⟨i, j, a, b, ha, hb, (neg_add_cancel_right (i + j) 1).symm,
    (Sanity.smul_op_smul_cId s a b).symm⟩

end ShiftBottSamelson

section FinitelyGenerated

open Limits

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- Finite generation, which the source asks of its graded bimodules: for some finite set `S`,
every element is a sum of elements `a · s · b` with `s` in `S`, and of their negatives. -/
theorem finitelyGenerated_iff (M : GradedBimodCat 𝒜) :
    M.FinitelyGenerated ↔ ∃ S : Finset M.carrier,
      AddSubgroup.closure {x : M.carrier | ∃ (a b : R), ∃ s ∈ S, x = a • op b • s} = ⊤ :=
  M.finitelyGenerated_iff_closure

/-- The bimodules `R(n)` are finitely generated. -/
theorem finitelyGenerated_ofRing (n : ℤ) : (GradedBimodCat.ofRing 𝒜 n).FinitelyGenerated :=
  GradedBimodCat.finitelyGenerated_ofRing n

/-- A quotient of a finitely generated graded bimodule is finitely generated. -/
theorem finitelyGenerated_of_surjective {M N : GradedBimodCat 𝒜} (f : M ⟶ N)
    (hf : Function.Surjective f.1) (hM : M.FinitelyGenerated) : N.FinitelyGenerated :=
  hM.of_surjective f hf

/-- A graded bimodule isomorphic to a finitely generated one is finitely generated. -/
theorem finitelyGenerated_of_iso {M N : GradedBimodCat 𝒜} (e : M ≅ N)
    (hM : M.FinitelyGenerated) : N.FinitelyGenerated :=
  hM.of_iso e

/-- A graded bimodule is finitely generated exactly when its shifts are. -/
theorem finitelyGenerated_shift_iff (M : GradedBimodCat 𝒜) (n : ℤ) :
    (M.shift n).FinitelyGenerated ↔ M.FinitelyGenerated :=
  M.finitelyGenerated_shift_iff n

/-- The direct sum of two graded bimodules is finitely generated exactly when both are. -/
theorem finitelyGenerated_biprod_iff (M N : GradedBimodCat 𝒜) :
    (M ⊞ N).FinitelyGenerated ↔ M.FinitelyGenerated ∧ N.FinitelyGenerated := by
  have e : M ⊞ N ≅ M.prod N :=
    (biprod.uniqueUpToIso M N
      (isBinaryBilimitOfTotal (GradedBimodCat.prodBicone M N)
        (GradedBimodCat.prodBicone_total M N))).symm
  exact ⟨fun h => (GradedBimodCat.finitelyGenerated_prod_iff M N).1 (h.of_iso e),
    fun h => ((GradedBimodCat.finitelyGenerated_prod_iff M N).2 h).of_iso e.symm⟩

/-- Finite generation is a restriction: some graded bimodule over `R` is not finitely generated,
unless `R` is zero. -/
theorem exists_not_finitelyGenerated [Nontrivial R] :
    ∃ M : GradedBimodCat 𝒜, ¬ M.FinitelyGenerated :=
  ⟨GradedBimodCat.sequences 𝒜, GradedBimodCat.not_finitelyGenerated_sequences 𝒜⟩

end FinitelyGenerated

section FinitelyGeneratedBottSamelson

variable {R : Type u} [CommRing R] (s : R →+* R) {σ : Type*} [SetLike σ R]
  [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜] (h : DirectSum.IsInternal (piece s 𝒜))

/-- An element of `R` fixed by `s` acts on `R ⊗ R` in the same way on the two sides. -/
theorem smul_eq_op_smul_of_fixed {c : R} (hc : s c = c) (x : BottSamelsonBimodule s) :
    c • x = op c • x :=
  calc c • x = c • (cId s * x) := congrArg (c • ·) (one_mul x).symm
    _ = c • cId s * x := (smul_mul_assoc c (cId s) x).symm
    _ = op c • cId s * x := congrArg (· * x) ((Sanity.smul_cId_eq_op_smul_cId_iff s c).2 hc)
    _ = op c • (cId s * x) := mul_assoc _ (cId s) x
    _ = op c • x := congrArg (op c • ·) (one_mul x)

/-- The graded bimodule `(R ⊗ R)(1)` is finitely generated, by `c_id = 1 ⊗ 1`. -/
theorem finitelyGenerated_ofGrading : (gradedBimod.ofGrading s 𝒜 h).FinitelyGenerated :=
  ⟨{cId s}, fun K h₀ h₁ h₂ => (AddSubgroup.eq_top_iff' K).2 fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem K
    | tmul a b =>
      rw [← Sanity.smul_op_smul_cId]
      exact h₁ a _ (h₂ b _ (h₀ _ (Finset.mem_singleton_self _)))
    | add x y hx hy => exact add_mem hx hy⟩

end FinitelyGeneratedBottSamelson

section FinitelyGeneratedRealization

open Module

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [Field k] [Invertible (2 : k)]
  [AddCommGroup h] [Module k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W) (s : B)

/-- The Bott–Samelson bimodule `B_s` of a simple reflection of a realization is finitely
generated: it is an object of the source's category. -/
theorem finitelyGenerated_gradedBimod : (gradedBimod P cs s).FinitelyGenerated :=
  finitelyGenerated_ofGrading _ _ _

/-- `B_s` is a graded module over `R ⊗ Rᵐᵒᵖ`, an object of `GradedBimodule`, up to
isomorphism: the scalars act on it in the same way on the two sides. -/
theorem essImage_gradedBimod :
    (GradedBimodCat.ofGradedBimoduleFunctor (polyGrading k h)).essImage (gradedBimod P cs s) :=
  (GradedBimodCat.essImage_ofGradedBimoduleFunctor_iff _).2 fun c x =>
    smul_eq_op_smul_of_fixed (simpleReflection P cs s) (AlgEquiv.commutes _ c) x

end FinitelyGeneratedRealization

section FinitelyGeneratedPolynomial

variable {k h : Type u} [Field k] [AddCommGroup h] [Module k h] [Module.Finite k h]

/-- The source's case, the polynomial functions on a vector space of finite dimension over a
field: the kernel of a morphism from a finitely generated graded bimodule on which the scalars
act in the same way on the two sides is finitely generated. -/
theorem finitelyGenerated_kernel_poly {X Y : GradedBimodCat (polyGrading k h)} (f : X ⟶ Y)
    (hc : ∀ (c : k) (x : X.carrier),
      algebraMap k (Poly k h) c • x = op (algebraMap k (Poly k h) c) • x)
    (hX : X.FinitelyGenerated) : (Limits.kernel f).FinitelyGenerated := by
  have h1 : Algebra.FiniteType k (Poly k h) := GradedBimodCat.finiteType_symmetricAlgebra k _
  have h2 : IsNoetherianRing (Poly k h ⊗[k] (Poly k h)ᵐᵒᵖ) :=
    GradedBimodCat.isNoetherianRing_tensor_op
  have h : (GradedBimodCat.kernel f).FinitelyGenerated :=
    GradedBimodCat.finitelyGenerated_sub_of_isNoetherianRing X hc hX f.1.ker _ _ _
  exact h.of_iso (Limits.IsLimit.conePointUniqueUpToIso (GradedBimodCat.kernelIsLimit f)
    (Limits.limit.isLimit (Limits.parallelPair f 0)))

end FinitelyGeneratedPolynomial

section Link

variable {k : Type*} {R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜]

/-- A graded module over `R ⊗ Rᵐᵒᵖ`, an object of `GradedBimodule 𝒜`, is a graded bimodule with
the same elements and the same pieces, on which `r` acts on the left as `r ⊗ 1` and on the right
as `1 ⊗ r`. -/
theorem exists_addEquiv_ofGradedBimodule (M : GradedBimodule.{u, u} 𝒜) :
    ∃ e : M.bimod ≃+ ((GradedBimodCat.ofGradedBimoduleFunctor 𝒜).obj M).carrier,
      (∀ (r : R) x, r • e x = e ((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • x)) ∧
      (∀ (r : R) x, op r • e x = e (((1 : R) ⊗ₜ[k] op r) • x)) ∧
      (∀ d x, e x ∈ ((GradedBimodCat.ofGradedBimoduleFunctor 𝒜).obj M).piece d ↔
        x ∈ M.grading d) ∧
      ∀ (N : GradedBimodule.{u, u} 𝒜) (f : M ⟶ N) (x : M.bimod),
        ((GradedBimodCat.ofGradedBimoduleFunctor 𝒜).map f).1 (e x) =
          GradedBimodCat.ofGradedBimoduleEquiv N (f.hom.hom x) :=
  ⟨GradedBimodCat.ofGradedBimoduleEquiv M, GradedBimodCat.smul_ofGradedBimoduleEquiv M,
    GradedBimodCat.op_smul_ofGradedBimoduleEquiv M,
    GradedBimodCat.ofGradedBimoduleEquiv_mem_piece_iff M, fun _ _ _ => rfl⟩

/-- The functor from the graded modules over `R ⊗ Rᵐᵒᵖ` to the graded bimodules is full and
faithful: the morphisms of graded bimodules between two of them are the linear maps of degree
zero. -/
theorem full_faithful_ofGradedBimoduleFunctor :
    (GradedBimodCat.ofGradedBimoduleFunctor 𝒜).Full ∧
      (GradedBimodCat.ofGradedBimoduleFunctor 𝒜).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- A graded bimodule is, up to isomorphism, a graded module over `R ⊗ Rᵐᵒᵖ` exactly when the
elements of the ground ring `k` act on it in the same way on the two sides. -/
theorem essImage_ofGradedBimoduleFunctor_iff (X : GradedBimodCat 𝒜) :
    (GradedBimodCat.ofGradedBimoduleFunctor 𝒜).essImage X ↔
      ∀ (c : k) (x : X.carrier), algebraMap k R c • x = op (algebraMap k R c) • x :=
  GradedBimodCat.essImage_ofGradedBimoduleFunctor_iff X

/-- A graded module over `R ⊗ Rᵐᵒᵖ` is finitely generated as a graded bimodule exactly when it
is a finitely generated module over `R ⊗ Rᵐᵒᵖ`. -/
theorem finitelyGenerated_iff_finite (M : GradedBimodule.{u, u} 𝒜) :
    ((GradedBimodCat.ofGradedBimoduleFunctor 𝒜).obj M).FinitelyGenerated ↔
      Module.Finite (R ⊗[k] Rᵐᵒᵖ) M.bimod :=
  GradedBimodCat.finitelyGenerated_ofGradedBimodule_iff M

/-- When `R ⊗ Rᵐᵒᵖ` is a Noetherian ring, the finitely generated graded bimodules on which the
elements of `k` act in the same way on the two sides are closed under kernels: with the
quotients, they form an abelian category. -/
theorem finitelyGenerated_kernel [IsNoetherianRing (R ⊗[k] Rᵐᵒᵖ)] {X Y : GradedBimodCat 𝒜}
    (f : X ⟶ Y)
    (hc : ∀ (c : k) (x : X.carrier), algebraMap k R c • x = op (algebraMap k R c) • x)
    (hX : X.FinitelyGenerated) : (Limits.kernel f).FinitelyGenerated := by
  have h : (GradedBimodCat.kernel f).FinitelyGenerated :=
    GradedBimodCat.finitelyGenerated_sub_of_isNoetherianRing X hc hX f.1.ker _ _ _
  exact h.of_iso (Limits.IsLimit.conePointUniqueUpToIso (GradedBimodCat.kernelIsLimit f)
    (Limits.limit.isLimit (Limits.parallelPair f 0)))

/-- The shift of the graded modules over `R ⊗ Rᵐᵒᵖ` is the shift of the graded bimodules. -/
theorem ofGradedBimodule_shift (M : GradedBimodule.{u, u} 𝒜) (n : ℤ) :
    (GradedBimodCat.ofGradedBimoduleFunctor 𝒜).obj ((GradedBimodule.shift n).obj M) =
      ((GradedBimodCat.ofGradedBimoduleFunctor 𝒜).obj M).shift n :=
  rfl

/-- Over the integers the two categories are equivalent: every graded bimodule is a graded
module over `R ⊗ Rᵐᵒᵖ`. -/
theorem isEquivalence_ofGradedBimoduleFunctor {S : Type u} [CommRing S] (ℬ : ℤ → Submodule ℤ S)
    [GradedAlgebra ℬ] : (GradedBimodCat.ofGradedBimoduleFunctor ℬ).IsEquivalence :=
  { }

end Link

end RouquierSanity

end BottSamelsonBimodule
