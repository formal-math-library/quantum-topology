import Canon.Skein.Cluster.FockGoncharov.Torus
import Canon.AlgebraicGeometry.Group.MultiplicativeGroup
import Canon.Lemmas.AlgebraicGeometry.GroupAlgebraPoints
import Canon.Lemmas.AlgebraicGeometry.TorusRationalMap

/-!
# Tests for the torus of a lattice, its characters and its positive rational functions

* The scheme `torusScheme R Λ` is the underlying scheme of the group scheme over `Spec R` that
  Mathlib makes from the Hopf algebra `R[Λ]`, and `torusScheme R ℤ` is that of the
  multiplicative group; their points with values in an `R`-algebra `T` are the groups
  `Hom(Λ, Tˣ)` and `Tˣ`.  The multiplicative group has no point with coordinate zero and only
  one point with values in the field with two elements.
* The character of `v` sends a point `x` to `x v`; characters multiply as the lattice adds, and
  distinct elements have distinct characters.  The cocharacter of `a` sends a unit `f` to the
  homomorphism `v ↦ f ^ a v`, and the composite of the cocharacter of `a` and the character of
  `v` is the map `t ↦ t ^ a v`.
* The positive rational functions contain the characters, are closed under sums, products and
  inverses, and are the smallest such set; zero, the opposite of a positive function and the
  difference of two characters are not positive, while `x² - x + 1` is positive on the
  multiplicative group.
* Homomorphisms of tori are positive rational maps, as are `x ↦ x + 1` on the multiplicative
  group and the shear `(a, b) ↦ (a + b, b)`; the maps `x ↦ -x`, `x ↦ x - 1` and
  `(x, y) ↦ (x - y, y)` are not.  A positive rational map pulls positive functions back to
  positive functions, and positive rational maps compose.
-/

namespace LatticeTorusSanity

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra Opposite

open scoped MonObj

universe u

/-! ### The tori as group schemes -/

section Tori

variable (R : Type u) [CommRing R] (Λ : Type u) [AddCommGroup Λ]

/-- The scheme `torusScheme R Λ` is the underlying scheme of the group scheme over `Spec R`
that Mathlib's `hopfSpec` makes from the Hopf algebra `R[Λ]`, in which the elements of `Λ` are
group-like; the structure morphism is the one of the `R`-algebra `R[Λ]`. -/
theorem latticeTorus_eq_hopfSpec_left :
    ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R (AddMonoidAlgebra R Λ)))).X.left =
        torusScheme R Λ ∧
      ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R (AddMonoidAlgebra R Λ)))).X.hom =
        Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R Λ))) :=
  ⟨rfl, rfl⟩

/-- The scheme of the torus of the lattice `ℤ`, which underlies the multiplicative group over
`R`, is the spectrum of the ring of Laurent polynomials in one variable over `R`. -/
theorem multiplicativeGroup_eq_spec_laurentPolynomial :
    torusScheme R ℤ = Spec (CommRingCat.of (LaurentPolynomial R)) :=
  rfl

/-- Over the integers the two schemes are the underlying schemes of the group schemes
`torusOfLattice Λ` and `multiplicativeGroupScheme`. -/
theorem torusOfLattice_left_eq_latticeTorus (Λ : Type) [AddCommGroup Λ] :
    (torusOfLattice Λ).X.left = torusScheme ℤ Λ ∧
      multiplicativeGroupScheme.X.left = torusScheme ℤ ℤ :=
  ⟨rfl, rfl⟩

end Tori

/-! ### Points -/

section Points

variable (R : Type u) [CommRing R] (Λ : Type u) [AddCommGroup Λ] (T : Type u) [CommRing T]
  [Algebra R T]

/-- The points of the torus of `Λ` with values in an `R`-algebra `T` form, under the group law
of the torus, the group of homomorphisms from `Λ` to the units of `T` with the pointwise
product: a point goes to the homomorphism sending `v` to the value at the point of the basis
element of `v`. -/
theorem exists_latticeTorus_pointsMulEquiv :
    ∃ e : ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
        (torusScheme R Λ).asOver (Spec (CommRingCat.of R))) ≃* (Multiplicative Λ →* Tˣ),
      ∀ x v, (e x (Multiplicative.ofAdd v) : T) = (Spec.preimage x.left).hom (single v 1) :=
  ⟨groupAlgebraPointsMulEquiv R Λ T, groupAlgebraPointsMulEquiv_apply⟩

end Points

section PointsOfGm

variable (R : Type) [CommRing R] (T : Type) [CommRing T] [Algebra R T]

/-- The points of the multiplicative group with values in an `R`-algebra `T` form the group of
units of `T`: a point goes to the value of the coordinate. -/
theorem exists_multiplicativeGroup_pointsMulEquiv :
    ∃ e : ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
        (torusScheme R ℤ).asOver (Spec (CommRingCat.of R))) ≃* Tˣ,
      ∀ x, (e x : T) = (Spec.preimage x.left).hom (single 1 1) :=
  ⟨(groupAlgebraPointsMulEquiv R ℤ T).trans (zpowersMulHom Tˣ).symm, fun x =>
    groupAlgebraPointsMulEquiv_apply x 1⟩

end PointsOfGm

section Units

variable {R : Type u} [CommRing R] {Λ : Type u} [AddCommGroup Λ]

/-- The value at a point of the torus of a basis element of `R[Λ]` is a unit. -/
theorem isUnit_preimage_single {T : CommRingCat.{u}} (x : Spec T ⟶ torusScheme R Λ) (v : Λ) :
    IsUnit ((Spec.preimage x).hom (single v 1)) := by
  refine IsUnit.of_mul_eq_one ((Spec.preimage x).hom (single (-v) 1)) ?_
  rw [← map_mul, single_mul_single, add_neg_cancel, one_mul, ← AddMonoidAlgebra.one_def, map_one]

/-- A point of the multiplicative group has a unit `f` for coordinate, and the function `xⁿ`
takes the value `fⁿ` at the point, for every integer `n`. -/
theorem exists_unit_preimage_single {T : CommRingCat.{u}} (x : Spec T ⟶ torusScheme R ℤ) :
    ∃ f : Tˣ, (f : T) = (Spec.preimage x).hom (single 1 1) ∧
      ∀ n : ℤ, (Spec.preimage x).hom (single n 1) = ((f ^ n : Tˣ) : T) := by
  let g : Multiplicative ℤ →* T :=
    ((Spec.preimage x).hom : AddMonoidAlgebra R ℤ →* T).comp (AddMonoidAlgebra.of R ℤ)
  refine ⟨g.toHomUnits (Multiplicative.ofAdd 1), rfl, fun n => ?_⟩
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

/-- The multiplicative group has no point with coordinate zero in a non-zero ring: it is not
the affine line. -/
theorem not_exists_preimage_single_eq_zero {T : CommRingCat.{u}} [Nontrivial T] :
    ¬ ∃ x : Spec T ⟶ torusScheme R ℤ, (Spec.preimage x).hom (single 1 1) = 0 := by
  rintro ⟨x, hx⟩
  obtain ⟨f, hf, -⟩ := exists_unit_preimage_single x
  exact f.ne_zero (hf.trans hx)

end Units

section SchemePoints

/-- The torus of an abelian group `Λ` over the integers has only one point with values in the
field with two elements: a homomorphism from `Λ` to the units of this field, and its only unit
is `1`. -/
theorem subsingleton_hom_spec_zmod_two_latticeTorus (Λ : Type) [AddCommGroup Λ] :
    Subsingleton (Spec (CommRingCat.of (ZMod 2)) ⟶ torusScheme ℤ Λ) := by
  have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  refine ⟨fun x y => ?_⟩
  rw [← Spec.map_preimage x, ← Spec.map_preimage y]
  refine congrArg Spec.map (CommRingCat.hom_ext
    (AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun n => ?_))
  · exact RingHom.congr_fun (Subsingleton.elim ((Spec.preimage x).hom.comp singleZeroRingHom)
      ((Spec.preimage y).hom.comp singleZeroRingHom)) r
  · rw [h2 _ (isUnit_preimage_single (R := ℤ) x n).ne_zero,
      h2 _ (isUnit_preimage_single (R := ℤ) y n).ne_zero]

/-- The multiplicative group over the integers has only one point with values in the field
with two elements, whose only unit is `1`; the affine line has two such points. -/
theorem subsingleton_hom_spec_zmod_two_multiplicativeGroup :
    Subsingleton (Spec (CommRingCat.of (ZMod 2)) ⟶ torusScheme ℤ ℤ) :=
  subsingleton_hom_spec_zmod_two_latticeTorus ℤ

end SchemePoints

/-! ### Characters and cocharacters -/

section Characters

variable {R : Type u} [CommRing R] {Λ : Type u} [AddCommGroup Λ]

/-- The character of `v` is the underlying morphism of schemes of a homomorphism of group
schemes over `Spec R`: the one that `hopfSpec` makes from the homomorphism of Hopf algebras
`R[ℤ] → R[Λ]` given by `n ↦ n • v`. -/
theorem character_eq_hopfSpec_map (v : Λ) :
    ((hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom
      (AddMonoidAlgebra.mapDomainBialgHom R (zmultiplesHom Λ v))).op).hom.hom.left =
        latticeTorus.character R v :=
  rfl

/-- The cocharacter of `a` is the underlying morphism of schemes of a homomorphism of group
schemes over `Spec R`: the one that `hopfSpec` makes from the homomorphism of Hopf algebras
`R[Λ] → R[ℤ]` given by `a`. -/
theorem cocharacter_eq_hopfSpec_map (a : Module.Dual ℤ Λ) :
    ((hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom
      (AddMonoidAlgebra.mapDomainBialgHom R a.toAddMonoidHom)).op).hom.hom.left =
        latticeTorus.cocharacter R a :=
  rfl

/-- Over the integers the characters and the cocharacters are the underlying morphisms of
schemes of the homomorphisms `latticeTorusDatum.character` and
`latticeTorusDatum.cocharacter`. -/
theorem torusOfLattice_character_left {Λ : Type} [AddCommGroup Λ] (v : Λ)
    (a : Module.Dual ℤ Λ) :
    (latticeTorusDatum.character v).hom.hom.left = latticeTorus.character ℤ v ∧
      (latticeTorusDatum.cocharacter a.toAddMonoidHom).hom.hom.left =
        latticeTorus.cocharacter ℤ a :=
  ⟨rfl, rfl⟩

/-- The character of `v` pulls the coordinate of the multiplicative group back to the basis
element of `v`. -/
theorem preimage_character (v : Λ) :
    (Spec.preimage (latticeTorus.character R v)).hom (single 1 1) = single v 1 := by
  refine (congrArg (fun φ : CommRingCat.of (AddMonoidAlgebra R ℤ) ⟶
    CommRingCat.of (AddMonoidAlgebra R Λ) => φ.hom (single 1 1)) (Spec.preimage_map _)).trans ?_
  refine (mapDomain_single (f := zmultiplesHom Λ v)).trans ?_
  rw [zmultiplesHom_apply, one_smul]

/-- On points the character of `v` is evaluation at `v`: it sends a point `x` of the torus to
the point of the multiplicative group whose coordinate is the value at `x` of the basis element
of `v`. -/
theorem preimage_comp_character {T : CommRingCat.{u}} (x : Spec T ⟶ torusScheme R Λ) (v : Λ) :
    (Spec.preimage (x ≫ latticeTorus.character R v)).hom (single 1 1) =
      (Spec.preimage x).hom (single v 1) := by
  rw [Spec.preimage_comp, CommRingCat.hom_comp, RingHom.comp_apply, preimage_character]

/-- The character of `0` is the function `1`. -/
theorem preimage_character_zero :
    (Spec.preimage (latticeTorus.character R (0 : Λ))).hom (single 1 1) = 1 := by
  rw [preimage_character, AddMonoidAlgebra.one_def]

/-- The character of a sum is the product of the characters. -/
theorem preimage_character_add (v w : Λ) :
    (Spec.preimage (latticeTorus.character R (v + w))).hom (single 1 1) =
      (Spec.preimage (latticeTorus.character R v)).hom (single 1 1) *
        (Spec.preimage (latticeTorus.character R w)).hom (single 1 1) := by
  rw [preimage_character, preimage_character, preimage_character, single_mul_single, one_mul]

/-- Distinct elements of the lattice have distinct characters. -/
theorem character_injective [Nontrivial R] :
    Function.Injective (latticeTorus.character R (Λ := Λ)) := fun v w h => by
  have h1 := preimage_character (R := R) v
  rw [h, preimage_character] at h1
  exact (Finsupp.single_left_injective (one_ne_zero (α := R)))
    (congrArg AddMonoidAlgebra.coeff h1.symm)

/-- The map `torusScheme.powMap R n` pulls the coordinate `x` back to `xⁿ`: it is the
map `t ↦ tⁿ`. -/
theorem preimage_powMap (n : ℤ) :
    (Spec.preimage (torusScheme.powMap R n)).hom (single 1 1) = single n 1 := by
  refine (congrArg (fun φ : CommRingCat.of (AddMonoidAlgebra R ℤ) ⟶
    CommRingCat.of (AddMonoidAlgebra R ℤ) => φ.hom (single 1 1)) (Spec.preimage_map _)).trans ?_
  refine (mapDomain_single (f := AddMonoidHom.mulLeft n)).trans ?_
  rw [AddMonoidHom.coe_mulLeft, mul_one]

/-- The cocharacter of `a` pulls the basis element of `v` back to `x ^ a v`, for the coordinate
`x` of the multiplicative group. -/
theorem preimage_cocharacter (a : Module.Dual ℤ Λ) (v : Λ) :
    (Spec.preimage (latticeTorus.cocharacter R a)).hom (single v 1) = single (a v) 1 := by
  refine (congrArg (fun φ : CommRingCat.of (AddMonoidAlgebra R Λ) ⟶
    CommRingCat.of (AddMonoidAlgebra R ℤ) => φ.hom (single v 1)) (Spec.preimage_map _)).trans ?_
  exact mapDomain_single (f := a.toAddMonoidHom)

/-- On points the cocharacter of `a` sends the point of the multiplicative group with
coordinate the unit `f` to the point `v ↦ f ^ a v` of the torus. -/
theorem preimage_comp_cocharacter {T : CommRingCat.{u}} (x : Spec T ⟶ torusScheme R ℤ)
    (a : Module.Dual ℤ Λ) :
    ∃ f : Tˣ, (f : T) = (Spec.preimage x).hom (single 1 1) ∧
      ∀ v : Λ, (Spec.preimage (x ≫ latticeTorus.cocharacter R a)).hom (single v 1) =
        ((f ^ a v : Tˣ) : T) := by
  obtain ⟨f, hf, h⟩ := exists_unit_preimage_single x
  refine ⟨f, hf, fun v => ?_⟩
  rw [Spec.preimage_comp, CommRingCat.hom_comp, RingHom.comp_apply, preimage_cocharacter, h]

/-- The cocharacter of a sum of two elements of the dual lattice is the product of the
cocharacters. -/
theorem preimage_cocharacter_add (a b : Module.Dual ℤ Λ) (v : Λ) :
    (Spec.preimage (latticeTorus.cocharacter R (a + b))).hom (single v 1) =
      (Spec.preimage (latticeTorus.cocharacter R a)).hom (single v 1) *
        (Spec.preimage (latticeTorus.cocharacter R b)).hom (single v 1) := by
  rw [preimage_cocharacter, preimage_cocharacter, preimage_cocharacter, single_mul_single,
    one_mul, LinearMap.add_apply]

/-- The composite of the cocharacter of `a` and the character of `v` is the map `t ↦ t ^ a v`
of the multiplicative group, the power by the pairing of `v` and `a`. -/
theorem cocharacter_comp_character (a : Module.Dual ℤ Λ) (v : Λ) :
    latticeTorus.cocharacter R a ≫ latticeTorus.character R v =
      torusScheme.powMap R (latticeTorus.pairing v a) := by
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
  refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun n => ?_
  · change mapDomain a.toAddMonoidHom (mapDomain (zmultiplesHom Λ v) (single 0 r)) =
      mapDomain (AddMonoidHom.mulLeft (a v)) (single 0 r)
    rw [mapDomain_single, mapDomain_single, mapDomain_single, map_zero, map_zero, map_zero]
  · change mapDomain a.toAddMonoidHom (mapDomain (zmultiplesHom Λ v) (single n 1)) =
      mapDomain (AddMonoidHom.mulLeft (a v)) (single n 1)
    rw [mapDomain_single, mapDomain_single, mapDomain_single, zmultiplesHom_apply,
      AddMonoidHom.coe_mulLeft]
    change single (a (n • v)) 1 = _
    rw [map_zsmul, smul_eq_mul, mul_comm]

end Characters

/-! ### Positive rational functions -/

section Positive

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]

/-- The field of rational functions of the torus of a free abelian group `Λ` over `ℚ` is the
field of fractions of the group algebra `ℚ[Λ]`. -/
theorem isFractionRing_functionField_latticeTorus :
    IsFractionRing (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField :=
  functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℚ Λ))

attribute [local instance] isFractionRing_functionField_latticeTorus

/-- A regular function on the torus is determined by its rational function. -/
theorem algebraMap_functionField_injective :
    Function.Injective (algebraMap (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField) :=
  IsFractionRing.injective _ _

omit [Module.Free ℤ Λ] in
theorem coeff_mul_nonneg {a b : AddMonoidAlgebra ℚ Λ} (ha : ∀ v, 0 ≤ a.coeff v)
    (hb : ∀ v, 0 ≤ b.coeff v) (v : Λ) : 0 ≤ (a * b).coeff v := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  dsimp only
  split_ifs
  · exact mul_nonneg (ha x) (hb y)
  · exact le_rfl

omit [Module.Free ℤ Λ] in
theorem coeff_add_nonneg {a b : AddMonoidAlgebra ℚ Λ} (ha : ∀ v, 0 ≤ a.coeff v)
    (hb : ∀ v, 0 ≤ b.coeff v) (v : Λ) : 0 ≤ (a + b).coeff v := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact add_nonneg (ha v) (hb v)

omit [AddCommGroup Λ] [Module.Free ℤ Λ] in
theorem coeff_single_nonneg (w : Λ) {c : ℚ} (hc : 0 ≤ c) (v : Λ) :
    0 ≤ (single w c).coeff v := by
  classical
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact hc
  · exact le_rfl

omit [Module.Free ℤ Λ] in
theorem coeff_one_nonneg (v : Λ) : 0 ≤ (1 : AddMonoidAlgebra ℚ Λ).coeff v := by
  rw [AddMonoidAlgebra.one_def]
  exact coeff_single_nonneg 0 zero_le_one v

omit [Module.Free ℤ Λ] in
theorem exists_coeff_pos {a : AddMonoidAlgebra ℚ Λ} (ha : a ≠ 0) (ha' : ∀ v, 0 ≤ a.coeff v) :
    ∃ v, 0 < a.coeff v := by
  by_contra! h
  exact ha (AddMonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext fun v => le_antisymm (h v) (ha' v)))

omit [Module.Free ℤ Λ] in
theorem add_ne_zero_of_nonneg {a b : AddMonoidAlgebra ℚ Λ} (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) (hb' : ∀ v, 0 ≤ b.coeff v) : a + b ≠ 0 := fun h => by
  obtain ⟨v, hv⟩ := exists_coeff_pos ha ha'
  have h1 : (a + b).coeff v = 0 := by rw [h]; rfl
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h1
  linarith [hb' v]

omit [Module.Free ℤ Λ] in
/-- The value at the unit point of the torus of a non-zero Laurent polynomial with non-negative
coefficients, the sum of its coefficients, is positive. -/
theorem lift_one_pos {a : AddMonoidAlgebra ℚ Λ} (ha : a ≠ 0) (ha' : ∀ v, 0 ≤ a.coeff v) :
    0 < AddMonoidAlgebra.lift ℚ ℚ Λ 1 a := by
  obtain ⟨v, hv⟩ := exists_coeff_pos ha ha'
  rw [lift_apply]
  simp only [MonoidHom.one_apply, smul_eq_mul, mul_one]
  exact Finset.sum_pos' (fun w _ => ha' w) ⟨v, Finsupp.mem_support_iff.2 hv.ne', hv⟩

/-- A non-zero Laurent polynomial with non-negative coefficients is a positive rational
function. -/
theorem algebraMap_mem_positiveRationalFunctions {a : AddMonoidAlgebra ℚ Λ} (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) :
    algebraMap _ _ a ∈ latticeTorus.positiveRationalFunctions Λ :=
  ⟨a, 1, ha, one_ne_zero, ha', coeff_one_nonneg, by rw [map_one, mul_one]⟩

/-- The characters of the torus, the basis elements of `ℚ[Λ]`, are positive rational
functions. -/
theorem single_mem_positiveRationalFunctions (v : Λ) :
    algebraMap _ _ (single v (1 : ℚ)) ∈ latticeTorus.positiveRationalFunctions Λ :=
  algebraMap_mem_positiveRationalFunctions (single_ne_zero.2 one_ne_zero)
    (coeff_single_nonneg v zero_le_one)

/-- The constant function `1` is positive. -/
theorem one_mem_positiveRationalFunctions :
    (1 : (torusScheme ℚ Λ).functionField) ∈ latticeTorus.positiveRationalFunctions Λ := by
  rw [← map_one (algebraMap (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField)]
  exact algebraMap_mem_positiveRationalFunctions one_ne_zero coeff_one_nonneg

/-- Zero is not a positive rational function. -/
theorem zero_notMem_positiveRationalFunctions :
    (0 : (torusScheme ℚ Λ).functionField) ∉ latticeTorus.positiveRationalFunctions Λ := by
  rintro ⟨a, b, ha, -, -, -, h⟩
  rw [zero_mul] at h
  exact ha (algebraMap_functionField_injective (h.symm.trans (map_zero _).symm))

/-- The sum of two positive rational functions is positive. -/
theorem add_mem_positiveRationalFunctions {f g : (torusScheme ℚ Λ).functionField}
    (hf : f ∈ latticeTorus.positiveRationalFunctions Λ)
    (hg : g ∈ latticeTorus.positiveRationalFunctions Λ) :
    f + g ∈ latticeTorus.positiveRationalFunctions Λ := by
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := hf
  obtain ⟨c, d, hc, hd, hc', hd', k⟩ := hg
  refine ⟨a * d + c * b, b * d,
    add_ne_zero_of_nonneg (mul_ne_zero ha hd) (coeff_mul_nonneg ha' hd') (coeff_mul_nonneg hc' hb'),
    mul_ne_zero hb hd, coeff_add_nonneg (coeff_mul_nonneg ha' hd') (coeff_mul_nonneg hc' hb'),
    coeff_mul_nonneg hb' hd', ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, ← h, ← k]
  ring

/-- The product of two positive rational functions is positive. -/
theorem mul_mem_positiveRationalFunctions {f g : (torusScheme ℚ Λ).functionField}
    (hf : f ∈ latticeTorus.positiveRationalFunctions Λ)
    (hg : g ∈ latticeTorus.positiveRationalFunctions Λ) :
    f * g ∈ latticeTorus.positiveRationalFunctions Λ := by
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := hf
  obtain ⟨c, d, hc, hd, hc', hd', k⟩ := hg
  refine ⟨a * c, b * d, mul_ne_zero ha hc, mul_ne_zero hb hd, coeff_mul_nonneg ha' hc',
    coeff_mul_nonneg hb' hd', ?_⟩
  rw [map_mul, map_mul, ← h, ← k]
  ring

/-- The inverse of a positive rational function is positive. -/
theorem inv_mem_positiveRationalFunctions {f : (torusScheme ℚ Λ).functionField}
    (hf : f ∈ latticeTorus.positiveRationalFunctions Λ) :
    f⁻¹ ∈ latticeTorus.positiveRationalFunctions Λ := by
  have hf0 : f ≠ 0 := fun h0 => zero_notMem_positiveRationalFunctions (h0 ▸ hf)
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := hf
  exact ⟨b, a, hb, ha, hb', ha', by rw [← h, ← mul_assoc, inv_mul_cancel₀ hf0, one_mul]⟩

/-- The opposite of a positive rational function is not positive: subtraction is not allowed. -/
theorem neg_notMem_positiveRationalFunctions {f : (torusScheme ℚ Λ).functionField}
    (hf : f ∈ latticeTorus.positiveRationalFunctions Λ) :
    -f ∉ latticeTorus.positiveRationalFunctions Λ := fun h =>
  zero_notMem_positiveRationalFunctions (add_neg_cancel f ▸ add_mem_positiveRationalFunctions hf h)

/-- A regular function which is a positive rational function has a positive value at the unit
point of the torus: the sum of its coefficients is positive. -/
theorem lift_one_pos_of_mem_positiveRationalFunctions {p : AddMonoidAlgebra ℚ Λ}
    (hp : algebraMap _ _ p ∈ latticeTorus.positiveRationalFunctions Λ) :
    0 < AddMonoidAlgebra.lift ℚ ℚ Λ 1 p := by
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := hp
  rw [← map_mul] at h
  have h1 := congrArg (AddMonoidAlgebra.lift ℚ ℚ Λ 1) (algebraMap_functionField_injective h)
  rw [map_mul] at h1
  exact pos_of_mul_pos_left (h1 ▸ lift_one_pos ha ha') (lift_one_pos hb hb').le

/-- The difference of two characters is not a positive rational function: it vanishes at the
unit point of the torus. -/
theorem single_sub_single_notMem_positiveRationalFunctions (v w : Λ) :
    algebraMap _ _ (single v (1 : ℚ) - single w 1) ∉ latticeTorus.positiveRationalFunctions Λ :=
  fun h => by
    have h1 := lift_one_pos_of_mem_positiveRationalFunctions h
    simp only [map_sub, lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one, sub_self] at h1
    exact lt_irrefl _ h1

omit [Module.Free ℤ Λ] in
/-- A ring homomorphism from `ℚ[Λ]` to a field sends a non-zero Laurent polynomial with
non-negative coefficients into every set which contains the images of the basis elements and is
closed under sums, products and inverses. -/
theorem map_mem_of_closed {K : Type} [Field K] (φ : AddMonoidAlgebra ℚ Λ →+* K) (S : Set K)
    (hchar : ∀ v : Λ, φ (single v (1 : ℚ)) ∈ S) (hadd : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S)
    (hmul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) (hinv : ∀ f ∈ S, f⁻¹ ∈ S)
    {a : AddMonoidAlgebra ℚ Λ} (ha : a ≠ 0) (ha' : ∀ v, 0 ≤ a.coeff v) : φ a ∈ S := by
  have h1 : (1 : K) ∈ S := by
    have h := hchar 0
    rwa [← AddMonoidAlgebra.one_def, map_one] at h
  have hnat : ∀ n : ℕ, ((n + 1 : ℕ) : K) ∈ S := fun n => by
    induction n with
    | zero => rwa [zero_add, Nat.cast_one]
    | succ n ih =>
      rw [Nat.cast_succ]
      exact hadd _ ih _ h1
  have hrat : ∀ c : ℚ, 0 < c → ((c : ℚ) : K) ∈ S := fun c hc => by
    have hnum : 0 < c.num := Rat.num_pos.2 hc
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnum.le
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero c.den_ne_zero
    rw [Rat.cast_def, hn, Int.cast_natCast, div_eq_mul_inv, hm, hk]
    exact hmul _ (hnat m) _ (hinv _ (hnat k))
  have hsingle : ∀ (v : Λ) (c : ℚ), 0 < c → φ (single v c) ∈ S := fun v c hc => by
    have h2 : (single v c : AddMonoidAlgebra ℚ Λ) = single 0 c * single v 1 := by
      rw [single_mul_single, zero_add, mul_one]
    have h3 : φ (single 0 c) = ((c : ℚ) : K) :=
      eq_ratCast (φ.comp AddMonoidAlgebra.singleZeroRingHom) c
    rw [h2, map_mul, h3]
    exact hmul _ (hrat c hc) _ (hchar v)
  have key : ∀ x : AddMonoidAlgebra ℚ Λ, (∀ v, 0 ≤ x.coeff v) → x = 0 ∨ φ x ∈ S := by
    intro x
    induction x using AddMonoidAlgebra.induction with
    | zero => exact fun _ => Or.inl rfl
    | single_add m r x hm hr ih =>
      intro hnn
      have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.1 hm
      have hr0 : 0 < r := by
        have h := hnn m
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_same, hxm, add_zero] at h
        exact lt_of_le_of_ne h (Ne.symm hr)
      have hx : ∀ v, 0 ≤ x.coeff v := fun v => by
        rcases eq_or_ne v m with rfl | hv
        · exact hxm.ge
        · have h := hnn v
          rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne hv, zero_add] at h
      right
      rcases ih hx with rfl | h
      · rw [add_zero]
        exact hsingle m r hr0
      · rw [map_add]
        exact hadd _ (hsingle m r hr0) _ h
  exact (key a ha').resolve_left ha

/-- The positive rational functions are contained in every set of rational functions which
contains the characters and is closed under sums, products and inverses: with the closure
properties above, they are the smallest subsemifield containing the characters. -/
theorem positiveRationalFunctions_subset_of_closed (S : Set (torusScheme ℚ Λ).functionField)
    (hchar : ∀ v : Λ, algebraMap _ _ (single v (1 : ℚ)) ∈ S)
    (hadd : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S) (hmul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (hinv : ∀ f ∈ S, f⁻¹ ∈ S) : latticeTorus.positiveRationalFunctions Λ ⊆ S := by
  rintro f ⟨a, b, ha, hb, ha', hb', h⟩
  have hb0 : algebraMap (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField b ≠ 0 := fun h0 =>
    hb (algebraMap_functionField_injective (h0.trans (map_zero _).symm))
  rw [eq_div_of_mul_eq hb0 h, div_eq_mul_inv]
  exact hmul _ (map_mem_of_closed _ S hchar hadd hmul hinv ha ha') _
    (hinv _ (map_mem_of_closed _ S hchar hadd hmul hinv hb hb'))

end Positive

section PositiveOnGm

attribute [local instance] isFractionRing_functionField_latticeTorus

/-- On the multiplicative group the function `1 + x` is positive, and so is `1 / (1 + x)`. -/
theorem one_add_coordinate_mem_positiveRationalFunctions :
    algebraMap _ _ (1 + single (1 : ℤ) (1 : ℚ)) ∈ latticeTorus.positiveRationalFunctions ℤ ∧
      (algebraMap _ (torusScheme ℚ ℤ).functionField (1 + single (1 : ℤ) (1 : ℚ)))⁻¹ ∈
        latticeTorus.positiveRationalFunctions ℤ := by
  have h : algebraMap _ _ (1 + single (1 : ℤ) (1 : ℚ)) ∈
      latticeTorus.positiveRationalFunctions ℤ :=
    algebraMap_mem_positiveRationalFunctions
      (add_ne_zero_of_nonneg one_ne_zero coeff_one_nonneg (coeff_single_nonneg 1 zero_le_one))
      (coeff_add_nonneg coeff_one_nonneg (coeff_single_nonneg 1 zero_le_one))
  exact ⟨h, inv_mem_positiveRationalFunctions h⟩

/-- On the multiplicative group the function `x² - x + 1` is positive, although one of its
coefficients is negative: it is the quotient of `x³ + 1` by `x + 1`. -/
theorem sq_sub_coordinate_add_one_mem_positiveRationalFunctions :
    algebraMap _ _ (single (2 : ℤ) (1 : ℚ) - single 1 1 + 1) ∈
      latticeTorus.positiveRationalFunctions ℤ := by
  refine ⟨single 3 1 + 1, single 1 1 + 1,
    add_ne_zero_of_nonneg (single_ne_zero.2 one_ne_zero) (coeff_single_nonneg 3 zero_le_one)
      coeff_one_nonneg,
    add_ne_zero_of_nonneg (single_ne_zero.2 one_ne_zero) (coeff_single_nonneg 1 zero_le_one)
      coeff_one_nonneg,
    coeff_add_nonneg (coeff_single_nonneg 3 zero_le_one) coeff_one_nonneg,
    coeff_add_nonneg (coeff_single_nonneg 1 zero_le_one) coeff_one_nonneg, ?_⟩
  rw [← map_mul]
  congr 1
  have h2 : (single (2 : ℤ) (1 : ℚ) : AddMonoidAlgebra ℚ ℤ) = single 1 1 ^ 2 := by
    rw [single_pow, one_pow]
    rfl
  have h3 : (single (3 : ℤ) (1 : ℚ) : AddMonoidAlgebra ℚ ℤ) = single 1 1 ^ 3 := by
    rw [single_pow, one_pow]
    rfl
  rw [h2, h3]
  ring

/-- On the multiplicative group the function `x - 1` is not positive. -/
theorem coordinate_sub_one_notMem_positiveRationalFunctions :
    algebraMap _ _ (single (1 : ℤ) (1 : ℚ) - 1) ∉ latticeTorus.positiveRationalFunctions ℤ := by
  rw [AddMonoidAlgebra.one_def]
  exact single_sub_single_notMem_positiveRationalFunctions 1 0

end PositiveOnGm

/-! ### Positive rational maps -/

section PositiveMaps

variable {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [AddCommGroup Λ₂]

attribute [local instance] isFractionRing_functionField_latticeTorus

/-- A morphism of tori given by a homomorphism of their rings of functions, seen as a rational
map, pulls a regular function back to its image under the homomorphism. -/
theorem preimage_fromFunctionField_toRationalMap
    (φ : AddMonoidAlgebra ℚ Λ₂ →+* AddMonoidAlgebra ℚ Λ₁) (a : AddMonoidAlgebra ℚ Λ₂) :
    (Spec.preimage (Scheme.Hom.toRationalMap (X := torusScheme ℚ Λ₁) (Y := torusScheme ℚ Λ₂)
      (Spec.map (CommRingCat.ofHom φ))).fromFunctionField).hom a = algebraMap _ _ (φ a) :=
  torusOfLattice.preimage_fromFunctionField_specMap (R := .of (AddMonoidAlgebra ℚ Λ₁))
    (CommRingCat.ofHom φ) a

/-- A morphism of tori given by a homomorphism `φ` of their rings of functions is a positive
rational map exactly when `φ` sends every character to a positive rational function. -/
theorem isPositiveRationalMap_toRationalMap_iff
    (φ : AddMonoidAlgebra ℚ Λ₂ →+* AddMonoidAlgebra ℚ Λ₁) :
    latticeTorus.IsPositiveRationalMap
        (Scheme.Hom.toRationalMap (X := torusScheme ℚ Λ₁) (Y := torusScheme ℚ Λ₂)
          (Spec.map (CommRingCat.ofHom φ))) ↔
      ∀ v : Λ₂, algebraMap _ _ (φ (single v 1)) ∈ latticeTorus.positiveRationalFunctions Λ₁ :=
  forall_congr' fun v => by rw [preimage_fromFunctionField_toRationalMap]

/-- The morphism of tori given by a homomorphism of lattices is a positive rational map: it
pulls characters back to characters. -/
theorem isPositiveRationalMap_mapDomain (g : Λ₂ →+ Λ₁) :
    latticeTorus.IsPositiveRationalMap
      (Scheme.Hom.toRationalMap (X := torusScheme ℚ Λ₁) (Y := torusScheme ℚ Λ₂)
        (Spec.map (CommRingCat.ofHom (mapDomainRingHom ℚ g)))) :=
  (isPositiveRationalMap_toRationalMap_iff _).2 fun v => by
    have h : mapDomainRingHom ℚ g (single v 1) = single (g v) 1 := mapDomain_single
    rw [h]
    exact single_mem_positiveRationalFunctions _

/-- The characters of a torus are positive rational maps to the multiplicative group. -/
theorem isPositiveRationalMap_character (v : Λ₁) :
    latticeTorus.IsPositiveRationalMap (latticeTorus.character ℚ v).toRationalMap :=
  isPositiveRationalMap_mapDomain (zmultiplesHom Λ₁ v)

/-- The cocharacters of a torus are positive rational maps from the multiplicative group. -/
theorem isPositiveRationalMap_cocharacter (a : Module.Dual ℤ Λ₂) :
    latticeTorus.IsPositiveRationalMap (latticeTorus.cocharacter ℚ a).toRationalMap :=
  isPositiveRationalMap_mapDomain a.toAddMonoidHom

/-- The identity of a torus is a positive rational map. -/
theorem isPositiveRationalMap_id :
    latticeTorus.IsPositiveRationalMap (Scheme.Hom.toRationalMap (𝟙 (torusScheme ℚ Λ₁))) := by
  have h : 𝟙 (torusScheme ℚ Λ₁) =
      Spec.map (CommRingCat.ofHom (mapDomainRingHom ℚ (AddMonoidHom.id Λ₁))) := by
    rw [← Spec.map_id, mapDomainRingHom_id]
    rfl
  rw [h]
  exact isPositiveRationalMap_mapDomain _

/-- A positive rational map pulls a non-zero Laurent polynomial with non-negative coefficients
back to a positive rational function. -/
theorem pullback_mem_positiveRationalFunctions
    {f : (torusScheme ℚ Λ₁).RationalMap (torusScheme ℚ Λ₂)}
    (hf : latticeTorus.IsPositiveRationalMap f) {a : AddMonoidAlgebra ℚ Λ₂} (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) :
    (Spec.preimage f.fromFunctionField).hom a ∈ latticeTorus.positiveRationalFunctions Λ₁ :=
  map_mem_of_closed _ _ hf (fun _ h _ k => add_mem_positiveRationalFunctions h k)
    (fun _ h _ k => mul_mem_positiveRationalFunctions h k)
    (fun _ h => inv_mem_positiveRationalFunctions h) ha ha'

/-- A positive rational map pulls positive rational functions back to positive rational
functions: the pullback of the quotient of two non-zero Laurent polynomials with non-negative
coefficients is the quotient of their pullbacks, and it is positive. -/
theorem pullback_div_mem_positiveRationalFunctions
    {f : (torusScheme ℚ Λ₁).RationalMap (torusScheme ℚ Λ₂)}
    (hf : latticeTorus.IsPositiveRationalMap f) {a b : AddMonoidAlgebra ℚ Λ₂} (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) (hb : b ≠ 0) (hb' : ∀ v, 0 ≤ b.coeff v) :
    (Spec.preimage f.fromFunctionField).hom a / (Spec.preimage f.fromFunctionField).hom b ∈
      latticeTorus.positiveRationalFunctions Λ₁ := by
  rw [div_eq_mul_inv]
  exact mul_mem_positiveRationalFunctions (pullback_mem_positiveRationalFunctions hf ha ha')
    (inv_mem_positiveRationalFunctions (pullback_mem_positiveRationalFunctions hf hb hb'))

/-- A positive rational map pulls a regular function which is a positive rational function
back to a positive rational function. -/
theorem pullback_mem_of_algebraMap_mem [Module.Free ℤ Λ₂]
    {f : (torusScheme ℚ Λ₁).RationalMap (torusScheme ℚ Λ₂)}
    (hf : latticeTorus.IsPositiveRationalMap f) {p : AddMonoidAlgebra ℚ Λ₂}
    (hp : algebraMap _ _ p ∈ latticeTorus.positiveRationalFunctions Λ₂) :
    (Spec.preimage f.fromFunctionField).hom p ∈ latticeTorus.positiveRationalFunctions Λ₁ := by
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := hp
  rw [← map_mul] at h
  have h1 := congrArg (Spec.preimage f.fromFunctionField).hom (algebraMap_functionField_injective h)
  rw [map_mul] at h1
  have hb1 := pullback_mem_positiveRationalFunctions hf hb hb'
  have hb0 : (Spec.preimage f.fromFunctionField).hom b ≠ 0 := fun h0 =>
    zero_notMem_positiveRationalFunctions (h0 ▸ hb1)
  rw [eq_div_of_mul_eq hb0 h1]
  exact pullback_div_mem_positiveRationalFunctions hf ha ha' hb hb'

/-- The composite of a positive rational map and a morphism of tori which is a positive
rational map is a positive rational map. -/
theorem isPositiveRationalMap_compHom {Λ₃ : Type} [AddCommGroup Λ₃] [Module.Free ℤ Λ₂]
    {f : (torusScheme ℚ Λ₁).RationalMap (torusScheme ℚ Λ₂)}
    (hf : latticeTorus.IsPositiveRationalMap f) (g : torusScheme ℚ Λ₂ ⟶ torusScheme ℚ Λ₃)
    (hg : latticeTorus.IsPositiveRationalMap g.toRationalMap) :
    latticeTorus.IsPositiveRationalMap (f.compHom g) := fun v => by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, g = Spec.map ψ := ⟨Spec.preimage g, (Spec.map_preimage g).symm⟩
  have h1 := torusOfLattice.preimage_fromFunctionField_compHom
    (R := .of (AddMonoidAlgebra ℚ Λ₂)) f ψ
  have h2 := hg v
  rw [torusOfLattice.preimage_fromFunctionField_specMap (R := .of (AddMonoidAlgebra ℚ Λ₂))] at h2
  rw [h1]
  exact pullback_mem_of_algebraMap_mem hf h2

/-- A rational map which pulls some character back to the difference of two characters is not
a positive rational map. -/
theorem not_isPositiveRationalMap_of_preimage_eq_sub
    {f : (torusScheme ℚ Λ₁).RationalMap (torusScheme ℚ Λ₂)} {v : Λ₂} {w w' : Λ₁}
    (h : (Spec.preimage f.fromFunctionField).hom (single v 1) =
      algebraMap _ _ (single w (1 : ℚ) - single w' 1)) :
    ¬ latticeTorus.IsPositiveRationalMap f := fun hf =>
  single_sub_single_notMem_positiveRationalFunctions w w' (h ▸ hf v)

end PositiveMaps

section Negation

attribute [local instance] isFractionRing_functionField_latticeTorus

/-- The unit `-x` of the ring of functions `ℚ[x, x⁻¹]` of the multiplicative group. -/
noncomputable def negCoordinate : (AddMonoidAlgebra ℚ ℤ)ˣ where
  val := -single 1 1
  inv := -single (-1) 1
  val_inv := by
    rw [neg_mul_neg, single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
  inv_val := by
    rw [neg_mul_neg, single_mul_single, neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]

/-- The homomorphism of `ℚ[x, x⁻¹]` sending `x` to `-x`: on functions, the automorphism
`x ↦ -x` of the multiplicative group. -/
noncomputable def negHom : AddMonoidAlgebra ℚ ℤ →+* AddMonoidAlgebra ℚ ℤ :=
  (AddMonoidAlgebra.lift ℚ (AddMonoidAlgebra ℚ ℤ) ℤ
    ((Units.coeHom (AddMonoidAlgebra ℚ ℤ)).comp (zpowersHom _ negCoordinate)) :
      AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] AddMonoidAlgebra ℚ ℤ)

theorem negHom_single_one : negHom (single 1 1) = -single 1 1 := by
  have h := lift_single (R := ℚ)
    ((Units.coeHom (AddMonoidAlgebra ℚ ℤ)).comp (zpowersHom _ negCoordinate)) 1 (1 : ℚ)
  rw [one_smul] at h
  refine h.trans ?_
  change ((negCoordinate ^ (1 : ℤ) : (AddMonoidAlgebra ℚ ℤ)ˣ) : AddMonoidAlgebra ℚ ℤ) = _
  rw [zpow_one]
  rfl

/-- The automorphism `x ↦ -x` of the multiplicative group is a morphism of schemes which is not
a positive rational map: it pulls the coordinate back to its opposite. -/
theorem exists_not_isPositiveRationalMap_neg :
    ∃ φ : AddMonoidAlgebra ℚ ℤ →+* AddMonoidAlgebra ℚ ℤ, φ (single 1 1) = -single 1 1 ∧
      ¬ latticeTorus.IsPositiveRationalMap
        (Scheme.Hom.toRationalMap (X := torusScheme ℚ ℤ) (Y := torusScheme ℚ ℤ)
          (Spec.map (CommRingCat.ofHom φ))) := by
  refine ⟨negHom, negHom_single_one, fun h => ?_⟩
  have h1 := h 1
  rw [preimage_fromFunctionField_toRationalMap, negHom_single_one, map_neg] at h1
  exact neg_notMem_positiveRationalFunctions (single_mem_positiveRationalFunctions 1) h1

end Negation

section RationalMaps

attribute [local instance] isFractionRing_functionField_latticeTorus

variable {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [AddCommGroup Λ₂]

/-- The rational map between tori over `ℚ` whose pullback of regular functions is a given ring
homomorphism from `ℚ[Λ₂]` to the rational functions of the torus of `Λ₁`: the point of the torus
of `Λ₂` with values in that field, spread out to a rational map. -/
noncomputable def rationalMapOfPullback [AddMonoid.FG Λ₂]
    (φ : AddMonoidAlgebra ℚ Λ₂ →+* (torusScheme ℚ Λ₁).functionField) :
    (torusScheme ℚ Λ₁).RationalMap (torusScheme ℚ Λ₂) :=
  haveI : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (AddMonoidAlgebra ℚ Λ₂)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 inferInstance)
  Scheme.RationalMap.ofFunctionField
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ (AddMonoidAlgebra ℚ Λ₁))))
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ (AddMonoidAlgebra ℚ Λ₂))))
    (Spec.map (CommRingCat.ofHom φ)) (by
      rw [Spec.fromSpecStalk_eq']
      refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
      exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _)))

theorem preimage_rationalMapOfPullback [AddMonoid.FG Λ₂]
    (φ : AddMonoidAlgebra ℚ Λ₂ →+* (torusScheme ℚ Λ₁).functionField) :
    (Spec.preimage (rationalMapOfPullback φ).fromFunctionField).hom = φ := by
  unfold rationalMapOfPullback
  rw [Scheme.RationalMap.fromFunctionField_ofFunctionField]
  exact congrArg CommRingCat.Hom.hom (Spec.preimage_map _)

/-- The ring homomorphism from `ℚ[Λ₂]` to the rational functions of the torus of `Λ₁` given by a
homomorphism from `Λ₂` to the non-zero rational functions. -/
noncomputable def pointHom (x : Multiplicative Λ₂ →* (torusScheme ℚ Λ₁).functionFieldˣ) :
    AddMonoidAlgebra ℚ Λ₂ →+* (torusScheme ℚ Λ₁).functionField :=
  AddMonoidAlgebra.liftNCRingHom
    ((algebraMap (AddMonoidAlgebra ℚ Λ₁) (torusScheme ℚ Λ₁).functionField).comp
      (algebraMap ℚ (AddMonoidAlgebra ℚ Λ₁)))
    ((Units.coeHom _).comp x) fun _ _ => Commute.all _ _

theorem pointHom_single (x : Multiplicative Λ₂ →* (torusScheme ℚ Λ₁).functionFieldˣ) (v : Λ₂) :
    pointHom x (single v 1) = x (Multiplicative.ofAdd v) := by
  simp [pointHom]

/-- A homomorphism from `Λ₂` to the non-zero rational functions whose values on a basis are
positive has positive values. -/
theorem pointHom_single_mem {I : Type} (b : Module.Basis I ℤ Λ₂)
    (x : Multiplicative Λ₂ →* (torusScheme ℚ Λ₁).functionFieldˣ)
    (hx : ∀ i, (x (Multiplicative.ofAdd (b i)) : (torusScheme ℚ Λ₁).functionField) ∈
      latticeTorus.positiveRationalFunctions Λ₁) (v : Λ₂) :
    pointHom x (single v 1) ∈ latticeTorus.positiveRationalFunctions Λ₁ := by
  rw [pointHom_single]
  let S : AddSubgroup Λ₂ :=
    { carrier := {w | (x (Multiplicative.ofAdd w) : (torusScheme ℚ Λ₁).functionField) ∈
        latticeTorus.positiveRationalFunctions Λ₁}
      zero_mem' := by
        change (x (Multiplicative.ofAdd 0) : (torusScheme ℚ Λ₁).functionField) ∈
          latticeTorus.positiveRationalFunctions Λ₁
        rw [ofAdd_zero, map_one, Units.val_one]
        exact one_mem_positiveRationalFunctions
      add_mem' := fun {v w} hv hw => by
        change (x (Multiplicative.ofAdd (v + w)) : (torusScheme ℚ Λ₁).functionField) ∈
          latticeTorus.positiveRationalFunctions Λ₁
        rw [ofAdd_add, map_mul, Units.val_mul]
        exact mul_mem_positiveRationalFunctions hv hw
      neg_mem' := fun {v} hv => by
        change (x (Multiplicative.ofAdd (-v)) : (torusScheme ℚ Λ₁).functionField) ∈
          latticeTorus.positiveRationalFunctions Λ₁
        rw [ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]
        exact inv_mem_positiveRationalFunctions hv }
  have h : (⊤ : Submodule ℤ Λ₂) ≤ AddSubgroup.toIntSubmodule S := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hx i
  exact h Submodule.mem_top

/-- The rational map from the torus of `Λ₁` to the torus of a lattice `Λ₂` with a basis `b`
which pulls the character of each basis vector `b i` back to a given non-zero rational
function `u i`. -/
noncomputable def rationalMapOfBasis [AddMonoid.FG Λ₂] {I : Type} (b : Module.Basis I ℤ Λ₂)
    (u : I → (torusScheme ℚ Λ₁).functionFieldˣ) :
    (torusScheme ℚ Λ₁).RationalMap (torusScheme ℚ Λ₂) :=
  rationalMapOfPullback (pointHom ((basisHomMulEquiv _ b).symm u))

theorem preimage_rationalMapOfBasis [AddMonoid.FG Λ₂] {I : Type} (b : Module.Basis I ℤ Λ₂)
    (u : I → (torusScheme ℚ Λ₁).functionFieldˣ) (i : I) :
    (Spec.preimage (rationalMapOfBasis b u).fromFunctionField).hom (single (b i) 1) = u i := by
  rw [rationalMapOfBasis, preimage_rationalMapOfPullback, pointHom_single]
  exact congrArg Units.val (congrFun ((basisHomMulEquiv _ b).apply_symm_apply u) i)

/-- The rational map with positive coordinates is a positive rational map. -/
theorem isPositiveRationalMap_rationalMapOfBasis [AddMonoid.FG Λ₂] {I : Type}
    (b : Module.Basis I ℤ Λ₂) (u : I → (torusScheme ℚ Λ₁).functionFieldˣ)
    (hu : ∀ i, (u i : (torusScheme ℚ Λ₁).functionField) ∈
      latticeTorus.positiveRationalFunctions Λ₁) :
    latticeTorus.IsPositiveRationalMap (rationalMapOfBasis b u) := fun v => by
  rw [rationalMapOfBasis, preimage_rationalMapOfPullback]
  refine pointHom_single_mem b _ (fun i => ?_) v
  have h := congrArg Units.val (congrFun ((basisHomMulEquiv _ b).apply_symm_apply u) i)
  exact h ▸ hu i

end RationalMaps

section Examples

attribute [local instance] isFractionRing_functionField_latticeTorus

theorem addMonoidFG_of_finite (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] : AddMonoid.FG Λ :=
  AddGroup.fg_iff_addMonoid_fg.mp (Module.Finite.iff_addGroup_fg.mp inferInstance)

/-- The map `x ↦ x + 1` of the multiplicative group over `ℚ` is a positive rational map; it is
not defined at the point `x = -1`. -/
theorem exists_isPositiveRationalMap_coordinate_add_one :
    ∃ f : (torusScheme ℚ ℤ).RationalMap (torusScheme ℚ ℤ),
      latticeTorus.IsPositiveRationalMap f ∧
        (Spec.preimage f.fromFunctionField).hom (single 1 1) =
          algebraMap _ _ (single (1 : ℤ) (1 : ℚ) + 1) := by
  have := addMonoidFG_of_finite ℤ
  have hp : algebraMap _ _ (single (1 : ℤ) (1 : ℚ) + 1) ∈
      latticeTorus.positiveRationalFunctions ℤ :=
    algebraMap_mem_positiveRationalFunctions
      (add_ne_zero_of_nonneg (single_ne_zero.2 one_ne_zero) (coeff_single_nonneg 1 zero_le_one)
        coeff_one_nonneg)
      (coeff_add_nonneg (coeff_single_nonneg 1 zero_le_one) coeff_one_nonneg)
  have h0 : algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (single (1 : ℤ) (1 : ℚ) + 1) ≠ 0 := fun h => zero_notMem_positiveRationalFunctions (h ▸ hp)
  refine ⟨rationalMapOfBasis (Module.Basis.singleton (Fin 1) ℤ) fun _ => Units.mk0 _ h0,
    isPositiveRationalMap_rationalMapOfBasis _ _ fun _ => hp, ?_⟩
  have h := preimage_rationalMapOfBasis (Λ₁ := ℤ) (Module.Basis.singleton (Fin 1) ℤ)
    (fun _ => Units.mk0 _ h0) 0
  rwa [Module.Basis.singleton_apply] at h

/-- The map `x ↦ x - 1` of the multiplicative group over `ℚ`, the inverse of `x ↦ x + 1`, is a
rational map which is not positive. -/
theorem exists_not_isPositiveRationalMap_coordinate_sub_one :
    ∃ f : (torusScheme ℚ ℤ).RationalMap (torusScheme ℚ ℤ),
      (Spec.preimage f.fromFunctionField).hom (single 1 1) =
          algebraMap _ _ (single (1 : ℤ) (1 : ℚ) - 1) ∧
        ¬ latticeTorus.IsPositiveRationalMap f := by
  have := addMonoidFG_of_finite ℤ
  have h0 : algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (single (1 : ℤ) (1 : ℚ) - 1) ≠ 0 :=
    (map_ne_zero_iff _ algebraMap_functionField_injective).2 (sub_ne_zero.2 fun h =>
      absurd ((single_left_inj (one_ne_zero (α := ℚ))).1 (h.trans AddMonoidAlgebra.one_def))
        one_ne_zero)
  have h := preimage_rationalMapOfBasis (Λ₁ := ℤ) (Module.Basis.singleton (Fin 1) ℤ)
    (fun _ => Units.mk0 _ h0) 0
  rw [Module.Basis.singleton_apply] at h
  refine ⟨_, h, not_isPositiveRationalMap_of_preimage_eq_sub (w := 1) (w' := 0) (h.trans ?_)⟩
  rw [Units.val_mk0, AddMonoidAlgebra.one_def]

theorem single_zero_ne_single_one :
    (Finsupp.single (0 : Fin 2) (1 : ℤ)) ≠ Finsupp.single 1 1 := fun h =>
  absurd ((Finsupp.single_left_inj (one_ne_zero (α := ℤ))).1 h) (by decide)

/-- The shear `(a, b) ↦ (a + b, b)` of the torus of rank two over `ℚ` is a positive rational
map: it pulls the coordinates `x`, `y` back to `a + b`, `b`. It is not defined where
`a + b = 0`. -/
theorem exists_isPositiveRationalMap_shear :
    ∃ f : (torusScheme ℚ (Fin 2 →₀ ℤ)).RationalMap (torusScheme ℚ (Fin 2 →₀ ℤ)),
      latticeTorus.IsPositiveRationalMap f ∧
        (Spec.preimage f.fromFunctionField).hom (single (Finsupp.single 0 1) 1) =
          algebraMap _ _ (single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ) +
            single (Finsupp.single 1 1) 1) ∧
        (Spec.preimage f.fromFunctionField).hom (single (Finsupp.single 1 1) 1) =
          algebraMap _ _ (single (Finsupp.single (1 : Fin 2) (1 : ℤ)) (1 : ℚ)) := by
  have := addMonoidFG_of_finite (Fin 2 →₀ ℤ)
  have hp : algebraMap _ _ (single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ) +
      single (Finsupp.single 1 1) 1) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ) :=
    algebraMap_mem_positiveRationalFunctions
      (add_ne_zero_of_nonneg (single_ne_zero.2 one_ne_zero) (coeff_single_nonneg _ zero_le_one)
        (coeff_single_nonneg _ zero_le_one))
      (coeff_add_nonneg (coeff_single_nonneg _ zero_le_one) (coeff_single_nonneg _ zero_le_one))
  have hq := single_mem_positiveRationalFunctions (Finsupp.single (1 : Fin 2) (1 : ℤ))
  have hp0 : algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))
      (torusScheme ℚ (Fin 2 →₀ ℤ)).functionField (single (Finsupp.single (0 : Fin 2) (1 : ℤ))
        (1 : ℚ) + single (Finsupp.single 1 1) 1) ≠ 0 := fun h =>
    zero_notMem_positiveRationalFunctions (h ▸ hp)
  have hq0 : algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))
      (torusScheme ℚ (Fin 2 →₀ ℤ)).functionField (single (Finsupp.single (1 : Fin 2) (1 : ℤ))
        (1 : ℚ)) ≠ 0 := fun h => zero_notMem_positiveRationalFunctions (h ▸ hq)
  refine ⟨rationalMapOfBasis (Finsupp.basisSingleOne : Module.Basis (Fin 2) ℤ (Fin 2 →₀ ℤ))
    ![Units.mk0 _ hp0, Units.mk0 _ hq0],
    isPositiveRationalMap_rationalMapOfBasis _ _ fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · exact hp
    · exact hq
  · exact preimage_rationalMapOfBasis (Λ₁ := Fin 2 →₀ ℤ)
      (Finsupp.basisSingleOne : Module.Basis (Fin 2) ℤ (Fin 2 →₀ ℤ))
      ![Units.mk0 _ hp0, Units.mk0 _ hq0] 0
  · exact preimage_rationalMapOfBasis (Λ₁ := Fin 2 →₀ ℤ)
      (Finsupp.basisSingleOne : Module.Basis (Fin 2) ℤ (Fin 2 →₀ ℤ))
      ![Units.mk0 _ hp0, Units.mk0 _ hq0] 1

/-- The inverse `(x, y) ↦ (x - y, y)` of the shear is a rational map of the torus of rank two
over `ℚ` which is not positive: it pulls the coordinates `a`, `b` back to `x - y`, `y`. -/
theorem exists_not_isPositiveRationalMap_shearInv :
    ∃ f : (torusScheme ℚ (Fin 2 →₀ ℤ)).RationalMap (torusScheme ℚ (Fin 2 →₀ ℤ)),
      (Spec.preimage f.fromFunctionField).hom (single (Finsupp.single 0 1) 1) =
          algebraMap _ _ (single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ) -
            single (Finsupp.single 1 1) 1) ∧
        (Spec.preimage f.fromFunctionField).hom (single (Finsupp.single 1 1) 1) =
          algebraMap _ _ (single (Finsupp.single (1 : Fin 2) (1 : ℤ)) (1 : ℚ)) ∧
        ¬ latticeTorus.IsPositiveRationalMap f := by
  have := addMonoidFG_of_finite (Fin 2 →₀ ℤ)
  have hp0 : algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))
      (torusScheme ℚ (Fin 2 →₀ ℤ)).functionField (single (Finsupp.single (0 : Fin 2) (1 : ℤ))
        (1 : ℚ) - single (Finsupp.single 1 1) 1) ≠ 0 :=
    (map_ne_zero_iff _ algebraMap_functionField_injective).2 (sub_ne_zero.2 fun h =>
      single_zero_ne_single_one ((single_left_inj (one_ne_zero (α := ℚ))).1 h))
  have hq0 : algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))
      (torusScheme ℚ (Fin 2 →₀ ℤ)).functionField (single (Finsupp.single (1 : Fin 2) (1 : ℤ))
        (1 : ℚ)) ≠ 0 :=
    (map_ne_zero_iff _ algebraMap_functionField_injective).2 (single_ne_zero.2 one_ne_zero)
  have h0 := preimage_rationalMapOfBasis (Λ₁ := Fin 2 →₀ ℤ)
    (Finsupp.basisSingleOne : Module.Basis (Fin 2) ℤ (Fin 2 →₀ ℤ))
    ![Units.mk0 _ hp0, Units.mk0 _ hq0] 0
  have h1 := preimage_rationalMapOfBasis (Λ₁ := Fin 2 →₀ ℤ)
    (Finsupp.basisSingleOne : Module.Basis (Fin 2) ℤ (Fin 2 →₀ ℤ))
    ![Units.mk0 _ hp0, Units.mk0 _ hq0] 1
  exact ⟨_, h0, h1, not_isPositiveRationalMap_of_preimage_eq_sub h0⟩

end Examples

end LatticeTorusSanity
