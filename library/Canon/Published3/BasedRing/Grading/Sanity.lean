/-
Tests for gradings of based rings.
-/
import Canon.Published3.BasedRing.Grading
import Canon.Lemmas.ZPlusRing.Examples
import Canon.RingTheory.ZPlusRing.Grading.Sanity

/-!
# Tests for gradings of based rings

* The definition of the source, as a partition of the basis such that products of basis elements
  are combinations with non-negative coefficients of elements of the right part.
* The integral group ring of a group `G` is graded by every homomorphism from `G` to a group, and
  faithfully so exactly when the homomorphism is surjective; inversion is not a grading of the
  group ring of the dihedral group of order six.
* The Ising ring has a faithful grading by the cyclic group of order two, with its element of
  dimension `√2` in degree `1`; the Yang–Lee ring has only the trivial grading.
* In a unital based ring the identity has degree `1`, dual basis elements have inverse degrees,
  and the constituents of `b i * b (i*)` lie in the trivial component; the universal grading is
  faithful.
* Theorem 3.5.2 of the source: the components of a faithful grading of a fusion ring all have the
  same Frobenius–Perron dimension, so that the dimension of the ring is `|G|` times that of the
  trivial component.
-/

namespace Published3.GradingSanity

open Module ZPlusRingGradingSanity

/-! ### The definition of the source -/

section Definition

variable {ι A : Type*} [Ring A] {G : Type*} [Group G]

/-- A map is a grading exactly when degrees multiply along products of basis elements. -/
theorem isGrading_iff {R : BasedRing ι A} {deg : ι → G} :
    IsGrading R deg ↔
      ∀ i j k, R.basis.repr (R.basis i * R.basis j) k ≠ 0 → deg k = deg i * deg j :=
  ⟨fun ⟨gr, h⟩ => h ▸ gr.deg_mul, fun h => ⟨⟨deg, h⟩, rfl⟩⟩

/-- An element of a based ring with non-negative coordinates is a combination with non-negative
coefficients of the basis elements of a set exactly when its coordinates outside the set are
zero. -/
theorem mem_closure_basis_image_iff (b : Basis ι ℤ A) (S : Set ι) {x : A}
    (hx : ∀ k, 0 ≤ b.repr x k) :
    x ∈ AddSubmonoid.closure (b '' S) ↔ ∀ k, b.repr x k ≠ 0 → k ∈ S := by
  constructor
  · intro h
    have hspan : x ∈ Submodule.span ℤ (b '' S) :=
      (AddSubmonoid.closure_le (S := (Submodule.span ℤ (b '' S)).toAddSubmonoid)).2
        Submodule.subset_span h
    exact fun k hk => (Basis.mem_span_image b).1 hspan (Finsupp.mem_support_iff.2 hk)
  · intro h
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine sum_mem fun k hk => ?_
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hx k)
    have hmem : b k ∈ AddSubmonoid.closure (b '' S) :=
      AddSubmonoid.subset_closure ⟨k, h k (Finsupp.mem_support_iff.1 hk), rfl⟩
    rw [hn, natCast_zsmul]
    exact nsmul_mem hmem n

/-- The definition of the source. A family `B` of sets of basis elements that partitions the
basis comes from a grading exactly when the product of an element of `B g` and an element of
`B h` is always a combination with non-negative integer coefficients of elements of `B (g * h)`. -/
theorem exists_isGrading_iff_partition (R : BasedRing ι A) (B : G → Set ι)
    (hB : ∀ i, ∃! g, i ∈ B g) :
    (∃ deg : ι → G, IsGrading R deg ∧ ∀ g, B g = {i | deg i = g}) ↔
      ∀ g h, ∀ i ∈ B g, ∀ j ∈ B h,
        R.basis i * R.basis j ∈ AddSubmonoid.closure (R.basis '' B (g * h)) := by
  constructor
  · rintro ⟨deg, hdeg, hB'⟩ g h i hi j hj
    rw [mem_closure_basis_image_iff _ _ (R.isZPlusBasis i j)]
    intro k hk
    rw [hB'] at hi hj ⊢
    exact (isGrading_iff.1 hdeg i j k hk).trans (congrArg₂ _ hi hj)
  · intro h
    choose deg hdeg huniq using hB
    refine ⟨deg, isGrading_iff.2 fun i j k hk => ?_, fun g => ?_⟩
    · have hmem := h _ _ i (hdeg i) j (hdeg j)
      rw [mem_closure_basis_image_iff _ _ (R.isZPlusBasis i j)] at hmem
      exact (huniq k _ (hmem k hk)).symm
    · ext i
      exact ⟨fun hi => (huniq i g hi).symm, fun hi => hi ▸ hdeg i⟩

/-- A grading is faithful exactly when every one of its components is non-empty. -/
theorem isFaithfulGrading_iff_nonempty {R : BasedRing ι A} (gr : R.Grading G) :
    IsFaithfulGrading R gr.deg ↔ ∀ g, (gr.componentIndices g).Nonempty :=
  ⟨fun h => h.2, fun h => ⟨⟨gr, rfl⟩, h⟩⟩

end Definition

/-! ### Group rings -/

section GroupRing

variable {G H : Type*} [Group G] [Group H] {R : BasedRing G (MonoidAlgebra ℤ G)}

/-- The group ring of a group, with the group elements as basis, is a based ring. -/
theorem exists_groupRing (G : Type*) [Group G] :
    ∃ R : BasedRing G (MonoidAlgebra ℤ G), R.basis = MonoidAlgebra.basis G ℤ :=
  ⟨groupBasedRing G, rfl⟩

/-- The group ring of `G`, with the group elements as basis, is graded by a map from `G` to a group
exactly when the map is a homomorphism. -/
theorem isGrading_groupRing_iff (hR : R.basis = MonoidAlgebra.basis G ℤ) (deg : G → H) :
    IsGrading R deg ↔ ∀ g h, deg (g * h) = deg g * deg h := by
  classical
  simp only [isGrading_iff, hR, MonoidAlgebra.basis_repr_mul]
  exact ⟨fun h i j => h i j _ (by simp), fun h i j k hk => by
    rw [← h, ite_ne_right_iff.1 hk |>.1]⟩

/-- The grading of a group ring by a homomorphism is faithful exactly when the homomorphism is
surjective. -/
theorem isFaithfulGrading_groupRing_iff (hR : R.basis = MonoidAlgebra.basis G ℤ) (f : G →* H) :
    IsFaithfulGrading R f ↔ Function.Surjective f :=
  ⟨fun h => h.2, fun h => ⟨(isGrading_groupRing_iff hR f).2 (map_mul f), h⟩⟩

/-- The group ring of `G` is faithfully graded by `G`, each group element being its own
degree. -/
theorem isFaithfulGrading_groupRing_id (hR : R.basis = MonoidAlgebra.basis G ℤ) :
    IsFaithfulGrading R (id : G → G) :=
  (isFaithfulGrading_groupRing_iff hR (MonoidHom.id G)).2 Function.surjective_id

/-- The trivial grading of a group ring by a group with more than one element is a grading and is
not faithful. -/
theorem not_isFaithfulGrading_trivial [Nontrivial H] (hR : R.basis = MonoidAlgebra.basis G ℤ) :
    IsGrading R (fun _ => (1 : H)) ∧ ¬ IsFaithfulGrading R (fun _ => (1 : H)) := by
  refine ⟨(isGrading_groupRing_iff hR _).2 fun _ _ => (mul_one 1).symm, fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : H)
  obtain ⟨_, rfl⟩ := h.2 x
  exact hx rfl

/-- Inversion does not grade the group ring of the dihedral group of order six: it reverses
products. -/
theorem not_isGrading_inv_dihedral
    {R : BasedRing (DihedralGroup 3) (MonoidAlgebra ℤ (DihedralGroup 3))}
    (hR : R.basis = MonoidAlgebra.basis (DihedralGroup 3) ℤ) :
    ¬ IsGrading R (fun g => g⁻¹) := by
  rw [isGrading_groupRing_iff hR]
  intro h
  exact absurd (h (DihedralGroup.r 1) (DihedralGroup.sr 0)) (by decide)

end GroupRing

/-! ### The Ising ring and the Yang–Lee ring -/

section Small

/-- The Ising ring, with basis `1, χ, V` and `V² = 1 + χ`, is faithfully graded by the cyclic
group of order two, `V` being the basis element that is not in the trivial component. -/
theorem isFaithfulGrading_ising (R : BasedRing (Fin 3) StructureConstants.ising.Carrier)
    (hR : R.basis = StructureConstants.ising.basis) :
    IsFaithfulGrading R
      ![(1 : Multiplicative (ZMod 2)), 1, Multiplicative.ofAdd (1 : ZMod 2)] := by
  refine ⟨isGrading_iff.2 fun i j k => ?_, by decide⟩
  rw [hR, StructureConstants.repr_basis_mul_basis]
  revert i j k
  decide

/-- The Ising ring is a based ring, so that the previous test is about something. -/
theorem exists_ising : ∃ R : BasedRing (Fin 3) StructureConstants.ising.Carrier,
    R.basis = StructureConstants.ising.basis :=
  (ZPlusRingBasicSanity.exists_basedRing_iff _).2 (StructureConstants.ising.isBasedRing_basis id
    (by decide) (by decide) (by decide) (by decide) (by decide))

/-- The only gradings of the Ising ring by the cyclic group of order two are the trivial one and
the one with `V` in degree `1`: the element `χ` occurs in `V * V`. -/
theorem isGrading_ising_iff (R : BasedRing (Fin 3) StructureConstants.ising.Carrier)
    (hR : R.basis = StructureConstants.ising.basis) (deg : Fin 3 → Multiplicative (ZMod 2)) :
    IsGrading R deg ↔ deg 0 = 1 ∧ deg 1 = 1 := by
  rw [isGrading_iff]
  simp only [hR, StructureConstants.repr_basis_mul_basis]
  revert deg
  decide

/-- Every grading of the Yang–Lee ring is trivial: `X` occurs in `X * X`. -/
theorem isGrading_yangLee_iff {G : Type*} [Group G] (deg : Fin 2 → G) :
    IsGrading fib deg ↔ ∀ i, deg i = 1 := by
  constructor
  · rintro ⟨gr, rfl⟩ i
    exact fib_grading_deg_eq_one gr i
  · intro h
    exact isGrading_iff.2 fun i j k _ => by rw [h, h, h, mul_one]

end Small

/-! ### Properties -/

section Properties

variable {ι A : Type*} [Ring A] {G : Type*} [Group G] {R : BasedRing ι A} {deg : ι → G}

/-- In a unital based ring the identity lies in the trivial component. -/
theorem deg_one (h : IsGrading R deg) {i : ι} (hi : R.basis i = 1) : deg i = 1 := by
  obtain ⟨gr, rfl⟩ := h
  exact deg_of_basis_eq_one gr hi

/-- In a unital based ring dual basis elements have inverse degrees. -/
theorem deg_dual (h : IsGrading R deg) (h1 : R.toZPlusRing.IsUnital) (i : ι) :
    deg (R.dual i) = (deg i)⁻¹ := by
  obtain ⟨gr, rfl⟩ := h
  obtain ⟨i₀, h1⟩ := h1
  exact ZPlusRingGradingSanity.deg_dual gr h1 i

/-- In a unital based ring the trivial component contains every basis element that occurs in a
product `b i * b (i*)`. -/
theorem deg_eq_one_of_repr_mul_dual (h : IsGrading R deg) (h1 : R.toZPlusRing.IsUnital) {i k : ι}
    (hk : R.basis.repr (R.basis i * R.basis (R.dual i)) k ≠ 0) : deg k = 1 := by
  rw [isGrading_iff.1 h _ _ _ hk, deg_dual h h1, mul_inv_cancel]

/-- The composite of a grading with a homomorphism of groups is a grading. -/
theorem isGrading_comp {H : Type*} [Group H] (h : IsGrading R deg) (f : G →* H) :
    IsGrading R (f ∘ deg) :=
  isGrading_iff.2 fun i j k hk => by
    rw [Function.comp_apply, isGrading_iff.1 h i j k hk, map_mul]; rfl

end Properties

/-! ### Frobenius–Perron dimensions of the components -/

section Dimension

variable {ι A : Type*} [Ring A] [Fintype ι] {G : Type*} [Group G] [DecidableEq G]

open ZPlusRingB

/-- In a fusion ring graded by `G`, multiplication by a basis element of degree `g` shows that
the component of degree `g * h` has the same dimension as that of degree `h`: the sums of the
squares of the dimensions of their basis elements agree. -/
theorem sum_FPdim_sq_mul (R : FusionRing ι A) {deg : ι → G} (hd : IsGrading R.toBasedRing deg)
    (i : ι) (h : G) :
    ∑ k with deg k = deg i * h, FPdim R.basis (R.basis k) ^ 2 =
      ∑ k with deg k = h, FPdim R.basis (R.basis k) ^ 2 := by
  have hb : IsFusionRing R.basis := (ZPlusRingBasicSanity.exists_fusionRing_iff _).1 ⟨R, rfl⟩
  set d : ι → ℝ := fun k => FPdim R.basis (R.basis k)
  set c : ι → ι → ℝ := fun j k => (R.basis.repr (R.basis i * R.basis j) k : ℝ)
  have hleft : ∀ k, ∑ j, c j k * d j = d i * d k := fun k =>
    (FrobeniusPerronDimSanity.regular_element_fusionRing R.basis hb (R.basis i) k).1
  have hright : ∀ j, ∑ k, c j k * d k = d i * d j := fun j => by
    rw [← FusionRing.FPdim_mul hb, FrobeniusPerronDimSanity.FPdim_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (FPdim_basis R.basis k)
  have hpos : 0 < d i := zero_lt_one.trans_le (FusionRing.one_le_FPdim_basis hb i)
  refine mul_left_cancel₀ hpos.ne' ?_
  have hswap : ∀ j k, (if deg k = deg i * h then c j k * d j * d k else 0) =
      if deg j = h then c j k * d j * d k else 0 := fun j k => by
    by_cases hc : R.basis.repr (R.basis i * R.basis j) k = 0
    · simp [c, hc]
    · rw [isGrading_iff.1 hd i j k hc]
      simp
  calc d i * ∑ k with deg k = deg i * h, d k ^ 2
      = ∑ k, ∑ j, if deg k = deg i * h then c j k * d j * d k else 0 := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · rw [← Finset.sum_mul, hleft]; ring
        · simp
    _ = ∑ j, ∑ k, if deg j = h then c j k * d j * d k else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hswap j k
    _ = d i * ∑ j with deg j = h, d j ^ 2 := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [Finset.sum_congr rfl fun k _ => mul_right_comm (c j k) (d j) (d k),
            ← Finset.sum_mul, hright]
          ring
        · simp

/-- Theorem 3.5.2 of the source: the dimension of a fusion ring that is faithfully graded by a
finite group is the order of the group times the dimension of any one of the components. -/
theorem FPdimRing_eq_card_mul (R : FusionRing ι A) [Fintype G] {deg : ι → G}
    (hd : IsFaithfulGrading R.toBasedRing deg) (g : G) :
    FPdimRing R.basis =
      Fintype.card G * ∑ k with deg k = g, FPdim R.basis (R.basis k) ^ 2 := by
  have hconst : ∀ h, ∑ k with deg k = h, FPdim R.basis (R.basis k) ^ 2 =
      ∑ k with deg k = g, FPdim R.basis (R.basis k) ^ 2 := fun h => by
    obtain ⟨i, hi⟩ := hd.2 (h * g⁻¹)
    rw [← sum_FPdim_sq_mul R hd.1 i g, hi, inv_mul_cancel_right]
  rw [FPdimRing_eq_sum, ← Finset.sum_fiberwise Finset.univ deg,
    Finset.sum_congr rfl fun h _ => hconst h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end Dimension

end Published3.GradingSanity
