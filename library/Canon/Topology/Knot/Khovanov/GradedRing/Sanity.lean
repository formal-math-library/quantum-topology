import Canon.Topology.Knot.Khovanov.GradedRing
import Canon.Topology.Knot.Khovanov.GradedRing.Widening.Agreement

/-!
Tests for the graded ring `R = ℤ[c]`, with `c` in degree `2`, for the graded modules over it, for
their homogeneous maps of a given degree, and for the category whose morphisms are the maps that
are homogeneous of some degree.
-/

namespace Khovanov.GroundRing

open MvPolynomial

/-- `R` is the ring of integer polynomials in the one variable `c`: some isomorphism of rings
with `ℤ[X]` carries `c` to `X`. -/
theorem exists_algEquiv_polynomial_c :
    ∃ e : GroundRing ≃ₐ[ℤ] Polynomial ℤ, e c = Polynomial.X :=
  ⟨MvPolynomial.uniqueAlgEquiv ℤ Unit, uniqueAlgEquiv_c⟩

/-- The variable is not zero. -/
theorem c_ne_zero : c ≠ 0 := X_ne_zero ()

/-- The constant `1` has degree `0`. -/
theorem one_mem_grading_zero : (1 : GroundRing) ∈ grading 0 :=
  (mem_weightedHomogeneousSubmodule ℤ _ _ _).2 (isWeightedHomogeneous_one ℤ _)

/-- Every integer constant has degree `0`. -/
theorem C_mem_grading_zero (a : ℤ) : (C a : GroundRing) ∈ grading 0 :=
  (mem_weightedHomogeneousSubmodule ℤ _ _ _).2 (isWeightedHomogeneous_C _ a)

/-- The variable `c` has degree `2`. -/
theorem c_mem_grading_two : c ∈ grading 2 :=
  (mem_weightedHomogeneousSubmodule ℤ _ _ _).2 (isWeightedHomogeneous_X ℤ _ ())

/-- The power `c ^ n` has degree `2 n`. -/
theorem c_pow_mem_grading (n : ℕ) : c ^ n ∈ grading (2 * n) := by
  have h := (isWeightedHomogeneous_X ℤ (fun _ : Unit => (2 : ℤ)) ()).pow n
  rw [nsmul_eq_mul, mul_comm] at h
  exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h

/-- The degree of a nonzero homogeneous element is determined: a nonzero element lies in at
most one graded piece. -/
theorem eq_of_mem_grading {p : GroundRing} (hp : p ≠ 0) {m n : ℤ} (hm : p ∈ grading m)
    (hn : p ∈ grading n) : m = n :=
  IsWeightedHomogeneous.inj_right hp ((mem_weightedHomogeneousSubmodule ℤ _ _ _).1 hm)
    ((mem_weightedHomogeneousSubmodule ℤ _ _ _).1 hn)

/-- The variable `c` does not have degree `1`. -/
theorem c_not_mem_grading_one : c ∉ grading 1 := fun h =>
  absurd (eq_of_mem_grading c_ne_zero h c_mem_grading_two) (by norm_num)

/-- The variable `c` does not have degree `0`: it is not a constant. -/
theorem c_not_mem_grading_zero : c ∉ grading 0 := fun h =>
  absurd (eq_of_mem_grading c_ne_zero h c_mem_grading_two) (by norm_num)

/-- The constant `1` does not have degree `2`. -/
theorem one_not_mem_grading_two : (1 : GroundRing) ∉ grading 2 := fun h =>
  absurd (eq_of_mem_grading one_ne_zero h one_mem_grading_zero) (by norm_num)

/-- The degree of a monomial `c ^ k` is `2 k`. -/
theorem weight_eq (d : Unit →₀ ℕ) :
    Finsupp.weight (fun _ : Unit => (2 : ℤ)) d = 2 * (d () : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun _ c => c • (2 : ℤ)) fun _ => zero_smul ℕ _,
    Fintype.sum_unique, nsmul_eq_mul, mul_comm]

/-- A nonzero element of degree `m` forces `m = 2 k` for a natural number `k`: the pieces of odd
and of negative degree vanish. -/
theorem exists_eq_two_mul_of_mem_grading {p : GroundRing} (hp : p ≠ 0) {m : ℤ}
    (hm : p ∈ grading m) : ∃ k : ℕ, m = 2 * k := by
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hp
  refine ⟨d (), ?_⟩
  rw [← weight_eq d]
  exact ((mem_weightedHomogeneousSubmodule ℤ _ _ _).1 hm hd).symm

/-- The pieces of odd degree are zero. -/
theorem grading_odd (n : ℤ) : grading (2 * n + 1) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun p hp => by_contra fun h0 => ?_
  obtain ⟨k, hk⟩ := exists_eq_two_mul_of_mem_grading h0 hp
  omega

/-- The pieces of negative degree are zero. -/
theorem grading_neg {n : ℤ} (hn : n < 0) : grading n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun p hp => by_contra fun h0 => ?_
  obtain ⟨k, hk⟩ := exists_eq_two_mul_of_mem_grading h0 hp
  omega

/-- The piece of degree `2 n` is the free abelian group on `c ^ n`. -/
theorem grading_two_mul (n : ℕ) : grading (2 * n) = Submodule.span ℤ {c ^ n} := by
  refine le_antisymm (fun p hp => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (c_pow_mem_grading n))
  refine Submodule.mem_span_singleton.2 ⟨coeff (Finsupp.single () n) p, ?_⟩
  ext d
  rw [c, X_pow_eq_monomial, smul_eq_C_mul, C_mul_monomial, coeff_monomial, mul_one]
  split_ifs with h
  · rw [h]
  · by_contra hne
    have hw := (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 hp (Ne.symm hne)
    rw [weight_eq] at hw
    have hd : d () = n := by omega
    refine h (Finsupp.ext fun u => ?_)
    rw [Finsupp.single_eq_same]
    exact hd.symm

/-- The grading is multiplicative. -/
theorem mul_mem_grading {i j : ℤ} {x y : GroundRing} (hx : x ∈ grading i) (hy : y ∈ grading j) :
    x * y ∈ grading (i + j) :=
  SetLike.GradedMul.mul_mem hx hy

/-- `R` is the direct sum of its graded pieces. -/
theorem isInternal_grading : DirectSum.IsInternal grading :=
  DirectSum.Decomposition.isInternal grading

end Khovanov.GroundRing

namespace Khovanov.GradedModuleSanity

open GroundRing MvPolynomial CategoryTheory

/-! ### Graded modules over `R` -/

/-- In a graded module the graded pieces span the module. -/
theorem iSup_grading (M : GradedModule.{0}) : ⨆ i, M.grading i = ⊤ :=
  M.isInternal.submodule_iSup_eq_top

/-- In a graded module an element that is homogeneous of two different degrees is zero. -/
theorem eq_zero_of_mem_of_mem (M : GradedModule.{0}) {i j : ℤ} (hij : i ≠ j) {x : M.carrier}
    (hi : x ∈ M.grading i) (hj : x ∈ M.grading j) : x = 0 :=
  Submodule.disjoint_def.1 (M.isInternal.submodule_iSupIndep.pairwiseDisjoint hij) x hi hj

/-- The scalars act compatibly with the degrees: a scalar of degree `i` carries the piece of
degree `j` into the piece of degree `i + j`. -/
theorem smul_mem (M : GradedModule.{0}) {i j : ℤ} {a : GroundRing} (ha : a ∈ GroundRing.grading i)
    {x : M.carrier} (hx : x ∈ M.grading j) : a • x ∈ M.grading (i + j) :=
  SetLike.GradedSMul.smul_mem ha hx

/-- Multiplication by the variable `c` raises the degree by `2`. -/
theorem c_smul_mem (M : GradedModule.{0}) {j : ℤ} {x : M.carrier} (hx : x ∈ M.grading j) :
    c • x ∈ M.grading (2 + j) :=
  smul_mem M c_mem_grading_two hx

/-- A family of pieces that are all equal to the whole module is not the grading of a graded
module, unless the module is zero. -/
theorem not_forall_grading_eq_top (M : GradedModule.{0}) [Nontrivial M.carrier] :
    ¬ ∀ i, M.grading i = ⊤ := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
  exact hx (eq_zero_of_mem_of_mem M (by decide : (0 : ℤ) ≠ 1) (h 0 ▸ Submodule.mem_top)
    (h 1 ▸ Submodule.mem_top))

/-- In a graded module the variable `c` cannot act in degree `1`: where `c • x` is homogeneous of
degree one more than `x`, it is zero. -/
theorem c_smul_eq_zero_of_mem_succ (M : GradedModule.{0}) {j : ℤ} {x : M.carrier}
    (hx : x ∈ M.grading j) (h : c • x ∈ M.grading (1 + j)) : c • x = 0 :=
  eq_zero_of_mem_of_mem M (by omega : 1 + j ≠ 2 + j) h (c_smul_mem M hx)

/-- The ring `R`, graded by the degree with `c` in degree `2`, as a graded module over itself. -/
noncomputable def self : GradedModule.{0} where
  carrier := GroundRing
  grading := GroundRing.grading
  isInternal := DirectSum.Decomposition.isInternal GroundRing.grading

/-- The pieces of `R` as a graded module over itself are the pieces of the graded ring `R`. -/
theorem self_grading : (self : GradedModule.{0}).grading = GroundRing.grading := rfl

/-- In `R` as a graded module over itself, `c • 1 = c` is homogeneous of degree `2` and not of
degree `0`. -/
theorem c_smul_one_mem_self :
    c • (1 : GroundRing) ∈ (self : GradedModule.{0}).grading 2 ∧
      c • (1 : GroundRing) ∉ (self : GradedModule.{0}).grading 0 := by
  have h : c • (1 : GroundRing) ∈ (self : GradedModule.{0}).grading (2 + 0) :=
    c_smul_mem self one_mem_grading_zero
  refine ⟨h, fun h0 => ?_⟩
  have h2 := eq_zero_of_mem_of_mem self (by decide : (0 : ℤ) ≠ 2 + 0) h0 h
  rw [smul_eq_mul, mul_one] at h2
  exact X_ne_zero () h2

/-- The graded module `M` with its degrees lowered by `n`: its piece of degree `j` is the piece of
degree `j + n` of `M`. -/
theorem mem_shift_grading (M : GradedModule.{0}) (n j : ℤ) (x : M.carrier) :
    x ∈ (M.shift n).grading j ↔ x ∈ M.grading (j + n) := Iff.rfl

/-- In `R` with the degrees lowered by `n`, the element `1` has degree `-n`, and for `n ≠ 0` it
does not have degree `0`. -/
theorem one_mem_shift_self (n : ℤ) :
    (1 : GroundRing) ∈ ((self : GradedModule.{0}).shift n).grading (-n) ∧
      (n ≠ 0 → (1 : GroundRing) ∉ ((self : GradedModule.{0}).shift n).grading 0) := by
  have h1 : (1 : GroundRing) ∈ ((self : GradedModule.{0}).shift n).grading (-n) := by
    show (1 : GroundRing) ∈ GroundRing.grading (-n + n)
    rw [neg_add_cancel]
    exact one_mem_grading_zero
  refine ⟨h1, fun hn h0 => ?_⟩
  exact (one_ne_zero : (1 : GroundRing) ≠ 0)
    (eq_zero_of_mem_of_mem (self.shift n) (by omega : (0 : ℤ) ≠ -n) h0 h1)

/-! ### Homogeneous maps -/

/-- Multiplication by the variable `c` is a homogeneous map of degree `2` of every graded
module. -/
noncomputable def mulC (M : GradedModule.{0}) : GradedModule.HomOfDegree M M 2 where
  toLinearMap := LinearMap.lsmul GroundRing M.carrier c
  map_mem _ _ hx := c_smul_mem M hx

/-- The homogeneous map `mulC` is multiplication by `c`. -/
theorem mulC_apply (M : GradedModule.{0}) (x : M.carrier) :
    (mulC M : GradedModule.HomOfDegree M M 2).toLinearMap x = c • x := rfl

/-- A homogeneous map of degree `i` carries the piece of degree `j` into the piece of degree
`i + j`. -/
theorem homOfDegree_apply_mem {M N : GradedModule.{0}} {i j : ℤ}
    (f : GradedModule.HomOfDegree M N i) {x : M.carrier} (hx : x ∈ M.grading j) :
    f.toLinearMap x ∈ N.grading (i + j) :=
  f.map_mem hx

/-- A linear map that is homogeneous of two different degrees is zero. -/
theorem toLinearMap_eq_zero_of_ne {M N : GradedModule.{0}} {i j : ℤ} (hij : i ≠ j)
    (f : GradedModule.HomOfDegree M N i) (g : GradedModule.HomOfDegree M N j)
    (h : f.toLinearMap = g.toLinearMap) : f.toLinearMap = 0 := by
  ext x
  have hx : x ∈ ⨆ k, M.grading k := by rw [iSup_grading]; exact Submodule.mem_top
  refine Submodule.iSup_induction M.grading (motive := fun x => f.toLinearMap x = 0) hx
    (fun k y hy => ?_) (map_zero _) (fun y z hy hz => ?_)
  · refine eq_zero_of_mem_of_mem N (by omega : i + k ≠ j + k) (f.map_mem hy) ?_
    rw [h]
    exact g.map_mem hy
  · rw [map_add, hy, hz, add_zero]

/-- Multiplication by `c` on `R` is not homogeneous of degree `0`. -/
theorem not_exists_homOfDegree_zero_lsmul_c :
    ¬ ∃ f : GradedModule.HomOfDegree self self 0,
      f.toLinearMap = LinearMap.lsmul GroundRing GroundRing c := by
  rintro ⟨f, hf⟩
  have h0 : f.toLinearMap (1 : GroundRing) ∈ GroundRing.grading (0 + 0) :=
    f.map_mem (M := self) (N := self) one_mem_grading_zero
  rw [hf] at h0
  exact c_smul_one_mem_self.2 h0

/-- The composite of homogeneous maps of degrees `i` and `j` is homogeneous of degree `j + i`. -/
theorem exists_homOfDegree_comp {M N P : GradedModule.{0}} {i j : ℤ}
    (f : GradedModule.HomOfDegree M N i) (g : GradedModule.HomOfDegree N P j) :
    ∃ h : GradedModule.HomOfDegree M P (j + i), h.toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap :=
  ⟨⟨g.toLinearMap ∘ₗ f.toLinearMap, fun k x hx => by
    rw [add_assoc]
    exact g.map_mem (f.map_mem hx)⟩, rfl⟩

/-- The morphisms of the category of graded modules are the homogeneous maps of degree `0`: they
preserve the degree. -/
theorem hom_apply_mem {M N : GradedModule.{0}} (f : M ⟶ N) {j : ℤ} {x : M.carrier}
    (hx : x ∈ M.grading j) : GradedModule.HomOfDegree.toLinearMap f x ∈ N.grading j := by
  have h := GradedModule.HomOfDegree.map_mem f hx
  rwa [zero_add] at h

/-- The identity of the underlying module, from `M` to `M` with the degrees lowered by `n`, is
homogeneous of degree `-n`. -/
theorem exists_homOfDegree_shift (M : GradedModule.{0}) (n : ℤ) :
    ∃ f : GradedModule.HomOfDegree M (M.shift n) (-n), f.toLinearMap = LinearMap.id :=
  ⟨⟨LinearMap.id, fun j x hx => by
    show x ∈ M.grading (-n + j + n)
    rwa [show -n + j + n = j by ring]⟩, rfl⟩

/-! ### Maps that are homogeneous of some degree -/

/-- A homogeneous map of any degree is a morphism of the category whose morphisms are the maps
homogeneous of some degree, with the same underlying linear map. -/
theorem ofHomOfDegree_toLinearMap {M N : GradedModule.{0}} {i : ℤ}
    (f : GradedModule.HomOfDegree M N i) :
    (GradedModule.AllDegrees.ofHomOfDegree f).toLinearMap = f.toLinearMap := rfl

/-- The category whose morphisms are the maps homogeneous of some degree has the graded modules
as its objects. -/
theorem exists_allDegrees_eq (M : GradedModule.{0}) :
    ∃ A : GradedModule.AllDegrees.{0}, A.toGradedModule = M :=
  ⟨⟨M⟩, rfl⟩

/-- Multiplication by `c` is an endomorphism of `R` in the category whose morphisms are the maps
homogeneous of some degree. -/
theorem exists_allDegrees_hom_lsmul_c :
    ∃ f : GradedModule.AllDegrees.Hom (GradedModule.AllDegrees.mk self)
        (GradedModule.AllDegrees.mk self),
      f.toLinearMap = LinearMap.lsmul GroundRing GroundRing c :=
  ⟨GradedModule.AllDegrees.ofHomOfDegree (mulC self), rfl⟩

/-- A map homogeneous of some degree is linear over `R`. -/
theorem allDegrees_hom_map_smul {M N : GradedModule.AllDegrees.{0}}
    (f : GradedModule.AllDegrees.Hom M N) (a : GroundRing) (x : M.toGradedModule.carrier) :
    f.toLinearMap (a • x) = a • f.toLinearMap x :=
  map_smul _ _ _

/-- The morphisms of the category of maps homogeneous of some degree are these maps, and the
composite is the composite of the underlying linear maps. -/
theorem allDegrees_comp_toLinearMap {M N P : GradedModule.AllDegrees.{0}}
    (f : GradedModule.AllDegrees.Hom M N) (g : GradedModule.AllDegrees.Hom N P) :
    (GradedModule.AllDegrees.Hom.toLinearMap
      ((show M ⟶ N from f) ≫ (show N ⟶ P from g))) = g.toLinearMap ∘ₗ f.toLinearMap := rfl

/-- The map `x ↦ x + c • x` of `R` is not homogeneous of any degree: it is no morphism of the
category whose morphisms are the maps homogeneous of some degree. -/
theorem not_exists_allDegrees_hom_id_add_lsmul_c :
    ¬ ∃ f : GradedModule.AllDegrees.Hom (GradedModule.AllDegrees.mk self)
        (GradedModule.AllDegrees.mk self),
      f.toLinearMap = LinearMap.id + LinearMap.lsmul GroundRing GroundRing c := by
  rintro ⟨f, hf⟩
  obtain ⟨i, hi⟩ := f.exists_degree
  have h1 : f.toLinearMap (1 : GroundRing) ∈ GroundRing.grading (i + 0) :=
    hi (show (1 : GroundRing) ∈ (self : GradedModule.{0}).grading 0 from one_mem_grading_zero)
  rw [hf] at h1
  have h2 : (1 : GroundRing) + c • (1 : GroundRing) ∈ GroundRing.grading (i + 0) := h1
  rw [smul_eq_mul, mul_one] at h2
  have hw := (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 h2
  have hne : (Finsupp.single () 1 : Unit →₀ ℕ) ≠ 0 := by simp
  have ha := hw (d := 0) (by simp [c, coeff_X, coeff_one, hne])
  have hb := hw (d := Finsupp.single () 1) (by simp [c, coeff_X, coeff_one, hne.symm])
  rw [Finsupp.weight_apply] at ha hb
  simp at ha hb
  omega

end Khovanov.GradedModuleSanity
