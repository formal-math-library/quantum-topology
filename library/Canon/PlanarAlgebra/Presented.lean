/-
Planar algebras given by generators and relations, after V. F. R. Jones, Planar algebras I,
Definition 1.26.
-/
import Canon.PlanarAlgebra.Operations
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.Congruence.Hom

/-!
# Planar algebras by generators and relations

A set of relations is a set of formal combinations of labelled tangles, of any sizes.  Putting
the relations into the holes of all annular tangles gives, for each `k`, a set of combinations
of `k`-tangles; their linear span is a two-sided ideal, and the quotient of the algebra of all
combinations of `k`-tangles by it is the `k`-th algebra of the planar algebra with the given
labels and relations.

## Main definitions

* `PlanarAlgebraB.relationSpan`, `PlanarAlgebraB.relationIdeal`: the consequences of a set of
  relations, as a linear span and as the two-sided ideal that it is.
* `PlanarAlgebraB.Presented`: the algebras of the planar algebra with given labels and
  relations, with the quotient maps `PlanarAlgebraB.Presented.mk` and the maps
  `PlanarAlgebraB.Presented.incl` that add a string on the right.
-/

universe u w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- Adding a string on the right is compatible with the product of tangles. -/
theorem TangleB.addStrand_mul {k : ℕ} (x y : TangleB L false k k) :
    (x * y).addStrand = x.addStrand * y.addStrand := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  rfl

/-- An annular tangle with one more string on the right of everything. -/
theorem AnnularTangle.exists_addStrand {j k : ℕ} (A : AnnularTangle L j k) :
    ∃ A' : AnnularTangle L j (k + 1), ∀ T, A'.act T = (A.act T).addStrand := by
  obtain ⟨w⟩ := A
  refine ⟨AnnularTangle.ofWord w.1 ⟨w.2.1.add_right 1, w.2.2⟩, ?_⟩
  rintro ⟨t⟩
  rfl

variable (K : Type w) [CommRing K]

/-- The consequences among `k`-tangles of a set `R` of relations: the linear span of all
relations put into the hole of an annular tangle whose outer boundary has `k` end points on
each edge. -/
noncomputable def relationSpan (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))) (k : ℕ) :
    Submodule K (MonoidAlgebra K (TangleB L false k k)) :=
  Submodule.span K {y | ∃ (j : ℕ) (r : MonoidAlgebra K (TangleB L false j j))
    (A : AnnularTangle L j k), (⟨j, r⟩ : Σ j : ℕ, MonoidAlgebra K (TangleB L false j j)) ∈ R ∧
      y = MonoidAlgebra.mapDomain A.act r}

theorem of_mul_mapDomain {G H : Type*} [Monoid G] (f : H → G) (T : G) (r : MonoidAlgebra K H) :
    MonoidAlgebra.of K G T * MonoidAlgebra.mapDomain f r =
      MonoidAlgebra.mapDomain (fun X => T * f X) r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, mul_add, hf, hg, MonoidAlgebra.mapDomain_add]
  | single X c =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, one_mul]

theorem mapDomain_mul_of {G H : Type*} [Monoid G] (f : H → G) (T : G) (r : MonoidAlgebra K H) :
    MonoidAlgebra.mapDomain f r * MonoidAlgebra.of K G T =
      MonoidAlgebra.mapDomain (fun X => f X * T) r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, add_mul, hf, hg, MonoidAlgebra.mapDomain_add]
  | single X c =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, mul_one]

/-- A product with any element on the left of a consequence of the relations is a consequence:
a tangle above a relation inside an annular tangle is the relation inside an annular tangle. -/
theorem mul_mem_relationSpan (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))) (k : ℕ)
    (z : MonoidAlgebra K (TangleB L false k k)) {y : MonoidAlgebra K (TangleB L false k k)}
    (hy : y ∈ relationSpan K R k) : z * y ∈ relationSpan K R k := by
  induction z using MonoidAlgebra.induction_on with
  | of T =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, r, A, hr, rfl⟩ := hy
      obtain ⟨A', hA'⟩ := AnnularTangle.exists_mul_left T A
      refine Submodule.subset_span ⟨j, r, A', hr, ?_⟩
      rw [of_mul_mapDomain]
      exact congrArg (fun f => MonoidAlgebra.mapDomain f r) (funext fun X => (hA' X).symm)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | add z z' hz hz' => rw [add_mul]; exact Submodule.add_mem _ hz hz'
  | smul c z hz => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hz

/-- A product with any element on the right of a consequence of the relations is a
consequence. -/
theorem mem_relationSpan_mul (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))) (k : ℕ)
    (z : MonoidAlgebra K (TangleB L false k k)) {y : MonoidAlgebra K (TangleB L false k k)}
    (hy : y ∈ relationSpan K R k) : y * z ∈ relationSpan K R k := by
  induction z using MonoidAlgebra.induction_on with
  | of T =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, r, A, hr, rfl⟩ := hy
      obtain ⟨A', hA'⟩ := AnnularTangle.exists_mul_right A T
      refine Submodule.subset_span ⟨j, r, A', hr, ?_⟩
      rw [mapDomain_mul_of]
      exact congrArg (fun f => MonoidAlgebra.mapDomain f r) (funext fun X => (hA' X).symm)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy
  | add z z' hz hz' => rw [mul_add]; exact Submodule.add_mem _ hz hz'
  | smul c z hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz

/-- The consequences among `k`-tangles of a set `R` of relations, as the two-sided ideal of the
algebra of formal combinations of `k`-tangles whose elements are those of `relationSpan`. -/
noncomputable def relationIdeal (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))) (k : ℕ) :
    TwoSidedIdeal (MonoidAlgebra K (TangleB L false k k)) :=
  TwoSidedIdeal.mk' (relationSpan K R k : Set (MonoidAlgebra K (TangleB L false k k)))
    (Submodule.zero_mem _) (fun hx hy => Submodule.add_mem _ hx hy)
    (fun hx => Submodule.neg_mem _ hx) (fun {z _} hy => mul_mem_relationSpan K R k z hy)
    (fun {_ z} hy => mem_relationSpan_mul K R k z hy)

/-- The `k`-th algebra of the planar algebra with labels `L` and relations `R`: the quotient of
the algebra of formal combinations of labelled `k`-tangles by the linear span of the relations
put into the holes of all annular tangles, which is a two-sided ideal.

See more: jones-planar-algebras-i p.23, jones-planar-algebras-i p.24
Convention: a set of relations is a set of pairs of a size j and a combination of j-tangles; the ground ring may be any commutative ring. -/
noncomputable def Presented (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))) (k : ℕ) :
    AlgCat.{max u w} K :=
  AlgCat.of K (relationIdeal K R k).ringCon.Quotient

namespace Presented

variable (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))) (k : ℕ)

/-- The class of a formal combination of labelled `k`-tangles in the planar algebra with labels
`L` and relations `R`.

See more: jones-planar-algebras-i p.24 -/
noncomputable def mk : MonoidAlgebra K (TangleB L false k k) →ₐ[K] Presented K R k :=
  RingCon.mkₐ K (relationIdeal K R k).ringCon

theorem mk_surjective : Function.Surjective (mk K R k) :=
  RingCon.mkₐ_surjective _

/-- An element vanishes in the quotient if and only if it is a linear combination of relations
put into the holes of annular tangles. -/
theorem mk_eq_zero_iff (x : MonoidAlgebra K (TangleB L false k k)) :
    mk K R k x = 0 ↔ x ∈ relationSpan K R k :=
  ((RingCon.eq (relationIdeal K R k).ringCon).trans ((relationIdeal K R k).mem_iff x).symm).trans
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _)

theorem relationIdeal_le_ker_addStrand
    (f : TangleB L false k k →* TangleB L false (k + 1) (k + 1)) (hf : ∀ T, f T = T.addStrand) :
    (relationIdeal K R k).ringCon ≤ RingCon.ker
      ((mk K R (k + 1)).comp (MonoidAlgebra.mapDomainAlgHom K K f)).toRingHom := by
  have h : relationSpan K R k ≤ LinearMap.ker
      ((mk K R (k + 1)).comp (MonoidAlgebra.mapDomainAlgHom K K f)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨j, r, A, hr, rfl⟩
    obtain ⟨A', hA'⟩ := A.exists_addStrand
    refine (mk_eq_zero_iff K R (k + 1) _).2 (Submodule.subset_span ⟨j, r, A', hr, ?_⟩)
    show MonoidAlgebra.ofCoeff (Finsupp.mapDomain f (Finsupp.mapDomain A.act r.coeff)) =
      MonoidAlgebra.ofCoeff (Finsupp.mapDomain A'.act r.coeff)
    rw [← Finsupp.mapDomain_comp]
    exact congrArg (fun g => MonoidAlgebra.ofCoeff (Finsupp.mapDomain g r.coeff))
      (funext fun T => (hf _).trans (hA' T).symm)
  intro x y hxy
  have hm : x - y ∈ relationSpan K R k :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 ((TwoSidedIdeal.rel_iff _ x y).1 hxy)
  have h0 := h hm
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h0
  exact h0

/-- The map from the `k`-th to the `(k + 1)`-st algebra of the planar algebra with labels `L`
and relations `R` that adds a string on the right of every tangle.

See more: jones-planar-algebras-i p.24
Convention: the source regards the algebras as an increasing union; here the map between consecutive levels is given, and its injectivity is not part of the definition. -/
noncomputable def incl : Presented K R k →ₐ[K] Presented K R (k + 1) :=
  RingCon.liftₐ _
    ((mk K R _).comp (MonoidAlgebra.mapDomainAlgHom K K
      ⟨⟨TangleB.addStrand, rfl⟩, TangleB.addStrand_mul⟩))
    (relationIdeal_le_ker_addStrand K R k _ fun _ => rfl)

end Presented

end PlanarAlgebraB
