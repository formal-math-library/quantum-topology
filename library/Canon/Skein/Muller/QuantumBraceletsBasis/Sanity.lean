/-
Tests of the quantum bracelets basis of the skein algebra of a marked surface.
-/
import Canon.Skein.Muller.QuantumBraceletsBasis
import Canon.Skein.Muller.QuantumBracelet.Sanity
import Canon.Lemmas.MarkedSurface.DiskTangle.DiskOpen
import Canon.Lemmas.Skein.MullerBaseChangeRing
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# Tests of the quantum bracelets basis

The quantum bracelets basis `Skein.MullerSkein.quantumBraceletsBasis o P R v` is the set of the
classes of Muller of the bracelets of the integer laminations of a marked surface.

* The unit is a member, for the empty diagram.
* On the torus the members of the loop `Circle × {1}` are the Chebyshev polynomials `T_n` of its
  class.
* In the half-plane with three marked points the member of two arcs that end at one marked
  point is `v ^ (j k)` times the product of their powers: the class of Muller, not the product.
* On the empty surface the basis is `{1}`, and `0` is no member.
* Without marked points, and at `v = 1`, the basis is the set of the quantum bracelets.
* On the torus the product of two members of the loop is the sum of two members.
* The change of the ground ring along a homomorphism that sends `v` to `v'` sends the members
  over `R` at `v` to members over `R'` at `v'`.
* No contractible piece: where every simple closed curve bounds a disc and there is at most one
  marked point, the basis is `{1}`.  So it is in the plane without marked points, where `0` and
  `-1` are no members, and on the closed disc, a compact surface, with one marked point on its
  boundary.
* The simple diagrams of the source: on a surface whose marked points lie on the boundary,
  every member belongs to a diagram of simple loops that bound no disc and of simple arcs
  between marked points, none a closed arc that bounds a disc, which meet at most in marked
  points and are pairwise not isotopic.
* No collapse on the torus: over `(ℤ/3)[i]` at `v = i` the member of two copies of the loop
  `Circle × {1}` is neither the unit nor the class of the loop, the member of one copy; the
  basis of the torus has more than one member.
-/

namespace QuantumBraceletsBasisSanity

open scoped Manifold ContDiff
open Set Skein Skein.MullerSkein QuantumBraceletSanity

/-! ### Members -/

section Members

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (v : Rˣ)

/-- **The unit is a member**: it is the bracelet element of the empty diagram. -/
theorem one_mem_quantumBraceletsBasis
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S) :
    (1 : MullerSkein o P R (v ^ 2)) ∈ quantumBraceletsBasis o P R v :=
  ⟨0, (isBraceletClass_zero_iff o P R v hPS 1).2 rfl⟩

/-- **Every member is a normalised product of bracelet factors**: a member of the basis is
`v ^ n` times a product of bracelet factors of an integer lamination, where `n` is the exponent
of Muller of the product. -/
theorem exists_isProduct_of_mem_quantumBraceletsBasis {x : MullerSkein o P R (v ^ 2)}
    (hx : x ∈ quantumBraceletsBasis o P R v) :
    ∃ (μ : Set S →₀ ℕ) (n : ℤ) (y : MullerSkein o P R (v ^ 2)),
      MarkedSurface.IsIntegerLamination P μ ∧
        IsQuantumBracelet.IsProduct o P R (v ^ 2) μ n y ∧ x = ((v ^ n : Rˣ) : R) • y := by
  obtain ⟨μ, -, hμ, ⟨n, y, hy⟩, h⟩ := hx
  exact ⟨μ, n, y, hμ, hy, h n y hy⟩

/-- **A lamination has at most one member**: two members of the basis that belong to one
integer lamination are equal, so the basis has one element for each diagram. -/
theorem eq_of_isBraceletClass_of_mem {μ : Set S →₀ ℕ} {x x' : MullerSkein o P R (v ^ 2)}
    (hx : IsBraceletClass o P R v μ x) (hx' : IsBraceletClass o P R v μ x') :
    x ∈ quantumBraceletsBasis o P R v ∧ x = x' :=
  ⟨⟨μ, hx⟩, isBraceletClass_unique o P R v hx hx'⟩

/-- **Without marked points the basis is the set of the quantum bracelets**: all the curves are
loops, no power of `v` enters, and the members are the products of the elements `T_a(⟨C⟩)`. -/
theorem quantumBraceletsBasis_empty_eq :
    quantumBraceletsBasis o (∅ : Set S) R v =
      {x | ∃ μ : Set S →₀ ℕ, IsQuantumBracelet o ∅ R (v ^ 2) μ x} := by
  ext x
  exact exists_congr fun μ => isBraceletClass_iff_isQuantumBracelet_of_even o ∅ R v
    (fun n _ h => ⟨0, by
      rw [exponent_eq_zero_of_isProduct_of_loops o ∅ R (v ^ 2) (fun _ _ => inter_empty _) h]
      rfl⟩) x

/-- **At `v = 1` the basis is the set of the quantum bracelets at `q = 1`**, the products of
the bracelet factors in any order. -/
theorem quantumBraceletsBasis_one_eq :
    quantumBraceletsBasis o P R 1 =
      {x | ∃ μ : Set S →₀ ℕ, IsQuantumBracelet o P R ((1 : Rˣ) ^ 2) μ x} := by
  ext x
  exact exists_congr fun μ => isBraceletClass_one_iff_isQuantumBracelet o P R μ x

/-- **On the empty surface the basis is `{1}`**: the only simple diagram is the empty one. -/
theorem quantumBraceletsBasis_eq_singleton_of_isEmpty [IsEmpty S]
    (hE : Module.finrank ℝ E = 2) :
    quantumBraceletsBasis o P R v = {1} := by
  ext x
  rw [mem_singleton_iff, ← isBraceletClass_zero_iff o P R v 
    ⟨hE, P.toFinite, fun z _ => isEmptyElim z⟩ x]
  constructor
  · rintro ⟨μ, hμ⟩
    have h0 : μ = 0 := by
      rw [← Finsupp.support_eq_empty]
      refine Finset.eq_empty_of_forall_notMem fun C hC => ?_
      obtain ⟨z, -⟩ := (hμ.2.1.1 C hC).2.nonempty
      exact isEmptyElim z
    rwa [h0] at hμ
  · exact fun h => ⟨0, h⟩

end Members

/-! ### A real example: the torus -/

section Torus

open MullerBraceletSanity

/-- **A real example: the members of a loop of the torus.**  On the torus without marked points,
for every `n ≥ 1` the Chebyshev polynomial `T_n(⟨K⟩)` of the class of the vertical band `K` over
the loop `Circle × {1}` is a member of the quantum bracelets basis: it is the bracelet element
of the diagram of `n` parallel copies of the loop. -/
theorem chebyshev_mem_quantumBraceletsBasis_torus (R : Type*) [CommRing R] (v : Rˣ) {n : ℕ}
    (hn : n ≠ 0) :
    Polynomial.aeval (mk Surface.torusOrientation ∅ R (v ^ 2)
        (linkTangle ∅ Unit isBandFamily_torus_loop)) (Polynomial.Chebyshev.C R n) ∈
      quantumBraceletsBasis Surface.torusOrientation (∅ : Set (Circle × Circle)) R v :=
  ⟨Finsupp.single {p : Circle × Circle | p.2 = 1} n,
    (isBraceletClass_torusOrientation_loop_iff R v hn _).2 rfl⟩

/-- The class `⟨K⟩` of the loop is a member, and so is `⟨K⟩ ^ 2 - 2`, the bracelet element of
two parallel copies of the loop: the member is the Chebyshev polynomial `T_2(⟨K⟩)`, and not the
square `⟨K⟩ ^ 2` of the class. -/
theorem mk_mem_and_sq_sub_two_mem_quantumBraceletsBasis_torus (R : Type*) [CommRing R]
    (v : Rˣ) :
    mk Surface.torusOrientation ∅ R (v ^ 2) (linkTangle ∅ Unit isBandFamily_torus_loop) ∈
        quantumBraceletsBasis Surface.torusOrientation (∅ : Set (Circle × Circle)) R v ∧
      mk Surface.torusOrientation ∅ R (v ^ 2) (linkTangle ∅ Unit isBandFamily_torus_loop) ^ 2
          - 2 ∈
        quantumBraceletsBasis Surface.torusOrientation (∅ : Set (Circle × Circle)) R v := by
  have h1 := chebyshev_mem_quantumBraceletsBasis_torus R v one_ne_zero
  have h2 := chebyshev_mem_quantumBraceletsBasis_torus R v two_ne_zero
  rw [Nat.cast_one, Polynomial.Chebyshev.C_one, Polynomial.aeval_X] at h1
  rw [Nat.cast_ofNat, Polynomial.Chebyshev.C_two, map_sub, map_pow, Polynomial.aeval_X,
    map_ofNat] at h2
  exact ⟨h1, h2⟩

end Torus

/-! ### A real example: two arcs that end at one marked point -/

section TwoArcs

open HalfPlaneBand HalfPlaneCrossing MullerBraceletSanity

/-- **A real example: the member of two arcs that end at one marked point.**  In the half-plane
with the three marked points, the diagram of `j` copies of the near arc and `k` copies of the
far arc has the bracelet element `v ^ (j k) • b ^ k * a ^ j`, for the classes `a` of the near
arc and `b` of the far arc: the class of Muller of the diagram, which differs from the product
`b ^ k * a ^ j` by the power of the square root `v` of the parameter. -/
theorem smul_pow_mul_pow_mem_quantumBraceletsBasis (R : Type*) [CommRing R] (v : Rˣ) {j k : ℕ}
    (hj : j ≠ 0) (hk : k ≠ 0) :
    ((v ^ (j * k) : Rˣ) : R) • (
        mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
          (farArc pt_mem_threeMarks) ^ k *
        mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
          (nearArc pt_mem_threeMarks) ^ j) ∈
      quantumBraceletsBasis HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R v :=
  ⟨Finsupp.single nearCurve j + Finsupp.single farCurve k,
    (isBraceletClass_nearCurve_add_farCurve_iff R v hj hk _).2 rfl⟩

/-- The same member in the other order of the two arcs: `v ^ (-(j k)) • a ^ j * b ^ k`.  The
two orders give one element of the basis. -/
theorem smul_pow_mul_pow_mem_quantumBraceletsBasis' (R : Type*) [CommRing R] (v : Rˣ) {j k : ℕ}
    (hj : j ≠ 0) (hk : k ≠ 0) :
    (((v ^ (j * k))⁻¹ : Rˣ) : R) • (
        mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
          (nearArc pt_mem_threeMarks) ^ j *
        mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
          (farArc pt_mem_threeMarks) ^ k) ∈
      quantumBraceletsBasis HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R v :=
  ⟨Finsupp.single nearCurve j + Finsupp.single farCurve k,
    (isBraceletClass_nearCurve_add_farCurve_iff' R v hj hk _).2 rfl⟩

end TwoArcs

/-! ### Something that fails: the empty surface -/

section EmptySurface

/-- The empty surface: the empty type, as a manifold modelled on the half-plane. -/
def EmptySurface : Type := Empty

instance : TopologicalSpace EmptySurface := inferInstanceAs (TopologicalSpace Empty)

instance : IsEmpty EmptySurface := inferInstanceAs (IsEmpty Empty)

instance : T2Space EmptySurface := inferInstanceAs (T2Space Empty)

noncomputable instance : ChartedSpace (EuclideanHalfSpace 2) EmptySurface :=
  ChartedSpace.empty _ _

/-- The orientation of the empty surface. -/
noncomputable def emptyOrientation : Manifold.Orientation (𝓡∂ 2) EmptySurface :=
  ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- **Something that fails: `0` on the empty surface.**  Over a nontrivial ring with a unit `v`
such that `v ^ 2 + v ^ (-2) = 1`, the skein algebra of the empty surface is not zero, and `0`
is no member of its quantum bracelets basis, which is `{1}`. -/
theorem zero_notMem_quantumBraceletsBasis_emptySurface (R : Type*) [CommRing R] [Nontrivial R]
    (v : Rˣ) (hv : ((v ^ 2 : Rˣ) : R) + (((v ^ 2)⁻¹ : Rˣ) : R) = 1) :
    (0 : MullerSkein emptyOrientation (∅ : Set EmptySurface) R (v ^ 2)) ∉
      quantumBraceletsBasis emptyOrientation ∅ R v := by
  rw [quantumBraceletsBasis_eq_singleton_of_isEmpty emptyOrientation ∅ R v (by simp),
    mem_singleton_iff]
  exact (mk_ne_zero_of_hasSimpleEnds emptyOrientation ∅ hv
    (StatedTangle.hasSimpleEnds_of_forall_eq_empty fun _ => rfl)).symm

/-- The same with nothing assumed: over the ring `(ℤ/3)[i]` at `v = i`, where `q = -1`, the
element `0` is no member of the quantum bracelets basis of the empty surface. -/
theorem zero_notMem_quantumBraceletsBasis_emptySurface_gaussUnit :
    (0 : MullerSkein emptyOrientation (∅ : Set EmptySurface) (QuadraticAlgebra (ZMod 3) (-1) 0)
        (gaussUnit ^ 2)) ∉
      quantumBraceletsBasis emptyOrientation ∅ (QuadraticAlgebra (ZMod 3) (-1) 0) gaussUnit :=
  zero_notMem_quantumBraceletsBasis_emptySurface _ gaussUnit (by decide)

end EmptySurface

/-! ### The product of two members of a loop -/

section TorusProduct

open MullerBraceletSanity

/-- **The product of two members of a loop is a sum of two members.**  On the torus without
marked points, for `m > n` the elements `T_m(⟨K⟩)` and `T_n(⟨K⟩)` of the loop `Circle × {1}`,
which are members of the basis for `n ≥ 1`, have the product `T_(m + n)(⟨K⟩) + T_(m - n)(⟨K⟩)`,
a sum of two members of the basis with the coefficients `1`: the bracelets of a loop multiply
as the Chebyshev polynomials `T_k` do. -/
theorem chebyshev_mul_chebyshev_torus (R : Type*) [CommRing R] (v : Rˣ) {m n : ℕ}
    (hnm : n < m) :
    Polynomial.aeval (mk Surface.torusOrientation ∅ R (v ^ 2)
          (linkTangle ∅ Unit isBandFamily_torus_loop)) (Polynomial.Chebyshev.C R m) *
        Polynomial.aeval (mk Surface.torusOrientation ∅ R (v ^ 2)
          (linkTangle ∅ Unit isBandFamily_torus_loop)) (Polynomial.Chebyshev.C R n) =
      Polynomial.aeval (mk Surface.torusOrientation ∅ R (v ^ 2)
          (linkTangle ∅ Unit isBandFamily_torus_loop))
          (Polynomial.Chebyshev.C R ((m + n : ℕ) : ℤ)) +
        Polynomial.aeval (mk Surface.torusOrientation ∅ R (v ^ 2)
          (linkTangle ∅ Unit isBandFamily_torus_loop))
          (Polynomial.Chebyshev.C R ((m - n : ℕ) : ℤ)) ∧
    Polynomial.aeval (mk Surface.torusOrientation ∅ R (v ^ 2)
        (linkTangle ∅ Unit isBandFamily_torus_loop))
        (Polynomial.Chebyshev.C R ((m + n : ℕ) : ℤ)) ∈
      quantumBraceletsBasis Surface.torusOrientation (∅ : Set (Circle × Circle)) R v ∧
    Polynomial.aeval (mk Surface.torusOrientation ∅ R (v ^ 2)
        (linkTangle ∅ Unit isBandFamily_torus_loop))
        (Polynomial.Chebyshev.C R ((m - n : ℕ) : ℤ)) ∈
      quantumBraceletsBasis Surface.torusOrientation (∅ : Set (Circle × Circle)) R v := by
  refine ⟨?_, chebyshev_mem_quantumBraceletsBasis_torus R v (by omega),
    chebyshev_mem_quantumBraceletsBasis_torus R v (by omega)⟩
  rw [← map_mul, Polynomial.Chebyshev.C_mul_C, map_add, Nat.cast_add, Nat.cast_sub hnm.le]

end TorusProduct

/-! ### The change of the ground ring -/

section BaseChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) {R : Type*} [CommRing R] {R' : Type*} [CommRing R']

/-- **The basis does not depend on the ground ring.**  Let `f : R → R'` be a homomorphism of
commutative rings that sends the square root `v` of the parameter to `v'`.  The change of
coefficients of the skein algebra along `f`, which sends the class of a tangle over `R` to the
class of the same tangle over `R'`, sends every member of the quantum bracelets basis over `R`
at `v` to a member of the basis over `R'` at `v'`: the member of a diagram goes to the member
of the same diagram. -/
theorem baseChange_mem_quantumBraceletsBasis {v : Rˣ} {v' : R'ˣ} (f : R →+* R')
    (hv : f (v : R) = (v' : R')) :
    (∀ T : MarkedTangle I P, baseChange o P f (map_val_sq f hv) (mk o P R (v ^ 2) T) =
        mk o P R' (v' ^ 2) T) ∧
      ∀ x ∈ quantumBraceletsBasis o P R v,
        baseChange o P f (map_val_sq f hv) x ∈ quantumBraceletsBasis o P R' v' :=
  ⟨fun T => baseChange_mk o P f (map_val_sq f hv) T,
    fun _ ⟨μ, hμ⟩ => ⟨μ, hμ.baseChange o P f hv⟩⟩

end BaseChange

/-! ### No contractible piece -/

section Contractible

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A closed path that passes through no point twice, except that it ends where it starts, runs
once around a Jordan curve. -/
theorem isJordanCurve_range_of_closed_path {γ : unitInterval → X} (hγ : Continuous γ)
    (h01 : γ 0 = γ 1)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    Jordan.IsJordanCurve (range γ) := by
  set g : ℝ → X := fun t => γ (projIcc 0 1 zero_le_one t) with hg
  have hgc : Continuous g := hγ.comp continuous_projIcc
  have hg0 : g 0 = γ 0 := by
    simp only [hg, projIcc_left]
    rfl
  have hg1 : g 1 = γ 1 := by
    simp only [hg, projIcc_right]
    rfl
  have hgI : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → g s = g t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro s t hs ht h
    simp only [hg, projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht] at h
    rcases hinj _ _ h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl ⟨congrArg Subtype.val h, congrArg Subtype.val h'⟩)
    · exact Or.inr (Or.inr ⟨congrArg Subtype.val h, congrArg Subtype.val h'⟩)
  have hrange : range γ = g '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, by simp only [hg, projIcc_of_mem zero_le_one t.2]⟩
    · rintro ⟨t, -, rfl⟩
      exact mem_range_self _
  have h₁ : Jordan.IsArc (g '' Icc 0 (1 / 2)) (g 0) (g (1 / 2)) := by
    refine ⟨fun t => g (t / 2), (hgc.comp (continuous_id.div_const 2)).continuousOn, ?_, ?_,
      by simp, by simp⟩
    · intro s hs t ht h
      have hs' : s / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht' : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rcases hgI hs' ht' h with h | ⟨-, h⟩ | ⟨h, -⟩
      · linarith
      · linarith [ht.2]
      · linarith [hs.2]
    · ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨2 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          congrArg g (mul_div_cancel_left₀ t two_ne_zero)⟩
  have h₂ : Jordan.IsArc (g '' Icc (1 / 2) 1) (g (1 / 2)) (g 0) := by
    refine ⟨fun t => g ((1 + t) / 2),
      (hgc.comp ((continuous_const.add continuous_id).div_const 2)).continuousOn, ?_, ?_,
      by simp, ?_⟩
    · intro s hs t ht h
      have hs' : (1 + s) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht' : (1 + t) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rcases hgI hs' ht' h with h | ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · linarith [hs.1]
      · linarith [ht.1]
    · ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, congrArg g (by ring)⟩
    · have h : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
      change g ((1 + 1) / 2) = g 0
      rw [h, hg1, hg0, h01]
  have hint : g '' Icc 0 (1 / 2) ∩ g '' Icc (1 / 2) 1 = {g 0, g (1 / 2)} := by
    ext x
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, t, ht, hst⟩
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      rcases hgI hs' ht' hst.symm with h | ⟨h, -⟩ | ⟨h, -⟩
      · have h2 : s = 1 / 2 := by linarith [hs.2, ht.1]
        rw [h2]
        exact Or.inr rfl
      · rw [h]
        exact Or.inl rfl
      · linarith [hs.2]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, 1, ⟨by norm_num, le_rfl⟩,
          by rw [hg1, hg0, h01]⟩
      · exact ⟨⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩, 1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hJ := h₁.isJordanCurve_union h₂ hint
  rwa [← image_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num), ← hrange] at hJ

omit [T2Space X] in
/-- In a space that an embedding carries onto the closed unit disc of the plane, every Jordan
curve bounds a disc: its image bounds a disc of the plane, by the theorem of Schoenflies, and
this disc lies in the closed unit disc. -/
theorem exists_isDisk_of_range_eq_closedBall {e : X → ℂ} (he : Topology.IsEmbedding e)
    (hr : range e = Metric.closedBall 0 1) {J : Set X} (hJ : Jordan.IsJordanCurve J) :
    ∃ B, MarkedSurface.IsDisk B J := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  have hJ' : Jordan.IsJordanCurve (range (e ∘ γ)) :=
    ⟨e ∘ γ, he.continuous.comp hγ, he.injective.comp hinj, rfl⟩
  obtain ⟨f, hf, hfC, hfr⟩ :=
    Jordan.exists_isEmbedding_closedBall (he.continuous.comp hγ) (he.injective.comp hinj)
  have hle : ∀ w ∈ range (e ∘ γ), ‖w‖ ≤ 1 := by
    rintro _ ⟨u, rfl⟩
    exact mem_closedBall_zero_iff.1 (hr ▸ mem_range_self (γ u))
  have hsub : ∀ z, f z ∈ range e := by
    intro z
    rw [hr, mem_closedBall_zero_iff]
    have hz : f z ∈ Jordan.cell (range (e ∘ γ)) := hfr ▸ mem_range_self z
    rcases hz with hz | hz
    · exact (Surface.norm_lt_of_mem_inside hJ' hle hz).le
    · exact hle _ hz
  have heg : ∀ z, e (he.toHomeomorph.symm ⟨f z, hsub z⟩) = f z := fun z =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨f z, hsub z⟩)
  refine ⟨_, fun z => he.toHomeomorph.symm ⟨f z, hsub z⟩,
    he.toHomeomorph.symm.isEmbedding.comp (hf.codRestrict _ hsub), rfl, ?_⟩
  apply he.injective.image_injective
  rw [image_image]
  simp only [heg]
  rw [hfC, range_comp]

/-- If every Jordan curve of a Hausdorff space bounds a disc and there is at most one marked
point, then the only integer lamination is the empty one: a loop bounds a disc with no marked
point or with one marked point off the loop, and an arc is closed and bounds a disc whose only
marked point is its end point. -/
theorem eq_zero_of_isIntegerLamination_of_forall_isDisk {M : Set X} (hM : M.Subsingleton)
    (hdisk : ∀ J : Set X, Jordan.IsJordanCurve J → ∃ B, MarkedSurface.IsDisk B J)
    {μ : Set X →₀ ℕ} (hμ : MarkedSurface.IsIntegerLamination M μ) : μ = 0 := by
  rw [← Finsupp.support_eq_empty]
  refine Finset.eq_empty_of_forall_notMem fun C hC => ?_
  have hirr := (hμ.1 C hC).1
  rcases LaminationSanity.IsIntegerLamination.exists_circle_or_path hμ
    (Finsupp.mem_support_iff.1 hC) with ⟨hCM, γ, hγ, rfl⟩ | ⟨-, γ, hγ, rfl, h0, h1, -, hinj⟩
  · obtain ⟨B, hB⟩ := hdisk _ ⟨γ, hγ.continuous, hγ.injective, rfl⟩
    rcases (B ∩ M).eq_empty_or_nonempty with hBM | ⟨p, hp⟩
    · exact hirr.2.2.1 ∅ ⟨B, _, hB, (empty_union _).symm, inter_empty _, hBM, empty_inter _⟩
    · refine hirr.2.2.2.1 ∅ p ⟨B, _, hB, (empty_union _).symm, inter_empty _, ?_, ?_⟩
      · exact Subset.antisymm (fun q hq => hM hq.2 hp.2) (singleton_subset_iff.2 hp)
      · rw [singleton_inter_eq_empty]
        exact fun hpC => (eq_empty_iff_forall_notMem.1 hCM) p ⟨hpC, hp.2⟩
  · obtain ⟨B, hB⟩ := hdisk _ (isJordanCurve_range_of_closed_path hγ (hM h0 h1) hinj)
    have hsub : range γ ⊆ B := by
      obtain ⟨f, -, rfl, hfC⟩ := hB
      rw [← hfC]
      exact image_subset_range _ _
    refine hirr.2.2.2.2 ⟨B, range γ, ∅, γ 0, hB, isClosed_empty, (empty_union _).symm, by simp,
      ?_, mem_range_self 0⟩
    exact Subset.antisymm (fun q hq => hM hq.2 h0)
      (singleton_subset_iff.2 ⟨hsub (mem_range_self 0), h0⟩)

end Contractible

section ContractibleBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **No contractible piece.**  Let every simple closed curve of the surface bound a disc, and
let there be at most one marked point.  Then no loop and no arc is a curve of a simple diagram:
every loop is contractible, and every arc is a closed arc at the marked point that bounds a
disc.  So the only simple diagram is the empty one, and the quantum bracelets basis is `{1}`. -/
theorem quantumBraceletsBasis_eq_singleton_of_forall_isDisk (o : Manifold.Orientation I S)
    {P : Set S} (hPb : P ⊆ I.boundary S) (hP : P.Subsingleton)
    (hE : Module.finrank ℝ E = 2)
    (hdisk : ∀ J : Set S, Jordan.IsJordanCurve J → ∃ B, MarkedSurface.IsDisk B J)
    (R : Type*) [CommRing R] (v : Rˣ) : quantumBraceletsBasis o P R v = {1} := by
  ext x
  rw [mem_singleton_iff, ← isBraceletClass_zero_iff o P R v ⟨hE, hP.finite, hPb⟩ x]
  constructor
  · rintro ⟨μ, hμ⟩
    rwa [eq_zero_of_isIntegerLamination_of_forall_isDisk hP hdisk hμ.2.1] at hμ
  · exact fun h => ⟨0, h⟩

/-- **The plane.**  In the plane without marked points every simple loop bounds a disc, by the
theorem of Schoenflies: the quantum bracelets basis is `{1}`. -/
theorem quantumBraceletsBasis_plane_eq_singleton (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (R : Type*) [CommRing R] (v : Rˣ) : quantumBraceletsBasis o (∅ : Set ℂ) R v = {1} :=
  quantumBraceletsBasis_eq_singleton_of_forall_isDisk o (empty_subset _) subsingleton_empty
    Complex.finrank_real_complex (fun J hJ => by
      obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
      obtain ⟨f, hf, hfC, -⟩ := Jordan.exists_isEmbedding_closedBall hγ hinj
      exact ⟨range f, f, hf, rfl, hfC⟩) R v

/-- **Something that fails: `0` and `-1` in the plane.**  Over the ring `(ℤ/3)[i]` at `v = i`,
where `q = -1`, the skein algebra of the plane without marked points is not zero, and neither
`0` nor `-1` is a member of its quantum bracelets basis, which is `{1}`: the basis is not
closed under the multiplication by scalars. -/
theorem zero_notMem_and_neg_one_notMem_quantumBraceletsBasis_plane
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    (0 : MullerSkein o (∅ : Set ℂ) (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)) ∉
        quantumBraceletsBasis o ∅ (QuadraticAlgebra (ZMod 3) (-1) 0) gaussUnit ∧
      (-1 : MullerSkein o (∅ : Set ℂ) (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)) ∉
        quantumBraceletsBasis o ∅ (QuadraticAlgebra (ZMod 3) (-1) 0) gaussUnit := by
  have h10 : (1 : MullerSkein o (∅ : Set ℂ) (QuadraticAlgebra (ZMod 3) (-1) 0)
      (gaussUnit ^ 2)) ≠ 0 :=
    mk_ne_zero_of_hasSimpleEnds o ∅ (by decide)
      (StatedTangle.hasSimpleEnds_of_forall_eq_empty fun _ => rfl)
  rw [quantumBraceletsBasis_plane_eq_singleton, mem_singleton_iff, mem_singleton_iff]
  refine ⟨fun h => h10 h.symm, fun h => h10 ?_⟩
  have h3 : ((3 : ℕ) : QuadraticAlgebra (ZMod 3) (-1) 0) •
      (1 : MullerSkein o (∅ : Set ℂ) (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)) = 0 := by
    rw [show ((3 : ℕ) : QuadraticAlgebra (ZMod 3) (-1) 0) = 0 by decide, zero_smul]
  rw [Nat.cast_smul_eq_nsmul] at h3
  have h2 : (1 : MullerSkein o (∅ : Set ℂ) (QuadraticAlgebra (ZMod 3) (-1) 0)
      (gaussUnit ^ 2)) + 1 = 0 := by
    nth_rewrite 1 [← h]
    exact neg_add_cancel 1
  have e : (3 : ℕ) • (1 : MullerSkein o (∅ : Set ℂ) (QuadraticAlgebra (ZMod 3) (-1) 0)
      (gaussUnit ^ 2)) = (1 + 1) + 1 := by
    rw [succ_nsmul, succ_nsmul, one_nsmul]
  rw [e, h2, zero_add] at h3
  exact h3

/-- **A compact surface with a marked point on its boundary: the closed disc.**  On the closed
unit disc with at most one marked point, which lies on the boundary circle, every
loop is contractible and every arc is a closed arc at the marked point that bounds a disc: the
quantum bracelets basis is `{1}`. -/
theorem quantumBraceletsBasis_closedBall_eq_singleton {P : Set (Manifold.ClosedBall 2)}
    (hPb : P ⊆ (𝓡∂ 2).boundary (Manifold.ClosedBall 2)) (hP : P.Subsingleton) (R : Type*)
    [CommRing R] (v : Rˣ) :
    quantumBraceletsBasis (Manifold.ClosedBall.orientation 2) P R v = {1} := by
  have he : Topology.IsEmbedding (fun x : Manifold.ClosedBall 2 =>
      Complex.orthonormalBasisOneI.repr.symm x.val) :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isEmbedding.comp
      Manifold.ClosedBall.isEmbedding_val
  have hr : range (fun x : Manifold.ClosedBall 2 =>
      Complex.orthonormalBasisOneI.repr.symm x.val) = Metric.closedBall 0 1 := by
    ext w
    rw [mem_closedBall_zero_iff]
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearIsometryEquiv.norm_map]
      exact x.norm_val_le
    · intro hw
      refine ⟨Manifold.ClosedBall.mk (Complex.orthonormalBasisOneI.repr w) ?_, ?_⟩
      · rwa [LinearIsometryEquiv.norm_map]
      · simp
  exact quantumBraceletsBasis_eq_singleton_of_forall_isDisk _ hPb hP (by simp)
    (fun J hJ => exists_isDisk_of_range_eq_closedBall he hr hJ) R v

end ContractibleBasis

/-! ### The simple diagrams of the source -/

section SourceSetting

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- The interior of an embedded closed disc of a surface with boundary contains no point of the
boundary of the surface: it is an open set homeomorphic to the open unit disc of the plane, and
a point of the boundary has no such neighbourhood, by the invariance of domain. -/
theorem disjoint_diff_boundary_of_isDisk {B C : Set S} (hB : MarkedSurface.IsDisk B C) :
    Disjoint (B \ C) ((𝓡∂ 2).boundary S) := by
  have hopen : IsOpen (B \ C) :=
    hB.isOpen_diff_of_isMarkedSurface (I := 𝓡∂ 2) (M := (∅ : Set S))
      ⟨finrank_euclideanSpace_fin, finite_empty⟩
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  rw [disjoint_left]
  rintro _ ⟨⟨z, rfl⟩, hxC⟩ hxb
  have hz : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => hxC ⟨z, h, rfl⟩)
  have hg : Topology.IsOpenEmbedding
      (f ∘ Set.inclusion (Metric.ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))) := by
    refine ⟨hf.comp (Topology.IsEmbedding.inclusion _), ?_⟩
    have hr : range (f ∘ Set.inclusion (Metric.ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))) =
        range f \ f '' {z | ‖(z : ℂ)‖ = 1} := by
      ext y
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨⟨_, rfl⟩, ?_⟩
        rintro ⟨w', hw', hww'⟩
        have h1 : ‖(w' : ℂ)‖ = 1 := hw'
        rw [congrArg Subtype.val (hf.injective hww')] at h1
        exact absurd h1 (mem_ball_zero_iff.1 w.2).ne
      · rintro ⟨⟨w, rfl⟩, hw⟩
        exact ⟨⟨w, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 w.2)
          fun h => hw ⟨w, h, rfl⟩)⟩, rfl⟩
    rw [hr]
    exact hopen
  have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩
  have hval : Topology.IsOpenEmbedding (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  let Ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) :=
    (hg.toOpenPartialHomeomorph _).symm.trans ((hval.toOpenPartialHomeomorph _).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph)
  have hx : f z ∈ Ψ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, by simp⟩
    rw [OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨⟨z, hz⟩, rfl⟩
  have h := TopManifold.notMem_boundary_of_mem_source Ψ hx
  rw [TopManifold.boundary_eq_modelBoundary] at h
  exact h hxb

/-- **The simple diagrams of the source.**  Let `S` be a surface with boundary, and let the
marked points `P` lie on the boundary of `S`: the setting of the source, where moreover `S` is
compact and `P` is finite.  Then every member of the quantum bracelets basis is the bracelet
element of a diagram, given by its lamination `μ`, such that

* each curve is a simple loop off the marked points that bounds no disc (the closed components
  of the source, none of them contractible), or a simple arc between marked points that is not
  a closed arc at one marked point that bounds a disc (the arcs of the source, none of them
  contractible);
* two different curves meet at most in marked points, and are not isotopic. -/
theorem exists_simpleDiagram_of_mem_quantumBraceletsBasis (o : Manifold.Orientation (𝓡∂ 2) S)
    {P : Set S} (hP : P ⊆ (𝓡∂ 2).boundary S) (R : Type*) [CommRing R] (v : Rˣ)
    {x : MullerSkein o P R (v ^ 2)} (hx : x ∈ quantumBraceletsBasis o P R v) :
    ∃ μ : Set S →₀ ℕ, IsBraceletClass o P R v μ x ∧
      (∀ C ∈ μ.support,
        (C ∩ P = ∅ ∧ (∃ γ : Circle → S, Topology.IsEmbedding γ ∧ range γ = C) ∧
            ∀ B, ¬ MarkedSurface.IsDisk B C) ∨
          ∃ γ : unitInterval → S, Continuous γ ∧ range γ = C ∧ γ 0 ∈ P ∧ γ 1 ∈ P ∧
            (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ P) ∧
            (∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
            ¬ (γ 0 = γ 1 ∧ ∃ B, MarkedSurface.IsDisk B C)) ∧
      ∀ C ∈ μ.support, ∀ C' ∈ μ.support, C ≠ C' →
        C ∩ C' ⊆ P ∧ ¬ MarkedSurface.AmbientIsotopic P C C' := by
  obtain ⟨μ, hμ⟩ := hx
  refine ⟨μ, hμ, fun C hC => ?_, hμ.2.1.2⟩
  have hirr := (hμ.2.1.1 C hC).1
  rcases LaminationSanity.IsIntegerLamination.exists_circle_or_path hμ.2.1
    (Finsupp.mem_support_iff.1 hC) with ⟨hCP, hγ⟩ | ⟨-, γ, hγ, rfl, h0, h1, hmid, hinj⟩
  · refine Or.inl ⟨hCP, hγ, fun B hB => hirr.2.2.1 ∅ ⟨B, C, hB, (empty_union _).symm,
      inter_empty _, ?_, empty_inter _⟩⟩
    refine eq_empty_of_forall_notMem fun p hp => ?_
    by_cases hpC : p ∈ C
    · exact (eq_empty_iff_forall_notMem.1 hCP) p ⟨hpC, hp.2⟩
    · exact (disjoint_left.1 (disjoint_diff_boundary_of_isDisk hB)) ⟨hp.1, hpC⟩ (hP hp.2)
  · refine Or.inr ⟨γ, hγ, rfl, h0, h1, hmid, hinj, ?_⟩
    rintro ⟨h01, B, hB⟩
    refine hirr.2.2.2.2 ⟨B, range γ, ∅, γ 0, hB, isClosed_empty, (empty_union _).symm, by simp,
      ?_, mem_range_self 0⟩
    have hsub : range γ ⊆ B := by
      obtain ⟨f, -, rfl, hfC⟩ := hB
      rw [← hfC]
      exact image_subset_range _ _
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hsub (mem_range_self 0), h0⟩)
    rintro p ⟨hpB, hpP⟩
    by_cases hpC : p ∈ range γ
    · obtain ⟨t, rfl⟩ := hpC
      by_cases ht0 : t = 0
      · rw [ht0]; rfl
      · by_cases ht1 : t = 1
        · rw [ht1, ← h01]; rfl
        · exact absurd hpP (hmid t ht0 ht1)
    · exact absurd (hP hpP) (disjoint_left.1 (disjoint_diff_boundary_of_isDisk hB) ⟨hpB, hpC⟩)

end SourceSetting

/-! ### The basis of the torus does not collapse -/

section TorusNonCollapse

open MullerBraceletSanity

/-- **The members of a loop do not collapse.**  Over the ring `(ℤ/3)[i]` at `v = i`, where
`q = -1`, the member `⟨K⟩ ^ 2 - 2` of two copies of the loop `Circle × {1}` of the torus is
neither the unit, the member of the empty diagram, nor the class `⟨K⟩`, the member of one copy
of the loop: the basis of the torus is not `{1}`, unlike the basis of the plane. -/
theorem sq_sub_two_ne_one_and_ne_mk_torus :
    mk Surface.torusOrientation ∅ (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)
          (linkTangle ∅ Unit isBandFamily_torus_loop) ^ 2 - 2 ≠ 1 ∧
      mk Surface.torusOrientation ∅ (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)
          (linkTangle ∅ Unit isBandFamily_torus_loop) ^ 2 - 2 ≠
        mk Surface.torusOrientation ∅ (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)
          (linkTangle ∅ Unit isBandFamily_torus_loop) := by
  have hq : ((gaussUnit ^ 2 : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ) :
      QuadraticAlgebra (ZMod 3) (-1) 0) +
      (((gaussUnit ^ 2)⁻¹ : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ) :
        QuadraticAlgebra (ZMod 3) (-1) 0) = 1 := by decide
  have hε : ∀ T : StatedTangle ((𝓡 1).prod (𝓡 1)) (∅ : Set (Circle × Circle)) Unit,
      simpleEndsFunctional Surface.torusOrientation ∅ hq
        (mk Surface.torusOrientation ∅ (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2) T) =
        1 := fun T => by
    rw [simpleEndsFunctional_mk, if_pos (StatedTangle.hasSimpleEnds_of_forall_eq_empty
      (T.ends_eq_empty_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint))]
  have h1 : simpleEndsFunctional Surface.torusOrientation ∅ hq
      (1 : MullerSkein Surface.torusOrientation (∅ : Set (Circle × Circle))
        (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)) = 1 := by
    rw [one_def, hε]
  have h2 : simpleEndsFunctional Surface.torusOrientation ∅ hq
      (mk Surface.torusOrientation ∅ (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)
        (linkTangle ∅ Unit isBandFamily_torus_loop) ^ 2 - 2) = -1 := by
    rw [pow_two (mk Surface.torusOrientation ∅ (QuadraticAlgebra (ZMod 3) (-1) 0)
      (gaussUnit ^ 2) (linkTangle ∅ Unit isBandFamily_torus_loop)), mk_mul_mk, map_sub, hε,
      show (2 : MullerSkein Surface.torusOrientation (∅ : Set (Circle × Circle))
        (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2)) = 1 + 1 from
        one_add_one_eq_two.symm, map_add, h1]
    norm_num
  have hne : (-1 : QuadraticAlgebra (ZMod 3) (-1) 0) ≠ 1 := by decide
  constructor
  · intro h
    rw [h, h1] at h2
    exact hne h2.symm
  · intro h
    rw [h, hε] at h2
    exact hne h2.symm

/-- **The basis of the torus has more than one member**: over `(ℤ/3)[i]` at `v = i` the unit
and the member `⟨K⟩ ^ 2 - 2` of two copies of the loop are two different members. -/
theorem not_subsingleton_quantumBraceletsBasis_torus :
    ¬ (quantumBraceletsBasis Surface.torusOrientation (∅ : Set (Circle × Circle))
      (QuadraticAlgebra (ZMod 3) (-1) 0) gaussUnit).Subsingleton := fun h =>
  sq_sub_two_ne_one_and_ne_mk_torus.1
    (h (mk_mem_and_sq_sub_two_mem_quantumBraceletsBasis_torus _ gaussUnit).2
      (one_mem_quantumBraceletsBasis _ _ _ gaussUnit ⟨by simp, finite_empty, empty_subset _⟩))

end TorusNonCollapse

end QuantumBraceletsBasisSanity
