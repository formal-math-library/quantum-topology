/-
Tests for the monomials in a family of compatible arcs of a marked surface.
-/
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.MarkedSurface.HalfPlaneArcClasses
import Canon.Skein.Muller.ArcMonomial
import Canon.Skein.Muller.QuantumBracelet.Sanity

/-!
# Tests for the monomials in a family of arcs

Monomials in a family of arcs (`Skein.MullerSkein.IsArcMonomial`).

* Properties: a family of arcs with exponents has at most one monomial; the monomial with all
  the exponents `0` is `1`; the labelling of the arcs does not matter; the empty family has the
  one monomial `1`; the monomials in a part of a family of arcs are the monomials in the whole
  family in which the other arcs have the exponent `0`, so that the monomials in a family
  contained in a triangulation are monomials in the triangulation.
* A real example: the near arc and the far arc of the half-plane with three marked points, which
  end at one marked point, where the near arc lies clockwise of the far arc.  With the classes
  `a` of the near arc and `b` of the far arc, the monomial of exponent `(j, k)` is
  `v ^ (j k) • b ^ k * a ^ j = v ^ (-(j k)) • a ^ j * b ^ k`, for all `j, k ≥ 0`: the normalised
  product of Muller, with `Λ = 1`.  The monomials multiply by the rule
  `[Δ^α] [Δ^β] = v ^ Λ(α, β) • [Δ^(α + β)]` and commute up to `q ^ Λ(α, β)`, where
  `Λ((j, k), (j', k')) = j k' - k j'`.  The near arc alone is a family of one arc, with the
  monomials `a ^ j`, and an arc with the exponent `0` does not enter a monomial.
* A real example with three arcs: the near arc, the far arc and the bottom arc join the three
  marked points of the half-plane in pairs.  They are a triangulation, a family of arcs that is
  contained in no larger one.  Its monomials of exponent `(j, k, 0)` are the monomials of exponent
  `(j, k)` in the near arc and the far arc.
* Things that fail: over `(ℤ/3)[i]` at `v = i`, the product `b * a`, without the power of `v`;
  a family that lists an arc twice; a marked point alone; the far arc together with an arc that
  crosses it; the near arc together with an arc isotopic to it; a loop of the torus, which is
  a simple multicurve but no arc.
-/

namespace ArcMonomialSanity

open scoped Manifold ContDiff
open Set Skein MullerSkein

/-! ### General properties -/

section General

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {P : Set S}
  (MS : Skein.MarkedSurface S P) (R : Type*) [CommRing R] (v : Rˣ) {ι : Type*} [Fintype ι]

/-- **A family of arcs with exponents has at most one monomial**: no multicurve, no order of the
arcs and no heights of their ends are chosen. -/
theorem isArcMonomial_unique {x : ι → Set S} {α : ι → ℕ}
    {m m' : MullerSkein MS.orientation P R (v ^ 2)} (h : IsArcMonomial MS R v x α m)
    (h' : IsArcMonomial MS R v x α m') : m = m' :=
  QuantumBraceletSanity.isBraceletClass_unique MS.orientation P R v h.2.2.2 h'.2.2.2

/-- **The monomial with all the exponents `0`** of a family of arcs that has a monomial at all
is the unit, and only the unit: `[Δ^0] = 1`. -/
theorem isArcMonomial_zero_iff {x : ι → Set S} {α : ι → ℕ}
    {m : MullerSkein MS.orientation P R (v ^ 2)} (h : IsArcMonomial MS R v x α m)
    (m' : MullerSkein MS.orientation P R (v ^ 2)) :
    IsArcMonomial MS R v x (fun _ => 0) m' ↔ m' = 1 := by
  unfold IsArcMonomial
  simp only [Finsupp.single_zero, Finset.sum_const_zero]
  rw [QuantumBraceletSanity.isBraceletClass_zero_iff MS.orientation P R v
    ⟨by simp, MS.finite, MS.subset_boundary⟩]
  exact ⟨fun h' => h'.2.2.2, fun h' => ⟨h.1, h.2.1, h.2.2.1, h'⟩⟩

/-- **The labelling of the arcs does not matter**: the monomial of the family relabelled along a
bijection of the index types, with the exponents relabelled in the same way, is the same
element. -/
theorem isArcMonomial_comp_equiv {κ : Type*} [Fintype κ] (σ : κ ≃ ι) (x : ι → Set S)
    (α : ι → ℕ) (m : MullerSkein MS.orientation P R (v ^ 2)) :
    IsArcMonomial MS R v (x ∘ σ) (α ∘ σ) m ↔ IsArcMonomial MS R v x α m := by
  unfold IsArcMonomial
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ fun i => Finsupp.single (x i) 1,
    Equiv.sum_comp σ fun i => Finsupp.single (x i) (α i)]
  exact and_congr (Equiv.injective_comp σ x) (and_congr_left fun _ =>
    σ.forall_congr_right (q := fun i => (x i ∩ P).Nonempty))

/-- **The empty family of arcs** has the one monomial `1`. -/
theorem isArcMonomial_of_isEmpty [IsEmpty ι] (x : ι → Set S) (α : ι → ℕ)
    (m : MullerSkein MS.orientation P R (v ^ 2)) : IsArcMonomial MS R v x α m ↔ m = 1 := by
  unfold IsArcMonomial
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  rw [QuantumBraceletSanity.isBraceletClass_zero_iff MS.orientation P R v
    ⟨by simp, MS.finite, MS.subset_boundary⟩]
  exact ⟨fun h => h.2.2.2, fun h => ⟨fun i => isEmptyElim i, fun i => isEmptyElim i,
    LaminationSanity.isIntegerLamination_zero P, h⟩⟩

/-- **The monomials in a part of a family of arcs** are the monomials in the whole family in
which the other arcs have the exponent `0`.  So the monomials in a family of arcs that is
contained in a triangulation are monomials in the triangulation. -/
theorem isArcMonomial_comp_embedding_iff {κ : Type*} [Fintype κ] (f : ι ↪ κ) {x : κ → Set S}
    {β : κ → ℕ} {m₀ : MullerSkein MS.orientation P R (v ^ 2)} (h₀ : IsArcMonomial MS R v x β m₀)
    (α : ι → ℕ) (m : MullerSkein MS.orientation P R (v ^ 2)) :
    IsArcMonomial MS R v (x ∘ f) α m ↔ IsArcMonomial MS R v x (Function.extend f α 0) m := by
  classical
  have hsum : ∑ i, Finsupp.single (x (f i)) (α i) =
      ∑ k, Finsupp.single (x k) (Function.extend f α 0 k) :=
    Fintype.sum_of_injective f f.injective _ _
      (fun k hk => by rw [Function.extend_apply' _ _ _ hk, Pi.zero_apply, Finsupp.single_zero])
      (fun i => by rw [f.injective.extend_apply])
  have hlam : MarkedSurface.IsIntegerLamination P (∑ i, Finsupp.single (x (f i)) 1) := by
    have hsub : (∑ i, Finsupp.single (x (f i)) 1 : Set S →₀ ℕ).support ⊆
        (∑ k, Finsupp.single (x k) 1 : Set S →₀ ℕ).support := by
      intro C hC
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hC)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hi), Finsupp.mem_support_iff,
        Finsupp.finsetSum_apply]
      exact ((Finset.single_le_sum (f := fun k => (Finsupp.single (x k) 1 : Set S →₀ ℕ)
        (x (f i))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (f i))).trans_lt'
          (by simp)).ne'
    exact ⟨fun C hC => h₀.2.2.1.1 C (hsub hC),
      fun C hC C' hC' => h₀.2.2.1.2 C (hsub hC) C' (hsub hC')⟩
  unfold IsArcMonomial
  simp only [Function.comp_apply]
  rw [hsum]
  exact ⟨fun h => ⟨h₀.1, h₀.2.1, h₀.2.2.1, h.2.2.2⟩,
    fun h => ⟨h₀.1.comp f.injective, fun i => h₀.2.1 (f i), hlam, h.2.2.2⟩⟩

end General

/-! ### The class of a single arc -/

section SingleArc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (v : Rˣ)

/-- **The class of an arc whose two ends do not meet**: let the arc `C` with a weight `k ≥ 1` be
an integer lamination, let `T₀` be a vertical band over it, and let every vertical band over
`C` have the class of `T₀` and the exponent `0` of its two ends.  Then the class of Muller of
the arc with the weight `k` is the `k`-th power of the class of `T₀`, with no power of `v`. -/
theorem isBraceletClass_single_arc_iff
    (hPS : Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S) {C : Set S}
    (hC : ¬ C ∩ P = ∅) {k : ℕ} (hk : k ≠ 0)
    (hlam : MarkedSurface.IsIntegerLamination P (Finsupp.single C k)) {T₀ : MarkedTangle I P}
    {γ₀ : ℝ → S} {η₀ : ℝ → ℝ} {r₀ : ℝ} (hγ₀ : γ₀ '' Icc 0 1 = C)
    (hT₀ : IsQuantumBracelet.IsBandOver T₀ γ₀ η₀ r₀)
    (hall : ∀ (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) (T : MarkedTangle I P), γ '' Icc 0 1 = C →
      IsQuantumBracelet.IsBandOver T γ η r →
        IsQuantumBracelet.selfExponent o P γ η = 0 ∧ mk o P R (v ^ 2) T = mk o P R (v ^ 2) T₀)
    (x : MullerSkein o P R (v ^ 2)) :
    IsBraceletClass o P R v (Finsupp.single C k) x ↔ x = mk o P R (v ^ 2) T₀ ^ k := by
  have hp : IsQuantumBracelet.IsProduct o P R (v ^ 2) (Finsupp.single C k) 0
      (mk o P R (v ^ 2) T₀ ^ k) :=
    (QuantumBraceletSanity.isProduct_single_iff o P R (v ^ 2) hk _ _).2
      ⟨γ₀, η₀, r₀, T₀, hγ₀, hT₀, by rw [(hall γ₀ η₀ r₀ T₀ hγ₀ hT₀).1, mul_zero],
        by rw [if_neg hC]⟩
  constructor
  · rintro ⟨-, -, -, h⟩
    rw [h 0 _ hp, zpow_zero, Units.val_one, one_smul]
  · rintro rfl
    refine ⟨hPS, hlam, ⟨_, _, hp⟩, fun n y hy => ?_⟩
    obtain ⟨γ, η, r, T, hγ, hT, rfl, rfl⟩ :=
      (QuantumBraceletSanity.isProduct_single_iff o P R (v ^ 2) hk n y).1 hy
    rw [if_neg hC, (hall γ η r T hγ hT).1, (hall γ η r T hγ hT).2, mul_zero, zpow_zero,
      Units.val_one, one_smul]

end SingleArc

/-! ### The near arc and the far arc of the half-plane with three marked points -/

section TwoArcs

open HalfPlaneBand HalfPlaneCrossing MullerBraceletSanity QuantumBraceletSanity

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology

/-- The half-plane has three marked points: the set of the marked points is finite. -/
theorem finite_threeMarks : MullerSanity.threeMarks.Finite := by
  refine Set.Finite.subset (s := {pt 0 (-10), pt 0 (-8), pt 0 9}) (Set.toFinite _) fun x hx => ?_
  rw [eq_pt x, hx.1]
  rcases hx.2 with h | h | h <;> simp [h]

/-- The closed half-plane with its standard orientation and the three marked points `(0, -10)`,
`(0, -8)`, `(0, 9)` of its boundary line, as a marked surface. -/
noncomputable abbrev threeMarkedHalfPlane :
    Skein.MarkedSurface (EuclideanHalfSpace 2) MullerSanity.threeMarks :=
  ⟨HalfPlaneBand.halfPlaneOrientation, finite_threeMarks, threeMarks_subset_boundary⟩

/-- The near arc and the far arc, each alone with a positive weight, are integer laminations of
the half-plane with the three marked points. -/
theorem isIntegerLamination_single_nearCurve {k : ℕ} (hk : k ≠ 0) :
    MarkedSurface.IsIntegerLamination MullerSanity.threeMarks (Finsupp.single nearCurve k) ∧
      MarkedSurface.IsIntegerLamination MullerSanity.threeMarks (Finsupp.single farCurve k) :=
  have h := (LaminationSanity.isIntegerLamination_pair_iff nearCurve_ne_farCurve one_ne_zero
    one_ne_zero).1 (isIntegerLamination_nearCurve_add_farCurve one_ne_zero one_ne_zero)
  ⟨(LaminationSanity.isIntegerLamination_single_iff hk).2 h.1,
    (LaminationSanity.isIntegerLamination_single_iff hk).2 h.2.1⟩

/-- **The class of the near arc and the far arc with any weights**, zero or not: in the
half-plane with the three marked points, the near arc with weight `j` and the far arc with
weight `k` have the class of Muller `v ^ (j k) • b ^ k * a ^ j`, for the classes `a` of the near
arc and `b` of the far arc. -/
theorem isBraceletClass_nearCurve_add_farCurve_iff (R : Type*) [CommRing R] (v : Rˣ) (j k : ℕ)
    (x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    IsBraceletClass HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R v
        (Finsupp.single nearCurve j + Finsupp.single farCurve k) x ↔
      x = ((v ^ (j * k) : Rˣ) : R) • (
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (farArc pt_mem_threeMarks) ^ k *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (nearArc pt_mem_threeMarks) ^ j) := by
  have hn : ¬ nearCurve ∩ MullerSanity.threeMarks = ∅ :=
    nonempty_iff_ne_empty.1 ⟨_, pt_nine_mem_nearCurve, pt_mem_threeMarks.2.1⟩
  have hf : ¬ farCurve ∩ MullerSanity.threeMarks = ∅ :=
    nonempty_iff_ne_empty.1 ⟨_, pt_nine_mem_farCurve, pt_mem_threeMarks.2.1⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj <;> rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Finsupp.single_zero, Finsupp.single_zero, add_zero,
      QuantumBraceletSanity.isBraceletClass_zero_iff _ _ R v
      surfaceSetting_threeMarks]
    simp
  · rw [Finsupp.single_zero, zero_add, isBraceletClass_single_arc_iff _ _ R v
      surfaceSetting_threeMarks hf hk.ne'
      (isIntegerLamination_single_nearCurve hk.ne').2 rfl isBandOver_farArc
      fun γ η r T hγ hT => ⟨(exponent_nearCurve_farCurve (γ := nearParam) rfl
        isBandOver_nearArc hγ hT).2.2.2, (mk_eq_of_isBandOver_nearCurve R (v ^ 2) hT).2 hγ⟩]
    simp
  · rw [Finsupp.single_zero, add_zero, isBraceletClass_single_arc_iff _ _ R v
      surfaceSetting_threeMarks hn hj.ne'
      (isIntegerLamination_single_nearCurve hj.ne').1 rfl isBandOver_nearArc
      fun γ η r T hγ hT => ⟨(exponent_nearCurve_farCurve (γ' := farParam) hγ hT rfl
        isBandOver_farArc).2.2.1, (mk_eq_of_isBandOver_nearCurve R (v ^ 2) hT).1 hγ⟩]
    simp
  · exact QuantumBraceletSanity.isBraceletClass_nearCurve_add_farCurve_iff R v hj.ne' hk.ne' x

/-- **A real example: the monomials in two arcs that end at one marked point.**  In the
half-plane with the three marked points `(0, -10)`, `(0, -8)`, `(0, 9)`, the near arc, from
`(0, -8)` to `(0, 9)`, and the far arc, from `(0, -10)` to `(0, 9)`, are a family of two arcs.
For all exponents `j, k ≥ 0` the family has exactly one monomial of exponent `(j, k)`, the
element `v ^ (j k) • b ^ k * a ^ j`, for the classes `a` of the near arc and `b` of the far
arc. -/
theorem isArcMonomial_near_far_iff (R : Type*) [CommRing R] (v : Rˣ) (j k : ℕ)
    (m : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve] ![j, k] m ↔
      m = ((v ^ (j * k) : Rˣ) : R) • (
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (farArc pt_mem_threeMarks) ^ k *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (nearArc pt_mem_threeMarks) ^ j) := by
  have hinj : Function.Injective ![nearCurve, farCurve] := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab nearCurve_ne_farCurve
    · exact absurd hab.symm nearCurve_ne_farCurve
    · rfl
  have harc : ∀ i, (![nearCurve, farCurve] i ∩ MullerSanity.threeMarks).Nonempty := by
    intro i
    fin_cases i
    · exact ⟨_, pt_nine_mem_nearCurve, pt_mem_threeMarks.2.1⟩
    · exact ⟨_, pt_nine_mem_farCurve, pt_mem_threeMarks.2.1⟩
  unfold IsArcMonomial
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [isBraceletClass_nearCurve_add_farCurve_iff]
  exact ⟨fun h => h.2.2.2, fun h => ⟨hinj, harc,
    isIntegerLamination_nearCurve_add_farCurve one_ne_zero one_ne_zero, h⟩⟩

/-- **The monomial as a normalised product of powers** (Muller, Proposition 6.4): the monomial
of exponent `(j, k)` in the near arc and the far arc is `v ^ (-(j k)) • a ^ j * b ^ k`, the
product of the powers of the two arcs in the order of their labels, times `v` to the power
`-Λ j k`, where `Λ = 1` because the near arc lies clockwise of the far arc at their common
marked point. -/
theorem isArcMonomial_near_far_iff' (R : Type*) [CommRing R] (v : Rˣ) (j k : ℕ)
    (m : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve] ![j, k] m ↔
      m = (((v ^ (j * k))⁻¹ : Rˣ) : R) • (
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (nearArc pt_mem_threeMarks) ^ j *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (farArc pt_mem_threeMarks) ^ k) := by
  rw [isArcMonomial_near_far_iff, EndOrder.pow_mul_pow_eq_smul
    (mk_nearArc_mul_mk_farArc pt_mem_threeMarks countable_threeMarks R (v ^ 2)) j k, smul_smul,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  have h : (v ^ (j * k))⁻¹ * (v ^ 2) ^ (j * k) = v ^ (j * k) := by
    rw [← pow_mul, two_mul, pow_add, inv_mul_cancel_left]
  rw [h]

/-- **The multiplication rule for monomials** (Muller, Proposition 6.4),
`[Δ^α] [Δ^β] = q ^ (Λ(α, β) / 2) [Δ^(α + β)]`, for the near arc and the far arc: the product of
the monomials of exponents `(j, k)` and `(j', k')` is `v ^ (j k' - k j')` times the monomial of
exponent `(j + j', k + k')`. -/
theorem isArcMonomial_near_far_mul (R : Type*) [CommRing R] (v : Rˣ) {j k j' k' : ℕ}
    {m₁ m₂ m₃ : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)}
    (h₁ : IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve] ![j, k] m₁)
    (h₂ : IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve] ![j', k'] m₂)
    (h₃ : IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve] ![j + j', k + k']
      m₃) :
    m₁ * m₂ = ((v ^ ((j : ℤ) * k' - k * j') : Rˣ) : R) • m₃ := by
  rw [isArcMonomial_near_far_iff] at h₁ h₂ h₃
  subst h₁ h₂ h₃
  have hu : v ^ (j * k) * v ^ (j' * k') * (v ^ 2) ^ (j * k') =
      v ^ ((j : ℤ) * k' - k * j') * v ^ ((j + j') * (k + k')) := by
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  have hc := EndOrder.pow_mul_pow_eq_smul
    (mk_nearArc_mul_mk_farArc pt_mem_threeMarks countable_threeMarks R (v ^ 2)) j k'
  generalize mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
    (nearArc pt_mem_threeMarks) = a at hc ⊢
  generalize mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
    (farArc pt_mem_threeMarks) = b at hc ⊢
  have e : b ^ k * a ^ j * (b ^ k' * a ^ j') =
      ((v ^ 2 : Rˣ) : R) ^ (j * k') • (b ^ (k + k') * a ^ (j + j')) := by
    rw [mul_assoc, ← mul_assoc (a ^ j), hc, smul_mul_assoc, mul_smul_comm, pow_add, pow_add]
    simp only [mul_assoc]
  rw [smul_mul_smul_comm, e, smul_smul, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← Units.val_mul, ← Units.val_mul, hu]

/-- **Monomials commute up to a power of `q`** (Muller, Proposition 6.4),
`[Δ^α] [Δ^β] = q ^ Λ(α, β) [Δ^β] [Δ^α]`, for the near arc and the far arc: the monomials of
exponents `(j, k)` and `(j', k')` commute up to `q ^ (j k' - k j')`, with `q = v ^ 2`. -/
theorem isArcMonomial_near_far_mul_comm (R : Type*) [CommRing R] (v : Rˣ) {j k j' k' : ℕ}
    {m₁ m₂ : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)}
    (h₁ : IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve] ![j, k] m₁)
    (h₂ : IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve] ![j', k'] m₂) :
    m₁ * m₂ = (((v ^ 2) ^ ((j : ℤ) * k' - k * j') : Rˣ) : R) • (m₂ * m₁) := by
  obtain ⟨m₃, h₃⟩ : ∃ m₃, IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve]
      ![j + j', k + k'] m₃ :=
    ⟨_, (isArcMonomial_near_far_iff R v (j + j') (k + k') _).2 rfl⟩
  have h₃' := h₃
  rw [add_comm j j', add_comm k k'] at h₃'
  rw [isArcMonomial_near_far_mul R v h₁ h₂ h₃, isArcMonomial_near_far_mul R v h₂ h₁ h₃',
    smul_smul, ← Units.val_mul]
  congr 2
  rw [← zpow_natCast v 2, ← zpow_mul, ← zpow_add]
  congr 1
  push_cast
  ring

/-- **A real example with one arc**: the near arc alone is a family of one arc, and its monomial
of exponent `j` is the `j`-th power `a ^ j` of the class of the near arc. -/
theorem isArcMonomial_near_iff (R : Type*) [CommRing R] (v : Rˣ) (j : ℕ)
    (m : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    IsArcMonomial threeMarkedHalfPlane R v ![nearCurve] ![j] m ↔
      m = mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
        (nearArc pt_mem_threeMarks) ^ j := by
  have h := isBraceletClass_nearCurve_add_farCurve_iff R v j 0 m
  rw [Finsupp.single_zero, add_zero, mul_zero, pow_zero, Units.val_one, one_smul, pow_zero,
    one_mul] at h
  unfold IsArcMonomial
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_fin_one]
  rw [h]
  exact ⟨fun h => h.2.2.2, fun h => ⟨Function.injective_of_subsingleton _,
    fun _ => ⟨_, pt_nine_mem_nearCurve, pt_mem_threeMarks.2.1⟩,
    (isIntegerLamination_single_nearCurve one_ne_zero).1, h⟩⟩

/-- **An arc with the exponent `0` does not enter**: the monomial of exponent `(j, 0)` in the
near arc and the far arc is the monomial of exponent `j` in the near arc alone. -/
theorem isArcMonomial_near_far_zero_iff (R : Type*) [CommRing R] (v : Rˣ) (j : ℕ)
    (m : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve] ![j, 0] m ↔
      IsArcMonomial threeMarkedHalfPlane R v ![nearCurve] ![j] m := by
  rw [isArcMonomial_near_far_iff, isArcMonomial_near_iff, mul_zero, pow_zero, Units.val_one,
    one_smul, pow_zero, one_mul]

/-- **Something that fails: the wrong power of `v`.**  Over the ring `(ℤ/3)[i]` at `v = i`,
where `q = -1`, the product `b * a` of the classes of the far arc and the near arc is not the
monomial of exponent `(1, 1)` in the two arcs: the monomial is `i • b * a`. -/
theorem not_isArcMonomial_mk_farArc_mul_mk_nearArc :
    ¬ IsArcMonomial threeMarkedHalfPlane (QuadraticAlgebra (ZMod 3) (-1) 0) gaussUnit
      ![nearCurve, farCurve] ![1, 1] (
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
            (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2) (farArc pt_mem_threeMarks) *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks
            (QuadraticAlgebra (ZMod 3) (-1) 0) (gaussUnit ^ 2) (nearArc pt_mem_threeMarks)) := by
  intro h
  have h' := h.2.2.2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h'
  exact not_isBraceletClass_mk_farArc_mul_mk_nearArc h'

/-- **Something that fails: a family that lists an arc twice.**  The near arc, listed under two
labels, is no family of arcs, whatever the exponents: it has no monomial. -/
theorem not_isArcMonomial_repeated (R : Type*) [CommRing R] (v : Rˣ) (α : Fin 2 → ℕ)
    (m : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    ¬ IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, nearCurve] α m :=
  fun h => absurd (h.1 (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- **Something that fails: a marked point is no arc.**  The set that consists of the marked
point `(0, 9)` alone contains a marked point, but it is no curve: the family that consists of
this set has no monomial, not even with the exponent `0`. -/
theorem not_isArcMonomial_marked_point (R : Type*) [CommRing R] (v : Rˣ) (α : Unit → ℕ)
    (m : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    ¬ IsArcMonomial threeMarkedHalfPlane R v (fun _ : Unit => {pt 0 9}) α m := by
  intro h
  have hl := h.2.2.1
  rw [Finset.univ_unique, Finset.sum_singleton] at hl
  obtain ⟨z, hz, hzP⟩ := (hl.1 {pt 0 9} (by simp)).2.nonempty
  exact hzP (mem_singleton_iff.1 hz ▸ pt_mem_threeMarks.2.1)

end TwoArcs

/-! ### The three arcs between the three marked points -/

section Triangle

open HalfPlaneBand HalfPlaneCrossing MullerBraceletSanity QuantumBraceletSanity
open MarkedSurface.HalfPlaneGraphArc

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology

/-- Three curves, each two of which form an integer lamination, form an integer lamination. -/
theorem isIntegerLamination_triple {S : Type*} [TopologicalSpace S] {M C₁ C₂ C₃ : Set S}
    (h₁₂ : MarkedSurface.IsIntegerLamination M (Finsupp.single C₁ 1 + Finsupp.single C₂ 1))
    (h₁₃ : MarkedSurface.IsIntegerLamination M (Finsupp.single C₁ 1 + Finsupp.single C₃ 1))
    (h₂₃ : MarkedSurface.IsIntegerLamination M (Finsupp.single C₂ 1 + Finsupp.single C₃ 1)) :
    MarkedSurface.IsIntegerLamination M
      (Finsupp.single C₁ 1 + Finsupp.single C₂ 1 + Finsupp.single C₃ 1) := by
  classical
  have hmem : ∀ D ∈ (Finsupp.single C₁ 1 + Finsupp.single C₂ 1 + Finsupp.single C₃ 1 :
      Set S →₀ ℕ).support, D = C₁ ∨ D = C₂ ∨ D = C₃ := by
    intro D hD
    by_contra hne
    rw [not_or, not_or] at hne
    rw [Finsupp.mem_support_iff] at hD
    refine hD ?_
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
      Finsupp.single_apply, if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2.1),
      if_neg (Ne.symm hne.2.2)]
    rfl
  have hl : ∀ {A B : Set S}, A ∈ (Finsupp.single A 1 + Finsupp.single B 1 : Set S →₀ ℕ).support :=
    fun {A B} => by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      exact Nat.succ_ne_zero _ ∘ (Nat.add_comm _ _).trans
  have hr : ∀ {A B : Set S}, B ∈ (Finsupp.single A 1 + Finsupp.single B 1 : Set S →₀ ℕ).support :=
    fun {A B} => by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      exact Nat.succ_ne_zero _
  refine ⟨fun D hD => ?_, fun D hD D' hD' hne => ?_⟩
  · rcases hmem D hD with rfl | rfl | rfl
    · exact h₁₂.1 _ hl
    · exact h₁₂.1 _ hr
    · exact h₁₃.1 _ hr
  · rcases hmem D hD with rfl | rfl | rfl <;> rcases hmem D' hD' with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact h₁₂.2 _ hl _ hr hne
    · exact h₁₃.2 _ hl _ hr hne
    · exact h₁₂.2 _ hr _ hl hne
    · exact absurd rfl hne
    · exact h₂₃.2 _ hl _ hr hne
    · exact h₁₃.2 _ hr _ hl hne
    · exact h₂₃.2 _ hr _ hl hne
    · exact absurd rfl hne

/-- The bottom arc of the half-plane, as a curve: the graph
`x₀ = exp (-smoothAbs x₁) * cut (-10) (-8) x₁` over `-10 ≤ x₁ ≤ -8`, from the marked point
`(0, -10)` to the marked point `(0, -8)`, the two marked points at which the far arc and the
near arc begin. -/
def bottomCurve : Set (EuclideanHalfSpace 2) :=
  curve (fun w => Real.exp (-smoothAbs w)) (fun w => w) (-10) (-8) '' Icc 0 1

/-- The bottom arc is the graph of the function `w ↦ exp (-smoothAbs w) * cut (-10) (-8) w` over
`[-10, -8]`. -/
theorem bottomCurve_eq_graphArc :
    bottomCurve = graphArc (fun w => Real.exp (-smoothAbs w) * cut (-10) (-8) w) (-10) (-8) :=
  curve_image_eq_graphArc (fun _ => Real.exp_pos _) (by norm_num)

/-- The bottom arc starts at the marked point `(0, -10)`. -/
theorem pt_neg_ten_mem_bottomCurve : pt 0 (-10) ∈ bottomCurve :=
  ⟨0, left_mem_Icc.2 zero_le_one, curve_zero _ _ _ _⟩

/-- The bottom arc ends at the marked point `(0, -8)`. -/
theorem pt_neg_eight_mem_bottomCurve : pt 0 (-8) ∈ bottomCurve :=
  ⟨1, right_mem_Icc.2 zero_le_one, curve_one _ _ _ _⟩

/-- The near arc and the bottom arc meet only in the marked point `(0, -8)`. -/
theorem nearCurve_inter_bottomCurve_subset :
    nearCurve ∩ bottomCurve ⊆ MullerSanity.threeMarks := by
  rw [nearCurve_eq_graphArc, bottomCurve_eq_graphArc]
  rintro x ⟨⟨h1, -, h3⟩, -, h2', -⟩
  have hx : x.val 1 = -8 := le_antisymm h2' h1
  have h3' : x.val 0 = Real.exp (-smoothAbs (x.val 1)) * cut (-8) 9 (x.val 1) := h3
  exact ⟨by rw [h3', hx, cut_eq_zero_iff.2 (Or.inl le_rfl), mul_zero], Or.inr (Or.inl hx)⟩

/-- The far arc and the bottom arc meet only in the marked point `(0, -10)`. -/
theorem farCurve_inter_bottomCurve_subset :
    farCurve ∩ bottomCurve ⊆ MullerSanity.threeMarks := by
  rw [farCurve_eq_graphArc, bottomCurve_eq_graphArc]
  rintro x ⟨⟨h1, -, h3⟩, -, h2', h3'⟩
  have key : ∀ w : ℝ, -10 ≤ w → w ≤ -8 → Real.exp (smoothAbs w) * cut (-10) 9 w =
      Real.exp (-smoothAbs w) * cut (-10) (-8) w → w = -10 := by
    intro w h1 h2 e
    by_contra hne
    have hlt : -10 < w := lt_of_le_of_ne h1 (Ne.symm hne)
    have hpos : 0 < Real.smoothTransition (w - -10) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    have hc : cut (-10) 9 w = Real.smoothTransition (w - -10) := cut_eq_left (by linarith)
    have hc' : cut (-10) (-8) w ≤ Real.smoothTransition (w - -10) := by
      rw [cut]
      exact mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
    have h1' := one_le_smoothAbs w
    have h3 : Real.exp (-smoothAbs w) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h4 : 1 < Real.exp (smoothAbs w) := Real.one_lt_exp_iff.2 (by linarith)
    rw [hc] at e
    nlinarith [Real.exp_pos (smoothAbs w), Real.exp_pos (-smoothAbs w)]
  have h3'' : x.val 0 = Real.exp (smoothAbs (x.val 1)) * cut (-10) 9 (x.val 1) := h3
  have hw : x.val 1 = -10 := key _ h1 h2' (h3''.symm.trans h3')
  exact ⟨by rw [h3'', hw, cut_eq_zero_iff.2 (Or.inl le_rfl), mul_zero], Or.inl hw⟩

/-- The marked point `(0, 9)` does not lie on the bottom arc. -/
theorem pt_nine_notMem_bottomCurve : pt 0 9 ∉ bottomCurve := by
  rw [bottomCurve_eq_graphArc]
  rintro ⟨-, h, -⟩
  rw [pt_val_one] at h
  norm_num at h

/-- **The three arcs between the three marked points form an integer lamination.**  In the
half-plane with the three marked points `(0, -10)`, `(0, -8)`, `(0, 9)`, the near arc, the far
arc and the bottom arc join the marked points in pairs: each is an irreducible arc between two
marked points, two of them meet only in a marked point, and no two are isotopic, because the
bottom arc does not end at `(0, 9)`. -/
theorem isIntegerLamination_triangle :
    MarkedSurface.IsIntegerLamination MullerSanity.threeMarks
      (Finsupp.single nearCurve 1 + Finsupp.single farCurve 1 + Finsupp.single bottomCurve 1) := by
  have hbb : IsBump (fun w => Real.exp (-smoothAbs w) * cut (-10) (-8) w) (-10) (-8) :=
    isBump_mul_cut (Real.continuous_exp.comp contDiff_smoothAbs.continuous.neg)
      (fun _ => Real.exp_pos _) (by norm_num)
  have hMb : ∀ x ∈ graphArc (fun w => Real.exp (-smoothAbs w) * cut (-10) (-8) w) (-10) (-8),
      x ∈ MullerSanity.threeMarks ↔ x.val 1 = -10 ∨ x.val 1 = -8 := by
    rintro x ⟨h1, h2, h3⟩
    have h3' : x.val 0 = Real.exp (-smoothAbs (x.val 1)) * cut (-10) (-8) (x.val 1) := h3
    constructor
    · rintro ⟨-, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at h2
        norm_num at h2
    · rintro (h | h)
      · exact ⟨by rw [h3', h, cut_eq_zero_iff.2 (Or.inl le_rfl), mul_zero], Or.inl h⟩
      · exact ⟨by rw [h3', h, cut_eq_zero_iff.2 (Or.inr le_rfl), mul_zero], Or.inr (Or.inl h)⟩
  have hb : MarkedSurface.IsIrreducible MullerSanity.threeMarks bottomCurve ∧
      IsConnected (bottomCurve \ MullerSanity.threeMarks) := by
    rw [bottomCurve_eq_graphArc]
    exact ⟨isIrreducible_graphArc hbb hMb, isConnected_graphArc_diff hbb hMb⟩
  have hnf := (LaminationSanity.isIntegerLamination_pair_iff nearCurve_ne_farCurve one_ne_zero
    one_ne_zero).1 (isIntegerLamination_nearCurve_add_farCurve one_ne_zero one_ne_zero)
  have hnb : nearCurve ≠ bottomCurve := fun e =>
    pt_nine_notMem_bottomCurve (e ▸ pt_nine_mem_nearCurve)
  have hfb : farCurve ≠ bottomCurve := fun e =>
    pt_nine_notMem_bottomCurve (e ▸ pt_nine_mem_farCurve)
  refine isIntegerLamination_triple
    (isIntegerLamination_nearCurve_add_farCurve one_ne_zero one_ne_zero)
    ((LaminationSanity.isIntegerLamination_pair_iff hnb one_ne_zero one_ne_zero).2
      ⟨hnf.1, hb, nearCurve_inter_bottomCurve_subset, fun hiso => ?_⟩)
    ((LaminationSanity.isIntegerLamination_pair_iff hfb one_ne_zero one_ne_zero).2
      ⟨hnf.2.1, hb, farCurve_inter_bottomCurve_subset, fun hiso => ?_⟩)
  · have hmem : pt 0 9 ∈ nearCurve ∩ MullerSanity.threeMarks :=
      ⟨pt_nine_mem_nearCurve, pt_mem_threeMarks.2.1⟩
    rw [hiso.inter_marked_eq] at hmem
    exact pt_nine_notMem_bottomCurve hmem.1
  · have hmem : pt 0 9 ∈ farCurve ∩ MullerSanity.threeMarks :=
      ⟨pt_nine_mem_farCurve, pt_mem_threeMarks.2.1⟩
    rw [hiso.inter_marked_eq] at hmem
    exact pt_nine_notMem_bottomCurve hmem.1

/-- **A real example: monomials in the three arcs between three marked points.**  In the
half-plane with the three marked points `(0, -10)`, `(0, -8)`, `(0, 9)`, the near arc, the far
arc and the bottom arc, from `(0, -10)` to `(0, -8)`, join the marked points in pairs.  For all
`j, k ≥ 0` the family of the three arcs has exactly one monomial of exponent `(j, k, 0)`, the
element `v ^ (j k) • b ^ k * a ^ j`, for the classes `a` of the near arc and `b` of the far arc:
the monomial of exponent `(j, k)` in the near arc and the far arc alone. -/
theorem isArcMonomial_triangle_iff (R : Type*) [CommRing R] (v : Rˣ) (j k : ℕ)
    (m : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve, bottomCurve] ![j, k, 0] m ↔
      m = ((v ^ (j * k) : Rˣ) : R) • (
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (farArc pt_mem_threeMarks) ^ k *
          mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)
            (nearArc pt_mem_threeMarks) ^ j) := by
  have hnb : nearCurve ≠ bottomCurve := fun e =>
    pt_nine_notMem_bottomCurve (e ▸ pt_nine_mem_nearCurve)
  have hfb : farCurve ≠ bottomCurve := fun e =>
    pt_nine_notMem_bottomCurve (e ▸ pt_nine_mem_farCurve)
  have hinj : Function.Injective ![nearCurve, farCurve, bottomCurve] := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab nearCurve_ne_farCurve
    · exact absurd hab hnb
    · exact absurd hab.symm nearCurve_ne_farCurve
    · rfl
    · exact absurd hab hfb
    · exact absurd hab.symm hnb
    · exact absurd hab.symm hfb
    · rfl
  have harc : ∀ i, (![nearCurve, farCurve, bottomCurve] i ∩ MullerSanity.threeMarks).Nonempty := by
    intro i
    fin_cases i
    · exact ⟨_, pt_nine_mem_nearCurve, pt_mem_threeMarks.2.1⟩
    · exact ⟨_, pt_nine_mem_farCurve, pt_mem_threeMarks.2.1⟩
    · exact ⟨_, pt_neg_eight_mem_bottomCurve, pt_mem_threeMarks.1⟩
  have hlam := isIntegerLamination_triangle
  unfold IsArcMonomial
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Finsupp.single_zero, add_zero]
  rw [isBraceletClass_nearCurve_add_farCurve_iff]
  exact ⟨fun h => h.2.2.2, fun h => ⟨hinj, harc, hlam, h⟩⟩

/-- **A family inside a larger family**: the monomials of exponent `(j, k)` in the near arc and
the far arc are the monomials of exponent `(j, k, 0)` in the near arc, the far arc and the bottom
arc. -/
theorem isArcMonomial_near_far_iff_triangle (R : Type*) [CommRing R] (v : Rˣ) (j k : ℕ)
    (m : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)) :
    IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve] ![j, k] m ↔
      IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, farCurve, bottomCurve] ![j, k, 0] m := by
  rw [isArcMonomial_triangle_iff, isArcMonomial_near_far_iff]

/-- **The three arcs are a triangulation**: a family of arcs that contains them and has monomials
contains no other arc. -/
theorem range_eq_of_isArcMonomial (R : Type*) [CommRing R] (v : Rˣ) {ι : Type*} [Fintype ι]
    {x : ι → Set (EuclideanHalfSpace 2)} {α : ι → ℕ}
    {m : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)}
    (h : IsArcMonomial threeMarkedHalfPlane R v x α m)
    (hx : {nearCurve, farCurve, bottomCurve} ⊆ range x) :
    range x = {nearCurve, farCurve, bottomCurve} := by
  classical
  have hs : ∀ C ∈ range x,
      C ∈ (∑ i, Finsupp.single (x i) 1 : Set (EuclideanHalfSpace 2) →₀ ℕ).support := by
    rintro _ ⟨i, rfl⟩
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
    exact ((Finset.single_le_sum (f := fun k => (Finsupp.single (x k) 1 :
      Set (EuclideanHalfSpace 2) →₀ ℕ) (x i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans_lt' (by simp)).ne'
  have hM : ∀ y ∈ MullerSanity.threeMarks, y.1 0 = 0 := fun y hy => hy.1
  have hm : ∀ y ∈ MullerSanity.threeMarks, y = pt 0 (-10) ∨ y = pt 0 (-8) ∨ y = pt 0 9 := by
    intro y hy
    rw [eq_pt y, hy.1]
    rcases hy.2 with h | h | h <;> simp [h]
  refine (Subset.antisymm hx fun C hC => ?_).symm
  have hC' := h.2.2.1.1 C (hs C hC)
  obtain ⟨p, q, hne, hpq⟩ := exists_inter_eq_pair hM hC'.1 hC'.2
  have key : ∀ D ∈ ({nearCurve, farCurve, bottomCurve} : Set (Set (EuclideanHalfSpace 2))),
      p ∈ D → q ∈ D → C ∈ ({nearCurve, farCurve, bottomCurve} : Set _) := fun D hD hp hq => by
    have hD' := h.2.2.1.1 D (hs D (hx hD))
    obtain ⟨p', q', -, h'⟩ := exists_inter_eq_pair hM hD'.1 hD'.2
    have h1 : p ∈ ({p', q'} : Set _) := h' ▸ ⟨hp, (hpq.superset (.inl rfl)).2⟩
    have h2 : q ∈ ({p', q'} : Set _) := h' ▸ ⟨hq, (hpq.superset (.inr rfl)).2⟩
    have h3 : C ∩ MullerSanity.threeMarks = D ∩ MullerSanity.threeMarks := by
      rw [hpq, h']
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      exacts [(hne rfl).elim, rfl, pair_comm _ _, (hne rfl).elim]
    have h4 : C = D := by_contra fun e => (h.2.2.1.2 C (hs C hC) D (hs D (hx hD)) e).2
      (ambientIsotopic_of_inter_eq hM hC'.1 hC'.2 hD'.1 hD'.2 h3)
    exact h4 ▸ hD
  have hn : pt 0 (-8) ∈ nearCurve := ⟨0, left_mem_Icc.2 zero_le_one, curve_zero _ _ _ _⟩
  have hf : pt 0 (-10) ∈ farCurve := ⟨0, left_mem_Icc.2 zero_le_one, curve_zero _ _ _ _⟩
  rcases hm p (hpq.superset (.inl rfl)).2 with rfl | rfl | rfl <;>
    rcases hm q (hpq.superset (.inr rfl)).2 with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact key _ (by simp) pt_neg_ten_mem_bottomCurve pt_neg_eight_mem_bottomCurve
  · exact key _ (by simp) hf pt_nine_mem_farCurve
  · exact key _ (by simp) pt_neg_eight_mem_bottomCurve pt_neg_ten_mem_bottomCurve
  · exact (hne rfl).elim
  · exact key _ (by simp) hn pt_nine_mem_nearCurve
  · exact key _ (by simp) pt_nine_mem_farCurve hf
  · exact key _ (by simp) pt_nine_mem_nearCurve hn
  · exact (hne rfl).elim

end Triangle

/-! ### Families that are no simple multicurves of arcs -/

section Fails

open HalfPlaneBand HalfPlaneCrossing MullerBraceletSanity QuantumBraceletSanity
open MarkedSurface.HalfPlaneGraphArc

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology

/-- The high arc of the half-plane, as a curve: the graph
`x₀ = 2 * exp (smoothAbs x₁) * cut (-8) 9 x₁` over `-8 ≤ x₁ ≤ 9`, from the marked point `(0, -8)`
to the marked point `(0, 9)`.  It leaves `(0, -8)` below the far arc and rises above it. -/
def highCurve : Set (EuclideanHalfSpace 2) :=
  curve (fun w => 2 * Real.exp (smoothAbs w)) (fun w => w) (-8) 9 '' Icc 0 1

/-- The far arc and the high arc cross: they have a common point that is not marked. -/
theorem exists_mem_farCurve_inter_highCurve :
    ∃ x ∈ farCurve ∩ highCurve, x ∉ MullerSanity.threeMarks := by
  have hh : highCurve = graphArc (fun w => 2 * Real.exp (smoothAbs w) * cut (-8) 9 w) (-8) 9 :=
    curve_image_eq_graphArc (fun _ => mul_pos two_pos (Real.exp_pos _)) (by norm_num)
  have hc : ContinuousOn (fun w : ℝ => 2 * Real.exp (smoothAbs w) * cut (-8) 9 w -
      Real.exp (smoothAbs w) * cut (-10) 9 w) (Icc (-8) 0) := by
    have h1 : Continuous fun w : ℝ => Real.exp (smoothAbs w) :=
      Real.continuous_exp.comp contDiff_smoothAbs.continuous
    exact (((continuous_const.mul h1).mul (contDiff_cut (-8) 9).continuous).sub
      (h1.mul (contDiff_cut (-10) 9).continuous)).continuousOn
  obtain ⟨w, hw, e⟩ : (0 : ℝ) ∈ (fun w : ℝ => 2 * Real.exp (smoothAbs w) * cut (-8) 9 w -
      Real.exp (smoothAbs w) * cut (-10) 9 w) '' Icc (-8) 0 := by
    refine intermediate_value_Icc (by norm_num) hc ⟨?_, ?_⟩
    · show 2 * Real.exp (smoothAbs (-8)) * cut (-8) 9 (-8) -
        Real.exp (smoothAbs (-8)) * cut (-10) 9 (-8) ≤ 0
      rw [cut_eq_zero_iff.2 (Or.inl le_rfl), mul_zero, zero_sub, neg_nonpos]
      exact mul_nonneg (Real.exp_pos _).le (cut_nonneg _ _ _)
    · show 0 ≤ 2 * Real.exp (smoothAbs 0) * cut (-8) 9 0 - Real.exp (smoothAbs 0) * cut (-10) 9 0
      rw [cut_eq_one (by norm_num) (by norm_num), cut_eq_one (by norm_num) (by norm_num)]
      nlinarith [Real.exp_pos (smoothAbs 0)]
  have e' : 2 * Real.exp (smoothAbs w) * cut (-8) 9 w =
      Real.exp (smoothAbs w) * cut (-10) 9 w := sub_eq_zero.1 e
  have hpos : 0 < Real.exp (smoothAbs w) * cut (-10) 9 w := by
    refine mul_pos (Real.exp_pos _) (lt_of_le_of_ne (cut_nonneg _ _ _) fun h => ?_)
    rcases cut_eq_zero_iff.1 h.symm with h' | h' <;> linarith [hw.1, hw.2]
  refine ⟨pt (Real.exp (smoothAbs w) * cut (-10) 9 w) w, ⟨?_, ?_⟩, fun hP => ?_⟩
  · rw [farCurve_eq_graphArc]
    show -10 ≤ (pt _ w).val 1 ∧ (pt _ w).val 1 ≤ 9 ∧ (pt _ w).val 0 = _
    rw [pt_val_one, pt_val_zero, max_eq_left hpos.le]
    exact ⟨by linarith [hw.1], by linarith [hw.2], rfl⟩
  · rw [hh]
    show -8 ≤ (pt _ w).val 1 ∧ (pt _ w).val 1 ≤ 9 ∧ (pt _ w).val 0 = _
    rw [pt_val_one, pt_val_zero, max_eq_left hpos.le]
    exact ⟨hw.1, by linarith [hw.2], e'.symm⟩
  · have h0 := hP.1
    rw [pt_val_zero, max_eq_left hpos.le] at h0
    exact hpos.ne' h0

/-- **Something that fails: two arcs that cross.**  In the half-plane with the three marked
points, the far arc, from `(0, -10)` to `(0, 9)`, and the high arc, from `(0, -8)` to `(0, 9)`,
cross at a point that is not marked: the family of these two arcs is no simple multicurve and
has no monomial, whatever the exponents. -/
theorem not_isArcMonomial_crossing_arcs (R : Type*) [CommRing R] (v : Rˣ) :
    (∃ x ∈ farCurve ∩ highCurve, x ∉ MullerSanity.threeMarks) ∧
      ∀ (α : Fin 2 → ℕ)
        (m : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)),
        ¬ IsArcMonomial threeMarkedHalfPlane R v ![farCurve, highCurve] α m := by
  refine ⟨exists_mem_farCurve_inter_highCurve, fun α m h => ?_⟩
  have hl := h.2.2.1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hl
  have hne : farCurve ≠ highCurve := fun e => absurd (h.1 (a₁ := 0) (a₂ := 1) e) (by decide)
  obtain ⟨x, hx, hxP⟩ := exists_mem_farCurve_inter_highCurve
  exact hxP (((LaminationSanity.isIntegerLamination_pair_iff hne one_ne_zero
    one_ne_zero).1 hl).2.2.1 hx)

/-- The homeomorphism of the closed half-plane that multiplies the distance to the boundary line
by `c > 0`: the point `(x₀, x₁)` goes to `(c x₀, x₁)`.  It fixes the boundary line. -/
noncomputable def stretch (c : ℝ) (hc : 0 < c) : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 where
  toFun x := pt (c * x.val 0) (x.val 1)
  invFun x := pt (c⁻¹ * x.val 0) (x.val 1)
  left_inv x := by
    show pt (c⁻¹ * (pt (c * x.val 0) (x.val 1)).val 0) ((pt (c * x.val 0) (x.val 1)).val 1) = x
    rw [pt_val_zero, pt_val_one, max_eq_left (mul_nonneg hc.le x.property),
      inv_mul_cancel_left₀ hc.ne']
    exact pt_val_self x
  right_inv x := by
    show pt (c * (pt (c⁻¹ * x.val 0) (x.val 1)).val 0) ((pt (c⁻¹ * x.val 0) (x.val 1)).val 1) = x
    rw [pt_val_zero, pt_val_one, max_eq_left (mul_nonneg (inv_pos.2 hc).le x.property),
      mul_inv_cancel_left₀ hc.ne']
    exact pt_val_self x
  continuous_toFun := continuous_pt (continuous_const.mul (continuous_val 0)) (continuous_val 1)
  continuous_invFun := continuous_pt (continuous_const.mul (continuous_val 0)) (continuous_val 1)

/-- The doubled near arc of the half-plane, as a curve: the graph
`x₀ = 2 * exp (-smoothAbs x₁) * cut (-8) 9 x₁` over `-8 ≤ x₁ ≤ 9`, from the marked point
`(0, -8)` to the marked point `(0, 9)`, at twice the distance of the near arc from the boundary
line. -/
def doubleNearCurve : Set (EuclideanHalfSpace 2) :=
  curve (fun w => 2 * Real.exp (-smoothAbs w)) (fun w => w) (-8) 9 '' Icc 0 1

/-- The near arc and the doubled near arc are isotopic: the half-plane is stretched away from
its boundary line, which stays fixed. -/
theorem ambientIsotopic_nearCurve_doubleNearCurve :
    MarkedSurface.AmbientIsotopic MullerSanity.threeMarks nearCurve doubleNearCurve := by
  have hd : doubleNearCurve =
      graphArc (fun w => 2 * Real.exp (-smoothAbs w) * cut (-8) 9 w) (-8) 9 :=
    curve_image_eq_graphArc (fun _ => mul_pos two_pos (Real.exp_pos _)) (by norm_num)
  have hpos : ∀ t : unitInterval, (0 : ℝ) < 1 + t := fun t => by linarith [t.2.1]
  refine ⟨fun t => stretch (1 + t) (hpos t), ?_, ?_, fun t x hx => ?_, ?_⟩
  · exact continuous_pt (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_val 0).comp continuous_snd))) ((continuous_val 1).comp continuous_snd)
  · ext1 x
    show pt ((1 + ((0 : unitInterval) : ℝ)) * x.val 0) (x.val 1) = x
    have h0 : (1 + ((0 : unitInterval) : ℝ)) * x.val 0 = x.val 0 := by
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, add_zero, one_mul]
    rw [h0]
    exact pt_val_self x
  · show pt ((1 + (t : ℝ)) * x.val 0) (x.val 1) = x
    have h0 : (1 + (t : ℝ)) * x.val 0 = x.val 0 := by rw [hx.1, mul_zero]
    rw [h0]
    exact pt_val_self x
  · rw [nearCurve_eq_graphArc, hd]
    have h2 : (1 : ℝ) + ((1 : unitInterval) : ℝ) = 2 := by
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]
      norm_num
    ext y
    constructor
    · rintro ⟨x, ⟨h1, h2', h3⟩, rfl⟩
      have h3' : x.val 0 = Real.exp (-smoothAbs (x.val 1)) * cut (-8) 9 (x.val 1) := h3
      show -8 ≤ (pt _ _).val 1 ∧ (pt _ _).val 1 ≤ 9 ∧ (pt _ _).val 0 = _
      rw [pt_val_one, pt_val_zero, h2, max_eq_left (mul_nonneg zero_le_two x.property), h3']
      exact ⟨h1, h2', (mul_assoc _ _ _).symm⟩
    · rintro ⟨h1, h2', h3⟩
      have h3' : y.val 0 = 2 * Real.exp (-smoothAbs (y.val 1)) * cut (-8) 9 (y.val 1) := h3
      have hnn : 0 ≤ Real.exp (-smoothAbs (y.val 1)) * cut (-8) 9 (y.val 1) :=
        mul_nonneg (Real.exp_pos _).le (cut_nonneg _ _ _)
      refine ⟨pt (Real.exp (-smoothAbs (y.val 1)) * cut (-8) 9 (y.val 1)) (y.val 1), ?_, ?_⟩
      · show -8 ≤ (pt _ _).val 1 ∧ (pt _ _).val 1 ≤ 9 ∧ (pt _ _).val 0 = _
        rw [pt_val_one, pt_val_zero, max_eq_left hnn]
        exact ⟨h1, h2', rfl⟩
      · show pt ((1 + ((1 : unitInterval) : ℝ)) * (pt _ _).val 0) ((pt _ _).val 1) = y
        rw [pt_val_one, pt_val_zero, max_eq_left hnn, h2, ← mul_assoc, ← h3']
        exact pt_val_self y

/-- **Something that fails: two isotopic arcs.**  In the half-plane with the three marked
points, the near arc and the doubled near arc are different curves from `(0, -8)` to `(0, 9)`,
but they are isotopic: the family of these two arcs has no monomial, whatever the exponents.
The multicurve with `j` copies of the one and `k` copies of the other is the multicurve with
`j + k` copies of a single arc. -/
theorem not_isArcMonomial_isotopic_arcs (R : Type*) [CommRing R] (v : Rˣ) :
    MarkedSurface.AmbientIsotopic MullerSanity.threeMarks nearCurve doubleNearCurve ∧
      ∀ (α : Fin 2 → ℕ)
        (m : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks R (v ^ 2)),
        ¬ IsArcMonomial threeMarkedHalfPlane R v ![nearCurve, doubleNearCurve] α m := by
  refine ⟨ambientIsotopic_nearCurve_doubleNearCurve, fun α m h => ?_⟩
  have hl := h.2.2.1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hl
  have hne : nearCurve ≠ doubleNearCurve := fun e =>
    absurd (h.1 (a₁ := 0) (a₂ := 1) e) (by decide)
  exact ((LaminationSanity.isIntegerLamination_pair_iff hne one_ne_zero one_ne_zero).1
    hl).2.2.2 ambientIsotopic_nearCurve_doubleNearCurve

/-- The torus `S¹ × S¹` without marked points, charted over the half-plane and with its standard
orientation, as a marked surface. -/
noncomputable abbrev unmarkedTorus : Skein.MarkedSurface Manifold.TorusOverHalfSpace ∅ :=
  ⟨Manifold.TorusOverHalfSpace.orientation, Set.finite_empty, Set.empty_subset _⟩

/-- The loop `S¹ × {1}` of the torus. -/
def torusLoop : Set Manifold.TorusOverHalfSpace :=
  {p | (Manifold.TorusOverHalfSpace.ofProd.symm p).2 = 1}

/-- **Something that fails: a loop is no arc.**  On the torus without marked points the loop
`S¹ × {1}` with a weight `n ≥ 1` is an integer lamination, a simple multicurve of one curve that
bounds no disc, but the family that consists of this loop has no monomial, not even with the
exponent `0`: the loop passes through no marked point. -/
theorem not_isArcMonomial_torus_loop (R : Type*) [CommRing R] (v : Rˣ) {n : ℕ} (hn : n ≠ 0) :
    MarkedSurface.IsIntegerLamination (∅ : Set Manifold.TorusOverHalfSpace)
        (Finsupp.single torusLoop n) ∧
      ∀ (α : Unit → ℕ) (m : MullerSkein Manifold.TorusOverHalfSpace.orientation ∅ R (v ^ 2)),
        ¬ IsArcMonomial unmarkedTorus R v (fun _ : Unit => torusLoop) α m :=
  ⟨LaminationSanity.isIntegerLamination_torus_loop hn, fun _ _ h => by
    obtain ⟨_, -, hx⟩ := h.2.1 ()
    exact hx⟩

end Fails

end ArcMonomialSanity
