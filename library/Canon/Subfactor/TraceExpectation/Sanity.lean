import Canon.Subfactor.TraceExpectation
import Canon.Subfactor.JonesTower
import Canon.Lemmas.Subfactor.JonesTower
import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Lemmas.Subfactor.TraceExpectationChoice
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Basis

/-!
# Tests for trace-preserving conditional expectations

* Properties that the defining relation forces: uniqueness, the expectation fixes the smaller
  algebra, is idempotent, is a map of bimodules and preserves the functional; with the larger
  algebra the whole algebra the notion is the relation of the source for a faithful trace; the
  zero functional has no expectation.
* In a Jones tower the notion is the expectation that the Jones projections implement, and it
  sends a Jones projection to the Markov scalar.
* In a finite-dimensional C*-algebra with a faithful trace, the setting of the source, every
  star-subalgebra has exactly one expectation; it is linear, commutes with the star, sends
  positive elements to positive elements, and composes along towers of subalgebras.
* For von Neumann algebras with a trace the notion is the trace-preserving conditional
  expectation.
* Examples on the two by two matrices: the normalised trace onto the scalars, the diagonal part
  onto the diagonal matrices; the identity and the zero map are not expectations onto the scalars.
-/

namespace Subfactor

section General

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {tr : B →ₗ[ℂ] ℂ} {S R : StarSubalgebra ℂ B} {E E' : B → B}

open scoped ComplexOrder in
/-- A nonzero complex number that is nonnegative for the order of the complex numbers is a
positive real number. -/
theorem exists_pos_eq_of_nonneg_of_ne_zero {z : ℂ} (h0 : 0 ≤ z) (hne : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ z = r := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 h0
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him.symm)
  exact ⟨z.re, lt_of_le_of_ne hre fun h => hne (by rw [hz, ← h, Complex.ofReal_zero]), hz⟩

/-- `IsTraceExpectation`: the expectation preserves the functional. -/
theorem IsTraceExpectation.tr_apply (h : IsTraceExpectation tr S R E) {x : B} (hx : x ∈ R) :
    tr (E x) = tr x := by
  have := (h.2 x hx).2 1 (one_mem S)
  rwa [one_mul, one_mul] at this

/-- `IsTraceExpectation`: the functional is faithful on `R`. -/
theorem IsTraceExpectation.eq_zero_of_tr_star_mul_self (h : IsTraceExpectation tr S R E) {y : B}
    (hy : y ∈ R) (h0 : tr (star y * y) = 0) : y = 0 := by
  by_contra hne
  obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos y hy hne
  rw [h0] at hr'
  exact hr.ne' (by exact_mod_cast hr'.symm)

/-- `IsTraceExpectation`: an element of `S` that is orthogonal to `S` for the functional
vanishes. -/
theorem IsTraceExpectation.eq_zero_of_tr_mul (h : IsTraceExpectation tr S R E) {y : B}
    (hy : y ∈ S) (h0 : ∀ z ∈ S, tr (z * y) = 0) : y = 0 :=
  h.eq_zero_of_tr_star_mul_self (h.1 hy) (h0 _ (star_mem hy))

/-- `IsTraceExpectation`: two expectations for the same data agree on `R`: the defining relation
determines the map. -/
theorem IsTraceExpectation.apply_eq_apply (h : IsTraceExpectation tr S R E)
    (h' : IsTraceExpectation tr S R E') {x : B} (hx : x ∈ R) : E x = E' x := by
  refine sub_eq_zero.1 (h.eq_zero_of_tr_mul (sub_mem (h.2 x hx).1 (h'.2 x hx).1) fun z hz => ?_)
  rw [mul_sub, map_sub, (h.2 x hx).2 z hz, (h'.2 x hx).2 z hz, sub_self]

/-- `IsTraceExpectation`: the expectation fixes `S`. -/
theorem IsTraceExpectation.apply_of_mem (h : IsTraceExpectation tr S R E) {x : B} (hx : x ∈ S) :
    E x = x := by
  refine sub_eq_zero.1 (h.eq_zero_of_tr_mul (sub_mem (h.2 x (h.1 hx)).1 hx) fun z hz => ?_)
  rw [mul_sub, map_sub, (h.2 x (h.1 hx)).2 z hz, sub_self]

/-- `IsTraceExpectation`: the expectation is idempotent on `R`. -/
theorem IsTraceExpectation.apply_apply (h : IsTraceExpectation tr S R E) {x : B} (hx : x ∈ R) :
    E (E x) = E x :=
  h.apply_of_mem (h.2 x hx).1

/-- `IsTraceExpectation`: the expectation is a map of left `S`-modules. -/
theorem IsTraceExpectation.apply_mul_left (h : IsTraceExpectation tr S R E) {a x : B}
    (ha : a ∈ S) (hx : x ∈ R) : E (a * x) = a * E x := by
  have hax : a * x ∈ R := mul_mem (h.1 ha) hx
  refine sub_eq_zero.1 (h.eq_zero_of_tr_mul
    (sub_mem (h.2 _ hax).1 (mul_mem ha (h.2 x hx).1)) fun z hz => ?_)
  rw [mul_sub, map_sub, (h.2 _ hax).2 z hz, ← mul_assoc, ← mul_assoc,
    (h.2 x hx).2 (z * a) (mul_mem hz ha), sub_self]

/-- `IsTraceExpectation`: the expectation is a map of right `S`-modules. -/
theorem IsTraceExpectation.apply_mul_right (h : IsTraceExpectation tr S R E) {a x : B}
    (ha : a ∈ S) (hx : x ∈ R) : E (x * a) = E x * a := by
  have hxa : x * a ∈ R := mul_mem hx (h.1 ha)
  have hEx : E x ∈ S := (h.2 x hx).1
  refine sub_eq_zero.1 (h.eq_zero_of_tr_mul (sub_mem (h.2 _ hxa).1 (mul_mem hEx ha))
    fun z hz => ?_)
  have hz' : z ∈ R := h.1 hz
  have e1 : tr (z * (E x * a)) = tr (a * z * x) := by
    rw [← mul_assoc, h.tr_mul_comm (z * E x) (mul_mem hz' (h.1 hEx)) a (h.1 ha), ← mul_assoc,
      (h.2 x hx).2 (a * z) (mul_mem ha hz)]
  have e2 : tr (z * (x * a)) = tr (a * z * x) := by
    rw [← mul_assoc, h.tr_mul_comm (z * x) (mul_mem hz' hx) a (h.1 ha), ← mul_assoc]
  rw [mul_sub, map_sub, (h.2 _ hxa).2 z hz, e1, e2, sub_self]

/-- `IsTraceExpectation`: the functional is hermitian on `R`, by polarisation of its
positivity. -/
theorem IsTraceExpectation.tr_star (h : IsTraceExpectation tr S R E) {a : B} (ha : a ∈ R) :
    tr (star a) = star (tr a) := by
  have him : ∀ y ∈ R, (tr (star y * y)).im = 0 := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hne
    · simp
    · obtain ⟨r, -, hr⟩ := h.tr_star_mul_self_pos y hy hne
      rw [hr, Complex.ofReal_im]
  have h1 := him (1 + a) (add_mem (one_mem R) ha)
  have h2 := him (1 + Complex.I • a) (add_mem (one_mem R) (R.smul_mem ha _))
  simp [mul_add, add_mul, smul_smul, him a ha] at h1 h2
  have h0 := him 1 (one_mem R)
  simp at h0
  refine Complex.ext ?_ ?_ <;> simp <;> linarith

/-- `IsTraceExpectation`: the expectation commutes with the star. -/
theorem IsTraceExpectation.apply_star (h : IsTraceExpectation tr S R E) {x : B} (hx : x ∈ R) :
    E (star x) = star (E x) := by
  have hEx : E x ∈ S := (h.2 x hx).1
  refine h.apply_eq_of_forall_tr_mul (star_mem hx) (star_mem hEx) fun z hz => ?_
  have hzR : z ∈ R := h.1 hz
  rw [h.tr_mul_comm z hzR _ (star_mem (h.1 hEx)), h.tr_mul_comm z hzR _ (star_mem hx),
    show star (E x) * z = star (star z * E x) by rw [star_mul, star_star],
    show star x * z = star (star z * x) by rw [star_mul, star_star],
    h.tr_star (mul_mem (star_mem hzR) (h.1 hEx)), h.tr_star (mul_mem (star_mem hzR) hx),
    (h.2 x hx).2 _ (star_mem hz)]

/-- `IsTraceExpectation`: expectations compose along `S ≤ T ≤ R`. -/
theorem IsTraceExpectation.comp {T : StarSubalgebra ℂ B} {F : B → B}
    (hF : IsTraceExpectation tr S T F) (hE : IsTraceExpectation tr T R E) :
    IsTraceExpectation tr S R (F ∘ E) := by
  refine ⟨hF.le.trans hE.le, fun x hx => ?_, hE.tr_mul_comm, hE.tr_star_mul_self_pos⟩
  obtain ⟨hEx, htr⟩ := hE.2 x hx
  exact ⟨(hF.2 _ hEx).1, fun z hz => ((hF.2 _ hEx).2 z hz).trans (htr z (hF.le hz))⟩

/-- `IsTraceExpectation` with `R` the whole algebra, the case of the source: `tr` is a faithful
trace of the algebra, and for every `y` the value `E y` lies in `S` and satisfies
`tr (x * E y) = tr (x * y)` for `x` in `S`. -/
theorem isTraceExpectation_top_iff :
    IsTraceExpectation tr S ⊤ E ↔
      (∀ y, E y ∈ S ∧ ∀ x ∈ S, tr (x * E y) = tr (x * y)) ∧
        (∀ a b, tr (a * b) = tr (b * a)) ∧
        ∀ y, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star y * y) = r :=
  ⟨fun h => ⟨fun y => h.2 y trivial, fun a b => h.tr_mul_comm a trivial b trivial,
      fun y => h.tr_star_mul_self_pos y trivial⟩,
    fun h => ⟨le_top, fun y _ => h.1 y, fun a _ b _ => h.2.1 a b, fun y _ => h.2.2 y⟩⟩

/-- `IsTraceExpectation`: for a faithful trace on `R`, the identity is the expectation of `R`
onto itself. -/
theorem isTraceExpectation_id (tr : B →ₗ[ℂ] ℂ) (R : StarSubalgebra ℂ B)
    (htr : ∀ a ∈ R, ∀ b ∈ R, tr (a * b) = tr (b * a))
    (hf : ∀ y ∈ R, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star y * y) = r) :
    IsTraceExpectation tr R R id :=
  ⟨le_rfl, fun _ hx => ⟨hx, fun _ _ => rfl⟩, htr, hf⟩

/-- `IsTraceExpectation`: for a normalised faithful trace, `x ↦ tr x • 1` is the expectation of
the whole algebra onto the scalars. -/
theorem isTraceExpectation_bot (tr : B →ₗ[ℂ] ℂ) (h1 : tr 1 = 1)
    (htr : ∀ a b, tr (a * b) = tr (b * a))
    (hf : ∀ y, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star y * y) = r) :
    IsTraceExpectation tr ⊥ ⊤ fun x => tr x • (1 : B) := by
  refine ⟨bot_le, fun x _ => ⟨?_, fun z hz => ?_⟩, fun a _ b _ => htr a b, fun y _ => hf y⟩
  · rw [StarSubalgebra.mem_bot]
    exact ⟨tr x, Algebra.algebraMap_eq_smul_one _⟩
  · rw [StarSubalgebra.mem_bot] at hz
    obtain ⟨c, rfl⟩ := hz
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      map_smul, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]

/-- `IsTraceExpectation`: the zero functional has no expectation, whatever the map: it is not
faithful, and its relation `0 = 0` would single out no map. -/
theorem not_isTraceExpectation_zero [Nontrivial B] (S R : StarSubalgebra ℂ B) (E : B → B) :
    ¬ IsTraceExpectation (0 : B →ₗ[ℂ] ℂ) S R E := fun h =>
  one_ne_zero (h.eq_zero_of_tr_star_mul_self (one_mem R) rfl)

end General

section JonesTower

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {E : B → B}

/-- `IsTraceExpectation` in a Jones tower: the Jones projection `e (k + 1)` implements the
expectation of `T (k + 1)` onto `T k`, so the expectation written out inside
`IsAlgebraicJonesTower` is the one of the notion. -/
theorem IsTraceExpectation.jones_mul_mul_jones (hT : IsAlgebraicJonesTower T e tr) {k : ℕ}
    (h : IsTraceExpectation tr (T k) (T (k + 1)) E) {x : B} (hx : x ∈ T (k + 1)) :
    e (k + 1) * x * e (k + 1) = E x * e (k + 1) := by
  have hf : ∀ y ∈ T k, tr (star y * y) = 0 → y = 0 := by
    intro y hy h0
    by_contra hne
    obtain ⟨r, hr, hr'⟩ := hT.tr_star_mul_self_pos k y hy hne
    rw [h0] at hr'
    exact hr.ne' (by exact_mod_cast hr'.symm)
  obtain ⟨y, hy, hy', he⟩ := hT.e_mul_mul_e k x hx
  have hE : E x = y := by
    refine sub_eq_zero.1 ((fun {y : B} (hy : y ∈ T k) (h0 : ∀ z ∈ T k, tr (z * y) = 0) =>
        hf y hy (h0 _ (star_mem hy))) (sub_mem (h.2 x hx).1 hy)
      fun z hz => ?_)
    rw [mul_sub, map_sub, (h.2 x hx).2 z hz,
      hT.tr_mul_comm (k + 1) z (hT.mono k hz) y (hT.mono k hy), hy' z hz,
      hT.tr_mul_comm (k + 1) x hx z (hT.mono k hz), sub_self]
  rw [he, hE]

/-- `IsTraceExpectation` in a Jones tower: the expectation of `T (k + 2)` onto `T (k + 1)` sends
the Jones projection `e (k + 1)` to the scalar `tr (e 1)`. -/
theorem IsTraceExpectation.apply_jones (hT : IsAlgebraicJonesTower T e tr) {k : ℕ}
    (h : IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E) :
    E (e (k + 1)) = tr (e 1) • (1 : B) := by
  have hf : ∀ y ∈ T (k + 1), tr (star y * y) = 0 → y = 0 := by
    intro y hy h0
    by_contra hne
    obtain ⟨r, hr, hr'⟩ := hT.tr_star_mul_self_pos (k + 1) y hy hne
    rw [h0] at hr'
    exact hr.ne' (by exact_mod_cast hr'.symm)
  have he : e (k + 1) ∈ T (k + 2) := by
    have h1 : e (k + 1) ∈ Submodule.span ℂ
        {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y} :=
      Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, by rw [one_mul, mul_one]⟩
    rw [hT.span_eq k] at h1
    exact h1
  refine sub_eq_zero.1 ((fun {y : B} (hy : y ∈ T (k + 1)) (h0 : ∀ z ∈ T (k + 1), tr (z * y) = 0) =>
      hf y hy (h0 _ (star_mem hy)))
    (sub_mem (h.2 _ he).1 ((T (k + 1)).smul_mem (one_mem _) _)) fun z hz => ?_)
  rw [mul_sub, map_sub, (h.2 _ he).2 z hz, hT.markov k z hz, mul_smul_comm, mul_one, map_smul,
    smul_eq_mul, sub_self]

end JonesTower

section CStar

open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A] {tr : A →ₗ[ℂ] ℂ} {S : StarSubalgebra ℂ A}

/-- `IsTraceExpectation` in the setting of the source: in a finite-dimensional C*-algebra with a
faithful trace every star-subalgebra has exactly one linear expectation of the whole algebra
onto it, given by the relation of the source on `S` and all of the algebra. -/
theorem existsUnique_linearMap_isTraceExpectation [FiniteDimensional ℂ A]
    (htr : ∀ a b, tr (a * b) = tr (b * a))
    (hf : ∀ y : A, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star y * y) = r) (S : StarSubalgebra ℂ A) :
    ∃! E : A →ₗ[ℂ] A, IsTraceExpectation tr S ⊤ E := by
  have hS : Module.Finite ℂ S :=
    inferInstanceAs (Module.Finite ℂ S.toSubalgebra.toSubmodule)
  obtain ⟨E, hE⟩ := exists_isTraceExpectation_of_finite (tr := tr) (S := S) (R := ⊤) le_top
    (fun a _ b _ => htr a b) (fun y _ => hf y)
  exact ⟨{ toFun := E
           map_add' := fun x y => hE.apply_add trivial trivial
           map_smul' := fun c x => hE.apply_smul c trivial }, hE,
    fun F hF => LinearMap.ext fun x => hF.apply_eq_apply hE trivial⟩

/-- `IsTraceExpectation` in the setting of the source: the expectation of a finite-dimensional
C*-algebra onto a star-subalgebra sends positive elements to positive elements. -/
theorem IsTraceExpectation.apply_star_mul_self_nonneg [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] {E : A → A} (h : IsTraceExpectation tr S ⊤ E) (y : A) :
    0 ≤ E (star y * y) := by
  set u := E (star y * y) with hudef
  have hu : u ∈ S := (h.2 _ trivial).1
  have hsa : IsSelfAdjoint u := by
    rw [IsSelfAdjoint, hudef, ← h.apply_star trivial, star_mul, star_star]
  set z := u⁻ with hzdef
  have : IsClosed (S : Set A) := S.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  have hzS : z ∈ S := cfcₙ_mem (𝕜' := ℂ) (fun t : ℝ => t⁻) hu
  have hzs : star z = z := (IsSelfAdjoint.of_nonneg (CFC.negPart_nonneg u)).star_eq
  have hzu : z * u = -(z * z) := by
    conv_lhs => rw [← CFC.posPart_sub_negPart u hsa, mul_sub, CFC.negPart_mul_posPart]
    rw [zero_sub]
  set w := CFC.sqrt z * z with hwdef
  have hw : star w * w = z * z * z := by
    have hss : CFC.sqrt z * CFC.sqrt z = z :=
      CFC.sqrt_mul_sqrt_self z (CFC.negPart_nonneg u)
    rw [hwdef, star_mul, hzs, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg z)).star_eq, mul_assoc,
      ← mul_assoc (CFC.sqrt z) (CFC.sqrt z), hss, mul_assoc]
  have e1 : tr (z * z * (star y * y)) = tr (star (y * z) * (y * z)) := by
    rw [mul_assoc, h.tr_mul_comm z trivial _ trivial, star_mul, hzs]
    simp only [mul_assoc]
  have e2 : tr (z * z * u) = -tr (star w * w) := by
    rw [mul_assoc, hzu, mul_neg, map_neg, hw, mul_assoc]
  have e3 : tr (star (y * z) * (y * z)) = -tr (star w * w) := by
    rw [← e1, ← (h.2 _ trivial).2 _ (mul_mem hzS hzS), ← hudef, e2]
  have hnn : ∀ v : A, 0 ≤ tr (star v * v) := by
    intro v
    rcases eq_or_ne v 0 with rfl | hne
    · simp
    · obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos v trivial hne
      rw [hr']
      exact_mod_cast hr.le
  have hw0 : w = 0 := h.eq_zero_of_tr_star_mul_self trivial
    (le_antisymm (neg_nonneg.1 (e3 ▸ hnn (y * z))) (hnn w))
  have hz3 : z * z * z = 0 := by rw [← hw, hw0, mul_zero]
  have hz2 : z * z = 0 := (CStarRing.star_mul_self_eq_zero_iff (z * z)).1 <| by
    rw [star_mul, hzs, ← mul_assoc, hz3, zero_mul]
  have hz : z = 0 := (CStarRing.star_mul_self_eq_zero_iff z).1 <| by rw [hzs, hz2]
  exact (CFC.negPart_eq_zero_iff u hsa).1 hz

end CStar

section VonNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `IsTraceExpectation` for von Neumann algebras `N ≤ M` with a trace `τ`: the notion is the
conditional expectation of `M` onto `N` (`Subfactor.IsConditionalExpectation`) that preserves
`τ`. -/
theorem isTraceExpectation_iff_isConditionalExpectation {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
    (htr : ∀ x ∈ M, tr x = τ x) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) :
    IsTraceExpectation tr N.toStarSubalgebra M.toStarSubalgebra E ↔
      IsConditionalExpectation N M τ E := by
  constructor
  · intro h
    have hmem : ∀ x ∈ M, E x ∈ N := fun x hx => (h.2 x hx).1
    have heq : ∀ x ∈ M, E x = VonNeumannAlgebra.traceExpectation N τ x := by
      intro x hx
      refine (hτ.traceExpectation_eq hNM hx (hmem x hx) fun a ha => ?_).symm
      have h1 := (h.2 x hx).2 a ha
      rw [htr _ (mul_mem (hNM ha) (hNM (hmem x hx))), htr _ (mul_mem (hNM ha) hx)] at h1
      rw [hτ.mul_comm (hNM (hmem x hx)) (hNM ha), h1, hτ.mul_comm (hNM ha) hx]
    have hc := hτ.isExpectation_traceExpectation hNM
    refine ⟨hτ.isFaithfulTracialState, ⟨hNM, hmem, fun x hx y hy => ?_, fun c x hx => ?_,
      fun x hx h0 => ?_, fun a ha x hx b hb => ?_, fun a ha => ?_⟩, fun x hx => ?_⟩
    · rw [heq _ (add_mem hx hy), heq x hx, heq y hy]
      exact hc.map_add hx hy
    · rw [heq _ (smul_mem_vonNeumann M c hx), heq x hx]
      exact hc.map_smul c hx
    · rw [heq x hx]
      exact hc.map_nonneg hx h0
    · rw [heq _ (mul_mem (mul_mem (hNM ha) hx) (hNM hb)), heq x hx]
      exact hc.map_mul_mul ha hx hb
    · rw [heq a (hNM ha)]
      exact hc.map_of_mem ha
    · rw [heq x hx]
      exact hτ.traceExpectation_trace hNM hx
  · rintro ⟨-, hE, hτE⟩
    refine ⟨fun x hx => hNM hx, fun x hx => ⟨hE.map_mem hx, fun z hz => ?_⟩,
      fun a ha b hb => ?_, fun y hy hne => ?_⟩
    · rw [htr _ (mul_mem (hNM hz) (hE.map_mem' hx)), htr _ (mul_mem (hNM hz) hx),
        ← hE.map_mul_left hz hx, hτE _ (mul_mem (hNM hz) hx)]
    · rw [htr _ (mul_mem ha hb), htr _ (mul_mem hb ha)]
      exact hτ.mul_comm ha hb
    · rw [htr _ (mul_mem (star_mem hy) hy)]
      exact exists_pos_eq_of_nonneg_of_ne_zero (hτ.star_mul_self_nonneg hy)
        fun h0 => hne (hτ.2.2.2 y hy h0)

end VonNeumann

section Matrix

open Matrix

/-- The normalised trace of the two by two matrices is tracial. -/
theorem normalisedTrace_mul_comm (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) (a * b) =
      ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) (b * a) := by
  simp [Matrix.trace_mul_comm a b]

open scoped ComplexOrder in
/-- The normalised trace of the two by two matrices is positive and faithful. -/
theorem normalisedTrace_star_mul_self_pos (y : Matrix (Fin 2) (Fin 2) ℂ) (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) (star y * y) = r := by
  rw [Matrix.star_eq_conjTranspose]
  have h0 : (0 : ℂ) ≤ (yᴴ * y).trace := (Matrix.posSemidef_conjTranspose_mul_self y).trace_nonneg
  have hne : (yᴴ * y).trace ≠ 0 := fun h =>
    hy (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h)
  obtain ⟨r, hr, hr'⟩ := exists_pos_eq_of_nonneg_of_ne_zero h0 hne
  refine ⟨2⁻¹ * r, by positivity, ?_⟩
  simp [hr']

/-- `IsTraceExpectation` on the two by two matrices with their normalised trace: the trace, as
a scalar matrix, is the expectation onto the scalars. -/
theorem isTraceExpectation_matrix_bot :
    IsTraceExpectation ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) ⊥ ⊤
      fun x => ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) x •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  isTraceExpectation_bot _ (by simp) normalisedTrace_mul_comm normalisedTrace_star_mul_self_pos

/-- `IsTraceExpectation` on the two by two matrices with their normalised trace: the expectation
onto the scalars sends the matrix unit at `(0, 0)` to half the identity. -/
theorem IsTraceExpectation.apply_single
    {E : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsTraceExpectation ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) ⊥ ⊤ E) :
    E (Matrix.single 0 0 1) = (2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 (h.2 (Matrix.single 0 0 1) trivial).1
  have h1 := h.tr_apply (x := Matrix.single 0 0 1) trivial
  rw [← hc, Algebra.algebraMap_eq_smul_one] at h1 ⊢
  simp at h1
  rw [show c = 2⁻¹ by linear_combination h1]

/-- `IsTraceExpectation` on the two by two matrices with their normalised trace: the identity
map is not the expectation onto the scalars. -/
theorem not_isTraceExpectation_matrix_id :
    ¬ IsTraceExpectation ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) ⊥ ⊤
      (id : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have h2 := congrFun (congrFun h.apply_single 1) 1
  simp at h2

/-- `IsTraceExpectation` on the two by two matrices with their normalised trace: the zero map is
not the expectation onto the scalars. -/
theorem not_isTraceExpectation_matrix_zero :
    ¬ IsTraceExpectation ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) ⊥ ⊤
      (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro h
  have h2 := congrFun (congrFun h.apply_single 0) 0
  simp at h2

/-- `IsTraceExpectation` on the two by two matrices with their normalised trace: taking the
diagonal part is the expectation onto the diagonal matrices, the commutant of the matrix unit
at `(0, 0)`. -/
theorem isTraceExpectation_matrix_diagonal :
    IsTraceExpectation ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ)
      (StarSubalgebra.centralizer ℂ {(Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ)}) ⊤
      fun x => Matrix.diagonal fun i => x i i := by
  refine ⟨le_top, fun x _ => ⟨?_, fun z hz => ?_⟩, fun a _ b _ => normalisedTrace_mul_comm a b,
    fun y _ => normalisedTrace_star_mul_self_pos y⟩
  · rw [StarSubalgebra.mem_centralizer_iff]
    rintro g rfl
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single, Matrix.diagonal]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single, Matrix.diagonal]
  · rw [StarSubalgebra.mem_centralizer_iff] at hz
    have h := (hz _ rfl).1
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Matrix.single] at h01 h10
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, h01, h10.symm]

end Matrix

end Subfactor
