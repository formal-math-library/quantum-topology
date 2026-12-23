/-
Tests of Goldman's twist cocycles.
-/
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Canon.Lemmas.Links3.Goldman.DiagonalTorus
import Canon.Lemmas.Links3.Goldman.FoxChain
import Canon.Lemmas.Links3.Goldman.TwistCocycle
import Canon.Lemmas.SU2Rep.Goldman
import Canon.Lemmas.SU2Rep.SymplecticVolume
import Canon.Published3.Goldman.TraceVariation
import Canon.Published3.Goldman.TwistCocycle

/-!
# Twist cocycles, tested

For standard generators `a i`, `b i` of a surface group the direction of Goldman's twist flow along
the simple loop `a j` is a twist cocycle, for every Lie group, orthogonal structure and invariant
function.  The twist cocycles of a representation along a loop are a class of cocycles modulo the
coboundaries.  For the trace on the special linear group they are determined by the variation of the
trace.
-/

namespace Published3.TwistCocycleSanity

open Matrix
open scoped commutatorElement Manifold ContDiff

section Algebra

variable {k V π : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Group π]

/-- The contribution of one handle to the pairing of a cocycle with the twist along `a`. -/
theorem handle_pairing (ρ : Representation k π V) {B : LinearMap.BilinForm k V}
    (hB : ∀ g X Y, B (ρ g X) (ρ g Y) = B X Y) {v : π → V} (hv : ∀ a b, v (a * b) = v a + ρ a (v b))
    (P a b : π) {F : V} (hF : ρ a F = F) :
    B (v (P * a)) (ρ (P * a) (ρ b F)) - B (v (P * ⁅a, b⁆)) (ρ (P * ⁅a, b⁆) (ρ b F)) =
      B (v a) F := by
  have hmul (g h : π) (X : V) : ρ (g * h) X = ρ g (ρ h X) := by rw [map_mul]; rfl
  have hF' : ρ a⁻¹ F = F := by
    conv_lhs => rw [← hF, ← hmul, inv_mul_cancel, map_one]
    rfl
  have hinv (X : V) : B (ρ a⁻¹ X) F = B X F := by
    conv_lhs => rw [← hF', hB]
  have h1 : v 1 = 0 := by
    have h := hv 1 1
    rwa [mul_one, map_one, Module.End.one_apply, left_eq_add] at h
  have ha : v a⁻¹ = -ρ a⁻¹ (v a) := by
    rw [eq_neg_iff_add_eq_zero, ← hv, inv_mul_cancel, h1]
  have e1 : v (P * a) = v (P * a * b) + ρ (P * a * b) (v b⁻¹) := by
    rw [← hv, mul_inv_cancel_right]
  have e2 : v (P * ⁅a, b⁆) = v (P * a * b) + ρ (P * a * b) (v a⁻¹ + ρ a⁻¹ (v b⁻¹)) := by
    rw [← hv, ← hv, commutatorElement_def]
    exact congrArg v (by group)
  have e3 : ρ (P * a) (ρ b F) = ρ (P * a * b) F := (hmul _ _ _).symm
  have e4 : ρ (P * ⁅a, b⁆) (ρ b F) = ρ (P * a * b) F := by
    rw [← hmul, commutatorElement_def, show P * (a * b * a⁻¹ * b⁻¹) * b = P * a * b * a⁻¹ by group,
      hmul, hF']
  rw [e1, e2, e3, e4, ha]
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hB, hinv]
  abel

/-- The fundamental cycle is zero on all coboundaries. -/
theorem linearCombination_coboundary {g : ℕ} {a b : Fin g → π} (h : IsSurfaceGenerators a b)
    (f : π → V) : Finsupp.linearCombination ℤ (fun xy => f xy.1 + f xy.2 - f (xy.1 * xy.2))
      (surfaceFundamentalCycle a b) = 0 := by
  let P (i : ℕ) := ((List.ofFn fun i => ⁅a i, b i⁆).take i).prod
  have hP (i : Fin g) : P (i + 1) = P i * ⁅a i, b i⁆ := by
    simp only [P]
    rw [List.prod_take_succ _ _ (by simp), List.getElem_ofFn]
  have hg : P g = 1 := by
    rw [← SU2Rep.IsStandardGenerators.prod_ofFn_eq_one h]
    exact SU2Rep.prod_take_ofFn_self _
  have h1 : P 0 = 1 := by simp [P]
  rw [surfaceFundamentalCycle_eq, map_sum, ← sub_self (f 1)]
  nth_rw 1 [← h1]
  rw [← hg, ← Finset.sum_range_sub' (fun i => f (P i)), ← Fin.sum_univ_eq_sum_range
    (fun i => f (P i) - f (P (i + 1)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : P i * ⁅a i, b i⁆ * b i = P i * (a i * b i * (a i)⁻¹) := by
    rw [commutatorElement_def]
    group
  have h3 : P i * (a i * b i * (a i)⁻¹) * a i = P i * a i * b i := by group
  simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  simp only [P] at h2 h3 hP ⊢
  rw [h2, h3, hP]
  abel

end Algebra

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {m : LieGroup.OrthogonalStructure I G} {f : LieGroup.InvariantFunction I G}
  {π : Type*} [Group π] {φ : π →* G}

/-- The differential of an invariant function at `A` is invariant under `Ad A`. -/
theorem equivariantDifferential_adRepresentation (A : G) (X : GroupLieAlgebra I G) :
    f.equivariantDifferential A (LieGroup.adRepresentation I G A X) =
      f.equivariantDifferential A X := by
  have hc : MDifferentiableAt I I (fun B : G => A * B * A⁻¹) 1 :=
    ((contMDiff_mul_right (I := I) (n := ∞) (a := A⁻¹)).comp
      (contMDiff_mul_left (I := I) (n := ∞) (a := A))).contMDiffAt.mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun B : G => f (A * B)) 1 (f.equivariantDifferential A) :=
    ((f.contMDiff_toFun.comp ((contMDiff_mul_left (I := I) (n := ∞) (a := A)).of_le
      (by simp))).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun B : G => f (A * B)) (A * 1 * A⁻¹)
      (f.equivariantDifferential A) := by
    rw [mul_one, mul_inv_cancel]
    exact h1
  have h3 : (fun B : G => f (A * B)) ∘ (fun B : G => A * B * A⁻¹) = fun B => f (A * B) :=
    funext fun B => by
      rw [← f.apply_conj A (A * B)]
      exact congrArg f (by group)
  exact DFunLike.congr_fun (hasMFDerivAt_unique (h3 ▸ h2.comp (1 : G) hc.hasMFDerivAt) h1) X

/-- The variation of an invariant function at `A` is fixed by `Ad A`. -/
theorem adRepresentation_variation [FiniteDimensional ℝ E] (A : G) :
    LieGroup.adRepresentation I G A (m.variation f A) = m.variation f A := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hF (X : GroupLieAlgebra I G) : m.form (m.variation f A) X = f.equivariantDifferential A X :=
    LinearMap.BilinForm.apply_toDual_symm_apply _ X
  have hB (X Y : GroupLieAlgebra I G) : m.form (LieGroup.adRepresentation I G A X)
    (LieGroup.adRepresentation I G A Y) = m.form X Y := m.adjoint_invariant A X Y
  have hA (X : GroupLieAlgebra I G) : LieGroup.adRepresentation I G A
      (LieGroup.adRepresentation I G A⁻¹ X) = X := by
    have h := map_mul (LieGroup.adRepresentation I G) A A⁻¹
    rw [mul_inv_cancel, map_one] at h
    exact (DFunLike.congr_fun h X).symm
  refine sub_eq_zero.1 (m.nondegenerate.1 _ fun X => ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hF, ← hA X, hB, hF,
    equivariantDifferential_adRepresentation]

/-- **Goldman's twist flow along a nonseparating loop.**  For standard generators `a i`, `b i` the
cocycle that is zero on all of them but `b j`, where it is the variation of `f` at `φ(a j)` carried
along `b j`, is a twist cocycle along `a j`. -/
theorem isTwistCocycle_of_generators [FiniteDimensional ℝ E] {g : ℕ} {a b : Fin g → π}
    (hab : IsSurfaceGenerators a b) (j : Fin g) {u : π → GroupLieAlgebra I G}
    (hu : ∀ x y, u (x * y) = u x + LieGroup.adRepresentation I G (φ x) (u y))
    (ha : ∀ i, u (a i) = 0) (hb : ∀ i, i ≠ j → u (b i) = 0)
    (hj : u (b j) = LieGroup.adRepresentation I G (φ (b j)) (m.variationMap f (a j) φ)) :
    IsTwistCocycle m f a b φ (a j) u := by
  refine ⟨hab, hu, fun v hv => ?_⟩
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hF : m.form (v (a j)) (m.variationMap f (a j) φ) =
      f.equivariantDifferential (φ (a j)) (v (a j)) :=
    (m.isSymm.eq _ _).symm.trans (LinearMap.BilinForm.apply_toDual_symm_apply _ _)
  have h : Goldman.cupPairing I m.form φ (surfaceFundamentalCycle a b) v u =
      Finsupp.linearCombination ℤ
        (fun xy => m.form (v xy.1) (LieGroup.adRepresentation I G (φ xy.1) (u xy.2)))
        (surfaceFundamentalCycle a b) :=
    rfl
  rw [h, linearCombination_surfaceFundamentalCycle, Finset.sum_eq_single j, ← hF,
    ← handle_pairing ((LieGroup.adRepresentation I G).comp φ)
      (fun g => m.adjoint_invariant (φ g)) hv ((List.ofFn fun i => ⁅a i, b i⁆).take j).prod (a j)
        (b j) (F := m.variationMap f (a j) φ) (adRepresentation_variation (φ (a j)))]
  · simp [ha, hj]
  · intro i _ hi
    simp [ha, hb i hi]
  · simp

/-- A coboundary may be added to a twist cocycle. -/
theorem isTwistCocycle_add_coboundary {g : ℕ} {a b : Fin g → π} {α : π}
    {u : π → GroupLieAlgebra I G} (hu : IsTwistCocycle m f a b φ α u) (X : GroupLieAlgebra I G) :
    IsTwistCocycle m f a b φ α fun x => u x + (LieGroup.adRepresentation I G (φ x) X - X) := by
  have hmul (x y : π) (Y : GroupLieAlgebra I G) : LieGroup.adRepresentation I G (φ (x * y)) Y =
      LieGroup.adRepresentation I G (φ x) (LieGroup.adRepresentation I G (φ y) Y) := by
    rw [map_mul, map_mul]
    rfl
  have hB (g : G) (X Y) : m.form (LieGroup.adRepresentation I G g X)
    (LieGroup.adRepresentation I G g Y) = m.form X Y := m.adjoint_invariant g X Y
  obtain ⟨hab, hu, h⟩ := hu
  refine ⟨hab, fun x y => ?_, fun v hv => ?_⟩
  · simp only [hu x y, hmul, map_add, map_sub]
    abel
  · rw [← h v hv, ← sub_eq_zero, ← neg_eq_zero, ← linearCombination_coboundary hab fun x =>
        m.form (v x) (LieGroup.adRepresentation I G (φ x) X),
      Goldman.cupPairing, Goldman.cupPairing, ← Finsupp.sum_sub, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [← smul_sub, ← smul_neg, hv xy.1 xy.2, hmul]
    simp only [map_add, map_sub, LinearMap.add_apply, hB]
    congr 1
    abel

/-- The pairing of cocycles is skew. -/
theorem cupPairing_swap {g : ℕ} {a b : Fin g → π} (hab : IsSurfaceGenerators a b)
    {u v : π → GroupLieAlgebra I G}
    (hu : ∀ x y, u (x * y) = u x + LieGroup.adRepresentation I G (φ x) (u y))
    (hv : ∀ x y, v (x * y) = v x + LieGroup.adRepresentation I G (φ x) (v y)) :
    Goldman.cupPairing I m.form φ (surfaceFundamentalCycle a b) u v =
      -Goldman.cupPairing I m.form φ (surfaceFundamentalCycle a b) v u := by
  have hB (g : G) (X Y) : m.form (LieGroup.adRepresentation I G g X)
    (LieGroup.adRepresentation I G g Y) = m.form X Y := m.adjoint_invariant g X Y
  rw [eq_neg_iff_add_eq_zero, ← neg_eq_zero,
    ← linearCombination_coboundary hab fun x => m.form (u x) (v x),
    Goldman.cupPairing, Goldman.cupPairing, ← Finsupp.sum_add, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [← smul_add, ← smul_neg, hu xy.1 xy.2, hv xy.1 xy.2]
  simp only [map_add, LinearMap.add_apply, hB]
  rw [m.isSymm.eq (v xy.1) _]
  congr 1
  simp
  abel

/-- **Uniqueness.**  Two twist cocycles for the same function and loop differ by a coboundary. -/
theorem exists_coboundary [FiniteDimensional ℝ E] {g : ℕ} {φ : SurfaceGroup g →* G}
    {α : SurfaceGroup g} {u u' : SurfaceGroup g → GroupLieAlgebra I G}
    (hu : IsTwistCocycle m f (Goldman.surfaceA g) (Goldman.surfaceB g) φ α u)
    (hu' : IsTwistCocycle m f (Goldman.surfaceA g) (Goldman.surfaceB g) φ α u') :
    ∃ X, ∀ x, u' x = u x + (LieGroup.adRepresentation I G (φ x) X - X) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨hab, hu, h⟩ := hu
  obtain ⟨-, hu', h'⟩ := hu'
  have hw (x y) : (u' - u) (x * y) =
      (u' - u) x + ((LieGroup.adRepresentation I G).comp φ) x ((u' - u) y) := by
    simp only [Pi.sub_apply, hu x y, hu' x y, MonoidHom.comp_apply, map_sub]
    abel
  obtain ⟨X, hX⟩ := Goldman.exists_coboundary_of_forall_cup_eq_zero
    (ρ := (LieGroup.adRepresentation I G).comp φ) (B := m.form)
    (fun x => m.adjoint_invariant (φ x)) m.nondegenerate (fun X Y => (m.isSymm.eq Y X).symm) hw
    fun v hv => by
      have h0 : Goldman.cupPairing I m.form φ (surfaceFundamentalCycle (Goldman.surfaceA g)
          (Goldman.surfaceB g)) v (u' - u) = 0 := by
        rw [← sub_self (f.equivariantDifferential (φ α) (v α))]
        nth_rw 1 [← h' v hv]
        rw [← h v hv, Goldman.cupPairing, Goldman.cupPairing, Goldman.cupPairing, ← Finsupp.sum_sub]
        exact Finset.sum_congr rfl fun xy _ => by
          simp only [Pi.sub_apply, map_sub, smul_sub]
      rw [cupPairing_swap hab hv hw, neg_eq_zero] at h0
      rw [← h0, Goldman.handleSum_cup (fun x => m.adjoint_invariant (φ x)) hw hv]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
        (linearCombination_surfaceFundamentalCycle _ _ _).symm
      have hL (x) (Y : GroupLieAlgebra I G) : m.form (Goldman.leftTranslated
          ((LieGroup.adRepresentation I G).comp φ) (u' - u) x) Y =
            m.form ((u' - u) x) (LieGroup.adRepresentation I G (φ x) Y) := by
        rw [← m.adjoint_invariant (φ x)]
        refine congrArg (fun Z => m.form Z (LieGroup.adRepresentation I G (φ x) Y)) ?_
        have h1 := map_mul ((LieGroup.adRepresentation I G).comp φ) x x⁻¹
        rw [mul_inv_cancel, map_one] at h1
        exact (DFunLike.congr_fun h1 ((u' - u) x)).symm
      rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hL, hL, hL, hL]
      exact sub_add_sub_comm _ _ _ _ |>.trans (sub_sub _ _ _).symm
  exact ⟨X, fun x => by rw [← sub_eq_iff_eq_add']; exact hX x⟩

/-- A sphere has a trivial fundamental group, and so no twists. -/
theorem subsingleton_of_isTwistCocycle {a b : Fin 0 → π} {α : π} {u : π → GroupLieAlgebra I G}
    (h : IsTwistCocycle m f a b φ α u) : Subsingleton π := by
  have h1 := SU2Rep.IsStandardGenerators.closure_eq_top h.1
  rw [Set.range_eq_empty, Set.range_eq_empty, Set.union_self, Subgroup.closure_empty] at h1
  exact subsingleton_of_forall_eq 1 fun x => Subgroup.mem_bot.1 (h1 ▸ Subgroup.mem_top x)

end LieGroup

section Trace

open SpecialLinear
open scoped MatrixGroups Matrix.Norms.L2Operator

attribute [local instance] chartedSpace lieGroup

/-- The variation at `A` is fixed by the conjugation with every matrix that commutes with `A`. -/
theorem conj_traceVariation {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [CharZero K]
    {A P : SpecialLinearGroup n K} (h : Commute P A) :
    P.1 * (traceVariation A).1 * P⁻¹.1 = (traceVariation A).1 := by
  have hA : P.1 * A.1 = A.1 * P.1 := congrArg Subtype.val h
  have hP : P.1 * P⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel P)
  show P.1 * (A.1 - (A.1.trace / Fintype.card n) • 1) * P⁻¹.1 =
    A.1 - (A.1.trace / Fintype.card n) • 1
  rw [mul_sub, sub_mul, hA, mul_assoc, hP, mul_one, mul_smul_comm, mul_one, smul_mul_assoc, hP]

/-- **Example.**  On the torus the twist of a representation `φ` in `SL(2, ℂ)` along the first
generator, for the trace, is the cocycle `(k, l) ↦ l F`, with `F` the variation of the trace at the
image of that generator. -/
theorem isTwistCocycle_torus (φ : Multiplicative (ℤ × ℤ) →* SL(2, ℂ)) :
    IsTwistCocycle traceForm realTrace (fun _ : Fin 1 => Multiplicative.ofAdd (1, 0))
      (fun _ => Multiplicative.ofAdd (0, 1)) φ (Multiplicative.ofAdd (1, 0))
      fun x => x.toAdd.2 • ofSl (traceVariation (φ (Multiplicative.ofAdd (1, 0)))) := by
  have hF (g) : (φ g).1 * (traceVariation (φ (Multiplicative.ofAdd (1, 0)))).1 * (φ g)⁻¹.1 =
      (traceVariation (φ (Multiplicative.ofAdd (1, 0)))).1 :=
    conj_traceVariation ((Commute.all g _).map φ)
  refine isTwistCocycle_trace_iff.2 ⟨SU2Rep.torus_presentation, fun x y => ?_, fun v hv => ?_⟩
  · rw [map_zsmul, map_zsmul, map_zsmul, toMatrix_ofSl, mul_smul_comm, smul_mul_assoc, hF,
      ← add_smul, toAdd_mul, Prod.snd_add]
  · have h1 : toMatrix (v 1) = 0 := by simpa using hv 1 1
    have hc (x y : Multiplicative (ℤ × ℤ)) : ⁅x, y⁆ = 1 := (Commute.all x y).commutator_eq
    rw [linearCombination_surfaceFundamentalCycle, Fin.sum_univ_one]
    simp only [map_zsmul, toMatrix_ofSl, mul_smul_comm, smul_mul_assoc, hF, hc]
    simp [h1, trace_mul_comm (toMatrix _)]

/-- The cocycle zero is no twist cocycle when the function has a derivative. -/
theorem not_isTwistCocycle_zero :
    ¬ IsTwistCocycle traceForm realTrace (fun _ : Fin 1 => Multiplicative.ofAdd (1, 0))
      (fun _ => Multiplicative.ofAdd (0, 1)) diagonalTorus (Multiplicative.ofAdd (1, 0)) 0 := by
  rintro ⟨-, -, h⟩
  have h1 := h diagonalCocycle diagonalCocycle_mul
  rw [cupPairing_torus _ _ diagonalCocycle_one, equivariantDifferential_diagonal] at h1
  simp at h1

end Trace

end Published3.TwistCocycleSanity
