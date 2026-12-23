import Canon.Skein.PoissonOrder.Basic
import Canon.Skein.PoissonOrder.Basic.Widening.FlatDegeneration
import Canon.Lemmas.ComplementaryLemmas.FlatDegeneration.QuantumTorus
import Canon.Lemmas.Poisson.PlaneBracket

/-!
# Tests for Poisson ideals, symplectic cores and Poisson orders

The running example is the affine plane with coordinate ring `K[x, y]` and the bracket
`{f, g} = w (∂f/∂x ∂g/∂y − ∂f/∂y ∂g/∂x)` for a fixed polynomial `w`
(`PoissonPlane.planeBracket w`). For `w = 1` this is the symplectic plane: its only Poisson ideals
are `0` and the whole ring, and the whole plane is one symplectic core. For a general `w ≠ 0` every
point of the curve `w = 0` is a symplectic core by itself and the complement of the curve is one
symplectic core.
-/

noncomputable section

open MvPolynomial PoissonPlane

namespace PoissonOrderBasicSanity

/-! ### Poisson ideals -/

section Ideals

variable {k Z : Type*} [CommRing k] [CommRing Z] [Algebra k Z] (P : PoissonAlgebra k Z)

/-- The zero ideal is a Poisson ideal. -/
theorem isPoissonIdeal_bot : P.IsPoissonIdeal ⊥ := by
  intro a ha b
  rw [Ideal.mem_bot] at ha
  simp [ha]

/-- The whole ring is a Poisson ideal. -/
theorem isPoissonIdeal_top : P.IsPoissonIdeal ⊤ :=
  fun _ _ _ => Submodule.mem_top

/-- An ideal is a Poisson ideal exactly when the bracket is well defined on residue classes
modulo the ideal, that is, when it descends to the quotient ring. -/
theorem isPoissonIdeal_iff_bracket_sub_mem (I : Ideal Z) :
    P.IsPoissonIdeal I ↔
      ∀ a a' b b' : Z, a - a' ∈ I → b - b' ∈ I → P.bracket a b - P.bracket a' b' ∈ I := by
  constructor
  · intro hI a a' b b' ha hb
    have e : P.bracket a b - P.bracket a' b' =
        P.bracket (a - a') b + P.bracket a' (b - b') := by
      simp only [map_sub, LinearMap.sub_apply]
      abel
    rw [e]
    exact I.add_mem (hI _ ha b) (bracket_mem_right P hI hb a')
  · intro h a ha b
    simpa using h a 0 b b (by simpa using ha) (by simp)

/-- The sum of two Poisson ideals is a Poisson ideal. -/
theorem isPoissonIdeal_sup {I J : Ideal Z} (hI : P.IsPoissonIdeal I) (hJ : P.IsPoissonIdeal J) :
    P.IsPoissonIdeal (I ⊔ J) := by
  intro a ha b
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add, LinearMap.add_apply]
  exact (I ⊔ J).add_mem (Ideal.mem_sup_left (hI x hx b)) (Ideal.mem_sup_right (hJ y hy b))

/-- The intersection of two Poisson ideals is a Poisson ideal. -/
theorem isPoissonIdeal_inf {I J : Ideal Z} (hI : P.IsPoissonIdeal I) (hJ : P.IsPoissonIdeal J) :
    P.IsPoissonIdeal (I ⊓ J) :=
  fun a ha b => ⟨hI a ha.1 b, hJ a ha.2 b⟩

/-- Any sum of Poisson ideals is a Poisson ideal. -/
theorem isPoissonIdeal_sSup {S : Set (Ideal Z)} (hS : ∀ I ∈ S, P.IsPoissonIdeal I) :
    P.IsPoissonIdeal (sSup S) :=
  bracket_mem_sSup P hS

/-- An ideal is a Poisson ideal as soon as the brackets of a set of generators with all elements
stay in it. -/
theorem isPoissonIdeal_span_iff (S : Set Z) :
    P.IsPoissonIdeal (Ideal.span S) ↔ ∀ s ∈ S, ∀ b : Z, P.bracket s b ∈ Ideal.span S :=
  ⟨fun h s hs b => h s (Ideal.subset_span hs) b, bracket_mem_span P⟩

/-- For the zero bracket every ideal is a Poisson ideal. -/
theorem isPoissonIdeal_of_bracket_eq_zero (h : ∀ a b : Z, P.bracket a b = 0) (I : Ideal Z) :
    P.IsPoissonIdeal I := by
  intro a _ b
  rw [h]
  exact I.zero_mem

/-- In the symplectic plane the ideal `(x)` is not a Poisson ideal: `{x, y} = 1`. -/
theorem not_isPoissonIdeal_span_X_symplectic :
    ¬ (planeBracket (1 : Plane ℂ)).IsPoissonIdeal (Ideal.span {X 0}) := by
  intro h
  have h1 := h (X 0) (Ideal.subset_span rfl) (X 1)
  rw [planeBracket_X_X] at h1
  exact one_notMem_span_X_zero h1

/-- For the bracket `{x, y} = w`, every ideal that contains `w` is a Poisson ideal. -/
theorem isPoissonIdeal_of_mem {w : Plane k} {I : Ideal (Plane k)} (h : w ∈ I) :
    (planeBracket w).IsPoissonIdeal I :=
  fun a _ b => planeBracket_mem_of_mem h a b

/-- For the bracket `{x, y} = x` on the complex plane, the ideal `(x)` of the line `x = 0` is a
Poisson ideal. -/
theorem isPoissonIdeal_span_X :
    (planeBracket (X 0 : Plane ℂ)).IsPoissonIdeal (Ideal.span {X 0}) :=
  isPoissonIdeal_of_mem (Ideal.subset_span rfl)

/-- For the bracket `{x, y} = x` on the complex plane, the ideal `(y)` of the line `y = 0` is not
a Poisson ideal: `{y, x} = -x`. -/
theorem not_isPoissonIdeal_span_X_one :
    ¬ (planeBracket (X 0 : Plane ℂ)).IsPoissonIdeal (Ideal.span {X 1}) := by
  intro h
  have h1 := h (X 1) (Ideal.subset_span rfl) (X 0)
  rw [planeBracket_X_zero, pderiv_X_self, mul_one] at h1
  exact X_zero_notMem_span_X_one (neg_mem_iff.mp h1)

/-- The Poisson ideals of the symplectic plane over a field of characteristic zero are the zero
ideal and the whole ring. -/
theorem isPoissonIdeal_symplectic_iff {K : Type*} [Field K] [CharZero K] (I : Ideal (Plane K)) :
    (planeBracket (1 : Plane K)).IsPoissonIdeal I ↔ I = ⊥ ∨ I = ⊤ := by
  constructor
  · exact eq_bot_or_eq_top_of_bracket_mem
  · rintro (rfl | rfl)
    · exact isPoissonIdeal_bot _
    · exact isPoissonIdeal_top _

/-- The only Poisson ideals of the complex symplectic plane are zero and the whole ring. -/
theorem isPoissonIdeal_complex_symplectic_iff (I : Ideal (Plane ℂ)) :
    (planeBracket (1 : Plane ℂ)).IsPoissonIdeal I ↔ I = ⊥ ∨ I = ⊤ :=
  isPoissonIdeal_symplectic_iff I

/-! ### The Poisson core of an ideal -/

/-- The Poisson core of an ideal is a Poisson ideal. -/
theorem isPoissonIdeal_poissonCore (I : Ideal Z) : P.IsPoissonIdeal (P.poissonCore I) :=
  isPoissonIdeal_sSup P fun _ hJ => hJ.1

/-- The Poisson core of an ideal lies in the ideal. -/
theorem poissonCore_le (I : Ideal Z) : P.poissonCore I ≤ I :=
  sSup_le fun _ hJ => hJ.2

/-- A Poisson ideal lies in the Poisson core of `I` exactly when it lies in `I`. -/
theorem le_poissonCore_iff {J : Ideal Z} (hJ : P.IsPoissonIdeal J) (I : Ideal Z) :
    J ≤ P.poissonCore I ↔ J ≤ I :=
  ⟨fun h => h.trans (poissonCore_le P I), fun h => le_sSup ⟨hJ, h⟩⟩

/-- The Poisson core of `I` is the largest Poisson ideal inside `I`, and the only one that is
largest. -/
theorem poissonCore_eq_iff (I J : Ideal Z) :
    P.poissonCore I = J ↔
      P.IsPoissonIdeal J ∧ J ≤ I ∧ ∀ J', P.IsPoissonIdeal J' → J' ≤ I → J' ≤ J := by
  constructor
  · rintro rfl
    exact ⟨isPoissonIdeal_poissonCore P I, poissonCore_le P I,
      fun J' hJ' h => (le_poissonCore_iff P hJ' I).mpr h⟩
  · rintro ⟨hJ, hJI, hmax⟩
    exact le_antisymm (hmax _ (isPoissonIdeal_poissonCore P I) (poissonCore_le P I))
      ((le_poissonCore_iff P hJ I).mpr hJI)

/-- An ideal is its own Poisson core exactly when it is a Poisson ideal. -/
theorem poissonCore_eq_self_iff (I : Ideal Z) : P.poissonCore I = I ↔ P.IsPoissonIdeal I :=
  ⟨fun h => h ▸ isPoissonIdeal_poissonCore P I,
    fun h => le_antisymm (poissonCore_le P I) ((le_poissonCore_iff P h I).mpr le_rfl)⟩

/-- For the bracket `{x, y} = w`, an ideal that contains `w` is its own Poisson core. -/
theorem poissonCore_of_mem {w : Plane k} {I : Ideal (Plane k)} (h : w ∈ I) :
    (planeBracket w).poissonCore I = I :=
  (poissonCore_eq_self_iff _ I).mpr (isPoissonIdeal_of_mem h)

/-- For the bracket `{x, y} = w` over a field of characteristic zero, the Poisson core of a point
off the curve `w = 0` is zero. -/
theorem poissonCore_of_notMem {K : Type*} [Field K] [CharZero K] {w : Plane K}
    (m : MaximalSpectrum (Plane K)) (h : w ∉ m.asIdeal) :
    (planeBracket w).poissonCore m.asIdeal = ⊥ :=
  eq_bot_of_bracket_mem_of_le (isPoissonIdeal_poissonCore _ _) m.isMaximal.isPrime
    (poissonCore_le _ _) h

/-! ### Symplectic cores -/

/-- Every point lies in its own symplectic core. -/
theorem mem_symplecticCore_self (m : MaximalSpectrum Z) : m ∈ P.symplecticCore m :=
  rfl

/-- Lying in the symplectic core of a point is a symmetric relation. -/
theorem mem_symplecticCore_comm (m m' : MaximalSpectrum Z) :
    m' ∈ P.symplecticCore m ↔ m ∈ P.symplecticCore m' :=
  eq_comm

/-- A point lies in the symplectic core of another exactly when their cores coincide: the cores
are the classes of an equivalence relation. -/
theorem symplecticCore_eq_iff_mem (m m' : MaximalSpectrum Z) :
    P.symplecticCore m' = P.symplecticCore m ↔ m' ∈ P.symplecticCore m := by
  constructor
  · intro h
    rw [← h]
    exact mem_symplecticCore_self P m'
  · intro h
    ext x
    change P.poissonCore x.asIdeal = P.poissonCore m'.asIdeal ↔
      P.poissonCore x.asIdeal = P.poissonCore m.asIdeal
    rw [show P.poissonCore m'.asIdeal = P.poissonCore m.asIdeal from h]

/-- Two symplectic cores are equal or disjoint. -/
theorem symplecticCore_eq_or_disjoint (m m' : MaximalSpectrum Z) :
    P.symplecticCore m = P.symplecticCore m' ∨
      Disjoint (P.symplecticCore m) (P.symplecticCore m') := by
  by_cases h : P.symplecticCore m = P.symplecticCore m'
  · exact Or.inl h
  · refine Or.inr (Set.disjoint_left.mpr fun x hx hx' => h ?_)
    rw [← (symplecticCore_eq_iff_mem P m x).mpr hx, ← (symplecticCore_eq_iff_mem P m' x).mpr hx']

/-- The symplectic cores cover the maximal spectrum; with the previous test they partition it. -/
theorem sUnion_symplecticCoresPartition : ⋃₀ P.symplecticCoresPartition = Set.univ :=
  Set.eq_univ_of_forall fun m => ⟨_, ⟨m, rfl⟩, mem_symplecticCore_self P m⟩

/-- For the zero bracket the symplectic core of a point is that point alone. -/
theorem symplecticCore_of_bracket_eq_zero (h : ∀ a b : Z, P.bracket a b = 0)
    (m : MaximalSpectrum Z) : P.symplecticCore m = {m} := by
  have hc (I : Ideal Z) : P.poissonCore I = I :=
    (poissonCore_eq_self_iff P I).mpr (isPoissonIdeal_of_bracket_eq_zero P h I)
  ext x
  change P.poissonCore x.asIdeal = P.poissonCore m.asIdeal ↔ x ∈ ({m} : Set _)
  rw [hc, hc, Set.mem_singleton_iff, MaximalSpectrum.ext_iff]

end Ideals

/-! ### Symplectic cores of the plane -/

section PlaneCores

variable {K : Type*} [Field K] [CharZero K]

/-- For the bracket `{x, y} = w` with `w ≠ 0` over a field of characteristic zero, the symplectic
core of a point of the curve `w = 0` is that point alone. -/
theorem symplecticCore_of_mem {w : Plane K} (hw : w ≠ 0) (m : MaximalSpectrum (Plane K))
    (h : w ∈ m.asIdeal) : (planeBracket w).symplecticCore m = {m} := by
  ext m'
  change (planeBracket w).poissonCore m'.asIdeal = (planeBracket w).poissonCore m.asIdeal ↔
    m' ∈ ({m} : Set _)
  rw [poissonCore_of_mem h, Set.mem_singleton_iff, MaximalSpectrum.ext_iff]
  by_cases h' : w ∈ m'.asIdeal
  · rw [poissonCore_of_mem h']
  · rw [poissonCore_of_notMem m' h']
    exact ⟨fun e => absurd ((Ideal.mem_bot).mp (e ▸ h)) hw, fun e => absurd (e ▸ h) h'⟩

/-- For the bracket `{x, y} = w` with `w ≠ 0` over a field of characteristic zero, the symplectic
core of a point off the curve `w = 0` is the complement of that curve. -/
theorem symplecticCore_of_notMem {w : Plane K} (hw : w ≠ 0) (m : MaximalSpectrum (Plane K))
    (h : w ∉ m.asIdeal) : (planeBracket w).symplecticCore m = {m' | w ∉ m'.asIdeal} := by
  ext m'
  change (planeBracket w).poissonCore m'.asIdeal = (planeBracket w).poissonCore m.asIdeal ↔
    w ∉ m'.asIdeal
  rw [poissonCore_of_notMem m h]
  by_cases h' : w ∈ m'.asIdeal
  · rw [poissonCore_of_mem h']
    exact ⟨fun e => absurd ((Ideal.mem_bot).mp (e ▸ h')) hw, fun e => absurd h' e⟩
  · rw [poissonCore_of_notMem m' h']
    exact ⟨fun _ => h', fun _ => rfl⟩

/-- The symplectic plane over a field of characteristic zero is a single symplectic core. -/
theorem symplecticCore_symplectic (m : MaximalSpectrum (Plane K)) :
    (planeBracket (1 : Plane K)).symplecticCore m = Set.univ := by
  have h1 (m' : MaximalSpectrum (Plane K)) : (1 : Plane K) ∉ m'.asIdeal :=
    (Ideal.ne_top_iff_one _).mp m'.isMaximal.ne_top
  rw [symplecticCore_of_notMem one_ne_zero m (h1 m)]
  exact Set.eq_univ_of_forall h1

/-- The symplectic cores of the plane with bracket `{x, y} = w`, `w ≠ 0`, read off on
coordinates: two points lie in one core exactly when `w` vanishes at neither, or they are the
same point of the curve `w = 0`. -/
theorem point_mem_symplecticCore_point_iff {w : Plane K} (hw : w ≠ 0) (a b a' b' : K) :
    point a' b' ∈ (planeBracket w).symplecticCore (point a b) ↔
      (eval ![a, b] w ≠ 0 ∧ eval ![a', b'] w ≠ 0) ∨
        (eval ![a, b] w = 0 ∧ a' = a ∧ b' = b) := by
  by_cases ha : eval ![a, b] w = 0
  · rw [symplecticCore_of_mem hw _ ((mem_point_iff a b w).mpr ha), Set.mem_singleton_iff,
      point_eq_point_iff]
    constructor
    · exact fun h => Or.inr ⟨ha, h⟩
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact absurd ha h1
      · exact h2
  · rw [symplecticCore_of_notMem hw _ (fun h => ha ((mem_point_iff a b w).mp h)),
      Set.mem_ofPred_eq, mem_point_iff]
    constructor
    · exact fun h => Or.inl ⟨ha, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h ha

/-- In the complex plane with bracket `{x, y} = x`, the points `(1, 0)` and `(2, 5)` lie in one
symplectic core. -/
theorem point_two_five_mem_symplecticCore :
    point (2 : ℂ) 5 ∈ (planeBracket (X 0 : Plane ℂ)).symplecticCore (point 1 0) :=
  (point_mem_symplecticCore_point_iff (X_ne_zero 0) _ _ _ _).mpr (Or.inl (by simp))

/-- In the complex plane with bracket `{x, y} = x`, the point `(0, 0)` of the line `x = 0` is not
in the symplectic core of `(1, 0)`. -/
theorem point_zero_zero_notMem_symplecticCore :
    point (0 : ℂ) 0 ∉ (planeBracket (X 0 : Plane ℂ)).symplecticCore (point 1 0) := by
  rw [point_mem_symplecticCore_point_iff (X_ne_zero 0)]
  simp

/-- In the complex plane with bracket `{x, y} = x`, the point `(1, 0)` is not in the symplectic
core of the point `(0, 0)` of the line `x = 0`. -/
theorem point_one_zero_notMem_symplecticCore :
    point (1 : ℂ) 0 ∉ (planeBracket (X 0 : Plane ℂ)).symplecticCore (point 0 0) := by
  rw [point_mem_symplecticCore_point_iff (X_ne_zero 0)]
  simp

/-- In the complex plane with bracket `{x, y} = x`, two different points of the line `x = 0` have
different symplectic cores. -/
theorem point_zero_one_notMem_symplecticCore :
    point (0 : ℂ) 1 ∉ (planeBracket (X 0 : Plane ℂ)).symplecticCore (point 0 0) := by
  rw [point_mem_symplecticCore_point_iff (X_ne_zero 0)]
  simp

/-- The complex symplectic plane is a single symplectic core. -/
theorem symplecticCore_complex_symplectic (m : MaximalSpectrum (Plane ℂ)) :
    (planeBracket (1 : Plane ℂ)).symplecticCore m = Set.univ :=
  symplecticCore_symplectic m

/-- The complex symplectic plane has exactly one symplectic core. -/
theorem symplecticCoresPartition_complex_symplectic :
    (planeBracket (1 : Plane ℂ)).symplecticCoresPartition = {Set.univ} := by
  ext S
  constructor
  · rintro ⟨m, rfl⟩
    exact symplecticCore_complex_symplectic m
  · rintro rfl
    exact ⟨point 0 0, symplecticCore_complex_symplectic _⟩

end PlaneCores

/-! ### Poisson orders -/

section Orders

variable {k Z : Type*} [CommRing k] [CommRing Z] [Algebra k Z] (P : PoissonAlgebra k Z)

/-- Every Poisson algebra is a Poisson order over itself: the derivation attached to `z` is the
Hamiltonian derivation `{z, ·}`. -/
def selfOrder : PoissonOrder P Z where
  toAlgHom := AlgHom.id k Z
  injective := Function.injective_id
  commute z a := Commute.all z a
  finite := ⟨{1}, fun a => ⟨fun _ => a, by simp⟩⟩
  derivation := P.bracket
  derivation_mul z a b := P.leibniz z a b
  derivation_toAlgHom _ _ := rfl

/-- The square matrices over a Poisson algebra form a Poisson order over the scalar matrices: the
Hamiltonian derivation of `z` acts on a matrix entry by entry. -/
def matrixOrder (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    PoissonOrder P (Matrix n n Z) where
  toAlgHom := Matrix.scalarAlgHom n k
  injective _ _ h := Matrix.scalar_inj.mp h
  commute z a := Matrix.scalar_commute z (fun r => Commute.all z r) a
  finite := by
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule Z (Matrix n n Z)).FG)
    refine ⟨s, fun a => ?_⟩
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp
      (hs ▸ Submodule.mem_top : a ∈ Submodule.span Z (s : Set (Matrix n n Z)))
    refine ⟨c, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.scalarAlgHom_apply, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  derivation := LinearMap.mk₂ k (fun z M => M.map (P.bracket z))
    (fun z z' M => by ext i j; simp)
    (fun c z M => by ext i j; simp)
    (fun z M M' => by ext i j; simp)
    (fun c z M => by ext i j; simp)
  derivation_mul z a b := by
    ext i j
    simp [Matrix.mul_apply, P.leibniz, Finset.sum_add_distrib]
  derivation_toAlgHom f g := by
    ext i j
    by_cases h : i = j <;> simp [h]

/-- Every Poisson algebra has a Poisson order over it, whatever its bracket. -/
theorem nonempty_poissonOrder_self : Nonempty (PoissonOrder P Z) :=
  ⟨selfOrder P⟩

variable {A : Type*} [Ring A] [Algebra k A] {P}

/-- In a Poisson order the algebra is a finitely generated module over the Poisson algebra. -/
theorem moduleFinite_of_poissonOrder (O : PoissonOrder P A) :
    @Module.Finite Z A _ _ (Module.compHom A (O.toAlgHom : Z →+* A)) := by
  let _ : Module Z A := Module.compHom A (O.toAlgHom : Z →+* A)
  obtain ⟨s, hs⟩ := O.finite
  refine ⟨⟨s, top_unique fun a _ => ?_⟩⟩
  obtain ⟨c, hc⟩ := hs a
  rw [hc]
  exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ (c x) (Submodule.subset_span hx)

/-- In a Poisson order the Poisson algebra maps into the centre. -/
theorem toAlgHom_mem_center (O : PoissonOrder P A) (z : Z) :
    O.toAlgHom z ∈ Subalgebra.center k A :=
  Subalgebra.mem_center_iff.mpr fun a => (O.commute z a).eq.symm

/-- The derivations of a Poisson order kill the unit. -/
theorem derivation_one (O : PoissonOrder P A) (z : Z) : O.derivation z 1 = 0 := by
  have h := O.derivation_mul z 1 1
  simp only [mul_one, one_mul] at h
  exact left_eq_add.mp h

/-- The derivations of a Poisson order determine the bracket: if they all vanish, the bracket is
zero. -/
theorem bracket_eq_zero_of_derivation_eq_zero (O : PoissonOrder P A)
    (h : ∀ (z : Z) (a : A), O.derivation z a = 0) (f g : Z) : P.bracket f g = 0 :=
  O.injective (by rw [← O.derivation_toAlgHom, h, map_zero])

/-- In every Poisson order over the complex symplectic plane the derivation attached to `x`
sends the image of `y` to `1 = {x, y}`, not to `-1 = {y, x}`. -/
theorem derivation_X_toAlgHom_X {B : Type*} [Ring B] [Algebra ℂ B]
    (O : PoissonOrder (planeBracket (1 : Plane ℂ)) B) :
    O.derivation (X 0) (O.toAlgHom (X 1)) = 1 := by
  rw [O.derivation_toAlgHom, planeBracket_X_X, map_one]

/-- The trivial ring is not a Poisson order over a nontrivial Poisson algebra: the map to the
algebra has to be injective. -/
theorem isEmpty_poissonOrder_of_subsingleton [Nontrivial Z] [Subsingleton A] :
    IsEmpty (PoissonOrder P A) :=
  ⟨fun O => zero_ne_one (O.injective (Subsingleton.elim (O.toAlgHom 0) (O.toAlgHom 1)))⟩

/-- The polynomial ring in one variable over a field is not a Poisson order over the field: it is
not a finitely generated module. -/
theorem isEmpty_poissonOrder_polynomial {F : Type*} [Field F] (Q : PoissonAlgebra F F) :
    IsEmpty (PoissonOrder Q (Polynomial F)) := by
  refine ⟨fun O => ?_⟩
  obtain ⟨s, hs⟩ := O.finite
  have hfin : Module.Finite F (Polynomial F) := by
    refine ⟨⟨s, top_unique fun a _ => ?_⟩⟩
    obtain ⟨c, hc⟩ := hs a
    rw [hc]
    refine Submodule.sum_mem _ fun x hx => ?_
    have e : O.toAlgHom (c x) * x = c x • x := by
      rw [Algebra.smul_def]
      exact congrArg (· * x) (O.toAlgHom.commutes (c x))
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  have := Module.Finite.finite_basis (Polynomial.basisMonomials F)
  exact not_finite ℕ

variable (P)

/-- The fibre ideal of the Poisson order of a Poisson algebra over itself is the given ideal. -/
theorem selfOrder_fiberIdeal (I : Ideal Z) : (selfOrder P).fiberIdeal I = I := by
  refine le_antisymm (fun x hx => ?_) fun x hx => TwoSidedIdeal.mem_asIdeal.mpr
    (TwoSidedIdeal.subset_span (s := (selfOrder P).toAlgHom '' I) ⟨x, hx, rfl⟩)
  have h : TwoSidedIdeal.span ((selfOrder P).toAlgHom '' I) ≤ I.toTwoSided :=
    TwoSidedIdeal.span_le.mpr (by
      rintro _ ⟨y, hy, rfl⟩
      exact Ideal.mem_toTwoSided.mpr hy)
  exact Ideal.mem_toTwoSided.mp (h (TwoSidedIdeal.mem_asIdeal.mp hx))

/-- The derivation of the matrix order differentiates a matrix entry by entry. -/
theorem matrixOrder_derivation_apply (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] (z : Z)
    (M : Matrix n n Z) (i j : n) :
    (matrixOrder P n).derivation z M i j = P.bracket z (M i j) :=
  rfl

/-- The `2 × 2` matrices over the complex plane with bracket `{x, y} = x` form a Poisson order
whose algebra is not commutative, and whose derivation attached to `x` sends the matrix with the
single entry `y` to the matrix with the single entry `x`. -/
theorem matrixOrder_not_commutative :
    (∃ a b : Matrix (Fin 2) (Fin 2) (Plane ℂ), a * b ≠ b * a) ∧
      (matrixOrder (planeBracket (X 0 : Plane ℂ)) (Fin 2)).derivation (X 0)
        (Matrix.of ![![X 1, 0], ![0, 0]]) = Matrix.of ![![X 0, 0], ![0, 0]] := by
  refine ⟨⟨Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0]], ?_⟩, ?_⟩
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1
  · ext i j
    rw [matrixOrder_derivation_apply]
    fin_cases i <;> fin_cases j <;> simp [planeBracket_X_X]

end Orders

/-! ### Equivariant Poisson orders -/

section Equivariant

variable {k Z : Type*} [CommRing k] [CommRing Z] [Algebra k Z] {P : PoissonAlgebra k Z}
  {G : Type*} [Group G] {A : Type*} [Ring A] [Algebra k A]

/-- A Poisson order is equivariant for the trivial action of any group. -/
def trivialEquivariant (G : Type*) [Group G] (O : PoissonOrder P A) :
    EquivariantPoissonOrder G P A where
  toPoissonOrder := O
  action := 1
  baseAction := 1
  action_toAlgHom _ _ := rfl
  derivation_action _ _ _ := rfl

/-- In an equivariant Poisson order the group acts on the Poisson algebra by automorphisms of
the bracket. -/
theorem baseAction_bracket (E : EquivariantPoissonOrder G P A) (g : G) (z w : Z) :
    E.baseAction g (P.bracket z w) = P.bracket (E.baseAction g z) (E.baseAction g w) := by
  apply E.injective
  have h : E.action g⁻¹ (E.toAlgHom (E.baseAction g w)) = E.toAlgHom w := by
    rw [E.action_toAlgHom, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      AlgEquiv.one_apply]
  rw [← E.action_toAlgHom, ← E.derivation_toAlgHom, ← E.derivation_toAlgHom,
    E.derivation_action, h]

theorem mem_pointAction_iff (E : EquivariantPoissonOrder G P A) (g : G) (x : MaximalSpectrum Z)
    (z : Z) : z ∈ (E.pointAction g x).asIdeal ↔ E.baseAction g⁻¹ z ∈ x.asIdeal :=
  Iff.rfl

/-- The unit of the group fixes every point. -/
theorem pointAction_one (E : EquivariantPoissonOrder G P A) (x : MaximalSpectrum Z) :
    E.pointAction 1 x = x := by
  apply MaximalSpectrum.ext
  ext z
  rw [mem_pointAction_iff, inv_one, map_one, AlgEquiv.one_apply]

/-- The group acts on the points: a product acts as the composite. -/
theorem pointAction_mul (E : EquivariantPoissonOrder G P A) (g h : G) (x : MaximalSpectrum Z) :
    E.pointAction (g * h) x = E.pointAction g (E.pointAction h x) := by
  apply MaximalSpectrum.ext
  ext z
  rw [mem_pointAction_iff, mem_pointAction_iff, mem_pointAction_iff, mul_inv_rev, map_mul,
    AlgEquiv.mul_apply]

/-- The preimage of a Poisson ideal under a group element is a Poisson ideal. -/
theorem isPoissonIdeal_comap_baseAction (E : EquivariantPoissonOrder G P A) (g : G) {I : Ideal Z}
    (hI : P.IsPoissonIdeal I) : P.IsPoissonIdeal (I.comap (E.baseAction g)) := by
  intro a ha b
  rw [Ideal.mem_comap, baseAction_bracket]
  exact hI _ ha _

/-- Taking the Poisson core commutes with the action of a group element. -/
theorem poissonCore_comap_baseAction (E : EquivariantPoissonOrder G P A) (g : G) (I : Ideal Z) :
    P.poissonCore (I.comap (E.baseAction g)) = (P.poissonCore I).comap (E.baseAction g) := by
  refine (poissonCore_eq_iff P _ _).mpr
    ⟨isPoissonIdeal_comap_baseAction E g (isPoissonIdeal_poissonCore P I),
      Ideal.comap_mono (poissonCore_le P I), fun J hJ hJI => ?_⟩
  have h1 : J.comap (E.baseAction g⁻¹) ≤ P.poissonCore I :=
    (le_poissonCore_iff P (isPoissonIdeal_comap_baseAction E g⁻¹ hJ) I).mpr fun z hz => by
      have h2 := hJI hz
      rwa [Ideal.mem_comap, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        AlgEquiv.one_apply] at h2
  intro z hz
  apply h1
  rw [Ideal.mem_comap, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    AlgEquiv.one_apply]
  exact hz

/-- A group element carries the symplectic core of a point onto the symplectic core of the image
point. -/
theorem pointAction_image_symplecticCore (E : EquivariantPoissonOrder G P A) (g : G)
    (x : MaximalSpectrum Z) :
    E.pointAction g '' P.symplecticCore x = P.symplecticCore (E.pointAction g x) := by
  ext y
  constructor
  · rintro ⟨m, hm, rfl⟩
    change P.poissonCore (m.asIdeal.comap (E.baseAction g⁻¹)) =
      P.poissonCore (x.asIdeal.comap (E.baseAction g⁻¹))
    rw [poissonCore_comap_baseAction, poissonCore_comap_baseAction,
      show P.poissonCore m.asIdeal = P.poissonCore x.asIdeal from hm]
  · intro hy
    refine ⟨E.pointAction g⁻¹ y, ?_, by rw [← pointAction_mul, mul_inv_cancel, pointAction_one]⟩
    have h1 : P.poissonCore y.asIdeal = P.poissonCore (x.asIdeal.comap (E.baseAction g⁻¹)) := hy
    change P.poissonCore (y.asIdeal.comap (E.baseAction g⁻¹⁻¹)) = P.poissonCore x.asIdeal
    rw [poissonCore_comap_baseAction, h1, poissonCore_comap_baseAction]
    ext z
    rw [Ideal.mem_comap, Ideal.mem_comap, ← AlgEquiv.mul_apply, ← map_mul, inv_inv,
      inv_mul_cancel, map_one, AlgEquiv.one_apply]

/-- The equivariant symplectic core of a point is the union of the symplectic cores of the points
of its orbit. -/
theorem equivariantSymplecticCore_eq_iUnion (E : EquivariantPoissonOrder G P A)
    (x : MaximalSpectrum Z) :
    E.equivariantSymplecticCore x = ⋃ g : G, P.symplecticCore (E.pointAction g x) :=
  Set.iUnion_congr fun g => pointAction_image_symplecticCore E g x

/-- The symplectic core of a point lies in its equivariant symplectic core. -/
theorem symplecticCore_subset_equivariantSymplecticCore (E : EquivariantPoissonOrder G P A)
    (x : MaximalSpectrum Z) : P.symplecticCore x ⊆ E.equivariantSymplecticCore x := by
  rw [equivariantSymplecticCore_eq_iUnion]
  intro m hm
  exact Set.mem_iUnion.mpr ⟨1, by rwa [pointAction_one]⟩

/-- For the trivial action the equivariant symplectic cores are the symplectic cores. -/
theorem equivariantSymplecticCore_trivialEquivariant (O : PoissonOrder P A)
    (x : MaximalSpectrum Z) :
    (trivialEquivariant G O).equivariantSymplecticCore x = P.symplecticCore x := by
  rw [equivariantSymplecticCore_eq_iUnion]
  have h (g : G) : (trivialEquivariant G O).pointAction g x = x :=
    MaximalSpectrum.ext (Ideal.ext fun z => Iff.rfl)
  simp only [h]
  exact Set.iUnion_const _

/-- For a weight `w` that changes sign when the coordinates are exchanged, the permutations of the
two coordinates make the plane with bracket `{x, y} = w` an equivariant Poisson order over
itself. -/
def swapOrder (w : Plane k) (hw : rename (Equiv.swap 0 1) w = -w) :
    EquivariantPoissonOrder (Equiv.Perm (Fin 2)) (planeBracket w) (Plane k) where
  toPoissonOrder := selfOrder (planeBracket w)
  action := swapAction k
  baseAction := swapAction k
  action_toAlgHom _ _ := rfl
  derivation_action g z a := by
    change (planeBracket w).bracket (swapAction k g z) a =
      swapAction k g ((planeBracket w).bracket z (swapAction k g⁻¹ a))
    rw [← swapAction_bracket hw, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      AlgEquiv.one_apply]

/-- Exchanging the coordinates moves the point `(a, b)` to the point `(b, a)`. -/
theorem pointAction_swap_point {K : Type*} [Field K] (w : Plane K)
    (hw : rename (Equiv.swap 0 1) w = -w) (a b : K) :
    (swapOrder w hw).pointAction (Equiv.swap 0 1) (point a b) = point b a := by
  apply MaximalSpectrum.ext
  ext f
  rw [mem_pointAction_iff, mem_point_iff, mem_point_iff, Equiv.swap_inv]
  exact (eval_rename_swap a b f).congr_left.trans Iff.rfl

/-- For the zero bracket on the complex plane, with the coordinates exchanged by the group, the
equivariant symplectic core of the point `(a, b)` consists of `(a, b)` and `(b, a)`. -/
theorem equivariantSymplecticCore_swapOrder_zero (a b : ℂ) :
    (swapOrder (0 : Plane ℂ) (by simp)).equivariantSymplecticCore (point a b) =
      {point a b, point b a} := by
  rw [equivariantSymplecticCore_eq_iUnion]
  have h0 (m : MaximalSpectrum (Plane ℂ)) :
      (planeBracket (0 : Plane ℂ)).symplecticCore m = {m} :=
    symplecticCore_of_bracket_eq_zero _ (fun f g => by simp [planeBracket_apply]) m
  ext m
  simp only [h0, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rcases perm_fin_two g with rfl | rfl
    · exact Or.inl (pointAction_one _ _)
    · exact Or.inr (pointAction_swap_point _ _ a b)
  · rintro (rfl | rfl)
    · exact ⟨1, (pointAction_one _ _).symm⟩
    · exact ⟨Equiv.swap 0 1, (pointAction_swap_point _ _ a b).symm⟩

/-- The equivariant symplectic core of `(1, 2)` for the zero bracket and the exchange of
coordinates contains `(2, 1)`, which is not in the symplectic core, and does not contain
`(1, 3)`. -/
theorem equivariantSymplecticCore_swapOrder_zero_one_two :
    point (2 : ℂ) 1 ∈ (swapOrder (0 : Plane ℂ) (by simp)).equivariantSymplecticCore (point 1 2) ∧
      point (2 : ℂ) 1 ∉ (planeBracket (0 : Plane ℂ)).symplecticCore (point 1 2) ∧
      point (1 : ℂ) 3 ∉
        (swapOrder (0 : Plane ℂ) (by simp)).equivariantSymplecticCore (point 1 2) := by
  rw [equivariantSymplecticCore_swapOrder_zero,
    symplecticCore_of_bracket_eq_zero _ (fun f g => by simp [planeBracket_apply])]
  simp [point_eq_point_iff]

/-- The exchange of the coordinates is an automorphism of the bracket `{x, y} = x - y`, so that
the plane with this bracket is an equivariant Poisson order with a bracket that is not zero. -/
theorem swapOrder_derivation_X :
    (swapOrder (X 0 - X 1 : Plane ℂ) (by simp)).derivation (X 0) (X 1) = X 0 - X 1 :=
  planeBracket_X_X _

/-- No equivariant Poisson order over the complex symplectic plane has a group element that
exchanges the two coordinates: the exchange changes the sign of the bracket. -/
theorem not_baseAction_swap {B : Type*} [Ring B] [Algebra ℂ B]
    (E : EquivariantPoissonOrder G (planeBracket (1 : Plane ℂ)) B) (g : G) :
    ¬ (E.baseAction g (X 0) = X 1 ∧ E.baseAction g (X 1) = X 0) := by
  rintro ⟨h0, h1⟩
  have h := baseAction_bracket E g (X 0) (X 1)
  rw [h0, h1, planeBracket_X_X, map_one, bracket_swap, planeBracket_X_X] at h
  have h2 := congrArg (eval ![(0 : ℂ), 0]) h
  norm_num at h2

end Equivariant

/-! ### Flat degenerations -/

section Flat

open PoissonOrderBasicWidening.FlatDegeneration LaurentPolynomial

variable {R Aq Z : Type*} [CommRing R] [Ring Aq] [Algebra R Aq] [CommRing Z]

/-- The parameter `q₁` of a flat degeneration vanishes in the commutative limit. -/
theorem reduceOne_q₁ (F : FlatDegeneration R Aq Z) : F.reduceOne (algebraMap R Aq F.q₁) = 0 :=
  RingHom.mem_ker.mp (F.ker_reduceOne ▸ Ideal.subset_span rfl)

/-- The derivation of a flat degeneration is computed by dividing the commutator of the lifts by
the parameter `t`: the result does not depend on how the quotient is taken, since `t` is not a
zero divisor. -/
theorem derivation_eq_mk (F : FlatDegeneration R Aq Z) (x : Z)
    (y : Aq ⧸ (TwoSidedIdeal.span {algebraMap R Aq F.t}).asIdeal) (d : Aq)
    (h : F.t • d = F.lift (F.toQuotient x) * F.lift y - F.lift y * F.lift (F.toQuotient x)) :
    F.derivation x y = Ideal.Quotient.mk _ d := by
  have hex : ∃ d : Aq,
      F.t • d = F.lift (F.toQuotient x) * F.lift y - F.lift y * F.lift (F.toQuotient x) :=
    ⟨d, h⟩
  simp only [FlatDegeneration.derivation, dif_pos hex]
  exact congrArg _ (F.smul_injective (hex.choose_spec.trans h.symm))

/-- The bracket of a flat degeneration corresponds to the derivation under the embedding of the
commutative limit, whenever the derivation stays in the image of that embedding. -/
theorem toQuotient_bracket (F : FlatDegeneration R Aq Z) (x y : Z)
    (h : F.derivation x (F.toQuotient y) ∈ Set.range F.toQuotient) :
    F.toQuotient (F.bracket x y) = F.derivation x (F.toQuotient y) :=
  Function.invFun_eq h

/-- A flat degeneration of the trivial ring has a trivial commutative limit: the reduction to
the limit is onto. -/
theorem isEmpty_flatDegeneration_of_subsingleton [Subsingleton Aq] [Nontrivial Z] :
    IsEmpty (FlatDegeneration R Aq Z) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨a, ha⟩ := F.reduceOne_surjective 1
  obtain ⟨b, hb⟩ := F.reduceOne_surjective 0
  exact one_ne_zero (ha ▸ hb ▸ congrArg F.reduceOne (Subsingleton.elim a b))

/-- In a flat degeneration at `q` with `N = 1` the two parameters agree: `t = q₁ = q - 1`. -/
theorem t_eq_q₁_of_N_eq_one (F : FlatDegenerationAt R Aq Z) (h : F.N = 1) : F.t = F.q₁ := by
  rw [F.t_eq, F.q₁_eq, h, one_smul, pow_one]

/-- In a flat degeneration at `q` the parameter `t` is `N (q ^ N - 1)` with `N` not zero. -/
theorem t_eq_and_N_ne_zero (F : FlatDegenerationAt R Aq Z) :
    F.t = (F.N : R) * (F.q ^ F.N - 1) ∧ F.N ≠ 0 :=
  ⟨by rw [F.t_eq, nsmul_eq_mul], Nat.one_le_iff_ne_zero.mp F.one_le_N⟩

/-- The Laurent polynomials over `ℚ` degenerate flatly at `q = T` with `N = 1`; the parameter is
`t = T - 1`. -/
theorem laurentAt_t : laurentAt.t = T 1 - 1 := by
  rw [laurentAt_constants.2.2.1, one_smul, pow_one]

/-- For the Laurent polynomials, which commute, the bracket on the limit vanishes. -/
theorem laurentAt_bracket (x y : ℚ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℚ[T;T⁻¹])}) :
    laurentAt.bracket x y = 0 :=
  bracket_laurentAt x y

end Flat

end PoissonOrderBasicSanity

/-! ### Flat degenerations at a root of unity -/

open ComplementaryLemmas

namespace ComplementaryLemmas.PoissonOrderBasicSanity

open LaurentPolynomial Polynomial

variable {R Aq Z : Type*} [CommRing R] [Ring Aq] [Algebra R Aq] [CommRing Z]

/-- The two-sided ideal generated by a scalar consists of its multiples. -/
theorem mem_span_algebraMap_iff (r : R) (a : Aq) :
    a ∈ (TwoSidedIdeal.span {algebraMap R Aq r}).asIdeal ↔ ∃ b : Aq, r • b = a := by
  constructor
  · intro ha
    have h : TwoSidedIdeal.span {algebraMap R Aq r} ≤
        TwoSidedIdeal.mk' {a | ∃ b : Aq, r • b = a} ⟨0, smul_zero r⟩
          (by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, smul_add r x y⟩)
          (by rintro _ ⟨x, rfl⟩; exact ⟨-x, smul_neg r x⟩)
          (by rintro x _ ⟨y, rfl⟩; exact ⟨x * y, (mul_smul_comm r x y).symm⟩)
          (by rintro _ y ⟨x, rfl⟩; exact ⟨x * y, (smul_mul_assoc r x y).symm⟩) :=
      TwoSidedIdeal.span_le.mpr (by
        rintro _ rfl
        exact (TwoSidedIdeal.mem_mk' ..).mpr ⟨1, (Algebra.algebraMap_eq_smul_one r).symm⟩)
    have h1 := h (TwoSidedIdeal.mem_asIdeal.mp ha)
    rwa [TwoSidedIdeal.mem_mk'] at h1
  · rintro ⟨b, rfl⟩
    rw [Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl)

/-- The commutator of any element with a lift from the commutative limit is a multiple of `t`. -/
theorem exists_smul_eq_commutator (F : FlatDegeneration R Aq Z) (x : Z) (a : Aq) :
    ∃ d : Aq, F.t • d = F.lift (F.toQuotient x) * a - a * F.lift (F.toQuotient x) := by
  refine (mem_span_algebraMap_iff F.t _).mp (Ideal.Quotient.eq.mp ?_)
  rw [map_mul, map_mul, F.mk_lift]
  exact F.commute x _

/-- At the root of unity `q` becomes `ζ`. -/
theorem toAtRoot_q_eq_toAtRoot_ζ (F : FlatDegenerationAt R Aq Z) :
    F.toAtRoot (Ideal.Quotient.mk _ (algebraMap R Aq F.q)) =
      F.toAtRoot (Ideal.Quotient.mk _ (algebraMap R Aq F.ζ)) := by
  refine Ideal.Quotient.eq.mpr ?_
  rw [← map_sub]
  exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span rfl)

/-- The commutative limit embeds into the algebra at the root of unity. -/
theorem injective_toAtRoot_comp_toQuotient (F : FlatDegenerationAt R Aq Z) :
    Function.Injective (F.toAtRoot.comp F.toQuotient) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (F.toQuotient z)
  refine F.eq_zero_of_mem_span z a ha (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  rwa [RingHom.comp_apply, ← ha] at hz

/-- The derivation at the root of unity is the class of the commutator with any representative,
divided by `t = N (q ^ N - 1)`. -/
theorem derivationAtRoot_mk (F : FlatDegenerationAt R Aq Z) (x : Z) (a d : Aq)
    (h : F.t • d = F.lift (F.toQuotient x) * a - a * F.lift (F.toQuotient x)) :
    F.derivationAtRoot x (F.toAtRoot (Ideal.Quotient.mk _ a)) =
      F.toAtRoot (Ideal.Quotient.mk _ d) := by
  change F.toAtRoot (F.derivation x (Function.surjInv _ _)) = _
  generalize hy : Function.surjInv F.toAtRoot_surjective
    (F.toAtRoot (Ideal.Quotient.mk _ a)) = y
  have h1 : F.toAtRoot (Ideal.Quotient.mk _ (F.lift y)) = F.toAtRoot (Ideal.Quotient.mk _ a) := by
    rw [F.mk_lift, ← hy]
    exact Function.surjInv_eq _ _
  obtain ⟨b, hb⟩ := (mem_span_algebraMap_iff _ _).mp (Ideal.Quotient.eq.mp h1)
  obtain ⟨e, he⟩ := exists_smul_eq_commutator F.toFlatDegeneration x b
  rw [PoissonOrderBasicSanity.derivation_eq_mk F.toFlatDegeneration x y (d + (F.q - F.ζ) • e)]
  · refine Ideal.Quotient.eq.mpr ((mem_span_algebraMap_iff _ _).mpr ⟨e, ?_⟩)
    rw [add_sub_cancel_left]
  · rw [smul_add, h, smul_comm, he, eq_add_of_sub_eq' hb.symm, mul_add, add_mul, smul_sub,
      mul_smul_comm, smul_mul_assoc]
    abel

/-- At the root of unity every element of the commutative limit acts by a derivation. -/
theorem derivationAtRoot_mul (F : FlatDegenerationAt R Aq Z) (x : Z) (a b : F.AtRoot) :
    F.derivationAtRoot x (a * b) = F.derivationAtRoot x a * b + a * F.derivationAtRoot x b := by
  obtain ⟨a, rfl⟩ := F.toAtRoot_surjective a
  obtain ⟨b, rfl⟩ := F.toAtRoot_surjective b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨d, hd⟩ := exists_smul_eq_commutator F.toFlatDegeneration x a
  obtain ⟨e, he⟩ := exists_smul_eq_commutator F.toFlatDegeneration x b
  rw [derivationAtRoot_mk F x a d hd, derivationAtRoot_mk F x b e he, ← map_mul, ← map_mul,
    derivationAtRoot_mk F x (a * b) (d * b + a * e), map_add, map_mul, map_mul, map_add, map_mul,
    map_mul]
  rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, hd, he]
  noncomm_ring

/-- At the root of unity the derivations restrict to the bracket `{·, ·}_N` of the commutative
limit. -/
theorem derivationAtRoot_toAtRoot (F : FlatDegenerationAt R Aq Z) (x y : Z) :
    F.derivationAtRoot x (F.toAtRoot (F.toQuotient y)) =
      F.toAtRoot (F.toQuotient (F.bracket x y)) := by
  obtain ⟨d, hd⟩ := exists_smul_eq_commutator F.toFlatDegeneration x (F.lift (F.toQuotient y))
  have h := PoissonOrderBasicSanity.derivation_eq_mk F.toFlatDegeneration x (F.toQuotient y) d hd
  rw [PoissonOrderBasicSanity.toQuotient_bracket F.toFlatDegeneration x y
    (h ▸ F.commutator_mem_range x y d hd.symm), h, ← F.mk_lift (F.toQuotient y)]
  exact derivationAtRoot_mk F x _ d hd

/-- **The quantum torus at a root of unity.**  The quantum torus of rank two over the Laurent
polynomials in `q` has a flat degeneration at every `ζ` with `ζ ^ N = 1`.  Its limit is the algebra
of functions on the torus of pairs of nonzero complex numbers, which embeds by raising the
generators to the `N`-th power.  The bracket does not depend on `N`: it is the linear part at
`q = 1` of the commutator of two generators. -/
theorem exists_flatDegenerationAt_quantumTorus {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (hζ : ζ ^ N = 1)
    {q : ℂ[T;T⁻¹]ˣ} (hq : (q : ℂ[T;T⁻¹]) = T 1) :
    ∃ F : FlatDegenerationAt ℂ[T;T⁻¹] (Skein.QuantumTorus ℂ[T;T⁻¹] q Skein.detForm)
        (AddMonoidAlgebra ℂ (ℤ × ℤ)),
      F.q = T 1 ∧ F.N = N ∧ F.ζ = LaurentPolynomial.C ζ ∧
      (∀ a, F.toQuotient (.single a 1) =
        Ideal.Quotient.mk _ (Skein.QuantumTorus.e q Skein.detForm a ^ N)) ∧
      ∀ a b, F.bracket (.single a 1) (.single b 1) =
        .single (a + b) (2 * (Skein.detForm a b : ℂ)) := by
  have hω (a b : ℤ × ℤ) : Skein.detForm b a = -Skein.detForm a b := by
    change b.1 * a.2 - b.2 * a.1 = -(a.1 * b.2 - a.2 * b.1)
    ring
  have hpow (a : ℤ × ℤ) : Skein.QuantumTorus.e q Skein.detForm (N • a) =
      Skein.QuantumTorus.e q Skein.detForm a ^ N := by
    have h := congrArg Units.val
      (Skein.QuantumTorus.eUnit_zpow (q := q) a (self_eq_neg.mp (hω a a)) N)
    rwa [zpow_natCast, Units.val_pow_eq_pow_val, Skein.QuantumTorus.coe_eUnit,
      Skein.QuantumTorus.coe_eUnit, natCast_zsmul, eq_comm] at h
  obtain ⟨F, hFq, hFN, hFζ, -, hF, hFb⟩ := FlatDegeneration.exists_quantumTorus hN hζ
    (E := ℤ × ℤ) (smul_right_injective _ hN) hω hq
  refine ⟨F, hFq, hFN, hFζ, fun a => ?_, fun a b => ?_⟩
  · rw [hF, map_one, one_smul, hpow]
  · rw [hFb, mul_one, mul_one]

/-- A commutative algebra over a field degenerates flatly as soon as its limit embeds into the
quotient by `t`: there are no commutators to divide. -/
theorem exists_flatDegeneration_of_comm (K : Type*) {A : Type*} [Field K] [CommRing A] [Algebra R A]
    [Algebra K A] (t q₁ : R) (ht : Function.Injective fun a : A => t • a) (ρ : A →+* Z)
    (hρ : Function.Surjective ρ) (hker : RingHom.ker ρ = Ideal.span {algebraMap R A q₁})
    (φ : Z →+* A ⧸ (TwoSidedIdeal.span {algebraMap R A t}).asIdeal) (hφ : Function.Injective φ) :
    ∃ F : FlatDegeneration R A Z, F.t = t ∧ F.q₁ = q₁ ∧
      ∀ (z : Z) (a : A), Ideal.Quotient.mk _ a = F.toQuotient z ↔ Ideal.Quotient.mk _ a = φ z := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective
    (Ideal.Quotient.mkₐ K (TwoSidedIdeal.span {algebraMap R A t}).asIdeal).toLinearMap
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective K _))
  refine ⟨{ t := t
            smul_injective := ht
            q₁ := q₁
            reduceOne := ρ
            reduceOne_surjective := hρ
            ker_reduceOne := hker
            toQuotient := φ
            injective := hφ
            commute := fun z y => Commute.all _ _
            lift := g.toAddMonoidHom
            mk_lift := fun y => LinearMap.congr_fun hg y
            commutator_mem_range := fun x y c h => ⟨0, ?_⟩ }, rfl, rfl, fun z a => Iff.rfl⟩
  rw [mul_comm, sub_self] at h
  rw [ht (h.symm.trans (smul_zero t).symm), map_zero, map_zero]

/-- The Laurent polynomials that vanish at `1` are the multiples of `T - 1`. -/
theorem ker_eval₂_one (K : Type*) [Field K] :
    RingHom.ker (LaurentPolynomial.eval₂ (RingHom.id K) 1) = Ideal.span {(T 1 - 1 : K[T;T⁻¹])} := by
  refine le_antisymm (fun f hf => ?_) ?_
  · rw [RingHom.mem_ker] at hf
    induction f using LaurentPolynomial.induction_on_mul_T with
    | _ p n =>
      rw [map_mul, eval₂_toLaurent, eval₂_T, one_zpow, Units.val_one, mul_one] at hf
      obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr (show Polynomial.IsRoot p 1 from hf)
      refine Ideal.mem_span_singleton'.mpr ⟨toLaurent r * T (-n), ?_⟩
      rw [map_mul, map_sub, toLaurent_X, toLaurent_C, map_one]
      ring
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [eval₂_T]

/-- **The embedding at the root of unity is a condition.**  Over the Laurent polynomials in `q` the
polynomial ring in one variable `x` has a flat degeneration with `N = 2` in which the commutative
limit embeds by `x ↦ (1 + q) x / 2`.  This is zero at `q = -1`, so that the degeneration gives
nothing at this root of unity. -/
theorem exists_flatDegeneration_ζ_ne :
    ∃ F : FlatDegeneration ℚ[T;T⁻¹] ℚ[T;T⁻¹][X] ℚ[X], F.t = 2 • (T 1 ^ 2 - 1) ∧ F.q₁ = T 1 - 1 ∧
      ∀ G : FlatDegenerationAt ℚ[T;T⁻¹] ℚ[T;T⁻¹][X] ℚ[X], G.toFlatDegeneration = F → G.ζ ≠ -1 := by
  let ε : ℚ[T;T⁻¹] →+* ℚ := LaurentPolynomial.eval₂ (RingHom.id ℚ) 1
  let e : ℚ[T;T⁻¹] := LaurentPolynomial.C (1 / 2) * (T 1 + 1)
  let ψ : ℚ[X] →+* ℚ[T;T⁻¹][X] :=
    Polynomial.eval₂RingHom (Polynomial.C.comp LaurentPolynomial.C) (Polynomial.C e * Polynomial.X)
  have hε : ε (T 1) = 1 := by simp [ε, eval₂_T]
  have hψ (f : ℚ[X]) : Polynomial.mapRingHom ε (ψ f) = f := by
    have h : (Polynomial.mapRingHom ε).comp ψ = RingHom.id ℚ[X] := by
      refine Polynomial.ringHom_ext' (RingHom.ext fun a => by simp [ψ, ε]) ?_
      rw [RingHom.comp_apply]
      have he : ε e = 1 := by
        rw [map_mul, map_add, hε, map_one, LaurentPolynomial.eval₂_C]
        norm_num
      simp [ψ, he]
    exact RingHom.congr_fun h f
  have ht : (2 • (T 1 ^ 2 - 1) : ℚ[T;T⁻¹]) ≠ 0 := fun h => by
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)) h
    rw [map_nsmul, map_sub, map_pow, eval₂_T, map_one, map_zero] at h1
    norm_num at h1
  have hεt : ε (2 • (T 1 ^ 2 - 1)) = 0 := by
    rw [map_nsmul, map_sub, map_pow, hε, map_one, one_pow, sub_self, nsmul_zero]
  have hker : RingHom.ker (Polynomial.mapRingHom ε) =
      Ideal.span {algebraMap ℚ[T;T⁻¹] ℚ[T;T⁻¹][X] (T 1 - 1)} := by
    rw [Polynomial.ker_mapRingHom, ker_eval₂_one, Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨F, hFt, hFq, hF⟩ := exists_flatDegeneration_of_comm ℚ (2 • (T 1 ^ 2 - 1)) (T 1 - 1)
    (smul_right_injective _ ht) (Polynomial.mapRingHom ε) (fun f => ⟨ψ f, hψ f⟩) hker
    ((Ideal.Quotient.mk _).comp ψ) fun f g h => by
      obtain ⟨b, hb⟩ := (mem_span_algebraMap_iff _ _).mp (Ideal.Quotient.eq.mp h)
      have h1 := congrArg (Polynomial.mapRingHom ε) hb
      rw [map_sub, hψ, hψ, Polynomial.smul_eq_C_mul, map_mul, Polynomial.coe_mapRingHom,
        Polynomial.map_C, hεt, map_zero, zero_mul] at h1
      exact sub_eq_zero.mp h1.symm
  refine ⟨F, hFt, hFq, fun G hG hζ => ?_⟩
  subst hG
  have hq : G.q = T 1 := by rw [← sub_add_cancel G.q 1, ← G.q₁_eq, hFq, sub_add_cancel]
  refine Polynomial.X_ne_zero (G.eq_zero_of_mem_span Polynomial.X (ψ Polynomial.X)
    ((hF _ _).mpr rfl) ((mem_span_algebraMap_iff _ _).mpr
      ⟨Polynomial.C (LaurentPolynomial.C (1 / 2)) * Polynomial.X, ?_⟩))
  rw [hq, hζ]
  simp [ψ, e, Polynomial.smul_eq_C_mul]
  ring

end ComplementaryLemmas.PoissonOrderBasicSanity

end
