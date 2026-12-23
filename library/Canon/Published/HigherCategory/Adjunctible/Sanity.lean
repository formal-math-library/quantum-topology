import Canon.Published.HigherCategory.Adjunctible
import Canon.HigherCat.DualizableObject.Sanity

/-!
# Tests for adjunctible morphisms

Every `k`-morphism of `X` is adjunctible exactly when `X` admits adjoints for `k`-morphisms, and a
left or right adjoint can be chosen adjunctible again.  In the 2-category of the monotone self-maps
of an ordered set, where the adjoint pairs are the Galois connections, doubling an integer is
adjunctible and is not invertible.  The predecessor of a natural number has a left adjoint and a
right adjoint, but the right adjoint, the successor, has no right adjoint, so the predecessor is not
adjunctible.  When all 2-morphisms are invertible, only the invertible 1-morphisms are adjunctible.
-/

namespace Published.HigherCategory.Sanity

universe u

open CategoryTheory Simplicial Opposite HigherCat

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The adjunctible 1-morphisms are those in a chain of adjoints, as it is required of the
evaluation and the coevaluation of a fully dualizable object. -/
theorem isAdjunctible_iff_hasAdjointChain (f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsAdjunctible Y f ↔ IsTwoDualizableObject.HasAdjointChain Y f :=
  (hasAdjointChain_iff f).symm

/-- An adjunctible 1-morphism has a left adjoint that is adjunctible. -/
theorem exists_isAdjunctible_left {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : IsAdjunctible Y f) :
    ∃ l, AdmitsAdjoints.IsAdjointPair Y l f ∧ IsAdjunctible Y l := by
  simp only [isAdjunctible_iff_hasAdjointChain] at h ⊢
  exact h.exists_left

/-- An adjunctible 1-morphism has a right adjoint that is adjunctible. -/
theorem exists_isAdjunctible_right {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : IsAdjunctible Y f) :
    ∃ r, AdmitsAdjoints.IsAdjointPair Y f r ∧ IsAdjunctible Y r := by
  simp only [isAdjunctible_iff_hasAdjointChain] at h ⊢
  exact h.exists_right

/-- A class of 1-morphisms in which every member has a left adjoint and a right adjoint that
belong to the class consists of adjunctible 1-morphisms. -/
theorem isAdjunctible_of_closed (P : Set (((Y _⦋1⦌) _⦋0⦌) _⦋0⦌))
    (hP : ∀ f ∈ P, (∃ l ∈ P, AdmitsAdjoints.IsAdjointPair Y l f) ∧
      ∃ r ∈ P, AdmitsAdjoints.IsAdjointPair Y f r) {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (hf : f ∈ P) :
    IsAdjunctible Y f := by
  choose L hL hL' using fun f : P => (hP f f.2).1
  choose R hR hR' using fun f : P => (hP f f.2).2
  refine ⟨fun n => match n with
    | Int.ofNat k => ((fun f => ⟨R f, hR f⟩)^[k] (⟨f, hf⟩ : P) : P)
    | Int.negSucc k => ((fun f => ⟨L f, hL f⟩)^[k + 1] (⟨f, hf⟩ : P) : P), rfl, fun n => ?_⟩
  match n with
  | Int.ofNat k =>
    change AdmitsAdjoints.IsAdjointPair Y ((fun f => ⟨R f, hR f⟩)^[k] (⟨f, hf⟩ : P) : P)
      ((fun f => ⟨R f, hR f⟩)^[k + 1] (⟨f, hf⟩ : P) : P)
    rw [Function.iterate_succ_apply']
    exact hR' _
  | Int.negSucc 0 => exact hL' ⟨f, hf⟩
  | Int.negSucc (k + 1) =>
    change AdmitsAdjoints.IsAdjointPair Y ((fun f => ⟨L f, hL f⟩)^[k + 1 + 1] (⟨f, hf⟩ : P) : P)
      ((fun f => ⟨L f, hL f⟩)^[k + 1] (⟨f, hf⟩ : P) : P)
    rw [Function.iterate_succ_apply' (n := k + 1)]
    exact hL' _

/-- All `k`-morphisms are adjunctible exactly when there are adjoints for `k`-morphisms. -/
theorem forall_isAdjunctible_iff {N k : ℕ} (X : NUpleSimplicialSpace.{u} N) :
    (∀ f, IsAdjunctible (X.cells k) f) ↔ AdmitsAdjoints k X := by
  simp only [isAdjunctible_iff_hasAdjointChain]
  exact forall_hasAdjointChain_iff

/-- Identity 1-morphisms are adjunctible. -/
theorem isAdjunctible_id (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    IsAdjunctible Y (degenerateSimplex Y 1 x) :=
  (isAdjunctible_iff_hasAdjointChain _).2 (hasAdjointChain_degenerateSimplex x)

/-! ### Monotone maps -/

/-- In the 2-category of the monotone self-maps of a preorder, a map is adjunctible exactly when
it is a member of a family indexed by the integers in which every two consecutive maps form a
Galois connection. -/
theorem isAdjunctible_monotoneEnd_iff {P : Type u} [Preorder P] (f : P →o P) :
    IsAdjunctible (monoidNerve (MonotoneEnd P)) (monoidNerve.arrow ⟨f⟩) ↔
      ∃ g : ℤ → (P →o P), g 0 = f ∧ ∀ n, GaloisConnection (g n) (g (n + 1)) := by
  constructor
  · rintro ⟨g, h0, hg⟩
    refine ⟨fun n => ((monoidNerve.chain (g n)).1 0 1).toOrderHom,
      (congrArg (fun c => ((monoidNerve.chain c).1 0 1).toOrderHom) h0).trans
        (congrArg MonotoneEnd.toOrderHom (monoidNerve.chain_arrow _)), fun n => ?_⟩
    have h := hg n
    rw [← monoidNerve.arrow_chain (g n), ← monoidNerve.arrow_chain (g (n + 1))] at h
    exact (isAdjointPair_monotoneEnd_iff _ _).1 h
  · rintro ⟨g, rfl, hg⟩
    exact ⟨fun n => monoidNerve.arrow ⟨g n⟩, rfl, fun n =>
      (isAdjointPair_monotoneEnd_iff _ _).2 (hg n)⟩

/-- The map `m ↦ 2 m` of the integers. -/
def double : ℤ →o ℤ where
  toFun m := 2 * m
  monotone' a b h := by dsimp only; omega

/-- The chain of adjoints `⋯ ⊣ (m ↦ 2 m) ⊣ (m ↦ ⌊m / 2⌋) ⊣ (m ↦ 2 m + 1) ⊣ ⋯`: at an even place
`n` it has the map `m ↦ 2 m + n / 2`, at an odd place `n` the map `m ↦ ⌊(m - ⌊n / 2⌋) / 2⌋`. -/
def doubleChain (n : ℤ) : ℤ →o ℤ where
  toFun m := if n % 2 = 0 then 2 * m + n / 2 else (m - n / 2) / 2
  monotone' a b h := by dsimp only; split_ifs <;> omega

/-- Doubling an integer is adjunctible, and it is not invertible. -/
theorem isAdjunctible_double :
    IsAdjunctible (monoidNerve (MonotoneEnd ℤ)) (monoidNerve.arrow ⟨double⟩) ∧
      ¬ Function.Surjective double := by
  refine ⟨(isAdjunctible_monotoneEnd_iff double).2 ⟨doubleChain, ?_, fun n a b => ?_⟩, fun h => ?_⟩
  · ext m
    change (if (0 : ℤ) % 2 = 0 then 2 * m + 0 / 2 else (m - 0 / 2) / 2) = 2 * m
    split_ifs <;> omega
  · change (if n % 2 = 0 then 2 * a + n / 2 else (a - n / 2) / 2) ≤ b ↔
      a ≤ if (n + 1) % 2 = 0 then 2 * b + (n + 1) / 2 else (b - (n + 1) / 2) / 2
    split_ifs <;> omega
  · obtain ⟨m, hm⟩ := h 1
    change 2 * m = 1 at hm
    omega

/-- The predecessor of a natural number, with `0` as the predecessor of `0`. -/
def pred : ℕ →o ℕ where
  toFun m := m - 1
  monotone' a b h := by dsimp only; omega

/-- The predecessor has a left adjoint and a right adjoint.  It is not adjunctible, because its
right adjoint, the successor, has no right adjoint. -/
theorem not_isAdjunctible_pred :
    (∃ l, GaloisConnection l pred) ∧ (∃ r, GaloisConnection pred r) ∧
      ¬ IsAdjunctible (monoidNerve (MonotoneEnd ℕ)) (monoidNerve.arrow ⟨pred⟩) := by
  refine ⟨⟨fun m => if m = 0 then 0 else m + 1, fun a b => ?_⟩, ⟨fun m => m + 1, fun a b => ?_⟩,
    fun h => ?_⟩
  · change (if a = 0 then 0 else a + 1) ≤ b ↔ a ≤ b - 1
    split_ifs <;> omega
  · change a - 1 ≤ b ↔ a ≤ b + 1
    omega
  · obtain ⟨g, h0, hg⟩ := (isAdjunctible_monotoneEnd_iff pred).1 h
    have h1 : 1 ≤ g 1 0 := (hg 0 1 0).1 (by rw [h0]; exact le_rfl)
    have h2 : g 1 0 ≤ 0 := (hg 1 0 0).2 (Nat.zero_le _)
    omega

/-! ### Invertible 2-morphisms -/

/-- When every 2-morphism is invertible, the adjunctible 1-morphisms are the invertible ones. -/
theorem isAdjunctible_iff_isUnit {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M]
    [MulRightMono M] (hM : ∀ a b : M, a ≤ b → b ≤ a) (x : M) :
    IsAdjunctible (monoidNerve M) (monoidNerve.arrow x) ↔ IsUnit x := by
  constructor
  · intro h
    obtain ⟨r, hr, -⟩ := exists_isAdjunctible_right h
    exact (exists_isAdjointPair_right_iff_isUnit hM x).1 ⟨r, hr⟩
  · rintro ⟨y, rfl⟩
    have h := isAdjointPair_of_mul_eq_one (y : M) (y⁻¹ : Mˣ) y.mul_inv y.inv_mul
    refine isAdjunctible_of_closed {monoidNerve.arrow (y : M), monoidNerve.arrow ((y⁻¹ : Mˣ) : M)}
      ?_ (Set.mem_insert _ _)
    rintro f (rfl | rfl)
    · exact ⟨⟨_, Or.inr rfl, h.2⟩, ⟨_, Or.inr rfl, h.1⟩⟩
    · exact ⟨⟨_, Or.inl rfl, h.1⟩, ⟨_, Or.inl rfl, h.2⟩⟩

end Published.HigherCategory.Sanity
