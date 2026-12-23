import Canon.Analysis.SpecialFunctions.Dilogarithm
import Canon.RingTheory.KTheory.Bloch
import Canon.Skein.Cluster.FockGoncharov.Ensemble
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.PrimeMultiplicity


noncomputable section

open scoped LinearAlgebra.Projectivization

abbrev PolygonDiagonal (n : ℕ) : Type :=
  {p : Fin (n + 3) × Fin (n + 3) // p.1.val + 1 < p.2.val ∧ (p.1.val = 0 → p.2.val < n + 2)}

abbrev PolygonDiagonal.Crosses {n : ℕ} (d e : PolygonDiagonal n) : Prop :=
  d.1.1 < e.1.1 ∧ e.1.1 < d.1.2 ∧ d.1.2 < e.1.2 ∨ e.1.1 < d.1.1 ∧ d.1.1 < e.1.2 ∧ e.1.2 < d.1.2

def PolygonDiagonal.clockwiseIndex {n : ℕ} (E : PolygonDiagonal n) (v : Fin (n + 3)) : ℕ :=
  ((if E.1.1 = v then E.1.2 else E.1.1) - v).val

structure PolygonTriangulation (n : ℕ) where
  diagonals : Finset (PolygonDiagonal n)
  noncrossing : ∀ d ∈ diagonals, ∀ e ∈ diagonals, ¬d.Crosses e
  maximal : ∀ d : PolygonDiagonal n, (∀ e ∈ diagonals, ¬d.Crosses e) → d ∈ diagonals

namespace PolygonTriangulation

variable {n : ℕ} (T : PolygonTriangulation n)

abbrev Diagonal : Type := {E : PolygonDiagonal n // E ∈ T.diagonals}

abbrev IsNextAt (v : Fin (n + 3)) (E F : PolygonDiagonal n) : Prop :=
  (v = E.1.1 ∨ v = E.1.2) ∧ (v = F.1.1 ∨ v = F.1.2) ∧ E.clockwiseIndex v < F.clockwiseIndex v ∧
    ∀ G ∈ T.diagonals, (v = G.1.1 ∨ v = G.1.2) →
      ¬(E.clockwiseIndex v < G.clockwiseIndex v ∧ G.clockwiseIndex v < F.clockwiseIndex v)

def adjacency (E F : T.Diagonal) : ℤ :=
  (if ∃ v, T.IsNextAt v F.1 E.1 then 1 else 0) - if ∃ v, T.IsNextAt v E.1 F.1 then 1 else 0

def seed : ClusterEnsemble.LatticeSeed T.Diagonal (T.Diagonal → ℤ) :=
  ClusterEnsemble.Seed.toLatticeSeed
    { frozen := ∅
      ε := Matrix.of fun E F => (T.adjacency E F : ℚ)
      ε_int := fun E F _ => ⟨T.adjacency E F, rfl⟩
      d := fun _ => 1
      d_pos := fun _ => one_pos
      gcd_d := fun ⟨E⟩ => Int.eq_one_of_dvd_one
        (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) (Finset.gcd_dvd (Finset.mem_univ E))
      skew := fun E F => by
        simp only [Matrix.of_apply, adjacency, Int.cast_sub, Int.cast_one, div_one]
        ring }

abbrev IsEdge (a b : Fin (n + 3)) : Prop :=
  a = b + 1 ∨ b = a + 1 ∨ ∃ E ∈ T.diagonals, E.1 = (a, b) ∨ E.1 = (b, a)

def quadrilateral (E : PolygonDiagonal n) : Fin 4 → Fin (n + 3) :=
  ![E.1.1, (Finset.univ.filter fun k =>
      E.1.1 < k ∧ k < E.1.2 ∧ T.IsEdge E.1.1 k ∧ T.IsEdge k E.1.2).sup id,
    E.1.2, (Finset.univ.filter fun l =>
      (l < E.1.1 ∨ E.1.2 < l) ∧ T.IsEdge E.1.2 l ∧ T.IsEdge l E.1.1).sup id]

def clusterXCoordinate {F : Type*} [Field F] (x : Fin (n + 3) → Fin 2 → F) (E : T.Diagonal) : F :=
  let v := x ∘ T.quadrilateral E.1
  BlochGroup.det2 (v 0) (v 1) * BlochGroup.det2 (v 2) (v 3) /
    (BlochGroup.det2 (v 0) (v 3) * BlochGroup.det2 (v 1) (v 2))

end PolygonTriangulation

def moduliSpacePointsLine (n : ℕ) (F : Type*) [Field F] :
    Set (MulAction.orbitRel.Quotient (Matrix.ProjGenLinGroup (Fin 2) F)
      (Fin (n + 3) → ℙ F (Fin 2 → F))) :=
  {c | ∃ x : Fin (n + 3) → ℙ F (Fin 2 → F), Function.Injective x ∧ Quotient.mk'' x = c}

def ENat.expNeg : Multiplicative ℕ∞ᵒᵈ →*₀ WithZero (Multiplicative ℤ) where
  toFun x := if OrderDual.ofDual x.toAdd = ⊤ then 0 else
    WithZero.exp (-((OrderDual.ofDual x.toAdd).toNat : ℤ))
  map_zero' := if_pos rfl
  map_one' := by
    simp only [toAdd_one, ofDual_zero, zero_ne_top, ↓reduceIte, toNat_zero, CharP.cast_eq_zero,
      neg_zero, WithZero.exp_zero]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ : ∃ a : ℕ∞, Multiplicative.ofAdd (OrderDual.toDual a) = x := ⟨_, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℕ∞, Multiplicative.ofAdd (OrderDual.toDual b) = y := ⟨_, rfl⟩
    induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe <;>
      simp only [OrderDual.toDual_top, Multiplicative.ofAdd_bot, toDual_natCast, toAdd_mul,
        Multiplicative.toAdd_bot, toAdd_ofAdd, ofDual_add, OrderDual.ofDual_bot, ofDual_natCast,
        add_top, top_add, ↓reduceIte, mul_zero, zero_mul, natCast_ne_top, toNat_natCast,
        WithZero.exp_neg, mul_comm, add_eq_top, or_self, ne_eq, not_false_eq_true, toNat_add,
        Nat.cast_add, neg_add_rev, WithZero.exp_add]

def ClusterAlgebra.coordinateValuation {I : Type*} (k : I) :
    Valuation (FractionRing (MvPolynomial I ℤ)) (WithZero (Multiplicative ℤ)) :=
  let v := (AddValuation.toValuation (multiplicity_addValuation
    (MvPolynomial.X_prime (R := ℤ) (i := k)))).map ENat.expNeg (@id (Monotone ENat.expNeg) <| by
      intro x y h
      obtain ⟨a, rfl⟩ : ∃ a : ℕ∞, Multiplicative.ofAdd (OrderDual.toDual a) = x := ⟨_, rfl⟩
      obtain ⟨b, rfl⟩ : ∃ b : ℕ∞, Multiplicative.ofAdd (OrderDual.toDual b) = y := ⟨_, rfl⟩
      obtain ⟨c, rfl⟩ : ∃ c, a = b + c := le_iff_exists_add.1 (show b ≤ a from h)
      have hc : ENat.expNeg (Multiplicative.ofAdd (OrderDual.toDual c)) ≤ 1 := by
        change (if c = ⊤ then (0 : WithZero (Multiplicative ℤ)) else _) ≤ 1
        split_ifs
        · exact zero_le
        · rw [← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]; positivity
      exact (map_mul ENat.expNeg (Multiplicative.ofAdd (OrderDual.toDual b))
        (Multiplicative.ofAdd (OrderDual.toDual c))).trans_le (mul_le_of_le_one_right' hc))
  v.extendToLocalization (S := nonZeroDivisors (MvPolynomial I ℤ))
    (@id (nonZeroDivisors (MvPolynomial I ℤ) ≤ v.supp.primeCompl) <| by
    intro s hs h
    change (if (_ : ℕ∞) = ⊤ then (0 : WithZero (Multiplicative ℤ)) else _) = 0 at h
    split_ifs at h with h'
    · exact (emultiplicity_eq_top (a := (MvPolynomial.X k : MvPolynomial I ℤ)) (b := s)).1 h'
        (FiniteMultiplicity.of_prime_left MvPolynomial.X_prime (nonZeroDivisors.ne_zero hs))
    · exact WithZero.exp_ne_zero h)
    (FractionRing (MvPolynomial I ℤ))

namespace Complex
def blochWigner (z : ℂ) : ℝ := (dilog z).im + arg (1 - z) * Real.log ‖z‖

end Complex
