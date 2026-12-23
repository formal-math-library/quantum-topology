import Canon.Topology.Knot.Khovanov.Cobordism
import Canon.Topology.Knot.Khovanov.Cobordism.ExtendedTQFT
import Canon.Topology.Knot.KhovanovRozansky.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.UnitInterval

universe u

open CategoryTheory MvPolynomial

namespace KhovanovRozansky

variable {I : Type} [Fintype I]

/-- The orientation map `s : I → ℤˣ`, with values `1` and `-1`, is *balanced*: as many points of
`I` go to `1` as to `-1`.
The source takes `I` finite. Here `I` is any type and each fibre is counted with `Nat.card`,
which is `0` on an infinite type: outside the source's domain an infinite fibre counts like an
empty one, so every constant map on an infinite set is balanced. The declarations below that use
a balanced map take `I` with a `Fintype` instance. -/
def IsBalanced (s : I → ℤˣ) : Prop := Nat.card {i // s i = 1} = Nat.card {i // s i = -1}

def zeroManifold (s : I → ℤˣ) (hs : IsBalanced s) : OrientedZeroManifold where
  Pt := I
  isPlus i := decide (s i = 1)
  balanced := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun i => by
      simp only [decide_eq_true_eq])).trans (hs.trans (Nat.card_congr
        (Equiv.subtypeEquivRight fun i => ?_)))
    rcases Int.units_eq_one_or (s i) with h | h <;>
      simp only [h, units_ne_neg_self, neg_units_ne_self, decide_true, decide_false,
        Bool.true_eq_false]

abbrev OneManifold (I : Type) [Fintype I] (s : I → ℤˣ) (hs : IsBalanced s) : Type :=
  OneCobordism (OrientedZeroManifold.std 0) (zeroManifold s hs)

namespace OneManifold

variable {s : I → ℤˣ} {hs : IsBalanced s}

def arcs (N : OneManifold I s hs) : {i // s i = -1} ≃ {i // s i = 1} :=
  (Equiv.subtypeEquivRight (q := fun i => (zeroManifold s hs).isPlus i = false) fun i => by
    rcases Int.units_eq_one_or (s i) with h | h <;>
      simp only [zeroManifold, h, units_ne_neg_self, neg_units_ne_self, decide_true,
        decide_false, Bool.true_eq_false]).trans ((Equiv.emptySum _ _).symm.trans (N.arc.trans
    ((Equiv.emptySum _ _).trans (Equiv.subtypeEquivRight fun i => by
      simp only [zeroManifold, decide_eq_true_eq]))))

def forwardArc (N : OneManifold I s hs) : N.space → Set N.space
  | .inl ⟨t, u⟩ => {y | ∃ u' : unitInterval, u ≤ u' ∧ y = .inl ⟨t, u'⟩}
  | .inr ⟨j, θ⟩ => {y | ∃ r ∈ Set.Icc (0 : ℝ) (1 / 2), y = .inr ⟨j, θ + r⟩}

end OneManifold

open OneManifold

variable {s : I → ℤˣ} {hs : IsBalanced s} {N₀ N₁ : OneManifold I s hs}

noncomputable def eulerChar (S : TwoCobordism N₀ N₁) : ℤ := ∑ᶠ k, S.euler k

noncomputable def parityShift (_S : TwoCobordism N₀ N₁) : ZMod 2 :=
  (Nat.card (OneCobordism.BoundaryCircle N₀ N₁) + Fintype.card I / 2 : ℕ)

noncomputable def degreeShift (n : ℕ) (S : TwoCobordism N₀ N₁) : ℤ :=
  ((n : ℤ) - 1) * (eulerChar S - (Fintype.card I / 2 : ℕ))

variable (k : Type u) [CommRing k] (n : ℕ)

noncomputable def arcFactorization (i j : I) :
    GradedFactorization (weightedHomogeneousSubmodule k fun _ : I => (2 : ℤ)) (n + 1)
      (X i ^ (n + 1) - X j ^ (n + 1)) :=
  (GradedFactorization.rankOne (∑ a ∈ Finset.range (n + 1), X i ^ a * X j ^ (n + 1 - 1 - a))
    (X i - X j) (1 - n) (by
      refine Submodule.sum_mem _ fun a ha => (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_
      convert ((isWeightedHomogeneous_X k (fun _ : I => (2 : ℤ)) i).pow a).mul
        ((isWeightedHomogeneous_X k (fun _ : I => (2 : ℤ)) j).pow (n + 1 - 1 - a)) using 1
      have := Finset.mem_range.1 ha
      simp only [nsmul_eq_mul]
      omega) (by
      have e : (1 - n : ℤ) + (n + 1) = 2 := by ring
      rw [e]
      exact sub_mem (isWeightedHomogeneous_X k _ i) (isWeightedHomogeneous_X k _ j))).congrPotential
    (geom_sum₂_mul _ _ _)

noncomputable def OneManifold.factorization (N : OneManifold I s hs) :
    GradedFactorization (weightedHomogeneousSubmodule k fun _ : I => (2 : ℤ)) (n + 1)
      (orientedPotential k n s) :=
  (GradedFactorization.tensorList
    (Sum.elim (fun t => X (N.arcs t).1 ^ (n + 1) - X t.1 ^ (n + 1)) fun _ : Fin N.circles => 0)
    (fun p => match p with
      | .inl t => arcFactorization k n (N.arcs t).1 t.1
      | .inr _ => circleFactorization n) Finset.univ.toList).congrPotential (by
    classical
    have key : ∀ i, ((s i : ℤ) : MvPolynomial I k) * X i ^ (n + 1) =
        (if s i = 1 then X i ^ (n + 1) else 0) - (if s i = -1 then X i ^ (n + 1) else 0) := by
      intro i
      rcases Int.units_eq_one_or (s i) with h | h <;>
        simp only [h, Units.val_one, Units.val_neg, Int.reduceNeg, Int.cast_neg, Int.cast_one,
          neg_mul, one_mul, ↓reduceIte, units_ne_neg_self, neg_units_ne_self, sub_zero, zero_sub]
    rw [Finset.sum_map_toList, Fintype.sum_sum_type, orientedPotential, Finset.sum_congr rfl
      fun i _ => key i, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_subtype _ (p := fun i => s i = 1) (by simp only [Finset.mem_filter,
        Finset.mem_univ, true_and, implies_true]),
      Finset.sum_subtype _ (p := fun i => s i = -1) (by simp only [Finset.mem_filter,
        Finset.mem_univ, true_and, implies_true]), ← N.arcs.sum_comp]
    simp only [Sum.elim_inl, Finset.sum_sub_distrib, Sum.elim_inr, Finset.sum_const_zero,
      add_zero]
    all_goals infer_instance)

def unitBall : Set ((ℝ × ℝ) × ℝ) := {v | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 ≤ 1}

structure BallTangle (p : I ↪ ℝ × ℝ) (s : I → ℤˣ) (hs : IsBalanced s) where
  onCircle : ∀ i, (p i).1 ^ 2 + (p i).2 ^ 2 = 1
  N : OneManifold I s hs
  emb : N.space → (ℝ × ℝ) × ℝ
  isEmbedding : Topology.IsEmbedding emb
  boundary : ∀ i, emb (N.boundary (.inr i)) = (p i, 0)
  interior : ∀ x, x ∉ Set.range N.boundary → (emb x).1.1 ^ 2 + (emb x).1.2 ^ 2 + (emb x).2 ^ 2 < 1
  regular : (∀ t, ∃ γ : ℝ → (ℝ × ℝ) × ℝ, ContDiff ℝ 1 γ ∧ (∀ u, deriv γ u ≠ 0) ∧
      ∀ u : unitInterval, emb (.inl ⟨t, u⟩) = γ u) ∧
    ∀ j, ∃ γ : ℝ → (ℝ × ℝ) × ℝ, ContDiff ℝ 1 γ ∧ (∀ u, deriv γ u ≠ 0) ∧
      ∀ θ : ℝ, emb (.inr ⟨j, θ⟩) = γ θ

structure TangleCobordism {p : I ↪ ℝ × ℝ} {s : I → ℤˣ} {hs : IsBalanced s}
    (L₀ L₁ : BallTangle p s hs) where
  carrier : Set (((ℝ × ℝ) × ℝ) × ℝ)
  isCompact : IsCompact carrier
  subset : carrier ⊆ unitBall ×ˢ Set.Icc 0 1
  collar : ∃ ε > 0, ∀ q : ((ℝ × ℝ) × ℝ) × ℝ,
    (q.2 ∈ Set.Icc 0 ε → (q ∈ carrier ↔ q.1 ∈ Set.range L₀.emb)) ∧
      (q.2 ∈ Set.Icc (1 - ε) 1 → (q ∈ carrier ↔ q.1 ∈ Set.range L₁.emb))
  side : ∀ q ∈ carrier, q.1 ∉ interior unitBall ↔ ∃ i, q.1 = (p i, 0)
  locallyEuclidean : ∀ q ∈ carrier, q.1 ∈ interior unitBall → q.2 ∈ Set.Ioo 0 1 →
    ∃ V, IsOpen V ∧ q ∈ V ∧ Nonempty ((carrier ∩ V : Set _) ≃ₜ ℝ × ℝ)
  sideChart : ∀ q ∈ carrier, q.1 ∉ interior unitBall → q.2 ∈ Set.Ioo 0 1 →
    ∃ V, IsOpen V ∧ q ∈ V ∧ ∃ e : (carrier ∩ V : Set _) ≃ₜ ℝ × Set.Ici (0 : ℝ),
      ∀ x : (carrier ∩ V : Set _), x.1 = q → ((e x).2 : ℝ) = 0
  orientation : Khovanov.SurfaceOrientation carrier
  orientation_boundary : ∀ (q : carrier) (L : BallTangle p s hs) (x : L.N.space),
    (L = L₀ ∧ q.1.2 = 0 ∨ L = L₁ ∧ q.1.2 = 1) → q.1.1 = L.emb x →
    ∀ w ∈ posTangentConeAt (L.emb '' L.N.forwardArc x) (L.emb x), w ≠ 0 →
    let u : Fin 4 → ℝ := ![w.1.1, w.1.2, w.2, 0]
    ∃ c > 0, orientation.toFun q =
      fun a b => c * (u a * (if b = 3 then 1 else 0) - u b * (if a = 3 then 1 else 0))

def TangleCobordism.IsIsotopy {p : I ↪ ℝ × ℝ} {s : I → ℤˣ} {hs : IsBalanced s}
    {L₀ L₁ : BallTangle p s hs} (S S' : TangleCobordism L₀ L₁)
    (H : unitInterval → ((ℝ × ℝ) × ℝ) × ℝ ≃ₜ ((ℝ × ℝ) × ℝ) × ℝ) : Prop :=
  let B : Set (((ℝ × ℝ) × ℝ) × ℝ) := unitBall ×ˢ Set.Icc (0 : ℝ) 1
  Continuous (fun q : unitInterval × (((ℝ × ℝ) × ℝ) × ℝ) => H q.1 q.2) ∧
    (∀ t, ContDiffOn ℝ 1 (H t) B ∧ ContDiffOn ℝ 1 (H t).symm B) ∧
    (ContinuousOn
        (fun q : unitInterval × (((ℝ × ℝ) × ℝ) × ℝ) => fderivWithin ℝ (H q.1) B q.2)
        (Set.univ ×ˢ B) ∧
      ContinuousOn
        (fun q : unitInterval × (((ℝ × ℝ) × ℝ) × ℝ) => fderivWithin ℝ (H q.1).symm B q.2)
        (Set.univ ×ˢ B)) ∧
    (∀ q, H 0 q = q) ∧ (∀ t q, q ∉ interior unitBall ×ˢ Set.Ioo 0 1 → H t q = q) ∧
    H 1 '' S.carrier = S'.carrier ∧
    ∀ (q : S.carrier) (q' : S'.carrier), q'.1 = H 1 q.1 →
      let e : Fin 4 → ((ℝ × ℝ) × ℝ) × ℝ :=
        ![(((1, 0), 0), 0), (((0, 1), 0), 0), (((0, 0), 1), 0), (((0, 0), 0), 1)]
      let c : ((ℝ × ℝ) × ℝ) × ℝ → Fin 4 → ℝ := fun v => ![v.1.1.1, v.1.1.2, v.1.2, v.2]
      ∃ r > 0, S'.orientation.toFun q' = fun a b => r * ∑ i, ∑ j,
        c (fderivWithin ℝ (H 1) B q.1 (e i)) a * S.orientation.toFun q i j *
          c (fderivWithin ℝ (H 1) B q.1 (e j)) b

def TangleCobordism.IsIsotopic {p : I ↪ ℝ × ℝ} {s : I → ℤˣ} {hs : IsBalanced s}
    {L₀ L₁ : BallTangle p s hs} (S S' : TangleCobordism L₀ L₁) : Prop :=
  ∃ H : unitInterval → ((ℝ × ℝ) × ℝ) × ℝ ≃ₜ ((ℝ × ℝ) × ℝ) × ℝ, S.IsIsotopy S' H

end KhovanovRozansky
