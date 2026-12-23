import Canon.Skein.Cluster.Ensemble.Seed
import Canon.Cluster.Feed
import Canon.Cluster.FeedEquivalence

/-!
# Feeds are the feeds of `Cluster.Feed`

`ClusterAlgebra.Feed` and `Cluster.Feed` are the same notion: one writes the skew symmetry with
the denominators cleared and the multipliers as integers, the other as quotients in `ℚ` with the
multipliers natural numbers. Along this identification `relabel` and `mutate` are the relabellings
and mutations of feed cluster transformations, and `ClusterEquivalent` is
`Cluster.RationalFeed.IsClusterEquivalent`.
-/

namespace ClusterAlgebra.Feed.ClusterFeedAgreement

open ClusterAlgebra
open Cluster.RationalFeed (ClusterTransformation IsClusterEquivalent)

universe u

variable {I : Type u} [Fintype I]

/-- The skew symmetry with the denominators cleared is that of the quotients. -/
theorem skew_div (i : Feed I) (a b : I) :
    (i.ε a b : ℚ) / i.d b = -((i.ε b a : ℚ) / i.d a) := by
  have h : (i.ε a b : ℚ) * i.d a = -(i.ε b a * i.d b) := by exact_mod_cast i.skew a b
  have ha : (i.d a : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos a).ne'
  have hb : (i.d b : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos b).ne'
  field_simp
  linear_combination h

/-- A feed as a `Cluster.Feed`. -/
def toClusterFeed (i : Feed I) : Cluster.Feed I where
  ε := i.ε
  d a := (i.d a).toNat
  d_pos a := by have := i.d_pos a; omega
  skew a b := by
    have h : ∀ c, (((i.d c).toNat : ℕ) : ℚ) = (i.d c : ℚ) := fun c => by
      exact_mod_cast Int.toNat_of_nonneg (i.d_pos c).le
    rw [h, h]
    exact skew_div i a b

/-- A `Cluster.Feed` as a feed. -/
def ofClusterFeed (f : Cluster.Feed I) : Feed I where
  ε := f.ε
  d a := f.d a
  d_pos a := by exact_mod_cast f.d_pos a
  skew a b := by
    have h := f.skew a b
    have ha : (f.d a : ℚ) ≠ 0 := by exact_mod_cast (f.d_pos a).ne'
    have hb : (f.d b : ℚ) ≠ 0 := by exact_mod_cast (f.d_pos b).ne'
    field_simp at h
    have : ((f.ε a b * f.d a : ℤ) : ℚ) = ((-(f.ε b a * f.d b) : ℤ) : ℚ) := by
      push_cast
      linear_combination h
    exact_mod_cast this

/-- The two notions of feed are equivalent, with the same matrix and the same multipliers. -/
def clusterFeedEquiv : Feed I ≃ Cluster.Feed I where
  toFun := toClusterFeed
  invFun := ofClusterFeed
  left_inv i := Feed.ext rfl (funext fun a => Int.toNat_of_nonneg (i.d_pos a).le)
  right_inv _ := rfl

/-- A feed as a feed with rational multipliers. -/
def toRational (i : Feed I) : Cluster.RationalFeed I where
  ε := i.ε
  d a := i.d a
  d_pos a := by exact_mod_cast i.d_pos a
  skew := skew_div i

theorem toRational_injective : Function.Injective (toRational : Feed I → Cluster.RationalFeed I) :=
  fun i j h => Feed.ext (by simpa [toRational] using congrArg Cluster.RationalFeed.ε h)
    (funext fun a => by simpa [toRational] using congrArg (fun f => Cluster.RationalFeed.d f a) h)

variable [DecidableEq I]

/-- `mutate` is the mutation of feed cluster transformations. -/
theorem toRational_mutate (i : Feed I) (k : I) :
    toRational (i.mutate k) = ClusterTransformation.mutation (toRational i) k := by
  refine Cluster.RationalFeed.ext (Matrix.ext fun a b => ?_) rfl
  simp only [toRational, Feed.mutate, ClusterTransformation.mutation,
    ClusterTransformation.mutationMatrix, Matrix.of_apply]
  by_cases hc : a = k ∨ b = k
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]
    rcases le_total 0 (i.ε a k) with h1 | h1 <;> rcases le_total 0 (i.ε k b) with h2 | h2 <;>
      simp [h1, h2, abs_of_nonneg, abs_of_nonpos] <;> ring_nf <;> omega

omit [DecidableEq I] in
/-- `relabel` is a relabelling of feed cluster transformations. -/
theorem isRelabelling_relabel (i : Feed I) (σ : Equiv.Perm I) :
    ClusterTransformation.IsRelabelling σ (toRational i) (toRational (i.relabel σ)) :=
  ⟨fun a b => by simp [toRational, Feed.relabel], fun a => by simp [toRational, Feed.relabel]⟩

/-- Relabellings commute with mutations. -/
theorem isRelabelling_mutation {J : Type u} [Finite J] {e : I ≃ J} {f : Cluster.RationalFeed I}
    {g : Cluster.RationalFeed J} (h : ClusterTransformation.IsRelabelling e f g) (k : I) :
    ClusterTransformation.IsRelabelling e (ClusterTransformation.mutation f k)
      (ClusterTransformation.mutation g (e k)) := by
  refine ⟨fun a b => ?_, h.2⟩
  simp only [ClusterTransformation.mutation, ClusterTransformation.mutationMatrix,
    Matrix.of_apply, e.injective.eq_iff, h.1]
  congr

/-- Every feed reached by a cluster transformation from a feed on `I` is, up to a bijection of
the index sets, cluster equivalent to it in the sense of `ClusterEquivalent`. -/
theorem exists_clusterEquivalent {i : Feed I} {J : Type u} [Finite J]
    {g : Cluster.RationalFeed J} (c : ClusterTransformation (toRational i) g) :
    ∃ (e : I ≃ J) (i' : Feed I), i.ClusterEquivalent i' ∧
      ClusterTransformation.IsRelabelling e (toRational i') g := by
  induction c with
  | nil => exact ⟨Equiv.refl I, i, Relation.ReflTransGen.refl, fun _ _ => rfl, fun _ => rfl⟩
  | mutate c k ih =>
    obtain ⟨e, i', hi, he⟩ := ih
    refine ⟨e, i'.mutate (e.symm k), hi.tail (Or.inl ⟨_, rfl⟩), ?_⟩
    rw [toRational_mutate]
    simpa using isRelabelling_mutation he (e.symm k)
  | relabel c σ h ih =>
    obtain ⟨e, i', hi, he⟩ := ih
    exact ⟨e.trans σ, i', hi, fun a b => (h.1 _ _).trans (he.1 a b),
      fun a => (h.2 _).trans (he.2 a)⟩

/-- `ClusterEquivalent` is cluster equivalence by feed cluster transformations. -/
theorem clusterEquivalent_iff (i j : Feed I) :
    i.ClusterEquivalent j ↔ IsClusterEquivalent (toRational i) (toRational j) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.nil⟩
    | tail _ hs ih =>
      obtain ⟨c⟩ := ih
      rcases hs with ⟨k, rfl⟩ | ⟨σ, rfl⟩
      · exact ⟨toRational_mutate _ k ▸ c.mutate k⟩
      · exact ⟨c.relabel σ (isRelabelling_relabel _ σ)⟩
  · rintro ⟨c⟩
    obtain ⟨e, i', hi, h1, h2⟩ := exists_clusterEquivalent c
    refine hi.tail (Or.inr ⟨e, Feed.ext (Matrix.ext fun a b => ?_) (funext fun a => ?_)⟩)
    · simpa [toRational, Feed.relabel] using h1 (e.symm a) (e.symm b)
    · simpa [toRational, Feed.relabel] using h2 (e.symm a)

end ClusterAlgebra.Feed.ClusterFeedAgreement
