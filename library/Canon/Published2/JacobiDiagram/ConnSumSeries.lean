/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
import Canon.Lemmas.Links2.JacobiDiagram.ConnSumComm
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Connected sums of series of Jacobi diagrams along the components of a skeleton

Formal series of closed Jacobi diagrams form an algebra under the connected sum.  It acts on the
series of diagrams with legs on several sites, by connected sum along any component of the
skeleton, and a family of series, one for every component, acts by the connected sums along all
the components.

## Main definitions

* `Published2.JacobiDiagram.connSumSeries`: the connected sum of series along one component.
* `Published2.JacobiDiagram.connSumAll`: the connected sums of series along all the components.
-/

open Jacobi

noncomputable section

namespace Published2.JacobiDiagram

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  {κ : S → SiteKind}

section

variable (s : S) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
  (a b : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle))

private theorem sum_connSum_mem (x : GradedCompletion.space (TangleSpace.degreePart k κ)) (d : ℕ) :
    ∑ p ∈ Finset.antidiagonal d, TangleSpace.connSum k κ s hs
      (GradedCompletion.component _ p.1 a) (x.1 p.2) ∈ TangleSpace.degreePart k κ d := by
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [← Finset.mem_antidiagonal.1 hp]
  exact TangleSpace.connSum_mem_degreePart k κ s hs (a.2 p.1) (x.2 p.2)

private theorem sum_connSum_one (x : ℕ → TangleSpace k κ) (d : ℕ) :
    ∑ p ∈ Finset.antidiagonal d, TangleSpace.connSum k κ s hs (GradedCompletion.component
      (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) p.1 1) (x p.2) = x d := by
  refine (Finset.sum_eq_single (0, d) (fun p hp hpd => ?_) fun h => ?_).trans ?_
  · have h0 : p.1 ≠ 0 := fun h0 => hpd <| Prod.ext h0 <| by
      simpa [h0] using Finset.mem_antidiagonal.1 hp
    rw [GradedCompletion.component_one, if_neg h0, map_zero, LinearMap.zero_apply]
  · exact absurd (Finset.mem_antidiagonal.2 (zero_add d)) h
  · rw [GradedCompletion.component_zero_one, ClosedSpace.one_def]
    exact TangleSpace.connSum_empty_left k κ s hs _

private theorem sum_connSum_mul (x : ℕ → TangleSpace k κ) (d : ℕ) :
    ∑ p ∈ Finset.antidiagonal d, TangleSpace.connSum k κ s hs
      (GradedCompletion.component _ p.1 (a * b)) (x p.2) =
    ∑ p ∈ Finset.antidiagonal d, TangleSpace.connSum k κ s hs (GradedCompletion.component _ p.1 a)
      (∑ q ∈ Finset.antidiagonal p.2, TangleSpace.connSum k κ s hs
        (GradedCompletion.component _ q.1 b) (x q.2)) := by
  simp only [GradedCompletion.component_mul, ClosedSpace.mul_def, map_sum, LinearMap.sum_apply,
    TangleSpace.connSum_connSum, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) <;> aesop (add simp [add_assoc])

end

variable (k)

/-- The **connected sum of series of Jacobi diagrams along a component** `s` of the skeleton, a
circle or an interval.  A series `a` of closed diagrams and a series `x` of diagrams on the sites
`S` have the connected sum whose term of degree `d` is the sum of the connected sums along `s` of
the term of degree `i` of `a` and the term of degree `j` of `x`, over `i + j = d`.

In this way the series of diagrams on the sites `S` are a module over the algebra of the series of
closed diagrams, whose product is the connected sum.

See more: poirier-configuration-space-integral p.4
See more: cdm-vassiliev-book p.159
See more: le-murakami-universal-vk-arxiv p.10 -/
def connSumSeries (s : S) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) :
    GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) →ₐ[k]
      Module.End k (GradedCompletion.space (TangleSpace.degreePart k κ)) :=
  AlgHom.ofLinearMap
    (LinearMap.mk₂ k (fun a x => ⟨_, sum_connSum_mem s hs a x⟩)
      (fun a b x => Subtype.ext <| funext fun d => by simp [Finset.sum_add_distrib])
      (fun r a x => Subtype.ext <| funext fun d => by simp [Finset.smul_sum])
      (fun a x y => Subtype.ext <| funext fun d => by simp [Finset.sum_add_distrib])
      (fun r a x => Subtype.ext <| funext fun d => by simp [Finset.smul_sum]))
    (LinearMap.ext fun x => Subtype.ext <| funext <| sum_connSum_one s hs x.1)
    (fun a b => LinearMap.ext fun x => Subtype.ext <| funext <| sum_connSum_mul s hs a b x.1)

theorem connSumSeries_apply (s : S) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (a : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle))
    (x : GradedCompletion.space (TangleSpace.degreePart k κ)) (d : ℕ) :
    (connSumSeries k s hs a x).1 d = ∑ p ∈ Finset.antidiagonal d,
      TangleSpace.connSum k κ s hs (GradedCompletion.component _ p.1 a) (x.1 p.2) :=
  rfl

/-- Connected sums of series along two components of the skeleton, or along the same one,
commute. -/
theorem commute_connSumSeries {s t : S} (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (a b : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle)) :
    Commute (connSumSeries k s hs a) (connSumSeries k t ht b) := by
  refine LinearMap.ext fun x => Subtype.ext <| funext fun d => ?_
  simp only [Module.End.mul_apply, connSumSeries_apply, map_sum, Finset.sum_sigma',
    TangleSpace.connSum_connSum_comm hs ht]
  apply Finset.sum_nbij' (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, i + l), (i, l)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, i + l), (i, l)⟩) <;>
    aesop (add simp [add_assoc, add_left_comm])

/-- The **connected sums along all the components** of a skeleton of circles and intervals: a
family `a` of series of closed Jacobi diagrams, one for every component, acts on a series of
diagrams on the skeleton by successively taking the connected sum with `a s` along `s`, for all
the components `s`.  The order of the components does not matter, as these operations commute, and
families act one after the other by the connected sums with their products.

See more: le-murakami-universal-vk-arxiv p.10
See more: poirier-configuration-space-integral p.5 -/
def connSumAll [Fintype S] (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) :
    (S → GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle)) →*
      Module.End k (GradedCompletion.space (TangleSpace.degreePart k κ)) :=
  MonoidHom.noncommPiCoprod (fun s => (connSumSeries k s (hκ s)).toMonoidHom)
    fun s t _ a b => commute_connSumSeries k (hκ s) (hκ t) a b

end Published2.JacobiDiagram
