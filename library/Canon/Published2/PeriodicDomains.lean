/-
The groups of periodic domains of pointed Heegaard diagrams and of multi-diagrams.
-/
import Canon.FloerAnalysis.MultiDiagram

/-!
# Groups of periodic domains

The circles of a Heegaard diagram cut its surface into regions, and a domain gives an integer to
every region.  It is periodic when it is bounded by whole circles and is zero at the basepoints.
Periodic domains can be added, so they form an abelian group: for a diagram of a closed
three-manifold with one basepoint it is isomorphic to the second homology of the manifold.

## Main definitions

* `Published2.PeriodicDomains.periodicDomains D`: the group of the periodic domains of a pointed
  diagram.
* `Published2.PeriodicDomains.multiPeriodicDomains D`: the group of the multi-periodic domains of a
  multi-diagram, whose boundary may run in all its families.
-/

namespace Published2.PeriodicDomains

open FloerAnalysis Manifold3

section

variable {S : Type*} [TopologicalSpace S] {A B b : Set S} {P Q : S → ℤ}

private theorem isPeriodicDomain_zero : IsPeriodicDomain Set.univ A B b 0 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩

private theorem isPeriodicDomain_add (hP : IsPeriodicDomain Set.univ A B b P)
    (hQ : IsPeriodicDomain Set.univ A B b Q) : IsPeriodicDomain Set.univ A B b (P + Q) :=
  ⟨fun x hx y hy => congrArg₂ (· + ·) (hP.1 x hx y hy) (hQ.1 x hx y hy),
    fun y hy => by simp [hP.2.1 y hy, hQ.2.1 y hy], fun p hp c hc q hq => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hP.2.2 p hp c hc q hq,
        hQ.2.2 p hp c hc q hq, add_zero]⟩

private theorem isPeriodicDomain_neg (hP : IsPeriodicDomain Set.univ A B b P) :
    IsPeriodicDomain Set.univ A B b (-P) :=
  ⟨fun x hx y hy => congrArg Neg.neg (hP.1 x hx y hy), fun y hy => by simp [hP.2.1 y hy],
    fun p hp c hc q hq => by
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hP.2.2 p hp c hc q hq, neg_zero]⟩

end

/-- The *group of periodic domains* of the pointed diagram `D`: the combinations of its regions with
integer coefficients whose boundary is a sum of whole lower and upper circles and whose coefficient
at every basepoint is zero.  Such a combination is given by the function on the surface whose value
on a region is its coefficient there and which is zero on the circles.

See more: ozsvath-szabo-holomorphic-disks p.13
Convention: zero at all `k` basepoints where the source has one; a domain is a function on the surface, taken to be zero on the circles, so that every domain is given by exactly one function. -/
def periodicDomains (D : PointedDiagram) : AddSubgroup (D.Surface → ℤ) where
  carrier := {P | IsPeriodicDomain Set.univ (circleSet D.lower) (circleSet D.upper)
    (Set.range D.w) P ∧ ∀ p ∈ circleSet D.lower ∪ circleSet D.upper, P p = 0}
  add_mem' hP hQ := ⟨isPeriodicDomain_add hP.1 hQ.1, fun p hp => by simp [hP.2 p hp, hQ.2 p hp]⟩
  zero_mem' := ⟨isPeriodicDomain_zero, fun _ _ => rfl⟩
  neg_mem' hP := ⟨isPeriodicDomain_neg hP.1, fun p hp => by simp [hP.2 p hp]⟩

/-- The *group of multi-periodic domains* of the multi-diagram `D`: the combinations of the regions
of all its circles with integer coefficients whose boundary is a sum of whole circles of its
families and whose coefficient at every basepoint is zero.  For three families these are the triply
periodic domains.

See more: ozsvath-szabo-holomorphic-disks p.60
Convention: zero at all `k` basepoints where the source has one; domains whose boundary runs only in some of the families are among them; a domain is a function on the surface, taken to be zero on the circles, so that every domain is given by exactly one function. -/
def multiPeriodicDomains {n : ℕ} (D : MultiDiagram n) : AddSubgroup (D.Surface → ℤ) where
  carrier := {P | D.IsMultiPeriodicDomain P ∧ ∀ i, ∀ p ∈ circleSet (D.curve i), P p = 0}
  add_mem' hP hQ := ⟨fun i => isPeriodicDomain_add (hP.1 i) (hQ.1 i),
    fun i p hp => by simp [hP.2 i p hp, hQ.2 i p hp]⟩
  zero_mem' := ⟨fun _ => isPeriodicDomain_zero, fun _ _ _ => rfl⟩
  neg_mem' hP := ⟨fun i => isPeriodicDomain_neg (hP.1 i), fun i p hp => by simp [hP.2 i p hp]⟩

end Published2.PeriodicDomains
