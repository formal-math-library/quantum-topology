/-
The series of configuration space integrals of a link in Euclidean three-space.
-/
import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Links2.LinkIntegral.Numbered
import Canon.Published2.LinkIntegral.Integral
import Canon.RingTheory.GradedCompletion
import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# The series of configuration space integrals of a link

Let `γ` be a link in `ℝ³`.  Its series is the sum, over the Jacobi diagrams `Γ` on its circles up
to isomorphism, of the class of `Γ` in the space of diagrams times the configuration space
integral of `Γ` on the link divided by the number of automorphisms of `Γ`.  The sum is finite in
every degree.

## Main definitions

* `Published2.LinkIntegral.diagramOn`: the diagram on circles given by a graph with numbered legs.
* `Published2.LinkIntegral.term`: the part of degree `n` of the series.
* `Published2.LinkIntegral.series`: the series.
-/

open Jacobi Jacobi.Diagram

noncomputable section

namespace Published2.LinkIntegral

variable {S : Type} [Fintype S] [LinearOrder S]

/-- The **Jacobi diagram on circles** given by a uni-trivalent graph `G` whose legs are numbered
circle by circle: there are `c i` legs on the circle `i`, and `(i, 0), (i, 1), …` is their order
along the circle.  Every component of the graph has to have a leg.

See more: poirier-configuration-space-integral p.2 -/
def diagramOn {t : ℕ} (c : S → ℕ) (G : Diagram (Fin t) (Σ i, Fin (c i))) (hG : G.IsLegLinked) :
    TangleDiagram S where
  V := Fin t
  L := Σ i, Fin (c i)
  graph := G
  legs i := (List.finRange (c i)).map (Sigma.mk i)
  legs_nodup i := (List.nodup_finRange _).map sigma_mk_injective
  legs_disjoint i j hij := List.disjoint_left.2 fun l hi hj => hij <| by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hi
    obtain ⟨_, -, h⟩ := List.mem_map.1 hj
    exact (congrArg Sigma.fst h).symm
  legs_cover l := ⟨l.1, List.mem_map.2 ⟨l.2, List.mem_finRange _, rfl⟩⟩
  linked_leg := hG

variable (k : Type*) [CommRing k] [Algebra ℝ k]

/-- The **part of degree `n` of the series of configuration space integrals** of a link `γ` in
`ℝ³` with components `S`: the sum of `I_γ(Γ) / |Γ| [Γ]` over the isomorphism classes of the Jacobi
diagrams `Γ` of degree `n` on the circles `S` without a loop, where `|Γ|` is the number of
automorphisms of `Γ`, which need not keep the orientations of the trivalent vertices.

It is written as the sum over the diagrams with numbered trivalent vertices, numbered half-edges
at each of them and legs numbered circle by circle in their order, divided by the number of these
numberings: the product of the integral and the class depends neither on the numbering nor on the
directions of the edges.

See more: poirier-configuration-space-integral p.3
See more: altschuler-freidel-vassiliev-knot-invariants p.8
Convention: automorphisms permute half-edges, so can exchange the edges of a double edge; Poirier has none, and these do not contribute; edges are directed from the lexicographically first half; coefficients in a real algebra. -/
def term (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    TangleSpace k fun _ : S => SiteKind.circle :=
  ∑ p ∈ Finset.antidiagonal (2 * n), ∑ c ∈ (Finset.univ : Finset S).piAntidiag p.2,
    ∑ᶠ G : {G : Diagram (Fin p.1) (Σ i, Fin (c i)) // G.IsLoopFree ∧ G.IsLegLinked},
      algebraMap ℝ k
          (integral gaussForm (diagramOn c G.1 G.2.2) (firstHalves G.1) γ / numberings p.1 c) •
        TangleSpace.of k _ (diagramOn c G.1 G.2.2)

theorem term_mem_degreePart (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    term k γ n ∈ TangleSpace.degreePart k (fun _ : S => SiteKind.circle) n := by
  refine Submodule.sum_mem _ fun p hp => Submodule.sum_mem _ fun c hc =>
    finsum_induction (fun x => x ∈ TangleSpace.degreePart k _ n) (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _) fun G => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨diagramOn c G.1 G.2.2, ?_, rfl⟩)
  show (Fintype.card (Fin p.1) + Fintype.card (Σ i, Fin (c i))) / 2 = n
  rw [Finset.mem_antidiagonal] at hp
  rw [Finset.mem_piAntidiag] at hc
  simp only [Fintype.card_sigma, Fintype.card_fin, hc.1]
  omega

/-- The **series of configuration space integrals** `Z(L) = ∑_Γ I_L(Γ) / |Γ| [Γ]` of a link in
`ℝ³` with components `S`, given by their parametrisations `γ`, in the completion of the space of
Jacobi diagrams on the circles `S` by the degree.

See more: poirier-configuration-space-integral p.3
Convention: coefficients are in a real algebra. -/
def series (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    GradedCompletion.space (TangleSpace.degreePart k fun _ : S => SiteKind.circle) :=
  ⟨term k γ, term_mem_degreePart k γ⟩

end Published2.LinkIntegral
