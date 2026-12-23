import Canon.Other.Proofs.Lemmas.Topology.CocycleHom
import Canon.Other.Proofs.Lemmas.Topology.CutCover

/-!
# Values of paths from a homomorphism known on edge loops

A homomorphism of the fundamental group at a point of a path connected set `R` gives values of all
path classes, multiplicative under concatenation. A path between points of `R` has the value of an
edge loop through it, so the labels that describe the homomorphism on edge loops describe these
values on paths.

## Main results

* `Canon.exists_pathValue_of_edgeLoops`
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- Values of path classes extending a homomorphism at a point of `R`, such that every path between
points of `R` has the value of an edge loop through it. -/
theorem exists_pathValue_of_edgeLoops [PathConnectedSpace X] {R : Set X} (hR : IsPathConnected R)
    {x₀ : X} (hx₀ : x₀ ∈ R) (ψ : FundamentalGroup X x₀ →* G) :
    ∃ Φ : ∀ {a b : X}, Quotient a b → G,
      (∀ {a b c : X} (p : Quotient a b) (q : Quotient b c), Φ (p.trans q) = Φ q * Φ p) ∧
      ∀ {a b : X} (p : Path a b), a ∈ R → b ∈ R →
        ∃ γ : FundamentalGroup X x₀, IsEdgeLoop R (range p) a b γ ∧ Φ (mk p) = ψ γ := by
  classical
  let τ : ∀ x, Path x₀ x := fun x =>
    if h : x ∈ R then (hR.joinedIn x₀ hx₀ x h).somePath else PathConnectedSpace.somePath x₀ x
  have hτ : ∀ x ∈ R, range (τ x) ⊆ R := fun x hx => by
    simp only [τ, dif_pos hx]
    exact range_subset_iff.2 (JoinedIn.somePath_mem _)
  obtain ⟨Φ, hΦ, hval⟩ := exists_pathValue_of_hom ψ τ fun _ => 1
  refine ⟨fun {a b} => Φ a b, fun {a b c} => hΦ a b c, fun {a b} p ha hb => ⟨_,
    ⟨τ a, p, (τ b).symm, hτ a ha, subset_rfl, by rw [Path.symm_range]; exact hτ b hb, rfl⟩, ?_⟩⟩
  simp [hval, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]

end Canon
