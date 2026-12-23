/-
The filtration of the link module of the Temperley–Lieb algebra by the number of links.
-/
import Canon.TemperleyLieb.LinkModule
import Mathlib.LinearAlgebra.Finsupp.Supported

namespace TemperleyLiebB

universe u

/-- The number of links of a link state: the number of points that are joined to a later
point. -/
def LinkState.links {n : ℕ} (s : LinkState n) : ℕ :=
  (Finset.univ.filter fun j => j < s.1 j).card

/-- Concatenation with a diagram does not reduce the number of links: a link stays a link, and
defects are closed two at a time. -/
theorem LinkState.links_le_links_concat {n : ℕ} (s : LinkState n) (d : Diagram n n) :
    s.links ≤ (s.concat d).1.links := by
  obtain ⟨D, hD⟩ := s.2
  have hs : s = D.linkState := Subtype.ext hD.symm
  subst hs
  rw [LinkState.concat_eq _ D rfl d]
  have h1 := two_mul_card_lt_add_card_fixed (t := topHalf D.1) (topHalf_topHalf D.isPairing)
  have h2 := two_mul_card_lt_add_card_fixed (t := topHalf (stack D.1 d.1).1)
    (topHalf_topHalf (isPairing_stack D.isPairing d.isPairing))
  have h3 := card_topHalf_fixed_stack_le D.isPairing d.isPairing
  change (Finset.univ.filter fun j => j < topHalf D.1 j).card ≤
    (Finset.univ.filter fun j => j < topHalf (stack D.1 d.1).1 j).card
  omega

variable (k : Type u) [CommRing k] (δ : k)

/-- The action of the algebra carries the combinations of link states with at least `p` links
to themselves. -/
theorem linkAct_mem_supported {n : ℕ} (p : ℕ) (x : Diagram n n →₀ k) {w : LinkState n →₀ k}
    (hw : w ∈ Finsupp.supported k k {s : LinkState n | p ≤ s.links}) :
    linkAct k δ n x w ∈ Finsupp.supported k k {s : LinkState n | p ≤ s.links} := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem h₁ h₂
  | single d r =>
    rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [linkAct_single_single]
    exact Finsupp.single_mem_supported k _
      (le_trans (show p ≤ s.links from hw hs) (s.links_le_links_concat d))

/-- The link-number filtration of the link module `M_n`: `linkFiltration k δ n p` is the
submodule `M_{n,p}` of the link module spanned over `k` by the link states with at least `p`
links. The action of a diagram can close defects two at a time and never opens a link, so these
spans are submodules over the Temperley–Lieb algebra; they decrease as `p` grows, from
`M_{n,0} = M_n` on.

See more: ridout-saint-aubin-temperley-lieb p.12
Convention: `p` is any natural number; for `2 * p > n`, beyond the source's range, no link state has `p` links and the submodule is zero. Links are counted as points joined to a later point. `ℂ` and `β` are any commutative ring `k` and `δ` in it; `n = 0` is allowed. -/
noncomputable def linkFiltration (n p : ℕ) : Submodule (TL k δ n) (linkModule k δ n) where
  carrier := linkModule.of k δ '' (Finsupp.supported k k {s : LinkState n | p ≤ s.links})
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, rfl⟩
  zero_mem' := ⟨0, zero_mem _, rfl⟩
  smul_mem' := by
    rintro x _ ⟨a, ha, rfl⟩
    exact ⟨linkAct k δ n x a, linkAct_mem_supported k δ p x ha, rfl⟩

end TemperleyLiebB
