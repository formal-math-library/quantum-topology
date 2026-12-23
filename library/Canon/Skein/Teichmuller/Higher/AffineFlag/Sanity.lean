import Canon.Skein.Teichmuller.Higher.ModuliSpace

noncomputable section

open Matrix.SpecialLinearGroup HigherTeichmuller

namespace AffineFlagSanity

variable {K : Type*} [Field K] {G : Type*} [Group G] {I : Type*} {M : CoxeterMatrix I}
  {W : Type*} [Group W] [Finite W] (cs : CoxeterSystem M W)

variable (Γ : TrivalentRibbonGraph) (s : Subgroup.center G)

/-- The half-edge `φ_T` reads for the edge of `e` is `e` or `pair e`. -/
theorem edgeOf_choose_mem (e : Γ.Vertex × Fin 3) :
    (Γ.edgeOf e).2.choose ∈ ({e, Γ.pair e} : Finset (Γ.Vertex × Fin 3)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = (Γ.edgeOf e).2.choose := ⟨_, rfl⟩
  have h := (Γ.edgeOf e).2.choose_spec
  rw [← hk] at h ⊢
  change ({e, Γ.pair e} : Finset _) = _ at h
  rw [h]
  exact Finset.mem_insert_self _ _

/-- The two half-edges `h`, `pair h` lie on the same edge. -/
theorem edgeOf_pair (h : Γ.Vertex × Fin 3) : Γ.edgeOf (Γ.pair h) = Γ.edgeOf h :=
  Subtype.ext (show ({Γ.pair h, Γ.pair (Γ.pair h)} : Finset _) = {h, Γ.pair h} by
    rw [Γ.pair_involutive h, Finset.pair_comm])

/-- The empty ribbon graph. -/
def emptyGraph : TrivalentRibbonGraph where
  Vertex := Empty
  pair := id
  pair_involutive _ := rfl

end AffineFlagSanity
