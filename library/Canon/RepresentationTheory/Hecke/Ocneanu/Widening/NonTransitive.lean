import Canon.RepresentationTheory.Hecke.Ocneanu

noncomputable section

namespace DiscreteEquivariantBundle.OrbitWidening

/-- The trivial group, as the trivial subgroup of `Equiv.Perm Bool`; it acts on `Bool` by the
identity.

See more: Lusztig, *Hecke algebras with unequal parameters*, §0.1, p. 3.
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit. -/
abbrev Triv := (⊥ : Subgroup (Equiv.Perm Bool))

/-- The trivial group moves no point of `Bool`.

See more: Lusztig, *Hecke algebras with unequal parameters*, §0.1, p. 3.
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit. -/
theorem triv_smul (g : Triv) (b : Bool) : g • b = b := by
  obtain ⟨g, hg⟩ := g
  rw [Subgroup.mem_bot] at hg
  subst hg
  rfl

/-- The bundle over `Bool` with fibres `ℚ` and the trivial representation of the trivial group.

See more: Lusztig, *Hecke algebras with unequal parameters*, §0.1, p. 3.
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit. -/
def bundle : DiscreteEquivariantBundle ℚ Triv (fun _ : Bool ↦ ℚ) where
  ρ := Representation.trivial ℚ Triv (Π₀ _ : Bool, ℚ)
  apply_single_eq_zero g x v y hy := by
    rw [triv_smul] at hy
    simp [Representation.trivial, DFinsupp.single_eq_of_ne hy]

/-- The projection of `ℚ² = E_true ⊕ E_false` onto `E_true`, an element of `H(Γ, X, E)`.

See more: Lusztig, *Hecke algebras with unequal parameters*, §0.1, p. 3.
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit. -/
def proj : bundle.heckeAlgebra :=
  ⟨DFinsupp.lsingle true ∘ₗ DFinsupp.lapply true, (Subalgebra.mem_centralizer_iff ℚ).mpr <| by
    rintro _ ⟨g, rfl⟩
    simp [bundle, Representation.trivial]⟩

/-- Width witnessed. Over the trivial group acting on `Bool`: (1) the projection onto `E_true`
lies in `H_C` for the orbit `C` of `(true, true)`, while the identity does not (the block
`E_false → E_false` of `1` is nonzero and `(false, false) ∉ C`), and `C` is finitary (`Bool` is
finite);
(2) the hypothesis quoted in the header fails: `Γ` does not act transitively on `X`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.1, p. 3.
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit. -/
theorem orbitComponent_of_not_isPretransitive :
    proj ∈ bundle.orbitComponent (Quotient.mk'' (true, true)) ∧
    (1 : bundle.heckeAlgebra) ∉ bundle.orbitComponent (Quotient.mk'' (true, true)) ∧
    MulAction.orbitRel.Quotient.IsFinitary
      (Quotient.mk'' (true, true) : MulAction.orbitRel.Quotient Triv (Bool × Bool)) ∧
    ¬MulAction.IsPretransitive Triv Bool := by
  have horb : ∀ p : Bool × Bool, p ∈ MulAction.orbitRel.Quotient.orbit
      (Quotient.mk'' (true, true) : MulAction.orbitRel.Quotient Triv (Bool × Bool)) ↔
        p = (true, true) := by
    intro p
    rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      simp only [Prod.smul_mk, triv_smul]
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  refine ⟨fun x x' h ↦ ?_, fun h ↦ ?_, fun _ ↦ Set.toFinite _, fun h ↦ ?_⟩
  · rw [horb] at h
    refine LinearMap.ext fun v ↦ ?_
    cases x <;> cases x' <;> simp_all [proj]
  · have h0 := LinearMap.congr_fun (h false false (by rw [horb]; simp)) 1
    simp at h0
  · obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Triv true false
    rw [triv_smul] at hg
    exact Bool.noConfusion hg

end DiscreteEquivariantBundle.OrbitWidening
