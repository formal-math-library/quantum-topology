import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing.Descended
import Canon.Topology.Knot.FiniteType.JacobiDiagram.TransportKit
import Canon.Topology.Knot.FiniteType.JacobiDiagram.RelabelKit
import Canon.Topology.Knot.Kontsevich.Basic

noncomputable section

open JacobiDiagram (HalfEdge Relator)

namespace JacobiSpace.LegPairingSanity

variable (R : Type*) [CommRing R]

/-- The empty diagram has no legs.
See more: Bar-Natan–Le–Thurston, Two applications of elementary knot theory to Lie algebras
and Vassiliev invariants, §4.1, unnumbered, pdf p. 17.
Catalogue: qt-def-pairing-c-d-on-b-by-gluing-legs. -/
theorem empty_legIndices {X : TangleSkeleton} {Y : Type*} (y : Y) :
    (JacobiDiagram.empty X Y).legIndices y = ∅ := by
  ext n
  simp [JacobiDiagram.legIndices, JacobiDiagram.empty]

/-- The class of the empty diagram in `A(∅)` is not `0` (over a nontrivial ring): the count of
diagrams without half-edges kills every relator (renaming keeps emptiness; AS and IHX need a
trivalent vertex; STU needs a skeleton component, and there is none) and is `1` on it.
See more: Bar-Natan–Le–Thurston, Two applications of elementary knot theory to Lie algebras
and Vassiliev invariants, §4.1, unnumbered, pdf p. 17.
Catalogue: qt-def-pairing-c-d-on-b-by-gluing-legs. -/
theorem mk_empty_ne_zero [Nontrivial R] :
    (Submodule.Quotient.mk (.single (JacobiDiagram.empty _ _) 1) :
      JacobiSpace R (.twist 0) Empty) ≠ 0 := by
  classical
  intro h
  let φ : (JacobiDiagram (.twist 0) Empty →₀ R) →ₗ[R] R :=
    Finsupp.linearCombination R fun D => if D.ends = ∅ then 1 else 0
  have hrel : ∀ {D D' : JacobiDiagram (.twist 0) Empty}
      (σ : Equiv.Perm (HalfEdge (.twist 0) Empty)),
      JacobiDiagram.IsRelabel σ D D' → (D.ends = ∅ ↔ D'.ends = ∅) := by
    intro D D' σ hσ
    simp only [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hD e he
      refine hD (σ.symm e) ((JacobiDiagram.mem_ends_iff_of_isRelabel hσ (σ.symm e)).1 ?_)
      rwa [Equiv.apply_symm_apply]
    · intro hD' e he
      exact hD' (σ e) ((JacobiDiagram.mem_ends_iff_of_isRelabel hσ e).2 he)
  have hle : Submodule.span R {r : JacobiDiagram (.twist 0) Empty →₀ R | Relator R true r} ≤
      LinearMap.ker φ := by
    refine Submodule.span_le.2 fun r hr => ?_
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    cases hr with
    | @iso D D' h =>
      obtain ⟨σ, hσ, -⟩ := h
      by_cases hD : D.ends = ∅
      · simp [φ, hD, (hrel σ hσ).1 hD]
      · simp [φ, hD, mt (hrel σ hσ).2 hD]
    | @as D D' _ h =>
      obtain ⟨v, hv, hσ⟩ := h
      have h1 : D.ends ≠ ∅ := Finset.ne_empty_of_mem hv
      have h2 : D'.ends ≠ ∅ := fun h' => h1 ((hrel _ hσ).2 h')
      simp [φ, h1, h2]
    | @ihx D₁ D₂ D₃ _ h =>
      obtain ⟨u, w, huw, h0, h12, h23⟩ := h
      have hm : HalfEdge.inner u 0 ∈ D₁.ends := by
        by_contra hn
        rw [(D₁.pair_eq_self _).2 hn] at h0
        exact huw (HalfEdge.inner.inj h0).1
      have h1 : D₁.ends ≠ ∅ := Finset.ne_empty_of_mem hm
      have h2 : D₂.ends ≠ ∅ := fun h' => h1 ((hrel _ h12).2 h')
      have h3 : D₃.ends ≠ ∅ := fun h' => h2 ((hrel _ h23).2 h')
      simp [φ, h1, h2, h3]
    | @stu S T U h =>
      obtain ⟨v, j, -⟩ := h
      exact j.elim Fin.elim0 Fin.elim0
  have h0 := hle ((Submodule.Quotient.mk_eq_zero _).1 h)
  rw [LinearMap.mem_ker] at h0
  simp [φ, JacobiDiagram.empty] at h0

end JacobiSpace.LegPairingSanity

end
