/-
Developed triangulations that differ by one move are linked.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Chain
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Relabelling
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.TwoThree
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.ZeroTwo

/-!
# One move links

On one manifold bounded by tori, two torus-cusped 1-efficient triangulations that differ by a
2–3 or 0–2 move or a renumbering, with developments that agree across it, are linked as
soon as the holonomy of the first is faithful; then so is that of the second.

## Main results

* `SpineCalculus.MoveTransport.isIndexLinked_twoThree`
* `SpineCalculus.MoveTransport.isIndexLinked_zeroTwo`
* `SpineCalculus.MoveTransport.isIndexLinked_relabelling`
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold

namespace SpineCalculus.MoveTransport

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ} {G P A : Type*} [Group G] [MulAction G P]
  [AddCommGroup A] {T T' : GluedTetrahedra M} {D : Development T G P} {D' : Development T' G P}
  {ξ : Shift G P A} (hM : Nonempty (Manifold3.BoundaryTori M r))
  (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1)
  (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) (hE : T.IsOneEfficient)
  (hE' : T'.IsOneEfficient)
include hM hfree hT hT'

/-- Equal range of holonomy carries faithfulness. -/
theorem isFaithful_of_range (hinj : ∀ t, Function.Injective (D'.vertex t)) (hD : D.IsFaithful ξ)
    (hrange : (D'.holonomy ξ).range = (D.holonomy ξ).range) : D'.IsFaithful ξ :=
  Development.isFaithful_of_range_eq hM hT.1 hT'.1 hD
    (fun φ hφ => D'.holonomy_eq_zero_of_mem_boundaries ξ hfree hinj hT'.1.2 φ hφ) hrange

include hE hE'

/-- A move along which every cycle has a partner of the same holonomy and index links. -/
theorem isIndexLinked_of_exists (hinj : ∀ t, Function.Injective (D'.vertex t))
    (hD : D.IsFaithful ξ)
    (hstep : T.IsRelabelling T' ∨ Nonempty (TwoThreeMove T T') ∨ Nonempty (TwoThreeMove T' T) ∨
      Nonempty (ZeroTwoMove T T') ∨ Nonempty (ZeroTwoMove T' T))
    (hrange : (D'.holonomy ξ).range = (D.holonomy ξ).range)
    (h : ∀ φ : T.peripheralCycles, ∃ φ' : T'.peripheralCycles,
      D'.holonomy ξ φ' = D.holonomy ξ φ ∧
        ∃ I, T.IsPeripheralIndex φ I ∧ T'.IsPeripheralIndex φ' I) :
    IsIndexLinked ξ D D' := by
  refine ⟨isMoveConnected_single ⟨⟨hT, hE⟩, ⟨hT', hE'⟩, hstep⟩, hrange.symm,
    fun φ φ₁ he => ?_⟩
  obtain ⟨φ', hφ', I, hI, hI'⟩ := h φ
  refine ⟨I, hI, ?_⟩
  have h0 := (isFaithful_of_range hM hfree hT hT' hinj hD hrange (-φ' + φ₁)).1 (by
    rw [map_add, map_neg, hφ', he, neg_add_cancel])
  rwa [← QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 h0)]

variable [IsAddTorsionFree A] (hinj : ∀ t, Function.Injective (D.vertex t))
  (hinj' : ∀ t, Function.Injective (D'.vertex t))
include hinj'

/-- **A renumbering links.** -/
theorem isIndexLinked_relabelling {R : Renumbering T T'} {k : T.Tet → G}
    (h : AgreesRenumbering R D D' k) (hD : D.IsFaithful ξ) : IsIndexLinked ξ D D' :=
  isIndexLinked_of_exists hM hfree hT hT' hE hE' hinj' hD
    (Or.inl ⟨R.tet, R.num, R.sign, fun t a => ⟨R.neighbour t a, R.gluing t a⟩⟩)
    (range_holonomy_relabelling h ξ hT.1.1 hT'.1.1) (exists_isPeripheralIndex_relabelling h ξ hT hT' hE hE')

include hinj

/-- **A 2–3 move links.** -/
theorem isIndexLinked_twoThree {m : TwoThreeMove T T'} (h : AgreesTwoThree m D D')
    (hD : D.IsFaithful ξ) : IsIndexLinked ξ D D' :=
  isIndexLinked_of_exists hM hfree hT hT' hE hE' hinj' hD (Or.inr (Or.inl ⟨m⟩))
    (range_holonomy_twoThree h ξ hT.1 hT'.1 hfree hinj)
    (exists_isPeripheralIndex_twoThree h ξ hT hT' hE hE' hfree hinj)

/-- **A 0–2 move links.** -/
theorem isIndexLinked_zeroTwo {m : ZeroTwoMove T T'} (h : AgreesZeroTwo m D D')
    (hD : D.IsFaithful ξ) : IsIndexLinked ξ D D' :=
  isIndexLinked_of_exists hM hfree hT hT' hE hE' hinj' hD
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m⟩))))
    (range_holonomy_zeroTwo hfree hinj hinj' h ξ hT.1 hT'.1)
    (exists_isPeripheralIndex_zeroTwo hfree hinj hinj' h ξ hT hT' hE hE')

end SpineCalculus.MoveTransport

end
