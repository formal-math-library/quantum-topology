/-
Chains of moves along which the index at a holonomy is kept.
-/
import Canon.Lemmas.ThreeDIndex.LatticeSum
import Canon.ThreeDIndex.Invariance.Proofs.Development
import Canon.ThreeDIndex.Invariance.Proofs.Peripheral.ImageClass
import Canon.ThreeDIndex.MoveSequence
import Mathlib.RingTheory.OrzechProperty

/-!
# Linked developed triangulations

Triangulations in a chain of moves are compared through the holonomies of their developments, not
through their homeomorphisms to the manifold.  Two developed triangulations are linked when they
are connected by moves, their holonomies have one range and at cycles of one holonomy the indices
exist and are equal.  Linking is transitive, and linked to a triangulation with faithful holonomy a
triangulation of the same manifold has faithful holonomy.

## Main definitions

* `SpineCalculus.Development.IsFaithful`: only boundaries have holonomy zero, and they all have.
* `SpineCalculus.IsIndexLinked`: linked developed triangulations.

## Main results

* `SpineCalculus.IsIndexLinked.trans`
* `SpineCalculus.Development.isFaithful_of_range_eq`
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {G P A : Type*} [Group G] [MulAction G P]
  [AddCommGroup A] {T T₁ T₂ : GluedTetrahedra M}

/-- The holonomy of a development is faithful when its kernel consists of the boundaries. -/
def Development.IsFaithful (D : Development T G P) (ξ : Shift G P A) : Prop :=
  ∀ φ : T.peripheralCycles, D.holonomy ξ φ = 0 ↔ φ.1 ∈ T.peripheralBoundaries

/-- Two developed triangulations are linked: they are connected by moves, have one range of
holonomy, and at cycles of one holonomy their indices exist and are equal. -/
def IsIndexLinked (ξ : Shift G P A) (D : Development T G P) (D₁ : Development T₁ G P) : Prop :=
  T.IsMoveConnected T₁ ∧ (D.holonomy ξ).range = (D₁.holonomy ξ).range ∧
    ∀ (φ : T.peripheralCycles) (φ₁ : T₁.peripheralCycles),
      D.holonomy ξ φ = D₁.holonomy ξ φ₁ →
        ∃ I, T.IsPeripheralIndex (QuotientAddGroup.mk φ) I ∧
          T₁.IsPeripheralIndex (QuotientAddGroup.mk φ₁) I

/-- A step between torus-cusped 1-efficient triangulations connects them. -/
theorem isMoveConnected_single (h : IsMoveStep T T₁) : T.IsMoveConnected T₁ := by
  have := Relation.ReflTransGen.single (r := IsMoveStep (M := M)) h
  simp only [IsMoveConnected]
  grind [IsMoveStep]

/-- Chains of moves compose. -/
theorem isMoveConnected_trans (h : T.IsMoveConnected T₁) (h' : T₁.IsMoveConnected T₂) :
    T.IsMoveConnected T₂ := by
  simp only [IsMoveConnected] at *
  grind [Relation.ReflTransGen.trans]

/-- The index at a class is unique. -/
theorem isPeripheralIndex_unique {x : T.PeripheralHomology} {I I' : LaurentSeries ℤ}
    (h : T.IsPeripheralIndex x I) (h' : T.IsPeripheralIndex x I') : I = I' :=
  let ⟨γ, hγ, hx⟩ := h.1
  (h.2 γ hγ hx).unique (h'.2 γ hγ hx)

/-- **Linking is transitive.** -/
theorem IsIndexLinked.trans {ξ : Shift G P A} {D : Development T G P} {D₁ : Development T₁ G P}
    {D₂ : Development T₂ G P} (h : IsIndexLinked ξ D D₁) (h' : IsIndexLinked ξ D₁ D₂) :
    IsIndexLinked ξ D D₂ := by
  refine ⟨isMoveConnected_trans h.1 h'.1, h.2.1.trans h'.2.1, fun φ φ₂ he => ?_⟩
  obtain ⟨φ₁, hφ₁⟩ : D.holonomy ξ φ ∈ (D₁.holonomy ξ).range := h.2.1 ▸ ⟨φ, rfl⟩
  obtain ⟨I, hI, hI₁⟩ := h.2.2 φ φ₁ hφ₁.symm
  obtain ⟨I', hI₁', hI₂⟩ := h'.2.2 φ₁ φ₂ (hφ₁.trans he)
  exact ⟨I, hI, isPeripheralIndex_unique hI₁' hI₁ ▸ hI₂⟩

/-- A renumbering can be undone. -/
theorem isRelabelling_symm (h : T.IsRelabelling T₁) : T₁.IsRelabelling T := by
  obtain ⟨e, σ, hσ, hg⟩ := h
  refine ⟨e.symm, fun t => (σ (e.symm t))⁻¹, fun t => by simp [hσ], fun t' b' => ?_⟩
  obtain ⟨t, rfl⟩ := e.surjective t'
  obtain ⟨b, rfl⟩ := (σ t).surjective b'
  obtain ⟨h1, h2⟩ := hg t b
  constructor
  · simp [h1]
  · rw [h1, h2]
    simp [mul_assoc]

/-- A chain of moves can be read backwards. -/
theorem isMoveConnected_symm (h : T.IsMoveConnected T₁) : T₁.IsMoveConnected T := by
  have : Std.Symm (IsMoveStep (M := M)) :=
    ⟨fun _ _ ⟨a, b, c⟩ => ⟨b, a, c.imp isRelabelling_symm fun c =>
      c.elim (fun c => Or.inr (Or.inl c)) fun c => c.elim Or.inl fun c => Or.inr (Or.inr
        (c.symm))⟩⟩
  have hsymm : ∀ U U' : GluedTetrahedra M,
      Relation.ReflTransGen IsMoveStep U U' → Relation.ReflTransGen IsMoveStep U' U :=
    (Relation.ReflTransGen.stdSymm (r := IsMoveStep (M := M))).symm
  refine ⟨?_, hsymm _ _ h.2⟩
  obtain e | ⟨U, -, hU⟩ := h.2.cases_tail
  · exact e ▸ h.1
  · exact hU.2.1

/-- **Linking is symmetric.** -/
theorem IsIndexLinked.symm {ξ : Shift G P A} {D : Development T G P} {D₁ : Development T₁ G P}
    (h : IsIndexLinked ξ D D₁) : IsIndexLinked ξ D₁ D :=
  ⟨isMoveConnected_symm h.1, h.2.1.symm, fun φ φ₁ he =>
    let ⟨I, hI, hI'⟩ := h.2.2 φ₁ φ he.symm
    ⟨I, hI', hI⟩⟩

/-- **The range decides faithfulness:** on one manifold bounded by tori, a holonomy that kills the
boundaries and has the range of a faithful one is faithful. -/
theorem Development.isFaithful_of_range_eq {N : Type*} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] {r : ℕ}
    (hN : Nonempty (Manifold3.BoundaryTori N r)) {T T₁ : GluedTetrahedra N}
    (hT : T.IsOrientedIdeal) (hT₁ : T₁.IsOrientedIdeal) {ξ : Shift G P A}
    {D : Development T G P} {D₁ : Development T₁ G P} (hD : D.IsFaithful ξ)
    (hzero : ∀ φ : T₁.peripheralCycles, φ.1 ∈ T₁.peripheralBoundaries → D₁.holonomy ξ φ = 0)
    (hrange : (D₁.holonomy ξ).range = (D.holonomy ξ).range) : D₁.IsFaithful ξ := by
  obtain ⟨e, he, hd, hu⟩ := exists_tori hN
  have hS := fun T => truncationSurface_eq_boundary (N := N) T
  let g : T.PeripheralHomology →+ A := QuotientAddGroup.lift _ (D.holonomy ξ) fun φ hφ =>
    (hD φ).2 (AddSubgroup.mem_addSubgroupOf.1 hφ)
  let g₁ : T₁.PeripheralHomology →+ A := QuotientAddGroup.lift _ (D₁.holonomy ξ) fun φ hφ =>
    hzero φ (AddSubgroup.mem_addSubgroupOf.1 hφ)
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun x hx => by
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (QuotientAddGroup.eq_zero_iff φ).2 (AddSubgroup.mem_addSubgroupOf.2 ((hD φ).1 hx))
  -- the homologies are isomorphic through the singular classes
  let F := fluxClass hT (hS T)
  let F₁ := fluxClass hT₁ (hS T₁)
  have hF : Function.Injective F := fluxClass_injective (hT.isTorusCusped hN) (hS T) he hd hu
  have hF₁ : Function.Injective F₁ := fluxClass_injective (hT₁.isTorusCusped hN) (hS T₁) he hd hu
  have hFF : ∀ x, ∃ x₁, F₁ x₁ = F x := fun x =>
    let ⟨x₁, hx₁, _⟩ := existsUnique_isImageClass hN (Homeomorph.refl N) hT hT₁ x
    ⟨x₁, (isImageClass_iff hT (hS T) hT₁ (hS T₁) x x₁).1 hx₁⟩
  choose θ hθ using hFF
  have hθsurj : Function.Surjective θ := fun x₁ =>
    let ⟨x, hx, _⟩ := existsUnique_isImageClass hN (Homeomorph.refl N) hT₁ hT x₁
    ⟨x, hF₁ ((hθ x).trans ((isImageClass_iff hT₁ (hS T₁) hT (hS T) x₁ x).1 hx))⟩
  let θ' : T.PeripheralHomology →+ T₁.PeripheralHomology :=
    AddMonoidHom.mk' θ fun x y => hF₁ (by rw [map_add, hθ, hθ, hθ, map_add])
  have hmem : ∀ x, g₁ (θ' x) ∈ g.range := fun x => by
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (θ' x)
    obtain ⟨ψ, hψ⟩ : D₁.holonomy ξ φ ∈ (D.holonomy ξ).range := hrange ▸ ⟨φ, rfl⟩
    exact ⟨QuotientAddGroup.mk ψ, hψ.trans (by rw [← hφ]; rfl)⟩
  choose k hk using hmem
  let k' : T.PeripheralHomology →+ T.PeripheralHomology :=
    AddMonoidHom.mk' k fun x y => hg (by rw [map_add, hk, hk, hk, map_add, map_add])
  have hksurj : Function.Surjective k' := fun y => by
    obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨φ, hφ⟩ : D.holonomy ξ ψ ∈ (D₁.holonomy ξ).range := hrange.symm ▸ ⟨ψ, rfl⟩
    obtain ⟨x, hx⟩ := hθsurj (QuotientAddGroup.mk φ)
    exact ⟨x, hg ((hk x).trans ((congrArg g₁ hx).trans hφ))⟩
  have : Module.Finite ℤ T.peripheralCycles :=
    inferInstanceAs (Module.Finite ℤ (AddSubgroup.toIntSubmodule T.peripheralCycles))
  have : Module.Finite ℤ T.PeripheralHomology :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' _).toIntLinearMap
      QuotientAddGroup.mk_surjective
  have hkinj : Function.Injective k'.toIntLinearMap :=
    OrzechProperty.injective_of_surjective_endomorphism k'.toIntLinearMap hksurj
  intro φ
  refine ⟨fun hφ => ?_, hzero φ⟩
  obtain ⟨x, hx⟩ := hθsurj (QuotientAddGroup.mk φ)
  have hx0 : x = 0 := hkinj (hg ((hk x).trans ((congrArg g₁ hx).trans
    (hφ.trans (by simp)))))
  refine AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff φ).1 ?_)
  rw [← hx, hx0]
  exact map_zero θ'

end SpineCalculus

end
