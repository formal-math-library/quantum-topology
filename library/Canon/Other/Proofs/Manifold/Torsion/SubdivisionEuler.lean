import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.EulerCount
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure
import Canon.Other.Proofs.Manifold.Torsion.Subdivision

/-!
# Euler structures of a cellular subdivision

An Euler chain of a finite CW complex becomes one of a subdivision when a path inside each old
cell is added to every new cell in it. This gives a bijection of the Euler structures of the
complex and of the subdivision that respects the translations by first homology.

## Main definitions

* `EulerChain.subdivide`: the Euler chain of a subdivision obtained from one of the complex.
* `CellularSubdivision.eulerEquiv`: the bijection of Euler structures.
-/

noncomputable section

namespace Canon

open Metric Topology Set

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] (X' : CellularSubdivision X)

namespace CellularSubdivision

/-- The centre of a cell of the subdivision, as a point of the space. -/
def center (b : Σ n, Cell X'.Space n) : X :=
  cellCenter (X := X'.Space) b.1 b.2

omit [T2Space X] [RelCWComplex.Finite (univ : Set X)] in
/-- The centre of a new cell lies in the open cell of its carrier. -/
theorem center_mem_carrier (b : Σ n, Cell X'.Space n) :
    X'.center b ∈ RelCWComplex.openCell (X := X) (C := univ) (X'.carrier b).1 (X'.carrier b).2 :=
  X'.openCell_subset b (cellCenter_mem_openCell b)

end CellularSubdivision

namespace EulerChain

/-- The segment, in the old cell carrying a new one, from the point of an Euler chain to the
centre of the new cell. -/
def carrierSegment (ξ : EulerChain X) (b : Σ n, Cell X'.Space n) :
    Path (ξ.point (X'.carrier b)) (X'.center b) :=
  cellSegment (a := X'.carrier b) (ξ.point_mem (X'.carrier b)) (X'.center_mem_carrier b)

/-- The Euler chain of a subdivision obtained from one of the complex: for each new cell, with
its sign, a path inside the old cell around it is added, from the point of the old cell to a
point of the new one.


-/
def subdivide (ξ : EulerChain X) : EulerChain X'.Space where
  chain := (ξ.chain + ∑ᶠ b : Σ n, Cell X'.Space n,
    cellSign b • Hurewicz.chain (Hurewicz.pathSimplex (carrierSegment X' ξ b)) :
      singularChains X 1)
  point := X'.center
  point_mem := cellCenter_mem_openCell (X := X'.Space)
  boundary_eq := by
    have := Fintype.ofFinite (Σ n, Cell X'.Space n)
    have := Fintype.ofFinite (Σ n, Cell X n)
    show singularBoundary X 0 (ξ.chain + ∑ᶠ b : Σ n, Cell X'.Space n,
        cellSign b • Hurewicz.chain (Hurewicz.pathSimplex (carrierSegment X' ξ b))) =
      ∑ᶠ b : Σ n, Cell X'.Space n, cellSign b • Hurewicz.pointChain (X'.center b)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_add, map_sum, ξ.boundary_eq,
      finsum_eq_sum_of_fintype]
    simp only [map_zsmul, singularBoundary_pathSimplex, zsmul_sub, Finset.sum_sub_distrib]
    rw [X'.sum_cellSign_smul_carrier fun a => Hurewicz.pointChain (ξ.point a), add_sub_cancel]

/-- Subdividing preserves the quotient of Euler chains. -/
theorem quotient_subdivide (ξ η : EulerChain X) :
    quotient (ξ.subdivide X') (η.subdivide X') = (quotient ξ η : singularHomology 1 X) := by
  have := Fintype.ofFinite (Σ n, Cell X'.Space n)
  have := Fintype.ofFinite (Σ n, Cell X n)
  refine homologyClassHom_injective (X := X) ?_
  refine (homologyClassHom_quotient (ξ.subdivide X') (η.subdivide X')).trans ?_
  rw [homologyClassHom_quotient]
  refine (congrArg₂ (· + ·) rfl (finsum_eq_zero_of_forall_eq_zero fun b => (congrArg _
    (pathClass_cellSegment_self (cellCenter_mem_openCell b))).trans (zsmul_zero _))).trans ?_
  rw [add_zero]
  show chainClass (ξ.chain + ∑ᶠ b : Σ n, Cell X'.Space n,
      cellSign b • Hurewicz.chain (Hurewicz.pathSimplex (carrierSegment X' ξ b))) -
    chainClass (η.chain + ∑ᶠ b : Σ n, Cell X'.Space n,
      cellSign b • Hurewicz.chain (Hurewicz.pathSimplex (carrierSegment X' η b))) = _
  simp only [finsum_eq_sum_of_fintype, map_add, map_sum, map_zsmul, chainClass_pathSimplex]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib,
    ← X'.sum_cellSign_smul_carrier fun a =>
      Hurewicz.pathClass (cellSegment (ξ.point_mem a) (η.point_mem a))]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← zsmul_sub]
  congr 1
  rw [sub_eq_iff_eq_add, ← Hurewicz.pathClass_trans]
  refine Hurewicz.pathClass_homotopic (homotopic_of_mem_openCell (a := X'.carrier b)
    (cellSegment_mem _ _) fun t => ?_)
  rw [Path.trans_apply]
  split_ifs <;> exact cellSegment_mem _ _ _

/-- The point of an Euler chain on the subdivision in a new cell, as a point of the space. -/
def newPoint (η : EulerChain X'.Space) (b : Σ n, Cell X'.Space n) : X :=
  η.point b

omit [T2Space X] [RelCWComplex.Finite (univ : Set X)] in
theorem newPoint_mem (η : EulerChain X'.Space) (b : Σ n, Cell X'.Space n) :
    newPoint X' η b ∈
      RelCWComplex.openCell (X := X) (C := univ) (X'.carrier b).1 (X'.carrier b).2 :=
  X'.openCell_subset b (η.point_mem b)

/-- The segment, in the old cell carrying a new one, from the point of an Euler chain of the
subdivision to the centre of the old cell. -/
def coarsenSegment (η : EulerChain X'.Space) (b : Σ n, Cell X'.Space n) :
    Path (newPoint X' η b) (cellCenter (X'.carrier b).1 (X'.carrier b).2) :=
  cellSegment (a := X'.carrier b) (newPoint_mem X' η b) (cellCenter_mem_openCell (X'.carrier b))

/-- The segment in a new cell from its centre to the point of an Euler chain, as a path of the
space. -/
def newSegment (η : EulerChain X'.Space) (b : Σ n, Cell X'.Space n) :
    Path (X'.center b) (newPoint X' η b) :=
  cellSegment (X := X'.Space) (cellCenter_mem_openCell b) (η.point_mem b)

/-- The chain of an Euler chain on the subdivision, as a chain of the space. -/
def spaceChain (η : EulerChain X'.Space) : singularChains X 1 :=
  η.chain

/-- Any paths inside the old cells, from the points of an Euler chain to any points of the new
cells, give the Euler structure of the subdivided chain. -/
theorem mk_subdivide_eq_of_paths (ξ : EulerChain X) (η : EulerChain X'.Space)
    (γ : ∀ b, Path (ξ.point (X'.carrier b)) (η.newPoint X' b))
    (hγ : ∀ b t, γ b t ∈
      RelCWComplex.openCell (X := X) (C := univ) (X'.carrier b).1 (X'.carrier b).2)
    (h : η.spaceChain X' = ξ.chain + ∑ᶠ b : Σ n, Cell X'.Space n,
      cellSign b • Hurewicz.chain (Hurewicz.pathSimplex (γ b))) :
    EulerStructure.mk (ξ.subdivide X') = EulerStructure.mk η := by
  have := Fintype.ofFinite (Σ n, Cell X'.Space n)
  refine Quotient.sound (homologyClassHom_injective ?_)
  rw [homologyClassHom_quotient, map_zero]
  show chainClass (ξ.chain + ∑ᶠ b : Σ n, Cell X'.Space n, cellSign b •
      Hurewicz.chain (Hurewicz.pathSimplex (ξ.carrierSegment X' b))) -
    chainClass (η.spaceChain X') + ∑ᶠ b : Σ n, Cell X'.Space n,
      cellSign b • Hurewicz.pathClass (η.newSegment X' b) = 0
  rw [h]
  simp only [finsum_eq_sum_of_fintype, map_add, map_sum, map_zsmul,
    chainClass_pathSimplex, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← zsmul_sub, ← zsmul_add, sub_add_eq_add_sub, ← Hurewicz.pathClass_trans, sub_eq_zero.mpr
    (Hurewicz.pathClass_homotopic (homotopic_of_mem_openCell (a := X'.carrier b) (fun t => ?_)
      (hγ b))), zsmul_zero]
  rw [Path.trans_apply]
  split_ifs
  exacts [cellSegment_mem _ _ _, X'.openCell_subset b (cellSegment_mem _ _ _)]

/-- An Euler chain of the complex from one of a subdivision. -/
def coarsen (η : EulerChain X'.Space) : EulerChain X where
  chain := spaceChain X' η + ∑ᶠ b : Σ n, Cell X'.Space n, cellSign b •
      Hurewicz.chain (Hurewicz.pathSimplex (coarsenSegment X' η b))
  point a := cellCenter a.1 a.2
  point_mem := cellCenter_mem_openCell
  boundary_eq := by
    have := Fintype.ofFinite (Σ n, Cell X'.Space n)
    have := Fintype.ofFinite (Σ n, Cell X n)
    have h : singularBoundary X 0 (spaceChain X' η) =
        ∑ᶠ b : Σ n, Cell X'.Space n, cellSign b • Hurewicz.pointChain (newPoint X' η b) :=
      η.boundary_eq
    rw [map_add, h, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      map_sum]
    simp only [map_zsmul, singularBoundary_pathSimplex, zsmul_sub, Finset.sum_sub_distrib]
    rw [X'.sum_cellSign_smul_carrier fun a => Hurewicz.pointChain (cellCenter a.1 a.2)]
    exact add_sub_cancel _ _

/-- Subdividing a coarsened Euler chain gives back its Euler structure. -/
theorem quotient_subdivide_coarsen (η : EulerChain X'.Space) :
    quotient ((η.coarsen X').subdivide X') η = 0 := by
  have := Fintype.ofFinite (Σ n, Cell X'.Space n)
  have hT : ∀ {p q r : X} (γ : Path p q) (δ : Path q r) {S : Set X}, (∀ t, γ t ∈ S) →
      (∀ t, δ t ∈ S) → ∀ t, γ.trans δ t ∈ S := fun γ δ _ h h' t => by
    rw [Path.trans_apply]
    split_ifs
    exacts [h _, h' _]
  refine homologyClassHom_injective ?_
  rw [homologyClassHom_quotient, map_zero]
  show chainClass (spaceChain X' η + (∑ᶠ b : Σ n, Cell X'.Space n, cellSign b •
        Hurewicz.chain (Hurewicz.pathSimplex (coarsenSegment X' η b))) +
      ∑ᶠ b : Σ n, Cell X'.Space n, cellSign b •
        Hurewicz.chain (Hurewicz.pathSimplex (carrierSegment X' (η.coarsen X') b))) -
      chainClass (spaceChain X' η) +
    ∑ᶠ b : Σ n, Cell X'.Space n, cellSign b • Hurewicz.pathClass (newSegment X' η b) = 0
  simp only [finsum_eq_sum_of_fintype, map_add, map_sum, map_zsmul, chainClass_pathSimplex]
  rw [add_assoc, add_sub_cancel_left, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← zsmul_add, ← zsmul_add]
  refine (congrArg (cellSign b • ·) ((((congrArg (· + _) (Hurewicz.pathClass_trans
    (coarsenSegment X' η b) (carrierSegment X' (η.coarsen X') b)).symm).trans
    (Hurewicz.pathClass_trans _ _).symm).trans (Hurewicz.pathClass_homotopic
    (homotopic_of_mem_openCell (a := X'.carrier b) (fun t => ?_)
      fun _ => newPoint_mem X' η b))).trans
    (Hurewicz.pathClass_refl _))).trans (zsmul_zero _)
  exact hT _ _ (hT _ _ (cellSegment_mem _ _) (cellSegment_mem _ _))
    (fun u => X'.openCell_subset b (cellSegment_mem (cellCenter_mem_openCell b) (η.point_mem b) u))
    t

end EulerChain

namespace CellularSubdivision

/-- The Euler structure of the subdivision of an Euler chain, on classes. -/
def eulerMap : EulerStructure X → EulerStructure X'.Space :=
  Quotient.lift (fun ξ => EulerStructure.mk (ξ.subdivide X')) fun ξ η h =>
    Quotient.sound ((EulerChain.quotient_subdivide X' ξ η).trans h)

/-- Subdividing gives a bijection of Euler structures. -/
theorem bijective_eulerMap : Function.Bijective X'.eulerMap := by
  refine ⟨fun e e' => ?_, fun e => ?_⟩
  · induction e, e' using Quotient.inductionOn₂ with
    | h ξ η =>
      intro h
      exact Quotient.sound
        ((EulerChain.quotient_subdivide X' ξ η).symm.trans (Quotient.exact h :))
  · induction e using Quotient.inductionOn with
    | h η => exact ⟨EulerStructure.mk (η.coarsen X'),
        Quotient.sound (EulerChain.quotient_subdivide_coarsen X' η)⟩

/-- The canonical bijection from the Euler structures of a complex to those of a cellular
subdivision: the structure of an Euler chain goes to that of the subdivided chain.


-/
def eulerEquiv : EulerStructure X ≃ EulerStructure X'.Space :=
  Equiv.ofBijective X'.eulerMap X'.bijective_eulerMap

theorem eulerEquiv_mk (ξ : EulerChain X) :
    X'.eulerEquiv (EulerStructure.mk ξ) = EulerStructure.mk (ξ.subdivide X') :=
  rfl

/-- The bijection keeps the quotient of two Euler structures. -/
theorem quotient_eulerEquiv (e e' : EulerStructure X) :
    EulerStructure.quotient (X'.eulerEquiv e) (X'.eulerEquiv e') =
      (EulerStructure.quotient e e' : singularHomology 1 X) :=
  Quotient.inductionOn₂ e e' (EulerChain.quotient_subdivide X')

/-- The bijection commutes with translation by first homology. -/
theorem eulerEquiv_vadd (h : singularHomology 1 X) (e : EulerStructure X) :
    X'.eulerEquiv (h +ᵥ e) = (show singularHomology 1 X'.Space from h) +ᵥ X'.eulerEquiv e :=
  EulerStructure.ext ((X'.quotient_eulerEquiv _ e).trans
    ((EulerStructure.quotient_vadd h e).trans
      (EulerStructure.quotient_vadd (show singularHomology 1 X'.Space from h) _).symm))

/-- The bijection commutes with the action of loop classes. -/
theorem eulerEquiv_smul {x : X} (h : Abelianization (FundamentalGroup X x)) (e : EulerStructure X) :
    X'.eulerEquiv (h • e) =
      (show singularHomology 1 X'.Space from hurewiczHom x (Additive.ofMul h)) +ᵥ
        X'.eulerEquiv e :=
  X'.eulerEquiv_vadd _ e

end CellularSubdivision

end Canon
