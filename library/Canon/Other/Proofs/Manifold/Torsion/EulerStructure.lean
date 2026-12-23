import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains
import Canon.Other.Proofs.Manifold.Torsion.CellularComplex
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Orientation

/-!
# Combinatorial Euler structures and homology orientations

An Euler chain on a finite CW space is a singular 1-chain whose boundary is the alternating sum of
a point in each open cell. An Euler structure is a class of Euler chains, and the first homology
acts on Euler structures freely and transitively. On a connected space they are given by spiders.

## Main definitions

* `hurewiczHom`: the Hurewicz map in degree one.
* `EulerChain`, `EulerStructure`: Euler chains, and Euler structures as their classes.
* `EulerSpider`: Euler chains formed by paths from one point to the centres of the cells.
* `TotalRealHomology`, `HomologyOrientation`: the total real homology and its orientations, with
  `PairRealHomology` and `PairHomologyOrientation` for pairs.
-/

noncomputable section

namespace Canon

open AlgebraicTopology CategoryTheory Metric Topology Set

variable {X : Type} [TopologicalSpace X]

/-! ### Paths as singular chains -/

namespace EulerChain

theorem singularBoundary_pathSimplex {p q : X} (γ : Path p q) :
    singularBoundary X 0 (Hurewicz.chain (Hurewicz.pathSimplex γ))
      = Hurewicz.pointChain q - Hurewicz.pointChain p :=
  (congrArg (fun g => g.hom (Hurewicz.chain (Hurewicz.pathSimplex γ)))
    ((singularChainComplex X).p_fromOpcycles 1 0)).symm.trans
    (Hurewicz.fromOpcycles_quotientClass (Path.Homotopic.Quotient.mk γ))

/-- A chain modulo boundaries, additively. -/
def chainClass : singularChains X 1 →+ (singularChainComplex X).opcycles 1 :=
  ((singularChainComplex X).pOpcycles 1).hom.toAddMonoidHom

/-- The inclusion of homology in the chains modulo boundaries. -/
def homologyClassHom : singularHomology 1 X →+ (singularChainComplex X).opcycles 1 :=
  ((singularChainComplex X).homologyι 1).hom.toAddMonoidHom

theorem homologyClassHom_injective : Function.Injective (homologyClassHom (X := X)) :=
  (ModuleCat.mono_iff_injective ((singularChainComplex X).homologyι 1)).1 inferInstance

theorem homologyClassHom_cycleClass (z : singularCycles X 0) :
    homologyClassHom (cycleClass X 0 z) = chainClass (z : singularChains X 1) := by
  change ((singularChainComplex X).homologyι 1) ((singularChainComplex X).homologyπ 1 _) = _
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.homology_π_ι, ConcreteCategory.comp_apply,
    iCycles_toComplexCycle]
  rfl

theorem chainClass_pathSimplex {p q : X} (γ : Path p q) :
    chainClass (Hurewicz.chain (Hurewicz.pathSimplex γ)) = Hurewicz.pathClass γ :=
  rfl

end EulerChain

variable {x : X}

/-- A loop is a singular 1-cycle. -/
theorem loopChain_mem_singularCycles (p : Path x x) :
    Hurewicz.chain (Hurewicz.pathSimplex p) ∈ singularCycles X 0 :=
  (EulerChain.singularBoundary_pathSimplex p).trans (sub_self _)

/-- The homology class of the cycle formed by a loop, taken as one singular simplex run in the
direction of the loop. -/
def loopCycleClass (p : Path x x) : singularHomology 1 X :=
  cycleClass X 0 ⟨Hurewicz.chain (Hurewicz.pathSimplex p), loopChain_mem_singularCycles p⟩

theorem homologyClassHom_loopCycleClass (p : Path x x) :
    EulerChain.homologyClassHom (loopCycleClass p) = Hurewicz.pathClass p :=
  (EulerChain.homologyClassHom_cycleClass _).trans (EulerChain.chainClass_pathSimplex p)

/-- Homotopic loops are homologous. -/
theorem loopCycleClass_homotopic {p q : Path x x} (h : p.Homotopic q) :
    loopCycleClass p = loopCycleClass q := by
  refine EulerChain.homologyClassHom_injective ?_
  rw [homologyClassHom_loopCycleClass, homologyClassHom_loopCycleClass,
    Hurewicz.pathClass_homotopic h]

theorem loopCycleClass_refl (x : X) : loopCycleClass (Path.refl x) = 0 := by
  refine EulerChain.homologyClassHom_injective ?_
  rw [homologyClassHom_loopCycleClass, map_zero, Hurewicz.pathClass_refl]

theorem loopCycleClass_trans (p q : Path x x) :
    loopCycleClass (p.trans q) = loopCycleClass p + loopCycleClass q := by
  refine EulerChain.homologyClassHom_injective ?_
  rw [map_add, homologyClassHom_loopCycleClass, homologyClassHom_loopCycleClass,
    homologyClassHom_loopCycleClass, Hurewicz.pathClass_trans]

/-- The Hurewicz map: the abelianised class of a loop goes to the homology class of the loop as a
singular cycle.


-/
def hurewiczHom (x : X) : AbelianizedFundamentalGroup X x →+ singularHomology 1 X :=
  MonoidHom.toAdditiveLeft (Abelianization.lift
    { toFun := fun γ : FundamentalGroup X x => Multiplicative.ofAdd
        (Quotient.liftOn γ loopCycleClass fun _ _ h => loopCycleClass_homotopic h)
      map_one' := congrArg Multiplicative.ofAdd (loopCycleClass_refl x)
      map_mul' := fun γ δ => Quotient.inductionOn₂ γ δ fun p q => congrArg Multiplicative.ofAdd
        ((loopCycleClass_trans q p).trans (add_comm _ _)) })

/-- The Hurewicz map is the homomorphism that the kernel property of homology gives. -/
theorem hurewiczHom_eq_toHomology (x : X) :
    hurewiczHom x = (Hurewicz.toHomology x).hom.toAddMonoidHom := by
  refine AddMonoidHom.ext fun a => EulerChain.homologyClassHom_injective ?_
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass γ = a := congrArg Additive.ofMul hγ
  refine Eq.trans ?_ (congrArg (fun f => f.hom (abelianizedClass γ)) (Hurewicz.toHomology_ι x)).symm
  induction γ using Quotient.inductionOn with
  | h p => exact homologyClassHom_loopCycleClass p

variable [CWComplex (univ : Set X)]

instance finite_sigma_cell [RelCWComplex.Finite (univ : Set X)] : Finite (Σ n, Cell X n) :=
  RelCWComplex.finite_iff_finite_cells.mp ‹_›

/-! ### Paths in an open cell -/

section Cells

variable {a : Σ n, Cell X n} {p q : X}

/-- The coordinates in the open ball of a point of an open cell. -/
def cellCoord (a : Σ n, Cell X n) (p : X) : Fin a.1 → ℝ :=
  (RelCWComplex.map (C := (univ : Set X)) a.1 a.2).symm p

theorem mem_target_of_mem_openCell (hp : p ∈ RelCWComplex.openCell a.1 a.2) :
    p ∈ (RelCWComplex.map (C := (univ : Set X)) a.1 a.2).target := by
  rwa [← PartialEquiv.image_source_eq_target, RelCWComplex.source_eq]

theorem cellCoord_mem_ball (hp : p ∈ RelCWComplex.openCell a.1 a.2) :
    cellCoord a p ∈ ball 0 1 := by
  rw [← RelCWComplex.source_eq (C := (univ : Set X)) a.1 a.2]
  exact PartialEquiv.map_target _ (mem_target_of_mem_openCell hp)

theorem cellMap_cellCoord (hp : p ∈ RelCWComplex.openCell a.1 a.2)
    (h : cellCoord a p ∈ closedBall (0 : Fin a.1 → ℝ) 1) :
    cellMap a.1 a.2 ⟨cellCoord a p, h⟩ = p :=
  PartialEquiv.right_inv _ (mem_target_of_mem_openCell hp)

/-- The image of the straight segment between two points of an open cell. -/
def cellSegment (hp : p ∈ RelCWComplex.openCell a.1 a.2)
    (hq : q ∈ RelCWComplex.openCell a.1 a.2) : Path p q where
  toFun t := cellMap a.1 a.2 ⟨(1 - (t : ℝ)) • cellCoord a p + (t : ℝ) • cellCoord a q,
    ball_subset_closedBall ((convex_ball (0 : Fin a.1 → ℝ) 1) (cellCoord_mem_ball hp)
      (cellCoord_mem_ball hq)
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _))⟩
  continuous_toFun := (cellMap a.1 a.2).continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by
    simpa using cellMap_cellCoord hp (ball_subset_closedBall (cellCoord_mem_ball hp))
  target' := by
    simpa using cellMap_cellCoord hq (ball_subset_closedBall (cellCoord_mem_ball hq))

theorem cellSegment_mem (hp : p ∈ RelCWComplex.openCell a.1 a.2)
    (hq : q ∈ RelCWComplex.openCell a.1 a.2) (t : unitInterval) :
    cellSegment hp hq t ∈ RelCWComplex.openCell a.1 a.2 :=
  ⟨_, (convex_ball (0 : Fin a.1 → ℝ) 1) (cellCoord_mem_ball hp) (cellCoord_mem_ball hq)
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _), rfl⟩

/-- Paths in an open cell with the same ends are homotopic. -/
theorem homotopic_of_mem_openCell {γ δ : Path p q}
    (hγ : ∀ t, γ t ∈ RelCWComplex.openCell a.1 a.2)
    (hδ : ∀ t, δ t ∈ RelCWComplex.openCell a.1 a.2) : γ.Homotopic δ := by
  have hc : ∀ {ε : Path p q}, (∀ t, ε t ∈ RelCWComplex.openCell a.1 a.2) →
      Continuous fun t => cellCoord a (ε t) := fun {ε} hε =>
    (RelCWComplex.continuousOn_symm (C := (univ : Set X)) a.1 a.2).comp_continuous ε.continuous
      fun t => mem_target_of_mem_openCell (hε t)
  have hγc := hc hγ
  have hδc := hc hδ
  exact ⟨{
    toFun := fun z => cellMap a.1 a.2
      ⟨(1 - (z.1 : ℝ)) • cellCoord a (γ z.2) + (z.1 : ℝ) • cellCoord a (δ z.2),
        ball_subset_closedBall ((convex_ball (0 : Fin a.1 → ℝ) 1) (cellCoord_mem_ball (hγ z.2))
          (cellCoord_mem_ball (hδ z.2)) (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel 1 _))⟩
    continuous_toFun :=
      (cellMap a.1 a.2).continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (hγc.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
          (hδc.comp continuous_snd))) _)
    map_zero_left := fun t => by
      simpa using cellMap_cellCoord (hγ t) (ball_subset_closedBall (cellCoord_mem_ball (hγ t)))
    map_one_left := fun t => by
      simpa using cellMap_cellCoord (hδ t) (ball_subset_closedBall (cellCoord_mem_ball (hδ t)))
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · have h := cellMap_cellCoord (hγ 0) (ball_subset_closedBall (cellCoord_mem_ball (hγ 0)))
        simpa [← add_smul] using h
      · have h := cellMap_cellCoord (hγ 1) (ball_subset_closedBall (cellCoord_mem_ball (hγ 1)))
        simpa [← add_smul] using h }⟩

theorem cellCenter_mem_openCell (a : Σ n, Cell X n) :
    cellCenter a.1 a.2 ∈ RelCWComplex.openCell a.1 a.2 :=
  ⟨0, mem_ball_self one_pos, rfl⟩

end Cells

/-- The sign `(-1) ^ dim a` of a cell. -/
def cellSign (a : Σ n, Cell X n) : ℤ :=
  (-1) ^ a.1

variable [RelCWComplex.Finite (univ : Set X)]

/-! ### Euler chains -/

/-- An Euler chain on a finite CW space: a singular 1-chain whose boundary is the sum over all
cells `a` of `(-1) ^ dim a` times a point of the open cell `a`.

-/
structure EulerChain (X : Type) [TopologicalSpace X] [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] where
  /-- The chain. -/
  chain : singularChains X 1
  /-- The point chosen in each cell. -/
  point : ∀ _ : Σ n, Cell X n, X
  /-- The point of a cell lies in that open cell. -/
  point_mem : ∀ a, point a ∈ RelCWComplex.openCell a.1 a.2
  /-- The boundary is the alternating sum of the chosen points. -/
  boundary_eq : singularBoundary X 0 chain =
    ∑ᶠ a : Σ n, Cell X n, cellSign a • Hurewicz.pointChain (point a)

namespace EulerChain

/-- The cycle comparing two Euler chains: their difference plus, for each cell, the segment in
the cell from the point of the first to the point of the second, with the sign of the cell. -/
def differenceChain (ξ η : EulerChain X) : singularChains X 1 :=
  ξ.chain - η.chain + ∑ᶠ a : Σ n, Cell X n,
    cellSign a • Hurewicz.chain
      (Hurewicz.pathSimplex (cellSegment (ξ.point_mem a) (η.point_mem a)))

theorem differenceChain_mem (ξ η : EulerChain X) :
    differenceChain ξ η ∈ singularCycles X 0 := by
  have := Fintype.ofFinite (Σ n, Cell X n)
  show singularBoundary X 0 _ = 0
  simp only [differenceChain, finsum_eq_sum_of_fintype, map_add, map_sub, map_sum, map_zsmul,
    singularBoundary_pathSimplex, zsmul_sub, Finset.sum_sub_distrib, ξ.boundary_eq, η.boundary_eq]
  abel

/-- The quotient `ξ/η` of two Euler chains: the homology class of the cycle comparing them.


-/
def quotient (ξ η : EulerChain X) : singularHomology 1 X :=
  cycleClass X 0 ⟨differenceChain ξ η, differenceChain_mem ξ η⟩

theorem homologyClassHom_quotient (ξ η : EulerChain X) :
    homologyClassHom (quotient ξ η) = chainClass ξ.chain - chainClass η.chain +
      ∑ᶠ a : Σ n, Cell X n,
        cellSign a • Hurewicz.pathClass (cellSegment (ξ.point_mem a) (η.point_mem a)) := by
  have := Fintype.ofFinite (Σ n, Cell X n)
  rw [quotient, homologyClassHom_cycleClass]
  simp only [differenceChain, finsum_eq_sum_of_fintype, map_add, map_sub, map_sum, map_zsmul,
    chainClass_pathSimplex]

/-- The quotient is computed by any choice of paths in the cells. -/
theorem quotient_eq_of_paths (ξ η : EulerChain X)
    (γ : ∀ a, Path (ξ.point a) (η.point a))
    (hγ : ∀ a t, γ a t ∈ RelCWComplex.openCell a.1 a.2) :
    homologyClassHom (quotient ξ η) = chainClass (ξ.chain - η.chain +
      ∑ᶠ a : Σ n, Cell X n, cellSign a • Hurewicz.chain (Hurewicz.pathSimplex (γ a))) := by
  have := Fintype.ofFinite (Σ n, Cell X n)
  rw [homologyClassHom_quotient]
  simp only [finsum_eq_sum_of_fintype, map_add, map_sub, map_sum, map_zsmul,
    chainClass_pathSimplex]
  congr 1
  exact Finset.sum_congr rfl fun a _ => congrArg _ (Hurewicz.pathClass_homotopic
    (homotopic_of_mem_openCell (cellSegment_mem _ _) (hγ a)))

omit [RelCWComplex.Finite (univ : Set X)] in
theorem pathClass_cellSegment_self {a : Σ n, Cell X n} {p : X}
    (hp : p ∈ RelCWComplex.openCell a.1 a.2) : Hurewicz.pathClass (cellSegment hp hp) = 0 :=
  (Hurewicz.pathClass_homotopic (homotopic_of_mem_openCell (cellSegment_mem hp hp)
    fun _ => hp)).trans (Hurewicz.pathClass_refl p)

theorem quotient_self (ξ : EulerChain X) : quotient ξ ξ = 0 := by
  refine homologyClassHom_injective ?_
  rw [homologyClassHom_quotient, map_zero, sub_self, zero_add]
  exact (finsum_congr fun a => by rw [pathClass_cellSegment_self, zsmul_zero]).trans finsum_zero

theorem quotient_add (ξ η ζ : EulerChain X) :
    quotient ξ η + quotient η ζ = quotient ξ ζ := by
  refine homologyClassHom_injective ?_
  have := Fintype.ofFinite (Σ n, Cell X n)
  rw [map_add]
  simp only [homologyClassHom_quotient, finsum_eq_sum_of_fintype]
  have h : ∀ a : Σ n, Cell X n,
      Hurewicz.pathClass (cellSegment (ξ.point_mem a) (η.point_mem a)) +
        Hurewicz.pathClass (cellSegment (η.point_mem a) (ζ.point_mem a)) =
      Hurewicz.pathClass (cellSegment (ξ.point_mem a) (ζ.point_mem a)) := fun a => by
    rw [← Hurewicz.pathClass_trans]
    refine Hurewicz.pathClass_homotopic (homotopic_of_mem_openCell (fun t => ?_)
      (cellSegment_mem _ _))
    rw [Path.trans_apply]
    split_ifs <;> exact cellSegment_mem _ _ _
  simp only [← h, zsmul_add, Finset.sum_add_distrib]
  abel

theorem quotient_swap (ξ η : EulerChain X) : quotient η ξ = -quotient ξ η :=
  eq_neg_of_add_eq_zero_left (by rw [quotient_add, quotient_self])

variable (X) in
/-- Two Euler chains define the same Euler structure when their quotient is trivial. -/
@[instance_reducible]
def setoid : Setoid (EulerChain X) where
  r ξ η := quotient ξ η = 0
  iseqv :=
    { refl := quotient_self
      symm := fun {ξ η} h => by rw [quotient_swap ξ η, h, neg_zero]
      trans := fun {ξ η ζ} h h' => by rw [← quotient_add ξ η ζ, h, h', add_zero] }

/-- An Euler chain plus a cycle. -/
def addCycle (ξ : EulerChain X) (z : singularCycles X 0) : EulerChain X :=
  { ξ with
    chain := ξ.chain + z
    boundary_eq := by
      rw [map_add, ξ.boundary_eq, show singularBoundary X 0 z.1 = 0 from z.2, add_zero] }

theorem quotient_addCycle (ξ : EulerChain X) (z : singularCycles X 0) :
    quotient (ξ.addCycle z) ξ = cycleClass X 0 z := by
  refine homologyClassHom_injective ?_
  rw [homologyClassHom_quotient, homologyClassHom_cycleClass]
  simp only [addCycle, map_add, add_sub_cancel_left]
  rw [add_eq_left]
  exact (finsum_congr fun a =>
    (congrArg _ (pathClass_cellSegment_self (ξ.point_mem a))).trans (zsmul_zero _)).trans
      finsum_zero

/-- The quotient only depends on the Euler structures of the chains. -/
theorem quotient_congr {ξ η ξ' η' : EulerChain X} (hξ : setoid X ξ ξ') (hη : setoid X η η') :
    quotient ξ η = quotient ξ' η' := by
  rw [← quotient_add ξ η' η, ← quotient_add ξ ξ' η', show quotient ξ ξ' = 0 from hξ,
    quotient_swap η η', show quotient η η' = 0 from hη, neg_zero, zero_add, add_zero]

/-- Adding a cycle respects the equivalence of Euler chains. -/
theorem addCycle_congr (z : singularCycles X 0) {ξ η : EulerChain X} (h : setoid X ξ η) :
    setoid X (ξ.addCycle z) (η.addCycle z) := by
  show quotient (ξ.addCycle z) (η.addCycle z) = 0
  rw [← quotient_add _ η, quotient_swap (η.addCycle z) η, quotient_addCycle, ← quotient_add _ ξ η,
    quotient_addCycle, show quotient ξ η = 0 from h, add_zero, add_neg_cancel]

end EulerChain

variable (X) in
/-- A combinatorial Euler structure on a finite CW space: a class of Euler chains, two of which
are equivalent when their quotient in the first homology is trivial.

-/
def EulerStructure : Type :=
  Quotient (EulerChain.setoid X)

namespace EulerStructure

/-- The Euler structure of an Euler chain. -/
def mk (ξ : EulerChain X) : EulerStructure X :=
  Quotient.mk _ ξ

/-- The quotient of two Euler structures, an element of the first homology.


-/
def quotient : EulerStructure X → EulerStructure X → singularHomology 1 X :=
  Quotient.lift₂ EulerChain.quotient fun _ _ _ _ => EulerChain.quotient_congr

@[simp]
theorem quotient_mk (ξ η : EulerChain X) : quotient (mk ξ) (mk η) = EulerChain.quotient ξ η :=
  rfl

@[simp]
theorem quotient_self (e : EulerStructure X) : quotient e e = 0 :=
  Quotient.inductionOn e EulerChain.quotient_self

theorem quotient_add (e'' e' e : EulerStructure X) :
    quotient e'' e' + quotient e' e = quotient e'' e :=
  Quotient.inductionOn₃ e'' e' e EulerChain.quotient_add

theorem eq_of_quotient_eq_zero {e' e : EulerStructure X} (h : quotient e' e = 0) : e' = e :=
  Quotient.inductionOn₂ e' e (fun _ _ h => Quotient.sound h) h

theorem ext {e₁ e₂ e : EulerStructure X} (h : quotient e₁ e = quotient e₂ e) : e₁ = e₂ :=
  eq_of_quotient_eq_zero (by rw [← add_left_inj (quotient e₂ e), quotient_add, zero_add, h])

/-- The translate of an Euler structure by a first homology class: the structure of a chain is
sent to that of the chain plus a cycle representing the class.


-/
def translate (h : singularHomology 1 X) : EulerStructure X → EulerStructure X :=
  Quotient.lift (fun ξ => mk (ξ.addCycle (cycleClass_surjective h).choose)) fun _ _ hξη =>
    Quotient.sound (EulerChain.addCycle_congr _ hξη)

theorem quotient_translate (h : singularHomology 1 X) (e : EulerStructure X) :
    quotient (translate h e) e = h :=
  Quotient.inductionOn e fun ξ =>
    (EulerChain.quotient_addCycle ξ _).trans (cycleClass_surjective h).choose_spec

theorem translate_quotient (e' e : EulerStructure X) : translate (quotient e' e) e = e' :=
  ext (quotient_translate _ _)

theorem translate_zero (e : EulerStructure X) : translate 0 e = e :=
  ext ((quotient_translate 0 e).trans (quotient_self e).symm)

theorem translate_add (h h' : singularHomology 1 X) (e : EulerStructure X) :
    translate (h + h') e = translate h (translate h' e) :=
  ext (e := e) (by
    rw [quotient_translate, ← quotient_add _ (translate h' e), quotient_translate,
      quotient_translate])

/-- The action of the first homology on Euler structures, by translation. -/
instance : AddAction (singularHomology 1 X) (EulerStructure X) where
  vadd := translate
  zero_vadd := translate_zero
  add_vadd := translate_add

theorem quotient_vadd (h : singularHomology 1 X) (e : EulerStructure X) :
    quotient (h +ᵥ e) e = h :=
  quotient_translate h e

/-- The action of loop classes on Euler structures, through the Hurewicz map to first
homology. -/
instance (x : X) : MulAction (Abelianization (FundamentalGroup X x)) (EulerStructure X) where
  smul h e := hurewiczHom x (Additive.ofMul h) +ᵥ e
  one_smul e := by
    change hurewiczHom x (0 : AbelianizedFundamentalGroup X x) +ᵥ e = e
    rw [map_zero]
    exact zero_vadd _ e
  mul_smul h h' e := by
    change hurewiczHom x (Additive.ofMul h + Additive.ofMul h') +ᵥ e = _
    rw [map_add]
    exact add_vadd _ _ e

theorem smul_def {x : X} (h : Abelianization (FundamentalGroup X x)) (e : EulerStructure X) :
    h • e = hurewiczHom x (Additive.ofMul h) +ᵥ e :=
  rfl

end EulerStructure

/-! ### Spiders -/

/-- A spider: for each cell, a homotopy class of paths between the head and the centre of the
cell, directed out of the head for even-dimensional cells and towards it for odd-dimensional
ones. As there are as many cells of even as of odd dimension, it forms an Euler chain.


-/
structure EulerSpider (X : Type) [TopologicalSpace X] [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] (x : X) where
  /-- The path to the centre of each cell. -/
  arc : ∀ a : Σ n, Cell X n, Path.Homotopic.Quotient x (cellCenter a.1 a.2)
  /-- The alternating count of the cells vanishes. -/
  sum_neg_one_pow : ∑ᶠ a : Σ n, Cell X n, cellSign a = 0

namespace EulerSpider

variable {x : X}

/-- The Euler chain of a spider: the signed sum of paths in the classes of its arcs. -/
def toEulerChain (s : EulerSpider X x) : EulerChain X where
  chain := ∑ᶠ a : Σ n, Cell X n,
    cellSign a • Hurewicz.chain (Hurewicz.pathSimplex (s.arc a).out)
  point a := cellCenter a.1 a.2
  point_mem := cellCenter_mem_openCell
  boundary_eq := by
    have := Fintype.ofFinite (Σ n, Cell X n)
    have h := s.sum_neg_one_pow
    simp only [finsum_eq_sum_of_fintype] at h ⊢
    simp only [map_sum, map_zsmul, EulerChain.singularBoundary_pathSimplex, zsmul_sub,
      Finset.sum_sub_distrib]
    rw [sub_eq_self]
    exact ((map_sum ((zmultiplesHom _) (Hurewicz.pointChain x)) _ _).symm.trans
      (congrArg _ h)).trans (map_zero _)

/-- The Euler structure of a spider. -/
def eulerStructure (s : EulerSpider X x) : EulerStructure X :=
  EulerStructure.mk s.toEulerChain

end EulerSpider

/-! ### Homology orientations -/

variable (X) in
/-- The real singular homology of a space, in all degrees together: that of its pair with the
empty set, which is `PairRealHomology X ∅` up to isomorphism.

-/
abbrev TotalRealHomology : Type :=
  DirectSum ℕ fun n =>
    (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of X))

variable (X) in
/-- The real singular chains of a pair: the chains of the space modulo those of the subspace. -/
abbrev pairChains (Y : Set X) : ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  Limits.cokernel (((singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ ℝ)).map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ TopCat.of X))

variable (X) in
/-- The real singular homology `H(X, Y; ℝ)` of a pair, in all degrees together.

-/
abbrev PairRealHomology (Y : Set X) : Type :=
  DirectSum ℕ fun n => ((pairChains X Y).homology n : Type)

variable (X) in
/-- A homology orientation of a pair: an orientation of its total real homology. The opposite
orientation is its negative.


-/
abbrev PairHomologyOrientation (Y : Set X) : Type :=
  Orientation ℝ (PairRealHomology X Y) (Fin (Module.finrank ℝ (PairRealHomology X Y)))

variable (X) in
/-- A homology orientation of a space, that is of its pair with the empty set: an orientation of
the total real homology, degree zero included. The opposite orientation is its negative.


-/
abbrev HomologyOrientation : Type :=
  Orientation ℝ (TotalRealHomology X) (Fin (Module.finrank ℝ (TotalRealHomology X)))

end Canon
