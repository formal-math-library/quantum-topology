/-
Cycles, boundaries and index sums under renumberings of two triangulations.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.CycleLaws
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Canon.Lemmas.ThreeDIndex.LatticeSum
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Identifies
import Canon.Lemmas.ThreeDIndex.OneEfficient
import Canon.Lemmas.ThreeDIndex.Relabelling
import Canon.Lemmas.ThreeDIndex.SummandTransport
import Canon.ThreeDIndex.MoveSequence

/-!
# Renumberings

A renumbering between two glued triangulations identifies their edges, their cycles and boundaries
on the cusp triangulations, and their sums over classes of edge weights.

## Main definitions

* `SpineCalculus.MoveTransport.Renumbering`

## Main results

* `SpineCalculus.MoveTransport.Renumbering.mem_peripheralBoundaries`
* `SpineCalculus.MoveTransport.Renumbering.isIndexSum`
-/

noncomputable section

open Finset Equiv HahnSeries TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- An even renumbering of `T` to `T'`, as data. -/
structure Renumbering (T : GluedTetrahedra M) (T' : GluedTetrahedra M') where
  /-- The new names of the tetrahedra. -/
  tet : T.Tet ≃ T'.Tet
  /-- The new numbers of the vertices. -/
  num : T.Tet → Perm (Fin 4)
  sign : ∀ t, Perm.sign (num t) = 1
  neighbour : ∀ t a, T'.neighbourSide (tet t) (num t a) =
    (tet (T.neighbourSide t a).1, num (T.neighbourSide t a).1 (T.neighbourSide t a).2)
  gluing : ∀ t a, T'.gluingPerm (tet t) (num t a) =
    num (T.neighbourSide t a).1 * T.gluingPerm t a * (num t)⁻¹

/-- An edge is seen from both sides of a face that contains it. -/
theorem edge_image_gluingPerm (T : GluedTetrahedra M) (t : T.Tet) {a : Fin 4} (s : TetEdge)
    (ha : a ∉ s.1) :
    T.edge (T.neighbourSide t a).1 ⟨s.1.image (T.gluingPerm t a),
        (card_image_of_injective _ (T.gluingPerm t a).injective).trans s.2⟩ = T.edge t s := by
  obtain ⟨f, β, hf⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, β)).1 = t ∧ (T.side (f, β)).2 = a := by simp [hf]
  cases β
  · simp only [T.neighbourSide_side_false, T.gluingPerm_side_false]
    exact (Quot.sound ⟨f, rfl, ha, rfl, by simp⟩).symm
  · simp only [T.neighbourSide_side_true, T.gluingPerm_side_true]
    refine Quot.sound ⟨f, rfl, ?_, rfl, by simp [image_image]⟩
    simpa [Equiv.symm_apply_eq, T.perm_apex] using ha

namespace Renumbering

/-- The gluing permutation at renumbered vertices. -/
theorem gluing_apply (R : Renumbering T T') (t : T.Tet) (b a : Fin 4) :
    T'.gluingPerm (R.tet t) (R.num t b) (R.num t a) =
      R.num (T.neighbourSide t b).1 (T.gluingPerm t b a) := by
  simp [R.gluing, Perm.mul_apply]

/-- The renumbering read backwards. -/
def symm (R : Renumbering T T') : Renumbering T' T where
  tet := R.tet.symm
  num t := (R.num (R.tet.symm t))⁻¹
  sign t := by simp [R.sign]
  neighbour t' b' := by
    obtain ⟨t, rfl⟩ := R.tet.surjective t'
    obtain ⟨b, rfl⟩ := (R.num t).surjective b'
    simp [R.neighbour]
  gluing t' b' := by
    obtain ⟨t, rfl⟩ := R.tet.surjective t'
    obtain ⟨b, rfl⟩ := (R.num t).surjective b'
    simp [R.neighbour, R.gluing, mul_assoc]

variable (R : Renumbering T T')

/-- The new name of an edge of a tetrahedron. -/
def tetEdge (t : T.Tet) : TetEdge ≃ TetEdge where
  toFun s := ⟨s.1.image (R.num t), (card_image_of_injective _ (R.num t).injective).trans s.2⟩
  invFun s := ⟨s.1.image (R.num t).symm,
    (card_image_of_injective _ (R.num t).symm.injective).trans s.2⟩
  left_inv s := by simp [image_image]
  right_inv s := by simp [image_image]

/-- The new name of an edge, as a map. -/
def edgeMap : T.Edge → T'.Edge :=
  Quot.lift (fun x : T.Tet × TetEdge => T'.edge (R.tet x.1) (R.tetEdge x.1 x.2)) (by
    rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, ht, hs, ht', hs'⟩
    simp only at ht hs ht' hs'
    subst ht ht'
    have e := edge_image_gluingPerm T' (R.tet (T.side (f, false)).1)
      (a := R.num (T.side (f, false)).1 (T.side (f, false)).2) (R.tetEdge (T.side (f, false)).1 s)
      fun h => hs ((R.num (T.side (f, false)).1).injective.mem_finset_image.1 h)
    simp only [R.neighbour, T.neighbourSide_side_false, R.gluing, T.gluingPerm_side_false] at e
    refine e.symm.trans (congrArg (T'.edge _) (Subtype.ext ?_))
    simp [tetEdge, hs', image_image, Perm.coe_mul, Function.comp_assoc])

/-- The edges before and after a renumbering. -/
def edgeEquiv : T.Edge ≃ T'.Edge where
  toFun := R.edgeMap
  invFun := R.symm.edgeMap
  left_inv x := by
    obtain ⟨⟨t, s⟩, rfl⟩ := Quot.mk_surjective x
    show T.edge _ _ = T.edge t s
    simp [symm, tetEdge, image_image]
  right_inv x := by
    obtain ⟨⟨t', s⟩, rfl⟩ := Quot.mk_surjective x
    obtain ⟨t, rfl⟩ := R.tet.surjective t'
    show T'.edge _ _ = T'.edge (R.tet t) s
    simp [symm, tetEdge, image_image]

/-- The edge rows follow the renumbering. -/
theorem edgeCount_eq (x : T.Edge) (t : T.Tet) (j : Fin 3) :
    T'.edgeCount (R.edgeEquiv x) (R.tet t) (relabelType (R.num t) j) = T.edgeCount x t j := by
  classical
  refine (card_equiv (R.tetEdge t) fun s => ?_).symm
  simp only [mem_filter, mem_univ, true_and]
  rw [parameterIndex_image (R.num t) s (R.tetEdge t s) rfl,
    (relabelType_bijective _).1.eq_iff]
  exact and_congr_left fun _ => (R.edgeEquiv.injective.eq_iff (a := T.edge t s)).symm

/-- The redundant weights follow the renumbering. -/
theorem mem_cuspLattice_iff (k : T'.Edge → ℤ) :
    k ∘ R.edgeEquiv ∈ T.cuspLattice ↔ k ∈ T'.cuspLattice := by
  rw [cuspLattice_eq_redundantWeights, cuspLattice_eq_redundantWeights]
  have e : ∀ t j, T.pairWeight (k ∘ R.edgeEquiv) t j =
      T'.pairWeight k (R.tet t) (relabelType (R.num t) j) := fun t j => by
    rw [← sum_mul_edgeCount, ← sum_mul_edgeCount, ← R.edgeEquiv.sum_comp]
    simp only [R.edgeCount_eq]
    rfl
  constructor
  · intro h t' j'
    obtain ⟨t, rfl⟩ := R.tet.surjective t'
    obtain ⟨j, rfl⟩ := (relabelType_bijective (R.num t)).2 j'
    obtain ⟨i, hi⟩ := (relabelType_bijective (R.num t)).2 1
    rw [← hi, ← e, ← e, h t j, h t i]
  · intro h t j
    rw [e, e, h, h (R.tet t) (relabelType (R.num t) 1)]

/-- **The sums over classes of edge weights agree.** -/
theorem isIndexSum (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) (hE' : T'.IsOneEfficient)
    {ω : T.Tet → Fin 3 → ℤ} {ω' : T'.Tet → Fin 3 → ℤ}
    (hω : ∀ t j, ω' (R.tet t) (relabelType (R.num t) j) = ω t j) {I : LaurentSeries ℤ}
    (hI : T.IsIndexSum ω I) : T'.IsIndexSum ω' I := by
  classical
  obtain ⟨I', hI'⟩ := hT'.exists_isIndexSum (hT'.isOneEfficient_iff.1 hE') ω'
  suffices I' = I from this ▸ hI'
  obtain ⟨s, hs, rfl⟩ :=
    hI.exists_family_equiv (hT.indexSummand_add_of_mem_cuspLattice ω) (Equiv.refl _) (Equiv.refl _) fun _ => 1
  obtain ⟨s', hs', rfl⟩ := hI'.exists_family_equiv (hT'.indexSummand_add_of_mem_cuspLattice ω') R.edgeEquiv R.tet
    fun t => Equiv.ofBijective _ (relabelType_bijective (R.num t))
  simp only [Equiv.refl_apply, Perm.one_apply] at hs
  simp only [Equiv.ofBijective_apply, R.edgeCount_eq, hω] at hs'
  have hL : T'.namedLattice R.edgeEquiv = T.namedLattice (Equiv.refl _) := by
    ext k
    show (fun i => k (R.edgeEquiv.symm i)) ∈ T'.cuspLattice ↔ k ∈ T.cuspLattice
    rw [← R.mem_cuspLattice_iff]
    simp [Function.comp_def]
  have key : ∀ {L L' : AddSubgroup (T.Edge → ℤ)}, L' = L →
      ∀ (F : SummableFamily ℤ ℤ ((T.Edge → ℤ) ⧸ L))
        (F' : SummableFamily ℤ ℤ ((T.Edge → ℤ) ⧸ L')),
        (∀ k, F' (QuotientAddGroup.mk k) = F (QuotientAddGroup.mk k)) → F'.hsum = F.hsum := by
    rintro L _ rfl F F' h
    refine congrArg SummableFamily.hsum (SummableFamily.ext fun x => ?_)
    obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact h k
  exact key hL s s' fun k => (hs' k).trans (hs k).symm

/-- The flux of weights follows the renumbering. -/
theorem sideFlux_eq {w : T.Tet → Fin 4 → Fin 4 → ℤ} {w' : T'.Tet → Fin 4 → Fin 4 → ℤ}
    (h : ∀ t a c, w' (R.tet t) (R.num t a) (R.num t c) = w t a c) (t : T.Tet) (a b : Fin 4) :
    T'.sideFlux w' (R.tet t) (R.num t a) (R.num t b) = T.sideFlux w t a b := by
  symm
  refine sum_equiv (Equiv.mulLeft (R.num t)) (fun π => ?_) fun π hπ => ?_
  · simp [R.sign]
  · obtain ⟨-, -, rfl, rfl⟩ := mem_filter.1 hπ
    simp [h]

/-- The flux read in the old numbers. -/
def pullFlux (φ' : T'.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (a b : Fin 4) : ℤ :=
  φ' (R.tet t) (R.num t a) (R.num t b)

/-- A cycle read in the old numbers is a cycle. -/
theorem pullFlux_mem (hi : ∀ t a, T.ideal t a) {φ' : T'.Tet → Fin 4 → Fin 4 → ℤ}
    (h : φ' ∈ T'.peripheralCycles) :
    R.pullFlux φ' ∈ T.peripheralCycles := by
  refine mem_peripheralCycles_of_glue hi (fun t a => peripheralCycle_self h _ _)
    (fun t a => (Equiv.sum_comp (R.num t) fun b => φ' (R.tet t) (R.num t a) b).trans
      (peripheralCycle_sum h _ _))
    fun t b a hab => ?_
  have e := flux_neighbourSide h (R.tet t) ((R.num t).injective.ne hab)
  rw [R.neighbour, R.gluing_apply] at e
  exact e

/-- **A boundary read in the old numbers is a boundary.** -/
theorem mem_peripheralBoundaries {φ' : T'.Tet → Fin 4 → Fin 4 → ℤ}
    (h : φ' ∈ T'.peripheralBoundaries) : R.pullFlux φ' ∈ T.peripheralBoundaries := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨g, hg⟩ := exists_lift_cuspVertex (T := T) (fun x => u (T'.vertexAt
      ⟨(R.tet x.1.1, R.num x.1.1 x.1.2.1, R.num x.1.1 x.1.2.2), (R.num x.1.1).injective.ne x.2⟩))
    fun t b a c hac hab hcb => by
      refine congrArg u ((T'.vertexAt_gluingPerm (R.tet t) (R.num t b) _ _
        ((R.num t).injective.ne hab) ((R.num t).injective.ne hcb)
        ((R.num t).injective.ne hac)).trans (congrArg T'.vertexAt (Subtype.ext ?_)))
      simp only [R.neighbour, R.gluing_apply]
  refine ⟨g, funext fun t => funext fun a => funext fun b => ?_⟩
  refine (R.sideFlux_eq (w' := T'.vertexWeight u) (fun t a c => ?_) t a b).symm
  by_cases hac : a = c
  · simp [vertexWeight, hac]
  · rw [T'.vertexWeight_of_ne _ _ ((R.num t).injective.ne hac), T.vertexWeight_of_ne _ _ hac, hg]

end Renumbering

end SpineCalculus.MoveTransport

end
