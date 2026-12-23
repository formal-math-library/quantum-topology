/-
Holonomy and index under renumberings.
-/
import Canon.Lemmas.ThreeDIndex.Homology.Fitted
import Canon.Lemmas.ThreeDIndex.Homology.Turning
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.RelabelData
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Sides

/-!
# Holonomy and index under renumberings

A renumbering carries multicurves, their components and their turning numbers; so it carries the
index at each class.  When the developments agree up to a change of base lifts it keeps the
holonomy of every cycle.

## Main results

* `SpineCalculus.MoveTransport.exists_isPeripheralIndex_relabelling`
* `SpineCalculus.MoveTransport.range_holonomy_relabelling`
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} {G P A : Type*} [Group G] [MulAction G P] [AddCommGroup A]

namespace Renumbering

variable {α : Type*} (R : Renumbering T T')

/-- Lists at the corners in the old numbers. -/
def pullLists (L : T'.Tet → Fin 4 → Fin 4 → List α) (t : T.Tet) (a c : Fin 4) : List α :=
  L (R.tet t) (R.num t a) (R.num t c)

/-- Fitting lists read in the old numbers fit. -/
theorem isFitted_pullLists {flip : α → α} {L : T'.Tet → Fin 4 → Fin 4 → List α}
    (hL : IsFitted flip L) : IsFitted flip (R.pullLists L) := by
  intro t b a c d hab hcb hdb hac had hcd
  have e := hL (R.tet t) (R.num t b) (R.num t a) (R.num t c) (R.num t d)
    ((R.num t).injective.ne hab) ((R.num t).injective.ne hcb) ((R.num t).injective.ne hdb)
    ((R.num t).injective.ne hac) ((R.num t).injective.ne had) ((R.num t).injective.ne hcd)
  rw [R.neighbour, R.gluing_apply, R.gluing_apply, R.gluing_apply] at e
  exact e

/-- Reading back in the new numbers gives the lists again. -/
theorem pullLists_symm (L : T.Tet → Fin 4 → Fin 4 → List α) (t : T.Tet) (a c : Fin 4) :
    R.symm.pullLists L (R.tet t) (R.num t a) (R.num t c) = L t a c := by
  simp [pullLists, symm]

variable (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal) (γ : T.NormalMulticurve)

/-- The renumbered multicurve. -/
def curve : T'.NormalMulticurve :=
  (R.symm.isFitted_pullLists (γ.isFitted hT)).toMulticurve hT' fun _ _ => γ.arcs_self _ _

/-- The arcs of the renumbered multicurve. -/
theorem arcs_curve (t : T.Tet) (a c : Fin 4) :
    (R.curve hT hT' γ).arcs (R.tet t) (R.num t a) (R.num t c) = γ.arcs t a c :=
  R.pullLists_symm γ.arcs t a c

/-- The turning numbers follow the renumbering. -/
theorem turningNumber_curve (t : T.Tet) (j : Fin 3) :
    (R.curve hT hT' γ).turningNumber (R.tet t) (relabelType (R.num t) j) =
      γ.turningNumber t j := by
  have key : ∀ p π : Perm (Fin 4), (leadingEdge (p * π)).parameterIndex =
      relabelType p (leadingEdge π).parameterIndex := fun p π =>
    parameterIndex_image p (leadingEdge π) (leadingEdge (p * π))
      (by simp [leadingEdge, image_insert, image_singleton])
  symm
  refine sum_equiv (Equiv.mulLeft (R.num t)) (fun π => ?_) fun π _ => ?_
  · simp [R.sign, key, (relabelType_bijective _).1.eq_iff]
  · simp [NormalMulticurve.cornerTurning, R.arcs_curve]

open Classical in
/-- The components follow the renumbering. -/
theorem sameComponent_curve {t u : T.Tet} {a c b d : Fin 4} {i j : ℕ}
    (hi : i < (γ.arcs t a c).length) (hj : j < (γ.arcs u b d).length) :
    (R.curve hT hT' γ).SameComponent (R.tet t, R.num t a, R.num t c, i)
        (R.tet u, R.num u b, R.num u d, j) ↔
      γ.SameComponent (t, a, c, i) (u, b, d, j) := by
  constructor <;> intro h
  · obtain ⟨W, hW, hfst, -, hnz⟩ := γ.exists_componentList hT hi
    have := (R.symm.isFitted_pullLists hW).weightAt_eq_zero_iff (γ := R.curve hT hT' γ)
      (fun t a c => hfst _ _ _) h
    simp only [weightAt, R.pullLists_symm] at this
    exact (hnz u b d j hj).1 fun h0 => (hnz t a c i hi).2 (.refl _) (this.2 h0)
  · obtain ⟨W, hW, hfst, -, hnz⟩ := (R.curve hT hT' γ).exists_componentList hT'
      (show i < ((R.curve hT hT' γ).arcs (R.tet t) (R.num t a) (R.num t c)).length by
        rwa [R.arcs_curve])
    have := (R.isFitted_pullLists hW).weightAt_eq_zero_iff (γ := γ)
      (fun t a c => (hfst _ _ _).trans (R.arcs_curve hT hT' γ t a c)) h
    exact (hnz _ _ _ j (by rwa [R.arcs_curve])).1 fun h0 =>
      (hnz _ _ _ i (by rwa [R.arcs_curve])).2 (.refl _) (this.2 h0)

/-- An essential multicurve stays essential. -/
theorem isEssential_curve (hγ : γ.IsEssential) : (R.curve hT hT' γ).IsEssential := by
  classical
  intro t' a' c' i hi hmem
  obtain ⟨t, rfl⟩ := R.tet.surjective t'
  obtain ⟨a, rfl⟩ := (R.num t).surjective a'
  obtain ⟨c, rfl⟩ := (R.num t).surjective c'
  have hi₀ : i < (γ.arcs t a c).length := by rwa [← R.arcs_curve hT hT' γ]
  refine hγ t a c i hi₀ ?_
  have h := R.mem_peripheralBoundaries hmem
  convert h using 1
  funext u x y
  refine (R.sideFlux_eq (fun u x z => ?_) u x y).symm
  unfold NormalMulticurve.componentTurning
  have e := R.arcs_curve hT hT' γ u x z
  refine Fintype.sum_equiv (finCongr (congrArg List.length e)) _ _ fun k => ?_
  simp only [finCongr_apply, Fin.val_cast]
  exact if_congr (R.sameComponent_curve hT hT' γ hi₀ (e ▸ k.2))
    (if_congr (by simp [e]) rfl rfl) rfl

/-- The class of the renumbered multicurve. -/
theorem homologyClass_curve {φ : T.peripheralCycles} {φ' : T'.peripheralCycles}
    (hφ : ∀ t a b, φ'.1 (R.tet t) (R.num t a) (R.num t b) = φ.1 t a b)
    (hγ : γ.homologyClass = φ) : (R.curve hT hT' γ).homologyClass = φ' := by
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
  have h := R.symm.mem_peripheralBoundaries
    (AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 hγ))
  convert h using 1
  funext t' a' b'
  obtain ⟨t, rfl⟩ := R.tet.surjective t'
  obtain ⟨a, rfl⟩ := (R.num t).surjective a'
  obtain ⟨b, rfl⟩ := (R.num t).surjective b'
  simp [pullFlux, symm, hφ, R.sideFlux_eq (w := γ.cornerTurning)
    (w' := (R.curve hT hT' γ).cornerTurning) fun t a c => congrArg signedCount
      (R.arcs_curve hT hT' γ t a c)]

end Renumbering

/-- The developments agree under a renumbering, up to the change `k` of base lifts. -/
structure AgreesRenumbering (R : Renumbering T T') (D : Development T G P)
    (D' : Development T' G P) (k : T.Tet → G) : Prop where
  vertex : ∀ t a, D'.vertex (R.tet t) (R.num t a) = k t • D.vertex t a
  deck : ∀ t b, D'.deck (R.tet t) (R.num t b) =
    k t * D.deck t b * (k (T.neighbourSide t b).1)⁻¹

variable {R : Renumbering T T'} {D : Development T G P} {D' : Development T' G P} {k : T.Tet → G}

/-- Corresponding cycles have equal holonomy. -/
theorem AgreesRenumbering.holonomy_eq (h : AgreesRenumbering R D D' k) (ξ : Shift G P A)
    [IsAddTorsionFree A] {φ : T.peripheralCycles} {φ' : T'.peripheralCycles}
    (hφ : ∀ t a b, φ'.1 (R.tet t) (R.num t a) (R.num t b) = φ.1 t a b) :
    D'.holonomy ξ φ' = D.holonomy ξ φ := by
  rw [← D.holonomy_gauge ξ k]
  have e : ∑ x, sideShift D' ξ φ'.1 x = ∑ x, sideShift (D.gauge k) ξ φ.1 x := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← R.tet.sum_comp]
    refine sum_congr rfl fun t _ => ?_
    rw [← Equiv.sum_comp (R.num t)]
    refine sum_congr rfl fun b _ => ?_
    symm
    refine sum_equiv (R.num t) (fun a => by simp) fun a ha => ?_
    have ha := (mem_filter.1 ha).2
    rw [hφ, crossing_eq (D.gauge k) ξ t ha, crossing_eq D' ξ _ ((R.num t).injective.ne ha),
      h.vertex, h.deck]
    rfl
  rw [sum_sideShift, sum_sideShift, ← two_nsmul, ← two_nsmul] at e
  exact nsmul_right_injective two_ne_zero e

/-- An index at both of two corresponding cycles. -/
theorem exists_isPeripheralIndex_of_renumbering (R : Renumbering T T') (hT : T.IsTorusCusped)
    (hT' : T'.IsTorusCusped) (hE : T.IsOneEfficient) (hE' : T'.IsOneEfficient)
    {φ : T.peripheralCycles} {φ' : T'.peripheralCycles}
    (hφ : ∀ t a b, φ'.1 (R.tet t) (R.num t a) (R.num t b) = φ.1 t a b) :
    ∃ I, T.IsPeripheralIndex φ I ∧ T'.IsPeripheralIndex φ' I := by
  obtain ⟨γ, hγ, hx⟩ := exists_essential_homologyClass hT.1 (φ : T.PeripheralHomology)
  obtain ⟨I, hI⟩ := hT.exists_isIndexSum (hT.isOneEfficient_iff.1 hE) γ.turningNumber
  have hI' := R.isIndexSum hT hT' hE' (R.turningNumber_curve hT.1 hT'.1 γ) hI
  have hγ' := R.isEssential_curve hT.1 hT'.1 γ hγ
  have hx' := R.homologyClass_curve hT.1 hT'.1 γ hφ hx
  exact ⟨I, ⟨⟨γ, hγ, hx⟩, fun δ hδ hδx =>
      hT.isIndexSum_of_homologyClass_eq hγ hδ (hx.trans hδx.symm) hI⟩, ⟨_, hγ', hx'⟩,
    fun δ hδ hδx => hT'.isIndexSum_of_homologyClass_eq hγ' hδ (hx'.trans hδx.symm) hI'⟩

/-- **Holonomy and index are carried by a renumbering.** -/
theorem exists_isPeripheralIndex_relabelling (h : AgreesRenumbering R D D' k) (ξ : Shift G P A)
    [IsAddTorsionFree A] (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) (hE : T.IsOneEfficient)
    (hE' : T'.IsOneEfficient) (φ : T.peripheralCycles) :
    ∃ φ' : T'.peripheralCycles, D'.holonomy ξ φ' = D.holonomy ξ φ ∧
      ∃ I, T.IsPeripheralIndex φ I ∧ T'.IsPeripheralIndex φ' I := by
  have hφ : ∀ t a b, (⟨_, R.symm.pullFlux_mem hT'.1.1 φ.2⟩ : T'.peripheralCycles).1 (R.tet t) (R.num t a)
      (R.num t b) = φ.1 t a b := fun t a b => by
    simp [Renumbering.pullFlux, Renumbering.symm]
  exact ⟨_, h.holonomy_eq ξ hφ, exists_isPeripheralIndex_of_renumbering R hT hT' hE hE' hφ⟩

/-- **A renumbering keeps the range of the holonomy.** -/
theorem range_holonomy_relabelling (h : AgreesRenumbering R D D' k) (ξ : Shift G P A)
    [IsAddTorsionFree A] (hi : ∀ t a, T.ideal t a) (hi' : ∀ t a, T'.ideal t a) :
    (D'.holonomy ξ).range = (D.holonomy ξ).range := by
  refine le_antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨φ', rfl⟩ := hz
    exact ⟨⟨_, R.pullFlux_mem hi φ'.2⟩, (h.holonomy_eq ξ fun _ _ _ => rfl).symm⟩
  · obtain ⟨φ, rfl⟩ := hz
    exact ⟨⟨_, R.symm.pullFlux_mem hi' φ.2⟩, h.holonomy_eq ξ fun t a b => by
      simp [Renumbering.pullFlux, Renumbering.symm]⟩

end SpineCalculus.MoveTransport

end
