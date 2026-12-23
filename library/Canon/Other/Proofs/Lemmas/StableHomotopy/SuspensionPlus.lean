import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SphereWedgeTopology
import Canon.Other.Proofs.Lemmas.StableHomotopy.NullClass
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionSpectrum
import Canon.Other.Proofs.Lemmas.StableHomotopy.ThomBaseConnectivity

/-!
# Suspension spectra of spaces with a disjoint base point

A space with a point added is `B₊`. A level of its suspension spectrum is `B` times the collapsed
cube with `B` times the base point collapsed, so by general position it has no stable homotopy in
negative degrees.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum Topology.Homotopy LinkHomology

variable (B : Type) [TopologicalSpace B]

/-- A space with a point added. -/
abbrev plusSpace : TopCat.{0} := TopCat.of (B ⊕ PUnit.{1})

/-- The added point. -/
abbrev plusBase : plusSpace B := Sum.inr PUnit.unit

variable {B} {C D : Type} [TopologicalSpace C] [TopologicalSpace D]

/-- A map of spaces, keeping the added points. -/
def plusMap (f : C(B, C)) : C(plusSpace B, plusSpace C) :=
  ⟨Sum.map f id, f.continuous.sumMap continuous_id⟩

theorem plusMap_base (f : C(B, C)) : plusMap f (plusBase B) = plusBase C := rfl

theorem plusMap_id : plusMap (ContinuousMap.id B) = ContinuousMap.id (plusSpace B) :=
  ContinuousMap.ext fun x => by cases x <;> rfl

theorem plusMap_comp (g : C(C, D)) (f : C(B, C)) :
    (plusMap g).comp (plusMap f) = plusMap (g.comp f) :=
  ContinuousMap.ext fun x => by cases x <;> rfl

variable (B) (n : ℕ)

/-- A point of the space and a point of the collapsed cube as a point of a level. -/
def plusCollapse : C(B × SphereWedge n Unit, SuspensionSpace (plusSpace B) (plusBase B) n) where
  toFun p := Quot.lift
    (Sum.elim (fun z => Quot.mk _ (z.2, Sum.inl p.1)) fun _ => Quot.mk _ (fun _ => 0, plusBase B))
    (by
      rintro _ _ ⟨z, rfl, rfl, hz⟩
      exact Quot.sound ⟨.inl hz, .inr rfl⟩) p.2
  continuous_toFun := by
    have : T2Space (Quot (SphereWedge.Rel n Unit)) := SphereWedge.t2Space
    let q : (Σ _ : Unit, Fin n → I) ⊕ PUnit.{1} → SphereWedge n Unit := Quot.mk _
    have hq : IsProperMap q := (continuous_quot_mk : Continuous q).isProperMap
    refine (((isProperMap_id (X := B)).prodMap hq).isClosedMap.isQuotientMap
      (continuous_id.prodMap continuous_quot_mk)
      (Function.surjective_id.prodMap Quot.mk_surjective)).continuous_iff.2 ?_
    refine Homeomorph.prodSumDistrib.symm.comp_continuous_iff'.1 (continuous_sum_dom.2 ⟨?_, ?_⟩)
    · exact continuous_quot_mk.comp ((((continuous_sigma fun _ : Unit => continuous_id) :
        Continuous fun z : Σ _ : Unit, Fin n → I => z.2).comp continuous_snd).prodMk
          (continuous_inl.comp continuous_fst))
    · exact continuous_const

variable {B n}

open scoped Classical in
/-- The coordinates of a point of a level away from its base point. -/
def plusCoord : SuspensionSpace (plusSpace B) (plusBase B) n → Option B × SphereWedge n Unit :=
  Quot.lift (fun a => if IsCollapsed (plusSpace B) (plusBase B) n a then (none, SphereWedge.base)
      else (a.2.getLeft?, SphereWedge.mk () a.1))
    fun _ _ h => (if_pos h.1).trans (if_pos h.2).symm

theorem plusCoord_base :
    plusCoord ((suspensionSpectrum (plusSpace B) (plusBase B)).base n) =
      (none, SphereWedge.base) :=
  if_pos (Or.inr rfl)

theorem plusCoord_mk (b : B) (u : Fin n → I) (hu : u ∉ Cube.boundary (Fin n)) :
    plusCoord (Quot.mk _ (u, Sum.inl b) : SuspensionSpace (plusSpace B) (plusBase B) n) =
      (some b, SphereWedge.mk () u) :=
  if_neg fun h => h.elim hu Sum.inl_ne_inr

theorem plusCoord_plusCollapse (a : B × SphereWedge n Unit) :
    (plusCoord (plusCollapse B n a)).2 = a.2 ∧
      (a.2 ≠ SphereWedge.base → (plusCoord (plusCollapse B n a)).1 = some a.1) := by
  obtain ⟨b, w⟩ := a
  induction w using Quot.ind with
  | mk z =>
    rcases z with ⟨⟨⟩, u⟩ | ⟨⟨⟩⟩
    · by_cases hu : u ∈ Cube.boundary (Fin n)
      · have e : (SphereWedge.mk () u : SphereWedge n Unit) = SphereWedge.base :=
          SphereWedge.mk_eq_base hu
        refine ⟨?_, fun h => absurd e h⟩
        show (plusCoord (plusCollapse B n (b, SphereWedge.mk () u))).2 = SphereWedge.mk () u
        rw [e]
        exact congrArg Prod.snd (plusCoord_base (B := B))
      · exact ⟨congrArg Prod.snd (plusCoord_mk b u hu),
          fun _ => congrArg Prod.fst (plusCoord_mk b u hu)⟩
    · exact ⟨congrArg Prod.snd (plusCoord_base (B := B)), fun h => absurd rfl h⟩

/-- A level of the suspension spectrum of a space with a point added is that space times the
collapsed cube, collapsed. -/
theorem isBaseCollapse_plusCollapse [Nonempty B] :
    CubeLoop.IsBaseCollapse (plusCollapse B n)
      ((suspensionSpectrum (plusSpace B) (plusBase B)).base n) := by
  refine ⟨Topology.isQuotientMap_iff_isClosed.2 ⟨fun x => ?_, fun s => ⟨
    fun h => h.preimage (plusCollapse B n).continuous, fun hs => ?_⟩⟩, fun _ => rfl,
    fun a c h => ?_⟩
  · induction x using Quot.ind with
    | mk a =>
      obtain ⟨u, b | ⟨⟨⟩⟩⟩ := a
      · exact ⟨(b, SphereWedge.mk () u), rfl⟩
      · exact ⟨(Classical.arbitrary B, SphereWedge.base), Quot.sound ⟨.inr rfl, .inr rfl⟩⟩
  · refine isQuotientMap_quot_mk.isClosed_preimage.1 ?_
    refine Homeomorph.prodSumDistrib.symm.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)
    · exact hs.preimage ((continuous_snd.prodMk
        ((SphereWedge.continuous_mk ()).comp continuous_fst)) :
          Continuous fun q : (Fin n → I) × B => (q.2, SphereWedge.mk () q.1))
    · by_cases h : (suspensionSpectrum (plusSpace B) (plusBase B)).base n ∈ s
      · convert isClosed_univ using 1
        refine Set.eq_univ_of_forall fun q => ?_
        show (Quot.mk _ (q.1, plusBase B) : SuspensionSpace (plusSpace B) (plusBase B) n) ∈ s
        rwa [(mk_eq_base_iff (plusSpace B) (plusBase B) n (q.1, plusBase B)).2 (Or.inr rfl)]
      · convert isClosed_empty using 1
        refine Set.eq_empty_of_forall_notMem fun q => ?_
        show (Quot.mk _ (q.1, plusBase B) : SuspensionSpace (plusSpace B) (plusBase B) n) ∉ s
        rwa [(mk_eq_base_iff (plusSpace B) (plusBase B) n (q.1, plusBase B)).2 (Or.inr rfl)]
  · obtain ⟨ha, ha'⟩ := plusCoord_plusCollapse a
    obtain ⟨hc, hc'⟩ := plusCoord_plusCollapse c
    have e : a.2 = c.2 := ha.symm.trans ((congrArg (fun x => (plusCoord x).2) h).trans hc)
    exact ⟨e, fun hne => Option.some_injective _
      ((ha' hne).symm.trans ((congrArg (fun x => (plusCoord x).1) h).trans (hc' (e ▸ hne))))⟩

/-- A space with a point added has no stable homotopy in negative degrees. -/
theorem subsingleton_plusSpace_of_neg (B : Type) [TopologicalSpace B] {k : ℤ} (hk : k < 0) :
    Subsingleton ((suspensionSpectrum (plusSpace B) (plusBase B)).StableHomotopyGroup k) := by
  refine subsingleton_stableHomotopyGroup fun a => ⟨0, ?_⟩
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [show (a.suspendIter 0).loop = GenLoop.const from GenLoop.ext _ _ fun y => ?_]
    generalize (a.suspendIter 0).loop y = x
    induction x using Quot.ind with
    | mk b =>
      obtain ⟨u, b | ⟨⟨⟩⟩⟩ := b
      · exact isEmptyElim b
      · exact Quot.sound ⟨.inr rfl, .inr rfl⟩
  · exact (isBaseCollapse_plusCollapse (n := (a.suspendIter 0).index)).homotopic_const_of_lt
      (by have := (a.suspendIter 0).dim_eq; omega) _

end StableHomotopy

end Canon

end
