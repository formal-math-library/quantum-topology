import Canon.Other.Proofs.Lemmas.StableHomotopy.CellWedge
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereRealisation
import Canon.Other.Proofs.Lemmas.Topology.SphereLoopClasses
import Canon.Other.Proofs.StableHomotopy.HomotopyGroup

/-!
# The stable homotopy of a wedge of spheres

Maps out of a wedge of spheres add on stable homotopy when their values on the cells add, so
every class is the sum of its projections to finitely many cells. Hence a wedge of spheres has no
stable homotopy below the degrees of all its cells.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

namespace Spectrum

variable {E : Spectrum}

/-- The suspensions of a constant loop are constant. -/
theorem suspendLoopIter_const {l m : ℕ} :
    ∀ j, suspendLoopIter (GenLoop.const : Ω^ (Fin m) (E.space l) (E.base l)) j = GenLoop.const
  | 0 => rfl
  | j + 1 => (congrArg E.suspendLoop (suspendLoopIter_const j)).trans suspendLoop_const

end Spectrum

namespace CellWedge

open Spectrum

variable {R : Type} {level dim : R → ℕ} {E : Spectrum}

/-- Two loops that factor through one loop in a wedge, by maps whose values on the cubes are
homotopic, are homotopic. -/
theorem homotopic_of_cells {Y : Type*} [TopologicalSpace Y] {y₀ : Y} {n m : ℕ}
    (u : Ω^ (Fin m) ((cellWedge level dim).space n) ((cellWedge level dim).base n))
    (A B : Ω^ (Fin (m + 1)) Y y₀) (A' B' : I → Space level dim n → Y)
    (hA : ∀ y, A y = A' (y 0) (u (Fin.tail y))) (hB : ∀ y, B y = B' (y 0) (u (Fin.tail y)))
    (hA₀ : ∀ t, A' t (base level dim n) = y₀) (hB₀ : ∀ t, B' t (base level dim n) = y₀)
    (h : ∀ r j, ∀ hr : level r + j = n, ∃ a b : Ω^ (Fin (dim r + j + 1)) Y y₀,
      GenLoop.Homotopic a b ∧ (∀ t p, A' t (mk r j hr p) = a (Fin.cons t p)) ∧
        ∀ t p, B' t (mk r j hr p) = b (Fin.cons t p)) :
    GenLoop.Homotopic A B := by
  choose a b hab ha hb using h
  let K := fun r j hr => (hab r j hr).some
  let L : C(Space level dim n, C(I × I, Y)) := lift (ContinuousMap.const _ y₀) fun r j hr =>
    ⟨(⟨fun z : (Fin (dim r + j) → I) × (I × I) => K r j hr (z.2.1, Fin.cons z.2.2 z.1),
        (map_continuous (K r j hr)).comp ((continuous_fst.comp continuous_snd).prodMk
          (Continuous.finCons (continuous_snd.comp continuous_snd) continuous_fst))⟩ :
        C((Fin (dim r + j) → I) × (I × I), Y)).curry,
      fun p ⟨i, hi⟩ => ContinuousMap.ext fun q => ((K r j hr).eq_fst q.1
        ⟨i.succ, by simpa using hi⟩).trans ((a r j hr).2 _ ⟨i.succ, by simpa using hi⟩)⟩
  have hL0 : ∀ t x, L x (0, t) = A' t x := fun t x => by
    induction x using CellWedge.induction with
    | hb => exact (hA₀ t).symm
    | hmk r j hr p => exact ((K r j hr).apply_zero _).trans (ha r j hr t p).symm
  have hL1 : ∀ t x, L x (1, t) = B' t x := fun t x => by
    induction x using CellWedge.induction with
    | hb => exact (hB₀ t).symm
    | hmk r j hr p => exact ((K r j hr).apply_one _).trans (hb r j hr t p).symm
  have hL : ∀ s t x, (t = 0 ∨ t = 1) → L x (s, t) = y₀ := fun s t x ht => by
    induction x using CellWedge.induction with
    | hb => rfl
    | hmk r j hr p =>
      have hc : (Fin.cons t p : Fin (dim r + j + 1) → I) ∈ Cube.boundary _ :=
        ⟨0, by simpa using ht⟩
      exact ((K r j hr).eq_fst s hc).trans ((a r j hr).2 _ hc)
  have hu : Continuous fun z : I × (Fin (m + 1) → I) => L (u (Fin.tail z.2)) :=
    (map_continuous L).comp (u.1.continuous.comp
      (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))
  refine ⟨⟨⟨⟨fun z => L (u (Fin.tail z.2)) (z.1, z.2 0),
    hu.eval (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))⟩,
    fun y => (hL0 _ _).trans (hA y).symm, fun y => (hL1 _ _).trans (hB y).symm⟩,
    fun s y hy => ?_⟩⟩
  refine Eq.trans ?_ (A.2 y hy).symm
  obtain ⟨i, hi⟩ := hy
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact hL s _ _ hi
  · exact congrArg (fun x => L x (s, y 0)) (u.2 _ ⟨i, hi⟩)

/-- Maps out of a wedge of spheres whose values on the cubes add give adding maps on stable
homotopy. -/
theorem stableHomotopyMap_add_of_homotopic {φ ψ χ : cellWedge level dim ⟶ E}
    (h : ∀ r j, GenLoop.Homotopic
      (GenLoop.transAt 0 (suspendLoopIter (mapLoop φ (cellLoop level dim r)) (j + 1))
        (suspendLoopIter (mapLoop ψ (cellLoop level dim r)) (j + 1)))
      (suspendLoopIter (mapLoop χ (cellLoop level dim r)) (j + 1)))
    {k : ℤ} (c : (cellWedge level dim).StableHomotopyGroup k) :
    stableHomotopyMap χ k c = stableHomotopyMap φ k c + stableHomotopyMap ψ k c := by
  obtain ⟨n, m, hn, u⟩ := c
  have hn' : ((m + 1 : ℕ) : ℤ) = (n + 1 : ℕ) + k := by push_cast; omega
  have hs : ∀ ω : cellWedge level dim ⟶ E,
      stableHomotopyMap ω k (.mk ⟨n, m, hn, u⟩) = StableHomotopyGroup.mk
        ⟨n + 1, m + 1, hn', mapLoop ω ((cellWedge level dim).suspendLoop u)⟩ := fun ω =>
    congrArg (stableHomotopyMap ω k)
      (Quot.sound (Step.suspend (⟨n, m, hn, u⟩ : (cellWedge level dim).Representative k)))
  refine (hs χ).trans (Eq.trans ?_ ((congrArg₂ (· + ·) (hs φ) (hs ψ)).trans
    (mk_add_mk hn' _ _)).symm)
  refine Quot.sound (Step.homotopic hn' ?_)
  refine homotopic_of_cells u _ _
    (fun t x => χ.app (n + 1) (structureMap level dim n (t, x)))
    (fun t x => if (t : ℝ) ≤ 1 / 2
      then φ.app (n + 1) (structureMap level dim n (Set.projIcc 0 1 zero_le_one (2 * t), x))
      else ψ.app (n + 1) (structureMap level dim n (Set.projIcc 0 1 zero_le_one (2 * t - 1), x)))
    (fun _ => rfl) (fun y => ?_) (fun t => χ.map_base _)
    (fun t => by split_ifs <;> first | exact φ.map_base _ | exact ψ.map_base _)
    fun r j hr => ?_
  · simp only [GenLoop.transAt, GenLoop.coe_copy]
    have e : ∀ v : I, ∀ ω : cellWedge level dim ⟶ E,
        mapLoop ω ((cellWedge level dim).suspendLoop u) (Function.update y 0 v) =
          ω.app (n + 1) (structureMap level dim n (v, u (Fin.tail y))) := fun v ω => by
      show ω.app (n + 1) (structureMap level dim n
        (Function.update y 0 v 0, u (Fin.tail (Function.update y 0 v)))) = _
      rw [Function.update_self, Fin.tail_update_zero]
    rw [e, e]
  · cases hr
    refine ⟨_, _, (h r j).symm, fun t p => app_mk χ r (j + 1) _, fun t p => ?_⟩
    simp only [GenLoop.transAt, GenLoop.coe_copy, Fin.cons_zero, Fin.update_cons_zero]
    split_ifs <;> exact app_mk _ r (j + 1) _

/-- A suspension of a concatenation is the concatenation of the suspensions in the coordinate in
front. -/
theorem homotopic_suspendLoopIter_transAt {l m : ℕ} (i : Fin m)
    (f g : Ω^ (Fin m) (E.space l) (E.base l)) (j : ℕ) :
    GenLoop.Homotopic (GenLoop.transAt 0 (suspendLoopIter f (j + 1)) (suspendLoopIter g (j + 1)))
      (suspendLoopIter (GenLoop.transAt i f g) (j + 1)) := by
  suffices ∀ j, ∃ i' : Fin (m + j), suspendLoopIter (GenLoop.transAt i f g) j =
      GenLoop.transAt i' (suspendLoopIter f j) (suspendLoopIter g j) by
    obtain ⟨i', hi'⟩ := this (j + 1)
    rw [hi']
    exact Quotient.exact (HomotopyGroup.transAt_indep _ _ _)
  intro j
  induction j with
  | zero => exact ⟨i, rfl⟩
  | succ j ih =>
    obtain ⟨i', hi'⟩ := ih
    exact ⟨i'.succ, (congrArg E.suspendLoop hi').trans (suspendLoop_transAt i' _ _)⟩

/-- The map given by concatenated loops is the sum of the maps given by the loops. -/
theorem stableHomotopyMap_cellDesc_transAt (i : ∀ r, Fin (dim r))
    (f g : ∀ r, Ω^ (Fin (dim r)) (E.space (level r)) (E.base (level r))) {k : ℤ}
    (c : (cellWedge level dim).StableHomotopyGroup k) :
    stableHomotopyMap (cellDesc fun r => GenLoop.transAt (i r) (f r) (g r)) k c =
      stableHomotopyMap (cellDesc f) k c + stableHomotopyMap (cellDesc g) k c :=
  stableHomotopyMap_add_of_homotopic (fun r j => by
    simp only [mapLoop_cellDesc]
    exact homotopic_suspendLoopIter_transAt (i r) (f r) (g r) j) c

open scoped Classical in
variable (level dim) in
/-- The map of a wedge of spheres to itself that keeps the cells in `P` and collapses the others. -/
def cellRestrict (P : Set R) : cellWedge level dim ⟶ cellWedge level dim :=
  cellDesc fun r => if r ∈ P then cellLoop level dim r else GenLoop.const

open scoped Classical in
theorem mapLoop_cellRestrict (P : Set R) (r : R) :
    mapLoop (cellRestrict level dim P) (cellLoop level dim r) =
      if r ∈ P then cellLoop level dim r else GenLoop.const :=
  mapLoop_cellDesc _ r

theorem cellRestrict_comp (P Q : Set R) :
    cellRestrict level dim P ≫ cellRestrict level dim Q = cellRestrict level dim (P ∩ Q) := by
  classical
  refine hom_ext fun r => ?_
  change mapLoop (cellRestrict level dim Q)
    (mapLoop (cellRestrict level dim P) (cellLoop level dim r)) = _
  rw [mapLoop_cellRestrict, mapLoop_cellRestrict]
  by_cases hP : r ∈ P
  · rw [if_pos hP, mapLoop_cellRestrict]
    simp [hP]
  · rw [if_neg hP, if_neg fun h => hP h.1]
    exact GenLoop.ext _ _ fun _ => (cellRestrict level dim Q).map_base _

theorem cellRestrict_empty :
    cellRestrict level dim ∅ = trivialMap (cellWedge level dim) (cellWedge level dim) := by
  classical
  refine hom_ext fun r => ?_
  rw [mapLoop_cellRestrict, if_neg (Set.notMem_empty r)]
  rfl

/-- A class is the sum of its restrictions to a set of cells and to the other cells. -/
theorem add_cellRestrict_compl (P : Set R) {k : ℤ}
    (c : (cellWedge level dim).StableHomotopyGroup k) :
    stableHomotopyMap (cellRestrict level dim P) k c +
      stableHomotopyMap (cellRestrict level dim Pᶜ) k c = c := by
  classical
  refine (stableHomotopyMap_add_of_homotopic (χ := 𝟙 _) (fun r j => ?_) c).symm.trans
    (congrFun (stableHomotopyMap_id _ k) c)
  have e : ∀ a : Ω^ (Fin (dim r + (j + 1))) ((cellWedge level dim).space (level r + (j + 1)))
      ((cellWedge level dim).base _),
      GenLoop.Homotopic (GenLoop.transAt 0 a GenLoop.const) a ∧
        GenLoop.Homotopic (GenLoop.transAt 0 GenLoop.const a) a := fun a =>
    ⟨Quotient.exact (HomotopyGroup.mul_spec.symm.trans (one_mul (M := HomotopyGroup _ _ _) ⟦a⟧)),
      Quotient.exact (HomotopyGroup.mul_spec.symm.trans (mul_one (M := HomotopyGroup _ _ _) ⟦a⟧))⟩
  rw [mapLoop_cellRestrict, mapLoop_cellRestrict]
  by_cases hr : r ∈ P
  · rw [if_pos hr, if_neg (Set.notMem_compl_iff.2 hr), suspendLoopIter_const]
    exact (e _).1
  · rw [if_neg hr, if_pos (Set.mem_compl hr), suspendLoopIter_const]
    exact (e _).2

/-- Restricting to a finite set of cells gives the sum of the restrictions to its cells. -/
theorem stableHomotopyMap_cellRestrict_finset (S : Finset R) {k : ℤ}
    (c : (cellWedge level dim).StableHomotopyGroup k) :
    stableHomotopyMap (cellRestrict level dim S) k c =
      ∑ r ∈ S, stableHomotopyMap (cellRestrict level dim {r}) k c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cellRestrict_empty, stableHomotopyMap_trivialMap]
  | insert a S ha ih =>
    have h : ∀ P, stableHomotopyMap (cellRestrict level dim P) k
        (stableHomotopyMap (cellRestrict level dim ↑(insert a S)) k c) =
          stableHomotopyMap (cellRestrict level dim (↑(insert a S) ∩ P)) k c := fun P => by
      rw [← cellRestrict_comp, stableHomotopyMap_comp]; rfl
    rw [← add_cellRestrict_compl {a}
      (stableHomotopyMap (cellRestrict level dim ↑(insert a S)) k c), h, h,
      Finset.sum_insert ha, ← ih]
    have e₁ : (↑(insert a S) : Set R) ∩ {a} = {a} := by simp
    have e₂ : (↑(insert a S) : Set R) ∩ {a}ᶜ = ↑S := by
      ext r
      by_cases hr : r = a <;> simp [hr, ha]
    rw [e₁, e₂]

/-- Every class is fixed by the restriction to finitely many cells. -/
theorem exists_finset_cellRestrict {k : ℤ} (c : (cellWedge level dim).StableHomotopyGroup k) :
    ∃ S : Finset R, stableHomotopyMap (cellRestrict level dim S) k c = c := by
  classical
  obtain ⟨n, m, hn, f⟩ := c
  let T : Set R := {r | ∃ z : Cube level dim n, z.1.1.1 = r ∧ z.2 ∉ Cube.boundary _ ∧
    mk z.1.1.1 z.1.1.2 z.1.2 z.2 ∈ Set.range f}
  choose z hzr hzb hzf using fun r : T => r.2
  let x : T → Space level dim n := fun r => mk (z r).1.1.1 (z r).1.1.2 (z r).1.2 (z r).2
  have hx : ∀ r, openCube n (x r) = some (z r) := fun r => openCube_mk_of_notMem (hzb r)
  -- one point in each open cube that the loop meets: every set of these points is closed
  have hcl : ∀ s : Set T, IsClosed (x '' s) := fun s => by
    refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)
    · refine isClosed_sigma_iff.2 fun d => Set.Finite.isClosed (Set.Subsingleton.finite ?_)
      rintro p ⟨r, -, hp⟩ q ⟨s, -, hq⟩
      have key : ∀ (p : Fin (dim d.1.1 + d.1.2) → I) (r : T),
          x r = Quot.mk _ (Sum.inl ⟨d, p⟩) → z r = ⟨d, p⟩ ∧ r.1 = d.1.1 := fun p r e => by
        have := congrArg (openCube n) e
        rw [hx] at this
        change some (z r) = if p ∈ _ then none else some ⟨d, p⟩ at this
        split_ifs at this with hp
        exact ⟨Option.some.inj this, (hzr r).symm.trans (by rw [Option.some.inj this])⟩
      obtain ⟨e, hr⟩ := key p r hp
      obtain ⟨e', hs⟩ := key q s hq
      obtain rfl : r = s := Subtype.ext (hr.trans hs.symm)
      exact (Sigma.mk.inj (e.symm.trans e')).2.eq
    · refine (Set.Subsingleton.finite fun a _ b _ => Subsingleton.elim a b).isClosed
  have hinj : Function.Injective x := fun r s e => by
    have := congrArg (openCube n) e
    rw [hx, hx] at this
    exact Subtype.ext ((hzr r).symm.trans ((congrArg (fun z => z.1.1.1)
      (Option.some.inj this)).trans (hzr s)))
  have hc : IsCompact (Set.range x) := (isCompact_range f.1.continuous).of_isClosed_subset
    (show IsClosed (Set.range x) from Set.image_univ ▸ hcl Set.univ) (Set.range_subset_iff.2 hzf)
  have : DiscreteTopology (Set.range x) := discreteTopology_iff_forall_isClosed.2 fun s => by
    have e : s = Subtype.val ⁻¹' (x '' (Set.rangeFactorization x ⁻¹' s)) := by
      ext ⟨_, r, rfl⟩
      refine ⟨fun h => ⟨r, h, rfl⟩, ?_⟩
      rintro ⟨r', h, e⟩
      cases hinj e
      exact h
    rw [e]
    exact (hcl _).preimage continuous_subtype_val
  have : CompactSpace (Set.range x) := isCompact_iff_compactSpace.1 hc
  have hfin : T.Finite := by
    have : Finite (Set.range x) := finite_of_compact_of_discrete
    have : Finite T := Finite.of_injective (Set.rangeFactorization x) fun r s e =>
      hinj (congrArg Subtype.val e)
    exact Set.toFinite T
  refine ⟨hfin.toFinset, congrArg StableHomotopyGroup.mk (congrArg
    (fun g => (⟨n, m, hn, g⟩ : (cellWedge level dim).Representative k))
    (GenLoop.ext _ _ fun y => ?_))⟩
  change (cellRestrict level dim ↑hfin.toFinset).app n (f y) = f y
  have hy : f y ∈ Set.range f := ⟨y, rfl⟩
  generalize f y = w at hy ⊢
  induction w using CellWedge.induction with
  | hb => exact (cellRestrict level dim _).map_base n
  | hmk r j hr p =>
    by_cases hp : p ∈ Cube.boundary _
    · rw [mk_eq_base r j hr hp]
      exact (cellRestrict level dim _).map_base n
    · have : r ∈ T := ⟨⟨⟨(r, j), hr⟩, p⟩, rfl, hp, hy⟩
      cases hr
      rw [app_mk, mapLoop_cellRestrict, if_pos (by simpa using this)]
      exact suspendLoopIter_cellLoop r j p

variable (level dim)

/-- The inclusion of the sphere of one cell. -/
def cellInclusion (r : R) :
    cellWedge (fun _ : Unit => level r) (fun _ => dim r) ⟶ cellWedge level dim :=
  cellDesc fun _ => cellLoop level dim r

open scoped Classical in
/-- The projection to the sphere of one cell. -/
def cellProjection (r : R) :
    cellWedge level dim ⟶ cellWedge (fun _ : Unit => level r) (fun _ => dim r) :=
  cellDesc fun r' => if h : r' = r then
      h ▸ cellLoop (fun _ : Unit => level r) (fun _ => dim r) () else GenLoop.const

theorem cellProjection_comp_cellInclusion (r : R) :
    cellProjection level dim r ≫ cellInclusion level dim r = cellRestrict level dim {r} := by
  classical
  refine hom_ext fun r' => ?_
  change mapLoop (cellInclusion level dim r)
    (mapLoop (cellProjection level dim r) (cellLoop level dim r')) = _
  rw [cellProjection, mapLoop_cellDesc, mapLoop_cellRestrict]
  by_cases h : r' = r
  · subst h
    rw [dif_pos rfl, if_pos (Set.mem_singleton r')]
    exact mapLoop_cellDesc _ ()
  · rw [dif_neg h, if_neg (by simpa using h)]
    exact GenLoop.ext _ _ fun _ => (cellInclusion level dim r).map_base _

variable {level dim}

/-- Every class is a finite sum of classes from single cells. -/
theorem exists_sum_cells {k : ℤ} (c : (cellWedge level dim).StableHomotopyGroup k) :
    ∃ S : Finset R, ∑ r ∈ S, stableHomotopyMap (cellInclusion level dim r) k
      (stableHomotopyMap (cellProjection level dim r) k c) = c := by
  obtain ⟨S, hS⟩ := exists_finset_cellRestrict c
  refine ⟨S, Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
    ((stableHomotopyMap_cellRestrict_finset S c).symm.trans hS)⟩
  rw [← cellProjection_comp_cellInclusion, stableHomotopyMap_comp]
  rfl

/-- A class whose projections to all cells vanish is zero. -/
theorem eq_zero_of_cellProjection {k : ℤ} {c : (cellWedge level dim).StableHomotopyGroup k}
    (h : ∀ r, stableHomotopyMap (cellProjection level dim r) k c = 0) : c = 0 := by
  obtain ⟨S, hS⟩ := exists_sum_cells c
  exact hS.symm.trans (Finset.sum_eq_zero fun r _ => by rw [h, stableHomotopyMap_zero])

/-! ### The sphere of one cell -/

section Sphere

open LinkHomology

variable (l d : ℕ) {j M : ℕ} (hM : d + j = M)

/-- The identity of a sphere, read on a cube of the same dimension. -/
def sphereCell {i : ℕ} (h : l + i = l + j) :
    Ω^ (Fin (d + i)) (SphereWedge M Unit) SphereWedge.base := by
  obtain rfl : d + i = M := by omega
  exact CubeLoop.identityLoop (d + i)

/-- A level of the sphere of one cell, read as a sphere. -/
def toSphere : C(Space (fun _ : Unit => l) (fun _ => d) (l + j), SphereWedge M Unit) :=
  lift SphereWedge.base fun _ _ h => sphereCell l d hM h

/-- A sphere, read as a level of the sphere of one cell. -/
def ofSphere : C(SphereWedge M Unit, Space (fun _ : Unit => l) (fun _ => d) (l + j)) := by
  subst hM
  exact ⟨Quot.lift (Sum.elim (fun z => mk () j rfl z.2) fun _ => base _ _ _)
      (by
        rintro _ _ ⟨z, rfl, rfl, hz⟩
        exact mk_eq_base (level := fun _ : Unit => l) (dim := fun _ => d) () j rfl hz),
    continuous_quot_lift _ (Continuous.sumElim
      (continuous_sigma fun _ =>
        continuous_mk (level := fun _ : Unit => l) (dim := fun _ => d) () j rfl) continuous_const)⟩

theorem ofSphere_base : ofSphere l d hM SphereWedge.base = base _ _ _ := by
  subst hM
  rfl

theorem ofSphere_toSphere (x : Space (fun _ : Unit => l) (fun _ => d) (l + j)) :
    ofSphere l d hM (toSphere l d hM x) = x := by
  subst hM
  induction x using CellWedge.induction with
  | hb => rfl
  | hmk r i hr p =>
    obtain rfl : i = j := Nat.add_left_cancel hr
    rfl

/-- A loop of a sphere, read in a level of the sphere of one cell. -/
def ofSphereLoop {m : ℕ} (f : Ω^ (Fin m) (SphereWedge M Unit) SphereWedge.base) :
    Ω^ (Fin m) ((cellWedge (fun _ : Unit => l) fun _ => d).space (l + j))
      ((cellWedge (fun _ : Unit => l) fun _ => d).base (l + j)) :=
  ⟨(ofSphere l d hM).comp f.1,
    fun y hy => (congrArg (ofSphere l d hM) (f.2 y hy)).trans (ofSphere_base l d hM)⟩

/-- A loop of a level of the sphere of one cell, read in a sphere. -/
def toSphereLoop {m : ℕ} (f : Ω^ (Fin m) ((cellWedge (fun _ : Unit => l) fun _ => d).space (l + j))
      ((cellWedge (fun _ : Unit => l) fun _ => d).base (l + j))) :
    Ω^ (Fin m) (SphereWedge M Unit) SphereWedge.base :=
  ⟨(toSphere l d hM).comp f.1, fun y hy => congrArg (toSphere l d hM) (f.2 y hy)⟩

theorem ofSphereLoop_toSphereLoop {m : ℕ}
    (f : Ω^ (Fin m) ((cellWedge (fun _ : Unit => l) fun _ => d).space (l + j))
      ((cellWedge (fun _ : Unit => l) fun _ => d).base (l + j))) :
    ofSphereLoop l d hM (toSphereLoop l d hM f) = f :=
  GenLoop.ext _ _ fun _ => ofSphere_toSphere l d hM _

theorem homotopic_ofSphereLoop {m : ℕ} {f g : Ω^ (Fin m) (SphereWedge M Unit) SphereWedge.base}
    (h : GenLoop.Homotopic f g) :
    GenLoop.Homotopic (ofSphereLoop l d hM f) (ofSphereLoop l d hM g) :=
  Nonempty.map (fun H => H.compContinuousMap (ofSphere l d hM)) h

/-- The sphere of one cell has trivial stable homotopy below its degree. -/
theorem subsingleton_oneCell {k : ℤ} (hk : k < (d : ℤ) - l) :
    Subsingleton ((cellWedge (fun _ : Unit => l) fun _ => d).StableHomotopyGroup k) :=
  Spectrum.subsingleton_stableHomotopyGroup fun a => by
    refine ⟨l, ?_⟩
    have hi : l ≤ (a.suspendIter l).index := by
      rw [Spectrum.Representative.index_suspendIter]; omega
    generalize a.suspendIter l = b at hi ⊢
    obtain ⟨n, m, hn, f⟩ := b
    change GenLoop.Homotopic f GenLoop.const
    obtain ⟨j, rfl⟩ := Nat.le.dest hi
    have := homotopic_ofSphereLoop l d rfl (genLoop_homotopic_const_sphereWedge
      (n := d + j) (by push_cast at hn; omega) (toSphereLoop l d rfl f))
    rw [ofSphereLoop_toSphereLoop] at this
    exact this.trans (Eq.subst (motive := GenLoop.Homotopic _) (GenLoop.ext _ _
      fun _ => ofSphere_base l d rfl) (GenLoop.Homotopic.refl _))

end Sphere

/-- A wedge of spheres has trivial stable homotopy below the degrees of all its cells. -/
theorem subsingleton_cellWedge {k : ℤ} (h : ∀ r, k < (dim r : ℤ) - level r) :
    Subsingleton ((cellWedge level dim).StableHomotopyGroup k) :=
  subsingleton_of_forall_eq 0 fun _ => eq_zero_of_cellProjection fun r =>
    (subsingleton_oneCell (level r) (dim r) (h r)).elim _ _

end CellWedge

end StableHomotopy

end Canon

end
