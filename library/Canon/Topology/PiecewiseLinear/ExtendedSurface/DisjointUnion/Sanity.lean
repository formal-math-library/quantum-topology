/-
Tests of disjoint unions of extended surfaces.
-/
import Canon.Lemmas.ExtendedSurface.Triangle
import Canon.Topology.PiecewiseLinear.ExtendedSurface.Sanity
import Canon.Topology.PiecewiseLinear.ExtendedSurface.DisjointUnion

noncomputable section

namespace PLExtendedSurfaceUnionSanity

open Geometry Geometry.SimplicialComplex Set Topology Given_8f384dc2 PLExtendedSurfaceModel
open PLExtendedSurface LagrangianTorusModel PLExtendedSurfaceSanity

/-- The whole homology of a disjoint union comes from the two summands. -/
theorem top_eq_sup {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : X ⊕ Y ≃ₜ Z) (x₀ : X) (y₀ : Y) :
    (⊤ : Submodule ℝ (realH1 Z)) =
      (⊤ : Submodule ℝ (realH1 X)).map
          (realH1Map ⟨e ∘ Sum.inl, e.continuous.comp continuous_inl⟩) ⊔
        (⊤ : Submodule ℝ (realH1 Y)).map
          (realH1Map ⟨e ∘ Sum.inr, e.continuous.comp continuous_inr⟩) := by
  rw [show (⟨e ∘ Sum.inl, e.continuous.comp continuous_inl⟩ : C(X, Z)) =
      (⟨e, e.continuous⟩ : C(X ⊕ Y, Z)).comp ⟨Sum.inl, continuous_inl⟩ from rfl,
    show (⟨e ∘ Sum.inr, e.continuous.comp continuous_inr⟩ : C(Y, Z)) =
      (⟨e, e.continuous⟩ : C(X ⊕ Y, Z)).comp ⟨Sum.inr, continuous_inr⟩ from rfl,
    realH1Map_comp, realH1Map_comp, Submodule.map_comp, Submodule.map_comp, ← Submodule.map_sup,
    Submodule.map_top, Submodule.map_top, Cap.h1_sum x₀ y₀, Submodule.map_top]
  exact (LinearMap.range_eq_top.2 (Cap.homeo_surj e)).symm

/-- The empty space has no homology. -/
theorem subsingleton_realH1_empty : Subsingleton (realH1 Empty) :=
  ModuleCat.subsingleton_of_isZero
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℝ) 1 (ModuleCat.of ℝ ℝ) (TopCat.of Empty) one_ne_zero)

/-! ### The pair of pants next to a disc -/

open scoped Classical in
/-- The identification of the points of `pants ⊔ disc` with those of `pantsDisc`. -/
def pantsDiscEquiv : pants.carrier ⊕ disc.carrier ≃ₜ pantsDisc.carrier := Cap.splitH.symm

open scoped Classical in
/-- `pantsDisc` is the disjoint union of the pair of pants and the disc. -/
theorem pantsDisc_isDisjointUnion : IsDisjointUnion pants disc pantsDisc pantsDiscEquiv := by
  refine ⟨isPL_push _ _ Cap.j1 Cap.hJ1, isPL_push _ _ Cap.j2 Cap.hJ2,
    isOrientationPreserving_push _ _ Cap.j1 Cap.hJ1 Cap.sgJ1,
    isOrientationPreserving_push _ _ Cap.j2 Cap.hJ2 Cap.sgJ2,
    ⟨Equiv.refl (Fin 3 ⊕ Fin 1), fun i s => ?_, fun i s => ?_⟩, ?_⟩
  · exact Cap.splitH.injective
      ((Cap.split_param_inl i s).trans (Cap.splitH.apply_symm_apply _).symm)
  · exact Cap.splitH.injective
      ((Cap.split_param_inr i s).trans (Cap.splitH.apply_symm_apply _).symm)
  · exact top_eq_sup pantsDiscEquiv (Cap.seamP 0 0) (Cap.seamD 0)

open scoped Classical in
/-- The circles of a union are those of both summands: two pairs of pants have too many. -/
theorem pants_pants_not_pantsDisc (e : pants.carrier ⊕ pants.carrier ≃ₜ pantsDisc.carrier) :
    ¬ IsDisjointUnion pants pants pantsDisc e := by
  rintro ⟨-, -, -, -, ⟨σ, -⟩, -⟩
  have h := Fintype.card_congr
    (show (Fin 3 ⊕ Fin 3) ≃ (Fin 3 ⊕ Fin 1) from σ)
  simp at h

/-- In a union each circle comes from exactly one summand. -/
theorem param_mem_range {Y₁ Y₂ Y : PLExtendedSurface} {e : Y₁.carrier ⊕ Y₂.carrier ≃ₜ Y.carrier}
    (h : IsDisjointUnion Y₁ Y₂ Y e) (j : Y.boundaryIndex) (s : stdPLCircle) :
    (∃ i, Y.param j s = e (Sum.inl (Y₁.param i s))) ∨
      ∃ i, Y.param j s = e (Sum.inr (Y₂.param i s)) := by
  obtain ⟨-, -, -, -, ⟨σ, h₁, h₂⟩, -⟩ := h
  obtain ⟨k, rfl⟩ := σ.surjective j
  rcases k with i | i
  · exact Or.inl ⟨i, h₁ i s⟩
  · exact Or.inr ⟨i, h₂ i s⟩

/-! ### The torus and the empty surface -/

open scoped Classical in
/-- The torus with the line of the longitude. -/
def torusLong : PLExtendedSurface :=
  { torus with
    lagrangian := torusLine 0 1
    isLagrangian := ⟨(isIsotropic_iff _).2 fun x hx y hy => by
        rw [← orthogonal_torusLine (a := 0) (b := 1) (Or.inr one_ne_zero)] at hy
        exact hy x hx,
      fun V hV hle x hx => by
        rw [← orthogonal_torusLine (a := 0) (b := 1) (Or.inr one_ne_zero)]
        exact fun y hy => (isIsotropic_iff V).1 hV y (hle hy) x hx⟩ }

open scoped Classical in
/-- The empty surface is a unit: on the right, for every surface. -/
theorem union_empty (Y : PLExtendedSurface) :
    IsDisjointUnion Y PLExtendedSurface.emptySurface Y (Homeomorph.sumEmpty Y.carrier Empty) := by
  refine ⟨(Homeo.refl Y).2.1, ?_, fun c hc => ⟨c, hc, .refl⟩,
    fun c _ => ((c ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩ : Empty)).elim,
    ⟨Equiv.sumEmpty Y.boundaryIndex Empty, fun i s => rfl, fun i => i.elim⟩, ?_⟩
  · refine ⟨PLExtendedSurface.emptySurface.pl.isCombinatorialManifoldWithBoundary.1, ⊥,
      by simp [SimplicialComplex.faces_bot], rfl, fun s hs => ?_⟩
    simp [SimplicialComplex.faces_bot] at hs
  · show Y.lagrangian = Y.lagrangian.map (realH1Map (ContinuousMap.id Y.carrier)) ⊔ _
    rw [realH1Map_id, Submodule.map_id]
    refine (sup_of_le_left ?_).symm
    refine Submodule.map_le_iff_le_comap.2 fun w _ => ?_
    have : Subsingleton (realH1 Empty) := subsingleton_realH1_empty
    exact Subsingleton.elim (α := realH1 Empty) 0 w ▸ zero_mem _

open scoped Classical in
/-- A union with the empty surface changes nothing: the torus. -/
theorem torus_union_empty :
    IsDisjointUnion torus PLExtendedSurface.emptySurface torus
      (Homeomorph.sumEmpty torus2 Empty) :=
  union_empty torus

open scoped Classical in
/-- The Lagrangian of a union is the sum of the two: the torus with its longitude is not the
torus with its meridian next to the empty surface. -/
theorem torusLong_not_union :
    ¬ IsDisjointUnion torus PLExtendedSurface.emptySurface torusLong
      (Homeomorph.sumEmpty torus2 Empty) := fun h => by
  have hL : torusLine 0 1 = meridianLine :=
    h.2.2.2.2.2.trans torus_union_empty.2.2.2.2.2.symm
  refine longitude_not_mem_meridianLine (hL ▸ ?_)
  exact Submodule.mem_span_singleton.2 ⟨1, by simp⟩

/-- A union does not depend on the order of the summands. -/
theorem isDisjointUnion_comm {Y₁ Y₂ Y : PLExtendedSurface}
    {e : Y₁.carrier ⊕ Y₂.carrier ≃ₜ Y.carrier} (h : IsDisjointUnion Y₁ Y₂ Y e) :
    IsDisjointUnion Y₂ Y₁ Y ((Homeomorph.sumComm Y₂.carrier Y₁.carrier).trans e) := by
  obtain ⟨h₁, h₂, o₁, o₂, ⟨σ, s₁, s₂⟩, hL⟩ := h
  exact ⟨h₂, h₁, o₂, o₁, ⟨(Equiv.sumComm _ _).trans σ, s₂, s₁⟩, hL.trans (sup_comm _ _)⟩

open scoped Classical in
/-- The Lagrangian of the second summand is carried along: the empty surface next to the torus
with its meridian is this torus. -/
theorem empty_union_torus :
    IsDisjointUnion PLExtendedSurface.emptySurface torus torus
      ((Homeomorph.sumComm Empty torus2).trans (Homeomorph.sumEmpty torus2 Empty)) :=
  isDisjointUnion_comm torus_union_empty

open scoped Classical in
/-- The empty surface next to the torus with its meridian is not the torus with its longitude. -/
theorem empty_union_torusLong :
    ¬ IsDisjointUnion PLExtendedSurface.emptySurface torus torusLong
      ((Homeomorph.sumComm Empty torus2).trans (Homeomorph.sumEmpty torus2 Empty)) :=
  fun h => torusLong_not_union (isDisjointUnion_comm h)

/-- The empty surface is a unit: on the left, for every surface. -/
theorem empty_union (Y : PLExtendedSurface) :
    IsDisjointUnion PLExtendedSurface.emptySurface Y Y
      ((Homeomorph.sumComm Empty Y.carrier).trans (Homeomorph.sumEmpty Y.carrier Empty)) :=
  isDisjointUnion_comm (union_empty Y)

/-- The second Lagrangian enters a union: next to the empty surface it can be nonzero. -/
theorem exists_lagrangian_ne_bot_right :
    ∃ (Y₂ Y : PLExtendedSurface) (e : Empty ⊕ Y₂.carrier ≃ₜ Y.carrier),
      IsDisjointUnion PLExtendedSurface.emptySurface Y₂ Y e ∧ Y.lagrangian ≠ ⊥ :=
  ⟨torus, torus, _, empty_union_torus, torus_lagrangian.2.1⟩

/-- The first Lagrangian enters a union by itself: next to the empty surface it stays. -/
theorem exists_lagrangian_ne_bot_left :
    ∃ (Y₁ Y : PLExtendedSurface) (e : Y₁.carrier ⊕ Empty ≃ₜ Y.carrier),
      IsDisjointUnion Y₁ PLExtendedSurface.emptySurface Y e ∧ Y.lagrangian ≠ ⊥ :=
  ⟨torus, torus, _, torus_union_empty, torus_lagrangian.2.1⟩

/-! ### Two discs -/

open scoped Classical in
/-- The identification must respect orientation: the disc is not the union of itself with the
empty surface by a reflection. -/
theorem flip_not_union :
    ¬ IsDisjointUnion disc PLExtendedSurface.emptySurface disc
      ((Homeomorph.sumEmpty disc.carrier Empty).trans (discAuto flipPerm)) :=
  fun h => flip_not_orientationPreserving.2 h.2.2.1

/-- The first copy of the triangle. -/
def k1 : Fin 3 → Fin 6 := Fin.castAdd 3

/-- The second copy of the triangle. -/
def k2 : Fin 3 → Fin 6 := Fin.natAdd 3

theorem hk1 : ∀ t ∈ Cap.TD, (k1 t.1, k1 t.2.1, k1 t.2.2) ∈ TTwo := by decide

theorem hk2 : ∀ t ∈ Cap.TD, (k2 t.1, k2 t.2.1, k2 t.2.2) ∈ TTwo := by decide

set_option maxRecDepth 8000 in
theorem tTwo_cases : ∀ t ∈ TTwo, t = (k1 0, k1 1, k1 2) ∨ t = (k2 0, k2 1, k2 2) := by decide

open scoped Classical in
/-- The map of the first disc. -/
def K1 : C(disc.carrier, twoDiscs.carrier) := Cap.pushC k1 Cap.TD TTwo hk1

open scoped Classical in
/-- The map of the second disc. -/
def K2 : C(disc.carrier, twoDiscs.carrier) := Cap.pushC k2 Cap.TD TTwo hk2

open scoped Classical in
theorem K1_ne_K2 (x y : disc.carrier) : K1 x ≠ K2 y := fun h => by
  have h' : Cap.pushL k1 x.1 = Cap.pushL k2 y.1 := congrArg Subtype.val h
  have key : ∀ k i : Fin 3, k2 k ≠ k1 i := by decide
  obtain ⟨σ, -, hx⟩ := (Cap.mem_canon_space _ _).1 x.2
  have : ∀ i : Fin 3, (x.1 : Cap.E 3) i = 0 := fun i => by
    have e := congrArg (fun v : Cap.E 6 => v (k1 i)) h'
    simp only at e
    rw [← Cap.pullL_apply k1, Cap.pull_push k1 (by decide), Cap.pushL_coord] at e
    rw [e]
    exact Finset.sum_eq_zero fun k _ => if_neg (key k i)
  have h1 := hx.2.1
  simp [this] at h1

open scoped Classical in
/-- The two maps together. -/
def twoDiscsEquiv : disc.carrier ⊕ disc.carrier ≃ₜ twoDiscs.carrier :=
  have : CompactSpace disc.carrier := Cap.canon_compact _
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (Sum.elim K1 K2) ⟨by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subtype.ext
        (Cap.pushL_inj k1 (by decide) (congrArg Subtype.val h)))
    · exact absurd h (K1_ne_K2 x y)
    · exact absurd h.symm (K1_ne_K2 y x)
    · exact congrArg Sum.inr (Subtype.ext
        (Cap.pushL_inj k2 (by decide) (congrArg Subtype.val h))), fun w => by
    obtain ⟨σ, hσ, hw⟩ := (Cap.mem_canon_space _ _).1 w.2
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hσ
    obtain rfl | rfl := tTwo_cases t ht
    · rw [← Cap.tri_image k1 (0, 1, 2)] at hw
      obtain ⟨h1, h2⟩ := Cap.push_pull k1 (by decide) _ _ hw
      exact ⟨Sum.inl ⟨Cap.pullL k1 w.1, (Cap.mem_canon_space _ _).2
        ⟨_, List.mem_map_of_mem (by simp [Cap.TD]), h1⟩⟩, Subtype.ext h2⟩
    · rw [← Cap.tri_image k2 (0, 1, 2)] at hw
      obtain ⟨h1, h2⟩ := Cap.push_pull k2 (by decide) _ _ hw
      exact ⟨Sum.inr ⟨Cap.pullL k2 w.1, (Cap.mem_canon_space _ _).2
        ⟨_, List.mem_map_of_mem (by simp [Cap.TD]), h1⟩⟩, Subtype.ext h2⟩⟩)
    (K1.continuous.sumElim K2.continuous)

theorem sgk1 : ∀ i j k, Cap.sgnB Cap.TD Cap.posD i j k = 1 →
    Cap.sgnB TTwo posTwo (k1 i) (k1 j) (k1 k) = 1 := by decide +kernel

theorem sgk2 : ∀ i j k, Cap.sgnB Cap.TD Cap.posD i j k = 1 →
    Cap.sgnB TTwo posTwo (k2 i) (k2 j) (k2 k) = 1 := by decide +kernel

/-- The two circles of two discs. -/
def sigTwo : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv

theorem circ_k1 : ∀ i : Fin 1, k1 ∘ Cap.circD i = circTwo (sigTwo (Sum.inl i)) := by decide

theorem circ_k2 : ∀ i : Fin 1, k2 ∘ Cap.circD i = circTwo (sigTwo (Sum.inr i)) := by decide

open scoped Classical in
/-- Two discs are the disjoint union of a disc with a disc. -/
theorem twoDiscs_isDisjointUnion : IsDisjointUnion disc disc twoDiscs twoDiscsEquiv := by
  have e₁ : (⟨twoDiscsEquiv ∘ Sum.inl, twoDiscsEquiv.continuous.comp continuous_inl⟩ :
      C(disc.carrier, twoDiscs.carrier)) = K1 := ContinuousMap.ext fun _ => rfl
  have e₂ : (⟨twoDiscsEquiv ∘ Sum.inr, twoDiscsEquiv.continuous.comp continuous_inr⟩ :
      C(disc.carrier, twoDiscs.carrier)) = K2 := ContinuousMap.ext fun _ => rfl
  have hp₁ : IsPL disc twoDiscs K1 := isPL_push _ _ k1 hk1
  have hp₂ : IsPL disc twoDiscs K2 := isPL_push _ _ k2 hk2
  have ho₁ : IsOrientationPreserving disc twoDiscs K1 :=
    isOrientationPreserving_push _ _ k1 hk1 sgk1
  have ho₂ : IsOrientationPreserving disc twoDiscs K2 :=
    isOrientationPreserving_push _ _ k2 hk2 sgk2
  have hL := top_eq_sup twoDiscsEquiv (Cap.seamD 0) (Cap.seamD 0)
  refine ⟨?_, ?_, ?_, ?_, ⟨sigTwo, fun (i : Fin 1) s => ?_, fun (i : Fin 1) s => ?_⟩, ?_⟩
  · rw [e₁]; exact hp₁
  · rw [e₂]; exact hp₂
  · rw [e₁]; exact ho₁
  · rw [e₂]; exact ho₂
  · rw [e₁]
    refine Subtype.ext ?_
    show Cap.Pm (circTwo (sigTwo (Sum.inl i))) s.1 =
      Cap.pushL k1 (Cap.Pm (Cap.circD i) s.1)
    rw [Cap.pushL_Pm, circ_k1]
  · rw [e₂]
    refine Subtype.ext ?_
    show Cap.Pm (circTwo (sigTwo (Sum.inr i))) s.1 =
      Cap.pushL k2 (Cap.Pm (Cap.circD i) s.1)
    rw [Cap.pushL_Pm, circ_k2]
  · exact hL

/-! ### The homology of a union is the direct sum -/

/-- The homology of a space without points vanishes. -/
theorem subsingleton_realH1_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] :
    Subsingleton (realH1 X) :=
  ModuleCat.subsingleton_of_isZero
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℝ) 1 (ModuleCat.of ℝ ℝ) (TopCat.of X) one_ne_zero)

/-- A constant map is zero on first homology. -/
theorem realH1Map_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y : Y) :
    realH1Map (ContinuousMap.const X y) = 0 := by
  have : Subsingleton (realH1 Unit) := ModuleCat.subsingleton_of_isZero
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℝ) 1 (ModuleCat.of ℝ ℝ) (TopCat.of Unit) one_ne_zero)
  rw [show ContinuousMap.const X y =
      (ContinuousMap.const Unit y).comp (ContinuousMap.const X ()) from rfl, realH1Map_comp,
    Subsingleton.elim (realH1Map (ContinuousMap.const X ())) 0, LinearMap.comp_zero]

/-- The left summand splits off in homology: its map is injective, and its image meets the image of
the right summand only in zero. -/
theorem left_splits {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : X ⊕ Y ≃ₜ Z) :
    Function.Injective (realH1Map ⟨e ∘ Sum.inl, e.continuous.comp continuous_inl⟩) ∧
      Disjoint (LinearMap.range (realH1Map ⟨e ∘ Sum.inl, e.continuous.comp continuous_inl⟩))
        (LinearMap.range (realH1Map ⟨e ∘ Sum.inr, e.continuous.comp continuous_inr⟩)) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have := subsingleton_realH1_of_isEmpty X
    refine ⟨fun a b _ => Subsingleton.elim a b, ?_⟩
    rw [Subsingleton.elim (realH1Map ⟨e ∘ Sum.inl, e.continuous.comp continuous_inl⟩) 0,
      LinearMap.range_zero]
    exact disjoint_bot_left
  let r : C(Z, X) := ⟨Sum.elim id (fun _ => x₀) ∘ e.symm,
    (continuous_id.sumElim continuous_const).comp e.symm.continuous⟩
  have h₁ : (realH1Map r).comp
      (realH1Map ⟨e ∘ Sum.inl, e.continuous.comp continuous_inl⟩) = LinearMap.id := by
    rw [← realH1Map_comp, ← realH1Map_id]
    exact congrArg realH1Map (ContinuousMap.ext fun x => by simp [r])
  have h₂ : (realH1Map r).comp
      (realH1Map ⟨e ∘ Sum.inr, e.continuous.comp continuous_inr⟩) = 0 := by
    rw [← realH1Map_comp, ← realH1Map_const (X := Y) x₀]
    exact congrArg realH1Map (ContinuousMap.ext fun y => by simp [r])
  refine ⟨Function.LeftInverse.injective (g := realH1Map r) fun a => LinearMap.congr_fun h₁ a,
    Submodule.disjoint_def.2 ?_⟩
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  have ha := congrArg (realH1Map r) hb
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, h₁, h₂] at ha
  rw [← show (0 : realH1 X) = a from ha, map_zero]

/-- The inclusions identify the homology of a union with the direct sum of the homologies of the
two summands. -/
theorem isCompl_summands {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : X ⊕ Y ≃ₜ Z) (x₀ : X) (y₀ : Y) :
    IsCompl (LinearMap.range (realH1Map ⟨e ∘ Sum.inl, e.continuous.comp continuous_inl⟩))
      (LinearMap.range (realH1Map ⟨e ∘ Sum.inr, e.continuous.comp continuous_inr⟩)) := by
  refine ⟨(left_splits e).2, codisjoint_iff.2 ?_⟩
  rw [← Submodule.map_top, ← Submodule.map_top]
  exact (top_eq_sup e x₀ y₀).symm

/-- The Lagrangian of a union is `L₁ ⊕ L₂`: the two maps are injective and each of its classes
is in exactly one way a class of `L₁` plus a class of `L₂`. -/
theorem existsUnique_of_mem_lagrangian {Y₁ Y₂ Y : PLExtendedSurface}
    {e : Y₁.carrier ⊕ Y₂.carrier ≃ₜ Y.carrier} (h : IsDisjointUnion Y₁ Y₂ Y e)
    {w : realH1 Y.carrier} (hw : w ∈ Y.lagrangian) :
    ∃! ab : Y₁.lagrangian × Y₂.lagrangian,
      realH1Map ⟨e ∘ Sum.inl, e.continuous.comp continuous_inl⟩ (ab.1 : realH1 Y₁.carrier) +
        realH1Map ⟨e ∘ Sum.inr, e.continuous.comp continuous_inr⟩ (ab.2 : realH1 Y₂.carrier) =
          w := by
  have hinr : Function.Injective
      (realH1Map ⟨e ∘ Sum.inr, e.continuous.comp continuous_inr⟩) :=
    (left_splits ((Homeomorph.sumComm Y₂.carrier Y₁.carrier).trans e)).1
  rw [h.2.2.2.2.2] at hw
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl, fun ⟨a', b'⟩ hab => ?_⟩
  have key : realH1Map ⟨e ∘ Sum.inl, e.continuous.comp continuous_inl⟩ ((a' : realH1 _) - a) =
      realH1Map ⟨e ∘ Sum.inr, e.continuous.comp continuous_inr⟩ (b - (b' : realH1 _)) := by
    rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, hab, add_comm]
  have h0 := Submodule.disjoint_def.1 (left_splits e).2 _ ⟨_, rfl⟩ ⟨_, key.symm⟩
  refine Prod.ext (Subtype.ext (sub_eq_zero.1 ((left_splits e).1 (h0.trans (map_zero _).symm))))
    (Subtype.ext (sub_eq_zero.1 (hinr ?_)).symm)
  exact (key.symm.trans h0).trans (map_zero _).symm

/-- Both summands carry their classes into the Lagrangian of a union. -/
theorem mem_lagrangian_of_mem {Y₁ Y₂ Y : PLExtendedSurface}
    {e : Y₁.carrier ⊕ Y₂.carrier ≃ₜ Y.carrier} (h : IsDisjointUnion Y₁ Y₂ Y e) :
    (∀ a ∈ Y₁.lagrangian,
      realH1Map ⟨e ∘ Sum.inl, e.continuous.comp continuous_inl⟩ a ∈ Y.lagrangian) ∧
    ∀ b ∈ Y₂.lagrangian,
      realH1Map ⟨e ∘ Sum.inr, e.continuous.comp continuous_inr⟩ b ∈ Y.lagrangian := by
  rw [h.2.2.2.2.2]
  exact ⟨fun a ha => Submodule.mem_sup_left ⟨a, ha, rfl⟩,
    fun b hb => Submodule.mem_sup_right ⟨b, hb, rfl⟩⟩

end PLExtendedSurfaceUnionSanity

end
