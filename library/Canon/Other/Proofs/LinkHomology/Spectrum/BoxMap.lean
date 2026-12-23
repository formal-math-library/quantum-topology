import Canon.Other.Proofs.LinkHomology.Spectrum.Box
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.ProjIcc

/-!
# Wedges of spheres and box maps

A family of disjoint sub-boxes labelled by a span from `X` to `Y` gives a based map from the
wedge of one `k`-sphere for each point of `X` to the same wedge for `Y`.
-/

namespace Canon

namespace LinkHomology

open scoped unitInterval
open Set

namespace SphereWedge

/-- Identifies the boundaries of the cubes with the base point. -/
def Rel (k : ℕ) (X : Type) (a b : (Σ _ : X, Fin k → I) ⊕ PUnit.{1}) : Prop :=
  ∃ z : Σ _ : X, Fin k → I, a = .inl z ∧ b = .inr PUnit.unit ∧ ∃ i, z.2 i = 0 ∨ z.2 i = 1

end SphereWedge

/-- The wedge of one `k`-sphere for each point of `X`, as the union of unit `k`-cubes indexed
by `X` and a base point, with all boundary points identified with the base point. It is a
single point if `X` is empty, and `X` with a disjoint base point if `k = 0`.

-/
def sphereWedge (k : ℕ) (X : Type) : TopCat.{0} := TopCat.of (Quot (SphereWedge.Rel k X))

/-- The points of `sphereWedge k X`. -/
abbrev SphereWedge (k : ℕ) (X : Type) : Type := sphereWedge k X

namespace SphereWedge

variable {k : ℕ} {X Y A : Type}

/-- The base point of a wedge of spheres. -/
def base : SphereWedge k X := Quot.mk _ (.inr PUnit.unit)

/-- A point of the cube of `x`, read in the wedge. -/
def mk (x : X) (p : Fin k → I) : SphereWedge k X := Quot.mk _ (.inl ⟨x, p⟩)

theorem continuous_mk (x : X) : Continuous (mk x : (Fin k → I) → SphereWedge k X) :=
  continuous_quot_mk.comp (continuous_inl.comp (continuous_sigmaMk (i := x)))

theorem mk_eq_base {x : X} {p : Fin k → I} (h : ∃ i, p i = 0 ∨ p i = 1) :
    mk x p = base :=
  Quot.sound ⟨⟨x, p⟩, rfl, rfl, h⟩

variable {s : A → X}

open Classical in
/-- The value of a box map on the point `p` of the cube of `x`: the standard coordinates of
`p` in the unique box of that cube whose interior contains it, in the cube of the target of
its label, or the base point if there is no such box. -/
noncomputable def boxMapAux (t : A → Y) (e : BoxSpace k s) (x : X) (p : Fin k → I) :
    SphereWedge k Y :=
  if h : ∃ a, s a = x ∧ (fun i => (p i : ℝ)) ∈ (e.box a).openSet then
    mk (t h.choose) fun i => projIcc 0 1 zero_le_one ((e.box h.choose).normalize (fun i => p i) i)
  else base

theorem openSet_subset_toSet (B : Box k) : B.openSet ⊆ B.toSet :=
  fun _ h i => ⟨(h i).1.le, (h i).2.le⟩

theorem boxMapAux_of_mem (t : A → Y) (e : BoxSpace k s) {x : X} {p : Fin k → I} {a : A}
    (ha : s a = x) (hp : (fun i => (p i : ℝ)) ∈ (e.box a).toSet) :
    boxMapAux t e x p =
      mk (t a) fun i => projIcc 0 1 zero_le_one ((e.box a).normalize (fun i => p i) i) := by
  have uniq : ∀ b, s b = x → (fun i => (p i : ℝ)) ∈ (e.box b).openSet → b = a := by
    intro b hb hpb
    by_contra hne
    exact disjoint_left.1 (e.disjoint b a hne (hb.trans ha.symm)) (openSet_subset_toSet _ hpb) hp
  unfold boxMapAux
  split_ifs with h
  · rw [uniq _ h.choose_spec.1 h.choose_spec.2]
  · obtain ⟨i, hi⟩ : ∃ i, (p i : ℝ) = (e.box a).lower i ∨ (p i : ℝ) = (e.box a).upper i := by
      by_contra hn
      push Not at hn
      exact h ⟨a, ha, fun i =>
        ⟨lt_of_le_of_ne (hp i).1 (Ne.symm (hn i).1), lt_of_le_of_ne (hp i).2 (hn i).2⟩⟩
    symm
    refine mk_eq_base ⟨i, ?_⟩
    rcases hi with hi | hi
    · exact .inl <| projIcc_of_le_left _ (by simp [Box.normalize, hi])
    · refine .inr <| projIcc_of_right_le _ ?_
      simp only [Box.normalize, hi]
      rw [div_self (sub_ne_zero.2 ((e.box a).lower_lt_upper i).ne')]

theorem boxMapAux_boundary (t : A → Y) (e : BoxSpace k s) {x : X} {p : Fin k → I}
    (hp : ∃ i, p i = 0 ∨ p i = 1) : boxMapAux t e x p = base := by
  refine dif_neg ?_
  rintro ⟨a, -, ha⟩
  obtain ⟨i, hi⟩ := hp
  have hsub := e.subset_unit a
  have hlo := (hsub (show (e.box a).lower ∈ _ from fun j =>
    ⟨le_rfl, ((e.box a).lower_lt_upper j).le⟩) i).1
  have hhi := (hsub (show (e.box a).upper ∈ _ from fun j =>
    ⟨((e.box a).lower_lt_upper j).le, le_rfl⟩) i).2
  have h1 := (ha i).1
  have h2 := (ha i).2
  simp only [Box.unit, Pi.zero_apply, Pi.one_apply] at hlo hhi
  rcases hi with hi | hi <;> simp [hi] at h1 h2 <;> linarith

/-- The based map induced by labelled disjoint boxes: on the sphere of `x`, collapse the
complement of the open boxes with source `x`, then send the box of `a` by its standard
coordinates onto the sphere of `t a`.

-/
noncomputable def boxMap (t : A → Y) (e : BoxSpace k s) :
    SphereWedge k X → SphereWedge k Y :=
  Quot.lift (Sum.elim (fun z => boxMapAux t e z.1 z.2) fun _ => base) (by
    rintro _ _ ⟨z, rfl, rfl, hz⟩
    exact boxMapAux_boundary t e hz)

@[simp]
theorem boxMap_base (t : A → Y) (e : BoxSpace k s) : boxMap t e base = base := rfl

@[simp]
theorem boxMap_mk (t : A → Y) (e : BoxSpace k s) (x : X) (p : Fin k → I) :
    boxMap t e (mk x p) = boxMapAux t e x p := rfl

theorem isClosed_setOf_mem_toSet (a : A) :
    IsClosed {q : BoxSpace k s × (Fin k → I) | (fun i => (q.2 i : ℝ)) ∈ (q.1.box a).toSet} := by
  rw [show {q : BoxSpace k s × (Fin k → I) | (fun i => (q.2 i : ℝ)) ∈ (q.1.box a).toSet} =
    ⋂ i, {q | (q.1.box a).lower i ≤ q.2 i} ∩ {q | (q.2 i : ℝ) ≤ (q.1.box a).upper i} from
    Set.ext fun q => by simp [Box.toSet]]
  refine isClosed_iInter fun i => ?_
  have hp : Continuous fun q : BoxSpace k s × (Fin k → I) => (q.2 i : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have hb := (BoxSpace.continuous_box (k := k) (s := s) a).comp
    (continuous_fst : Continuous (Prod.fst : BoxSpace k s × (Fin k → I) → _))
  exact (isClosed_le ((continuous_apply i).comp (Box.continuous_lower.comp hb)) hp).inter
    (isClosed_le hp ((continuous_apply i).comp (Box.continuous_upper.comp hb)))

theorem isClosed_setOf_notMem_openSet (a : A) :
    IsClosed {q : BoxSpace k s × (Fin k → I) | (fun i => (q.2 i : ℝ)) ∉ (q.1.box a).openSet} := by
  have hb := (BoxSpace.continuous_box (k := k) (s := s) a).comp
    (continuous_fst : Continuous (Prod.fst : BoxSpace k s × (Fin k → I) → _))
  suffices IsOpen {q : BoxSpace k s × (Fin k → I) | (fun i => (q.2 i : ℝ)) ∈
      (q.1.box a).openSet} from this.isClosed_compl
  rw [show {q : BoxSpace k s × (Fin k → I) | (fun i => (q.2 i : ℝ)) ∈ (q.1.box a).openSet} =
    ⋂ i, {q | (q.1.box a).lower i < q.2 i} ∩ {q | (q.2 i : ℝ) < (q.1.box a).upper i} from
    Set.ext fun q => by simp [Box.openSet]]
  refine isOpen_iInter_of_finite fun i => ?_
  have hp : Continuous fun q : BoxSpace k s × (Fin k → I) => (q.2 i : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  exact (isOpen_lt ((continuous_apply i).comp (Box.continuous_lower.comp hb)) hp).inter
    (isOpen_lt hp ((continuous_apply i).comp (Box.continuous_upper.comp hb)))

theorem continuous_boxMapAux [Finite A] (t : A → Y) (x : X) :
    Continuous fun q : BoxSpace k s × (Fin k → I) => boxMapAux t q.1 x q.2 := by
  classical
  let S : Option {a // s a = x} → Set (BoxSpace k s × (Fin k → I)) := fun o =>
    o.elim {q | ∀ a : {a // s a = x}, (fun i => (q.2 i : ℝ)) ∉ (q.1.box a.1).openSet}
      fun a => {q | (fun i => (q.2 i : ℝ)) ∈ (q.1.box a.1).toSet}
  refine (locallyFinite_of_finite S).continuous (eq_univ_of_forall fun q => ?_) ?_ ?_
  · by_cases h : ∃ a : {a // s a = x}, (fun i => (q.2 i : ℝ)) ∈ (q.1.box a.1).openSet
    · obtain ⟨a, ha⟩ := h
      exact mem_iUnion.2 ⟨some a, openSet_subset_toSet _ ha⟩
    · exact mem_iUnion.2 ⟨none, fun a ha => h ⟨a, ha⟩⟩
  · rintro (_ | a)
    · simpa only [S, Option.elim, ofPred_forall] using
        isClosed_iInter fun a : {a // s a = x} => isClosed_setOf_notMem_openSet a.1
    · exact isClosed_setOf_mem_toSet a.1
  · rintro (_ | a)
    · exact continuousOn_const.congr fun q hq => dif_neg fun ⟨a, ha, h⟩ => hq ⟨a, ha⟩ h
    · refine Continuous.continuousOn ?_ |>.congr fun q hq => boxMapAux_of_mem t q.1 a.2 hq
      refine (continuous_mk (t a.1)).comp
        (continuous_pi fun i => (continuous_projIcc (h := zero_le_one)).comp ?_)
      have hb := (BoxSpace.continuous_box (k := k) (s := s) a.1).comp
        (continuous_fst : Continuous (Prod.fst : BoxSpace k s × (Fin k → I) → _))
      have hl := (continuous_apply i).comp (Box.continuous_lower.comp hb)
      have hu := (continuous_apply i).comp (Box.continuous_upper.comp hb)
      exact ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub
        hl).div (hu.sub hl) fun q => sub_ne_zero.2 ((q.1.box a.1).lower_lt_upper i).ne'

theorem continuous_boxMap_family {T : Type} [TopologicalSpace T] [LocallyCompactSpace T]
    [Finite A] (t : A → Y) {e : T → BoxSpace k s} (he : Continuous e) :
    Continuous fun q : T × SphereWedge k X => boxMap t (e q.1) q.2 := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have hcomp : (fun q : T × ((Σ _ : X, Fin k → I) ⊕ PUnit.{1}) =>
      boxMap t (e q.1) (Quot.mk _ q.2)) =
      Sum.elim
        ((fun w : Σ _ : X, (Fin k → I) × T => boxMapAux t (e w.2.2) w.1 w.2.1) ∘
          Homeomorph.sigmaProdDistrib ∘ Homeomorph.prodComm T _)
        (fun _ : T × PUnit.{1} => base) ∘ Homeomorph.prodSumDistrib := by
    funext ⟨τ, z⟩
    rcases z with z | z <;> rfl
  rw [hcomp]
  refine Continuous.comp ?_ (Homeomorph.continuous _)
  refine continuous_sumElim.2 ⟨?_, continuous_const⟩
  refine Continuous.comp ?_ ((Homeomorph.continuous _).comp (Homeomorph.continuous _))
  exact continuous_sigma fun x => (continuous_boxMapAux t x).comp
    ((he.comp continuous_snd).prodMk continuous_fst)

theorem comp_openSet_iff {B C : Box k} {p : Fin k → ℝ} :
    p ∈ (B.comp C).openSet ↔ B.normalize p ∈ C.openSet := by
  refine forall_congr' fun i => ?_
  have hB := sub_pos.2 (B.lower_lt_upper i)
  simp only [Box.comp, Box.normalize, lt_div_iff₀ hB, div_lt_iff₀ hB]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

theorem normalize_comp (B C : Box k) (p : Fin k → ℝ) :
    (B.comp C).normalize p = C.normalize (B.normalize p) := by
  funext i
  have hB := (sub_pos.2 (B.lower_lt_upper i)).ne'
  have hC := (sub_pos.2 (C.lower_lt_upper i)).ne'
  simp only [Box.comp, Box.normalize]
  rw [show B.lower i + (B.upper i - B.lower i) * C.upper i -
      (B.lower i + (B.upper i - B.lower i) * C.lower i) =
      (B.upper i - B.lower i) * (C.upper i - C.lower i) by ring, div_sub' hB, div_div]
  ring

theorem comp_openSet_subset {B C : Box k} (hC : C.toSet ⊆ (Box.unit k).toSet) :
    (B.comp C).openSet ⊆ B.openSet := by
  intro p hp i
  have hq := (comp_openSet_iff.1 hp) i
  have hB := sub_pos.2 (B.lower_lt_upper i)
  have hlo := (hC (show C.lower ∈ _ from fun j => ⟨le_rfl, (C.lower_lt_upper j).le⟩) i).1
  have hhi := (hC (show C.upper ∈ _ from fun j => ⟨(C.lower_lt_upper j).le, le_rfl⟩) i).2
  simp only [Box.normalize, lt_div_iff₀ hB, div_lt_iff₀ hB] at hq
  simp only [Box.unit, Pi.zero_apply, Pi.one_apply] at hlo hhi
  constructor <;> nlinarith [hq.1, hq.2]

theorem eq_of_mem_openSet (e : BoxSpace k s) {a a' : A} {p : Fin k → ℝ} (h : s a = s a')
    (hp : p ∈ (e.box a).openSet) (hp' : p ∈ (e.box a').openSet) : a = a' := by
  by_contra hne
  exact disjoint_left.1 (e.disjoint a a' hne h) (openSet_subset_toSet _ hp)
    (openSet_subset_toSet _ hp')

/-- Composing box maps composes the boxes: the boxes of the composite are those of the second
family read inside those of the first, labelled by composable pairs. -/
theorem boxMap_comp {Z B C : Type} {s' : B → Y} {sC : C → X} {tC : C → Z} (t : A → Y)
    (t' : B → Z) (e : BoxSpace k s) (e' : BoxSpace k s') (eC : BoxSpace k sC)
    (φ : {q : B × A // s' q.1 = t q.2} ≃ C) (hs : ∀ q, sC (φ q) = s q.1.2)
    (ht : ∀ q, tC (φ q) = t' q.1.1)
    (hbox : ∀ q, eC.box (φ q) = (e.box q.1.2).comp (e'.box q.1.1)) (z : SphereWedge k X) :
    boxMap tC eC z = boxMap t' e' (boxMap t e z) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | u
    swap
    · rfl
    show boxMapAux tC eC x p = boxMap t' e' (boxMapAux t e x p)
    let P : Fin k → ℝ := fun i => p i
    by_cases h : ∃ a, s a = x ∧ P ∈ (e.box a).openSet
    · obtain ⟨a, hax, hap⟩ := h
      rw [boxMapAux_of_mem t e hax (openSet_subset_toSet _ hap), boxMap_mk]
      set q : Fin k → I := fun i => projIcc 0 1 zero_le_one ((e.box a).normalize P i) with hq
      have hqv : (fun i => (q i : ℝ)) = (e.box a).normalize P := by
        funext i
        have hB := sub_pos.2 ((e.box a).lower_lt_upper i)
        simp only [hq]
        rw [projIcc_of_mem _ ⟨?_, ?_⟩]
        · exact div_nonneg (by linarith [(hap i).1]) hB.le
        · exact (div_le_one hB).2 (by linarith [(hap i).2])
      by_cases h' : ∃ b, s' b = t a ∧ (fun i => (q i : ℝ)) ∈ (e'.box b).openSet
      · obtain ⟨b, hba, hbq⟩ := h'
        have hc : P ∈ (eC.box (φ ⟨(b, a), hba⟩)).openSet := by
          rw [hbox]; exact comp_openSet_iff.2 (hqv ▸ hbq)
        rw [boxMapAux_of_mem tC eC ((hs _).trans hax) (openSet_subset_toSet _ hc),
          boxMapAux_of_mem t' e' hba (openSet_subset_toSet _ hbq), ht, hbox, normalize_comp, hqv]
      · rw [boxMapAux, boxMapAux, dif_neg h', dif_neg]
        rintro ⟨c, hcx, hcp⟩
        obtain ⟨⟨⟨b, a'⟩, hba⟩, rfl⟩ := φ.surjective c
        rw [hbox] at hcp
        obtain rfl : a' = a := eq_of_mem_openSet e (((hs _).symm.trans hcx).trans hax.symm)
          (comp_openSet_subset (e'.subset_unit b) hcp) hap
        exact h' ⟨b, hba, hqv ▸ comp_openSet_iff.1 hcp⟩
    · rw [boxMapAux, boxMapAux, dif_neg h, boxMap_base, dif_neg]
      rintro ⟨c, hcx, hcp⟩
      obtain ⟨⟨⟨b, a'⟩, hba⟩, rfl⟩ := φ.surjective c
      rw [hbox] at hcp
      exact h ⟨a', (hs _).symm.trans hcx, comp_openSet_subset (e'.subset_unit b) hcp⟩

end SphereWedge

end LinkHomology

end Canon
