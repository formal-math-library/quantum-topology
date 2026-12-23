import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSweep
import Canon.Other.Proofs.LinkHomology.BarNatan.Undotted
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The Khovanov bracket of a tangle diagram

Bar-Natan's complex of a tangle diagram: the cube of resolutions read as a complex of formal
direct sums of smoothings, with signed saddles as its differential.
-/

namespace Canon

open BarNatan CategoryTheory

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {B B' : Finset (Fin D.numCrossings)}

/-- The edge of the cube of a planar code between two states that differ at one crossing: a
saddle there beside cylinders and curtains.



-/
noncomputable def stateSaddle (hD : D.IsPlanar) (h : B ⋖ B') :
    Cobordism (stateSmoothing hD B) (stateSmoothing hD B') where
  components := sweepComponents hD B B'
  countP_eq_one := countP_sweepComponents hD B B'
  isSurface _ := hD.isSurface_sweepComponents h

theorem isUndotted_stateSaddle (hD : D.IsPlanar) (h : B ⋖ B') :
    (stateSaddle hD h).IsUndotted := by
  intro p hp
  obtain ⟨a, rfl⟩ := (mem_sweepComponents hD).1 hp
  rfl

variable (k : Type*) [CommRing k]

open scoped Classical in
/-- The entry from one state to another of the differential: the signed edge of the cube, and
zero if there is no edge.



-/
noncomputable def edgeEntry (hD : D.IsPlanar) (B B' : Finset (Fin D.numCrossings)) :
    (⟨stateSmoothing hD B⟩ : UndottedCob k b) ⟶ ⟨stateSmoothing hD B'⟩ :=
  if h : B ⋖ B' then
    ((-1) ^ (∑ a ∈ B' \ B, (B.filter fun c => c < a).card) : k) •
      UndottedCob.ofCobordism (stateSaddle hD h) (isUndotted_stateSaddle hD h)
  else 0

variable {k}

theorem edgeEntry_of_not_covBy {hD : D.IsPlanar} (h : ¬B ⋖ B') : edgeEntry k hD B B' = 0 :=
  dif_neg h

theorem edgeEntry_eq (hD : D.IsPlanar) {a : Fin D.numCrossings} (h : B ⋖ B')
    (hd : B' \ B = {a}) :
    edgeEntry k hD B B' = ((-1) ^ (B.filter fun c => c < a).card : k) •
      UndottedCob.ofCobordism (stateSaddle hD h) (isUndotted_stateSaddle hD h) := by
  rw [edgeEntry, dif_pos h, hd, Finset.sum_singleton]

/-- The two ways round a square of the cube give opposite composites. -/
theorem edgeEntry_square (hD : D.IsPlanar) {a c : Fin D.numCrossings} (ha : a ∉ B) (hc : c ∉ B)
    (hac : a < c) :
    edgeEntry k hD B (insert a B) ≫ edgeEntry k hD (insert a B) (insert c (insert a B)) +
      edgeEntry k hD B (insert c B) ≫ edgeEntry k hD (insert c B) (insert c (insert a B)) = 0 := by
  have hc' : c ∉ insert a B := by simp [hac.ne', hc]
  have hcov : insert c B ⋖ insert c (insert a B) :=
    Finset.covBy_iff_exists_insert.2
      ⟨a, by simp [hac.ne, ha], Finset.insert_comm a c B⟩
  rw [edgeEntry_eq hD (Finset.covBy_insert ha) (Finset.insert_sdiff_cancel ha),
    edgeEntry_eq hD (Finset.covBy_insert hc) (Finset.insert_sdiff_cancel hc),
    edgeEntry_eq hD (Finset.covBy_insert hc') (Finset.insert_sdiff_cancel hc'),
    edgeEntry_eq hD hcov (a := a) (by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro rfl
        exact ⟨.inr (.inl rfl), fun h => h.elim hac.ne ha⟩)]
  have hlast : ((insert a B).filter fun x => x < c).card = (B.filter fun x => x < c).card + 1 := by
    rw [Finset.filter_insert, if_pos hac, Finset.card_insert_of_notMem (by simp [ha])]
  have hfirst : ((insert c B).filter fun x => x < a) = B.filter fun x => x < a := by
    rw [Finset.filter_insert, if_neg hac.asymm]
  have hsame : (stateSaddle hD (Finset.covBy_insert ha)).comp
        (stateSaddle hD (Finset.covBy_insert hc')) =
      (stateSaddle hD (Finset.covBy_insert hc)).comp (stateSaddle hD hcov) := Cobordism.ext <| by
    show Cobordism.compComponents _ _ = Cobordism.compComponents _ _
    simp only [stateSaddle]
    rw [hD.compComponents_sweepComponents (Finset.subset_insert _ _) (Finset.subset_insert _ _),
      hD.compComponents_sweepComponents (Finset.subset_insert _ _) hcov.le]
  have hcomp : ∀ {X Y Z : UndottedCob k b} (x y : k) (f : Cobordism X.smoothing Y.smoothing)
      (g : Cobordism Y.smoothing Z.smoothing) (hf : f.IsUndotted) (hg : g.IsUndotted),
      (x • UndottedCob.ofCobordism f hf) ≫ (y • UndottedCob.ofCobordism g hg) =
        ((x * y) • UndottedCob.ofCobordism (f.comp g) (hf.comp hg) : X ⟶ Z) :=
    fun x y f g hf hg => by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, UndottedCob.ofCobordism_comp]
  refine (congrArg₂ (· + ·) (hcomp _ _ _ _ _ _) (hcomp _ _ _ _ _ _)).trans ?_
  simp only [hsame, hlast, hfirst]
  rw [← add_smul, pow_succ]
  ring_nf
  simp

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

open UnorientedVirtualTangleDiagram

variable {b : ℕ} (D : VirtualTangleDiagram b) (k : Type*) [CommRing k]

/-- The vertices of the cube of resolutions at shifted height `r`: the states with `r + n₋`
crossings smoothed to `1`.



-/
abbrev Layer (r : ℤ) : Type :=
  {B : Finset (Fin D.numCrossings) // (B.card : ℤ) - D.numNegative = r}

variable {D k} {ι : ℤ → Type} [∀ r, Fintype (ι r)]

/-- The differential squares to zero. -/
theorem sum_edgeEntry_comp (hD : D.IsPlanar) (e : ∀ r, ι r ≃ D.Layer r) {r : ℤ}
    (B : D.Layer r) (B'' : D.Layer (r + 1 + 1)) :
    ∑ j, edgeEntry k hD B.1 (e (r + 1) j).1 ≫ edgeEntry k hD (e (r + 1) j).1 B''.1 = 0 := by
  classical
  rw [(e (r + 1)).sum_comp fun C : D.Layer (r + 1) =>
    edgeEntry k hD B.1 C.1 ≫ edgeEntry k hD C.1 B''.1]
  have hB := B.2
  have hB'' := B''.2
  by_cases hsub : B.1 ⊆ B''.1
  swap
  · refine Finset.sum_eq_zero fun C _ => ?_
    by_cases h₁ : B.1 ⋖ C.1
    · rw [edgeEntry_of_not_covBy (B := C.1) (fun h₂ => hsub (h₁.le.trans h₂.le)),
        Limits.comp_zero]
    · rw [edgeEntry_of_not_covBy h₁, Limits.zero_comp]
  obtain ⟨a, c, hac, hd⟩ : ∃ a c, a < c ∧ B''.1 \ B.1 = {a, c} := by
    have h2 : (B''.1 \ B.1).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    obtain ⟨a, c, hne, hd⟩ := Finset.card_eq_two.1 h2
    rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨a, c, h, hd⟩, ⟨c, a, h, hd.trans (Finset.pair_comm a c)⟩]
  have ha : a ∈ B''.1 \ B.1 := hd ▸ Finset.mem_insert_self _ _
  have hc : c ∈ B''.1 \ B.1 := hd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [Finset.mem_sdiff] at ha hc
  have he : B''.1 = insert c (insert a B.1) := by
    rw [← Finset.union_sdiff_of_subset hsub, hd]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  let A : D.Layer (r + 1) := ⟨insert a B.1, by rw [Finset.card_insert_of_notMem ha.2]; omega⟩
  let C : D.Layer (r + 1) := ⟨insert c B.1, by rw [Finset.card_insert_of_notMem hc.2]; omega⟩
  have hne : A ≠ C := fun h => by
    have : a ∈ (C : D.Layer (r + 1)).1 := h ▸ (Finset.mem_insert_self a B.1 : a ∈ A.1)
    replace this : a ∈ insert c B.1 := this
    simp [hac.ne, ha.2] at this
  rw [Finset.sum_eq_add A C hne]
  · rw [he]
    exact edgeEntry_square hD ha.2 hc.2 hac
  · intro E _ hE
    by_cases h₁ : B.1 ⋖ E.1
    swap
    · rw [edgeEntry_of_not_covBy h₁, Limits.zero_comp]
    by_cases h₂ : E.1 ⋖ B''.1
    swap
    · rw [edgeEntry_of_not_covBy h₂, Limits.comp_zero]
    obtain ⟨x, hx, hxE⟩ := Finset.covBy_iff_exists_insert.1 h₁
    have hxd : x ∈ B''.1 \ B.1 :=
      Finset.mem_sdiff.2 ⟨h₂.le (hxE ▸ Finset.mem_insert_self x _), hx⟩
    rw [hd, Finset.mem_insert, Finset.mem_singleton] at hxd
    rcases hxd with rfl | rfl
    exacts [absurd (Subtype.ext hxE.symm) hE.1, absurd (Subtype.ext hxE.symm) hE.2]
  all_goals exact fun h => absurd (Finset.mem_univ _) h

variable (D k)

/-- The formal Khovanov bracket of a planar tangle diagram with the states of each degree listed
by `e`, regarded in `Kob`, the complexes over formal sums in `Cob³/l`: degree `r` is the column
of the smoothings listed by `ι r`, and the differential is the matrix of the signed edges of the
cube.



-/
noncomputable def bracketAlong (hD : D.IsPlanar) (e : ∀ r, ι r ≃ D.Layer r) :
    CochainComplex (Mat_ (UndottedCob k b)) ℤ :=
  CochainComplex.of (fun r => ⟨ι r, fun i => ⟨stateSmoothing hD (e r i).1⟩⟩)
    (fun r i j => edgeEntry k hD (e r i).1 (e (r + 1) j).1)
    fun r => Mat_.hom_ext _ _ fun i j =>
      (Mat_.comp_apply _ _ i j).trans (sum_edgeEntry_comp hD e (e r i) (e (r + 1 + 1) j))

/-- The formal Khovanov bracket `⟦D⟧` of a planar tangle diagram regarded in `Kob`, the complexes
over formal sums in `Cob³/l`, each column indexed by its states themselves.



-/
noncomputable def bracket (hD : D.IsPlanar) : CochainComplex (Mat_ (UndottedCob k b)) ℤ :=
  D.bracketAlong k hD fun _ => Equiv.refl _

end VirtualTangleDiagram

end Canon
