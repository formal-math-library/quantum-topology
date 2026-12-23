import Canon.Other.Proofs.LinkHomology.BarNatan.Gluing
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Smoothing
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Inv
import Mathlib.Logic.Relation

/-!
# Disoriented surfaces

An abstract disoriented surface between two disoriented diagrams is cut by its seams into
oriented regions. Up to homeomorphism relative to the boundary it is determined by its seams, with
the marks in which they end, and its regions, with the circles and the sides of seams that each
contains and their genera. Regions are recorded with the additive degree `4 χ` less the number of
sides of marks, so that the Euler characteristic of a surface is a quarter of the sum of degrees.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum

/-- The labels of the boundary of the regions of a surface from `S` to `T` with seams `Z`: the
circles without marks and the two sides of each seam, `(z, true)` being the fringed one. -/
abbrev SurfaceAtom (S T : DisorientedSmoothing) (Z : Type) : Type :=
  S.Circle ⊕ (T.Circle ⊕ Z × Bool)

/-- The sides of the marks of both ends of a surface from `S` to `T`. -/
abbrev BoundarySide (S T : DisorientedSmoothing) : Type :=
  (S.Mark ⊕ T.Mark) × Bool

variable {S T : DisorientedSmoothing}

variable (S T) in
/-- The intervals of both ends, as an involution of the sides of the marks. -/
def boundaryInterval : Equiv.Perm (BoundarySide S T) :=
  (DisorientedSmoothing.disjointUnion S T).interval

theorem boundaryInterval_boundaryInterval (x : BoundarySide S T) :
    boundaryInterval S T (boundaryInterval S T x) = x :=
  (DisorientedSmoothing.disjointUnion S T).interval_interval x

variable (S T) in
/-- Whether a seam enters at a mark: the marks of the source count as they are, those of the
target reversed, as the boundary of a surface is the target less the source. -/
def isEntry : S.Mark ⊕ T.Mark → Bool :=
  Sum.elim S.isSink fun m => !T.isSink m

theorem isEntry_boundaryInterval (x : BoundarySide S T) :
    isEntry S T (boundaryInterval S T x).1 = !isEntry S T x.1 := by
  rcases x with ⟨m | m, b⟩ <;>
    simp [boundaryInterval, isEntry, S.isSink_interval, T.isSink_interval]

variable {Z : Type}

/-- The atom on which the side of a mark lies, that side of the seam at the mark. -/
def sideAtom (seamOf : S.Mark ⊕ T.Mark → Z) (x : BoundarySide S T) : SurfaceAtom S T Z :=
  inr (inr (seamOf x.1, x.2))

/-- One interval of the boundary leads from the first atom to the second. -/
def IntervalStep (seamOf : S.Mark ⊕ T.Mark → Z) (a b : SurfaceAtom S T Z) : Prop :=
  ∃ x, sideAtom seamOf x = a ∧ sideAtom seamOf (boundaryInterval S T x) = b

variable [Fintype Z] [DecidableEq Z]

open scoped Classical in
/-- The boundary curve through an atom: all atoms reached from it along intervals. -/
noncomputable def boundaryCurve (seamOf : S.Mark ⊕ T.Mark → Z) (a : SurfaceAtom S T Z) :
    Finset (SurfaceAtom S T Z) :=
  {b | Relation.EqvGen (IntervalStep seamOf) a b}

/-- The sides of marks on the boundary of a region. -/
def regionSides (seamOf : S.Mark ⊕ T.Mark → Z) (p : ComponentData (SurfaceAtom S T Z)) :
    Finset (BoundarySide S T) :=
  {x | sideAtom seamOf x ∈ p.boundary}

/-- A region is a connected oriented surface of some genus `g`: it contains whole boundary curves,
and its degree plus its number of sides of marks is four times its Euler characteristic
`2 - 2 g` less the number of its boundary curves; it may carry dots. -/
def IsRegion (seamOf : S.Mark ⊕ T.Mark → Z) (p : ComponentData (SurfaceAtom S T Z)) : Prop :=
  (∀ x ∈ regionSides seamOf p, boundaryInterval S T x ∈ regionSides seamOf p) ∧
    ∃ g : ℕ, p.degree + (regionSides seamOf p).card =
      4 * (2 - 2 * (g : ℤ) - (p.boundary.image (boundaryCurve seamOf)).card)

/-- An abstract disoriented surface from `S` to `T`, with or without Bar-Natan's dots: seams, each
of them a closed curve or an arc joining an entry mark to an exit mark with the fringe pointing the
same way at both, and connected oriented regions which share out the circles without marks and the
sides of the seams, so that each side of a seam is in one region. Seams and regions may be closed,
and regions may carry dots, which move freely in a region and leave its topology alone. The
direction of a circle without marks needs no law: the insides are abstract, so
whatever the direction, the region there glues to it by a map of the circle that preserves
orientation, and all such maps are isotopic. Nothing asks the whole surface to be orientable: a
seam may have one region on both sides, and an annulus with both rims on one seam is a Klein
bottle, where Lemma 2.1(4) of the source, as we read it, differs; a closed surface still has even Euler
characteristic.
Circles are oriented standard circles; a region glues to circles, and to seams oriented alike
from both sides, so two circles bound an annulus with a seam as well as without, and reversing
all orientations of a closed component gives a homeomorphic one.



-/
structure DisorientedSurface (S T : DisorientedSmoothing) where
  /-- The seams. -/
  Seam : Type
  [seamFintype : Fintype Seam]
  [seamDecidableEq : DecidableEq Seam]
  /-- The seam that ends in a mark. -/
  seamOf : S.Mark ⊕ T.Mark → Seam
  card_ends_le : ∀ z, (Finset.univ.filter fun m => seamOf m = z).card ≤ 2
  card_entries_eq : ∀ z, (Finset.univ.filter fun m => seamOf m = z ∧ isEntry S T m = true).card =
    (Finset.univ.filter fun m => seamOf m = z ∧ isEntry S T m = false).card
  /-- The regions. -/
  regions : Multiset (ComponentData (SurfaceAtom S T Seam))
  countP_eq_one : ∀ a, regions.countP (fun p => a ∈ p.boundary) = 1
  isRegion : ∀ p ∈ regions, IsRegion seamOf p

namespace DisorientedSurface

instance (Y : DisorientedSurface S T) : Fintype Y.Seam := Y.seamFintype
instance (Y : DisorientedSurface S T) : DecidableEq Y.Seam := Y.seamDecidableEq

variable (Y : DisorientedSurface S T)

theorem existsUnique_seamMate (m : S.Mark ⊕ T.Mark) :
    ∃! m', m' ≠ m ∧ Y.seamOf m' = Y.seamOf m := by
  classical
  have h₂ := Y.card_ends_le (Y.seamOf m)
  have he := Y.card_entries_eq (Y.seamOf m)
  set F := Finset.univ.filter fun x => Y.seamOf x = Y.seamOf m with hF
  have hsplit : (Finset.univ.filter fun x => Y.seamOf x = Y.seamOf m ∧ isEntry S T x = true).card +
      (Finset.univ.filter fun x => Y.seamOf x = Y.seamOf m ∧ isEntry S T x = false).card =
      F.card := by
    rw [← Finset.filter_filter, ← Finset.filter_filter, ← hF, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun x _ h h' => Bool.false_ne_true (h'.symm.trans h)),
      ← Finset.filter_or]
    congr 1
    exact Finset.filter_true_of_mem fun x _ => by cases isEntry S T x <;> simp
  have hm : m ∈ F := by simp [hF]
  have hpos : 0 < F.card := Finset.card_pos.2 ⟨m, hm⟩
  have hcard : F.card = 2 := by omega
  obtain ⟨a, b, hab, hFab⟩ := Finset.card_eq_two.1 hcard
  have hmem : ∀ x, Y.seamOf x = Y.seamOf m ↔ x = a ∨ x = b := fun x => by
    simpa [hF] using Finset.ext_iff.1 hFab x
  rcases (hmem m).1 rfl with rfl | rfl
  · exact ⟨b, ⟨hab.symm, (hmem b).2 (.inr rfl)⟩, fun x hx =>
      ((hmem x).1 hx.2).resolve_left hx.1⟩
  · exact ⟨a, ⟨hab, (hmem a).2 (.inl rfl)⟩, fun x hx =>
      ((hmem x).1 hx.2).resolve_right hx.1⟩

/-- The mark at the other end of the seam at a mark. -/
def mate (m : S.Mark ⊕ T.Mark) : S.Mark ⊕ T.Mark :=
  Fintype.choose _ (Y.existsUnique_seamMate m)

theorem mate_ne (m : S.Mark ⊕ T.Mark) : Y.mate m ≠ m :=
  (Fintype.choose_spec (fun m' => m' ≠ m ∧ Y.seamOf m' = Y.seamOf m)
    (Y.existsUnique_seamMate m)).1

theorem seamOf_mate (m : S.Mark ⊕ T.Mark) : Y.seamOf (Y.mate m) = Y.seamOf m :=
  (Fintype.choose_spec (fun m' => m' ≠ m ∧ Y.seamOf m' = Y.seamOf m)
    (Y.existsUnique_seamMate m)).2

theorem seamOf_eq_iff {m m' : S.Mark ⊕ T.Mark} :
    Y.seamOf m' = Y.seamOf m ↔ m' = m ∨ m' = Y.mate m := by
  refine ⟨fun h => (em (m' = m)).imp_right fun hne =>
    (Y.existsUnique_seamMate m).unique ⟨hne, h⟩ ⟨Y.mate_ne m, Y.seamOf_mate m⟩, ?_⟩
  rintro (rfl | rfl)
  exacts [rfl, Y.seamOf_mate m]

theorem mate_mate (m : S.Mark ⊕ T.Mark) : Y.mate (Y.mate m) = m :=
  ((Y.seamOf_eq_iff.1 (Y.seamOf_mate m).symm).resolve_left (Y.mate_ne m).symm).symm

theorem isEntry_mate (m : S.Mark ⊕ T.Mark) : isEntry S T (Y.mate m) = !isEntry S T m := by
  classical
  have he := Y.card_entries_eq (Y.seamOf m)
  have hsub : ∀ b, (Finset.univ.filter fun x => Y.seamOf x = Y.seamOf m ∧ isEntry S T x = b) =
      ({m, Y.mate m} : Finset _).filter fun x => isEntry S T x = b := fun b => by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y.seamOf_eq_iff, Finset.mem_insert,
      Finset.mem_singleton]
  rw [hsub, hsub, Finset.filter_insert, Finset.filter_singleton, Finset.filter_insert,
    Finset.filter_singleton] at he
  have hne := Y.mate_ne m
  cases hm : isEntry S T m <;> cases hn : isEntry S T (Y.mate m) <;>
    simp [hm, hn, Finset.card_pair hne.symm] at he ⊢

/-- The Euler characteristic of a disoriented surface: seams are glued along their whole length,
so it is a quarter of the sum of the degrees of the regions.



-/
def eulerChar : ℤ :=
  (Y.regions.map ComponentData.degree).sum / 4

/-- No region carries a dot. -/
def IsUndotted : Prop :=
  ∀ p ∈ Y.regions, p.dots = 0

/-- The degree of a surface: its Euler characteristic less twice its number of dots.



-/
def degree : ℤ :=
  Y.eulerChar - 2 * (Y.regions.map ComponentData.dots).sum

/-- The atoms after the seams are renamed. -/
def renameSeams {Z' : Type} (e : Z → Z') : SurfaceAtom S T Z → SurfaceAtom S T Z' :=
  Sum.map id (Sum.map id (Prod.map e id))

/-- Two surfaces are homeomorphic relative to the boundary: some bijection of their seams respects
the ends and carries regions to regions.



-/
def IsHomeomorphic (Y' : DisorientedSurface S T) : Prop :=
  ∃ e : Y.Seam ≃ Y'.Seam, (∀ m, e (Y.seamOf m) = Y'.seamOf m) ∧
    Y.regions.map (ComponentData.map (renameSeams e)) = Y'.regions

theorem isHomeomorphic_refl : Y.IsHomeomorphic Y := by
  refine ⟨Equiv.refl _, fun m => rfl, ?_⟩
  have : renameSeams (S := S) (T := T) (Equiv.refl Y.Seam) = id := by
    funext a; rcases a with a | a | a <;> rfl
  rw [this]
  simp [ComponentData.map_id]

variable {Y} {Y' Y'' : DisorientedSurface S T}

theorem IsHomeomorphic.symm (h : Y.IsHomeomorphic Y') : Y'.IsHomeomorphic Y := by
  obtain ⟨e, he, hreg⟩ := h
  refine ⟨e.symm, fun m => by rw [← he, Equiv.symm_apply_apply], ?_⟩
  have : renameSeams (S := S) (T := T) e.symm ∘ renameSeams e = id := by
    funext a; rcases a with a | a | a <;> simp [renameSeams, Prod.map]
  rw [← hreg, Multiset.map_map]
  refine (Multiset.map_congr rfl fun p _ => ?_).trans (Multiset.map_id' _)
  rw [Function.comp_apply, ComponentData.map_map, this, ComponentData.map_id]

theorem IsHomeomorphic.trans (h : Y.IsHomeomorphic Y') (h' : Y'.IsHomeomorphic Y'') :
    Y.IsHomeomorphic Y'' := by
  obtain ⟨e, he, hreg⟩ := h
  obtain ⟨e', he', hreg'⟩ := h'
  refine ⟨e.trans e', fun m => by simp [he, he'], ?_⟩
  have : renameSeams (S := S) (T := T) e' ∘ renameSeams e = renameSeams (e.trans e') := by
    funext a; rcases a with a | a | a <;> rfl
  rw [← hreg', ← hreg, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  rw [Function.comp_apply, ComponentData.map_map, this]

theorem IsHomeomorphic.eulerChar_eq (h : Y.IsHomeomorphic Y') : Y.eulerChar = Y'.eulerChar := by
  obtain ⟨e, -, hreg⟩ := h
  rw [eulerChar, eulerChar, ← hreg, Multiset.map_map]
  simp [Function.comp_def]

theorem IsHomeomorphic.isUndotted_iff (h : Y.IsHomeomorphic Y') :
    Y.IsUndotted ↔ Y'.IsUndotted := by
  obtain ⟨e, -, hreg⟩ := h
  simp [IsUndotted, ← hreg]

theorem IsHomeomorphic.degree_eq (h : Y.IsHomeomorphic Y') : Y.degree = Y'.degree := by
  rw [degree, degree, h.eulerChar_eq]
  obtain ⟨e, -, hreg⟩ := h
  simp [← hreg, Function.comp_def]

/-- Homeomorphism relative to the boundary, as a setoid. -/
instance setoid (S T : DisorientedSmoothing) : Setoid (DisorientedSurface S T) :=
  ⟨IsHomeomorphic, isHomeomorphic_refl, IsHomeomorphic.symm, IsHomeomorphic.trans⟩

/-- The degrees of the regions of a surface add up to four times its Euler characteristic. -/
theorem four_mul_eulerChar (Y : DisorientedSurface S T) :
    4 * Y.eulerChar = (Y.regions.map ComponentData.degree).sum := by
  classical
  refine Int.mul_ediv_cancel' ?_
  have hsum : (Y.regions.map fun p => (regionSides Y.seamOf p).card).sum =
      (Finset.univ : Finset (BoundarySide S T)).card :=
    sum_card_eq_card _ _ _ (fun _ _ => Finset.subset_univ _) fun x _ => by
      simpa [regionSides] using Y.countP_eq_one (sideAtom Y.seamOf x)
  have heven : Even (Fintype.card (S.Mark ⊕ T.Mark)) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := Y.seamOf) (t := Finset.univ) fun m _ => Finset.mem_univ _]
    refine Finset.sum_induction _ Even (fun a b ha hb => ha.add hb) Even.zero fun z _ => ?_
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun m => Y.seamOf m = z)
      (fun m => isEntry S T m = true), Finset.filter_filter, Finset.filter_filter]
    simp only [Bool.not_eq_true, Y.card_entries_eq z]
    exact ⟨_, rfl⟩
  have h4 : (4 : ℤ) ∣ (Fintype.card (BoundarySide S T) : ℤ) := by
    obtain ⟨k, hk⟩ := heven
    rw [Fintype.card_prod, Fintype.card_bool, hk]
    exact ⟨k, by push_cast; ring⟩
  have key : ∀ F : Multiset (ComponentData (SurfaceAtom S T Y.Seam)),
      (∀ p ∈ F, IsRegion Y.seamOf p) → (4 : ℤ) ∣ (F.map ComponentData.degree).sum +
        ((F.map fun p => (regionSides Y.seamOf p).card).sum : ℕ) := by
    intro F hF
    induction F using Multiset.induction with
    | empty => simp
    | cons p F ih =>
      obtain ⟨-, g, hg⟩ := hF p (Multiset.mem_cons_self _ _)
      obtain ⟨c, hc⟩ := ih fun q hq => hF q (Multiset.mem_cons_of_mem hq)
      refine ⟨2 - 2 * (g : ℤ) - (p.boundary.image (boundaryCurve Y.seamOf)).card + c, ?_⟩
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
      omega
  have := key _ Y.isRegion
  rw [hsum, Finset.card_univ] at this
  exact (dvd_add_left h4).1 this

section refl

variable (S)

/-- The ends of the seams of a product: the mark at the bottom and the same mark at the top. -/
theorem filter_elim_id (z : S.Mark) :
    (Finset.univ.filter fun m : S.Mark ⊕ S.Mark => Sum.elim id id m = z) = {inl z, inr z} := by
  ext m; rcases m with m | m <;> simp

open scoped Classical in
/-- The regions of a product: an annulus on each circle without marks and a strip on each
interval. -/
noncomputable def productRegions : Multiset (ComponentData (SurfaceAtom S S S.Mark)) :=
  (Finset.univ.image fun a : S.Circle ⊕ S.Mark × Bool =>
    Sum.elim (fun c => ({inl c, inr (inl c)} : Finset (SurfaceAtom S S S.Mark)))
      (fun x => {inr (inr x), inr (inr (S.interval x))}) a).val.map fun B => ⟨B, 0, 0⟩

theorem countP_productRegions (a : SurfaceAtom S S S.Mark) :
    (productRegions S).countP (fun p => a ∈ p.boundary) = 1 := by
  classical
  rw [productRegions, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.card_eq_one]
  rcases a with c | c | x
  case inl | inr.inl =>
    refine ⟨{inl c, inr (inl c)}, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨inl c, Finset.mem_univ _, rfl⟩, by simp⟩
    · intro B hB
      obtain ⟨hB, hmem⟩ := Finset.mem_filter.1 hB
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hB
      rcases z with z | z <;> simp at hmem
      subst hmem; rfl
  case inr.inr =>
    refine ⟨{inr (inr x), inr (inr (S.interval x))}, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨inr x, Finset.mem_univ _, rfl⟩, by simp⟩
    · intro B hB
      obtain ⟨hB, hmem⟩ := Finset.mem_filter.1 hB
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hB
      rcases z with z | z <;> simp at hmem
      rcases hmem with rfl | rfl
      · rfl
      · simp [S.interval_interval, Finset.pair_comm]

/-- Both ends of a product seam: one entry and one exit. -/
theorem card_entries_product (z : S.Mark) :
    (Finset.univ.filter fun m : S.Mark ⊕ S.Mark =>
        Sum.elim id id m = z ∧ isEntry S S m = true).card =
      (Finset.univ.filter fun m : S.Mark ⊕ S.Mark =>
        Sum.elim id id m = z ∧ isEntry S S m = false).card := by
  have : ∀ b, (Finset.univ.filter fun m : S.Mark ⊕ S.Mark =>
      Sum.elim id id m = z ∧ isEntry S S m = b) =
        ({inl z, inr z} : Finset _).filter fun m => isEntry S S m = b := fun b => by
    rw [← filter_elim_id S z, Finset.filter_filter]
  rw [this, this, Finset.filter_insert, Finset.filter_singleton, Finset.filter_insert,
    Finset.filter_singleton]
  cases h : S.isSink z <;> simp [isEntry, h]

/-- The strips and annuli of a product are regions. -/
theorem isRegion_productRegions {p : ComponentData (SurfaceAtom S S S.Mark)}
    (hp : p ∈ productRegions S) : IsRegion (Sum.elim id id) p := by
  classical
  simp only [productRegions, Multiset.mem_map, Finset.mem_val, Finset.mem_image] at hp
  obtain ⟨_, ⟨z, -, rfl⟩, rfl⟩ := hp
  rcases z with c | x <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · have hs : regionSides (Sum.elim id id)
        (⟨{inl c, inr (inl c)}, 0, 0⟩ : ComponentData (SurfaceAtom S S S.Mark)) = ∅ := by
      ext y; simp [regionSides, sideAtom]
    refine ⟨by simp [hs], 0, ?_⟩
    have hne : ∀ a, boundaryCurve (Sum.elim id id) (inl c : SurfaceAtom S S S.Mark) ≠
        boundaryCurve (Sum.elim id id) (inr a) := by
      intro a h
      have : inr a ∈ boundaryCurve (Sum.elim id id) (inl c : SurfaceAtom S S S.Mark) := by
        rw [h]; simp [boundaryCurve, Relation.EqvGen.refl]
      simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and] at this
      have key : ∀ u v, Relation.EqvGen (IntervalStep (Sum.elim id id)) u v →
          ((u : SurfaceAtom S S S.Mark).isLeft ↔ v.isLeft) := by
        intro u v huv
        induction huv with
        | rel u v h => obtain ⟨y, rfl, rfl⟩ := h; simp [sideAtom]
        | refl u => rfl
        | symm u v _ ih => exact ih.symm
        | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      simpa using key _ _ this
    simp [hs, Finset.image_insert, Finset.card_pair (hne (inl c))]
  · have hs : regionSides (Sum.elim id id)
        (⟨{inr (inr x), inr (inr (S.interval x))}, 0, 0⟩ :
          ComponentData (SurfaceAtom S S S.Mark)) =
        {(inl x.1, x.2), (inl (S.interval x).1, (S.interval x).2), (inr x.1, x.2),
          (inr (S.interval x).1, (S.interval x).2)} := by
      ext ⟨m | m, b⟩ <;> simp [regionSides, sideAtom, Prod.ext_iff]
    have hne := S.interval_ne x
    refine ⟨?_, 0, ?_⟩
    · intro y hy
      rw [hs] at hy ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp [boundaryInterval, S.interval_interval, Prod.ext_iff]
    · have hc : boundaryCurve (Sum.elim id id) (inr (inr (S.interval x)) :
          SurfaceAtom S S S.Mark) = boundaryCurve (Sum.elim id id) (inr (inr x)) := by
        ext b
        simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and]
        have step : Relation.EqvGen (IntervalStep (Sum.elim id id))
            (inr (inr x) : SurfaceAtom S S S.Mark) (inr (inr (S.interval x))) :=
          .rel _ _ ⟨(inl x.1, x.2), by simp [sideAtom], by simp [sideAtom, boundaryInterval]⟩
        exact ⟨fun h => .trans _ _ _ step h, fun h => .trans _ _ _ (.symm _ _ step) h⟩
      have h4 : ({(inl x.1, x.2), (inl (S.interval x).1, (S.interval x).2), (inr x.1, x.2),
          (inr (S.interval x).1, (S.interval x).2)} : Finset (BoundarySide S S)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simpa [Prod.ext_iff] using Ne.symm hne),
          Finset.card_insert_of_notMem (by simp),
          Finset.card_pair (by simpa [Prod.ext_iff] using Ne.symm hne)]
      rw [hs, h4]
      simp [Finset.image_insert, hc]

/-- The product surface `S × [0, 1]`: a vertical seam over each mark.

-/
protected noncomputable def refl : DisorientedSurface S S where
  Seam := S.Mark
  seamOf := Sum.elim id id
  card_ends_le z := by rw [filter_elim_id]; exact Finset.card_le_two
  card_entries_eq := card_entries_product S
  regions := productRegions S
  countP_eq_one := countP_productRegions S
  isRegion _ hp := isRegion_productRegions S hp

end refl

end DisorientedSurface

end Canon.ClarkMorrisonWalker
