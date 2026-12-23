/-
Replacing the circles of a smoothing by shifted empty smoothings.
-/
import Canon.Lemmas.Links3.Khovanov.Delooping

/-!
# Delooping

In Wehrli's category of dotted cobordisms a circle is isomorphic to the direct sum of two shifted
copies of the empty smoothing.  Applied to every circle, this turns a smoothing into a direct sum of
shifted copies of its arcs, one for each set of its circles, and a formal direct sum of smoothings,
such as a term of the Khovanov bracket, into one without circles.

## Main definitions

* `Published3.deloopingFunctor k`: the functor that replaces the circles of the formal direct sums
  of smoothings, and conjugates the morphisms by the isomorphisms.
* `Published3.delooped M`: its value at `M`, the formal direct sum `M` with its circles replaced.
* `Published3.delooping M`: the isomorphism from `M` to `delooped M`, of degree zero.
-/

open CategoryTheory BarNatan Finset KhovanovB.Wehrli

noncomputable section

namespace Published3

variable {k : ℕ}

namespace Delooping

/-- The arcs of a smoothing, without its loops. -/
def arcsOf (O : Smoothing k) : Smoothing k :=
  { O with Loop := Fin 0, fintypeLoop := inferInstance, decEqLoop := inferInstance }

theorem arcsOf_pair (O : Smoothing k) : (arcsOf O).pair = O.pair := rfl

instance isEmpty_loop_arcsOf (O : Smoothing k) : IsEmpty (arcsOf O).Loop :=
  inferInstanceAs (IsEmpty (Fin 0))

/-- The summand of a shifted smoothing `O{m}` in which the loops of `S` are replaced by `∅{-1}` and
the other loops by `∅{1}`: the arcs of `O` with the shift `m + n - 2 |S|`, for `n` loops. -/
def summand (X : ShiftedEll k) (S : Finset X.smoothing.Loop) : ShiftedEll k :=
  (arcsOf X.smoothing, X.shift + ((Fintype.card X.smoothing.Loop : ℤ) - 2 * S.card))

/-- The projection of a shifted smoothing to a summand: the product cobordism over the arcs beside
disks that cap the loops off, with no dot on the loops of `S` and one dot on each other loop. -/
def projection (X : ShiftedEll k) (S : Finset X.smoothing.Loop) : X ⟶ summand X S :=
  ⟨CobEll.homMk (loopCaps X.smoothing (arcsOf X.smoothing) S), Submodule.subset_span
    ⟨_, (deg_loopCaps (arcsOf_pair _) S).trans (sub_add_cancel_left _ _).symm, rfl⟩⟩

/-- The inclusion of a summand into a shifted smoothing: the product cobordism over the arcs beside
disks from which the loops arise, with one dot on each loop of `S` and no dot on the others. -/
def inclusion (X : ShiftedEll k) (S : Finset X.smoothing.Loop) : summand X S ⟶ X :=
  ⟨CobEll.homMk (loopCups X.smoothing (arcsOf X.smoothing) S), Submodule.subset_span
    ⟨_, (deg_loopCups (arcsOf_pair _) S).trans (add_sub_cancel_left _ _).symm, rfl⟩⟩

/-- The composites through all summands add up to the identity. -/
theorem sum_projection_comp_inclusion (X : ShiftedEll k) :
    ∑ S, projection X S ≫ inclusion X S = 𝟙 X :=
  (ShiftedEll.forget k).map_injective (((ShiftedEll.forget k).map_sum _ _).trans
    (sum_loopCaps_comp_loopCups (arcsOf_pair _)))

/-- A summand is a retract. -/
theorem inclusion_comp_projection_self (X : ShiftedEll k) (S : Finset X.smoothing.Loop) :
    inclusion X S ≫ projection X S = 𝟙 (summand X S) :=
  Subtype.ext (loopCups_comp_self (arcsOf_pair _) S)

/-- Two different summands are orthogonal. -/
theorem inclusion_comp_projection_of_ne (X : ShiftedEll k) {S S' : Finset X.smoothing.Loop}
    (h : S ≠ S') : inclusion X S ≫ projection X S' = 0 :=
  Subtype.ext (loopCups_comp_of_ne (arcsOf_pair _) h)

end Delooping

open Delooping

/-- The shifted smoothings `O{m}` with all `𝔽₂`-combinations of dotted cobordisms, of any degree, as
morphisms: the category `Cob•/ℓ` with quantum gradings. -/
abbrev GradedEll (k : ℕ) : Type 1 :=
  InducedCategory (CobEll k) fun X : ShiftedEll.Obj k => CobEll.of X.smoothing

/-- The full subcategory of the shifted smoothings without circles. -/
abbrev LoopFree (k : ℕ) : Type 1 :=
  ObjectProperty.FullSubcategory fun X : GradedEll k => IsEmpty (ShiftedEll.Obj.smoothing X).Loop

/-- The **delooping functor**, from the formal direct sums of shifted smoothings to those of shifted
smoothings without circles.

In a smoothing `O{m}` every circle is replaced by the direct sum `∅{1} ⊕ ∅{-1}`.  So a summand with
`n` circles becomes the direct sum, over the sets `S` of its circles, of the arcs of `O` shifted by
`m + n - 2 |S|`; the circles of `S` are those replaced by `∅{-1}`.  A morphism is conjugated by the
isomorphisms between the circles and these direct sums: the disks with a dot to `∅{1}` and without
dots to `∅{-1}`, and back the disks without dots from `∅{1}` and with a dot from `∅{-1}`.

See more: wehrli-mutation-invariance-khovanov p.8 -/
def deloopingFunctor (k : ℕ) : Mat_ (GradedEll k) ⥤ Mat_ (LoopFree k) where
  obj M := ⟨Σ i : M.ι, Finset (ShiftedEll.Obj.smoothing (M.X i)).Loop, fun p =>
    ⟨summand (M.X p.1) p.2, isEmpty_loop_arcsOf _⟩⟩
  map {M N} f p q := ObjectProperty.homMk (InducedCategory.homMk
    ((inclusion (M.X p.1) p.2).1 ≫ (f p.1 q.1).hom ≫ (projection (N.X q.1) q.2).1))
  map_id M := Mat_.hom_ext _ _ fun ⟨i, S⟩ ⟨j, T⟩ => by
    by_cases hij : i = j
    · subst hij
      have h : (inclusion (M.X i) S).1 ≫ ((𝟙 M : Mat_.Hom M M) i i).hom ≫ (projection (M.X i) T).1 =
          (inclusion (M.X i) S ≫ projection (M.X i) T).1 := by
        rw [Mat_.id_apply_self, InducedCategory.id_hom, Category.id_comp]
        rfl
      by_cases hST : S = T
      · subst hST
        refine Eq.trans (ObjectProperty.hom_ext _ (InducedCategory.hom_ext (h.trans ?_)))
          (Mat_.id_apply_self _ _).symm
        exact congrArg Subtype.val (inclusion_comp_projection_self (M.X i) S)
      · refine Eq.trans (ObjectProperty.hom_ext _ (InducedCategory.hom_ext (h.trans ?_)))
          (Mat_.id_apply_of_ne _ _ _ fun h => hST (by cases h; rfl)).symm
        exact congrArg Subtype.val (inclusion_comp_projection_of_ne (M.X i) hST)
    · refine Eq.trans (ObjectProperty.hom_ext _ (InducedCategory.hom_ext ?_))
          (Mat_.id_apply_of_ne _ _ _ fun h => hij (congrArg Sigma.fst h)).symm
      change (inclusion (M.X i) S).1 ≫ ((𝟙 M : Mat_.Hom M M) i j).hom ≫ (projection (M.X j) T).1 = 0
      rw [Mat_.id_apply_of_ne _ _ _ hij]
      exact (congrArg _ Limits.zero_comp).trans Limits.comp_zero
  map_comp {M N K} f g := Mat_.hom_ext _ _ fun p r => by
    let F : GradedEll k ⥤ CobEll k := inducedFunctor _
    refine (ObjectProperty.ι _ ⋙ F).map_injective ?_
    refine Eq.trans ?_ ((ObjectProperty.ι _ ⋙ F).map_sum _ _).symm
    refine Eq.trans ?_ (Fintype.sum_sigma _).symm
    change (inclusion (M.X p.1) p.2).1 ≫ F.map (∑ j, f p.1 j ≫ g j r.1) ≫
      (projection (K.X r.1) r.2).1 = _
    rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine sum_congr rfl fun j _ => ?_
    have h : ∑ S, (projection (N.X j) S).1 ≫ (inclusion (N.X j) S).1 = 𝟙 (CobEll.of _) :=
      ((ShiftedEll.forget k).map_sum _ _).symm.trans
        (congrArg (ShiftedEll.forget k).map (sum_projection_comp_inclusion (N.X j)))
    refine Eq.trans (b := (inclusion (M.X p.1) p.2).1 ≫ (f p.1 j).hom ≫
      (∑ S, (projection (N.X j) S).1 ≫ (inclusion (N.X j) S).1) ≫ (g j r.1).hom ≫
        (projection (K.X r.1) r.2).1) ?_ ?_
    · rw [h, Category.id_comp, ← Category.assoc (f p.1 j).hom]
      rfl
    · simp only [Preadditive.sum_comp, Preadditive.comp_sum]
      refine sum_congr rfl fun S _ => ?_
      change _ = ((inclusion (M.X p.1) p.2).1 ≫ (f p.1 j).hom ≫ (projection (N.X j) S).1) ≫
        (inclusion (N.X j) S).1 ≫ (g j r.1).hom ≫ (projection (K.X r.1) r.2).1
      simp only [Category.assoc]

/-- The **delooped** form of a formal direct sum `M` of shifted smoothings, the value at `M` of the
delooping functor: every circle is replaced by the direct sum `∅{1} ⊕ ∅{-1}`.  So a summand `O{m}`
with `n` circles becomes the direct sum, over the sets `S` of its circles, of the arcs of `O`
shifted by `m + n - 2 |S|`; the circles of `S` are those replaced by `∅{-1}`.

See more: wehrli-mutation-invariance-khovanov p.8 -/
def delooped (M : Mat_ (ShiftedEll k)) : Mat_ (ShiftedEll k) where
  ι := ((deloopingFunctor k).obj ⟨M.ι, M.X⟩).ι
  X p := (((deloopingFunctor k).obj ⟨M.ι, M.X⟩).X p).obj

open Classical in
/-- The **delooping isomorphism** from a formal direct sum `M` of shifted smoothings to its delooped
form, in degree zero.  Over a single circle its two components are disks: to `∅{1}` the disk with
one dot and to `∅{-1}` the disk without dots, and back from `∅{1}` the disk without dots and from
`∅{-1}` the disk with one dot.  Over a smoothing with more circles, and with arcs, there is one such
disk for each circle, beside the product cobordism over the arcs.  The delooping functor acts on
morphisms by conjugation with these isomorphisms.

See more: wehrli-mutation-invariance-khovanov p.8 -/
def delooping (M : Mat_ (ShiftedEll k)) : M ≅ delooped M where
  hom i p := if h : i = p.1 then eqToHom (congrArg M.X h) ≫ projection (M.X p.1) p.2 else 0
  inv p i := if h : p.1 = i then inclusion (M.X p.1) p.2 ≫ eqToHom (congrArg M.X h) else 0
  hom_inv_id := Mat_.hom_ext _ _ fun i j => by
    change ∑ p : (Σ i, Finset (M.X i).smoothing.Loop),
      (if h : i = p.1 then eqToHom (congrArg M.X h) ≫ projection (M.X p.1) p.2 else 0) ≫
        (if h : p.1 = j then inclusion (M.X p.1) p.2 ≫ eqToHom (congrArg M.X h) else 0) =
      if h : i = j then eqToHom (congrArg M.X h) else 0
    rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun i' hi => sum_eq_zero fun S _ => by
      simp [hi.symm]]
    by_cases hij : i = j
    · subst hij
      simpa using sum_projection_comp_inclusion (M.X i)
    · simp [hij]
  inv_hom_id := Mat_.hom_ext _ _ fun p q => by
    change ∑ i, (if h : p.1 = i then inclusion (M.X p.1) p.2 ≫ eqToHom (congrArg M.X h) else 0) ≫
      (if h : i = q.1 then eqToHom (congrArg M.X h) ≫ projection (M.X q.1) q.2 else 0) = _
    rw [Fintype.sum_eq_single p.1 fun i hi => by simp [hi.symm]]
    obtain ⟨i, S⟩ := p
    obtain ⟨j, T⟩ := q
    by_cases hij : i = j
    · subst hij
      refine Eq.trans (b := inclusion (M.X i) S ≫ projection (M.X i) T) (by simp) ?_
      by_cases hST : S = T
      · subst hST
        exact (inclusion_comp_projection_self (M.X i) S).trans
          (Mat_.id_apply_self (delooped M) ⟨i, S⟩).symm
      · exact (inclusion_comp_projection_of_ne (M.X i) hST).trans
          (Mat_.id_apply_of_ne (delooped M) _ _ fun h => hST (eq_of_heq (Sigma.mk.inj h).2)).symm
    · refine Eq.trans ?_ (Mat_.id_apply_of_ne (delooped M) ⟨i, S⟩ ⟨j, T⟩
        fun h => hij (Sigma.mk.inj h).1).symm
      exact (congrArg (_ ≫ ·) (dif_neg hij)).trans Limits.comp_zero

end Published3
