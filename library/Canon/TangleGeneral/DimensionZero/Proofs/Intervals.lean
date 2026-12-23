import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.TangleGeneral.DimensionZero.Proofs.Intervals.Band
import Canon.TangleGeneral.DimensionZero.Proofs.Spread

/-!
# Intervals between spread configurations

A spread configuration fits a family of intervals when every curve lies in the gap that its cell
names.  Canonical intervals, soft maxima of the curves below each place, show that forgetting
the intervals of fitted configurations is a homotopy equivalence at each multi-index: the fitting
families form a convex set.

## Main definitions

* `TangleGeneral.DimensionZero.Spread.Fits`: intervals that separate the cells.
* `TangleGeneral.DimensionZero.Spread.intervals`: the canonical intervals.
* `TangleGeneral.DimensionZero.fitted K`, `fittedForget K`: fitted configurations and the map
  that forgets their intervals.

## Main results

* `TangleGeneral.DimensionZero.isWeakEquivalence_fittedForget`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
  HigherBord HigherCat
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d l m : ℕ}

section Hyperplane

/-- The affine retraction of the ambient space onto the extended simplex: the defect of the sum
of the coordinates is added to the first one. -/
def hyperplanePoint (x : Fin (l + 1) → ℝ) : ExtSimplex l :=
  ⟨x + Pi.single 0 (1 - ∑ i, x i), by simp [Finset.sum_add_distrib]⟩

/-- The retraction fixes the extended simplex. -/
theorem hyperplanePoint_val (s : ExtSimplex l) : hyperplanePoint s.1 = s :=
  ExtSimplex.ext (by simp [hyperplanePoint, s.2])

/-- A function is smooth on the extended simplex exactly when its composite with the retraction
is smooth. -/
theorem isSmooth_iff_contDiff_comp {f : ExtSimplex l → ℝ} :
    ExtSimplex.IsSmooth f ↔ ContDiff ℝ ∞ fun x => f (hyperplanePoint x) := by
  refine ⟨fun h => h.comp_curve (contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i).add ?_),
    fun h => ⟨_, h, fun s => congrArg f (hyperplanePoint_val s)⟩⟩
  simp only [Pi.single_apply]
  split
  · exact contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)
  · exact contDiff_const

end Hyperplane

section Image

variable {α β : Type*} [DecidableEq β] {T : Finset α} {g : α → β}
  {c : α → ℕ} {x : α → ℝ} {c' : β → ℕ} {x' : β → ℝ}

/-- The lower numbers of bands only depend on the labelled points. -/
theorem bandLower_image (hg : Set.InjOn g T) (hc : ∀ p ∈ T, c' (g p) = c p)
    (hx : ∀ p ∈ T, x' (g p) = x p) (j : ℕ) :
    bandLower (T.image g) c' x' j = bandLower T c x j := by
  have hscale : bandScale (T.image g) c' x' = bandScale T c x := by
    simp only [bandScale, orderedPairs, Finset.sum_filter, Finset.sum_product,
      Finset.card_image_of_injOn hg, Finset.sum_image hg]
    congr 3
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => by
      rw [hc p hp, hc q hq, hx p hp, hx q hq]
  have hbase : bandBase (T.image g) x' = bandBase T x := by
    simp only [bandBase, Finset.sum_image hg]
    congr 1
    exact Finset.sum_congr rfl fun p hp => by rw [hx p hp]
  have hsum : bandSum (T.image g) c' x' j = bandSum T c x j := by
    simp only [bandSum, hscale, hbase, Finset.sum_filter, Finset.sum_image hg]
    congr 1
    exact Finset.sum_congr rfl fun p hp => by rw [hc p hp, hx p hp]
  rw [bandLower, bandLower, hscale, hsum]

/-- The upper numbers of bands only depend on the labelled points. -/
theorem bandUpper_image (hg : Set.InjOn g T) (hc : ∀ p ∈ T, c' (g p) = c p)
    (hx : ∀ p ∈ T, x' (g p) = x p) (j : ℕ) :
    bandUpper (T.image g) c' x' j = bandUpper T c x j := by
  have hscale : bandScale (T.image g) c' x' = bandScale T c x := by
    simp only [bandScale, orderedPairs, Finset.sum_filter, Finset.sum_product,
      Finset.card_image_of_injOn hg, Finset.sum_image hg]
    congr 3
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => by
      rw [hc p hp, hc q hq, hx p hp, hx q hq]
  rw [bandUpper, bandUpper, hscale, bandLower_image hg hc hx]

end Image

namespace Spread

variable {K : Fin d → SimplexCategory} (σ : Spread K l)

/-- A family of intervals fits a configuration: every curve lies strictly between the intervals
at the two ends of its cell, in every direction. -/
def Fits (I : ∀ i, IntSimplex (K i).len l) : Prop :=
  ∀ a ∈ σ.points, ∀ i s, (I i).b (a.2 i).castSucc s < a.1.toFun s i ∧
    a.1.toFun s i < (I i).a (a.2 i).succ s

variable {σ}

/-- Fitting intervals pull back to fitting intervals. -/
theorem Fits.spatial {I : ∀ i, IntSimplex (K i).len l} (h : σ.Fits I)
    (f : Fin (m + 1) → Fin (l + 1)) : (σ.spatial f).Fits fun i => (I i).spatial f := by
  intro b hb i s
  obtain ⟨c, hc, e⟩ := mem_spatial.1 hb
  have := h _ hc i (ExtSimplex.map f s)
  rw [← e]
  exact this

/-- The intervals fitting a configuration are closed under convex combinations. -/
theorem Fits.conv {I J : ∀ i, IntSimplex (K i).len l} (hI : σ.Fits I) (hJ : σ.Fits J)
    (c : Fin (l + 1) → ℝ) : σ.Fits fun i => IntSimplex.conv c (I i) (J i) := by
  intro a ha i s
  obtain ⟨h₁, h₂⟩ := hI a ha i s
  obtain ⟨h₃, h₄⟩ := hJ a ha i s
  have key : ∀ {u v w : ℝ}, u < w → v < w →
      (1 - Real.smoothTransition (ExtSimplex.affine c s)) * u +
        Real.smoothTransition (ExtSimplex.affine c s) * v < w := fun hu hv =>
    convex_Iio _ (Set.mem_Iio.2 hu) (Set.mem_Iio.2 hv)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel _ _)
  have key' : ∀ {u v w : ℝ}, w < u → w < v →
      w < (1 - Real.smoothTransition (ExtSimplex.affine c s)) * u +
        Real.smoothTransition (ExtSimplex.affine c s) * v := fun hu hv =>
    convex_Ioi _ (Set.mem_Ioi.2 hu) (Set.mem_Ioi.2 hv)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel _ _)
  exact ⟨key h₁ h₃, key' h₂ h₄⟩

variable (σ)

/-- The coordinates in one direction at one parameter are ordered by the cells. -/
theorem isLabelOrdered (i : Fin d) (s : ExtSimplex l) :
    IsLabelOrdered σ.points (fun a => (a.2 i : ℕ)) fun a => a.1.toFun s i :=
  fun p hp q hq h => σ.lt_of_cell_lt p hp q hq i h s

/-- The canonical intervals of a configuration: the numbers between the curves below each place
and the others. -/
def intervals (i : Fin d) : IntSimplex (K i).len l where
  a j s := bandLower σ.points (fun a => (a.2 i : ℕ)) (fun a => a.1.toFun s i) j
  b j s := bandUpper σ.points (fun a => (a.2 i : ℕ)) (fun a => a.1.toFun s i) j
  smooth_a j := isSmooth_iff_contDiff_comp.2 (contDiff_bandLower
    (y := fun (a : ExtCurve d l × DeltaN.Cell K) (x : Fin (l + 1) → ℝ) =>
      a.1.toFun (hyperplanePoint x) i)
    (fun a _ => isSmooth_iff_contDiff_comp.1 (a.1.isSmooth_apply i))
    (fun x => σ.isLabelOrdered i (hyperplanePoint x)) (j : ℕ))
  smooth_b j := isSmooth_iff_contDiff_comp.2 (contDiff_bandUpper
    (y := fun (a : ExtCurve d l × DeltaN.Cell K) (x : Fin (l + 1) → ℝ) =>
      a.1.toFun (hyperplanePoint x) i)
    (fun a _ => isSmooth_iff_contDiff_comp.1 (a.1.isSmooth_apply i))
    (fun x => σ.isLabelOrdered i (hyperplanePoint x)) (j : ℕ))
  lt _ s := lt_add_of_pos_right _ (bandScale_pos (σ.isLabelOrdered i s))
  a_mono _ _ h s := bandLower_mono (σ.isLabelOrdered i s) h
  b_mono _ _ h s := add_le_add_left (bandLower_mono (σ.isLabelOrdered i s) h) _

/-- The canonical intervals fit. -/
theorem fits_intervals : σ.Fits σ.intervals := fun _ ha i s =>
  ⟨bandUpper_lt (σ.isLabelOrdered i s) ha le_rfl,
    lt_bandLower (σ.isLabelOrdered i s) ha (Nat.lt_succ_self _)⟩

/-- The canonical intervals commute with pullbacks. -/
theorem intervals_spatial (f : Fin (m + 1) → Fin (l + 1)) (i : Fin d) :
    (σ.spatial f).intervals i = (σ.intervals i).spatial f := by
  classical
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · exact bandLower_image (σ.injOn_spatial f) (fun _ _ => rfl) (fun _ _ => rfl) _
  · exact bandUpper_image (σ.injOn_spatial f) (fun _ _ => rfl) (fun _ _ => rfl) _

end Spread

variable (K : Fin d → SimplexCategory)

/-- A spread configuration with intervals that fit it. -/
@[ext]
structure Fitted (l : ℕ) where
  /-- The configuration. -/
  config : Spread K l
  /-- The intervals. -/
  I : ∀ i, IntSimplex (K i).len l
  /-- They fit. -/
  fits : config.Fits I

/-- The simplicial set of fitted configurations of a multi-index. -/
def fitted : SSet.{0} where
  obj L := Fitted K L.unop.len
  map f := TypeCat.ofHom fun σ => ⟨σ.config.spatial f.unop.toOrderHom,
    fun i => (σ.I i).spatial f.unop.toOrderHom, σ.fits.spatial _⟩
  map_id L := by
    ext σ : 3
    exact Fitted.ext (Spread.spatial_id _) (funext fun i => IntSimplex.spatial_id _)
  map_comp f g := by
    ext σ : 3
    exact Fitted.ext (Spread.spatial_comp g.unop.toOrderHom f.unop.toOrderHom _)
      (funext fun i => IntSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom _)

/-- Forgetting the intervals. -/
def fittedForget : fitted K ⟶ spread K where
  app _ := TypeCat.ofHom fun σ => σ.config
  naturality _ _ _ := rfl

/-- Adding the canonical intervals. -/
def spreadFit : spread K ⟶ fitted K where
  app L := TypeCat.ofHom fun σ => ⟨σ, σ.intervals, σ.fits_intervals⟩
  naturality L L' f := by
    ext σ : 3
    exact Fitted.ext rfl (funext fun i => Spread.intervals_spatial σ f.unop.toOrderHom i)

/-- The straight path from the canonical intervals to given fitting ones. -/
def fittedHomotopy : SSet.Homotopy (fittedForget K ≫ spreadFit K) (𝟙 (fitted K)) where
  h :=
    { app := fun L => TypeCat.ofHom fun p =>
        ⟨p.1.config, fun i => IntSimplex.conv
          (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ))
          (p.1.config.intervals i) (p.1.I i), p.1.config.fits_intervals.conv p.1.fits _⟩
      naturality := fun L L' f => by
        ext p : 3
        refine Fitted.ext rfl (funext fun i => ?_)
        refine Eq.trans ?_ (IntSimplex.conv_spatial f.unop.toOrderHom _ _ _).symm
        exact congrArg (fun I => IntSimplex.conv _ I _)
          (Spread.intervals_spatial p.1.config f.unop.toOrderHom i) }
  h₀ := by
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ => ?_
    refine Fitted.ext rfl (funext fun i => ?_)
    exact IntSimplex.conv_eq_left (c := fun j =>
      (((SSet.stdSimplex.objEquiv (SSet.ι₀.app L σ).2).toOrderHom j : ℕ) : ℝ))
      (fun j => Nat.cast_zero) _ _
  h₁ := by
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ => ?_
    refine Fitted.ext rfl (funext fun i => ?_)
    exact IntSimplex.conv_eq_right (c := fun j =>
      (((SSet.stdSimplex.objEquiv (SSet.ι₁.app L σ).2).toOrderHom j : ℕ) : ℝ))
      (fun j => Nat.cast_one) _ _
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- **Forgetting the intervals is a weak equivalence.** -/
theorem isWeakEquivalence_fittedForget : IsWeakEquivalence (fittedForget K) :=
  isWeakEquivalence_of_homotopyInverse _ (spreadFit K)
    (HomotopyClass.mk_eq_of_homotopy (fittedHomotopy K)) rfl

end TangleGeneral.DimensionZero
