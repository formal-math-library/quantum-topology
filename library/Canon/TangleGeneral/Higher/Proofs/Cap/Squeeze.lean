import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.TangleGeneral.Higher.Proofs.Cap.CutDown
import Canon.TangleGeneral.Higher.Proofs.Cap.Lowest
import Canon.TangleGeneral.Higher.Proofs.Models
import Canon.TangleGeneral.Labels.Proofs.Labelled

/-!
# Squeezing the last time towards the lowest points

In a family of tangles with one lowest horizontal point in each member only the values of the last
coordinate at these points are critical, so the intervals of that direction may be shrunk towards
them by any smooth positive rate at most one, and the members cut down to the new boxes.  Labels
and marks are restricted, so classes of marked tangles are kept.  The squeeze commutes with pulling
back and at rate one changes nothing, so a natural choice of rates does not change homotopy
classes.

## Main definitions

* `TangleGeneral.Higher.shrinkTimes`, `shrinkLast`: shrunk intervals.
* `TangleGeneral.Higher.squeeze`: the squeezed family.

## Main results

* `TangleGeneral.Higher.squeeze_spatial`, `squeeze_of_forall_eq_one`: naturality and rate one.
* `TangleGeneral.Higher.isMarkedAt_cutDown`: classes of marked tangles are kept.
* `TangleGeneral.Higher.isBowlFamily_squeeze`: so are families of bowls.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology Manifold

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart)
open TangleGeneral.Continuous (MarkCondition IsMarkedAt Plane markProj simplexMembers
  mem_union_stableTuple label_simplexMembers_of_mem label_simplexMembers_of_notMem)

variable {l m : ℕ}

/-- Intervals shrunk towards a moving point by a rate. -/
def shrinkTimes {K : ℕ} (I : IntSimplex K l) (p R : ExtSimplex l → ℝ)
    (hp : ExtSimplex.IsSmooth p) (hR : ExtSimplex.IsSmooth R) (hpos : ∀ s, 0 < R s) :
    IntSimplex K l where
  a j s := p s + R s * (I.a j s - p s)
  b j s := p s + R s * (I.b j s - p s)
  smooth_a j := hp.add (hR.mul ((I.smooth_a j).sub hp))
  smooth_b j := hp.add (hR.mul ((I.smooth_b j).sub hp))
  lt j s := by gcongr; exacts [hpos s, I.lt j s]
  a_mono i j hij s := by gcongr; exacts [(hpos s).le, I.a_mono i j hij s]
  b_mono i j hij s := by gcongr; exacts [(hpos s).le, I.b_mono i j hij s]

variable {d : ℕ} {K : Fin (d + 1) → ℕ}

/-- The intervals with those of the last direction shrunk. -/
def shrinkLast (I : ∀ i, IntSimplex (K i) l) (p R : ExtSimplex l → ℝ)
    (hp : ExtSimplex.IsSmooth p) (hR : ExtSimplex.IsSmooth R) (hpos : ∀ s, 0 < R s) :
    ∀ i, IntSimplex (K i) l :=
  Function.update I (Fin.last d) (shrinkTimes (I (Fin.last d)) p R hp hR hpos)

variable {I : ∀ i, IntSimplex (K i) l} {p R : ExtSimplex l → ℝ} {hp : ExtSimplex.IsSmooth p}
  {hR : ExtSimplex.IsSmooth R} {hpos : ∀ s, 0 < R s}

/-- The shrunk boxes lie in the boxes when the rate is at most one and the point in the span. -/
theorem boxFamily_shrinkLast_subset (hle : ∀ s, R s ≤ 1)
    (hspan : ∀ s, (I (Fin.last d)).a 0 s ≤ p s ∧ p s ≤ (I (Fin.last d)).b (Fin.last _) s) :
    boxFamily (shrinkLast I p R hp hR hpos) ⊆ boxFamily I := by
  intro q hq i
  have h := hq i
  rcases eq_or_ne i (Fin.last d) with rfl | hi
  · rw [shrinkLast, Function.update_self] at h
    obtain ⟨h₁, h₂⟩ := hspan q.2
    constructor
    · refine lt_of_le_of_lt ?_ h.1
      simp only [shrinkTimes]
      nlinarith [hle q.2]
    · refine h.2.trans_le ?_
      simp only [shrinkTimes]
      nlinarith [hle q.2]
  · rwa [shrinkLast, Function.update_of_ne hi] at h

variable {r n : ℕ}

/-- Families of bowls pull back. -/
theorem IsBowlFamily.spatial {σ : PBordSimplex 0 n (d + 1) K l}
    {c : ExtSimplex l → Fin (d + 1) → ℝ} (h : IsBowlFamily σ c) (f : Fin (m + 1) → Fin (l + 1)) :
    IsBowlFamily (σ.spatial f) fun s ↦ c (ExtSimplex.map f s) where
  smooth i := (h.smooth i).comp_map f
  mem s := h.mem (ExtSimplex.map f s)
  le x hx := h.le (Total.map f x) hx
  eq_of_horizontal x hx hh := h.eq_of_horizontal (Total.map f x) hx fun v hv ↦
    hh v ((σ.verticalSpace_spatial f x hx).ge hv)

/-- A set submersive to the simplex with a vertical vector which is not horizontal is submersive
to the simplex and the last coordinate. -/
theorem isSubmersiveOnAt_cutProj_last_of_simplexProj {M : Set (Total r (d + 1) l)}
    {x : Total r (d + 1) l}
    (h : IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r (d + 1) l)
      (simplexDirection l) x.toAmbient)
    {v : (Fin r → ℝ) × (Fin (d + 1) → ℝ)} (hv : v ∈ verticalSpace M x)
    (hv0 : v.2 (Fin.last d) ≠ 0) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (cutProj r (d + 1) l (Fin.last d))
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  obtain ⟨hxS, c, F, hc, hF, hmaps, honto⟩ := h
  refine ⟨hxS, c, F, hc, hF, fun e he ↦ ⟨trivial, hmaps e he⟩, fun w hw ↦ ?_⟩
  obtain ⟨e, he, hew⟩ := honto w.2 hw.2
  have hv' : ((v.1, v.2, 0) : Ambient r (d + 1) l) ∈
      tangentSpace (Total.toAmbient '' M) x.toAmbient := hv
  rw [tangentSpace_eq_ker hF hxS] at hv'
  let t := (w.1 ⟨Fin.last d, le_rfl⟩ - e.2.1 (Fin.last d)) / v.2 (Fin.last d)
  refine ⟨e + t • (v.1, v.2, 0), ?_, Prod.ext (funext fun j ↦ ?_) ?_⟩
  · rw [map_add, map_smul, he, show fderiv ℝ F x.toAmbient (v.1, v.2, 0) = 0 from hv', smul_zero,
      add_zero]
  · obtain rfl : j = ⟨Fin.last d, le_rfl⟩ := Subtype.ext (le_antisymm (Fin.le_last _) j.2)
    simp [cutProj, t, div_mul_cancel₀ _ hv0]
  · have : e.2.2 = w.2 := hew
    simp [cutProj, this]

/-- Where some vertical vector is not horizontal, the last coordinate is submersive. -/
theorem isSubmersiveOnAt_cutProj_last (σ : PBordSimplex r n (d + 1) K l)
    {x : Total r (d + 1) l} (hx : x ∈ σ.M) {v : (Fin r → ℝ) × (Fin (d + 1) → ℝ)}
    (hv : v ∈ verticalSpace σ.M x) (hv0 : v.2 (Fin.last d) ≠ 0) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj r (d + 1) l (Fin.last d))
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient :=
  isSubmersiveOnAt_cutProj_last_of_simplexProj (σ.submersion x hx) hv hv0

/-- **The cuts at shrunk intervals are submersive** in a family of bowls. -/
theorem IsBowlFamily.cut_shrinkLast {σ : PBordSimplex 0 n (d + 1) K l}
    {c : ExtSimplex l → Fin (d + 1) → ℝ} (h : IsBowlFamily σ c) (hR : ExtSimplex.IsSmooth R)
    (hpos : ∀ s, 0 < R s) (i : Fin (d + 1)) (j : Fin (K i + 1)) (x : Total 0 (d + 1) l)
    (hx : x ∈ σ.M)
    (h₁ : (shrinkLast σ.I _ R (h.smooth (Fin.last d)) hR hpos i).a j x.2.2 ≤ x.2.1 i)
    (h₂ : x.2.1 i ≤ (shrinkLast σ.I _ R (h.smooth (Fin.last d)) hR hpos i).b j x.2.2) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj 0 (d + 1) l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  rcases eq_or_ne i (Fin.last d) with rfl | hi
  · rw [shrinkLast, Function.update_self] at h₁ h₂
    by_contra hsub
    have hc : x.2.1 = c x.2.2 := h.eq_of_horizontal x hx fun v hv ↦
      by_contra fun hv0 ↦ hsub (isSubmersiveOnAt_cutProj_last σ hx hv hv0)
    simp only [shrinkTimes, hc] at h₁ h₂
    refine h.notMem_interval (h.mem x.2.2) (Fin.last d) (Or.inr le_rfl) j ⟨?_, ?_⟩
    · have : R x.2.2 * ((σ.I (Fin.last d)).a j x.2.2 - c x.2.2 (Fin.last d)) ≤ 0 := by linarith
      exact sub_nonpos.1 (nonpos_of_mul_nonpos_right this (hpos _))
    · have : 0 ≤ R x.2.2 * ((σ.I (Fin.last d)).b j x.2.2 - c x.2.2 (Fin.last d)) := by linarith
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this (hpos _))
  · rw [shrinkLast, Function.update_of_ne hi] at h₁ h₂
    exact σ.cut_submersive i j x hx h₁ h₂

section Labelled

variable {k n : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
  {K : Fin (k + (n + 1)) → ℕ} (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l)
  {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
  (h : IsBowlFamily (d := k + n) σ.toPBordSimplex c)
  (R : ExtSimplex l → ℝ) (hR : ExtSimplex.IsSmooth R) (hR' : ∀ s, R s ∈ Ioc (0 : ℝ) 1)

/-- The shrunk intervals of a family of bowls. -/
def squeezedIntervals : ∀ i, IntSimplex (K i) l :=
  shrinkLast (d := k + n) σ.I _ R (h.smooth (Fin.last (k + n))) hR fun s ↦ (hR' s).1

/-- **The squeeze**: a family of bowls with the intervals of the last direction shrunk towards the
lowest values by a rate, cut down to the new boxes. -/
def squeeze : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l :=
  σ.cutDown (squeezedIntervals σ h R hR hR')
    (boxFamily_shrinkLast_subset (d := k + n) (fun s ↦ (hR' s).2) fun s ↦
      ⟨(h.mem_box s (Fin.last (k + n))).1.le, (h.mem_box s (Fin.last (k + n))).2.le⟩)
    fun i j x hx _ h₁ h₂ ↦ h.cut_shrinkLast hR (fun s ↦ (hR' s).1) i j x hx h₁ h₂

/-- At rate one nothing changes. -/
theorem squeeze_of_forall_eq_one (h1 : ∀ s, R s = 1) : squeeze σ h R hR hR' = σ := by
  have hI : squeezedIntervals σ h R hR hR' = σ.I := by
    funext i
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
    · rw [squeezedIntervals, shrinkLast, Function.update_self]
      ext j s <;> simp [shrinkTimes, h1]
    · rw [squeezedIntervals, shrinkLast, Function.update_of_ne hi]
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI ?_) fun _ _ _ ↦ rfl
  show σ.M ∩ Prod.snd ⁻¹' boxFamily (squeezedIntervals σ h R hR hR') = σ.M
  rw [hI]
  exact inter_eq_left.2 fun x hx ↦ σ.subset_box x hx

/-- **The squeeze commutes with pulling back.** -/
theorem squeeze_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (squeeze σ h R hR hR').spatial f =
      squeeze (σ.spatial f) (h.spatial f) (R ∘ ExtSimplex.map f) (hR.comp_map f) fun _ ↦ hR' _ := by
  have hI : (fun i ↦ (squeezedIntervals σ h R hR hR' i).spatial f) =
      squeezedIntervals (σ.spatial f) (h.spatial f) (R ∘ ExtSimplex.map f) (hR.comp_map f)
        fun _ ↦ hR' _ := by
    funext i
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
    · simp only [squeezedIntervals, shrinkLast, Function.update_self]
      ext j s <;> rfl
    · simp only [squeezedIntervals, shrinkLast, Function.update_of_ne hi]
      rfl
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI ?_) fun _ _ _ ↦ rfl
  show Total.map f ⁻¹' (σ.M ∩ Prod.snd ⁻¹' boxFamily _) = _ ∩ _
  rw [← hI]
  rfl

/-- The squeezed family is again a family of bowls about the same centres. -/
theorem isBowlFamily_squeeze :
    IsBowlFamily (d := k + n) (squeeze σ h R hR hR').toPBordSimplex c where
  smooth := h.smooth
  mem s := ⟨h.mem s, fun i ↦ by
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
    · obtain ⟨h₁, h₂⟩ := h.mem_box s (Fin.last (k + n))
      have := (hR' s).1
      simp only [squeezedIntervals, shrinkLast, Function.update_self, shrinkTimes]
      constructor <;> nlinarith
    · simp only [squeezedIntervals, shrinkLast, Function.update_of_ne hi]
      exact h.mem_box s i⟩
  le x hx := h.le x hx.1
  eq_of_horizontal x hx hh := h.eq_of_horizontal x hx.1 fun v hv ↦ hh v <| by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 0 (squeezedIntervals σ h R hR hR')
    show ((v.1, v.2, 0) : Ambient 0 _ l) ∈ tangentSpace
      (Total.toAmbient '' (σ.M ∩ Prod.snd ⁻¹' boxFamily (squeezedIntervals σ h R hR hR'))) _
    rw [Total.image_inter_box σ.M _ hW, tangentSpace_inter_of_isOpen hWo ((hW x).2 hx.2)]
    exact hv

end Labelled

/-- **Cutting down keeps classes of marked tangles.** -/
theorem isMarkedAt_cutDown {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
    {π : C(X, Plane k n)} {G : MarkCondition k n V} {K K' : Fin (k + n) → ℕ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π V)) K l) (J : ∀ i, IntSimplex (K' i) l)
    (hJ : boxFamily J ⊆ boxFamily σ.I)
    (hcut : ∀ i j, ∀ x ∈ σ.M, x.2 ∈ boxFamily J → (J i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (J i).b j x.2.2 →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj 0 (k + n) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient)
    {s : ExtSimplex l} (hσ : IsMarkedAt G (simplexMembers σ s)) :
    IsMarkedAt G (simplexMembers (σ.cutDown J hJ hcut) s) := by
  intro e z hz
  by_cases he : e ∈ (simplexMembers (σ.cutDown J hJ hcut) s).base.union
  · obtain ⟨he₀, heF⟩ := mem_union_stableTuple.1 he
    have he' : e ∈ (simplexMembers σ s).base.union := mem_union_stableTuple.2 ⟨he₀, heF.1⟩
    rw [label_simplexMembers_of_mem _ he] at hz
    refine G.good_congr ?_ (hσ e z ((label_simplexMembers_of_mem σ he').trans hz))
    filter_upwards [((isOpen_setOf_mem_boxFamily 0 J s).preimage
      (TangleGeneral.Continuous.toEuclid (k + n)).continuous).mem_nhds heF.2] with y hy
    exact ⟨fun h ↦ mem_union_stableTuple.2 ⟨(mem_union_stableTuple.1 h).1,
        (mem_union_stableTuple.1 h).2, hy⟩,
      fun h ↦ mem_union_stableTuple.2 ⟨(mem_union_stableTuple.1 h).1,
        (mem_union_stableTuple.1 h).2.1⟩⟩
  · rw [label_simplexMembers_of_notMem _ he] at hz
    exact absurd hz (Option.some_ne_none z).symm

end TangleGeneral.Higher
