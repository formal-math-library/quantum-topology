/-
The folds in the planes of two pairs of discs of a surface.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.CappedMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Fold
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Regular

/-!
# Folding the cylinder over a surface

In planes about the discs of two pairs of circles the fold and the fold turned over carry the
cylinder `[0, 2]` over a capped surface onto the part which avoids the open caps of the first pair
below the height `1` and those of the second above.  The corresponding points of the two bottom
caps of the first pair go onto those points of that part which two gluings, one below and one
above the height `1`, make equal, and so do those of the top caps of the second pair.

## Main definitions

* `BordismPresentation.ModularFunctor.Corresponds S a b x y`.
* `BordismPresentation.ModularFunctor.turnedFold`: the fold turned over.
* `BordismPresentation.ModularFunctor.foldSurface D a c b d`: the folds in the planes `D`.
* `BordismPresentation.ModularFunctor.SeamRelated`: the identifications of the folded cylinder.

## Main results

* `BordismPresentation.ModularFunctor.bijOn_foldSurface`, `continuous_foldSurface`.
* `BordismPresentation.ModularFunctor.seamRelated_foldSurface_iff`.
-/

open BordismB BordismB.ParametrizedSurface Metric Set Function Filter Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The points `x` and `y` lie in the closed discs of `a` and `b`, in some order, and
correspond. -/
def Corresponds (S : ParametrizedSurface) (a b : S.index) (x y : S.surface.carrier) : Prop :=
  ∃ z ∈ closedBall (0 : ℂ) 1, x = S.disc a z ∧ y = S.disc b (seamReflection z) ∨
    x = S.disc b (seamReflection z) ∧ y = S.disc a z

theorem Corresponds.symm {S : ParametrizedSurface} {a b : S.index} {x y : S.surface.carrier}
    (h : Corresponds S a b x y) : Corresponds S a b y x := by
  obtain ⟨z, hz, h⟩ := h
  exact ⟨z, hz, h.symm.imp And.symm And.symm⟩

/-- The fold turned over at the height `1`. -/
def turnedFold (p : ℂ × ℝ) : ℂ × ℝ :=
  ((foldCap (p.1, 2 - p.2)).1, 2 - (foldCap (p.1, 2 - p.2)).2)

theorem continuous_turnedFold : Continuous turnedFold := by
  have h : Continuous fun p : ℂ × ℝ => foldCap (p.1, 2 - p.2) :=
    continuous_foldCap.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  exact h.fst.prodMk (continuous_const.sub h.snd)

/-- The turned fold takes the cylinder onto the part off the cap above the height `1`. -/
theorem bijOn_turnedFold :
    BijOn turnedFold (univ ×ˢ Icc (0 : ℝ) 2)
      {w | w.2 ∈ Icc (0 : ℝ) 2 ∧ (w.2 ≤ 1 ∨ 1 ≤ ‖w.1‖)} := by
  set f : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, 2 - p.2)
  have hf : Involutive f := fun p => by simp [f]
  have h1 : BijOn f (univ ×ˢ Icc (0 : ℝ) 2) (univ ×ˢ Icc 0 2) :=
    ⟨fun p hp => ⟨trivial, by linarith [hp.2.2], by linarith [hp.2.1]⟩, hf.injective.injOn,
      fun p hp => ⟨f p, ⟨trivial, by linarith [hp.2.2], by linarith [hp.2.1]⟩, hf p⟩⟩
  have h2 : BijOn f {w | w.2 ∈ Icc (0 : ℝ) 2 ∧ (1 ≤ w.2 ∨ 1 ≤ ‖w.1‖)}
      {w | w.2 ∈ Icc (0 : ℝ) 2 ∧ (w.2 ≤ 1 ∨ 1 ≤ ‖w.1‖)} := by
    refine ⟨fun p hp => ?_, hf.injective.injOn, fun p hp => ⟨f p, ?_, hf p⟩⟩ <;>
      obtain ⟨⟨h0, h2⟩, h⟩ := hp <;>
      exact ⟨⟨by show 0 ≤ 2 - p.2; linarith, by show 2 - p.2 ≤ 2; linarith⟩,
        h.imp_left fun h => by show _ ≤ _; linarith⟩
  exact h2.comp (bijOn_foldCap.comp h1)

open Classical in
/-- The change of the coordinates in the plane of the disc of `i`. -/
def foldAt {ι : Type*} (a c b d i : ι) : ℂ × ℝ → ℂ × ℝ :=
  if i = a ∨ i = c then foldCap else if i = b ∨ i = d then turnedFold else id

section Family

variable {X ι : Type*} [TopologicalSpace X] {D : ι → ℂ → X}

/-- The folds in the planes `D`, the identity elsewhere. -/
def foldSurface (D : ι → ℂ → X) (a c b d : ι) (p : X × ℝ) : X × ℝ :=
  extend (fun q : (Σ _ : ι, ℂ) × ℝ => (D q.1.1 q.1.2, q.2))
    (fun q => (D q.1.1 (foldAt a c b d q.1.1 (q.1.2, q.2)).1,
      (foldAt a c b d q.1.1 (q.1.2, q.2)).2)) id p

variable (hD : ∀ i, IsOpenEmbedding (D i))
  (hdisj : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) {a c b d : ι}

omit [TopologicalSpace X] in
include hdisj in
/-- Disjoint planes with injective maps determine the plane and the point. -/
theorem eq_of_plane_eq {i j : ι} {z w : ℂ} (hinj : Injective (D i)) (h : D i z = D j w) :
    i = j ∧ z = w := by
  obtain rfl : i = j := by
    by_contra hij
    exact (hdisj hij).ne_of_mem (mem_range_self z) (mem_range_self w) h
  exact ⟨rfl, hinj h⟩

include hD hdisj

/-- In a plane it is the change of coordinates. -/
theorem foldSurface_apply (i : ι) (z : ℂ) (s : ℝ) :
    foldSurface D a c b d (D i z, s) =
      (D i (foldAt a c b d i (z, s)).1, (foldAt a c b d i (z, s)).2) := by
  refine Injective.extend_apply ?_ (fun q : (Σ _ : ι, ℂ) × ℝ =>
    (D q.1.1 (foldAt a c b d q.1.1 (q.1.2, q.2)).1, (foldAt a c b d q.1.1 (q.1.2, q.2)).2))
    id ((⟨i, z⟩, s))
  rintro ⟨⟨i, z⟩, s⟩ ⟨⟨j, w⟩, u⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨rfl, rfl⟩ := eq_of_plane_eq hdisj (hD i).injective h1
  exact Prod.ext rfl h2

omit [TopologicalSpace X] hD hdisj in
/-- Off the planes it is the identity. -/
theorem foldSurface_of_notMem {p : X × ℝ} (h : ∀ i, p.1 ∉ range (D i)) :
    foldSurface D a c b d p = p :=
  extend_apply' _ _ _ fun ⟨q, hq⟩ => h q.1.1 ⟨q.1.2, congrArg Prod.fst hq⟩

/-- Far out in a plane it is the identity. -/
theorem foldSurface_of_two_le (i : ι) {z : ℂ} (hz : 2 ≤ ‖z‖) (s : ℝ) :
    foldSurface D a c b d (D i z, s) = (D i z, s) := by
  rw [foldSurface_apply hD hdisj]
  unfold foldAt
  split_ifs with h1 h2
  · rw [foldCap_of_two_le (by exact hz)]
  · simp [turnedFold, foldCap_of_two_le (p := (z, 2 - s)) hz]
  · rfl

/-- It is continuous. -/
theorem continuous_foldSurface [Finite ι] [T2Space X] : Continuous (foldSurface D a c b d) := by
  refine continuous_iff_continuousAt.2 fun ⟨x, s⟩ => ?_
  by_cases hx : ∃ i, x ∈ range (D i)
  · obtain ⟨i, z, rfl⟩ := hx
    refine (((hD i).prodMap (IsOpenEmbedding.id (X := ℝ))).continuousAt_iff (x := (z, s))).1 ?_
    have e : foldSurface D a c b d ∘ Prod.map (D i) id =
        fun p : ℂ × ℝ => (D i (foldAt a c b d i p).1, (foldAt a c b d i p).2) :=
      funext fun p => foldSurface_apply hD hdisj i p.1 p.2
    have hc : Continuous (foldAt a c b d i) := by
      unfold foldAt
      split_ifs
      exacts [continuous_foldCap, continuous_turnedFold, continuous_id]
    rw [e]
    exact (((hD i).continuous.comp hc.fst).prodMk hc.snd).continuousAt
  · have hP : IsClosed (⋃ i, D i '' closedBall (0 : ℂ) 2) :=
      isClosed_iUnion_of_finite fun i =>
        ((isCompact_closedBall _ _).image (hD i).continuous).isClosed
    refine continuousAt_id.congr (eventually_of_mem ((hP.isOpen_compl.prod isOpen_univ).mem_nhds
      ⟨fun h => ?_, trivial⟩) fun p hp => ?_)
    · obtain ⟨i, z, -, h⟩ := mem_iUnion.1 h
      exact hx ⟨i, z, h⟩
    · by_cases hy : ∃ i, p.1 ∈ range (D i)
      · obtain ⟨i, z, hz⟩ := hy
        obtain ⟨y, u⟩ := p
        obtain rfl : D i z = y := hz
        refine (foldSurface_of_two_le hD hdisj i (not_lt.1 fun hlt => hp.1 ?_) u).symm
        exact mem_iUnion.2 ⟨i, z, mem_closedBall_zero_iff.2 hlt.le, rfl⟩
      · exact (foldSurface_of_notMem (not_exists.1 hy)).symm

/-- Where a folded point of a plane comes from. -/
theorem exists_of_foldSurface_eq {p : X × ℝ} {i : ι} {w : ℂ} {t : ℝ}
    (h : foldSurface D a c b d p = (D i w, t)) :
    ∃ z, p.1 = D i z ∧ foldAt a c b d i (z, p.2) = (w, t) := by
  by_cases hp : ∃ j, p.1 ∈ range (D j)
  · obtain ⟨j, z, hz⟩ := hp
    obtain ⟨x, s⟩ := p
    obtain rfl : D j z = x := hz
    rw [foldSurface_apply hD hdisj] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨rfl, e⟩ := eq_of_plane_eq hdisj (hD j).injective h1
    exact ⟨z, rfl, Prod.ext e h2⟩
  · rw [foldSurface_of_notMem (not_exists.1 hp)] at h
    exact absurd ⟨i, w, (congrArg Prod.fst h).symm⟩ hp

end Family

variable {S : ParametrizedSurface} {a c b d : S.index}

/-- The folded cylinder: below the height `1` off the open caps of `a`, `c` and above it off those
of `b`, `d`. -/
def foldedCylinder (S : ParametrizedSurface) (a c b d : S.index) :
    Set (S.surface.carrier × ℝ) :=
  {p | p.2 ∈ Icc (0 : ℝ) 2 ∧ (p.2 < 1 → p.1 ∈ pairBody S a c) ∧
    (1 < p.2 → p.1 ∈ pairBody S b d)}

variable {D : S.index → ℂ → S.surface.carrier} (hD : ∀ i, IsOpenEmbedding (D i))
  (hDe : ∀ i, EqOn (D i) (S.disc i) (closedBall 0 1))
  (hdisj : Pairwise fun i j => Disjoint (range (D i)) (range (D j)))

include hD hDe hdisj

/-- A point of a plane is in the open cap of a circle when it is that one and near its centre. -/
theorem plane_mem_disc_image_ball_iff {i j : S.index} {z : ℂ} :
    D i z ∈ S.disc j '' ball 0 1 ↔ i = j ∧ ‖z‖ < 1 := by
  constructor
  · rintro ⟨w, hw, e⟩
    rw [← hDe j (ball_subset_closedBall hw)] at e
    obtain ⟨rfl, rfl⟩ := eq_of_plane_eq hdisj (hD j).injective e
    exact ⟨rfl, mem_ball_zero_iff.1 hw⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨z, mem_ball_zero_iff.2 hz, (hDe i (mem_closedBall_zero_iff.2 hz.le)).symm⟩

/-- **The folds take the cylinder onto the folded cylinder.** -/
theorem bijOn_foldSurface (hba : b ≠ a) (hbc : b ≠ c) (hda : d ≠ a)
    (hdc : d ≠ c) :
    BijOn (foldSurface D a c b d) (univ ×ˢ Icc (0 : ℝ) 2) (foldedCylinder S a c b d) := by
  classical
  have hmem : ∀ i z t, ((D i z, t) ∈ foldedCylinder S a c b d ↔ t ∈ Icc (0 : ℝ) 2 ∧
      (i = a ∨ i = c → 1 ≤ t ∨ 1 ≤ ‖z‖) ∧ (i = b ∨ i = d → t ≤ 1 ∨ 1 ≤ ‖z‖)) := fun i z t => by
    simp only [foldedCylinder, mem_ofPred_eq, pairBody, mem_compl_iff, mem_union,
      plane_mem_disc_image_ball_iff hD hDe hdisj]
    refine and_congr_right fun _ => and_congr ?_ ?_ <;>
    · constructor
      · intro h hi
        by_contra hn
        rw [not_or, not_le, not_le] at hn
        exact h hn.1 (hi.imp (⟨·, hn.2⟩) (⟨·, hn.2⟩))
      · intro h h1 hi
        rcases hi with ⟨hi, h2⟩ | ⟨hi, h2⟩
        · exact (h (Or.inl hi)).elim h1.not_ge h2.not_ge
        · exact (h (Or.inr hi)).elim h1.not_ge h2.not_ge
  have hset : ∀ i, BijOn (foldAt a c b d i) (univ ×ˢ Icc (0 : ℝ) 2)
      {w | w.2 ∈ Icc (0 : ℝ) 2 ∧ (i = a ∨ i = c → 1 ≤ w.2 ∨ 1 ≤ ‖w.1‖) ∧
        (i = b ∨ i = d → w.2 ≤ 1 ∨ 1 ≤ ‖w.1‖)} := fun i => by
    unfold foldAt
    split_ifs with h1 h2
    · have : ¬ (i = b ∨ i = d) := by rintro (rfl | rfl) <;> rcases h1 with h | h <;> contradiction
      simpa [h1, this] using bijOn_foldCap
    · simpa [h1, h2] using bijOn_turnedFold
    · refine ⟨fun p hp => ⟨hp.2, fun h => absurd h h1, fun h => absurd h h2⟩,
        injective_id.injOn, fun p hp => ⟨p, ⟨trivial, hp.1⟩, rfl⟩⟩
  have hoff : ∀ p : S.surface.carrier × ℝ, (∀ i, p.1 ∉ range (D i)) →
      p.2 ∈ Icc (0 : ℝ) 2 → p ∈ foldedCylinder S a c b d := fun p hp ht => by
    have : ∀ j, p.1 ∉ S.disc j '' ball 0 1 := fun j ⟨w, hw, e⟩ =>
      hp j ⟨w, (hDe j (ball_subset_closedBall hw)).trans e⟩
    exact ⟨ht, fun _ h => h.elim (this a) (this c), fun _ h => h.elim (this b) (this d)⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, s⟩ hs
    by_cases hx : ∃ i, x ∈ range (D i)
    · obtain ⟨i, z, rfl⟩ := hx
      rw [foldSurface_apply hD hdisj, hmem]
      exact (hset i).mapsTo (show (z, s) ∈ univ ×ˢ Icc (0 : ℝ) 2 from ⟨trivial, hs.2⟩)
    · rw [foldSurface_of_notMem (by exact not_exists.1 hx)]
      exact hoff _ (not_exists.1 hx) hs.2
  · rintro p hp q hq h
    by_cases hx : ∃ i, (foldSurface D a c b d p).1 ∈ range (D i)
    · obtain ⟨i, w, hw⟩ := hx
      have e : foldSurface D a c b d p = (D i w, (foldSurface D a c b d p).2) :=
        Prod.ext hw.symm rfl
      obtain ⟨z, hz, ez⟩ := exists_of_foldSurface_eq hD hdisj e
      obtain ⟨z', hz', ez'⟩ := exists_of_foldSurface_eq hD hdisj (h.symm.trans e)
      have := (hset i).injOn (show (z, p.2) ∈ univ ×ˢ Icc (0 : ℝ) 2 from ⟨trivial, hp.2⟩)
        (show (z', q.2) ∈ univ ×ˢ Icc (0 : ℝ) 2 from ⟨trivial, hq.2⟩) (ez.trans ez'.symm)
      exact Prod.ext (hz.trans ((congrArg (D i) (Prod.ext_iff.1 this).1).trans hz'.symm))
        (Prod.ext_iff.1 this).2
    · have aux : ∀ p, (∀ i, (foldSurface D a c b d p).1 ∉ range (D i)) →
          foldSurface D a c b d p = p := fun p hp => foldSurface_of_notMem fun i ⟨z, hz⟩ =>
        hp i ⟨(foldAt a c b d i (z, p.2)).1,
          (congrArg Prod.fst ((congrArg (foldSurface D a c b d)
            (show p = (D i z, p.2) from Prod.ext hz.symm rfl)).trans
              (foldSurface_apply hD hdisj i z p.2))).symm⟩
      exact (aux p (not_exists.1 hx)).symm.trans (h.trans (aux q (h ▸ not_exists.1 hx)))
  · rintro ⟨x, t⟩ hxt
    by_cases hx : ∃ i, x ∈ range (D i)
    · obtain ⟨i, w, rfl⟩ := hx
      obtain ⟨⟨z, s⟩, hzs, e⟩ := (hset i).surjOn (show (w, t) ∈ _ from (hmem i w t).1 hxt)
      exact ⟨(D i z, s), ⟨trivial, hzs.2⟩, by rw [foldSurface_apply hD hdisj, e]⟩
    · exact ⟨(x, t), ⟨trivial, hxt.1⟩, foldSurface_of_notMem (by exact not_exists.1 hx)⟩

omit hD hDe hdisj in
/-- The identifications of the folded cylinder: equal heights and corresponding points, on the
circles of `a`, `c` up to the height `1`, of `b`, `d` from it on, and at it in the closed caps. -/
def SeamRelated (a c b d : S.index) (p p' : S.surface.carrier × ℝ) : Prop :=
  p = p' ∨ p.2 = p'.2 ∧ ((p.2 ≤ 1 ∧ (S.Seam a c p.1 p'.1 ∨ S.Seam a c p'.1 p.1)) ∨
    (1 ≤ p.2 ∧ (S.Seam b d p.1 p'.1 ∨ S.Seam b d p'.1 p.1)) ∨
      (p.2 = 1 ∧ (Corresponds S a c p.1 p'.1 ∨ Corresponds S b d p.1 p'.1)))

omit hD hDe hdisj in
/-- Corresponding points are images of corresponding parameters. -/
theorem Corresponds.exists_pair {a c : S.index} {x y : S.surface.carrier}
    (h : Corresponds S a c x y) : ∃ i j z, z ∈ closedBall (0 : ℂ) 1 ∧
      (i = a ∧ j = c ∨ i = c ∧ j = a) ∧ x = S.disc i z ∧ y = S.disc j (seamReflection z) := by
  obtain ⟨z, hz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨a, c, z, hz, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
  · refine ⟨c, a, seamReflection z, by simpa [norm_seamReflection] using hz, Or.inr ⟨rfl, rfl⟩,
      h1, h2.trans (congrArg _ ?_)⟩
    simp [seamReflection]

omit hD hDe hdisj in
/-- Corresponding parameters give corresponding points. -/
theorem corresponds_of_pair {a c i j : S.index} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hij : i = a ∧ j = c ∨ i = c ∧ j = a) :
    Corresponds S a c (S.disc i z) (S.disc j (seamReflection z)) := by
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨z, hz, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨seamReflection z, by simpa [norm_seamReflection] using hz,
      Or.inr ⟨by simp [seamReflection], rfl⟩⟩

omit hD hDe hdisj in
/-- On the circles the corresponding points are those of the seam. -/
theorem corresponds_iff_seam {a c : S.index} {i : S.index} {z : ℂ} (hz : ‖z‖ = 1)
    {y : S.surface.carrier} :
    (S.Seam a c (S.disc i z) y ∨ S.Seam a c y (S.disc i z)) ↔
      Corresponds S a c (S.disc i z) y := by
  constructor
  · rintro (⟨w, hw, h1, h2⟩ | ⟨w, hw, h1, h2⟩)
    · exact ⟨w, sphere_subset_closedBall hw, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨w, sphere_subset_closedBall hw, Or.inr ⟨h2, h1⟩⟩
  · rintro ⟨w, hw, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨-, rfl⟩ := disc_eq_disc_imp (mem_closedBall_zero_iff.2 hz.le) hw h1
      exact Or.inl ⟨z, mem_sphere_zero_iff_norm.2 hz, h1, h2⟩
    · obtain ⟨-, e⟩ := disc_eq_disc_imp (mem_closedBall_zero_iff.2 hz.le)
        (by simpa [norm_seamReflection] using hw) h1
      refine Or.inr ⟨w, mem_sphere_zero_iff_norm.2 ?_, h2, h1⟩
      rw [← norm_seamReflection, ← e, hz]

/-- The reflection as a linear isometry. -/
def seamIsometry : ℂ →ₗᵢ[ℝ] ℂ :=
  (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)).toLinearIsometry

omit hD hDe hdisj in
/-- The change of coordinates in a plane commutes with the reflection. -/
theorem foldAt_seamReflection {ι : Type*} (a c b d : ι) {i j : ι}
    (hij : foldAt a c b d i = foldAt a c b d j) (z : ℂ) (s : ℝ) :
    foldAt a c b d j (seamReflection z, s) =
      (seamReflection (foldAt a c b d i (z, s)).1, (foldAt a c b d i (z, s)).2) := by
  rw [← hij]
  unfold foldAt
  split_ifs
  · exact foldCap_equivariant seamIsometry (z, s)
  · have h := foldCap_equivariant seamIsometry (z, 2 - s)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun w : ℂ × ℝ => 2 - w.2) h
    exact Prod.ext h1 h2
  · rfl

/-- A folded point of a plane is related to the reflected one exactly from the bottom or top cap. -/
theorem seamRelated_plane (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d) {i j : S.index}
    (hij : i = a ∧ j = c ∨ i = c ∧ j = a ∨ i = b ∧ j = d ∨ i = d ∧ j = b) {z : ℂ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) (hz : ‖z‖ ≤ 1)
    (he : i = a ∨ i = c → s = 0) (he' : i = b ∨ i = d → s = 2) :
    SeamRelated a c b d (foldSurface D a c b d (D i z, s))
      (foldSurface D a c b d (D j (seamReflection z), s)) := by
  have hfij : foldAt a c b d i = foldAt a c b d j := by
    unfold foldAt
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [hab.symm, had.symm, hcb.symm, hcd.symm, or_true, true_or,
        or_self, if_true, if_false]
  rw [foldSurface_apply hD hdisj, foldSurface_apply hD hdisj,
    foldAt_seamReflection a c b d hfij]
  set w := foldAt a c b d i (z, s) with hw
  have hwall : (i = a ∨ i = c → (‖w.1‖ = 1 ∧ w.2 ≤ 1 ∨ ‖w.1‖ ≤ 1 ∧ w.2 = 1)) ∧
      (i = b ∨ i = d → (‖w.1‖ = 1 ∧ 1 ≤ w.2 ∨ ‖w.1‖ ≤ 1 ∧ w.2 = 1)) := by
    constructor <;> intro hi
    · rw [hw, foldAt, if_pos hi, foldCap_mem_wall_iff (p := (z, s)) hs]
      exact ⟨he hi, hz⟩
    · have hi' : ¬ (i = a ∨ i = c) := by
        rintro (rfl | rfl) <;> rcases hi with h | h <;> contradiction
      rw [hw, foldAt, if_neg hi', if_pos hi]
      refine ((foldCap_mem_wall_iff (p := (z, 2 - s))
        ⟨by show 0 ≤ 2 - s; linarith [hs.2], by show 2 - s ≤ 2; linarith [hs.1]⟩).2
        ⟨by show 2 - s = 0; linarith [he' hi], hz⟩).imp ?_ ?_
      · exact And.imp_right fun h => by show 1 ≤ 2 - _; linarith
      · exact And.imp_right fun h => by show 2 - _ = 1; linarith
  refine Or.inr ⟨rfl, ?_⟩
  have hj : ∀ {k : S.index} {v : ℂ}, ‖v‖ ≤ 1 → D k v = S.disc k v := fun {k v} h =>
    hDe k (mem_closedBall_zero_iff.2 h)
  rcases or_assoc.2 hij with h | h
  · have hi : i = a ∨ i = c := h.imp And.left And.left
    rcases hwall.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hj h1.le, hj (norm_seamReflection w.1 ▸ h1.le)]
      exact Or.inl ⟨h2, (corresponds_iff_seam h1).2
        (corresponds_of_pair (mem_closedBall_zero_iff.2 h1.le) h)⟩
    · rw [hj h1, hj (norm_seamReflection w.1 ▸ h1)]
      exact Or.inr (Or.inr ⟨h2, Or.inl (corresponds_of_pair (mem_closedBall_zero_iff.2 h1) h)⟩)
  · have hi : i = b ∨ i = d := h.imp And.left And.left
    rcases hwall.2 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hj h1.le, hj (norm_seamReflection w.1 ▸ h1.le)]
      exact Or.inr (Or.inl ⟨h2, (corresponds_iff_seam h1).2
        (corresponds_of_pair (mem_closedBall_zero_iff.2 h1.le) h)⟩)
    · rw [hj h1, hj (norm_seamReflection w.1 ▸ h1)]
      exact Or.inr (Or.inr ⟨h2, Or.inr (corresponds_of_pair (mem_closedBall_zero_iff.2 h1) h)⟩)

/-- **What the folds make related.**  Two points of the cylinder go to related points exactly when
they are equal or corresponding points of the bottom caps of `a`, `c` or of the top caps of
`b`, `d`. -/
theorem seamRelated_foldSurface_iff (hba : b ≠ a) (hbc : b ≠ c) (hda : d ≠ a) (hdc : d ≠ c)
    {p p' : S.surface.carrier × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 2) (hp' : p'.2 ∈ Icc (0 : ℝ) 2) :
    SeamRelated a c b d (foldSurface D a c b d p) (foldSurface D a c b d p') ↔
      p = p' ∨ p.2 = 0 ∧ p'.2 = 0 ∧ Corresponds S a c p.1 p'.1 ∨
        p.2 = 2 ∧ p'.2 = 2 ∧ Corresponds S b d p.1 p'.1 := by
  have hinj := (bijOn_foldSurface hD hDe hdisj hba hbc hda hdc).injOn
  constructor
  · intro h
    rcases h with h | ⟨ht, h⟩
    · exact Or.inl (hinj ⟨trivial, hp⟩ ⟨trivial, hp'⟩ h)
    -- the first point is in the wall over one of the four circles
    obtain ⟨i, j, w, hw, hij, hx, hy, hwall⟩ : ∃ i j w, ‖w‖ ≤ 1 ∧
        ((i = a ∧ j = c ∨ i = c ∧ j = a) ∨ (i = b ∧ j = d ∨ i = d ∧ j = b)) ∧
        (foldSurface D a c b d p).1 = D i w ∧
        (foldSurface D a c b d p').1 = D j (seamReflection w) ∧
        (i = a ∨ i = c → ‖w‖ = 1 ∧ (foldSurface D a c b d p).2 ≤ 1 ∨
          (foldSurface D a c b d p).2 = 1) ∧
        (i = b ∨ i = d → ‖w‖ = 1 ∧ 1 ≤ (foldSurface D a c b d p).2 ∨
          (foldSurface D a c b d p).2 = 1) := by
      have hback : ∀ {a' c' : S.index} {x y : S.surface.carrier}, Corresponds S a' c' x y →
          ∃ i j w, ‖w‖ ≤ 1 ∧ (i = a' ∧ j = c' ∨ i = c' ∧ j = a') ∧ x = D i w ∧
            y = D j (seamReflection w) ∧ x = S.disc i w := by
        intro a' c' x y h
        obtain ⟨i, j, z, hz, hij, h1, h2⟩ := h.exists_pair
        exact ⟨i, j, z, mem_closedBall_zero_iff.1 hz, hij, h1.trans (hDe i hz).symm,
          h2.trans (hDe j (by simpa [norm_seamReflection] using hz)).symm, h1⟩
      have hseam : ∀ {a' c' : S.index} {x y : S.surface.carrier},
          (S.Seam a' c' x y ∨ S.Seam a' c' y x) → Corresponds S a' c' x y ∧
            ∀ {i w}, ‖w‖ ≤ 1 → x = S.disc i w → ‖w‖ = 1 := by
        rintro a' c' x y (⟨v, hv, h1, h2⟩ | ⟨v, hv, h1, h2⟩)
        · refine ⟨⟨v, sphere_subset_closedBall hv, Or.inl ⟨h1, h2⟩⟩, fun {i w} hw e => ?_⟩
          obtain ⟨-, rfl⟩ := disc_eq_disc_imp (mem_closedBall_zero_iff.2 hw)
            (sphere_subset_closedBall hv) (e.symm.trans h1)
          exact mem_sphere_zero_iff_norm.1 hv
        · refine ⟨⟨v, sphere_subset_closedBall hv, Or.inr ⟨h2, h1⟩⟩, fun {i w} hw e => ?_⟩
          obtain ⟨-, rfl⟩ := disc_eq_disc_imp (mem_closedBall_zero_iff.2 hw)
            (by simpa [norm_seamReflection] using sphere_subset_closedBall hv) (e.symm.trans h2)
          simpa using mem_sphere_zero_iff_norm.1 hv
      have hno : ∀ {i : S.index}, (i = a ∨ i = c) → (i = b ∨ i = d) → False := by
        rintro i (rfl | rfl) (h | h)
        exacts [hba h.symm, hda h.symm, hbc h.symm, hdc h.symm]
      rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h | h⟩
      · obtain ⟨hc', hs⟩ := hseam h
        obtain ⟨i, j, w, hw, hij, hx, hy, hd⟩ := hback hc'
        exact ⟨i, j, w, hw, Or.inl hij, hx, hy, fun _ => Or.inl ⟨hs hw hd, h1⟩,
          fun hi => (hno (hij.imp And.left And.left) hi).elim⟩
      · obtain ⟨hc', hs⟩ := hseam h
        obtain ⟨i, j, w, hw, hij, hx, hy, hd⟩ := hback hc'
        exact ⟨i, j, w, hw, Or.inr hij, hx, hy, fun hi => (hno hi (hij.imp And.left And.left)).elim,
          fun _ => Or.inl ⟨hs hw hd, h1⟩⟩
      · obtain ⟨i, j, w, hw, hij, hx, hy, -⟩ := hback h
        exact ⟨i, j, w, hw, Or.inl hij, hx, hy, fun _ => Or.inr h1, fun _ => Or.inr h1⟩
      · obtain ⟨i, j, w, hw, hij, hx, hy, -⟩ := hback h
        exact ⟨i, j, w, hw, Or.inr hij, hx, hy, fun _ => Or.inr h1, fun _ => Or.inr h1⟩
    -- so it comes from the bottom or the top cap
    obtain ⟨z, hz, ez⟩ := exists_of_foldSurface_eq hD hdisj
      (show foldSurface D a c b d p = (D i w, (foldSurface D a c b d p).2) from Prod.ext hx rfl)
    have hnorm : ∀ {v : ℂ × ℝ}, v.1 = w → ‖v.1‖ ≤ 1 := fun {v} h => h.symm ▸ hw
    rcases hij with hij | hij
    · have hi : i = a ∨ i = c := hij.imp And.left And.left
      rw [foldAt, if_pos hi] at ez
      obtain ⟨h0, hz1⟩ : p.2 = 0 ∧ ‖z‖ ≤ 1 := by
        rw [← foldCap_mem_wall_iff (p := (z, p.2)) hp, ez]
        exact (hwall.1 hi).imp id fun h => ⟨hw, h⟩
      have hrel : foldSurface D a c b d (D j (seamReflection z), p.2) =
          foldSurface D a c b d p' := by
        rw [foldSurface_apply hD hdisj]
        refine Prod.ext ?_ ?_
        · rw [hy, foldAt, if_pos (show j = a ∨ j = c by tauto)]
          exact congrArg (D j)
            ((congrArg Prod.fst (foldCap_equivariant seamIsometry (z, p.2))).trans
            (congrArg (fun v : ℂ × ℝ => seamIsometry v.1) ez))
        · rw [← ht, foldAt, if_pos (show j = a ∨ j = c by tauto)]
          exact (congrArg Prod.snd (foldCap_equivariant seamIsometry (z, p.2))).trans
            (congrArg Prod.snd ez)
      obtain rfl := hinj (x₁ := (D j (seamReflection z), p.2)) ⟨trivial, hp⟩ ⟨trivial, hp'⟩ hrel
      refine Or.inr (Or.inl ⟨h0, h0, ?_⟩)
      rw [hz]
      show Corresponds S a c (D i z) (D j (seamReflection z))
      rw [hDe i (mem_closedBall_zero_iff.2 hz1),
        hDe j (mem_closedBall_zero_iff.2 ((norm_seamReflection z).trans_le hz1))]
      exact corresponds_of_pair (mem_closedBall_zero_iff.2 hz1) hij
    · have hi : i = b ∨ i = d := hij.imp And.left And.left
      have hno : ∀ {k : S.index}, (k = b ∨ k = d) → ¬ (k = a ∨ k = c) := by
        rintro k (rfl | rfl) <;> rintro (h | h) <;> contradiction
      rw [foldAt, if_neg (hno hi), if_pos hi] at ez
      obtain ⟨h2, hz1⟩ : p.2 = 2 ∧ ‖z‖ ≤ 1 := by
        have h := (foldCap_mem_wall_iff (p := (z, 2 - p.2))
          ⟨by show 0 ≤ 2 - p.2; linarith [hp.2], by show 2 - p.2 ≤ 2; linarith [hp.1]⟩).1 ?_
        · exact ⟨by linarith [show 2 - p.2 = 0 from h.1], h.2⟩
        · have e1 : (foldCap (z, 2 - p.2)).1 = w := congrArg Prod.fst ez
          have e2 : 2 - (foldCap (z, 2 - p.2)).2 = (foldSurface D a c b d p).2 :=
            congrArg Prod.snd ez
          rw [e1]
          refine (hwall.2 hi).imp (fun h => ⟨h.1, by linarith [h.2]⟩) fun h => ⟨hw, ?_⟩
          linarith
      have hrel : foldSurface D a c b d (D j (seamReflection z), p.2) =
          foldSurface D a c b d p' := by
        have hj : j = b ∨ j = d := by tauto
        have h' := foldCap_equivariant seamIsometry (z, 2 - p.2)
        rw [foldSurface_apply hD hdisj, foldAt, if_neg (hno hj), if_pos hj]
        refine Prod.ext ?_ ?_
        · rw [hy]
          exact congrArg (D j) ((congrArg Prod.fst h').trans
            (congrArg seamIsometry (congrArg Prod.fst ez)))
        · rw [← ht]
          exact (congrArg (fun v : ℂ × ℝ => 2 - v.2) h').trans (congrArg Prod.snd ez)
      obtain rfl := hinj (x₁ := (D j (seamReflection z), p.2)) ⟨trivial, hp⟩ ⟨trivial, hp'⟩ hrel
      refine Or.inr (Or.inr ⟨h2, h2, ?_⟩)
      rw [hz]
      show Corresponds S b d (D i z) (D j (seamReflection z))
      rw [hDe i (mem_closedBall_zero_iff.2 hz1),
        hDe j (mem_closedBall_zero_iff.2 ((norm_seamReflection z).trans_le hz1))]
      exact corresponds_of_pair (mem_closedBall_zero_iff.2 hz1) hij
  · rintro (rfl | ⟨h0, h0', h⟩ | ⟨h0, h0', h⟩)
    · exact Or.inl rfl
    all_goals
      obtain ⟨i, j, z, hz, hij, h1, h2⟩ := h.exists_pair
      rw [← hDe i hz] at h1
      rw [← hDe j (by simpa [norm_seamReflection] using hz)] at h2
      rw [show p = (D i z, p.2) from Prod.ext h1 rfl,
        show p' = (D j (seamReflection z), p.2) from Prod.ext h2 (h0'.trans h0.symm)]
    · exact seamRelated_plane hD hDe hdisj hba.symm hda.symm hbc.symm hdc.symm (by tauto) hp
        (mem_closedBall_zero_iff.1 hz) (fun _ => h0) fun hi => by
          rcases hij with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hi with e | e <;> simp_all
    · exact seamRelated_plane hD hDe hdisj hba.symm hda.symm hbc.symm hdc.symm (by tauto) hp
        (mem_closedBall_zero_iff.1 hz) (fun hi => by
          rcases hij with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hi with e | e <;> simp_all) fun _ => h0

end BordismPresentation.ModularFunctor

end
