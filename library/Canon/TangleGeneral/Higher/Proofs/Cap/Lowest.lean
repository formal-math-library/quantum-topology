import Canon.Lemmas.Tangle.Higher.AffineFamily
import Canon.Lemmas.Tangle.Higher.Colimit.Family
import Canon.TangleGeneral.Higher.Proofs.Charts.Basic

/-!
# Families whose members have one lowest horizontal point

Let the last coordinate be least on each member of a family of tangles at a smoothly moving centre
and let no other point be horizontal.  Wherever the last coordinates from some direction on are
submersive on a member, there are lower points of the member with the same other coordinates, so
the members avoid every interval of a direction before the last, and the centre avoids those of
the last one too.  Hence the points below a level in the span form a compact family, and these
points are close to the centre when the level is.

## Main definitions

* `TangleGeneral.Higher.IsBowlFamily σ c`: one lowest horizontal point in each member.

## Main results

* `TangleGeneral.Higher.exists_lower`: lower points in submersive directions.
* `TangleGeneral.Higher.IsBowlFamily.centre_horizontal`: the centres are horizontal.
* `TangleGeneral.Higher.IsBowlFamily.notMem_interval`: the avoided intervals.
* `TangleGeneral.Higher.IsBowlFamily.isCompact_sublevel`: the points below a level.
* `TangleGeneral.Higher.IsBowlFamily.eventually_mem`: low points are near the centre.
-/

open Set Filter Metric HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {n d l : ℕ} {K : Fin (d + 1) → ℕ}

/-- **Lower points.** Where the coordinates from a direction on are submersive on a member, some
point of the member has the same coordinates there but the last, which is smaller. -/
theorem exists_lower (σ : PBordSimplex 0 n (d + 1) K l) {x : Total 0 (d + 1) l} (hx : x ∈ σ.M)
    (i : Fin (d + 1))
    (h : ∀ f : {j // i ≤ j} → ℝ, ∃ v ∈ verticalSpace σ.M x, ∀ j : {j // i ≤ j}, v.2 j.1 = f j) :
    ∃ y ∈ σ.M, y.2.2 = x.2.2 ∧ y.2.1 (Fin.last d) < x.2.1 (Fin.last d) ∧
      ∀ j, i ≤ j → j ≠ Fin.last d → y.2.1 j = x.2.1 j := by
  let L : (Fin 0 → ℝ) × (Fin (d + 1) → ℝ) →L[ℝ] ({j // i ≤ j} → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      (ContinuousLinearMap.proj j.1).comp (ContinuousLinearMap.snd ℝ _ _)
  let W := verticalSpace σ.M x ⊓ LinearMap.ker L.toLinearMap
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  have hPw : ∀ w : W, P w = w := fun w ↦ DFunLike.congr_fun hP w
  let q : (Fin 0 → ℝ) × (Fin (d + 1) → ℝ) →L[ℝ] ({j // i ≤ j} → ℝ) × W :=
    L.prod P.toContinuousLinearMap
  have hq : Function.Bijective (q.toLinearMap.domRestrict (verticalSpace σ.M x)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun a ↦ ?_⟩
    · have h1 : L v.1 = 0 := congrArg Prod.fst hv
      have h2 : P v.1 = 0 := congrArg Prod.snd hv
      rw [show P v.1 = (⟨v.1, v.2, h1⟩ : W) from hPw ⟨v.1, v.2, h1⟩] at h2
      exact Subtype.ext (congrArg Subtype.val h2 :)
    · obtain ⟨v, hv, hvL⟩ := h a.1
      have hLv : L v = a.1 := funext hvL
      refine ⟨⟨v + (a.2 - P v : W).1, Submodule.add_mem _ hv (a.2 - P v : W).2.1⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · show L (v + (a.2 - P v : W).1) = a.1
        rw [map_add, show L (a.2 - P v : W).1 = 0 from (a.2 - P v : W).2.2, add_zero, hLv]
      · show P (v + (a.2 - P v : W).1) = a.2
        rw [map_add, hPw, add_sub_cancel]
  obtain ⟨δ, ε, g, hg⟩ := exists_isSheetChart σ hx q hq
  classical
  let w : ({j // i ≤ j} → ℝ) × W := (fun j ↦ if j.1 = Fin.last d then -1 else 0, 0)
  have hc : Continuous fun t : ℝ ↦ (q (x.1, x.2.1) + t • w, x.2.2.1) := by fun_prop
  have hmem : ∀ᶠ t : ℝ in 𝓝 0,
      (q (x.1, x.2.1) + t • w, x.2.2.1) ∈ ball (q (x.1, x.2.1), x.2.2.1) ε :=
    hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hg.pos))
  obtain ⟨t, ht, htpos⟩ :=
    ((hmem.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), _ ∧ t ∈ Ioi 0).exists
  let b := (q (x.1, x.2.1) + t • w, x.2.2.1)
  have key : ∀ j : {j // i ≤ j},
      (g b).2 j.1 = x.2.1 j.1 + t * if j.1 = Fin.last d then -1 else 0 := fun j ↦
    congrFun (congrArg Prod.fst (hg.proj_apply b ht) : L (g b) = L (x.1, x.2.1) + t • w.1) j
  refine ⟨((g b).1, (g b).2, x.2.2), hg.apply_mem _ _ ht, rfl, ?_, fun j hj hj' ↦ ?_⟩
  · show (g b).2 (Fin.last d) < _
    rw [key ⟨Fin.last d, Fin.le_last i⟩, if_pos rfl]
    linarith [show (0 : ℝ) < t from htpos]
  · show (g b).2 j = _
    rw [key ⟨j, hj⟩, if_neg hj', mul_zero, add_zero]

/-- Over an interval of a direction the later coordinates are submersive on the members. -/
theorem exists_vertical_of_mem_interval {r : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex r n d k l)
    {x : Total r d l} (hx : x ∈ σ.M) {i : Fin d} {j : Fin (k i + 1)}
    (h₁ : (σ.I i).a j x.2.2 ≤ x.2.1 i) (h₂ : x.2.1 i ≤ (σ.I i).b j x.2.2)
    (f : {j // i ≤ j} → ℝ) :
    ∃ v ∈ verticalSpace σ.M x, ∀ j : {j // i ≤ j}, v.2 j.1 = f j := by
  obtain ⟨hxS, m, F, -, hF, -, honto⟩ := σ.cut_submersive i j x hx h₁ h₂
  obtain ⟨e, he, hpe⟩ := honto (f, 0) ⟨trivial, Submodule.zero_mem _⟩
  obtain ⟨hp₁, hp₂⟩ := Prod.ext_iff.1 hpe
  refine ⟨(e.1, e.2.1), ?_, congrFun hp₁⟩
  show ((e.1, e.2.1, 0) : Ambient r d l) ∈ tangentSpace _ _
  rw [tangentSpace_eq_ker hF hxS,
    show ((e.1, e.2.1, 0) : Ambient r d l) = e from Prod.ext rfl (Prod.ext rfl hp₂.symm)]
  exact he

/-- The points of the members in a moving closed box inside the boxes, over a compact set of
parameters, form a compact set. -/
theorem isCompact_box {n d l : ℕ} {K : Fin (d + 1) → ℕ} (σ : PBordSimplex 0 n (d + 1) K l)
    {S : Set (ExtSimplex l)} (hS : IsCompact S)
    {lo hi : Fin (d + 1) → ExtSimplex l → ℝ} (hlo : ∀ i, Continuous (lo i))
    (hhi : ∀ i, Continuous (hi i))
    (hbox : ∀ i, ∀ s ∈ S, (σ.I i).a 0 s < lo i s ∧ hi i s < (σ.I i).b (Fin.last (K i)) s) :
    IsCompact (σ.M ∩ {x | x.2.2 ∈ S ∧ ∀ i, x.2.1 i ∈ Icc (lo i x.2.2) (hi i x.2.2)}) := by
  have hb : ∀ {f : ExtSimplex l → ℝ}, Continuous f → ∃ C, ∀ s ∈ S, |f s| ≤ C := fun {f} hf ↦
    (hS.exists_bound_of_continuousOn hf.continuousOn).imp fun C hC s hs ↦ hC s hs
  choose A hA using fun i ↦ hb (hlo i)
  choose B hB using fun i ↦ hb (hhi i)
  let T : Set ((Fin (d + 1) → ℝ) × ExtSimplex l) :=
    {p | p.2 ∈ S ∧ ∀ i, p.1 i ∈ Icc (lo i p.2) (hi i p.2)}
  have hT : IsCompact T := by
    refine ((isCompact_univ_pi fun i ↦ isCompact_Icc (a := -A i) (b := B i)).prod
      hS).of_isClosed_subset ?_ fun p hp ↦ ⟨fun i _ ↦ ⟨?_, ?_⟩, hp.1⟩
    · simp only [T, ofPred_and, ofPred_forall, mem_Icc]
      exact (hS.isClosed.preimage continuous_snd).inter (isClosed_iInter fun i ↦
        (isClosed_le ((hlo i).comp continuous_snd)
          ((continuous_apply i).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply i).comp continuous_fst)
          ((hhi i).comp continuous_snd)))
    · exact (neg_le.1 ((neg_le_abs _).trans (hA i _ hp.1))).trans (hp.2 i).1
    · exact (hp.2 i).2.trans ((le_abs_self _).trans (hB i _ hp.1))
  exact σ.proper T (fun p hp i ↦
    ⟨(hbox i _ hp.1).1.trans_le (hp.2 i).1, (hp.2 i).2.trans_lt (hbox i _ hp.1).2⟩) hT

/-- **Families of bowls**: each member has a smoothly moving centre at which the last coordinate
is least, and every horizontal point is the centre. -/
structure IsBowlFamily (σ : PBordSimplex 0 n (d + 1) K l)
    (c : ExtSimplex l → Fin (d + 1) → ℝ) : Prop where
  /-- The centre moves smoothly. -/
  smooth : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i
  /-- It is a point of the member. -/
  mem : ∀ s, ((0 : Fin 0 → ℝ), c s, s) ∈ σ.M
  /-- The last coordinate is least there. -/
  le : ∀ x ∈ σ.M, c x.2.2 (Fin.last d) ≤ x.2.1 (Fin.last d)
  /-- The horizontal points are centres. -/
  eq_of_horizontal : ∀ x ∈ σ.M, (∀ v ∈ verticalSpace σ.M x, v.2 (Fin.last d) = 0) →
    x.2.1 = c x.2.2

namespace IsBowlFamily

variable {σ : PBordSimplex 0 n (d + 1) K l} {c : ExtSimplex l → Fin (d + 1) → ℝ}
  (h : IsBowlFamily σ c)
include h

/-- The centre lies in the box. -/
theorem mem_box (s : ExtSimplex l) : (c s, s) ∈ boxFamily σ.I :=
  σ.subset_box _ (h.mem s)

/-- The centre moves continuously. -/
theorem continuous_centre : Continuous c :=
  continuous_pi fun i ↦ ExtSimplex.IsSmooth.continuous (h.smooth i)

/-- A point at most as high as the centre of its member is horizontal. -/
theorem horizontal_of_le {x : Total 0 (d + 1) l} (hx : x ∈ σ.M)
    (hle : x.2.1 (Fin.last d) ≤ c x.2.2 (Fin.last d)) {v : (Fin 0 → ℝ) × (Fin (d + 1) → ℝ)}
    (hv : v ∈ verticalSpace σ.M x) : v.2 (Fin.last d) = 0 := by
  by_contra hne
  obtain ⟨y, hy, hys, hlt, -⟩ := exists_lower σ hx (Fin.last d) fun f ↦
    ⟨(f ⟨Fin.last d, le_rfl⟩ / v.2 (Fin.last d)) • v, Submodule.smul_mem _ _ hv, fun j ↦ by
      obtain rfl : j = ⟨Fin.last d, le_rfl⟩ := Subtype.ext (le_antisymm (Fin.le_last _) j.2)
      simp [div_mul_cancel₀ _ hne]⟩
  exact (h.le y hy).not_gt (hys ▸ hlt.trans_le hle)

/-- **The centres are horizontal.** -/
theorem centre_horizontal (s : ExtSimplex l) {v : (Fin 0 → ℝ) × (Fin (d + 1) → ℝ)}
    (hv : v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s)) : v.2 (Fin.last d) = 0 :=
  h.horizontal_of_le (h.mem s) le_rfl hv

/-- **A point at the least level is the centre.** -/
theorem eq_centre {x : Total 0 (d + 1) l} (hx : x ∈ σ.M)
    (hle : x.2.1 (Fin.last d) ≤ c x.2.2 (Fin.last d)) : x.2.1 = c x.2.2 :=
  h.eq_of_horizontal x hx fun _ hv ↦ h.horizontal_of_le hx hle hv

/-- **The avoided intervals**: no point of a member lies over an interval of a direction before
the last, and the centre lies over no interval at all. -/
theorem notMem_interval {x : Total 0 (d + 1) l} (hx : x ∈ σ.M) (i : Fin (d + 1))
    (hi : i ≠ Fin.last d ∨ x.2.1 (Fin.last d) ≤ c x.2.2 (Fin.last d)) (j : Fin (K i + 1)) :
    ¬ ((σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) := by
  rcases eq_or_ne i (Fin.last d) with rfl | hil
  · rintro ⟨h₁, h₂⟩
    obtain ⟨y, hy, hys, hlt, -⟩ :=
      exists_lower σ hx _ (exists_vertical_of_mem_interval σ hx h₁ h₂)
    exact (h.le y hy).not_gt (hys ▸ hlt.trans_le (hi.resolve_left fun e ↦ e rfl))
  clear hi
  induction i using WellFoundedLT.induction generalizing x with
  | _ i ih =>
    rintro ⟨h₁, h₂⟩
    let s₀ := x.2.2
    let lo : Fin (d + 1) → ExtSimplex l → ℝ := fun m s ↦
      if m = Fin.last d then c s m else if i ≤ m then x.2.1 m else (σ.I m).b 0 s
    let hi : Fin (d + 1) → ExtSimplex l → ℝ := fun m s ↦
      if m = Fin.last d then x.2.1 m else if i ≤ m then x.2.1 m else (σ.I m).a (Fin.last _) s
    have hcomp : IsCompact
        (σ.M ∩ {y | y.2.2 ∈ ({s₀} : Set _) ∧ ∀ m, y.2.1 m ∈ Icc (lo m y.2.2) (hi m y.2.2)}) := by
      refine isCompact_box σ isCompact_singleton (fun m ↦ ?_) (fun m ↦ ?_)
        fun m s hs ↦ ?_
      · simp only [lo]
        split_ifs
        exacts [ExtSimplex.IsSmooth.continuous (h.smooth m), continuous_const,
          ExtSimplex.IsSmooth.continuous ((σ.I m).smooth_b 0)]
      · simp only [hi]
        split_ifs
        exacts [continuous_const, continuous_const,
          ExtSimplex.IsSmooth.continuous ((σ.I m).smooth_a _)]
      · obtain rfl := mem_singleton_iff.1 hs
        have hxb := σ.subset_box x hx m
        simp only [lo, hi]
        split_ifs with hm hmi
        · exact ⟨(h.mem_box s₀ m).1, hxb.2⟩
        · exact hxb
        · exact ⟨(σ.I m).lt 0 s₀, (σ.I m).lt (Fin.last _) s₀⟩
    have key : ∀ y ∈ σ.M, y.2.2 = s₀ → y.2.1 (Fin.last d) ≤ x.2.1 (Fin.last d) →
        (∀ m, i ≤ m → m ≠ Fin.last d → y.2.1 m = x.2.1 m) →
        y.2.2 ∈ ({s₀} : Set _) ∧ ∀ m, y.2.1 m ∈ Icc (lo m y.2.2) (hi m y.2.2) := by
      intro y hy hys hle heq
      refine ⟨hys, fun m ↦ ?_⟩
      simp only [lo, hi]
      split_ifs with hm hmi
      · subst hm
        exact ⟨h.le y hy, hle⟩
      · exact ⟨(heq m hmi hm).ge, (heq m hmi hm).le⟩
      · have hout := fun j ↦ ih m (lt_of_not_ge hmi) hy j hm
        have hyb := σ.subset_box y hy m
        exact ⟨not_lt.1 fun hlt ↦ hout 0 ⟨hyb.1.le, hlt.le⟩,
          not_lt.1 fun hlt ↦ hout (Fin.last _) ⟨hlt.le, hyb.2.le⟩⟩
    obtain ⟨y, ⟨hy, hys, hyI⟩, hmin⟩ := hcomp.exists_isMinOn
      ⟨x, hx, key x hx rfl le_rfl fun _ _ _ ↦ rfl⟩
      (f := fun y ↦ y.2.1 (Fin.last d)) (by fun_prop)
    have hys₀ : y.2.2 = s₀ := mem_singleton_iff.1 hys
    have heq : ∀ m, i ≤ m → m ≠ Fin.last d → y.2.1 m = x.2.1 m := fun m hm hm' ↦ by
      have := hyI m
      simp only [lo, hi, if_neg hm', if_pos hm] at this
      exact le_antisymm this.2 this.1
    obtain ⟨z, hz, hzs, hlt, hzeq⟩ := exists_lower σ hy i
      (exists_vertical_of_mem_interval σ hy (i := i) (j := j)
        (by rw [hys₀, heq i le_rfl hil]; exact h₁) (by rw [hys₀, heq i le_rfl hil]; exact h₂))
    have hyl : y.2.1 (Fin.last d) ≤ x.2.1 (Fin.last d) := by
      have := (hyI (Fin.last d)).2
      simpa [hi] using this
    exact (isMinOn_iff.1 hmin z ⟨hz, key z hz (hzs.trans hys₀) (hlt.le.trans hyl)
      fun m hm hm' ↦ (hzeq m hm hm').trans (heq m hm hm')⟩).not_gt hlt

/-- **The points below a level in the span** over a compact set of parameters form a compact
set. -/
theorem isCompact_sublevel {S : Set (ExtSimplex l)} (hS : IsCompact S) {u : ExtSimplex l → ℝ}
    (hu : Continuous u)
    (hlt : ∀ s ∈ S, u s < (σ.I (Fin.last d)).b (Fin.last (K (Fin.last d))) s) :
    IsCompact (σ.M ∩ {x | x.2.2 ∈ S ∧ x.2.1 (Fin.last d) ≤ u x.2.2}) := by
  have hc := isCompact_box σ hS
    (lo := fun m s ↦ if m = Fin.last d then c s m else (σ.I m).b 0 s)
    (hi := fun m s ↦ if m = Fin.last d then u s else (σ.I m).a (Fin.last _) s)
    (fun m ↦ by
      split_ifs
      exacts [ExtSimplex.IsSmooth.continuous (h.smooth m),
        ExtSimplex.IsSmooth.continuous ((σ.I m).smooth_b 0)])
    (fun m ↦ by
      split_ifs
      exacts [hu, (ExtSimplex.IsSmooth.continuous ((σ.I m).smooth_a _))]) fun m s hs ↦ by
    split_ifs with hm
    · subst hm
      exact ⟨(h.mem_box s _).1, hlt s hs⟩
    · exact ⟨(σ.I m).lt 0 s, (σ.I m).lt (Fin.last _) s⟩
  convert hc using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
  intro hx _
  refine ⟨fun hle m ↦ ?_, fun hm ↦ by simpa using (hm (Fin.last d)).2⟩
  split_ifs with hm
  · subst hm
    exact ⟨h.le x hx, hle⟩
  · have hout := h.notMem_interval hx m (Or.inl hm)
    have hxb := σ.subset_box x hx m
    exact ⟨not_lt.1 fun hlt' ↦ hout 0 ⟨hxb.1.le, hlt'.le⟩,
      not_lt.1 fun hlt' ↦ hout (Fin.last _) ⟨hlt'.le, hxb.2.le⟩⟩

/-- **Low points are near the centre**: near a parameter the points below a small height over the
centre lie in any open set which contains the centre. -/
theorem eventually_mem {U : Set (Total 0 (d + 1) l)} (hU : IsOpen U) (s₀ : ExtSimplex l)
    (hc : ((0 : Fin 0 → ℝ), c s₀, s₀) ∈ U) :
    ∃ δ > 0, ∀ᶠ s in 𝓝 s₀, ∀ x ∈ σ.M, x.2.2 = s →
      x.2.1 (Fin.last d) ≤ c s (Fin.last d) + δ → x ∈ U := by
  have hlast : Continuous fun s ↦ c s (Fin.last d) := ExtSimplex.IsSmooth.continuous (h.smooth _)
  obtain ⟨δ₀, hδ₀, hδlt⟩ : ∃ δ₀ > 0,
      c s₀ (Fin.last d) + δ₀ < (σ.I (Fin.last d)).b (Fin.last (K (Fin.last d))) s₀ :=
    ⟨((σ.I (Fin.last d)).b (Fin.last _) s₀ - c s₀ (Fin.last d)) / 2,
      by linarith [(h.mem_box s₀ (Fin.last d)).2], by linarith [(h.mem_box s₀ (Fin.last d)).2]⟩
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨S, hS, hSlt, hSc⟩ := LocallyCompactSpace.local_compact_nhds s₀ _
    ((isOpen_lt (hlast.add continuous_const)
      (ExtSimplex.IsSmooth.continuous ((σ.I (Fin.last d)).smooth_b _))).mem_nhds hδlt)
  let C := (σ.M ∩ {x | x.2.2 ∈ S ∧ x.2.1 (Fin.last d) ≤ c x.2.2 (Fin.last d) + δ₀}) ∩ Uᶜ
  have hC : IsCompact C :=
    (h.isCompact_sublevel hSc (hlast.add continuous_const) hSlt).inter_right
      hU.isClosed_compl
  let φ : Total 0 (d + 1) l → ExtSimplex l × ℝ := fun x ↦
    (x.2.2, x.2.1 (Fin.last d) - c x.2.2 (Fin.last d))
  have hout : (s₀, (0 : ℝ)) ∉ φ '' C := by
    rintro ⟨x, ⟨⟨hx, -⟩, hxU⟩, e⟩
    obtain rfl : x.2.2 = s₀ := congrArg Prod.fst e
    have h0 : x.2.1 (Fin.last d) - c x.2.2 (Fin.last d) = 0 := congrArg Prod.snd e
    refine hxU ?_
    rw [show x = ((0 : Fin 0 → ℝ), c x.2.2, x.2.2) from
      Prod.ext (Subsingleton.elim _ _) (Prod.ext (h.eq_centre hx (sub_nonpos.1 h0.le)) rfl)]
    exact hc
  have hφ : IsClosed (φ '' C) := (hC.image (((continuous_snd.comp continuous_snd)).prodMk
    (((continuous_apply _).comp (continuous_fst.comp continuous_snd)).sub
      (hlast.comp (continuous_snd.comp continuous_snd))))).isClosed
  obtain ⟨O, hO, V, hV, hOV⟩ := mem_nhds_prod_iff.1 (hφ.isOpen_compl.mem_nhds hout)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨min δ₀ (ε / 2), lt_min hδ₀ (half_pos hε), ?_⟩
  filter_upwards [hS, hO] with s hsS hsO x hx hxs hle
  subst hxs
  by_contra hxU
  have hge := h.le x hx
  refine hOV (mk_mem_prod hsO (hball ?_) : φ x ∈ O ×ˢ V)
    ⟨x, ⟨⟨hx, hsS, hle.trans (by gcongr; exact min_le_left _ _)⟩, hxU⟩, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.2 hge)]
  linarith [min_le_right δ₀ (ε / 2)]

end IsBowlFamily

end TangleGeneral.Higher
