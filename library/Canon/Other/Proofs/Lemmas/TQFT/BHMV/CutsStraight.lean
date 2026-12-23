import Canon.Other.Proofs.Lemmas.Analysis.DisjointMotions
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.BoxSqueeze
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutBox

/-!
# Links of the handlebody straight over all the holes

A link of the standard handlebody of positive genus is isotopic to one in a low box round the
holes which over a short interval about the centre of each hole consists, above the first axis, of
straight flat lines in the middle level at any prescribed distinct heights, as many as the link
meets the cut through that hole after a small shift.

## Main results

* `Canon.BHMVPlanar.framed_slabMap_id_image`: flat framed points of the middle level.
* `Canon.BHMVPlanar.exists_cutsStraight`
-/

noncomputable section

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

open Skein.Encircling (planarLift)
open Skein.LineKink (Space framed)

variable {g : ℕ}

/-- The flat framed points over a plane set lie in the middle level, framed upright. -/
theorem framed_slabMap_id_image (S : Set (ℝ × ℝ)) :
    framed (𝓡 3) (slabMap id) '' planarLift S =
      (fun p : ℝ × ℝ =>
        (⟨!₂[p.1, p.2, 1 / 2], !₂[0, 0, 2]⟩ : TangentBundle (𝓡 3) Space)) '' S := by
  have key : ∀ p : ℝ × ℝ, framed (𝓡 3) (slabMap id) ((!₂[p.1, p.2, 0] : Space), Skein.vertical) =
      (⟨!₂[p.1, p.2, 1 / 2], !₂[0, 0, 2]⟩ : TangentBundle (𝓡 3) Space) := fun p => by
    refine TotalSpace.ext (by ext i; fin_cases i <;> simp [framed]) (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (slabMap id) _ Skein.vertical = _
    rw [mfderiv_eq_fderiv]
    refine (fderiv_slabMap contDiff_id _ _).trans ?_
    ext i
    fin_cases i <;> simp [Skein.vertical, fderiv_id]
  ext z
  simp only [mem_image, Skein.Encircling.mem_planarLift]
  exact ⟨fun ⟨q, ⟨p, hp, e⟩, hz⟩ => ⟨p, hp, by rw [← key, ← e]; exact hz⟩,
    fun ⟨p, hp, hz⟩ => ⟨_, ⟨p, hp, rfl⟩, (key p).trans hz⟩⟩

/-- A positive smooth function of the framed points in space multiplies the framings of a link of
the handlebodies. -/
private lemma exists_isIsotopic_scale_inSpace {genera : List ℕ}
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    {ρ : TangentBundle (𝓡 3) Space → ℝ} (hρ : ∀ i, ContDiff ℝ ∞ fun t => ρ ((inSpace L).band i t))
    (hpos : ∀ z ∈ (inSpace L).support, 0 < ρ z) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera), L.IsIsotopic L' ∧
      (inSpace L').support =
        (fun z => (⟨z.proj, ρ z • z.2⟩ : TangentBundle (𝓡 3) Space)) '' (inSpace L).support := by
  obtain ⟨L', hiso, hs⟩ := L.exists_isIsotopic_scale
    (ρ := fun z => ρ (tangentMap (𝓡 3) (𝓡 3) Subtype.val z)) hρ fun z hz => hpos _ (by
      rw [inSpace, FramedLink.support_map]; exact mem_image_of_mem _ hz)
  refine ⟨L', hiso, ?_⟩
  rw [inSpace, inSpace, FramedLink.support_map, FramedLink.support_map, hs, image_image,
    image_image]
  exact image_congr fun z _ => TotalSpace.ext rfl (heq_of_eq (map_smul _ _ _))

/-- The cut through a hole of the handlebody of genus `g`. -/
private abbrev cutHole (j : Fin g) : Hole [g] := ⟨⟨0, Nat.one_pos⟩, j⟩

private lemma holeX_cutHole (j : Fin g) :
    holeX (cutHole j).1 (cutHole j).2 = petalCentre j := rfl

/-- A small shift along the first axis makes a link cross all cuts transversally. -/
private lemma exists_transversal_all (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) {d : ℝ}
    (hd : 0 < d) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      (∀ x ∈ (inSpace L').image, ∃ y ∈ (inSpace L).image, |x 0 - y 0| ≤ d ∧ x 1 = y 1) ∧
      ∀ j : Fin g, IsTransversalAt (cutHole j) (inSpace L') := by
  obtain ⟨δ, hδ, hmar⟩ :=
    exists_displacement_margin (S := ∅) L (fun q hq => absurd hq (Finset.notMem_empty q))
  set m := min δ d with hm
  have hm0 : 0 < m := lt_min hδ hd
  let f : Fin (inSpace L).numComponents × Fin g → ℝ → ℝ := fun p t =>
    (inSpace L).curve p.1 t 0 - petalCentre p.2
  have hf : ∀ p, ContDiff ℝ ∞ (f p) := fun p => ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    ).contDiff.comp ((inSpace L).contMDiff_curve p.1).contDiff).sub contDiff_const
  obtain ⟨a, ha, -, hreg, -⟩ := exists_regular_level_ncard_le
    (fun p => (hf p).of_le (by simp)) (show -m < m by linarith)
  have hone : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ) := contDiff_const
  have hG := isEmbeddingFamily_levelMap (isEmbeddingFamily_squeezeFst
    (g := fun x => x - a) (contDiff_id.sub contDiff_const)
    (fun t => by rw [deriv_sub_const, deriv_id'']; exact one_pos) hone
    fun _ => ⟨zero_le_one, le_rfl⟩)
  set G := fun s => levelMap (squeezeFst (fun x => x - a) (fun _ => (1 : ℝ)) s)
  have hG0 : ∀ s x, G s x 0 = x 0 - Real.smoothTransition s * a ∧ G s x 1 = x 1 ∧
      G s x 2 = x 2 := fun s x => by simp [G, squeezeFst]; ring
  have hdist : ∀ s x, dist (G s x) x ≤ δ := fun s x => by
    obtain ⟨e0, e1, e2⟩ := hG0 s x
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    have : |Real.smoothTransition s * a| ≤ δ := by
      rw [abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg a) h1).trans
        ((abs_le.2 ⟨ha.1.le, ha.2.le⟩).trans (min_le_left _ _))
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, e0, e1, e2, Real.sqrt_le_iff]
    refine ⟨hδ.le, ?_⟩
    simp only [dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg]
    nlinarith [abs_nonneg (Real.smoothTransition s * a)]
  obtain ⟨L', hL', hiso⟩ := exists_moved L hG fun s => by
    rintro _ ⟨x, hx, rfl⟩; exact (hmar x hx _ (hdist s x)).1
  refine ⟨L', hiso, ?_, fun j => ?_⟩
  · rw [hL', FramedLink.image_map]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e0, e1, -⟩ := hG0 1 x
    refine ⟨x, hx, ?_, e1⟩
    show |G 1 x 0 - x 0| ≤ d
    rw [e0, Real.smoothTransition.one_of_one_le le_rfl, one_mul, sub_sub_cancel_left, abs_neg]
    exact (abs_le.2 ⟨ha.1.le, ha.2.le⟩).trans (min_le_right _ _)
  rw [hL']
  intro i t hmem
  have hcurve : ∀ u, ((inSpace L).map (hG.contMDiff_family.comp
      (contMDiff_const.prodMk contMDiff_id)) (hG.injective 1) (hG.injective_mfderiv 1)).curve i u
      0 = f (i, j) u + (petalCentre j - a) := fun u => by
    show G 1 ((inSpace L).curve i u) 0 = _
    rw [(hG0 1 _).1, Real.smoothTransition.one_of_one_le le_rfl]
    ring
  rw [funext hcurve, deriv_add_const]
  have hper : Periodic (f (i, j)) 1 := fun u => by
    simp only [f, (inSpace L).periodic_curve i u]
  have hperd : Periodic (deriv (f (i, j))) 1 := fun u => by
    rw [← deriv_comp_add_const]
    exact congrFun (congrArg deriv (funext hper)) u
  rw [← hperd.sub_int_mul_eq ⌊t⌋, mul_one]
  rw [show t - (⌊t⌋ : ℝ) = Int.fract t from Int.self_sub_floor t]
  refine hreg (i, j) _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ ?_
  rw [show Int.fract t = t - ⌊t⌋ * 1 by rw [mul_one, Int.self_sub_floor], hper.sub_int_mul_eq]
  have := hmem.1
  rw [hcurve t, holeX_cutHole] at this
  linarith

/-- The closed box over a hole inside which a cut is straightened. -/
private def cutSlab (j : Fin g) : Set Space :=
  {x | |x 0 - petalCentre j| ≤ 1 / 4 ∧ |x 1 - 5 / 4| ≤ 1 / 4 ∧ |x 2 - 1 / 2| ≤ 1 / 2}

private lemma isClosed_cutSlab (j : Fin g) : IsClosed (cutSlab j) :=
  have h : ∀ (i : Fin 3) (c r : ℝ), IsClosed {x : Space | |x i - c| ≤ r} := fun i _ _ =>
    isClosed_le ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs continuous_const
  (h 0 _ _).inter ((h 1 _ _).inter (h 2 _ _))

/-- The first coordinates near two different centres differ. -/
private lemma centre_unique {j k : Fin g} {t : ℝ} (hj : |t - petalCentre j| ≤ 1 / 4)
    (hk : |t - petalCentre k| ≤ 1 / 4) : j = k := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hj
  obtain ⟨h₃, h₄⟩ := abs_le.1 hk
  rcases lt_trichotomy j k with h | h | h
  · linarith [petalCentre_add_three_le h]
  · exact h
  · linarith [petalCentre_add_three_le h]

/-- The motion straightening a link at one cut. -/
private lemma exists_cutMotion (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (j : Fin g)
    (hb : ∀ x ∈ (inSpace L).image, x 1 < 3 / 2) (ht : IsTransversalAt (cutHole j) (inSpace L))
    {n : ℕ} (hn : ((inSpace L).image ∩ cutPlane (cutHole j).1 (cutHole j).2).ncard = n)
    {h : Fin n → ℝ} (hinj : Injective h) (hh : ∀ i, h i ∈ Ioo (1 : ℝ) (3 / 2)) :
    ∃ (G : ℝ → Space → Space) (δ : ℝ), IsEmbeddingFamily G ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧
      (∀ s, ∀ x ∉ cutSlab j, G s x = x) ∧
      (∀ s, ∀ x ∈ (inSpace L).image, G s x ∈ standardHandlebodyUnion [g]) ∧
      (∀ i r, |r| ≤ δ → ∃ z ∈ (inSpace L).support, ∃ a > 0,
        tangentMap (𝓡 3) (𝓡 3) (G 1) z =
          (⟨!₂[petalCentre j + r, h i, 1 / 2], !₂[0, 0, a]⟩ : TangentBundle (𝓡 3) Space)) ∧
      ∀ z ∈ (inSpace L).support, |G 1 z.proj 0 - petalCentre j| ≤ δ → 0 ≤ G 1 z.proj 1 →
        ∃ i, ∃ a > 0, tangentMap (𝓡 3) (𝓡 3) (G 1) z =
          (⟨!₂[G 1 z.proj 0, h i, 1 / 2], !₂[0, 0, a]⟩ : TangentBundle (𝓡 3) Space) := by
  set q := cutHole j
  have hcq : holeX q.1 q.2 = petalCentre j := rfl
  have hh4 : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have hw2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  set Θ := cutFrame q (5 / 4) (1 / 4) (1 / 2) (1 / 2)
  set Θi := cutCoord q (5 / 4) (1 / 4) (1 / 2) (1 / 2)
  have hΘ : ∀ p, Θ (p : Space) 0 = petalCentre j + p 0 ∧ Θ p 1 = 5 / 4 + 1 / 4 * p 2 ∧
      Θ p 2 = 1 / 2 + 1 / 2 * p 1 := fun p => by simp [Θ, cutFrame, hcq]
  have hinjΘi := LeftInverse.injective (cutFrame_cutCoord q (5 / 4) (1 / 2) hh4 hw2)
  set K := (inSpace L).map (contDiff_cutCoord q (5 / 4) (1 / 4) (1 / 2) (1 / 2)).contMDiff hinjΘi
    fun x => by rw [mfderiv_eq_fderiv]; exact injective_fderiv_cutCoord q (5 / 4) (1 / 2) hh4 hw2 x
    with hKdef
  set Z : Set Skein.Level.Plane :=
    {p | 0 ≤ 5 / 4 + 1 / 4 * p 1 ∧ 1 / 2 + 1 / 2 * p 0 ∈ Icc (0 : ℝ) 1}
  have hZ : IsClosed Z := (isClosed_le continuous_const
    (continuous_const.add (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))).inter
      (isClosed_Icc.preimage (continuous_const.add
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0))))
  have hsqZ : Skein.Level.square ⊆ Z := fun p ⟨p0, p1⟩ => by
    obtain ⟨a0, a1⟩ := abs_lt.1 p0
    obtain ⟨c0, c1⟩ := abs_lt.1 p1
    exact ⟨by linarith, by linarith, by linarith⟩
  have hcross : ∀ x : Space, Θi x 0 = 0 ∧ Skein.Level.across (Θi x) ∈ Z ↔ x ∈ cutWall q :=
    fun x => by
      simp [Θi, Z, cutCoord, cutWall, Skein.Level.across_apply, sub_eq_zero, q]
      ring_nf
      simp
  have hpt : ∀ x ∈ (inSpace L).image ∩ cutPlane q.1 q.2,
      Skein.Level.across (Θi x) ∈ Skein.Level.square := fun x ⟨hx, _, h1, h2⟩ => by
    have := hb x hx
    obtain ⟨h2, h2'⟩ : x 2 ∈ Ioo (0 : ℝ) 1 := by simpa [q] using h2
    simp [Θi, cutCoord, Skein.Level.square, Skein.Level.across_apply, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hPK : {p ∈ K.image | p 0 = 0 ∧ Skein.Level.across p ∈ Z} =
      Θi '' ((inSpace L).image ∩ cutPlane q.1 q.2) := by
    rw [hKdef, FramedLink.image_map]
    ext p
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hp⟩
      exact mem_image_of_mem _
        ⟨hx, mem_cutPlane_of_mem (image_inSpace_subset L hx) ((hcross x).1 hp)⟩
    · rintro ⟨x, ⟨hx, hxq⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hx, (hcross x).2 (cutPlane_subset_cutWall q hxq)⟩
  let b : Fin n → Skein.Level.Plane := fun i => !₂[0, 4 * (h i - 5 / 4)]
  have hbinj : Injective b := fun i i' e => hinj (by
    simpa [b] using congrArg (fun p : Skein.Level.Plane => p 1) e)
  have hbS : ∀ i, b i ∈ Skein.Level.square := fun i => by
    obtain ⟨h₁, h₂⟩ := hh i
    refine ⟨by simp [b], ?_⟩
    show |b i 1| < 1
    rw [show b i 1 = 4 * (h i - 5 / 4) by simp [b]]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨f, δ, hf, hδ, hδη, hfout, hline, honly⟩ :=
    Skein.Level.exists_straight_lines (K := K) hZ hsqZ
      (hPK ▸ (finite_image_inter_cutPlane L ht).image _) (fun p hp h0 hpZ => by
        obtain ⟨x, hx, rfl⟩ := hPK.subset ⟨hp, h0, hpZ⟩
        exact hpt x hx)
      (fun i t h0 hp => by
        have hx : (inSpace L).curve i t ∈ cutPlane q.1 q.2 :=
          mem_cutPlane_of_mem (image_inSpace_subset L ((inSpace L).proj_band_mem_image i t))
            ((hcross _).1 ⟨h0, hp⟩)
        have e : (fun u => K.curve i u 0) = fun u => (inSpace L).curve i u 0 - petalCentre j :=
          funext fun u => show Θi ((inSpace L).curve i u) 0 = _ by simp [Θi, cutCoord, hcq]
        rw [e, deriv_sub_const]
        exact ht i t hx)
      (by rw [hPK, ncard_image_of_injective _ hinjΘi, hn]) hbinj hbS (show (0 : ℝ) < 1 / 4 by
          norm_num)
  set G : ℝ → Space → Space := fun s x => Θ (f s (Θi x))
  have hG : IsEmbeddingFamily G := isEmbeddingFamily_conj q (5 / 4) (1 / 2) hh4 hw2 hf
  have hback : ∀ x, Θ (Θi x) = x := cutFrame_cutCoord q (5 / 4) (1 / 2) hh4 hw2
  have hrect : ∀ p : Space, |p 0| ≤ 1 / 4 → Skein.Level.across p ∈ Skein.Level.square →
      Θ p ∈ cutSlab j ∧ Θ p ∈ standardHandlebodyUnion [g] := fun p h0 hp => by
    obtain ⟨hp1, hp2⟩ : |p 1| < 1 ∧ |p 2| < 1 := by
      simpa [Skein.Level.square, Skein.Level.across_apply] using hp
    obtain ⟨e0, e1, e2⟩ := hΘ p
    obtain ⟨a0, a0'⟩ := abs_le.1 h0
    obtain ⟨a1, a1'⟩ := abs_lt.1 hp1
    obtain ⟨a2, a2'⟩ := abs_lt.1 hp2
    have hj : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    refine ⟨⟨abs_le.2 ?_, abs_le.2 ?_, abs_le.2 ?_⟩, mem_union_singleton.2
      ⟨mem_planarRegion.2 ⟨?_, fun i => ?_⟩, ?_, ?_⟩⟩
    all_goals simp only [e0, e1, e2, petalCentre]
    any_goals constructor
    all_goals nlinarith [sq_nonneg (3 * ((j : ℝ) + 1) + p 0 - 3 * ((j : ℝ) + 1))]
  have hfix : ∀ s, ∀ x ∉ cutSlab j, G s x = x := fun s x hx => by
    rcases hfout s (Θi x) with e | ⟨h0, h1⟩
    · simp only [G, e, hback]
    · exact absurd (hback x ▸ (hrect _ h0 h1).1) hx
  have hkeep : ∀ s, ∀ x ∈ (inSpace L).image, G s x ∈ standardHandlebodyUnion [g] := fun s x hx => by
    by_cases e : f s (Θi x) = Θi x
    · simp only [G, e, hback]
      exact image_inSpace_subset L hx
    · exact (hfout s (f s (Θi x))).elim (fun e' => absurd (hf.injective s e') e)
        fun h' => (hrect _ h'.1 h'.2).2
  have hT : ∀ z, tangentMap (𝓡 3) (𝓡 3) (G 1) z = tangentMap (𝓡 3) (𝓡 3) Θ
      (tangentMap (𝓡 3) (𝓡 3) (f 1) (tangentMap (𝓡 3) (𝓡 3) Θi z)) := fun z => by
    show tangentMap (𝓡 3) (𝓡 3) (Θ ∘ (f 1 ∘ Θi)) z = _
    rw [tangentMap_comp_at z
        ((contDiff_cutFrame q _ _ _ _).contMDiff.mdifferentiableAt (by simp))
        ((((hf.contDiff_member 1).comp (contDiff_cutCoord q _ _ _ _)).contMDiff
          ).mdifferentiableAt (by simp)),
      tangentMap_comp_at z ((hf.contDiff_member 1).contMDiff.mdifferentiableAt (by simp))
        ((contDiff_cutCoord q _ _ _ _).contMDiff.mdifferentiableAt (by simp))]
  have himg : ∀ i r a, tangentMap (𝓡 3) (𝓡 3) Θ
      (⟨Skein.Level.join r (b i), !₂[0, a, 0]⟩ : TangentBundle (𝓡 3) Space) =
        ⟨!₂[petalCentre j + r, h i, 1 / 2], !₂[0, 0, 1 / 2 * a]⟩ := fun i r a => by
    refine (tangentMap_cutFrame q _ _ _ _).trans (TotalSpace.ext ?_ (heq_of_eq ?_))
    · ext k; fin_cases k <;> simp [Skein.Level.join, b, cutFrame, hcq]
    · show (!₂[_, _, _] : Space) = _
      simp
  have hKs : K.support = tangentMap (𝓡 3) (𝓡 3) Θi '' (inSpace L).support :=
    FramedLink.support_map _ _ _ _
  refine ⟨G, δ, hG, hδ, hδη, hfix, hkeep, fun i r hr => ?_, fun z hz h0 h1 => ?_⟩
  · obtain ⟨a, ha, w, hw, e⟩ := hline i r hr
    obtain ⟨z, hz, rfl⟩ := hKs.subset hw
    exact ⟨z, hz, 1 / 2 * a, by positivity, by rw [hT, e, himg]⟩
  · have hmem := hkeep 1 _ (mem_image_of_mem TotalSpace.proj hz)
    obtain ⟨-, h2, h2'⟩ := mem_union_singleton.1 hmem
    obtain ⟨e0, e1, e2⟩ := hΘ (f 1 (Θi z.proj))
    rw [show G 1 z.proj = Θ (f 1 (Θi z.proj)) from rfl] at h0 h1 h2 h2' ⊢
    rw [e0, add_sub_cancel_left] at h0
    rw [e1] at h1
    rw [e2] at h2 h2'
    obtain ⟨i, hy, a, ha, hv⟩ := honly (tangentMap (𝓡 3) (𝓡 3) Θi z) (hKs ▸ mem_image_of_mem _ hz)
      h0 ⟨by simpa [Skein.Level.across_apply, tangentMap] using h1,
        by simpa [Skein.Level.across_apply, tangentMap] using And.intro h2.le h2'.le⟩
    refine ⟨i, 1 / 2 * a, by positivity, ?_⟩
    have e : tangentMap (𝓡 3) (𝓡 3) (f 1) (tangentMap (𝓡 3) (𝓡 3) Θi z) =
        (⟨Skein.Level.join (f 1 (Θi z.proj) 0) (b i), !₂[0, a, 0]⟩ :
          TangentBundle (𝓡 3) Space) := TotalSpace.ext hy (heq_of_eq hv)
    rw [hT, e, himg, e0]

/-- A link with straight lines at the cuts, upright up to positive factors, has its framings
scaled to those of flat lines. -/
private lemma exists_upright (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) {δ₀ : ℝ}
    (hδ0 : 0 < δ₀) (hδ40 : δ₀ ≤ 1 / 4) {a : Fin g → ℕ} {h : (j : Fin g) → Fin (a j) → ℝ}
    (hh : ∀ j i, h j i ∈ Ioo (1 : ℝ) (3 / 2))
    (hwall : ∀ j, ∀ z ∈ (inSpace L).support, |z.proj 0 - petalCentre j| ≤ δ₀ → 0 ≤ z.proj 1 →
      ∃ i, ∃ c > 0, z =
        (⟨!₂[z.proj 0, h j i, 1 / 2], !₂[0, 0, c]⟩ : TangentBundle (𝓡 3) Space))
    (hon : ∀ j i r, |r| ≤ δ₀ → ∃ c > 0, (⟨!₂[petalCentre j + r, h j i, 1 / 2], !₂[0, 0, c]⟩ :
      TangentBundle (𝓡 3) Space) ∈ (inSpace L).support) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      (inSpace L').image = (inSpace L).image ∧
      ∀ j, {z ∈ (inSpace L').support | |z.proj 0 - petalCentre j| ≤ δ₀ / 2 ∧ 0 ≤ z.proj 1} =
        framed (𝓡 3) (slabMap id) ''
          planarLift {p | |p.1 - petalCentre j| ≤ δ₀ / 2 ∧ ∃ i, p.2 = h j i} := by
  classical
  let β : Fin g → ContDiffBump (0 : ℝ) := fun _ => ⟨δ₀ / 2, δ₀, by linarith, by linarith⟩
  let χ : Space → ℝ := fun x =>
    (∑ j, β j (x 0 - petalCentre j)) * Real.smoothTransition (2 * x 1)
  have hβ : ∀ j t, δ₀ ≤ |t| → β j t = 0 := fun j t ht' =>
    (β j).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht')
  have hsingle : ∀ j t, |t - petalCentre j| ≤ δ₀ →
      ∑ k, β k (t - petalCentre k) = β j (t - petalCentre j) := fun j t hj =>
    Finset.sum_eq_single j (fun k _ hk => hβ k _ (le_of_not_gt fun hlt =>
      hk (centre_unique (hlt.le.trans hδ40) (hj.trans hδ40)))) (by simp)
  let vec : TangentBundle (𝓡 3) Space → Space := fun z => z.2
  let den : TangentBundle (𝓡 3) Space → ℝ := fun z =>
    (1 - χ z.proj) + χ z.proj * (vec z 2 / 2)
  have hden : ∀ z ∈ (inSpace L).support, 0 < den z := fun z hz => by
    by_cases hn : χ z.proj = 0
    · simp [den, hn]
    simp only [χ, mul_ne_zero_iff] at hn
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn.1
    have d0 : |z.proj 0 - petalCentre j| < δ₀ := lt_of_not_ge fun h' => hj (hβ j _ h')
    have d1 : 0 < z.proj 1 := by
      by_contra h'
      exact hn.2 (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 h']))
    obtain ⟨i, c, hc, e⟩ := hwall j z hz d0.le d1.le
    have hv : vec z 2 = c := by rw [e]; simp [vec]
    have hχ : χ z.proj = β j (z.proj 0 - petalCentre j) * Real.smoothTransition (2 * z.proj 1) := by
      simp only [χ, hsingle j _ d0.le]
    have h₀ : 0 < χ z.proj := by
      rw [hχ]
      exact mul_pos ((β j).nonneg.lt_of_ne' hj) (Real.smoothTransition.pos_of_pos (by linarith))
    have h₁ : χ z.proj ≤ 1 := hχ ▸
      mul_le_one₀ (β j).le_one (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    show 0 < (1 - χ z.proj) + χ z.proj * (vec z 2 / 2)
    rw [hv]
    have : 0 < χ z.proj * (c / 2) := mul_pos h₀ (half_pos hc)
    linarith
  obtain ⟨L', hiso, hs'⟩ := exists_isIsotopic_scale_inSpace L (ρ := fun z => (den z)⁻¹)
    (fun i => by
      have hp : ContDiff ℝ ∞ ((inSpace L).curve i) := ((inSpace L).contMDiff_curve i).contDiff
      have hv : ContDiff ℝ ∞ fun t => ((inSpace L).band i t).2 :=
        ((contMDiff_snd_tangentBundle_modelSpace _ (𝓡 3)).comp
          ((inSpace L).isFramedLinkBand.smooth i)).contDiff
      have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun t => (inSpace L).curve i t k := fun k =>
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hp
      have hχc : ContDiff ℝ ∞ fun t => χ ((inSpace L).curve i t) :=
        (ContDiff.sum fun k _ => (β k).contDiff.comp ((hc 0).sub contDiff_const)).mul
          (Real.smoothTransition.contDiff.comp (contDiff_const.mul (hc 1)))
      exact ((contDiff_const.sub hχc).add (hχc.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hv).div_const _))).inv
        fun t => (hden _ (mem_iUnion.2 ⟨i, t, rfl⟩)).ne')
    fun z hz => inv_pos.2 (hden z hz)
  have himg : (inSpace L').image = (inSpace L).image := by
    rw [FramedLink.image, hs', image_image]; rfl
  refine ⟨L', hiso, himg, fun j => ?_⟩
  have hscale : ∀ (i : Fin _) (x c : ℝ), 0 < c → |x - petalCentre j| ≤ δ₀ / 2 →
      (⟨!₂[x, h j i, 1 / 2], (den ⟨!₂[x, h j i, 1 / 2], !₂[0, 0, c]⟩)⁻¹ • !₂[0, 0, c]⟩ :
        TangentBundle (𝓡 3) Space) = ⟨!₂[x, h j i, 1 / 2], !₂[0, 0, 2]⟩ := by
    intro i x c hc hx
    have hone : χ !₂[x, h j i, 1 / 2] = 1 := by
      have h1 := (hh j i).1
      simp only [χ, hsingle j _ (show |(!₂[x, h j i, 1 / 2] : Space) 0 - petalCentre j| ≤ δ₀ by
        simpa using hx.trans (by linarith))]
      rw [(β j).one_of_mem_closedBall (by simpa [β, Real.dist_eq] using hx),
        Real.smoothTransition.one_of_one_le (by simp; linarith), one_mul]
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show ((den _)⁻¹ • (!₂[0, 0, c] : Space)) = !₂[0, 0, 2]
    simp only [den, vec, hone]
    ext k; fin_cases k <;> simp
    field_simp
  rw [framed_slabMap_id_image]
  ext z
  constructor
  · rintro ⟨hz, h0, h1⟩
    obtain ⟨z₁, hz₁, rfl⟩ := hs'.subset hz
    obtain ⟨i, c, hc, e⟩ := hwall j z₁ hz₁ (h0.trans (by linarith)) h1
    refine ⟨(z₁.proj 0, h j i), ⟨h0, i, rfl⟩, ?_⟩
    show (⟨!₂[z₁.proj 0, h j i, 1 / 2], !₂[0, 0, 2]⟩ : TangentBundle (𝓡 3) Space) = _
    rw [← hscale i (z₁.proj 0) c hc h0]
    conv_rhs => rw [e]
    rfl
  · rintro ⟨⟨x, y⟩, ⟨hx, i, rfl⟩, rfl⟩
    obtain ⟨c, hc, hmem⟩ := hon j i (x - petalCentre j) (hx.trans (by linarith))
    rw [add_sub_cancel] at hmem
    refine ⟨hs'.superset ⟨_, hmem, hscale i x c hc hx⟩, by simpa using hx, ?_⟩
    have := (hh j i).1
    simp
    linarith


/-- **A link of the handlebody is isotopic to one straight over all the holes**: in a low box and,
over short intervals about the centres, above the axis equal to straight flat lines at prescribed
heights. -/
theorem exists_cutsStraight (hg : 0 < g) (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    ∃ a : Fin g → ℕ, ∀ h : (j : Fin g) → Fin (a j) → ℝ, (∀ j, Injective (h j)) →
      (∀ j i, h j i ∈ Ioo (1 : ℝ) (3 / 2)) →
      ∃ (L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (ε : ℝ), L.IsIsotopic L' ∧
        0 < ε ∧ ε ≤ 1 / 4 ∧
        (∀ x ∈ (inSpace L').image,
          x 0 ∈ Icc (17 / 10 : ℝ) (3 * g + 13 / 10) ∧ |x 1| ≤ 3 / 2) ∧
        ∀ j, {z ∈ (inSpace L').support | |z.proj 0 - petalCentre j| ≤ ε ∧ 0 ≤ z.proj 1} =
          framed (𝓡 3) (slabMap id) ''
            planarLift {p | |p.1 - petalCentre j| ≤ ε ∧ ∃ i, p.2 = h j i} := by
  classical
  obtain ⟨L₁, hiso₁, hb₁⟩ := exists_boxSqueezed hg L
  obtain ⟨L₂, hiso₂, hnear₂, ht⟩ := exists_transversal_all L₁ (show (0 : ℝ) < 1 / 100 by norm_num)
  have hb₂ : ∀ x ∈ (inSpace L₂).image,
      x 0 ∈ Icc (7 / 4 : ℝ) (3 * g + 5 / 4) ∧ |x 1| ≤ 6 / 5 := fun x hx => by
    obtain ⟨y, hy, h0, h1⟩ := hnear₂ x hx
    obtain ⟨⟨a₁, a₂⟩, a₃⟩ := hb₁ y hy
    obtain ⟨b₁, b₂⟩ := abs_le.1 h0
    exact ⟨⟨by linarith, by linarith⟩, h1 ▸ a₃⟩
  refine ⟨fun j => ((inSpace L₂).image ∩ cutPlane (cutHole j).1 (cutHole j).2).ncard,
    fun h hinj hh => ?_⟩
  choose G δ hG hδ hδ4 hfix hkeep hline honly using fun j =>
    exists_cutMotion L₂ j (fun x hx => by linarith [(abs_le.1 (hb₂ x hx).2).2]) (ht j) rfl
      (hinj j) (hh j)
  have hdisj : Pairwise fun i k : Fin g => Disjoint (cutSlab i) (cutSlab k) := fun i k hik =>
    disjoint_left.2 fun x hi hk => hik (centre_unique hi.1 hk.1)
  have hF := IsEmbeddingFamily.add_disjoint hG isClosed_cutSlab hdisj hfix
  set F : ℝ → Space → Space := fun s z => z + ∑ k, (G k s z - z) with hFdef
  have hFin : ∀ {k x} s, x ∈ cutSlab k → F s x = G k s x ∧ G k s x ∈ cutSlab k :=
    fun {k x} s hx => ⟨IsEmbeddingFamily.add_disjoint_apply hfix
      (fun i hi h' => disjoint_left.1 (hdisj hi) h' hx) s, (hG k).mem_of_mem (hfix k) hx⟩
  obtain ⟨L₃, hL₃, hiso₃⟩ := exists_moved L₂ hF fun s => by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxs : ∃ k : Fin g, x ∈ cutSlab k
    · obtain ⟨k, hk⟩ := hxs
      rw [(hFin s hk).1]
      exact hkeep k s x hx
    · rw [show F s x = x from IsEmbeddingFamily.add_disjoint_fix hfix (not_exists.1 hxs) s]
      exact image_inSpace_subset L₂ hx
  -- near one cut only its motion acts
  have hloc : ∀ j, ∀ x : Space, (∀ k, k ≠ j → x ∉ cutSlab k) →
      F 1 x = G j 1 x ∧ ∀ v, tangentMap (𝓡 3) (𝓡 3) (F 1) (⟨x, v⟩ : TangentBundle (𝓡 3) Space) =
        tangentMap (𝓡 3) (𝓡 3) (G j 1) (⟨x, v⟩ : TangentBundle (𝓡 3) Space) := by
    intro j x hx
    have e : F 1 =ᶠ[𝓝 x] G j 1 := by
      filter_upwards [eventually_all.2 fun k => eventually_all.2 fun (hk : k ≠ j) =>
        (isClosed_cutSlab k).isOpen_compl.mem_nhds (hx k hk)] with y hy
      exact IsEmbeddingFamily.add_disjoint_apply hfix (fun k hk => hy k hk) 1
    refine ⟨e.eq_of_nhds, fun v => TotalSpace.ext e.eq_of_nhds (heq_of_eq ?_)⟩
    show mfderiv (𝓡 3) (𝓡 3) (F 1) x v = mfderiv (𝓡 3) (𝓡 3) (G j 1) x v
    rw [e.mfderiv_eq]
    rfl
  have hsupp₃ : (inSpace L₃).support = tangentMap (𝓡 3) (𝓡 3) (F 1) '' (inSpace L₂).support := by
    rw [hL₃, FramedLink.support_map]; rfl
  set δ₀ := (Finset.univ : Finset (Fin g)).inf' ⟨⟨0, hg⟩, Finset.mem_univ _⟩ δ with hδ₀
  have hδ0 : 0 < δ₀ := (Finset.lt_inf'_iff _).2 fun j _ => hδ j
  have hδle : ∀ j, δ₀ ≤ δ j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  have hδ40 : δ₀ ≤ 1 / 4 := (hδle ⟨0, hg⟩).trans (hδ4 _)
  -- the moved link near a cut
  have hwall : ∀ j, ∀ z ∈ (inSpace L₃).support, |z.proj 0 - petalCentre j| ≤ δ₀ → 0 ≤ z.proj 1 →
      ∃ i, ∃ c > 0, z =
        (⟨!₂[z.proj 0, h j i, 1 / 2], !₂[0, 0, c]⟩ : TangentBundle (𝓡 3) Space) := by
    intro j z hz h0 h1
    obtain ⟨⟨x, v⟩, hzw, rfl⟩ := hsupp₃.subset hz
    have hoth : ∀ k, k ≠ j → x ∉ cutSlab k := fun k hk hxk => by
      obtain ⟨e, hin⟩ := hFin 1 hxk
      exact hk (centre_unique hin.1 (by
        rw [← e]; exact h0.trans hδ40))
    obtain ⟨e, eT⟩ := hloc j x hoth
    rw [show (tangentMap (𝓡 3) (𝓡 3) (F 1) (⟨x, v⟩ : TangentBundle (𝓡 3) Space)).proj = F 1 x
      from rfl, e] at h0 h1 ⊢
    obtain ⟨i, c, hc, hv⟩ := honly j _ hzw (h0.trans (hδle j)) h1
    exact ⟨i, c, hc, (eT v).trans hv⟩
  have hon : ∀ j i r, |r| ≤ δ₀ → ∃ c > 0, (⟨!₂[petalCentre j + r, h j i, 1 / 2], !₂[0, 0, c]⟩ :
      TangentBundle (𝓡 3) Space) ∈ (inSpace L₃).support := by
    intro j i r hr
    obtain ⟨⟨x, v⟩, hzw, c, hc, e⟩ := hline j i r (hr.trans (hδle j))
    refine ⟨c, hc, hsupp₃.superset ⟨_, hzw, ?_⟩⟩
    have hoth : ∀ k, k ≠ j → x ∉ cutSlab k := fun k hk hxk => by
      have hproj : G j 1 x = !₂[petalCentre j + r, h j i, 1 / 2] := congrArg TotalSpace.proj e
      have hj : x ∉ cutSlab j := fun hj => disjoint_left.1 (hdisj hk) hxk hj
      rw [hfix j 1 x hj] at hproj
      refine hk (centre_unique hxk.1 ?_)
      rw [hproj]
      simpa using hr.trans hδ40
    rw [(hloc j x hoth).2 v]
    exact e
  obtain ⟨L₄, hiso₄, himg₄, hsec⟩ := exists_upright L₃ hδ0 hδ40 hh hwall hon
  refine ⟨L₄, δ₀ / 2, .trans _ _ _ hiso₁ (.trans _ _ _ hiso₂ (.trans _ _ _ hiso₃ hiso₄)),
    by linarith, by linarith, fun x hx => ?_, hsec⟩
  rw [himg₄, hL₃, FramedLink.image_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨⟨a₁, a₂⟩, a₃⟩ := hb₂ y hy
  by_cases hys : ∃ k : Fin g, y ∈ cutSlab k
  · obtain ⟨k, hk⟩ := hys
    obtain ⟨e, hin⟩ := hFin 1 hk
    show F 1 y 0 ∈ _ ∧ |F 1 y 1| ≤ _
    rw [e]
    obtain ⟨c₁, c₂⟩ := abs_le.1 hin.1
    obtain ⟨d₁, d₂⟩ := abs_le.1 hin.2.1
    have : (k : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    simp only [petalCentre] at c₁ c₂
    exact ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · show F 1 y 0 ∈ _ ∧ |F 1 y 1| ≤ _
    rw [show F 1 y = y from IsEmbeddingFamily.add_disjoint_fix hfix (not_exists.1 hys) 1]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

end Canon.BHMVPlanar

end
