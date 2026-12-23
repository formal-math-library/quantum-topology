import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.MovedPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CubeSqueeze
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepRescale

/-!
# A cube with straight rows brought into a small ball

Graphs that differ in the cube only and go on straight below and above it are moved by one motion
so that, in the column of height two about the origin, they consist of a small affine copy of the
cube's picture and straight rows that reach down and up to the ends of the column.

## Main results

* `Canon.Skein.exists_ballPosition`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (IsEnd exists_cubeSqueeze eventually_lt_one_sub restrict_ribbonSet)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A column is closed. -/
lemma isClosed_columnBox (a b : ℝ) : IsClosed (columnBox a b) := by
  have hc : ∀ k : Fin 3, Continuous fun z : Space => z k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  exact (isClosed_le (hc 0).abs continuous_const).inter
    ((isClosed_le (hc 2).abs continuous_const).inter
      ((isClosed_le continuous_const (hc 1)).inter (isClosed_le (hc 1) continuous_const)))

/-- The scaling by three followed by a translation along the first axis, as a motion. -/
lemma exists_tripling (c : ℝ) :
    ∃ Φ : AmbientIsotopy, ∀ z, Φ.toFun 1 z = (3 : ℝ) • z + !₂[c, 0, 0] := by
  set b : Space := !₂[c, 0, 0]
  refine ⟨⟨fun s z => Real.exp (s * Real.log 3) • z + s • b,
    fun s z => Real.exp (-(s * Real.log 3)) • (z - s • b), ?_, ?_, fun s z => ?_, fun s z => ?_,
    fun z => by simp⟩, fun z => by simp [Real.exp_log (by norm_num : (0 : ℝ) < 3)]⟩
  · exact ((Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const)).smul contDiff_snd).add
      (contDiff_fst.smul contDiff_const)
  · exact (Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const).neg).smul
      (contDiff_snd.sub (contDiff_fst.smul contDiff_const))
  · show Real.exp (-(s * Real.log 3)) • (Real.exp (s * Real.log 3) • z + s • b - s • b) = z
    rw [add_sub_cancel_right, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  · show Real.exp (s * Real.log 3) • Real.exp (-(s * Real.log 3)) • (z - s • b) + s • b = z
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, sub_add_cancel]

/-- Graphs with straight rows below and above the cube are moved into a position in which, in the
column of height two, they show a copy of their picture in the cube shrunk by `σ` about
`(c, 0, 0)` and straight rows; outside the copy they still agree where they agreed. -/
theorem exists_ballPosition {ι : Type*} [Finite ι]
    (T : ι → ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) {s t : List (TangleEnd κ)}
    {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ i, ∀ z ∈ ((RibbonPicture.ofGraph (T i).1).restrict {z | ∀ k, |z k| ≤ 1}).points,
      |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1)
    (hrow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (T i).1) s x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph (T i).1) t x' 1 (1 + δ))
    {c σ η : ℝ} (hc : 0 ≤ c) (hc' : c + σ ≤ 1) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) (hη : 0 < η)
    (hη' : η ≤ δ / 8) (hη1 : η ≤ 1) :
    ∃ T' : ι → ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space, ∀ i,
      (T i).IsIsotopic (T' i) ∧
      IsStraightRow (RibbonPicture.ofGraph (T' i).1) s (fun j => c + σ * x j) (-1)
        (-(σ * (1 + η))) ∧
      IsStraightRow (RibbonPicture.ofGraph (T' i).1) t (fun j => c + σ * x' j) (σ * (1 + η)) 1 ∧
      (RibbonPicture.ofGraph (T' i).1).restrict
          (columnBox (-(σ * (1 + η))) (σ * (1 + η))) =
        ((RibbonPicture.ofGraph (T i).1).restrict (columnBox (-(1 + η)) (1 + η))).map
          (axisAffine (fun _ => σ) !₂[c, 0, 0]) ∧
      ∀ j, (RibbonPicture.ofGraph (T i).1).restrict {z | ∀ k, |z k| ≤ 1}ᶜ =
          (RibbonPicture.ofGraph (T j).1).restrict {z | ∀ k, |z k| ≤ 1}ᶜ →
        (RibbonPicture.ofGraph (T' i).1).restrict
            (axisAffine (fun _ => σ) !₂[c, 0, 0] '' closedBox)ᶜ =
          (RibbonPicture.ofGraph (T' j).1).restrict
            (axisAffine (fun _ => σ) !₂[c, 0, 0] '' closedBox)ᶜ := by
  set P := fun i => RibbonPicture.ofGraph (T i).1 with hPdef
  set E := columnBox (-(1 + δ)) (1 + δ) with hE
  -- what meets the long column
  have hcoup : ∀ i, ∀ q ∈ (P i).coupons, ∀ p, q.1 p ∈ E →
      ∀ p', |q.1 p' 0| < 1 ∧ |q.1 p' 1| ≤ 1 ∧ |q.1 p' 2| < 1 := by
    intro i q hq p hp p'
    have hC : q ∈ ((P i).restrict {z | ∀ k, |z k| ≤ 1}).coupons := by
      rcases le_or_gt |q.1 p 1| 1 with h1 | h1
      · refine ⟨hq, p, fun k => ?_⟩
        fin_cases k
        exacts [hp.1, h1, hp.2.1]
      rcases lt_abs.1 h1 with h1 | h1
      · exact absurd (show q ∈ ((P i).restrict (columnBox 1 (1 + δ))).coupons from
          ⟨hq, p, hp.1, hp.2.1, h1.le, hp.2.2.2⟩) ((hrow i).2.coupons ▸ notMem_empty q)
      · exact absurd (show q ∈ ((P i).restrict (columnBox (-(1 + δ)) (-1))).coupons from
          ⟨hq, p, hp.1, hp.2.1, hp.2.2.1, by linarith⟩) ((hrow i).1.coupons ▸ notMem_empty q)
    exact hin i _ (.inr (mem_iUnion₂.2 ⟨q, hC, p', rfl⟩))
  have hside : ∀ i, ∀ z ∈ (P i).points, z ∈ E → |z 0| < 1 ∧ |z 2| < 1 := by
    intro i z hz hzE
    rcases hz with hz | hz
    · rcases le_or_gt |z 1| 1 with h1 | h1
      · have := hin i z (.inl (by
          rw [restrict_ribbonSet]
          refine ⟨hz, fun k => ?_⟩
          fin_cases k
          exacts [hzE.1, h1, hzE.2.1]))
        exact ⟨this.1, this.2.2⟩
      rcases lt_abs.1 h1 with h1 | h1
      · obtain ⟨j, hj⟩ := (hrow i).2.exists_place hz ⟨hzE.1, hzE.2.1, h1.le, hzE.2.2.2⟩
        rw [hj]
        exact ⟨by simpa using (hrow i).2.abs_lt j, by simp⟩
      · obtain ⟨j, hj⟩ := (hrow i).1.exists_place hz ⟨hzE.1, hzE.2.1, hzE.2.2.1, by linarith⟩
        rw [hj]
        exact ⟨by simpa using (hrow i).1.abs_lt j, by simp⟩
    · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hz
      exact ⟨(hcoup i q hq p hzE p).1, (hcoup i q hq p hzE p).2.2⟩
  obtain ⟨a, ha0, ha1, hbound⟩ : ∃ a, 0 ≤ a ∧ a < 1 ∧
      ∀ i, ∀ z ∈ (P i).points, z ∈ E → |z 0| < a ∧ |z 2| < a := by
    set K := ⋃ i, (T i).1.image ∩ E
    have hK : IsCompact K := isCompact_iUnion fun i =>
      (T i).1.isCompact_image.inter_right (isClosed_columnBox _ _)
    have hmem : ∀ z ∈ K, |z 0| < 1 ∧ |z 2| < 1 := fun z hz => by
      obtain ⟨i, hz, hzE⟩ := mem_iUnion.1 hz
      exact hside i z (by simpa [P, RibbonPicture.points_ofGraph] using hz) hzE
    have hc : ∀ k : Fin 3, Continuous fun z : Space => |z k| := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs
    obtain ⟨ε₀, ⟨⟨h0, h2⟩, hε₀⟩, hε₁⟩ :=
      (((eventually_lt_one_sub hK (hc 0).continuousOn fun z hz => (hmem z hz).1).and
        (eventually_lt_one_sub hK (hc 2).continuousOn fun z hz => (hmem z hz).2)).and
        self_mem_nhdsWithin).and (Ioo_mem_nhdsGT one_pos) |>.exists
    have hε₀' : 0 < ε₀ := hε₀
    refine ⟨1 - ε₀, by linarith [hε₁.2], by linarith, fun i z hz hzE => ?_⟩
    have hzK : z ∈ K := mem_iUnion.2 ⟨i, by simpa [P, RibbonPicture.points_ofGraph] using hz, hzE⟩
    exact ⟨h0 z hzK, h2 z hzK⟩
  -- the motion
  obtain ⟨h, f, hh, hf, hf', hflin, hfout, hhW, hhlin⟩ :=
    exists_cubeSqueeze (δ := δ) (ε := σ / 3) hδ ha0 ha1 (by linarith) (by linarith)
  obtain ⟨Φ, hΦ⟩ := exists_tripling c
  choose T₁ hT₁ hP₁ using fun i => (T i).exists_moved hh
  choose T₂ hT₂ hP₂ using fun i => (T₁ i).exists_moved_ambient Φ
  refine ⟨T₂, fun i => ⟨Relation.EqvGen.trans _ _ _ (hT₁ i) (hT₂ i), ?_⟩⟩
  have hΦd : Differentiable ℝ (Φ.toFun 1) :=
    (Φ.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hhd : MDifferentiable (𝓡 3) (𝓡 3) h := by
    obtain ⟨Ψ, -, -, -, rfl, -⟩ := hh
    exact (Ψ 1).contMDiff.mdifferentiable (by simp)
  set k : Space → Space := Φ.toFun 1 ∘ h with hk
  have hQ : ∀ i, RibbonPicture.ofGraph (T₂ i).1 = (P i).map k := fun i => by
    rw [hP₂, hP₁]
    exact RibbonPicture.map_map _ hhd hΦd.mdifferentiable
  set g : ℝ → ℝ := fun y => 3 * f y with hg
  have hgmono : StrictMono g :=
    (strictMono_of_deriv_pos hf').const_mul (by norm_num : (0 : ℝ) < 3)
  have hglin : ∀ y, |y| ≤ 1 + δ / 4 → g y = σ * y := fun y hy => by
    show 3 * f y = _
    rw [hflin y hy]; ring
  set O : Set Space := {v | |v 0| < a ∧ |v 1| < 1 + δ / 2 ∧ |v 2| < a} with hOdef
  have hO : IsOpen O := by
    have hc : ∀ k : Fin 3, Continuous fun z : Space => |z k| := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs
    exact (isOpen_lt (hc 0) continuous_const).inter
      ((isOpen_lt (hc 1) continuous_const).inter (isOpen_lt (hc 2) continuous_const))
  have hkO : ∀ v ∈ O, k v = !₂[c + σ * v 0, g (v 1), σ * v 2] := fun v hv => by
    show Φ.toFun 1 (h v) = _
    rw [hΦ, hhlin v hv.1.le hv.2.1.le hv.2.2.le]
    ext l
    fin_cases l <;> simp [g] <;> ring
  have hdk : ∀ v ∈ O, ∀ w : Space, fderiv ℝ k v w =
      !₂[σ * w 0, 3 * deriv f (v 1) * w 1, σ * w 2] := by
    intro v hv w
    have hd : HasFDerivAt k (axisScale ![σ, 3 * deriv f (v 1), σ]) v := by
      refine HasFDerivAt.congr_of_eventuallyEq ?_
        (eventuallyEq_of_mem (hO.mem_nhds hv) fun u hu => hkO u hu)
      refine hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_piLp 2).2 fun l => ?_)
      rw [hasFDerivWithinAt_univ]
      have hp : ∀ l : Fin 3, HasFDerivAt (fun u : Space => u l)
          (EuclideanSpace.proj (𝕜 := ℝ) l) v := fun l =>
        (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt
      fin_cases l
      · refine (((hp 0).const_mul σ).const_add c).congr_fderiv ?_
        ext w; simp
      · refine ((((hf.differentiable (by simp) (v 1)).hasDerivAt).comp_hasFDerivAt v
          (hp 1)).const_mul 3).congr_fderiv ?_
        ext w; simp [mul_assoc]
      · refine ((hp 2).const_mul σ).congr_fderiv ?_
        ext w; simp
    rw [hd.fderiv]
    ext l
    fin_cases l <;> simp
  -- only the long column comes into the column of height two
  have hinto : ∀ i, ∀ v ∈ (P i).points, k v ∈ columnBox (-1) 1 → v ∈ E ∧ v ∈ O := by
    intro i v hv hkv
    have e : k v = (3 : ℝ) • h v + !₂[c, 0, 0] := hΦ _
    rw [e] at hkv
    have h0 := abs_le.1 (show |3 * h v 0 + c| ≤ 1 by simpa using hkv.1)
    have h2 := abs_le.1 (show |3 * h v 2| ≤ 1 by simpa using hkv.2.1)
    have h1 : 3 * h v 1 ∈ Icc (-1 : ℝ) 1 := by simpa using hkv.2.2
    obtain ⟨hv0, hv1, hv2⟩ := hhW v (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
    have hvE : v ∈ E :=
      ⟨hv0.le, hv2.le, by linarith [(abs_lt.1 hv1).1], by linarith [(abs_lt.1 hv1).2]⟩
    exact ⟨hvE, (hbound i v hv hvE).1, hv1, (hbound i v hv hvE).2⟩
  have hcol : ∀ v ∈ O, (|v 0| ≤ 1 ∧ |v 2| ≤ 1) ∧ |c + σ * v 0| ≤ 1 ∧ |σ * v 2| ≤ 1 := by
    intro v hv
    have h0 : |v 0| ≤ 1 := hv.1.le.trans ha1.le
    have h2 : |v 2| ≤ 1 := hv.2.2.le.trans ha1.le
    refine ⟨⟨h0, h2⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩
    · nlinarith [abs_le.1 h0]
    · nlinarith [abs_le.1 h0]
    · rw [abs_mul, abs_of_pos hσ]
      nlinarith [abs_nonneg (v 2)]
  have hσ1 : σ * (1 + η) ≤ 1 := by nlinarith
  have hg1 : g (1 + η) = σ * (1 + η) ∧ g (-(1 + η)) = -(σ * (1 + η)) :=
    ⟨hglin _ (by rw [abs_of_pos (by linarith : 0 < 1 + η)]; linarith),
      by rw [hglin _ (by rw [abs_neg, abs_of_pos (by linarith : 0 < 1 + η)]; linarith)]; ring⟩
  have hg2 : g (1 + δ / 2) = 3 * (1 + δ / 2) ∧ g (-(1 + δ / 2)) = -(3 * (1 + δ / 2)) := by
    have hp : (0 : ℝ) < 1 + δ / 2 := by linarith
    exact ⟨by simp [g, hfout _ (abs_of_pos hp).ge],
      by simp only [g]; rw [hfout (-(1 + δ / 2)) (by rw [abs_neg, abs_of_pos hp])]; ring⟩
  have hrows : ∀ (s : List (TangleEnd κ)) (x : Fin s.length → ℝ) (A B A' B' : ℝ),
      IsStraightRow (P i) s x A B → (-1 ≤ A') → (B' ≤ 1) →
      (∀ y, |y| < 1 + δ / 2 → g y ∈ Icc A' B' → y ∈ Icc A B) →
      (∀ y ∈ Icc A' B', ∃ y₀ ∈ Icc A B, |y₀| < 1 + δ / 2 ∧ g y₀ = y) →
      (Icc A B ⊆ Icc (-(1 + δ)) (1 + δ)) →
      IsStraightRow (RibbonPicture.ofGraph (T₂ i).1) s (fun j => c + σ * x j) A' B' := by
    intro s x A B A' B' hR hA hB hback hsurj hsub
    refine ⟨fun p q hpq => by simpa [mul_lt_mul_iff_right₀ hσ] using hR.strictMono hpq,
      fun j => ?_, ?_, fun j y hy => ?_, ?_⟩
    · have := abs_lt.1 (hR.abs_lt j)
      exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    · refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
      rw [hQ] at hq
      obtain ⟨⟨q, hq, rfl⟩, p, hp⟩ := hq
      obtain ⟨hvE, hvO⟩ := hinto i (q.1 p) (.inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩))
        (columnBox_subset hA hB hp)
      have hy : g (q.1 p 1) ∈ Icc A' B' := by simpa [hkO _ hvO] using hp.2.2
      exact eq_empty_iff_forall_notMem.1 hR.coupons q
        ⟨hq, p, hvE.1, hvE.2.1, hback _ hvO.2.1 hy⟩
    · obtain ⟨y₀, hy₀, hy₀', rfl⟩ := hsurj y hy
      obtain ⟨d, hd, he⟩ := hR.covered j y₀ hy₀
      have hz := hbound i _ (.inl ⟨d, hd, rfl⟩) (he ▸ ⟨by simpa using (hR.abs_lt j).le, by simp,
        by simpa using hsub hy₀⟩)
      rw [hQ]
      refine ⟨_, ⟨d, hd, rfl⟩, ?_⟩
      show k d.framed.proj = _
      rw [hkO _ ⟨hz.1, by rw [he]; simpa using hy₀', hz.2⟩, he]
      ext l
      fin_cases l <;> simp
    · intro d' hd' hU
      rw [hQ] at hd'
      obtain ⟨d, hd, rfl⟩ := hd'
      change k d.framed.proj ∈ columnBox A' B' at hU
      obtain ⟨hvE, hvO⟩ := hinto i _ (.inl ⟨d, hd, rfl⟩) (columnBox_subset hA hB hU)
      have hy : g (d.framed.proj 1) ∈ Icc A' B' := by simpa [hkO _ hvO] using hU.2.2
      obtain ⟨j, h0, h2, ⟨hw2, hcross⟩, ⟨hcol', hdir⟩, hv0, hv2⟩ := hR.straight d hd
        ⟨hvE.1, hvE.2.1, hback _ hvO.2.1 hy⟩
      have hproj : d.direction.proj = d.framed.proj := RibbonPicture.direction_proj _ d hd
      have hcoord : ∀ (b : TangentBundle (𝓡 3) Space), b.proj = d.framed.proj →
          coord 0 (tangentMap (𝓡 3) (𝓡 3) k b) = σ * coord 0 b ∧
          coord 1 (tangentMap (𝓡 3) (𝓡 3) k b) =
            3 * deriv f (d.framed.proj 1) * coord 1 b ∧
          coord 2 (tangentMap (𝓡 3) (𝓡 3) k b) = σ * coord 2 b := by
        rintro ⟨q, w⟩ (hb : q = d.framed.proj)
        subst hb
        have e : ∀ l, coord l (tangentMap (𝓡 3) (𝓡 3) k ⟨d.framed.proj, w⟩) =
            fderiv ℝ k d.framed.proj (w : Space) l := fun l => by
          show EuclideanSpace.proj l (mfderiv (𝓡 3) (𝓡 3) k d.framed.proj w) = _
          rw [mfderiv_eq_fderiv]
          rfl
        refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> erw [hdk _ hvO] <;> simp [coord]
      obtain ⟨v0, v1, v2⟩ := hcoord d.direction hproj
      obtain ⟨w0, w1, w2⟩ := hcoord d.framed rfl
      have hpos : 0 < 3 * deriv f (d.framed.proj 1) := by linarith [hf' (d.framed.proj 1)]
      refine ⟨j, ?_, ?_, ⟨?_, ?_⟩, ⟨hcol', ?_⟩, ?_, ?_⟩
      · show k d.framed.proj 0 = _
        simp [hkO _ hvO, h0]
      · show k d.framed.proj 2 = _
        simp [hkO _ hvO, h2]
      · show coord 2 (tangentMap (𝓡 3) (𝓡 3) k d.framed) = 0
        rw [w2, hw2, mul_zero]
      · show 0 < coord 0 (tangentMap (𝓡 3) (𝓡 3) k d.direction) *
            coord 1 (tangentMap (𝓡 3) (𝓡 3) k d.framed) -
          coord 1 (tangentMap (𝓡 3) (𝓡 3) k d.direction) *
            coord 0 (tangentMap (𝓡 3) (𝓡 3) k d.framed)
        rw [v0, v1, w0, w1]
        have := mul_pos (mul_pos hσ hpos) hcross
        linarith
      · show bif (s.get j).2 then 0 < coord 1 (tangentMap (𝓡 3) (𝓡 3) k d.direction)
          else coord 1 (tangentMap (𝓡 3) (𝓡 3) k d.direction) < 0
        rw [v1]
        cases hb : (s.get j).2 <;> simp only [hb, cond_true, cond_false] at hdir ⊢
        exacts [mul_neg_of_pos_of_neg hpos hdir, mul_pos hpos hdir]
      · show coord 0 (tangentMap (𝓡 3) (𝓡 3) k d.direction) = 0
        rw [v0, hv0, mul_zero]
      · show coord 2 (tangentMap (𝓡 3) (𝓡 3) k d.direction) = 0
        rw [v2, hv2, mul_zero]
  have hgc : Continuous g := continuous_const.mul hf.continuous
  refine ⟨hrows s x (-(1 + δ)) (-1) _ _ (hrow i).1 le_rfl (by nlinarith) (fun y hy hgy => ?_)
    (fun y hy => ?_) (Icc_subset_Icc le_rfl (by linarith)),
    hrows t x' 1 (1 + δ) _ _ (hrow i).2 (by nlinarith) le_rfl (fun y hy hgy => ?_)
    (fun y hy => ?_) (Icc_subset_Icc (by linarith) le_rfl), ?_, fun j hij => ?_⟩
  · refine ⟨by linarith [(abs_lt.1 hy).1], ?_⟩
    have : y ≤ -(1 + η) := hgmono.le_iff_le.1 (hg1.2 ▸ hgy.2)
    linarith
  · obtain ⟨y₀, hy₀, rfl⟩ := intermediate_value_Icc (by linarith : -(1 + δ / 2) ≤ -(1 + η))
      hgc.continuousOn ⟨by rw [hg2.2]; linarith [hy.1], hg1.2 ▸ hy.2⟩
    refine ⟨y₀, ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩,
      abs_lt.2 ⟨lt_of_le_of_ne hy₀.1 fun e => ?_, by linarith [hy₀.2]⟩, rfl⟩
    rw [← e, hg2.2] at hy
    linarith [hy.1]
  · refine ⟨?_, by linarith [(abs_lt.1 hy).2]⟩
    have : 1 + η ≤ y := hgmono.le_iff_le.1 (hg1.1 ▸ hgy.1)
    linarith
  · obtain ⟨y₀, hy₀, rfl⟩ := intermediate_value_Icc (by linarith : 1 + η ≤ 1 + δ / 2)
      hgc.continuousOn ⟨hg1.1 ▸ hy.1, by rw [hg2.1]; linarith [hy.2]⟩
    refine ⟨y₀, ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩,
      abs_lt.2 ⟨by linarith [hy₀.1], lt_of_le_of_ne hy₀.2 fun e => ?_⟩, rfl⟩
    rw [e, hg2.1] at hy
    linarith [hy.2]
  · rw [hQ, RibbonPicture.restrict_map,
      (P i).restrict_congr (U' := columnBox (-(1 + η)) (1 + η)) fun v hv => ?_]
    · refine RibbonPicture.map_congr_germ
        (fun d hd => RibbonPicture.direction_proj _ d hd.1) fun v hv => ?_
      obtain ⟨hE', h1⟩ : v ∈ E ∧ |v 1| ≤ 1 + η := by
        rcases hv with hv | hv
        · rw [restrict_ribbonSet] at hv
          exact ⟨columnBox_subset (by linarith) (by linarith) hv.2, abs_le.2 hv.2.2.2⟩
        · obtain ⟨q, ⟨hq, p, hp⟩, p', rfl⟩ := mem_iUnion₂.1 hv
          obtain ⟨h0, h1, h2⟩ :=
            hcoup i q hq p (columnBox_subset (by linarith) (by linarith) hp) p'
          exact ⟨⟨h0.le, h2.le, by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩,
            by linarith⟩
      obtain ⟨h0, h2⟩ := hbound i v (RibbonPicture.points_restrict_subset _ _ hv) hE'
      have hopen : {u : Space | |u 1| < 1 + δ / 4} ∩ O ∈ 𝓝 v :=
        inter_mem ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs
          continuous_const).mem_nhds (show |v 1| < 1 + δ / 4 by linarith))
          (hO.mem_nhds ⟨h0, by linarith, h2⟩)
      filter_upwards [hopen] with u hu
      rw [hkO u hu.2, hglin _ hu.1.le]
      ext l
      fin_cases l <;> simp [add_comm]
    · constructor
      · intro hkv
        obtain ⟨hvE, hvO⟩ := hinto i v hv (columnBox_subset (by linarith) hσ1 hkv)
        have hy : g (v 1) ∈ Icc (-(σ * (1 + η))) (σ * (1 + η)) := by
          simpa [hkO _ hvO] using hkv.2.2
        exact ⟨hvE.1, hvE.2.1, hgmono.le_iff_le.1 (hg1.2 ▸ hy.1),
          hgmono.le_iff_le.1 (hg1.1 ▸ hy.2)⟩
      · intro hvK
        obtain ⟨h0, h2⟩ := hbound i v hv (columnBox_subset (by linarith) (by linarith) hvK)
        have hvO : v ∈ O := ⟨h0, abs_lt.2 ⟨by linarith [hvK.2.2.1], by linarith [hvK.2.2.2]⟩, h2⟩
        obtain ⟨-, hc0, hc2⟩ := hcol v hvO
        show k v ∈ columnBox _ _
        rw [hkO _ hvO]
        exact ⟨by simpa using hc0, by simpa using hc2,
          by simpa using hg1.2 ▸ hgmono.monotone hvK.2.2.1,
          by simpa using hg1.1 ▸ hgmono.monotone hvK.2.2.2⟩
  · have hpre : ∀ i, ∀ v ∈ (P i).points,
        k v ∈ (axisAffine (fun _ => σ) !₂[c, 0, 0] '' closedBox)ᶜ ↔
          v ∈ ({z : Space | ∀ k, |z k| ≤ 1})ᶜ := by
      intro i v hv
      refine not_congr ⟨?_, fun hvC => ⟨v, hvC, ?_⟩⟩
      · rintro ⟨u, hu, he⟩
        have hu1 : |u 1| ≤ 1 + δ / 4 := (hu 1).trans (by linarith)
        have hmid : k v ∈ columnBox (-1) 1 := by
          rw [← he]
          refine ⟨?_, ?_, ?_⟩
          · have := abs_le.1 (hu 0)
            exact abs_le.2 ⟨by simp; nlinarith, by simp; nlinarith⟩
          · have := abs_le.1 (hu 2)
            exact abs_le.2 ⟨by simp; nlinarith, by simp; nlinarith⟩
          · have := abs_le.1 (hu 1)
            exact ⟨by simp; nlinarith, by simp; nlinarith⟩
        obtain ⟨-, hvO⟩ := hinto i v hv hmid
        rw [hkO _ hvO] at he
        intro l
        fin_cases l
        · have := congrArg (fun z : Space => z 0) he
          simp [add_comm c, hσ.ne'] at this
          simpa [← this] using hu 0
        · have := congrArg (fun z : Space => z 1) he
          simp [← hglin _ hu1] at this
          simpa [← hgmono.injective this] using hu 1
        · have := congrArg (fun z : Space => z 2) he
          simp [hσ.ne'] at this
          simpa [← this] using hu 2
      · obtain ⟨h0, h2⟩ := hbound i v hv ⟨hvC 0, hvC 2, by linarith [(abs_le.1 (hvC 1)).1],
          by linarith [(abs_le.1 (hvC 1)).2]⟩
        rw [hkO v ⟨h0, (hvC 1).trans_lt (by linarith), h2⟩,
          hglin _ ((hvC 1).trans (by linarith))]
        ext l
        fin_cases l <;> simp [add_comm]
    rw [hQ, hQ, RibbonPicture.restrict_map, RibbonPicture.restrict_map,
      (P i).restrict_congr
        (U := k ⁻¹' (axisAffine (fun _ => σ) !₂[c, 0, 0] '' closedBox)ᶜ)
        (U' := {z : Space | ∀ k, |z k| ≤ 1}ᶜ) (hpre i),
      (P j).restrict_congr
        (U := k ⁻¹' (axisAffine (fun _ => σ) !₂[c, 0, 0] '' closedBox)ᶜ)
        (U' := {z : Space | ∀ k, |z k| ≤ 1}ᶜ) (hpre j)]
    exact congrArg _ hij

end Canon.Skein

end
