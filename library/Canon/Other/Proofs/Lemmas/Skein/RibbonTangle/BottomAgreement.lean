import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.MotionBand
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepBottom

/-!
# Isotopic tangles agree near the horizontal faces

Along an isotopy relative to the free ends the picture of a tangle is constant in some strips at
the bottom and at the top face. So isotopic tangles meet the faces in the same points, and drawings
of isotopic tangles are drawings of diagrams with one list of bottom ends.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G G' : Tangle κ Coupon}

/-- The points of space below a height a little above the bottom face. -/
def bottomStrip (ε : ℝ) : Set Space := {z | z 1 < -1 + ε}

/-- The points of space beyond heights a little inside the bottom and the top face. -/
def endStrips (ε : ℝ) : Set Space := {z | 1 - ε < |z 1|}

/-- Narrower strips at the faces are smaller. -/
lemma endStrips_mono {ε ε' : ℝ} (h : ε ≤ ε') : endStrips ε ⊆ endStrips ε' :=
  fun z (hz : 1 - ε < |z 1|) => show 1 - ε' < |z 1| by linarith

/-- The strip at the bottom lies in the strips at the faces. -/
lemma bottomStrip_subset_endStrips (ε : ℝ) : bottomStrip ε ⊆ endStrips ε :=
  fun z (hz : z 1 < -1 + ε) => show 1 - ε < |z 1| by linarith [neg_le_abs (z 1)]

/-- Pictures that agree in a region agree in every smaller one. -/
lemma restrict_eq_of_subset {P Q : SpacePicture κ Coupon} {U V : Set Space} (hUV : U ⊆ V)
    (h : P.restrict V = Q.restrict V) : P.restrict U = Q.restrict U := by
  have key : ∀ R : SpacePicture κ Coupon, R.restrict U = (R.restrict V).restrict U := fun R =>
    Prod.ext (Set.ext fun _ => ⟨fun h => ⟨⟨h.1, hUV h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩)
      (Set.ext fun _ => ⟨fun ⟨hc, p, hp⟩ => ⟨⟨hc, p, hUV hp⟩, p, hp⟩, fun h => ⟨h.1.1, h.2⟩⟩)
  rw [key P, key Q, h]

/-- A compact piece of a continuous curve in the cube stays off some strips at the faces. -/
lemma eventually_notMem_endStrips {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → Space} (hf : ContinuousOn f K) (hmem : ∀ x ∈ K, f x ∈ modelBox) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, f x ∉ endStrips ε := by
  filter_upwards [eventually_lt_one_sub hK
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hf).abs
    fun x hx => hmem x hx 1] with ε hε y hy h
  exact (hε y hy).not_ge (le_of_lt h)

namespace Motion

variable (m : Motion G G')

include m in
/-- Near the horizontal faces the last tangle of a motion shows nothing new. -/
lemma eventually_restrict_subset : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ((RibbonPicture.ofGraph G').restrict (endStrips ε)).ribbons ⊆
        ((RibbonPicture.ofGraph G).restrict (endStrips ε)).ribbons ∧
      ((RibbonPicture.ofGraph G').restrict (endStrips ε)).coupons = ∅ := by
  obtain ⟨η, hη, hfix⟩ := m.fixed_ends
  obtain ⟨eL, eE, eC, -, hκ, -, hl, he, hc, -⟩ := m.exists_equiv_one
  set K : Fin G.numEdges → Set ℝ := fun i =>
    Icc 0 1 \ ⋃ b ∈ {b : Fin 2 | IsFreeEnd G i b}, Metric.ball ((b : ℕ) : ℝ) η
  have hK : ∀ i, IsCompact (K i) := fun i =>
    isCompact_Icc.diff ((isOpen_biUnion fun _ _ => Metric.isOpen_ball))
  have hcont : ∀ i, ContinuousOn (fun t => (m.edge i (1, t)).proj) (Icc (0 : ℝ) 1) := fun i =>
    (FiberBundle.continuous_proj _ _).comp_continuousOn
      ((m.smooth_edge i).continuousOn.comp (by fun_prop) fun t ht => ⟨mem_univ _, ht⟩)
  filter_upwards [
    eventually_all.2 fun i => eventually_notMem_endStrips (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (f := fun t => (m.loop i (1, t)).proj)
      ((FiberBundle.continuous_proj _ _).comp
        ((m.smooth_loop i).continuous.comp (by fun_prop))).continuousOn
      (fun t _ => m.loop_mem i 1 t),
    eventually_all.2 fun i => eventually_notMem_endStrips (hK i) ((hcont i).mono sdiff_subset)
      (fun t ht => m.band_proj_mem (σ := Sum.inr i) ht.1 (fun ⟨j, b, hj, hb, hfree⟩ => by
        obtain rfl := Sum.inr_injective hj
        exact ht.2 (mem_biUnion hfree (hb ▸ Metric.mem_ball_self hη))) 1),
    eventually_all.2 fun c =>
      eventually_notMem_endStrips (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1))
      (f := fun p => m.coupon c (1, p))
      ((m.smooth_coupon c).continuous.comp (by fun_prop)).continuousOn
      (fun p hp => m.coupon_mem c 1 p hp)] with ε hloop hedge hcoupon
  refine ⟨?_, eq_empty_iff_forall_notMem.2 ?_⟩
  · rintro d ⟨hd, hlow⟩
    refine ⟨?_, hlow⟩
    obtain ⟨e, t, ht, r, hr, rfl⟩ := hd
    rcases e with j | j
    · obtain ⟨i, rfl⟩ := eL.surjective j
      refine absurd ?_ (hloop i (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
      show (m.loop i (1, Int.fract t)).proj ∈ endStrips ε
      rw [← hl i, show Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring]
      have e := band_add_int G' (eL i) t (-⌊t⌋)
      change G'.loop (eL i) _ = G'.loop (eL i) t at e
      rw [e]
      exact hlow
    · obtain ⟨i, rfl⟩ := eE.surjective j
      obtain ⟨b, hb, htb⟩ : ∃ b, IsFreeEnd G i b ∧ |t - ((b : ℕ) : ℝ)| < η := by
        by_contra hno
        push Not at hno
        refine hedge i t ⟨ht, fun hm => ?_⟩ ?_
        · obtain ⟨b, hb, hmb⟩ := mem_iUnion₂.1 hm
          rw [Metric.mem_ball, Real.dist_eq] at hmb
          exact (hno b hb).not_gt hmb
        · show (m.edge i (1, t)).proj ∈ endStrips ε
          rw [← he i t ht]
          exact hlow
      have hband : ∀ u ∈ Icc (0 : ℝ) 1, |u - ((b : ℕ) : ℝ)| < η →
          G'.edge (eE i) u = G.edge i u := fun u hu hlt =>
        (he i u hu).trans (hfix i b hb 1 u hu hlt)
      have hv : G'.velocity (Sum.inr (eE i)) t = G.velocity (Sum.inr i) t := by
        have hev : G'.curve (Sum.inr (eE i)) =ᶠ[𝓝[Icc (0 : ℝ) 1] t] G.curve (Sum.inr i) := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt (f := fun u : ℝ => |u - ((b : ℕ) : ℝ)|) (by fun_prop)
              continuous_const).mem_nhds htb)] with u hu hlt
          exact congrArg Bundle.TotalSpace.proj (hband u hu hlt)
        exact congrArg (fun L => L (1 : ℝ))
          (hev.mfderivWithin_eq (I := 𝓘(ℝ)) (I' := 𝓡 3)
            (congrArg Bundle.TotalSpace.proj (hband t ht htb)))
      exact ⟨Sum.inr i, t, ht, r, hr, Prod.ext (hband t ht htb) (Prod.ext
        (congrArg₂ (fun (x : Space) (v : Space) =>
            (⟨x, r • v⟩ : TangentBundle (𝓡 3) Space))
          (congrArg Bundle.TotalSpace.proj (hband t ht htb)) hv) (hκ i))⟩
  · rintro _ ⟨⟨c, rfl⟩, p, hp⟩
    obtain ⟨c, rfl⟩ := eC.surjective c
    refine hcoupon c p p.2 ?_
    show m.coupon c (1, (p : ℝ × ℝ)) ∈ endStrips ε
    rw [← hc c p p.2]
    exact hp

include m in
/-- Along a motion the picture is constant in some strips at the horizontal faces. -/
lemma eventually_restrict_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (RibbonPicture.ofGraph G').restrict (endStrips ε) =
      (RibbonPicture.ofGraph G).restrict (endStrips ε) := by
  obtain ⟨m'⟩ := m.nonempty_symm
  filter_upwards [m.eventually_restrict_subset, m'.eventually_restrict_subset] with ε h h'
  exact Prod.ext (h.1.antisymm h'.1) (h.2.trans h'.2.symm)

end Motion

/-- Tangles isotopic relative to their free ends have the same picture in some strips at the
horizontal faces. -/
theorem RelIsotopic.exists_restrict_endStrips_eq (h : RelIsotopic G G') : ∃ ε > (0 : ℝ),
    (RibbonPicture.ofGraph G').restrict (endStrips ε) =
      (RibbonPicture.ofGraph G).restrict (endStrips ε) := by
  induction h with
  | rel S S' h =>
    obtain ⟨m⟩ := h
    obtain ⟨ε, he, hε⟩ := (m.eventually_restrict_eq.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, he⟩
  | refl S => exact ⟨1, one_pos, rfl⟩
  | symm S S' _ ih =>
    obtain ⟨ε, hε, he⟩ := ih
    exact ⟨ε, hε, he.symm⟩
  | trans S S' S'' _ _ ih ih' =>
    obtain ⟨ε, hε, he⟩ := ih
    obtain ⟨ε', hε', he'⟩ := ih'
    exact ⟨min ε ε', lt_min hε hε',
      (restrict_eq_of_subset (endStrips_mono (min_le_right ε ε')) he').trans
        (restrict_eq_of_subset (endStrips_mono (min_le_left ε ε')) he)⟩

/-- Tangles isotopic relative to their free ends have the same picture in some strip above the
bottom face. -/
theorem RelIsotopic.exists_restrict_eq (h : RelIsotopic G G') : ∃ ε > (0 : ℝ),
    (RibbonPicture.ofGraph G').restrict (bottomStrip ε) =
      (RibbonPicture.ofGraph G).restrict (bottomStrip ε) := by
  obtain ⟨ε, hε, he⟩ := h.exists_restrict_endStrips_eq
  exact ⟨ε, hε, restrict_eq_of_subset (bottomStrip_subset_endStrips ε) he⟩

/-- Tangles isotopic relative to their free ends meet the horizontal faces in the same points. -/
theorem RelIsotopic.levelSet_eq (h : RelIsotopic G G') {y : ℝ} (hy : |y| = 1) :
    levelSet G' y = levelSet G y := by
  obtain ⟨ε, hε, he⟩ := h.exists_restrict_endStrips_eq
  have hmem : ∀ {z : Space}, z 1 = y → z ∈ endStrips ε := fun {z} hz =>
    show 1 - ε < |z 1| by rw [hz, hy]; linarith
  have key := Set.ext_iff.1 (congrArg Prod.fst he)
  ext z
  constructor <;> rintro ⟨⟨x, hx, rfl⟩, hz⟩
  exacts [⟨⟨x, ((key x).1 ⟨hx, hmem hz⟩).1, rfl⟩, hz⟩,
    ⟨⟨x, ((key x).2 ⟨hx, hmem hz⟩).1, rfl⟩, hz⟩]

/-- Drawings of pictures that agree in a strip above the bottom face have the same bottom ends. -/
theorem bottom_eq_of_restrict_eq {P Q : SpacePicture κ Coupon} {ε : ℝ} (hε : 0 < ε)
    (hPQ : Q.restrict (bottomStrip ε) = P.restrict (bottomStrip ε))
    {s s' t t' : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    {d' : SlicedTangle κ Coupon s' t'} (hd : IsDrawing P d) (hd' : IsDrawing Q d') : s = s' := by
  obtain ⟨c, hc, h⟩ := exists_hasEnds (by norm_num) hd.2.1 d.isPath
  obtain ⟨c', hc', h'⟩ := exists_hasEnds (by norm_num) hd'.2.1 d'.isPath
  obtain ⟨y, hy1, hy2⟩ := exists_between
    (lt_min (lt_min hc.1 hc'.1) (show (-1 : ℝ) < -1 + ε by linarith))
  simp only [lt_min_iff] at hy2
  have hrib : ∀ {x : RibbonPoint κ (𝓡 3) Space}, x.framed.proj 1 = y →
      (x ∈ Q.ribbons ↔ x ∈ P.ribbons) := fun {x} hx => by
    have hm : x.framed.proj ∈ bottomStrip ε := by
      show x.framed.proj 1 < _
      rw [hx]
      exact hy2.2
    have := Set.ext_iff.1 (congrArg Prod.fst hPQ) x
    exact ⟨fun h => (this.1 ⟨h, hm⟩).1, fun h => (this.2 ⟨h, hm⟩).1⟩
  have hset : {z ∈ Q.ribbonSet | z 1 = y} = {z ∈ P.ribbonSet | z 1 = y} := by
    ext z
    constructor <;> rintro ⟨⟨x, hx, rfl⟩, hz⟩
    exacts [⟨⟨x, (hrib hz).1 hx, rfl⟩, hz⟩, ⟨⟨x, (hrib hz).2 hx, rfl⟩, hz⟩]
  have hP : HasEnds Q {z ∈ P.ribbonSet | z 1 = y} s :=
    (h y ⟨hy1, hy2.1.1⟩).congr (hset ▸ fun z hz => hz.1)
      fun x hx hm => ⟨x, (hrib hm.2).1 hx, rfl, rfl, 1, one_pos, (one_mul _).symm⟩
  exact hP.unique (hset ▸ h' y ⟨hy1, hy2.1.2⟩)

end Canon.Skein.RibbonTangle

end
