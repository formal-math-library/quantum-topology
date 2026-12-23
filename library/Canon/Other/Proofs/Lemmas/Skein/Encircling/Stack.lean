import Canon.Other.Proofs.Lemmas.Skein.Encircling.Loop
import Canon.Other.Proofs.Lemmas.Skein.HorizontalLoop.Profile

/-!
# A stack of loops round straight strands

Loops in several levels of a box, framed along the axis of the box, go round straight strands.
Each may be reframed radially and seen in a window about its level, so a stack of `m` loops round
`n` strands multiplies the class by the `m`-th power of `-A ^ (2n + 2) - A ^ -(2n + 2)`, up to
links that meet some level in two points fewer.
-/

noncomputable section

open Set Function Real Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed axis)

/-- The circle of radius `3/4` round the axis of the box at the level `τ`, framed along the
axis. -/
def axisMeridian (τ : ℝ) : Set (Space × Space) :=
  range fun t => (graphPt (polarPt (3 / 4) t) τ, graphPt 0 1)

/-- The circle of radius `3/4` at the level `τ`, framed radially. -/
def radialMeridian (τ : ℝ) : Set (Space × Space) :=
  range fun t => (graphPt (polarPt (3 / 4) t) τ, graphPt (polarPt 1 t) 0)

/-- The circle at the level `τ` with its framing turning from the axis to the radial one. -/
def hoop (τ : ℝ) (p : ℝ × ℝ) : Space × Space :=
  (graphPt (polarPt (3 / 4) (2 * π * p.2)) τ,
    graphPt (smoothTransition p.1 • polarPt 1 (2 * π * p.2)) (1 - smoothTransition p.1))

lemma graphPt_polarPt_mem {τ : ℝ} (hτ : |τ| < 1) (t : ℝ) :
    graphPt (polarPt (3 / 4) t) τ ∈ modelBox := by
  have key : ∀ c : ℝ, |c| ≤ 1 → |3 / 4 * c| < 1 := fun c hc => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]; linarith
  refine graphPt_mem_modelBox.2 ⟨key _ (abs_cos_le_one _), hτ, ?_⟩
  show |-(_ * _)| < 1
  rw [abs_neg]
  exact key _ (abs_sin_le_one _)

variable (τ : ℝ)

/-- The hoop as a family of framed knots of space. -/
lemma isSmoothFamily_hoop :
    FramedLink.IsSmoothFamily fun (_ : Fin 1) (p : ℝ × ℝ) =>
      (⟨(hoop τ p).1, (hoop τ p).2⟩ : TangentBundle (𝓡 3) Space) := by
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * π * p.2 := contDiff_const.mul contDiff_snd
  have hpt : ContDiff ℝ ∞ fun p : ℝ × ℝ => (hoop τ p).1 := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [contDiff_const.mul hθ.cos, contDiff_const, (contDiff_const.mul hθ.sin).neg]
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ => (hoop τ p).2 := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [LineKink.contDiff_step.mul (contDiff_const.mul hθ.cos),
      contDiff_const.sub LineKink.contDiff_step,
      LineKink.contDiff_step.mul (contDiff_const.mul hθ.sin).neg]
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞
      fun p : ℝ × ℝ => (⟨(hoop τ p).1, (hoop τ p).2⟩ : TangentBundle (𝓡 3) Space) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
      (contMDiff_iff_contDiff.2 (hpt.prodMk hv) :
        ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space × Space) ∞ fun p => ((hoop τ p).1, (hoop τ p).2))
  refine ⟨fun _ => hsm, fun s => ⟨fun _ => hsm.comp (contDiff_const.prodMk contDiff_id).contMDiff,
    fun _ t => ?_, fun i j a b e => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩⟩
  · have e : hoop τ (s, t + 1) = hoop τ (s, t) := by simp [hoop, mul_add, polarPt_add_two_pi]
    exact congrArg (fun q : Space × Space => (⟨q.1, q.2⟩ : TangentBundle (𝓡 3) Space)) e
  · obtain ⟨-, hc, hs⟩ := polarPt_inj (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (0 : ℝ) < 3 / 4)
      (Prod.ext (congrArg (fun p : Space => p 0) e) (congrArg (fun p : Space => p 2) e))
    have h1 : cos (2 * π * b - 2 * π * a) = 1 := by
      rw [cos_sub, hc, hs]; linarith [sin_sq_add_cos_sq (2 * π * b)]
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h1
    exact ⟨k, mul_left_cancel₀ two_pi_pos.ne' (by linear_combination -hk)⟩
  · set θ := 2 * π * t
    have hd : HasDerivAt (fun u => (hoop τ (s, u)).1)
        !₂[-(3 / 4 * (2 * π) * sin θ), 0, -(3 / 4 * (2 * π) * cos θ)] t := by
      have h0 := (hasDerivAt_id' t).const_mul (2 * π)
      refine LineKink.hasDerivAt_of_coords fun j => ?_
      fin_cases j
      · exact (h0.cos.const_mul (3 / 4)).congr_deriv (by simp [θ]; ring)
      · exact hasDerivAt_const t τ
      · exact (h0.sin.const_mul (3 / 4)).neg.congr_deriv (by simp [θ]; ring)
    show LinearIndependent ℝ (M := Space)
      ![curveVelocity (𝓡 3) (fun u => (hoop τ (s, u)).1) t, (hoop τ (s, t)).2]
    have hvel : curveVelocity (𝓡 3) (fun u => (hoop τ (s, u)).1) t =
        !₂[-(3 / 4 * (2 * π) * sin θ), 0, -(3 / 4 * (2 * π) * cos θ)] := by
      rw [curveVelocity, mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun u => (hoop τ (s, u)).1) (x := t)).trans
        hd.deriv
    rw [hvel, LinearIndependent.pair_iff]
    intro a b hab
    have e0 := congrArg (fun p : Space => p 0) hab
    have e1 := congrArg (fun p : Space => p 1) hab
    have e2 := congrArg (fun p : Space => p 2) hab
    simp [hoop, polarPt] at e0 e1 e2
    have ha : a = 0 := by
      have : a * (3 / 4 * (2 * π)) = 0 := by
        linear_combination (-sin θ) * e0 - cos θ * e2 -
          a * (3 / 4 * (2 * π)) * sin_sq_add_cos_sq θ
      simpa [pi_ne_zero] using this
    subst ha
    have hb : b * smoothTransition s = 0 := by
      linear_combination cos θ * e0 - sin θ * e2 -
        b * smoothTransition s * sin_sq_add_cos_sq θ
    rcases e1 with e1 | e1
    · exact ⟨rfl, e1⟩
    · exact ⟨rfl, (mul_eq_zero.1 hb).resolve_right (by linarith)⟩

variable {τ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M}
  {R : Type*} [CommRing R] {φ : Space → M} {C : Set (TangentBundle I M)}
  {Q : Set (Space × Space)} {K L L₀ : FramedLink I M} {X : Finset ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A link in the box may be united with one that lies in the box and misses it. -/
lemma HoldsInBox.exists_union (h : HoldsInBox φ C Q K) (hinj : Injective φ)
    {G : FramedLink I M} {P : Set (Space × Space)} (hG : G.support = framed I φ '' P)
    (hP : ∀ q ∈ P, q.1 ∈ modelBox) (hd : Disjoint (Prod.fst '' P) (Prod.fst '' Q)) :
    ∃ hGK : Disjoint G.image K.image, HoldsInBox φ C (Q ∪ P) (G.union K hGK) := by
  have hGK : Disjoint G.image K.image := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, hz, rfl⟩ ⟨z, hz', e⟩
    obtain ⟨q, hq, rfl⟩ := hG.subset hz
    obtain ⟨v, hv, -⟩ := h.mem_of_proj hinj hz' (hP q hq) e
    exact hd.notMem_of_mem_left (mem_image_of_mem _ hq) ⟨_, hv, rfl⟩
  refine ⟨hGK, h.1, ?_⟩
  rw [FramedLink.support_union, h.2, hG, union_comm, union_assoc, ← image_union]
  congr 2
  ext q
  constructor
  · rintro (hq | hq)
    exacts [⟨.inl hq.1, hq.2⟩, ⟨.inr hq, hP q hq⟩]
  · rintro ⟨hq | hq, hb⟩
    exacts [.inl ⟨hq, hb⟩, .inr hq]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Beside a link in the box a circle framed along the axis may be added, and it may be reframed
radially. -/
lemma exists_hoop (hφs : ContMDiff (𝓡 3) I ∞ φ) (hinj : Injective φ)
    (hd : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) (h : HoldsInBox φ C Q K) (hτ : |τ| < 1)
    (hQ : ∀ t, graphPt (polarPt (3 / 4) t) τ ∉ Prod.fst '' Q) :
    ∃ L₀ L₁, HoldsInBox φ C (Q ∪ axisMeridian τ) L₀ ∧
      HoldsInBox φ C (Q ∪ radialMeridian τ) L₁ ∧ L₀.IsIsotopic L₁ := by
  have hfam := (isSmoothFamily_hoop τ).map hφs hinj hd
  have hsupp : ∀ s, (hfam.member s).support = framed I φ '' range fun t => hoop τ (s, t) :=
    fun s => by
      rw [← range_comp]
      exact iUnion_const (ι := Fin 1) (s := range fun t => framed I φ (hoop τ (s, t)))
  have hbox : ∀ s, ∀ q ∈ range (fun t => hoop τ (s, t)), q.1 ∈ modelBox := fun s q hq => by
    obtain ⟨t, rfl⟩ := hq
    exact graphPt_polarPt_mem hτ _
  have hdis : ∀ s, Disjoint (Prod.fst '' range fun t => hoop τ (s, t)) (Prod.fst '' Q) :=
    fun s => Set.disjoint_left.2 fun p hp => by
      obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hp
      exact hQ _
  choose hGK hU using fun s => h.exists_union hinj (hsupp s) (hbox s) (hdis s)
  have hrange : ∀ (f : ℝ → Space × Space), (range fun t => f (2 * π * t)) = range f := fun f =>
    Surjective.range_comp (fun t => ⟨t / (2 * π), mul_div_cancel₀ t two_pi_pos.ne'⟩) f
  refine ⟨_, _, ?_, ?_, hfam.isIsotopic_union K hGK⟩
  · rw [axisMeridian, ← hrange]
    simpa [hoop, smoothTransition.zero] using hU 0
  · rw [radialMeridian, ← hrange]
    simpa [hoop, smoothTransition.one] using hU 1

omit [IsManifold I ∞ M] [T2Space M] in
/-- The chart of a window about a level of the box. -/
lemma level_chart (τ : ℝ) {w : ℝ} (hw : 0 < w) :
    IsPositiveEmbedding (standardOrientation 3) (windowChart 1 fun t => τ + w * t) ∧
      (∀ p v, fderiv ℝ (windowChart 1 fun t => τ + w * t) p v = !₂[v 0, w * v 1, v 2]) ∧
      ∀ p, p ∈ windowChart 1 (fun t => τ + w * t) '' modelBox ↔
        |p 0| < 1 ∧ |p 2| < 1 ∧ |p 1 - τ| < w := by
  have hc : ContDiff ℝ ∞ fun t : ℝ => τ + w * t := by fun_prop
  have hd : ∀ t, deriv (fun t : ℝ => τ + w * t) t = w := fun t =>
    (((hasDerivAt_id' t).const_mul w).const_add τ).deriv.trans (mul_one w)
  refine ⟨isPositiveEmbedding_windowChart hc fun t => by rw [hd, one_mul]; exact hw,
    fun p v => by rw [fderiv_windowChart_apply hc, hd, one_mul], fun p => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨by simpa [windowChart] using hq 0, by simpa [windowChart] using hq 2, ?_⟩
    show |τ + w * q 1 - τ| < w
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hw]
    exact mul_lt_of_lt_one_right hw (hq 1)
  · refine ⟨graphPt (p 0, p 2) ((p 1 - τ) / w), graphPt_mem_modelBox.2 ⟨h.1, ?_, h.2.1⟩, ?_⟩
    · rw [abs_div, abs_of_pos hw, div_lt_one hw]; exact h.2.2
    · ext i; fin_cases i <;> simp [windowChart, mul_div_cancel₀ _ hw.ne']

omit [T2Space M] in
/-- Fewer points in a window about a level are fewer points in the box. -/
lemma fewerSpan_level_le (hC : Disjoint (TotalSpace.proj '' C) (φ '' modelBox))
    (A : Rˣ) {w : ℝ} (hw : 0 < w) (hτw : |τ| + w < 1) (n : ℕ) :
    fewerSpan o R A (φ ∘ windowChart 1 fun t => τ + w * t)
      (C ∪ framed I φ '' inBox {q ∈ Q | q.1 ∉ windowChart 1 (fun t => τ + w * t) '' modelBox}) n ≤
      fewerSpan o R A φ C n := by
  set ψ := windowChart 1 fun t => τ + w * t
  obtain ⟨-, -, hmem⟩ := level_chart τ hw
  refine Submodule.span_mono (image_mono ?_)
  rintro L ⟨hL, c, hc, hcard⟩
  have hc' : |τ + w * c| < 1 := by
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_pos hw]
    nlinarith [abs_nonneg c]
  have hsub : ψ '' modelBox ⊆ modelBox := fun p hp i => by
    obtain ⟨h0, h2, h1⟩ := (hmem p).1 hp
    fin_cases i
    · exact h0
    · show |p 1| < 1
      linarith [abs_sub_abs_le_abs_sub (p 1) τ]
    · exact h2
  refine ⟨Subset.antisymm (fun z hz => ?_) (fun z hz => ?_), τ + w * c, hc', le_trans ?_ hcard⟩
  · have hz' : z.proj ∉ φ ∘ ψ '' modelBox := fun h => hz.2 (by
      rw [image_comp] at h; exact image_mono hsub h)
    rcases (hL.subset ⟨hz.1, hz'⟩) with h | ⟨q, hq, rfl⟩
    exacts [h, absurd (mem_image_of_mem φ hq.2) hz.2]
  · exact ⟨(hL.superset (.inl hz)).1, hC.notMem_of_mem_left (mem_image_of_mem _ hz)⟩
  · refine add_le_add ?_ le_rfl
    refine (encard_le_encard fun p hp => ?_).trans (encard_image_le ψ _)
    obtain ⟨p', hp', rfl⟩ : p ∈ ψ '' modelBox := (hmem p).2 ⟨hp.1 0, hp.1 2, by
      rw [hp.2.1, add_sub_cancel_left, abs_mul, abs_of_pos hw]
      exact mul_lt_of_lt_one_right hw hc⟩
    refine mem_image_of_mem _ ⟨hp', ?_, hp.2.2⟩
    simpa [ψ, windowChart, hw.ne'] using hp.2.1

omit [IsManifold I ∞ M] [T2Space M] in
/-- Near a level the lines are lines of the window and a radial circle is its meridian. -/
lemma chartPush_level (τ : ℝ) {w : ℝ} (hw : 0 < w) (Y : Finset ℝ) :
    chartPush (windowChart 1 fun t => τ + w * t) (lineSet Y) =
        {q ∈ lineSet Y | q.1 ∈ windowChart 1 (fun t => τ + w * t) '' modelBox} ∧
      chartPush (windowChart 1 fun t => τ + w * t) (meridianSet (3 / 4)) = radialMeridian τ := by
  obtain ⟨-, hf, hmem⟩ := level_chart τ hw
  refine ⟨?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨⟨p, v⟩, ⟨⟨h0, h2, hv⟩, hb⟩, rfl⟩
      obtain rfl : v = vertical := hv
      refine ⟨⟨by simpa [windowChart] using h0, by simpa [windowChart] using h2, ?_⟩,
        mem_image_of_mem _ hb⟩
      show fderiv ℝ _ p vertical = vertical
      rw [hf]
      ext i; fin_cases i <;> simp [vertical]
    · rintro ⟨⟨h0, h2, hv⟩, p, hp, e⟩
      refine ⟨(p, vertical), ⟨⟨?_, ?_, rfl⟩, hp⟩, Prod.ext e ?_⟩
      · simpa [← e, windowChart] using h0
      · simpa [← e, windowChart] using h2
      · show fderiv ℝ _ p vertical = q.2
        rw [hf, hv]
        ext i; fin_cases i <;> simp [vertical]
  · have key : ∀ t, (windowChart 1 (fun t => τ + w * t) (circlePt (3 / 4) t),
        fderiv ℝ (windowChart 1 fun t => τ + w * t) (circlePt (3 / 4) t) (circlePt 1 t)) =
        (graphPt (polarPt (3 / 4) t) τ, graphPt (polarPt 1 t) 0) := fun t => by
      rw [hf]
      refine Prod.ext ?_ ?_ <;> ext i <;>
        fin_cases i <;> simp [windowChart, circlePt_eq]
    ext q
    constructor
    · rintro ⟨_, ⟨⟨t, rfl⟩, -⟩, rfl⟩; exact ⟨t, (key t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨⟨t, rfl⟩,
          (by show circlePt (3 / 4) t ∈ modelBox; rw [circlePt_eq]; exact graphPt_polarPt_mem
                (by norm_num) t)⟩, key t⟩

/-- One loop of a stack: beside loops at other levels, a radial loop at the level `τ` multiplies
the class by the factor of the loop lemma. -/
lemma mk_radialMeridian_sub_smul_mem (hφ : IsPositiveEmbedding o φ) (A : Rˣ)
    (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0) {T : Finset ℝ} (hτ : |τ| < 3 / 4) (hτT : τ ∉ T)
    (hK : HoldsInBox φ C (lineSet (insert 0 X) ∪ ⋃ σ ∈ T, axisMeridian σ) K)
    (hL : HoldsInBox φ C
      ((lineSet (insert 0 X) ∪ ⋃ σ ∈ T, axisMeridian σ) ∪ radialMeridian τ) L)
    {n : ℕ} (hn : n = X.card + 1) :
    SkeinModule.mk o R A L -
      (-(A : R) ^ (2 * n + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * n + 2)) • SkeinModule.mk o R A K ∈
        fewerSpan o R A φ C n := by
  obtain ⟨w, hw, hw1, hwT⟩ : ∃ w : ℝ, 0 < w ∧ w < 1 / 4 ∧ ∀ σ ∈ T, w < |σ - τ| := by
    have h : ∀ᶠ w in nhdsWithin (0 : ℝ) (Ioi 0), w < 1 / 4 ∧ ∀ σ ∈ T, w < |σ - τ| :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))).and
        ((Finset.eventually_all T).2 fun σ hσ => eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 fun e : σ = τ => hτT (e ▸ hσ)))))
    obtain ⟨w, hw, h⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨w, hw, h.1, h.2⟩
  set ψ := windowChart 1 fun t => τ + w * t
  obtain ⟨hψ, -, hmem⟩ := level_chart τ hw
  obtain ⟨hline, hmer⟩ := chartPush_level τ hw (insert 0 X)
  set Q₀ := lineSet (insert 0 X) ∪ ⋃ σ ∈ T, axisMeridian σ
  have hrad : ∀ q ∈ radialMeridian τ, q.1 ∈ ψ '' modelBox := by
    rintro _ ⟨t, rfl⟩
    have hb := graphPt_polarPt_mem (show |τ| < 1 by linarith) t
    exact (hmem _).2 ⟨hb 0, hb 2, by simpa using hw⟩
  have hQ₀ : {q ∈ Q₀ | q.1 ∈ ψ '' modelBox} = chartPush ψ (lineSet (insert 0 X)) := by
    rw [hline]
    ext q
    refine ⟨?_, fun h => ⟨.inl h.1, h.2⟩⟩
    rintro ⟨h | h, hU⟩
    · exact ⟨h, hU⟩
    · obtain ⟨σ, hσ, t, rfl⟩ := mem_iUnion₂.1 h
      exact absurd ((hmem _).1 hU).2.2 (not_lt.2 (by simpa using (hwT σ hσ).le))
  have hQ₁ : {q ∈ Q₀ ∪ radialMeridian τ | q.1 ∈ ψ '' modelBox} =
      chartPush ψ (lineSet (insert 0 X) ∪ meridianSet (3 / 4)) := by
    rw [chartPush_union, ← hQ₀, hmer]
    ext q
    exact ⟨fun ⟨h, hU⟩ => h.imp (⟨·, hU⟩) id,
      fun h => h.elim (fun h => ⟨.inl h.1, h.2⟩) fun h => ⟨.inr h, hrad q h⟩⟩
  have hout : {q ∈ Q₀ ∪ radialMeridian τ | q.1 ∉ ψ '' modelBox} =
      {q ∈ Q₀ | q.1 ∉ ψ '' modelBox} := by
    ext q
    exact ⟨fun ⟨h, hU⟩ => ⟨h.resolve_right fun hr => hU (hrad q hr), hU⟩,
      fun h => ⟨.inl h.1, h.2⟩⟩
  have hτw : |τ| + w < 1 := by linarith
  have hsub : ψ '' modelBox ⊆ modelBox := fun p hp i => by
    obtain ⟨h0, h2, h1⟩ := (hmem p).1 hp
    fin_cases i
    · exact h0
    · show |p 1| < 1
      linarith [abs_sub_abs_le_abs_sub (p 1) τ]
    · exact h2
  have hψc : ContDiff ℝ ∞ ψ := contDiff_windowChart (by fun_prop)
  have hK' := hK.to_chart hφ.2.1 hφ.1.injective hψc hsub hQ₀
  have hL' := hL.to_chart hφ.2.1 hφ.1.injective hψc hsub hQ₁
  rw [hout] at hL'
  exact fewerSpan_level_le hK.1 A hw hτw n
    (mk_encircled_sub_smul_mem (hψ.comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving) A hX
      hL' hK' hn)

/-- **A stack of loops.** Loops framed along the axis at the levels `T` round `n` straight strands
of a box multiply the class by the power with exponent `|T|` of the factor of one loop, up to links
that meet some level in two points fewer. -/
theorem mk_stack_sub_smul_mem (hφ : IsPositiveEmbedding o φ) (A : Rˣ)
    (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0) {T : Finset ℝ} (hT : ∀ τ ∈ T, |τ| < 3 / 4)
    (h : HoldsInBox φ C (lineSet (insert 0 X) ∪ ⋃ τ ∈ T, axisMeridian τ) L)
    (h₀ : HoldsInBox φ C (lineSet (insert 0 X)) L₀) {n : ℕ} (hn : n = X.card + 1) :
    SkeinModule.mk o R A L -
      (-(A : R) ^ (2 * n + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * n + 2)) ^ T.card •
        SkeinModule.mk o R A L₀ ∈ fewerSpan o R A φ C n := by
  set μ := -(A : R) ^ (2 * n + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * n + 2)
  suffices key : ∀ S : Finset ℝ, (∀ τ ∈ S, |τ| < 3 / 4) →
      ∃ K, HoldsInBox φ C (lineSet (insert 0 X) ∪ ⋃ τ ∈ S, axisMeridian τ) K ∧
        SkeinModule.mk o R A K - μ ^ S.card • SkeinModule.mk o R A L₀ ∈
          fewerSpan o R A φ C n by
    obtain ⟨K, hK, hm⟩ := key T hT
    rwa [SkeinModule.mk_eq_mk_of_isIsotopic (h.isIsotopic hK rfl)]
  intro S hS
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨L₀, by simpa using h₀, ?_⟩
    simp
  | insert τ S hτS ih =>
    obtain ⟨K, hK, hm⟩ := ih fun σ hσ => hS σ (Finset.mem_insert_of_mem hσ)
    have hτ := hS τ (Finset.mem_insert_self τ S)
    have hnot : ∀ t, graphPt (polarPt (3 / 4) t) τ ∉
        Prod.fst '' (lineSet (insert 0 X) ∪ ⋃ σ ∈ S, axisMeridian σ) := by
      rintro t ⟨q, hq | hq, e⟩
      · have hx : (3 / 4 * cos t) ∈ insert 0 X := by
          have := hq.1; rw [e] at this; exact this
        have hz : -(3 / 4 * sin t) = 0 := by have := hq.2.1; rw [e] at this; exact this
        rcases sin_eq_zero_iff_cos_eq.1 (by linarith : sin t = 0) with hc | hc <;>
          rcases Finset.mem_insert.1 hx with h0 | h0 <;> rw [hc] at h0 <;>
          first | linarith | linarith [(hX _ h0).1, (hX _ h0).2]
      · obtain ⟨σ, hσ, t', rfl⟩ := mem_iUnion₂.1 hq
        have hστ : σ = τ := congrArg (fun p : Space => p 1) e
        exact hτS (hστ ▸ hσ)
    obtain ⟨La, Lr, hLa, hLr, hiso⟩ := exists_hoop hφ.2.1 hφ.1.injective
      (fun p => (hφ.bijective_mfderiv p).injective) hK (by linarith) hnot
    refine ⟨La, ?_, ?_⟩
    · rwa [Finset.set_biUnion_insert, union_comm (axisMeridian τ), ← union_assoc]
    have h1 := mk_radialMeridian_sub_smul_mem hφ A hX hτ hτS hK hLr hn (R := R)
    rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, Finset.card_insert_of_notMem hτS, pow_succ',
      mul_smul]
    have := Submodule.add_mem _ h1 (Submodule.smul_mem _ μ hm)
    rwa [smul_sub, sub_add_sub_cancel] at this

end Canon.Skein.Encircling
