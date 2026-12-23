/-
The pieces of the boundaries of the tubes of the strands in the stars.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.StarAssembly
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Tubes
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Waypoint
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.StarSurgery
import Canon.Trisection.Proofs.ChainMail.Picture.Extension

/-!
# The segments of the strands in the stars

Outside the middles of the arches the boundary of the tube of a strand falls into segments, the
pushed ribbon tubes of the arcs of the blocks.  They are compact and apart, one reaches a cone
only beyond an end of its arc, and along each of them the longitude of the strand, also after the
cut map, lifts to the line and increases from the first end to the last.

## Main definitions

* `HandleCalculus.ChainMail.segmentSpan`, `segmentMap`: the segments.

## Main results

* `HandleCalculus.ChainMail.exists_segment_of_tube`, `exists_segment_const`
* `HandleCalculus.ChainMail.exists_segmentLift`
-/

open Set Metric Function Topology Filter
open scoped Real
open Canon (SphereThree toSphereThree toSphereThree_injective continuous_toSphereThree)
open Canon.CraneYetter Canon.ChainMail Canon.Link Canon.Link.IsOpenTubeFamily

noncomputable section

namespace HandleCalculus.ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The times of an arc up to the tops of the cones. -/
def segmentSpan : Set ℝ := Icc (-23 / 16) (39 / 16)

/-- Up to the tops of the cones is below the height `24 - 1/16`. -/
theorem ribbonTube_le_iff (A : BlockArcs) (a : Fin 10) {s : ℝ} {e : ℂ} (he : ‖e‖ ≤ 1) :
    ribbonTube (A.arc a) (s, e) 1 ≤ 24 - 1 / 16 ↔ s ∈ segmentSpan := by
  rcases lt_or_ge s 0 with h | h
  · rw [(A.ribbonTube_eq a s e).1 h.le]
    simp only [segmentSpan, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, mem_Icc]
    exact ⟨fun h' => ⟨by linarith, by linarith⟩, fun h' => by linarith [h'.1]⟩
  rcases lt_or_ge 1 s with h' | h'
  · rw [(A.ribbonTube_eq a s e).2 h'.le]
    simp only [segmentSpan, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, mem_Icc]
    exact ⟨fun h'' => ⟨by linarith, by linarith⟩, fun h'' => by linarith [h''.2]⟩
  · exact iff_of_true
      (by linarith [(abs_le.1 (abs_ribbonTube_sub_le (A.arc a) s he 1)).2,
        (A.arc_mem a s ⟨h, h'⟩).2.1.2]) ⟨by linarith, by linarith⟩

variable {σ : Type} [DecidableEq σ] {L L' : List (σ × Bool)} {dir : Fin 4 → Bool} {ν : Type}
  {place : ν → ℕ} {B : ν → BlockArcs} {side : ν → Fin 5 → σ × Bool} {K : Canon.Link}
  {tube : Fin K.numComponents → ℝ × ℂ → E} {ring : σ → Fin K.numComponents}
  {comp : (σ × Bool) × Fin 4 → Fin K.numComponents}

variable (B) in
/-- A point of a segment: a point of a pushed ribbon tube. -/
def segmentMap (G : ν → E ≃ₜ E) (z : ν × Fin 10) (p : ℝ × Circle) : SphereThree :=
  toSphereThree (G z.1 (ribbonTube ((B z.1).arc z.2) (p.1, (p.2 : ℂ))))

variable (R : IsBlockRow L L' dir place B side)
  (T : IsPicturedTubes L L' dir place B side K tube ring comp) {G : ν → E ≃ₜ E}
  (hG : ∀ ξ, IsBlockPush L L' (place ξ) (side ξ) (G ξ))

theorem continuous_segmentMap (z : ν × Fin 10) : Continuous (segmentMap B G z) :=
  continuous_toSphereThree.comp ((G z.1).continuous.comp
    ((contDiff_ribbonTube (B z.1) z.2).continuous.comp (by fun_prop)))

include R T hG

/-- A segment is on the boundary of the tube of its strand, off the middles. -/
theorem segmentMap_mem (z : ν × Fin 10) {p : ℝ × Circle} (hp : p.1 ∈ segmentSpan) :
    (∃ b : Circle,
        sphereTube tube (comp (blockEnd B side z false)) (b, (p.2 : ℂ)) = segmentMap B G z p) ∧
      segmentMap B G z p ∉ (T.archSystem R.paired).middle :=
  have h := R.push_ribbonTube T (hG z.1) z.2 (Circle.norm_coe p.2).le
    ((ribbonTube_le_iff _ _ (Circle.norm_coe p.2).le).2 hp)
  ⟨h.1, h.2.1⟩

/-- The segments are apart. -/
theorem segmentMap_eq_imp {z z' : ν × Fin 10} {p p' : ℝ × Circle} (hp : p.1 ∈ segmentSpan)
    (hp' : p'.1 ∈ segmentSpan) (e : segmentMap B G z p = segmentMap B G z' p') :
    z = z' ∧ p = p' := by
  obtain ⟨σ₀, hin, hout⟩ := exists_starModel
  have hmem : ∀ (w : ν × Fin 10) (q : ℝ × Circle), q.1 ∈ segmentSpan →
      ribbonTube ((B w.1).arc w.2) (q.1, (q.2 : ℂ)) ∈ starOuter := fun w q hq =>
    hout (image_mono (closedBall_subset_closedBall (by norm_num))
      (hin (R.push_ribbonTube T (hG w.1) w.2 (Circle.norm_coe q.2).le
        ((ribbonTube_le_iff _ _ (Circle.norm_coe q.2).le).2 hq)).2.2))
  have hη : z.1 = z'.1 := by_contra fun hne => disjoint_left.1
    (R.disjoint_push hne (hG _) (hG _)) (mem_image_of_mem _ (hmem z p hp))
      ⟨_, hmem z' p' hp', (toSphereThree_injective e).symm⟩
  obtain ⟨ξ, a⟩ := z
  obtain ⟨η, a'⟩ := z'
  obtain rfl : ξ = η := hη
  obtain ⟨rfl, h⟩ := (B ξ).ribbonTube_inj a a' (p.1, (p.2 : ℂ)) (p'.1, (p'.2 : ℂ))
    (by rw [Circle.norm_coe]; norm_num) (by rw [Circle.norm_coe]; norm_num)
    ((G ξ).injective (toSphereThree_injective e))
  exact ⟨rfl, Prod.ext (Prod.mk.inj h).1 (Circle.ext (Prod.mk.inj h).2)⟩

/-- The segments lie outside the cones and cut tubes. -/
theorem segmentMap_mem_cutExterior (z : ν × Fin 10) {p : ℝ × Circle} (hp : p.1 ∈ segmentSpan) :
    segmentMap B G z p ∈ (T.archSystem R.paired).cutExterior := by
  obtain ⟨⟨b, hb⟩, hmid⟩ := segmentMap_mem R T hG z hp
  refine ⟨fun h => hmid ?_, fun ⟨⟨j, _, q, hq, e⟩, _⟩ => ?_⟩
  · obtain ⟨t, c, x, hx, e⟩ := mem_iUnion₂.1 h
    refine mem_iUnion.2 ⟨t, x, ?_, e⟩
    obtain ⟨h1, h2⟩ := mem_openConeModel_iff.1 ⟨c, hx⟩
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨-, rfl⟩ := T.isOpenTubeFamily.sphereTube_eq (e.trans hb.symm)
    simp [Circle.norm_coe] at hq

/-- Off the middles the boundary of the tube of a strand is covered by the segments. -/
theorem exists_segment_of_tube {j : Fin K.numComponents} (hj : j ∉ range ring) {b c : Circle}
    (hmid : sphereTube tube j (b, (c : ℂ)) ∉ (T.archSystem R.paired).middle) :
    ∃ z, ∃ s ∈ segmentSpan, segmentMap B G z (s, c) = sphereTube tube j (b, (c : ℂ)) ∧
      comp (blockEnd B side z false) = j := by
  obtain ⟨ξ, a, s, hy, hp, hc⟩ :=
    R.exists_ribbonTube_of_tube T hG hj (Circle.norm_coe c).le hmid
  exact ⟨(ξ, a), s, (ribbonTube_le_iff _ _ (Circle.norm_coe c).le).1 hy, hp, hc⟩

/-- Along the middle of its arc a segment is below the windows of the arches. -/
theorem segmentMap_notMem_window (z : ν × Fin 10) {p : ℝ × Circle} (hp : p.1 ∈ Icc (0 : ℝ) 1)
    (c : σ) : segmentMap B G z p ∉ (T.archSystem R.paired).archMap c '' archWindow := by
  rintro ⟨y, hy, eq⟩
  obtain ⟨ξ, a⟩ := z
  have hlow : ribbonTube ((B ξ).arc a) (p.1, (p.2 : ℂ)) 1 ≤ 23 := by
    linarith [(abs_le.1 (abs_ribbonTube_sub_le ((B ξ).arc a) p.1 (Circle.norm_coe p.2).le 1)).2,
      ((B ξ).arc_mem a p.1 hp).2.1.2]
  have eq' : archCoord L' (L'.idxOf (c, true)) y =
      G ξ (ribbonTube ((B ξ).arc a) (p.1, (p.2 : ℂ))) := toSphereThree_injective eq
  have e1 := congrArg (fun q : E => q 1) eq'
  rw [(hG ξ).apply_low _ hlow] at e1
  have := abs_le.1 ((Complex.abs_im_le_norm y.1).trans hy.1)
  have := abs_le.1 hy.2
  simp [archCoord, blockShift, joinHeight] at e1
  linarith [twentyFive_le_stepStart L'.length]

/-- A segment reaches a cone only beyond an end of its arc, at the pair of that end. -/
theorem segmentMap_mem_coneBoundary (z : ν × Fin 10) {p : ℝ × Circle} (hp : p.1 ∈ segmentSpan)
    {c : σ} {d : Bool} (h : segmentMap B G z p ∈ (T.archSystem R.paired).coneBoundary c d) :
    (p.1 < 0 ∧ (blockEnd B side z false).1.1 = c) ∨
      (1 < p.1 ∧ (blockEnd B side z true).1.1 = c) := by
  obtain ⟨ξ, a⟩ := z
  obtain ⟨s, w⟩ := p
  obtain ⟨y, hy, eq⟩ := h
  have eq' : archCoord L' (L'.idxOf (c, true)) y = G ξ (ribbonTube ((B ξ).arc a) (s, (w : ℂ))) :=
    toSphereThree_injective eq
  have hyw : y ∈ archWindow := ArchSystem.coneBoundaryModel_subset hy
  have hend : ∀ (ε : Bool) (r : ℝ), r ∈ Ioc (45 / 2) (24 - 1 / 16) →
      ribbonTube ((B ξ).arc a) (s, (w : ℂ)) = !₂[16 * (((B ξ).endAt a ε).1 : ℕ) +
        (strandPlace ((B ξ).endAt a ε).2).1 + (strandShift ε w).1, r,
        (strandPlace ((B ξ).endAt a ε).2).2 + (strandShift ε w).2] →
      (blockEnd B side (ξ, a) ε).1.1 = c := fun ε r hr heq => by
    obtain ⟨s', hs', -, hpt⟩ := IsBlockRow.push_strand (dir := dir) (hG ξ) ((B ξ).endAt a ε).1
      ((B ξ).endAt a ε).2 hr (Circle.norm_coe w).le
    rw [R.sideForward_endAt ξ a ε, ← heq, ← eq'] at hpt
    exact (strandPoint_eq_archCoord R.paired hs' (Circle.norm_coe w).le hyw hpt.symm).1
  rcases lt_or_ge s 0 with hs | hs
  · exact .inl ⟨hs, hend false (45 / 2 - s) ⟨by linarith, by linarith [hp.1]⟩
      (((B ξ).ribbonTube_eq a s w).1 hs.le)⟩
  rcases lt_or_ge 1 s with hs' | hs'
  · exact .inr ⟨hs', hend true (45 / 2 + (s - 1)) ⟨by linarith, by linarith [hp.2]⟩
      (((B ξ).ribbonTube_eq a s w).2 hs'.le)⟩
  exact absurd ⟨y, hyw, eq⟩ (segmentMap_notMem_window R T hG (ξ, a) ⟨hs, hs'⟩ c)

/-- A continuous map of a connected space into the segments follows one of them. -/
theorem exists_segment_const [Finite ν] {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Nonempty X] {q : X → SphereThree} (hq : Continuous q)
    (h : ∀ x, ∃ z p, p.1 ∈ segmentSpan ∧ segmentMap B G z p = q x) :
    ∃ z, ∃ p : X → ℝ × Circle, Continuous p ∧
      ∀ x, (p x).1 ∈ segmentSpan ∧ segmentMap B G z (p x) = q x := by
  choose Z P hP hPq using h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hK : IsCompact (segmentSpan ×ˢ (univ : Set Circle)) := isCompact_Icc.prod isCompact_univ
  have hcl : ∀ z, IsClosed (Z ⁻¹' {z}) := fun z => by
    rw [show Z ⁻¹' {z} = q ⁻¹' (segmentMap B G z '' (segmentSpan ×ˢ univ)) from ?_]
    · exact (hK.image (continuous_segmentMap z)).isClosed.preimage hq
    ext x
    constructor
    · rintro rfl
      exact ⟨P x, ⟨hP x, trivial⟩, hPq x⟩
    · rintro ⟨p, ⟨hp, -⟩, e⟩
      exact (segmentMap_eq_imp R T hG hp (hP x) (e.trans (hPq x).symm)).1.symm
  have hZ : ∀ x, Z x = Z x₀ := fun x => by
    have hclopen : IsClopen (Z ⁻¹' {Z x₀}) := by
      refine ⟨hcl _, isClosed_compl_iff.1 ?_⟩
      rw [show (Z ⁻¹' {Z x₀})ᶜ = ⋃ z : {z // z ≠ Z x₀}, Z ⁻¹' {z.1} by ext; simp]
      exact isClosed_iUnion_of_finite fun z => hcl _
    rcases isClopen_iff.1 hclopen with h | h
    · exact absurd (show x₀ ∈ Z ⁻¹' {Z x₀} from rfl) (by simp [h])
    · exact (eq_univ_iff_forall.1 h x :)
  refine ⟨Z x₀, P, ?_, fun x => ⟨hP x, hZ x ▸ hPq x⟩⟩
  let f : (segmentSpan ×ˢ (univ : Set Circle) : Set (ℝ × Circle)) → SphereThree :=
    fun p => segmentMap B G (Z x₀) p.1
  have : CompactSpace (segmentSpan ×ˢ (univ : Set Circle) : Set (ℝ × Circle)) :=
    isCompact_iff_compactSpace.1 hK
  have hf : IsEmbedding f := (((continuous_segmentMap (Z x₀)).comp continuous_subtype_val)
    |>.isClosedEmbedding fun p p' e => Subtype.ext
      (segmentMap_eq_imp R T hG p.2.1 p'.2.1 e).2).isEmbedding
  have hc : Continuous fun x => (⟨P x, hP x, trivial⟩ :
      (segmentSpan ×ˢ (univ : Set Circle) : Set (ℝ × Circle))) :=
    hf.continuous_iff.2 (hq.congr fun x => (hZ x ▸ hPq x :).symm)
  exact continuous_subtype_val.comp hc

omit R hG in
/-- Along the middle of an arc the parameter of the tube lifts to the line, and where the core
runs with the arc it increases, on the whole boundary of the tube. -/
theorem exists_middleLift (z : ν × Fin 10)
    (hrun : K.RunsAlong (fun s => blockShift (place z.1) + (B z.1).arc z.2 s) (Ioo (-1) 2) true) :
    ∃ U : ℝ × ℂ → ℝ, Continuous U ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ e : ℂ, ‖e‖ ≤ 1 →
        onSolidTorus (tube (comp (blockEnd B side z false))) (Circle.exp (U (s, e)), e) =
          blockShift (place z.1) + ribbonTube ((B z.1).arc z.2) (s, e)) ∧
      ∀ e : ℂ, ‖e‖ ≤ 1 → U (0, e) < U (1, e) := by
  obtain ⟨ξ, a⟩ := z
  set j := comp (blockEnd B side (ξ, a) false)
  set γ : ℝ → E := fun s => blockShift (place ξ) + (B ξ).arc a s
  let D := (Icc (0 : ℝ) 1) ×ˢ closedBall (0 : ℂ) 1
  have hb : ∀ p : D, ∃ b : Circle, onSolidTorus (tube j) (b, p.1.2) =
      blockShift (place ξ) + ribbonTube ((B ξ).arc a) p.1 := fun p =>
    T.block_tube ξ a p.1.1 ⟨by linarith [p.2.1.1], by linarith [p.2.1.2]⟩ p.1.2
      (mem_closedBall_zero_iff.1 p.2.2)
  choose b hb using hb
  have htube := isOpenEmbedding_sphereTube T.isOpenTubeFamily j
  have hbc : Continuous b := by
    refine continuous_fst.comp (?_ : Continuous fun p : D => (b p, p.1.2))
    rw [htube.isEmbedding.continuous_iff]
    have hc : Continuous fun p : D =>
        toSphereThree (blockShift (place ξ) + ribbonTube ((B ξ).arc a) p.1) :=
      continuous_toSphereThree.comp (continuous_const.add
        ((contDiff_ribbonTube (B ξ) a).continuous.comp continuous_subtype_val))
    exact hc.congr fun p => congrArg toSphereThree (hb p).symm
  let clamp : ℂ → ℂ := fun e => (max 1 ‖e‖)⁻¹ • e
  have hclamp : ∀ e, clamp e ∈ closedBall (0 : ℂ) 1 := fun e => by
    have h1 : 0 < max 1 ‖e‖ := zero_lt_one.trans_le (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h1.le,
      inv_mul_le_iff₀ h1, mul_one]
    exact le_max_right _ _
  have hclc : Continuous clamp := (continuous_const.max continuous_norm).inv₀
    (fun e => (zero_lt_one.trans_le (le_max_left 1 ‖e‖)).ne') |>.smul continuous_id
  let r : C(ℝ × ℂ, D) := ⟨fun p =>
    ⟨((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ), clamp p.2),
      (projIcc (0 : ℝ) 1 zero_le_one p.1).2, hclamp p.2⟩,
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (hclc.comp continuous_snd)).subtype_mk _⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (b (r (0, 0)))
  obtain ⟨U, ⟨-, hU⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ((⟨b, hbc⟩ : C(D, Circle)).comp r) (0, 0) θ hθ
  have hU' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ e : ℂ, ‖e‖ ≤ 1 →
      onSolidTorus (tube j) (Circle.exp (U (s, e)), e) =
        blockShift (place ξ) + ribbonTube ((B ξ).arc a) (s, e) := fun s hs e he => by
    have hr : (r (s, e) : ℝ × ℂ) = (s, e) :=
      Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hs))
        (show (max 1 ‖e‖)⁻¹ • e = e by simp [max_eq_left he])
    rw [show Circle.exp (U (s, e)) = b (r (s, e)) from congrFun hU (s, e)]
    have := hb (r (s, e))
    rwa [hr] at this
  have hinj : ∀ e : ℂ, ‖e‖ ≤ 1 → InjOn (fun s => U (s, e)) (Icc 0 1) := fun e he s hs t ht h =>
    congrArg Prod.fst ((B ξ).ribbonTube_inj a a (s, e) (t, e) (by linarith) (by linarith)
      (add_left_cancel ((hU' s hs e he).symm.trans
        ((congrArg (fun u => onSolidTorus (tube j) (Circle.exp u, e)) h).trans
          (hU' t ht e he))))).2
  refine ⟨U, U.continuous, hU', fun e he => ?_⟩
  -- along the core the parameter increases
  have hcore : ∀ s ∈ Icc (0 : ℝ) 1, K.curve j (U (s, 0) / (2 * π)) = γ s := fun s hs => by
    have h := hU' s hs 0 (by simp)
    rw [ribbonTube_zero, show (Circle.exp (U (s, 0)), (0 : ℂ)) = tubeCover (U (s, 0) / (2 * π), 0)
      by simp [tubeCover, mul_div_cancel₀ _ Real.two_pi_pos.ne'],
      onSolidTorus_tubeCover (T.isOpenTubeFamily.periodic j), T.isOpenTubeFamily.core] at h
    exact h
  have hzero : U (0, 0) < U (1, 0) := by
    by_contra hle
    have hanti : StrictAntiOn (fun s => U (s, 0)) (Icc 0 1) := by
      rcases ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one
        (by fun_prop) (hinj 0 (by simp)) with hm | hm
      · exact absurd (hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos) hle
      · exact hm
    set t₀ : ℝ := 1 / 2
    set u₀ := U (t₀, 0) / (2 * π)
    have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num [t₀]
    obtain ⟨c, hc, hderiv⟩ := hrun j u₀ t₀ ⟨by norm_num [t₀], by norm_num [t₀]⟩ (hcore t₀ ht₀)
    replace hc : 0 < c := by simpa using hc
    obtain ⟨i, hi⟩ : ∃ i, deriv γ t₀ i ≠ 0 := by
      rcases (B ξ).shadow_regular a t₀ with h | h
      · exact ⟨0, by simpa [γ] using h⟩
      · exact ⟨1, by simpa [γ] using h⟩
    have hγ : HasDerivAt (fun s => γ s i * deriv γ t₀ i) (deriv γ t₀ i * deriv γ t₀ i) t₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t₀
        ((contDiff_const.add ((B ξ).contDiff_arc a)).differentiable (by simp) t₀).hasDerivAt
          ).mul_const _
    have hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (K.curve j) := by
      rw [← funext (T.isOpenTubeFamily.core j)]
      exact (T.isOpenTubeFamily.smooth j).comp (by fun_prop)
    have hcurve : HasDerivAt (fun u => K.curve j u i * deriv γ t₀ i)
        (c * deriv γ t₀ i * deriv γ t₀ i) u₀ := by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u₀
        (hK.differentiable (by simp) u₀).hasDerivAt).mul_const (deriv γ t₀ i)
      simpa [hderiv] using this
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hγ).eventually
      (lt_mem_nhds (mul_self_pos.2 hi))
    have h2 := (hasDerivAt_iff_tendsto_slope.1 hcurve).eventually
      (lt_mem_nhds (show 0 < c * deriv γ t₀ i * deriv γ t₀ i by
        rw [mul_assoc]; exact mul_pos hc (mul_self_pos.2 hi)))
    have hu : Tendsto (fun s => U (s, 0) / (2 * π)) (𝓝[>] t₀) (𝓝[≠] u₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((U.continuous.comp (by fun_prop :
        Continuous fun s : ℝ => (s, (0 : ℂ)))).div_const _).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (show t₀ < 1 by norm_num [t₀])] with s hs
      have := hanti ht₀ ⟨by linarith [ht₀.1, hs.1], hs.2.le⟩ hs.1
      exact ne_of_lt (div_lt_div_of_pos_right this Real.two_pi_pos)
    obtain ⟨s, ⟨hs, hslope⟩, hslope'⟩ :=
      ((Filter.Eventually.and (Ioo_mem_nhdsGT (show t₀ < 1 by norm_num [t₀]))
        (h1.filter_mono (nhdsWithin_mono _ fun s (hs : t₀ < s) => ne_of_gt hs))).and
        (hu.eventually h2)).exists
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀.1, hs.1], hs.2.le⟩
    have hlt : U (s, 0) / (2 * π) - u₀ < 0 :=
      sub_neg.2 (div_lt_div_of_pos_right (hanti ht₀ hsI hs.1) Real.two_pi_pos)
    rw [slope_def_field, div_pos_iff] at hslope hslope'
    rw [hcore s hsI, hcore t₀ ht₀] at hslope'
    rcases hslope with ⟨hp, -⟩ | ⟨-, hn⟩
    · rcases hslope' with ⟨-, hp'⟩ | ⟨hn', -⟩ <;> linarith
    · linarith [hs.1]
  -- and so on the whole tube
  by_contra hle
  have hne : ∀ w : ℂ, ‖w‖ ≤ 1 → U (0, w) ≠ U (1, w) := fun w hw h =>
    zero_ne_one (hinj w hw (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  obtain ⟨w, hw, h0⟩ := (convex_closedBall (0 : ℂ) 1).isPreconnected.intermediate_value
    (mem_closedBall_zero_iff.2 he) (mem_closedBall_self zero_le_one)
    (f := fun w => U (1, w) - U (0, w)) (by fun_prop)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [not_lt.1 hle], by linarith⟩)
  exact hne w (mem_closedBall_zero_iff.1 hw) (by linarith [h0])

/-- **The longitude along a segment.** After the cut map it lifts to the line periodically round
the tube and increases from the first end of the arc to the last. -/
theorem exists_segmentLift {N : Type*} [TopologicalSpace N] (z : ν × Fin 10)
    (hrun : K.RunsAlong (fun s => blockShift (place z.1) + (B z.1).arc z.2 s) (Ioo (-1) 2) true)
    {χ ψ : SphereThree → N} (hχ : ContinuousOn χ (T.archSystem R.paired).cutExterior)
    (hangle : ∀ j ∉ range ring, ∀ q ∈ (T.archSystem R.paired).cutExterior, ∀ b a : Circle,
      q = sphereTube tube j (b, (a : ℂ)) → q ∉ (T.archSystem R.paired).middle →
        ∃ b' : Circle, χ q = ψ (sphereTube tube j (b', (a : ℂ))))
    (hoff : ∀ q, (∀ c, q ∉ (T.archSystem R.paired).archMap c '' archWindow) → χ q = ψ q)
    (hψ : IsEmbedding fun p : Circle × Circle =>
      ψ (sphereTube tube (comp (blockEnd B side z false)) (p.1, (p.2 : ℂ)))) :
    ∃ V : ℝ × Circle → ℝ, Continuous V ∧
      (∀ p : ℝ × Circle, p.1 ∈ segmentSpan → χ (segmentMap B G z p) =
        ψ (sphereTube tube (comp (blockEnd B side z false)) (Circle.exp (V p), (p.2 : ℂ)))) ∧
      ∀ e, V (0, e) < V (1, e) := by
  set j := comp (blockEnd B side z false)
  have hle : (-23 / 16 : ℝ) ≤ 39 / 16 := by norm_num
  have h01 : Icc (0 : ℝ) 1 ⊆ segmentSpan := Icc_subset_Icc (by norm_num) (by norm_num)
  let r : ℝ × Circle → ℝ × Circle := fun p =>
    ((projIcc _ _ hle p.1 : ℝ), p.2)
  have hr : ∀ p, (r p).1 ∈ segmentSpan := fun p => (projIcc _ _ hle p.1).2
  have hrc : Continuous r := (continuous_subtype_val.comp
    (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hb : ∀ p : ℝ × Circle, ∃ b' : Circle,
      χ (segmentMap B G z (r p)) = ψ (sphereTube tube j (b', (p.2 : ℂ))) := fun p => by
    obtain ⟨⟨b, hb⟩, hmid⟩ := segmentMap_mem R T hG z (hr p)
    exact hangle j (T.comp_notMem _) _ (segmentMap_mem_cutExterior R T hG z (hr p)) b p.2
      hb.symm hmid
  choose b' hb' using hb
  have hbc : Continuous b' := by
    refine continuous_fst.comp (?_ : Continuous fun p : ℝ × Circle => (b' p, p.2))
    rw [hψ.continuous_iff]
    exact (hχ.comp_continuous ((continuous_segmentMap z).comp hrc) fun p =>
      segmentMap_mem_cutExterior R T hG z (hr p)).congr hb'
  obtain ⟨U, hUc, hU, hUlt⟩ := exists_middleLift T z hrun
  have hmid : ∀ p : ℝ × Circle, p.1 ∈ Icc (0 : ℝ) 1 → b' p = Circle.exp (U (p.1, (p.2 : ℂ))) := by
    intro p hp
    have hrp : r p = p := Prod.ext (congrArg Subtype.val (projIcc_of_mem hle (h01 hp))) rfl
    have e : segmentMap B G z p =
        sphereTube tube j (Circle.exp (U (p.1, (p.2 : ℂ))), (p.2 : ℂ)) := by
      show toSphereThree _ = toSphereThree _
      rw [hU p.1 hp _ (Circle.norm_coe _).le, (hG z.1).apply_low]
      linarith [(abs_le.1 (abs_ribbonTube_sub_le ((B z.1).arc z.2) p.1
        (Circle.norm_coe p.2).le 1)).2, ((B z.1).arc_mem z.2 p.1 hp).2.1.2]
    have h := hb' p
    rw [hrp, hoff _ (segmentMap_notMem_window R T hG z hp), e] at h
    exact (congrArg Prod.fst (hψ.injective
      (show (fun q : Circle × Circle => ψ (sphereTube tube j (q.1, (q.2 : ℂ)))) (b' p, p.2) =
        (fun q : Circle × Circle => ψ (sphereTube tube j (q.1, (q.2 : ℂ))))
          (Circle.exp (U (p.1, (p.2 : ℂ))), p.2) from h.symm)) :)
  obtain ⟨V, hVc, hV0, hV⟩ := exists_periodicLift hbc (s := 1 / 2)
    (g := fun e : Circle => U (1 / 2, (e : ℂ))) (by fun_prop)
    fun e => hmid (1 / 2, e) ⟨by norm_num, by norm_num⟩
  refine ⟨V, hVc, fun p hp => ?_, fun e => ?_⟩
  · have h := hb' p
    rw [show r p = p from Prod.ext (congrArg Subtype.val (projIcc_of_mem hle hp)) rfl] at h
    rw [h, hV]
  · have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have heq := lift_unique (A := Icc (0 : ℝ) 1) (f := fun s => V (s.1, e))
      (g := fun s => U (s.1, (e : ℂ))) (by fun_prop) (by fun_prop)
      (fun s => by rw [hV, hmid (s.1, e) s.2]) (a₀ := ⟨1 / 2, by norm_num, by norm_num⟩) (hV0 e)
    have h0 := congrFun heq ⟨0, left_mem_Icc.2 zero_le_one⟩
    have h1 := congrFun heq ⟨1, right_mem_Icc.2 zero_le_one⟩
    simp only at h0 h1
    rw [h0, h1]
    exact hUlt e (Circle.norm_coe e).le

end HandleCalculus.ChainMail

end
