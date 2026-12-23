import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.BottomTangle
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalBottom

/-!
# Flat links banded by the holes

A flat link of the standard handlebody is banded by the holes when between two levels just outside
them it consists of upright legs only, below them of a tangle from no points to the legs and above
them of a tangle from the legs to no points. Two discs, below and above the holes, hold all of such
a link but the middle of the legs. So two of them with the same legs and matchings have the same
class up to the loop values of their circles.

## Main definitions

* `Canon.BHMVPlanar.IsBandedNet`

## Main results

* `Canon.BHMVPlanar.IsBandedNet.pow_smul_mk_eq`
-/

noncomputable section

open Set Function Bundle
open Canon.Skein (IsPlanarTangle stripEnd)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift)
open Canon.Skein.BoxAlgebra (flatPt rimSeg rimPoint rimLevel rimEnd)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g m : ℕ}

/-- The upright legs at given positions between the levels just outside the holes. -/
def middleLegs (y : Fin m → ℝ) : Set (ℝ × ℝ) :=
  {q | (∃ r, q.1 = y r) ∧ |q.2| ≤ 101 / 100}

/-- A flat link that consists of a tangle below the holes, one above them and upright legs at
the given positions between. -/
def IsBandedNet (y : Fin m → ℝ) (P : PlanarMatching 0 m) (Q : PlanarMatching m 0) (c c' : ℕ)
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) : Prop :=
  ∃ (U V : Set (ℝ × ℝ)) (lo hi : ℝ),
    IsPlanarTangle Fin.elim0 y lo (-(101 / 100)) U P c ∧
      IsPlanarTangle y Fin.elim0 (101 / 100) hi V Q c' ∧
      (∀ q ∈ U ∪ V, 0 < q.1 ∧ q.1 < 3 * g + 6 / 5 ∧ |q.2| < 8 / 5) ∧
      (inSpace L).support =
        framed (𝓡 3) (slabMap id) '' planarLift (U ∪ V ∪ middleLegs y)

/-- The points of a flat link are the points of the middle level over its plane set. -/
lemma mem_image_iff_of_support {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {S : Set (ℝ × ℝ)} (hS : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift S)
    (y : standardHandlebodyUnion [g]) :
    y ∈ L.image ↔ (y.1 0, y.1 1) ∈ S ∧ y.1 2 = 1 / 2 := by
  have himg : (Subtype.val : standardHandlebodyUnion [g] → Space) '' L.image =
      (inSpace L).image := by rw [inSpace, FramedLink.image_map]
  rw [← (Subtype.val_injective.mem_set_image (s := L.image)), himg, FramedLink.image, hS,
    proj_image_framed_planarLift]
  constructor
  · rintro ⟨q, hq, e⟩
    rw [← e]
    simpa using hq
  · rintro ⟨hq, h2⟩
    refine ⟨_, hq, ?_⟩
    ext i
    fin_cases i <;> simp [h2]

/-- A flat link meets no line of the region twice. -/
lemma injOn_regionProj_of_support {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {S : Set (ℝ × ℝ)} (hS : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift S) :
    InjOn (regionProj g) L.image := fun y hy z hz e => by
  have e' := congrArg Subtype.val e
  simp only [coe_regionProj, Prod.mk.injEq] at e'
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [e'.1, e'.2,
    ((mem_image_iff_of_support hS y).1 hy).2.trans ((mem_image_iff_of_support hS z).1 hz).2.symm]

section View

variable {ξ η : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hη : ContDiff ℝ ∞ η) (hξ' : ∀ t, 0 < deriv ξ t)
  (hη' : ∀ t, 0 < deriv η t) (hreg : ∀ w, bandChart ξ η w ∈ planarRegion g)

/-- The window over a band. -/
def bandWindow : FibreWindow 𝓘(ℝ, ℝ × ℝ) (standardHandlebodyOrientation [g]) (regionProj g) :=
  slabWindow (contDiff_bandChart hξ hη)
    (injective_bandChart (strictMono_of_deriv_pos hξ') (strictMono_of_deriv_pos hη'))
    (det_bandChart_pos hξ hη hξ' hη') hreg

variable {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {S : Set (ℝ × ℝ)}
  {k l : ℕ} {x : Fin k → ℝ} {x' : Fin l → ℝ} {T : Set (ℝ × ℝ)} {D : PlanarMatching k l} {c : ℕ}

variable {W' : FibreWindow 𝓘(ℝ, ℝ × ℝ) (standardHandlebodyOrientation [g]) (regionProj g)}
  (hrange : range W'.base = range (bandWindow hξ hη hξ' hη' hreg).base)
  (hspace : ∀ q, W'.space q = (bandWindow hξ hη hξ' hη' hreg).space ((2 : ℝ) • q))
include hspace

/-- The inner part of the square lies in the disc round it. -/
theorem mem_closedDisc_bandWindow {w : ℝ × ℝ} (hw : w.1 ^ 2 + w.2 ^ 2 ≤ 2) :
    (⟨bandChart ξ η w, hreg w⟩ : planarRegion g) ∈ W'.closedDisc (3 / 4) := by
  set W := bandWindow hξ hη hξ' hη' hreg with hW
  have hbase : ∀ z : ℝ × ℝ, W'.base z = W.base ((2 : ℝ) • z) := fun z => by
    have h := W'.proj_space (flatPt z)
    rw [hspace, W.proj_space, Skein.BoxAlgebra.planeProj_flatPt] at h
    exact h.symm.trans (congrArg W.base (by ext <;> simp [planeProj, flatPt,
      Skein.Encircling.graphPt]))
  refine ⟨(1 / 2 : ℝ) • w, ?_, ?_⟩
  · show (1 / 2 * w.1) ^ 2 + (1 / 2 * w.2) ^ 2 ≤ _
    nlinarith
  · rw [hbase, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    rfl

include hrange in
/-- **The view of a band.** If a flat link over a band shows a tangle of the square continued by
straight lines, the disc round the square has the ends of the lines as rim, joined by the
matching, and the circles of the tangle. -/
theorem bandView
    (htube : ∀ a q, (bandWindow hξ hη hξ' hη' hreg).space q ∈ W'.tube a ↔
      axisDistSq q ≤ 4 * a ^ 2)
    (hS : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift S)
    (hx : ∀ i, |x i| < 1) (hx' : ∀ i, |x' i| < 1) (hxi : Injective x) (hxi' : Injective x')
    (hT : IsPlanarTangle x x' (-1) 1 T D c) (hT1 : ∀ w ∈ T, |w.1| < 1)
    (hshow : ∀ w, bandChart ξ η w ∈ S ↔
      w ∈ T ∨ (∃ i, w.1 = x i) ∧ w.2 ≤ -1 ∨ (∃ i, w.1 = x' i) ∧ 1 ≤ w.2) :
    W'.IsTransverseToRim L ∧
      W'.rim L = range (rimPoint (bandWindow hξ hη hξ' hη' hreg) x x') ∧
      (∀ z w, W'.IsJoined L (rimPoint (bandWindow hξ hη hξ' hη' hreg) x x' z)
        (rimPoint (bandWindow hξ hη hξ' hη' hreg) x x' w) ↔ w = z ∨ w = D.partner z) ∧
      W'.discCircles L = c := by
  set W := bandWindow hξ hη hξ' hη' hreg with hW
  have hreg' := isRegularShadow_of_support hS
  have hover : L.image ∩ regionProj g ⁻¹' range W.base =
      W.space '' (flatPt '' (bandChart ξ η ⁻¹' S)) := by
    ext y
    constructor
    · rintro ⟨hy, w, hw⟩
      obtain ⟨hq, h2⟩ := (mem_image_iff_of_support hS y).1 hy
      have e : bandChart ξ η w = (y.1 0, y.1 1) := congrArg Subtype.val hw
      refine ⟨_, mem_image_of_mem _ (show w ∈ bandChart ξ η ⁻¹' S by
        rw [mem_preimage, e]; exact hq), Subtype.ext ?_⟩
      show (slabSpace hreg (flatPt w) : Space) = y
      rw [coe_slabSpace]
      ext i
      fin_cases i <;> simp [flatPt, Skein.Encircling.graphPt, e, h2, Real.sigmoid_zero]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨(mem_image_iff_of_support hS _).2 ?_, _, (W.proj_space _).symm⟩
      show (((slabSpace hreg (flatPt w) : Space) 0, (slabSpace hreg (flatPt w) : Space) 1) ∈ _) ∧
        (slabSpace hreg (flatPt w) : Space) 2 = _
      rw [coe_slabSpace]
      simp only [flatPt, Skein.Encircling.graphPt]
      exact ⟨by simpa using hw, by simp [Real.sigmoid_zero]⟩
  have hcol := Skein.BoxAlgebra.isCollared_of_lines hrange hspace htube hreg'
    ((finite_range x).union (finite_range x'))
    (by rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [hx i, hx' i]) hover fun w hw => by
      rcases (hshow w).1 hw with h | ⟨⟨i, hi⟩, h⟩ | ⟨⟨i, hi⟩, h⟩
      · exact .inl ⟨hT1 w h, abs_le.2 (hT.level_mem h)⟩
      · exact .inr ⟨le_abs.2 (.inr (by linarith)), .inl ⟨i, hi.symm⟩⟩
      · exact .inr ⟨le_abs.2 (.inl h), .inr ⟨i, hi.symm⟩⟩
  refine ⟨hcol.isTransverseToRim (by norm_num),
    Skein.BoxAlgebra.pairing_of_isPlanarTangle hrange hspace htube hx hx' hxi hxi' hT hT1 hover
      fun w hle => ?_⟩
  rw [mem_preimage, hshow]
  have hlev : ∀ a : ℝ, w.1 = a → |w.2| ≤ rimLevel a := fun a e => by
    rw [rimLevel]
    exact Real.abs_le_sqrt (by rw [e] at hle; linarith)
  constructor
  · rintro (h | ⟨⟨i, hi⟩, h⟩ | ⟨⟨i, hi⟩, h⟩)
    · exact .inl h
    · refine .inr ⟨.inl i, Skein.BoxAlgebra.mem_rimSeg_inl.2 ⟨⟨?_, h⟩, hi⟩⟩
      linarith [(abs_le.1 (hlev _ hi)).1]
    · exact .inr ⟨.inr i, Skein.BoxAlgebra.mem_rimSeg_inr.2
        ⟨⟨h, (abs_le.1 (hlev _ hi)).2⟩, hi⟩⟩
  · rintro (h | ⟨i | i, h⟩)
    · exact .inl h
    · obtain ⟨⟨-, h1⟩, hi⟩ := Skein.BoxAlgebra.mem_rimSeg_inl.1 h
      exact .inr (.inl ⟨⟨i, hi⟩, h1⟩)
    · obtain ⟨⟨h1, -⟩, hi⟩ := Skein.BoxAlgebra.mem_rimSeg_inr.1 h
      exact .inr (.inr ⟨⟨i, hi⟩, h1⟩)

end View

/-- A tangle in the range of a band chart on the inner square is the image of one in the square. -/
lemma exists_squareTangle {ξ η : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hη : ContDiff ℝ ∞ η)
    (hξ' : ∀ t, 0 < deriv ξ t) (hη' : ∀ t, 0 < deriv η t) {k l : ℕ} {x : Fin k → ℝ}
    {x' : Fin l → ℝ} {u : Fin k → ℝ} {u' : Fin l → ℝ} {a b : ℝ} {U : Set (ℝ × ℝ)}
    {D : PlanarMatching k l} {c : ℕ} (hU : IsPlanarTangle u u' a b U D c)
    (hx : ∀ i, ξ (x i) = u i) (hx' : ∀ i, ξ (x' i) = u' i)
    (hlow : ∀ i, η (-1) = a ∧ |x i| ≤ 1) (hup : ∀ i, η 1 = b ∧ |x' i| ≤ 1)
    (hUξ : ∀ q ∈ U, ∃ v, |v| < 1 ∧ ξ v = q.1)
    (hUη : ∀ q ∈ U, q.2 ∈ Icc (η (-1)) (η 1) ∧ (q.2 = η (-1) → q.2 = a) ∧ (q.2 = η 1 → q.2 = b)) :
    ∃ T, IsPlanarTangle x x' (-1) 1 T D c ∧ (∀ w ∈ T, |w.1| < 1) ∧
      ∀ w, bandChart ξ η w ∈ U ↔ w ∈ T := by
  have hmξ := strictMono_of_deriv_pos hξ'
  have hmη := strictMono_of_deriv_pos hη'
  have hGi := injective_bandChart hmξ hmη
  have hin : ∀ q ∈ U, q ∈ bandChart ξ η '' (Icc (-1) 1 ×ˢ Icc (-1) 1) := fun q hq => by
    obtain ⟨v, hv, ev⟩ := hUξ q hq
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      hη.continuous.continuousOn (hUη q hq).1
    exact ⟨(v, t), ⟨abs_le.1 hv.le, ht⟩, Prod.ext ev et⟩
  set f := invFun (bandChart ξ η) with hf
  have hfG : ∀ q ∈ U, bandChart ξ η (f q) = q := fun q hq =>
    invFun_eq (image_subset_range _ _ (hin q hq))
  have hfl : ∀ w, f (bandChart ξ η w) = w := leftInverse_invFun hGi
  refine ⟨f '' U, hU.imageOn ((continuousOn_invFun_image
      (contDiff_bandChart hξ hη).continuous hGi (isCompact_Icc.prod isCompact_Icc)).mono hin)
      (fun p hp q hq e => (hfG p hp).symm.trans ((congrArg _ e).trans (hfG q hq)))
      (fun i => ?_) (fun i => ?_) fun p hp => ?_, ?_, fun w => ⟨fun h => ⟨_, h, hfl w⟩, ?_⟩⟩
  · rw [← hfl (x i, -1)]
    exact congrArg f (Prod.ext (hx i).symm (hlow i).1.symm)
  · rw [← hfl (x' i, 1)]
    exact congrArg f (Prod.ext (hx' i).symm (hup i).1.symm)
  · obtain ⟨w, ⟨-, hw⟩, e⟩ := hin p hp
    obtain ⟨-, h1, h2⟩ := hUη p hp
    rw [← e, hfl]
    refine ⟨hw, fun h => ?_, fun h => ?_⟩ <;> rw [e]
    · exact h1 (by rw [← e, ← h]; rfl)
    · exact h2 (by rw [← e, ← h]; rfl)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨v, hv, ev⟩ := hUξ q hq
    have e : ξ (f q).1 = q.1 := congrArg Prod.fst (hfG q hq)
    rwa [hmξ.injective (e.trans ev.symm)]
  · rintro ⟨q, hq, rfl⟩
    rwa [hfG q hq]

variable {K : Type*} [CommRing K] {A : Kˣ} {δ : K}

/-- **Banded nets.** Two flat links banded by the holes with the same legs and matchings have the
same class, each times the loop values of the circles of the other. -/
theorem IsBandedNet.pow_smul_mk_eq {y : Fin m → ℝ} {P : PlanarMatching 0 m}
    {Q : PlanarMatching m 0} {c₁ c₁' c₂ c₂' : ℕ}
    {L₁ L₂ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hy : Injective y)
    (h₁ : IsBandedNet y P Q c₁ c₁' L₁) (h₂ : IsBandedNet y P Q c₂ c₂' L₂) :
    δ ^ (c₂ + c₂') • SkeinModule.mk (standardHandlebodyOrientation [g]) K A L₁ =
      δ ^ (c₁ + c₁') • SkeinModule.mk (standardHandlebodyOrientation [g]) K A L₂ := by
  classical
  obtain ⟨U₁, V₁, lo₁, hi₁, hU₁, hV₁, hb₁, hs₁⟩ := h₁
  obtain ⟨U₂, V₂, lo₂, hi₂, hU₂, hV₂, hb₂, hs₂⟩ := h₂
  have hcpt : ∀ {k l : ℕ} {u : Fin k → ℝ} {u' : Fin l → ℝ} {a b c U D},
      IsPlanarTangle u u' a b U D c → IsCompact U := fun h => by
    obtain ⟨P, O, rfl, hP, hO, -⟩ := h.exists_pieces
    exact (isCompact_iUnion fun z => (hP z).1).union (isCompact_iUnion fun i => (hO i).1)
  set K₀ := (U₁ ∪ V₁) ∪ (U₂ ∪ V₂) with hK₀
  have hb : ∀ q ∈ K₀, 0 < q.1 ∧ q.1 < 3 * g + 6 / 5 ∧ |q.2| < 8 / 5 := fun q hq =>
    hq.elim (hb₁ q) (hb₂ q)
  have hKc : IsCompact K₀ :=
    ((hcpt hU₁).union (hcpt hV₁)).union ((hcpt hU₂).union (hcpt hV₂))
  obtain ⟨ξ, hξs, hξ', hξ, hξu⟩ := exists_chart_of_isCompact hKc
    (show (0 : ℝ) < 3 * g + 6 / 5 by positivity) fun q hq => ⟨(hb q hq).1, (hb q hq).2.1⟩
  obtain ⟨d, hd, hdK⟩ := hKc.exists_forall_le'
    (f := fun q : ℝ × ℝ => 8 / 5 - |q.2|) (a := 0) (by fun_prop)
    fun q hq => sub_pos.2 (hb q hq).2.2
  set M := 8 / 5 - min d (1 / 2) / 2 with hM
  have hM' : 103 / 100 < M ∧ M < 8 / 5 := by
    have := lt_min hd (show (0 : ℝ) < 1 / 2 by norm_num)
    constructor <;> simp only [hM] <;> linarith [min_le_right d (1 / 2 : ℝ)]
  have hKM : ∀ q ∈ K₀, |q.2| < M := fun q hq => by
    have := hdK q hq
    have := lt_min hd (show (0 : ℝ) < 1 / 2 by norm_num)
    simp only [hM]
    linarith [min_le_left d (1 / 2 : ℝ)]
  obtain ⟨η, hηs, hη', hη, hη₀, hη₁⟩ := exists_intervalChart (lo := -(8 / 5)) (hi := -1)
    (p := -M) (q := -(101 / 100)) (by linarith [hM'.2]) (by linarith [hM'.1]) (by norm_num)
  obtain ⟨θ, hθs, hθ', hθ, hθ₀, hθ₁⟩ := exists_intervalChart (lo := 1) (hi := 8 / 5)
    (p := 101 / 100) (q := M) (by norm_num) (by linarith [hM'.1]) hM'.2
  have hmξ := strictMono_of_deriv_pos hξ'
  have hmη := strictMono_of_deriv_pos hη'
  have hmθ := strictMono_of_deriv_pos hθ'
  have hreg : ∀ {ζ : ℝ → ℝ}, (∀ t, 1 < |ζ t| ∧ |ζ t| < 8 / 5) →
      ∀ w, bandChart ξ ζ w ∈ planarRegion g := fun {ζ} hζ w => by
    obtain ⟨e₁, e₂⟩ := hξ w.1
    obtain ⟨e₃, e₄⟩ := hζ w.2
    refine mem_planarRegion.2 ⟨?_, fun i => ?_⟩ <;> simp only [bandChart]
    · nlinarith [sq_abs (ζ w.2), abs_nonneg (ζ w.2)]
    · nlinarith [sq_abs (ζ w.2), abs_nonneg (ζ w.2), sq_nonneg (ξ w.1 - 3 * ((i : ℝ) + 1))]
  have hηr := hreg (ζ := η) fun t => by
    rw [abs_of_neg (by linarith [(hη t).2])]
    exact ⟨by linarith [(hη t).2], by linarith [(hη t).1]⟩
  have hθr := hreg (ζ := θ) fun t => by
    rw [abs_of_pos (by linarith [(hθ t).1])]
    exact ⟨by linarith [(hθ t).1], by linarith [(hθ t).2]⟩
  obtain ⟨W₀, hr₀, hp₀, htu₀⟩ :=
    Skein.BoxAlgebra.exists_coarse (bandWindow hξs hηs hξ' hη' hηr)
  obtain ⟨W₁, hr₁, hp₁, htu₁⟩ :=
    Skein.BoxAlgebra.exists_coarse (bandWindow hξs hθs hξ' hθ' hθr)
  set W := ![W₀, W₁] with hW
  -- the legs in the charts
  have hx : ∀ r, ∃ u : ℝ, |u| < 1 ∧ ξ u = y r := fun r =>
    hξu (y r, -(101 / 100)) (.inl (.inl (hU₁.end_mem (.inr r))))
  choose x hx1 hx using hx
  have hxi : Injective x := fun r s e => hy (by rw [← hx, e, hx])
  have key : ∀ {U V : Set (ℝ × ℝ)} {lo hi : ℝ} {c c' : ℕ}
      {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])},
      U ∪ V ⊆ K₀ → IsPlanarTangle Fin.elim0 y lo (-(101 / 100)) U P c →
      IsPlanarTangle y Fin.elim0 (101 / 100) hi V Q c' →
      (inSpace L).support =
        framed (𝓡 3) (slabMap id) '' planarLift (U ∪ V ∪ middleLegs y) →
      (∀ j, (W j).IsTransverseToRim L) ∧
        regionProj g '' L.image \ ⋃ j, (W j).closedDisc (3 / 4) =
          Subtype.val ⁻¹' middleLegs y \ ⋃ j, (W j).closedDisc (3 / 4) ∧
        ((W 0).rim L = range (rimPoint (bandWindow hξs hηs hξ' hη' hηr) Fin.elim0 x) ∧
          ∀ z w, (W 0).IsJoined L (rimPoint (bandWindow hξs hηs hξ' hη' hηr) Fin.elim0 x z)
            (rimPoint (bandWindow hξs hηs hξ' hη' hηr) Fin.elim0 x w) ↔
              w = z ∨ w = P.partner z) ∧
        ((W 1).rim L = range (rimPoint (bandWindow hξs hθs hξ' hθ' hθr) x Fin.elim0) ∧
          ∀ z w, (W 1).IsJoined L (rimPoint (bandWindow hξs hθs hξ' hθ' hθr) x Fin.elim0 z)
            (rimPoint (bandWindow hξs hθs hξ' hθ' hθr) x Fin.elim0 w) ↔
              w = z ∨ w = Q.partner z) ∧
        ∑ j, (W j).discCircles L = c + c' := by
    intro U V lo hi c c' L hUV hU hV hs
    have hUK : ∀ q ∈ U, q ∈ K₀ := fun q h => hUV (.inl h)
    have hVK : ∀ q ∈ V, q ∈ K₀ := fun q h => hUV (.inr h)
    have hU' : IsPlanarTangle Fin.elim0 y (η (-1)) (-(101 / 100)) U P c :=
      hU.change_low fun p hp => by rw [hη₀]; linarith [(abs_lt.1 (hKM p (hUK p hp))).1]
    obtain ⟨T, hT, hT1, hTU⟩ := exists_squareTangle hξs hηs hξ' hη' hU' (x := Fin.elim0)
      (fun i => i.elim0) hx (fun i => i.elim0) (fun i => ⟨hη₁, (hx1 i).le⟩)
      (fun q hq => hξu q (hUK q hq)) fun q hq =>
        ⟨⟨(hU'.level_mem hq).1, hη₁ ▸ (hU'.level_mem hq).2⟩, id, fun h => h.trans hη₁⟩
    have hV' : IsPlanarTangle y Fin.elim0 (101 / 100) (θ 1) V Q c' := by
      obtain ⟨K', O, hT', hK', hO, d₁, d₂, d₃⟩ := hV.exists_pieces
      have hVlt : ∀ p ∈ V, p.2 < θ 1 := fun p hp => by
        rw [hθ₁]; exact (abs_lt.1 (hKM p (hVK p hp))).2
      refine ⟨⟨K', O, hT', fun z => ?_, fun i => ?_, d₁, d₂, d₃⟩⟩
      · obtain ⟨hc, hcon, he, hp, hside⟩ := hK' z
        have hend : ∀ z, stripEnd y Fin.elim0 (101 / 100) (θ 1) z =
            stripEnd y Fin.elim0 (101 / 100) hi z := by
          rintro (r | r)
          exacts [rfl, r.elim0]
        refine ⟨hc, hcon, hend z ▸ he, hp, fun p hpK => ?_⟩
        have hpV : p ∈ V := hT'.symm.subset (.inl (mem_iUnion.2 ⟨z, hpK⟩))
        refine ⟨⟨(hside p hpK).1.1, (hVlt p hpV).le⟩, fun h => ?_⟩
        rw [hend, hend]
        exact (hside p hpK).2 (.inl (h.resolve_right (hVlt p hpV).ne))
      · obtain ⟨hc, hcon, hside⟩ := hO i
        exact ⟨hc, hcon, fun p hp => ⟨(hside p hp).1,
          hVlt p (hT'.symm.subset (.inr (mem_iUnion.2 ⟨i, hp⟩)))⟩⟩
    obtain ⟨T', hT', hT'1, hTV⟩ := exists_squareTangle hξs hθs hξ' hθ' hV' (x' := Fin.elim0)
      hx (fun i => i.elim0) (fun i => ⟨hθ₀, (hx1 i).le⟩) (fun i => i.elim0)
      (fun q hq => hξu q (hVK q hq)) fun q hq =>
        ⟨⟨hθ₀ ▸ (hV'.level_mem hq).1, (hV'.level_mem hq).2⟩, fun h => h.trans hθ₀, id⟩
    have hVU : ∀ q, q ∈ V → ¬ q.2 < 0 := fun q hq h => by linarith [(hV.level_mem hq).1]
    have hUV' : ∀ q, q ∈ U → ¬ 0 < q.2 := fun q hq h => by linarith [(hU.level_mem hq).2]
    obtain ⟨ht₀, hrim₀, hj₀, hc₀⟩ := bandView hξs hηs hξ' hη' hηr hr₀ hp₀ htu₀ hs
      (x := Fin.elim0) (fun i => i.elim0) hx1 (fun i => i.elim0) hxi hT hT1 fun w => by
        have hw : η w.2 < 0 := by linarith [(hη w.2).2]
        simp only [mem_union, ← hTU, middleLegs, mem_ofPred_eq, IsEmpty.exists_iff, false_and,
          false_or]
        rw [or_iff_left (fun h => hVU _ h hw)]
        refine or_congr_right (and_congr ⟨fun ⟨r, hr⟩ => ⟨r, hmξ.injective (hr.trans (hx r).symm)⟩,
          fun ⟨r, hr⟩ => ⟨r, by simp only [bandChart, hr, hx]⟩⟩ ?_)
        simp only [bandChart, abs_of_neg hw]
        rw [← hmη.le_iff_le (a := 1), hη₁]
        constructor <;> intro h <;> linarith
    obtain ⟨ht₁, hrim₁, hj₁, hc₁⟩ := bandView hξs hθs hξ' hθ' hθr hr₁ hp₁ htu₁ hs
      (x' := Fin.elim0) hx1 (fun i => i.elim0) hxi (fun i => i.elim0) hT' hT'1 fun w => by
        have hw : 0 < θ w.2 := by linarith [(hθ w.2).1]
        simp only [mem_union, ← hTV, middleLegs, mem_ofPred_eq, IsEmpty.exists_iff, false_and,
          or_false]
        rw [or_iff_right (fun h => hUV' _ h hw)]
        refine or_congr_right (and_congr ⟨fun ⟨r, hr⟩ => ⟨r, hmξ.injective (hr.trans (hx r).symm)⟩,
          fun ⟨r, hr⟩ => ⟨r, by simp only [bandChart, hr, hx]⟩⟩ ?_)
        simp only [bandChart, abs_of_pos hw]
        rw [← hmθ.le_iff_le (b := -1), hθ₀]
    refine ⟨Fin.forall_fin_two.2 ⟨ht₀, ht₁⟩, ?_, ⟨hrim₀, hj₀⟩,
      ⟨hrim₁, hj₁⟩, by rw [Fin.sum_univ_two]; exact congrArg₂ (· + ·) hc₀ hc₁⟩
    have hsq : ∀ {T : Set (ℝ × ℝ)} {k l : ℕ} {u : Fin k → ℝ} {u' : Fin l → ℝ} {D d},
        IsPlanarTangle u u' (-1) 1 T D d → (∀ w ∈ T, |w.1| < 1) →
        ∀ w ∈ T, w.1 ^ 2 + w.2 ^ 2 ≤ 2 := fun hT h w hw => by
      nlinarith [abs_lt.1 (h w hw), (hT.level_mem hw).1, (hT.level_mem hw).2]
    ext b
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hn⟩
      refine ⟨?_, hn⟩
      obtain ⟨(h | h) | h, -⟩ := (mem_image_iff_of_support hs p).1 hp
      · obtain ⟨v, hv, ev⟩ := hξu _ (hUK _ h)
        obtain ⟨t, -, et⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
          hηs.continuous.continuousOn (show p.1 1 ∈ Icc (η (-1)) (η 1) from
            ⟨(hU'.level_mem h).1, hη₁ ▸ (hU'.level_mem h).2⟩)
        have e : bandChart ξ η (v, t) = (p.1 0, p.1 1) := Prod.ext ev et
        refine absurd (mem_iUnion.2 ⟨0, ?_⟩) hn
        rw [show regionProj g p = ⟨bandChart ξ η (v, t), hηr _⟩ from
          Subtype.ext e.symm]
        exact mem_closedDisc_bandWindow hξs hηs hξ' hη' hηr hp₀
            (hsq hT hT1 _ ((hTU _).1 (by rw [e]; exact h)))
      · obtain ⟨v, hv, ev⟩ := hξu _ (hVK _ h)
        obtain ⟨t, -, et⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
          hθs.continuous.continuousOn (show p.1 1 ∈ Icc (θ (-1)) (θ 1) from
            ⟨hθ₀ ▸ (hV'.level_mem h).1, (hV'.level_mem h).2⟩)
        have e : bandChart ξ θ (v, t) = (p.1 0, p.1 1) := Prod.ext ev et
        refine absurd (mem_iUnion.2 ⟨1, ?_⟩) hn
        rw [show regionProj g p = ⟨bandChart ξ θ (v, t), hθr _⟩ from
          Subtype.ext e.symm]
        exact mem_closedDisc_bandWindow hξs hθs hξ' hθ' hθr hp₁
            (hsq hT' hT'1 _ ((hTV _).1 (by rw [e]; exact h)))
      · exact h
    · rintro ⟨hb, hn⟩
      refine ⟨?_, hn⟩
      have hy' : (!₂[b.1.1, b.1.2, 1 / 2] : Space) ∈ standardHandlebodyUnion [g] :=
        mem_union_singleton.2 ⟨by simp, by simp; norm_num⟩
      exact ⟨⟨_, hy'⟩, (mem_image_iff_of_support hs _).2 ⟨.inr (by simpa using hb), by simp⟩,
        Subtype.ext (by simp)⟩
  obtain ⟨ht, hsh, ⟨hrim0, hj0⟩, ⟨hrim1, hj1⟩, hc⟩ := key subset_union_left hU₁ hV₁ hs₁
  obtain ⟨ht', hsh', ⟨hrim0', hj0'⟩, ⟨hrim1', hj1'⟩, hc'⟩ := key subset_union_right hU₂ hV₂ hs₂
  have hdisj : Pairwise (Disjoint on fun j => (W j).closedDisc 1) := by
    have hneg : ∀ b ∈ W₀.closedDisc 1, (b : planarRegion g).1.2 < -1 := by
      rintro _ ⟨z, -, rfl⟩
      obtain ⟨w, hw⟩ := hr₀.subset (mem_range_self z)
      rw [← hw]
      exact (hη w.2).2
    have hpos : ∀ b ∈ W₁.closedDisc 1, 1 < (b : planarRegion g).1.2 := by
      rintro _ ⟨z, -, rfl⟩
      obtain ⟨w, hw⟩ := hr₁.subset (mem_range_self z)
      rw [← hw]
      exact (hθ w.2).1
    have h01 : Disjoint (W₀.closedDisc 1) (W₁.closedDisc 1) :=
      Set.disjoint_left.2 fun b h h' => by linarith [hneg b h, hpos b h']
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h01 | exact h01.symm
  have hpt : ∀ {k l : ℕ} {u : Fin k → ℝ} {u' : Fin l → ℝ}
      (V : FibreWindow 𝓘(ℝ, ℝ × ℝ) (standardHandlebodyOrientation [g]) (regionProj g)) {s s'},
      regionProj g (rimPoint V u u' s) = regionProj g (rimPoint V u u' s') →
      rimPoint V u u' s = rimPoint V u u' s' := fun {k l u u'} V {s s'} e => by
    have e' := V.planeProj_eq (e.trans (V.proj_space _))
    simp only [rimPoint]
    rw [show rimEnd u u' s = rimEnd u u' s' from by simpa using e']
  have hinj := fun {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {S : Set (ℝ × ℝ)}
    (hS : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift S) =>
      eq_empty_of_forall_notMem (s := L.shadowCrossings (regionProj g))
        fun _ ⟨p, hp, q, hq, hne, ep, eq⟩ =>
          hne (injOn_regionProj_of_support hS hp hq (ep.trans eq.symm))
  have hyp := fun j => show ∀ y ∈ (W j).rim L₁, ∀ z ∈ (W j).rim L₁, ∀ y' ∈ (W j).rim L₂,
      ∀ z' ∈ (W j).rim L₂, regionProj g y = regionProj g y' → regionProj g z = regionProj g z' →
      ((W j).IsJoined L₁ y z ↔ (W j).IsJoined L₂ y' z') by
    intro p hp q hq p' hp' q' hq' ep eq
    fin_cases j
    · obtain ⟨s, rfl⟩ := hrim0.subset hp
      obtain ⟨t, rfl⟩ := hrim0.subset hq
      obtain ⟨s', rfl⟩ := hrim0'.subset hp'
      obtain ⟨t', rfl⟩ := hrim0'.subset hq'
      rw [← hpt _ ep, ← hpt _ eq]
      exact (hj0 s t).trans (hj0' s t).symm
    · obtain ⟨s, rfl⟩ := hrim1.subset hp
      obtain ⟨t, rfl⟩ := hrim1.subset hq
      obtain ⟨s', rfl⟩ := hrim1'.subset hp'
      obtain ⟨t', rfl⟩ := hrim1'.subset hq'
      rw [← hpt _ ep, ← hpt _ eq]
      exact (hj1 s t).trans (hj1' s t).symm
  have h := FramedLink.pow_smul_mk_eq_of_sameJoins (R := K) (A := A)
    (isIntervalBundleWithZeroSection_regionProj g) (by simp) ((W 0).base (0, 0)) hdisj
    (r := 3 / 4) (by norm_num) (hsh.trans hsh'.symm) (isRegularShadow_of_support hs₁)
    (isRegularShadow_of_support hs₂) (hinj hs₁) (hinj hs₂)
    (differential_regionProj_of_support hs₁) (differential_regionProj_of_support hs₂) ht ht' hyp
  rw [hc, hc', ← hδA] at h
  exact h

end Canon.BHMVPlanar

end
