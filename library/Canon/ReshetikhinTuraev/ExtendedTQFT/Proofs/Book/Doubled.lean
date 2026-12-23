/-
A closed 2-cell made of two cofolds.
-/
import Canon.Lemmas.BordismPresentation.Model.BubbleShape
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.ClosedHomeomorph
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.CofoldPoint

/-!
# A closed 2-cell made of two cofolds

The time reversal of a cofold of `S`, an isomorphism `L` of `S` and the cofold itself make a closed
3-manifold, which is `[0, 1] × S` with the ends glued by `L` and the segments over the incoming end
collapsed.  A connected closed 2-cell over such a space is the composite of the three, as soon as
the orientations agree at one point.

## Main results

* `PlanarBook.doubled_eq_mk`
-/

open Set Function Topology BordismB BordismB.TwoBordism Oriented Manifold
open scoped Manifold ContDiff
open BordismPresentation BordismPresentation.Model
open BordismPresentation.Fold (IsCofoldMap left right)

noncomputable section

namespace FurtherProofs.PlanarBook

section Half

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]

/-- The half of the loop which is run forwards is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_loopForth {t : Icc (0 : ℝ) 1} (h₀ : t ≠ left) (y : Y) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (Prod.map loopForth id) (t, y) := by
  have ht : 0 < (t : ℝ) := t.2.1.lt_of_ne fun h => h₀ (Subtype.ext h.symm)
  have h := (isRealCoord_Icc (a := 0) (b := 1)).isLocalDiffeomorphAt_prod (I := I) (N := Y)
    (isRealCoord_Icc (a := 0) (b := 1)) (U := Ioi 0) (V := Ioi (1 / 2)) isOpen_Ioi isOpen_Ioi
    (φ := fun t => (1 + t) / 2) (ψ := fun s => 2 * s - 1)
    (contDiff_const.add contDiff_id |>.div_const 2).contDiffOn
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
    (fun t ht htJ => ⟨by simp only [mem_Ioi] at ht ⊢; linarith,
      by constructor <;> linarith [htJ.1, htJ.2]⟩)
    (fun s hs hsJ => ⟨by simp only [mem_Ioi] at hs ⊢; linarith,
      by simp only [mem_Ioi] at hs; constructor <;> linarith [hsJ.2]⟩)
    (fun t _ _ => by ring) (fun s _ _ => by ring) (p := (t, y)) ht
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h (.of_forall fun p => ?_)
  exact Prod.ext (projIcc_of_mem zero_le_one (loopForth p.1).2) rfl

/-- The half of the loop which is run forwards preserves the orientation. -/
theorem preservesAt_loopForth [FiniteDimensional ℝ E] [IsManifold I 1 Y]
    (o : Manifold.Orientation I Y) {t : Icc (0 : ℝ) 1} (h₁ : t ≠ right) (y : Y) :
    ((Manifold.Orientation.icc 0 1).prod o).PreservesAt ((Manifold.Orientation.icc 0 1).prod o)
      (Prod.map loopForth id) (t, y) := by
  have ht : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h => h₁ (Subtype.ext h)
  have hφ : ContDiff ℝ 1 fun s : ℝ => (1 + s) / 2 := by fun_prop
  have hd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) loopForth t := by
    have h := (contMDiffOn_projIcc (n := 1) (x := 0) (y := 1)).comp_contMDiff
      (hφ.contMDiff.comp (contMDiff_subtypeVal_Icc (n := 1))) fun s => (loopForth s).2
    refine MDifferentiableAt.congr_of_eventuallyEq ((h t).mdifferentiableAt one_ne_zero)
      (.of_forall fun s => (projIcc_of_mem zero_le_one (loopForth s).2).symm)
  refine Manifold.Orientation.PreservesAt.prodMap ?_ (Manifold.Orientation.preservesAt_id _ _)
    hd mdifferentiableAt_id
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    (Manifold.Orientation.preservesAt_subtypeVal_icc
      (by simp only [loopForth]; linarith : (loopForth t : ℝ) < 1)) ?_
    ((contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero) hd
  exact Manifold.Orientation.PreservesAt.comp (f := Subtype.val) (g := fun s : ℝ => (1 + s) / 2)
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
      (((hasDerivAt_id (t : ℝ)).const_add 1).div_const 2) (by norm_num) _)
    (Manifold.Orientation.preservesAt_subtypeVal_icc ht)
    (hφ.contMDiff.mdifferentiableAt one_ne_zero)
    ((contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero)

end Half

/-- **A closed 2-cell made of two cofolds.** -/
theorem doubled_eq_mk {M : ClosedOrientedManifold 1} [Nonempty M.carrier]
    {S : BordismB M (.empty 1)} {S' : BordismB (.empty 1) M} {r : S.carrier → S'.carrier}
    (hr : Surjective r) {W : TwoBordism (glue S' S) (BordismB.cylinder (.empty 1))}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : IsCofoldMap r W q) (L : CollarDiffeo S S)
    (X : TwoBordism (BordismB.cylinder (.empty 1)) (BordismB.cylinder (.empty 1)))
    [ConnectedSpace X.carrier]
    {Φ : Icc (0 : ℝ) 1 × S.carrier → X.carrier} (hΦ : Continuous Φ) (hΦs : Surjective Φ)
    (hΦe : IsDoubledMap L Φ) {p₀ : S.carrier} (hp₀ : p₀ ∉ range S.inCollar)
    (hloc : ∀ s, s ≠ left → s ≠ right →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 2)) ((𝓡∂ 1).prod (𝓡∂ 2)) ∞ Φ (s, p₀) ∧
        ((Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt (-X.orientation) Φ
          (s, p₀)) :
    Class.vcomp (classTimeReverse (Class.mk W)) (Class.vcomp
      (Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl S') L)) (Class.mk W)) = Class.mk X := by
  obtain ⟨q, hq, t, h₀, h₁, hqt, hqo⟩ := exists_isCofoldMap_isLocalDiffeomorphAt hr hq hp₀
  obtain ⟨j₁, j₂, hc₁, hc₂, hi₁, hi₂, hcov, hmeet, hj⟩ :=
    DoubledCofold.exists_maps hq hr L hΦ hΦs hΦe
  let D := glueDiffeo (CollarDiffeo.refl S') L
  let W₂ := W.relabelSource D.toDiffeomorph D.preserves D.inCollar D.outCollar
  obtain ⟨X₀, i₁, i₂, hX⟩ := exists_isVerticalGluing (timeReverse W) W₂
  have hmk : Class.mk X₀ = Class.vcomp (classTimeReverse (Class.mk W))
      (Class.vcomp (Class.ofDiffeo D) (Class.mk W)) :=
    Class.IsVComp.eq_vcomp ⟨_, W₂, X₀, i₁, i₂, (classTimeReverse_mk W).symm,
      Class.mk_relabelSource W D, rfl, hX⟩
  obtain ⟨⟨hd₁, hd₂⟩, ⟨hii₁, hii₂⟩, ⟨hcov', him⟩, -, hsm, -⟩ := hX.1
  obtain ⟨h, hh₁, hh₂⟩ := exists_homeomorph_paste (A₁ := W.carrier) (A₂ := W.carrier)
    (X := X₀.carrier) (Y := X.carrier)
    (c₁ := fun z => (timeReverse W).targetCollar (halfLineMk 0, z))
    (c₂ := fun z => W₂.sourceCollar (halfLineMk 0, z))
    (d₁ := fun z => (timeReverse W).targetCollar (halfLineMk 0, z))
    (d₂ := fun z => W₂.sourceCollar (halfLineMk 0, z)) (.refl _) (.refl _)
    hd₁ hd₂ hii₁ hii₂ hcov' him hc₁ hc₂ hi₁ hi₂ hcov hmeet (fun _ => rfl) (fun _ => rfl)
  have : ConnectedSpace X₀.carrier := h.symm.surjective.connectedSpace h.symm.continuous
  have e : h ∘ i₂ ∘ q = Φ ∘ Prod.map loopForth id := funext fun a =>
    (hh₂ (q a)).trans (hj a.1 a.2).2
  have hs₀ : loopForth t ≠ left := fun hs => by
    have := congrArg Subtype.val hs; simp only [loopForth] at this; linarith [t.2.1]
  have hs₁ : loopForth t ≠ right := fun hs => h₁ (Subtype.ext (by
    have := congrArg Subtype.val hs; simp only [loopForth] at this; linarith))
  obtain ⟨hΦt, hΦo⟩ := hloc (loopForth t) hs₀ hs₁
  have hqn : q (t, p₀) ∉ W₂.sourceCollar '' {p | p.1.1 0 = 0} := by
    rintro ⟨⟨s, z⟩, hs, he⟩
    obtain rfl : s = halfLineMk 0 := by
      rw [← halfLineMk_coord s]
      exact congrArg halfLineMk hs
    have he' : q (t, p₀) = W.sourceCollar (halfLineMk 0, D z) := he.symm
    rcases glue_cases S' S (D z) with ⟨y, hy⟩ | ⟨p, hp⟩
    · obtain ⟨p, rfl⟩ := hr y
      rw [hy, ← hq.source_left] at he'
      rcases (hq.eq_iff _ _).1 he' with h | ⟨x, hx, -⟩
      exacts [h₀ (congrArg Prod.fst h), hp₀ ⟨_, hx.symm⟩]
    · rw [hp, ← hq.source_right] at he'
      rcases (hq.eq_iff _ _).1 he' with h | ⟨x, hx, -⟩
      exacts [h₁ (congrArg Prod.fst h), hp₀ ⟨_, hx.symm⟩]
  obtain ⟨hit, hio⟩ := hsm _ hqn
  have hit' : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 2)) ((𝓡∂ 1).prod (𝓡∂ 2)) ∞ (i₂ ∘ q) (t, p₀) :=
    hqt.comp _ _ hit
  have hΦt' : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 2)) ((𝓡∂ 1).prod (𝓡∂ 2)) ∞
      (h ∘ i₂ ∘ q) (t, p₀) := by
    rw [e]
    exact (isLocalDiffeomorphAt_loopForth h₀ p₀).comp _ _ hΦt
  have hh : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 2)) ((𝓡∂ 1).prod (𝓡∂ 2)) ∞ h (i₂ (q (t, p₀))) :=
    isLocalDiffeomorphAt_of_comp_right (j := i₂ ∘ q) hit' hΦt'
  refine hmk.symm.trans (mk_eq_mk_of_homeomorph h hh ?_)
  refine Manifold.Orientation.preservesAt_neg_neg_iff.1 ?_
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := i₂ ∘ q)
    (o := (Manifold.Orientation.icc 0 1).prod S.orientation) ?_ ?_ (hh.mdifferentiableAt (by simp))
    (hit'.mdifferentiableAt (by simp))
  · exact (Manifold.Orientation.preservesAt_neg_neg_iff.2 hio).comp hqo
      (hit.mdifferentiableAt (by simp)) (hqt.mdifferentiableAt (by simp))
  · rw [e]
    exact Manifold.Orientation.PreservesAt.comp (f := Prod.map loopForth id) (x := (t, p₀)) hΦo
      (preservesAt_loopForth _ h₁ p₀) (hΦt.mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_loopForth h₀ p₀).mdifferentiableAt (by simp))

end FurtherProofs.PlanarBook
