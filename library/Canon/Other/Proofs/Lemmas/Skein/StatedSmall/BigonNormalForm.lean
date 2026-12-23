import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.BigonBand
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Systems of crossing arcs of the bigon in positive order

Disjoint arcs that lead from the positive half line to the half line left of `-1` are nested.
Deforming them to semicircles and moving the ends shows that the number of arcs determines, with
one sign on all ends and heights falling along the line, the isotopy class in the bigon.

## Main results

* `Canon.Skein.StripModel.IsCrossing.isIsotopic`: two such systems with equally
  many arcs give isotopic stated tangles.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.StripModel

open PlaneCurves

variable {m : ℕ}

/-- Arcs from the positive half line to the half line left of `-1`, the heights of the ends on
either half line falling along it. -/
structure IsCrossing (u : Fin m → ℝ → ℂ) (h : Fin m → ℝ → ℝ) : Prop where
  left : ∀ i, 0 < (u i 0).re
  right : ∀ i, (u i 1).re < -1
  falls : ∀ i j (e : Bool), (u i (endTime e)).re < (u j (endTime e)).re →
    h j (endTime e) < h i (endTime e)

namespace IsCrossing

variable {u : Fin m → ℝ → ℂ} {h : Fin m → ℝ → ℝ}

lemma isOuter (hc : IsCrossing u h) : IsOuter u := fun i e => by
  cases e
  exacts [.inl (hc.left i), .inr (hc.right i)]

/-- Crossing arcs are nested. -/
lemma nested (hc : IsCrossing u h) (hu : IsArcSystem u) {i j : Fin m}
    (hij : (u i 0).re < (u j 0).re) : (u j 1).re < (u i 1).re := by
  have hne : j ≠ i := fun e => lt_irrefl _ (e ▸ hij)
  have hmem : (u i 1).re ∈ uIoo (u j 0).re (u j 1).re := by
    refine (hu.mem_uIoo_iff hne).1 ?_
    rw [uIoo_of_ge (by linarith [hc.left j, hc.right j])]
    exact ⟨by linarith [hc.left i, hc.right j], hij⟩
  rw [uIoo_of_ge (by linarith [hc.left j, hc.right j])] at hmem
  exact hmem.1

end IsCrossing

/-- Places and heights of nested semicircles in positive order. -/
structure IsNestedData (a b : Fin m → ℝ) (h : Fin m → ℝ → ℝ) : Prop where
  left : ∀ i, 0 < a i
  right : ∀ i, b i < -1
  mono : StrictMono a
  anti : StrictAnti b
  smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc 0 1)
  mem : ∀ i, MapsTo (h i) (Icc 0 1) (Ioo 0 1)
  left_falls : ∀ i j, i < j → h j 0 < h i 0
  right_rises : ∀ i j, i < j → h i 1 < h j 1

namespace IsNestedData

variable {a b a' b' : Fin m → ℝ} {h h' : Fin m → ℝ → ℝ}

lemma isArcSystem (hn : IsNestedData a b h) :
    IsArcSystem fun i => semicircleArc (a i) (b i) := by
  have hab : ∀ i j, b j < a i := fun i j => by linarith [hn.left i, hn.right j]
  refine ⟨fun i => isHalfPlaneArc_semicircleArc (hab i i).ne', fun i j hij => disjoint_left.2 ?_⟩
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
  refine semicircleArc_ne (hn.mono.injective.ne hij).symm (hab j i).ne' (hab i j).ne
    (hn.anti.injective.ne hij).symm ?_ hs ht e.symm
  rw [uIoo_of_ge (hab i i).le]
  rcases lt_or_gt_of_ne hij with l | l
  · exact iff_of_false (fun e => lt_asymm e.2 (hn.mono l)) fun e => lt_asymm e.1 (hn.anti l)
  · exact iff_of_true ⟨hab j i, hn.mono l⟩ ⟨hn.anti l, hab i j⟩

lemma isHalfPlaneData (hn : IsNestedData a b h) :
    IsHalfPlaneData (fun i => semicircleArc (a i) (b i)) h where
  system := hn.isArcSystem
  end_ne i e := by
    have := hn.left i
    have := hn.right i
    cases e <;> simp [endTime] <;> constructor <;> linarith
  smooth := hn.smooth
  mem := hn.mem
  height_ne := by
    rintro ⟨i, e⟩ ⟨j, e'⟩ hne hs
    have hl := hn.left i
    have hr := hn.right i
    have hl' := hn.left j
    have hr' := hn.right j
    have h0 : ∀ x : ℝ, 0 < x → halfPlaneSide x = 2 := fun x hx => by
      rw [halfPlaneSide, if_neg (by linarith), if_neg hx.le.not_gt]
    have h1 : ∀ x : ℝ, x < -1 → halfPlaneSide x = 0 := fun x hx => if_pos hx
    cases e <;> cases e' <;> simp [endTime, h0 _ hl, h0 _ hl', h1 _ hr, h1 _ hr'] at hs hne ⊢
    · rcases lt_or_gt_of_ne hne with l | l
      exacts [(hn.left_falls i j l).ne', (hn.left_falls j i l).ne]
    · rcases lt_or_gt_of_ne hne with l | l
      exacts [(hn.right_rises i j l).ne, (hn.right_rises j i l).ne']

lemma isOuter (hn : IsNestedData a b h) : IsOuter fun i => semicircleArc (a i) (b i) := by
  intro i e
  cases e
  · exact .inl (by simpa [endTime] using hn.left i)
  · exact .inr (by simpa [endTime] using hn.right i)

/-- Nested semicircles in positive order are isotopic when there are equally many. -/
theorem isIsotopic (hn : IsNestedData a b h) (hn' : IsNestedData a' b' h') (ε : ℤˣ) :
    (hn.isHalfPlaneData.bigonTangle hn.isOuter ε).IsIsotopic
      (hn'.isHalfPlaneData.bigonTangle hn'.isOuter ε) := by
  let β := Real.smoothTransition
  set mix : ℝ → ℝ → ℝ → ℝ := fun s x y => (1 - β s) * x + β s * y with hmix
  have hlt : ∀ s {x y x' y' : ℝ}, x < y → x' < y' → mix s x x' < mix s y y' := by
    intro s x y x' y' h₁ h₂
    simp only [hmix]
    rcases (Real.smoothTransition.nonneg s).eq_or_lt with e | e
    · simp only [β, ← e]; linarith
    · nlinarith [mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.2 (Real.smoothTransition.le_one s)),
        mul_lt_mul_of_pos_left h₂ e]
  have hconst : ∀ s c, mix s c c = c := fun s c => by simp only [hmix]; ring
  have hfam : ∀ s, IsNestedData (fun i => mix s (a i) (a' i)) (fun i => mix s (b i) (b' i))
      fun i t => mix s (h i t) (h' i t) := fun s =>
    { left := fun i => (hconst s 0).symm.trans_lt (hlt s (hn.left i) (hn'.left i))
      right := fun i => (hlt s (hn.right i) (hn'.right i)).trans_eq (hconst s _)
      mono := fun i j l => hlt s (hn.mono l) (hn'.mono l)
      anti := fun i j l => hlt s (hn.anti l) (hn'.anti l)
      smooth := fun i => (contDiffOn_const.mul (hn.smooth i)).add
        (contDiffOn_const.mul (hn'.smooth i))
      mem := fun i t ht => ⟨(hconst s 0).symm.trans_lt (hlt s (hn.mem i ht).1 (hn'.mem i ht).1),
        (hlt s (hn.mem i ht).2 (hn'.mem i ht).2).trans_eq (hconst s _)⟩
      left_falls := fun i j l => hlt s (hn.left_falls i j l) (hn'.left_falls i j l)
      right_rises := fun i j l => hlt s (hn.right_rises i j l) (hn'.right_rises i j l) }
  have hβ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (β q.1 : ℝ) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hm : ∀ x y : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => mix q.1 x y := fun x y =>
    ((contDiff_const.sub hβ).mul contDiff_const).add (hβ.mul contDiff_const)
  refine IsHalfPlaneData.isIsotopic_bigonTangle _ _ _ _
    (fun s i => semicircleArc (mix s (a i) (a' i)) (mix s (b i) (b' i)))
    (fun s i t => mix s (h i t) (h' i t)) (fun i => ?_) (fun i => ?_)
    (fun s => (hfam s).isHalfPlaneData) (fun s => (hfam s).isOuter) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (fun i => ?_) ε
  · set A := fun q : ℝ × ℝ => mix q.1 (a i) (a' i)
    set B := fun q : ℝ × ℝ => mix q.1 (b i) (b' i)
    have e : (fun q : ℝ × ℝ => semicircleArc (A q) (B q) q.2) = fun q =>
        (((A q + B q) / 2 + (A q - B q) / 2 * Real.cos (Real.pi * q.2) : ℝ) : ℂ) +
          (((A q - B q) / 2 * Real.sin (Real.pi * q.2) : ℝ) : ℂ) * Complex.I := funext fun q => by
      have hpos : 0 < A q - B q := by
        have := (hfam q.1).left i
        have := (hfam q.1).right i
        linarith
      rw [semicircleArc, abs_of_pos hpos]
      exact Complex.mk_eq_add_mul_I _ _
    rw [e]
    have hA : ContDiff ℝ ∞ A := hm _ _
    have hB : ContDiff ℝ ∞ B := hm _ _
    have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.pi * q.2 := contDiff_const.mul contDiff_snd
    exact ((Complex.ofRealCLM.contDiff.comp (((hA.add hB).div_const 2).add
      (((hA.sub hB).div_const 2).mul (Real.contDiff_cos.comp ht)))).add
        ((Complex.ofRealCLM.contDiff.comp (((hA.sub hB).div_const 2).mul
          (Real.contDiff_sin.comp ht))).mul contDiff_const)).contDiffOn
  · exact ((contDiff_const.sub hβ).contDiffOn.mul
      ((hn.smooth i).comp contDiff_snd.contDiffOn fun q hq => hq.2)).add
      (hβ.contDiffOn.mul ((hn'.smooth i).comp contDiff_snd.contDiffOn fun q hq => hq.2))
  all_goals intro t _; simp [hmix, β]

end IsNestedData

namespace IsHalfPlaneData

variable {u u' : Fin m → ℝ → ℂ} {h h' : Fin m → ℝ → ℝ}

/-- A crossing system is isotopic to nested semicircles in positive order. -/
theorem exists_nestedData (hd : IsHalfPlaneData u h) (hc : IsCrossing u h) (ε : ℤˣ) :
    ∃ (a b : Fin m → ℝ) (h₁ : Fin m → ℝ → ℝ) (hn : IsNestedData a b h₁),
      (hd.bigonTangle hc.isOuter ε).IsIsotopic
        (hn.isHalfPlaneData.bigonTangle hn.isOuter ε) := by
  obtain ⟨hv, ho, hiso⟩ :=
    hd.isIsotopic_of_reflTransGen_bigon hc.isOuter hd.system.reflTransGen_semicircleArc ε
  set a₀ := fun i => (u i 0).re
  set σ := Tuple.sort a₀
  have ha : Function.Injective a₀ := fun i j e =>
    congrArg Prod.fst (hd.system.re_end_injective (a₁ := (i, false)) (a₂ := (j, false)) e)
  have hσ : StrictMono (a₀ ∘ σ) :=
    (Tuple.monotone_sort a₀).strictMono_of_injective (ha.comp σ.injective)
  have hn : IsNestedData (a₀ ∘ σ) (fun i => (u (σ i) 1).re) fun i => h (σ i) :=
    { left := fun i => hc.left _
      right := fun i => hc.right _
      mono := hσ
      anti := fun i j l => hc.nested hd.system (hσ l)
      smooth := fun i => hd.smooth _
      mem := fun i => hd.mem _
      left_falls := fun i j l => hc.falls (σ i) (σ j) false (hσ l)
      right_rises := fun i j l => hc.falls (σ j) (σ i) true (hc.nested hd.system (hσ l)) }
  refine ⟨_, _, _, hn, hiso.trans _ _ _
    (Bigon.IsCoordBand.isIsotopic_of_image_eq _ _ ε ?_)⟩
  simp only [iUnion_sum, iUnion_of_empty, empty_union]
  exact (σ.surjective.iUnion_comp fun i =>
    halfPlaneBand (fun i => semicircleArc (u i 0).re (u i 1).re) h (fun _ _ => 1) (.inr i) ''
      Bigon.dom (n := 0) (.inr i)).symm

end IsHalfPlaneData

/-- Crossing systems with equally many arcs in positive order are isotopic in the bigon. -/
theorem IsCrossing.isIsotopic {u u' : Fin m → ℝ → ℂ} {h h' : Fin m → ℝ → ℝ}
    (hc : IsCrossing u h) (hd : IsHalfPlaneData u h) (hc' : IsCrossing u' h')
    (hd' : IsHalfPlaneData u' h') (ε : ℤˣ) :
    (hd.bigonTangle hc.isOuter ε).IsIsotopic (hd'.bigonTangle hc'.isOuter ε) := by
  obtain ⟨a, b, g, hn, hi⟩ := hd.exists_nestedData hc ε
  obtain ⟨a', b', g', hn', hi'⟩ := hd'.exists_nestedData hc' ε
  exact (hi.trans _ _ _ (hn.isIsotopic hn' ε)).trans _ _ _ hi'.symm

end Canon.Skein.StripModel

end
