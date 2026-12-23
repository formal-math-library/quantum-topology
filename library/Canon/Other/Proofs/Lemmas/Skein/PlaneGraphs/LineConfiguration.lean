import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.PositiveMap
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Arrangement

/-!
# Summands of the plane placed along the first coordinate

A configuration of `n` summands places each of them by an increasing smooth map of the first
coordinate, the ranges in the order of the numbers. Such configurations are kept by convex
combinations, so a smooth family of them is an arrangement of the plane.

## Main definitions

* `Canon.Skein.PlaneGraphs.LineConfiguration`: the configurations.
* `Canon.Skein.PlaneGraphs.LineConfiguration.appendRight`,
  `Canon.Skein.PlaneGraphs.LineConfiguration.prependLeft`: one more summand on the other half.
* `Canon.Skein.PlaneGraphs.LineConfiguration.mix`: convex combinations.
* `Canon.Skein.PlaneGraphs.LineConfiguration.arrangement`: the arrangement of a family.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.PlaneGraphs

/-- A smooth map of the first coordinate, on the plane times the heights, is differentiable. -/
lemma mdifferentiable_prodMap_productMap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map (productMap f id) (id : ℝ → ℝ)) := by
  refine MDifferentiable.prodMap ?_ mdifferentiable_id
  refine Differentiable.mdifferentiable (differentiable_euclidean.2 fun l => ?_)
  have h : ∀ l : Fin 2, Differentiable ℝ fun z : EuclideanSpace ℝ (Fin 2) => z l :=
    fun l => (EuclideanSpace.proj (𝕜 := ℝ) l).differentiable
  fin_cases l
  exacts [(hf.differentiable (by simp)).comp (h 0), h 1]

/-- Maps of the first coordinate applied one after the other to a picture. -/
lemma map_map_productMap {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (P : RibbonPicture κ Coupon ((𝓡 2).prod 𝓘(ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ((P.map (Prod.map (productMap g id) id) :
        RibbonPicture κ Coupon ((𝓡 2).prod 𝓘(ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)).map
      (Prod.map (productMap f id) id) :
        RibbonPicture κ Coupon ((𝓡 2).prod 𝓘(ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      P.map (Prod.map (productMap (f ∘ g) id) id) :=
  RibbonPicture.map_map P (mdifferentiable_prodMap_productMap hg)
    (mdifferentiable_prodMap_productMap hf)

/-- Increasing smooth maps of the line, one for each of `n` summands, with ranges in their
order. -/
@[ext]
structure LineConfiguration (n : ℕ) where
  /-- The map of each summand. -/
  line : Fin n → ℝ → ℝ
  contDiff_line : ∀ j, ContDiff ℝ ∞ (line j)
  deriv_pos : ∀ j x, 0 < deriv (line j) x
  lt : ∀ j k, j < k → ∀ x y, line j x < line k y

namespace LineConfiguration

variable {n : ℕ}

/-- The map of the plane of a summand: its line map on the first coordinate. -/
abbrev map (c : LineConfiguration n) (j : Fin n) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  productMap (c.line j) id

/-- One summand on all of the line. -/
def whole : LineConfiguration 1 where
  line _ := id
  contDiff_line _ := contDiff_id
  deriv_pos _ x := by simp
  lt j k h := absurd h (by omega)

/-- One summand squeezed onto one half of the line. -/
def half (right : Bool) : LineConfiguration 1 where
  line _ := halfLine right
  contDiff_line _ := contDiff_halfLine right
  deriv_pos _ x := deriv_halfLine_pos right x
  lt j k h := absurd h (by omega)

/-- The differential of an increasing map after a squeeze is positive. -/
lemma deriv_halfLine_comp_pos (b : Bool) (c : LineConfiguration n) (j : Fin n) (x : ℝ) :
    0 < deriv (halfLine b ∘ c.line j) x := by
  rw [deriv_comp x ((contDiff_halfLine b (n := 1)).differentiable (by simp) _)
    ((c.contDiff_line j).differentiable (by simp) x)]
  exact mul_pos (deriv_halfLine_pos b _) (c.deriv_pos j x)

/-- The summands squeezed onto the left half, and one more on the right half. -/
def appendRight (c : LineConfiguration n) : LineConfiguration (n + 1) where
  line := Fin.snoc (fun j => halfLine false ∘ c.line j) (halfLine true)
  contDiff_line := Fin.lastCases (by simpa using contDiff_halfLine true)
    fun j => by simpa using (contDiff_halfLine false).comp (c.contDiff_line j)
  deriv_pos := Fin.lastCases (by simpa using deriv_halfLine_pos true)
    fun j => by simpa using deriv_halfLine_comp_pos false c j
  lt j k h x y := by
    induction k using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd h (lt_irrefl _)
      | cast j =>
        simpa using lt_trans (halfLine_lt_zero_lt (c.line j x) y).1
          (halfLine_lt_zero_lt (c.line j x) y).2
    | cast k =>
      induction j using Fin.lastCases with
      | last => exact absurd h (not_lt.2 (Fin.le_last _))
      | cast j => simpa using strictMono_halfLine false (c.lt j k (by simpa using h) x y)

/-- One more summand on the left half, and the summands squeezed onto the right half. -/
def prependLeft (c : LineConfiguration n) : LineConfiguration (n + 1) where
  line := Fin.cons (halfLine false) fun j => halfLine true ∘ c.line j
  contDiff_line := Fin.cases (by simpa using contDiff_halfLine false)
    fun j => by simpa using (contDiff_halfLine true).comp (c.contDiff_line j)
  deriv_pos := Fin.cases (by simpa using deriv_halfLine_pos false)
    fun j => by simpa using deriv_halfLine_comp_pos true c j
  lt j k h x y := by
    induction j using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => exact absurd h (lt_irrefl _)
      | succ k =>
        simpa using lt_trans (halfLine_lt_zero_lt x (c.line k y)).1
          (halfLine_lt_zero_lt x (c.line k y)).2
    | succ j =>
      induction k using Fin.cases with
      | zero => exact absurd h (Fin.not_lt_zero _)
      | succ k => simpa using strictMono_halfLine true (c.lt j k (by simpa using h) x y)

/-- Two summands on the two halves. -/
def halves : LineConfiguration 2 where
  line := ![halfLine false, halfLine true]
  contDiff_line := Fin.forall_fin_two.2 ⟨contDiff_halfLine false, contDiff_halfLine true⟩
  deriv_pos := Fin.forall_fin_two.2 ⟨deriv_halfLine_pos false, deriv_halfLine_pos true⟩
  lt := Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd h (lt_irrefl _),
    fun _ x y => lt_trans (halfLine_lt_zero_lt x y).1 (halfLine_lt_zero_lt x y).2⟩,
    Fin.forall_fin_two.2 ⟨fun h => absurd h (by decide), fun h => absurd h (lt_irrefl _)⟩⟩

/-- The convex combination with the weight `smoothTransition s` of the second configuration. -/
def mix (c d : LineConfiguration n) (s : ℝ) : LineConfiguration n where
  line j x := (1 - Real.smoothTransition s) * c.line j x + Real.smoothTransition s * d.line j x
  contDiff_line j := (contDiff_const.mul (c.contDiff_line j)).add
    (contDiff_const.mul (d.contDiff_line j))
  deriv_pos j x := by
    have hc := (c.contDiff_line j).differentiable (by simp) x
    have hd := (d.contDiff_line j).differentiable (by simp) x
    rw [((hc.hasDerivAt.const_mul _).fun_add (hd.hasDerivAt.const_mul _)).deriv]
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    rcases h1.eq_or_lt with h | h
    · rw [h]; simpa using d.deriv_pos j x
    · nlinarith [c.deriv_pos j x, d.deriv_pos j x]
  lt j k h x y := by
    have h0 := Real.smoothTransition.nonneg s
    rcases (Real.smoothTransition.le_one s).eq_or_lt with e | e
    · simp [e, d.lt j k h x y]
    · nlinarith [c.lt j k h x y, d.lt j k h x y]

/-- Below weight zero the combination is the first configuration. -/
@[simp]
lemma mix_zero (c d : LineConfiguration n) : c.mix d 0 = c := by
  ext j x; simp [mix]

/-- At full weight the combination is the second configuration. -/
@[simp]
lemma mix_one (c d : LineConfiguration n) : c.mix d 1 = d := by
  ext j x; simp [mix]

/-- A configuration combined with itself. -/
@[simp]
lemma mix_self (c : LineConfiguration n) (s : ℝ) : c.mix c s = c := by
  ext j x; simp [mix]; ring

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The line maps depend smoothly on the parameter and the point. -/
def IsSmoothFamily (u : Q → LineConfiguration n) : Prop :=
  ∀ j, ContDiff ℝ ∞ fun p : Q × ℝ => (u p.1).line j p.2

/-- A constant family is smooth. -/
lemma isSmoothFamily_const (c : LineConfiguration n) : IsSmoothFamily fun _ : Q => c :=
  fun j => (c.contDiff_line j).comp contDiff_snd

/-- The combinations of two smooth families with a smooth weight form a smooth family. -/
lemma IsSmoothFamily.mix {u v : Q → LineConfiguration n} (hu : IsSmoothFamily u)
    (hv : IsSmoothFamily v) {w : Q → ℝ} (hw : ContDiff ℝ ∞ w) :
    IsSmoothFamily fun q => (u q).mix (v q) (w q) := fun j => by
  have h : ContDiff ℝ ∞ fun p : Q × ℝ => Real.smoothTransition (w p.1) :=
    Real.smoothTransition.contDiff.comp (hw.comp contDiff_fst)
  exact ((contDiff_const.sub h).mul (hu j)).add (h.mul (hv j))

/-- A smooth family after a smooth map of parameters. -/
lemma IsSmoothFamily.comp {u : Q → LineConfiguration n} (hu : IsSmoothFamily u) {Q' : Type*}
    [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {f : Q' → Q} (hf : ContDiff ℝ ∞ f) :
    IsSmoothFamily (u ∘ f) := fun j =>
  (hu j).comp ((hf.comp contDiff_fst).prodMk contDiff_snd)

/-- A smooth family squeezed onto the left half next to a fixed summand. -/
lemma IsSmoothFamily.appendRight {u : Q → LineConfiguration n} (hu : IsSmoothFamily u) :
    IsSmoothFamily fun q => (u q).appendRight :=
  Fin.lastCases (by simpa [LineConfiguration.appendRight, Function.comp_def] using
      (contDiff_halfLine true).comp (contDiff_snd (E := Q)))
    fun j => by
      simpa [LineConfiguration.appendRight, Function.comp_def] using (contDiff_halfLine false).comp
          (hu j)

/-- A smooth family squeezed onto the right half next to a fixed summand. -/
lemma IsSmoothFamily.prependLeft {u : Q → LineConfiguration n} (hu : IsSmoothFamily u) :
    IsSmoothFamily fun q => (u q).prependLeft :=
  Fin.cases (by simpa [LineConfiguration.prependLeft, Function.comp_def] using
      (contDiff_halfLine false).comp (contDiff_snd (E := Q)))
    fun j => by
      simpa [LineConfiguration.prependLeft, Function.comp_def] using (contDiff_halfLine true).comp
          (hu j)

/-- The plane map of a configuration has positive differential. -/
lemma isPositiveMap_map (c : LineConfiguration n) (j : Fin n) : IsPositiveMap (c.map j) :=
  isPositiveMap_productMap ((c.contDiff_line j).differentiable (by simp)) differentiable_id
    (c.deriv_pos j) (by simp)

/-- The plane maps of a smooth family, as an arrangement with all parameters allowed. -/
def arrangement (u : Q → LineConfiguration n) (hu : IsSmoothFamily u) :
    Arrangement (𝓡 2) (EuclideanSpace ℝ (Fin 2)) n Q where
  motion j q := (u q).map j
  isImmersionFamily j :=
    { smooth := by
        have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun p : Q × EuclideanSpace ℝ (Fin 2) => (p.1, p.2 i) :=
          fun i => contDiff_fst.prodMk
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd)
        have h : ContDiff ℝ ∞ fun p : Q × EuclideanSpace ℝ (Fin 2) => (u p.1).map j p.2 := by
          refine contDiff_euclidean.2 fun i => ?_
          fin_cases i
          exacts [(hu j).comp (hc 0), contDiff_snd.comp (hc 1)]
        exact h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
      injective := fun q => ((u q).isPositiveMap_map j).injective
      immersion := fun q x => by
        rw [mfderiv_eq_fderiv]
        exact ((u q).isPositiveMap_map j).injective_fderiv x }
  domain := univ
  disjoint q _ j k hjk x y h := by
    have h0 : (u q).line j (x 0) = (u q).line k (y 0) :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    rcases hjk.lt_or_gt with hlt | hlt
    · exact ((u q).lt j k hlt _ _).ne h0
    · exact ((u q).lt k j hlt _ _).ne h0.symm

/-- Every height path is a path of the arrangement. -/
lemma isPath_arrangement {u : Q → LineConfiguration n} {hu : IsSmoothFamily u} {a : ℝ → Q}
    {q₀ q₁ : Q} (ha : IsHeightPath a q₀ q₁) : (arrangement u hu).IsPath a q₀ q₁ :=
  ⟨ha, fun _ => mem_univ _⟩

end LineConfiguration

end Canon.Skein.PlaneGraphs

end
