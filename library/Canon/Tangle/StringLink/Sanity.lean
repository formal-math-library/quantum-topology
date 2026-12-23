/-
Tests of `TangleB.IsStringLink`: the trivial string link, a full twist, a long knot, a long knot
with a knotted string; tangles that are not string links; the points under a string link; its words of signs; invariance under
isotopy with fixed ends; the product of string links, which is again a string link, is defined
on classes up to isotopy with fixed ends, is associative there, and has the trivial string link
as a two-sided unit up to isotopy; the product of two full twists.
-/
import Canon.Tangle.StringLink
import Canon.Tangle.EndWord
import Canon.Tangle.Isotopy
import Canon.Tangle.Product
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Lemmas.Tangle.ReverseArcs
import Canon.Lemmas.Tangle.StringProduct
import Canon.Lemmas.Tangle.TrefoilStrand

namespace TangleB

open Set

/-! ### Examples -/

/-- The trivial string link: `n` vertical strands over distinct points of the open unit
interval, each descending at constant speed. -/
theorem exists_isStringLink_vertical {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    ∃ T : TangleB n 0, T.height = h ∧ (∀ i t, T.arc i t = (p i, 0, h * (1 - t))) ∧
      T.IsStringLink p := by
  refine ⟨verticalStrands 1 h one_pos hh p hp hpw, rfl, verticalStrands_arc 1 h one_pos hh p hp hpw,
    rfl, fun i => ⟨?_, ?_⟩⟩
  · simp [verticalStrands_arc]
  · simp [verticalStrands_arc]

/-- The full twist of two strands, which wind once around the axis `x = 1/2`, `y = 0` at
distance `1/4` while they descend, is a string link on two strings over the points `1/4` and
`3/4` whose tangent vector is never horizontal: a pure braid on two strands. -/
theorem exists_isStringLink_fullTwist (h : ℝ) (hh : 0 < h) :
    ∃ T : TangleB 2 0, T.height = h ∧
      (∀ t, T.arc 0 t = (1 / 2 + -(1 / 4) * Real.cos (2 * Real.pi * t),
        -(1 / 4) * Real.sin (2 * Real.pi * t), h * (1 - t))) ∧
      (∀ t, T.arc 1 t = (1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * t),
        1 / 4 * Real.sin (2 * Real.pi * t), h * (1 - t))) ∧
      T.IsStringLink ![1 / 4, 3 / 4] ∧ ∀ i t, (deriv (T.arc i) t).2.2 ≠ 0 := by
  refine ⟨twoHelix h hh (2 * Real.pi) Real.sin_two_pi, rfl, fun t => ?_, fun t => ?_,
    ⟨rfl, fun i => ⟨?_, ?_⟩⟩, fun i t => ?_⟩
  · simp [twoHelix_arc, twoHelixRadius]
  · simp [twoHelix_arc, twoHelixRadius]
  · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius] <;> norm_num
  · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius] <;> norm_num
  · have harc : (twoHelix h hh (2 * Real.pi) Real.sin_two_pi).arc i =
        helixStrand (1 / 2) (twoHelixRadius i) h (2 * Real.pi) := rfl
    rw [harc, deriv_helixStrand]
    simpa using hh.ne'

/-- A strand with a hump in the plane `y = 0` is a string link on one string over the point
`1/2`, that is, a long knot, although it is no braid: between the parameters `1/4` and `1/2` the
string runs upwards. -/
theorem exists_isStringLink_hump (h : ℝ) (hh : 0 < h) :
    ∃ T : TangleB 1 0, T.height = h ∧
      (∀ t, T.arc 0 t = (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * t), 0,
        h * (1 - t) - h / 2 * Real.sin (2 * Real.pi * t))) ∧
      T.IsStringLink ![1 / 2] ∧ (T.arc 0 (1 / 4)).2.2 < (T.arc 0 (1 / 2)).2.2 := by
  have hsin1 : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring]
    exact Real.sin_pi_div_two
  have hsin2 : Real.sin (2 * Real.pi * (1 / 2)) = 0 := by
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    exact Real.sin_pi
  refine ⟨humpKnot h hh, rfl, fun t => rfl, ⟨rfl, fun i => ⟨?_, ?_⟩⟩, ?_⟩
  · fin_cases i
    simp [humpKnot_arc, humpStrand_zero]
  · fin_cases i
    simp [humpKnot_arc, humpStrand_one]
  · rw [humpKnot_arc]
    simp only [humpStrand, hsin1, hsin2]
    linarith

/-- A string link with a knotted string: the long knot over the point `1/2` whose string is the
image of the arc `-3 ≤ u ≤ 3` of the polynomial trefoil
`u ↦ (X, Y, Z) = (u ^ 3 - 3 u, u ^ 4 - 4 u ^ 2, u ^ 5 - 10 u)`, with `u = 6 t - 3`, under an
invertible affine map. It is no braid as it stands: from the parameter `1/3` to the parameter `2/3`
the string has gained height. (The test shows that this curve is a string link; it does not
prove that the curve is knotted.) -/
theorem exists_isStringLink_trefoil (h : ℝ) (hh : 0 < h) :
    ∃ T : TangleB 1 0, T.height = h ∧
      (∀ t, T.arc 0 t = (fun X Y Z : ℝ =>
          ((1 / 2 + (213 * X - 18 * Z) / 24000, (Y - 45) / 50,
            h * (1 - (18 * (X + 18) + 213 * (Z + 213)) / 91386)) : ℝ × ℝ × ℝ))
        ((6 * t - 3) ^ 3 - 3 * (6 * t - 3)) ((6 * t - 3) ^ 4 - 4 * (6 * t - 3) ^ 2)
        ((6 * t - 3) ^ 5 - 10 * (6 * t - 3))) ∧
      T.IsStringLink ![1 / 2] ∧ (T.arc 0 (1 / 3)).2.2 < (T.arc 0 (2 / 3)).2.2 := by
  refine ⟨longTrefoil h hh, rfl, fun t => rfl, ⟨rfl, fun i => ⟨?_, ?_⟩⟩, ?_⟩
  · fin_cases i
    simp [longTrefoil_arc, trefoilStrand_zero]
  · fin_cases i
    simp [longTrefoil_arc, trefoilStrand_one]
  · rw [longTrefoil_arc]
    simp only [trefoilStrand]
    norm_num
    nlinarith

/-! ### Tangles that are not string links -/

/-- The half twist of two strands, in the box of unit width, exchanges the two end points, so
it is not a string link, whatever the points. -/
theorem exists_not_isStringLink_halfTwist (h : ℝ) (hh : 0 < h) :
    ∃ T : TangleB 2 0, T.width = 1 ∧ T.height = h ∧
      (∀ t, T.arc 0 t = (1 / 2 + -(1 / 4) * Real.cos (Real.pi * t),
        -(1 / 4) * Real.sin (Real.pi * t), h * (1 - t))) ∧
      (∀ t, T.arc 1 t = (1 / 2 + 1 / 4 * Real.cos (Real.pi * t),
        1 / 4 * Real.sin (Real.pi * t), h * (1 - t))) ∧
      ∀ p : Fin 2 → ℝ, ¬ T.IsStringLink p := by
  refine ⟨twoHelix h hh Real.pi Real.sin_pi, rfl, rfl, fun t => ?_, fun t => ?_, ?_⟩
  · simp [twoHelix_arc, twoHelixRadius]
  · simp [twoHelix_arc, twoHelixRadius]
  rintro p ⟨-, hends⟩
  obtain ⟨h0, h1⟩ := hends 0
  rw [twoHelix_arc] at h0 h1
  have e0 := congrArg Prod.fst h0
  have e1 := congrArg Prod.fst h1
  simp [twoHelixRadius] at e0 e1
  rw [← e0] at e1
  norm_num at e1

/-- A vertical strand, in the box of unit width, that runs from the bottom to the top is not a
string link: the strings are oriented downwards. -/
theorem exists_not_isStringLink_rising (h : ℝ) (hh : 0 < h) :
    ∃ T : TangleB 1 0, T.width = 1 ∧ T.height = h ∧ (∀ t, T.arc 0 t = (1 / 2, 0, h * t)) ∧
      ∀ p : Fin 1 → ℝ, ¬ T.IsStringLink p := by
  refine ⟨risingStrand h hh, rfl, rfl, fun t => rfl, ?_⟩
  rintro p ⟨-, hends⟩
  obtain ⟨h0, -⟩ := hends 0
  rw [risingStrand_arc] at h0
  have e := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h0
  simp at e
  exact hh.ne' e.symm

/-- Vertical strands in a box of width two are not a string link: the box of a string link has
unit width. -/
theorem exists_not_isStringLink_width_two {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 2) :
    ∃ T : TangleB n 0, T.width = 2 ∧ T.height = h ∧ (∀ i t, T.arc i t = (p i, 0, h * (1 - t))) ∧
      ∀ q : Fin n → ℝ, ¬ T.IsStringLink q := by
  refine ⟨verticalStrands 2 h two_pos hh p hp hpw, rfl, rfl,
    verticalStrands_arc 2 h two_pos hh p hp hpw, ?_⟩
  rintro q ⟨hw, -⟩
  norm_num at hw

/-- Vertical strands in a box of any width other than one are not a string link, also in a box
that is narrower than the unit box: the strands of a string link run in the box of width one. -/
theorem exists_not_isStringLink_width_ne_one {n : ℕ} (w h : ℝ) (hw : 0 < w) (hw1 : w ≠ 1)
    (hh : 0 < h) (p : Fin n → ℝ) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) :
    ∃ T : TangleB n 0, T.width = w ∧ T.height = h ∧ (∀ i t, T.arc i t = (p i, 0, h * (1 - t))) ∧
      ∀ q : Fin n → ℝ, ¬ T.IsStringLink q := by
  refine ⟨verticalStrands w h hw hh p hp hpw, rfl, rfl,
    verticalStrands_arc w h hw hh p hp hpw, ?_⟩
  rintro q ⟨hw', -⟩
  exact hw1 hw'

/-! ### The points under a string link -/

/-- The points under a string link lie strictly between `0` and `1`. -/
theorem IsStringLink.mem_Ioo {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0} (hT : T.IsStringLink p)
    (i : Fin n) : p i ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hw, hends⟩ := hT
  have hmem := T.arc_zero_mem i
  rw [(hends i).1, hw] at hmem
  exact ⟨hmem.1, hmem.2.1⟩

/-- The points under a string link are distinct. -/
theorem IsStringLink.injective {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) : Function.Injective p := by
  obtain ⟨-, hends⟩ := hT
  intro i j hij
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact (T.arc_injective i j 0 h0 0 h0 (by rw [(hends i).1, (hends j).1, hij])).1

/-- A tangle is a string link over at most one family of points. -/
theorem IsStringLink.points_unique {n : ℕ} {p q : Fin n → ℝ} {T : TangleB n 0}
    (hp : T.IsStringLink p) (hq : T.IsStringLink q) : p = q := by
  funext i
  exact congrArg Prod.fst (((hp.2 i).1).symm.trans (hq.2 i).1)

/-- Vertical strands over the points `q`, in the box of unit width, are a string link over the
points `p` exactly when `p = q`. -/
theorem isStringLink_vertical_iff {n : ℕ} (p q : Fin n → ℝ) (T : TangleB n 0) (hw : T.width = 1)
    (hT : ∀ i t, T.arc i t = (q i, 0, T.height * (1 - t))) : T.IsStringLink p ↔ p = q := by
  have hq : T.IsStringLink q := by
    refine ⟨hw, fun i => ⟨?_, ?_⟩⟩
    · simp [hT]
    · simp [hT]
  constructor
  · intro hp
    exact hp.points_unique hq
  · rintro rfl
    exact hq

/-! ### Orientation: the words of signs -/

/-- In a string link an end point lies on the top face exactly when it is the initial point of
its string. -/
theorem IsStringLink.isTopEnd_iff {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) (e : Fin n × Bool) : T.IsTopEnd e ↔ e.2 = false := by
  obtain ⟨-, hends⟩ := hT
  obtain ⟨i, b⟩ := e
  cases b
  · simp [IsTopEnd, endPoint, (hends i).1]
  · simp [IsTopEnd, endPoint, (hends i).2, T.height_pos.ne]

/-- Every end point of a string link has the sign `+`: the strings point downwards at both
ends. -/
theorem IsStringLink.endSign_eq_true {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) (e : Fin n × Bool) : T.endSign e = true := by
  have h := hT.isTopEnd_iff e
  obtain ⟨i, b⟩ := e
  cases b <;> simp_all [endSign]

/-- The first coordinate of an end point of a string link is the point under its string. -/
theorem IsStringLink.endPoint_fst {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) (e : Fin n × Bool) : (T.endPoint e).1 = p e.1 := by
  obtain ⟨-, hends⟩ := hT
  obtain ⟨i, b⟩ := e
  cases b
  · simp [endPoint, (hends i).1]
  · simp [endPoint, (hends i).2]

/-- The word of signs on either face of a string link on `n` strings is `+ ⋯ +`, with `n`
letters. -/
theorem IsStringLink.faceWord_eq {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) (top : Bool) : T.faceWord top = List.replicate n true := by
  classical
  rw [List.eq_replicate_iff]
  constructor
  · have hfilter : (Finset.univ.filter fun e : Fin n × Bool => T.IsTopEnd e ↔ top = true) =
        Finset.univ ×ˢ {!top} := by
      ext e
      have := hT.isTopEnd_iff e
      obtain ⟨i, b⟩ := e
      cases top <;> cases b <;> simp_all
    unfold faceWord
    rw [List.length_map, Finset.length_sort, hfilter, Finset.card_image_of_injOn]
    · simp
    · intro e he e' he' hee'
      have h2 : e.2 = e'.2 := by
        simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_singleton, mem_prod, mem_univ,
          mem_singleton_iff, true_and] at he he'
        rw [he, he']
      have h1 : (T.endPoint e).1 = (T.endPoint e').1 := by
        have := congrArg (fun x => (ofLex x).1) hee'
        simpa using this
      rw [hT.endPoint_fst, hT.endPoint_fst] at h1
      exact Prod.ext (hT.injective h1) h2
  · intro b hb
    unfold faceWord at hb
    rw [List.mem_map] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    rw [Finset.mem_sort, Finset.mem_image] at hx
    obtain ⟨e, -, rfl⟩ := hx
    exact hT.endSign_eq_true e

/-- The word of signs on the top of a string link on `n` strings consists of `n` letters `+`. -/
theorem IsStringLink.topWord_eq {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) : T.topWord = List.replicate n true :=
  hT.faceWord_eq true

/-- The word of signs on the bottom of a string link on `n` strings consists of `n` letters
`+`. -/
theorem IsStringLink.botWord_eq {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) : T.botWord = List.replicate n true :=
  hT.faceWord_eq false

/-! ### Invariance -/

/-- A change of parametrisation turns a string link into a string link over the same points,
up to the numbering of the strings. -/
theorem IsStringLink.of_isReparam {n : ℕ} {p : Fin n → ℝ} {T T' : TangleB n 0}
    (hT : T.IsStringLink p) (h : T.IsReparam T') :
    ∃ σ : Equiv.Perm (Fin n), T'.IsStringLink (p ∘ σ) := by
  obtain ⟨hw, hends⟩ := hT
  obtain ⟨σ, τ, φ, ψ, hw', hh', harc, -⟩ := h
  refine ⟨σ.symm, hw' ▸ hw, fun j => ?_⟩
  obtain ⟨-, h0, h1, hφ⟩ := harc (σ.symm j)
  have e0 := hφ 0 ⟨le_rfl, zero_le_one⟩
  have e1 := hφ 1 ⟨zero_le_one, le_rfl⟩
  rw [Equiv.apply_symm_apply, h0] at e0
  rw [Equiv.apply_symm_apply, h1] at e1
  rw [e0, e1, ← hh']
  exact hends (σ.symm j)

/-- A string link stays a string link over the same points, up to the numbering of the strings,
under an isotopy that fixes the end points. -/
theorem IsStringLink.of_fixedEndIsotopic {n : ℕ} {p : Fin n → ℝ} {T T' : TangleB n 0}
    (hT : T.IsStringLink p) (h : T.FixedEndIsotopic T') :
    ∃ σ : Equiv.Perm (Fin n), T'.IsStringLink (p ∘ σ) := by
  obtain ⟨F, hF, hfix, h0, h1⟩ := h
  obtain ⟨σ₀, hσ₀⟩ := hT.of_isReparam h0
  have hF1 : (F 1).IsStringLink (p ∘ σ₀) := by
    obtain ⟨hw, hends⟩ := hσ₀
    obtain ⟨hFw, hFh, -, -⟩ := hF
    refine ⟨(hFw 1).trans hw, fun i => ?_⟩
    rw [(hfix 1 i).1, (hfix 1 i).2, hFh 1]
    exact hends i
  obtain ⟨σ₁, hσ₁⟩ := hF1.of_isReparam h1
  exact ⟨σ₁.trans σ₀, hσ₁⟩

/-! ### The product of string links -/

/-- A product of two string links on `n` strings over the same points has `n` arcs and no closed
component: stacking joins the strings in pairs and closes none of them up. -/
theorem IsStringLink.isProduct_components {n a c : ℕ} {p : Fin n → ℝ} {T₁ T₂ : TangleB n 0}
    {T : TangleB a c} (h₁ : T₁.IsStringLink p) (h₂ : T₂.IsStringLink p)
    (h : IsProduct T₁ T₂ T) : a = n ∧ c = 0 :=
  ⟨h.arcs_eq_of_descending h₁.2 h₂.2, h.circles_eq_zero_of_descending h₁.2 h₂.2⟩

/-- String links are closed under the product of tangles: a product of two string links over
the points `p`, the first on top of the second, is a string link over `p`, up to the numbering
of its strings. -/
theorem IsStringLink.isProduct {n : ℕ} {p : Fin n → ℝ} {T₁ T₂ T : TangleB n 0}
    (h₁ : T₁.IsStringLink p) (h₂ : T₂.IsStringLink p) (h : IsProduct T₁ T₂ T) :
    ∃ σ : Equiv.Perm (Fin n), T.IsStringLink (p ∘ σ) := by
  obtain ⟨σ, hσ⟩ := h.exists_perm_of_descending h₁.2 h₂.2
  exact ⟨σ, h.width_right.trans h₂.1, hσ⟩

/-- The product of two classes of string links is a class of string links.  For string links
`L₁` and `L₂` over the points `p` there is a string link `T` over `p`, of height the sum of their
heights, that is a product of two string links fixed-end isotopic to `L₁` and to `L₂`; and every
product of tangles fixed-end isotopic to `L₁` and to `L₂` is fixed-end isotopic to `T`. -/
theorem IsStringLink.exists_isProduct {n : ℕ} {p : Fin n → ℝ} {L₁ L₂ : TangleB n 0}
    (h₁ : L₁.IsStringLink p) (h₂ : L₂.IsStringLink p) :
    ∃ T : TangleB n 0, T.IsStringLink p ∧ T.height = L₁.height + L₂.height ∧
      (∃ S₁ S₂ : TangleB n 0, L₁.FixedEndIsotopic S₁ ∧ L₂.FixedEndIsotopic S₂ ∧
        S₁.IsStringLink p ∧ S₂.IsStringLink p ∧ IsProduct S₁ S₂ T) ∧
      ∀ S₁ S₂ T' : TangleB n 0, L₁.FixedEndIsotopic S₁ → L₂.FixedEndIsotopic S₂ →
        IsProduct S₁ S₂ T' → T'.FixedEndIsotopic T := by
  obtain ⟨S₁, S₂, S, i₁, i₂, hS, e₁, e₂, e⟩ :=
    exists_isProduct_of_descending (h₁.1.trans h₂.1.symm) h₁.2 h₂.2
  refine ⟨S, ⟨hS.width_right.trans (i₂.width_eq.symm.trans h₂.1), e⟩, ?_,
    ⟨S₁, S₂, i₁, i₂, ⟨i₁.width_eq.symm.trans h₁.1, e₁⟩, ⟨i₂.width_eq.symm.trans h₂.1, e₂⟩, hS⟩,
    fun S₁' S₂' T' j₁ j₂ hT' => hT'.fixedEndIsotopic_congr hS (j₁.symm.trans i₁) (j₂.symm.trans i₂)⟩
  rw [hS.height_eq, i₁.height_eq, i₂.height_eq]

/-- The product of classes of string links is associative.  Let `L₁`, `L₂`, `L₃` be string links
over the points `p`.  Let `A` be a product of tangles fixed-end isotopic to `L₁` and `L₂`, and `B`
a product of tangles fixed-end isotopic to `A` and `L₃`; let `C` be a product of tangles fixed-end
isotopic to `L₂` and `L₃`, and `D` a product of tangles fixed-end isotopic to `L₁` and `C`.  Then
`B` and `D` are fixed-end isotopic. -/
theorem IsStringLink.isProduct_assoc {n : ℕ} {p : Fin n → ℝ} {L₁ L₂ L₃ : TangleB n 0}
    (h₁ : L₁.IsStringLink p) (h₂ : L₂.IsStringLink p) (h₃ : L₃.IsStringLink p)
    {S₁ S₂ A A' S₃ B : TangleB n 0} (hS₁ : L₁.FixedEndIsotopic S₁) (hS₂ : L₂.FixedEndIsotopic S₂)
    (hA : IsProduct S₁ S₂ A) (hA' : A.FixedEndIsotopic A') (hS₃ : L₃.FixedEndIsotopic S₃)
    (hB : IsProduct A' S₃ B)
    {R₂ R₃ C C' R₁ D : TangleB n 0} (hR₂ : L₂.FixedEndIsotopic R₂) (hR₃ : L₃.FixedEndIsotopic R₃)
    (hC : IsProduct R₂ R₃ C) (hC' : C.FixedEndIsotopic C') (hR₁ : L₁.FixedEndIsotopic R₁)
    (hD : IsProduct R₁ C' D) : B.FixedEndIsotopic D :=
  fixedEndIsotopic_of_isProduct_assoc (h₁.1.trans h₂.1.symm) (h₂.1.trans h₃.1.symm) h₁.2 h₂.2
    h₃.2 hS₁ hS₂ hA hA' hS₃ hB hR₂ hR₃ hC hC' hR₁ hD

/-- The trivial string link is a two-sided unit for the product, up to isotopy.  Let `L` be a
string link over the points `p` and `U` the trivial string link over `p`, of any height, whose
strings descend vertically at constant speed.  Then `L` is fixed-end isotopic to a string link
`S` that has a product `T` with `U` below it and a product `T'` with `U` above it; both products
are string links over `p`, and both are isotopic to `L`, the box being rescaled in height. -/
theorem IsStringLink.exists_isProduct_trivial {n : ℕ} {p : Fin n → ℝ} {L U : TangleB n 0}
    (hL : L.IsStringLink p) (hw : U.width = 1)
    (hU : ∀ i t, U.arc i t = (p i, 0, U.height * (1 - t))) :
    ∃ S T T' : TangleB n 0, L.FixedEndIsotopic S ∧ S.IsStringLink p ∧ IsProduct S U T ∧
      IsProduct U S T' ∧ T.IsStringLink p ∧ T'.IsStringLink p ∧ T.IsotopicB L ∧
      T'.IsotopicB L := by
  obtain ⟨S, T, T', iS, eS, hT, hT', eT, eT', jT, jT'⟩ :=
    exists_isProduct_vertical_of_descending (hL.1.trans hw.symm) hL.2 hU
  exact ⟨S, T, T', iS, ⟨iS.width_eq.symm.trans hL.1, eS⟩, hT, hT',
    ⟨hT.width_right.trans hw, eT⟩, ⟨hT'.width_left.trans hw, eT'⟩, jT, jT'⟩

/-- The product of the full twist of two strands with itself is the double twist: the two
strands that wind twice around the axis `x = 1/2`, `y = 0` while they descend through the height
`2 h` are a product of two copies of the full twist of height `h`, and all three are string
links over the points `1/4` and `3/4`. -/
theorem exists_isProduct_fullTwist (h : ℝ) (hh : 0 < h) :
    ∃ T₁ T : TangleB 2 0, T₁.height = h ∧ T.height = 2 * h ∧
      (∀ i t, T₁.arc i t = (1 / 2 + (if i = 0 then -(1 / 4) else 1 / 4) * Real.cos (2 * Real.pi * t),
        (if i = 0 then -(1 / 4) else 1 / 4) * Real.sin (2 * Real.pi * t), h * (1 - t))) ∧
      (∀ i t, T.arc i t = (1 / 2 + (if i = 0 then -(1 / 4) else 1 / 4) * Real.cos (4 * Real.pi * t),
        (if i = 0 then -(1 / 4) else 1 / 4) * Real.sin (4 * Real.pi * t), 2 * h * (1 - t))) ∧
      T₁.IsStringLink ![1 / 4, 3 / 4] ∧ T.IsStringLink ![1 / 4, 3 / 4] ∧ IsProduct T₁ T₁ T := by
  have h4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_two_pi]
  have c4 : Real.cos (2 * (2 * Real.pi)) = 1 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_two_pi]
  have hh2 : 0 < 2 * h := by linarith
  refine ⟨twoHelix h hh (2 * Real.pi) Real.sin_two_pi, twoHelix (2 * h) hh2 (2 * (2 * Real.pi)) h4,
    rfl, rfl, fun i t => ?_, fun i t => ?_, ⟨rfl, fun i => ⟨?_, ?_⟩⟩, ⟨rfl, fun i => ⟨?_, ?_⟩⟩,
    isProduct_twoHelix_double h hh hh2 (2 * Real.pi) Real.sin_two_pi h4 Real.cos_two_pi⟩
  · rw [twoHelix_arc]
    rfl
  · rw [twoHelix_arc, show 2 * (2 * Real.pi) * t = 4 * Real.pi * t by ring]
    rfl
  · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius] <;> norm_num
  · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius] <;> norm_num
  · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius] <;> norm_num
  · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius, h4, c4] <;> norm_num

/-! ### Unoriented string links -/

/-- An unoriented string link has exactly one orientation that makes it a string link: if the
`i`-th arc of a tangle without closed components, in a box of unit width, joins the point
`(p i, 0, height)` with the point `(p i, 0, 0)` below it, in either direction, then the tangle
with the arcs that run upwards reversed is a string link over `p` with the same image. -/
theorem exists_isStringLink_carrier_eq {n : ℕ} (p : Fin n → ℝ) (T : TangleB n 0)
    (hw : T.width = 1)
    (hT : ∀ i, (T.arc i 0 = (p i, 0, T.height) ∧ T.arc i 1 = (p i, 0, 0)) ∨
      (T.arc i 0 = (p i, 0, 0) ∧ T.arc i 1 = (p i, 0, T.height))) :
    ∃ T' : TangleB n 0, T'.IsStringLink p ∧ T'.carrier = T.carrier := by
  classical
  refine ⟨T.reverseArcs fun i => decide (T.arc i 0 = (p i, 0, 0)), ⟨hw, fun i => ?_⟩,
    carrier_reverseArcs T _⟩
  have hne : ((p i, 0, T.height) : ℝ × ℝ × ℝ) ≠ (p i, 0, 0) := by
    intro h
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    exact T.height_pos.ne' this
  rcases hT i with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hd : ¬ T.arc i 0 = (p i, 0, 0) := by
      rw [h0]
      exact hne
    simp only [reverseArcs_arc, decide_eq_true_eq, if_neg hd]
    exact ⟨h0, h1⟩
  · simp only [reverseArcs_arc, decide_eq_true_eq, if_pos h0]
    exact ⟨by simpa using h1, by simpa using h0⟩

/-- A string link is determined by its image and its points: two string links over `p` with the
same end points are oriented in the same way, so each string runs downwards in both. -/
theorem IsStringLink.arc_zero_eq {n : ℕ} {p : Fin n → ℝ} {T T' : TangleB n 0}
    (hT : T.IsStringLink p) (hT' : T'.IsStringLink p) (hh : T.height = T'.height) (i : Fin n) :
    T.arc i 0 = T'.arc i 0 ∧ T.arc i 1 = T'.arc i 1 := by
  rw [(hT.2 i).1, (hT.2 i).2, (hT'.2 i).1, (hT'.2 i).2, hh]
  exact ⟨rfl, rfl⟩

end TangleB
