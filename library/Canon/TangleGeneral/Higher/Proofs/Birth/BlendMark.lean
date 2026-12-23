import Canon.TangleGeneral.Higher.Proofs.Pairs.SeamMember

/-!
# Marks with given values on a plane

A projection splits the coordinates into a plane and a complement.  A mark keeps its values on the
complement and takes a given product and given covectors on the plane, the two being orthogonal.
Along the segment between two marks the projection moves straight between two projections onto one
plane, which are again projections onto it, and the segment so changed starts and ends at the marks
where these already have the values on the plane and are split by their projections.

## Main definitions

* `TangleGeneral.Higher.blendProjection`: the straight path of projections.
* `TangleGeneral.Higher.InnerProduct.replaceOn`, `Mark.replaceOn`: the values changed on a plane.
* `TangleGeneral.Higher.Mark.blend`: **the segment with given values on the plane.**

## Main results

* `TangleGeneral.Higher.Mark.weightedDot_blend`, `dotProduct_blend`: **the values on the plane.**
* `TangleGeneral.Higher.Mark.blend_zero`, `blend_one`: **the ends.**
* `TangleGeneral.Higher.Mark.continuous_blend`: it depends continuously on all the data.
-/

open Matrix Set
open scoped Matrix unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {m k n : ℕ}

/-- The straight path between two projections. -/
def blendProjection (P₀ P₁ : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 - c) • P₀ + c • P₁

/-- It starts at the first. -/
theorem blendProjection_zero (P₀ P₁ : Matrix (Fin m) (Fin m) ℝ) :
    blendProjection P₀ P₁ 0 = P₀ := by
  simp [blendProjection]

/-- It ends at the second. -/
theorem blendProjection_one (P₀ P₁ : Matrix (Fin m) (Fin m) ℝ) :
    blendProjection P₀ P₁ 1 = P₁ := by
  simp [blendProjection]

variable {P₀ P₁ : Matrix (Fin m) (Fin m) ℝ}

/-- **Between projections onto one plane there are projections.** -/
theorem blendProjection_mul_self (h₀ : P₀ * P₀ = P₀) (h₁ : P₁ * P₁ = P₁) (h₀₁ : P₀ * P₁ = P₁)
    (h₁₀ : P₁ * P₀ = P₀) (c : ℝ) :
    blendProjection P₀ P₁ c * blendProjection P₀ P₁ c = blendProjection P₀ P₁ c := by
  simp only [blendProjection, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    h₀, h₁, h₀₁, h₁₀]
  module

/-- Their values lie in the plane. -/
theorem mul_blendProjection (h₀ : P₀ * P₀ = P₀) (h₀₁ : P₀ * P₁ = P₁) (c : ℝ) :
    P₀ * blendProjection P₀ P₁ c = blendProjection P₀ P₁ c := by
  simp only [blendProjection, Matrix.mul_add, Matrix.mul_smul, h₀, h₀₁]

/-- They keep the vectors of the plane. -/
theorem blendProjection_mulVec_of_fixed {u : Fin m → ℝ} (hu₀ : P₀ *ᵥ u = u)
    (hu₁ : P₁ *ᵥ u = u) (c : ℝ) : blendProjection P₀ P₁ c *ᵥ u = u := by
  simp only [blendProjection, add_mulVec, smul_mulVec, hu₀, hu₁]
  module

section Product

variable {P G : Matrix (Fin m) (Fin m) ℝ}

open scoped Classical in
/-- **An inner product changed on a plane**: the given form there and the product on the
complement, the two orthogonal; where this is not an inner product it stays. -/
def InnerProduct.replaceOn (P G : Matrix (Fin m) (Fin m) ℝ) (Q : InnerProduct m) :
    InnerProduct m :=
  if h : (Pᵀ * G * P + (1 - P)ᵀ * Q.1 * (1 - P)).PosDef then ⟨_, h⟩ else Q

/-- The values of the changed form. -/
theorem dotProduct_replaceForm (P G A : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    u ⬝ᵥ (Pᵀ * G * P + (1 - P)ᵀ * A * (1 - P)) *ᵥ v =
      (P *ᵥ u) ⬝ᵥ G *ᵥ (P *ᵥ v) + (u - P *ᵥ u) ⬝ᵥ A *ᵥ (v - P *ᵥ v) := by
  have e : ∀ M B : Matrix (Fin m) (Fin m) ℝ,
      u ⬝ᵥ (Mᵀ * B * M) *ᵥ v = (M *ᵥ u) ⬝ᵥ B *ᵥ (M *ᵥ v) := fun M B ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Mᵀ, vecMul_transpose]
  rw [add_mulVec, dotProduct_add, e, e, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]

/-- **It is an inner product** where the form is one on the plane. -/
theorem posDef_replaceForm (hG : G.IsSymm) (hpos : ∀ u, P *ᵥ u ≠ 0 → 0 < (P *ᵥ u) ⬝ᵥ G *ᵥ (P *ᵥ u))
    (Q : InnerProduct m) : (Pᵀ * G * P + (1 - P)ᵀ * Q.1 * (1 - P)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · have hQ : Q.1ᵀ = Q.1 := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using Q.2.isHermitian
    simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      Matrix.mul_assoc, hG.eq, hQ]
  · rw [star_trivial, dotProduct_replaceForm]
    rcases eq_or_ne (P *ᵥ u) 0 with h | h
    · simpa [h] using Q.2.dotProduct_mulVec_pos hu
    · exact add_pos_of_pos_of_nonneg (hpos u h)
        (by simpa using Q.2.posSemidef.dotProduct_mulVec_nonneg (u - P *ᵥ u))

/-- Its values. -/
theorem InnerProduct.weightedDot_replaceOn (hG : G.IsSymm)
    (hpos : ∀ u, P *ᵥ u ≠ 0 → 0 < (P *ᵥ u) ⬝ᵥ G *ᵥ (P *ᵥ u)) (Q : InnerProduct m)
    (u v : Fin m → ℝ) :
    weightedDot (Q.replaceOn P G) u v =
      (P *ᵥ u) ⬝ᵥ G *ᵥ (P *ᵥ v) + weightedDot Q (u - P *ᵥ u) (v - P *ᵥ v) := by
  rw [InnerProduct.replaceOn, dif_pos (posDef_replaceForm hG hpos Q)]
  exact dotProduct_replaceForm P G Q.1 u v

/-- **A product which already has these values stays.** -/
theorem InnerProduct.replaceOn_eq_self (hP : P * P = P) (Q : InnerProduct m)
    (hG : ∀ u v, P *ᵥ u = u → P *ᵥ v = v → u ⬝ᵥ G *ᵥ v = weightedDot Q u v)
    (horth : ∀ u v, P *ᵥ u = u → P *ᵥ v = 0 → weightedDot Q u v = 0) :
    Q.replaceOn P G = Q := by
  have hidem : ∀ u, P *ᵥ (P *ᵥ u) = P *ᵥ u := fun u ↦ by rw [mulVec_mulVec, hP]
  have hker : ∀ u, P *ᵥ (u - P *ᵥ u) = 0 := fun u ↦ by rw [mulVec_sub, hidem, sub_self]
  have hQ : ∀ u v, weightedDot Q u v = weightedDot Q v u := fun u v ↦ by
    rw [weightedDot, weightedDot, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose,
      ← conjTranspose_eq_transpose_of_trivial, Q.2.isHermitian.eq]
  have e : Pᵀ * G * P + (1 - P)ᵀ * Q.1 * (1 - P) = Q.1 := by
    refine Matrix.ext fun a b ↦ ?_
    have h := dotProduct_replaceForm P G Q.1 (Pi.single a 1) (Pi.single b 1)
    simp only [mulVec_single_one, single_one_dotProduct, col_apply] at h
    rw [h, ← mulVec_single_one P a, ← mulVec_single_one P b, hG _ _ (hidem _) (hidem _)]
    set u := Pi.single (M := fun _ : Fin m ↦ ℝ) a 1
    set v := Pi.single (M := fun _ : Fin m ↦ ℝ) b 1
    have h₁ := horth _ _ (hidem u) (hker v)
    have h₂ := horth _ _ (hidem v) (hker u)
    rw [hQ] at h₂
    have hu : Q.1 a b = weightedDot Q u v := by simp [weightedDot, u, v]
    rw [hu]
    simp only [weightedDot, mulVec_sub, sub_dotProduct, dotProduct_sub] at h₁ h₂ ⊢
    linarith
  have hp : (Pᵀ * G * P + (1 - P)ᵀ * Q.1 * (1 - P)).PosDef := by
    rw [e]
    exact Q.2
  rw [InnerProduct.replaceOn, dif_pos hp]
  exact Subtype.ext e

/-- The changed products depend continuously on the data. -/
theorem InnerProduct.continuous_replaceOn {X : Type*} [TopologicalSpace X]
    {P G : X → Matrix (Fin m) (Fin m) ℝ} {Q : X → InnerProduct m} (hPc : Continuous P)
    (hGc : Continuous G) (hQc : Continuous Q) (hG : ∀ x, (G x).IsSymm)
    (hpos : ∀ x u, P x *ᵥ u ≠ 0 → 0 < (P x *ᵥ u) ⬝ᵥ G x *ᵥ (P x *ᵥ u)) :
    Continuous fun x ↦ (Q x).replaceOn (P x) (G x) := by
  simp only [InnerProduct.replaceOn, dif_pos (posDef_replaceForm (hG _) (hpos _) _)]
  have h1 : Continuous fun x ↦ 1 - P x := continuous_const.sub hPc
  exact (((hPc.matrix_transpose.matrix_mul hGc).matrix_mul hPc).add
    ((h1.matrix_transpose.matrix_mul (continuous_subtype_val.comp hQc)).matrix_mul h1)).subtype_mk _

end Product

section Marks

variable {P G : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {ℓ : Fin (n + 1) → Fin (k + (n + 1)) → ℝ}

/-- **A mark changed on a plane**: the given covectors and form there, the weights kept. -/
def Mark.replaceOn (P G : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (ℓ : Fin (n + 1) → Fin (k + (n + 1)) → ℝ) (w : Mark k n) : Mark k n :=
  (fun a ↦ ℓ a ᵥ* P + w.1 a ᵥ* (1 - P), w.2.1.replaceOn P G, w.2.2)

/-- Its covectors. -/
theorem Mark.dotProduct_replaceOn (w : Mark k n) (a : Fin (n + 1)) (u : Fin (k + (n + 1)) → ℝ) :
    (w.replaceOn P G ℓ).1 a ⬝ᵥ u = ℓ a ⬝ᵥ P *ᵥ u + w.1 a ⬝ᵥ (u - P *ᵥ u) := by
  simp only [Mark.replaceOn, add_dotProduct, ← dotProduct_mulVec, sub_mulVec, one_mulVec]

/-- **A mark which already has these values stays.** -/
theorem Mark.replaceOn_eq_self (hP : P * P = P) (w : Mark k n)
    (hℓ : ∀ a u, P *ᵥ u = u → ℓ a ⬝ᵥ u = w.1 a ⬝ᵥ u)
    (hG : ∀ u v, P *ᵥ u = u → P *ᵥ v = v → u ⬝ᵥ G *ᵥ v = weightedDot w.2.1 u v)
    (horth : ∀ u v, P *ᵥ u = u → P *ᵥ v = 0 → weightedDot w.2.1 u v = 0) :
    w.replaceOn P G ℓ = w := by
  refine Prod.ext (funext fun a ↦ funext fun j ↦ ?_)
    (Prod.ext (w.2.1.replaceOn_eq_self hP hG horth) rfl)
  have h := w.dotProduct_replaceOn (P := P) (G := G) (ℓ := ℓ) a (Pi.single j 1)
  rw [hℓ a _ (by rw [mulVec_mulVec, hP]), ← dotProduct_add, add_sub_cancel] at h
  simpa using h

variable (P₀ P₁ : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)

/-- **The segment of marks with given values on the plane.** -/
def Mark.blend (G : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (ℓ : Fin (n + 1) → Fin (k + (n + 1)) → ℝ) (w₀ w₁ : Mark k n) (c : I) : Mark k n :=
  (Mark.segment w₀ w₁ c).replaceOn (blendProjection P₀ P₁ (c : ℝ)) G ℓ

variable {P₀ P₁} (w₀ w₁ : Mark k n)

/-- Its weights. -/
theorem Mark.weights_blend (c : I) :
    (Mark.blend P₀ P₁ G ℓ w₀ w₁ c).2.2 = (1 - (c : ℝ)) • w₀.2.2 + (c : ℝ) • w₁.2.2 :=
  rfl

/-- **Its covectors on the plane are the given ones.** -/
theorem Mark.dotProduct_blend {u : Fin (k + (n + 1)) → ℝ} (hu₀ : P₀ *ᵥ u = u)
    (hu₁ : P₁ *ᵥ u = u) (c : I) (a : Fin (n + 1)) :
    (Mark.blend P₀ P₁ G ℓ w₀ w₁ c).1 a ⬝ᵥ u = ℓ a ⬝ᵥ u := by
  rw [Mark.blend, Mark.dotProduct_replaceOn, blendProjection_mulVec_of_fixed hu₀ hu₁, sub_self,
    dotProduct_zero, add_zero]

/-- Where the form is an inner product on the plane, so it is on all the projections. -/
theorem blendProjection_pos (h₀ : P₀ * P₀ = P₀) (h₀₁ : P₀ * P₁ = P₁)
    (hpos : ∀ u, P₀ *ᵥ u = u → u ≠ 0 → 0 < u ⬝ᵥ G *ᵥ u) (c : ℝ) (u : Fin (k + (n + 1)) → ℝ)
    (hu : blendProjection P₀ P₁ c *ᵥ u ≠ 0) :
    0 < (blendProjection P₀ P₁ c *ᵥ u) ⬝ᵥ G *ᵥ (blendProjection P₀ P₁ c *ᵥ u) :=
  hpos _ (by rw [mulVec_mulVec, mul_blendProjection h₀ h₀₁]) hu

/-- **Its product on the plane is the given form.** -/
theorem Mark.weightedDot_blend (h₀ : P₀ * P₀ = P₀) (h₀₁ : P₀ * P₁ = P₁) (hG : G.IsSymm)
    (hpos : ∀ u, P₀ *ᵥ u = u → u ≠ 0 → 0 < u ⬝ᵥ G *ᵥ u) {u v : Fin (k + (n + 1)) → ℝ}
    (hu₀ : P₀ *ᵥ u = u) (hu₁ : P₁ *ᵥ u = u) (hv₀ : P₀ *ᵥ v = v) (hv₁ : P₁ *ᵥ v = v) (c : I) :
    weightedDot (Mark.blend P₀ P₁ G ℓ w₀ w₁ c).2.1 u v = u ⬝ᵥ G *ᵥ v := by
  show weightedDot ((Mark.segment w₀ w₁ c).2.1.replaceOn _ G) u v = _
  rw [InnerProduct.weightedDot_replaceOn hG (blendProjection_pos h₀ h₀₁ hpos _),
    blendProjection_mulVec_of_fixed hu₀ hu₁, blendProjection_mulVec_of_fixed hv₀ hv₁]
  simp [weightedDot]

/-- **It starts at the first mark** where this has the values and is split by its projection. -/
theorem Mark.blend_zero (h₀ : P₀ * P₀ = P₀) (hℓ : ∀ a u, P₀ *ᵥ u = u → ℓ a ⬝ᵥ u = w₀.1 a ⬝ᵥ u)
    (hG : ∀ u v, P₀ *ᵥ u = u → P₀ *ᵥ v = v → u ⬝ᵥ G *ᵥ v = weightedDot w₀.2.1 u v)
    (horth : ∀ u v, P₀ *ᵥ u = u → P₀ *ᵥ v = 0 → weightedDot w₀.2.1 u v = 0) :
    Mark.blend P₀ P₁ G ℓ w₀ w₁ 0 = w₀ := by
  rw [Mark.blend, Mark.segment_zero, Icc.coe_zero, blendProjection_zero,
    w₀.replaceOn_eq_self h₀ hℓ hG horth]

/-- **It ends at the second** under the same condition there. -/
theorem Mark.blend_one (h₁ : P₁ * P₁ = P₁) (hℓ : ∀ a u, P₁ *ᵥ u = u → ℓ a ⬝ᵥ u = w₁.1 a ⬝ᵥ u)
    (hG : ∀ u v, P₁ *ᵥ u = u → P₁ *ᵥ v = v → u ⬝ᵥ G *ᵥ v = weightedDot w₁.2.1 u v)
    (horth : ∀ u v, P₁ *ᵥ u = u → P₁ *ᵥ v = 0 → weightedDot w₁.2.1 u v = 0) :
    Mark.blend P₀ P₁ G ℓ w₀ w₁ 1 = w₁ := by
  rw [Mark.blend, Mark.segment_one, Icc.coe_one, blendProjection_one,
    w₁.replaceOn_eq_self h₁ hℓ hG horth]

/-- **It depends continuously on all the data.** -/
theorem Mark.continuous_blend {X : Type*} [TopologicalSpace X]
    {P₀ P₁ G : X → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    {ℓ : X → Fin (n + 1) → Fin (k + (n + 1)) → ℝ} {w₀ w₁ : X → Mark k n} {c : X → I}
    (hP₀ : Continuous P₀) (hP₁ : Continuous P₁) (hGc : Continuous G) (hℓ : Continuous ℓ)
    (hw₀ : Continuous w₀) (hw₁ : Continuous w₁) (hc : Continuous c)
    (h₀ : ∀ x, P₀ x * P₀ x = P₀ x) (h₀₁ : ∀ x, P₀ x * P₁ x = P₁ x) (hG : ∀ x, (G x).IsSymm)
    (hpos : ∀ x u, P₀ x *ᵥ u = u → u ≠ 0 → 0 < u ⬝ᵥ G x *ᵥ u) :
    Continuous fun x ↦ Mark.blend (P₀ x) (P₁ x) (G x) (ℓ x) (w₀ x) (w₁ x) (c x) := by
  have hc' : Continuous fun x ↦ (c x : ℝ) := continuous_subtype_val.comp hc
  have hP : Continuous fun x ↦ blendProjection (P₀ x) (P₁ x) (c x : ℝ) :=
    ((continuous_const.sub hc').smul hP₀).add (hc'.smul hP₁)
  have hs : Continuous fun x ↦ Mark.segment (w₀ x) (w₁ x) (c x) := by
    refine Continuous.prodMk ?_ (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_)
    · exact ((continuous_const.sub hc').smul hw₀.fst).add (hc'.smul hw₁.fst)
    · exact ((continuous_const.sub hc').smul (continuous_subtype_val.comp hw₀.snd.fst)).add
        (hc'.smul (continuous_subtype_val.comp hw₁.snd.fst))
    · exact ((continuous_const.sub hc').smul hw₀.snd.snd).add (hc'.smul hw₁.snd.snd)
  refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (Continuous.prodMk
    (InnerProduct.continuous_replaceOn hP hGc hs.snd.fst hG fun x ↦
      blendProjection_pos (h₀ x) (h₀₁ x) (hpos x) _) hs.snd.snd)
  exact (((continuous_apply a).comp hℓ).matrix_vecMul hP).add
    (((continuous_apply a).comp hs.fst).matrix_vecMul (continuous_const.sub hP))

end Marks

end TangleGeneral.Higher

end
