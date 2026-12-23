import Canon.Published.TensorCat.RegradeMonoidal
import Canon.Lemmas.TensorCat.VecG.SmallCocycles
import Canon.TensorCat.VecG.TwistedCochain
import Mathlib.Tactic.NormNum

/-!
# Tests for the monoidal functors between categories of graded vector spaces

Multiplication by the values of `μ` satisfies the associativity law of a monoidal functor exactly
when `μ` satisfies the condition of the definition. The condition is stable under composition; for
the inclusion of a subgroup and the trivial cocycle on it, it says that `μ` trivializes the
restricted cocycle. An explicit coboundary on the group with three elements satisfies it in one
direction only, and no function satisfies it between the two twists of the group with two elements.
-/

namespace Published.TensorCat.RegradeMonoidalSanity

universe u v w

open CategoryTheory MonoidalCategory groupCohomology

open _root_.TensorCat

section

variable {k : Type u} [CommRing k] {G₁ : Type v} {G₂ : Type w} [Group G₁] [Group G₂]
  {ω₁ : mulCocycles₃ G₁ kˣ} {ω₂ : mulCocycles₃ G₂ kˣ} {f : G₁ →* G₂} {μ : G₁ → G₁ → kˣ}

/-! ### The condition on the cochain -/

/-- For equal cocycles and `f = id` the constant function `1` satisfies the condition. -/
theorem isTensorCochain_id (ω : mulCocycles₃ G₁ kˣ) :
    IsTensorCochain ω ω (MonoidHom.id G₁) 1 := by
  intro g h l
  simp

/-- The conditions for two composable functors give the one for their composite. -/
theorem isTensorCochain_comp {G₃ : Type*} [Group G₃] {ω₃ : mulCocycles₃ G₃ kˣ} {f' : G₂ →* G₃}
    {μ' : G₂ → G₂ → kˣ} (h : IsTensorCochain ω₁ ω₂ f μ) (h' : IsTensorCochain ω₂ ω₃ f' μ') :
    IsTensorCochain ω₁ ω₃ (f'.comp f) fun g l => μ' (f g) (f l) * μ g l := by
  intro a b c
  have h1 := congrArg Units.val (h a b c)
  have h2 := congrArg Units.val (h' (f a) (f b) (f c))
  simp only [Units.val_mul] at h1 h2
  refine Units.ext ?_
  simp only [map_mul, MonoidHom.comp_apply, Units.val_mul]
  linear_combination (μ' (f a * f b) (f c) : k) * (μ' (f a) (f b) : k) * h1 +
    (μ a (b * c) : k) * (μ b c : k) * h2

/-- For the inclusion of a subgroup, from the trivial cocycle to the cocycle `ω` of the group, the
condition says that the cochain trivializes the restriction of `ω` to the subgroup. -/
theorem isTensorCochain_subtype_iff {K : Type*} [Field K] {G : Type} [Group G]
    (ω : mulCocycles₃ G Kˣ) (L : Subgroup G) (ψ : L → L → Kˣ) :
    IsTensorCochain 1 ω L.subtype ψ ↔ VecG.IsTwistedCochain ω L ψ := by
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
  change 1 * ψ (a * b) c * ψ a b = ψ a (b * c) * ψ b c * ω.1 a b c ↔ _
  rw [one_mul, mul_comm (ψ (a * b) c), mul_comm _ (ω.1 _ _ _), mul_comm (ψ a (b * c))]

/-- The coboundary of an explicit cochain on the group with three elements: the cochain satisfies
the condition for the identity, from the trivial cocycle to the coboundary. -/
theorem isTensorCochain_boundary₃ :
    IsTensorCochain 1 VecG.SmallCocycles.boundary₃ (MonoidHom.id _) VecG.SmallCocycles.lopsided := by
  intro a b c
  change 1 * VecG.SmallCocycles.lopsided (a * b) c * VecG.SmallCocycles.lopsided a b =
    VecG.SmallCocycles.lopsided a (b * c) * VecG.SmallCocycles.lopsided b c *
      (VecG.SmallCocycles.lopsided a b * VecG.SmallCocycles.lopsided (a * b) c *
        (VecG.SmallCocycles.lopsided b c * VecG.SmallCocycles.lopsided a (b * c))⁻¹)
  rw [one_mul, mul_comm (VecG.SmallCocycles.lopsided a (b * c)), mul_comm, mul_inv_cancel_comm_assoc]

/-- In the other direction, from the coboundary to the trivial cocycle, the same cochain does not
satisfy the condition. -/
theorem not_isTensorCochain_boundary₃ :
    ¬ IsTensorCochain VecG.SmallCocycles.boundary₃ 1 (MonoidHom.id _)
      VecG.SmallCocycles.lopsided := by
  intro h
  have h1 := congrArg Units.val (h VecG.SmallCocycles.gen₃ VecG.SmallCocycles.gen₃
    (VecG.SmallCocycles.gen₃ * VecG.SmallCocycles.gen₃))
  have e1 : VecG.SmallCocycles.gen₃ * (VecG.SmallCocycles.gen₃ * VecG.SmallCocycles.gen₃) = 1 := by
    decide
  have e2 : VecG.SmallCocycles.gen₃ ≠ VecG.SmallCocycles.gen₃ * VecG.SmallCocycles.gen₃ := by
    decide
  have e3 : (1 : Multiplicative (ZMod 3)) ≠ VecG.SmallCocycles.gen₃ * VecG.SmallCocycles.gen₃ := by
    decide
  simp [VecG.SmallCocycles.boundary₃, VecG.SmallCocycles.lopsided, e1, e2, e2.symm, e3] at h1
  norm_num at h1

/-- No function satisfies the condition for the identity of the group with two elements from its
non-trivial 3-cocycle to the trivial one. -/
theorem not_isTensorCochain_sign₂ (μ : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ) :
    ¬ IsTensorCochain VecG.SmallCocycles.sign₂ 1 (MonoidHom.id _) μ := by
  intro h
  have h0 : VecG.SmallCocycles.gen₂ * VecG.SmallCocycles.gen₂ = 1 := by decide
  have h1 : -1 * μ (VecG.SmallCocycles.gen₂ * VecG.SmallCocycles.gen₂) VecG.SmallCocycles.gen₂ *
        μ VecG.SmallCocycles.gen₂ VecG.SmallCocycles.gen₂ =
      μ VecG.SmallCocycles.gen₂ (VecG.SmallCocycles.gen₂ * VecG.SmallCocycles.gen₂) *
        μ VecG.SmallCocycles.gen₂ VecG.SmallCocycles.gen₂ * 1 :=
    h VecG.SmallCocycles.gen₂ VecG.SmallCocycles.gen₂ VecG.SmallCocycles.gen₂
  have h2 : 1 * μ 1 1 = μ 1 VecG.SmallCocycles.gen₂ * 1 :=
    h.map_one_left VecG.SmallCocycles.gen₂
  have h3 : 1 * μ VecG.SmallCocycles.gen₂ 1 = μ 1 1 * 1 :=
    h.map_one_right VecG.SmallCocycles.gen₂
  rw [one_mul, mul_one] at h2 h3
  rw [h0, mul_one, h3, ← h2] at h1
  have h4 : -1 * (μ 1 1 : ℚ) = μ 1 1 := congrArg Units.val (mul_right_cancel h1)
  exact (μ 1 1).ne_zero (by linear_combination (-1 / 2 : ℚ) * h4)

/-! ### The monoidal structure -/

/-- The matrix of the tensor isomorphism is diagonal, with the values of `μ` at the degrees. -/
theorem mat_regradeTensorIso (X Y : VecG k ω₁) (p q : X.ι × Y.ι) :
    VecG.mat (regradeTensorIso ω₂ f μ X Y).hom p q =
      if p = q then (μ (X.deg p.1) (Y.deg p.2) : k) else 0 :=
  rfl

/-- The tensor isomorphism for the lines of degrees `a` and `b` is multiplication by `μ a b`. -/
theorem mat_μ_single (h : IsTensorCochain ω₁ ω₂ f μ) (a b : G₁) :
    letI := regradeMonoidal h
    VecG.mat (Functor.LaxMonoidal.μ (regrade ω₁ ω₂ f) (VecG.single k ω₁ a) (VecG.single k ω₁ b))
      (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) = (μ a b : k) :=
  (mat_regradeTensorIso (VecG.single k ω₁ a) (VecG.single k ω₁ b) (PUnit.unit, PUnit.unit)
    (PUnit.unit, PUnit.unit)).trans (if_pos rfl)

/-- Equal monomial maps over the same image of a basis vector have equal coefficients there. -/
theorem apply_eq_of_mono_eq {X Y : VecG k ω₂} {e e' : X.ι ≃ Y.ι}
    {he : VecG.Obj.DegPreserving X Y e} {he' : VecG.Obj.DegPreserving X Y e'} {s s' : X.ι → k}
    (h : VecG.mono e he s = VecG.mono e' he' s') (i : X.ι) (hi : e' i = e i) : s i = s' i := by
  have h1 := congrArg (fun φ => VecG.mat φ i (e i)) h
  simpa only [VecG.mat_mono_apply, hi, if_true] using h1

/-- Conversely, if multiplication by the values of `μ` is the tensor structure of a monoidal
functor, then `μ` satisfies the condition. -/
theorem isTensorCochain_of_μ_eq [(regrade ω₁ ω₂ f).LaxMonoidal]
    (h : ∀ X Y : VecG k ω₁, Functor.LaxMonoidal.μ (regrade ω₁ ω₂ f) X Y =
      (regradeTensorIso ω₂ f μ X Y).hom) : IsTensorCochain ω₁ ω₂ f μ := by
  intro a b c
  let X := VecG.single k ω₁ a
  let Y := VecG.single k ω₁ b
  let Z := VecG.single k ω₁ c
  have h1 : (regradeTensorIso ω₂ f μ X Y).hom ▷ regradeObj ω₂ f Z ≫
        (regradeTensorIso ω₂ f μ (X ⊗ Y) Z).hom ≫ regradeHom ω₂ f (α_ X Y Z).hom =
      (α_ (regradeObj ω₂ f X) (regradeObj ω₂ f Y) (regradeObj ω₂ f Z)).hom ≫
        regradeObj ω₂ f X ◁ (regradeTensorIso ω₂ f μ Y Z).hom ≫
          (regradeTensorIso ω₂ f μ X (Y ⊗ Z)).hom := by
    rw [← h, ← h, ← h, ← h]
    exact Functor.LaxMonoidal.associativity (regrade ω₁ ω₂ f) X Y Z
  simp only [regradeTensorIso, VecG.monoIso_hom] at h1
  rw [VecG.mono_whiskerRight, VecG.whiskerLeft_mono, VecG.associator_hom_eq,
    VecG.associator_hom_eq, regradeHom_mono, VecG.mono_comp_mono, VecG.mono_comp_mono,
    VecG.mono_comp_mono, VecG.mono_comp_mono] at h1
  have h2 : (μ a b : k) * ((μ (a * b) c : k) * (ω₁.1 a b c : k)) =
      (ω₂.1 (f a) (f b) (f c) : k) * ((μ b c : k) * (μ a (b * c) : k)) :=
    apply_eq_of_mono_eq h1 ((PUnit.unit, PUnit.unit), PUnit.unit) rfl
  refine Units.ext ?_
  simp only [Units.val_mul]
  linear_combination h2

end

end Published.TensorCat.RegradeMonoidalSanity
