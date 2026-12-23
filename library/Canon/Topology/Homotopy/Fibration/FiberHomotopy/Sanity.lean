import Canon.Topology.Homotopy.Fibration.FiberHomotopy
import Canon.Topology.Homotopy.Cofibration.Based
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval

universe u v w x

open unitInterval

namespace ContinuousMap.FiberHomotopySanity

/-- The identity path of `I` has `evalZero = 0` and `evalOne = 1`.
Catalogue: ht-def-free-path-space. -/
theorem eval_id_unitInterval :
    FreePathSpace.evalZero I (ContinuousMap.id I) = 0 ∧
      FreePathSpace.evalOne I (ContinuousMap.id I) = 1 :=
  ⟨rfl, rfl⟩

/-- The evaluation map sends the constant path at `y` to `y`.
Catalogue: ht-def-free-path-space. -/
theorem evalOne_const (Y : Type u) [TopologicalSpace Y] (y : Y) :
    FreePathSpace.evalOne Y (FreePathSpace.const Y y) = y :=
  rfl

/-- Paths are free: some path in `I` has different endpoints.
Catalogue: ht-def-free-path-space. -/
theorem exists_evalZero_ne_evalOne :
    ∃ α : FreePathSpace I, FreePathSpace.evalZero I α ≠ FreePathSpace.evalOne I α :=
  ⟨ContinuousMap.id I, by simp⟩

/-- Degenerate case: the free path space of an empty space is empty.
Catalogue: ht-def-free-path-space. -/
theorem isEmpty_freePathSpace (Y : Type u) [TopologicalSpace Y] [IsEmpty Y] :
    IsEmpty (FreePathSpace Y) :=
  ⟨fun α ↦ isEmptyElim (α 0)⟩

/-- The straight-line homotopy `(t, x) ↦ t x` in `I` from the constant map at `0` to `id_I`. -/
def scaleHomotopy : Homotopy (ContinuousMap.const I (0 : I)) (ContinuousMap.id I) where
  toFun x := ⟨x.1 * x.2, mul_mem x.1.2 x.2.2⟩
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  map_zero_left x := by ext; simp
  map_one_left x := by ext; simp

/-- The base homotopy may move: over `id_I` on both sides, `(t x, t x)` is a fiber homotopy from
the morphism `(0, 0)` to `(id, id)`.
Catalogue: ht-def-fiber-homotopy. -/
theorem nonempty_fiberHomotopy_moving_base :
    Nonempty (FiberHomotopy (ContinuousMap.id I) (ContinuousMap.id I)
      (ContinuousMap.const I 0) (ContinuousMap.id I) (ContinuousMap.const I 0)
      (ContinuousMap.id I)) :=
  ⟨⟨scaleHomotopy, scaleHomotopy, fun _ _ ↦ rfl⟩⟩

/-- Non-instance: there is no fiber homotopy from `(id, 0)` to itself over `id_I`, because
`(id, 0)` is not a morphism of fibrations (`id ≠ 0 ∘ id`).
Catalogue: ht-def-fiber-homotopy. -/
theorem isEmpty_fiberHomotopy_noncommuting :
    IsEmpty (FiberHomotopy (ContinuousMap.id I) (ContinuousMap.id I) (ContinuousMap.id I)
      (ContinuousMap.id I) (ContinuousMap.const I 0) (ContinuousMap.const I 0)) := by
  refine ⟨fun H ↦ ?_⟩
  have h := H.comm 0 1
  simp only [Homotopy.apply_zero, ContinuousMap.id_apply, ContinuousMap.const_apply] at h
  exact absurd (congrArg Subtype.val h) (by simp)

/-- Degenerate case: over an empty total space `E`, every homotopy `g₀ ≃ g₁` of base maps is the
base of a fiber homotopy from `(f₀, g₀)` to `(f₁, g₁)` (then `f₀ = f₁`, and the square is vacuous).
Catalogue: ht-def-fiber-homotopy. -/
theorem nonempty_fiberHomotopy_of_isEmpty {E : Type u} {B : Type v} {E' : Type w} {B' : Type x}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E'] [TopologicalSpace B']
    [IsEmpty E] (p : C(E, B)) (p' : C(E', B')) (f₀ f₁ : C(E, E')) (g₀ g₁ : C(B, B'))
    (H : Homotopy g₀ g₁) : Nonempty (FiberHomotopy p p' f₀ f₁ g₀ g₁) := by
  obtain rfl : f₀ = f₁ := ContinuousMap.ext fun e ↦ isEmptyElim e
  exact ⟨⟨Homotopy.refl f₀, H, fun _ e ↦ isEmptyElim e⟩⟩

/-- The reparametrisation `(t, s) ↦ 1 - t (1 - s)` of `I`, equal to `1` at `t = 0` and at `s = 1`,
and to `s` at `t = 1`. -/
def endpointSlide : C(I × I, I) :=
  ⟨fun p ↦ σ ⟨p.1 * σ p.2, mul_mem p.1.2 (σ p.2).2⟩,
    continuous_symm.comp (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_symm.comp continuous_snd))).subtype_mk _)⟩

@[simp] lemma endpointSlide_zero (s : I) : endpointSlide (0, s) = 1 := by
  ext; simp [endpointSlide, coe_symm_eq]

@[simp] lemma endpointSlide_one (s : I) : endpointSlide (1, s) = s := by
  ext; simp [endpointSlide, coe_symm_eq]

@[simp] lemma endpointSlide_end (t : I) : endpointSlide (t, 1) = 1 := by
  ext; simp [endpointSlide, coe_symm_eq]

/-- The contraction `(t, α) ↦ (s ↦ α(1 - t (1 - s)))` of `Y^I` onto the constant paths at the
end points, fixing end points. -/
def endpointContraction (Y : Type u) [TopologicalSpace Y] :
    C(I × FreePathSpace Y, FreePathSpace Y) :=
  ContinuousMap.curry ⟨fun x ↦ x.1.2 (endpointSlide (x.1.1, x.2)), continuous_eval.comp
    ((continuous_snd.comp continuous_fst).prodMk (endpointSlide.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩

/-- The end-point fibration `p : Y^I → Y` is fiber homotopy equivalent to `id_Y`, by `p` and the
constant paths.
Catalogue: ht-def-fiber-homotopy-equivalence. -/
theorem nonempty_fiberHomotopyEquiv_evalOne (Y : Type u) [TopologicalSpace Y] :
    Nonempty (FiberHomotopyEquiv (FreePathSpace.evalOne Y) (ContinuousMap.id Y)) := by
  have hid : (FreePathSpace.evalOne Y).comp (FreePathSpace.const Y) = ContinuousMap.id Y := by
    ext; rfl
  refine ⟨{ toFun := FreePathSpace.evalOne Y
            invFun := FreePathSpace.const Y
            comm_toFun := ContinuousMap.id_comp _
            comm_invFun := hid
            left_inv := ⟨{ toFun := fun x ↦ endpointContraction Y x
                           continuous_toFun := (endpointContraction Y).continuous
                           map_zero_left := fun α ↦ by ext s; simp [endpointContraction]
                           map_one_left := fun α ↦ by ext s; simp [endpointContraction]
                           prop' := fun t ↦ by ext α; simp [endpointContraction] }⟩
            right_inv := ?_ }⟩
  rw [hid]
  exact HomotopicWith.refl _ (ContinuousMap.id_comp _)

/-- Degenerate case: over an empty base any two maps `p : E → B`, `q : E' → B` are fiber homotopy
equivalent (both total spaces are empty).
Catalogue: ht-def-fiber-homotopy-equivalence. -/
theorem nonempty_fiberHomotopyEquiv_of_isEmpty {E : Type u} {E' : Type w} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B] [IsEmpty B]
    (p : C(E, B)) (q : C(E', B)) : Nonempty (FiberHomotopyEquiv p q) := by
  have : IsEmpty E := ⟨fun e ↦ isEmptyElim (p e)⟩
  have : IsEmpty E' := ⟨fun e ↦ isEmptyElim (q e)⟩
  have hE : ∀ f g : C(E, E), f = g := fun _ _ ↦ ContinuousMap.ext fun e ↦ isEmptyElim e
  have hE' : ∀ f g : C(E', E'), f = g := fun _ _ ↦ ContinuousMap.ext fun e ↦ isEmptyElim e
  let φ : C(E, E') := ⟨fun e ↦ isEmptyElim e, continuous_of_const fun e ↦ isEmptyElim e⟩
  let ψ : C(E', E) := ⟨fun e ↦ isEmptyElim e, continuous_of_const fun e ↦ isEmptyElim e⟩
  exact ⟨{ toFun := φ
           invFun := ψ
           comm_toFun := ContinuousMap.ext fun e ↦ isEmptyElim e
           comm_invFun := ContinuousMap.ext fun e ↦ isEmptyElim e
           left_inv := by rw [hE (ψ.comp φ) (ContinuousMap.id E)]; exact HomotopicWith.refl _ rfl
           right_inv := by
             rw [hE' (φ.comp ψ) (ContinuousMap.id E')]; exact HomotopicWith.refl _ rfl }⟩

/-- The V-shaped subspace `{(b, y) ∈ I × I | y = 0 ∨ y = b}`: contractible, with two-point fibers
over `b > 0`. -/
def vShape : Set (I × I) := {x | x.2 = 0 ∨ x.2 = x.1}

/-- The projection of the V-shaped space to its first coordinate. -/
def vShapeProj : C(vShape, I) := ⟨fun x ↦ x.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- Non-instance: the V-shaped space over `I` is not fiber homotopy equivalent to `id_I`. Its
section `b ↦ (b, 0)` and projection are mutually inverse up to homotopy, but not through maps
over `I`: the fiber over `1` is the two points `(1, 0)`, `(1, 1)`.
Catalogue: ht-def-fiber-homotopy-equivalence. -/
theorem isEmpty_fiberHomotopyEquiv_vShape :
    IsEmpty (FiberHomotopyEquiv (ContinuousMap.id I) vShapeProj) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨H⟩ := e.right_inv
  have fib : ∀ (z : vShape) (t : I), z.1.1 = 1 →
      ((H.toHomotopy (t, z)).1.2 : ℝ) = 0 ∨ ((H.toHomotopy (t, z)).1.2 : ℝ) = 1 := by
    intro z t hz
    have hq : (H.toHomotopy (t, z)).1.1 = z.1.1 :=
      congrArg (fun h : C(vShape, I) ↦ h z) (H.prop t)
    rcases (H.toHomotopy (t, z)).2 with h | h
    · left; rw [h]; simp
    · right; rw [h, hq, hz]; simp
  have key : ∀ z : vShape, z.1.1 = 1 → ∀ a b : I,
      ((H.toHomotopy (a, z)).1.2 : ℝ) = 0 → ((H.toHomotopy (b, z)).1.2 : ℝ) = 1 → False := by
    intro z hz a b ha hb
    have hc : Continuous fun t : I ↦ ((H.toHomotopy (t, z)).1.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
        ((map_continuous H.toHomotopy).comp (continuous_id.prodMk continuous_const))))
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hc
      (show (1 / 2 : ℝ) ∈ Set.Icc _ _ by rw [ha, hb]; norm_num)
    have ht' : ((H.toHomotopy (t, z)).1.2 : ℝ) = 1 / 2 := ht
    rcases fib z t hz with h | h <;> rw [h] at ht' <;> norm_num at ht'
  let v : vShape := ⟨(1, 1), Or.inr rfl⟩
  let w : vShape := ⟨(1, 0), Or.inl rfl⟩
  have h1 : e.invFun v = 1 := congrArg (fun h : C(vShape, I) ↦ h v) e.comm_invFun
  have h2 : e.invFun w = 1 := congrArg (fun h : C(vShape, I) ↦ h w) e.comm_invFun
  have h0 : H.toHomotopy (0, v) = H.toHomotopy (0, w) := by
    rw [Homotopy.apply_zero, Homotopy.apply_zero]
    simp only [ContinuousMap.comp_apply, h1, h2]
  have hv1 : ((H.toHomotopy (1, v)).1.2 : ℝ) = 1 := by rw [Homotopy.apply_one]; rfl
  have hw1 : ((H.toHomotopy (1, w)).1.2 : ℝ) = 0 := by rw [Homotopy.apply_one]; simp [w]
  rcases fib v 0 rfl with hc | hc
  · exact key v rfl 0 1 hc hv1
  · exact key w rfl 1 0 hw1 (by rw [← h0]; exact hc)

/-- Degenerate case: `L(X, ∅)` is empty.
Catalogue: ht-con-l-x-a-homotopy-fiber-of-the-inclusion-a-into-x. -/
theorem isEmpty_inclusionHomotopyFiber_empty (X : Type u) [TopologicalSpace X] (x₀ : X) :
    IsEmpty ((∅ : Set X).InclusionHomotopyFiber x₀) :=
  ⟨fun α ↦ by simpa using α.2.1⟩

/-- Orientation: in `L(I, {0, 1})` at `0` some path starts at `1` (the reversed identity path
from `1` to `0`); paths run from `A` to the basepoint.
Catalogue: ht-con-l-x-a-homotopy-fiber-of-the-inclusion-a-into-x. -/
theorem exists_proj_eq_one :
    ∃ γ : ({0, 1} : Set I).InclusionHomotopyFiber 0,
      (Set.InclusionHomotopyFiber.proj γ).1 = 1 :=
  ⟨⟨⟨σ, continuous_symm⟩, by simp⟩, show σ 0 = 1 from symm_zero⟩

/-- For `A = X`, `L(X, X)` is the based path space: every path in `L(I, I)` at `0` ends at `0`
(the constant path at `1` is excluded).
Catalogue: ht-con-l-x-a-homotopy-fiber-of-the-inclusion-a-into-x. -/
theorem evalOne_eq_of_univ (γ : (Set.univ : Set I).InclusionHomotopyFiber 0) :
    γ.1 1 = 0 ∧ ¬ (γ.1 = FreePathSpace.const I 1) := by
  have h : γ.1 1 = 0 := γ.2.2
  refine ⟨h, fun hc ↦ ?_⟩
  rw [hc, FreePathSpace.const_apply] at h
  exact absurd (congrArg Subtype.val h) (by simp)

/-- The reflection `σ : I → I`, `s ↦ 1 - s`, as a continuous map. -/
def symmMap : C(I, I) := ⟨σ, continuous_symm⟩

/-- The straight-line homotopy `(t, s) ↦ (1 - t) s + t (1 - s)` in `I` from `id_I` to `σ`. -/
def reflectHomotopy : Homotopy (ContinuousMap.id I) symmMap where
  toFun x := ⟨(1 - x.1) * x.2 + x.1 * (1 - x.2), by
    obtain ⟨⟨t, ht0, ht1⟩, ⟨s, hs0, hs1⟩⟩ := x
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ht1) hs0,
      mul_nonneg ht0 (sub_nonneg.2 hs1)]⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by ext; simp
  map_one_left x := by ext; simp [symmMap, coe_symm_eq]

/-- A fiber homotopy of the trivial bundle `pr₁ : I × I → I` to itself: `H̃ = H × H` and `H` for
the straight-line homotopy `H` from `id_I` to `σ`, from `(id, id)` to `(σ × σ, σ)`; the base
homotopy moves, and both ends are non-constant morphisms of fibrations.
Catalogue: ht-def-fiber-homotopy. -/
def fiberHomotopy_trivialBundle_reflect :
    FiberHomotopy (ContinuousMap.fst : C(I × I, I)) ContinuousMap.fst
      ((ContinuousMap.id I).prodMap (ContinuousMap.id I)) (symmMap.prodMap symmMap)
      (ContinuousMap.id I) symmMap where
  total := reflectHomotopy.prodMap reflectHomotopy
  base := reflectHomotopy
  comm _ _ := rfl

/-- The end-point fibration `p : I^I → I`, `α ↦ α(1)`, of the interval is fiber homotopy
equivalent to `id_I`, by `p` and the constant paths.
Catalogue: ht-def-fiber-homotopy-equivalence. -/
theorem nonempty_fiberHomotopyEquiv_evalOne_unitInterval :
    Nonempty (FiberHomotopyEquiv (FreePathSpace.evalOne I) (ContinuousMap.id I)) :=
  nonempty_fiberHomotopyEquiv_evalOne I

/-- The end-point fibration `p : I^I → I`, `α ↦ α(1)`, as an explicit fiber homotopy equivalence
with `id_I`: `f̃ = p`, `g̃` the constant paths, `g̃ ∘ f̃ ≃ id` over `I` by sliding each path
onto its end point, and `f̃ ∘ g̃ = id_I` on the nose.
Catalogue: ht-def-fiber-homotopy-equivalence. -/
def fiberHomotopyEquiv_evalOne_unitInterval :
    FiberHomotopyEquiv (FreePathSpace.evalOne I) (ContinuousMap.id I) where
  toFun := FreePathSpace.evalOne I
  invFun := FreePathSpace.const I
  comm_toFun := ContinuousMap.id_comp _
  comm_invFun := by ext; rfl
  left_inv := ⟨{ toFun := fun x ↦ endpointContraction I x
                 continuous_toFun := (endpointContraction I).continuous
                 map_zero_left := fun α ↦ by ext s; simp [endpointContraction]
                 map_one_left := fun α ↦ by ext s; simp [endpointContraction]
                 prop' := fun t ↦ by ext α; simp [endpointContraction] }⟩
  right_inv := by
    have hid : (FreePathSpace.evalOne I).comp (FreePathSpace.const I) = ContinuousMap.id I := by
      ext; rfl
    rw [hid]
    exact HomotopicWith.refl _ (ContinuousMap.id_comp _)

end ContinuousMap.FiberHomotopySanity
