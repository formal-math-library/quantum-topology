import Canon.Topology.Algebra.FixedPointSubspace
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for the fixed-point subspace

The inclusion of `X^H` into `X` is an embedding whose image is Mathlib's set of points fixed by
`H`, closed when `X` is Hausdorff and the group acts by continuous maps.  The trivial subgroup
fixes every point, larger subgroups fix fewer points, `g` carries `X^H` to the fixed points of
the conjugate of `H` by `g`, and equivariant maps preserve fixed points.  For the symmetric
group on three letters permuting the coordinates of `ℝ³`, the fixed points of the whole group
are the diagonal line, homeomorphic to `ℝ`, and those of a transposition are a plane.  The
circle group rotating the complex plane fixes only the origin.
-/

namespace MulAction.fixedPointSubspace

universe u v

variable {G : Type v} [Group G] (H : Subgroup G) (X : Type u) [TopologicalSpace X] [MulAction G X]

/-- The inclusion of `X^H` into `X`. -/
def incl : fixedPointSubspace H X → X :=
  fun p => Subtype.val (p : {x : X // ∀ h ∈ H, h • x = x})

/-- A point of `X` lies in `X^H` exactly when every element of `H` fixes it. -/
theorem mem_range_incl {x : X} : x ∈ Set.range (incl H X) ↔ ∀ h ∈ H, h • x = x :=
  ⟨fun ⟨p, hp⟩ => hp ▸ p.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- Distinct points of `X^H` are distinct points of `X`. -/
theorem incl_injective : Function.Injective (incl H X) :=
  Subtype.val_injective

/-- The points of `X^H` are the points fixed by the action of `H` on `X` in Mathlib's sense. -/
theorem range_incl : Set.range (incl H X) = MulAction.fixedPoints H X := by
  ext x
  rw [mem_range_incl, MulAction.mem_fixedPoints]
  exact ⟨fun hx h => hx h h.2, fun hx h hh => hx ⟨h, hh⟩⟩

/-- `X^H` carries the subspace topology: its inclusion into `X` is a topological embedding. -/
theorem isEmbedding_incl : Topology.IsEmbedding (incl H X) :=
  Topology.IsEmbedding.subtypeVal

/-- When `X` is Hausdorff and every element of the group acts continuously, `X^H` is a closed
subspace of `X`. -/
theorem isClosedEmbedding_incl [T2Space X] [ContinuousConstSMul G X] :
    Topology.IsClosedEmbedding (incl H X) := by
  refine ⟨isEmbedding_incl H X, ?_⟩
  have h : Set.range (incl H X) = ⋂ h ∈ H, {x : X | h • x = x} := by
    ext x
    rw [mem_range_incl]
    simp
  rw [h]
  exact isClosed_biInter fun h _ => isClosed_eq (continuous_const_smul h) continuous_id

/-- The trivial subgroup fixes every point: `X^{1}` is all of `X`. -/
theorem range_incl_bot : Set.range (incl (⊥ : Subgroup G) X) = Set.univ := by
  ext x
  simp only [mem_range_incl, Subgroup.mem_bot, Set.mem_univ, iff_true]
  rintro h rfl
  exact one_smul G x

/-- The fixed points of the trivial subgroup form a space homeomorphic to `X`. -/
theorem nonempty_homeomorph_bot : Nonempty (fixedPointSubspace (⊥ : Subgroup G) X ≃ₜ X) := by
  have h := (isEmbedding_incl (⊥ : Subgroup G) X).toHomeomorph
  rw [range_incl_bot] at h
  exact ⟨h.trans (Homeomorph.Set.univ X)⟩

variable {H X}

/-- A larger subgroup has fewer fixed points. -/
theorem range_incl_subset_of_le {K : Subgroup G} (h : H ≤ K) :
    Set.range (incl K X) ⊆ Set.range (incl H X) := by
  intro x hx
  rw [mem_range_incl] at hx ⊢
  exact fun g hg => hx g (h hg)

/-- An element `g` of the group carries the fixed points of `H` to the fixed points of the
conjugate subgroup `g H g⁻¹`. -/
theorem smul_mem_range_incl_conj (g : G) {x : X} (hx : x ∈ Set.range (incl H X)) :
    g • x ∈ Set.range (incl (H.map (MulAut.conj g).toMonoidHom) X) := by
  rw [mem_range_incl] at hx ⊢
  rintro _ ⟨h, hh, rfl⟩
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
  rw [mul_smul, mul_smul, inv_smul_smul, hx h hh]

/-- An equivariant map sends fixed points of `H` to fixed points of `H`. -/
theorem map_mem_range_incl {Y : Type u} [TopologicalSpace Y] [MulAction G Y] (f : X →[G] Y)
    {x : X} (hx : x ∈ Set.range (incl H X)) : f x ∈ Set.range (incl H Y) := by
  rw [mem_range_incl] at hx ⊢
  intro h hh
  rw [← map_smul, hx h hh]

section Permutation

attribute [local instance] arrowAction

/-- A permutation `g` of the letters acts on a triple `x` by `(g • x) i = x (g⁻¹ i)`. -/
theorem perm_smul_apply (g : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) (i : Fin 3) :
    (g • x) i = x (g⁻¹ i) :=
  rfl

/-- For the symmetric group on three letters permuting the coordinates of `ℝ³`, the fixed
points of the whole group are the triples with three equal coordinates. -/
theorem range_incl_perm_top :
    Set.range (incl (⊤ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3 → ℝ))
      = Set.range fun c : ℝ => fun _ : Fin 3 => c := by
  ext x
  rw [mem_range_incl]
  constructor
  · intro hx
    refine ⟨x 0, funext fun i => ?_⟩
    have h := congrFun (hx (Equiv.swap 0 i) trivial) i
    rw [perm_smul_apply, Equiv.swap_inv, Equiv.swap_apply_right] at h
    exact h
  · rintro ⟨c, rfl⟩ g _
    rfl

/-- The fixed points of the whole symmetric group on `ℝ³` form a line: the space is
homeomorphic to `ℝ`. -/
theorem nonempty_homeomorph_perm_top :
    Nonempty (fixedPointSubspace (⊤ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3 → ℝ) ≃ₜ ℝ) :=
  ⟨{  toFun := fun p => incl _ _ p 0
      invFun := fun c =>
        (⟨fun _ => c, fun _ _ => rfl⟩ :
          {x : Fin 3 → ℝ // ∀ h ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))), h • x = x})
      left_inv := fun p => by
        apply incl_injective
        obtain ⟨c, hc⟩ := (range_incl_perm_top ▸ Set.mem_range_self p :
          incl _ _ p ∈ Set.range fun c : ℝ => fun _ : Fin 3 => c)
        rw [← hc]
        exact congrArg (fun (a : ℝ) (_ : Fin 3) => a) (congrFun hc.symm 0)
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_apply 0).comp (isEmbedding_incl _ _).continuous
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ => continuous_id) _ }⟩

/-- The fixed points on `ℝ³` of the transposition of the first two letters are the triples
whose first two coordinates agree. -/
theorem range_incl_zpowers_swap :
    Set.range (incl (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) (Fin 3 → ℝ))
      = {x | x 0 = x 1} := by
  ext x
  rw [mem_range_incl]
  change _ ↔ x 0 = x 1
  constructor
  · intro hx
    have h := congrFun (hx (Equiv.swap 0 1) (Subgroup.mem_zpowers _)) 0
    rw [perm_smul_apply, Equiv.swap_inv, Equiv.swap_apply_left] at h
    exact h.symm
  · intro hx h hh
    have hs : Equiv.swap (0 : Fin 3) 1 ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) x := by
      rw [MulAction.mem_stabilizer_iff]
      funext i
      rw [perm_smul_apply, Equiv.swap_inv]
      fin_cases i
      · simpa using hx.symm
      · simpa using hx
      · rfl
    exact MulAction.mem_stabilizer_iff.1 ((Subgroup.zpowers_le.2 hs) hh)

/-- The triple `(1, 2, 3)` is not fixed by the transposition of the first two letters. -/
theorem not_mem_range_incl_zpowers_swap :
    (![1, 2, 3] : Fin 3 → ℝ) ∉
      Set.range (incl (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) (Fin 3 → ℝ)) := by
  rw [range_incl_zpowers_swap]
  simp

end Permutation

/-- The circle group rotating the complex plane fixes only the origin. -/
theorem range_incl_circle : Set.range (incl (⊤ : Subgroup Circle) ℂ) = {0} := by
  ext x
  rw [mem_range_incl, Set.mem_singleton_iff]
  constructor
  · intro hx
    have h := hx (Circle.exp Real.pi) trivial
    rw [Circle.smul_def, Circle.coe_exp, Complex.exp_pi_mul_I, neg_smul, one_smul] at h
    exact self_eq_neg.1 h.symm
  · rintro rfl h _
    exact smul_zero h

/-- The fixed-point subspace of the circle group rotating the complex plane has exactly one
point. -/
theorem card_circle : Nat.card (fixedPointSubspace (⊤ : Subgroup Circle) ℂ) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun p q => incl_injective _ _ ?_⟩, ⟨(⟨0, fun h _ => smul_zero h⟩ :
    {x : ℂ // ∀ h ∈ (⊤ : Subgroup Circle), h • x = x})⟩⟩
  have hp : incl _ _ p ∈ ({0} : Set ℂ) := range_incl_circle ▸ Set.mem_range_self p
  have hq : incl _ _ q ∈ ({0} : Set ℂ) := range_incl_circle ▸ Set.mem_range_self q
  rw [Set.mem_singleton_iff] at hp hq
  rw [hp, hq]

end MulAction.fixedPointSubspace
