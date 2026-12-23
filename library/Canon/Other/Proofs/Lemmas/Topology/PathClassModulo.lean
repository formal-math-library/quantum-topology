import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.UnitInterval

/-!
# Classes of paths in the fundamental group

With a path chosen from the base point to every point, a path gives an element of the fundamental
group at the base point: go to its start, along it and back from its end. With concatenation as
product, that is in the opposite of Mathlib's fundamental group, this is multiplicative. A set is
killed by a subgroup when the loops in it give elements of the subgroup.
-/

noncomputable section

open scoped unitInterval

namespace Canon

open Path.Homotopic.Quotient (mk trans_assoc symm_trans refl_trans)

variable {X : Type*} [TopologicalSpace X] {x₀ : X} (p : ∀ a, Path x₀ a) {a b c : X}

/-- The element of the fundamental group of a path, given paths from the base point. -/
def basedClass (α : Path a b) : (FundamentalGroup X x₀)ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath (mk (((p a).trans α).trans (p b).symm)))

/-- The element depends on the homotopy class of the path only. -/
theorem basedClass_congr {α β : Path a b} (h : α.Homotopic β) :
    basedClass p α = basedClass p β := by
  have : mk α = mk β := Path.Homotopic.Quotient.eq.2 h
  simp only [basedClass, Path.Homotopic.Quotient.mk_trans, this]

/-- Concatenation becomes the product. -/
theorem basedClass_trans (α : Path a b) (β : Path b c) :
    basedClass p (α.trans β) = basedClass p α * basedClass p β := by
  rw [basedClass, basedClass, basedClass, ← MulOpposite.op_mul, FundamentalGroup.mul_def]
  refine congrArg MulOpposite.op ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, trans_assoc]
  rw [← trans_assoc (Path.Homotopic.Quotient.symm (mk (p b))), symm_trans,
    refl_trans]

/-- The constant path gives the unit. -/
@[simp]
theorem basedClass_refl (a : X) : basedClass p (Path.refl a) = 1 := by
  refine mul_eq_left.1 (?_ : basedClass p (Path.refl a) * _ = basedClass p (Path.refl a))
  rw [← basedClass_trans]
  exact basedClass_congr p (Path.Homotopic.trans_refl _)

/-- The reverse path gives the inverse. -/
theorem basedClass_symm (α : Path a b) : basedClass p α.symm = (basedClass p α)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← basedClass_trans, basedClass_congr p (Path.Homotopic.trans_symm α), basedClass_refl]

/-- Renaming the ends does nothing. -/
theorem basedClass_cast (α : Path a b) {a' b' : X} (ha : a' = a) (hb : b' = b) :
    basedClass p (α.cast ha hb) = basedClass p α := by
  subst ha hb
  rfl

/-- Paths with the same values give the same element, whatever their ends are called. -/
theorem basedClass_eq_of_forall {a' b' : X} {α : Path a b} {β : Path a' b'}
    (h : ∀ t, α t = β t) : basedClass p α = basedClass p β := by
  obtain rfl : a = a' := by rw [← α.source, ← β.source, h]
  obtain rfl : b = b' := by rw [← α.target, ← β.target, h]
  rw [Path.ext (funext h)]

/-- A loop at the base point gives a conjugate of its own class. -/
theorem basedClass_loop (α : Path x₀ x₀) :
    basedClass p α = MulOpposite.op (FundamentalGroup.fromPath (mk (p x₀))) *
      MulOpposite.op (FundamentalGroup.fromPath (mk α)) *
      (MulOpposite.op (FundamentalGroup.fromPath (mk (p x₀))))⁻¹ := by
  simp only [basedClass, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rfl

/-- In a path connected space the paths from the base point may start with the constant one. -/
theorem exists_basePaths [PathConnectedSpace X] (x₀ : X) :
    ∃ p : ∀ a, Path x₀ a, p x₀ = Path.refl x₀ := by
  classical
  exact ⟨fun a => if h : a = x₀ then (Path.refl x₀).cast rfl h else PathConnectedSpace.somePath x₀
    a,
    by simp⟩

/-- The two ways round a square give the same element. -/
theorem basedClass_square (G : C(I × I, X)) {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : X} {α : Path a₁ b₁}
    {β : Path a₂ b₂} {γ : Path a₃ b₃} {δ : Path a₄ b₄} (hα : ∀ t, α t = G (t, 0)) (hβ : ∀ t,
      β t = G (1, t))
    (hγ : ∀ t, γ t = G (0, t)) (hδ : ∀ t, δ t = G (t, 1)) :
    basedClass p α * basedClass p β = basedClass p γ * basedClass p δ := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let α' : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let β' : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  let γ' : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let δ' : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  have h := basedClass_congr p
    ((SimplyConnectedSpace.paths_homotopic (α'.trans β') (γ'.trans δ')).map G)
  rw [Path.map_trans, Path.map_trans, basedClass_trans, basedClass_trans] at h
  rw [basedClass_eq_of_forall p (β := α'.map G.continuous) hα,
    basedClass_eq_of_forall p (β := β'.map G.continuous) hβ,
    basedClass_eq_of_forall p (β := γ'.map G.continuous) hγ,
    basedClass_eq_of_forall p (β := δ'.map G.continuous) hδ]
  exact h

variable (N : Subgroup (FundamentalGroup X x₀)ᵐᵒᵖ)

/-- All loops in `U` give elements of `N`. -/
def KillsLoops (U : Set X) : Prop :=
  ∀ ⦃a : X⦄ (α : Path a a), Set.range α ⊆ U → basedClass p α ∈ N

variable {p N} in
/-- A smaller set is killed as well. -/
theorem KillsLoops.mono {U V : Set X} (h : KillsLoops p N V) (hUV : U ⊆ V) : KillsLoops p N U :=
  fun _ α hα => h α (hα.trans hUV)

end Canon
