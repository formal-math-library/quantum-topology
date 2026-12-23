import Canon.Published2.Coxeter.BasicConstruction
import Canon.Published2.Coxeter.ParabolicSubgroup.Sanity
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Tests for the extended action on the basic construction of a Coxeter group

* The chambers `wX` and `wsX` meet exactly in the mirror `X_s`.
* The extended group moves the chambers and their points. On the Coxeter group its action is that of
  the basic construction, and the reflection `s` fixes just the mirror `X_s` of the chamber `X`.
* Example: the permutations of the coordinates of a sector, which has the coordinate hyperplanes as
  mirrors, act on it together with the Coxeter group without braid relations.
-/

namespace Published2.Coxeter.BasicConstructionSanity

open Published3 ParabolicSubgroupSanity
open scoped Pointwise

variable {S X W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
  (mirror : S → Set X)

/-- The chambers `wX` and `vX` are glued at `x` exactly when `w⁻¹v` lies in the parabolic subgroup
of the mirrors through `x`. -/
theorem mk_eq_mk_iff {w v : W} {x y : X} :
    BasicConstruction.mk cs.simple mirror w x = BasicConstruction.mk cs.simple mirror v y ↔
      x = y ∧ w⁻¹ * v ∈ parabolicSubgroup cs {s | x ∈ mirror s} :=
  Quotient.eq (r := basicConstructionSetoid cs.simple mirror)

/-- **Neighbouring chambers.**  The chambers `wX` and `wsX` are glued along the mirror `X_s`. -/
theorem mk_mul_simple_eq_iff {w : W} {s : S} {x : X} :
    BasicConstruction.mk cs.simple mirror (w * cs.simple s) x =
      BasicConstruction.mk cs.simple mirror w x ↔ x ∈ mirror s := by
  rw [eq_comm, mk_eq_mk_iff, inv_mul_cancel_left]
  simp [simple_mem_parabolicSubgroup_iff]

variable {G : Type*} [Group G] [MulAction G S] [MulAction G X] {φ : G →* MulAut W}
  [TopologicalSpace X] [ContinuousConstSMul G X] {mirror} {cs}
  (hφ : ∀ (g : G) (s : S), φ g (cs.simple s) = cs.simple (g • s))
  (hm : ∀ (g : G) (s : S), g • mirror s = mirror (g • s))

/-- The element `(v, g)` moves the point `x` of the chamber `wX` to the point `gx` of the chamber
`v g(w) X`. -/
theorem extendedAction_mk (a : W ⋊[φ] G) (w : W) (x : X) :
    extendedAction hφ hm a (BasicConstruction.mk cs.simple mirror w x) =
      BasicConstruction.mk cs.simple mirror (a.left * φ a.right w) (a.right • x) := rfl

/-- On the Coxeter group the extended action is the action of the basic construction. -/
theorem extendedAction_inl (w : W) :
    extendedAction hφ hm (SemidirectProduct.inl w) =
      BasicConstruction.action cs.simple mirror w := by
  ext ⟨v, x⟩
  refine (extendedAction_mk hφ hm _ v x).trans ?_
  rw [SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, one_smul]
  rfl

/-- The reflection `s` fixes the points of the mirror `X_s` of the chamber `X` and no others. -/
theorem extendedAction_simple_mk_iff (s : S) (x : X) :
    extendedAction hφ hm (SemidirectProduct.inl (cs.simple s))
        (BasicConstruction.mk cs.simple mirror 1 x) =
      BasicConstruction.mk cs.simple mirror 1 x ↔ x ∈ mirror s := by
  rw [← mk_mul_simple_eq_iff cs mirror (w := 1)]
  simp [extendedAction_mk]

/-- The Coxeter matrix without braid relations: the generators generate a free product of groups of
order two. -/
private def freeMatrix (S : Type*) [DecidableEq S] : CoxeterMatrix S where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := Matrix.IsSymm.ext fun i j => by simp [eq_comm]
  diagonal i := by simp
  off_diagonal i j h := by simp [h]

/-- The permutations of the generators act on a free product of groups of order two. -/
private theorem exists_permAction (S : Type*) [DecidableEq S] :
    ∃ φ : Equiv.Perm S →* MulAut (freeMatrix S).Group, ∀ g s,
      φ g ((freeMatrix S).toCoxeterSystem.simple s) =
        (freeMatrix S).toCoxeterSystem.simple (g s) := by
  set cs := (freeMatrix S).toCoxeterSystem
  have hl (g : Equiv.Perm S) : (freeMatrix S).IsLiftable fun s => cs.simple (g s) := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · simp
    · exact (congrArg _ (if_neg h : freeMatrix S i j = 0)).trans (pow_zero _)
  let F (g : Equiv.Perm S) : (freeMatrix S).Group →* (freeMatrix S).Group := cs.lift ⟨_, hl g⟩
  have hF (g : Equiv.Perm S) (s : S) : F g (cs.simple s) = cs.simple (g s) :=
    cs.lift_apply_simple (hl g) s
  have h1 : F 1 = MonoidHom.id _ := cs.ext_simple fun s => hF 1 s
  have h2 (g h : Equiv.Perm S) : F (g * h) = (F g).comp (F h) := cs.ext_simple fun s => by
    rw [hF, MonoidHom.comp_apply, hF, hF]
    rfl
  refine ⟨MonoidHom.mk' (fun g => MonoidHom.toMulEquiv (F g) (F g⁻¹)
    (by rw [← h2, inv_mul_cancel, h1]) (by rw [← h2, mul_inv_cancel, h1])) fun g h => ?_, hF⟩
  exact MulEquiv.ext fun w => DFunLike.congr_fun (h2 g h) w

section Sector

open scoped NNReal

attribute [local instance] arrowAction

/-- The permutations of the coordinates of a sector are continuous. -/
private theorem continuousConstSMul_sector (S : Type*) :
    ContinuousConstSMul (Equiv.Perm S) (S → ℝ≥0) :=
  ⟨fun g => continuous_pi fun s => continuous_apply (g⁻¹ • s)⟩

attribute [local instance] continuousConstSMul_sector

/-- **A sector with permuted coordinates.**  The permutations of a set `S` act on the sector of the
points `x` with coordinates `x s ≥ 0`, whose mirrors are the sets `x s = 0`, and on the free product
of groups of order two. In the extended action a permutation `g` takes the point `x` of the chamber
`X` to the point with the permuted coordinates. -/
theorem exists_extendedAction_sector (S : Type*) [DecidableEq S] :
    ∃ (φ : Equiv.Perm S →* MulAut (freeMatrix S).Group)
      (hφ : ∀ (g : Equiv.Perm S) (s : S), φ g ((freeMatrix S).toCoxeterSystem.simple s) =
        (freeMatrix S).toCoxeterSystem.simple (g • s))
      (hm : ∀ (g : Equiv.Perm S) (s : S),
        g • {x : S → ℝ≥0 | x s = 0} = {x : S → ℝ≥0 | x (g • s) = 0}),
      ∀ g x, extendedAction hφ hm (SemidirectProduct.inr g) (BasicConstruction.mk _ _ 1 x) =
        BasicConstruction.mk _ _ 1 fun s => x (g⁻¹ s) := by
  obtain ⟨φ, hφ⟩ := exists_permAction S
  refine ⟨φ, hφ, fun g s => ?_, fun g x => ?_⟩
  · ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change x (g⁻¹⁻¹ • s) = 0 ↔ _
    rw [inv_inv]
    rfl
  · refine (extendedAction_mk hφ _ _ _ _).trans ?_
    rw [SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, one_mul]
    rfl

end Sector

end Published2.Coxeter.BasicConstructionSanity
