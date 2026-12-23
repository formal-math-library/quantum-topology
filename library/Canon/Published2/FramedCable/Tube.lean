/-
Cables of a link framed by a tubular neighbourhood.
-/
import Canon.Knot.Tube
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Cables of a framed link

A tubular neighbourhood of a link frames it: the solid torus around a component is the product of
the component and a disc.  In the `(a₁, …, aₙ)`-cable of the framed link the `i`-th component is
replaced by `aᵢ` parallel copies, and the copies are framed by the same product structure.

## Main definitions

* `Published2.FramedCable.Discs k`: `k` disjoint parametrised discs in the plane.
* `Published2.FramedCable.cable T D`: the cable with `a i` copies of the `i`-th component, together
  with its tube.
-/

open scoped Manifold ContDiff

namespace Published2.FramedCable

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- `k` **disjoint discs in the plane**, each with a parametrisation by an open disc, which is taken
in the form of the plane `ℂ`: the `j`-th disc is the image of the smooth embedding `toFun j`, which
preserves the orientation.

Original citation: Rolfsen, Knots and Links.
See more: standard notion (Kallel, Configuration spaces of points: a user's guide, arXiv:2407.11092, Section
2.4.1 (little disks))
Convention: an open disc is diffeomorphic to the plane, and the plane is the domain that tubes have; the discs are open and need not be round or bounded. -/
structure Discs (k : ℕ) where
  /-- The parametrisation of the `j`-th disc. -/
  toFun : Fin k → ℂ → ℂ
  /-- The parametrisations are smooth. -/
  contDiff (j : Fin k) : ContDiff ℝ ∞ (toFun j)
  /-- Their differentials are invertible and preserve the orientation. -/
  det_pos (j : Fin k) (z : ℂ) : 0 < (fderiv ℝ (toFun j) z).det
  /-- Each of them is injective, and different discs are disjoint. -/
  injective {i j : Fin k} {z z' : ℂ} (h : toFun i z = toFun j z') : i = j ∧ z = z'

/-- The **`(a₁, …, aₙ)`-cable** of the link `L` framed by the tube `T`, as a framed link: the `i`-th
component is replaced by `a i` parallel copies.  They are directed like the component and stand in
disjoint discs `D i` in its normal disc.  The solid torus around a copy is the product of the
smaller disc and the component, so that the copies are framed like `L`.

See more: standard textbooks
See more: bullock-frohman-kania-bartoszynska-understanding p.11
Convention: a framing is the product structure of a tube, whose solid torus is parametrised by the unit disc of the plane `ℂ`; the copies stand at the centres of the discs, the images of `0`, and are numbered component by component. -/
def cable (T : Knot.Tube L) {a : Fin n → ℕ} (D : ∀ i, Discs (a i)) :
    Σ L' : Knot.Link (𝓡 3) M (∑ i, a i), Knot.Tube L' where
  fst.isManifold := L.isManifold
  fst.t2Space := L.t2Space
  fst.toFun c t := T (finSigmaFinEquiv.symm c).1 (t, (D _).toFun (finSigmaFinEquiv.symm c).2 0)
  fst.contMDiff' _ := Knot.Tube.contMDiff_comp_curve (T.contMDiff _) contDiff_id contDiff_const
  fst.periodic' _ t := T.periodic _ t _
  fst.mfderiv_ne_zero' _ t :=
    Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff _) (hasDerivAt_id t) (hasDerivAt_const t _)
      (Or.inl one_ne_zero) (T.mfderiv_injective _ _)
  fst.injective' c d s t h := by
    obtain ⟨c, rfl⟩ := finSigmaFinEquiv.surjective c
    obtain ⟨d, rfl⟩ := finSigmaFinEquiv.surjective d
    obtain ⟨i, j⟩ := c
    obtain ⟨i', j'⟩ := d
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    obtain ⟨rfl, h₂, h₃⟩ := T.injective h
    obtain ⟨rfl, -⟩ := (D i).injective h₂
    exact ⟨rfl, h₃⟩
  snd.toFun c p := T (finSigmaFinEquiv.symm c).1
    (p.1, (D _).toFun (finSigmaFinEquiv.symm c).2 p.2)
  snd.contMDiff' _ := (T.contMDiff _).comp
    (contMDiff_fst.prodMk (((D _).contDiff _).contMDiff.comp contMDiff_snd))
  snd.periodic' _ t _ := T.periodic _ t _
  snd.mfderiv_injective' c p := by
    generalize finSigmaFinEquiv.symm c = c
    have hf : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((D c.1).toFun c.2) :=
      ((D c.1).contDiff c.2).contMDiff.mdifferentiable (by simp)
    have h : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
        (T c.1 ∘ Prod.map id ((D c.1).toFun c.2)) p = _ :=
      mfderiv_comp p ((T.contMDiff c.1).mdifferentiable (by simp) _)
        (mdifferentiableAt_id.prodMap (hf p.2))
    refine (congrArg Function.Injective (congrArg DFunLike.coe h)).mpr ?_
    rw [mfderiv_prodMap mdifferentiableAt_id (hf p.2), mfderiv_id, mfderiv_eq_fderiv]
    refine (T.mfderiv_injective c.1 _).comp (Function.injective_id.prodMap ?_)
    exact LinearMap.ker_eq_bot.1 (not_not.1 fun hk ↦
      ((D c.1).det_pos c.2 p.2).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk))
  snd.injective' c d s t z z' h := by
    obtain ⟨c, rfl⟩ := finSigmaFinEquiv.surjective c
    obtain ⟨d, rfl⟩ := finSigmaFinEquiv.surjective d
    obtain ⟨i, j⟩ := c
    obtain ⟨i', j'⟩ := d
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    obtain ⟨rfl, h₂, h₃⟩ := T.injective h
    obtain ⟨rfl, rfl⟩ := (D i).injective h₂
    exact ⟨rfl, rfl, h₃⟩
  snd.core' _ _ := rfl

end Published2.FramedCable
