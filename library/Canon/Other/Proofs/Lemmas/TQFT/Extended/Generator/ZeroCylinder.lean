import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.ZeroSet
import Mathlib.LinearAlgebra.Pi

/-!
# Cylinders on regular zero sets

A basis of a space extended by the unit vector of a line in front gives a basis of the product with
the line. For these the cylinder on a signed zero set is the signed zero set of the same function
read on the product.

## Main definitions

* `Bord2.lineBasis b`: the basis of `ℝ × E` given by a basis `b` of `E`.
-/

open Set Filter Topology Module
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
  {b : Basis (Fin (d + 1)) ℝ E}

/-- The basis of `ℝ × E` whose first vector is the unit vector of the line, followed by `b`. -/
def lineBasis (b : Basis (Fin (d + 1)) ℝ E) : Basis (Fin (d + 2)) ℝ (ℝ × E) :=
  .ofEquivFun (((LinearEquiv.refl ℝ ℝ).prodCongr b.equivFun).trans
    (Fin.consLinearEquiv ℝ fun _ ↦ ℝ))

theorem lineBasis_repr (b : Basis (Fin (d + 1)) ℝ E) (x : ℝ × E) :
    ⇑((lineBasis b).repr x) = Fin.cons x.1 (b.repr x.2) := by
  funext i
  simp [lineBasis, Fin.consLinearEquiv, Fin.consEquiv]

theorem lineBasis_zero (b : Basis (Fin (d + 1)) ℝ E) : lineBasis b 0 = (1, 0) := by
  refine (lineBasis b).repr.injective (DFunLike.coe_injective ?_)
  rw [Basis.repr_self, lineBasis_repr]
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

theorem lineBasis_succ (b : Basis (Fin (d + 1)) ℝ E) (i : Fin (d + 1)) :
    lineBasis b i.succ = (0, b i) := by
  refine (lineBasis b).repr.injective (DFunLike.coe_injective ?_)
  rw [Basis.repr_self, lineBasis_repr]
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k <;>
    simp [Finsupp.single_apply, Fin.succ_ne_zero, Fin.succ_inj]

/-- The unit vector of the line in front of a family leaves its determinant as it is. -/
theorem det_lineBasis_cons (b : Basis (Fin (d + 1)) ℝ E) (u : Fin (d + 1) → E) :
    (lineBasis b).det (Fin.cons ((1 : ℝ), (0 : E)) fun i ↦ (0, u i)) = b.det u := by
  have h := congrArg (fun f ↦ f u)
    ((((lineBasis b).det.curryLeft ((1 : ℝ), (0 : E))).compLinearMap
      (LinearMap.inr ℝ ℝ E)).eq_smul_basis_det b)
  simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at h
  have hb : (lineBasis b).det (Fin.cons ((1 : ℝ), (0 : E)) fun i ↦ (0, b i)) = 1 := by
    refine (congrArg (lineBasis b).det (funext fun i ↦ ?_)).trans (Basis.det_self _)
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [lineBasis_zero, lineBasis_succ]
  refine h.trans ?_
  rw [show (lineBasis b).det.curryLeft ((1 : ℝ), (0 : E)) (fun i ↦ LinearMap.inr ℝ ℝ E (b i)) = 1
    from hb, one_mul]

/-- The volume of the frame of a cylinder is that of the frame of its base. -/
theorem normalDet_cylinderFrame (b : Basis (Fin (d + 1)) ℝ E) (n : E) (v : Fin d → E) :
    normalDet (lineBasis b) ((0 : ℝ), n) (cylinderFrame v) = normalDet b n v := by
  have hswap : (Fin.cons ((0 : ℝ), n) (cylinderFrame v) : Fin (d + 2) → ℝ × E) =
      (Fin.cons ((1 : ℝ), (0 : E)) fun i ↦ ((0 : ℝ), (Fin.cons n v : Fin (d + 1) → E) i)) ∘
        Equiv.swap 0 1 := by
    funext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
    · simp
    · simp [cylinderFrame]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (by rw [← Fin.succ_zero_eq_one]; exact fun h ↦ Fin.succ_ne_zero k (Fin.succ_inj.1 h))]
      simp [cylinderFrame]
  have h01 : (0 : Fin (d + 2)) ≠ 1 := by simp
  simp only [normalDet, hswap, AlternatingMap.map_swap _ _ h01, det_lineBasis_cons, pow_succ]
  ring

variable {ε : Type*} [InvolutiveNeg ε] [FiniteDimensional ℝ E] {G : E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A regular function read on the product with a line is regular. -/
theorem IsRegularFunction.comp_snd (hG : IsRegularFunction G) :
    IsRegularFunction fun x : ℝ × E ↦ G x.2 := by
  refine ⟨hG.contDiff.comp contDiff_snd, fun x hx h0 ↦ hG.fderiv_ne_zero x.2 hx ?_⟩
  rw [HasFDerivAt.fderiv (f := fun x : ℝ × E ↦ G x.2)
    ((hG.contDiff.differentiable (by simp) x.2).hasFDerivAt.comp x hasFDerivAt_snd)] at h0
  exact ContinuousLinearMap.ext fun w ↦ by simpa using DFunLike.congr_fun h0 ((0 : ℝ), w)

/-- The cylinder on a signed zero set is the zero set of the function read on the product. -/
theorem zeroSet_comp_snd (hG : IsRegularFunction G) (a : ε) :
    zeroSet (lineBasis b) hG.comp_snd a = (zeroSet b hG a).cylinder := by
  refine SignedSubmanifold.eq_of_agreeOn_univ (SignedSubmanifold.agreeOn_of_hasSign isOpen_univ
    (fun q _ ↦ ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩) fun q _ hq ↦ ?_)
  obtain ⟨v, c, hv⟩ := (zeroSet b hG a).exists_hasSign (p := q.2) hq
  have hc := (zeroSet b hG a).hasSign_cylinderFrame hv q.1
  obtain ⟨hframe, n, hn, hsgn⟩ := hv
  refine ⟨cylinderFrame v, c, ⟨?_, ((0 : ℝ), n), ?_, ?_⟩, hc⟩
  · have hset : {x : ℝ × E | G x.2 = 0} = (univ : Set ℝ) ×ˢ {x | G x = 0} := by
      ext x
      simp
    rw [hset]
    exact hframe.cylinder q.1
  · rw [HasFDerivAt.fderiv (f := fun x : ℝ × E ↦ G x.2)
      ((hG.contDiff.differentiable (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd)]
    simpa using hn
  · rw [normalDet_cylinderFrame]
    exact hsgn

end Canon.Bord2
