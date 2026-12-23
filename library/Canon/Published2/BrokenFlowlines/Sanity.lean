import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.Links2.LinkFloer.SphereRigid
import Canon.Published2.BrokenFlowlines
import Canon.Published2.IndexOneDisks.Sanity

/-!
# Tests for broken flow-lines

Each pair of consecutive disks is a broken flow-line in one class, so their number modulo two is the
coefficient of the square of the differential; the class has Maslov index two; two great circles of
the sphere have a broken flow-line, which leaves a point and comes back to it; and a meridian and a
longitude of the torus have none.
-/

namespace Published2.BrokenFlowlines.Sanity

open scoped Manifold
open HeegaardFloer IndexOneDisks IndexOneDisks.Sanity

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {a b : Fin d → Set S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {w : Fin l → S}

/-- **All classes.** Two consecutive disks form a broken flow-line in exactly one class. -/
noncomputable def sigmaEquiv (x z : SymmetricProductSpace S d) :
    (Σ φ : WhitneyClass (torus a) (torus b) x z, BrokenFlowlines a b J w φ) ≃
      Σ y : ↥(torus a ∩ torus b), DisksOver a b J w x y 0 × DisksOver a b J w y z 0 where
  toFun p := ⟨p.2.1, p.2.2.1⟩
  invFun p := ⟨FloerAnalysis.juxtapose p.2.1.1.1 p.2.2.1.1, p.1, p.2, rfl⟩
  left_inv := by
    rintro ⟨φ, y, p, rfl⟩
    rfl
  right_inv _ := rfl

/-- **The square of the differential.** If finitely many disks of index one leave each generator,
then the constant coefficient of `z` in `∂⁻ ∂⁻ x` is the number modulo two of the broken flow-lines
from `x` to `z`.  Without basepoints this is the whole coefficient. -/
theorem constantCoeff_minusDifferential_minusDifferential
    [∀ x : ↥(torus a ∩ torus b), Finite (Σ y : ↥(torus a ∩ torus b), Disks a b J x.1 y.1)]
    (x z : ↥(torus a ∩ torus b)) :
    MvPolynomial.constantCoeff
        (minusDifferential a b w J (minusDifferential a b w J (Finsupp.single x 1)) z) =
      (Nat.card (Σ φ : WhitneyClass (torus a) (torus b) x.1 z.1, BrokenFlowlines a b J w φ) :
        ZMod 2) := by
  classical
  have hfin (x y : ↥(torus a ∩ torus b)) : Finite (DisksOver a b J w x.1 y.1 0) :=
    Finite.of_injective (fun p => (⟨y, toDisks p⟩ :
      Σ y : ↥(torus a ∩ torus b), Disks a b J x.1 y.1)) fun p q h =>
        toDisks_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  have hcoeff (x y : ↥(torus a ∩ torus b)) :
      MvPolynomial.constantCoeff (minusDifferential a b w J (Finsupp.single x 1) y) =
        (Nat.card (DisksOver a b J w x.1 y.1 0) : ZMod 2) :=
    coeff_minusDifferential x y 0
  have hsupp : {y : ↥(torus a ∩ torus b) | Nonempty (DisksOver a b J w x.1 y.1 0)}.Finite :=
    (Set.finite_range (Sigma.fst :
      (Σ y : ↥(torus a ∩ torus b), Disks a b J x.1 y.1) → _)).subset
        fun y ⟨p⟩ => ⟨⟨y, toDisks p⟩, rfl⟩
  have hsigma : Finite (Σ y : ↥(torus a ∩ torus b),
      DisksOver a b J w x.1 y.1 0 × DisksOver a b J w y.1 z.1 0) := by
    have := hsupp.to_subtype
    exact Finite.of_injective (β := Σ y : {y : ↥(torus a ∩ torus b) |
      Nonempty (DisksOver a b J w x.1 y.1 0)},
        DisksOver a b J w x.1 y.1.1 0 × DisksOver a b J w y.1.1 z.1 0)
      (fun p => ⟨⟨p.1, ⟨p.2.1⟩⟩, p.2⟩) fun p q h => by
        obtain ⟨y, p⟩ := p
        obtain ⟨y', q⟩ := q
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
        obtain rfl : y = y' := congrArg Subtype.val h1
        exact congrArg _ (eq_of_heq h2)
  rw [Nat.card_congr (sigmaEquiv x.1 z.1), natCard_sigma_eq_finsum]
  have hlin (f : ↥(torus a ∩ torus b) →₀ MvPolynomial (Fin l) (ZMod 2)) :
      MvPolynomial.constantCoeff (minusDifferential a b w J f z) =
        f.sum fun y r => MvPolynomial.constantCoeff r *
          MvPolynomial.constantCoeff (minusDifferential a b w J (Finsupp.single y 1) z) := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Finsupp.add_apply, map_add, hf, hg, Finsupp.sum_add_index']
      · simp
      · intro y r s
        rw [map_add, add_mul]
    | single y r =>
      rw [Finsupp.sum_single_index (by simp), ← map_mul, ← smul_eq_mul r, ← Finsupp.smul_apply,
        ← map_smul, Finsupp.smul_single_one]
  have hzero {y : ↥(torus a ∩ torus b)}
      (h : Nat.card (DisksOver a b J w x.1 y.1 0 × DisksOver a b J w y.1 z.1 0) ≠ 0) :
      Nonempty (DisksOver a b J w x.1 y.1 0) := by
    by_contra h'
    rw [not_nonempty_iff] at h'
    exact h Nat.card_of_isEmpty
  rw [hlin, Finsupp.sum, ← finsum_eq_sum_of_support_subset]
  · refine Eq.trans (finsum_congr fun y => ?_)
      ((Nat.castAddMonoidHom (ZMod 2)).map_finsum (hsupp.subset fun y hy => hzero hy)).symm
    rw [hcoeff, hcoeff, Nat.coe_castAddMonoidHom, Nat.card_prod, Nat.cast_mul]
  · intro y hy
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hy (by simp [h])

/-- There is no broken flow-line when no disk has Maslov index one. -/
theorem isEmpty_brokenFlowlines [∀ x y : ↥(torus a ∩ torus b), IsEmpty (Disks a b J x.1 y.1)]
    (x z : ↥(torus a ∩ torus b)) (φ : WhitneyClass (torus a) (torus b) x.1 z.1) :
    IsEmpty (BrokenFlowlines a b J w φ) :=
  ⟨fun p => IsEmpty.false (α := Disks a b J x.1 p.1.1) (toDisks p.2.1.1)⟩

/-- The class of a broken flow-line has multiplicity zero at the basepoints, when these lie off the
curves. -/
theorem isWFree (hw : ∀ i, w i ∈ FloerAnalysis.offCurves a b) {x z : ↥(torus a ∩ torus b)}
    {φ : WhitneyClass (torus a) (torus b) x.1 z.1} (p : BrokenFlowlines a b J w φ) :
    FloerAnalysis.IsWFree a b w φ := by
  obtain ⟨y, ⟨p, q⟩, rfl⟩ := p
  exact ((FloerAnalysis.isWFree_juxtapose_iff hw x.2 y.2 z.2 p.1.1 q.1.1).1
    (isIndexOneOver_zero_iff.1 p.1.2).2).2 (isIndexOneOver_zero_iff.1 q.1.2).2

end General

/-- **Index two.** Broken flow-lines of a pointed Heegaard diagram lie in classes of Maslov index
two. -/
theorem isMaslovIndex_iff (D : FloerAnalysis.PointedDiagram) {l : ℕ} {w : Fin l → D.Surface}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x} {x z : D.Generator}
    {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 z.1}
    (p : BrokenFlowlines (Set.range ∘ D.lower) (Set.range ∘ D.upper) J w φ) (μ : ℤ) :
    IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ ↔ μ = 2 := by
  obtain ⟨y, ⟨p, q⟩, rfl⟩ := p
  exact FloerAnalysis.isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    x.2 y.2 z.2 ((p.1.2.1 1).2 rfl) ((q.1.2.1 1).2 rfl) μ

/-- A meridian and a longitude of the torus have no broken flow-line. -/
theorem isEmpty_meridian_longitude (c c' : Circle) {l : ℕ} (w : Fin l → AngleTorus)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
    (x z : ↥(torus (TorusModel.meridian c) ∩ torus (TorusModel.longitude c')))
    (φ : WhitneyClass (torus (TorusModel.meridian c)) (torus (TorusModel.longitude c')) x.1 z.1) :
    IsEmpty (BrokenFlowlines (TorusModel.meridian c) (TorusModel.longitude c') J w φ) := by
  have (x y : ↥(torus (TorusModel.meridian c) ∩ torus (TorusModel.longitude c'))) :=
    isEmpty_disks_meridian_longitude c c' x y J
  exact isEmpty_brokenFlowlines x z φ

section Sphere

open FloerAnalysis.SpherePair SphereMaslov Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- **There and back.** Two great circles of the sphere have a broken flow-line from a common point
to itself: a bigon to the other common point and a bigon back. -/
theorem nonempty_greatCircles (w : Fin 0 → OnePoint ℂ) :
    Nonempty (Σ φ : WhitneyClass (torus realCircle) (torus unitCircle)
      (SymmetricProductSpace.mk (pt 1)) (SymmetricProductSpace.mk (pt 1)),
        BrokenFlowlines realCircle unitCircle
          (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1)) w φ) := by
  obtain ⟨φ, hφ, -, u, hu⟩ := LinkFloer.Sphere.exists_rigid_bigon rfl rfl 1 rfl rfl
  obtain ⟨ψ, hψ, -, v, hv⟩ := LinkFloer.Sphere.exists_rigid_bigon rfl rfl 0 rfl
    (congrArg pt (neg_neg 1).symm)
  have hy := (congrArg₂ (fun a b : Fin 1 → Set (OnePoint ℂ) => minusPoint ∈ torus a ∩ torus b)
    curves_eq.1 curves_eq.2).mp minus.2
  exact ⟨FloerAnalysis.juxtapose φ ψ, ⟨_, hy⟩,
    (⟨⟨φ, hφ, fun i => i.elim0⟩, u, hu.ge rfl⟩, ⟨⟨ψ, hψ, fun i => i.elim0⟩, v, hv.ge rfl⟩), rfl⟩

end Sphere

end Published2.BrokenFlowlines.Sanity
