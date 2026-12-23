import Canon.AlgebraicGeometry.Group.LatticeTorus
import Canon.Skein.Cluster.Ensemble.FeedLattice
import Canon.Skein.Cluster.Ensemble.Seed
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.ExteriorPower.Basic


noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Module

namespace ClusterAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I]

namespace Feed

def tildeX {K : Type*} [Field K] (i : Feed I) (X B : I → K) (a : I) : K :=
  X a * ∏ b, B b ^ i.ε a b

def toFeedLattice (i : Feed I) : FeedLattice I (I → ℤ) where
  basis := Pi.basisFun ℤ I
  d := i.d
  d_pos := i.d_pos
  form := LinearMap.mk₂ ℤ (fun v w => ∑ a, ∑ b, ((v a : ℚ) * w b) * (i.ε a b / i.d b))
    (fun _ _ _ => by simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by
      simp only [Pi.smul_apply, Int.cast_mul, mul_assoc, zsmul_eq_mul, Finset.mul_sum,
        Int.cast_id])
    (fun _ _ _ => by
      simp only [Pi.add_apply, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  form_skew v w := by
    simp only [LinearMap.mk₂_apply]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : (i.d a : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos a).ne'
    have hb : (i.d b : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos b).ne'
    have key : (i.ε a b : ℚ) / i.d b = -(i.ε b a : ℚ) / i.d a := by
      rw [div_eq_div_iff hb ha, neg_mul]; exact_mod_cast i.skew a b
    rw [key]; ring
  integral a b := ⟨i.ε a b, by
    have hb : (i.d b : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos b).ne'
    simp only [Pi.basisFun_apply, LinearMap.mk₂_apply, Pi.single_apply, Int.cast_ite, Int.cast_one,
      Int.cast_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    field_simp⟩

end Feed

namespace FeedLattice

section

variable {Λ : Type*} [AddCommGroup Λ] (L : FeedLattice I Λ)

def toFeed : Feed I where
  ε := Matrix.of fun i j => ⌊(L.d j : ℚ) * L.form (L.basis i) (L.basis j)⌋
  d := L.d
  d_pos := L.d_pos
  skew a b := by
    obtain ⟨m, hm⟩ := L.integral a b
    obtain ⟨n, hn⟩ := L.integral b a
    simp only [Matrix.of_apply, hm, hn, Int.floor_intCast]
    have h := L.form_skew (L.basis a) (L.basis b)
    have : ((m * L.d a : ℤ) : ℚ) = ((-(n * L.d b) : ℤ) : ℚ) := by
      push_cast; rw [← hm, ← hn, h]; ring
    exact_mod_cast this

def op : FeedLattice I Λ where
  basis := L.basis
  d := L.d
  d_pos := L.d_pos
  form := -L.form
  form_skew x y := by simp only [LinearMap.neg_apply, L.form_skew x y, neg_neg]
  integral i j := by
    obtain ⟨n, hn⟩ := L.integral i j
    exact ⟨-n, by simp only [LinearMap.neg_apply, mul_neg, Int.cast_neg, ← hn]⟩

def quasidual (i : I) : Λ →ₗ[ℤ] ℚ :=
  (L.d i : ℚ)⁻¹ • (Algebra.linearMap ℤ ℚ ∘ₗ L.basis.coord i)

def dualLattice : Submodule ℤ (Λ →ₗ[ℤ] ℚ) := Submodule.span ℤ (Set.range L.quasidual)

def quasidualBasis : Basis I ℤ L.dualLattice :=
  Basis.span <| linearIndependent_iff'.2 fun s g hg i hi => by
    have h := congrArg (fun φ : Λ →ₗ[ℤ] ℚ => φ (L.basis i)) hg
    have hd : L.d i ≠ 0 := (L.d_pos i).ne'
    simpa only [quasidual, LinearMap.coe_sum, LinearMap.coe_smul, LinearMap.coe_comp,
      zsmul_eq_mul, Algebra.mul_smul_comm, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
      Pi.intCast_apply, Function.comp_apply, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, Algebra.linearMap_apply, algebraMap_int_eq,
      MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero, smul_eq_mul,
      Finset.sum_ite_eq, hi, ↓reduceIte, LinearMap.zero_apply, mul_eq_zero, inv_eq_zero,
      Int.cast_eq_zero, hd, false_or] using h

abbrev DoubleLattice : Type _ := Λ × L.dualLattice

def doubleBasis : Basis (I ⊕ I) ℤ L.DoubleLattice := L.basis.prod L.quasidualBasis

def pStar : Λ →ₗ[ℤ] L.dualLattice :=
  L.form.codRestrict _ fun x => by
    have key : ∀ i, L.form (L.basis i) ∈ L.dualLattice := fun i => by
      have : L.form (L.basis i) = ∑ j, L.toFeed.ε i j • L.quasidual j := L.basis.ext fun k => by
        obtain ⟨n, hn⟩ := L.integral i k
        have hd : (L.d k : ℚ) ≠ 0 := by exact_mod_cast (L.d_pos k).ne'
        simp only [toFeed, Matrix.of_apply, quasidual, LinearMap.coe_sum, LinearMap.coe_smul,
          LinearMap.coe_comp, zsmul_eq_mul, Algebra.mul_smul_comm, Finset.sum_apply, Pi.smul_apply,
          Pi.mul_apply, Pi.intCast_apply, Function.comp_apply, Basis.coord_apply, Basis.repr_self,
          Finsupp.single_apply, Algebra.linearMap_apply, algebraMap_int_eq,
          MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero, smul_eq_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hn, Int.floor_intCast]
        rw [← hn]; field_simp
      rw [this]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hle : Submodule.span ℤ (Set.range L.basis) ≤ L.dualLattice.comap L.form :=
      Submodule.span_le.2 (Set.range_subset_iff.2 key)
    exact hle (by rw [L.basis.span_eq]; trivial)

def piStar : Λ × Λ →ₗ[ℤ] L.DoubleLattice :=
  (LinearMap.fst ℤ Λ Λ + LinearMap.snd ℤ Λ Λ).prod (L.pStar ∘ₗ LinearMap.snd ℤ Λ Λ)

def phiStar : L.DoubleLattice →ₗ[ℤ] L.dualLattice × L.dualLattice :=
  (L.pStar ∘ₗ LinearMap.fst ℤ _ _ - LinearMap.snd ℤ _ _).prod (LinearMap.snd ℤ _ _)

def iStar : L.DoubleLattice →ₗ[ℤ] L.DoubleLattice :=
  (LinearMap.fst ℤ _ _).prod (L.pStar ∘ₗ LinearMap.fst ℤ _ _ - LinearMap.snd ℤ _ _)

def jStar : L.DoubleLattice →ₗ[ℤ] Λ := LinearMap.fst ℤ _ _

def omegaStarX : ⋀[ℤ]^2 L.dualLattice :=
  ∑ i, ∑ j, max (L.d i * L.toFeed.ε i j) 0 •
    exteriorPower.ιMulti ℤ 2 ![L.quasidualBasis i, L.quasidualBasis j]

def omegaO : ⋀[ℤ]^2 (L.dualLattice × L.dualLattice) :=
  ∑ i, ∑ j, max (L.d i * L.toFeed.ε i j) 0 • exteriorPower.ιMulti ℤ 2
    ![LinearMap.inr ℤ _ _ (L.quasidualBasis i), LinearMap.inr ℤ _ _ (L.quasidualBasis j)]

def omegaD : ⋀[ℤ]^2 L.DoubleLattice :=
  -(∑ i, ∑ j, max (L.d i * L.toFeed.ε i j) 0 •
      exteriorPower.ιMulti ℤ 2 ![L.doubleBasis (.inr i), L.doubleBasis (.inr j)]) -
    ∑ i, L.d i • exteriorPower.ιMulti ℤ 2 ![L.doubleBasis (.inr i), L.doubleBasis (.inl i)]

def formD : L.DoubleLattice →ₗ[ℤ] L.DoubleLattice →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun a b => L.form a.1 b.1 + (b.2 : Λ →ₗ[ℤ] ℚ) a.1 - (a.2 : Λ →ₗ[ℤ] ℚ) b.1)
    (fun _ _ _ => by
      simp only [Prod.fst_add, map_add, LinearMap.add_apply, Prod.snd_add, Submodule.coe_add]
      ring)
    (fun _ _ _ => by
      simp only [Prod.smul_fst, map_smul, LinearMap.smul_apply, zsmul_eq_mul, Prod.smul_snd,
        SetLike.val_smul]
      ring)
    (fun _ _ _ => by
      simp only [Prod.fst_add, map_add, Prod.snd_add, Submodule.coe_add, LinearMap.add_apply]
      ring)
    (fun _ _ _ => by
      simp only [Prod.smul_fst, map_smul, zsmul_eq_mul, Prod.smul_snd, SetLike.val_smul,
        LinearMap.smul_apply]
      ring)

def mutationAut (k : I) : Λ ≃ₗ[ℤ] Λ :=
  let t := L.basis.constr ℤ fun i =>
    if i = k then -L.basis k else L.basis i + max (L.toFeed.ε i k) 0 • L.basis k
  LinearEquiv.ofInvolutive t fun x => LinearMap.congr_fun
    (show t ∘ₗ t = LinearMap.id from L.basis.ext fun i => by
      by_cases h : i = k
      · subst h
        simp only [LinearMap.comp_apply, LinearMap.id_apply, t, Basis.constr_basis, if_pos, map_neg,
          neg_neg]
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, t, Basis.constr_basis, if_neg h,
          if_pos, map_add, map_smul, smul_neg, add_neg_cancel_right]) x

def mutatedBasis (k : I) : Basis I ℤ Λ := L.basis.map (L.mutationAut k)

end

variable {Λ : Type} [AddCommGroup Λ] (L : FeedLattice I Λ)

def torusX (_L : FeedLattice I Λ) : Grp (Over (Spec (CommRingCat.of ℤ))) :=
  torusOfLattice Λ

def torusA : Grp (Over (Spec (CommRingCat.of ℤ))) :=
  torusOfLattice L.dualLattice

def torusD : Grp (Over (Spec (CommRingCat.of ℤ))) :=
  torusOfLattice L.DoubleLattice

end FeedLattice

end ClusterAlgebra

/-- The isomorphism of the tori of two lattices given by an isomorphism of the lattices, in the
opposite direction. -/
def AlgebraicGeometry.torusOfLattice.isoOfAddEquiv {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁]
    [AddCommGroup Λ₂] (e : Λ₁ ≃+ Λ₂) : torusOfLattice Λ₂ ≅ torusOfLattice Λ₁ :=
  (hopfSpec (CommRingCat.of ℤ)).mapIso (Iso.op
    { hom := CommHopfAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom ℤ e.toAddMonoidHom)
      inv := CommHopfAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom ℤ e.symm.toAddMonoidHom)
      hom_inv_id := by
        ext1
        refine (AddMonoidAlgebra.mapDomainBialgHom_comp _ _).symm.trans ?_
        rw [show e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id Λ₁ from by
          ext; simp]
        exact AddMonoidAlgebra.mapDomainBialgHom_id
      inv_hom_id := by
        ext1
        refine (AddMonoidAlgebra.mapDomainBialgHom_comp _ _).symm.trans ?_
        rw [show e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id Λ₂ from by
          ext; simp]
        exact AddMonoidAlgebra.mapDomainBialgHom_id })
