import Canon.Lemmas.TensorCat.SVec
import Canon.Published.TensorCategory.GradedToSVec
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests for graded vector spaces as representations of the group with two elements

The functor from the `ℤ/2`-graded vector spaces to the representations of `ℤ/2` is an equivalence of
categories. The parity involution of the image of a graded space is `1` on the even and `-1` on the
odd basis vectors, and the odd line goes to the fermion.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat groupCohomology

namespace Published.TensorCategory.GradedToSVecSanity

variable {ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ}

/-- The parity involution of the image of a graded space multiplies the coordinates of the even
basis vectors by `1` and those of the odd basis vectors by `-1`. -/
theorem parity_apply (X : VecG ℂ ω) (x : X.ι → ℂ) (i : X.ι) :
    (SVec.parity ((gradedToSVec ω).obj X)).hom.hom.hom x i =
      if X.deg i = 1 then x i else -x i := by
  change (VecG.zsign ℂ (1 * (X.deg i).toAdd) : ℂ) * x i = _
  rw [one_mul]
  rcases SVec.eq_one_or_eq_ofAdd_one (X.deg i) with h | h
  · rw [h, if_pos rfl, toAdd_one, VecG.zsign_zero, Units.val_one, one_mul]
  · rw [h, if_neg (by decide), toAdd_ofAdd, VecG.zsign_one, Units.val_neg, Units.val_one,
      neg_one_mul]

/-- The parity involution of the image of a graded space is `1` on the even and `-1` on the odd
basis vectors. -/
theorem parity_single (X : VecG ℂ ω) (i : X.ι) :
    (SVec.parity ((gradedToSVec ω).obj X)).hom.hom.hom (Pi.single i 1 : X.ι → ℂ) =
      if X.deg i = 1 then (Pi.single i 1 : X.ι → ℂ) else -Pi.single i 1 := by
  funext j
  refine (parity_apply X _ j).trans ?_
  by_cases hj : j = i
  · subst hj
    split_ifs <;> rfl
  · split_ifs <;> simp [hj]

/-- The linear map of a morphism `f` sends the basis vector `i` to the row `i` of the matrix
of `f`. -/
theorem map_single {X Y : VecG ℂ ω} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    ((gradedToSVec ω).map f).hom.hom.hom (Pi.single i 1 : X.ι → ℂ) j = VecG.mat f i j := by
  change Matrix.vecMul (Pi.single i 1) (VecG.mat f) j = _
  rw [Matrix.single_one_vecMul]
  rfl

/-- The functor is faithful. -/
theorem faithful : (gradedToSVec ω).Faithful where
  map_injective h := VecG.hom_ext fun i j => by
    rw [← map_single, ← map_single, h]

/-- The functor is full. -/
theorem full : (gradedToSVec ω).Full where
  map_surjective {X Y} g := by
    let g' : (X.ι → ℂ) →ₗ[ℂ] (Y.ι → ℂ) := g.hom.hom.hom
    refine ⟨VecG.ofMat (fun i j => g' (Pi.single i 1) j) fun i j hij => ?_, ?_⟩
    · have h2 : g' ((SVec.parity ((gradedToSVec ω).obj X)).hom.hom.hom (Pi.single i 1)) j =
          (SVec.parity ((gradedToSVec ω).obj Y)).hom.hom.hom (g' (Pi.single i 1)) j :=
        congrFun (congrArg (fun φ => φ.hom.hom.hom (Pi.single i 1 : X.ι → ℂ))
          (SVec.parity_naturality g)) j
      rw [parity_single, parity_apply Y] at h2
      rcases SVec.eq_one_or_eq_ofAdd_one (X.deg i) with hi | hi <;>
        rcases SVec.eq_one_or_eq_ofAdd_one (Y.deg j) with hj | hj
      · exact absurd (hi.trans hj.symm) hij
      · rw [if_pos hi, if_neg (by rw [hj]; decide)] at h2
        exact self_eq_neg.1 h2
      · rw [if_neg (by rw [hi]; decide), if_pos hj, map_neg] at h2
        exact self_eq_neg.1 h2.symm
      · exact absurd (hi.trans hj.symm) hij
    · refine Action.Hom.ext (FGModuleCat.hom_ext ((Pi.basisFun ℂ X.ι).ext fun i => ?_))
      funext j
      rw [Pi.basisFun_apply]
      exact map_single _ i j

/-- A linear involution of a finite-dimensional space has a basis of eigenvectors. -/
theorem exists_eigenbasis {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (z : V →ₗ[ℂ] V) (hz : ∀ x, z (z x) = x) :
    ∃ (m n : ℕ) (b : Module.Basis (Fin m ⊕ Fin n) ℂ V),
      (∀ i, z (b (Sum.inl i)) = b (Sum.inl i)) ∧ ∀ j, z (b (Sum.inr j)) = -b (Sum.inr j) := by
  have hE : ∀ x, x ∈ LinearMap.ker (z - 1) ↔ z x = x := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  have hO : ∀ x, x ∈ LinearMap.ker (z + 1) ↔ z x = -x := fun x => by
    rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, add_eq_zero_iff_eq_neg]
  have hc : IsCompl (LinearMap.ker (z - 1)) (LinearMap.ker (z + 1)) := by
    refine ⟨Submodule.disjoint_def.2 fun x h1 h2 => ?_, codisjoint_iff.2 <|
      Submodule.eq_top_iff'.2 fun x => Submodule.mem_sup.2
        ⟨(2⁻¹ : ℂ) • (x + z x), (hE _).2 ?_, (2⁻¹ : ℂ) • (x - z x), (hO _).2 ?_, ?_⟩⟩
    · rw [hE] at h1
      rw [hO, h1, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h2
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    · rw [map_smul, map_add, hz, add_comm]
    · rw [map_smul, map_sub, hz, ← smul_neg, neg_sub]
    · module
  refine ⟨_, _, ((Module.finBasis ℂ (LinearMap.ker (z - 1))).prod
    (Module.finBasis ℂ (LinearMap.ker (z + 1)))).map (Submodule.prodEquivOfIsCompl _ _ hc),
    fun i => ?_, fun j => ?_⟩
  · rw [← hE, Module.Basis.map_apply, Module.Basis.prod_apply]
    simp
  · rw [← hO, Module.Basis.map_apply, Module.Basis.prod_apply]
    simp

/-- Every representation of `ℤ/2` comes from a graded vector space. -/
theorem essSurj : (gradedToSVec ω).EssSurj where
  mem_essImage V := by
    let z : V.V →ₗ[ℂ] V.V := (SVec.parity V).hom.hom.hom
    obtain ⟨m, n, b, hE, hO⟩ := exists_eigenbasis z fun x =>
      congrArg (fun φ => φ.hom.hom.hom x) (SVec.parity_comp_parity V)
    let X : VecG ℂ ω := VecG.Obj.of ℂ ω (Fin m ⊕ Fin n)
      (Sum.elim (fun _ => 1) fun _ => Multiplicative.ofAdd 1)
    refine ⟨X, ⟨Action.mkIso b.equivFun.symm.toFGModuleCatIso fun a => ?_⟩⟩
    rcases SVec.eq_one_or_eq_ofAdd_one a with rfl | rfl
    · rw [map_one, map_one]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · refine FGModuleCat.hom_ext ((Pi.basisFun ℂ X.ι).ext fun i => ?_)
      rw [Pi.basisFun_apply]
      change b.equivFun.symm ((SVec.parity ((gradedToSVec ω).obj X)).hom.hom.hom (Pi.single i 1)) =
        z (b.equivFun.symm (Pi.single i 1))
      have hb := Basis.equivFun_symm_single b i
      rw [parity_single]
      rcases i with i | j
      · exact (hb.trans (hE i).symm).trans (congrArg z hb.symm)
      · exact ((map_neg b.equivFun.symm _).trans (congrArg _ hb)).trans
          ((hO j).symm.trans (congrArg z hb.symm))

/-- The functor is an equivalence of categories. -/
theorem isEquivalence : (gradedToSVec ω).IsEquivalence where
  faithful := faithful
  full := full
  essSurj := essSurj

/-- The line of odd degree goes to the fermion. -/
theorem nonempty_iso_fermion : Nonempty ((gradedToSVec ω).obj
    (VecG.single ℂ ω (Multiplicative.ofAdd 1)) ≅ SVec.fermion) := by
  refine ⟨Action.mkIso (LinearEquiv.funUnique PUnit ℂ ℂ).toFGModuleCatIso fun a => ?_⟩
  refine FGModuleCat.hom_ext (LinearMap.ext fun (x : PUnit → ℂ) => ?_)
  rw [SVec.fermion_ρ]
  change (VecG.zsign ℂ (a.toAdd * 1) : ℂ) * x default = (-1) ^ a.toAdd.val * x default
  rcases SVec.eq_one_or_eq_ofAdd_one a with rfl | rfl
  · rw [toAdd_one, zero_mul, VecG.zsign_zero, ZMod.val_zero, pow_zero, Units.val_one]
  · rw [toAdd_ofAdd, one_mul, VecG.zsign_one, ZMod.val_one, pow_one, Units.val_neg, Units.val_one]

end Published.TensorCategory.GradedToSVecSanity

end
