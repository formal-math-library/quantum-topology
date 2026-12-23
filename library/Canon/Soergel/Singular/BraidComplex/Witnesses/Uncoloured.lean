import Canon.Lemmas.Soergel.Singular.Uncoloured
import Canon.Soergel.Singular.BraidComplex.Witnesses.Letter

/-!
# Slots of colour one

Complexes of bimodules over the polynomials in the strands are complexes over the ring of slots of
colour one, and a word with all colours one is its own cable.
-/

noncomputable section

namespace Soergel.BraidComplexSanity

open Singular Braid Braid.BraidGroup GradedBimoduleComplex QuantumInvariant

variable {k : Type} [CommRing k] {n : ℕ}

/-- A complex of bimodules over the polynomials in the strands as one over the ring of `n` slots
of colour one: the variable of the slot `s`, the constant coefficient of `T - x_s`, acts as
`-x_s`. -/
def ofStrands (M : BimoduleComplex k n) :
    GradedBimoduleComplex k (colourWeight fun _ : Fin n => 1)
      (colourWeight fun _ : Fin n => 1) where
  carrier := M.carrier
  xl x := -M.xl x.1
  xr x := -M.xr x.1
  xl_comm x y := by simp [LinearMap.neg_comp, LinearMap.comp_neg, M.xl_comm]
  xr_comm x y := by simp [LinearMap.neg_comp, LinearMap.comp_neg, M.xr_comm]
  xl_xr_comm x y := by simp [LinearMap.neg_comp, LinearMap.comp_neg, M.xl_xr_comm]
  piece := M.piece
  isInternal := M.isInternal
  xl_mem x a b m hm := by
    have := neg_mem (M.xl_mem x.1 a b m hm)
    simpa [colourWeight] using this
  xr_mem x a b m hm := by
    have := neg_mem (M.xr_mem x.1 a b m hm)
    simpa [colourWeight] using this
  d := M.d
  d_xl x := by simp [LinearMap.neg_comp, LinearMap.comp_neg, M.d_xl]
  d_xr x := by simp [LinearMap.neg_comp, LinearMap.comp_neg, M.d_xr]
  d_mem := M.d_mem
  d_comp_d := M.d_comp_d

theorem bundleOffset_of_one (j : ℕ) (hj : j ≤ n) :
    bundleOffset id (fun _ : Fin n => 1) j = j := by
  induction j with
  | zero => simp [bundleOffset]
  | succ j ih =>
    have := bundleOffset_succ id (fun _ : Fin n => 1) ⟨j, by omega⟩
    rw [ih (by omega)] at this
    exact this

theorem cableVar_of_one (hN : ∑ _a : Fin n, 1 = n) (x : ColourVar fun _ : Fin n => 1) :
    cableVar k (fun _ => 1) hN x = -MvPolynomial.X x.1 :=
  blockVar_of_one k rfl (filter_cableBlock_of_one _ hN rfl (bundleOffset_of_one _ x.1.2.le).symm)

/-- Minus the strand of a slot of colour one. -/
def negStrand (k : Type) [CommRing k] {n : ℕ} (x : ColourVar fun _ : Fin n => 1) :
    MvPolynomial (Fin n) k :=
  -MvPolynomial.X x.1

theorem negStrand_family : IsHomogeneousFamily (BimoduleComplex.twoWeight n)
    (colourWeight fun _ : Fin n => 1) (negStrand k) := fun x => by
  have h := neg_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule k _ _ _).mpr
    (MvPolynomial.isWeightedHomogeneous_X k (BimoduleComplex.twoWeight n) x.1))
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at h
  simpa [colourWeight, negStrand] using h

theorem leftAct_negStrand {κ : Type} {wr : κ → ℤ}
    (M : GradedBimoduleComplex k (BimoduleComplex.twoWeight n) wr)
    (x : ColourVar fun _ : Fin n => 1) (m : M.carrier) :
    M.leftAct (negStrand k x) m = -M.xl x.1 m := by
  rw [negStrand, map_neg, leftAct_X]
  rfl

theorem rightAct_negStrand {κ : Type} {wl : κ → ℤ}
    (M : GradedBimoduleComplex k wl (BimoduleComplex.twoWeight n))
    (x : ColourVar fun _ : Fin n => 1) (m : M.carrier) :
    M.rightAct (negStrand k x) m = -M.xr x.1 m := by
  rw [negStrand, map_neg, rightAct_X]
  rfl

theorem regular_of_one (hN : ∑ _a : Fin n, 1 = n) :
    HtpyEquiv (regularGraded k (colourWeight fun _ : Fin n => 1))
      ((blockRegular k (fun _ : Fin n => 1) hN).restrictRight (negStrand k) negStrand_family) := by
  have hv : ∀ x : ColourVar (fun _ : Fin n => 1), (⟨x.1, 0⟩ : ColourVar fun _ => 1) = x :=
    fun x => Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))
  let e : MvPolynomial (ColourVar fun _ : Fin n => 1) k ≃ₐ[k] MvPolynomial (Fin n) k :=
    AlgEquiv.ofAlgHom (MvPolynomial.aeval (negStrand k))
      (MvPolynomial.aeval fun s => -MvPolynomial.X ⟨s, 0⟩)
      (MvPolynomial.algHom_ext fun s => by simp [negStrand])
      (MvPolynomial.algHom_ext fun x => by simp [negStrand, hv])
  have he : ∀ x f, e (MvPolynomial.X x * f) = negStrand k x * e f := fun x f => by
    rw [map_mul]
    congr 1
    exact MvPolynomial.aeval_X _ x
  have hm : ∀ (p q : ℤ) (f : MvPolynomial (ColourVar fun _ : Fin n => 1) k),
      f ∈ (if q = 0 then MvPolynomial.weightedHomogeneousSubmodule k (colourWeight fun _ => 1) p
        else ⊥) → e f ∈ (if q = 0 then MvPolynomial.weightedHomogeneousSubmodule k
          (BimoduleComplex.twoWeight n) p else ⊥) := fun p q f hf => by
    split_ifs at hf ⊢ with hq
    · have : SetLike.GradedMonoid (MvPolynomial.weightedHomogeneousSubmodule k
        (BimoduleComplex.twoWeight n)) := MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid
      exact aeval_mem (fun x => (MvPolynomial.mem_weightedHomogeneousSubmodule k _ _ _).mpr
        (negStrand_family x)) hf
    · rw [Submodule.mem_bot] at hf ⊢
      rw [hf, map_zero]
  refine HtpyEquiv.ofEquiv e.toLinearEquiv ⟨fun x f => ?_, fun x f => ?_, fun p q f hf => ?_⟩
    fun _ => map_zero e
  · refine (he x f).trans ?_
    rw [negStrand, ← cableVar_of_one hN]
    exact (regular_leftAct _ _).symm
  · exact (he x f).trans (regular_rightAct (wl := BimoduleComplex.twoWeight n) _ _).symm
  · rw [add_zero, add_zero]
    exact hm p q f hf

theorem of_model (hN : ∑ _a : Fin n, 1 = n) {ν : Fin n → ℕ} (h : ν = fun _ => 1)
    (hν : ∑ a, ν a = n) (N : BimoduleComplex k n)
    (M : GradedBimoduleComplex k (colourWeight fun _ : Fin n => 1) (colourWeight ν))
    (hM : HtpyEquiv (N.toGraded.restrictLeft (cableVar k (fun _ => 1) hN)
      (cableVar_family k _ hN)) (M.tensor (blockRegular k ν hν))) :
    HtpyEquiv (recolour h M) (ofStrands N) := by
  subst h
  refine (HtpyEquiv.rightUnit M).symm.trans (((HtpyEquiv.refl M).tensor
    (regular_of_one hN)).trans ?_)
  refine (HtpyEquiv.tensor_restrictRight M _ _ _).symm.trans
    ((hM.symm.restrictRight _ _).trans ?_)
  refine HtpyEquiv.of_eq (LinearEquiv.refl k N.carrier) (fun x m => ?_) (fun x m => ?_)
    (fun _ _ _ hm => hm) fun _ => rfl
  · change N.toGraded.leftAct (cableVar k (fun _ => 1) hN x) m = -N.xl x.1 m
    rw [cableVar_of_one]
    exact leftAct_negStrand N.toGraded x m
  · exact rightAct_negStrand (N.toGraded.restrictLeft _ (cableVar_family k _ hN)) x m

theorem HtpyEquiv.ofStrands {M N : BimoduleComplex k n} (h : BimoduleComplex.HtpyEquiv M N) :
    HtpyEquiv (BraidComplexSanity.ofStrands M) (BraidComplexSanity.ofStrands N) := by
  obtain ⟨f, g, s, t, hf, hg, hs, ht, h₁, h₂, h₃, h₄⟩ := h
  have key : ∀ {X Y : BimoduleComplex k n} {q : ℤ} {f : X.carrier →ₗ[k] Y.carrier},
      BimoduleComplex.IsBimodHom X Y 0 q f →
        IsBimodHom (BraidComplexSanity.ofStrands X) (BraidComplexSanity.ofStrands Y) 0 q f :=
    fun hf => ⟨fun x m => (map_neg _ _).trans (congrArg _ (hf.xl x.1 m)),
      fun x m => (map_neg _ _).trans (congrArg _ (hf.xr x.1 m)), hf.mem⟩
  exact ⟨f, g, s, t, key hf, key hg, key hs, key ht, h₁, h₂, h₃, h₄⟩

theorem isCableModel_one (hN : ∑ _a : Fin n, 1 = n) (w : List (Fin (n - 1) × Bool)) :
    IsCableModel k (fun _ : Fin n => 1) hN w := by
  induction w with
  | nil => exact isCableModel_nil k _ hN
  | cons x w ih =>
    exact isCableModel_cons k _ hN x.1 x.2 w
      (isCableModel_singleton_of_one k _ hN x.1 x.2 rfl rfl) ih

end Soergel.BraidComplexSanity
