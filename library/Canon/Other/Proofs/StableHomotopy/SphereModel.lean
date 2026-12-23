import Canon.Other.Proofs.StableHomotopy.SphereClass

/-!
# The model of the `n`-dimensional spectrum in which the sphere lives

The Madsen–Tillmann spectrum of the elements fixing the normal of the sphere at its base point, a
copy of `Hₙ` over one more coordinate, receives `Σⁿ MTHₙ^β`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Matrix

namespace ThomDatum.SphereFibration

/-- A symmetry and the image of an element of another datum with the same class modulo `N` move the
image of a point to one class. -/
theorem class_point_smul {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {D : ThomDatum ι} {D' : ThomDatum ι'} (S : D'.SphereFibration) (F : D.Map D')
    (g : S.symmetries) {k₀ : D.K}
    (hN : (g : D'.K) * (F.hom k₀)⁻¹ ∈ D'.N) {q : ℕ} (b : D.Point q) :
    (Quotient.mk _ (F.point (k₀ • b)) : D'.ThomSpace q) =
      Quotient.mk _ ((g : D'.K) • F.point b) := by
  refine Quotient.sound (Or.inr ⟨_, hN, ?_⟩)
  rw [F.point_smul, ← mul_smul, inv_mul_cancel_right]

end ThomDatum.SphereFibration

namespace StableSymmetryType

variable {P : StableSymmetryType}

/-- The elements of a smaller set of coordinates fix every other coordinate. -/
theorem extendedRho_extendedMap_row {S T : Finset ℕ} {a : ℕ} (h : S ⊆ T)
    (hS : Disjoint S (auxiliary a)) (hT : Disjoint T (auxiliary a)) {c : T} (hc : (c : ℕ) ∉ S)
    (g : P.extended S a) (j : T) :
    (P.extendedRho T a hT (P.extendedMap a h g)).1 c j = if c = j then 1 else 0 :=
  (P.extendsMatrix_extendedMap h hS hT g).2 _ _
    (Or.inl fun h' => hc ((mem_range_coordIncl h).1 h'))

/-- Two elements with one sign that fix a coordinate differ by one of sign one that fixes it. -/
theorem sign_mul_inv_eq_one {T : Finset ℕ} {a : ℕ} (hT : Disjoint T (auxiliary a)) {c : T}
    {r k : P.extended T a} (hsign : P.sign T a r = P.sign T a k)
    (hr : ∀ j, (P.extendedRho T a hT r).1 c j = if c = j then 1 else 0)
    (hk : ∀ j, (P.extendedRho T a hT k).1 c j = if c = j then 1 else 0) :
    P.sign T a (r * k⁻¹) = 1 ∧
      ∀ j, (P.extendedRho T a hT (r * k⁻¹)).1 c j = if c = j then 1 else 0 := by
  refine ⟨by rw [map_mul, map_inv, hsign, mul_inv_cancel], fun j => ?_⟩
  rw [map_mul, map_inv]
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun i _ => congrArg (· * _) (hr i)).trans ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact ThomDatum.SphereFibration.column_of_row hk j

variable {n : ℕ}

namespace Splitting

variable (hn : 0 < n) (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- The elements from the first `n` coordinates fix the normal coordinate of the sphere. -/
theorem extended_normal (g : P.extended (Finset.range n) n) (j : sphereCoords n) :
    (P.extendedRho _ n (disjoint_stageCoords n 1)
      (P.extendedMap n (range_subset_stageCoords n 1) g)).1 (sphereNormal n) j =
      if sphereNormal n = j then 1 else 0 :=
  extendedRho_extendedMap_row _ (disjoint_range_auxiliary n) _ (by simp [sphereNormal]) g j

/-- The inclusion of the data of the `n`-dimensional spectrum in that of the sphere. -/
abbrev sphereDatumMap :
    (P.extendedDatum (Finset.range n) n (disjoint_range_auxiliary n)).Map (P.sphereDatum n) where
  coord := coordIncl (range_subset_stageCoords n 1)
  hom := P.extendedMap n (range_subset_stageCoords n 1)
  continuous_hom := P.continuous_extendedMap n _
  mem_N g hg := ⟨signToTwo_injective (hg.trans (map_one _).symm), fun j => extended_normal g j⟩
  extendsMatrix g :=
    P.extendsMatrix_extendedMap _ (disjoint_range_auxiliary n) (disjoint_stageCoords n 1) g

theorem sphereSymmetry_mul_inv_mem (g : TwoGroup) (k₀ : P.extended (Finset.range n) n)
    (hk : signToTwo (P.sign (Finset.range n) n k₀) = g) :
    (σ.sphereSymmetry hn g : P.extended (sphereCoords n) n) *
      (P.extendedMap n (range_subset_stageCoords n 1) k₀)⁻¹ ∈ (P.sphereDatum n).N := by
  have h2 : signToTwo (P.sign _ n (P.extendedMap n (range_subset_stageCoords n 1) k₀)) = g := hk
  have hkn := extended_normal (P := P) k₀
  have h1 : signToTwo (P.sign _ n (σ.sphereSymmetry hn g : P.extended (sphereCoords n) n)) = g := by
    change signToTwo (P.sign _ n (σ.signHom _ _)) = g
    rw [σ.sign_signHom]
    exact (MulEquiv.ofBijective signToTwo
      ⟨signToTwo_injective, signToTwo_surjective⟩).apply_symm_apply g
  exact sign_mul_inv_eq_one (disjoint_stageCoords n 1)
    (signToTwo_injective (h1.trans h2.symm)) (σ.sphereSymmetry hn g).2.2 hkn

/-- The comparison of `Σⁿ MTHₙ^β` with its model in which the sphere lives. -/
def toSphereTarget :
    P.reflectionSpectrum (disjoint_range_auxiliary n) (last_mem_range hn) ⟶
      (P.sphereFibration n hn).borelTarget (σ.sphereSymmetry hn) where
  hom := sphereDatumMap.spectrumMap
  comm g := by
    refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
    induction x using Quotient.inductionOn with
    | _ b =>
      exact ThomDatum.SphereFibration.class_point_smul (P.sphereFibration n hn) sphereDatumMap
        (σ.sphereSymmetry hn g)
        (σ.sphereSymmetry_mul_inv_mem hn g _ (surjInv_sign (P.sign (Finset.range n) n) _ g)) b

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
