/-
The actions on D_q(Mat(Q, d))° and on its classical ring, and the quantum Frobenius embedding.
-/
import Canon.QuantumGroup.QuantumQuiver.Framed
import Canon.QuantumGroup.QuantumQuiver.Localization
import Canon.QuantumGroup.QuantumQuiver.Action
import Canon.Lemmas.ChainFactorization.GlModuleAlgebraTransport
import Canon.Lemmas.ChainFactorization.QuiverLocalization
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardAction
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.NaturalAction
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CoordinateRing
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusCentral
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LoopCentral
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentFactors
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeFactorUnit
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The quantum Frobenius embedding of a quiver

`D_q(Mat(Q, d))°` carries its action of Lusztig's quantum groups of the vertices and the ring
`FramedCoordinateRing` the action of `𝔤𝔩_d`.  At a primitive root of unity of odd order `ℓ > 1` this
classical ring embeds centrally in the quantum one: the coordinates of an arrow between different
vertices go to `ℓ`-th powers, those of a loop to the matrices of `ℓ`-th powers of its two
reflection equation algebras.  Without loops the classical ring is `O(M_fr(Q, d)°)`; at a loop it
takes `GL_N × GL_N`, an open part of the locus `M_fr(Q, d)°` in other coordinates.

## Main definitions

* `QuantumGroup.DetLocalizedQuantumQuiverAlgebra.action q Q d`,
  `QuantumGroup.FramedCoordinateRing.action Q d`: the two actions.
* `QuantumGroup.frobeniusEmbedding hℓ hℓ1 hq Q d`: the embedding, the only central map that raises
  the coordinates to the power `ℓ`; `frobeniusEmbedding_gen` computes its values.
-/

noncomputable section

universe u v

namespace QuantumGroup

open SourceTargetQuiver QuiverFrobenius FurtherTheory.QuiverAzumaya
open scoped TensorProduct

variable (Q : SourceTargetQuiver.{u, v}) [DecidableEq Q.I₀] (d : Q.I₀ → ℕ)

/-- There is a standard action on `D_q(Mat(Q, d))°`. -/
theorem DetLocalizedQuantumQuiverAlgebra.exists_isStandardAction [LinearOrder Q.I₁] (q : ℂˣ) :
    ∃ ρ : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d),
      IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ := by
  obtain ⟨ρ, hρ⟩ := exists_standardAction_localized (q := q) (Q := Q) (d := d)
  exact ⟨_, hρ.congr _ (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d)⟩

/-- The structure of an **algebra in `Rep_q(GL_d)`** of `D_q(Mat(Q, d))°`: at every vertex `w`
Lusztig's quantum group of `GL_(d w)` acts by quantum change of basis on the matrices of
generators, the only such action on this algebra.

See more: ganev-jordan-safronov p.47
Convention: the action is that of `IsStandardAction`; there is exactly one on this algebra, and any unit `q` is allowed. -/
def DetLocalizedQuantumQuiverAlgebra.action [LinearOrder Q.I₁] (q : ℂˣ) :
    QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  (exists_isStandardAction Q d q).choose

/-- That action is standard. -/
theorem DetLocalizedQuantumQuiverAlgebra.isStandardAction_action [LinearOrder Q.I₁] (q : ℂˣ) :
    IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d)
      (DetLocalizedQuantumQuiverAlgebra.action Q d q) :=
  (exists_isStandardAction Q d q).choose_spec

variable [Fintype Q.I₁]

/-- The **action of `GL_d` by change of basis** on the ring `FramedCoordinateRing`, taken
infinitesimally: at every vertex `w` the Lie algebra `𝔤𝔩_(d w)` acts by derivations, on the
polynomials by bracketing the matrices of coordinates at their ends at `w`, extended to the
localisation.  Without loops this ring is `O(M_fr(Q, d)°)`.  With loops it belongs to an open part
of `M_fr(Q, d)°` only; the action on all of `O(M_fr(Q, d)°)` is `FramedLocusRing.action`.

See more: ganev-jordan-safronov p.45
Convention: infinitesimally, as for `GlModuleAlgebra`; rows are indexed at the start of an arrow, as for `IsNaturalAction`; at a loop the ring is that of `GL_N × GL_N` (Theorem 5.21(2)), not that of the locus `det (1 + D X) ≠ 0` of p.45. -/
def FramedCoordinateRing.action : GlModuleAlgebra d (FramedCoordinateRing ℂ Q d) :=
  framedAction

variable [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ}

/-- The matrices of `ℓ`-th powers in `D_q(Mat(Q, d))°`: `(q - q⁻¹)^ℓ x^ℓ` and `∂^ℓ` for an arrow
between different vertices, `C(A)` and `C(D)` for a loop. -/
abbrev powerMatrices (q : ℂˣ) (ℓ : ℕ) :
    Q.MatrixFamily d (LocalizedQuantumQuiverAlgebra q Q d) :=
  frobMatrix q Q d ℓ fun N => reflectionCoeff q N ℓ

variable {Q d} in
omit [Fintype Q.I₁] in
/-- Their moment map factors are invertible. -/
theorem isUnit_powerMatrices_factors (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (e : Q.I₁) :
    IsUnit (sourceFactor (1 : ℂ) (powerMatrices Q d q ℓ) e) ∧
      IsUnit (targetFactor (1 : ℂ) (powerMatrices Q d q ℓ) e) := by
  by_cases he : Q.s e = Q.t e
  · exact isUnit_factor_loop e he
      ⟨⟨_, _, reflectionCoeff_mul_inv hq hℓ hℓ1, reflectionCoeffInv_mul hq hℓ hℓ1⟩, rfl⟩
  · have hG := isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
    have hs := hG.source_mul e
    have hs' := hG.mul_source e
    have ht := hG.target_mul e
    have ht' := hG.mul_target e
    rw [sourceFactor, dif_neg he] at hs hs'
    rw [targetFactor, dif_neg he] at ht ht'
    exact isUnit_factor_edge e he
      (isUnit_momentPowers hℓ hℓ1 hq (hG.edge e he) ⟨⟨_, _, hs, hs'⟩, rfl⟩)
      (isUnit_comomentPowers hℓ hℓ1 hq (hG.edge e he) ⟨⟨_, _, ht, ht'⟩, rfl⟩)

/-- `C` is the **matrix of `ℓ`-th powers** over the reflection equation algebra: whenever a row
`z` of a quantum plane crosses the image of the generating matrix `l`,
`((z f(l))_j)^ℓ = Σ_i z_i^ℓ f(C_ij)`. -/
def IsPowerMatrix {N : ℕ} (q : ℂˣ) (ℓ : ℕ)
    (C : Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)) : Prop :=
  ∀ (B : Type) [Ring B] [Algebra ℂ B] (z : Matrix (Fin 1) (Fin N) B)
    (f : ReflectionAlgebra q N →ₐ[ℂ] B), IsPlane q z → IsCross q false z ((reflGen q N).map f) →
    ∀ j, (z * (reflGen q N).map f) 0 j ^ ℓ = ∑ i, z 0 i ^ ℓ * f (C i j)

-- The algebra structure of the operators of the model needs this, as in its own file.
set_option backward.isDefEq.respectTransparency false in
/-- The matrix of `ℓ`-th powers is unique. -/
theorem IsPowerMatrix.eq_reflectionCoeff {N : ℕ} (hℓ1 : 1 < ℓ)
    {C : Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)}
    (hC : IsPowerMatrix q ℓ C) : C = reflectionCoeff q N ℓ := by
  obtain ⟨hA, h₁, h₂⟩ := isReflection_reflGen (N := N) q
  let F := reflectionLift (modelMat (q := q) false (reflGen q N)) _ (isReflection_modelMat hA)
    (modelMat_mul_inv h₁) (modelMat_inv_mul h₂)
  have eF : (reflGen q N).map F = modelMat (q := q) false (reflGen q N) :=
    Matrix.ext fun a c => reflectionLift_gen _ _ _ a c
  have hc : IsCross q false (modelGen q N (ReflectionAlgebra q N)) ((reflGen q N).map F) :=
    eF ▸ isCross_model false _
  have key : ∀ D, IsPowerMatrix q ℓ D → ∀ i j, D i j = planeTensorEquiv q N (ReflectionAlgebra q N)
      ((modelRow (q := q) false (reflGen q N) 0 j ^ ℓ) (1 ⊗ₜ 1)) (Pi.single i ℓ) := by
    intro D hD i j
    have e := hD _ _ F isPlane_modelGen hc j
    rw [eF] at e
    rw [modelRow, e]
    have vF := apply_one_tmul F (AlgHom.id ℂ _) fun a c x => by
      rw [← Matrix.map_apply (f := F), eF]
      exact modelMat_one_tmul false _ a c x
    simp only [LinearMap.sum_apply, Module.End.mul_apply, vF, map_sum, AlgHom.id_apply, mul_one,
      Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single i (fun m _ hm => ?_) (by simp)]
    · rw [modelGen_pow_apply, planeTensorEquiv_gen_pow, Finsupp.single_eq_same]
    · rw [modelGen_pow_apply, planeTensorEquiv_gen_pow, Finsupp.single_eq_of_ne]
      intro h
      have := congrFun h m
      simp [Pi.single_eq_of_ne hm] at this
      omega
  exact Matrix.ext fun i j => key C hC i j

variable {Q d}

/-- The map `φ` **raises the coordinates to the power `ℓ`**: for an arrow between different
vertices it takes them to `(q - q⁻¹)^ℓ x^ℓ` and `∂^ℓ`, and for each of the two matrices of a loop
to the image of the matrix of `ℓ`-th powers under the homomorphism from the reflection equation
algebra that takes the generating matrix to this one. -/
def IsFramedPowerMap (ℓ : ℕ)
    (φ : FramedCoordinateRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d) : Prop :=
  (∀ e, Q.s e ≠ Q.t e → ∀ i j,
    φ (FramedCoordinateRing.gen ℂ Q d (.inl e) i j) =
        ((q : ℂ) - ↑q⁻¹) ^ ℓ • DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e) i j ^ ℓ ∧
      φ (FramedCoordinateRing.gen ℂ Q d (.inr e) j i) =
        DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e) j i ^ ℓ) ∧
  ∀ (x : Q.I₁ ⊕ Q.I₁) (h : Q.doubledSource x = Q.doubledTarget x),
    ∃ (C : Matrix (Fin _) (Fin _) (ReflectionAlgebra q (d (Q.doubledSource x))))
      (f : ReflectionAlgebra q (d (Q.doubledSource x)) →ₐ[ℂ]
        DetLocalizedQuantumQuiverAlgebra q Q d),
      IsPowerMatrix q ℓ C ∧ ∀ i j,
        f (reflGen q _ i j) =
            DetLocalizedQuantumQuiverAlgebra.gen q Q d x i (Fin.cast (congrArg d h) j) ∧
          φ (FramedCoordinateRing.gen ℂ Q d x i (Fin.cast (congrArg d h) j)) = f (C i j)

/-- A homomorphism out of the reflection algebra of one size gives one out of that of an equal
size, with the same values on the generators and on the matrix of `ℓ`-th powers. -/
theorem exists_hom_cast {A : Type*} [Ring A] [Algebra ℂ A] {N M : ℕ} (h : M = N)
    (g : ReflectionAlgebra q N →ₐ[ℂ] A) :
    ∃ f : ReflectionAlgebra q M →ₐ[ℂ] A, ∀ i j,
      f (reflGen q M i j) = g (reflGen q N (Fin.cast h i) (Fin.cast h j)) ∧
        f (reflectionCoeff q M ℓ i j) =
          g (reflectionCoeff q N ℓ (Fin.cast h i) (Fin.cast h j)) := by
  subst h
  exact ⟨g, fun i j => ⟨rfl, rfl⟩⟩

omit [Fintype Q.I₁] in
/-- The homomorphism from the reflection equation algebra onto a matrix of a loop, with its value on
the matrix of `ℓ`-th powers. -/
theorem exists_loopHom (x : Q.I₁ ⊕ Q.I₁) (h : Q.doubledSource x = Q.doubledTarget x) :
    ∃ f : ReflectionAlgebra q (d (Q.doubledSource x)) →ₐ[ℂ]
        DetLocalizedQuantumQuiverAlgebra q Q d, ∀ i j,
      f (reflGen q _ i j) =
          DetLocalizedQuantumQuiverAlgebra.gen q Q d x i (Fin.cast (congrArg d h) j) ∧
        f (reflectionCoeff q _ ℓ i j) = DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
          (powerMatrices Q d q ℓ x i (Fin.cast (congrArg d h) j)) := by
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  rcases x with e | e
  · have he : Q.s e = Q.t e := h
    exact ⟨L.toAlgHom.comp (loopHomLeft q Q d e he), fun i j =>
      ⟨(congrArg L (reflectionLift_gen _ _ _ _ _)).trans
        (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d _ _ _), by
        simp only [powerMatrices, frobMatrix, dif_pos he]
        rfl⟩⟩
  · have he : Q.s e = Q.t e := h.symm
    obtain ⟨f, hf⟩ := exists_hom_cast (ℓ := ℓ) (congrArg d he.symm)
      (L.toAlgHom.comp (loopHomRight q Q d e he))
    refine ⟨f, fun i j => ⟨(hf i j).1.trans ((congrArg L (reflectionLift_gen _ _ _ _ _)).trans
      (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d _ _ _)), (hf i j).2.trans ?_⟩⟩
    simp only [powerMatrices, frobMatrix, dif_pos he]
    rfl

/-- The maps that raise the coordinates to the power `ℓ` are those with the values
`powerMatrices`. -/
theorem isFramedPowerMap_iff (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (φ : FramedCoordinateRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d) :
    IsFramedPowerMap ℓ φ ↔ ∀ x i j, φ (FramedCoordinateRing.gen ℂ Q d x i j) =
      DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d (powerMatrices Q d q ℓ x i j) := by
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  have hL : ∀ x i j, L (LocalizedQuantumQuiverAlgebra.gen q Q d x i j) =
      DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j :=
    DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d
  have hedge : ∀ e, Q.s e ≠ Q.t e → ∀ i j,
      L (powerMatrices Q d q ℓ (.inl e) i j) =
          ((q : ℂ) - ↑q⁻¹) ^ ℓ • DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e) i j ^ ℓ ∧
        L (powerMatrices Q d q ℓ (.inr e) j i) =
          DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e) j i ^ ℓ := by
    intro e he i j
    simp only [powerMatrices, frobMatrix, dif_neg he]
    exact ⟨(map_smul L _ _).trans
      (congrArg _ ((map_pow L _ _).trans (congrArg (· ^ ℓ) (hL _ _ _)))),
      (map_pow L _ _).trans (congrArg (· ^ ℓ) (hL _ _ _))⟩
  refine ⟨fun ⟨h₁, h₂⟩ x i j => ?_, fun h => ⟨fun e he i j =>
    ⟨(h _ _ _).trans (hedge e he i j).1, (h _ _ _).trans (hedge e he i j).2⟩, fun x hx => ?_⟩⟩
  · by_cases hx : Q.doubledSource x = Q.doubledTarget x
    · obtain ⟨C, f, hC, hf⟩ := h₂ x hx
      obtain ⟨g, hg⟩ := exists_loopHom (q := q) (ℓ := ℓ) (d := d) x hx
      obtain rfl := hC.eq_reflectionCoeff hℓ1
      obtain rfl : f = g := reflectionAlgHom_ext fun i j => (hf i j).1.trans (hg i j).1.symm
      have hj : j = Fin.cast (congrArg d hx) (Fin.cast (congrArg d hx.symm) j) := Fin.ext rfl
      rw [hj]
      exact (hf _ _).2.trans (hg _ _).2
    · rcases x with e | e
      · exact (h₁ e hx i j).1.trans (hedge e hx i j).1.symm
      · exact (h₁ e (Ne.symm hx) j i).2.trans (hedge e (Ne.symm hx) j i).2.symm
  · obtain ⟨g, hg⟩ := exists_loopHom (q := q) (ℓ := ℓ) (d := d) x hx
    exact ⟨_, g, fun B _ _ z f hz hc j => row_mul_pow hq hℓ hℓ1 hz f hc j, fun i j =>
      ⟨(hg i j).1, (h _ _ _).trans (hg i j).2.symm⟩⟩

variable (Q d)

/-- There is exactly one central homomorphism that raises the coordinates to the power `ℓ`. -/
theorem existsUnique_frobeniusEmbedding (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃! φ : FramedCoordinateRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d,
      (∀ z, φ z ∈ Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d)) ∧
        IsFramedPowerMap ℓ φ := by
  let M := powerMatrices Q d q ℓ
  have hM := frobMatrix_mem_center hℓ hℓ1 hq
    (isLoopCentral_reflectionCoeff (Q := Q) (d := d) hq hℓ hℓ1)
  have hu := isUnit_powerMatrices_factors (Q := Q) (d := d) hℓ hℓ1 hq
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  let F := framedLift M hM (fun e => (hu e).1) (fun e => (hu e).2)
  have hF : ∀ x i j, L (F (FramedCoordinateRing.gen ℂ Q d x i j)) = L (M x i j) := fun x i j =>
    congrArg L ((framedLift_toFramed M hM _ _ (QuiverCoordinateRing.gen ℂ Q d x i j)).trans
      (centralLift_gen _ hM x i j))
  refine ⟨L.toAlgHom.comp F, ⟨fun z => Subalgebra.mem_center_iff.2 fun b => ?_,
    (isFramedPowerMap_iff hℓ hℓ1 hq _).2 hF⟩, fun ψ hψ => framed_algHom_ext fun x i j =>
      ((isFramedPowerMap_iff hℓ hℓ1 hq _).1 hψ.2 x i j).trans (hF x i j).symm⟩
  obtain ⟨b, rfl⟩ := L.surjective b
  simpa using congrArg L (Subalgebra.mem_center_iff.1 (framedLift_mem_center M hM _ _ z) b)

/-- The **quantum Frobenius embedding** `FramedCoordinateRing → D_q(Mat(Q, d))°` at a primitive root
of unity `q` of odd order `ℓ > 1`, into the centre: the coordinates of an arrow between different
vertices go to `(q - q⁻¹)^ℓ` times the `ℓ`-th powers of the generators `x` and to those of the `∂`;
those of a loop go to `C(A)` and `C(D)`, `C` being the matrix of the reflection equation algebra
with `((z A)_j)^ℓ = Σ_i z_i^ℓ C(A)_ij` for a row `z` of the quantum plane crossing `A`.  Without
loops the classical ring is `O(M_fr(Q, d)°)`; a loop contributes `GL_N × GL_N` to it.

See more: ganev-jordan-safronov p.58
See more: ganev-jordan-safronov p.51
See more: ganev-jordan-safronov p.22
Convention: the only map with these values; at a loop they are those of `O(GL_N) ⊂ O_q(GL_N)` (p.22) for both matrices; the factor `(q - q⁻¹)^ℓ` on `x` carries `1 + X D` to the `ℓ`-th power of `1 + (q - q⁻¹) X D`, as the square with the moment maps needs. -/
def frobeniusEmbedding (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    FramedCoordinateRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d :=
  (existsUnique_frobeniusEmbedding Q d hℓ hℓ1 hq).choose

/-- The image of the embedding is central. -/
theorem frobeniusEmbedding_mem_center (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (z : FramedCoordinateRing ℂ Q d) : frobeniusEmbedding Q d hℓ hℓ1 hq z ∈
      Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  (existsUnique_frobeniusEmbedding Q d hℓ hℓ1 hq).choose_spec.1.1 z

/-- The embedding raises the coordinates to the power `ℓ`. -/
theorem isFramedPowerMap_frobeniusEmbedding (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) : IsFramedPowerMap ℓ (frobeniusEmbedding Q d hℓ hℓ1 hq) :=
  (existsUnique_frobeniusEmbedding Q d hℓ hℓ1 hq).choose_spec.1.2

variable {Q d}

/-- The values of the embedding. -/
theorem frobeniusEmbedding_gen (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x))) (j : Fin (d (Q.doubledTarget x))) :
    frobeniusEmbedding Q d hℓ hℓ1 hq (FramedCoordinateRing.gen ℂ Q d x i j) =
      DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
        (powerMatrices Q d q ℓ x i j) :=
  (isFramedPowerMap_iff hℓ hℓ1 hq _).1 (isFramedPowerMap_frobeniusEmbedding Q d hℓ hℓ1 hq) x i j

end QuantumGroup

end
