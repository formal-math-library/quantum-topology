import Canon.Diagram.BottomClosure.Sanity
import Canon.Hadic.BottomTangleInvariant.Sanity
import Canon.Hadic.RibbonElement.Sanity
import Canon.Lemmas.ComplementaryLemmas.QuantumLink.RankOne
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixRibbon
import Canon.QuantumGroup.UhInvariant.Sanity
import Canon.Topology.Knot.BottomTangle.LinkInvariant

/-!
# Tests for the quantum invariant of links

* The empty link has the invariant `1`, and the trivial knot with framing `0` coloured by `V` has
  the quantum dimension of `V`, the trace of the balancing element.
* A component coloured by the zero module makes the invariant zero, and the invariant of a knot is
  additive in the colour.
* For colours of rank one the invariant is given by the R-matrix and the linking matrix.
* The real example: for `U_h(𝔰𝔩₂)`, all components coloured by the plane, the trivial knot with
  framing `0` has the invariant `[2] = v + v⁻¹` and the one with framing `1` the invariant
  `v^{3/2} [2]`, where `v = e^{h/2}`; two clasped circles have the invariant `[4]`.
-/

noncomputable section

namespace ComplementaryLemmas.LinkInvariant

open PowerSeries TensorProduct TopologicalHopfAlgebra Diagram.Sliced
open scoped Manifold

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : Hadic.completedTensor k A A} {r : A}

/-- The empty link has the invariant `1`. -/
theorem isQuantumLinkInvariant_empty (hS : Hadic.IsAntipode k Δ ε S)
    (hr : Hadic.IsRibbonElement k Δ ε S R r) {V : Fin 0 → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k⟦X⟧ (V i)] [∀ i, Module.Free k⟦X⟧ (V i)] [∀ i, Module.Finite k⟦X⟧ (V i)]
    (ρ : ∀ i, A →ₐ[k⟦X⟧] Module.End k⟦X⟧ (V i)) :
    IsQuantumLinkInvariant k Δ ε S R r
      { toLink := (Knot.unlink 0).toSphere, framing := fun _ => 0 } ρ 1 := by
  refine ⟨hS, hr, [], BottomClosureSanity.isClosureLink_nil, ?_⟩
  rw [Hadic.bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide),
    Hadic.UniversalInvariantSanity.beadProduct_of_beadSlots_eq_nil k S R _ (by decide),
    ← map_one (algebraMap k⟦X⟧ (Hadic.completedPower k A 0)),
    Hadic.CoreSanity.completedPowerForm_zero_algebraMap]

/-- The trivial knot with framing `0` coloured by `V` has as its invariant the quantum dimension of
`V`, the trace in `V` of the balancing element `g = u r⁻¹`. -/
theorem isQuantumLinkInvariant_unknot (hS : Hadic.IsAntipode k Δ ε S)
    (hr : Hadic.IsRibbonElement k Δ ε S R r) {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    [Module.Free k⟦X⟧ V] [Module.Finite k⟦X⟧ V] (ρ : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ V)
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.toLink.IsotopicB Knot.unknot.toSphere) (hf : K.framing 0 = 0) :
    IsQuantumLinkInvariant k Δ ε S R r K (fun _ => ρ)
      (Hopf.quantumDim ρ (Hadic.drinfeldElement k S R * Ring.inverse r)) := by
  refine ⟨hS, hr, BottomWord.trivial 1,
    (BottomClosureSanity.isClosureLink_trivial_one_iff K).2 ⟨hK, hf⟩, ?_⟩
  rw [Hadic.BottomTangleInvariantSanity.bottomTangleInvariant_trivial_one,
    ← map_one (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin 1, A)), PiTensorProduct.one_def]
  exact (Hadic.CoreSanity.completedPowerForm_one k _ 1).trans
    (congrArg (fun x => LinearMap.trace k⟦X⟧ V (ρ x)) (mul_one _))

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k⟦X⟧ (V i)]
  [∀ i, Module.Free k⟦X⟧ (V i)] [∀ i, Module.Finite k⟦X⟧ (V i)]
  {ρ : ∀ i, A →ₐ[k⟦X⟧] Module.End k⟦X⟧ (V i)}

/-- If some component is coloured by the zero module, then the invariant is `0`. -/
theorem eq_zero_of_subsingleton {c : k⟦X⟧} (h : IsQuantumLinkInvariant k Δ ε S R r L ρ c)
    (i : Fin n) (hi : Subsingleton (V i)) : c = 0 := by
  obtain ⟨-, -, w, -, rfl⟩ := h
  rw [Hadic.CoreSanity.completedPowerForm_eq_zero k _ i, LinearMap.zero_apply]
  refine LinearMap.ext fun x => ?_
  rw [Hopf.quantumCharacter, LinearMap.comp_apply, LinearMap.comp_apply,
    Subsingleton.elim ((ρ i).toLinearMap _) 0, map_zero, LinearMap.zero_apply]

/-- The invariant of a knot is additive in the colour. -/
theorem exists_add_of_prod {V W : Type*} [AddCommGroup V] [Module k⟦X⟧ V] [Module.Free k⟦X⟧ V]
    [Module.Finite k⟦X⟧ V] [AddCommGroup W] [Module k⟦X⟧ W] [Module.Free k⟦X⟧ W]
    [Module.Finite k⟦X⟧ W] (ρ : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ V)
    (σ : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ W) (τ : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ (V × W))
    (hτ : ∀ x, τ x = (ρ x).prodMap (σ x))
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {c : k⟦X⟧} (h : IsQuantumLinkInvariant k Δ ε S R r K (fun _ => τ) c) :
    ∃ a b, IsQuantumLinkInvariant k Δ ε S R r K (fun _ => ρ) a ∧
      IsQuantumLinkInvariant k Δ ε S R r K (fun _ => σ) b ∧ c = a + b := by
  obtain ⟨hS, hr, w, hw, rfl⟩ := h
  refine ⟨_, _, ⟨hS, hr, w, hw, rfl⟩, ⟨hS, hr, w, hw, rfl⟩, ?_⟩
  rw [← LinearMap.add_apply]
  congr 1
  refine Hadic.CoreSanity.completedPower_linearMap_ext k fun x => ?_
  rw [LinearMap.add_apply]
  simp only [Hadic.CoreSanity.completedPowerForm_tprod, Finset.univ_unique, Finset.prod_singleton,
    Hopf.quantumCharacter, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hτ]
  exact LinearMap.trace_prodMap' _ _

/-- Let the components be coloured by modules of rank one, on which `A` acts through the characters
`χ i` and the balancing element as the identity.  Then the invariant depends on the link alone: it
is the product of the numbers `(χ i ⊗̂ χ j)(R)` to the power of the entries of the linking matrix. -/
theorem eq_of_finrank_eq_one (hV : ∀ i, Module.finrank k⟦X⟧ (V i) = 1)
    {χ : Fin n → A →ₐ[k⟦X⟧] k⟦X⟧} (hρ : ∀ i x, ρ i x = algebraMap k⟦X⟧ _ (χ i x))
    (hχ : ∀ i, χ i (Hadic.drinfeldElement k S R * Ring.inverse r) = 1) {u : Fin n → Fin n → k⟦X⟧ˣ}
    (hu : ∀ i j, Hadic.completedTensorForm k (χ i).toLinearMap (χ j).toLinearMap R = u i j)
    {c : k⟦X⟧} (h : IsQuantumLinkInvariant k Δ ε S R r L ρ c) :
    c = (∏ i, ∏ j, u i j ^ L.toLink.linkingMatrix L.framing i j : k⟦X⟧ˣ) := by
  obtain ⟨hS, hr, w, hw, rfl⟩ := h
  exact ComplementaryLemmas.QuantumLink.completedPowerForm_quantumCharacter hS hr.toIsUniversalRMatrix hV
    hρ hu ((hr.toIsUniversalRMatrix.isUnit_drinfeldElement k hS).mul
      (Hadic.RibbonElementSanity.isUnit_of_isRibbonElement k hS hr).ringInverse) hχ hw

section SlTwo

open QuantumGroup UhB

variable (k : Type*) [Field k] [Algebra ℚ k]

/-- The universal R-matrix of `U_h(𝔰𝔩₂)`. -/
abbrev slTwoRMatrix : Hadic.completedTensor k (UhB k (CartanDatum.typeA 1) (halfParameter k))
    (UhB k (CartanDatum.typeA 1) (halfParameter k)) :=
  universalRMatrix k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_fin_one _)
    ⟨[0], CartanDatum.isLongestWord_typeA_one⟩

/-- The ribbon element `∑ S(α) K⁻¹ β` of `U_h(𝔰𝔩₂)`, for the universal R-matrix `∑ α ⊗ β`. -/
abbrev slTwoRibbon : UhB k (CartanDatum.typeA 1) (halfParameter k) :=
  Hadic.ribbonFormula k (antipode k (CartanDatum.typeA 1) (halfParameter k)) (slTwoRMatrix k)
    ((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
      (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ)

theorem isRibbonElement_slTwo :
    Hadic.IsRibbonElement k (comul k (CartanDatum.typeA 1) (halfParameter k))
      (counit k (CartanDatum.typeA 1) (halfParameter k))
      (antipode k (CartanDatum.typeA 1) (halfParameter k)) (slTwoRMatrix k) (slTwoRibbon k) :=
  UhComp.ofSeries.isRibbonElement_ribbonElement_halfParameter k _

/-- The balancing element of `U_h(𝔰𝔩₂)` is `K⁻¹`. -/
theorem drinfeldElement_mul_inverse_slTwo :
    Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
        (slTwoRMatrix k) * Ring.inverse (slTwoRibbon k) =
      ((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
        (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) := by
  have hS := isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k)
  have hr := isRibbonElement_slTwo k
  have hbal := K_inv_mul_typeA_one k (halfParameter k)
  have h2 := hbal (Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
    (slTwoRMatrix k))
  rw [hr.toIsUniversalRMatrix.antipode_antipode_drinfeldElement k hS] at h2
  have key : ∀ (K : (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ)
      (u : UhB k (CartanDatum.typeA 1) (halfParameter k)), (K⁻¹ : _) * u = u * (K⁻¹ : _) →
      (K⁻¹ : _) * (K⁻¹ : _) * (u * K * K) = u := fun K u h => by
    rw [mul_assoc, ← mul_assoc _ (u * _) _, ← mul_assoc _ u, h, mul_assoc u, Units.inv_mul,
      mul_one, ← mul_assoc, h, mul_assoc, Units.inv_mul, mul_one]
  have h3 := hr.toIsUniversalRMatrix.mul_antipode_drinfeldElement_mul k hS hbal
    ((congrArg _ (antipode_drinfeldElement_typeA_one k)).trans (key _ _ h2))
  rw [← h3, ← hS.completionLinearLift_antipode_mul_mul k hbal (slTwoRMatrix k)]
  exact Ring.mul_inverse_cancel_right _ _
    (Hadic.RibbonElementSanity.isUnit_of_isRibbonElement k hS hr)

/-- The vector representation of `U_h(𝔰𝔩₂)` on `k⟦X⟧²`. -/
abbrev slTwoPlane : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧]
    Module.End k⟦X⟧ (Fin 2 → k⟦X⟧) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k⟦X⟧ ≃ₐ[k⟦X⟧] _).toAlgHom.comp
    (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))

/-- The quantum trace in the plane is `v⁻¹ f₀₀ + v f₁₁` for the diagonal matrix coefficients
`f₀₀` and `f₁₁`, where `v = e^{h/2}`. -/
theorem quantumCharacter_slTwoPlane :
    Hopf.quantumCharacter (slTwoPlane k)
        (Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
          (slTwoRMatrix k) * Ring.inverse (slTwoRibbon k)) =
      (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ 0 0 ∘ₗ
          (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap) +
        ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) • (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ 1 1 ∘ₗ
          (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap) := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  refine LinearMap.ext fun x => ?_
  rw [drinfeldElement_mul_inverse_slTwo]
  refine (Matrix.trace_toLin'_eq _).trans ?_
  change Matrix.trace (rankOneRep k _ _ (_ * x)) = _
  rw [map_mul, rankOneRep_K_inv, hd, pow_one, Matrix.trace_fin_two]
  simp [Matrix.mul_apply]

/-- The balancing element `K⁻¹` is `K_{-2ρ}`. -/
theorem rootK_neg_twoRho_typeA_one :
    rootK k (CartanDatum.typeA 1) (halfParameter k) (-(CartanDatum.typeA 1).twoRho) =
      (K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ := by
  rw [UhCartanSanity.rootK_neg,
    ← UhCartanSanity.rootK_single (R := ℤ) k (CartanDatum.typeA 1) (halfParameter k) 0]
  congr 2
  refine Finsupp.ext fun i => ?_
  rw [Subsingleton.elim i 0, QuantumInvariant.twoRho_typeA_one, Finsupp.single_eq_same]

/-- The value of the closure of a bottom tangle in the plane. -/
theorem isQuantumLinkInvariant_slTwo {n : ℕ} {w : List (List Diagram.Elementary)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hw : IsClosureLink w n L) :
    IsQuantumLinkInvariant k (comul k (CartanDatum.typeA 1) (halfParameter k))
      (counit k (CartanDatum.typeA 1) (halfParameter k))
      (antipode k (CartanDatum.typeA 1) (halfParameter k)) (slTwoRMatrix k) (slTwoRibbon k) L
      (fun _ => slTwoPlane k)
      (Hadic.completedPowerForm k (fun _ => (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ 0 0 ∘ₗ
            (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap) +
        ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) • (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ 1 1 ∘ₗ
          (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap))
        (universalInvariant k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_fin_one _)
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ w n)) := by
  refine ⟨isAntipode_antipode k _ _, isRibbonElement_slTwo k, w, hw, ?_⟩
  beta_reduce
  rw [quantumCharacter_slTwoPlane, drinfeldElement_mul_inverse_slTwo, universalInvariant,
    rootK_neg_twoRho_typeA_one]

omit [Algebra ℚ k] in
/-- In order one the form of a linear combination is the linear combination of the forms. -/
theorem completedPowerForm_smul_add_smul {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (a b : k⟦X⟧) (f g : A →ₗ[k⟦X⟧] k⟦X⟧) (z : Hadic.completedPower k A 1) :
    Hadic.completedPowerForm k (fun _ => a • f + b • g) z =
      a * Hadic.completedPowerForm k (fun _ => f) z +
        b * Hadic.completedPowerForm k (fun _ => g) z := by
  have h : Hadic.completedPowerForm k (fun _ : Fin 1 => a • f + b • g) =
      a • Hadic.completedPowerForm k (fun _ => f) + b • Hadic.completedPowerForm k (fun _ => g) :=
    Hadic.CoreSanity.completedPower_linearMap_ext k fun x => by
      simp only [Hadic.CoreSanity.completedPowerForm_tprod, Finset.univ_unique,
        Finset.prod_singleton, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  exact LinearMap.congr_fun h z

omit [Algebra ℚ k] in
/-- In order one the value of a form at `1`. -/
theorem completedPowerForm_one_one {A : Type*} [Ring A] [Algebra k⟦X⟧ A] (f : A →ₗ[k⟦X⟧] k⟦X⟧) :
    Hadic.completedPowerForm k (fun _ : Fin 1 => f) 1 = f 1 := by
  rw [← map_one (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin 1, A)), PiTensorProduct.one_def]
  exact Hadic.CoreSanity.completedPowerForm_one k f 1

omit [Algebra ℚ k] in
/-- The tensor square of a linear combination of two forms. -/
theorem completedPowerForm_two_smul_add_smul {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (a b : k⟦X⟧) (f g : A →ₗ[k⟦X⟧] k⟦X⟧) (z : Hadic.completedTensor k A A) :
    Hadic.completedPowerForm k (fun _ => a • f + b • g)
        (Hadic.UniversalInvariantSanity.pairPower k z) =
      a ^ 2 * Hadic.completedTensorForm k f f z + a * b * Hadic.completedTensorForm k f g z +
        b * a * Hadic.completedTensorForm k g f z + b ^ 2 * Hadic.completedTensorForm k g g z := by
  have h : Hadic.completedPowerForm k (fun _ : Fin 2 => a • f + b • g) ∘ₗ
        Hadic.UniversalInvariantSanity.pairPower k =
      a ^ 2 • Hadic.completedTensorForm k f f + (a * b) • Hadic.completedTensorForm k f g +
        (b * a) • Hadic.completedTensorForm k g f + b ^ 2 • Hadic.completedTensorForm k g g :=
    Hadic.completedTensor_linearMap_ext k fun x y => by
      simp only [LinearMap.comp_apply, Hadic.UniversalInvariantSanity.pairPower_tmul,
        Hadic.CoreSanity.completedPowerForm_tprod, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Hadic.completedTensorForm_tmul]
      ring
  exact LinearMap.congr_fun h z

/-- For `U_h(𝔰𝔩₂)` the trivial knot with framing `0`, coloured by the plane, has the invariant
`[2] = v + v⁻¹`, where `v = e^{h/2}`. -/
theorem isQuantumLinkInvariant_slTwo_unknot
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.toLink.IsotopicB Knot.unknot.toSphere) (hf : K.framing 0 = 0) :
    IsQuantumLinkInvariant k (comul k (CartanDatum.typeA 1) (halfParameter k))
      (counit k (CartanDatum.typeA 1) (halfParameter k))
      (antipode k (CartanDatum.typeA 1) (halfParameter k)) (slTwoRMatrix k) (slTwoRibbon k) K
      (fun _ => slTwoPlane k)
      (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) +
        (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) := by
  convert isQuantumLinkInvariant_slTwo k
    ((BottomClosureSanity.isClosureLink_trivial_one_iff K).2 ⟨hK, hf⟩) using 1
  rw [UhInvariantSanity.universalInvariant_trivial_one, completedPowerForm_one_one]
  simp [add_comm]

/-- For `U_h(𝔰𝔩₂)` the trivial knot with framing `1`, coloured by the plane, has the invariant
`v^{3/2} (v + v⁻¹)`, where `v = e^{h/2}`. -/
theorem isQuantumLinkInvariant_slTwo_kink
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.toLink.IsotopicB Knot.unknot.toSphere) (hf : K.framing 0 = 1) :
    IsQuantumLinkInvariant k (comul k (CartanDatum.typeA 1) (halfParameter k))
      (counit k (CartanDatum.typeA 1) (halfParameter k))
      (antipode k (CartanDatum.typeA 1) (halfParameter k)) (slTwoRMatrix k) (slTwoRibbon k) K
      (fun _ => slTwoPlane k)
      (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))) : k⟦X⟧ˣ) : k⟦X⟧) *
        (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) +
          (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) := by
  convert isQuantumLinkInvariant_slTwo k
    ((BottomClosureSanity.isClosureLink_kink_iff K).2 ⟨hK, hf⟩) using 1
  rw [completedPowerForm_smul_add_smul, UhInvariantSanity.vectorRep_universalInvariant_kink,
    UhInvariantSanity.vectorRep_universalInvariant_kink, if_pos rfl, if_pos rfl]
  ring

/-- For `U_h(𝔰𝔩₂)` two unknotted circles with linking number `-1` and framing `0`, both coloured
by the plane, have the invariant `[4] = v³ + v + v⁻¹ + v⁻³`, where `v = e^{h/2}`. -/
theorem isQuantumLinkInvariant_slTwo_clasp :
    IsQuantumLinkInvariant k (comul k (CartanDatum.typeA 1) (halfParameter k))
      (counit k (CartanDatum.typeA 1) (halfParameter k))
      (antipode k (CartanDatum.typeA 1) (halfParameter k)) (slTwoRMatrix k) (slTwoRibbon k)
      { toLink := Kirby.flatHopf.mirror.toSphere, framing := fun _ => 0 } (fun _ => slTwoPlane k)
      (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) ^ 3 + ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) +
        (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) +
        (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 3) := by
  convert isQuantumLinkInvariant_slTwo k BottomClosureSanity.isClosureLink_clasp using 1
  have h : Hadic.tensorRep k (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
      (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
      (Hadic.claspElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
        (slTwoRMatrix k)) = _ :=
    tensorRep_claspElement_rMatrixOp_singleton k (CartanDatum.typeA 1) (halfParameter k)
      (CartanDatum.isFiniteType_fin_one _) 0
  rw [show (CartanDatum.typeA 1).d 0 = 1 from rfl, pow_one] at h
  rw [UhInvariantSanity.universalInvariant_clasp, completedPowerForm_two_smul_add_smul]
  simp only [Hadic.completedTensorForm_entry_tensorRep]
  rw [h]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul]
  have key : ∀ x y : k⟦X⟧, x * y = 1 → x ^ 3 + x + y + y ^ 3 =
      y ^ 2 * y + y * x * x + x * y * x + x ^ 2 * (y * (1 + (x - y) ^ 2)) := fun x y h => by
    linear_combination (-x ^ 3 + 2 * x ^ 2 * y - x - x * y ^ 2 - y) * h
  refine (key _ _ (q k (halfParameter k)).mul_inv).trans ?_
  ring

end SlTwo

end ComplementaryLemmas.LinkInvariant

end
