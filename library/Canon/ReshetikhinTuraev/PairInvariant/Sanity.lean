import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Manifold.Models.ClosedBallSignature
import Canon.Manifold.OrientedBoundary.Sanity
import Canon.Manifold.Signature.Sanity
import Canon.ReshetikhinTuraev.Invariant.Sanity
import Canon.ReshetikhinTuraev.PairInvariant

/-!
# Tests for the Witten–Reshetikhin–Turaev invariant of a pair `(M, [W])`

The factor `ReshetikhinTuraev.signatureWeight` and the relation
`ReshetikhinTuraev.IsPairInvariant` between a 3-manifold, a 4-manifold that it bounds and a
scalar are tested as follows.

* The weight of a signature.  The signature `0` has the weight `1`, the signatures `1` and `-1`
  have the weights `D / Δ` and `Δ / D`, and the weight of a sum is the product of the weights.
  The weight cancels the correction of a surgery presentation: the weight of the signature of
  the linking matrix of a framed link times the normalised sum of the link is the sum over the
  colourings times `D ^ (-m - 1)`.  The weight does not depend on the representatives of the
  simple objects.  In a modular category over an algebraically closed field the weight of the
  signature `1` is also `Δ⁺ / D`, the other Gauss sum divided by `D`.  Numbers: `(2 D / 3) ^ s`
  for the line with twist `6` and dimension `3`; `D ^ s` for vector spaces; `15`, an element of
  order `8` of the field with `17` elements, for the semion category with `D = 6`; over the
  complex numbers, where the semion category has `Δ = 1 - i`, the signature `2` has the weight
  `i` for either square root `D` of the dimension `2`, stated together with the invariant `1`
  of the empty 3-manifold with the 4-torus.
* The relation.  A pair with an invariant consists of a compact manifold of dimension 3 and a
  compact manifold of dimension 4 of which it is the oriented boundary, the category is modular and
  `D ^ 2` is its dimension.  The invariant does not depend on the map onto the boundary, and
  it is unique when the signature of the 4-manifold and the invariant of the 3-manifold are.
  With a bounding 4-manifold of signature zero and no other, the invariants of the pair are the
  Reshetikhin–Turaev invariants of the 3-manifold; a second bounding 4-manifold whose signature
  is greater by `t` multiplies the invariant by the weight of `t`.  The 3-sphere with the
  closed 4-ball has the invariant `D⁻¹`: `1` and no other scalar for vector spaces and `D = 1`,
  `-1` for `D = -1`, and `3` for the semion category with `D = 6`; so has the 3-sphere with
  the reversed orientation with the ball with the reversed orientation.  The empty 3-manifold
  with the 4-torus, a closed 4-manifold of signature zero, has exactly the invariant `1`; with
  the complex projective plane, of signature one, exactly `D / Δ`: this is `-1` for vector
  spaces and `D = -1`, and a primitive eighth root of unity for the semion category over the
  complex numbers.  For a 3-manifold presented by surgery along a framed link with `m`
  components and a bounding 4-manifold whose signature is that of the linking matrix, as the
  trace of the surgery, the sum over the colourings times `D ^ (-m - 1)` is an invariant of the
  pair.
* Outside the domain: the 3-sphere with the 4-torus, which has no boundary, and the 3-sphere
  with the reversed orientation with the 4-ball, of which it is not the oriented boundary, give
  no invariant; nor do a scalar `D` that is no square root of the dimension and a category that
  is not modular.
-/

namespace ReshetikhinTuraev

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat groupCohomology braidClosureValue
open Manifold.SignatureTest
open scoped Manifold ContDiff

section Weight

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C] {I : Type*}
  [Fintype I] (θ : 𝟭 C ≅ 𝟭 C) (V : I → C) (D : k)

/-- Value. The weight of the signature `0` is `1`. -/
theorem signatureWeight_zero : signatureWeight k θ V D 0 = 1 :=
  zpow_zero _

/-- Value. The weight of the signature `1` is `D / Δ`. -/
theorem signatureWeight_one : signatureWeight k θ V D 1 = D / gaussSumInv k θ V := by
  rw [signatureWeight, zpow_one, div_eq_mul_inv]

/-- Value. The weight of the signature `-1` is `Δ / D`. -/
theorem signatureWeight_neg_one : signatureWeight k θ V D (-1) = gaussSumInv k θ V / D := by
  rw [signatureWeight, zpow_neg_one, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]

/-- Property. The weight of the opposite signature is the inverse weight. -/
theorem signatureWeight_neg (s : ℤ) :
    signatureWeight k θ V D (-s) = (signatureWeight k θ V D s)⁻¹ :=
  zpow_neg _ _

/-- Property. The weight of a sum of signatures is the product of the weights, when `D` and `Δ`
are invertible. -/
theorem signatureWeight_add (hD : D ≠ 0) (hΔ : gaussSumInv k θ V ≠ 0) (s t : ℤ) :
    signatureWeight k θ V D (s + t) = signatureWeight k θ V D s * signatureWeight k θ V D t :=
  zpow_add₀ (mul_ne_zero hD (inv_ne_zero hΔ)) s t

/-- Property (the trace of a surgery).  The weight of the signature of the linking matrix of
the closure `L` of a braid word cancels the correction in the normalised sum of `L`: the
product is `D ^ (-m - 1) * ∑_λ (∏_c dim V_(λ c)) * F(L, λ)`, with `m` the number of components
of `L`. -/
theorem signatureWeight_mul_ofFamily [HasBiproduct V] (hD : D ≠ 0)
    (hΔ : gaussSumInv k θ V ≠ 0) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    signatureWeight k θ V D (signature w) * ofFamily k θ V D w =
      D ^ (-(Fintype.card (Component w) : ℤ) - 1) * kirbySum k θ V w := by
  unfold signatureWeight ofFamily
  generalize signature w = s
  generalize (Fintype.card (Component w) : ℤ) = m
  generalize kirbySum k θ V w = K
  generalize gaussSumInv k θ V = Δ at hΔ ⊢
  rw [mul_zpow, inv_zpow, show -s - m - 1 = -s + (-m - 1) by ring, zpow_add₀ hD, zpow_neg]
  have h1 : Δ ^ s ≠ 0 := zpow_ne_zero _ hΔ
  have h2 : D ^ s ≠ 0 := zpow_ne_zero _ hD
  field_simp

/-- Independence of the family. The weight does not change when the family is reindexed along
a bijection and its members are replaced by isomorphic objects. -/
theorem signatureWeight_eq_of_equiv {I' : Type*} [Fintype I'] (V' : I' → C) (σ : I ≃ I')
    (e : ∀ i, V' (σ i) ≅ V i) (s : ℤ) :
    signatureWeight k θ V D s = signatureWeight k θ V' D s := by
  have hΔ : gaussSumInv k θ V = gaussSumInv k θ V' := by
    unfold gaussSumInv
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    rw [twistScalar_eq_of_iso k θ (e i), ribbonScalarDim_eq_of_iso k θ (e i)]
  rw [signatureWeight, signatureWeight, hΔ]

/-- Independence of the representatives. Let `V` be a finite family of simple objects, pairwise
non-isomorphic, that contains an isomorphic copy of every simple object.  Then the weight
computed with the chosen representatives of the classes of simple objects is the weight
computed with the family `V`. -/
theorem signatureWeight_eq_of_complete [Fintype (SimpleClass C)] [∀ i, Simple (V i)]
    (hinj : ∀ i j, Nonempty (V i ≅ V j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ V i)) (s : ℤ) :
    signatureWeight k θ (fun a : SimpleClass C => a.out) D s = signatureWeight k θ V D s :=
  (signatureWeight_eq_of_equiv k θ V D _ (SimpleClass.equivOfComplete V hinj hsurj)
    (fun j => Classical.choice (SimpleClass.nonempty_out_mk_iso (V j))) s).symm

end Weight

section WeightModular

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : k} [Fintype (SimpleClass C)]

/-- Property. In a modular category over an algebraically closed field, with `D` a square root
of the dimension, the sum `Δ` over the simple objects is not zero. -/
theorem gaussSumInv_ne_zero_of_isModular (h : IsModular k θ) :
    gaussSumInv k θ (fun a : SimpleClass C => a.out) ≠ 0 := by
  have hprod := h.gaussSum_mul_gaussSum k
  rw [h.1.gaussSum_eq_sum k, h.1.gaussSum_eq_sum k] at hprod
  intro h0
  refine premodularDim_ne_zero_of_isModular k h ?_
  rw [← hprod]
  convert mul_zero _ using 2
  rw [← h0]
  simp [gaussSumInv]

/-- Value. In a modular category over an algebraically closed field, with `D` a square root of
the dimension, the weight of the signature `s` is `(Δ⁺ / D) ^ s`, with `Δ⁺ = ∑_a θ_a (dim X_a)²`
the other Gauss sum: the product of the two Gauss sums is `D²`. -/
theorem signatureWeight_of_isModular (h : IsModular k θ) (hD : D ^ 2 = premodularDim k θ)
    (s : ℤ) :
    signatureWeight k θ (fun a : SimpleClass C => a.out) D s = (gaussSum k θ 1 / D) ^ s := by
  have hD0 : D ≠ 0 := fun h0 => premodularDim_ne_zero_of_isModular k h (by rw [← hD, h0]; simp)
  have hΔ0 := gaussSumInv_ne_zero_of_isModular k h
  have hΔ : gaussSum k θ (-1) = gaussSumInv k θ (fun a : SimpleClass C => a.out) := by
    rw [h.1.gaussSum_eq_sum k]
    simp [gaussSumInv]
  have hprod := h.gaussSum_mul_gaussSum k
  rw [← hD, hΔ] at hprod
  rw [signatureWeight]
  congr 1
  rw [eq_div_iff hD0, mul_assoc, mul_comm _ D, ← mul_assoc, ← sq, ← hprod,
    mul_assoc, mul_inv_cancel₀ hΔ0, mul_one]

end WeightModular

section WeightExamples

/-- Value. For the line with twist `6` and dimension `3`, where `Δ = 3 / 2`, the weight of the
signature `s` is `(2 D / 3) ^ s`. -/
theorem signatureWeight_line (D : ℚ) (s : ℤ) :
    signatureWeight ℚ lineTwist lineFamily D s = (2 * D / 3) ^ s := by
  rw [signatureWeight, gaussSumInv_line]
  congr 1
  field_simp

/-- Value. For the line with twist `6` and dimension `3` and `D = 3`, the signatures `1`, `-1`
and `2` have the weights `2`, `1 / 2` and `4`. -/
theorem signatureWeight_line_three :
    signatureWeight ℚ lineTwist lineFamily 3 1 = 2 ∧
      signatureWeight ℚ lineTwist lineFamily 3 (-1) = 1 / 2 ∧
      signatureWeight ℚ lineTwist lineFamily 3 2 = 4 := by
  simp only [signatureWeight_line]
  norm_num

/-- Value. For finite-dimensional vector spaces with the trivial twist, where `Δ = 1`, the
weight of the signature `s` is `D ^ s`. -/
theorem signatureWeight_fgModuleCat (k : Type u) [Field k]
    [Fintype (SimpleClass (FGModuleCat.{u} k))] (D : k) (s : ℤ) :
    signatureWeight k (Iso.refl (𝟭 (FGModuleCat.{u} k)))
      (fun a : SimpleClass (FGModuleCat.{u} k) => a.out) D s = D ^ s := by
  rw [signatureWeight, gaussSumInv_fgModuleCat, inv_one, mul_one]

attribute [local instance] fact_prime_seventeen

/-- Value. In the semion category over the field with `17` elements the sum `Δ` is
`1 + 4⁻¹ = 14`. -/
theorem gaussSumInv_semion :
    gaussSumInv (ZMod 17) (VecG.twist semion)
      (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) = 14 := by
  unfold gaussSumInv
  simp only [VecG.twistScalar_twist_single, VecG.ribbonScalarDim_twist_single, one_pow, mul_one,
    ← Units.val_inv_eq_inv_val]
  decide

/-- Value. In the semion category over the field with `17` elements, with `D = 6`, the
signature `1` has the weight `15 = 6 * 14⁻¹`, the signature `-1` has the weight `8`, and the
signature `8` has the weight `1`: the weight of the signature `1` has order `8`. -/
theorem signatureWeight_semion :
    signatureWeight (ZMod 17) (VecG.twist semion)
        (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) 6 1 = 15 ∧
      signatureWeight (ZMod 17) (VecG.twist semion)
        (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) 6 (-1) = 8 ∧
      signatureWeight (ZMod 17) (VecG.twist semion)
        (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) 6 4 = 16 ∧
      signatureWeight (ZMod 17) (VecG.twist semion)
        (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) 6 8 = 1 := by
  have h14 : (14 : ZMod 17)⁻¹ = 11 := inv_eq_of_mul_eq_one_right (by decide)
  have h15 : (15 : ZMod 17)⁻¹ = 8 := inv_eq_of_mul_eq_one_right (by decide)
  have h1 : (6 : ZMod 17) * 11 = 15 := by decide
  simp only [signatureWeight, gaussSumInv_semion, h14, h1, zpow_one, zpow_neg, h15]
  refine ⟨trivial, trivial, ?_, ?_⟩
  · rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
    decide
  · rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) by norm_num, zpow_natCast]
    decide

end WeightExamples

section Relation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : k}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  [IsManifold J 1 W] {oW : Manifold.Orientation J W} {j : M → W} {z : k}

section General

attribute [local instance] fact_prime_seventeen

variable [IsManifold I 1 M] {oM : Manifold.Orientation I M}

/-- Property. The 3-manifold of a pair with an invariant is the oriented boundary of the
4-manifold. -/
theorem IsPairInvariant.isBoundary (h : IsPairInvariant k θ D oM j oW z) :
    oM.IsBoundary j oW :=
  h.1

/-- Property. The boundary of the 4-manifold of a pair with an invariant is the image of the
3-manifold. -/
theorem IsPairInvariant.range_eq (h : IsPairInvariant k θ D oM j oW z) :
    Set.range j = J.boundary W :=
  h.1.2.2.1

/-- Property. A category that gives an invariant of a pair is modular. -/
theorem IsPairInvariant.isModular (h : IsPairInvariant k θ D oM j oW z) : IsModular k θ := by
  obtain ⟨-, s, τ, _, -, hτ, -⟩ := h
  exact hτ.isModular

/-- Property. The scalar `D` of an invariant of a pair is a square root of the dimension of the
category. -/
theorem IsPairInvariant.sq_eq (h : IsPairInvariant k θ D oM j oW z) :
    D ^ 2 = premodularDim k θ := by
  obtain ⟨-, s, τ, _, -, hτ, -⟩ := h
  exact hτ.sq_eq

/-- Property. The first manifold of a pair with an invariant has dimension 3. -/
theorem IsPairInvariant.finrank_eq (h : IsPairInvariant k θ D oM j oW z) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨-, s, τ, _, -, hτ, -⟩ := h
  exact hτ.finrank_eq

/-- Property. The second manifold of a pair with an invariant has dimension 4. -/
theorem IsPairInvariant.finrank_eq_four (h : IsPairInvariant k θ D oM j oW z) :
    Module.finrank ℝ E' = 4 := by
  obtain ⟨-, s, τ, _, hs, -, -⟩ := h
  exact IsSignature.finrank_eq hs

/-- Property. The first manifold of a pair with an invariant is compact. -/
theorem IsPairInvariant.compactSpace (h : IsPairInvariant k θ D oM j oW z) : CompactSpace M := by
  obtain ⟨-, s, τ, _, -, hτ, -⟩ := h
  exact hτ.compactSpace

/-- Independence of the map.  The invariant of a pair does not depend on the map by which the
3-manifold is the oriented boundary of the 4-manifold. -/
theorem IsPairInvariant.of_isBoundary {j' : M → W} (h : IsPairInvariant k θ D oM j oW z)
    (hj' : oM.IsBoundary j' oW) : IsPairInvariant k θ D oM j' oW z :=
  ⟨hj', h.2⟩

/-- Uniqueness.  If the 4-manifold has at most one signature and the 3-manifold at most one
Reshetikhin–Turaev invariant, the pair has at most one invariant. -/
theorem IsPairInvariant.unique
    (hσ : ∀ s s' : ℤ, Manifold.IsSignature 1 oW s → Manifold.IsSignature 1 oW s' → s = s')
    (hτ : ∀ τ τ' : k, IsInvariant k θ D M oM τ → IsInvariant k θ D M oM τ' → τ = τ') {z' : k}
    (h : IsPairInvariant k θ D oM j oW z) (h' : IsPairInvariant k θ D oM j oW z') : z = z' := by
  obtain ⟨-, s, τ, inst, hs, ht, rfl⟩ := h
  obtain ⟨-, s', τ', inst', hs', ht', rfl⟩ := h'
  obtain rfl : inst = inst' := Subsingleton.elim _ _
  rw [hσ s s' hs hs', hτ τ τ' ht ht']

/-- Independence of the representatives.  Let `V` be a finite family of simple objects, pairwise
non-isomorphic, that contains an isomorphic copy of every simple object.  Then the invariants
of a pair are the products of the weight `(D Δ⁻¹) ^ σ` of a signature of the 4-manifold, with
`Δ` computed with the family `V`, and a Reshetikhin–Turaev invariant of the 3-manifold, its
oriented boundary: the chosen representatives of the classes of simple objects do not
matter. -/
theorem isPairInvariant_iff_of_complete {I₀ : Type*} [Fintype I₀] (V : I₀ → C)
    [∀ i, Simple (V i)] (hinj : ∀ i j, Nonempty (V i ≅ V j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ V i)) :
    IsPairInvariant k θ D oM j oW z ↔ oM.IsBoundary j oW ∧ ∃ (s : ℤ) (τ : k),
      Manifold.IsSignature 1 oW s ∧ IsInvariant k θ D M oM τ ∧
        z = (D * (∑ i, (twistScalar k θ (V i))⁻¹ * ribbonScalarDim k θ (V i) ^ 2)⁻¹) ^ s * τ := by
  constructor
  · rintro ⟨hj, s, τ, inst, hs, hτ, rfl⟩
    exact ⟨hj, s, τ, hs, hτ, by rw [signatureWeight_eq_of_complete k θ V D hinj hsurj]; rfl⟩
  · rintro ⟨hj, s, τ, hs, hτ, rfl⟩
    have inst : Fintype (SimpleClass C) :=
      Fintype.ofEquiv _ (SimpleClass.equivOfComplete V hinj hsurj)
    exact ⟨hj, s, τ, inst, hs, hτ,
      by rw [signatureWeight_eq_of_complete k θ V D hinj hsurj]; rfl⟩

/-- Central charge one.  If `D` is not zero and is the sum `Δ`, as for a category of
multiplicative central charge `1`, the weight is trivial: the invariants of a pair are the
Reshetikhin–Turaev invariants of the 3-manifold, when it is the oriented boundary of the
4-manifold and that has a signature. -/
theorem isPairInvariant_iff_of_gaussSumInv_eq [hfin : Fintype (SimpleClass C)] (hD : D ≠ 0)
    (hΔ : gaussSumInv k θ (fun a : SimpleClass C => a.out) = D) :
    IsPairInvariant k θ D oM j oW z ↔ oM.IsBoundary j oW ∧
      (∃ s : ℤ, Manifold.IsSignature 1 oW s) ∧ IsInvariant k θ D M oM z := by
  have hw : ∀ s : ℤ, signatureWeight k θ (fun a : SimpleClass C => a.out) D s = 1 := fun s => by
    rw [signatureWeight, hΔ, mul_inv_cancel₀ hD, one_zpow]
  constructor
  · rintro ⟨hj, s, τ, inst, hs, hτ, rfl⟩
    obtain rfl : inst = hfin := Subsingleton.elim _ _
    exact ⟨hj, ⟨s, hs⟩, by rwa [hw, one_mul]⟩
  · rintro ⟨hj, ⟨s, hs⟩, hτ⟩
    exact ⟨hj, s, z, hfin, hs, hτ, by rw [hw, one_mul]⟩

/-- The case of signature zero gives the Reshetikhin–Turaev invariant back.  If the 4-manifold
has the signature `0` and no other, the invariants of the pair of it and its oriented boundary
are the invariants of the 3-manifold. -/
theorem isPairInvariant_iff_of_isSignature_iff (hj : oM.IsBoundary j oW)
    (hW : ∀ s : ℤ, Manifold.IsSignature 1 oW s ↔ s = 0) :
    IsPairInvariant k θ D oM j oW z ↔ IsInvariant k θ D M oM z := by
  constructor
  · rintro ⟨-, s, τ, _, hs, hτ, rfl⟩
    rwa [(hW s).1 hs, signatureWeight_zero, one_mul]
  · intro h
    have := h.isModular.2.1
    exact ⟨hj, 0, z, Fintype.ofFinite _, (hW 0).2 rfl, h,
      by rw [signatureWeight_zero, one_mul]⟩

/-- The class of the 4-manifold enters through its signature.  Let the 3-manifold be the
oriented boundary of two 4-manifolds, the first with the signature `s` and no other, the second
with the signature `s + t`, as the connected sum of the first with a closed 4-manifold of
signature `t`.  Then the invariant of the pair with the second is the weight of `t` times the
invariant of the pair with the first, when `D` and `Δ` are invertible. -/
theorem IsPairInvariant.of_isSignature_add [hfin : Fintype (SimpleClass C)] (hD : D ≠ 0)
    (hΔ : gaussSumInv k θ (fun a : SimpleClass C => a.out) ≠ 0)
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
    [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''} {W' : Type*} [TopologicalSpace W']
    [ChartedSpace H'' W'] [IsManifold J' 1 W'] {oW' : Manifold.Orientation J' W'} {j' : M → W'}
    {s t : ℤ} (h : IsPairInvariant k θ D oM j oW z)
    (hs : ∀ s' : ℤ, Manifold.IsSignature 1 oW s' → s' = s) (hj' : oM.IsBoundary j' oW')
    (hs' : Manifold.IsSignature 1 oW' (s + t)) :
    IsPairInvariant k θ D oM j' oW'
      (signatureWeight k θ (fun a : SimpleClass C => a.out) D t * z) := by
  obtain ⟨-, s₀, τ, inst, hs₀, hτ, rfl⟩ := h
  obtain rfl : inst = hfin := Subsingleton.elim _ _
  obtain rfl := hs s₀ hs₀
  refine ⟨hj', s₀ + t, τ, inst, hs', hτ, ?_⟩
  rw [signatureWeight_add k θ _ D hD hΔ]
  ring

/-- Non-example. A 4-manifold without boundary gives no invariant with a non-empty
3-manifold. -/
theorem not_isPairInvariant_of_boundaryless [BoundarylessManifold J W] [Nonempty M] :
    ¬ IsPairInvariant k θ D oM j oW z := fun h =>
  Manifold.Orientation.not_isBoundary_of_boundaryless h.isBoundary

/-- Non-example. For vector spaces over the rationals, `2` is not a square root of the
dimension `1`, so no scalar is an invariant of a pair computed with `D = 2`. -/
theorem not_isPairInvariant_fgModuleCat_two {z : ℚ} :
    ¬ IsPairInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) 2 oM j oW z := fun h => by
  have h2 := h.sq_eq
  rw [premodularDim_fgModuleCat_refl] at h2
  norm_num at h2

/-- Non-example. Graded vector spaces of the group with two elements with the trivial associator
and braiding form a symmetric category, which is not modular: it gives no invariant of a
pair. -/
theorem not_isPairInvariant_vecG_one (D z : ZMod 17) :
    ¬ IsPairInvariant (ZMod 17)
      (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 17)ˣ)) D oM j oW z :=
  fun h => by
    have h2 := h.isModular
    rw [VecG.isModular_twist_iff] at h2
    exact absurd (h2 semionGen fun _ => rfl) (by decide)

end General

section Surgery

variable [IsManifold I ∞ M] {oM : Manifold.Orientation I M}

/-- Value (the trace of a surgery).  Let the 3-manifold be obtained from the 3-sphere by
surgery along the closure `L` of a braid word, with `m` components, and let it be the oriented
boundary of a 4-manifold with the signature of the linking matrix of `L`, as the 4-ball with
2-handles attached along `L` is.  Then `D ^ (-m - 1) * ∑_λ (∏_c dim X_(λ c)) * F(L, λ)`, the
sum over the colourings with no correction, is an invariant of the pair. -/
theorem IsPairInvariant.of_isClosureSurgery [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) (hD0 : D ≠ 0)
    (hΔ : gaussSumInv k θ (fun a : SimpleClass C => a.out) ≠ 0) {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : Braid.IsClosureSurgery w M oM)
    (hj : oM.IsBoundary j oW) (hW : Manifold.IsSignature 1 oW (signature w)) :
    IsPairInvariant k θ D oM j oW
      (D ^ (-(Fintype.card (Component w) : ℤ) - 1) *
        kirbySum k θ (fun a : SimpleClass C => a.out) w) :=
  ⟨hj, signature w, braidClosureValue k θ D w, ‹_›, hW,
    IsInvariant.of_isClosureSurgery hθ hS hD hw,
    (signatureWeight_mul_ofFamily k θ _ D hD0 hΔ w).symm⟩

end Surgery

section Sphere

open Manifold

/-- Example. With the closed unit ball of `ℝ⁴`, whose oriented boundary the 3-sphere is by the
inclusion, the invariants of the pair are the Reshetikhin–Turaev invariants of the 3-sphere:
the ball has the signature zero. -/
theorem isPairInvariant_sphere_closedBall_iff :
    IsPairInvariant k θ D (sphereOrientation 3) (ClosedBall.sphereInclusion 3)
        (ClosedBall.orientation 4) z ↔
      IsInvariant k θ D (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (sphereOrientation 3) z :=
  isPairInvariant_iff_of_isSignature_iff Orientation.isBoundary_sphere_closedBall_four
    ClosedBall.isSignature_four_iff

/-- **The 3-sphere with the 4-ball** has the invariant `D⁻¹`, for every modular category and
every square root `D` of its dimension. -/
theorem isPairInvariant_sphere_closedBall (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ) :
    IsPairInvariant k θ D (sphereOrientation 3) (ClosedBall.sphereInclusion 3)
      (ClosedBall.orientation 4) D⁻¹ :=
  isPairInvariant_sphere_closedBall_iff.2 (isInvariant_sphere k θ D hθ hS hD)

/-- Example. The 3-sphere and the 4-ball, both with the reversed orientation, form a pair,
whose invariants are the Reshetikhin–Turaev invariants of the 3-sphere with the reversed
orientation. -/
theorem isPairInvariant_neg_sphere_neg_closedBall_iff :
    IsPairInvariant k θ D (-sphereOrientation 3) (ClosedBall.sphereInclusion 3)
        (-ClosedBall.orientation 4) z ↔
      IsInvariant k θ D (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (-sphereOrientation 3) z :=
  isPairInvariant_iff_of_isSignature_iff
    (Orientation.isBoundary_neg_iff.2 Orientation.isBoundary_sphere_closedBall_four) fun s => by
      rw [isSignature_neg_iff, ClosedBall.isSignature_four_iff, neg_eq_zero]

/-- Non-example. The 3-sphere with the reversed orientation is not the oriented boundary of the
4-ball with its standard orientation: the two have no invariant, though the sphere with the
reversed orientation has a Reshetikhin–Turaev invariant. -/
theorem not_isPairInvariant_neg_sphere_closedBall :
    ¬ IsPairInvariant k θ D (-sphereOrientation 3) (ClosedBall.sphereInclusion 3)
      (ClosedBall.orientation 4) z := fun h =>
  Orientation.not_isBoundary_neg_sphere_closedBall_four h.isBoundary

/-- Non-example. The 3-sphere with the flat 4-torus, a closed 4-manifold of signature zero,
has no invariant, by any map: the torus has no boundary. -/
theorem not_isPairInvariant_sphere_flatTorus
    (j : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → FlatTorus 4) :
    ¬ IsPairInvariant k θ D (sphereOrientation 3) j (FlatTorus.orientation 4) z :=
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  not_isPairInvariant_of_boundaryless

/-- Example. The empty open subset of the 3-sphere, an empty 3-manifold, with the flat 4-torus,
a closed 4-manifold of signature zero, has the invariant `1` and no other, for every modular
category and every square root `D` of its dimension. -/
theorem isPairInvariant_bot_flatTorus_iff (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ)
    (j : (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
      FlatTorus 4) (z : k) :
    IsPairInvariant k θ D ((sphereOrientation 3).restrictOpens ⊥) j
      (FlatTorus.orientation 4) z ↔ z = 1 := by
  rw [isPairInvariant_iff_of_isSignature_iff (Orientation.isBoundary_bot_flatTorus j)
    isSignature_flatTorus_four_iff]
  exact isInvariant_bot_iff k θ D hθ hS hD z

end Sphere

end Relation

section CompactFourManifold

/-- Property. The 4-manifold of a pair with an invariant is compact: a manifold that is not
compact has no fundamental cycle, and so no signature. -/
theorem IsPairInvariant.compactSpace_fourManifold {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {oM : Manifold.Orientation I M}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {W : Type} [TopologicalSpace W]
    [T2Space W] [ChartedSpace H' W] [IsManifold J 1 W] {oW : Manifold.Orientation J W}
    {j : M → W} {z : k} (h : IsPairInvariant k θ D oM j oW z) : CompactSpace W := by
  obtain ⟨-, -, -, -, ⟨c, -, hc, -⟩, -⟩ := h
  exact Manifold.IsFundamentalCycle.compactSpace (d := 3) hc

end CompactFourManifold

section Examples

open Manifold

/-- Example. For finite-dimensional vector spaces with the trivial twist and `D = 1`, the
3-sphere with the 4-ball has the invariant `1` and no other scalar. -/
theorem isPairInvariant_fgModuleCat_one_sphere_closedBall_iff (k : Type u) [Field k] (z : k) :
    IsPairInvariant k (Iso.refl (𝟭 (FGModuleCat.{u} k))) 1 (sphereOrientation 3)
      (ClosedBall.sphereInclusion 3) (ClosedBall.orientation 4) z ↔ z = 1 := by
  rw [isPairInvariant_sphere_closedBall_iff]
  exact isInvariant_fgModuleCat_one_sphere_iff k z

/-- Example. For vector spaces over the rationals and the square root `D = -1` of the
dimension, the 3-sphere with the 4-ball has the invariant `-1`. -/
theorem isPairInvariant_fgModuleCat_neg_one_sphere_closedBall :
    IsPairInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) (-1) (sphereOrientation 3)
      (ClosedBall.sphereInclusion 3) (ClosedBall.orientation 4) (-1) :=
  isPairInvariant_sphere_closedBall_iff.2 isInvariant_fgModuleCat_neg_one_sphere

/-- Example. For vector spaces over the rationals and the square root `D = -1` of the
dimension, for which the weight of the signature `s` is `(-1) ^ s`, the empty 3-manifold with
the flat 4-torus has the invariant `1` and no other: the weight is that of the signature of the
torus. -/
theorem isPairInvariant_fgModuleCat_neg_one_bot_flatTorus_iff
    (j : (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
      FlatTorus 4) (z : ℚ) :
    IsPairInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) (-1)
      ((sphereOrientation 3).restrictOpens ⊥) j (FlatTorus.orientation 4) z ↔ z = 1 :=
  isPairInvariant_bot_flatTorus_iff (isModular_fgModuleCat_refl ℚ)
    (isSimpleObject_fgModuleCat_of_simple ℚ) (by rw [premodularDim_fgModuleCat_refl]; norm_num) j z

/-- Non-example. For vector spaces over the rationals and `D = 1`, the 3-sphere, whose
invariant is `1`, has no invariant with the flat 4-torus, whose signature is `0`: the sphere is
not the boundary of the torus. -/
theorem not_isPairInvariant_fgModuleCat_sphere_flatTorus
    (j : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → FlatTorus 4) (z : ℚ) :
    ¬ IsPairInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) 1 (sphereOrientation 3) j
      (FlatTorus.orientation 4) z :=
  not_isPairInvariant_sphere_flatTorus j

attribute [local instance] fact_prime_seventeen

/-- Example. For the semion category over the field with `17` elements, a modular category
with two simple objects, and the square root `D = 6` of its dimension `2`, the 3-sphere with
the 4-ball has the invariant `D⁻¹ = 3`. -/
theorem isPairInvariant_semion_sphere_closedBall :
    IsPairInvariant (ZMod 17) (VecG.twist semion) 6 (sphereOrientation 3)
      (ClosedBall.sphereInclusion 3) (ClosedBall.orientation 4) 3 :=
  isPairInvariant_sphere_closedBall_iff.2 isInvariant_semion_sphere

/-- Value at any signature.  For the semion category over the field with `17` elements and
`D = 6`, where `Δ = 14` and `D Δ⁻¹ = 15 = -2`: if the 3-sphere is the oriented boundary of a
4-manifold with a signature `s`, the pair has the invariant `(-2) ^ s * 3`, the weight of `s`
times the invariant `3` of the 3-sphere.  For the 4-ball this is `3`. -/
theorem isPairInvariant_semion_sphere_of_isSignature {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]
    {oW : Manifold.Orientation J W}
    {j : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → W}
    (hj : (sphereOrientation 3).IsBoundary j oW) {s : ℤ} (hs : Manifold.IsSignature 1 oW s) :
    IsPairInvariant (ZMod 17) (VecG.twist semion) 6 (sphereOrientation 3) j oW
      ((-2) ^ s * 3) := by
  have hfin := isModular_semion.2.1
  refine (isPairInvariant_iff_of_complete
    (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g)
    (fun _ _ h => VecG.single_iso_iff.1 h) (fun X _ => by
      obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple X
      exact ⟨X.deg i, ⟨(asIso (VecG.incl X i)).symm⟩⟩)).2
    ⟨hj, s, 3, hs, isInvariant_semion_sphere, ?_⟩
  have h := gaussSumInv_semion
  unfold gaussSumInv at h
  have h14 : (14 : ZMod 17)⁻¹ = 11 := inv_eq_of_mul_eq_one_right (by decide)
  rw [h, h14]
  congr 2

/-- Value. In the semion category over the complex numbers, whose simple objects have the
twists `1` and `i`, the sum `Δ` is `1 + i⁻¹ = 1 - i`. -/
theorem gaussSumInv_complex_semion :
    gaussSumInv ℂ (VecG.twist VecG.semion)
      (fun g => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) g) =
        1 - Complex.I := by
  unfold gaussSumInv
  simp only [VecG.twistScalar_twist_single, VecG.ribbonScalarDim_twist_single, one_pow, mul_one]
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, VecG.genTwo} := by decide
  rw [huniv, Finset.sum_pair VecG.one_ne_genTwo, VecG.semion_braid, VecG.semion_braid,
    if_neg (fun h => VecG.one_ne_genTwo h.1), if_pos ⟨rfl, rfl⟩]
  simp [VecG.imagUnit]
  ring

/-- Value at a signature other than zero.  For the semion category over the complex numbers,
where `Δ = 1 - i`, and either square root `D` of its dimension `2`: the empty 3-manifold with
the flat 4-torus has the invariant `1`, and the weight of the signature `2` is
`D ^ 2 / Δ ^ 2 = i`, the factor by which a closed 4-manifold of signature `2` in the place of
the torus multiplies that invariant (`IsPairInvariant.of_isSignature_add`).  The inverse
weight would give `-i`, and the weight with `Δ` in the place of `Δ⁻¹` would give `-4 i`. -/
theorem isPairInvariant_semion_bot_flatTorus_and_signatureWeight_two (D : ℂ) (hD : D ^ 2 = 2)
    (j : (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
      FlatTorus 4) :
    IsPairInvariant ℂ (VecG.twist VecG.semion) D ((sphereOrientation 3).restrictOpens ⊥) j
        (FlatTorus.orientation 4) 1 ∧
      signatureWeight ℂ (VecG.twist VecG.semion)
        (fun g => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) g) D 2 =
          Complex.I := by
  refine ⟨(isPairInvariant_bot_flatTorus_iff VecG.isModular_semion
    (isSimpleObject_vecG_of_simple VecG.semion) ?_ j 1).2 rfl, ?_⟩
  · rw [VecG.premodularDim_twist, hD]
    simp [Nat.card_eq_fintype_card]
  · have h1 : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
      linear_combination Complex.I_sq
    rw [signatureWeight, gaussSumInv_complex_semion, show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num,
      zpow_natCast, mul_pow, inv_pow, hD, h1, ← div_eq_mul_inv,
      div_eq_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
    linear_combination (2 : ℂ) * Complex.I_sq

end Examples

section ProjectivePlane

open Manifold

/-- The complex projective plane, with its complex orientation, has the signature `1` and no
other. -/
theorem isSignature_projectivePlane_iff (s : ℤ) :
    IsSignature 1 Kirby.ProjectivePlane.orientation s ↔ s = 1 :=
  ⟨fun h => (existsUnique_isSignature (by simp) _).unique h
    Kirby.ProjectivePlane.isSignature_orientation,
    fun h => h ▸ Kirby.ProjectivePlane.isSignature_orientation⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : k}

/-- Value at signature one.  The empty 3-manifold with the complex projective plane, a closed
4-manifold of signature one, has the invariant `D / Δ` and no other, for every modular category
and every square root `D` of its dimension. -/
theorem isPairInvariant_bot_projectivePlane_iff [hfin : Fintype (SimpleClass C)]
    (hθ : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ)
    (j : (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
      Kirby.ProjectivePlane) (z : k) :
    IsPairInvariant k θ D ((sphereOrientation 3).restrictOpens ⊥) j
        Kirby.ProjectivePlane.orientation z ↔
      z = D / gaussSumInv k θ (fun a : SimpleClass C => a.out) := by
  have hj : ((sphereOrientation 3).restrictOpens ⊥).IsBoundary j
      Kirby.ProjectivePlane.orientation := by
    have : IsEmpty (⊥ : TopologicalSpace.Opens
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := ⟨fun x => x.2⟩
    rw [Orientation.isBoundary_iff_of_isEmpty]
    simp
  constructor
  · rintro ⟨-, s, τ, inst, hs, hτ, rfl⟩
    obtain rfl : inst = hfin := Subsingleton.elim _ _
    rw [(isSignature_projectivePlane_iff s).1 hs, (isInvariant_bot_iff k θ D hθ hS hD τ).1 hτ,
      signatureWeight_one, mul_one]
  · rintro rfl
    exact ⟨hj, 1, 1, hfin, (isSignature_projectivePlane_iff 1).2 rfl,
      (isInvariant_bot_iff k θ D hθ hS hD 1).2 rfl, by rw [signatureWeight_one, mul_one]⟩

/-- Example. For vector spaces over the rationals and the square root `D = -1` of the dimension,
the empty 3-manifold with the complex projective plane has the invariant `-1` and no other. -/
theorem isPairInvariant_fgModuleCat_neg_one_bot_projectivePlane_iff
    (j : (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
      Kirby.ProjectivePlane) (z : ℚ) :
    IsPairInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) (-1)
      ((sphereOrientation 3).restrictOpens ⊥) j Kirby.ProjectivePlane.orientation z ↔ z = -1 := by
  have : Finite (SimpleClass (FGModuleCat.{0} ℚ)) := (isModular_fgModuleCat_refl ℚ).2.1
  have : Fintype (SimpleClass (FGModuleCat.{0} ℚ)) := Fintype.ofFinite _
  rw [isPairInvariant_bot_projectivePlane_iff (isModular_fgModuleCat_refl ℚ)
    (isSimpleObject_fgModuleCat_of_simple ℚ) (by rw [premodularDim_fgModuleCat_refl]; norm_num),
    gaussSumInv_fgModuleCat, div_one]

/-- Example. For the semion category over the complex numbers and a square root `D` of its
dimension `2`, the empty 3-manifold with the complex projective plane has the invariant
`D (1 + i) / 2` and no other: a primitive eighth root of unity. -/
theorem isPairInvariant_semion_bot_projectivePlane_iff (D : ℂ) (hD : D ^ 2 = 2)
    (j : (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
      Kirby.ProjectivePlane) (z : ℂ) :
    (IsPairInvariant ℂ (VecG.twist VecG.semion) D ((sphereOrientation 3).restrictOpens ⊥) j
      Kirby.ProjectivePlane.orientation z ↔ z = D * (1 + Complex.I) / 2) ∧
      IsPrimitiveRoot (D * (1 + Complex.I) / 2) 8 := by
  have : Finite (SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))) :=
    VecG.isModular_semion.2.1
  have : Fintype (SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))) :=
    Fintype.ofFinite _
  constructor
  · rw [isPairInvariant_bot_projectivePlane_iff VecG.isModular_semion
      (isSimpleObject_vecG_of_simple VecG.semion)
      (by rw [VecG.premodularDim_twist, hD]; simp [Nat.card_eq_fintype_card]),
      ← signatureWeight_one, signatureWeight_eq_of_complete ℂ _
        (fun g => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) g) D
        (fun _ _ h => VecG.single_iso_iff.1 h) (fun X _ => by
          obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple X
          exact ⟨X.deg i, ⟨(asIso (VecG.incl X i)).symm⟩⟩), signatureWeight_one,
      gaussSumInv_complex_semion]
    have h : (1 - Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
    have h2 : D / (1 - Complex.I) = D * (1 + Complex.I) / 2 := by
      rw [div_eq_div_iff h two_ne_zero]
      linear_combination D * Complex.I_sq
    rw [h2]
  · have hsq : (D * (1 + Complex.I) / 2) ^ 4 = -1 := by
      have h2 : (D * (1 + Complex.I) / 2) ^ 2 = Complex.I := by
        linear_combination (1 + Complex.I) ^ 2 / 4 * hD + Complex.I_sq / 2
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, Complex.I_sq]
    rw [IsPrimitiveRoot.iff_orderOf]
    exact orderOf_eq_prime_pow (p := 2) (n := 2) (by
      rw [show (2 : ℕ) ^ 2 = 4 from rfl, hsq]; norm_num) (by
      rw [show (2 : ℕ) ^ (2 + 1) = 4 * 2 from rfl, pow_mul, hsq]; norm_num)

end ProjectivePlane

end ReshetikhinTuraev
