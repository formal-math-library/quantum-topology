import Canon.Kirby.Dotted.Witnesses.ClosedBall
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Kirby.DottedCircle
import Canon.Lemmas.Kirby.DottedConnected
import Canon.Lemmas.Kirby.DottedEmpty
import Canon.Lemmas.Kirby.DottedProjectivePlane
import Canon.Lemmas.Kirby.DottedUnknot
import Canon.Lemmas.ReshetikhinTuraev.LinkingRank
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.VecG.Conformed
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.VecG.Modularization
import Canon.QuantumInvariant.Broda
import Canon.ReshetikhinTuraev.Invariant.Sanity
import Canon.TensorCat.Conformed.Sanity

/-!
# Tests for the generalized Broda invariant of an oriented 4-manifold

* Values of the formula on the smallest closed braids.  The empty link and the unknot with
  framing `0` have the value `1`; the unknots with framings `1` and `-1`, which present the
  complex projective plane with its two orientations, have the values `a₊ / x` and `a₋ / x`,
  the source's `y` and, since `x² = a₊ a₋` there, its inverse; the Hopf link with framings
  `0` has the value `b / x² = 1`; and a manifold presented by one of these links has the value
  as an invariant.  For finite-dimensional vector spaces the value of a braid word is
  `x ^ (ν - |L|)`; in a numerical example with twist `6`, dimension `3` and `x = 2` the unknot
  with framing `1` has the value `27`.  For a square root `D` of `N` the value at `x = D`
  differs from the Reshetikhin–Turaev value of the same word by the factor
  `(Δ / D) ^ σ * D ^ (ν - 1)`.
* Examples.  The closed 4-ball, the handlebody of the empty link, has the invariant `1` for
  every 4-conformed category.  So have the closed manifolds that are the 4-sphere, presented
  by the empty link and also by the unknot with framing `0` and no dot, and the product of the
  circle and the 3-sphere, presented by the unknot with a dot, with each of their
  orientations; for vector spaces and `x = 1` every invariant is `1`.  Two concrete
  categories: rational vector spaces, where `N = b = 1` and the 4-sphere has the invariant `1`
  for `x = 1` and for `x = -1`; rational super vector spaces, where `N = 2`, `b = 4` and the
  4-sphere has the invariant `1` for `x = 2`.
* Properties.  The value does not depend on the representatives of the simple objects.  A
  manifold with an invariant is compact, connected, not empty and of dimension 4; the
  invariants pass to diffeomorphic oriented manifolds; every presentation gives a value; for a
  modular category over an algebraically closed field `x ^ 2 = b = N = a₊ a₋`.
* What fails.  The space `ℝ⁴`, the 3-sphere and the empty manifold have no invariant; no
  scalar is an invariant for a category that is not 4-conformed, or for a scalar `x` whose
  square is not `b`.
-/

namespace Broda

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev

section Value

/-- Value. The linking matrix of the empty link has nullity `0`. -/
theorem nullity_nil_zero : IsInvariant.nullity ([] : List (Fin (0 - 1) × Bool)) = 0 := by
  unfold IsInvariant.nullity
  rw [card_component_nil_zero, Nat.zero_sub]

/-- Value. The linking matrix of the unknot with framing `0`, the closure of the empty word on
one strand, is the zero matrix of size one and has nullity `1`. -/
theorem nullity_nil_one : IsInvariant.nullity ([] : List (Fin (1 - 1) × Bool)) = 1 := by
  unfold IsInvariant.nullity
  rw [card_component_nil_one, linkingMatrix_nil]
  simp

/-- Value. The linking matrix of the unlink of two components with framings `0`, the closure
of the empty word on two strands, is the zero matrix of size two and has nullity `2`. -/
theorem nullity_nil_two : IsInvariant.nullity ([] : List (Fin (2 - 1) × Bool)) = 2 := by
  unfold IsInvariant.nullity
  rw [card_component_nil_two, linkingMatrix_nil]
  simp

/-- Value. The linking matrices `(1)` and `(-1)` of the unknots with framings `1` and `-1`,
the closures of `σ₁` and `σ₁⁻¹` on two strands, have nullity `0`, and so has the linking
matrix of the Hopf link with framings `0`, the closure of `σ₁ σ₁`. -/
theorem nullity_kink_hopf :
    IsInvariant.nullity ([(0, true)] : List (Fin (2 - 1) × Bool)) = 0 ∧
      IsInvariant.nullity ([(0, false)] : List (Fin (2 - 1) × Bool)) = 0 ∧
      IsInvariant.nullity ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) = 0 := by
  unfold IsInvariant.nullity
  rw [rank_linkingMatrix_of_isUnit isUnit_linkingMatrix_pos_kink,
    rank_linkingMatrix_of_isUnit isUnit_linkingMatrix_neg_kink,
    rank_linkingMatrix_of_isUnit isUnit_linkingMatrix_hopf]
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C] {I : Type*}
  [Fintype I] (θ : 𝟭 C ≅ 𝟭 C) (V : I → C) [HasBiproduct V] (x : k)

/-- Value. The empty word on no strands is the empty link, which presents the 4-sphere; for a
twist its value is `1`, whatever the family and the scalar `x`. -/
theorem value_nil_zero (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    IsInvariant.value k θ V x ([] : List (Fin (0 - 1) × Bool)) = 1 := by
  unfold IsInvariant.value
  rw [nullity_nil_zero, card_component_nil_zero, kirbySum_nil_zero θ V k hθ h1]
  simp

/-- Property. The value of a braid word does not change when the family is reindexed along a
bijection and its members are replaced by isomorphic objects: it does not depend on the choice
of the representatives of the isomorphism classes of simple objects. -/
theorem value_eq_of_equiv {I' : Type*} [Fintype I'] (V' : I' → C) [HasBiproduct V']
    (σ : I ≃ I') (e : ∀ i, V' (σ i) ≅ V i) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsInvariant.value k θ V x w = IsInvariant.value k θ V' x w := by
  unfold IsInvariant.value
  rw [kirbySum_eq_of_equiv θ V V' k σ e w]

/-- Value. For a square root `D` of `N` that is not zero, the Reshetikhin–Turaev value of a
braid word is the value at `x = D` times `(Δ / D) ^ σ * D ^ (ν - 1)`: the two are normalisations
of the same sum over the colourings.  Here `σ` is the signature and `ν` the nullity of the
linking matrix, and `Δ = ∑_i θ_i⁻¹ (dim V_i)²`. -/
theorem value_eq_reshetikhinTuraev (D : k) (hD : D ≠ 0)
    (hN : premodularDim k θ = D ^ 2) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ReshetikhinTuraev.braidClosureValue.ofFamily k θ V D w =
      (braidClosureValue.gaussSumInv k θ V / D) ^ braidClosureValue.signature w *
        D ^ ((IsInvariant.nullity w : ℤ) - 1) * IsInvariant.value k θ V D w := by
  have hpow : D ^ (-braidClosureValue.signature w - (Fintype.card (Component w) : ℤ) - 1) =
      (D ^ braidClosureValue.signature w)⁻¹ * D ^ ((IsInvariant.nullity w : ℤ) - 1) *
        (D ^ ((IsInvariant.nullity w : ℤ) - (Fintype.card (Component w) : ℤ)) *
          (D ^ 2) ^ (-(IsInvariant.nullity w : ℤ))) := by
    rw [← zpow_natCast D 2, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hD, ← zpow_add₀ hD,
      ← zpow_add₀ hD]
    congr 1
    push_cast
    ring
  unfold IsInvariant.value ReshetikhinTuraev.braidClosureValue.ofFamily
  rw [hN, div_zpow, hpow]
  ring

variable [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out]

/-- Value. The empty word on one strand is the unknot with framing `0`: with a dot it presents
the product of the circle and the 3-sphere, without a dot the 4-sphere.  For a pre-modular
category whose dimension `N` is not zero its value is `N * x ^ 0 * N⁻¹ = 1`, whatever the
scalar `x`: the unknot coloured by the Kirby colour has the invariant `N`, and the linking
matrix `(0)` has nullity `1`. -/
theorem value_nil_one (hθ : IsPremodular k θ) (hN : premodularDim k θ ≠ 0) :
    IsInvariant.value k θ (fun a : SimpleClass C => a.out) x
      ([] : List (Fin (1 - 1) × Bool)) = 1 := by
  unfold IsInvariant.value
  rw [nullity_nil_one, card_component_nil_one,
    ← ConformedSanity.premodularDim_eq_kirbySum k θ hθ]
  simp [hN]

/-- Value. The word `σ₁` on two strands is the unknot with framing `1`, which presents the
complex projective plane.  For a pre-modular category whose simple objects have only scalar
endomorphisms its value is `a₊ * x⁻¹`, the source's `y`: the unknot with framing `1` coloured
by the Kirby colour has the invariant `a₊ = ∑ θ_s dim(s)^2`, the link has one component, and
the linking matrix `(1)` has nullity `0`. -/
theorem value_pos_kink (hθ : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsInvariant.value k θ (fun a : SimpleClass C => a.out) x
      ([(0, true)] : List (Fin (2 - 1) × Bool)) = gaussSum k θ 1 * x⁻¹ := by
  unfold IsInvariant.value
  rw [nullity_kink_hopf.1, card_component_pos_kink,
    ← (ConformedSanity.gaussSum_eq_kirbySum k θ hθ hsplit).1]
  simp

/-- Value. The word `σ₁⁻¹` on two strands is the unknot with framing `-1`, which presents the
complex projective plane with the opposite orientation.  For a pre-modular category whose
simple objects have only scalar endomorphisms its value is `a₋ * x⁻¹`, with
`a₋ = ∑ θ_s⁻¹ dim(s)^2`; this is the inverse of the value `a₊ * x⁻¹` of the unknot with
framing `1` exactly when `x ^ 2 = a₊ * a₋`. -/
theorem value_neg_kink (hθ : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsInvariant.value k θ (fun a : SimpleClass C => a.out) x
      ([(0, false)] : List (Fin (2 - 1) × Bool)) = gaussSum k θ (-1) * x⁻¹ := by
  unfold IsInvariant.value
  rw [nullity_kink_hopf.2.1, card_component_neg_kink,
    ← (ConformedSanity.gaussSum_eq_kirbySum k θ hθ hsplit).2.1]
  simp

/-- Value. The word `σ₁ σ₁` on two strands is the Hopf link with framings `0`, which presents
the product of two 2-spheres and, with a dot on one component, the 4-sphere.  For a
pre-modular category its value is `b * (x ^ 2)⁻¹`, which is `1` when `x` is a square root of
`b ≠ 0`: the link has two components and its linking matrix has nullity `0`. -/
theorem value_hopf (hθ : IsPremodular k θ) :
    IsInvariant.value k θ (fun a : SimpleClass C => a.out) x
      ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) = hopfValue k θ * (x ^ 2)⁻¹ := by
  unfold IsInvariant.value
  rw [nullity_kink_hopf.2.2, card_component_hopf,
    ← ConformedSanity.hopfValue_eq_kirbySum k θ hθ]
  simp [zpow_neg]

/-- Value. For finite-dimensional vector spaces with the trivial twist the invariant of every
coloured link is `1` and `N = 1`, so the value of a braid word is `x ^ (ν - |L|)`. -/
theorem value_fgModuleCat (K : Type u) [Field K]
    [Fintype (SimpleClass (FGModuleCat.{u} K))]
    [HasBiproduct fun a : SimpleClass (FGModuleCat.{u} K) => a.out] (x : K) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    IsInvariant.value K (Iso.refl (𝟭 (FGModuleCat.{u} K)))
      (fun a : SimpleClass (FGModuleCat.{u} K) => a.out) x w =
      x ^ ((IsInvariant.nullity w : ℤ) - (Fintype.card (Component w) : ℤ)) := by
  unfold IsInvariant.value
  rw [kirbySum_fgModuleCat, fgModuleCat_premodularDim_refl, one_zpow, one_mul, mul_one]

/-- Value. A numerical example that is not pre-modular, so that `N = 0` by default: the line of
degree `1` in the pointed category of the bicharacter `(m, n) ↦ 2 ^ (m * n)` on `ℤ`, with twist
`6` and dimension `3`, and `x = 2`.  The unknot with framing `1` coloured by the line has the
invariant `54 = 3 * (6 * 3)`; it has one component and nullity `0`, so `N` does not enter, and
its value is `54 * 2⁻¹ = 27`. -/
theorem value_line_pos_kink :
    IsInvariant.value ℚ lineTwist lineFamily 2 ([(0, true)] : List (Fin (2 - 1) × Bool)) =
      27 := by
  unfold IsInvariant.value
  rw [nullity_kink_hopf.1, card_component_pos_kink, kirbySum_line_pos_kink]
  norm_num

end Value

open scoped Manifold ContDiff

section Relation

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  (θ : 𝟭 C ≅ 𝟭 C) (x : k)

/-- Example. The closed 4-ball with its standard orientation, the handlebody of the empty
link, which is the 0-handle alone, has the generalized Broda invariant `1`, for every
4-conformed category and every square root `x` of the value `b` of the Hopf link. -/
theorem isInvariant_closedBall (hθ : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsInvariant k θ x (Manifold.ClosedBall 4) (Manifold.ClosedBall.orientation 4) 1 := by
  have hF := hθ.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  let L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun c => c.elim0⟩
  exact ⟨hθ, hx, hS, 0, [], 0, L, fun c => c.elim0, ∅, Braid.isFramedClosure_nil_zero _ _,
    Kirby.isDottedPresentation_closedBall L ∅, this, inferInstance,
    (value_nil_zero k θ _ x hθ.1.2.1
      (id_ne_zero_of_bijective_algebraMap hF.unit_end)).symm⟩

/-- Example. The source's manifolds need not be closed: for every 4-conformed category and
every square root `x` of `b` some compact oriented 4-manifold with a boundary point, namely the
4-ball, has the generalized Broda invariant `1`. -/
theorem exists_boundary_isInvariant (hθ : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) 1 W) (o : Manifold.Orientation (𝓡∂ 4) W),
      ((𝓡∂ 4).boundary W).Nonempty ∧ IsInvariant k θ x W o 1 := by
  refine ⟨Manifold.ClosedBall 4, inferInstance, inferInstance, inferInstance,
    Manifold.ClosedBall.orientation 4, ?_, isInvariant_closedBall k θ x hθ hx hS⟩
  have h : ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1 := by simp
  refine ⟨Manifold.ClosedBall.mk _ h.le, ?_⟩
  rw [Manifold.ClosedBall.boundary_eq, Set.mem_ofPred_eq, Manifold.ClosedBall.val_mk]
  exact h

/-- Example. The 4-sphere with its standard orientation, presented by the empty link, which
draws a 4-ball closed up by a 4-handle, has the generalized Broda invariant `1`, for every
4-conformed category and every square root `x` of the value `b` of the Hopf link. -/
theorem isInvariant_sphere (hθ : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsInvariant k θ x (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (Manifold.sphereOrientation 4) 1 := by
  have hF := hθ.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  let L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun c => c.elim0⟩
  exact ⟨hθ, hx, hS, 0, [], 0, L, fun c => c.elim0, ∅, Braid.isFramedClosure_nil_zero _ _,
    Kirby.isDottedPresentation_sphere_of_fin_zero L, this, inferInstance,
    (value_nil_zero k θ _ x hθ.1.2.1
      (id_ne_zero_of_bijective_algebraMap hF.unit_end)).symm⟩

/-- Example. The 4-sphere has the generalized Broda invariant `1` with each of its
orientations: its signature is `0`. -/
theorem isInvariant_sphere_of_orientation (hθ : IsFourConformed k θ)
    (hx : x ^ 2 = hopfValue k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (o : Manifold.Orientation (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    IsInvariant k θ x (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o 1 := by
  have hF := hθ.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  let L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun c => c.elim0⟩
  exact ⟨hθ, hx, hS, 0, [], 0, L, fun c => c.elim0, ∅, Braid.isFramedClosure_nil_zero _ _,
    Kirby.isDottedPresentation_sphere_of_orientation L ∅ o, this, inferInstance,
    (value_nil_zero k θ _ x hθ.1.2.1
      (id_ne_zero_of_bijective_algebraMap hF.unit_end)).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W} {z : k}

variable {k θ x}

/-- Property. A category that gives a generalized Broda invariant is 4-conformed. -/
theorem IsInvariant.isFourConformed (h : IsInvariant k θ x W o z) : IsFourConformed k θ :=
  h.1

/-- Property. The scalar `x` of a generalized Broda invariant is a square root of the value
`b` of the Hopf link. -/
theorem IsInvariant.sq_eq (h : IsInvariant k θ x W o z) : x ^ 2 = hopfValue k θ :=
  h.2.1

/-- Property. A manifold with a generalized Broda invariant is compact. -/
theorem IsInvariant.compactSpace (h : IsInvariant k θ x W o z) : CompactSpace W := by
  obtain ⟨-, -, -, n, w, m, L, e, d, -, hL, -⟩ := h
  exact hL.compactSpace

/-- Property. A manifold with a generalized Broda invariant is connected: its presentation has
one 0-handle. -/
theorem IsInvariant.connectedSpace (h : IsInvariant k θ x W o z) : ConnectedSpace W := by
  obtain ⟨-, -, -, n, w, m, L, e, d, -, hL, -⟩ := h
  exact hL.connectedSpace

/-- Property. A manifold with a generalized Broda invariant is not empty and has
dimension 4. -/
theorem IsInvariant.nonempty_and_finrank_eq (h : IsInvariant k θ x W o z) :
    Nonempty W ∧ Module.finrank ℝ E = 4 := by
  obtain ⟨-, -, -, n, w, m, L, e, d, -, hL, -⟩ := h
  exact ⟨hL.nonempty, hL.finrank_eq⟩

/-- Property. Only smooth manifolds have generalized Broda invariants, and in a manifold without
boundary the 0-handle of the presentation is glued smoothly: its map is smooth and preserves
orientation at every point of the closed hollow ball, the points where handles and the closing
piece are attached included. -/
theorem IsInvariant.isManifold_and_exists_smooth_gluing [BoundarylessManifold I W]
    (h : IsInvariant k θ x W o z) :
    IsManifold I ∞ W ∧ ∃ (S : Set ℂ) (ε : ℝ) (g : EuclideanSpace ℝ (Fin 4) → W),
      Kirby.IsDotConfiguration S ε ∧ ∀ p ∈ Kirby.hollowBall S ε,
        ContMDiffAt (𝓡 4) I ∞ g p ∧ (Manifold.Orientation.euclidean 4).PreservesAt o g p := by
  obtain ⟨-, -, -, n, w, m, L, e, d, -, hL, -⟩ := h
  obtain ⟨hW, T, c, ε, j, f, hS, -, -, -, φ, g, η, -, -, hsm, hor, -⟩ := hL
  exact ⟨hW, _, _, g, hS, fun p hp => ⟨hsm p hp (Or.inr BoundarylessManifold.isInteriorPoint),
    hor p hp (Or.inr BoundarylessManifold.isInteriorPoint)⟩⟩

/-- Property. The closing piece is glued smoothly: in a manifold without boundary that has a
generalized Broda invariant a hollow ball, a boundary connected sum of copies of `S¹ × D³`, is
embedded by a map that is smooth with bijective differential at every point of the closed hollow
ball, its boundary included. -/
theorem IsInvariant.exists_smooth_closing [BoundarylessManifold I W]
    (h : IsInvariant k θ x W o z) :
    ∃ (S' : Set ℂ) (ε' : ℝ) (κ : EuclideanSpace ℝ (Fin 4) → W),
      Kirby.IsDotConfiguration S' ε' ∧ Set.InjOn κ (Kirby.hollowBall S' ε') ∧
      ∀ p ∈ Kirby.hollowBall S' ε',
        ContMDiffAt (𝓡 4) I ∞ κ p ∧ Function.Bijective (mfderiv (𝓡 4) I κ p) := by
  obtain ⟨-, -, -, n, w, m, L, e, d, -, hL, -⟩ := h
  obtain ⟨-, T, c, ε, j, f, hS, hf, hd, hlk, φ, g, η, -, -, -, -, -, -, -, hend⟩ := hL
  rcases hend with ⟨-, hbd, -⟩ | ⟨-, S', ε', ψ, hS', -, -, -, -, κ, θ', hs, hb, hi, -⟩
  · -- the boundary of a handlebody is not empty
    exfalso
    let t := fun j => Kirby.attachingMap T (f j)
    suffices h' : ∃ y, ∃ hy : y ∈ Kirby.Trace.hollow t (c '' d) ε,
        y ∈ Kirby.Trace.hollowBoundary t (c '' d) ε by
      obtain ⟨y, hy, hyb⟩ := h'
      have := hbd.ge (Set.mem_image_of_mem φ (x := ⟨y, hy⟩) hyb)
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at this
      exact this.elim
    rcases (c '' d).eq_empty_or_nonempty with he | ⟨a, ha⟩
    · obtain ⟨y, hy⟩ := Kirby.Trace.exterior_nonempty t fun i j p q e => by
        obtain ⟨h1, h2⟩ := Kirby.attachingMap_injective T _ _ p q e
        exact ⟨f.injective h1, h2⟩
      set q : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
        ⟨y, Metric.sphere_subset_closedBall y.2⟩
      have hq : Kirby.Trace.ball t q ∈ Kirby.Trace.hollow t (c '' d) ε :=
        (Kirby.Trace.ball_mem_hollow_iff t _ _ q).2
          ⟨(mem_sphere_zero_iff_norm.1 y.2).le, fun b hb => by rw [he] at hb; exact hb.elim⟩
      exact ⟨_, hq, hq, Or.inl (Or.inl ⟨y, hy, rfl⟩)⟩
    · set p : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, (a + ε).re, (a + ε).im] with hp
      have hw : Kirby.secondCoord p = a + ε := Complex.ext rfl rfl
      have hp1 : ‖p‖ < 1 := by
        have hn : ‖p‖ = ‖a + ε‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
          simp [hp]
          ring
        rw [hn]
        refine (norm_add_le _ _).trans_lt ?_
        rw [Complex.norm_real, Real.norm_of_nonneg hS.2.1.le]
        exact hS.2.2.1 a ha
      set q : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
        ⟨p, mem_closedBall_zero_iff.2 hp1.le⟩
      have hdist : ‖Kirby.secondCoord p - a‖ = ε := by
        rw [hw, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hS.2.1.le]
      have hq : Kirby.Trace.ball t q ∈ Kirby.Trace.hollow t (c '' d) ε := by
        refine (Kirby.Trace.ball_mem_hollow_iff t _ _ q).2 ⟨hp1.le, fun b hb => ?_⟩
        rcases eq_or_ne a b with rfl | hab
        · exact hdist.ge
        · have h1 := hS.2.2.2 a ha b hb hab
          have h2 := norm_sub_le_norm_sub_add_norm_sub a (Kirby.secondCoord p) b
          rw [norm_sub_rev a (Kirby.secondCoord p)] at h2
          linarith
      exact ⟨_, hq, hq, Or.inr ⟨q, ⟨a, ha, hdist⟩, rfl⟩⟩
  · exact ⟨S', ε', κ, hS', hi, fun p hp => ⟨hs p hp, hb p hp⟩⟩

/-- Property. The generalized Broda invariants of an oriented manifold are those of every
oriented manifold diffeomorphic to it by a diffeomorphism that carries the orientation to
the orientation. -/
theorem IsInvariant.of_diffeomorphic [IsManifold I ∞ W] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W']
    {o' : Manifold.Orientation I' W'} (h : IsInvariant k θ x W o z)
    (hd : o.Diffeomorphic o') : IsInvariant k θ x W' o' z := by
  obtain ⟨h1, h2, hS, n, w, m, L, e, d, hw, hL, h3⟩ := h
  exact ⟨h1, h2, hS, n, w, m, L, e, d, hw, hL.of_diffeomorphic hd, h3⟩

/-- Every presentation gives a value of the relation: if a framed link with dotted components
presents `(W, o)` and is the closure of a braid word `w`, then the value of `w` is a
generalized Broda invariant of `(W, o)`. -/
theorem IsInvariant.of_isDottedPresentation [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsFourConformed k θ)
    (hx : x ^ 2 = hopfValue k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) {n : ℕ} {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} {d : Set (Fin m)} (hw : Braid.IsFramedClosure w L e)
    (hL : Kirby.IsDottedPresentation L d W o) :
    IsInvariant k θ x W o (IsInvariant.value k θ (fun a : SimpleClass C => a.out) x w) := by
  exact ⟨hθ, hx, hS, n, w, m, L, e, d, hw, hL, inferInstance, inferInstance, rfl⟩

/-- Property. The relation does not depend on the representatives of the simple objects: for
every finite family `V'` that holds one object from each isomorphism class of simple objects,
a scalar is a generalized Broda invariant of `(W, o)` exactly when it is the value, computed
with `V'`, of a braid word whose closure presents `(W, o)`. -/
theorem isInvariant_iff_of_representatives {J : Type*} [Fintype J] (V' : J → C)
    [HasBiproduct V'] (σ : SimpleClass C ≃ J) (i : ∀ a, V' (σ a) ≅ a.out) :
    IsInvariant k θ x W o z ↔ IsFourConformed k θ ∧ x ^ 2 = hopfValue k θ ∧
      (∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) ∧
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (m : ℕ)
        (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (e : Fin m → Component w) (d : Set (Fin m)),
        Braid.IsFramedClosure w L e ∧ Kirby.IsDottedPresentation L d W o ∧
          z = IsInvariant.value k θ V' x w := by
  constructor
  · rintro ⟨h1, h2, hS, n, w, m, L, e, d, hw, hL, hF, hB, rfl⟩
    exact ⟨h1, h2, hS, n, w, m, L, e, d, hw, hL, value_eq_of_equiv k θ _ x V' σ i w⟩
  · rintro ⟨h1, h2, hS, n, w, m, L, e, d, hw, hL, rfl⟩
    have hF := h1.1.1
    have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
    have := Fintype.ofEquiv J σ.symm
    exact ⟨h1, h2, hS, n, w, m, L, e, d, hw, hL, this, inferInstance,
      (value_eq_of_equiv k θ _ x V' σ i w).symm⟩

/-- Value. If the closure of the word `σ₁` on two strands, the unknot with framing `1`,
presents `(W, o)` without dots, as it presents the complex projective plane, then the
source's `y = a₊ / x` is a generalized Broda invariant of `(W, o)`, for a 4-conformed
category whose simple objects have only scalar endomorphisms. -/
theorem isInvariant_of_pos_kink (hθ : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {e : Fin 1 → Component ([(0, true)] : List (Fin (2 - 1) × Bool))}
    (hw : Braid.IsFramedClosure [(0, true)] L e) (hL : Kirby.IsDottedPresentation L ∅ W o) :
    IsInvariant k θ x W o (gaussSum k θ 1 / x) := by
  have hF := hθ.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h := IsInvariant.of_isDottedPresentation hθ hx hsplit hw hL
  rwa [value_pos_kink k θ x hθ.1 hsplit, ← div_eq_mul_inv] at h

/-- Value. If the closure of the word `σ₁⁻¹` on two strands, the unknot with framing `-1`,
presents `(W, o)` without dots, as it presents the complex projective plane with the opposite
orientation, then `a₋ / x` is a generalized Broda invariant of `(W, o)`, for a 4-conformed
category whose simple objects have only scalar endomorphisms; this is the inverse of the
source's `y` when `x ^ 2 = a₊ * a₋`. -/
theorem isInvariant_of_neg_kink (hθ : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {e : Fin 1 → Component ([(0, false)] : List (Fin (2 - 1) × Bool))}
    (hw : Braid.IsFramedClosure [(0, false)] L e) (hL : Kirby.IsDottedPresentation L ∅ W o) :
    IsInvariant k θ x W o (gaussSum k θ (-1) / x) := by
  have hF := hθ.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h := IsInvariant.of_isDottedPresentation hθ hx hsplit hw hL
  rwa [value_neg_kink k θ x hθ.1 hsplit, ← div_eq_mul_inv] at h

/-- Value. If the closure of the word `σ₁ σ₁` on two strands, the Hopf link with framings `0`,
presents `(W, o)` with any set `d` of dotted components, as it presents the product of two
2-spheres without dots and the 4-sphere with one dot, then `b * x ^ (-2) = 1` is a generalized
Broda invariant of `(W, o)`: the signature is `0`. -/
theorem isInvariant_of_hopf (hθ : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    {e : Fin 2 → Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))}
    {d : Set (Fin 2)} (hw : Braid.IsFramedClosure [(0, true), (0, true)] L e)
    (hL : Kirby.IsDottedPresentation L d W o) : IsInvariant k θ x W o 1 := by
  have hF := hθ.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h := IsInvariant.of_isDottedPresentation hθ hx hS hw hL
  rwa [value_hopf k θ x hθ.1, hx, mul_inv_cancel₀ hθ.2.1] at h

/-- Example. The unknot with framing `0` and no dot, the closure of the empty word on one
strand, presents the 4-sphere with each of its orientations: a 2-handle is attached to the
4-ball along the unknot, and a 3-handle and a 4-handle close it up.  So the value of this
presentation, `N * x ^ 0 * N⁻¹ = 1`, is a generalized Broda invariant of the 4-sphere, and it
is the value `1` of the presentation by the empty link: the factor `N ^ (-ν)` makes the two
agree. -/
theorem isInvariant_sphere_of_unknot [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsFourConformed k θ)
    (hx : x ^ 2 = hopfValue k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (o : Manifold.Orientation (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    Kirby.IsDottedPresentation (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ∅
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o ∧
      Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ => Component.mk [] 0) ∧
      IsInvariant k θ x (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o
        (IsInvariant.value k θ (fun a : SimpleClass C => a.out) x
          ([] : List (Fin (1 - 1) × Bool))) ∧
      IsInvariant.value k θ (fun a : SimpleClass C => a.out) x
        ([] : List (Fin (1 - 1) × Bool)) = 1 := by
  have hcl : Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => Component.mk [] 0) := by
    obtain ⟨f, hf⟩ := Braid.ClosedBraid.isClosedBraid_nil_unknot
    refine ⟨f, Knot.unknot, hf, Knot.Link.IsotopicB.refl _,
      fun c => congrArg _ (Subsingleton.elim _ _), fun c => ?_⟩
    rw [linkingMatrix_nil]
    rfl
  have hL := Kirby.isDottedPresentation_sphere_of_greatCircle_of_orientation o
  rw [Surgery.Unknot.greatCircle_eq_unknot_toSphere] at hL
  exact ⟨hL, hcl, IsInvariant.of_isDottedPresentation hθ hx hS hcl hL,
    value_nil_one k θ x hθ.1 hθ.2.2⟩

/-- Example. The same unknot with framing `0`, now carrying a dot, presents the product of the
circle and the 3-sphere with each of its orientations: a 2-handle is hollowed out of the
4-ball, and the resulting `S¹ × D³` is closed up by a second copy of it.  So this product has
the generalized Broda invariant `N * x ^ 0 * N⁻¹ = 1`, for every 4-conformed category and
every square root `x` of the value `b` of the Hopf link: its signature is `0`. -/
theorem isInvariant_circle_prod_sphere (hθ : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Kirby.IsDottedPresentation (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) Set.univ
        (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o ∧
      IsInvariant k θ x (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o 1 := by
  have hF := hθ.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have hcl : Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => Component.mk [] 0) := by
    obtain ⟨f, hf⟩ := Braid.ClosedBraid.isClosedBraid_nil_unknot
    refine ⟨f, Knot.unknot, hf, Knot.Link.IsotopicB.refl _,
      fun c => congrArg _ (Subsingleton.elim _ _), fun c => ?_⟩
    rw [linkingMatrix_nil]
    rfl
  have hL := Kirby.isDottedPresentation_greatCircle o
  rw [Surgery.Unknot.greatCircle_eq_unknot_toSphere] at hL
  have h := IsInvariant.of_isDottedPresentation hθ hx hS hcl hL
  rw [value_nil_one k θ x hθ.1 hθ.2.2] at h
  exact ⟨hL, h⟩

/-- Example and value. The complex projective plane with its complex orientation, presented by
the unknot with framing `1` and no dot, has the invariant `a₊ / x`, the source's `y`; with the
opposite orientation, presented by the unknot with framing `-1`, it has `a₋ / x`. -/
theorem isInvariant_projectivePlane (hθ : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsInvariant k θ x Kirby.ProjectivePlane Kirby.ProjectivePlane.orientation
        (gaussSum k θ 1 / x) ∧
      IsInvariant k θ x Kirby.ProjectivePlane (-Kirby.ProjectivePlane.orientation)
        (gaussSum k θ (-1) / x) :=
  ⟨isInvariant_of_pos_kink hθ hx hsplit Braid.isFramedClosure_pos_kink
      Kirby.isDottedPresentation_projectivePlane,
    isInvariant_of_neg_kink hθ hx hsplit Braid.isFramedClosure_neg_kink
      Kirby.isDottedPresentation_projectivePlane_neg⟩

end Relation

section Fails

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  (θ : 𝟭 C ≅ 𝟭 C) (x z : k)

/-- What fails. The space `ℝ⁴` is not compact: no scalar is a generalized Broda invariant of
it, whatever the orientation. -/
theorem not_isInvariant_euclideanSpace
    (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsInvariant k θ x (EuclideanSpace ℝ (Fin 4)) o z := fun h =>
  have := h.compactSpace
  have := NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin 4))
  not_compactSpace_iff.2 ‹NoncompactSpace _› ‹CompactSpace _›

/-- What fails. The 3-sphere is a closed oriented manifold of dimension 3: no scalar is a
generalized Broda invariant of it. -/
theorem not_isInvariant_sphere_three
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsInvariant k θ x (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o z := fun h => by
  have h3 := h.nonempty_and_finrank_eq.2
  rw [finrank_euclideanSpace_fin] at h3
  norm_num at h3

/-- What fails. The empty manifold has no generalized Broda invariant. -/
theorem not_isInvariant_of_isEmpty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W] [IsEmpty W]
    (o : Manifold.Orientation I W) : ¬ IsInvariant k θ x W o z := fun h =>
  not_isEmpty_iff.2 h.nonempty_and_finrank_eq.1 ‹IsEmpty W›

/-- What fails. For finite-dimensional rational vector spaces with the trivial twist the value
of the Hopf link is `1`, and `2` is not a square root of it: with `x = 2` no scalar is a
generalized Broda invariant of the 4-sphere. -/
theorem not_isInvariant_fgModuleCat_two (z : ℚ) :
    ¬ IsInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) 2
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4) z :=
  fun h => by
    have h2 := h.sq_eq
    rw [fgModuleCat_hopfValue_refl] at h2
    norm_num at h2

/-- What fails. Over the field with two elements the category of vector spaces graded by the
group with two elements, with the trivial cocycle, is pre-modular with `N = 2 = 0`: it is not
4-conformed, and no scalar is a generalized Broda invariant of the 4-sphere for it. -/
theorem not_isInvariant_vecG_charTwo (x z : ZMod 2) :
    ¬ IsInvariant (ZMod 2)
      (VecG.twist (1 : groupCohomology.mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ))
      x (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4) z :=
  fun h => by
    have h0 : ((Fintype.card (Multiplicative (ZMod 2)) : ℕ) : ZMod 2) = 0 := by
      rw [Fintype.card_multiplicative, ZMod.card]
      decide
    exact (VecG.isFourConformed_twist_one_iff (ZMod 2) (Multiplicative (ZMod 2))).1
      h.isFourConformed h0

end Fails

section Concrete

/-- Example. Finite-dimensional rational vector spaces with the trivial twist are 4-conformed,
with `N = b = 1`: for each of the two square roots `x = 1` and `x = -1` of `b` the 4-sphere has
the generalized Broda invariant `1`. -/
theorem isInvariant_sphere_fgModuleCat {x : ℚ} (hx : x = 1 ∨ x = -1) :
    IsInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) x
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4) 1 := by
  have hb : hopfValue ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) = 1 := fgModuleCat_hopfValue_refl ℚ
  have hN : premodularDim ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) = 1 :=
    fgModuleCat_premodularDim_refl ℚ
  refine isInvariant_sphere ℚ _ x ⟨fgModuleCat_isPremodular_refl ℚ, ?_, ?_⟩ ?_ fun X _ =>
    (fgModuleCat_bijective_algebraMap_end_iff X).2 (fgModuleCat_finrank_eq_one_of_simple X)
  · rw [hb]
    exact one_ne_zero
  · rw [hN]
    exact one_ne_zero
  · rw [hb]
    rcases hx with rfl | rfl <;> norm_num

/-- Example. Rational super vector spaces are 4-conformed with `N = 2` and `b = 4`, so here
`b` is not `N`: the square roots of `b` are `2` and `-2`, and with `x = 2` the 4-sphere has the
generalized Broda invariant `1`. -/
theorem isInvariant_sphere_sVec :
    IsInvariant ℚ (VecG.twist (VecG.sVecCocycle ℚ)) 2
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (Manifold.sphereOrientation 4) 1 := by
  refine isInvariant_sphere ℚ _ 2 (VecG.isFourConformed_twist_sVec ℚ (by norm_num)) ?_ fun X _ =>
    VecG.bijective_algebraMap_end_of_simple X
  rw [VecG.hopfValue_twist_sVec]
  norm_num

/-- Property. For a modular category over an algebraically closed field the value `b` of the
Hopf link is the dimension `N` of the category and the product `a₊ a₋` of the values of the
unknots with framings `1` and `-1`, the source's `N = b = x²` with `x² = a₊ a₋`: if some
manifold has a generalized Broda invariant for the square root `x`, then `x ^ 2 = N` and
`x ^ 2 = a₊ a₋`. -/
theorem IsInvariant.sq_eq_premodularDim {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {x z : k} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}
    (hm : IsModular k θ) (h : IsInvariant k θ x W o z) :
    x ^ 2 = premodularDim k θ ∧ x ^ 2 = gaussSum k θ 1 * gaussSum k θ (-1) := by
  have h1 : x ^ 2 = premodularDim k θ := by rw [h.sq_eq, hm.hopfValue_eq_premodularDim]
  exact ⟨h1, by rw [h1, hm.gaussSum_mul_gaussSum]⟩

end Concrete

section Vec

/-- Example. For finite-dimensional vector spaces with the trivial twist, where `b = 1`, and
the square root `x = 1`, the only generalized Broda invariant of an oriented manifold is `1`,
as it must be since `y = a₊ / x = 1` there. -/
theorem IsInvariant.eq_one_of_fgModuleCat {K : Type u} [Field K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I 1 W] {o : Manifold.Orientation I W} {z : K}
    (h : IsInvariant K (Iso.refl (𝟭 (FGModuleCat.{u} K))) 1 W o z) : z = 1 := by
  obtain ⟨-, -, -, n, w, m, L, e, d, -, -, hf, hb, rfl⟩ := h
  rw [value_fgModuleCat, one_zpow]

end Vec

end Broda
