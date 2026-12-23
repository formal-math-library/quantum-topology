/-
Tests for the trisection invariant.
-/
import Canon.Hopf.Triplet.Sanity
import Canon.Lemmas.FurtherTheory.TrisectionCode
import Canon.Lemmas.HandleCalculus.CCC.AlgebraStabilising
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingSphereCode
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.DiagramCode
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.ParallelDiagram
import Canon.Lemmas.HandleCalculus.Trisection.CodeUnique
import Canon.Lemmas.Hopf.FDRepGroupAlgebra
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Trisection.SphereDiagram
import Canon.Lemmas.Trisection.TorusDiagram
import Canon.Trisection.Code.Sanity
import Canon.Trisection.Invariant
import Canon.Trisection.Manifold.Sanity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Tests for the trisection invariant

* Values: for the one-dimensional triplet every datum has bracket `1`, so the invariant with
  the root `ξ` is `ξ^(-g)` and that with the real root is `1`; the torus diagram feels the root;
  the sphere diagram of genus zero has the value `1` for every triplet with positive bracket.
* Laws: an admissible triplet gives each diagram exactly one value, whatever datum is read off it;
  a diagram with the sum of two data has the product of the values, so that stabilising keeps the
  value.
* Example: the cyclic triplet of `ℤ/N` gives the torus diagram the value `(∑ ω^(-a²)) / N`,
  which is `0` for `N = 2`.
* Example: the source's cyclic triplet, with one character inverted, gives the torus diagram
  `(∑ ω^(a²)) / N`.
* Values: the stabilising diagram of the 4-sphere, a stabilisation of that of genus zero, gives
  `1`, the diagram of `S¹ × S³` the product of the three dimensions over the root, which is `N`
  for the cyclic triplet.
* Non-examples: forms that are no triplet have no value, although their bracket has a real cube
  root, even when all three are doublets.
* Diagrams whose three pairs of colours have different numbers of summands, which are not among the
  source's trisection diagrams, have a value as well, but the manifold does not fix it.
-/

namespace Trisection.InvariantSanity

open Coalgebra WithConv
open scoped Manifold

noncomputable section

/-- Value. The convolution product of two forms on the one-dimensional algebra. -/
theorem convMul_apply_one (f g : WithConv (ℂ →ₗ[ℂ] ℂ)) : (f * g) (1 : ℂ) = f 1 * g 1 := by
  rw [LinearMap.convMul_apply]
  simp [CommSemiring.comul_apply]

/-- Value. The cotrace of the one-dimensional algebra is `1`. -/
theorem regularElement_scalar : Hopf.regularElement ℂ ℂ = 1 := by
  have h := Hopf.apply_regularElement (k := ℂ) (H := ℂ) LinearMap.id
  have e : Hopf.evalLeft (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = LinearMap.id :=
    Hopf.evalLeft_counit (k := ℂ) (H := ℂ)
  rw [e, LinearMap.trace_id] at h
  simpa using h

/-- The forms `(x, y) ↦ a x y` on the one-dimensional algebra. -/
abbrev scaled (a : ℂ) : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ := a • LinearMap.mul ℂ ℂ

/-- The sum of a function on a type with one element. -/
theorem sum_scalar {n : ℕ} (F : (Fin n → Fin (Module.finrank ℂ ℂ)) → ℂ) :
    ∑ a, F a = F fun _ => ⟨0, by simp⟩ := by
  have : Subsingleton (Fin (Module.finrank ℂ ℂ)) :=
    Fin.subsingleton_iff_le_one.2 (Module.finrank_self ℂ).le
  exact Fintype.sum_subsingleton _ _

/-- Value. For one-dimensional algebras the product of a coordinate and a basis vector is `1`. -/
theorem coord_mul_basis (j : Fin (Module.finrank ℂ ℂ)) :
    (Module.finBasis ℂ ℂ).coord j 1 * Module.finBasis ℂ ℂ j = 1 := by
  have : Subsingleton (Fin (Module.finrank ℂ ℂ)) :=
    Fin.subsingleton_iff_le_one.2 (Module.finrank_self ℂ).le
  have h := (Module.finBasis ℂ ℂ).sum_repr 1
  rw [Fintype.sum_subsingleton _ j, smul_eq_mul] at h
  simpa using h

/-- Value. The brackets of the standard stabilising datum and of the datum of the torus for
scaled pairings. -/
theorem bracket_scaled (a b c : ℂ) :
    Code.stabilising.bracket (scaled a) (scaled b) (scaled c) = (a * b * c) ^ 2 ∧
      TorusCurves.code.bracket (scaled a) (scaled b) (scaled c) = a * b * c := by
  have hS : ∀ x : ℂ, HopfAlgebra.antipode ℂ x = x := fun x => by simp
  have hε : ∀ (ε : ℤˣ) (x : ℂ), Code.signMap ℂ ε x = x := fun ε x => by
    unfold Code.signMap
    split <;> simp
  constructor
  · simp only [Code.bracket, regularElement_scalar, Code.stabilising,
      Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Sum.elim_inl, Sum.elim_inr, convMul_apply_one, hε]
    erw [sum_scalar]
    erw [sum_scalar]
    erw [sum_scalar]
    have h := coord_mul_basis ⟨0, by simp⟩
    simp only [scaled, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]
    generalize (Module.finBasis ℂ ℂ).coord ⟨0, by simp⟩ 1 = u at h ⊢
    generalize Module.finBasis ℂ ℂ ⟨0, by simp⟩ = v at h ⊢
    linear_combination (a * b * c) ^ 2 *
      ((u * v) ^ 5 + (u * v) ^ 4 + (u * v) ^ 3 + (u * v) ^ 2 + u * v + 1) * h
  · simp only [Code.bracket, regularElement_scalar, TorusCurves.code,
      Fin.prod_univ_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Sum.elim_inl, Sum.elim_inr, convMul_apply_one, hε]
    erw [sum_scalar]
    erw [sum_scalar]
    erw [sum_scalar]
    simp only [scaled, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]
    have h := coord_mul_basis ⟨0, by simp⟩
    generalize (Module.finBasis ℂ ℂ).coord ⟨0, by simp⟩ 1 = u at h ⊢
    generalize Module.finBasis ℂ ℂ ⟨0, by simp⟩ = v at h ⊢
    linear_combination a * b * c * ((u * v) ^ 2 + u * v + 1) * h

/-- Example. The product on the one-dimensional algebras makes them a triplet. -/
theorem isTriplet_scalar : Hopf.IsTriplet (scaled 1) (scaled 1) (scaled 1) := by
  have h : Hopf.IsDoubletPairing (scaled 1) := by
    constructor <;> intros <;> simp [scaled, CommSemiring.comul_apply,
      mul_comm, mul_left_comm]
  refine ⟨h, h, h, fun a b c => ?_⟩
  simp only [scaled, one_smul, LinearMap.mul_apply']
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => by ring

/-- A convolution product of forms on the one-dimensional algebra is multiplied out at `1`. -/
theorem list_prod_apply_one (L : List (WithConv (ℂ →ₗ[ℂ] ℂ))) :
    L.prod (1 : ℂ) = (L.map fun f => f (1 : ℂ)).prod := by
  induction L with
  | nil => simp [LinearMap.convOne_def]
  | cons f L ih => simp [ih]

/-- A product over the curves of one colour is one over the crossings of that colour. -/
theorem prod_curves {X : Type*} [Fintype X] {g : ℕ} {L : Fin g → List X}
    (h : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (f : X → ℂ) :
    ∏ i, ((L i).map f).prod = ∏ x, f x := by
  classical
  rw [← Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (h.2 x),
    List.prod_toFinset f h.1, List.map_flatten, List.prod_flatten, List.map_map,
    List.map_ofFn, List.prod_ofFn]
  rfl

/-- Value. For the one-dimensional triplet the bracket of every datum is `1`. -/
theorem bracket_scalar {g : ℕ} (D : Code g) :
    D.bracket (scaled 1) (scaled 1) (scaled 1) = 1 := by
  have hS : ∀ (ε : ℤˣ) (x : ℂ), Code.signMap ℂ ε x = x := fun ε x => by
    unfold Code.signMap
    split <;> simp
  simp only [Code.bracket, regularElement_scalar, list_prod_apply_one,
    List.map_map]
  erw [sum_scalar]
  erw [sum_scalar]
  erw [sum_scalar]
  rw [prod_curves D.curveA_once, prod_curves D.curveB_once, prod_curves D.curveC_once]
  simp only [Fintype.prod_sum_type, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hS, scaled,
    one_smul, LinearMap.mul_apply', mul_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have h := coord_mul_basis ⟨0, by simp⟩
  generalize (Module.finBasis ℂ ℂ).coord ⟨0, by simp⟩ 1 = u at h ⊢
  generalize Module.finBasis ℂ ℂ ⟨0, by simp⟩ = v at h ⊢
  calc _ = (u * v) ^ D.numAB * (u * v) ^ D.numBC * (u * v) ^ D.numCA := by ring
    _ = 1 := by simp [h]

/-- Value. For the one-dimensional triplet and any cube root of unity `ξ` the invariant of a
diagram of genus `g` is `ξ^(-g)`. -/
theorem isInvariantValueAt_scalar (ξ : ℂˣ) (T : Diagram) (z : ℂ) :
    IsInvariantValueAt (scaled 1) (scaled 1) (scaled 1) ξ T z ↔
      (ξ : ℂ) ^ 3 = 1 ∧ z = ((ξ : ℂ) ^ T.genus)⁻¹ := by
  simp only [IsInvariantValueAt, bracket_scalar, mul_one]
  rw [and_iff_right isTriplet_scalar, exists_and_right,
    and_iff_right (FurtherTheory.exists_isCode T)]

/-- Value. The choice of the root is felt: for a cube root of unity `ω` the torus diagram has
the one value `ω⁻¹`. -/
theorem isInvariantValueAt_torus (ω : ℂˣ) (hω : (ω : ℂ) ^ 3 = 1) (z : ℂ) :
    IsInvariantValueAt (scaled 1) (scaled 1) (scaled 1) ω TorusDiagram.diagram z ↔
      z = (ω : ℂ)⁻¹ := by
  rw [isInvariantValueAt_scalar, and_iff_right hω]
  simp [TorusDiagram.diagram]

/-- Value. With the real root the one-dimensional triplet gives `1` to every diagram. -/
theorem isInvariantValue_scalar (T : Diagram) (z : ℂ) :
    IsInvariantValue (scaled 1) (scaled 1) (scaled 1) T z ↔ z = 1 := by
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨h3, hz⟩ := (isInvariantValueAt_scalar _ T z).1 h
    have h3' : r ^ 3 = 1 := by
      simpa only [Units.val_mk0, ← Complex.ofReal_pow, Complex.ofReal_eq_one] using h3
    rw [Units.val_mk0, (pow_eq_one_iff_of_nonneg hr.le (by norm_num)).1 h3'] at hz
    simpa using hz
  · rintro rfl
    exact ⟨1, one_pos, (isInvariantValueAt_scalar _ T 1).2 ⟨by simp, by simp⟩⟩

/-- Value. In genus zero the bracket is `1`. -/
theorem bracket_genus_zero {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
    [HopfAlgebra k C] [FiniteDimensional k C] (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) {g : ℕ} (hg : g = 0) (D : Code g) : D.bracket P Q R = 1 := by
  subst hg
  obtain ⟨ha, hb, hc⟩ := CodeSanity.num_eq_zero_of_genus_zero D
  obtain ⟨nA, nB, nC, cA, cB, cC, sA, sB, sC, oA, oB, oC⟩ := D
  obtain rfl : nA = 0 := ha
  obtain rfl : nB = 0 := hb
  obtain rfl : nC = 0 := hc
  simp [Code.bracket]

/-- Value. The sphere diagram of genus zero has the value `1` for every triplet with positive
bracket of the stabilising datum, and no value otherwise. -/
theorem isInvariantValue_sphere {A B C : Type*} [Ring A] [HopfAlgebra ℂ A]
    [FiniteDimensional ℂ A] [Ring B] [HopfAlgebra ℂ B] [FiniteDimensional ℂ B] [Ring C]
    [HopfAlgebra ℂ C] [FiniteDimensional ℂ C] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (Q : B →ₗ[ℂ] C →ₗ[ℂ] ℂ)
    (R : C →ₗ[ℂ] A →ₗ[ℂ] ℂ) (z : ℂ) :
    IsInvariantValue P Q R SphereDiagram.diagram z ↔
      z = 1 ∧ Hopf.IsTriplet P Q R ∧
        ∃ r : ℝ, 0 < r ∧ (r : ℂ) ^ 3 = Code.stabilising.bracket P Q R := by
  have h1 : ∀ D : Code SphereDiagram.diagram.genus, D.bracket P Q R = 1 :=
    bracket_genus_zero P Q R rfl
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨hT, h3, D, -, rfl⟩ := h
    refine ⟨?_, hT, r, hr, h3⟩
    rw [h1 D]
    simp [SphereDiagram.diagram]
  · rintro ⟨rfl, hT, r, hr, h3⟩
    exact ⟨r, hr, hT, h3, SphereDiagram.code, SphereDiagram.isCode_code, by
      rw [h1 SphereDiagram.code]; simp [SphereDiagram.diagram]⟩

/-- The pairing by the two counits. -/
abbrev counitPairing (A B : Type) [Ring A] [HopfAlgebra ℂ A] [Ring B] [HopfAlgebra ℂ B] :
    A →ₗ[ℂ] B →ₗ[ℂ] ℂ :=
  (LinearMap.mul ℂ ℂ).compl₁₂ (counit (R := ℂ) (A := A)) (counit (R := ℂ) (A := B))

/-- The group algebra of the group of two elements. -/
abbrev Two : Type := MonoidAlgebra ℂ (Multiplicative (ZMod 2))

/-- Example. In genus zero the value does not feel the root: the triplet of the counits of the
algebras of dimensions `2`, `1`, `1` has bracket `8`, root `2`, and gives the sphere `1`. -/
theorem exists_genus_zero_value_one :
    ∃ (P : Two →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) (Q : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) (R : ℂ →ₗ[ℂ] Two →ₗ[ℂ] ℂ) (T : Diagram),
      T.genus = 0 ∧ Code.stabilising.bracket P Q R = 8 ∧ IsInvariantValue P Q R T 1 := by
  have h : Code.stabilising.bracket (counitPairing Two ℂ) (counitPairing ℂ ℂ)
      (counitPairing ℂ Two) = 8 := by
    rw [CodeSanity.bracket_stabilising_counit,
      Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℂ)]
    norm_num
  refine ⟨_, _, _, SphereDiagram.diagram, rfl, h, (isInvariantValue_sphere _ _ _ 1).2
    ⟨rfl, ⟨Hopf.TripletSanity.isDoubletPairing_counit,
      Hopf.TripletSanity.isDoubletPairing_counit, Hopf.TripletSanity.isDoubletPairing_counit,
      fun a b c => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => by simp [counitPairing]; ring⟩, 2, two_pos, ?_⟩⟩
  rw [h]
  norm_num

/-- Non-example. Forms that are no triplet have no value, though the bracket `64` of the
stabilising datum for the forms scaled by `8`, `1`, `1` has the real cube root `4` and they are
admissible. -/
theorem not_isInvariantValue_scaled (T : Diagram) (z : ℂ) :
    ¬ IsInvariantValue (scaled 8) (scaled 1) (scaled 1) T z ∧
      IsAdmissible (scaled 8) (scaled 1) (scaled 1) := by
  refine ⟨?_, Units.mk0 4 (by norm_num), ?_⟩
  · rintro ⟨r, hr, hT, -⟩
    have := hT.isDoubletPairing_fst.one_left 1
    simp [scaled] at this
  · rw [(bracket_scaled 8 1 1).1]
    norm_num

/-- Law. There is at most one positive real cube root, so a datum of a diagram gives one value. -/
theorem root_unique {ξ ξ' : ℝ} (h : 0 < ξ) (h' : 0 < ξ') (he : (ξ : ℂ) ^ 3 = (ξ' : ℂ) ^ 3) :
    ξ = ξ' :=
  (pow_left_inj₀ h.le h'.le (by norm_num : (3 : ℕ) ≠ 0)).1 (by exact_mod_cast he)


/-- Law. With one root a diagram has at most one value. -/
theorem isInvariantValueAt_unique {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
    [HopfAlgebra k C] [FiniteDimensional k C] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} {ξ : kˣ} {T : Diagram} {z z' : k}
    (h : IsInvariantValueAt P Q R ξ T z) (h' : IsInvariantValueAt P Q R ξ T z') : z' = z := by
  obtain ⟨-, -, D, hD, rfl⟩ := h
  obtain ⟨-, -, D', hD', rfl⟩ := h'
  rw [HandleCalculus.bracket_eq_of_isCode hD hD']

/-- Law. An admissible triplet gives each diagram exactly one value: a datum can be read off every
diagram, and the number does not depend on the datum. -/
theorem existsUnique_isInvariantValueAt {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
    [HopfAlgebra k C] [FiniteDimensional k C] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} (hT : Hopf.IsTriplet P Q R) {ξ : kˣ}
    (hξ : (ξ : k) ^ 3 = Code.stabilising.bracket P Q R) (T : Diagram) :
    ∃! z, IsInvariantValueAt P Q R ξ T z := by
  obtain ⟨D, hD⟩ := FurtherTheory.exists_isCode T
  exact ⟨_, ⟨hT, hξ, D, hD, rfl⟩, fun _ h' => isInvariantValueAt_unique ⟨hT, hξ, D, hD, rfl⟩ h'⟩

/-- Law. A diagram has at most one invariant value over `ℂ`. -/
theorem isInvariantValue_unique {A B C : Type*} [Ring A] [HopfAlgebra ℂ A]
    [FiniteDimensional ℂ A] [Ring B] [HopfAlgebra ℂ B] [FiniteDimensional ℂ B] [Ring C]
    [HopfAlgebra ℂ C] [FiniteDimensional ℂ C] {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} {Q : B →ₗ[ℂ] C →ₗ[ℂ] ℂ}
    {R : C →ₗ[ℂ] A →ₗ[ℂ] ℂ} {T : Diagram} {z z' : ℂ} (h : IsInvariantValue P Q R T z)
    (h' : IsInvariantValue P Q R T z') : z' = z := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h'⟩ := h'
  obtain rfl : r = r' := root_unique hr hr' (by
    have := h.2.1.trans h'.2.1.symm
    simpa using this)
  exact isInvariantValueAt_unique h h'

/-- Law. Stabilisation: adding the stabilising datum to a datum does not change the number. -/
theorem normalised_bracket_stabilised {k A B C : Type} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
    [HopfAlgebra k C] [FiniteDimensional k C] (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) {ξ : kˣ} (hξ : (ξ : k) ^ 3 = Code.stabilising.bracket P Q R) {g : ℕ}
    (D : Code g) :
    ((ξ : k) ^ (g + 3))⁻¹ * (CodeSanity.sumCode D Code.stabilising).bracket P Q R =
      ((ξ : k) ^ g)⁻¹ * D.bracket P Q R := by
  rw [CodeSanity.bracket_sumCode, ← hξ, pow_add, mul_inv]
  field_simp [ξ.ne_zero]

/-- Law. A diagram that has the sum of data of two diagrams as a datum, as a connected sum has,
takes the product of their values. -/
theorem isInvariantValueAt_sum {k A B C : Type} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
    [HopfAlgebra k C] [FiniteDimensional k C] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} {ξ : kˣ} {T T' S : Diagram} {D : Code T.genus} {D' : Code T'.genus}
    (hD : IsCode T D) (hD' : IsCode T' D') (hS : S.genus = T.genus + T'.genus)
    (hE : IsCode S (hS ▸ CodeSanity.sumCode D D')) {z z' : k}
    (h : IsInvariantValueAt P Q R ξ T z) (h' : IsInvariantValueAt P Q R ξ T' z') :
    IsInvariantValueAt P Q R ξ S (z * z') := by
  obtain rfl := isInvariantValueAt_unique ⟨h.1, h.2.1, D, hD, rfl⟩ h
  obtain rfl := isInvariantValueAt_unique ⟨h'.1, h'.2.1, D', hD', rfl⟩ h'
  refine ⟨h.1, h.2.1, _, hE, ?_⟩
  have key : ∀ (m : ℕ) (hm : m = T.genus + T'.genus),
      ((ξ : k) ^ T.genus)⁻¹ * D.bracket P Q R * (((ξ : k) ^ T'.genus)⁻¹ * D'.bracket P Q R) =
        ((ξ : k) ^ m)⁻¹ * (hm ▸ CodeSanity.sumCode D D' : Code m).bracket P Q R := by
    rintro m rfl
    rw [CodeSanity.bracket_sumCode, pow_add, mul_inv]
    ring
  exact key _ hS

/-- Law. Stabilising keeps the value: a diagram that has the sum of a datum of `T` and of the
stabilising datum as a datum takes the value of `T`. -/
theorem isInvariantValueAt_stabilised {k A B C : Type} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
    [HopfAlgebra k C] [FiniteDimensional k C] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} {ξ : kˣ} {T S : Diagram} {D : Code T.genus} (hD : IsCode T D)
    (hS : S.genus = T.genus + 3)
    (hE : IsCode S (hS ▸ CodeSanity.sumCode D Code.stabilising)) {z : k}
    (h : IsInvariantValueAt P Q R ξ T z) : IsInvariantValueAt P Q R ξ S z := by
  obtain rfl := isInvariantValueAt_unique ⟨h.1, h.2.1, D, hD, rfl⟩ h
  refine ⟨h.1, h.2.1, _, hE, ?_⟩
  have key : ∀ (m : ℕ) (hm : m = T.genus + 3), ((ξ : k) ^ T.genus)⁻¹ * D.bracket P Q R =
      ((ξ : k) ^ m)⁻¹ * (hm ▸ CodeSanity.sumCode D Code.stabilising : Code m).bracket P Q R := by
    rintro m rfl
    exact (normalised_bracket_stabilised P Q R h.2.1 D).symm
  exact key _ hS

/-- Example. The cyclic triplet of `ℤ/N` gives the torus diagram the one value
`(∑ ω^(-a²)) / N`, with the root `N²`. -/
theorem isInvariantValue_cyclic {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N) (z : ℂ) :
    IsInvariantValue (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      (Hopf.TripletSanity.cyclicPairing (N := N) ω) (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      TorusDiagram.diagram z ↔
        z = (∑ a : ZMod N, AddChar.zmodChar N hω.pow_eq_one (-(a * a))) / N := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 2
  have hval : IsInvariantValue (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      (Hopf.TripletSanity.cyclicPairing (N := N) ω) (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      TorusDiagram.diagram
      ((∑ a : ZMod N, AddChar.zmodChar N hω.pow_eq_one (-(a * a))) / N) := by
    refine ⟨(N : ℝ) ^ 2, hN, (Hopf.TripletSanity.exists_cyclic_triplet hω.pow_eq_one).choose, ?_,
      TorusCurves.code, TorusDiagram.isCode_code, ?_⟩
    · rw [CodeSanity.bracket_stabilising_cyclic hω]
      push_cast [Units.val_mk0]
      ring
    · have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
      show _ = (((_ : ℂˣ) : ℂ) ^ 1)⁻¹ * TorusCurves.code.bracket _ _ _
      rw [CodeSanity.bracket_torus_cyclic hω, Units.val_mk0, pow_one]
      push_cast
      field_simp
  exact ⟨fun h => isInvariantValue_unique hval h, fun h => h ▸ hval⟩

/-- Value. For `N = 2` the invariant of the torus diagram is `0`. -/
theorem isInvariantValue_cyclic_two :
    IsInvariantValue (Hopf.TripletSanity.cyclicPairing (N := 2) (-1 : ℂ))
      (Hopf.TripletSanity.cyclicPairing (N := 2) (-1 : ℂ))
      (Hopf.TripletSanity.cyclicPairing (N := 2) (-1 : ℂ)) TorusDiagram.diagram 0 := by
  rw [isInvariantValue_cyclic (IsPrimitiveRoot.neg_one 0 (by norm_num))]
  have hu : ∀ f : ZMod 2 → ℂ, ∑ a, f a = f 0 + f 1 := fun f => Fin.sum_univ_two f
  rw [hu]
  simp [AddChar.zmodChar_apply, ZMod.val_one]

section SphereAndProduct

variable {A B C : Type} [Ring A] [HopfAlgebra ℂ A] [FiniteDimensional ℂ A]
  [Ring B] [HopfAlgebra ℂ B] [FiniteDimensional ℂ B]
  [Ring C] [HopfAlgebra ℂ C] [FiniteDimensional ℂ C]
  {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} {Q : B →ₗ[ℂ] C →ₗ[ℂ] ℂ} {R : C →ₗ[ℂ] A →ₗ[ℂ] ℂ}

/-- Value. The 4-sphere, from its standard stabilising diagram, has the value `1`. -/
theorem isInvariantValueAt_stabilising (hT : Hopf.IsTriplet P Q R) {ξ : ℂˣ}
    (hξ : (ξ : ℂ) ^ 3 = Code.stabilising.bracket P Q R) (z : ℂ) :
    IsInvariantValueAt P Q R ξ HandleCalculus.DiagramModels.stabilisingReversed z ↔ z = 1 := by
  have h : IsInvariantValueAt P Q R ξ HandleCalculus.DiagramModels.stabilisingReversed 1 :=
    ⟨hT, hξ, Code.stabilising, HandleCalculus.DiagramModels.isCode_stabilisingReversed, by
      refine Eq.trans ?_ (congrArg (((ξ : ℂ) ^ 3)⁻¹ * ·) hξ)
      exact (inv_mul_cancel₀ (pow_ne_zero 3 ξ.ne_zero)).symm⟩
  exact ⟨isInvariantValueAt_unique h, fun e => e ▸ h⟩

/-- Value. The diagram of `S¹ × S³`, three parallel curves on the torus, has the value
`ξ⁻¹ dim A dim B dim C`. -/
theorem isInvariantValueAt_parallel (hT : Hopf.IsTriplet P Q R) {ξ : ℂˣ}
    (hξ : (ξ : ℂ) ^ 3 = Code.stabilising.bracket P Q R) (z : ℂ) :
    IsInvariantValueAt P Q R ξ HandleCalculus.Stabilising.parallelDiagram z ↔
      z = (ξ : ℂ)⁻¹ * ((Module.finrank ℂ A : ℂ) * Module.finrank ℂ B * Module.finrank ℂ C) := by
  have h : IsInvariantValueAt P Q R ξ HandleCalculus.Stabilising.parallelDiagram
      ((ξ : ℂ)⁻¹ * ((Module.finrank ℂ A : ℂ) * Module.finrank ℂ B * Module.finrank ℂ C)) :=
    ⟨hT, hξ, CodeSanity.unlinked 1,
      HandleCalculus.Stabilising.isCode_parallelDiagram _ rfl rfl rfl, by
      show _ = ((ξ : ℂ) ^ 1)⁻¹ * (CodeSanity.unlinked 1).bracket P Q R
      rw [CodeSanity.bracket_unlinked, pow_one, pow_one]⟩
  exact ⟨isInvariantValueAt_unique h, fun e => e ▸ h⟩

/-- Value. The cyclic triplet of `ℤ/N` gives the diagram of `S¹ × S³` the value `N`. -/
theorem isInvariantValue_cyclic_parallel {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (z : ℂ) :
    IsInvariantValue (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      (Hopf.TripletSanity.cyclicPairing (N := N) ω) (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      HandleCalculus.Stabilising.parallelDiagram z ↔ z = (N : ℂ) := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 2
  have hd : (Module.finrank ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod N))) : ℂ) = N := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod N)) ℂ)]
    simp
  have h : IsInvariantValue (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      (Hopf.TripletSanity.cyclicPairing (N := N) ω) (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      HandleCalculus.Stabilising.parallelDiagram (N : ℂ) := by
    refine ⟨(N : ℝ) ^ 2, hN, (isInvariantValueAt_parallel
      (Hopf.TripletSanity.exists_cyclic_triplet hω.pow_eq_one).choose ?_ _).2 ?_⟩
    · rw [CodeSanity.bracket_stabilising_cyclic hω, Units.val_mk0]
      push_cast
      ring
    · have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
      rw [hd, Units.val_mk0]
      push_cast
      field_simp
  exact ⟨fun h' => isInvariantValue_unique h h', fun e => e ▸ h⟩

end SphereAndProduct

open CodeSanity (elt regularElement_cyclic stateSum_stabilising cyclicPairing_elt antipode_elt
  sum_char prod_elt sum_coord_mul sum_six)

/-- Value. The character of the inverse root is that of the root at the negative. -/
theorem zmodChar_inv {N : ℕ} [NeZero N] {ω : ℂ} (hω : ω ^ N = 1) (hω' : ω⁻¹ ^ N = 1)
    (x : ZMod N) :
    AddChar.zmodChar N hω' x = AddChar.zmodChar N hω (-x) := by
  rw [AddChar.map_neg_eq_inv, AddChar.zmodChar_apply, AddChar.zmodChar_apply, inv_pow]

/-- Value. For the pairings `ω^(ab)`, `ω^(bc)`, `ω^(-ca)` of the source's cyclic triplet the
brackets of the stabilising datum and of that of the torus are `N⁶` and `N ∑ ω^(a²)`. -/
theorem bracket_source {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N) :
    Code.stabilising.bracket (Hopf.TripletSanity.cyclicPairing (N := N) ω)
        (Hopf.TripletSanity.cyclicPairing (N := N) ω)
        (Hopf.TripletSanity.cyclicPairing (N := N) ω⁻¹) = (N : ℂ) ^ 6 ∧
      TorusCurves.code.bracket (Hopf.TripletSanity.cyclicPairing (N := N) ω)
        (Hopf.TripletSanity.cyclicPairing (N := N) ω)
        (Hopf.TripletSanity.cyclicPairing (N := N) ω⁻¹) =
          N * ∑ a : ZMod N, AddChar.zmodChar N hω.pow_eq_one (a * a) := by
  have hinv : ω⁻¹ ^ N = 1 := by rw [inv_pow, hω.pow_eq_one, inv_one]
  set P := Hopf.TripletSanity.cyclicPairing (N := N) ω with hP
  set R := Hopf.TripletSanity.cyclicPairing (N := N) ω⁻¹ with hR
  have hPe : ∀ a b : ZMod N, P (elt ℂ a) (elt ℂ b) = AddChar.zmodChar N hω.pow_eq_one (a * b) :=
    fun a b => cyclicPairing_elt hω.pow_eq_one a b
  have hRe : ∀ a b : ZMod N, R (elt ℂ a) (elt ℂ b) =
      AddChar.zmodChar N hω.pow_eq_one (-(a * b)) :=
    fun a b => (cyclicPairing_elt hinv a b).trans (zmodChar_inv _ _ _)
  constructor
  · have h2 : ∀ (F G : MonoidAlgebra ℂ (Multiplicative (ZMod N)) →ₗ[ℂ] ℂ),
        LinearMap.mul' ℂ ℂ (TensorProduct.map F G (comul (R := ℂ)
          (Hopf.regularElement ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod N)))))) =
          ∑ a : ZMod N, F (elt ℂ a) * G (elt ℂ a) := fun F G => by
      simp only [regularElement_cyclic, map_sum,
        (MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self, TensorProduct.map_tmul,
        LinearMap.mul'_apply]
    simp only [Code.bracket_eq_stateSum, stateSum_stabilising, h2]
    simp only [regularElement_cyclic, map_sum, LinearMap.coe_sum, Finset.sum_apply, antipode_elt,
      LinearMap.flip_apply, hPe, hRe, neg_mul, neg_neg]
    have h1 := sum_char hω
    have hl : ∀ b : ZMod N, ∑ x, AddChar.zmodChar N hω.pow_eq_one (b * x) =
        if b = 0 then (N : ℂ) else 0 := fun b => by
      rw [← sum_char hω b]
      exact Finset.sum_congr rfl fun x _ => by rw [mul_comm]
    have hn : ∀ b : ZMod N, ∑ x, AddChar.zmodChar N hω.pow_eq_one (-(x * b)) =
        if b = 0 then (N : ℂ) else 0 := fun b => by
      rw [← sum_char hω b]
      exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp
    have hn' : ∀ b : ZMod N, ∑ x, AddChar.zmodChar N hω.pow_eq_one (-(b * x)) =
        if b = 0 then (N : ℂ) else 0 := fun b => by
      rw [← hn b]
      exact Finset.sum_congr rfl fun x _ => by rw [mul_comm]
    simp only [hl, hn, hn', h1]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · have key : ∀ x y z : ZMod N,
        TorusCurves.code.stateSum P P R (elt ℂ x) (elt ℂ y) (elt ℂ z) =
          P (elt ℂ x) (elt ℂ y) * P (elt ℂ (-y)) (elt ℂ z) * R (elt ℂ (-z)) (elt ℂ x) := by
      intro x y z
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [Code.stateSum, TorusCurves.code, Fin.prod_univ_one, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, Sum.elim_inl, Sum.elim_inr,
        Code.signMap, if_true, hne, if_false, LinearMap.id_coe, id_eq]
      change ∑ a : Fin 1 → Fin _, ∑ b : Fin 1 → Fin _, ∑ c : Fin 1 → Fin _, _ = _
      simp only [← (Equiv.funUnique (Fin 1) (Fin (Module.finrank ℂ
        (MonoidAlgebra ℂ (Multiplicative (ZMod N)))))).symm.sum_comp,
        Equiv.funUnique_symm_apply, uniqueElim_const]
      let e := Module.finBasis ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod N)))
      have hpair : ∀ (f g : WithConv (MonoidAlgebra ℂ (Multiplicative (ZMod N)) →ₗ[ℂ] ℂ))
          (u : ZMod N), (f * g) (elt ℂ u) = f (elt ℂ u) * g (elt ℂ u) := fun f g u => by
        simp
      have e1 : ∑ a, e.coord a (elt ℂ x) * P (e a) (elt ℂ y) = P (elt ℂ x) (elt ℂ y) :=
        sum_coord_mul e (P.flip (elt ℂ y)) _
      have e2 : ∑ b, e.coord b (elt ℂ y) * P (HopfAlgebra.antipode ℂ (e b)) (elt ℂ z) =
          P (elt ℂ (-y)) (elt ℂ z) := by
        rw [← antipode_elt]
        exact sum_coord_mul e (P.flip (elt ℂ z) ∘ₗ HopfAlgebra.antipode ℂ) _
      have e3 : ∑ c, e.coord c (elt ℂ z) * R (HopfAlgebra.antipode ℂ (e c)) (elt ℂ x) =
          R (elt ℂ (-z)) (elt ℂ x) := by
        rw [← antipode_elt]
        exact sum_coord_mul e (R.flip (elt ℂ x) ∘ₗ HopfAlgebra.antipode ℂ) _
      rw [← e1, ← e2, ← e3]
      simp only [hpair, Finset.sum_mul, Finset.mul_sum]
      refine (Finset.sum_comm.trans ((Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans
        Finset.sum_comm)).trans ?_
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      simp only [e]
      ring
    have hlin : TorusCurves.code.bracket P P R = ∑ x, ∑ y, ∑ z,
        TorusCurves.code.stateSum P P R (elt ℂ x) (elt ℂ y) (elt ℂ z) := by
      simp only [Code.bracket, Code.stateSum, TorusCurves.code, Fin.prod_univ_one,
        regularElement_cyclic, map_sum, Finset.sum_mul, Finset.mul_sum]
      exact sum_six _
    rw [hlin]
    simp only [key, hPe, hRe]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    have hz : ∀ z : ZMod N, ∑ y, AddChar.zmodChar N hω.pow_eq_one (x * y) *
        AddChar.zmodChar N hω.pow_eq_one (-y * z) *
          AddChar.zmodChar N hω.pow_eq_one (-(-z * x)) =
        (if x - z = 0 then (N : ℂ) else 0) * AddChar.zmodChar N hω.pow_eq_one (z * x) := by
      intro z
      rw [← sum_char hω (x - z), Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [hz, sub_eq_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Example. The source's cyclic triplet, with two evaluations and the inverse character as
pairings, gives the torus diagram the value `(∑ ω^(a²)) / N` of the table of p.58. -/
theorem isInvariantValue_source {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N) (z : ℂ) :
    IsInvariantValue (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      (Hopf.TripletSanity.cyclicPairing (N := N) ω⁻¹) TorusDiagram.diagram z ↔
        z = (∑ a : ZMod N, AddChar.zmodChar N hω.pow_eq_one (a * a)) / N := by
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 2
  have hP := Hopf.TripletSanity.isDoubletPairing_cyclicPairing (N := N) hω.pow_eq_one
  have hval : IsInvariantValue (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      (Hopf.TripletSanity.cyclicPairing (N := N) ω)
      (Hopf.TripletSanity.cyclicPairing (N := N) ω⁻¹) TorusDiagram.diagram
      ((∑ a : ZMod N, AddChar.zmodChar N hω.pow_eq_one (a * a)) / N) := by
    refine ⟨(N : ℝ) ^ 2, hN, Hopf.TripletSanity.isTriplet_of_isCocomm hP hP
      (Hopf.TripletSanity.isDoubletPairing_cyclicPairing (by
        rw [inv_pow, hω.pow_eq_one, inv_one])), ?_, TorusCurves.code, TorusDiagram.isCode_code, ?_⟩
    · rw [(bracket_source hω).1]
      push_cast [Units.val_mk0]
      ring
    · have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
      show _ = (((_ : ℂˣ) : ℂ) ^ 1)⁻¹ * TorusCurves.code.bracket _ _ _
      rw [(bracket_source hω).2, Units.val_mk0, pow_one]
      push_cast
      field_simp
  exact ⟨fun h => isInvariantValue_unique hval h, fun h => h ▸ hval⟩

/-- Law. Stabilising the sphere diagram keeps the value `1`. -/
theorem isInvariantValueAt_stabilisation {A B C : Type} [Ring A] [HopfAlgebra ℂ A]
    [FiniteDimensional ℂ A] [Ring B] [HopfAlgebra ℂ B] [FiniteDimensional ℂ B] [Ring C]
    [HopfAlgebra ℂ C] [FiniteDimensional ℂ C] {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} {Q : B →ₗ[ℂ] C →ₗ[ℂ] ℂ}
    {R : C →ₗ[ℂ] A →ₗ[ℂ] ℂ} {z : ℂ} (h : IsInvariantValue P Q R SphereDiagram.diagram z) :
    IsStabilisation SphereDiagram.diagram HandleCalculus.DiagramModels.stabilisingReversed ∧
      IsInvariantValue P Q R HandleCalculus.DiagramModels.stabilisingReversed z := by
  obtain ⟨rfl, hT, r, hr, h3⟩ := (isInvariantValue_sphere P Q R z).1 h
  exact ⟨HandleCalculus.DiagramModels.isStabilisation_stabilisingReversed, r, hr,
    (isInvariantValueAt_stabilising hT (by rw [Units.val_mk0]; exact h3) 1).2 rfl⟩

/-- Value. A triplet with stabilising bracket `8` and root `2` gives the stabilised sphere diagram
the value `8 / 2³ = 1`. -/
theorem exists_genus_three_value_one :
    ∃ (P : Two →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) (Q : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) (R : ℂ →ₗ[ℂ] Two →ₗ[ℂ] ℂ),
      Code.stabilising.bracket P Q R = 8 ∧
        IsInvariantValueAt P Q R (Units.mk0 2 two_ne_zero)
          HandleCalculus.DiagramModels.stabilisingReversed 1 := by
  obtain ⟨P, Q, R, T, -, h8, r, hr, hT, -⟩ := exists_genus_zero_value_one
  exact ⟨P, Q, R, h8, (isInvariantValueAt_stabilising hT
    (by rw [h8, Units.val_mk0]; norm_num) 1).2 rfl⟩

/-- Value. A triplet gives the torus diagram `0` and no other number. -/
theorem exists_torus_value_zero :
    ∃ P Q R : Two →ₗ[ℂ] Two →ₗ[ℂ] ℂ,
      ∀ z, IsInvariantValue P Q R TorusDiagram.diagram z ↔ z = 0 :=
  ⟨_, _, _, fun _ => ⟨fun h => isInvariantValue_unique isInvariantValue_cyclic_two h,
    fun h => h ▸ isInvariantValue_cyclic_two⟩⟩

/-- The group algebra of the symmetric group on three letters. -/
abbrev Perm3 : Type := MonoidAlgebra ℂ (Equiv.Perm (Fin 3))

set_option maxHeartbeats 1000000 in
/-- Non-example. Three doublets are not enough: on the group algebra of the symmetric group on
three letters and its dual the evaluation, the counits and the evaluation after the antipode have
a positive bracket and give no value, the triplet relation failing. -/
theorem exists_doublets_no_value :
    ∃ (P : Hopf.OpCop ℂ (Hopf.Dual ℂ Perm3) →ₗ[ℂ] Hopf.Cop ℂ Perm3 →ₗ[ℂ] ℂ)
      (Q : Hopf.Cop ℂ Perm3 →ₗ[ℂ] Perm3 →ₗ[ℂ] ℂ)
      (R : Perm3 →ₗ[ℂ] Hopf.OpCop ℂ (Hopf.Dual ℂ Perm3) →ₗ[ℂ] ℂ),
      Hopf.IsDoubletPairing P ∧ Hopf.IsDoubletPairing Q ∧ Hopf.IsDoubletPairing R ∧
        (∃ r : ℝ, 0 < r ∧ (r : ℂ) ^ 3 = Code.stabilising.bracket P Q R) ∧
        ∀ T z, ¬ IsInvariantValue P Q R T z := by
  classical
  set G := Equiv.Perm (Fin 3)
  set H := MonoidAlgebra ℂ G
  have hss : IsSemisimpleRing H := by
    have : NeZero (Nat.card G : ℂ) := ⟨by simp⟩
    infer_instance
  let P : Hopf.OpCop ℂ (Hopf.Dual ℂ H) →ₗ[ℂ] Hopf.Cop ℂ H →ₗ[ℂ] ℂ :=
    Hopf.evalPairing (k := ℂ) (H := H)
  let Q : Hopf.Cop ℂ H →ₗ[ℂ] H →ₗ[ℂ] ℂ :=
    (LinearMap.mul ℂ ℂ).compl₁₂ (counit (R := ℂ) (A := Hopf.Cop ℂ H)) (counit (R := ℂ) (A := H))
  let R : H →ₗ[ℂ] Hopf.OpCop ℂ (Hopf.Dual ℂ H) →ₗ[ℂ] ℂ :=
    (Hopf.Dual.linearEquiv ℂ H).toLinearMap.flip ∘ₗ HopfAlgebra.antipode ℂ
  refine ⟨P, Q, R, Hopf.isDoubletPairing_evalPairing, Hopf.TripletSanity.isDoubletPairing_counit,
    Hopf.TripletSanity.isDoubletPairing_antipodeEval, ?_, fun T z => ?_⟩
  swap
  · rintro ⟨r, hr, hT, -⟩
    exact Hopf.TripletSanity.not_isTriplet_eval_antipode
      (show Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 by
        decide)
      hT
  have hS := Hopf.isInvolutory_monoidAlgebra ℂ G
  set D : ℂ := (Module.finrank ℂ H : ℂ) with hD
  have hD6 : D = 6 := by
    rw [hD, Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ)]
    simp [G, Fintype.card_perm]
    norm_num [Nat.factorial]
  set e : H := D⁻¹ • Hopf.groupSum ℂ G with he
  have hε : counit (R := ℂ) e = 1 := by
    rw [he, map_smul, Hopf.groupSum, map_sum,
      Finset.sum_congr rfl fun x _ => (MonoidAlgebra.isGroupLikeElem_single_one x).counit_eq_one,
      hD6]
    simp only [Finset.sum_const, Finset.card_univ, G, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul]
    norm_num [Nat.factorial]
  have hr' : Hopf.IsRightIntegral ℂ e := Hopf.isRightIntegral_groupSum.smul _
  have hl' : Hopf.IsLeftIntegral ℂ e := Hopf.isLeftIntegral_groupSum.smul _
  set μ := LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H with hμ
  have hμe : μ e = 1 := HandleCalculus.mulTrace_integral hr' hε
  let ΛA : Hopf.OpCop ℂ (Hopf.Dual ℂ H) := Hopf.OpCop.of ℂ (Hopf.Dual ℂ H) (toConv μ)
  let ΛB : Hopf.Cop ℂ H := (D • e : H)
  let ΛC : H := D • e
  have hregC : Hopf.regularElement ℂ H = ΛC :=
    HandleCalculus.regularElement_eq_of_isRightIntegral hS (hr'.smul D)
      (by rw [map_smul, hε, smul_eq_mul, mul_one])
  have hA : HopfAlgebra.antipode ℂ ΛA = ΛA := by
    have h := (HandleCalculus.isCotrace_regularElement (k := ℂ) (X := Hopf.OpCop ℂ (Hopf.Dual ℂ H))
      fun x => Hopf.Dual.isInvolutory hS x).antipode_eq
    rwa [HandleCalculus.regularElement_opCop_dual] at h
  have hB : HopfAlgebra.antipode ℂ ΛB = ΛB := by
    have h := (HandleCalculus.isCotrace_regularElement
      (HandleCalculus.isInvolutory_cop hS)).antipode_eq
    rwa [HandleCalculus.regularElement_cop hS hr' hε] at h
  have hC : HopfAlgebra.antipode ℂ ΛC = ΛC := by
    have h := (HandleCalculus.isCotrace_regularElement hS).antipode_eq
    rwa [hregC] at h
  refine ⟨36, by norm_num, ?_⟩
  symm
  change Code.stabilising.stateSum P Q R (Hopf.regularElement ℂ _) (Hopf.regularElement ℂ _)
    (Hopf.regularElement ℂ _) = _
  rw [HandleCalculus.regularElement_opCop_dual, hregC, HandleCalculus.regularElement_cop hS hr' hε]
  refine (HandleCalculus.stabilising_contraction_eq _ _ _ ΛA ΛB ΛC).trans ?_
  rw [hA, hB, hC]
  have hQl : Q ΛB = D • counit (R := ℂ) (A := H) := by
    refine LinearMap.ext fun x => ?_
    change counit (R := ℂ) (A := H) (D • e) * counit x = D * counit x
    rw [map_smul, hε, smul_eq_mul, mul_one]
  have hQr : Q.flip ΛC = D • counit (R := ℂ) (A := Hopf.Cop ℂ H) := by
    refine LinearMap.ext fun x => ?_
    change counit (R := ℂ) x * counit (R := ℂ) (A := H) (D • e) = D * counit x
    rw [map_smul, hε, smul_eq_mul, mul_one, mul_comm]
  have h1 : (toConv (P ΛA) * toConv (Q.flip ΛC)) ΛB = D * D := by
    rw [hQr, toConv_smul, mul_smul_comm, show toConv (counit (R := ℂ) (A := Hopf.Cop ℂ H)) = 1
      from (congrArg toConv (by ext; simp)).trans rfl, mul_one]
    change D * μ (D • e) = _
    rw [map_smul, hμe, smul_eq_mul, mul_one]
  have h2 : (toConv (Q ΛB) * toConv (R.flip ΛA)) ΛC = D * D := by
    rw [hQl, toConv_smul, smul_mul_assoc, show toConv (counit (R := ℂ) (A := H)) = 1
      from (congrArg toConv (by ext; simp)).trans rfl, one_mul]
    change D * μ (HopfAlgebra.antipode ℂ ΛC) = _
    rw [hC, map_smul, hμe, smul_eq_mul, mul_one]
  have h0 : (toConv (P.flip ΛB) * toConv (R ΛC)) ΛA = D * D := by
    have hR : R ΛC = Hopf.Dual.eval ℂ H (D • e) := by
      change (Hopf.Dual.linearEquiv ℂ H).toLinearMap.flip (HopfAlgebra.antipode ℂ ΛC) = _
      rw [hC]
      rfl
    have h : μ ((D • e) * (D • e)) = D * D := by
      rw [(hl'.smul D) (D • e)]
      simp [map_smul, hε, hμe]
    refine Eq.trans ?_ h
    rw [hR]
    change LinearMap.mul' ℂ ℂ (TensorProduct.map (Hopf.Dual.eval ℂ H (D • e))
      (Hopf.Dual.eval ℂ H (D • e)) (TensorProduct.comm ℂ _ _
        (Coalgebra.comul (R := ℂ) (toConv μ)))) = _
    rw [Hopf.mul'_map_comm, Hopf.Dual.mul'_map_eval]
    exact Hopf.Dual.dualDistrib_comul_tmul ℂ H (toConv μ) _ _
  rw [h0, h1, h2, hD6]
  norm_num


section Unbalanced

open HandleCalculus.Stabilising (diagramCode isCode_diagram)

/-- Value. The datum of the torus diagram of the 4-sphere whose three pairs of colours have different
numbers of summands pairs the element of the curve that crosses with those of the two parallel ones,
with the antipode at one of the two crossings. -/
theorem stateSum_diagramCode {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
    [HopfAlgebra k C] [FiniteDimensional k C] (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) (ΛA : A) (ΛB : B) (ΛC : C) :
    diagramCode.stateSum P Q R ΛA ΛB ΛC = LinearMap.mul' k k (TensorProduct.map (P.flip ΛB)
      (R (HopfAlgebra.antipode k ΛC)) (comul (R := k) ΛA)) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine Eq.trans ?_ (CodeSanity.stateSum_twoCrossings P Q (R ∘ₗ HopfAlgebra.antipode k) ΛA ΛB ΛC)
  simp only [Code.stateSum, diagramCode, CodeSanity.twoCrossings, Code.signMap, if_true, hne,
    if_false, LinearMap.comp_apply, LinearMap.id_apply]
  rfl

open CodeSanity in
/-- Law. The source's theorem needs its condition on the three pairs of colours.  For a triplet of
commutative group algebras and a cube root of its stabilising bracket a diagram of the 4-sphere with
one number of summands has the value `1`; a diagram of the same sphere with different numbers has
another value. -/
theorem exists_isInvariantValueAt_one_and_unbalanced :
    ∃ (P : Two →ₗ[ℂ] Two →ₗ[ℂ] ℂ) (Q : Two →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) (R : ℂ →ₗ[ℂ] Two →ₗ[ℂ] ℂ) (ξ : ℂˣ)
      (X : Manifold.OrientedManifold.{0} (𝓡 4)) (T T' : Diagram) (z : ℂ),
      (IsDiagramOf T X ∧ (T.k 0 = T.k 1 ∧ T.k 1 = T.k 2) ∧ IsInvariantValueAt P Q R ξ T 1) ∧
        IsDiagramOf T' X ∧ T'.k 0 ≠ T'.k 1 ∧ IsInvariantValueAt P Q R ξ T' z ∧ z ≠ 1 := by
  let P := Hopf.TripletSanity.cyclicPairing (k := ℂ) (N := 2) (-1)
  let Q := counitPairing Two ℂ
  let R := counitPairing ℂ Two
  have hv : ∀ a b : ZMod 2, P (elt ℂ a) (elt ℂ b) = (-1) ^ (a.val * b.val) := fun a b =>
    Hopf.TripletSanity.cyclicPairing_single (-1 : ℂ) _ _
  have hc : ∀ a : ZMod 2, counit (R := ℂ) (elt ℂ a) = 1 := fun a =>
    (MonoidAlgebra.isGroupLikeElem_single_one _).counit_eq_one
  have hd : ∀ a : ZMod 2, comul (R := ℂ) (elt ℂ a) = elt ℂ a ⊗ₜ[ℂ] elt ℂ a := fun a =>
    (MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self
  have hu : ∀ F : ZMod 2 → ℂ, ∑ a, F a = F 0 + F 1 := fun F => Fin.sum_univ_two F
  have hb : Code.stabilising.bracket P Q R = 16 := by
    rw [Code.bracket_eq_stateSum, stateSum_stabilising, regularElement_cyclic, regularElement_scalar]
    simp only [map_sum, hd, antipode_elt, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.flip_apply, LinearMap.sum_apply, Q, R, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', hc, hv, hu]
    norm_num [ZMod.val_one]
  have hb' : diagramCode.bracket P Q R = 2 := by
    rw [Code.bracket_eq_stateSum, stateSum_diagramCode, regularElement_cyclic, regularElement_scalar]
    simp only [map_sum, hd, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply,
      LinearMap.sum_apply, R, LinearMap.compl₁₂_apply, LinearMap.mul_apply', hc, hv, hu]
    norm_num [ZMod.val_one]
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq (16 : ℂ) (n := 3) (by norm_num)
  have h0 : ξ ≠ 0 := by
    rintro rfl
    norm_num at hξ
  have hne : ξ ≠ 2 := by
    rintro rfl
    norm_num at hξ
  have hT : Hopf.IsTriplet P Q R := Hopf.TripletSanity.isTriplet_of_isCocomm
    (Hopf.TripletSanity.isDoubletPairing_cyclicPairing (by norm_num))
    Hopf.TripletSanity.isDoubletPairing_counit Hopf.TripletSanity.isDoubletPairing_counit
  have h3 : ((Units.mk0 ξ h0 : ℂˣ) : ℂ) ^ 3 = Code.stabilising.bracket P Q R := by
    rw [hb, Units.val_mk0, hξ]
  obtain ⟨o, ho⟩ := ManifoldSanity.exists_isDiagramOf_curves
  obtain ⟨T, hg, hk, hX⟩ : ∃ T : Diagram, T.genus = 0 ∧ (T.k 0 = T.k 1 ∧ T.k 1 = T.k 2) ∧
      IsDiagramOf T { carrier := _, orientation := o } := by
    have := Subtype.preconnectedSpace (isConnected_sphere (E := EuclideanSpace ℝ (Fin 5))
      (by simp [← Module.finrank_eq_rank]) 0 zero_le_one).isPreconnected
    obtain ⟨o', h⟩ := ManifoldSanity.exists_isDiagramOf_sphere
    rcases o.eq_or_eq_neg o' with rfl | rfl
    exacts [⟨_, rfl, ⟨rfl, rfl⟩, h⟩, ⟨_, rfl, ⟨rfl, rfl⟩, ManifoldSanity.of_neg h⟩]
  obtain ⟨D, hD⟩ := FurtherTheory.exists_isCode T
  refine ⟨P, Q, R, Units.mk0 ξ h0, _, T, HandleCalculus.Stabilising.diagram, _,
    ⟨hX, hk, hT, h3, D, hD, by
      rw [bracket_genus_zero P Q R hg, hg, pow_zero, inv_one, one_mul]⟩, ho, ?_,
    ⟨hT, h3, diagramCode, isCode_diagram, rfl⟩, fun h => hne ?_⟩
  · simp [HandleCalculus.Stabilising.diagram, Diagram.ofCurves]
  · change (ξ ^ 1)⁻¹ * diagramCode.bracket P Q R = 1 at h
    rwa [hb', pow_one, inv_mul_eq_one₀ h0] at h

end Unbalanced

end

end Trisection.InvariantSanity
