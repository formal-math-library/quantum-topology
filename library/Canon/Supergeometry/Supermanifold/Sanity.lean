/-
Tests for supermanifolds.
-/
import Canon.Supergeometry.Supermanifold
import Canon.Supergeometry.OddPath.Sanity
import Canon.Lemmas.Published5.ComplexForms
import Canon.Lemmas.Published5.ComplexSupermanifold
import Canon.Lemmas.Published5.HopfBundle
import Canon.Lemmas.Supergeometry.SuperDomain
import Canon.Lemmas.Supergeometry.TangentPath
import Canon.Lemmas.Supergeometry.Values
import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Tests for `SuperCommAlgebra` and `Supermanifold`

The sign rule and its agreement with graded supercommutativity; odd elements square to zero; the
standard superdomains, their functions, dimensions and non-commutativity; functions form a sheaf;
dimension `p|q` of a supermanifold constrains its space and its functions; morphisms compose.
The reduced space is metrizable, and countable in dimension `0|q`.  Every function has exactly one
value at each point, and the real valued functions on `ℝ^{1|0}` are the smooth ones.
Homomorphisms: scalings of an exterior algebra, and an algebra map that is none; the translations
of `ℝ^{1|1}` form a group of morphisms; the absolute value underlies no morphism of `ℝ^{1|0}`.
The complex superalgebras of the source are the real ones with an even square root of `-1`.
Over `ℂ` the constants are even and every morphism keeps them; a morphism to dimension `0|0` is
determined by its map.  The supertranslation law gives a
morphism `(θ₀, θ₁) ↦ (θ₀θ₁, θ₀ + θ₁)` from `ℝ^{0|2}` to `ℝ^{1|1}`, which mixes the degrees.  `ΠTN`
has dimension `n|n` and the forms on `N` as its functions, real or complex.  Every complex vector
bundle `E` gives a supermanifold `ΠE`, which need not have a real form.
-/

noncomputable section

section Tests

open TopologicalSpace Set
open scoped Manifold ContDiff

universe u

namespace SuperCommAlgebra.Sanity

variable {A : SuperCommAlgebra.{u}}

/-- Two odd elements anticommute. -/
theorem odd_mul_odd {a b : A} (ha : A.parity a = -a) (hb : A.parity b = -b) :
    a * b = -(b * a) := by
  rw [A.odd_comm a b ha, hb, neg_mul]

/-- An even element commutes with an odd one, and with an even one. -/
theorem even_mul {a b : A} (ha : A.parity a = a) : a * b = b * a :=
  A.even_comm a b ha

/-- An odd element squares to zero. -/
theorem odd_mul_self {a : A} (ha : A.parity a = -a) : a * a = 0 := by
  have h₂ : (2 : ℝ) • (a * a) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (odd_mul_odd ha ha)
  exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero

/-- The even and odd parts, as a grading. -/
def part (A : SuperCommAlgebra.{u}) (i : ZMod 2) : Submodule ℝ A where
  carrier := {a | A.parity a = (-1 : ℝ) ^ i.val • a}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, smul_add]
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, ha, smul_comm]

/-- The sign rule is graded supercommutativity. -/
theorem isSupercommutative_part : GradedAlgebra.IsSupercommutative (part A) := by
  intro i j a b ha hb
  have ha' : A.parity a = (-1 : ℝ) ^ i.val • a := ha
  have hb' : A.parity b = (-1 : ℝ) ^ j.val • b := hb
  have z : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  rcases z i with rfl | rfl <;> rcases z j with rfl | rfl <;>
    simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_smul, neg_smul, mul_zero,
      mul_one, one_mul] at ha' hb' ⊢
  · exact A.even_comm a b ha'
  · exact A.even_comm a b ha'
  · exact (A.even_comm b a hb').symm
  · rw [neg_mul, one_mul]; exact odd_mul_odd ha' hb'

/-- Every element is the sum of an even and an odd one. -/
theorem exists_add_eq (a : A) : ∃ b c, A.parity b = b ∧ A.parity c = -c ∧ a = b + c := by
  refine ⟨(2⁻¹ : ℝ) • (a + A.parity a), (2⁻¹ : ℝ) • (a - A.parity a), ?_, ?_, ?_⟩
  · rw [map_smul, map_add, A.parity_parity, add_comm]
  · rw [map_smul, map_sub, A.parity_parity, ← smul_neg, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ a, smul_smul]
    norm_num

/-- With trivial parity the algebra is commutative. -/
theorem commute_of_parity_eq (h : ∀ a : A, A.parity a = a) (a b : A) : a * b = b * a :=
  A.even_comm a b (h a)

/-- Every element of every superalgebra splits into an even and an odd one. -/
theorem forall_exists_add_eq : ∀ (B : SuperCommAlgebra.{0}) (a : B),
    ∃ b c, B.parity b = b ∧ B.parity c = -c ∧ a = b + c :=
  fun _ a => exists_add_eq a

/-- A superalgebra with nothing odd is commutative, for every superalgebra. -/
theorem commute_of_all_even : ∀ B : SuperCommAlgebra.{0},
    (∀ a : B, B.parity a = a) → ∀ a b : B, a * b = b * a :=
  fun _ h a b => commute_of_parity_eq h a b

/-- Homomorphisms carry odd elements to odd elements. -/
theorem hom_odd {B : SuperCommAlgebra.{u}} (f : Hom A B) {a : A} (ha : A.parity a = -a) :
    B.parity (f a) = -f a := by
  rw [← f.map_parity, ha, map_neg]

/-- Homomorphisms carry even elements to even elements, which commute with everything. -/
theorem hom_even {B : SuperCommAlgebra.{u}} (f : Hom A B) {a : A} (ha : A.parity a = a) :
    B.parity (f a) = f a ∧ ∀ b, f a * b = b * f a := by
  have h : B.parity (f a) = f a := by rw [← f.map_parity, ha]
  exact ⟨h, fun b => even_mul h⟩

/-- The exterior algebra of `ℝ^q` as a superalgebra. -/
def exteriorSuper (q : ℕ) : SuperCommAlgebra.{0} where
  carrier := ExteriorAlgebra ℝ (Fin q → ℝ)
  parity := AlgEquiv.ofBijective CliffordAlgebra.involute
    CliffordAlgebra.involute_involutive.bijective
  parity_parity a := CliffordAlgebra.involute_involutive a
  even_comm a b h := Supermanifold.exterior_even_comm a b h
  odd_comm a b h := Supermanifold.exterior_odd_comm a b h

/-- A morphism: the multiplication of the generators of an exterior algebra by a number. -/
def scale (q : ℕ) (c : ℝ) : Hom (exteriorSuper q) (exteriorSuper q) where
  toAlgHom := ExteriorAlgebra.map (c • LinearMap.id)
  map_parity a := by
    show ExteriorAlgebra.map (c • LinearMap.id) (CliffordAlgebra.involute a) =
      CliffordAlgebra.involute (ExteriorAlgebra.map (c • LinearMap.id) a)
    induction a using ExteriorAlgebra.induction with
    | algebraMap r => simp only [AlgHom.commutes]
    | ι v =>
      rw [show CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ v) = -ExteriorAlgebra.ι ℝ v from
        CliffordAlgebra.involute_ι v, map_neg, ExteriorAlgebra.map_apply_ι]
      exact (CliffordAlgebra.involute_ι _).symm
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

/-- The scalings compose as the numbers multiply. -/
theorem scale_comp (q : ℕ) (c d : ℝ) (v : Fin q → ℝ) :
    (scale q c).comp (scale q d) (ExteriorAlgebra.ι ℝ v) =
      scale q (c * d) (ExteriorAlgebra.ι ℝ v) := by
  refine (AlgHom.comp_apply _ _ _).trans ?_
  rw [show (scale q d).toAlgHom = ExteriorAlgebra.map (d • LinearMap.id) from rfl,
    show (scale q c).toAlgHom = ExteriorAlgebra.map (c • LinearMap.id) from rfl,
    show (scale q (c * d)).toAlgHom = ExteriorAlgebra.map ((c * d) • LinearMap.id) from rfl]
  erw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
  simp [smul_smul, mul_comm]
  rfl

/-- For every number some homomorphism multiplies every generator by it. -/
theorem exists_hom_scaling (q : ℕ) (c : ℝ) : ∃ f : Hom (exteriorSuper q) (exteriorSuper q),
    ∀ v : Fin q → ℝ, f (ExteriorAlgebra.ι ℝ v) = ExteriorAlgebra.ι ℝ (c • v) :=
  ⟨scale q c, fun v => ExteriorAlgebra.map_apply_ι _ v⟩

/-- The product of the two generators of `Λ[θ₀, θ₁]`. -/
def twoForm : ExteriorAlgebra ℝ (Fin 2 → ℝ) :=
  ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 2 → ℝ) *
    ExteriorAlgebra.ι ℝ (Pi.single 1 1 : Fin 2 → ℝ)

theorem twoForm_spec : CliffordAlgebra.involute twoForm = twoForm ∧ twoForm * twoForm = 0 ∧
    twoForm ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [twoForm]
  · have h := ExteriorAlgebra.ι_sq_zero (R := ℝ) (Pi.single 0 1 : Fin 2 → ℝ)
    have hs : ExteriorAlgebra.ι ℝ (Pi.single 1 1 : Fin 2 → ℝ) *
        ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 2 → ℝ) =
        -(ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 2 → ℝ) *
          ExteriorAlgebra.ι ℝ (Pi.single 1 1 : Fin 2 → ℝ)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [twoForm, mul_assoc, ← mul_assoc (ExteriorAlgebra.ι ℝ (Pi.single 1 1 : Fin 2 → ℝ)), hs,
      neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, h, zero_mul, zero_mul, neg_zero]
  · intro h
    refine (Supermanifold.grassmannBasis 2).ne_zero Finset.univ ?_
    have hc : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
    rw [Supermanifold.grassmannBasis, ExteriorAlgebra.basis_apply_ofCard _ hc,
      ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      ExteriorAlgebra.ιMulti_apply]
    have he : ⇑(Finset.univ.orderEmbOfFin hc) = id :=
      (Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_univ _) strictMono_id).symm
    simpa [twoForm, he, List.ofFn_succ] using h

/-- The algebra map `θ ↦ θ₀ θ₁`. -/
def oddToEven : ExteriorAlgebra ℝ (Fin 1 → ℝ) →ₐ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ) :=
  ExteriorAlgebra.lift ℝ ⟨(LinearMap.proj 0).smulRight twoForm, fun v => by
    rw [LinearMap.smulRight_apply, smul_mul_smul_comm, twoForm_spec.2.1, smul_zero]⟩

theorem oddToEven_ι :
    oddToEven (ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ)) = twoForm := by
  rw [oddToEven, ExteriorAlgebra.lift_ι_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Pi.single_eq_same, one_smul]

/-- An algebra map that is no homomorphism of superalgebras: `θ ↦ θ₀ θ₁` changes the parity. -/
theorem exists_algHom_not_hom : ∃ g : exteriorSuper 1 →ₐ[ℝ] exteriorSuper 2,
    ∀ f : Hom (exteriorSuper 1) (exteriorSuper 2), f.toAlgHom ≠ g := by
  refine ⟨oddToEven, fun f hf => ?_⟩
  have hg : f.toAlgHom (ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ) :
      ExteriorAlgebra ℝ (Fin 1 → ℝ)) = (twoForm : ExteriorAlgebra ℝ (Fin 2 → ℝ)) :=
    (AlgHom.congr_fun hf _).trans oddToEven_ι
  have ho := hom_odd f
    (show (exteriorSuper 1).parity
        (ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ) : ExteriorAlgebra ℝ (Fin 1 → ℝ)) = _ from
      CliffordAlgebra.involute_ι _)
  rw [hg] at ho
  refine twoForm_spec.2.2 ?_
  have h2 : twoForm = -twoForm := twoForm_spec.1.symm.trans ho
  have h3 : (2 : ℝ) • twoForm = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 h2
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- The source's complex superalgebras, with complex linear parity and the sign rule, are real
ones with an even square root of `-1`. -/
theorem exists_of_complex (C : Type) [Ring C] [Algebra ℂ C] [Algebra ℝ C] [IsScalarTower ℝ ℂ C]
    (π : C ≃ₐ[ℂ] C) (h : ∀ a, π (π a) = a) (he : ∀ a b, π a = a → a * b = b * a)
    (ho : ∀ a b, π a = -a → a * b = π b * a) :
    ∃ A : SuperCommAlgebra.{0}, A.carrier = C ∧ ∃ I : A, A.parity I = I ∧ I * I = -1 :=
  ⟨⟨C, π.restrictScalars ℝ, h, he, ho⟩, rfl, algebraMap ℂ C Complex.I, π.commutes _, by
    show algebraMap ℂ C Complex.I * algebraMap ℂ C Complex.I = -1
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]⟩

/-- Conversely, an even square root of `-1` makes a real superalgebra a complex one with complex
linear parity. -/
theorem exists_complex_algebra (A : SuperCommAlgebra.{0}) {I : A} (hI : A.parity I = I)
    (hI2 : I * I = -1) : ∃ _ : Algebra ℂ A, ∀ (z : ℂ) (a : A), A.parity (z • a) = z • A.parity a :=
  let l : ℂ →ₐ[ℝ] A := Complex.lift ⟨I, hI2⟩
  have hl : ∀ z, A.parity (l z) = l z := fun z => by
    simp [l, Complex.liftAux_apply, map_add, map_smul, AlgEquiv.commutes, hI]
  ⟨l.toRingHom.toAlgebra' fun z a => A.even_comm (l z) a (hl z), fun z a =>
    (map_mul A.parity (l z) a).trans (congrArg (· * A.parity a) (hl z))⟩

/-- Between such algebras the source's homomorphisms, which are complex linear, are the real ones
that send the square root of `-1` to the square root of `-1`. -/
theorem hom_complexLift {A B : SuperCommAlgebra.{0}} (f : Hom A B) (I : A) (J : B)
    (hI : I * I = -1) (hJ : J * J = -1) (z : ℂ) (hf : f I = J) (a : A) :
    f (Complex.lift ⟨I, hI⟩ z * a) = Complex.lift ⟨J, hJ⟩ z * f a := by
  simp [Complex.liftAux_apply, map_add, map_mul, hf, AlgHom.commutes, add_mul]

/-- Homomorphisms over `ℂ` commute with the multiplication by complex numbers. -/
theorem hom_complex_smul {A B : SuperCommAlgebra.{0}} [Algebra ℂ A] [Algebra ℂ B] (f : Hom A B ℂ)
    (z : ℂ) (a : A) : f (z • a) = z • f a :=
  map_smul f.toAlgHom z a

/-- Over `ℂ` the complex numbers have at most one homomorphism to a complex superalgebra. -/
theorem subsingleton_complex_hom {A B : SuperCommAlgebra.{0}} [Algebra ℂ A] [Algebra ℂ B]
    (h : Function.Surjective (algebraMap ℂ A)) : Subsingleton (Hom A B ℂ) :=
  ⟨fun f g => Hom.ext <| funext fun a => by
    obtain ⟨z, rfl⟩ := h a
    exact (f.toAlgHom.commutes z).trans (g.toAlgHom.commutes z).symm⟩

/-- A real homomorphism between complex superalgebras is one over `ℂ` if and only if it keeps `i`. -/
theorem exists_complex_hom_iff {A B : SuperCommAlgebra.{0}} [Algebra ℂ A] [Algebra ℂ B]
    [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ B] (f : Hom A B) :
    (∃ g : Hom A B ℂ, ∀ a, g a = f a) ↔ f (algebraMap ℂ A Complex.I) = algebraMap ℂ B Complex.I := by
  refine ⟨fun ⟨g, hg⟩ => (hg _).symm.trans (g.toAlgHom.commutes _), fun h => ⟨⟨
    { toFun := f
      map_one' := map_one f.toAlgHom
      map_mul' := map_mul f.toAlgHom
      map_zero' := map_zero f.toAlgHom
      map_add' := map_add f.toAlgHom
      commutes' := fun z => ?_ }, f.map_parity⟩, fun _ => rfl⟩⟩
  have e := Complex.algHom_ext (f := f.toAlgHom.comp (IsScalarTower.toAlgHom ℝ ℂ A))
    (g := IsScalarTower.toAlgHom ℝ ℂ B) h
  exact AlgHom.congr_fun e z

/-- The complex numbers as a superalgebra of even elements. -/
def complexSuper : SuperCommAlgebra.{0} where
  carrier := ℂ
  parity := AlgEquiv.refl
  parity_parity _ := rfl
  even_comm a b _ := mul_comm a b
  odd_comm a b _ := mul_comm a b

instance : Algebra ℂ complexSuper := Algebra.id ℂ

/-- Complex conjugation is a homomorphism of real superalgebras, but none over `ℂ`. -/
theorem conj_not_complex_hom :
    (∃ f : Hom complexSuper complexSuper, ∀ z : ℂ, f z = starRingEnd ℂ z) ∧
      ¬ ∃ f : Hom complexSuper complexSuper ℂ, ∀ z : ℂ, f z = starRingEnd ℂ z := by
  refine ⟨⟨⟨Complex.conjAe.toAlgHom, fun _ => rfl⟩, fun _ => rfl⟩, fun ⟨f, hf⟩ => ?_⟩
  have h : f Complex.I = Complex.I := f.toAlgHom.commutes Complex.I
  rw [hf, Complex.conj_I] at h
  exact Complex.I_ne_zero (self_eq_neg.1 h.symm)

end SuperCommAlgebra.Sanity

namespace Supermanifold.Sanity

/-- The generator `θ_i` as a constant function. -/
def theta {p q : ℕ} (W : Opens (EuclideanSpace ℝ (Fin p))) (i : Fin q) : domainAlgebra p q W :=
  ⟨fun _ => ExteriorAlgebra.ι ℝ (Pi.single i 1), fun _ => contMDiff_const⟩

/-- The generators are odd. -/
theorem parity_theta {p q : ℕ} (W : Opens (EuclideanSpace ℝ (Fin p))) (i : Fin q) :
    (domainAlgebra p q W).parity (theta W i) = -theta W i :=
  Subtype.ext (funext fun _ => CliffordAlgebra.involute_ι _)

/-- In the superdomain of dimension `p|2` the product of the two generators is not zero, and it
changes sign with the order: the functions do not commute. -/
theorem theta_mul_theta {p : ℕ} (W : Opens (EuclideanSpace ℝ (Fin p))) (x : W) :
    theta W (0 : Fin 2) * theta W 1 = -(theta W 1 * theta W 0) ∧
      (theta W (0 : Fin 2) * theta W 1).1 x ≠ 0 := by
  refine ⟨SuperCommAlgebra.Sanity.odd_mul_odd (parity_theta W 0) (parity_theta W 1), fun h => ?_⟩
  have hc : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
  refine (grassmannBasis 2).ne_zero Finset.univ ?_
  rw [grassmannBasis, ExteriorAlgebra.basis_apply_ofCard _ hc, ExteriorAlgebra.ιMulti_family,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, ExteriorAlgebra.ιMulti_apply]
  have he : ⇑(Finset.univ.orderEmbOfFin hc) = id :=
    (Finset.orderEmbOfFin_unique hc (fun _ => Finset.mem_univ _) strictMono_id).symm
  rw [← h]
  simp [theta, List.ofFn_succ, he]
  rfl

/-- The real valued functions on `ℝ^{1|0}` are the smooth ones. -/
theorem mem_grassmannFunctions_iff : ∀ f : ℝ → ℝ,
    (fun x : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) =>
      algebraMap ℝ (ExteriorAlgebra ℝ (Fin 0 → ℝ)) (f (x.1 0))) ∈ grassmannFunctions 1 0 ⊤ ↔
      ContDiff ℝ ∞ f := by
  intro f
  refine ⟨fun h => ?_, fun h t => ?_⟩
  · have hb : grassmannBasis 0 ∅ = 1 := by
      rw [grassmannBasis, ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty),
        ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_zero_apply]
    have h' := h ∅
    have he : ∀ r : ℝ, (grassmannBasis 0).repr (algebraMap ℝ _ r) ∅ = r := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, ← hb, map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    simp only [he] at h'
    have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 1) => f (v 0) :=
      contDiff_iff_contDiffAt.2 fun v => ((contMDiffAt_subtype_iff
        (U := (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))
        (f := fun v : EuclideanSpace ℝ (Fin 1) => f (v 0)) (x := ⟨v, trivial⟩)).mp
          (h' _)).contDiffAt
    have h1 : f = (fun v : EuclideanSpace ℝ (Fin 1) => f (v 0)) ∘
        fun t : ℝ => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext t; simp
    rw [h1]
    exact h0.comp (contDiff_id.smul contDiff_const)
  · have e : ∀ r : ℝ, (grassmannBasis 0).repr (algebraMap ℝ _ r) t =
        r * (grassmannBasis 0).repr 1 t := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [e]
    exact (h.contMDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp
      contMDiff_subtype_val)).mul contMDiff_const

/-- The coefficients are smooth: the absolute value is not a function on `ℝ^{1|0}`. -/
theorem abs_not_mem :
    (fun x : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) =>
      algebraMap ℝ (ExteriorAlgebra ℝ (Fin 0 → ℝ)) |x.1 0|) ∉ grassmannFunctions 1 0 ⊤ := fun h =>
  not_differentiableAt_abs_zero
    (((mem_grassmannFunctions_iff fun t => |t|).1 h).differentiable (by simp) 0)

/-- There is a supermanifold of odd dimension one with an odd function other than zero. -/
theorem exists_odd_function : ∃ N : Supermanifold.{0}, N.oddDim = 1 ∧
    ∃ a : N.functions ⊤, (N.functions ⊤).parity a = -a ∧ a ≠ 0 := by
  refine ⟨superDomain 0 1 ⊤, rfl, theta _ 0, parity_theta _ 0, fun h => ?_⟩
  have hz := congrFun (congrArg Subtype.val h) ⟨0, ⟨⟨0, trivial⟩, trivial, rfl⟩⟩
  have hb : ExteriorAlgebra.ι ℝ (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) ≠ 0 := by
    rw [ne_eq, ExteriorAlgebra.ι_eq_zero_iff]
    simp
  exact hb hz

variable (M : Supermanifold.{u})

/-- Functions that agree on each member of a cover are equal. -/
theorem ext_of_cover {ι : Type u} (U : ι → Opens M.space) (a b : M.functions (iSup U))
    (h : ∀ i, M.restrict (le_iSup U i) a = M.restrict (le_iSup U i) b) : a = b := by
  obtain ⟨c, -, hc⟩ := M.glue U (fun i => M.restrict (le_iSup U i) a) fun i j => by
    rw [M.restrict_restrict, M.restrict_restrict]
  exact (hc a fun _ => rfl).trans (hc b fun i => (h i).symm).symm

/-- The empty open set has only one function. -/
theorem subsingleton_bot : Subsingleton (M.functions ⊥) := by
  have h : iSup (PEmpty.elim : PEmpty.{u + 1} → Opens M.space) = ⊥ := iSup_of_empty _
  rw [← h]
  exact ⟨fun a b => ext_of_cover M _ a b fun i => i.elim⟩

/-- A supermanifold of dimension `0|q` has a discrete space. -/
theorem discrete_of_evenDim_eq_zero (h : M.evenDim = 0) : DiscreteTopology M.space := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨U, W, e, hx, -⟩ := M.locallyTrivial x
  have : Subsingleton (Fin M.evenDim) := by rw [h]; infer_instance
  have : IsEmpty (Fin M.evenDim) := by rw [h]; infer_instance
  have hs : Subsingleton W :=
    ⟨fun a b => Subtype.ext (WithLp.ofLp_injective 2 (funext isEmptyElim))⟩
  have hU : Subsingleton U := e.toEquiv.subsingleton
  have heq : ({x} : Set M.space) = U :=
    Set.Subset.antisymm (Set.singleton_subset_iff.mpr hx) fun y hy =>
      congrArg Subtype.val (hU.elim ⟨y, hy⟩ ⟨x, hx⟩)
  rw [heq]
  exact U.2

/-- A supermanifold of dimension `0|q` has countably many points. -/
theorem countable_of_evenDim_eq_zero : ∀ M : Supermanifold.{0}, M.evenDim = 0 →
    Countable M.space := fun M h =>
  have := discrete_of_evenDim_eq_zero M h
  countable_of_Lindelof_of_discrete

/-- The reduced space of a supermanifold is metrizable, as every manifold is. -/
theorem metrizableSpace : ∀ M : Supermanifold.{0}, MetrizableSpace M.space := by
  intro M
  have : WeaklyLocallyCompactSpace M.space := ⟨fun x => by
    obtain ⟨U, W, e, hx, -⟩ := M.locallyTrivial x
    have : LocallyCompactSpace W := W.2.locallyCompactSpace
    have : LocallyCompactSpace U := e.isOpenEmbedding.locallyCompactSpace
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : U)
    exact ⟨Subtype.val '' K, hK.image continuous_subtype_val,
      U.2.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hxK⟩⟩
  infer_instance

/-- Near every point of a supermanifold of dimension `p|0` the functions commute. -/
theorem exists_commute_of_oddDim_eq_zero (h : M.oddDim = 0) (x : M.space) :
    ∃ U : Opens M.space, x ∈ U ∧ ∀ a b : M.functions U, a * b = b * a := by
  obtain ⟨U, W, e, hx, φ, -⟩ := M.locallyTrivial x
  refine ⟨chartPreimage e W, ⟨⟨x, hx⟩, (e ⟨x, hx⟩).2, rfl⟩, fun a b => (φ W le_rfl).injective ?_⟩
  rw [map_mul, map_mul]
  have : IsEmpty (Fin M.oddDim) := by rw [h]; infer_instance
  exact Subtype.ext (funext fun w => exterior_even_comm _ _
    (ExteriorAlgebra.induction (C := fun a => CliffordAlgebra.involute a = a)
      (fun r => AlgHom.commutes _ r)
      (fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero])
      (fun _ _ ha hb => by rw [map_mul, ha, hb]) (fun _ _ ha hb => by rw [map_add, ha, hb]) _))

/-- Near every point of a supermanifold of dimension `p|q` with `q > 0` there is an odd function
other than zero. -/
theorem exists_odd_of_oddDim_pos : ∀ M : Supermanifold.{0}, 0 < M.oddDim → ∀ x : M.space,
    ∃ U : Opens M.space, x ∈ U ∧ ∃ a : M.functions U, (M.functions U).parity a = -a ∧ a ≠ 0 := by
  intro M hq x
  obtain ⟨U, W, e, hx, φ, -, hφ, -⟩ := M.locallyTrivial x
  refine ⟨chartPreimage e W, ⟨⟨x, hx⟩, (e ⟨x, hx⟩).2, rfl⟩, (φ W le_rfl).symm (theta W ⟨0, hq⟩),
    (φ W le_rfl).injective (Subtype.ext ?_), fun h => ?_⟩
  · rw [hφ, map_neg]
    have e₁ := (φ W le_rfl).apply_symm_apply (theta W ⟨0, hq⟩)
    refine (congrArg (fun b => grassmannParity b.1) e₁).trans ?_
    refine (congrArg Subtype.val (parity_theta W ⟨0, hq⟩)).trans ?_
    exact congrArg (fun b => (-b).1) e₁.symm
  · have h' := congrArg (φ W le_rfl) h
    rw [map_zero] at h'
    have hz := congrFun (congrArg Subtype.val
      (((φ W le_rfl).apply_symm_apply (theta W ⟨0, hq⟩)).symm.trans h')) (e ⟨x, hx⟩)
    have hb : ExteriorAlgebra.ι ℝ
        (Pi.single (⟨0, hq⟩ : Fin M.oddDim) (1 : ℝ) : Fin M.oddDim → ℝ) ≠ 0 := by
      rw [ne_eq, ExteriorAlgebra.ι_eq_zero_iff]
      simp
    exact hb hz

/-- The superdomain `W^{p|q}` has these dimensions, and its functions on an open set are the
smooth functions with values in `Λ[θ₁, …, θ_q]`. -/
theorem superDomain_spec (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    (superDomain p q W).evenDim = p ∧ (superDomain p q W).oddDim = q ∧
      Nonempty ((superDomain p q W).functions ⊤ ≃ₐ[ℝ]
        grassmannFunctions p q (openImage (⊤ : Opens W))) :=
  ⟨rfl, rfl, ⟨AlgEquiv.refl⟩⟩

/-- The parity of a supermanifold's functions is a morphism to itself. -/
def flip : Hom M M where
  toContinuousMap := ContinuousMap.id M.space
  pullback V := { toAlgHom := (M.functions V).parity.toAlgHom, map_parity := fun _ => rfl }
  pullback_restrict h a := ((M.restrict h).map_parity a).symm

/-- The parity morphism is the identity on even and minus the identity on odd functions. -/
theorem flip_onGlobal (a : M.functions ⊤) :
    (flip M).onGlobal a = (M.functions ⊤).parity a :=
  M.restrict_refl ⊤ _

/-- Morphisms compose, and their pullbacks of global functions compose the other way. -/
theorem comp_onGlobal {L N : Supermanifold.{u}} (g : Hom M N) (f : Hom L M) (a : N.functions ⊤) :
    (g.comp f).onGlobal a = f.onGlobal (g.onGlobal a) := by
  change L.restrict _ (f.pullback _ (g.pullback ⊤ a)) =
    L.restrict _ (f.pullback ⊤ (M.restrict _ (g.pullback ⊤ a)))
  rw [f.pullback_restrict, L.restrict_restrict]

/-- The identity morphism fixes every global function. -/
theorem id_onGlobal (a : M.functions ⊤) : (Hom.id M).onGlobal a = a :=
  M.restrict_refl ⊤ a

/-- A morphism is local: the pullback of a global function restricted to an open set is the
pullback of its restriction. -/
theorem onGlobal_restrict : ∀ {M N : Supermanifold.{0}} (f : Hom M N) (V : Opens N.space)
    (a : N.functions ⊤), M.restrict le_top (f.onGlobal a) = f.pullback V (N.restrict le_top a) :=
  fun {M _} f V a => by
    change M.restrict _ (M.restrict _ (f.pullback ⊤ a)) = _
    rw [M.restrict_restrict, f.pullback_restrict]

/-- A function has exactly one real value at each point: the number from which it differs by a unit
on no neighbourhood. -/
theorem existsUnique_value : ∀ (M : Supermanifold.{0}) (x : M.space) (a : M.functions ⊤),
    ∃! r : ℝ, ∀ U : Opens M.space, x ∈ U →
      ¬IsUnit (M.restrict (le_top : U ≤ ⊤) (a - algebraMap ℝ _ r)) := by
  intro M x a
  refine ⟨M.evalAt (U := ⊤) ⟨x, trivial⟩ a, fun U hx hu => evalAt_ne_zero hu ⟨x, hx⟩ ?_,
    fun r hr => ?_⟩
  · rw [evalAt_restrict, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  · by_contra h
    obtain ⟨U, hU, hx, hu⟩ := exists_isUnit_restrict (V := ⊤) (a - algebraMap ℝ _ r)
      ⟨x, trivial⟩ (by
        rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply]
        exact sub_ne_zero.2 (Ne.symm h))
    exact hr U hx hu

/-- No morphism from `ℝ^{0|2}` to `ℝ^{0|1}` pulls `θ` back to `θ₀ θ₁`: pullbacks keep the
parity. -/
theorem onGlobal_ne_theta_mul_theta : ∀ f : Hom (superDomain 0 2 ⊤) (superDomain 0 1 ⊤),
    f.onGlobal (theta _ 0) ≠ theta _ 0 * theta _ 1 := by
  intro f h
  have ho := SuperCommAlgebra.Sanity.hom_odd f.onGlobal
    (show ((superDomain 0 1 ⊤).functions ⊤).parity (theta _ 0) = -theta _ 0 from parity_theta _ 0)
  rw [h] at ho
  have hx : (0 : EuclideanSpace ℝ (Fin 0)) ∈ openImage (⊤ : Opens (⊤ : Opens _)) :=
    ⟨⟨0, trivial⟩, trivial, rfl⟩
  refine (theta_mul_theta (openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))))
    ⟨0, hx⟩).2 ?_
  change (domainAlgebra 0 2 _).parity (theta _ 0 * theta _ 1) = -(theta _ 0 * theta _ 1) at ho
  rw [map_mul, parity_theta, parity_theta, neg_mul_neg] at ho
  have h2 := congrArg (fun a => (2⁻¹ : ℝ) • a) (eq_neg_iff_add_eq_zero.1 ho)
  simp only [← two_smul ℝ, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_smul,
    smul_zero] at h2
  exact congrFun (congrArg Subtype.val h2) _

/-- The map of `ℝ^1` that adds `c`. -/
def shift (c : EuclideanSpace ℝ (Fin 1)) :
    C((⊤ : Opens (EuclideanSpace ℝ (Fin 1))), (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) :=
  ⟨fun x => ⟨x.1 + c, trivial⟩, (continuous_subtype_val.add continuous_const).subtype_mk _⟩

theorem add_mem_openImage {c : EuclideanSpace ℝ (Fin 1)}
    {V : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))}
    (y : openImage (Opens.comap (shift c) V)) : y.1 + c ∈ openImage V := by
  obtain ⟨w, hw, hwy⟩ := y.2
  exact ⟨_, hw, congrArg (· + c) hwy⟩

/-- The translation of `ℝ^{1|q}` by `c`: it moves the even coordinate and fixes the odd ones. -/
def translation (q : ℕ) (c : EuclideanSpace ℝ (Fin 1)) :
    Hom (superDomain 1 q ⊤) (superDomain 1 q ⊤) where
  toContinuousMap := shift c
  pullback V :=
    { toAlgHom :=
        { toFun := fun f => ⟨fun y => f.1 ⟨y.1 + c, add_mem_openImage y⟩, fun t => (f.2 t).comp
            ((ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_subtype_val.add contMDiff_const))⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      map_parity := fun _ => rfl }
  pullback_restrict _ _ := rfl

/-- For every number some morphism of `ℝ^{1|1}` adds it to the even coordinate. -/
theorem exists_hom_translation (c : EuclideanSpace ℝ (Fin 1)) :
    ∃ f : Hom (superDomain 1 1 ⊤) (superDomain 1 1 ⊤),
      ∀ x : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))), (f.toContinuousMap x).1 = x.1 + c :=
  ⟨translation 1 c, fun _ => rfl⟩

/-- The translations compose by adding, the zero one being the identity, and commute with the
parity: they are the points of the super translation group of `ℝ^{1|1}` over a point. -/
theorem translation_group (c d : EuclideanSpace ℝ (Fin 1))
    (a : (superDomain 1 1 ⊤).functions ⊤) :
    ((translation 1 c).comp (translation 1 d)).onGlobal a = (translation 1 (d + c)).onGlobal a ∧
      (translation 1 0).onGlobal a = a ∧
      ((translation 1 c).comp (flip _)).onGlobal a =
        ((flip _).comp (translation 1 c)).onGlobal a := by
  refine ⟨Subtype.ext (funext fun y => ?_), Subtype.ext (funext fun y => ?_),
    Subtype.ext (funext fun y => rfl)⟩
  · exact congrArg a.1 (Subtype.ext (add_assoc y.1 d c))
  · exact congrArg a.1 (Subtype.ext (add_zero y.1))

/-- The even coordinate of `ℝ^{1|0}`. -/
def coordinate :
    domainAlgebra 1 0 (openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))) :=
  ⟨fun x => algebraMap ℝ _ (x.1 0), fun t => by
    have h : ∀ r : ℝ, (grassmannBasis 0).repr (algebraMap ℝ _ r) t =
        r * (grassmannBasis 0).repr 1 t := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [h]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp
      contMDiff_subtype_val).mul contMDiff_const⟩

/-- The absolute value underlies no morphism of `ℝ^{1|0}`, though it is continuous: the pullback
of the coordinate would be the absolute value, which is no function there. -/
theorem toContinuousMap_ne_abs : ∀ f : Hom (superDomain 1 0 ⊤) (superDomain 1 0 ⊤),
    ¬ ∀ x : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))), (f.toContinuousMap x).1 0 = |x.1 0| := by
  intro f hf
  have hmem : ∀ v : EuclideanSpace ℝ (Fin 1),
      v ∈ openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) :=
    fun v => ⟨⟨v, trivial⟩, trivial, rfl⟩
  have key : ∀ x : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))),
      (f.onGlobal coordinate).1 ⟨x.1, hmem _⟩ = algebraMap ℝ _ |x.1 0| := by
    intro x
    obtain ⟨r, hr⟩ : ∃ r, (f.onGlobal coordinate).1 ⟨x.1, hmem _⟩ = algebraMap ℝ _ r := by
      induction ((f.onGlobal coordinate).1 ⟨x.1, hmem _⟩) using ExteriorAlgebra.induction with
      | algebraMap r => exact ⟨r, rfl⟩
      | ι v => exact ⟨0, by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
      | mul a b ha hb =>
        obtain ⟨r, rfl⟩ := ha; obtain ⟨t, rfl⟩ := hb; exact ⟨r * t, (map_mul _ _ _).symm⟩
      | add a b ha hb =>
        obtain ⟨r, rfl⟩ := ha; obtain ⟨t, rfl⟩ := hb; exact ⟨r + t, (map_add _ _ _).symm⟩
    suffices r = |x.1 0| by rw [hr, this]
    by_contra hne
    let V : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) :=
      ⟨{y | y.1 0 ≠ r}, isOpen_ne_fun (by fun_prop) continuous_const⟩
    let a : (superDomain 1 0 ⊤).functions ⊤ :=
      coordinate - algebraMap ℝ (domainAlgebra 1 0 _) r
    have hu : IsUnit ((superDomain 1 0 ⊤).restrict (le_top : V ≤ ⊤) a) := by
      have hval : ∀ y : openImage V, y.1 0 - r ≠ 0 := fun y => by
        obtain ⟨w, hw, hwy⟩ := y.2
        rw [← hwy]
        exact sub_ne_zero.2 hw
      change IsUnit (M := domainAlgebra 1 0 (openImage V)) _
      refine isUnit_iff_exists.2 ⟨(⟨fun y => algebraMap ℝ _ (y.1 0 - r)⁻¹, fun t => ?_⟩ :
        domainAlgebra 1 0 (openImage V)), Subtype.ext (funext fun y => ?_),
        Subtype.ext (funext fun y => ?_)⟩
      · have h : ∀ s : ℝ, (grassmannBasis 0).repr (algebraMap ℝ _ s) t =
            s * (grassmannBasis 0).repr 1 t := fun s => by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
        simp only [h]
        exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp
          contMDiff_subtype_val).sub contMDiff_const).inv₀ hval).mul contMDiff_const
      · show (algebraMap ℝ (ExteriorAlgebra ℝ (Fin 0 → ℝ)) (y.1 0) - algebraMap ℝ _ r) *
          algebraMap ℝ _ (y.1 0 - r)⁻¹ = 1
        rw [← map_sub, ← map_mul, mul_inv_cancel₀ (hval y), map_one]
      · show algebraMap ℝ (ExteriorAlgebra ℝ (Fin 0 → ℝ)) (y.1 0 - r)⁻¹ *
          (algebraMap ℝ (ExteriorAlgebra ℝ (Fin 0 → ℝ)) (y.1 0) - algebraMap ℝ _ r) = 1
        rw [← map_sub, ← map_mul, inv_mul_cancel₀ (hval y), map_one]
    have hx : x ∈ Opens.comap f.toContinuousMap V := fun h => hne ((hf x).symm.trans h).symm
    have h1 : IsUnit ((superDomain 1 0 ⊤).restrict
        (le_top : Opens.comap f.toContinuousMap V ≤ ⊤) (f.onGlobal a)) :=
      (congrArg IsUnit (onGlobal_restrict f V a)).mpr (hu.map (f.pullback V).toAlgHom)
    have h2 := IsUnit.map ((Pi.evalAlgHom ℝ _ (⟨x.1, x, hx, rfl⟩ :
      openImage (Opens.comap f.toContinuousMap V))).comp (grassmannFunctions 1 0 _).val) h1
    change IsUnit ((f.onGlobal a).1 ⟨x.1, hmem _⟩) at h2
    have h3 : f.onGlobal a = (show domainAlgebra 1 0 _ from f.onGlobal coordinate) -
        algebraMap ℝ (domainAlgebra 1 0 _) r :=
      (map_sub f.onGlobal.toAlgHom coordinate (algebraMap ℝ (domainAlgebra 1 0 _) r)).trans
        (congrArg _ (f.onGlobal.toAlgHom.commutes r))
    rw [h3] at h2
    change IsUnit ((f.onGlobal coordinate).1 ⟨x.1, hmem _⟩ - algebraMap ℝ _ r) at h2
    rw [hr, sub_self] at h2
    exact not_isUnit_zero h2
  apply abs_not_mem
  intro t
  have h := ((f.onGlobal coordinate).2 t).comp (contMDiff_inclusion
    (U := (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) (fun v _ => hmem v))
  convert h using 1
  funext x
  exact congrArg (fun a => (grassmannBasis 0).repr a t) (key x).symm

/-- Morphisms are not maps of the reduced spaces: two morphisms from the superpoint to a
supermanifold of dimension `1|1` have the same reduced map, and one pulls an odd function back
to `θ`, the other to zero. -/
theorem exists_homs_same_reduced_map : ∃ (N : Supermanifold.{0}) (f g : Hom oddPoint N)
    (a : N.functions ⊤), N.evenDim = 1 ∧ N.oddDim = 1 ∧
      f.toContinuousMap = g.toContinuousMap ∧
      (N.functions ⊤).parity a = -a ∧ f.onGlobal a = oddCoord ⊤ ∧ g.onGlobal a = 0 := by
  let U := OddTangent.universalOddPath 𝓘(ℝ) ℝ
  let x : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ := ⟨fun t : ℝ => t, contMDiff_id⟩
  refine ⟨U.base, OddTangent.classifyMap (OddPath.tangent 0),
    OddTangent.classifyMap (OddPath.const 𝓘(ℝ) oddPoint (0 : ℝ)), (U.eval.onGlobal x).coeff,
    Module.finrank_self ℝ, Module.finrank_self ℝ, rfl,
    (OddPathSanity.onGlobal_parity U.eval x).2, ?_, ?_⟩
  · refine (OddPathSanity.onGlobal_comp U.eval _ x).2.symm.trans ?_
    rw [show U.eval.comp (OddTangent.classifyMap (OddPath.tangent 0)) = OddPath.tangent 0 from
      OddTangent.eval_comp_classifyMap _]
    exact (OddPathSanity.onGlobal_tangent_id 0).2
  · refine (OddPathSanity.onGlobal_comp U.eval _ x).2.symm.trans ?_
    rw [show U.eval.comp (OddTangent.classifyMap (OddPath.const 𝓘(ℝ) oddPoint (0 : ℝ))) =
      OddPath.const 𝓘(ℝ) oddPoint (0 : ℝ) from OddTangent.eval_comp_classifyMap _,
      OddPathSanity.onGlobal_const]
    rfl

end Supermanifold.Sanity

namespace Supermanifold.Sanity

/-- The constants of a supermanifold are even. -/
theorem parity_constants : ∀ (M : Supermanifold.{0} ℂ) (c : ℂ),
    (M.functions ⊤).parity (M.constants c) = M.constants c :=
  Published5.ComplexSupermanifold.parity_constants

/-- Morphisms of complex supermanifolds keep the complex constants. -/
theorem onGlobal_constants : ∀ {M N : Supermanifold.{0} ℂ} (f : Hom M N) (c : ℂ),
    f.onGlobal (N.constants c) = M.constants c := by
  intro M N f c
  change M.restrict _ (f.pullback ⊤ (N.constants c)) = _
  rw [f.pullback_constants, M.restrict_restrict, M.restrict_refl]

/-- On a supermanifold of dimension `0|0` each function is constant near each point. -/
theorem exists_forall_constant (N : Supermanifold.{0} ℂ) (hp : N.evenDim = 0) (hq : N.oddDim = 0)
    (y : N.space) : ∃ U : Opens N.space, y ∈ U ∧ (∀ z ∈ U, z = y) ∧
      ∀ b : N.functions U, ∃ c, b = N.restrict le_top (N.constants c) := by
  obtain ⟨U, W, e, hy, φ, hφ, -⟩ := N.locallyTrivial y
  have : IsEmpty (Fin N.evenDim) := by rw [hp]; infer_instance
  have : IsEmpty (Fin N.oddDim) := by rw [hq]; infer_instance
  have hs : ∀ a b : W, a = b := fun a b =>
    Subtype.ext (WithLp.ofLp_injective 2 (funext isEmptyElim))
  refine ⟨chartPreimage e W, ⟨⟨y, hy⟩, (e ⟨y, hy⟩).2, rfl⟩, ?_, fun b => ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact congrArg Subtype.val (e.injective (hs (e z) (e ⟨y, hy⟩)))
  · have hc : ∀ a : ExteriorAlgebra ℂ (Fin N.oddDim → ℂ), ∃ c, a = algebraMap ℂ _ c := fun a => by
      induction a using ExteriorAlgebra.induction with
      | algebraMap r => exact ⟨r, rfl⟩
      | ι v => exact ⟨0, by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
      | mul a b ha hb =>
        obtain ⟨r, rfl⟩ := ha; obtain ⟨t, rfl⟩ := hb; exact ⟨r * t, (map_mul _ _ _).symm⟩
      | add a b ha hb =>
        obtain ⟨r, rfl⟩ := ha; obtain ⟨t, rfl⟩ := hb; exact ⟨r + t, (map_add _ _ _).symm⟩
    obtain ⟨c, hc⟩ := hc ((φ W le_rfl b).1 (e ⟨y, hy⟩))
    refine ⟨c, (φ W le_rfl).injective
      ((Subtype.ext (funext fun w => ?_)).trans (hφ W le_rfl c).symm)⟩
    rw [hs w (e ⟨y, hy⟩)]
    exact hc

/-- A morphism to a supermanifold of dimension `0|0` is determined by its map of points. -/
theorem hom_eq_of_dim_zero : ∀ {M N : Supermanifold.{0} ℂ} (f g : Hom M N), N.evenDim = 0 →
    N.oddDim = 0 → f.toContinuousMap = g.toContinuousMap → f = g := by
  rintro M N ⟨c, P, hP, kP⟩ ⟨_, Q, hQ, kQ⟩ hp hq rfl
  choose U hyU hU hc using exists_forall_constant N hp hq
  have hV : ∀ (V : Opens N.space) (y : V), U y ≤ V := fun V y z hz => hU _ z hz ▸ y.2
  obtain rfl : P = Q := funext fun V => SuperCommAlgebra.Hom.ext (funext fun a => by
    have hi : (⨆ y : V, Opens.comap c (U y)) = Opens.comap c V :=
      le_antisymm (iSup_le fun y => OrderHomClass.mono (Opens.comap c) (hV V y)) fun x hx =>
        Opens.mem_iSup.2 ⟨⟨c x, hx⟩, hyU _⟩
    have key : ∀ y : V, M.restrict (OrderHomClass.mono (Opens.comap c) (hV V y)) (P V a) =
        M.restrict (OrderHomClass.mono (Opens.comap c) (hV V y)) (Q V a) := fun y => by
      obtain ⟨k, hk⟩ := hc y (N.restrict (hV V y) a)
      refine (hP (hV V y) a).symm.trans (Eq.trans ?_ (hQ (hV V y) a))
      rw [hk]
      exact (hP le_top _).trans ((congrArg _ ((kP k).trans (kQ k).symm)).trans (hQ le_top _).symm)
    obtain ⟨r, -, hr⟩ := M.glue (fun y : V => Opens.comap c (U y))
      (fun y => M.restrict (OrderHomClass.mono (Opens.comap c) (hV V y)) (P V a)) fun i j => by
        rw [M.restrict_restrict, M.restrict_restrict]
    have e := (hr (M.restrict hi.le (P V a)) fun y => M.restrict_restrict _ _ _).trans
      (hr (M.restrict hi.le (Q V a)) fun y =>
        (M.restrict_restrict _ _ _).trans (key y).symm).symm
    have e' := congrArg (M.restrict hi.ge) e
    rw [M.restrict_restrict, M.restrict_restrict, M.restrict_refl, M.restrict_refl] at e'
    exact e')
  rfl

/-- Functions on complex supermanifolds are complex superalgebras, and they are pulled back by
homomorphisms over `ℂ`. -/
theorem exists_complex_pullback : ∀ {M N : Supermanifold.{0} ℂ} (f : Hom M N),
    ∃ (_ : Algebra ℂ (M.functions ⊤)) (_ : Algebra ℂ (N.functions ⊤)),
      (∀ z, algebraMap ℂ (M.functions ⊤) z = M.constants z) ∧
      (∀ z, algebraMap ℂ (N.functions ⊤) z = N.constants z) ∧
      ∃ g : SuperCommAlgebra.Hom (N.functions ⊤) (M.functions ⊤) ℂ, ∀ a, g a = f.onGlobal a := by
  intro M N f
  let algebra (L : Supermanifold.{0} ℂ) : Algebra ℂ (L.functions ⊤) :=
    L.constants.toRingHom.toAlgebra' fun z a =>
      (L.functions ⊤).even_comm _ a (parity_constants L z)
  let _ := algebra M
  let _ := algebra N
  exact ⟨_, _, fun _ => rfl, fun _ => rfl, ⟨⟨
    { toFun := f.onGlobal
      map_one' := map_one f.onGlobal.toAlgHom
      map_mul' := map_mul f.onGlobal.toAlgHom
      map_zero' := map_zero f.onGlobal.toAlgHom
      map_add' := map_add f.onGlobal.toAlgHom
      commutes' := onGlobal_constants f }, f.onGlobal.map_parity⟩, fun _ => rfl⟩⟩

/-- The body and the coefficient of `θ` of an element of `Λ[θ]`, as dual numbers. -/
def dualPart : ExteriorAlgebra ℝ (Fin 1 → ℝ) →ₐ[ℝ] TrivSqZeroExt ℝ ℝ :=
  ExteriorAlgebra.lift ℝ ⟨(TrivSqZeroExt.inrHom ℝ ℝ).comp (LinearMap.proj 0),
    fun _ => TrivSqZeroExt.inr_mul_inr ℝ _ _⟩

theorem dualPart_ι (v : Fin 1 → ℝ) :
    dualPart (ExteriorAlgebra.ι ℝ v) = TrivSqZeroExt.inr (v 0) :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

theorem dualPart_involute (a : ExteriorAlgebra ℝ (Fin 1 → ℝ)) :
    (dualPart (CliffordAlgebra.involute a)).fst = (dualPart a).fst ∧
      (dualPart (CliffordAlgebra.involute a)).snd = -(dualPart a).snd := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact ⟨rfl, neg_zero.symm⟩
  | ι v =>
    rw [show CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ v) = -ExteriorAlgebra.ι ℝ v from
      CliffordAlgebra.involute_ι v, map_neg, dualPart_ι]
    exact ⟨neg_zero, rfl⟩
  | mul a b ha hb =>
    simp only [map_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha.1, ha.2, hb.1, hb.2]
    refine ⟨trivial, ?_⟩
    simp
    ring
  | add a b ha hb =>
    simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, ha.1, ha.2, hb.1, hb.2]
    exact ⟨trivial, (neg_add _ _).symm⟩

/-- The two generators of `Λ[θ₀, θ₁]`. -/
def gen (i : Fin 2) : ExteriorAlgebra ℝ (Fin 2 → ℝ) := ExteriorAlgebra.ι ℝ (Pi.single i 1)

/-- The value of the supertranslation product on a function with body `a`, derivative of the body
`d` and coefficient `b` of the odd coordinate. -/
def productValue (a d b : ℝ) : ExteriorAlgebra ℝ (Fin 2 → ℝ) :=
  algebraMap ℝ _ a + d • (gen 0 * gen 1) + b • (gen 0 + gen 1)

theorem productValue_mul (a d b a' d' b' : ℝ) :
    productValue a d b * productValue a' d' b' =
      productValue (a * a') (a * d' + a' * d) (a * b' + a' * b) := by
  have h0 : gen 0 * gen 0 = 0 := ExteriorAlgebra.ι_sq_zero _
  have h1 : gen 1 * gen 1 = 0 := ExteriorAlgebra.ι_sq_zero _
  have hs : gen 1 * gen 0 = -(gen 0 * gen 1) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have hu : (gen 0 + gen 1) * (gen 0 + gen 1) = 0 := by
    rw [add_mul, mul_add, mul_add, h0, h1, hs]; abel
  have hw : gen 0 * gen 1 * (gen 0 * gen 1) = 0 := by
    rw [mul_assoc, ← mul_assoc (gen 1), hs, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, h0,
      zero_mul, zero_mul, neg_zero]
  have hwu : gen 0 * gen 1 * (gen 0 + gen 1) = 0 := by
    rw [mul_add, mul_assoc, mul_assoc, h1, hs, mul_neg, ← mul_assoc, h0, zero_mul, mul_zero,
      neg_zero, add_zero]
  have huw : (gen 0 + gen 1) * (gen 0 * gen 1) = 0 := by
    rw [add_mul, ← mul_assoc, ← mul_assoc, h0, hs, zero_mul, neg_mul, mul_assoc, h1, mul_zero,
      neg_zero, add_zero]
  simp only [productValue, Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_smul_comm,
    one_mul, mul_one]
  simp only [← mul_add, ← add_mul, hw, hwu, huw, hu, smul_zero, add_zero]
  module

theorem productValue_involute (a d b : ℝ) :
    CliffordAlgebra.involute (productValue a d b) = productValue a d (-b) := by
  have hg : ∀ i, CliffordAlgebra.involute (gen i) = -gen i :=
    fun i => CliffordAlgebra.involute_ι _
  simp only [productValue, map_add, map_smul, map_mul, AlgHom.commutes, hg, neg_mul_neg]
  module

variable {V : Opens (superDomain 1 1 ⊤).space}

open Classical in
/-- The body of a function on an open set of `ℝ^{1|1}` along the axis, zero outside the set. -/
def axisBody (f : (superDomain 1 1 ⊤).functions V) (t : ℝ) : ℝ :=
  if h : EuclideanSpace.single (0 : Fin 1) t ∈ openImage V then (dualPart (f.1 ⟨_, h⟩)).fst else 0

open Classical in
/-- The coefficient of `θ` of a function at the origin, zero outside the set. -/
def originCoeff (f : (superDomain 1 1 ⊤).functions V) : ℝ :=
  if h : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V then (dualPart (f.1 ⟨_, h⟩)).snd else 0

theorem differentiableAt_axisBody (f : (superDomain 1 1 ⊤).functions V)
    (h : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V) :
    DifferentiableAt ℝ (axisBody f) 0 := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y => by
    classical
    exact if hy : y ∈ openImage V then (dualPart (f.1 ⟨y, hy⟩)).fst else 0
  have hF : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ) ∞
      fun y : openImage V => F y.1 := by
    have e : (fun y : openImage V => F y.1) = fun y => ∑ s,
        (grassmannBasis 1).repr (f.1 y) s * (dualPart (grassmannBasis 1 s)).fst :=
      funext fun y => by
      simp only [F, dif_pos y.2]
      conv_lhs => rw [← (grassmannBasis 1).sum_repr (f.1 y)]
      simp only [map_sum, map_smul, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_smul, smul_eq_mul]
    rw [e]
    exact contMDiff_finsetSum fun s _ => (f.2 s).mul contMDiff_const
  have hd : DifferentiableAt ℝ F (EuclideanSpace.single (0 : Fin 1) 0) :=
    ((contMDiffAt_subtype_iff (f := F) (x := ⟨_, h⟩)).mp (hF _)).contDiffAt.differentiableAt
      (by simp)
  have he : axisBody f = F ∘ fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t := rfl
  rw [he]
  refine DifferentiableAt.comp (0 : ℝ) hd ?_
  have : (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) =
      fun t => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext fun t => by
    ext i; simp [Fin.fin_one_eq_zero i]
  rw [this]
  exact differentiableAt_id.smul_const _

/-- The origin of `ℝ^{1|1}`. -/
def origin : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) :=
  ⟨EuclideanSpace.single (0 : Fin 1) 0, trivial⟩

theorem origin_mem_iff :
    EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V ↔ origin ∈ V :=
  ⟨fun ⟨w, hw, e⟩ => (show w = origin from Subtype.ext e) ▸ hw, fun h => ⟨origin, h, rfl⟩⟩

theorem axisBody_eventually (g : (superDomain 1 1 ⊤).functions V)
    (h : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V) :
    ∀ᶠ t in nhds (0 : ℝ), ∃ ht : EuclideanSpace.single (0 : Fin 1) t ∈ openImage V,
      axisBody g t = (dualPart (g.1 ⟨_, ht⟩)).fst := by
  have hc : Continuous fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t := by
    have : (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) =
        fun t => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext fun t => by
      ext i; simp [Fin.fin_one_eq_zero i]
    rw [this]
    exact continuous_id.smul continuous_const
  filter_upwards [((openImage V).2.preimage hc).mem_nhds h] with t ht
  exact ⟨ht, dif_pos ht⟩

/-- The pullback of a function along the supertranslation product. -/
def productPullback (f : (superDomain 1 1 ⊤).functions V) : ExteriorAlgebra ℝ (Fin 2 → ℝ) :=
  productValue (axisBody f 0) (deriv (axisBody f) 0) (originCoeff f)

theorem productPullback_algebraMap (r : ℝ)
    (h : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V) :
    productPullback (algebraMap ℝ ((superDomain 1 1 ⊤).functions V) r) = algebraMap ℝ _ r := by
  have he : axisBody (algebraMap ℝ ((superDomain 1 1 ⊤).functions V) r) =ᶠ[nhds 0] fun _ => r :=
    (axisBody_eventually _ h).mono fun t ⟨ht, e⟩ => e.trans (by
      show (dualPart (algebraMap ℝ _ r)).fst = r
      rw [AlgHom.commutes]; rfl)
  have hb : originCoeff (algebraMap ℝ ((superDomain 1 1 ⊤).functions V) r) = 0 := by
    rw [originCoeff, dif_pos h]
    show (dualPart (algebraMap ℝ _ r)).snd = 0
    rw [AlgHom.commutes]; rfl
  rw [productPullback, he.deriv_eq, he.eq_of_nhds, hb, deriv_const, productValue, zero_smul,
    zero_smul, add_zero, add_zero]

theorem productPullback_add (f g : (superDomain 1 1 ⊤).functions V)
    (h : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V) :
    productPullback (f + g) = productPullback f + productPullback g := by
  have he : axisBody (f + g) =ᶠ[nhds 0] axisBody f + axisBody g := by
    filter_upwards [axisBody_eventually (f + g) h] with t ⟨ht, e⟩
    rw [e, Pi.add_apply, axisBody, axisBody, dif_pos ht, dif_pos ht]
    show (dualPart (f.1 _ + g.1 _)).fst = _
    rw [map_add, TrivSqZeroExt.fst_add]
  have hb : originCoeff (f + g) = originCoeff f + originCoeff g := by
    simp only [originCoeff, dif_pos h]
    show (dualPart (f.1 _ + g.1 _)).snd = _
    rw [map_add, TrivSqZeroExt.snd_add]
  rw [productPullback, he.deriv_eq, he.eq_of_nhds, hb, deriv_add (differentiableAt_axisBody f h)
    (differentiableAt_axisBody g h)]
  simp only [productPullback, productValue, Pi.add_apply, map_add, add_smul]
  abel

theorem productPullback_mul (f g : (superDomain 1 1 ⊤).functions V)
    (h : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V) :
    productPullback (f * g) = productPullback f * productPullback g := by
  have he : axisBody (f * g) =ᶠ[nhds 0] axisBody f * axisBody g := by
    filter_upwards [axisBody_eventually (f * g) h] with t ⟨ht, e⟩
    rw [e, Pi.mul_apply, axisBody, axisBody, dif_pos ht, dif_pos ht]
    show (dualPart (f.1 _ * g.1 _)).fst = _
    rw [map_mul, TrivSqZeroExt.fst_mul]
  have hb : originCoeff (f * g) =
      axisBody f 0 * originCoeff g + axisBody g 0 * originCoeff f := by
    simp only [originCoeff, axisBody, dif_pos h]
    show (dualPart (f.1 _ * g.1 _)).snd = _
    rw [map_mul, TrivSqZeroExt.snd_mul]
    simp [mul_comm]
  rw [productPullback, he.deriv_eq, he.eq_of_nhds, hb, deriv_mul (differentiableAt_axisBody f h)
    (differentiableAt_axisBody g h), productPullback, productPullback, productValue_mul,
    Pi.mul_apply]
  congr 1
  ring

theorem productPullback_parity (f : (superDomain 1 1 ⊤).functions V) :
    productPullback (((superDomain 1 1 ⊤).functions V).parity f) =
      CliffordAlgebra.involute (productPullback f) := by
  have ha : axisBody (((superDomain 1 1 ⊤).functions V).parity f) = axisBody f := funext fun t => by
    simp only [axisBody]
    split
    · exact (dualPart_involute _).1
    · rfl
  have hb : originCoeff (((superDomain 1 1 ⊤).functions V).parity f) = -originCoeff f := by
    simp only [originCoeff]
    split
    · exact (dualPart_involute _).2
    · exact neg_zero.symm
  rw [productPullback, ha, hb, productPullback, productValue_involute]

theorem comap_origin_eq_bot (h : ¬EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V) :
    Opens.comap (ContinuousMap.const (superDomain 0 2 ⊤).space origin) V = ⊥ :=
  eq_bot_iff.mpr fun _ hs => (h (origin_mem_iff.mpr hs)).elim

/-- The product `(0, θ₀) · (0, θ₁) = (θ₀θ₁, θ₀ + θ₁)` of two odd supertranslations of
`ℝ^{1|1}`, as a morphism from `ℝ^{0|2}`. -/
def oddProduct : Hom (superDomain 0 2 ⊤) (superDomain 1 1 ⊤) where
  toContinuousMap := ContinuousMap.const _ origin
  pullback V :=
    { toAlgHom :=
        { toFun := fun f => ⟨fun _ => productPullback f, fun _ => contMDiff_of_discreteTopology⟩
          map_one' := by
            by_cases h : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V
            · refine Subtype.ext (funext fun _ => ?_)
              rw [← map_one (algebraMap ℝ ((superDomain 1 1 ⊤).functions V))]
              exact (productPullback_algebraMap 1 h).trans (map_one _)
            · exact eq_of_eq_bot _ (comap_origin_eq_bot h) _ _
          map_mul' := fun f g => by
            by_cases h : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V
            · exact Subtype.ext (funext fun _ => productPullback_mul f g h)
            · exact eq_of_eq_bot _ (comap_origin_eq_bot h) _ _
          map_zero' := by
            by_cases h : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V
            · refine Subtype.ext (funext fun _ => ?_)
              rw [← map_zero (algebraMap ℝ ((superDomain 1 1 ⊤).functions V))]
              exact (productPullback_algebraMap 0 h).trans (map_zero _)
            · exact eq_of_eq_bot _ (comap_origin_eq_bot h) _ _
          map_add' := fun f g => by
            by_cases h : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V
            · exact Subtype.ext (funext fun _ => productPullback_add f g h)
            · exact eq_of_eq_bot _ (comap_origin_eq_bot h) _ _
          commutes' := fun r => by
            by_cases h : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V
            · exact Subtype.ext (funext fun _ => productPullback_algebraMap r h)
            · exact eq_of_eq_bot _ (comap_origin_eq_bot h) _ _ }
      map_parity := fun f => Subtype.ext (funext fun _ => productPullback_parity f) }
  pullback_restrict {V V'} h f := by
    by_cases h0 : EuclideanSpace.single (0 : Fin 1) 0 ∈ openImage V
    · refine Subtype.ext (funext fun _ => ?_)
      show productPullback ((superDomain 1 1 ⊤).restrict h f) = productPullback f
      have he : axisBody ((superDomain 1 1 ⊤).restrict h f) =ᶠ[nhds 0] axisBody f := by
        filter_upwards [axisBody_eventually ((superDomain 1 1 ⊤).restrict h f) h0] with t ⟨ht, e⟩
        rw [e, axisBody, dif_pos (openImage_mono h ht)]
        rfl
      have hb : originCoeff ((superDomain 1 1 ⊤).restrict h f) = originCoeff f := by
        rw [originCoeff, originCoeff, dif_pos h0, dif_pos (openImage_mono h h0)]
        rfl
      rw [productPullback, he.deriv_eq, he.eq_of_nhds, hb]
      rfl
    · exact eq_of_eq_bot _ (comap_origin_eq_bot h0) _ _

/-- The even coordinate of `ℝ^{1|1}`. -/
def timeCoord : domainAlgebra 1 1 (openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))) :=
  ⟨fun x => algebraMap ℝ _ (x.1 0), fun t => by
    have h : ∀ r : ℝ, (grassmannBasis 1).repr (algebraMap ℝ _ r) t =
        r * (grassmannBasis 1).repr 1 t := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [h]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp
      contMDiff_subtype_val).mul contMDiff_const⟩

/-- Morphisms need not keep the degree in the odd generators: one pulls the even coordinate of
`ℝ^{1|1}` back to `θ₀θ₁`, which is not zero, and the odd one back to `θ₀ + θ₁`, as the law of
supertranslations says. -/
theorem exists_hom_supertranslation : ∃ f : Hom (superDomain 0 2 ⊤) (superDomain 1 1 ⊤),
    f.onGlobal timeCoord = theta _ 0 * theta _ 1 ∧
      f.onGlobal (theta _ 0) = theta _ 0 + theta _ 1 ∧
      f.onGlobal timeCoord ≠ 0 := by
  have h : EuclideanSpace.single (0 : Fin 1) 0 ∈
      openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) := ⟨origin, trivial, rfl⟩
  have ha : axisBody (V := ⊤) timeCoord = fun t => t := funext fun t => by
    unfold axisBody
    rw [dif_pos ⟨⟨_, trivial⟩, trivial, rfl⟩]
    show (dualPart (algebraMap ℝ _ (EuclideanSpace.single (0 : Fin 1) t 0))).fst = t
    rw [AlgHom.commutes]
    simp [TrivSqZeroExt.algebraMap_eq_inl]
  have hb : originCoeff (V := ⊤) timeCoord = 0 := by
    unfold originCoeff
    refine (dif_pos h).trans ?_
    show (dualPart (algebraMap ℝ _ _)).snd = 0
    rw [AlgHom.commutes]; rfl
  have e1 : oddProduct.onGlobal timeCoord = theta _ 0 * theta _ 1 := by
    refine Subtype.ext (funext fun _ => ?_)
    show productPullback (V := ⊤) timeCoord = gen 0 * gen 1
    unfold productPullback
    rw [ha, hb, productValue]
    simp
  have ha' : axisBody (V := ⊤) (theta _ 0) = fun _ => 0 := funext fun t => by
    unfold axisBody
    rw [dif_pos ⟨⟨_, trivial⟩, trivial, rfl⟩]
    show (dualPart (ExteriorAlgebra.ι ℝ (Pi.single 0 1))).fst = 0
    rw [dualPart_ι]
    rfl
  have hb' : originCoeff (V := ⊤) (theta _ 0) = 1 := by
    unfold originCoeff
    refine (dif_pos h).trans ?_
    show (dualPart (ExteriorAlgebra.ι ℝ (Pi.single 0 1))).snd = 1
    rw [dualPart_ι]
    simp
  refine ⟨oddProduct, e1, Subtype.ext (funext fun _ => ?_), fun h0 => ?_⟩
  · show productPullback (V := ⊤) (theta _ 0) = gen 0 + gen 1
    unfold productPullback
    rw [ha', hb', productValue]
    simp
  · rw [e1] at h0
    exact (theta_mul_theta (openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))))
      ⟨0, ⟨⟨0, trivial⟩, trivial, rfl⟩⟩).2 (congrFun (congrArg Subtype.val h0) _)

/-- A morphism is no bundle map: an even function on a supermanifold of odd dimension one, where
even functions have degree zero, can pull back to a function other than zero with square zero. -/
theorem exists_hom_even_to_nilpotent : ∃ (M N : Supermanifold.{0}) (f : Hom M N)
    (a : N.functions ⊤), N.oddDim = 1 ∧ (N.functions ⊤).parity a = a ∧
      f.onGlobal a * f.onGlobal a = 0 ∧ f.onGlobal a ≠ 0 := by
  obtain ⟨f, h1, -, h3⟩ := exists_hom_supertranslation
  refine ⟨_, _, f, timeCoord, rfl, Subtype.ext (funext fun _ => AlgHom.commutes _ _), ?_, h3⟩
  rw [h1]
  exact Subtype.ext (funext fun _ => by
    show gen 0 * gen 1 * (gen 0 * gen 1) = 0
    rw [mul_assoc, ← mul_assoc (gen 1), eq_neg_of_add_eq_zero_left (a := gen 1 * gen 0)
      (b := gen 0 * gen 1) (ExteriorAlgebra.ι_add_mul_swap _ _), neg_mul, mul_neg, ← mul_assoc,
      ← mul_assoc, show gen 0 * gen 0 = 0 from ExteriorAlgebra.ι_sq_zero _, zero_mul, zero_mul,
      neg_zero])

/-- The source's example `ΠTN`, over the real numbers: every manifold `N` of dimension `n` without
boundary carries a supermanifold of dimension `n|n` whose functions are the differential forms on
`N`, multiplied by the wedge product. -/
theorem exists_oddTangent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] (N : Type) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [SecondCountableTopology N] :
    ∃ M : Supermanifold.{0}, M.evenDim = Module.finrank ℝ E ∧ M.oddDim = Module.finrank ℝ E ∧
      Nonempty (M.space ≃ₜ N) ∧ ∃ F : M.functions ⊤ ≃ₗ[ℝ] allForms I N,
        ∀ a b n (x : N) (v : Fin n → TangentSpace I x), (F (a * b)).1 n x v = ∑ i : Fin (n + 1),
          Manifold.wedgeForms ((F a).1 i) ((F b).1 (n - i)) x
            (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2))) :=
  ⟨OddTangent.base I N, rfl, rfl, ⟨Homeomorph.refl _⟩, OddTangent.formsLinearEquiv I N,
    Published5.OddTangentWedge.formsLinearEquiv_mul⟩

/-- The source's example `ΠTN` over the complex numbers: its functions are the complex differential
forms on `N`, multiplied by the wedge product, with the constants as scalars. -/
theorem exists_complex_oddTangent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] (N : Type) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [SecondCountableTopology N] :
    ∃ M : Supermanifold.{0} ℂ, M.evenDim = Module.finrank ℝ E ∧ M.oddDim = Module.finrank ℝ E ∧
      Nonempty (M.space ≃ₜ N) ∧
      ∃ F : M.functions ⊤ ≃ₗ[ℝ] Published5.ComplexForms.complexForms I N,
        (∀ c a, F (M.constants c * a) = c • F a) ∧
        ∀ a b n (x : N) (v : Fin n → TangentSpace I x), (F (a * b)).1 n x v = ∑ i : Fin (n + 1),
          Manifold.wedgeForms ((F a).1 i) ((F b).1 (n - i)) x
            (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2))) :=
  ⟨Published5.Complexification.complexification (OddTangent.base I N), rfl, rfl,
    ⟨Homeomorph.refl _⟩, Published5.ComplexForms.exists_functions_equiv I N⟩

/-- The source's example `ΠE`: a smooth complex vector bundle of rank `q` over a manifold of
dimension `p`, given by the ranges of a smooth family of idempotent matrices, as every bundle can be,
is the odd part of a supermanifold of dimension `p|q`, whose functions are the smooth sections of the
exterior algebra of the bundle. -/
theorem exists_reversal {p m q : ℕ} (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) X] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X]
    [T2Space X] [SecondCountableTopology X] (P : X → (Fin m → ℂ) →L[ℂ] (Fin m → ℂ))
    (hP : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) ∞ P)
    (hPP : ∀ x, P x * P x = P x)
    (hq : ∀ x, Module.finrank ℂ (LinearMap.range (P x).toLinearMap) = q) :
    ∃ M : Supermanifold.{0} ℂ, M.evenDim = p ∧ M.oddDim = q ∧ Nonempty (M.space ≃ₜ X) ∧
      ∃ F : M.functions ⊤ ≃+* Published5.BundleReversal.exteriorSections (p := p) P ⊤,
        ∀ c, F (M.constants c) = algebraMap ℂ _ c :=
  ⟨Published5.BundleReversal.reversal hP hPP hq, rfl, rfl, ⟨Homeomorph.refl _⟩, RingEquiv.refl _,
    fun _ => rfl⟩

/-- Supermanifolds over `ℂ` need not be complexifications of real ones: that of the line bundle of
degree one on the sphere is none. -/
theorem exists_not_iso_complexification :
    ∃ M : Supermanifold.{0} ℂ, M.evenDim = 2 ∧ M.oddDim = 1 ∧ ∀ (R : Supermanifold.{0})
      (f : Hom M (Published5.Complexification.complexification R))
      (g : Hom (Published5.Complexification.complexification R) M),
        g.comp f = .id _ → f.comp g ≠ .id _ :=
  ⟨Published5.HopfBundle.hopfSupermanifold, rfl, rfl, fun _ =>
    Published5.HopfBundle.not_iso_complexification⟩

/-- Supermanifolds over `ℂ` are the supermanifolds with complex functions of the field theories of
dimension `2|1`, and their morphisms are the same. -/
theorem exists_csManifold (N : Supermanifold.{0} ℂ) :
    ∃ M : FurtherTheory.CSManifold.{0}, Published5.ComplexSupermanifold.forget M = N ∧
      ∀ M' : FurtherTheory.CSManifold.{0}, Nonempty (FurtherTheory.CSManifold.Hom M' M ≃
        Hom (Published5.ComplexSupermanifold.forget M') N) := by
  obtain ⟨M, rfl⟩ := Published5.ComplexSupermanifold.exists_forget_eq N
  exact ⟨M, rfl, fun M' => ⟨Published5.ComplexSupermanifold.homEquiv M' M⟩⟩

end Supermanifold.Sanity

namespace Supplements.SupermanifoldSanity

open Supermanifold

/-- The functions on the union of two disjoint open sets are the pairs of a function on the one and
a function on the other. -/
theorem bijective_restrict_of_disjoint : ∀ (M : Supermanifold.{0}) (U V : Opens M.space),
    Disjoint U V → Function.Bijective fun a : M.functions (U ⊔ V) =>
      ((M.restrict le_sup_left a, M.restrict le_sup_right a) :
        M.functions U × M.functions V) := by
  intro M U V hUV
  have h0 : ∀ W : Opens M.space, W ≤ ⊥ → ∀ a b : M.functions W, a = b := fun W hW => by
    obtain rfl := le_bot_iff.1 hW
    exact (Sanity.subsingleton_bot M).elim
  suffices h : ∀ W (hU : U ≤ W) (hV : V ≤ W), ⨆ i : Bool, cond i U V = W →
      Function.Bijective fun a : M.functions W =>
        ((M.restrict hU a, M.restrict hV a) : M.functions U × M.functions V) from
    h _ _ _ iSup_bool_eq
  rintro _ hU hV rfl
  refine ⟨fun a b h => Sanity.ext_of_cover M _ a b fun i => match i with
    | true => congrArg Prod.fst h
    | false => congrArg Prod.snd h, fun ⟨a, b⟩ => ?_⟩
  obtain ⟨c, hc, -⟩ := M.glue (fun i : Bool => cond i U V)
    (fun i => match i with | true => a | false => b) fun i j => match i, j with
      | true, true => rfl
      | false, false => rfl
      | true, false => h0 _ hUV.le_bot _ _
      | false, true => h0 _ hUV.symm.le_bot _ _
  exact ⟨c, Prod.ext (hc true) (hc false)⟩

end Supplements.SupermanifoldSanity

end Tests

end
