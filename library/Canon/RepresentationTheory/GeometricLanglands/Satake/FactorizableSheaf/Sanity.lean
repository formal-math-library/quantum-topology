import Canon.RepresentationTheory.GeometricLanglands.Satake.FactorizableSheaf
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests of the factorizable `GL_n`-equivariant perverse sheaves

* On a finite-dimensional vector space the algebraic actions are the rational representations.
* In every linear sheaf theory a perverse sheaf on `X^{(d)}` is an object of `A^d_n`, with `GL_n`
  acting by a power of the determinant.  On a finite set of points the exponent may depend on the
  divisor.
* The permutations of the parts of equal size act by isomorphisms of the strata.
* No object of `A^d_n` has matrices acting by the complex conjugate of their determinant, and
  `GL_n × GL_n` does not act on the tensor square of the standard representation factor by factor,
  because the two points of a divisor can be exchanged.
-/

noncomputable section

universe w v u

open CategoryTheory LinearAlgebraicGroup AlgebraicGeometry Limits

namespace ComplementaryLemmas.FactorizableSheafSanity

section Linear

variable {E Γ C : Type*} [Field E] [Group Γ] [Category* C] [Preadditive C] [Linear E C]
  {O : Subalgebra E (Γ → E)} {M : C}

/-- The matrix coefficients of an algebraic action are regular functions. -/
theorem coefficient_mem {ρ : Γ →* CategoryTheory.Aut M} (h : IsAlgebraicAction O ρ)
    (l : Module.Dual E (M ⟶ M)) : (fun g => l (ρ g).hom) ∈ O := by
  suffices H : ∀ φ ∈ Submodule.span E {φ : Γ → (M ⟶ M) | ∃ f ∈ O, ∃ a, φ = fun g => f g • a},
      (fun g => l (φ g)) ∈ O from H _ h
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨f, hf, a, rfl⟩ := hφ
    convert O.smul_mem hf (l a) using 1
    funext g
    simp [mul_comm]
  | zero =>
    convert O.zero_mem using 1
    funext g
    simp
  | add φ ψ _ _ hφ hψ =>
    convert O.add_mem hφ hψ using 1
    funext g
    simp
  | smul c φ _ hφ =>
    convert O.smul_mem hφ c using 1
    funext g
    simp

/-- Scalars given by a regular character are an algebraic action. -/
theorem isAlgebraicAction_of_scalar {ρ : Γ →* CategoryTheory.Aut M} {f : Γ → E} (hf : f ∈ O)
    (h : ∀ g, (ρ g).hom = f g • 𝟙 M) : IsAlgebraicAction O ρ :=
  Submodule.subset_span ⟨f, hf, 𝟙 M, funext h⟩

end Linear

/-- On a finite-dimensional vector space the algebraic actions are the representations whose matrix
coefficients `g ↦ l(g v)` are regular functions. -/
theorem isAlgebraicAction_iff_coefficient_mem {E : Type u} {Γ : Type*} [Field E] [Group Γ]
    (O : Subalgebra E (Γ → E)) (V : ModuleCat.{v} E) [Module.Finite E V]
    (ρ : Γ →* CategoryTheory.Aut V) :
    IsAlgebraicAction O ρ ↔
      ∀ (x : V) (l : Module.Dual E V), (fun g => l ((ρ g).hom.hom x)) ∈ O := by
  refine ⟨fun h x l => coefficient_mem h
    (l ∘ₗ LinearMap.applyₗ x ∘ₗ ModuleCat.homLinearEquiv.toLinearMap), fun h => ?_⟩
  let b := Module.finBasis E V
  have key : (fun g => (ρ g).hom) = ∑ i, ∑ j, fun g => b.coord i ((ρ g).hom.hom (b j)) •
      ModuleCat.ofHom ((b.coord j).smulRight (b i)) := by
    funext g
    refine ModuleCat.hom_ext (b.ext fun m => ?_)
    rw [← b.sum_repr ((ρ g).hom.hom (b m))]
    simp [Finset.sum_apply, ModuleCat.hom_sum, LinearMap.sum_apply, Finsupp.single_apply]
  rw [IsAlgebraicAction, key]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.subset_span ⟨_, h (b j) (b.coord i), _, rfl⟩

section Determinant

/-- The scalar automorphisms of an object of a linear category. -/
def scalars {E C : Type*} [Field E] [Category* C] [Preadditive C] [Linear E C] (M : C) :
    Eˣ →* CategoryTheory.Aut M where
  toFun c :=
    { hom := (c : E) • 𝟙 M
      inv := (c⁻¹ : E) • 𝟙 M
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  map_one' := Aut.ext (one_smul E (𝟙 M))
  map_mul' c c' := Aut.ext (by
    change ((c * c' : Eˣ) : E) • 𝟙 M = ((c' : E) • 𝟙 M) ≫ ((c : E) • 𝟙 M)
    simp [smul_smul])

/-- The character `(hᵢ) ↦ ∏ det(hᵢ)^{eᵢ}` of `GL_n^k`. -/
def detCharacter (n : ℕ) (E : Type*) [Field E] {k : ℕ} (e : Fin k → ℕ) :
    (Fin k → GL (Fin n) E) →* Eˣ :=
  ∏ i, (Matrix.GeneralLinearGroup.det.comp (Pi.evalMonoidHom _ i)) ^ e i

theorem detCharacter_apply {n : ℕ} {E : Type*} [Field E] {k : ℕ} (e : Fin k → ℕ)
    (h : Fin k → GL (Fin n) E) : detCharacter n E e h = ∏ i, (h i).det ^ e i := by
  simp [detCharacter, MonoidHom.finsetProd_apply]

variable {E : Type*} [Field E] [Infinite E] {n d : ℕ}

theorem det_mem_regularFunctions :
    (fun g : GL (Fin n) E => (g.det : E)) ∈ regularFunctions (Fin n) E := by
  have : (fun g : GL (Fin n) E => (g.det : E)) = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
        ∏ i, fun g : GL (Fin n) E => (g : Matrix (Fin n) (Fin n) E) (σ i) i := by
    funext g
    simp [Matrix.det_apply, Finset.sum_apply, Finset.prod_apply, Units.smul_def]
  rw [this]
  refine Subalgebra.sum_mem _ fun σ _ =>
    Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun i _ => ?_) _
  exact Algebra.subset_adjoin (Or.inl ⟨(σ i, i), rfl⟩)

theorem detCharacter_mem {k : ℕ} (e : Fin k → ℕ) :
    (fun h => ((detCharacter n E e h : Eˣ) : E)) ∈ powerRegularFunctions _ (Fin n) E := by
  have h : (fun h => ((detCharacter n E e h : Eˣ) : E)) =
      ∏ i, (fun h : Fin k → GL (Fin n) E => ((h i).det : E)) ^ e i := by
    funext h
    rw [detCharacter_apply]
    simp [Finset.prod_apply]
  rw [h]
  refine Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ ?_ _
  exact Algebra.subset_adjoin ⟨i, _, det_mem_regularFunctions, rfl⟩

variable (F : Scheme.PullPushFormalism.{w, v, u}) [∀ Y, Preadditive (F.D Y)]
  [∀ Y, Linear E (F.D Y)] [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z), (F.pull f).Additive]
  [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z), (F.pull f).Linear E]
  (perv : ∀ Y : Scheme.{u}, ObjectProperty (F.D Y)) (P : SymmetricPowerStrata.{u} d)

variable (n E) in
/-- In every linear sheaf theory each perverse sheaf on `X^{(d)}` is an object of `A^d_n`, with
`GL_n` acting by the `d`-th power of the determinant. -/
def determinantObject (M : F.D P.sym) (hM : perv _ M) : F.FactorizableGLSheaf perv P E n where
  sheaf := M
  perverse := hM
  action := (scalars M).comp (Matrix.GeneralLinearGroup.det ^ d)
  isAlgebraicAction := isAlgebraicAction_of_scalar (Subalgebra.pow_mem _ det_mem_regularFunctions d)
    fun _ => rfl
  partAction 𝔡 := (scalars _).comp (detCharacter n E (P.size 𝔡))
  isAlgebraicAction_part 𝔡 := isAlgebraicAction_of_scalar (detCharacter_mem (P.size 𝔡)) fun _ => rfl
  partAction_diag 𝔡 g := Aut.ext (by
    change ((detCharacter n E (P.size 𝔡) fun _ => g : Eˣ) : E) • 𝟙 _ =
      (F.pull (P.sum 𝔡)).map (((g.det ^ d : Eˣ) : E) • 𝟙 M)
    rw [detCharacter_apply, Finset.prod_pow_eq_pow_sum, Finset.sum_eq_multiset_sum, P.map_size,
      𝔡.parts_sum, Functor.map_smul, CategoryTheory.Functor.map_id])
  partAction_symm 𝔡 σ hσ h := by
    change (F.pull (P.symm 𝔡 σ hσ)).map (((detCharacter n E (P.size 𝔡) (h ∘ σ) : Eˣ) : E) • 𝟙 _) =
      _ ≫ _ ≫ (((detCharacter n E (P.size 𝔡) h : Eˣ) : E) • 𝟙 _) ≫ _ ≫ _
    have e : detCharacter n E (P.size 𝔡) (h ∘ σ) = detCharacter n E (P.size 𝔡) h := by
      rw [detCharacter_apply, detCharacter_apply,
        ← Equiv.prod_comp σ fun i => (h i).det ^ P.size 𝔡 i]
      simp only [Function.comp_apply, hσ]
    rw [e, Functor.map_smul]
    simp

end Determinant

section Conjugate

open Polynomial ComplexConjugate

/-- The matrix `diag(z, 1, …, 1)`. -/
def torusElement (n : ℕ) (z : ℂˣ) : GL (Fin (n + 1)) ℂ :=
  Units.map (Matrix.diagonalRingHom (Fin (n + 1)) ℂ).toMonoidHom
    (MulEquiv.piUnits.symm (Pi.mulSingle 0 z))

theorem torusElement_apply (n : ℕ) (z : ℂˣ) (i j : Fin (n + 1)) :
    (torusElement n z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j =
      if i = j then (if i = 0 then (z : ℂ) else 1) else 0 := by
  change Matrix.diagonal (fun i => ((Pi.mulSingle 0 z : Fin (n + 1) → ℂˣ) i : ℂ)) i j = _
  rw [Matrix.diagonal_apply]
  by_cases h : i = 0
  · subst h; simp
  · simp [h]

theorem det_torusElement (n : ℕ) (z : ℂˣ) :
    (torusElement n z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det = z := by
  have : (torusElement n z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      Matrix.diagonal fun i => if i = 0 then (z : ℂ) else 1 := by
    ext i j
    rw [torusElement_apply, Matrix.diagonal_apply]
  rw [this, Matrix.det_diagonal]
  simp

/-- On the matrices `diag(z, 1, …, 1)` a regular function is a Laurent polynomial in `z`. -/
theorem exists_laurent {n : ℕ} {f : GL (Fin (n + 1)) ℂ → ℂ}
    (hf : f ∈ regularFunctions (Fin (n + 1)) ℂ) :
    ∃ (p : ℂ[X]) (m : ℕ), ∀ z : ℂˣ, f (torusElement n z) * (z : ℂ) ^ m = p.eval (z : ℂ) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨⟨i, j⟩, rfl⟩ | rfl
    · refine ⟨if i = j then (if i = 0 then X else 1) else 0, 0, fun z => ?_⟩
      dsimp only
      rw [torusElement_apply]
      split_ifs <;> simp
    · exact ⟨1, 1, fun z => by simp [det_torusElement]⟩
  | algebraMap c => exact ⟨C c, 0, fun z => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, a, hp⟩ := hf
    obtain ⟨q, b, hq⟩ := hg
    refine ⟨p * X ^ b + q * X ^ a, a + b, fun z => ?_⟩
    simp only [Pi.add_apply, eval_add, eval_mul, eval_pow, eval_X, ← hp, ← hq]
    ring
  | mul f g _ _ hf hg =>
    obtain ⟨p, a, hp⟩ := hf
    obtain ⟨q, b, hq⟩ := hg
    refine ⟨p * q, a + b, fun z => ?_⟩
    simp only [Pi.mul_apply, eval_mul, ← hp, ← hq]
    ring

/-- The complex conjugate of the determinant is not a regular function. -/
theorem conj_det_notMem (n : ℕ) :
    (fun g : GL (Fin (n + 1)) ℂ => conj (g.det : ℂ)) ∉ regularFunctions (Fin (n + 1)) ℂ := by
  intro h
  obtain ⟨p, m, hp⟩ := exists_laurent h
  simp only [Matrix.GeneralLinearGroup.val_det_apply, det_torusElement] at hp
  have hX : p = X ^ (m + 1) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := Set.range fun k : ℕ =>
      ((k + 1 : ℕ) : ℂ)) ?_ (Set.infinite_range_of_injective fun a b hab => by simpa using hab))
    rintro _ ⟨k, rfl⟩
    have := hp (Units.mk0 ((k + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.2 k.succ_ne_zero))
    rw [Units.val_mk0, Complex.conj_natCast] at this
    rw [Set.mem_ofPred_eq, eval_pow, eval_X, ← this, pow_succ']
  have := hp (Units.mk0 Complex.I Complex.I_ne_zero)
  rw [hX, eval_pow, eval_X, pow_succ', Units.val_mk0, Complex.conj_I, neg_mul] at this
  exact mul_ne_zero Complex.I_ne_zero (pow_ne_zero m Complex.I_ne_zero)
    (self_eq_neg.1 this.symm)

/-- A matrix does not act on a nonzero object of `A^d_n` by the complex conjugate of its
determinant, which is an action of the abstract group only. -/
theorem not_conjugate_determinant (F : Scheme.PullPushFormalism.{w, v, u})
    [∀ Y, Preadditive (F.D Y)] [∀ Y, Linear ℂ (F.D Y)]
    (perv : ∀ Y : Scheme.{u}, ObjectProperty (F.D Y)) {d : ℕ} (P : SymmetricPowerStrata.{u} d)
    (n : ℕ) (A : F.FactorizableGLSheaf perv P ℂ (n + 1)) (hA : 𝟙 A.sheaf ≠ 0) :
    ¬ ∀ g : GL (Fin (n + 1)) ℂ, (A.action g).hom = conj (g.det : ℂ) • 𝟙 A.sheaf := by
  intro h
  obtain ⟨l, hl⟩ := not_forall.1 fun h0 => hA ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h0)
  refine conj_det_notMem n ?_
  convert Subalgebra.smul_mem _ (coefficient_mem A.isAlgebraicAction l) (l (𝟙 A.sheaf))⁻¹ using 1
  funext g
  rw [Pi.smul_apply, h g, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_assoc,
    mul_inv_cancel₀ hl, mul_one]

end Conjugate

section Permutations

variable {d : ℕ} (P : SymmetricPowerStrata.{u} d) (𝔡 : Nat.Partition d)
  (σ : Equiv.Perm (Fin (Multiset.card 𝔡.parts))) (hσ : ∀ i, P.size 𝔡 (σ i) = P.size 𝔡 i)

/-- The permutations of the parts of equal size act by isomorphisms of the stratum. -/
theorem isIso_symm : IsIso (P.symm 𝔡 σ hσ) := by
  have hσ' (i) : P.size 𝔡 (σ⁻¹ i) = P.size 𝔡 i := by
    rw [← hσ (σ⁻¹ i), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  refine ⟨P.symm 𝔡 σ⁻¹ hσ', ?_, ?_⟩
  · rw [← P.symm_mul, ← P.symm_one]
    simp only [mul_inv_cancel]
  · rw [← P.symm_mul, ← P.symm_one]
    simp only [inv_mul_cancel]

end Permutations

section Constant

/-- The parts of a partition in increasing order. -/
def partSize {d : ℕ} (𝔡 : Nat.Partition d) (i : Fin (Multiset.card 𝔡.parts)) : ℕ :=
  (𝔡.parts.sort (· ≤ ·)).get (i.cast (Multiset.length_sort _).symm)

theorem map_partSize {d : ℕ} (𝔡 : Nat.Partition d) :
    Multiset.map (partSize 𝔡) Finset.univ.val = 𝔡.parts := by
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.sort_eq 𝔡.parts (· ≤ ·)]
  congr 1
  exact List.ext_get (by simp only [List.length_ofFn, Multiset.length_sort])
    fun _ _ _ => by simp only [List.getElem_ofFn, partSize, List.get_eq_getElem, Fin.val_cast]

/-- The first symmetric power of a scheme is the scheme itself, with one stratum. -/
abbrev firstPower (X : Scheme.{u}) : SymmetricPowerStrata.{u} 1 where
  sym := X
  stratum _ := X
  sum _ := 𝟙 X
  size := partSize
  map_size := map_partSize
  symm _ _ _ := 𝟙 X
  symm_one _ := rfl
  symm_mul _ _ _ _ _ := (Category.id_comp _).symm
  symm_sum _ _ _ := Category.id_comp _

/-- The sheaf theory in which the sheaves on every scheme are the vector spaces over a field and
every map gives the identity functor. -/
abbrev constantSheaves (K : Type) [Field K] : Scheme.PullPushFormalism.{1, 0, 0} where
  D _ := ModuleCat.{0} K
  pull _ := 𝟭 _
  push _ := 𝟭 _
  adj _ := Adjunction.id
  pullId _ := Iso.refl _
  pullComp _ _ := (Functor.leftUnitor _).symm

/-- The finite-dimensional vector spaces. -/
abbrev finiteSheaves (K : Type) [Field K] (Y : Scheme.{0}) :
    ObjectProperty ((constantSheaves K).D Y) :=
  fun M => Module.Finite K M

open ComplexConjugate in
/-- The group `GL_1` does not act on the constant sheaf `ℂ` by complex conjugates. -/
theorem constant_not_conjugate (X : Scheme.{0}) (A : (constantSheaves ℂ).FactorizableGLSheaf
    (finiteSheaves ℂ) (firstPower X) ℂ 1) (hA : 𝟙 A.sheaf ≠ 0) :
    ¬ ∀ g : GL (Fin 1) ℂ, (A.action g).hom = conj (g.det : ℂ) • 𝟙 A.sheaf :=
  not_conjugate_determinant _ _ _ 0 A hA

/-- On constant sheaves the actions of `GL_n^k` do not change when factors with parts of the same
size are permuted. -/
theorem constant_partAction_comp {d n : ℕ} {P : SymmetricPowerStrata.{0} d}
    (A : (constantSheaves ℚ).FactorizableGLSheaf (finiteSheaves ℚ) P ℚ n) (𝔡 : Nat.Partition d)
    (σ : Equiv.Perm (Fin (Multiset.card 𝔡.parts))) (hσ : ∀ i, P.size 𝔡 (σ i) = P.size 𝔡 i)
    (h : Fin (Multiset.card 𝔡.parts) → GL (Fin n) ℚ) :
    A.partAction 𝔡 (h ∘ σ) = A.partAction 𝔡 h := by
  refine Aut.ext ((A.partAction_symm 𝔡 σ hσ h).trans ?_)
  change 𝟙 _ ≫ 𝟙 _ ≫ (A.partAction 𝔡 h).hom ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

end Constant

section Divisors

/-- The map of the sets of points of a map of schemes. -/
abbrev onPoints {Y Z : Scheme.{0}} (f : Y ⟶ Z) : Discrete Y ⥤ Discrete Z :=
  Discrete.functor fun y => ⟨f y⟩

/-- Families of rational vector spaces indexed by the points of a scheme. -/
abbrev fibreFormalism : Scheme.PullPushFormalism.{1, 0, 0} where
  D Y := Discrete Y ⥤ ModuleCat.{0} ℚ
  pull f := (Functor.whiskeringLeft _ _ _).obj (onPoints f)
  push f := (onPoints f).ran
  adj f := (onPoints f).ranAdjunction (ModuleCat.{0} ℚ)
  pullId _ := NatIso.ofComponents (fun _ => Discrete.natIso fun _ => Iso.refl _) fun _ => by
    ext; rfl
  pullComp _ _ := NatIso.ofComponents (fun _ => Discrete.natIso fun _ => Iso.refl _) fun _ => by
    ext; rfl

/-- The families of finite-dimensional spaces. -/
def finiteFibres : ∀ Y : Scheme.{0}, ObjectProperty (fibreFormalism.D Y) :=
  fun _ M => ∀ y, Module.Finite ℚ (M.obj y)

/-- The disjoint union of rational points indexed by a set. -/
abbrev points (A : Type) : Scheme.{0} := ∐ fun _ : A => Spec (CommRingCat.of ℚ)

/-- The index of a point of the disjoint union. -/
def label {A : Type} (p : points A) : A :=
  ((sigmaMk fun _ : A => Spec (CommRingCat.of ℚ)).symm p).1

/-- The map of disjoint unions of points of a map of index sets. -/
def pointsMap {A B : Type} (φ : A → B) : points A ⟶ points B :=
  Sigma.desc fun a => Sigma.ι (fun _ : B => Spec (CommRingCat.of ℚ)) (φ a)

theorem label_pointsMap {A B : Type} (φ : A → B) (p : points A) :
    label (pointsMap φ p) = φ (label p) := by
  obtain ⟨⟨a, x⟩, rfl⟩ := (sigmaMk fun _ : A => Spec (CommRingCat.of ℚ)).surjective p
  have h : pointsMap φ (sigmaMk (fun _ : A => Spec (CommRingCat.of ℚ)) ⟨a, x⟩) =
      sigmaMk (fun _ : B => Spec (CommRingCat.of ℚ)) ⟨φ a, x⟩ := by
    rw [sigmaMk_mk, sigmaMk_mk, pointsMap, ← Scheme.Hom.comp_apply, Sigma.ι_desc]
  rw [h, label, label, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

variable {A : Type} {d : ℕ} {𝔡 : Nat.Partition d}

variable (A 𝔡) in
/-- The families of pairwise disjoint divisors on a finite set `A` of points whose degrees are the
parts of a partition. -/
abbrev DisjointDivisors : Type :=
  {D : Fin (Multiset.card 𝔡.parts) → Multiset A //
    (∀ i, Multiset.card (D i) = partSize 𝔡 i) ∧ Pairwise fun i j => Disjoint (D i) (D j)}

instance [Finite A] : Finite (DisjointDivisors A 𝔡) := by
  classical
  have := Fintype.ofFinite A
  refine Finite.of_injective (β := ∀ i, Sym A (partSize 𝔡 i)) (fun D i => ⟨D.1 i, D.2.1 i⟩) ?_
  exact fun D D' h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

/-- The sum of a family of divisors. -/
def DisjointDivisors.total (D : DisjointDivisors A 𝔡) : Sym A d :=
  ⟨∑ i, D.1 i, by
    rw [Multiset.card_sum, Finset.sum_congr rfl fun i _ => D.2.1 i, Finset.sum_eq_multiset_sum,
      map_partSize, 𝔡.parts_sum]⟩

/-- The family of divisors in another order. -/
def DisjointDivisors.permute (σ : Equiv.Perm (Fin (Multiset.card 𝔡.parts)))
    (hσ : ∀ i, partSize 𝔡 (σ i) = partSize 𝔡 i) (D : DisjointDivisors A 𝔡) :
    DisjointDivisors A 𝔡 :=
  ⟨D.1 ∘ σ, fun i => (D.2.1 (σ i)).trans (hσ i), fun _ _ hij => D.2.2 (σ.injective.ne hij)⟩

variable (A d) in
/-- The symmetric power of the disjoint union of the points `A`, with its strata. -/
abbrev divisorStrata : SymmetricPowerStrata.{0} d where
  sym := points (Sym A d)
  stratum 𝔡 := points (DisjointDivisors A 𝔡)
  sum _ := pointsMap DisjointDivisors.total
  size := partSize
  map_size := map_partSize
  symm _ σ hσ := pointsMap (DisjointDivisors.permute σ hσ)
  symm_one _ := Sigma.hom_ext _ _ fun _ => (Sigma.ι_desc _ _).trans (Category.comp_id _).symm
  symm_mul _ _ _ _ _ := Sigma.hom_ext _ _ fun _ => by
    simp only [pointsMap, Sigma.ι_desc, Sigma.ι_desc_assoc]
    rfl
  symm_sum _ σ _ := Sigma.hom_ext _ _ fun D => by
    simp only [pointsMap, Sigma.ι_desc, Sigma.ι_desc_assoc]
    exact congrArg (Sigma.ι fun _ : Sym A d => Spec (CommRingCat.of ℚ))
      (Subtype.ext (Equiv.sum_comp σ D.1))

/-- The automorphisms of the constant family that multiply by a scalar at each point. -/
def fibreScalars (Y : Scheme.{0}) : (Y → ℚˣ) →* CategoryTheory.Aut (C := fibreFormalism.D Y)
    ((Functor.const _).obj (ModuleCat.of ℚ ℚ)) where
  toFun c := Discrete.natIso fun y => (LinearEquiv.smulOfUnit (c y.as)).toModuleIso
  map_one' := Aut.ext (NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
    one_smul ℚˣ x)))
  map_mul' c c' := Aut.ext (NatTrans.ext (funext fun y => ModuleCat.hom_ext (LinearMap.ext fun x =>
    mul_smul (c y.as) (c' y.as) x)))

theorem pull_fibreScalars {Y Z : Scheme.{0}} (f : Y ⟶ Z) (c : Z → ℚˣ) :
    (fibreFormalism.pull f).mapIso (fibreScalars Z c) = fibreScalars Y fun y => c (f y) :=
  rfl

/-- Finitely many regular characters, each on a part of the points, are an algebraic action. -/
theorem isAlgebraicAction_fibreScalars {Γ κ : Type*} [Group Γ] [Finite κ]
    {O : Subalgebra ℚ (Γ → ℚ)} {χ : κ → Γ →* ℚˣ} (hχ : ∀ i, (fun g => (χ i g : ℚ)) ∈ O)
    (Y : Scheme.{0}) (m : Y → κ) :
    IsAlgebraicAction O ((fibreScalars Y).comp (MonoidHom.pi fun p => χ (m p))) := by
  classical
  have := Fintype.ofFinite κ
  let e (i : κ) : (Functor.const (Discrete Y)).obj (ModuleCat.of ℚ ℚ) ⟶
      (Functor.const (Discrete Y)).obj (ModuleCat.of ℚ ℚ) :=
    Discrete.natTrans fun y => if m y.as = i then 𝟙 _ else 0
  have h : (fun g => (((fibreScalars Y).comp (MonoidHom.pi fun p => χ (m p))) g).hom) =
      ∑ i, fun g => (χ i g : ℚ) • e i := by
    funext g
    refine NatTrans.ext (funext fun y => ?_)
    rw [Finset.sum_apply, NatTrans.app_sum]
    refine Eq.trans ?_ (Finset.sum_eq_single (m y.as) (fun i _ hi => ?_)
      fun h => (h (Finset.mem_univ _)).elim).symm
    · exact ModuleCat.hom_ext (LinearMap.ext fun x => by simp [e]; rfl)
    · simp [e, hi.symm]
  rw [IsAlgebraicAction, h]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, hχ i, _, rfl⟩

/-- The weighted degree of a divisor. -/
def divisorWeight (w : A → ℕ) : Multiset A →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom w)

/-- The character `(hᵢ) ↦ ∏ det(hᵢ)^{w(Dᵢ)}` of `GL_n^k`. -/
abbrev weightCharacter (w : A → ℕ) (n : ℕ) (D : DisjointDivisors A 𝔡) :
    (Fin (Multiset.card 𝔡.parts) → GL (Fin n) ℚ) →* ℚˣ :=
  detCharacter n ℚ fun i => divisorWeight w (D.1 i)

/-- The constant family on the symmetric power of a finite set of points, where a matrix acts at
the divisor `D` by the power of its determinant given by the weighted degree of `D`. -/
def weightedGLSheaf [Finite A] (w : A → ℕ) (n : ℕ) :
    fibreFormalism.FactorizableGLSheaf finiteFibres (divisorStrata A d) ℚ n where
  sheaf := (Functor.const _).obj (ModuleCat.of ℚ ℚ)
  perverse _ := (inferInstance : Module.Finite ℚ ℚ)
  action := (fibreScalars (points (Sym A d))).comp <| MonoidHom.pi fun p =>
    Matrix.GeneralLinearGroup.det ^ divisorWeight w (label p).1
  isAlgebraicAction := by
    classical
    have := Fintype.ofFinite A
    exact isAlgebraicAction_fibreScalars
      (χ := fun D : Sym A d => Matrix.GeneralLinearGroup.det ^ divisorWeight w D.1)
      (fun D => Subalgebra.pow_mem _ det_mem_regularFunctions (divisorWeight w D.1)) _ label
  partAction 𝔡 := (fibreScalars (points (DisjointDivisors A 𝔡))).comp <| MonoidHom.pi fun p =>
    weightCharacter w n (label p)
  isAlgebraicAction_part 𝔡 := isAlgebraicAction_fibreScalars (χ := weightCharacter w n)
    (fun _ => detCharacter_mem _) _ label
  partAction_diag 𝔡 g := by
    refine Eq.trans (congrArg (fibreScalars (points (DisjointDivisors A 𝔡))) (funext fun p => ?_))
      (pull_fibreScalars (pointsMap DisjointDivisors.total) fun p =>
        g.det ^ divisorWeight w (label p).1).symm
    refine (detCharacter_apply _ fun _ => g).trans ?_
    rw [label_pointsMap, Finset.prod_pow_eq_pow_sum]
    exact congrArg _ (map_sum (divisorWeight w) _ _).symm
  partAction_symm 𝔡 σ hσ h := by
    refine NatTrans.ext (funext fun p => ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app]
    change ((fibreScalars (points (DisjointDivisors A 𝔡)) fun p => weightCharacter w n
        (label (pointsMap (DisjointDivisors.permute σ hσ) p)) (h ∘ σ)).hom.app p) =
      𝟙 _ ≫ 𝟙 _ ≫ ((fibreScalars (points (DisjointDivisors A 𝔡)) fun p =>
        weightCharacter w n (label p) h).hom.app p) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    refine congrArg (fun c => (fibreScalars (points (DisjointDivisors A 𝔡)) c).hom.app p)
      (funext fun q => ?_)
    rw [label_pointsMap, detCharacter_apply, detCharacter_apply]
    exact Equiv.prod_comp σ fun i => (h i).det ^ divisorWeight w ((label q).1 i)

end Divisors


end ComplementaryLemmas.FactorizableSheafSanity

end
