import Canon.Skein.Spider.Clasp
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Module


open MvPolynomial

namespace Spider

@[ext] structure CrossinglessMatching (n : ℕ) where
  partner : Fin n → Fin n
  involutive : Function.Involutive partner
  ne_self (i : Fin n) : partner i ≠ i
  noncrossing (i j : Fin n) : ¬ (i < j ∧ j < partner i ∧ partner i < partner j)

namespace CrossinglessMatching

variable {n k : ℕ}

abbrev WebSpace (R : Type*) [CommRing R] (n : ℕ) : Type _ := CrossinglessMatching n →₀ R

def cast {n' : ℕ} (h : n = n') (m : CrossinglessMatching n) : CrossinglessMatching n' := h ▸ m

def rotate (m : CrossinglessMatching n) : CrossinglessMatching n where
  partner := finRotate n ∘ m.partner ∘ (finRotate n).symm
  involutive i := by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [m.involutive, Equiv.apply_symm_apply]
  ne_self i h := m.ne_self _ ((Equiv.eq_symm_apply _).2 h)
  noncrossing i j h := by
    obtain ⟨a, rfl⟩ := (finRotate n).surjective i
    obtain ⟨b, rfl⟩ := (finRotate n).surjective j
    have h1 := m.noncrossing a b
    have h2 := m.noncrossing b (m.partner a)
    rw [m.involutive a] at h2
    rcases n with _ | k
    · exact a.elim0
    · have := (m.partner b).isLt; have := (m.partner a).isLt
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Fin.lt_def, coe_finRotate,
        Fin.ext_iff, Fin.val_last] at h h1 h2
      split_ifs at h <;> omega

def join {a b : ℕ} (m₁ : CrossinglessMatching a) (m₂ : CrossinglessMatching b) :
    CrossinglessMatching (a + b) where
  partner := Fin.addCases (fun x => Fin.castAdd b (m₁.partner x))
    (fun y => Fin.natAdd a (m₂.partner y))
  involutive i := by
    induction i using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right, m₁.involutive _, m₂.involutive _]
  ne_self i := by
    induction i using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right, ne_eq, Fin.castAdd_inj, Fin.natAdd_inj,
        m₁.ne_self, m₂.ne_self, not_false_eq_true]
  noncrossing i j := by
    induction i using Fin.addCases with
    | left x => induction j using Fin.addCases with
      | left y => have := m₁.noncrossing x y; simp only [Fin.lt_def] at this
                  simp only [Fin.addCases_left, Fin.lt_def, Fin.val_castAdd]; omega
      | right y => have := (m₁.partner x).isLt
                   simp only [Fin.addCases_left, Fin.addCases_right, Fin.lt_def,
                     Fin.val_castAdd, Fin.val_natAdd]; omega
    | right x => induction j using Fin.addCases with
      | left y => have := y.isLt
                  simp only [Fin.addCases_left, Fin.addCases_right, Fin.lt_def,
                    Fin.val_castAdd, Fin.val_natAdd]; omega
      | right y => have := m₂.noncrossing x y; simp only [Fin.lt_def] at this
                   simp only [Fin.addCases_right, Fin.lt_def, Fin.val_natAdd]; omega

def rainbow (k : ℕ) : CrossinglessMatching (k + k) where
  partner := Fin.rev
  involutive := Fin.rev_rev
  ne_self i h := by have := congrArg Fin.val h; simp only [Fin.val_rev] at this; omega
  noncrossing i j h := by simp only [Fin.lt_def, Fin.val_rev] at h; omega

def capEnd (m : CrossinglessMatching (k + 2)) (i : Fin (k + 2)) : Fin (k + 2) :=
  if m.partner i = 0 then m.partner 1 else if m.partner i = 1 then m.partner 0 else m.partner i

/-- The matching left when an arc joins the boundary points `0` and `1`: their two partners
become partners of each other, and a closed loop, if there is one, is forgotten. -/
def capMatching (m : CrossinglessMatching (k + 2)) : CrossinglessMatching k :=
  let f : Fin k → Fin k := fun i => ⟨(m.capEnd (i.addNat 2) : ℕ) - 2, by
    have := i.isLt; have := (m.capEnd (i.addNat 2)).isLt; omega⟩
  have tri (X : Fin (k + 2)) : (m.partner X = 0 ∧ m.partner 0 = X) ∨
      (m.partner X = 1 ∧ m.partner 1 = X) ∨ (m.partner X ≠ 0 ∧ m.partner X ≠ 1) := by
    by_cases h0 : m.partner X = 0
    · exact Or.inl ⟨h0, h0 ▸ m.involutive X⟩
    by_cases h1 : m.partner X = 1
    · exact Or.inr (Or.inl ⟨h1, h1 ▸ m.involutive X⟩)
    exact Or.inr (Or.inr ⟨h0, h1⟩)
  have sw (X Y : Fin (k + 2)) (h : m.partner X = Y) : m.partner Y = X := h ▸ m.involutive X
  have inv (i j : Fin k) (e : f i = j) : f j = i := by
    have := sw 1 (j.addNat 2); have := sw 0 (j.addNat 2); have := sw (i.addNat 2) (j.addNat 2)
    have := sw 1 0; have := sw 0 1; have := m.ne_self 0; have := m.ne_self 1
    rcases tri (i.addNat 2) with h | h | h <;> rcases tri (j.addNat 2) with h' | h' | h' <;>
      simp only [f, capEnd, Fin.ext_iff, Fin.val_addNat, Fin.val_zero, Fin.val_one, ne_eq] at * <;>
      split_ifs at * <;> omega
  { partner := f
    involutive := fun i => inv i _ rfl
    ne_self := fun i e => by
      have := sw 1 (i.addNat 2); have := sw 0 (i.addNat 2); have := m.ne_self (i.addNat 2)
      have := sw 1 0; have := sw 0 1; have := m.ne_self 0; have := m.ne_self 1
      rcases tri (i.addNat 2) with h | h | h <;>
        simp only [f, capEnd, Fin.ext_iff, Fin.val_addNat, Fin.val_zero, Fin.val_one,
          ne_eq] at * <;>
        split_ifs at * <;> omega
    noncrossing := fun i j e => by
      have := m.noncrossing (i.addNat 2) (j.addNat 2); have := m.noncrossing 1 (j.addNat 2)
      have := m.noncrossing 0 (j.addNat 2); have := m.noncrossing 0 (i.addNat 2)
      have := m.noncrossing 1 (i.addNat 2)
      have := sw 1 0; have := sw 0 1; have := m.ne_self 0; have := m.ne_self 1
      rcases tri (i.addNat 2) with h | h | h <;> rcases tri (j.addNat 2) with h' | h' | h' <;>
        simp only [f, capEnd, Fin.ext_iff, Fin.lt_def, Fin.val_addNat, Fin.val_zero,
          Fin.val_one, ne_eq] at * <;> split_ifs at * <;> omega }

variable (R : Type*) [CommRing R]

noncomputable def rotateLin (n r : ℕ) : WebSpace R n →ₗ[R] WebSpace R n :=
  Finsupp.lmapDomain R R (rotate (n := n))^[r]

noncomputable def castLin {n' : ℕ} (h : n = n') : WebSpace R n →ₗ[R] WebSpace R n' :=
  Finsupp.lmapDomain R R (cast h)

/-- The stitch of the adjacent boundary points `0` and `1` as a linear map `W_(k+2) → W_k`: on a
basis web the two points are linked by an arc, and a closed loop, which appears exactly when they
were partners, is removed at the cost of the factor `δ`.

See more: kuperberg-spiders p.2
See more: kuperberg-spiders p.3
Convention: the chosen pair is `0, 1`; the other adjacent pairs are reached by rotation (`capAt`). The coefficients may be any commutative ring. -/
noncomputable def capFront (δ : R) (k : ℕ) : WebSpace R (k + 2) →ₗ[R] WebSpace R k :=
  Finsupp.linearCombination R fun m =>
    (if m.partner 0 = 1 then δ else 1) • Finsupp.single m.capMatching (1 : R)

noncomputable def capAt (δ : R) (N j : ℕ) : WebSpace R (N + 2) →ₗ[R] WebSpace R N :=
  rotateLin R N j ∘ₗ capFront R δ N ∘ₗ rotateLin R (N + 2) (N + 2 - j)

noncomputable def stitchLin (δ : R) : (k m : ℕ) → WebSpace R (k + k + m) →ₗ[R] WebSpace R m
  | 0, _ => castLin R (by omega)
  | k + 1, m => stitchLin δ k m ∘ₗ capAt R δ (k + k + m) k ∘ₗ castLin R (by omega)

end CrossinglessMatching

end Spider

open Spider Spider.CrossinglessMatching

variable (R : Type*) [CommRing R]

noncomputable def a1Spider (δ : R) : LinearSpiderData (FreeMonoid Unit) R where
  W s := ModuleCat.of R (WebSpace R s.length)
  bare a := Finsupp.single ((rainbow a.length).cast (by
    rw [FreeMonoid.length_mul]; exact congrArg _ FreeMonoid.length_reverse.symm)) 1
  join a b := Finsupp.linearCombination R fun m₁ => Finsupp.linearCombination R fun m₂ =>
    Finsupp.single ((m₁.join m₂).cast (FreeMonoid.length_mul a b).symm) 1
  rotate a b := castLin R (by simp only [FreeMonoid.length_mul, add_comm]) ∘ₗ
    rotateLin R _ b.length
  stitch a b := stitchLin R δ a.length b.length ∘ₗ castLin R (by
    simp only [FreeMonoid.length_mul]
    exact congrArg (· + _) (congrArg _ FreeMonoid.length_reverse))

noncomputable def a1Web (δ : R) {s : FreeMonoid Unit} (w : SpiderTerm.Web (FreeMonoid Unit) s) :
    (a1Spider R δ).W s :=
  (a1Spider R δ).toSpiderData.compoundWeb (fun _ => PEmpty.elim) w

noncomputable abbrev temperleyLiebComp (δ : R) {a b c : FreeMonoid Unit}
    (x : (a1Spider R δ).W (a * b)) (y : (a1Spider R δ).W (star b * c)) :
    (a1Spider R δ).W (a * c) :=
  (a1Spider R δ).compose x y

namespace Spider.CrossinglessMatching

def SameClasp (ns : List ℕ) (i j : ℕ) : Prop :=
  ∃ l < ns.length, (ns.take l).sum ≤ i ∧ (ns.take l).sum ≤ j ∧
    i < (ns.take (l + 1)).sum ∧ j < (ns.take (l + 1)).sum

def IsClasped (ns : List ℕ) (m : CrossinglessMatching ns.sum) : Prop :=
  ∀ i : Fin ns.sum, ¬ SameClasp ns i (m.partner i)

def claspedWebSpace (ns : List ℕ) : Submodule R (WebSpace R ns.sum) :=
  Finsupp.supported R R {m | m.IsClasped ns}

abbrev ClaspedWebQuotient (ns : List ℕ) : Type _ :=
  WebSpace R ns.sum ⧸ Finsupp.supported R R {m : CrossinglessMatching ns.sum | ¬ m.IsClasped ns}

structure CutPath (J K : FreeMonoid Unit) (w : CrossinglessMatching (J * K).length) where
  crossed : FreeMonoid Unit
  inner : CrossinglessMatching (J * crossed).length
  outer : CrossinglessMatching (star crossed * K).length
  compose_eq (δ : ℤ) : temperleyLiebComp ℤ δ (Finsupp.single inner 1 : WebSpace ℤ _)
    (Finsupp.single outer 1 : WebSpace ℤ _) = Finsupp.single w 1

def CutPath.IsMinimal {J K : FreeMonoid Unit} {w : CrossinglessMatching (J * K).length}
    (c : CutPath J K w) : Prop :=
  ∀ c' : CutPath J K w, c.crossed.length ≤ c'.crossed.length

end Spider.CrossinglessMatching

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.SpecialLinear

noncomputable def glTwoDerivation : Matrix (Fin 2) (Fin 2) R →ₗ⁅R⁆
    Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) where
  toFun A := ∑ k, (∑ i, A i k • X i : MvPolynomial (Fin 2) R) • pderiv k
  map_add' A B := derivation_ext fun j => by
    fin_cases j <;>
      simp only [Matrix.add_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Derivation.add_apply, Derivation.smul_apply, pderiv_X, Pi.single_eq_same,
        Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, add_zero, zero_add] <;>
      module
  map_smul' c A := derivation_ext fun j => by
    fin_cases j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Derivation.add_apply, Derivation.smul_apply, pderiv_X, Pi.single_eq_same,
        Pi.single_eq_of_ne, mul_one, mul_zero, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, add_zero, zero_add, RingHom.id_apply, smul_add, smul_zero] <;>
      module
  map_lie' {A B} := derivation_ext fun j => by
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Derivation.add_apply, Derivation.smul_apply, pderiv_X, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, lie_add, add_lie, Derivation.commutator_apply]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        add_zero, zero_add, map_add, map_zero, Derivation.map_smul, pderiv_X, Pi.single_eq_same,
        ne_eq, not_false_eq_true, Pi.single_eq_of_ne, smul_zero, Algebra.mul_smul_comm, mul_one,
        mul_zero, smul_add, sub_zero, zero_sub, neg_add_rev, sub_self] <;>
      module

noncomputable def glTwoRep (n : ℕ) :
    Matrix (Fin 2) (Fin 2) R →ₗ⁅R⁆ Module.End R (homogeneousSubmodule (Fin 2) R n) where
  toFun A := (glTwoDerivation R A).toLinearMap.restrict fun p (hp : p.IsHomogeneous n) => by
    show (glTwoDerivation R A p).IsHomogeneous n
    have hl (k : Fin 2) : (∑ i, A i k • X i : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
      Submodule.sum_mem (homogeneousSubmodule (Fin 2) R 1) fun i _ =>
        Submodule.smul_mem _ _ (isHomogeneous_X R i)
    rcases n with _ | n
    · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      rw [hp]
      simpa only [glTwoDerivation, Fin.sum_univ_two, Fin.isValue, LieHom.coe_mk,
        Derivation.add_apply, derivation_C, add_zero] using isHomogeneous_zero ..
    · have e := ((hl 0).mul (hp.pderiv (i := 0))).add ((hl 1).mul (hp.pderiv (i := 1)))
      simp only [Nat.add_sub_cancel, Nat.add_comm 1 n] at e
      simpa only [glTwoDerivation, Fin.sum_univ_two, Fin.isValue, LieHom.coe_mk,
        Derivation.add_apply, Derivation.smul_apply, smul_eq_mul] using e
  map_add' A B := LinearMap.ext fun p => Subtype.ext <| by
    show glTwoDerivation R (A + B) p = glTwoDerivation R A p + glTwoDerivation R B p
    rw [map_add, Derivation.add_apply]
  map_smul' c A := LinearMap.ext fun p => Subtype.ext <| by
    show glTwoDerivation R (c • A) p = c • glTwoDerivation R A p
    rw [map_smul, Derivation.smul_apply]
  map_lie' {A B} := LinearMap.ext fun p => Subtype.ext <| by
    show glTwoDerivation R ⁅A, B⁆ p =
      glTwoDerivation R A (glTwoDerivation R B p) - glTwoDerivation R B (glTwoDerivation R A p)
    rw [LieHom.map_lie, Derivation.commutator_apply]

noncomputable def slTwoRep (n : ℕ) :
    sl (Fin 2) R →ₗ⁅R⁆ Module.End R (homogeneousSubmodule (Fin 2) R n) :=
  (glTwoRep R n).comp (sl (Fin 2) R).incl

noncomputable def slTwoContraction (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    LinearMap.BilinForm F (homogeneousSubmodule (Fin 2) F n) :=
  (∑ k ∈ Finset.range (n + 1), ((-1 : F) ^ (n - k) / n.choose k) •
    (LinearMap.mul F F).compl₁₂ (lcoeff F (Finsupp.single 0 k + Finsupp.single 1 (n - k)))
      (lcoeff F (Finsupp.single 0 (n - k) + Finsupp.single 1 k))).compl₁₂
    (homogeneousSubmodule (Fin 2) F n).subtype (homogeneousSubmodule (Fin 2) F n).subtype

end LieAlgebra.SpecialLinear

structure LieModule.GradedSelfDual (L M : Type*) [LieRing L] [LieAlgebra R L] [AddCommGroup M]
    [Module R M] [LieRingModule L M] [LieModule R L M] where
  even : LieSubmodule R L M
  odd : LieSubmodule R L M
  isCompl : IsCompl even odd
  form : LinearMap.BilinForm R M
  nondegenerate : form.Nondegenerate
  lie_invariant : form.lieInvariant L
  symm_even : ∀ v ∈ even, ∀ w ∈ even, form v w = form w v
  antisymm_odd : ∀ v ∈ odd, ∀ w ∈ odd, form v w = -form w v
  even_odd : ∀ v ∈ even, ∀ w ∈ odd, form v w = 0 ∧ form w v = 0
