import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Basic
import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke.Lemmas
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs


noncomputable section

open CategoryTheory Bicategory TensorProduct QuiverHecke

namespace ModuleCat

universe u


section Ind

variable {A B : Type u} [Ring A] [Ring B] (f : A →+* B)

def indRel (M : ModuleCat.{u} A) : Submodule B (B ⊗[ℤ] M) :=
  Submodule.span B {t | ∃ (b : B) (a : A) (m : M), t = (b * f a) ⊗ₜ m - b ⊗ₜ (a • m)}

abbrev IndObj (M : ModuleCat.{u} A) : Type u := (B ⊗[ℤ] M) ⧸ indRel f M

def indMk (M : ModuleCat.{u} A) (b : B) (m : M) : IndObj f M :=
  Submodule.Quotient.mk (b ⊗ₜ m)

theorem indMk_smul (M : ModuleCat.{u} A) (b b' : B) (m : M) :
    b' • indMk f M b m = indMk f M (b' * b) m := by
  simp [indMk, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul']

theorem indMk_add (M : ModuleCat.{u} A) (b : B) (m m' : M) :
    indMk f M b (m + m') = indMk f M b m + indMk f M b m' := by
  simp only [indMk, TensorProduct.tmul_add, Submodule.Quotient.mk_add]

theorem indMk_balance (M : ModuleCat.{u} A) (b : B) (a : A) (m : M) :
    indMk f M (b * f a) m = indMk f M b (a • m) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨b, a, m, rfl⟩)

def indHomEquiv (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) :
    (ModuleCat.of B (IndObj f M) ⟶ N) ≃ (M ⟶ (ModuleCat.restrictScalars f).obj N) where
  toFun φ := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj N)
    { toFun := fun m => φ.hom (indMk f M 1 m)
      map_add' := fun m m' => by
        simp only [indMk, TensorProduct.tmul_add, Submodule.Quotient.mk_add, map_add]
        rfl
      map_smul' := fun a m => by
        show φ.hom (indMk f M 1 (a • m)) = f a • φ.hom (indMk f M 1 m)
        rw [← map_smul, indMk_smul, mul_one, ← indMk_balance, one_mul] }
  invFun ψ := ModuleCat.ofHom ((indRel f M).liftQ (AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton B (M →ₗ[ℤ] N) ψ.hom.toAddMonoidHom.toIntLinearMap)) (by
      rw [indRel, Submodule.span_le]
      rintro _ ⟨b, a, m, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, AlgebraTensorModule.lift_tmul,
        AlgebraTensorModule.lift_tmul]
      show (b * f a) • ψ.hom m - b • ψ.hom (a • m) = 0
      rw [map_smul, ModuleCat.restrictScalars.smul_def, mul_smul]
      exact sub_self _))
  left_inv φ := by
    ext : 1
    apply Submodule.linearMap_qext
    apply AlgebraTensorModule.ext
    intro b m
    show b • φ.hom (indMk f M 1 m) = φ.hom (indMk f M b m)
    rw [← map_smul, indMk_smul, mul_one]
  right_inv ψ := by
    ext m
    show (1 : B) • ψ.hom m = ψ.hom m
    rw [one_smul]

def ind : ModuleCat.{u} A ⥤ ModuleCat.{u} B :=
  Adjunction.leftAdjointOfEquiv (G := ModuleCat.restrictScalars f)
    (F_obj := fun M => ModuleCat.of B (IndObj f M)) (indHomEquiv f) fun _ _ _ _ _ => rfl

def indAdj : ind f ⊣ ModuleCat.restrictScalars f :=
  Adjunction.adjunctionOfEquivLeft _ _

theorem indHomEquiv_symm_indMk {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (ψ : M ⟶ (ModuleCat.restrictScalars f).obj N) (b : B) (m : M) :
    ((indHomEquiv f M N).symm ψ).hom (indMk f M b m) = b • ψ.hom m := rfl

theorem ind_map_indMk {M M' : ModuleCat.{u} A} (g : M ⟶ M') (b : B) (m : M) :
    ((ind f).map g).hom (indMk f M b m) = indMk f M' b (g.hom m) := by
  show b • indMk f M' 1 (g.hom m) = _
  rw [indMk_smul, mul_one]

theorem ind_hom_ext {M : ModuleCat.{u} A} {N : ModuleCat.{u} B} {φ ψ : (ind f).obj M ⟶ N}
    (h : ∀ m, φ.hom (indMk f M 1 m) = ψ.hom (indMk f M 1 m)) : φ = ψ :=
  (indHomEquiv f M N).injective (by ext m; exact h m)

def indRightMulAux (c : B) (hc : ∀ a, f a * c = c * f a) (M : ModuleCat.{u} A) :
    M ⟶ (ModuleCat.restrictScalars f).obj ((ind f).obj M) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj ((ind f).obj M))
    { toFun := fun m => indMk f M c m
      map_add' := fun m m' => by
        simp only [indMk, TensorProduct.tmul_add, Submodule.Quotient.mk_add]
        rfl
      map_smul' := fun a m => by
        show indMk f M c (a • m) = f a • indMk f M c m
        rw [← indMk_balance, indMk_smul, hc] }

def indRightMul (c : B) (hc : ∀ a, f a * c = c * f a) : ind f ⟶ ind f where
  app M := (indHomEquiv f M _).symm (indRightMulAux f c hc M)
  naturality M M' g := ind_hom_ext f fun m => by
    show ((indHomEquiv f M' _).symm (indRightMulAux f c hc M')).hom
        (((ind f).map g).hom (indMk f M 1 m)) =
      ((ind f).map g).hom (((indHomEquiv f M _).symm (indRightMulAux f c hc M)).hom
        (indMk f M 1 m))
    rw [ind_map_indMk, indHomEquiv_symm_indMk, indHomEquiv_symm_indMk, one_smul, one_smul]
    exact (ind_map_indMk f g c m).symm

theorem indRightMul_indMk (c : B) (hc : ∀ a, f a * c = c * f a) (M : ModuleCat.{u} A) (b : B)
    (m : M) : ((indRightMul f c hc).app M).hom (indMk f M b m) = indMk f M (b * c) m := by
  show b • indMk f M c m = _
  rw [indMk_smul]

section Two

variable {C' : Type u} [Ring C'] (g : B →+* C')

def ind2RightMulAux (c : C') (hc : ∀ a, g (f a) * c = c * g (f a)) (M : ModuleCat.{u} A) :
    M ⟶ (ModuleCat.restrictScalars f).obj
      ((ModuleCat.restrictScalars g).obj ((ind g).obj ((ind f).obj M))) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj
      ((ModuleCat.restrictScalars g).obj ((ind g).obj ((ind f).obj M))))
    { toFun := fun m => indMk g ((ind f).obj M) c (indMk f M 1 m)
      map_add' := fun m m' => by
        show indMk g ((ind f).obj M) c (indMk f M 1 (m + m')) =
          indMk g ((ind f).obj M) c (indMk f M 1 m) + indMk g ((ind f).obj M) c (indMk f M 1 m')
        rw [indMk_add]
        exact indMk_add g ((ind f).obj M) c _ _
      map_smul' := fun a m => by
        have h1 : indMk f M 1 (a • m) = f a • indMk f M 1 m := by
          rw [← indMk_balance, indMk_smul, one_mul, mul_one]
        show indMk g ((ind f).obj M) c (indMk f M 1 (a • m)) =
          g (f a) • indMk g ((ind f).obj M) c (indMk f M 1 m)
        calc indMk g ((ind f).obj M) c (indMk f M 1 (a • m))
            = indMk g ((ind f).obj M) c (f a • (indMk f M 1 m : (ind f).obj M)) :=
              congrArg _ h1
          _ = indMk g ((ind f).obj M) (c * g (f a)) (indMk f M 1 m) :=
              (indMk_balance g ((ind f).obj M) c (f a) _).symm
          _ = g (f a) • indMk g ((ind f).obj M) c (indMk f M 1 m) := by
              rw [← hc]; exact (indMk_smul g _ c _ _).symm }

theorem ind2_hom_ext {M : ModuleCat.{u} A} {N : ModuleCat.{u} C'}
    {φ ψ : (ind g).obj ((ind f).obj M) ⟶ N}
    (h : ∀ m, φ.hom (indMk g _ 1 (indMk f M 1 m)) = ψ.hom (indMk g _ 1 (indMk f M 1 m))) :
    φ = ψ :=
  (indHomEquiv g _ N).injective ((indHomEquiv f M _).injective (by ext m; exact h m))

def ind2RightMulApp (c : C') (hc : ∀ a, g (f a) * c = c * g (f a)) (M : ModuleCat.{u} A) :
    (ind g).obj ((ind f).obj M) ⟶ (ind g).obj ((ind f).obj M) :=
  (indHomEquiv g _ _).symm ((indHomEquiv f M _).symm (ind2RightMulAux f g c hc M))

theorem ind2RightMulApp_spec (c : C') (hc : ∀ a, g (f a) * c = c * g (f a))
    (M : ModuleCat.{u} A) (m : M) :
    (ind2RightMulApp f g c hc M).hom (indMk g ((ind f).obj M) 1 (indMk f M 1 m)) =
      indMk g ((ind f).obj M) c (indMk f M 1 m) := by
  change (1 : C') • ((g 1) • (indMk g ((ind f).obj M) c (indMk f M 1 m) : IndObj g _)) = _
  rw [map_one, one_smul, one_smul]

def ind2RightMul (c : C') (hc : ∀ a, g (f a) * c = c * g (f a)) :
    ind f ⋙ ind g ⟶ ind f ⋙ ind g where
  app M := ind2RightMulApp f g c hc M
  naturality M M' h := ind2_hom_ext f g fun m => by
    change (ind2RightMulApp f g c hc M').hom (((ind g).map ((ind f).map h)).hom
        (indMk g ((ind f).obj M) 1 (indMk f M 1 m))) = ((ind g).map ((ind f).map h)).hom
        ((ind2RightMulApp f g c hc M).hom (indMk g ((ind f).obj M) 1 (indMk f M 1 m)))
    refine (congrArg (ind2RightMulApp f g c hc M').hom
      ((ind_map_indMk g ((ind f).map h) 1 _).trans (congrArg _ (ind_map_indMk f h 1 m)))).trans ?_
    refine (ind2RightMulApp_spec f g c hc M' (h.hom m)).trans ?_
    refine Eq.trans ?_ (congrArg ((ind g).map ((ind f).map h)).hom
      (ind2RightMulApp_spec f g c hc M m).symm)
    exact ((congrArg _ (ind_map_indMk f h 1 m)).symm.trans
      (ind_map_indMk g ((ind f).map h) c _).symm)

end Two

end Ind


end ModuleCat

namespace TwoKacMoody.Tilde

universe u

section NilHecke

variable (k : Type u) [CommRing k] (n : ℕ)

abbrev Par (i : ℕ) : Type u := NilAffineHecke.parabolic k n i

instance (i : ℕ) : Ring (Par k n i) := inferInstanceAs (Ring (NilAffineHecke.parabolic k n i))

def incl (i : ℕ) : Par k n i →+* Par k n (i + 1) :=
  (Subalgebra.inclusion (NilAffineHecke.parabolic_mono k n i)).toRingHom


theorem poly_X_mem (i : ℕ) (h : i < n) :
    NilAffineHecke.poly k n (MvPolynomial.X ⟨i, h⟩) ∈ NilAffineHecke.parabolic k n (i + 1) :=
  Algebra.subset_adjoin (Or.inr ⟨MvPolynomial.X ⟨i, h⟩, fun σ hσ => by
    rw [MvPolynomial.rename_X, hσ _ (show i < i + 1 by omega)], rfl⟩)


def xElt (i : ℕ) : NilAffineHecke.parabolic k n (i + 1) :=
  if h : i < n then ⟨_, poly_X_mem k n i h⟩ else 0


theorem xElt_comm (i : ℕ) (a : NilAffineHecke.parabolic k n i) :
    incl k n i a * xElt k n i = xElt k n i * incl k n i a := by
  unfold xElt
  split_ifs with h
  · exact Subtype.ext (NilAffineHecke.poly_X_commute k n i h a.2).eq
  · rw [mul_zero, zero_mul]


def xNat (i : ℕ) : ModuleCat.ind (incl k n i) ⟶ ModuleCat.ind (incl k n i) :=
  ModuleCat.indRightMul (incl k n i) (xElt k n i) (xElt_comm k n i)

def tauElt (i : ℕ) : Par k n (i + 1 + 1) :=
  ⟨NilAffineHecke.T k n i, Algebra.subset_adjoin (Or.inl ⟨i, show i < i + 1 + 1 - 1 by omega, rfl⟩)⟩


theorem tauElt_comm [IsDomain k] (i : ℕ) (a : Par k n i) :
    incl k n (i + 1) (incl k n i a) * tauElt k n i =
      tauElt k n i * incl k n (i + 1) (incl k n i a) :=
  Subtype.ext (NilAffineHecke.T_commute k n i a.2).eq


def tauNat [IsDomain k] (i : ℕ) :
    ModuleCat.ind (incl k n i) ⋙ ModuleCat.ind (incl k n (i + 1)) ⟶
      ModuleCat.ind (incl k n i) ⋙ ModuleCat.ind (incl k n (i + 1)) :=
  ModuleCat.ind2RightMul (incl k n i) (incl k n (i + 1)) (tauElt k n i) (tauElt_comm k n i)

end NilHecke

end TwoKacMoody.Tilde

namespace TwoKacMoody

universe u v

variable (k : Type*) [CommRing k]

def balancedRel (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B] (S : Set (A × B)) :
    Submodule k (A ⊗[k] B) :=
  Submodule.span k {t | ∃ p ∈ S, ∃ (x : A) (y : B), t = (x * p.1) ⊗ₜ y - x ⊗ₜ (p.2 * y)}

abbrev BalancedTensor (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (S : Set (A × B)) : Type _ := A ⊗[k] B ⧸ balancedRel k A B S


def BalancedTensor.tmul {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (S : Set (A × B)) (x : A) (y : B) : BalancedTensor k A B S :=
  (balancedRel k A B S).mkQ (TensorProduct.mk k A B x y)

theorem BalancedTensor.tmul_balance {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {S : Set (A × B)} {p : A × B} (hp : p ∈ S) (x : A) (y : B) :
    BalancedTensor.tmul k S (x * p.1) y = BalancedTensor.tmul k S x (p.2 * y) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨p, hp, x, y, rfl⟩)

def BalancedTensor.lmul {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (S : Set (A × B)) (a : A) : BalancedTensor k A B S →ₗ[k] BalancedTensor k A B S :=
  (balancedRel k A B S).mapQ (balancedRel k A B S)
    (TensorProduct.map (LinearMap.mulLeft k a) LinearMap.id) (Submodule.span_le.2 (by
      rintro _ ⟨p, hp, x, y, rfl⟩
      refine Submodule.subset_span ⟨p, hp, a * x, y, ?_⟩
      simp only [map_sub, TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
        mul_assoc]))

def BalancedTensor.rmul {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (S : Set (A × B)) (b : B) : BalancedTensor k A B S →ₗ[k] BalancedTensor k A B S :=
  (balancedRel k A B S).mapQ (balancedRel k A B S)
    (TensorProduct.map LinearMap.id (LinearMap.mulRight k b)) (Submodule.span_le.2 (by
      rintro _ ⟨p, hp, x, y, rfl⟩
      refine Submodule.subset_span ⟨p, hp, x, y * b, ?_⟩
      simp only [map_sub, TensorProduct.map_tmul, LinearMap.mulRight_apply, LinearMap.id_apply,
        mul_assoc]))


def shiftPairs (m n i : ℕ) (hm : i ≤ m) (hn : i ≤ n) :
    Set (NilAffineHecke k m × NilAffineHecke k n) :=
  Set.range (fun r : Fin i => (NilAffineHecke.poly k m (MvPolynomial.X ⟨r + (m - i), by omega⟩),
    NilAffineHecke.poly k n (MvPolynomial.X ⟨r + (n - i), by omega⟩))) ∪
  (fun j => (NilAffineHecke.T k m (j + (m - i)), NilAffineHecke.T k n (j + (n - i)))) ''
    Set.Iio (i - 1)

def boxPartitions (i : ℕ) (b : ℤ) : Set (Σ d, Nat.Partition d) :=
  {μ | 0 ≤ b ∧ μ.2.parts.card ≤ i ∧ ∀ p ∈ μ.2.parts, (p : ℤ) ≤ b}

def shiftedMonomial (n i : ℕ) (hn : i ≤ n) (μ : Σ d, Nat.Partition d) :
    MvPolynomial (Fin n) k :=
  MvPolynomial.rename (fun a : Fin i => (⟨a + (n - i), by omega⟩ : Fin n))
    (MvPolynomial.msymm (Fin i) k μ.2 * ∏ a : Fin i, MvPolynomial.X a ^ (i - 1 - (a : ℕ)))

def firstDescent (m : ℕ) (w : Equiv.Perm (Fin m)) : Option ℕ :=
  (List.range (m - 1)).find? fun j =>
    if h : j + 1 < m then decide (w ⟨j + 1, h⟩ < w ⟨j, by omega⟩) else false

def reducedWordAux (m : ℕ) : ℕ → Equiv.Perm (Fin m) → List ℕ
  | 0, _ => []
  | fuel + 1, w =>
    match firstDescent m w with
    | none => []
    | some j =>
      if h : j + 1 < m then
        reducedWordAux m fuel (w * Equiv.swap ⟨j, by omega⟩ ⟨j + 1, h⟩) ++ [j]
      else []

def reducedWord (m : ℕ) (w : Equiv.Perm (Fin m)) : List ℕ := reducedWordAux m (m * m) w

def permT (m : ℕ) (w : Equiv.Perm (Fin m)) : NilAffineHecke k m :=
  ((reducedWord m w).map (NilAffineHecke.T k m)).prod

/-- The permutations of `m` letters that are increasing on the first `a` letters. They are the
elements of least length of the left cosets `w S_a`, where `S_a` permutes the first `a` letters and
fixes the others. -/
def minLeftCosetReps (m a : ℕ) : Set (Equiv.Perm (Fin m)) :=
  {w | ∀ (j : ℕ) (h : j + 1 < m), j + 1 < a → w ⟨j, by omega⟩ < w ⟨j + 1, h⟩}

/-- The permutations whose inverse is increasing on the first `a` letters: the elements of least
length of the right cosets `S_a w`. -/
def minRightCosetReps (m a : ℕ) : Set (Equiv.Perm (Fin m)) :=
  {w | w⁻¹ ∈ minLeftCosetReps m a}

/-- The module `L(m, n, i, λ)`, for `i ≤ m`, `i ≤ n` and `r = m - n + λ ≤ 0`. It is the span, in the
tensor product of the nil affine Hecke algebras of rank `m` and of rank `n` over the one of rank
`i`, of the elements
`T_w ⊗ m_μ(X_{n-i+1}, …, X_n) X_{n-i+1}^{i-1} X_{n-i+2}^{i-2} ⋯ X_{n-1} T_{w'}`.
Here `w` runs over the elements of least length of the cosets `w S_{m-i}` in `S_m`, `w'` over those
of the cosets `S_{n-i} w'` in `S_n`, and `m_μ` over the monomial symmetric polynomials of the
partitions `μ` with at most `i` parts, all of them at most `-r - i`. The algebra of rank `i` acts
through the last `i` strands on both sides.

See more: rouquier-2-kac-moody p.37
Convention: the coefficients are a commutative ring `k`, in the source the integers; for `r > 0`, where the source does not define it, the module is `0`. -/
def bimoduleL (m n i : ℕ) (l : ℤ) (hm : i ≤ m) (hn : i ≤ n) :
    Submodule k (BalancedTensor k _ _ (shiftPairs k m n i hm hn)) :=
  Submodule.span k {x | ∃ w ∈ minLeftCosetReps m (m - i), ∃ w' ∈ minRightCosetReps n (n - i),
    ∃ μ ∈ boxPartitions i (-((m : ℤ) - n + l) - i), x = BalancedTensor.tmul k _ (permT k m w)
      (NilAffineHecke.poly k n (shiftedMonomial k n i hn μ) * permT k n w')}

/-- The nil Hecke algebra of rank `d`, the subalgebra that the crossings of the first `d` strands
generate in the nil affine Hecke algebra of rank `m`. -/
def finiteNilHecke (m d : ℕ) : Subalgebra k (NilAffineHecke k m) :=
  Algebra.adjoin k (NilAffineHecke.T k m '' Set.Iio (d - 1))

/-- The module `L̄(m, n, i, λ)`: the span of the products of the elements of `L(m, n, i, λ)` with
the elements of the nil Hecke algebra of rank `m - i`, which acts from the right on the first
factor of the tensor product, and with those of the nil Hecke algebra of rank `n - i`, which acts
from the left on the second factor.

See more: rouquier-2-kac-moody p.37
Convention: the coefficients are a commutative ring `k`, in the source the integers; for `m - n + λ > 0`, where the source does not define it, the module is `0`. -/
def bimoduleLBar (m n i : ℕ) (l : ℤ) (hm : i ≤ m) (hn : i ≤ n) :
    Submodule k (BalancedTensor k _ _ (shiftPairs k m n i hm hn)) :=
  Submodule.span k {x | ∃ w ∈ minLeftCosetReps m (m - i), ∃ w' ∈ minRightCosetReps n (n - i),
    ∃ μ ∈ boxPartitions i (-((m : ℤ) - n + l) - i),
    ∃ a ∈ finiteNilHecke k m (m - i), ∃ b ∈ finiteNilHecke k n (n - i),
      x = BalancedTensor.tmul k _ (permT k m w * a)
        (b * (NilAffineHecke.poly k n (shiftedMonomial k n i hn μ) * permT k n w'))}

def relNilHecke (m a b : ℕ) : Subalgebra k (NilAffineHecke k m) :=
  Algebra.adjoin k ({x | ∃ r : Fin m, a ≤ (r : ℕ) + 1 ∧ (r : ℕ) + 1 ≤ b ∧
    x = NilAffineHecke.poly k m (MvPolynomial.X r)} ∪
      NilAffineHecke.T k m '' {j | a ≤ j + 1 ∧ j + 2 ≤ b})

def relT (m a b : ℕ) (ha : 1 ≤ a) (j : ℕ) : relNilHecke k m a b :=
  if h : a + j + 1 ≤ b then
    ⟨NilAffineHecke.T k m (j + (a - 1)),
      Algebra.subset_adjoin (Or.inr ⟨j + (a - 1), ⟨by omega, by omega⟩, rfl⟩)⟩
  else 1

def relPermT (m a b : ℕ) (ha : 1 ≤ a) (w : Equiv.Perm (Fin (b + 1 - a))) :
    relNilHecke k m a b :=
  ((reducedWord (b + 1 - a) w).map (relT k m a b ha)).prod

def relShiftedMonomial (m a b i : ℕ) (ha : 1 ≤ a) (hb : b ≤ m) (hi : i + a ≤ b + 1)
    (μ : Σ d, Nat.Partition d) : relNilHecke k m a b :=
  ⟨NilAffineHecke.poly k m (MvPolynomial.rename
      (fun c : Fin i => (⟨c + (b - i), by have := c.2; omega⟩ : Fin m))
      (MvPolynomial.msymm (Fin i) k μ.2 * ∏ c : Fin i, MvPolynomial.X c ^ (i - 1 - (c : ℕ)))), by
    rw [NilAffineHecke.poly_eq_ev]
    generalize MvPolynomial.msymm (Fin i) k μ.2 *
      ∏ c : Fin i, MvPolynomial.X c ^ (i - 1 - (c : ℕ)) = p
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.rename_C, MvPolynomial.algHom_C]
      exact Subalgebra.algebraMap_mem _ r
    | add p q hp hq => rw [map_add, map_add, Subalgebra.coe_add]; exact add_mem hp hq
    | mul_X p c hp =>
      have := c.2
      rw [map_mul, map_mul, Subalgebra.coe_mul, MvPolynomial.rename_X]
      refine mul_mem hp ?_
      rw [← NilAffineHecke.poly_eq_ev]
      exact Algebra.subset_adjoin (Or.inl ⟨⟨c + (b - i), by omega⟩,
        show a ≤ (c : ℕ) + (b - i) + 1 by omega, show (c : ℕ) + (b - i) + 1 ≤ b by omega, rfl⟩)⟩

def relShiftPairs (m n a b a' b' i : ℕ) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : b ≤ m)
    (hb' : b' ≤ n) (hi : i + a ≤ b + 1)
    (hi' : i + a' ≤ b' + 1) : Set (relNilHecke k m a b × relNilHecke k n a' b') :=
  Set.range (fun r : Fin i =>
    ((⟨NilAffineHecke.poly k m (MvPolynomial.X ⟨r + (b - i), by have := r.2; omega⟩),
        Algebra.subset_adjoin (Or.inl ⟨_, by have := r.2; simp only; omega,
          by have := r.2; simp only; omega, rfl⟩)⟩ : relNilHecke k m a b),
      (⟨NilAffineHecke.poly k n (MvPolynomial.X ⟨r + (b' - i), by have := r.2; omega⟩),
        Algebra.subset_adjoin (Or.inl ⟨_, by have := r.2; simp only; omega,
          by have := r.2; simp only; omega, rfl⟩)⟩ : relNilHecke k n a' b'))) ∪
  (fun j : Set.Iio (i - 1) =>
    ((⟨NilAffineHecke.T k m (j + (b - i)), Algebra.subset_adjoin
        (Or.inr ⟨_, ⟨by have := j.2; simp only [Set.mem_Iio] at this; omega,
          by have := j.2; simp only [Set.mem_Iio] at this; omega⟩, rfl⟩)⟩ :
            relNilHecke k m a b),
      (⟨NilAffineHecke.T k n (j + (b' - i)), Algebra.subset_adjoin
        (Or.inr ⟨_, ⟨by have := j.2; simp only [Set.mem_Iio] at this; omega,
          by have := j.2; simp only [Set.mem_Iio] at this; omega⟩, rfl⟩)⟩ :
            relNilHecke k n a' b'))) '' Set.univ

/-- The module `L([a, b], [a', b'], i, λ)`. It is defined as `L(m, n, i, λ)` is, with the strands
`a, …, b` in place of the `m` strands and the strands `a', …, b'` in place of the `n` strands. So
`r` is `(b + 1 - a) - (b' + 1 - a') + λ`, the permutations `w` are those of `[a, b]` that have the
least length in their coset by the permutations of `[a, b - i]`, and likewise for `w'`, and the
algebra of rank `i` acts through the last `i` strands of both intervals.

See more: rouquier-2-kac-moody p.37
Convention: as for `L(m, n, i, λ)`, `k` is any commutative ring and the module is `0` for `r > 0`; the interval may be empty, `b = a - 1`; a permutation of `[a, b]` is written as one of `b + 1 - a` letters. -/
def relBimoduleL (m n a b a' b' i : ℕ) (l : ℤ) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : b ≤ m)
    (hb' : b' ≤ n) (hi : i + a ≤ b + 1) (hi' : i + a' ≤ b' + 1) :
    Submodule k (BalancedTensor k _ _ (relShiftPairs k m n a b a' b' i ha ha' hb hb' hi hi')) :=
  Submodule.span k {x | ∃ w ∈ minLeftCosetReps (b + 1 - a) (b + 1 - a - i),
    ∃ w' ∈ minRightCosetReps (b' + 1 - a') (b' + 1 - a' - i),
    ∃ μ ∈ boxPartitions i (-(((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l) - i),
      x = BalancedTensor.tmul k _ (relPermT k m a b ha w)
        (relShiftedMonomial k n a' b' i ha' hb' hi' μ * relPermT k n a' b' ha' w')}

def relFiniteNilHecke (m a c : ℕ) : Subalgebra k (NilAffineHecke k m) :=
  Algebra.adjoin k (NilAffineHecke.T k m '' {j | a ≤ j + 1 ∧ j + 2 ≤ c})

/-- The module `L̄([a, b], [a', b'], i, λ)`: the span of the products of the elements of
`L([a, b], [a', b'], i, λ)` with the elements of the nil Hecke algebra of the strands
`a, …, b - i`, from the right on the first factor, and with those of the nil Hecke algebra of the
strands `a', …, b' - i`, from the left on the second factor.

See more: rouquier-2-kac-moody p.37
Convention: as for `L([a, b], [a', b'], i, λ)`. -/
def relBimoduleLBar (m n a b a' b' i : ℕ) (l : ℤ) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : b ≤ m)
    (hb' : b' ≤ n) (hi : i + a ≤ b + 1) (hi' : i + a' ≤ b' + 1) :
    Submodule k (BalancedTensor k _ _ (relShiftPairs k m n a b a' b' i ha ha' hb hb' hi hi')) :=
  Submodule.span k {x | ∃ w ∈ minLeftCosetReps (b + 1 - a) (b + 1 - a - i),
    ∃ w' ∈ minRightCosetReps (b' + 1 - a') (b' + 1 - a' - i),
    ∃ μ ∈ boxPartitions i (-(((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l) - i),
    ∃ c : relNilHecke k m a b, (c : NilAffineHecke k m) ∈ relFiniteNilHecke k m a (b - i) ∧
    ∃ e : relNilHecke k n a' b', (e : NilAffineHecke k n) ∈ relFiniteNilHecke k n a' (b' - i) ∧
      x = BalancedTensor.tmul k _ (relPermT k m a b ha w * c)
        (e * (relShiftedMonomial k n a' b' i ha' hb' hi' μ * relPermT k n a' b' ha' w'))}


def BalancedTensor.map {A B A' B' : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B'] {S : Set (A × B)} {S' : Set (A' × B')}
    (f : A →ₐ[k] A') (g : B →ₐ[k] B') (h : ∀ p ∈ S, (f p.1, g p.2) ∈ S') :
    BalancedTensor k A B S →ₗ[k] BalancedTensor k A' B' S' :=
  (balancedRel k A B S).mapQ _ (TensorProduct.map f.toLinearMap g.toLinearMap)
    (Submodule.span_le.2 fun t ht => by
      obtain ⟨p, hp, x, y, rfl⟩ := ht
      refine Submodule.subset_span ⟨_, h p hp, f x, g y, ?_⟩
      simp only [map_sub, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_mul])

theorem BalancedTensor.map_tmul {A B A' B' : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B'] {S : Set (A × B)} {S' : Set (A' × B')}
    (f : A →ₐ[k] A') (g : B →ₐ[k] B') (h : ∀ p ∈ S, (f p.1, g p.2) ∈ S') (x : A) (y : B) :
    BalancedTensor.map k f g h (BalancedTensor.tmul k S x y) =
      BalancedTensor.tmul k S' (f x) (g y) := rfl

theorem relShiftPairs_val (m n i : ℕ) (hm : i ≤ m) (hn : i ≤ n) :
    ∀ p ∈ relShiftPairs k m n 1 m 1 n i le_rfl le_rfl le_rfl le_rfl (by omega) (by omega),
      ((relNilHecke k m 1 m).val p.1, (relNilHecke k n 1 n).val p.2) ∈
        shiftPairs k m n i hm hn := by
  rintro _ (⟨r, rfl⟩ | ⟨j, -, rfl⟩)
  · exact Or.inl ⟨r, rfl⟩
  · exact Or.inr ⟨j, j.2, rfl⟩

theorem relPermT_one (m : ℕ) (w : Equiv.Perm (Fin m)) :
    ((relPermT k m 1 m le_rfl w : relNilHecke k m 1 m) : NilAffineHecke k m) = permT k m w := by
  rw [relPermT, permT, ← Subalgebra.val_apply, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, relT, Subalgebra.val_apply]
  split_ifs with h
  · rfl
  · rw [OneMemClass.coe_one, NilAffineHecke.T, dif_neg (by omega)]


abbrev BimoduleLDual (m n i : ℕ) (l : ℤ) (hm : i ≤ m) (hn : i ≤ n) : Type _ :=
  Module.Dual k (bimoduleL k n m i (-l) hn hm)


theorem finiteNilHecke_commute_X {m d : ℕ} {a : NilAffineHecke k m}
    (ha : a ∈ finiteNilHecke k m d) (r : Fin m) (hr : d ≤ r) :
    Commute a (NilAffineHecke.poly k m (MvPolynomial.X r)) := by
  have key : finiteNilHecke k m d ≤
      Subalgebra.centralizer k {NilAffineHecke.poly k m (MvPolynomial.X r)} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    have hj : j < d - 1 := hj
    rw [NilAffineHecke.poly_eq_ev, NilAffineHecke.ev_X]
    exact (NilAffineHecke.T_dot_commute k m j (by omega) r (by omega) (by omega)).eq.symm
  exact ((Subalgebra.mem_centralizer_iff k).1 (key ha) _ rfl).symm

theorem finiteNilHecke_commute_T {m d : ℕ} {a : NilAffineHecke k m}
    (ha : a ∈ finiteNilHecke k m d) (j : ℕ) (hj : d ≤ j) :
    Commute a (NilAffineHecke.T k m j) := by
  by_cases hjm : j < m - 1
  swap
  · rw [NilAffineHecke.T, dif_neg hjm]; exact Commute.one_right a
  have key : finiteNilHecke k m d ≤ Subalgebra.centralizer k {NilAffineHecke.T k m j} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j', hj', rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    have hj' : j' < d - 1 := hj'
    rw [NilAffineHecke.T, NilAffineHecke.T, dif_pos hjm, dif_pos (show j' < m - 1 by omega)]
    simpa [Hull.gen] using NilAffineHecke.hull_rel k m (Rel.far ⟨j, hjm⟩ ⟨j', by omega⟩
      (fun _ => ()) (Or.inr (show j' + 1 < j by omega)))
  exact ((Subalgebra.mem_centralizer_iff k).1 (key ha) _ rfl).symm

theorem finiteNilHecke_commute_shiftPairs {m n i : ℕ} {hm : i ≤ m} {hn : i ≤ n}
    {p : NilAffineHecke k m × NilAffineHecke k n} (hp : p ∈ shiftPairs k m n i hm hn) :
    (∀ a ∈ finiteNilHecke k m (m - i), Commute a p.1) ∧
      ∀ b ∈ finiteNilHecke k n (n - i), Commute b p.2 := by
  rcases hp with ⟨r, rfl⟩ | ⟨j, -, rfl⟩
  · exact ⟨fun a ha => finiteNilHecke_commute_X k ha _ (by simp),
      fun b hb => finiteNilHecke_commute_X k hb _ (by simp)⟩
  · exact ⟨fun a ha => finiteNilHecke_commute_T k ha _ (by omega),
      fun b hb => finiteNilHecke_commute_T k hb _ (by omega)⟩

def rightMulOp (A : Type*) [Ring A] [Algebra k A] : Aᵐᵒᵖ →ₐ[k] Module.End k A :=
  AlgHom.ofLinearMap ((LinearMap.mul k A).flip ∘ₗ
      (MulOpposite.opLinearEquiv k).symm.toLinearMap)
    (LinearMap.ext fun x => by simp)
    (fun a b => LinearMap.ext fun x => by simp [mul_assoc])

def BalancedTensor.descAlgHom {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {S : Set (A × B)} {R' : Type*} [Semiring R'] [Algebra k R']
    (ρ : R' →ₐ[k] Module.End k (A ⊗[k] B))
    (h : ∀ s, balancedRel k A B S ≤ (balancedRel k A B S).comap (ρ s)) :
    R' →ₐ[k] Module.End k (BalancedTensor k A B S) :=
  AlgHom.ofLinearMap
    { toFun s := (balancedRel k A B S).mapQ _ (ρ s) (h s)
      map_add' s t := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
      map_smul' c s := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp) }
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp))
    (fun s t => Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp))


abbrev LBarRing (m n i : ℕ) : Type _ :=
  (finiteNilHecke k m (m - i))ᵐᵒᵖ ⊗[k] finiteNilHecke k n (n - i)

def shiftTensorActionAux (m n : ℕ) (d e : ℕ) :
    (finiteNilHecke k m d)ᵐᵒᵖ ⊗[k] finiteNilHecke k n e →ₐ[k]
      Module.End k (NilAffineHecke k m ⊗[k] NilAffineHecke k n) :=
  Algebra.TensorProduct.lift
    ((Module.End.rTensorAlgHom k _ _).comp
      ((rightMulOp k (NilAffineHecke k m)).comp (AlgHom.op (finiteNilHecke k m d).val)))
    ((Module.End.lTensorAlgHom k _ _).comp
      ((Algebra.lmul k (NilAffineHecke k n)).comp (finiteNilHecke k n e).val))
    (fun a b => by
      change LinearMap.rTensor _ _ ∘ₗ LinearMap.lTensor _ _ =
        LinearMap.lTensor _ _ ∘ₗ LinearMap.rTensor _ _
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor])


theorem shiftTensorActionAux_tmul (m n d e : ℕ) (a : finiteNilHecke k m d)
    (b : finiteNilHecke k n e) (x : NilAffineHecke k m) (y : NilAffineHecke k n) :
    shiftTensorActionAux k m n d e (MulOpposite.op a ⊗ₜ b) (x ⊗ₜ y) = (x * a) ⊗ₜ (b * y) := by
  rw [shiftTensorActionAux, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply]
  rfl

theorem shiftTensorActionAux_le (m n i : ℕ) (hm : i ≤ m) (hn : i ≤ n)
    (s : (finiteNilHecke k m (m - i))ᵐᵒᵖ ⊗[k] finiteNilHecke k n (n - i)) :
    balancedRel k (NilAffineHecke k m) (NilAffineHecke k n) (shiftPairs k m n i hm hn) ≤
      (balancedRel k (NilAffineHecke k m) (NilAffineHecke k n) (shiftPairs k m n i hm hn)).comap
        (shiftTensorActionAux k m n (m - i) (n - i) s) := by
  induction s using TensorProduct.induction_on with
  | zero => intro x _; simp
  | add s t hs ht =>
    intro x hx
    have h1 := hs hx
    have h2 := ht hx
    rw [Submodule.mem_comap] at h1 h2 ⊢
    rw [map_add, LinearMap.add_apply]
    exact add_mem h1 h2
  | tmul a b =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, hp, x, y, rfl⟩
    obtain ⟨ha, hb⟩ := finiteNilHecke_commute_shiftPairs k hp
    refine Submodule.subset_span ⟨p, hp, x * a.unop, b * y, ?_⟩
    rw [← MulOpposite.op_unop a, map_sub, shiftTensorActionAux_tmul, shiftTensorActionAux_tmul,
      MulOpposite.unop_op, mul_assoc x, ← (ha _ a.unop.2).eq, ← mul_assoc, ← mul_assoc,
      (hb _ b.2).eq, mul_assoc p.2]


def shiftTensorAction (m n i : ℕ) (hm : i ≤ m) (hn : i ≤ n) :
    LBarRing k m n i →ₐ[k] Module.End k
      (BalancedTensor k (NilAffineHecke k m) (NilAffineHecke k n) (shiftPairs k m n i hm hn)) :=
  BalancedTensor.descAlgHom k (A := NilAffineHecke k m) (B := NilAffineHecke k n)
    (S := shiftPairs k m n i hm hn)
    (shiftTensorActionAux k m n (m - i) (n - i))
    (by intro s; exact shiftTensorActionAux_le k m n i hm hn s)

instance (m n i : ℕ) (hm : i ≤ m) (hn : i ≤ n) :
    Module (LBarRing k m n i)
      (BalancedTensor k (NilAffineHecke k m) (NilAffineHecke k n) (shiftPairs k m n i hm hn)) :=
  Module.compHom _ (shiftTensorAction k m n i hm hn).toRingHom


theorem shiftTensorAction_tmul (m n i : ℕ) (hm : i ≤ m) (hn : i ≤ n)
    (a : finiteNilHecke k m (m - i)) (b : finiteNilHecke k n (n - i)) (x : NilAffineHecke k m)
    (y : NilAffineHecke k n) :
    shiftTensorAction k m n i hm hn (MulOpposite.op a ⊗ₜ b)
        (BalancedTensor.tmul k (shiftPairs k m n i hm hn) x y) =
      BalancedTensor.tmul k (shiftPairs k m n i hm hn) (x * a) (b * y) := by
  change Submodule.Quotient.mk (shiftTensorActionAux k m n _ _ _ (x ⊗ₜ y)) = _
  rw [shiftTensorActionAux_tmul]; rfl


def bimoduleLBarSub (m n i : ℕ) (l : ℤ) (hm : i ≤ m) (hn : i ≤ n) :
    Submodule (LBarRing k m n i)
      (BalancedTensor k (NilAffineHecke k m) (NilAffineHecke k n) (shiftPairs k m n i hm hn)) where
  toAddSubmonoid := (bimoduleLBar k m n i l hm hn).toAddSubmonoid
  smul_mem' s x hx := by
    change x ∈ bimoduleLBar k m n i l hm hn at hx
    change shiftTensorAction k m n i hm hn s x ∈ bimoduleLBar k m n i l hm hn
    induction s using TensorProduct.induction_on with
    | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
    | add s t hs ht => rw [map_add, LinearMap.add_apply]; exact add_mem hs ht
    | tmul a b =>
      rw [← MulOpposite.op_unop a]
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w, hw, w', hw', μ, hμ, a', ha', b', hb', rfl⟩ := hx
        rw [shiftTensorAction_tmul]
        exact Submodule.subset_span ⟨w, hw, w', hw', μ, hμ, a' * a.unop, mul_mem ha' a.unop.2,
          b * b', mul_mem b.2 hb', by rw [mul_assoc, mul_assoc]⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

def dualTargetAction (m n i : ℕ) :
    LBarRing k n m i →ₐ[k]
      Module.End k (finiteNilHecke k m (m - i) ⊗[k] finiteNilHecke k n (n - i)) :=
  Algebra.TensorProduct.lift
    ((Module.End.lTensorAlgHom k _ _).comp (rightMulOp k (finiteNilHecke k n (n - i))))
    ((Module.End.rTensorAlgHom k _ _).comp (Algebra.lmul k (finiteNilHecke k m (m - i))))
    (fun a b => by
      change LinearMap.lTensor _ _ ∘ₗ LinearMap.rTensor _ _ =
        LinearMap.rTensor _ _ ∘ₗ LinearMap.lTensor _ _
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor])

instance (m n i : ℕ) :
    Module (LBarRing k n m i) (finiteNilHecke k m (m - i) ⊗[k] finiteNilHecke k n (n - i)) :=
  Module.compHom _ (dualTargetAction k m n i).toRingHom

abbrev BimoduleLBarDual (m n i : ℕ) (l : ℤ) (hm : i ≤ m) (hn : i ≤ n) : Type _ :=
  bimoduleLBarSub k n m i (-l) hn hm →ₗ[LBarRing k n m i]
    finiteNilHecke k m (m - i) ⊗[k] finiteNilHecke k n (n - i)

variable (n : ℕ)

abbrev parabolicInclusion {i j : ℕ} (h : i ≤ j) :
    NilAffineHecke.parabolic k n i →ₐ[k] NilAffineHecke.parabolic k n j :=
  Subalgebra.inclusion (NilAffineHecke.parabolic_le k n h)

structure ParabolicForms (i : ℕ) (ι : Type*) [Fintype ι] where
  tr : NilAffineHecke.parabolic k n i →ₗ[k] NilAffineHecke.parabolic k n 0
  trSucc : NilAffineHecke.parabolic k n (i + 1) →ₗ[k] NilAffineHecke.parabolic k n 0
  b : ι → NilAffineHecke.parabolic k n i
  bDual : ι → NilAffineHecke.parabolic k n i
  b_dual : ∀ x, ∑ j, parabolicInclusion k n (Nat.zero_le i) (tr (x * bDual j)) * b j = x
  tr_mul_left : ∀ p x, tr (parabolicInclusion k n (Nat.zero_le i) p * x) = p * tr x
  trSucc_mul_right : ∀ y p,
    trSucc (y * parabolicInclusion k n (Nat.zero_le (i + 1)) p) = trSucc y * p
  casimir : ∑ j, bDual j * parabolicInclusion k n (Nat.zero_le i) (tr (b j)) = 1
  tr_comm : ∀ x y, tr (x * y) = tr (y * x)
  trSucc_comm : ∀ x y, trSucc (x * y) = trSucc (y * x)
  trSucc_dual : ∃ (N : ℕ) (c cDual : Fin N → NilAffineHecke.parabolic k n (i + 1)),
    ∀ y, ∑ j, parabolicInclusion k n (Nat.zero_le (i + 1)) (trSucc (y * cDual j)) * c j = y

def frobeniusCounit {i : ℕ} {ι : Type*} [Fintype ι] (P : ParabolicForms k n i ι) :
    NilAffineHecke.parabolic k n (i + 1) →ₗ[k] NilAffineHecke.parabolic k n i :=
  ∑ j, LinearMap.mulRight k (P.b j) ∘ₗ (parabolicInclusion k n (Nat.zero_le i)).toLinearMap ∘ₗ
    P.trSucc ∘ₗ LinearMap.mulRight k (parabolicInclusion k n (Nat.le_succ i) (P.bDual j))

abbrev ParabolicTensor (i : ℕ) : Type _ :=
  BalancedTensor k (NilAffineHecke.parabolic k n (i + 1)) (NilAffineHecke.parabolic k n (i + 1))
    {p | p.1 = p.2 ∧ (p.1 : NilAffineHecke k n) ∈ NilAffineHecke.parabolic k n i}

structure ParabolicFrobeniusData {i : ℕ} {ι : Type*} [Fintype ι] (P : ParabolicForms k n i ι)
    (κ : Type*) [Fintype κ] where
  a : κ → NilAffineHecke.parabolic k n (i + 1)
  aDual : κ → NilAffineHecke.parabolic k n (i + 1)
  a_dual : ∀ h, ∑ j, parabolicInclusion k n (Nat.le_succ i) (frobeniusCounit k n P (h * a j)) *
    aDual j = h
  a_dual' : ∀ h, ∑ j, a j * parabolicInclusion k n (Nat.le_succ i)
    (frobeniusCounit k n P (aDual j * h)) = h

def frobeniusUnit {i : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {P : ParabolicForms k n i ι}
    (F : ParabolicFrobeniusData k n P κ) :
    NilAffineHecke.parabolic k n (i + 1) →ₗ[k] ParabolicTensor k n i :=
  ∑ j, (balancedRel k (NilAffineHecke.parabolic k n (i + 1)) (NilAffineHecke.parabolic k n (i + 1))
    {p | p.1 = p.2 ∧ (p.1 : NilAffineHecke k n) ∈ NilAffineHecke.parabolic k n i}).mkQ ∘ₗ
    (TensorProduct.mk k (NilAffineHecke.parabolic k n (i + 1))
      (NilAffineHecke.parabolic k n (i + 1))).flip (F.aDual j) ∘ₗ LinearMap.mulRight k (F.a j)

def parabolicRes (i : ℕ) :
    ModuleCat.{v} (NilAffineHecke.parabolic k n (i + 1)) ⥤
      ModuleCat.{v} (NilAffineHecke.parabolic k n i) :=
  ModuleCat.restrictScalars
    (Subalgebra.inclusion (NilAffineHecke.parabolic_mono k n i)).toRingHom

/-- The number `(n + λ) / 2`, the `i` for which the algebra `H_{i,n}` belongs to the weight `λ`. -/
def tildeIndex (l : ℤ) : ℕ := (((n : ℤ) + l) / 2).toNat

/-- The category of weight `λ` of the `2`-representation `L̃(-n)` of `sl₂`. For
`λ ∈ {-n, -n + 2, …, n - 2, n}` it is the category of the free modules of finite rank over the
algebra `H_{i,n}` with `i = (n + λ) / 2`. For every other integer `λ` it is the category of the
modules that are zero.

See more: rouquier-2-kac-moody p.56
Convention: the coefficients are a commutative ring `k`, in the source the integers; the weights outside the list, which the source leaves out of the sum over `λ`, have the zero category. -/
def TildeWeight (l : ℤ) : Type _ :=
  ObjectProperty.FullSubcategory
    fun M : ModuleCat.{v} (NilAffineHecke.parabolic k n (tildeIndex n l)) =>
      Module.Free (NilAffineHecke.parabolic k n (tildeIndex n l)) M ∧
        Module.Finite (NilAffineHecke.parabolic k n (tildeIndex n l)) M ∧
          ((|l| ≤ n ∧ Even ((n : ℤ) + l)) ∨ Subsingleton M)
deriving Category, Preadditive

/-- The inclusion of the category of weight `λ` into the modules over the algebra `H_{i,n}`. -/
def TildeWeight.toModuleCat (l : ℤ) :
    TildeWeight.{v} k n l ⥤ ModuleCat.{v} (NilAffineHecke.parabolic k n (tildeIndex n l)) :=
  ObjectProperty.ι _

/-- The functors and the operators among the data of the action of `sl₂` on `L̃(-n)`: for every `i`
a left adjoint `ind i` of the restriction from `H_{i+1,n}` to `H_{i,n}`, an endomorphism `x i` of it,
and an endomorphism `tau i` of the composite of `ind i` and `ind (i + 1)`. These are the data alone.
Nothing is asked of `x` and `tau` here, so that both may be zero; the relations that tie them
together are `TildeAction.IsNilHecke`, and they hold for the operators of the source, `tildeAction`.
See more: Rouquier, *2-Kac–Moody algebras*, §5.2.3, p. 56.
Catalogue: qt-con-the-sl2-action-on-l-n-via-induction-and-restriction-functors. -/
structure TildeAction where
  /-- The functor `E` from the modules over `H_{i,n}` to those over `H_{i+1,n}`. -/
  ind (i : ℕ) : ModuleCat.{v} (NilAffineHecke.parabolic k n i) ⥤
    ModuleCat.{v} (NilAffineHecke.parabolic k n (i + 1))
  /-- The functor `E` is the left adjoint of the restriction `F`. -/
  adj (i : ℕ) : ind i ⊣ parabolicRes k n i
  /-- The endomorphism `x` of `E`. -/
  x (i : ℕ) : ind i ⟶ ind i
  /-- The endomorphism `τ` of `E²`. -/
  tau (i : ℕ) : ind i ⋙ ind (i + 1) ⟶ ind i ⋙ ind (i + 1)

namespace TildeAction

variable {k n} (A : TildeAction.{v} k n) (i : ℕ)

/-- The endomorphism `τ` of the first two of three functors `E` in a row. -/
def tauFirst :
    A.ind i ⋙ A.ind (i + 1) ⋙ A.ind (i + 1 + 1) ⟶ A.ind i ⋙ A.ind (i + 1) ⋙ A.ind (i + 1 + 1) :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (A.tau i) (A.ind (i + 1 + 1)) ≫
    (Functor.associator _ _ _).hom

/-- The endomorphism `τ` of the last two of three functors `E` in a row. -/
def tauLast :
    A.ind i ⋙ A.ind (i + 1) ⋙ A.ind (i + 1 + 1) ⟶ A.ind i ⋙ A.ind (i + 1) ⋙ A.ind (i + 1 + 1) :=
  Functor.whiskerLeft (A.ind i) (A.tau (i + 1))

/-- The operators `x` and `τ` satisfy the relations of the nil affine Hecke algebra, as they do in
every action of `sl₂`: `τ² = 0`, the braid relation, and `x τ - τ x = ±1` for `x` on either of the
two functors `E`. They are asked only among `H_{0,n}, …, H_{n,n}`, the algebras that belong to
`L̃(-n)`. The source asks more of an action, namely that the maps `ρ` between the composites of `E`
and `F` are invertible; this is no part of the present condition.
See more: Rouquier, *2-Kac–Moody algebras*, §5.2.3, p. 56.
Catalogue: qt-con-the-sl2-action-on-l-n-via-induction-and-restriction-functors. -/
structure IsNilHecke : Prop where
  tau_comp_tau {i : ℕ} : i + 1 < n → A.tau i ≫ A.tau i = 0
  braid {i : ℕ} : i + 2 < n →
    A.tauFirst i ≫ A.tauLast i ≫ A.tauFirst i = A.tauLast i ≫ A.tauFirst i ≫ A.tauLast i
  dot_last {i : ℕ} : i + 1 < n → Functor.whiskerLeft (A.ind i) (A.x (i + 1)) ≫ A.tau i -
    A.tau i ≫ Functor.whiskerRight (A.x i) (A.ind (i + 1)) = 𝟙 _
  dot_first {i : ℕ} : i + 1 < n → Functor.whiskerRight (A.x i) (A.ind (i + 1)) ≫ A.tau i -
    A.tau i ≫ Functor.whiskerLeft (A.ind i) (A.x (i + 1)) = -𝟙 _

end TildeAction

/-- The operators of the action of `sl₂` on `L̃(-n)`: `E` is induction, `x` is multiplication by
`X_{i+1}` from the right and `τ` is multiplication by `T_{i+1}` from the right.
See more: Rouquier, *2-Kac–Moody algebras*, §5.2.3, p. 56.
Catalogue: qt-con-the-sl2-action-on-l-n-via-induction-and-restriction-functors. -/
def tildeAction (k : Type u) [CommRing k] [IsDomain k] (n : ℕ) : TildeAction.{u} k n where
  ind i := ModuleCat.ind (Tilde.incl k n i)
  adj i := ModuleCat.indAdj (Tilde.incl k n i)
  x i := Tilde.xNat k n i
  tau i := Tilde.tauNat k n i

namespace SlTwo

variable {k} {𝒱 : Type*} [Category 𝒱] (E F : 𝒱 ⥤ 𝒱)

def powE : ℕ → 𝒱 ⥤ 𝒱
  | 0 => 𝟭 𝒱
  | m + 1 => powE m ⋙ E

def powF : ℕ → 𝒱 ⥤ 𝒱
  | 0 => 𝟭 𝒱
  | m + 1 => F ⋙ powF m

variable {E F}

def powAdj (adj : E ⊣ F) : (m : ℕ) → powE E m ⊣ powF F m
  | 0 => Adjunction.id
  | m + 1 => (powAdj adj m).comp adj

def powCounit (adj : E ⊣ F) (m : ℕ) : powF F m ⋙ powE E m ⟶ 𝟭 𝒱 := (powAdj adj m).counit

def powUnit (adj : E ⊣ F) (m : ℕ) : 𝟭 𝒱 ⟶ powE E m ⋙ powF F m := (powAdj adj m).unit

def sigma (adj : E ⊣ F) (τ : E ⋙ E ⟶ E ⋙ E) : F ⋙ E ⟶ E ⋙ F :=
  Functor.whiskerLeft (F ⋙ E) adj.unit ≫ Functor.whiskerRight (Functor.whiskerLeft F τ) F ≫
    Functor.whiskerRight adj.counit (E ⋙ F)

def sigmaPowOne (σ : F ⋙ E ⟶ E ⋙ F) : (m : ℕ) → F ⋙ powE E m ⟶ powE E m ⋙ F
  | 0 => 𝟙 F
  | m + 1 => Functor.whiskerRight (sigmaPowOne σ m) E ≫ Functor.whiskerLeft (powE E m) σ

def sigmaPow (σ : F ⋙ E ⟶ E ⋙ F) (m : ℕ) : (n : ℕ) → powF F n ⋙ powE E m ⟶ powE E m ⋙ powF F n
  | 0 => 𝟙 (powE E m)
  | n + 1 => Functor.whiskerLeft F (sigmaPow σ m n) ≫
      Functor.whiskerRight (sigmaPowOne σ m) (powF F n)

end SlTwo

end TwoKacMoody
