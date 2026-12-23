import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke
import Canon.RingTheory.NilHecke.Affine
import Mathlib.Algebra.SkewMonoidAlgebra.Basic


noncomputable section

open MvPolynomial FreeAlgebra

namespace QuiverHecke

variable {k : Type*} [CommRing k] {I : Type*} {n : ℕ}

variable (k I n) in
def colouredPolynomial : NonUnitalSubalgebra k ((Fin n → I) → MvPolynomial (Fin n) k) :=
  NonUnitalAlgebra.adjoin k {f | ∃ ν, ∀ μ, μ ≠ ν → f μ = 0}

variable (k) in
def colouredIdem [DecidableEq I] (ν : Fin n → I) : (Fin n → I) → MvPolynomial (Fin n) k :=
  Pi.single ν 1

abbrev instMulSemiringActionColoured :
    MulSemiringAction (Equiv.Perm (Fin n)) ((Fin n → I) → MvPolynomial (Fin n) k) where
  smul w f μ := rename w (f (μ ∘ w))
  one_smul f := funext fun μ => rename_id_apply (f μ)
  mul_smul w v f := funext fun μ => (rename_rename (⇑v) (⇑w) (f (μ ∘ ⇑(w * v)))).symm
  smul_zero w := funext fun _ => map_zero (rename (R := k) w)
  smul_add w _ _ := funext fun _ => map_add (rename (R := k) w) _ _
  smul_one w := funext fun _ => map_one (rename (R := k) w)
  smul_mul w _ _ := funext fun _ => map_mul (rename (R := k) w) _ _

scoped[QuiverHecke.ColourAction] attribute [instance] QuiverHecke.instMulSemiringActionColoured

open scoped QuiverHecke.ColourAction in
variable (k I n) in
def smashProduct : NonUnitalSubring
    (SkewMonoidAlgebra ((Fin n → I) → MvPolynomial (Fin n) k) (Equiv.Perm (Fin n))) :=
  NonUnitalSubring.closure
    {a | ∃ w, ∃ f ∈ colouredPolynomial k I n, a = SkewMonoidAlgebra.single w f}

def truncation (Q : Matrix I I (MvPolynomial (Fin 2) k)) (n : ℕ) (ν ν' : Fin n → I) :
    Submodule k (Hull Q n ∅) :=
  LinearMap.range (LinearMap.mulLeft k (Hull.gen Q n ∅ (.idem ν)) ∘ₗ
    LinearMap.mulRight k (Hull.gen Q n ∅ (.idem ν')))

variable {Q : Matrix I I (MvPolynomial (Fin 2) k)} {ν ν' : Fin n → I}

def leftMul (g : (Fin n → I) → Gen I n) (a : truncation Q n ν ν') : Hull Q n ∅ :=
  Hull.gen Q n ∅ (g ν) * a

def dotRight (i : Fin n) (a : truncation Q n ν ν') : Hull Q n ∅ := a * Hull.gen Q n ∅ (.dot i ν')

def crossRight (i : Fin (n - 1)) (a : truncation Q n ν ν') : Hull Q n ∅ :=
  a * Hull.gen Q n ∅ (.cross i (ν' ∘ sw i))

structure Cat (Q : Matrix I I (MvPolynomial (Fin 2) k)) (n : ℕ) where
  seq : Fin n → I

instance : CategoryTheory.Category (Cat Q n) where
  Hom ν ν' := truncation Q n ν'.seq ν.seq
  id ν := ⟨Hull.gen Q n ∅ (.idem ν.seq), Hull.gen Q n ∅ (.idem ν.seq), by
    have h := RingQuot.mkAlgHom_rel k (s := fun a b => Rel Q a b ∨ a ∈ (∅ : Set _) ∧ b = 0)
      (Or.inl (Rel.idem ν.seq ν.seq)); rw [map_mul, if_pos rfl] at h
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    exact (congrArg (_ * ·) h).trans h⟩
  comp {_ Y _} f g := ⟨g.1 * f.1, by
    obtain ⟨_, b, rfl⟩ := f; obtain ⟨_, c, rfl⟩ := g
    exact ⟨c * Hull.gen Q n ∅ (.idem Y.seq) * (Hull.gen Q n ∅ (.idem Y.seq) * b), by simp only
      [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]⟩⟩
  id_comp {X _} f := Subtype.ext <| by
    show f.1 * Hull.gen Q n ∅ (.idem X.seq) = f.1
    obtain ⟨_, b, rfl⟩ := f
    have h := RingQuot.mkAlgHom_rel k (s := fun a b => Rel Q a b ∨ a ∈ (∅ : Set _) ∧ b = 0)
      (Or.inl (Rel.idem X.seq X.seq)); rw [map_mul, if_pos rfl] at h
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]
    exact congrArg (fun x => _ * (b * x)) h
  comp_id {_ Y} f := Subtype.ext <| by
    show Hull.gen Q n ∅ (.idem Y.seq) * f.1 = f.1
    obtain ⟨_, b, rfl⟩ := f
    have h := RingQuot.mkAlgHom_rel k (s := fun a b => Rel Q a b ∨ a ∈ (∅ : Set _) ∧ b = 0)
      (Or.inl (Rel.idem Y.seq Y.seq)); rw [map_mul, if_pos rfl] at h
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← mul_assoc]
    exact congrArg (· * b * _) h
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm

instance : CategoryTheory.Preadditive (Cat Q n) where
  homGroup X Y := inferInstanceAs (AddCommGroup (truncation Q n Y.seq X.seq))
  add_comp _ _ _ f f' g := Subtype.ext (mul_add g.1 f.1 f'.1)
  comp_add _ _ _ f g g' := Subtype.ext (add_mul g.1 g'.1 f.1)

instance : CategoryTheory.Linear k (Cat Q n) where
  homModule X Y := inferInstanceAs (Module k (truncation Q n Y.seq X.seq))
  smul_comp _ _ _ r f g := Subtype.ext (mul_smul_comm r g.1 f.1)
  comp_smul _ _ _ f r g := Subtype.ext (smul_mul_assoc r g.1 f.1)

structure MinimalWords (n : ℕ) where
  word : Equiv.Perm (Fin n) → List (Fin (n - 1))
  prod_eq (w : Equiv.Perm (Fin n)) : ((word w).map sw).prod = w
  minimal (w : Equiv.Perm (Fin n)) (l : List (Fin (n - 1))) :
    (l.map sw).prod = w → (word w).length ≤ l.length

variable (Q) in
def pbw (J : MinimalWords n) (p : Equiv.Perm (Fin n) × (Fin n → ℕ) × (Fin n → I)) : Hull Q n ∅ :=
  ((J.word p.1).foldr (fun i q => (Hull.gen Q n ∅ (.cross i q.2) * q.1, q.2 ∘ sw i))
    (Hull.gen Q n ∅ (.idem p.2.2), p.2.2)).1 *
      (List.ofFn fun a => Hull.gen Q n ∅ (.dot a p.2.2) ^ p.2.1 a).prod

def filtration (Q : Matrix I I (MvPolynomial (Fin 2) k)) (n d : ℕ) : Submodule k (Hull Q n ∅) :=
  Submodule.span k {y | ∃ l : List (Gen I n), l ≠ [] ∧
    l.countP (fun g => g matches .cross _ _) ≤ d ∧ y = (l.map (Hull.gen Q n ∅)).prod}

def bar (Q : Matrix I I (MvPolynomial (Fin 2) k)) : Matrix I I (MvPolynomial (Fin 2) k) :=
  fun i j => rename (Equiv.swap 0 1) (Q j i)

def IsHermitian (Q : Matrix I I (MvPolynomial (Fin 2) k)) : Prop := (∀ i, Q i i = 0) ∧ bar Q = Q

def toOpposite (Q : Matrix I I (MvPolynomial (Fin 2) k)) (n : ℕ) :
    FreeAlgebra k (Gen I n) →ₐ[k] (Hull Q n ∅)ᵐᵒᵖ :=
  FreeAlgebra.lift k fun
    | .idem ν => .op (Hull.gen Q n ∅ (.idem ν))
    | .dot a ν => .op (Hull.gen Q n ∅ (.dot a ν))
    | .cross i ν => .op (Hull.gen Q n ∅ (.cross i (ν ∘ sw i)))

variable (Q) in
def reversal (hQ : IsHermitian Q) (n : ℕ) : FreeAlgebra k (Gen I n) →ₐ[k] Hull Q n ∅ :=
  FreeAlgebra.lift k fun
    | .idem ν => Hull.gen Q n ∅ (.idem (ν ∘ Fin.rev))
    | .dot a ν => Hull.gen Q n ∅ (.dot a.rev (ν ∘ Fin.rev))
    | .cross i ν => -Hull.gen Q n ∅ (.cross i.rev (ν ∘ Fin.rev))

/-- The elements `e_1, …, e_n` of the quiver Hecke algebra `H_n(Q)` for two colours `s ≠ t` and
`n = m_st + 2` strands, `m_st = -a_st`. For `i = 0, …, n - 1` let the strand number `i`, counted
from `0`, have the colour `t` and every other strand the colour `s`. The nil affine Hecke algebra
of rank `i` acts on the strands to the left of it and the one of rank `n - 1 - i` on the strands to
the right, and `e_{i+1}` is the product of their idempotents `± b_i` and `± b_{n-1-i}`, where
`b_m = T_{w[1,m]} X_1^{m-1} X_2^{m-2} ⋯ X_{m-1}`.

The source writes `b_m` without a sign. From its relation `τ_i x_i - x_{i+1} τ_i = -1` for two
strands of one colour it follows that the square of `b_m` is `(-1)^{m(m-1)/2} b_m`, so that the
idempotent is `(-1)^{m(m-1)/2} b_m`, and this is the element taken here.

See more: rouquier-2-kac-moody p.27, rouquier-2-kac-moody p.21
Convention: by the relation `T_i X_i - X_{i+1} T_i = -1` on p. 21 the square of the source's `b_m` is `(-1)^{m(m-1)/2} b_m`; the idempotent it means is this multiple of `b_m`, with a sign that it leaves out. `Q` is any matrix (there `Q_ss = 0`, and then `e_i` is idempotent); strands are counted from `0`. -/
def rankTwoIdempotent (Q : Matrix I I (MvPolynomial (Fin 2) k)) (C : Matrix I I ℤ) {s t : I}
    (hst : s ≠ t) (hn : n = (-C s t).toNat + 2) (i : Fin n) : Hull Q n ∅ :=
  let μ : Fin n → I := fun a => if a = i then t else s
  let g := Hull.gen Q n ∅
  let blk : ℕ → ℕ → Hull Q n ∅ := fun o m => match m with
    | 0 => 1
    | m + 1 => (-1) ^ (m * (m + 1) / 2) * FreeAlgebra.lift k (Sum.elim
        (fun a : Fin (m + 1) => if h : o + a.1 < n then g (.dot ⟨o + a.1, h⟩ μ) else 0)
        (fun j : Fin m => if h : o + j.1 < n - 1 then g (.cross ⟨o + j.1, h⟩ μ) else 0))
        (_root_.NilAffineHecke.bElement k m)
  blk 0 i.1 * blk (i.1 + 1) (n - 1 - i.1) * g (.idem μ)

end QuiverHecke
