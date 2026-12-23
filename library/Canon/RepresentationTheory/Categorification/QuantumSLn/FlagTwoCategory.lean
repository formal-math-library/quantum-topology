import Canon.RepresentationTheory.Categorification.QuantumSLn.FlagCohomology
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

open MvPolynomial CategoryTheory
open scoped TensorProduct

noncomputable section

namespace NStepFlag

variable {r : ℕ}

/-- The cohomological degree `2α` of the variable `X (j, α - 1) = x(k)_{j,α}`.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
def cohomWeight (v : Fin (r + 1) × ℕ) : ℤ := 2 * (v.2 + 1)

/-- The degree-`d` part of `H_k`: classes of weighted-homogeneous polynomials of degree `d`.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
def cohomDeg {m : ℕ} (k : DimSeq m) (d : ℤ) : AddSubgroup (Cohomology k) :=
  (weightedHomogeneousSubmodule ℚ cohomWeight d).toAddSubgroup.map
    (Ideal.Quotient.mk (relations k)).toAddMonoidHom

/-- The degree-`d` part of `H^i_k`: for a tensor product, spanned by `a ⊗ b`, `deg a + deg b = d`.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
def iteratedDeg (k : DimSeq r) :
    (i : QuantumGroup.SignedSequence (Fin r)) → ℤ → AddSubgroup (iterated k i).1
  | [], d => cohomDeg k d
  | [s], d => cohomDeg (plusSeq ((if s.1 = 1 then some k else signedStep s (some k)).getD
      emptySeq) s.2) d
  | s :: s' :: t, d =>
    letI := (twoStep s (signedAction (s' :: t) k)).2.2.toAlgebra
    letI := (iterated k (s' :: t)).2.1.toAlgebra
    AddSubgroup.closure {x | ∃ (a : (twoStep s (signedAction (s' :: t) k)).1)
      (b : (iterated k (s' :: t)).1) (p : ℤ), a ∈ cohomDeg (plusSeq ((if s.1 = 1 then
        signedAction (s' :: t) k else signedStep s (signedAction (s' :: t) k)).getD emptySeq)
          s.2) p ∧ b ∈ iteratedDeg k (s' :: t) (d - p) ∧
      a ⊗ₜ[RingOf (signedAction (s' :: t) k)] b = x}

/-- `f : H^i_k → H^{i'}_k` is a bimodule map: it commutes with both ring actions.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
def IsBimodHom (k : DimSeq r) {i i' : QuantumGroup.SignedSequence (Fin r)}
    (f : (iterated k i).1 →+ (iterated k i').1) : Prop :=
  (∀ (a : MvPolynomial (Fin (r + 1) × ℕ) ℚ) x, f ((iterated k i).2.1 (Ideal.Quotient.mk _ a) * x) =
    (iterated k i').2.1 (Ideal.Quotient.mk _ a) * f x) ∧
  ∀ (b : Cohomology k) x, f ((iterated k i).2.2 b * x) = (iterated k i').2.2 b * f x

/-- The 2-morphisms `H^i_k{t} → H^{i'}_k{t'}`: degree-preserving bimodule maps, an element of
degree `d` in `H^i_k` having degree `d + t` in `H^i_k{t}`.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
def twoMorphisms (k : DimSeq r) (i i' : QuantumGroup.SignedSequence (Fin r)) (t t' : ℤ) :
    AddSubgroup ((iterated k i).1 →+ (iterated k i').1) where
  carrier := {f | IsBimodHom k f ∧
    ∀ e x, x ∈ iteratedDeg k i (e - t) → f x ∈ iteratedDeg k i' (e - t')}
  add_mem' {f g} hf hg := ⟨⟨fun a x => by simp only [AddMonoidHom.add_apply, hf.1.1, hg.1.1,
    mul_add], fun b x => by simp only [AddMonoidHom.add_apply, hf.1.2, hg.1.2, mul_add]⟩,
    fun e x hx => add_mem (hf.2 e x hx) (hg.2 e x hx)⟩
  zero_mem' := ⟨⟨fun a x => (mul_zero _).symm, fun b x => (mul_zero _).symm⟩,
    fun e x _ => zero_mem _⟩
  neg_mem' {f} hf := ⟨⟨fun a x => by simp only [AddMonoidHom.neg_apply, hf.1.1, mul_neg],
    fun b x => by simp only [AddMonoidHom.neg_apply, hf.1.2, mul_neg]⟩,
    fun e x hx => neg_mem (hf.2 e x hx)⟩

/-- The objects `H_k` of `Flag_N`: dimension sequences `0 = k₀ ≤ ⋯ ≤ k_n = N`.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
abbrev Flag.Obj (r N : ℕ) : Type := {k : DimSeq r // IsValid k ∧ k (Fin.last (r + 1)) = N}

/-- The generating 1-morphisms `H^j_k{t} : H_k → H_{k'}`: a signed sequence with `j k = k'` and
a shift `t`.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
def Flag.Gen {N : ℕ} (k k' : Flag.Obj r N) : Type :=
  {p : QuantumGroup.SignedSequence (Fin r) × ℤ // signedAction p.1 k.1 = some k'.1}

/-- Generating 1-morphisms and degree-preserving bimodule maps form a category.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
instance Flag.Gen.category {N : ℕ} (k k' : Flag.Obj r N) : Category (Flag.Gen k k') where
  Hom p q := twoMorphisms k.1 p.1.1 q.1.1 p.1.2 q.1.2
  id _ := ⟨AddMonoidHom.id _, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ hx => hx⟩
  comp f g := ⟨g.1.comp f.1, ⟨fun a x => by simp only [AddMonoidHom.comp_apply, f.2.1.1, g.2.1.1],
    fun b x => by simp only [AddMonoidHom.comp_apply, f.2.1.2, g.2.1.2]⟩,
    fun e x hx => g.2.2 e _ (f.2.2 e x hx)⟩

/-- The 2-morphisms between generating 1-morphisms form abelian groups, bilinearly composed.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
instance Flag.Gen.preadditive {N : ℕ} (k k' : Flag.Obj r N) : Preadditive (Flag.Gen k k') where
  homGroup _ _ := AddSubgroup.toAddCommGroup _
  add_comp _ _ _ _ _ g := Subtype.ext (AddMonoidHom.ext fun _ => map_add g.1 _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)

/-- The constants `ℚ → H^i_k` of the left ring of `H^i_k`.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
def ratConst (k : DimSeq r) (i : QuantumGroup.SignedSequence (Fin r)) : ℚ →+* (iterated k i).1 :=
  ((iterated k i).2.1.comp (Ideal.Quotient.mk _)).comp C

/-- The 2-morphisms `H^i_k{t} → H^{i'}_k{t'}` form a `ℚ`-vector space, `c • f = c · f`.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
instance twoMorphisms.module (k : DimSeq r) (i i' : QuantumGroup.SignedSequence (Fin r))
    (t t' : ℤ) : Module ℚ (twoMorphisms k i i' t t') where
  smul c f := ⟨(AddMonoidHom.mulLeft (ratConst k i' c)).comp f.1,
    ⟨fun a x => show ratConst k i' c * f.1 _ = _ * (ratConst k i' c * f.1 x) by
      rw [f.2.1.1, mul_left_comm], fun b x => show ratConst k i' c * f.1 _ = _ by
      rw [f.2.1.2, mul_left_comm]; rfl⟩,
    fun e x hx => by
      have hcoh : ∀ {m : ℕ} (K : DimSeq m) (φ : ℚ →+* Cohomology K) {d : ℤ} {y : Cohomology K},
          y ∈ cohomDeg K d → φ c * y ∈ cohomDeg K d := by
        rintro m K φ d _ ⟨p, hp, rfl⟩
        refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
        change Ideal.Quotient.mk _ (c • p) = φ c * Ideal.Quotient.mk _ p
        rw [← C_mul', map_mul]
        exact congrArg (· * _)
          (RingHom.congr_fun (RingHom.ext_rat ((Ideal.Quotient.mk _).comp C) φ) c)
      have hit : ∀ (j : QuantumGroup.SignedSequence (Fin r)) {d : ℤ} {y : (iterated k j).1},
          y ∈ iteratedDeg k j d → ratConst k j c * y ∈ iteratedDeg k j d
        | [], _, _, hy => hcoh k (ratConst k []) hy
        | [s], _, _, hy => hcoh _ (ratConst k [s]) hy
        | s :: s' :: t, d, y, hy => by
          let _ := (twoStep s (signedAction (s' :: t) k)).2.2.toAlgebra
          let _ := (iterated k (s' :: t)).2.1.toAlgebra
          refine (AddSubgroup.closure_le (K := (iteratedDeg k (s :: s' :: t) d).comap
            (AddMonoidHom.mulLeft (ratConst k (s :: s' :: t) c)))).2 ?_ hy
          rintro _ ⟨a, b, p, ha, hb, rfl⟩
          refine AddSubgroup.subset_closure ⟨_, b, p, hcoh _
            (((twoStep s (signedAction (s' :: t) k)).2.1.comp (Ideal.Quotient.mk _)).comp C) ha,
            hb, ?_⟩
          exact ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
            (congrArg _ (one_mul b))).symm
      exact hit i' (f.2.2 e x hx)⟩
  one_smul f := Subtype.ext (AddMonoidHom.ext fun x =>
    show ratConst k i' 1 * f.1 x = f.1 x by rw [map_one, one_mul])
  mul_smul a b f := Subtype.ext (AddMonoidHom.ext fun x =>
    show ratConst k i' (a * b) * f.1 x = ratConst k i' a * (ratConst k i' b * f.1 x) by
      rw [map_mul, mul_assoc])
  smul_zero a := Subtype.ext (AddMonoidHom.ext fun x => mul_zero (ratConst k i' a))
  smul_add a f g := Subtype.ext (AddMonoidHom.ext fun x => mul_add (ratConst k i' a) _ _)
  add_smul a b f := Subtype.ext (AddMonoidHom.ext fun x =>
    show ratConst k i' (a + b) * f.1 x = ratConst k i' a * f.1 x + ratConst k i' b * f.1 x by
      rw [map_add, add_mul])
  zero_smul f := Subtype.ext (AddMonoidHom.ext fun x =>
    show ratConst k i' 0 * f.1 x = 0 by rw [map_zero, zero_mul])

/-- Composition of 2-morphisms of `Flag_N` is `ℚ`-bilinear: `Flag.Gen k k'` is `ℚ`-linear.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
instance Flag.Gen.linear {N : ℕ} (k k' : Flag.Obj r N) : Linear ℚ (Flag.Gen k k') where
  homModule p q := twoMorphisms.module k.1 p.1.1 q.1.1 p.1.2 q.1.2
  smul_comp _ _ _ c f g := Subtype.ext (AddMonoidHom.ext fun x => g.2.1.1 (C c) (f.1 x))
  comp_smul _ _ _ _ _ _ := rfl

/-- The hom-category `Flag_N(k, k')`: the idempotent completion (Karoubi envelope) of the finite
direct sums of the `H^j_k{t}`.
See more: Khovanov–Lauda III, Definition 5.6.
Catalogue: qt-def-the-additive-k-linear-2-category-flagn. -/
abbrev Flag.Hom {N : ℕ} (k k' : Flag.Obj r N) := Idempotents.Karoubi (Mat_ (Flag.Gen k k'))

open scoped Classical in
/-- `Γ_N` on objects: `λ ↦ H_k` for the dimension sequence with `λ = λ(k)`, else `0` (`none`).
See more: Khovanov–Lauda III, §6.1, unnumbered (opening paragraphs and eq. 6.1).
Catalogue: qt-con-the-2-functor-n-on-objects-and-generating-1-morphisms-of-u. -/
def gammaObj (N : ℕ) (μ : Fin r → ℤ) : Option (Flag.Obj r N) :=
  if h : ∃ k : Flag.Obj r N, weight k.1 = μ then some h.choose else none

/-- The shift of `Γ_N(E_s 1_{λ(k)})`: `1 + k_i - k_{i+1}` for `s = +i`, `1 + k_{i-1} - k_i` for
`s = -i`. The source has the term `k_{i-1}` in the first shift instead of the second. With its
shifts the images of `E_i E_{i+1}` and `E_{i+1} E_i` are two degrees apart, and then no map between
them but zero has the degree one of the crossing (6.8). The total shift of `F_i E_i` and of
`E_i F_i` is `1 + k_{i-1} - k_{i+1}` either way, as in (6.2)–(6.5). A shift `{t}` raises degrees by
`t`, as in `twoMorphisms`; the source's formula before (6.1) lowers them, but then the cup (6.2)
would not have the degree `1 + λ_i`.
See more: Khovanov–Lauda III, §6.1, unnumbered (opening paragraphs and eq. 6.1).
Catalogue: qt-con-the-2-functor-n-on-objects-and-generating-1-morphisms-of-u. -/
def letterShift (s : ℤˣ × Fin r) (k : DimSeq r) : ℤ :=
  if s.1 = 1 then 1 + (k s.2.succ.castSucc : ℤ) - k s.2.succ.succ
  else 1 + (k s.2.castSucc.castSucc : ℤ) - k s.2.succ.castSucc

/-- The total shift of `Γ_N(E_i 1_{λ(k)})`: each letter's shift at the sequence it acts on.
See more: Khovanov–Lauda III, §6.1, unnumbered (opening paragraphs and eq. 6.1).
Catalogue: qt-con-the-2-functor-n-on-objects-and-generating-1-morphisms-of-u. -/
def wordShift (k : DimSeq r) : QuantumGroup.SignedSequence (Fin r) → ℤ
  | [] => 0
  | s :: t => wordShift k t + letterShift s ((signedAction t k).getD emptySeq)

/-- `Γ_N(E_i 1_λ{t})` for a signed sequence `i`, in `Flag_N(k, k')`: `H^i_k{t + shift}` if
`i k = k'`, the last letter acting first; the zero object (empty sum) otherwise.
See more: Khovanov–Lauda III, §6.1, unnumbered (opening paragraphs and eq. 6.1).
Catalogue: qt-con-the-2-functor-n-on-objects-and-generating-1-morphisms-of-u. -/
def gammaOne {N : ℕ} (k k' : Flag.Obj r N) (i : QuantumGroup.SignedSequence (Fin r)) (t : ℤ) :
    Mat_ (Flag.Gen k k') :=
  if h : signedAction i k.1 = some k'.1 then
    { ι := Unit, X := fun _ => ⟨(i, t + wordShift k.1 i), h⟩ }
  else { ι := Empty, X := Empty.elim }

/-- The composite of a cup: `F_i E_i 1_λ` (`cw`, middle `+ik`) or `E_i F_i 1_λ` (middle `-ik`).
`cw = true` selects the (6.2)/(6.4) cup and cap on `F_i E_i 1_λ`, of degree `1 + λ_i`: KL III's
counter-clockwise pair (Corollary 5.5; text after (6.5)). `cw = false` selects the (6.3)/(6.5)
pair on `E_i F_i 1_λ`, of degree `1 - λ_i`, KL III's clockwise pair.
See more: Khovanov–Lauda III, Definition 6.1.
Catalogue: qt-def-images-under-of-the-biadjointness-cup-and-cap-2-morphisms-of. -/
def cupWord (i : Fin r) (cw : Bool) : QuantumGroup.SignedSequence (Fin r) :=
  bif cw then [(-1, i), (1, i)] else [(1, i), (-1, i)]

/-- The block of the cup's `x(k)`: `i` (`cw`) or `i + 1`; Lean's `i.castSucc`, `i.succ`.
`cw = true` is KL III's counter-clockwise cup (6.2), of degree `1 + λ_i`.
See more: Khovanov–Lauda III, Definition 6.1.
Catalogue: qt-def-images-under-of-the-biadjointness-cup-and-cap-2-morphisms-of. -/
def cupBlock (i : Fin r) (cw : Bool) : Fin (r + 1) := bif cw then i.castSucc else i.succ

/-- `Γ(cup)(1) = ∑_{f=0}^{m} (-1)^{m-f} ξ_i^f ⊗ x(k)_{b,m-f}`, `b` the cup's block, `m` its size.
`cw = true`: KL III's counter-clockwise cup (6.2), degree `1 + λ_i`; `false`: clockwise (6.3).
See more: Khovanov–Lauda III, Definition 6.1.
Catalogue: qt-def-images-under-of-the-biadjointness-cup-and-cap-2-morphisms-of. -/
def cupElement (k : DimSeq r) (i : Fin r) (cw : Bool) : (iterated k (cupWord i cw)).1 :=
  ∑ f ∈ Finset.range (blockSize k (cupBlock i cw) + 1),
    (-1 : ℤ) ^ (blockSize k (cupBlock i cw) - f) •
    strandDiagram k (cupWord i cw) [(f, 1), (0, X (cupBlock i cw, blockSize k (cupBlock i cw) - f,
      false))]

/-- The image of the cup, the map `H_k → H^{cupWord}_k`, `b ↦ b · Γ(cup)(1)`. It has degree
`1 + λ_i` for `cw = true` (KL III's counter-clockwise cup (6.2)) and `1 - λ_i` for `cw = false`
(the clockwise cup (6.3)), Corollary 5.5.
See more: Khovanov–Lauda III, Definition 6.1.
Catalogue: qt-def-images-under-of-the-biadjointness-cup-and-cap-2-morphisms-of. -/
def cup (k : DimSeq r) (i : Fin r) (cw : Bool) : Cohomology k →+ (iterated k (cupWord i cw)).1 :=
  (AddMonoidHom.mulRight (cupElement k i cw)).comp (iterated k (cupWord i cw)).2.2.toAddMonoidHom

/-- The cap's exponent `a + 1 + k_i - k_{i+1}` (`cw`) or `a + 1 + k_{i-1} - k_i`.
`cw = true` is KL III's counter-clockwise cap (6.4), of degree `1 + λ_i`.
See more: Khovanov–Lauda III, Definition 6.1.
Catalogue: qt-def-images-under-of-the-biadjointness-cup-and-cap-2-morphisms-of. -/
def capExponent (k : DimSeq r) (i : Fin r) (cw : Bool) (a : ℕ) : ℤ :=
  a + 1 + bif cw then (k i.succ.castSucc : ℤ) - k i.succ.succ
    else (k i.castSucc.castSucc : ℤ) - k i.succ.castSucc

/-- `Γ(cap)(ξ^{α₁} ⊗ ξ^{α₂})`, `a = α₁ + α₂`: `(-1)^e x̄(k)_{b,e}`, `e = capExponent`, `b = i + 1`
(`cw`) or `i`; `0` for `e < 0`. `cw = true`: KL III's counter-clockwise cap (6.4), degree
`1 + λ_i`; `cw = false`: the clockwise cap (6.5), degree `1 - λ_i`.
See more: Khovanov–Lauda III, Definition 6.1.
Catalogue: qt-def-images-under-of-the-biadjointness-cup-and-cap-2-morphisms-of. -/
def capValue (k : DimSeq r) (i : Fin r) (cw : Bool) (a : ℕ) : Cohomology k :=
  if capExponent k i cw a < 0 then 0 else (-1 : ℤ) ^ (capExponent k i cw a).toNat •
    dualGen k (cupBlock i !cw) (capExponent k i cw a).toNat

/-- The image of the cap: a bimodule map `H^{cupWord}_k → H_k` with the values `capValue` on the
`ξ`-monomials (which span `H^{cupWord}_k` over `H_k`). `cw = true` is KL III's counter-clockwise
cap (6.4) on `F_i E_i 1_λ`, of degree `1 + λ_i`; `cw = false` the clockwise cap (6.5).
See more: Khovanov–Lauda III, Definition 6.1.
Catalogue: qt-def-images-under-of-the-biadjointness-cup-and-cap-2-morphisms-of. -/
structure CapImage (k : DimSeq r) (i : Fin r) (cw : Bool) where
  /-- The bimodule map. -/
  toHom : (iterated k (cupWord i cw)).1 →+ (iterated k []).1
  /-- `toHom` commutes with the left and right ring actions. -/
  isBimod : IsBimodHom k toHom
  /-- The values on the `ξ`-monomials `ξ^a ⊗ ξ^b`. -/
  apply_xi (a b : ℕ) :
    toHom (strandDiagram k (cupWord i cw) [(a, 1), (b, 1)]) = capValue k i cw (a + b)

/-- The image of the dot on the line of the letter `s`, multiplication by `ξ_i` on `H^s_k`: for
`s = +i` the upward dot (6.6) on `E_i 1_λ`, `H_{k^{+i}}`; for `s = -i` the downward dot (6.7) on
`F_i 1_{λ+i_X}`, `H^{-i}_k = H_{(-ik)^{+i}}` (the source's `H^{-i}_{+ik}` with `k` for `+ik`).
See more: Khovanov–Lauda III, Definition 6.2.
Catalogue: qt-def-images-under-of-the-dot-and-crossing-r-generators-of-u. -/
def dotImage (k : DimSeq r) (s : ℤˣ × Fin r) : (twoStep s (some k)).1 →+ (twoStep s (some k)).1 :=
  AddMonoidHom.mulLeft (letterXi s (some k))

/-- `Γ(crossing)(ξ_i^a ⊗ ξ_j^b) ∈ H^{(+j)(+i)}_k` (6.8), for the orientation `1 → 2 → ⋯ → n - 1` of
the Dynkin diagram (4.10): the divided difference for `i = j`;
`ξ_j^b ⊗ ξ_i^{a+1} - ξ_j^{b+1} ⊗ ξ_i^a` for `i = j + 1`, where the edge points from `j` to `i`;
`ξ_j^b ⊗ ξ_i^a` for `j = i + 1` and for distant `i, j`.
See more: Khovanov–Lauda III, Definition 6.2.
Catalogue: qt-def-images-under-of-the-dot-and-crossing-r-generators-of-u. -/
def crossingValue (k : DimSeq r) (i j : Fin r) (a b : ℕ) : (iterated k [(1, j), (1, i)]).1 :=
  let sd := fun p q : ℕ => strandDiagram k [(1, j), (1, i)] [(p, 1), (q, 1)]
  if i = j then
    ∑ f ∈ Finset.range a, sd (a + b - 1 - f) f - ∑ g ∈ Finset.range b, sd (a + b - 1 - g) g
  else if (j : ℕ) + 1 = i then sd b (a + 1) - sd (b + 1) a
  else sd b a

/-- The image of the upward crossing: a bimodule map `H^{(+i)(+j)}_k → H^{(+j)(+i)}_k` with the
values `crossingValue` on the `ξ`-monomials when `(+i)(+j) k` is defined (else its source is `0`).
There is exactly one.
See more: Khovanov–Lauda III, Definition 6.2.
Catalogue: qt-def-images-under-of-the-dot-and-crossing-r-generators-of-u. -/
structure CrossingImage (k : DimSeq r) (i j : Fin r) where
  /-- The bimodule map. -/
  toHom : (iterated k [(1, i), (1, j)]).1 →+ (iterated k [(1, j), (1, i)]).1
  /-- `toHom` commutes with the left and right ring actions. -/
  isBimod : IsBimodHom k toHom
  /-- The values on the `ξ`-monomials `ξ_i^a ⊗ ξ_j^b`, where the source is defined. -/
  apply_xi (a b : ℕ) : (signedAction [(1, i), (1, j)] k).isSome →
    toHom (strandDiagram k [(1, i), (1, j)] [(a, 1), (b, 1)]) = crossingValue k i j a b

/-- `Γ(crossing)(ξ_i^a ⊗ ξ_j^b) ∈ H^{(-j)(-i)}_k` for the downward crossing (6.9) and the same
orientation: the negated divided difference
`∑_{f<b} ξ^{a+b-1-f} ⊗ ξ^f - ∑_{g<a} ξ^{a+b-1-g} ⊗ ξ^g` for `i = j`;
`ξ_j^{b+1} ⊗ ξ_i^a - ξ_j^b ⊗ ξ_i^{a+1}` for `j = i + 1`, where the edge points from `i` to `j`;
`ξ_j^b ⊗ ξ_i^a` for `i = j + 1` and for distant `i, j`.
See more: Khovanov–Lauda III, Definition 6.2.
Catalogue: qt-def-images-under-of-the-dot-and-crossing-r-generators-of-u. -/
def crossingValueDown (k : DimSeq r) (i j : Fin r) (a b : ℕ) :
    (iterated k [(-1, j), (-1, i)]).1 :=
  let sd := fun p q : ℕ => strandDiagram k [(-1, j), (-1, i)] [(p, 1), (q, 1)]
  if i = j then
    ∑ f ∈ Finset.range b, sd (a + b - 1 - f) f - ∑ g ∈ Finset.range a, sd (a + b - 1 - g) g
  else if (i : ℕ) + 1 = j then sd (b + 1) a - sd b (a + 1)
  else sd b a

/-- The image of the downward crossing: a bimodule map `H^{(-i)(-j)}_k → H^{(-j)(-i)}_k` with the
values `crossingValueDown` on the `ξ`-monomials when `(-i)(-j) k` is defined. There is exactly one.
See more: Khovanov–Lauda III, Definition 6.2.
Catalogue: qt-def-images-under-of-the-dot-and-crossing-r-generators-of-u. -/
structure CrossingImageDown (k : DimSeq r) (i j : Fin r) where
  /-- The bimodule map. -/
  toHom : (iterated k [(-1, i), (-1, j)]).1 →+ (iterated k [(-1, j), (-1, i)]).1
  /-- `toHom` commutes with the left and right ring actions. -/
  isBimod : IsBimodHom k toHom
  /-- The values on the `ξ`-monomials `ξ_i^a ⊗ ξ_j^b`, where the source is defined. -/
  apply_xi (a b : ℕ) : (signedAction [(-1, i), (-1, j)] k).isSome →
    toHom (strandDiagram k [(-1, i), (-1, j)] [(a, 1), (b, 1)]) = crossingValueDown k i j a b

end NStepFlag
