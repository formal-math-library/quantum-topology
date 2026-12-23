import Canon.RingTheory.ZPlusRing.FrobeniusPerron
import Canon.CategoryTheory.Monoidal.TensorCategory.Semigroup
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt

noncomputable section

open scoped Matrix

universe w v u

/-- The metallic ratio `φ_m = (m + √(m² + 4)) / 2`, the unique positive root of `x² - mx - 1`.
See more: rowell-stong-wang-classification-mtc, §4, unnumbered (opening notation).
Catalogue: qt-def-metallic-ratio. -/
def Real.metallicRatio (m : ℤ) : ℝ := (m + √(m ^ 2 + 4)) / 2

/-- The ring `K(G, n) = ℤG ⊕ ℤX`: an element `a + sX` has `a ∈ ℤG` and `s ∈ ℤ`. With the product
below it extends the group ring of `G` by one element `X` with `gX = Xg = X` and
`X² = ∑ g + nX`; it is defined for every `G` and `n`.

See more: egno-tensor-categories p.340
Convention: the ring is defined for every finite group and every `n`, whether or not a near-group category has it as Grothendieck ring; for trivial `G` and `n = 0` it is the group ring of order two. -/
def GroupRingExt (G : Type*) (_n : ℕ) := MonoidAlgebra ℤ G × ℤ

namespace GroupRingExt

variable {G : Type*} {n : ℕ}

/-- The component `a ∈ ℤG` of `a + sX`. -/
def grp (p : GroupRingExt G n) : MonoidAlgebra ℤ G := p.1

/-- The coefficient `s` of `X` in `a + sX`. -/
def x (p : GroupRingExt G n) : ℤ := p.2

/-- The element `a + sX`. -/
def mk (a : MonoidAlgebra ℤ G) (s : ℤ) : GroupRingExt G n := (a, s)

@[simp] theorem grp_mk (a : MonoidAlgebra ℤ G) (s : ℤ) : (mk a s : GroupRingExt G n).grp = a := rfl

@[simp] theorem x_mk (a : MonoidAlgebra ℤ G) (s : ℤ) : (mk a s : GroupRingExt G n).x = s := rfl

@[ext] theorem ext {p q : GroupRingExt G n} (h₁ : p.grp = q.grp) (h₂ : p.x = q.x) : p = q :=
  Prod.ext h₁ h₂

variable (G n)

/-- `ℤG ⊕ ℤX` is an abelian group componentwise. -/
instance : AddCommGroup (GroupRingExt G n) :=
  inferInstanceAs (AddCommGroup (MonoidAlgebra ℤ G × ℤ))

variable [Group G] [Fintype G]

/-- The unit `1 = e + 0X`. -/
instance : One (GroupRingExt G n) := ⟨mk 1 0⟩

/-- `(a + sX)(b + tX) = ab + st ∑g + (ε(a)t + sε(b) + nst)X`. -/
instance instMul : Mul (GroupRingExt G n) :=
  ⟨fun p q => mk (p.grp * q.grp + (p.x * q.x) • ∑ g, .single g 1)
    (MonoidAlgebra.lift ℤ ℤ G 1 p.grp * q.x + p.x * MonoidAlgebra.lift ℤ ℤ G 1 q.grp +
      n * p.x * q.x)⟩

variable {G n}
omit [Fintype G] in
@[simp] theorem add_grp (p q : GroupRingExt G n) : (p + q).grp = p.grp + q.grp := rfl
omit [Group G] [Fintype G] in
@[simp] theorem add_x (p q : GroupRingExt G n) : (p + q).x = p.x + q.x := rfl
omit [Fintype G] in
@[simp] theorem zero_grp : (0 : GroupRingExt G n).grp = 0 := rfl
omit [Group G] [Fintype G] in
@[simp] theorem zero_x : (0 : GroupRingExt G n).x = 0 := rfl
omit [Fintype G] in
@[simp] theorem smul_grp (k : ℤ) (p : GroupRingExt G n) : (k • p).grp = k • p.grp := rfl
omit [Group G] [Fintype G] in
@[simp] theorem smul_x (k : ℤ) (p : GroupRingExt G n) : (k • p).x = k • p.x := rfl
omit [Fintype G] in
@[simp] theorem one_grp : (1 : GroupRingExt G n).grp = 1 := rfl
omit [Fintype G] in
@[simp] theorem one_x : (1 : GroupRingExt G n).x = 0 := rfl
@[simp] theorem mul_grp (p q : GroupRingExt G n) :
    (p * q).grp = p.grp * q.grp + (p.x * q.x) • ∑ g, .single g 1 := rfl
@[simp] theorem mul_x (p q : GroupRingExt G n) : (p * q).x =
    MonoidAlgebra.lift ℤ ℤ G 1 p.grp * q.x + p.x * MonoidAlgebra.lift ℤ ℤ G 1 q.grp +
      n * p.x * q.x := rfl
variable (G n)

/-- `K(G, n)` is an associative unital ring. -/
instance : Ring (GroupRingExt G n) where
  __ := (inferInstance : AddCommGroup (GroupRingExt G n))
  mul := (· * ·)
  one := 1
  left_distrib p q r := by ext1 <;> simp only [mul_grp, mul_x, add_grp, add_x, map_add] <;>
    first | ring1 | (simp only [mul_add, add_smul]; abel)
  right_distrib p q r := by ext1 <;> simp only [mul_grp, mul_x, add_grp, add_x, map_add] <;>
    first | ring1 | (simp only [add_mul, add_smul]; abel)
  zero_mul p := by ext1 <;> simp
  mul_zero p := by ext1 <;> simp
  one_mul p := by ext1 <;> simp
  mul_one p := by ext1 <;> simp
  mul_assoc p q r := by
    have hl (a : MonoidAlgebra ℤ G) : a * ∑ g, .single g 1 =
        MonoidAlgebra.lift ℤ ℤ G 1 a • ∑ g : G, MonoidAlgebra.single g (1 : ℤ) := by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [add_mul, ha, hb, map_add, add_smul]
      | single g r =>
        simp only [Finset.mul_sum, Finset.smul_sum, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.lift_single, MonoidAlgebra.smul_single', MonoidHom.one_apply, mul_one,
          smul_eq_mul]
        exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
    have hr (a : MonoidAlgebra ℤ G) : (∑ g, .single g 1) * a =
        MonoidAlgebra.lift ℤ ℤ G 1 a • ∑ g : G, MonoidAlgebra.single g (1 : ℤ) := by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [mul_add, ha, hb, map_add, add_smul]
      | single g r =>
        simp only [Finset.sum_mul, Finset.smul_sum, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.lift_single, MonoidAlgebra.smul_single', MonoidHom.one_apply, mul_one,
          one_mul, smul_eq_mul]
        exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl
    ext1
    · simp only [mul_grp, mul_x, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hl, hr,
        mul_assoc, smul_smul]
      module
    · simp only [mul_x, mul_grp, map_add, map_mul, map_zsmul, map_sum, MonoidAlgebra.lift_single,
        MonoidHom.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ]
      ring

/-- The basis `{g}_{g ∈ G} ∪ {X}` of `K(G, n)`, indexed by `Option G` (`none ↦ X`). -/
def basis : Module.Basis (Option G) ℤ (GroupRingExt G n) := .ofEquivFun
  { toFun p o := o.elim p.x p.grp.coeff
    invFun f := mk (.ofCoeff (Finsupp.equivFunOnFinite.symm (f ∘ some))) (f none)
    map_add' p q := by funext o; cases o <;> simp
    map_smul' k p := by
      funext o; cases o <;> simp only [Option.elim, smul_x, smul_grp, MonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, Pi.smul_apply, RingHom.id_apply]
    left_inv p := GroupRingExt.ext (MonoidAlgebra.coeff_injective (by simp [Function.comp_def]))
      rfl
    right_inv f := by funext o; cases o <;> simp }

@[simp] theorem basis_repr (p : GroupRingExt G n) (o : Option G) :
    (basis G n).repr p o = o.elim p.x p.grp.coeff := rfl

end GroupRingExt

namespace FusionRing

variable (G : Type*) [Group G] [Fintype G] (n : ℕ)

/-- The fusion ring `K(G, n)`: basis `G ∪ {X}`, `gX = Xg = X`, `X² = ∑ g + nX`, `g* = g⁻¹`,
`X* = X`. For trivial `G` and `n = 0` the element `X` is invertible and the ring is `ℤ[ℤ/2]`. -/
def groupExt : FusionRing (Option G) (GroupRingExt G n) :=
  have hb (o : Option G) : GroupRingExt.basis G n o = o.elim (.mk 0 1) fun g => .mk (.single g 1) 0 :=
    (GroupRingExt.basis G n).repr.injective <| by
      classical
      ext o'; cases o <;> cases o' <;> simp [Finsupp.single_apply]
  have hXX : GroupRingExt.basis G n none * GroupRingExt.basis G n none =
      ∑ g, GroupRingExt.basis G n (some g) + (n : ℤ) • GroupRingExt.basis G n none :=
    (GroupRingExt.basis G n).repr.injective <| by
      classical
      rw [map_add, map_sum, map_zsmul]
      ext o; cases o <;> simp [hb, Finsupp.single_apply]
  have hZ : (GroupRingExt.basis G n).IsZPlusBasis := by
    intro i j k
    classical
    cases i <;> cases j <;> cases k <;> simp [hb, Finsupp.single_apply]
    (try split_ifs) <;> simp
  have h1 (o : Option G) : 0 ≤ (GroupRingExt.basis G n).repr 1 o := by
    classical
    cases o <;> simp [MonoidAlgebra.one_def, Finsupp.single_apply]
    (try split_ifs) <;> simp
  have hτ (p : GroupRingExt G n) : (ZPlusRing.mk _ hZ h1).tau p = p.grp.coeff 1 := by
    have : (ZPlusRing.mk _ hZ h1).tau = (GroupRingExt.basis G n).coord (some 1) := by
      refine (GroupRingExt.basis G n).ext fun o => ?_
      simp only [ZPlusRing.tau, Module.Basis.constr_basis, Module.Basis.coord_apply,
        Module.Basis.repr_self]
      classical
      rcases o with _ | g
      · simp [ZPlusRing.unitIndices, Set.indicator]
      rcases eq_or_ne g 1 with rfl | hg
      · simp [ZPlusRing.unitIndices, Set.indicator, MonoidAlgebra.one_def]
      · simp [ZPlusRing.unitIndices, Set.indicator, MonoidAlgebra.one_def, hg, hg.symm]
    rw [this, Module.Basis.coord_apply, GroupRingExt.basis_repr]; rfl
  { basis := GroupRingExt.basis G n
    isZPlusBasis := hZ
    repr_one_nonneg := h1
    dual := Option.map (·⁻¹)
    dual_involutive o := by cases o <;> simp
    dualMap_mul := by
      set b := GroupRingExt.basis G n
      set D := b.constr ℤ (b ∘ Option.map (·⁻¹))
      have hD (o : Option G) : D (b o) = b (o.map (·⁻¹)) := b.constr_basis ℤ _ o
      have hkey (i j : Option G) : D (b i * b j) = D (b j) * D (b i) := by
        rw [hD, hD]
        rcases i with _ | g <;> rcases j with _ | h
        · simp only [Option.map]
          rw [hXX, map_add, map_sum, map_zsmul, hD]
          simp only [hD, Option.map]
          congr 1; exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl
        · rw [show b none * b (some h) = b none by rw [hb, hb]; ext1 <;> simp, hD]
          simp only [Option.map]; rw [hb, hb]; ext1 <;> simp
        · rw [show b (some g) * b none = b none by rw [hb, hb]; ext1 <;> simp, hD]
          simp only [Option.map]; rw [hb, hb]; ext1 <;> simp
        · rw [show b (some g) * b (some h) = b (some (g * h)) by rw [hb, hb, hb]; ext1 <;> simp, hD]
          simp only [Option.map]; rw [hb, hb, hb]; ext1 <;> simp [mul_inv_rev]
      have key : (LinearMap.mul ℤ _).compr₂ D = (LinearMap.mul ℤ _).flip.compl₁₂ D D :=
        LinearMap.ext_basis b b fun i j => by simpa using hkey i j
      intro x y
      exact LinearMap.congr_fun₂ key x y
    tau_mul_dual o := by
      classical
      rw [hτ]; cases o <;> simp [hb, Finsupp.single_apply, MonoidAlgebra.coeff_sum]
    tau_mul_of_ne i j hij := by
      rw [hτ]
      rcases i with _ | g <;> rcases j with _ | h
      · exact absurd rfl hij
      · simp [hb]
      · simp [hb]
      · simp only [Option.map, ne_eq, Option.some.injEq] at hij
        classical
        simp [hb, mul_eq_one_iff_eq_inv, hij]
    finite_index := inferInstance
    isUnital := ⟨some 1, by rw [hb]; rfl⟩ }

/-- The Tambara–Yamagami fusion ring `TY_G = ℤG ⊕ ℤX`, `gX = Xg = X`, `X² = ∑_{g ∈ G} g`,
`X* = X`: the near-group fusion ring `K(G, 0)`.
See more: egno-tensor-categories, Example 4.10.5.
Catalogue: qt-def-tambara-yamagami-fusion-ring. -/
def tambaraYamagami : FusionRing (Option G) (GroupRingExt G 0) := groupExt G 0

/-- The generalized Yang–Lee fusion ring `YL_n`: basis `1, X`, `X² = 1 + nX`, `X* = X`; the
near-group fusion ring `K(1, n)` of the trivial group (`some () ↦ 1`, `none ↦ X`).
See more: egno-tensor-categories, §4.10, unnumbered, p. 79 prose.
Catalogue: qt-def-generalized-yang-lee-fusion-ring. -/
def yangLee : FusionRing (Option Unit) (GroupRingExt Unit n) := groupExt Unit n

end FusionRing

namespace ZPlusRing

variable {ι A : Type*} [Ring A] (R : ZPlusRing ι A) [Fintype ι]
  {L M : Type*} [Fintype L] [AddCommGroup M] [Module A M]

/-- A regular element of a based `A`-module `M` with `ℤ`-basis `{m_l}`: `v = ∑ v_l m_l ∈ M ⊗ ℝ`
(by its coordinates) with all `v_l > 0` and `bᵢ v = FPdim(bᵢ) v` for every `i`; the `v_l` are the
Frobenius–Perron dimensions of the basis elements `m_l`, determined up to a common positive scalar.
See more: egno-tensor-categories, Definition 3.4.5.
See more: eno-fusion-categories, p. 30, prose, unnumbered.
Catalogue: qt-def-frobenius-perron-dimensions-of-the-basis-elements-of-a-based. -/
def IsModuleRegularElement (m : Module.Basis L ℤ M) (v : L → ℝ) : Prop :=
  (∀ l, 0 < v l) ∧ ∀ i, (Matrix.of fun k l => (m.repr (R.basis i • m l) k : ℝ)) *ᵥ v =
    ZPlusRingB.FPdim R.basis (R.basis i) • v

end ZPlusRing

end
