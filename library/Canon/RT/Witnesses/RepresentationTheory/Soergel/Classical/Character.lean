import Canon.RepresentationTheory.Soergel.Classical.Character
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Category.Grp.Preadditive

open LaurentPolynomial Polynomial

namespace RT.Witnesses.RepresentationTheory.Soergel.Classical.Character

/-- `A^α = ℚ[α^∨] ⊆ A^∅ = ℚ[α^∨, (α^∨)⁻¹]`. -/
noncomputable abbrev rootSubring : Subsemiring ℚ[T;T⁻¹] := (Polynomial.toLaurent (R := ℚ)).rangeS

/-- The support of `M`: `M(λ) = A^∅` for `λ ∈ {0, 1}`, else `0`. -/
noncomputable def supp (c : ℤ) : Submodule ℚ[T;T⁻¹] ℚ[T;T⁻¹] :=
  if c = 0 ∨ c = 1 then ⊤ else ⊥

/-- The modules `M(λ)`. -/
noncomputable abbrev objP1 (c : ℤ) : ModuleCat.{0} ℚ[T;T⁻¹] := ModuleCat.of _ (supp c)

/-- `M(λ, α) = {(f, g) | f, g ∈ A^α, f ≡ g mod α^∨}`. -/
noncomputable def subP1 (c : ℤ) : Submodule rootSubring (objP1 c × objP1 (c + 1)) where
  carrier := {p | ∃ a b : ℚ[X], toLaurent a = p.1.val ∧ toLaurent b = p.2.val ∧ X ∣ a - b}
  add_mem' := by
    rintro p q ⟨a, b, ha, hb, hab⟩ ⟨a', b', ha', hb', hab'⟩
    refine ⟨a + a', b + b', by simp [ha, ha'], by simp [hb, hb'], ?_⟩
    rw [add_sub_add_comm]
    exact dvd_add hab hab'
  zero_mem' := ⟨0, 0, by simp, by simp, by simp⟩
  smul_mem' := by
    rintro ⟨_, q, rfl⟩ p ⟨a, b, ha, hb, hab⟩
    refine ⟨q * a, q * b, ?_, ?_, ?_⟩
    · change toLaurent (q * a) = toLaurent q * p.1.val
      rw [map_mul, ha]
    · change toLaurent (q * b) = toLaurent q * p.2.val
      rw [map_mul, hb]
    · rw [← mul_sub]
      exact dvd_mul_of_dvd_right hab q

/-- The rank-one object `M` of `K(Ω)` (Andersen–Jantzen–Soergel, §9.2–9.3 / 16.2): `M(0) = M(1) =
A^∅`, `M(0, α) = {(f, g) ∈ A × A | f ≡ g mod α^∨}`. Catalogue: rt-con-graded-module-category-k. -/
noncomputable def ajsP1 :
    AJSObject.{0} ℤ Unit ℚ[T;T⁻¹] (fun _ ↦ rootSubring) (fun _ c ↦ c + 1) where
  obj := objP1
  sub c _ := subP1 c
  finite := (Set.toFinite ({0, 1} : Set ℤ)).subset fun c hc ↦ by
    by_contra h
    have h' : ¬ (c = 0 ∨ c = 1) := by simpa using h
    have hs : supp c = ⊥ := if_neg h'
    have hc' : Nontrivial (supp c) := hc
    rw [hs] at hc'
    exact not_nontrivial _ hc'
  fixed_le c _ h := absurd h (by omega)

theorem supp_zero : supp 0 = ⊤ := if_pos (Or.inl rfl)

theorem supp_one : supp 1 = ⊤ := if_pos (Or.inr rfl)

/-- `1 ∈ M(0)`. -/
noncomputable def oneZero : supp 0 := ⟨1, by rw [supp_zero]; trivial⟩

/-- `1 ∈ M(1)`. -/
noncomputable def oneOne : supp 1 := ⟨1, by rw [supp_one]; trivial⟩

/-- `M(0) = A^∅ ≠ 0`. -/
theorem nontrivial_ajsP1_obj_zero : Nontrivial (ajsP1.obj 0) := by
  refine ⟨⟨oneZero, 0, fun h ↦ ?_⟩⟩
  exact one_ne_zero (congrArg Subtype.val h)

/-- `(1, 1) ∈ M(0, α)`: the diagonal lies in `M(0, α)`. -/
theorem one_one_mem_ajsP1_sub :
    ((oneZero, oneOne) : ajsP1.obj 0 × ajsP1.obj (0 + 1)) ∈ ajsP1.sub 0 () :=
  ⟨1, 1, by simp [oneZero], by simp [oneOne], by simp⟩

/-- `(1, 0) ∉ M(0, α)`: `M(0, α)` is a proper congruence submodule, not `M(0) ⊕ M(1)`. -/
theorem one_zero_not_mem_ajsP1_sub :
    ((oneZero, 0) : ajsP1.obj 0 × ajsP1.obj (0 + 1)) ∉ ajsP1.sub 0 () := by
  rintro ⟨a, b, ha, hb, hab⟩
  have ha' : a = 1 := Polynomial.toLaurent_injective (by rw [ha]; simp [oneZero])
  have hb' : b = 0 := Polynomial.toLaurent_injective (by rw [hb, map_zero]; rfl)
  subst ha' hb'
  simp [Polynomial.X_dvd_iff] at hab

/-- Multiplication by `α^∨ = T` on every `M(λ)`, a morphism `M → M` of `K(Ω)`
(Andersen–Jantzen–Soergel 16.2). Catalogue: rt-con-graded-module-category-k. -/
noncomputable def ajsP1MulCoroot : AJSObject.Hom ajsP1 ajsP1 where
  app c := ModuleCat.ofHom ((T 1 : ℚ[T;T⁻¹]) • LinearMap.id)
  map_sub c _ p := by
    rintro ⟨a, b, ha, hb, hab⟩
    refine ⟨X * a, X * b, ?_, ?_, ?_⟩
    · change toLaurent (X * a) = T 1 * p.1.val
      rw [map_mul, ha, Polynomial.toLaurent_X]
    · change toLaurent (X * b) = T 1 * p.2.val
      rw [map_mul, hb, Polynomial.toLaurent_X]
    · rw [← mul_sub]
      exact dvd_mul_of_dvd_right hab X

/-- Multiplication by `α^∨` is not the identity: it sends `1 ∈ M(0)` to `T ≠ 1`. -/
theorem ajsP1MulCoroot_app_zero_ne :
    (ajsP1MulCoroot.app 0).hom oneZero ≠ oneZero := by
  intro h
  have h' : (T 1 : ℚ[T;T⁻¹]) * 1 = 1 := congrArg Subtype.val h
  rw [mul_one, ← T_zero] at h'
  have := congrArg LaurentPolynomial.degree h'
  rw [degree_T, degree_T] at this
  exact one_ne_zero (WithBot.coe_inj.mp this)

/-- `N(λ) = M(1)` at `λ = 1`, else `0`. -/
noncomputable def stdSupp (c : ℤ) : Submodule ℚ[T;T⁻¹] (ajsP1.obj c) :=
  if c = 1 then ⊤ else ⊥

/-- The subobject `N ⊆ M`: `N(1) = M(1)`, `N(λ) = 0` otherwise, `N(λ, α) = M(λ, α) ∩ (N(λ) ⊕
N(λ + 1))` (Andersen–Jantzen–Soergel §9.11). Catalogue:
rt-def-compatible-subobject-object-k-quotient-object. -/
noncomputable def ajsP1StdSub : AJSObject.Subobject ajsP1 where
  obj := stdSupp
  sub c _ := ajsP1.sub c () ⊓
    ((stdSupp c).restrictScalars rootSubring).prod ((stdSupp (c + 1)).restrictScalars rootSubring)
  sub_le _ _ := inf_le_left
  mem_obj _ _ _ hp := Submodule.mem_prod.mp (Submodule.mem_inf.mp hp).2

/-- `N` is compatible. -/
theorem ajsP1StdSub_isCompatible : ajsP1StdSub.IsCompatible := fun _ _ _ ↦ by
  simp [ajsP1StdSub, Submodule.mem_inf, Submodule.mem_prod]

/-- `N(1) = M(1)`, and `M(1) ≠ 0`. -/
theorem ajsP1StdSub_obj_one : ajsP1StdSub.obj 1 = ⊤ :=
  show stdSupp 1 = ⊤ from if_pos rfl

/-- `N(0) = 0 ≠ M(0)`: `N` is a proper subobject. -/
theorem ajsP1StdSub_obj_zero_ne_top : ajsP1StdSub.obj 0 ≠ ⊤ := by
  intro h
  have h0 : ajsP1StdSub.obj 0 = ⊥ := show stdSupp 0 = ⊥ from if_neg (by decide)
  rw [h0] at h
  have := nontrivial_ajsP1_obj_zero
  exact bot_ne_top h

section GradedEndAction

open CategoryTheory

/-- `ℤ`-graded abelian groups with the shift `(X⟨n⟩)_t = X_{t+n}` (the grading shift). -/
abbrev GrAb := GradedObjectWithShift (1 : ℤ) AddCommGrpCat.{0}

/-- Morphisms of graded abelian groups are added degreewise. -/
instance : Preadditive GrAb where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

variable {R : Type} [Ring R] {σ : Type} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℤ → σ)
  [GradedRing 𝒜]

/-- The regular graded module `A = ⊕_t 𝒜_t` as a graded abelian group: degree `t` is `𝒜_t`. -/
abbrev regular : GrAb := fun t => AddCommGrpCat.of (𝒜 t)

theorem mul_mem_shift {d t : ℤ} (a : 𝒜 d) (x : 𝒜 t) : a.1 * x.1 ∈ 𝒜 (t + d • (1 : ℤ)) := by
  rw [smul_eq_mul, mul_one, add_comm]
  exact SetLike.GradedMul.mul_mem a.2 x.2

omit [GradedRing 𝒜] in
/-- The structural isomorphisms of the shift are identities on elements. -/
theorem eqToHom_regular_val {t t' : ℤ} (e : t = t') (h : regular 𝒜 t = regular 𝒜 t')
    (x : regular 𝒜 t) : ((eqToHom h).hom x).1 = x.1 := by
  subst e
  rfl

/-- Left multiplication by `a ∈ 𝒜_d` in degree `t`: `𝒜_t → 𝒜_{t+d}`. -/
def leftMulPiece {d : ℤ} (t : ℤ) (a : 𝒜 d) : 𝒜 t →+ 𝒜 (t + d • (1 : ℤ)) where
  toFun x := ⟨a * x, mul_mem_shift 𝒜 a x⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp [mul_add])

/-- `μ_d : 𝒜_d → Hom(A, A⟨d⟩)`, left multiplication. -/
def leftMul (d : ℤ) : 𝒜 d →+ ShiftedHom (regular 𝒜) (regular 𝒜) d where
  toFun a t := AddCommGrpCat.ofHom (leftMulPiece 𝒜 t a)
  map_zero' := by
    funext t
    ext x
    change (0 : R) * x.1 = 0
    exact zero_mul _
  map_add' a b := by
    funext t
    ext x
    change (a.1 + b.1) * x.1 = a.1 * x.1 + b.1 * x.1
    exact add_mul _ _ _

/-- The regular graded action of `A` on itself: `μ_d(a) = a · -`. -/
def regularAction : GradedEndAction 𝒜 (regular 𝒜) where
  hom := leftMul 𝒜
  hom_one := by
    funext t
    ext x
    simp [ShiftedHom.mk₀, shiftFunctorZero', leftMul, leftMulPiece]
    apply Subtype.ext
    simp [ShiftMkCore.shiftFunctorZero_eq]
    exact (eqToHom_regular_val 𝒜 (by simp) _ x).symm
  hom_mul a b := by
    funext t
    ext x
    simp [ShiftedHom.comp, shiftFunctorAdd', leftMul, leftMulPiece]
    apply Subtype.ext
    simp [ShiftMkCore.shiftFunctorAdd_eq]
    rw [eqToHom_regular_val 𝒜 (by simp; omega), mul_assoc]

/-- The bidegree `(a, b) ↦ 2a + 2b` of the monomial `x^a y^b`. -/
def bidegree : ℕ × ℕ →+ ℤ :=
  2 • ((Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.fst ℕ ℕ) +
    (Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.snd ℕ ℕ))

/-- `A = ℚ[x, y] = ℚ[ℕ × ℕ]` with `x`, `y` in degree `2` (`A_d` spanned by the monomials of
degree `d`): the shape of `R^∨ ⊗ R^∨` for a rank-one realization, generators in degree `2`. -/
abbrev polyGrading : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ (ℕ × ℕ)) :=
  AddMonoidAlgebra.gradeBy ℚ bidegree

/-- The graded action of `A = ℚ[x, y]` (`x`, `y` in degree `2`) on the free graded module of rank
one `P = A` in `ℤ`-graded abelian groups, `μ_d(a) = a · - : A_t → A_{t+d}`: the graded algebra map
`A → EndFM(P)ᵒᵖ` of the free rank-one object (Achar–Makisumi–Riche–Williamson, §3.5). Catalogue:
rt-con-functor-v-homfm-graded-r-bimodules. -/
noncomputable def polyRegularAction : GradedEndAction polyGrading (regular polyGrading) :=
  regularAction polyGrading

/-- `x ∈ A_2`. -/
noncomputable def polyX : polyGrading 2 :=
  ⟨AddMonoidAlgebra.single (1, 0) 1, by
    have h : bidegree (1, 0) = 2 := by simp [bidegree]
    exact h ▸ AddMonoidAlgebra.single_mem_gradeBy _ _ _⟩

/-- The action is not zero: `μ_2(x)` sends `1 ∈ P_0` to `x ≠ 0`. -/
theorem polyRegularAction_ne_zero :
    ((polyRegularAction.hom 2 polyX) 0).hom ⟨1, SetLike.GradedOne.one_mem⟩ ≠ 0 := by
  intro h
  have h' : AddMonoidAlgebra.single ((1, 0) : ℕ × ℕ) (1 : ℚ) * 1 = 0 := congrArg Subtype.val h
  rw [mul_one] at h'
  exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.mp h')

end GradedEndAction

end RT.Witnesses.RepresentationTheory.Soergel.Classical.Character
