/-
Tests for the action of mapping classes on the fundamental group.
-/
import Canon.Surface.DehnNielsenBaer
import Canon.Lemmas.Surface.ExtendedMappingClass
import Canon.Lemmas.Surface.PuncturedTorusShearAut
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.FundamentalGroup.PuncturedTorusBasis
import Canon.Lemmas.FundamentalGroup.OuterAut
import Canon.Lemmas.FundamentalGroup.TorusMonomial
import Canon.Surface.MappingClassGroup

/-!
# Tests for `Homeomorph.MappingClassGroup.toOuterMulAut`

The outer action is independent of the base point, has the expected value at the torus shear
and is computed by the formula `a ↦ γ · (f ∘ a) · γ⁻¹` for every path, is nontrivial
at the inversion of the circle, and on the torus, a closed surface of genus one, at the square of
the shear.  A monomial homeomorphism of the torus goes to its matrix; the shear and the mirror,
one of each orientation, go to different classes, and a composite goes to the product.  On the
punctured torus, whose group is free, the exchange of the factors acts by a nontrivial class, and
the shear, which moves the base point, sends the loop `α` to `β α` and fixes `β`.  Homotopic
homeomorphisms act alike and the class at a homeomorphism is `Homeomorph.toOuterMulAut`.  For a
surface with boundary the homomorphism from the classes of homeomorphisms that fix the boundary
is not injective: the twist of the annulus is not isotopic to the identity with the boundary
fixed, its image is trivial, and that of the reflection is not.
-/

namespace Homeomorph.MappingClassGroup

variable {X : Type*} [TopologicalSpace X]

variable [PathConnectedSpace X]

/-- For every homeomorphism and every path `γ` from the base point to its image, the value is the
class of the automorphism `a ↦ γ · (f ∘ a) · γ⁻¹`. -/
theorem exists_mulAut_formula (x : X) (f : X ≃ₜ X) (γ : Path x (f x)) :
    ∃ φ : MulAut (FundamentalGroup.Concat X x),
      (∀ a : Path x x, φ (FundamentalGroup.Concat.mk a) =
        FundamentalGroup.Concat.mk (γ.trans ((a.map f.continuous).trans γ.symm))) ∧
      toOuterMulAut x (mk f) = QuotientGroup.mk φ := by
  refine ⟨f.mulAutFundamentalGroup γ.symm, fun a => ?_, toOuterMulAut_eq_mk x f γ.symm⟩
  rw [f.mulAutFundamentalGroup_concatMk, Path.symm_symm]

/-- The base point does not matter: along a path `η` from `x` to `y` the values at `x` and at `y`
have representatives that correspond under the change of base point. -/
theorem exists_mulAut_basepointChange (x y : X) (f : X ≃ₜ X) (η : Path x y) :
    ∃ (φ : MulAut (FundamentalGroup.Concat X x)) (ψ : MulAut (FundamentalGroup.Concat X y)),
      toOuterMulAut x (mk f) = QuotientGroup.mk φ ∧
      toOuterMulAut y (mk f) = QuotientGroup.mk ψ ∧
      ∀ a, ψ (FundamentalGroup.Concat.basepointChange η a) =
        FundamentalGroup.Concat.basepointChange η (φ a) := by
  let γ : Path (f x) x := PathConnectedSpace.somePath _ _
  let δ : Path (f y) y := (η.map f.continuous).symm.trans (γ.trans η)
  refine ⟨f.mulAutFundamentalGroup γ, f.mulAutFundamentalGroup δ, toOuterMulAut_eq_mk x f γ,
    toOuterMulAut_eq_mk y f δ, fun a => ?_⟩
  obtain ⟨b, hb⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a.unop)
  obtain rfl : FundamentalGroup.Concat.mk b = a := by rw [FundamentalGroup.Concat.mk, hb]; rfl
  rw [mulAutFundamentalGroup_concatMk]
  have hchange : ∀ c : Path x x,
      FundamentalGroup.Concat.basepointChange η (FundamentalGroup.Concat.mk c) =
        FundamentalGroup.Concat.mk (η.symm.trans (c.trans η)) := fun c => by
    unfold FundamentalGroup.Concat.basepointChange FundamentalGroup.fundamentalGroupMulEquivOfPath
    rfl
  rw [hchange, hchange, mulAutFundamentalGroup_concatMk]
  refine concatMk_eq_concatMk ?_
  simp only [δ, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans_eq, Path.Homotopic.Quotient.symm_symm_eq,
    Path.Homotopic.Quotient.trans_symm_trans]

/-- The value at the class of a homeomorphism is `Homeomorph.toOuterMulAut`. -/
theorem toOuterMulAut_eq_outerClass (x : X) (f : X ≃ₜ X) :
    toOuterMulAut x (mk f) = f.toOuterMulAut x :=
  (toOuterMulAut_eq_mk x f _).symm.trans (toOuterMulAut_eq_mk x f _)

/-- The value depends only on the homotopy class of the homeomorphism. -/
theorem toOuterMulAut_of_homotopic (x : X) (f g : X ≃ₜ X)
    (h : (f : C(X, X)).Homotopic (g : C(X, X))) :
    toOuterMulAut x (mk f) = toOuterMulAut x (mk g) := by
  obtain ⟨H⟩ := h
  rw [toOuterMulAut_eq_outerClass, toOuterMulAut_eq_outerClass,
    toOuterMulAut_eq_mk x g (PathConnectedSpace.somePath _ _),
    ← mulAutFundamentalGroup_of_homotopy H, ← toOuterMulAut_eq_mk]

/-- On the torus the class of the shear `(a, b) ↦ (a, a b)` is that of the automorphism
`(k, l) ↦ (k, k + l)` of `ℤ²`, not of its inverse or transpose. -/
theorem toOuterMulAut_shear_value :
    ∃ φ : MulAut (FundamentalGroup.Concat (Circle × Circle) (1, 1)),
      toOuterMulAut (1, 1) (mk (Homeomorph.shearMulRight Circle)) = QuotientGroup.mk φ ∧
      ∀ y, FundamentalGroup.torusEquiv 1 1 (φ y).unop =
        ((FundamentalGroup.torusEquiv 1 1 y.unop).1,
          (FundamentalGroup.torusEquiv 1 1 y.unop).1 *
            (FundamentalGroup.torusEquiv 1 1 y.unop).2) := by
  refine ⟨_, toOuterMulAut_eq_mk _ _ (PathConnectedSpace.somePath _ _), fun y => ?_⟩
  have := FundamentalGroup.torusEquiv_mulEquivOfPath_map
    (Homeomorph.shearMulRight Circle : C(Circle × Circle, Circle × Circle)) 1
    (fun a b => by simp) 1 1 (PathConnectedSpace.somePath _ _) y.unop
  rw [zpow_one] at this
  exact this

/-- The inversion of the circle acts by a nontrivial class. -/
theorem toOuterMulAut_inv_circle_ne_one :
    toOuterMulAut (1 : Circle) (mk (Homeomorph.inv Circle)) ≠ 1 := by
  intro h
  rw [MappingClassGroup.toOuterMulAut_mk,
    toOuterMulAut_eq_mk _ _ (PathConnectedSpace.somePath _ _), QuotientGroup.eq_one_iff] at h
  obtain ⟨c, hc⟩ := h
  have h1 := congrArg (fun y => Circle.fundamentalGroupEquiv 1 y.unop) (DFunLike.congr_fun hc
    (MulOpposite.op ((Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1))))
  rw [MulAut.conj_apply, MulOpposite.map_unop_conj_eq (Circle.fundamentalGroupEquiv 1),
    MulOpposite.unop_op, MulEquiv.apply_symm_apply] at h1
  erw [Circle.fundamentalGroupEquiv_mulEquivOfPath_map_inv, MulEquiv.apply_symm_apply] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- The torus is a closed surface of genus one on which some mapping class acts nontrivially,
even after squaring. -/
theorem toOuterMulAut_shear_sq_ne_one :
    Surface.IsOfType (Circle × Circle) 1 0 0 ∧
      toOuterMulAut (1, 1) (mk (Homeomorph.shearMulRight Circle)) *
        toOuterMulAut (1, 1) (mk (Homeomorph.shearMulRight Circle)) ≠ 1 := by
  refine ⟨Surface.isOfType_torus, fun h => ?_⟩
  rw [MappingClassGroup.toOuterMulAut_mk,
    toOuterMulAut_eq_mk _ _ (PathConnectedSpace.somePath _ _), ← QuotientGroup.mk_mul,
    QuotientGroup.eq_one_iff] at h
  obtain ⟨c, hc⟩ := h
  have h1 := congrArg (fun y => FundamentalGroup.torusEquiv 1 1 y.unop) (DFunLike.congr_fun hc
    (MulOpposite.op ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1))))
  have key : ∀ y, FundamentalGroup.torusEquiv 1 1 ((Homeomorph.shearMulRight
      Circle).mulAutFundamentalGroup (PathConnectedSpace.somePath _ ((1, 1) : Circle × Circle))
        y).unop = ((FundamentalGroup.torusEquiv 1 1 y.unop).1,
          (FundamentalGroup.torusEquiv 1 1 y.unop).1 *
            (FundamentalGroup.torusEquiv 1 1 y.unop).2) := fun y => by
    have := FundamentalGroup.torusEquiv_mulEquivOfPath_map
      (Homeomorph.shearMulRight Circle : C(Circle × Circle, Circle × Circle)) 1
      (fun a b => by simp) 1 1 (PathConnectedSpace.somePath _ _) y.unop
    rw [zpow_one] at this
    exact this
  rw [MulAut.conj_apply, MulOpposite.map_unop_conj_eq (FundamentalGroup.torusEquiv 1 1),
    MulOpposite.unop_op, MulEquiv.apply_symm_apply, MulAut.mul_apply, key, key,
    MulOpposite.unop_op, MulEquiv.apply_symm_apply] at h1
  exact absurd (congrArg (fun p => Multiplicative.toAdd p.2) h1) (by decide)

/-- The direction: the shear of the torus does not act as its inverse does. -/
theorem toOuterMulAut_shear_ne_inverse :
    toOuterMulAut (1, 1) (mk (Homeomorph.shearMulRight Circle)) ≠
      toOuterMulAut (1, 1) (mk (Homeomorph.shearMulRight Circle).symm) := by
  intro h
  refine toOuterMulAut_shear_sq_ne_one.2 ((congrArg (· * _) h).trans ?_)
  rw [← map_mul]
  refine Eq.trans (congrArg (toOuterMulAut (1, 1)) ?_) (map_one _)
  exact inv_mul_cancel (mk (Homeomorph.shearMulRight Circle))

/-- On the torus a homeomorphism `(a, b) ↦ (aᵖ b^q, aʳ bᵗ)` goes to the class of the automorphism
`(k, l) ↦ (p k + q l, r k + t l)` of `ℤ²`, whether its determinant is `1` or `-1`. -/
theorem toOuterMulAut_monomial_value (f : Circle × Circle ≃ₜ Circle × Circle) (p q r t : ℤ)
    (hf : ∀ a b : Circle, f (a, b) = (a ^ p * b ^ q, a ^ r * b ^ t)) :
    ∃ φ : MulAut (FundamentalGroup.Concat (Circle × Circle) (1, 1)),
      toOuterMulAut (1, 1) (mk f) = QuotientGroup.mk φ ∧
      ∀ y, FundamentalGroup.torusEquiv 1 1 (φ y).unop =
        ((FundamentalGroup.torusEquiv 1 1 y.unop).1 ^ p *
            (FundamentalGroup.torusEquiv 1 1 y.unop).2 ^ q,
          (FundamentalGroup.torusEquiv 1 1 y.unop).1 ^ r *
            (FundamentalGroup.torusEquiv 1 1 y.unop).2 ^ t) := by
  refine ⟨_, toOuterMulAut_eq_mk _ _ (PathConnectedSpace.somePath _ _), fun y => ?_⟩
  exact (FundamentalGroup.torusEquiv_mulEquivOfPath (z := (f (1, 1)).1) (w := (f (1, 1)).2)
    (PathConnectedSpace.somePath _ _) _).trans (FundamentalGroup.torusEquiv_map_monomial
      (f : C(Circle × Circle, Circle × Circle)) p q r t hf 1 1 y.unop)

/-- A product of classes goes to the product, the right factor acting first: the class of the
composite of the shear and the exchange of the factors is not that of the composite in the other
order. -/
theorem toOuterMulAut_mul_order :
    toOuterMulAut ((1, 1) : Circle × Circle) (mk (Homeomorph.shearMulRight Circle) *
        mk (Homeomorph.prodComm Circle Circle)) ≠
      toOuterMulAut (1, 1) (mk (Homeomorph.prodComm Circle Circle) *
        mk (Homeomorph.shearMulRight Circle)) := by
  intro h
  have e1 := toOuterMulAut_monomial_value
    ((Homeomorph.prodComm Circle Circle).trans (Homeomorph.shearMulRight Circle)) 0 1 1 1
    fun a b => by simp [mul_comm a b]
  have e2 := toOuterMulAut_monomial_value
    ((Homeomorph.shearMulRight Circle).trans (Homeomorph.prodComm Circle Circle)) 1 1 1 0
    fun a b => by simp
  obtain ⟨φ, hφ, hφ'⟩ := e1
  obtain ⟨ψ, hψ, hψ'⟩ := e2
  obtain ⟨c, hc⟩ := QuotientGroup.eq.1 ((hφ.symm.trans h).trans hψ : QuotientGroup.mk φ = _)
  let y : FundamentalGroup.Concat (Circle × Circle) (1, 1) :=
    MulOpposite.op ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1))
  have h1 := congrArg (fun y => FundamentalGroup.torusEquiv 1 1 (φ y).unop)
    (DFunLike.congr_fun hc y)
  rw [MulAut.mul_apply, MulAut.apply_inv_self, hψ' y, hφ', MulAut.conj_apply,
    MulOpposite.map_unop_conj_eq (FundamentalGroup.torusEquiv 1 1)] at h1
  simp [y] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- Orientation-reversing classes act too: the mirror `(a, b) ↦ (a, b⁻¹)` of the torus acts by
`(k, l) ↦ (k, -l)`, and neither trivially nor as the shear does. -/
theorem toOuterMulAut_mirror :
    let m := (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)
    (∃ φ : MulAut (FundamentalGroup.Concat (Circle × Circle) (1, 1)),
      toOuterMulAut (1, 1) (mk m) = QuotientGroup.mk φ ∧
      ∀ y, FundamentalGroup.torusEquiv 1 1 (φ y).unop =
        ((FundamentalGroup.torusEquiv 1 1 y.unop).1,
          (FundamentalGroup.torusEquiv 1 1 y.unop).2⁻¹)) ∧
      toOuterMulAut ((1, 1) : Circle × Circle) (mk m) ≠ 1 ∧
      toOuterMulAut ((1, 1) : Circle × Circle) (mk m) ≠
        toOuterMulAut (1, 1) (mk (Homeomorph.shearMulRight Circle)) := by
  intro m
  obtain ⟨φ, hφ, hφ'⟩ := toOuterMulAut_monomial_value m 1 0 0 (-1) fun a b => by simp [m]
  have hval : ∀ y, FundamentalGroup.torusEquiv 1 1 (φ y).unop =
      ((FundamentalGroup.torusEquiv 1 1 y.unop).1,
        (FundamentalGroup.torusEquiv 1 1 y.unop).2⁻¹) := fun y => by rw [hφ' y]; simp
  -- the second coordinate of the image of the second loop tells the classes apart
  let y : FundamentalGroup.Concat (Circle × Circle) (1, 1) :=
    MulOpposite.op ((FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1))
  have sep : ∀ ψ : MulAut (FundamentalGroup.Concat (Circle × Circle) (1, 1)),
      (FundamentalGroup.torusEquiv 1 1 (ψ y).unop).2 = Multiplicative.ofAdd 1 →
      toOuterMulAut ((1, 1) : Circle × Circle) (mk m) ≠ QuotientGroup.mk ψ := fun ψ hψ h => by
    obtain ⟨c, hc⟩ := QuotientGroup.eq.1 (hφ.symm.trans h)
    have h1 := congrArg (fun y => (FundamentalGroup.torusEquiv 1 1 (φ y).unop).2)
      (DFunLike.congr_fun hc y)
    rw [MulAut.mul_apply, MulAut.apply_inv_self, hψ, hval, MulAut.conj_apply,
      MulOpposite.map_unop_conj_eq (FundamentalGroup.torusEquiv 1 1)] at h1
    simp [y] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  refine ⟨⟨φ, hφ, hval⟩, ?_, ?_⟩
  · exact sep 1 (by simp [y])
  · obtain ⟨ψ, hψ, hψ'⟩ := toOuterMulAut_shear_value
    exact hψ ▸ sep ψ (by rw [hψ' y]; simp [y])

/-! ### The punctured torus -/

open Surface.puncturedTorus in
/-- The exchange of the two factors of the torus, on the torus without the point `(1, 1)`. -/
noncomputable def puncturedSwap : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus :=
  (Homeomorph.prodComm Circle Circle).subtype fun p => by
    show p ≠ 1 ↔ p.swap ≠ 1
    exact ⟨fun h h' => h (by simpa using congrArg Prod.swap h'),
      fun h h' => h (by simp [h'])⟩

open Surface.puncturedTorus in
/-- A surface with non-abelian fundamental group: on the punctured torus, whose two coordinate
loops do not commute, the exchange of the factors carries the first loop to the second, and this
is not an inner automorphism. -/
theorem toOuterMulAut_puncturedTorus :
    FundamentalGroup.Concat.mk loopFst * FundamentalGroup.Concat.mk loopSnd ≠
        FundamentalGroup.Concat.mk loopSnd * FundamentalGroup.Concat.mk loopFst ∧
      toOuterMulAut basePoint (mk puncturedSwap) ≠ 1 := by
  obtain ⟨ψ, hψ0, hψ1⟩ := exists_mulEquiv_freeGroup
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (fun a => ψ a.unop) h
    simp only [MulOpposite.unop_mul, map_mul] at h'
    erw [hψ0, hψ1] at h'
    have h3 := congrArg (FreeGroup.lift
      ![(Equiv.swap 0 1 : Equiv.Perm (Fin 3)), Equiv.swap 1 2]) h'
    simp only [map_mul, FreeGroup.lift_apply_of] at h3
    exact absurd h3 (by decide)
  · have hb : puncturedSwap basePoint = basePoint := Subtype.ext rfl
    obtain ⟨φ, hφ, hval⟩ :=
      exists_mulAut_formula basePoint puncturedSwap ((Path.refl basePoint).cast rfl hb)
    obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff φ).1 (hval.symm.trans h)
    have hloop : FundamentalGroup.Concat.mk (((Path.refl basePoint).cast rfl hb).trans
        ((loopFst.map puncturedSwap.continuous).trans ((Path.refl basePoint).cast rfl hb).symm)) =
          FundamentalGroup.Concat.mk loopSnd := by
      have e : loopFst.map puncturedSwap.continuous = loopSnd.cast hb hb :=
        Path.ext (funext fun t => Subtype.ext (by
          show ((expPair (Path.segment (Real.pi, Real.pi) (3 * Real.pi, Real.pi) t)).swap :
            Circle × Circle) = expPair (Path.segment (Real.pi, Real.pi) (Real.pi, 3 * Real.pi) t)
          simp))
      rw [e]
      refine concatMk_eq_concatMk ?_
      refine Path.Homotopic.Quotient.eq.2 ?_
      exact (Path.Homotopic.hcomp (Path.Homotopic.refl _) ⟨Path.Homotopy.transRefl _⟩).trans
        ⟨Path.Homotopy.reflTrans _⟩
    let w : FundamentalGroup Surface.puncturedTorus basePoint →* Multiplicative ℤ :=
      (FreeGroup.lift ![Multiplicative.ofAdd 1, 1]).comp ψ.toMonoidHom
    have h1 := congrArg (fun y => w y.unop)
      (DFunLike.congr_fun hc (FundamentalGroup.Concat.mk loopFst))
    rw [MulAut.conj_apply, MulOpposite.map_unop_conj_eq w, hφ, hloop] at h1
    have e0 : w (FundamentalGroup.Concat.mk loopFst).unop = Multiplicative.ofAdd 1 := by
      show FreeGroup.lift _ (ψ _) = _
      erw [hψ0]
      simp
    have e1 : w (FundamentalGroup.Concat.mk loopSnd).unop = 1 := by
      show FreeGroup.lift _ (ψ _) = _
      erw [hψ1]
      simp
    rw [e0, e1] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-! ### The shear of the punctured torus -/

section PuncturedShear

open Surface.puncturedTorus _root_.Set Real unitInterval

/-- **A value in a non-abelian group, through a path that is not constant.**  The shear moves
the base point of the punctured torus; conjugated back along the vertical path it sends the first
loop `α` to `β α` and the second loop `β` to itself. -/
theorem toOuterMulAut_puncturedShear :
    ∃ φ : MulAut (FundamentalGroup.Concat Surface.puncturedTorus basePoint),
      toOuterMulAut basePoint (mk Surface.puncturedTorus.shear) = QuotientGroup.mk φ ∧
      φ (FundamentalGroup.Concat.mk loopFst) =
        FundamentalGroup.Concat.mk loopSnd * FundamentalGroup.Concat.mk loopFst ∧
      φ (FundamentalGroup.Concat.mk loopSnd) = FundamentalGroup.Concat.mk loopSnd := by
  obtain ⟨φ, hφ, hval⟩ := exists_mulAut_formula basePoint Surface.puncturedTorus.shear shearTrack
  refine ⟨φ, hval, ?_, ?_⟩
  · rw [hφ, FundamentalGroup.Concat.mk_mul_mk]
    exact concatMk_eq_concatMk (Path.Homotopic.Quotient.eq.2 conj_loopFst)
  · rw [hφ]
    exact concatMk_eq_concatMk (Path.Homotopic.Quotient.eq.2 conj_loopSnd)

/-- That class is not trivial: it moves the first loop in homology. -/
theorem toOuterMulAut_puncturedShear_ne_one :
    toOuterMulAut basePoint (mk Surface.puncturedTorus.shear) ≠ 1 := by
  intro h
  obtain ⟨φ, hval, hα, -⟩ := toOuterMulAut_puncturedShear
  obtain ⟨ψ, hψ0, hψ1⟩ := exists_mulEquiv_freeGroup
  obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff φ).1 (hval.symm.trans h)
  let w : FundamentalGroup Surface.puncturedTorus basePoint →* Multiplicative ℤ :=
    (FreeGroup.lift ![1, Multiplicative.ofAdd 1]).comp ψ.toMonoidHom
  have h1 := congrArg (fun y => w y.unop)
    (DFunLike.congr_fun hc (FundamentalGroup.Concat.mk loopFst))
  rw [MulAut.conj_apply, MulOpposite.map_unop_conj_eq w, hα, MulOpposite.unop_mul, map_mul] at h1
  have e0 : w (FundamentalGroup.Concat.mk loopFst).unop = 1 := by
    show FreeGroup.lift _ (ψ _) = _
    erw [hψ0]
    simp
  have e1 : w (FundamentalGroup.Concat.mk loopSnd).unop = Multiplicative.ofAdd 1 := by
    show FreeGroup.lift _ (ψ _) = _
    erw [hψ1]
    simp
  rw [e0, e1] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

end PuncturedShear

/-! ### The annulus

The fundamental group at one point does not see the twist along a boundary circle, though the
paths between the two boundary circles do, and with them the classes of homeomorphisms that fix
the boundary. -/

/-- The annulus is path-connected. -/
theorem pathConnectedSpace_annulus : PathConnectedSpace (Circle × unitInterval) := by
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  infer_instance

attribute [local instance] pathConnectedSpace_annulus

/-- The twist of the annulus: the circle at height `t` is turned by the angle `2π t`. -/
noncomputable def annulusTwist : Circle × unitInterval ≃ₜ Circle × unitInterval where
  toFun p := (p.1 * Circle.exp (2 * Real.pi * p.2), p.2)
  invFun p := (p.1 * Circle.exp (-(2 * Real.pi * p.2)), p.2)
  left_inv p := by simp [mul_assoc]
  right_inv p := by simp [mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem annulusTwist_top (z : Circle) : annulusTwist (z, 1) = (z, 1) := by
  simp [annulusTwist, Circle.exp_two_pi]

theorem annulusTwist_bottom (z : Circle) : annulusTwist (z, 0) = (z, 0) := by
  simp [annulusTwist]

/-- The segment of the annulus across its two boundary circles. -/
noncomputable def annulusArc :
    Path ((Circle.exp 0, 0) : Circle × unitInterval) (Circle.exp 0, 1) where
  toFun t := (Circle.exp 0, t)
  source' := rfl
  target' := rfl

/-- A self-map that inverts the circle factor reverses the winding of loops round it. -/
theorem winding_reflected (φ : C(Circle × unitInterval, Circle × unitInterval))
    (hφ : ∀ p, (φ p).1 = p.1⁻¹) (x : Circle × unitInterval) (γ : Path (φ x) x)
    (y : FundamentalGroup (Circle × unitInterval) x) :
    Circle.fundamentalGroupEquiv x.1 (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ x
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map φ x y))) =
      (Circle.fundamentalGroupEquiv x.1
        (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ x y))⁻¹ := by
  let π : C(Circle × unitInterval, Circle) := ⟨Prod.fst, continuous_fst⟩
  have key : ∀ ψ : C(Circle × unitInterval, Circle), ψ = (Circle.zpowMap (-1)).comp π →
      Circle.fundamentalGroupEquiv (ψ x) (FundamentalGroup.map ψ x y) =
        (Circle.fundamentalGroupEquiv (π x) (FundamentalGroup.map π x y))⁻¹ := by
    rintro ψ rfl
    exact (congrArg (Circle.fundamentalGroupEquiv _)
      (FundamentalGroup.map_comp_apply (Circle.zpowMap (-1)) π x y)).trans
        (Circle.fundamentalGroupEquiv_map_inv (π x) (FundamentalGroup.map π x y))
  refine Eq.trans ?_ (key (π.comp φ)
    (ContinuousMap.ext fun p => (hφ p).trans (zpow_neg_one p.1).symm))
  exact ((congrArg (Circle.fundamentalGroupEquiv x.1)
    (FundamentalGroup.map_fundamentalGroupMulEquivOfPath π γ _)).trans
      (Circle.fundamentalGroupEquiv_mulEquivOfPath _ _)).trans
        (congrArg (Circle.fundamentalGroupEquiv _) (FundamentalGroup.map_comp_apply π φ x y).symm)

/-- Failing case. The twist fixes both boundary circles and moves the segment across the annulus
to a path not homotopic to it, but its outer class is trivial; that of the reflection of the
circle factor is not. -/
theorem toOuterMulAut_annulus :
    (∀ z : Circle, annulusTwist (z, 0) = (z, 0) ∧ annulusTwist (z, 1) = (z, 1)) ∧
      ¬ ((annulusArc.map annulusTwist.continuous).cast (annulusTwist_bottom _).symm
        (annulusTwist_top _).symm).Homotopic annulusArc ∧
      toOuterMulAut ((Circle.exp 0, 0) : Circle × unitInterval) (mk annulusTwist) = 1 ∧
      toOuterMulAut ((Circle.exp 0, 0) : Circle × unitInterval)
        (mk ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl unitInterval))) ≠ 1 := by
  refine ⟨fun z => ⟨annulusTwist_bottom z, annulusTwist_top z⟩, fun h => ?_, ?_, fun h => ?_⟩
  · have h' := Path.Homotopic.Quotient.eq.2 (h.map ⟨Prod.fst, continuous_fst⟩)
    have e1 : (((annulusArc.map annulusTwist.continuous).cast (annulusTwist_bottom _).symm
        (annulusTwist_top _).symm).map continuous_fst) = Circle.loop 0 1 :=
      Path.ext (funext fun t => by
        change Circle.exp 0 * Circle.exp (2 * Real.pi * t) = Circle.exp (0 + (1 : ℤ) * t * (2 * Real.pi))
        rw [← Circle.exp_add]
        push_cast
        ring_nf)
    have e2 : annulusArc.map continuous_fst = Path.refl (Circle.exp 0) := Path.ext rfl
    have h1 := Circle.fundamentalGroupEquiv_loop 0 1
    rw [← e1] at h1
    erw [h', e2] at h1
    have h0 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (Circle.exp 0))) =
        1 := rfl
    rw [h0, map_one] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  · let H : ContinuousMap.Homotopy
        ((Homeomorph.refl (Circle × unitInterval) : Circle × unitInterval ≃ₜ Circle × unitInterval) :
          C(Circle × unitInterval, Circle × unitInterval))
        (annulusTwist : C(Circle × unitInterval, Circle × unitInterval)) :=
      { toFun := fun q => (q.2.1 * Circle.exp (2 * Real.pi * (q.1 * q.2.2 : ℝ)), q.2.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun q => by simp
        map_one_left := fun q => by simp [annulusTwist] }
    rw [MappingClassGroup.toOuterMulAut_mk,
      toOuterMulAut_eq_mk _ _ (PathConnectedSpace.somePath _ _),
      ← mulAutFundamentalGroup_of_homotopy H, ← toOuterMulAut_eq_mk]
    exact toOuterMulAut_one _
  · rw [MappingClassGroup.toOuterMulAut_mk,
      toOuterMulAut_eq_mk _ _ (PathConnectedSpace.somePath _ _), QuotientGroup.eq_one_iff] at h
    obtain ⟨c, hc⟩ := h
    let w : FundamentalGroup (Circle × unitInterval) (Circle.exp 0, 0) →* Multiplicative ℤ :=
      (Circle.fundamentalGroupEquiv (Circle.exp 0)).toMonoidHom.comp
        (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ _)
    let a : Path ((Circle.exp 0, 0) : Circle × unitInterval) (Circle.exp 0, 0) :=
      { toFun := fun t => (Circle.loop 0 1 t, 0)
        source' := Prod.ext (Circle.loop 0 1).source rfl
        target' := Prod.ext (Circle.loop 0 1).target rfl }
    let y := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)
    have h1 := congrArg (fun y => w y.unop) (DFunLike.congr_fun hc (MulOpposite.op y))
    rw [MulAut.conj_apply, MulOpposite.map_unop_conj_eq w, MulOpposite.unop_op] at h1
    have hy : w y = Multiplicative.ofAdd 1 := by
      have e : a.map continuous_fst = Circle.loop 0 1 := Path.ext rfl
      refine Eq.trans ?_ (Circle.fundamentalGroupEquiv_loop 0 1)
      rw [← e]
      rfl
    have hf : ∀ γ, w (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map
        (((Homeomorph.inv Circle).prodCongr (Homeomorph.refl unitInterval) :
          Circle × unitInterval ≃ₜ _) : C(Circle × unitInterval, Circle × unitInterval))
        (Circle.exp 0, 0) y)) = (w y)⁻¹ := fun γ =>
      winding_reflected _ (fun _ => rfl) _ γ y
    erw [hy, hf, hy] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- The non-example with boundary: among the homeomorphisms that fix the two boundary circles the
twist is not isotopic to the identity, and its image is trivial; so on the classes of these
homeomorphisms the homomorphism is not injective. -/
theorem toOuterMulAut_annulus_not_injective :
    ∃ f ∈ Homeomorph.fixing {p : Circle × unitInterval | p.2 = 0 ∨ p.2 = 1},
      ¬ Homeomorph.IsotopicThrough
          (Homeomorph.fixing {p : Circle × unitInterval | p.2 = 0 ∨ p.2 = 1}) f 1 ∧
        toOuterMulAut ((Circle.exp 0, 0) : Circle × unitInterval) (mk f) = 1 := by
  obtain ⟨hfix, hne, himg, -⟩ := toOuterMulAut_annulus
  refine ⟨annulusTwist, ?_, fun h => ?_, himg⟩
  · rintro ⟨z, t⟩ (ht | ht) <;> obtain rfl : t = _ := ht
    exacts [(hfix z).1, (hfix z).2]
  · obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
    choose k hk hkF using hF
    refine hne ⟨{ toFun := fun q => F (q.1, annulusArc q.2)
                  continuous_toFun := by fun_prop
                  map_zero_left := fun t => h0 _
                  map_one_left := fun t => h1 _
                  prop' := fun r t ht => ?_ }⟩
    show F (r, annulusArc t) = annulusTwist (annulusArc t)
    rw [← hkF]
    rcases ht with ht | ht <;> subst ht
    · rw [hk r _ (Or.inl rfl), annulusArc.source, annulusTwist_bottom]
    · rw [hk r _ (Or.inr rfl), annulusArc.target, annulusTwist_top]

end Homeomorph.MappingClassGroup
