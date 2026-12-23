import Canon.AlgebraicGeometry.Stack.ActionPrestack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Equivalence
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Henselian

/-!
# Tests of quotient stacks

* If the group and the space are an affine algebraic group and an affine scheme, a quotient stack is
  given by an algebraic action.
* The quotient of a scheme by a group scheme is the prestack of the action groupoids.
* The automorphisms of a point of a quotient are its stabiliser. Over a field, the quotient of the
  affine line by the multiplicative group has two points up to isomorphism.
* The quotient of `G × Y` by `G × H` is the quotient of `Y` by `H`.
* A map to a point is smooth over it if it is formally smooth, and a point is smooth over its
  quotient by a group if the group is formally smooth.
* A point of the affine line is smooth over the quotient by the multiplicative group if its orbit is
  open, that is, if it is not zero. The origin is not smooth over the affine line. -/

namespace WebsterWilliamson.QuotientStack.Sanity

open CategoryTheory

noncomputable section

variable (k : Type) [Field k]

section Algebraic

open Opposite MonObj MonoidalCategory CartesianMonoidalCategory

variable {k} (G X : (CommAlgCat.{0} k)ᵒᵖ) [GrpObj G]

/-- The quotient stack of an affine scheme by an action of an affine algebraic group. -/
def affineQuotient [ModObj G X] : QuotientStack k :=
  mk (opOp _ ⋙ yonedaGrpObj G) (opOp _ ⋙ yoneda.obj X) (fun A ↦ Hom.mulAction (op A))
    fun f g x ↦ ModObj.comp_smul f.op g x

/-- If the group and the space are an affine algebraic group and an affine scheme, a quotient stack
is given by a unique algebraic action. -/
theorem existsUnique_modObj (S : QuotientStack k) (hG : S.group = opOp _ ⋙ yonedaGrpObj G)
    (hX : S.space = opOp _ ⋙ yoneda.obj X) : ∃! _ : ModObj G X, affineQuotient G X = S := by
  obtain ⟨_, G', X', act, h, rfl⟩ := S
  obtain rfl : G' = _ := hG
  obtain rfl : X' = _ := hX
  let s {T : (CommAlgCat.{0} k)ᵒᵖ} (g : T ⟶ G) (x : T ⟶ X) : T ⟶ X := (act T.unop).smul g x
  let γ' := s (fst G X) (snd G X)
  have hs {T : (CommAlgCat.{0} k)ᵒᵖ} (g : T ⟶ G) (x : T ⟶ X) : lift g x ≫ γ' = s g x :=
    (h (lift g x).unop (fst G X) (snd G X)).trans (congrArg₂ s (lift_fst g x) (lift_snd g x))
  refine ⟨⟨γ', ?_, ?_⟩, ?_, fun m hm ↦ ?_⟩
  · have h₁ : η[G] ▷ X = lift 1 (λ_ X).hom := by
      ext1
      · exact (whiskerRight_fst _ _).trans ((congrArg (· ≫ η) (toUnit_unique _ _)).trans
          (lift_fst _ _).symm)
      · simp [leftUnitor_hom]
    exact (congrArg (· ≫ γ') h₁).trans ((hs _ _).trans ((act _).one_smul _))
  · have h₁ : μ[G] ▷ X = lift (fst _ X ≫ fst G G * fst _ X ≫ snd G G) (snd _ X) := by
      ext1 <;> simp [Hom.mul_def]
    have h₂ : (α_ G G X).hom ≫ snd G (G ⊗ X) = lift (fst _ X ≫ snd G G) (snd _ X) := by
      ext1 <;> simp
    have h₃ : (α_ G G X).hom ≫ G ◁ γ' =
        lift (fst _ X ≫ fst G G) (s (fst _ X ≫ snd G G) (snd _ X)) := by
      rw [← hs, ← h₂]
      ext1 <;> simp
    exact (congrArg (· ≫ γ') h₁).trans ((hs _ _).trans (((act _).mul_smul _ _ _).trans
      ((hs _ _).symm.trans ((congrArg (· ≫ γ') h₃).symm.trans (Category.assoc _ _ _)))))
  · have key {G' : CommAlgCat.{0} k ⥤ GrpCat.{0}} {X' : CommAlgCat.{0} k ⥤ Type}
        {a b : ∀ A, MulAction (G'.obj A) (X'.obj A)} (e : a = b) ha hb :
        mk G' X' a ha = mk G' X' b hb := by
      subst e
      rfl
    refine key (funext fun A ↦ ?_) _ h
    ext g x
    exact hs g x
  · have h₁ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (congrArg
      (fun S : QuotientStack k ↦ (⟨S.group, S.space, S.2.2.2.1⟩ :
        (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) × (X : CommAlgCat.{0} k ⥤ Type) ×
          ∀ A, MulAction (G.obj A) (X.obj A))) hm)).2)).2
    have h₂ : lift (fst G X) (snd G X) ≫ m.smul = m.smul :=
      (congrArg (· ≫ m.smul) lift_fst_snd).trans (Category.id_comp _)
    exact ModObj.ext _ _ (h₂.symm.trans congr(($h₁ (unop (G ⊗ X))).smul (fst G X) (snd G X)))

end Algebraic

section Scheme

open AlgebraicGeometry

variable {k} (G X : Over (Spec (.of k))) [GrpObj G] [ModObj G X]

/-- The spectra of algebras. -/
def spectrum : CommAlgCat.{0} k ⥤ (Over (Spec (.of k)))ᵒᵖ := opOp _ ⋙ (algSpec (.of k)).op

/-- The quotient stack of a scheme by an action of a group scheme. -/
def schemeQuotient : QuotientStack k :=
  mk (spectrum ⋙ yonedaGrpObj G) (spectrum ⋙ yoneda.obj X)
    (fun A ↦ Hom.mulAction (spectrum.obj A).unop)
    fun f _ _ ↦ ModObj.comp_smul (spectrum.map f).unop _ _

/-- The quotient of a scheme by an action of a group scheme is the prestack of action groupoids. -/
theorem nonempty_groupoid_schemeQuotient_iso :
    Nonempty ((schemeQuotient G X).groupoid ⋙ Grpd.forgetToCat ≅
      spectrum ⋙ actionGroupoidFunctor.{0} G X) := by
  let a (A : CommAlgCat.{0} k) : ActionCategory ((schemeQuotient G X).Group A)
      ((schemeQuotient G X).Points A) ⥤ ActionPoint.{0} G X (spectrum.obj A).unop :=
    { obj x := .of x.back
      map g := ⟨g.1, g.2⟩ }
  let b (A : CommAlgCat.{0} k) : ActionPoint.{0} G X (spectrum.obj A).unop ⥤
      ActionCategory ((schemeQuotient G X).Group A) ((schemeQuotient G X).Points A) :=
    { obj x := ⟨(), x.point.down⟩
      map g := ⟨g.1, g.2⟩ }
  exact ⟨NatIso.ofComponents (fun A ↦
    { hom := (a A).toCatHom
      inv := (b A).toCatHom
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ ↦ rfl⟩

end Scheme

/-- The quotient stack of a point by the trivial group. -/
def pointStack : QuotientStack k :=
  mk ((Functor.const _).obj (GrpCat.of PUnit)) ((Functor.const _).obj PUnit)
    (fun _ ↦ inferInstanceAs (MulAction PUnit PUnit)) fun _ _ _ ↦ rfl

/-- The multiplicative group. -/
def unitsFunctor : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := .of Aˣ
  map f := GrpCat.ofHom (Units.map f.hom.toMonoidHom)

/-- The quotient of the affine line by the multiplicative group. -/
def lineStack : QuotientStack k :=
  mk (unitsFunctor k) (forget (CommAlgCat k)) (fun A ↦ inferInstanceAs (MulAction (A : Type)ˣ A))
    fun f _ _ ↦ map_mul f.hom _ _

variable {A : Type} [CommRing A] [Algebra k A]

/-- A map to the point is smooth over it if it is formally smooth. -/
theorem isSmooth_pointStack_iff (x : (pointStack k).Points A) :
    IsSmooth x ↔ Algebra.FormallySmooth k A := by
  have h (B : Type) [CommRing B] [Algebra k B] : Subsingleton ((pointStack k).Points B) :=
    inferInstanceAs (Subsingleton PUnit)
  have h' (B : Type) [CommRing B] [Algebra k B] : Subsingleton ((pointStack k).Group B) :=
    inferInstanceAs (Subsingleton PUnit)
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  refine ⟨fun hx B _ _ I hI f ↦ ?_, fun hA B _ _ I hI y f g _ ↦ ?_⟩
  · obtain ⟨f', -, hf, -⟩ := hx B I hI (PUnit.unit : (pointStack k).space.obj _) f 1
      (Subsingleton.elim _ _)
    exact ⟨f', hf⟩
  · obtain ⟨f', hf⟩ := hA I hI f
    exact ⟨f', 1, hf, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The quotient of a point by a group. -/
def classifyingStack (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) : QuotientStack k :=
  mk G ((Functor.const _).obj PUnit)
    (fun _ ↦ { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }) fun _ _ _ ↦ rfl

/-- A point is smooth over its quotient by a group if the group is formally smooth. -/
theorem isSmooth_classifyingStack_iff (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    (x : (classifyingStack k G).Points k) :
    IsSmooth x ↔ ∀ (B : Type) [CommRing B] [Algebra k B] (I : Ideal B), I ^ 2 = ⊥ →
      Function.Surjective (G.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))) := by
  refine ⟨fun hx B _ _ I hI g ↦ ?_, fun hG B _ _ I hI y f g _ ↦ ?_⟩
  · obtain ⟨-, g', -, hg, -⟩ := hx B I hI (PUnit.unit : (classifyingStack k G).space.obj _)
      (Algebra.ofId k _) g rfl
    exact ⟨g', hg⟩
  · obtain ⟨g', hg⟩ := hG B I hI g
    exact ⟨Algebra.ofId k B, g', Subsingleton.elim _ _, hg, rfl⟩

/-- A point of the space as an object of the quotient. -/
def quotientPoint {S : QuotientStack k} (x : S.Points A) : S.groupoid.obj (.of k A) := ⟨(), x⟩

/-- The automorphisms of a point of a quotient are its stabiliser. -/
theorem nonempty_aut_quotientPoint {S : QuotientStack k} (x : S.Points A) :
    Nonempty (Aut (quotientPoint k x) ≃* MulAction.stabilizer (S.Group A) x) :=
  ⟨{ toFun φ := ⟨φ.hom.1, φ.hom.2⟩
     invFun g := (Groupoid.isoEquivHom _ _).symm ⟨g.1, g.2⟩
     left_inv _ := Iso.ext rfl
     right_inv _ := rfl
     map_mul' _ _ := rfl }⟩

theorem nonempty_quotientPoint_iso_iff {S : QuotientStack k} (x y : S.Points A) :
    Nonempty (quotientPoint k x ≅ quotientPoint k y) ↔ ∃ g : S.Group A, g • x = y :=
  (Groupoid.isoEquivHom _ _).nonempty_congr.trans nonempty_subtype

/-- The functor to groupoids that a quotient stack carries is that of its action groupoids. -/
theorem fst_eq_groupoid {k : Type} [CommRing k] (S : QuotientStack k) : S.1 = S.groupoid := by
  obtain ⟨_, G, X, a, h, rfl⟩ := S
  rfl

/-- The objects of the value of a quotient stack at an algebra are the points of the space. Two of
them are isomorphic if they lie in one orbit. The automorphisms of a point are its stabiliser. -/
theorem exists_equiv_points (S : QuotientStack k) : ∃ e : S.1.obj (.of k A) ≃ S.Points A,
    (∀ x y, Nonempty (x ≅ y) ↔ ∃ g : S.Group A, g • e x = e y) ∧
      ∀ x, Nonempty (Aut x ≃* MulAction.stabilizer (S.Group A) (e x)) := by
  obtain ⟨_, G, X, a, h, rfl⟩ := S
  let S := mk G X a h
  exact ⟨⟨fun x : ActionCategory (S.Group A) (S.Points A) ↦ x.back, quotientPoint k (S := S),
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ nonempty_quotientPoint_iso_iff k (S := S) _ _,
    fun _ ↦ nonempty_aut_quotientPoint k (S := S) _⟩

/-- A point of the affine line. -/
def linePoint (x : A) : (lineStack k).Points A := x

theorem isSmooth_linePoint (x : A) : IsSmooth (linePoint k x) ↔
    ∀ (B : Type) [CommRing B] [Algebra k B] (I : Ideal B), I ^ 2 = ⊥ →
      ∀ (y : B) (f : A →ₐ[k] B ⧸ I) (g : (B ⧸ I)ˣ), g * f x = Ideal.Quotient.mk I y →
        ∃ (f' : A →ₐ[k] B) (g' : Bˣ), (Ideal.Quotient.mkₐ k I).comp f' = f ∧
          Units.map (Ideal.Quotient.mk I).toMonoidHom g' = g ∧ g' * f' x = y :=
  Iff.rfl

variable {F : Type} [Field F] [Algebra k F]

/-- A unit modulo an ideal with square zero comes from a unit. -/
theorem isUnit_of_isUnit_quotient {B : Type} [CommRing B] {I : Ideal B} (hI : I ^ 2 = ⊥) {b : B}
    (hb : IsUnit (Ideal.Quotient.mk I b)) : IsUnit b := by
  have : IsLocalHom (Ideal.Quotient.mk I) := isLocalHom_of_le_jacobson_bot I fun b hb ↦
    Ideal.mem_jacobson_bot.2 fun c ↦ IsNilpotent.isUnit_add_one ⟨2, by
      have : (b * c) ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow (I.mul_mem_right c hb) 2
      rwa [hI] at this⟩
  exact isUnit_of_map_unit (Ideal.Quotient.mk I) b hb

/-- Over a field, the quotient of the affine line by the multiplicative group has two points up to
isomorphism. -/
theorem nonempty_linePoint_iso_iff (x y : F) :
    Nonempty (quotientPoint k (linePoint k x) ≅ quotientPoint k (linePoint k y)) ↔
      (x = 0 ↔ y = 0) := by
  rw [nonempty_quotientPoint_iso_iff]
  change (∃ u : Fˣ, u * x = y) ↔ _
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    exact u.mul_right_eq_zero.symm
  · by_cases hx : x = 0
    · exact ⟨1, by rw [hx, h.1 hx, mul_zero]⟩
    · exact ⟨.mk0 (y / x) (div_ne_zero (h.not.1 hx) hx), div_mul_cancel₀ y hx⟩

/-- The orbit of a point of the affine line is open if the point is not zero. -/
theorem isSmooth_linePoint_iff [Algebra.FormallySmooth k F] (x : F) :
    IsSmooth (linePoint k x) ↔ x ≠ 0 := by
  rw [isSmooth_linePoint]
  refine ⟨?_, fun hx B _ _ I hI y f g h ↦ ?_⟩
  · rintro hx rfl
    let I : Ideal (DualNumber F) := Ideal.span {DualNumber.eps}
    have hI : I ^ 2 = ⊥ := by
      rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
    obtain ⟨f', g', -, -, h⟩ := hx (DualNumber F) I hI DualNumber.eps
      ((Ideal.Quotient.mkₐ k I).comp (Algebra.algHom k F (DualNumber F))) 1
      (by
        rw [map_zero, Units.val_one, one_mul]
        exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)).symm)
    rw [map_zero, mul_zero] at h
    exact zero_ne_one congr(TrivSqZeroExt.snd $h)
  · obtain ⟨f', rfl⟩ := Algebra.FormallySmooth.comp_surjective k F I hI f
    let u : Bˣ := (hx.isUnit.map f').unit
    have hy : IsUnit y := by
      refine isUnit_of_isUnit_quotient hI ?_
      rw [← h]
      exact g.isUnit.mul ((hx.isUnit.map f').map (Ideal.Quotient.mk I))
    refine ⟨f', hy.unit * u⁻¹, rfl, ?_, ?_⟩
    · rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul]
      exact Units.ext h.symm
    · change y * (u⁻¹ : Bˣ) * u = y
      simp

/-- The affine line is smooth over its quotient by the multiplicative group. -/
theorem isSmooth_linePoint_X [Algebra.FormallySmooth k F] :
    IsSmooth (linePoint k (Polynomial.X : Polynomial F)) := by
  rw [isSmooth_linePoint]
  intro B _ _ I hI y f g h
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (g : B ⧸ I)
  have hb' : IsUnit b := isUnit_of_isUnit_quotient hI (hb ▸ g.isUnit)
  obtain ⟨e, he⟩ := Algebra.FormallySmooth.comp_surjective k F I hI
    (f.comp (IsScalarTower.toAlgHom k F (Polynomial F)))
  let f' : Polynomial F →ₐ[k] B :=
    { Polynomial.eval₂RingHom e.toRingHom (hb'.unit⁻¹ * y : B) with
      commutes' c := (Polynomial.eval₂_C e.toRingHom _).trans (e.commutes c) }
  have hX : f' Polynomial.X = hb'.unit⁻¹ * y := Polynomial.eval₂_X _ _
  have hu : b * (hb'.unit⁻¹ * y) = y := by rw [← mul_assoc, hb'.mul_val_inv, one_mul]
  refine ⟨f', hb'.unit, AlgHom.coe_ringHom_injective (Polynomial.ringHom_ext (fun a ↦ ?_) ?_),
    Units.ext hb, (congrArg (b * ·) hX).trans hu⟩
  · exact (congrArg (Ideal.Quotient.mk I) (Polynomial.eval₂_C e.toRingHom _)).trans congr($he a)
  · refine (congrArg (Ideal.Quotient.mk I) hX).trans (g.isUnit.mul_right_injective ?_)
    change g * Ideal.Quotient.mk I _ = g * f _
    rw [h, ← hb, ← map_mul, hu]

section Examples

/-- An affine variety, as the quotient by the trivial group. -/
def affineStack (L : Type) [CommRing L] [Algebra k L] : QuotientStack k :=
  mk ((Functor.const _).obj (GrpCat.of PUnit))
    { obj A := L →ₐ[k] A
      map f := ↾f.hom.comp }
    (fun _ ↦ { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }) fun _ _ _ ↦ rfl

/-- The quotient of a discrete space by a discrete group. -/
def discreteStack (G X : Type) [_root_.Group G] [MulAction G X] : QuotientStack k :=
  mk ((Functor.const _).obj (GrpCat.of G)) ((Functor.const _).obj X)
    (fun _ ↦ inferInstanceAs (MulAction G X)) fun _ _ _ ↦ rfl

/-- A quotient stack may have a group that moves points. -/
theorem exists_smul_ne : ∃ (S : QuotientStack k) (g : S.Group k) (x : S.Points k), g • x ≠ x :=
  ⟨discreteStack k (Equiv.Perm Bool) Bool, Equiv.swap true false, true, Bool.false_ne_true⟩

variable {k} {A : Type} [CommRing A] [Algebra k A]

theorem isSmooth_discreteStack {G X : Type} [_root_.Group G] [MulAction G X]
    [Algebra.FormallySmooth k A] (x : X) : IsSmooth (S := discreteStack k G X) (A := A) x := by
  intro B _ _ I hI y f g h
  obtain ⟨f', hf⟩ := Algebra.FormallySmooth.comp_surjective k A I hI f
  exact ⟨f', g, hf, rfl, h⟩

theorem isSmooth_affineStack {L : Type} [CommRing L] [Algebra k L] [Algebra.FormallyUnramified k L]
    [Algebra.FormallySmooth k A] (x : L →ₐ[k] A) : IsSmooth (S := affineStack k L) x := by
  intro B _ _ I hI (y : L →ₐ[k] B) f g h
  obtain ⟨f', rfl⟩ := Algebra.FormallySmooth.comp_surjective k A I hI f
  exact ⟨f', 1, rfl, Subsingleton.elim (α := PUnit) _ _,
    Algebra.FormallyUnramified.comp_injective I hI (by exact h)⟩

/-- The coordinate of a point of the affine line. -/
def lineValue (x : Polynomial k →ₐ[k] A) : A := x Polynomial.X

/-- The inclusion of the origin in the affine line is not smooth. -/
theorem subsingleton_of_isSmooth {x : Polynomial k →ₐ[k] A}
    (hx : IsSmooth (S := affineStack k (Polynomial k)) x) (h : lineValue x = 0) :
    Subsingleton A := by
  let I : Ideal (DualNumber A) := Ideal.span {DualNumber.eps}
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  let c : A →ₐ[k] DualNumber A ⧸ I :=
    (Ideal.Quotient.mkₐ k I).comp (Algebra.algHom k A (DualNumber A))
  obtain ⟨f, g, -, -, h₁⟩ := hx (DualNumber A) I hI
    (Polynomial.aeval (R := k) (DualNumber.eps : DualNumber A)) c 1 (by
      refine Polynomial.algHom_ext (f := (_ : Polynomial k →ₐ[k] DualNumber A ⧸ I))
        (((congrArg c h).trans (map_zero c)).trans ?_)
      refine Eq.symm ((congrArg (Ideal.Quotient.mk I) (Polynomial.aeval_X _)).trans ?_)
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  have h' : f (lineValue x) = DualNumber.eps :=
    (DFunLike.congr_fun (F := Polynomial k →ₐ[k] DualNumber A) h₁ Polynomial.X).trans
      (Polynomial.aeval_X _)
  rw [h, map_zero] at h'
  exact subsingleton_of_zero_eq_one congr(TrivSqZeroExt.snd $h')

end Examples

section FreeAction

variable {k} (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) (S : QuotientStack k)

/-- The product of a quotient stack with a group that acts on itself by translations: if `S` is the
quotient of `Y` by `H`, this is the quotient of `G × Y` by `G × H`. -/
def freeProduct : QuotientStack k :=
  mk { obj := fun A ↦ .of (G.obj A × S.group.obj A)
       map := fun f ↦ GrpCat.ofHom ((G.map f).hom.prodMap (S.group.map f).hom) }
    { obj := fun A ↦ G.obj A × S.space.obj A
      map := fun f ↦ ↾Prod.map (G.map f) (S.space.map f) }
    (fun A ↦
      letI := S.2.2.2.1 A
      { smul := fun g x ↦ (g.1 * x.1, g.2 • x.2)
        one_smul := fun x ↦ Prod.ext (one_mul _) (one_smul _ _)
        mul_smul := fun g h x ↦ Prod.ext (mul_assoc _ _ _) (mul_smul _ _ _) })
    fun f g x ↦ Prod.ext (map_mul (G.map f).hom g.1 x.1) (S.space_map_smul f g.2 x.2)

/-- The projection to the second factor. -/
def freeProjection : Map (freeProduct G S) S where
  onGroup A _ _ := MonoidHom.snd (G.obj (.of k A)) (S.Group A)
  onPoints {A} _ _ (x : G.obj (.of k A) × S.Points A) := x.2
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

theorem isEquivalence_freeProjection : (freeProjection G S).IsEquivalence := fun A _ _ ↦
  ⟨fun x y h e ↦ by
    let x' : G.obj (.of k A) × S.Points A := x
    let y' : G.obj (.of k A) × S.Points A := y
    refine ⟨(y'.1 * x'.1⁻¹, h), ⟨Prod.ext (inv_mul_cancel_right _ _) e, rfl⟩, ?_⟩
    rintro ⟨g, h'⟩ ⟨e', rfl⟩
    exact Prod.ext (eq_mul_inv_of_mul_eq congr(Prod.fst $e')) rfl,
  fun y ↦ ⟨((1, y) : G.obj (.of k A) × S.Points A), 1, one_smul _ y⟩⟩

/-- The quotient of `G × Y` by `G × H` is the quotient of `Y` by `H`. -/
theorem nonempty_groupoid_freeProduct (A : Type) [CommRing A] [Algebra k A] :
    Nonempty ((freeProduct G S).groupoid.obj (.of k A) ≌ S.groupoid.obj (.of k A)) := by
  let Φ : ActionCategory ((freeProduct G S).Group A) ((freeProduct G S).Points A) ⥤
      ActionCategory (S.Group A) (S.Points A) :=
    { obj x := ⟨(), (freeProjection G S).onPoints x.back⟩
      map {x y} g := ⟨(freeProjection G S).onGroup A g.1, congrArg Prod.snd g.2⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  have h := isEquivalence_freeProjection G S A
  have : Φ.Faithful := ⟨fun {x y} g g' e ↦ Subtype.ext ((h.1 x.back y.back (Φ.map g).1
    (Φ.map g).2).unique ⟨g.2, rfl⟩ ⟨g'.2, congrArg Subtype.val e.symm⟩)⟩
  have : Φ.Full := ⟨fun {x y} g ↦ by
    obtain ⟨g', ⟨h₁, h₂⟩, -⟩ := h.1 x.back y.back g.1 g.2
    exact ⟨⟨g', h₁⟩, Subtype.ext h₂⟩⟩
  have : Φ.EssSurj := ⟨fun y ↦ by
    obtain ⟨x, g, hg⟩ := h.2 y.back
    exact ⟨⟨(), x⟩, ⟨(Groupoid.isoEquivHom _ _).symm ⟨g, hg⟩⟩⟩⟩
  have : Φ.IsEquivalence := { }
  exact ⟨Φ.asEquivalence⟩

end FreeAction

end

end WebsterWilliamson.QuotientStack.Sanity
