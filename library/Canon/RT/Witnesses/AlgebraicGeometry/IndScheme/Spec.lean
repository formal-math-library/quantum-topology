import Canon.AlgebraicGeometry.IndScheme.Spec
import Canon.AlgebraicGeometry.IndScheme.Spec.Sanity
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Sites.Fpqc

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.IndScheme.Spec

universe u

section AffineLine

/-- The polynomial-ring functor `R ↦ R[t]` on commutative rings. -/
def polynomialFunctor : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj R := CommRingCat.of (Polynomial R)
  map φ := CommRingCat.ofHom (Polynomial.mapRingHom φ.hom)
  map_id R := by ext : 1; exact Polynomial.mapRingHom_id
  map_comp φ ψ := by ext : 1; exact (Polynomial.mapRingHom_comp ψ.hom φ.hom).symm

/-- The constants `R → R[t]`. -/
def polynomialC : 𝟭 CommRingCat.{u} ⟶ polynomialFunctor where
  app R := CommRingCat.ofHom Polynomial.C
  naturality R S φ := by
    ext : 1; exact (Polynomial.mapRingHom_comp_C φ.hom).symm

/-- Base change of a polynomial ring: `S[t] = S ⊗_R R[t]` is a pushout of commutative rings. -/
theorem isPushout_polynomialC {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    IsPushout (polynomialC.app R) φ (polynomialFunctor.map φ) (polynomialC.app S) := by
  algebraize [φ.hom, Polynomial.mapRingHom φ.hom]
  exact (CommRingCat.isPushout_of_isPushout R S (Polynomial R) (Polynomial S)).flip

/-- The relative affine line `𝔸¹_Y = ⸢Spec_Y⸣(O_Y[t])` over a prestack `Y`: the quasi-coherent
algebra `Γ(S, y^*R) = O(S)[t]` with structure maps the constants. -/
def affineLineAlgebra (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    Prestack.QCohAlgebra AffineScheme.Γ Y where
  obj := (CostructuredArrow.proj yoneda Y).op ⋙ AffineScheme.Γ ⋙ polynomialFunctor
  unit := Functor.whiskerLeft ((CostructuredArrow.proj yoneda Y).op ⋙ AffineScheme.Γ) polynomialC
  isPushout _ _ _ := isPushout_polynomialC _

/-- The affine line `𝔸¹_ℤ = Spec ℤ[x]` as a prestack. -/
def affineLineZ : AffineScheme.{0}ᵒᵖ ⥤ Type :=
  yoneda.obj (AffineScheme.of (Spec (CommRingCat.of (Polynomial ℤ))))

/-- The relative affine line `𝔸¹ × 𝔸¹ = ⸢Spec_{𝔸¹}⸣(O[t]) → 𝔸¹` over `Y = Spec ℤ[x]`:
`Γ(S, y^*R) = O(S)[t]` (GLC III §C.4.3). -/
def affineLineOverAffineLine : Prestack.QCohAlgebra AffineScheme.Γ affineLineZ :=
  affineLineAlgebra affineLineZ

end AffineLine

section Translation

/-- The additive group `𝔾_a`, `S ↦ (O(S), +)`, written multiplicatively. -/
def additiveGroup : AffineScheme.{u}ᵒᵖ ⥤ GrpCat.{u} where
  obj S := GrpCat.of (Multiplicative (AffineScheme.Γ.obj S))
  map f := GrpCat.ofHom
    (AddMonoidHom.toMultiplicative (AffineScheme.Γ.map f).hom.toAddMonoidHom)
  map_id S := by ext g; simp
  map_comp f g := by ext x; simp

/-- The affine line `𝔸¹`, `S ↦ O(S)`. -/
def affineLine : AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  AffineScheme.Γ ⋙ forget CommRingCat

/-- The affine plane `𝔸²`, `S ↦ O(S) × O(S)`. -/
def affinePlane : AffineScheme.{u}ᵒᵖ ⥤ Type u where
  obj S := AffineScheme.Γ.obj S × AffineScheme.Γ.obj S
  map f := TypeCat.ofHom (Prod.map (AffineScheme.Γ.map f) (AffineScheme.Γ.map f))
  map_id S := by ext x <;> simp
  map_comp f g := by ext x <;> simp

/-- The diagonal translation action of `𝔾_a` on `𝔸²`: `t · (a, b) = (a + t, b + t)`. -/
def diagonalTranslation (S : AffineScheme.{u}ᵒᵖ) (g : Multiplicative (AffineScheme.Γ.obj S))
    (x : AffineScheme.Γ.obj S × AffineScheme.Γ.obj S) : affinePlane.obj S :=
  (x.1 + Multiplicative.toAdd g, x.2 + Multiplicative.toAdd g)

/-- The difference map `𝔸² → 𝔸¹`, `(a, b) ↦ b - a`. -/
def difference : affinePlane.{u} ⟶ affineLine where
  app S := TypeCat.ofHom fun x => x.2 - x.1
  naturality S T f := by
    ext x
    change AffineScheme.Γ.map f x.2 - AffineScheme.Γ.map f x.1 =
      AffineScheme.Γ.map f (x.2 - x.1)
    rw [map_sub]

/-- `𝔸¹` is represented by `Spec ℤ[X]`: `Hom(X, Spec ℤ[X]) ≅ Γ(X, ⊤)`, naturally in `X`. -/
def yonedaAffineLineIso :
    yoneda.obj (Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))) ≅
      Scheme.Γ ⋙ forget CommRingCat.{u} :=
  NatIso.ofComponents
    (fun X => ((AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}).trans
      (Equiv.funUnique PUnit.{u + 1} _)).toIso)
    (fun {X Y} f => by
      ext g
      change AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} (f.unop ≫ g) PUnit.unit =
        Scheme.Γ.map f (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1} g PUnit.unit)
      rw [AffineSpace.toSpecMvPolyIntEquiv_comp, Scheme.Γ_map]
      rfl)

/-- A presheaf on schemes that is an fppf sheaf restricts to an étale sheaf on affines. -/
theorem isEtaleSheaf_of_isSheaf_fppf (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hF : Presieve.IsSheaf Scheme.fppfTopology F) :
    IsEtaleSheaf (AffineScheme.forgetToScheme.op ⋙ F) := by
  intro S J T g hg hs q hq
  have hmem : Presieve.ofArrows (fun j => AffineScheme.forgetToScheme.obj (T j))
      (fun j => AffineScheme.forgetToScheme.map (g j)) ∈
        Scheme.fppfPrecoverage (AffineScheme.forgetToScheme.obj S) := by
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun s => ?_, fun j => ?_⟩
    · obtain ⟨j, t, ht⟩ := hs s
      exact ⟨j, t, ht⟩
    · have := hg j
      exact ⟨inferInstance, inferInstance⟩
  have hsh := (Presieve.isSheafFor_iff_generate _).2
    (hF _ (Precoverage.generate_mem_toGrothendieck hmem))
  rw [Presieve.isSheafFor_arrows_iff_pullbacks] at hsh
  refine hsh q fun j j' => ?_
  have : ∀ X : AffineScheme.{u}, IsAffine (AffineScheme.forgetToScheme.obj X) :=
    fun X => isAffine_affineScheme X
  let W : AffineScheme.{u} := AffineScheme.of (Limits.pullback
    (AffineScheme.forgetToScheme.map (g j)) (AffineScheme.forgetToScheme.map (g j')))
  let a : W ⟶ T j := AffineScheme.ofHom (Limits.pullback.fst _ _)
  let b : W ⟶ T j' := AffineScheme.ofHom (Limits.pullback.snd _ _)
  exact hq j j' W a b
    (AffineScheme.forgetToScheme.map_injective ((AffineScheme.forgetToScheme.map_comp a (g j)).trans
      (Limits.pullback.condition.trans (AffineScheme.forgetToScheme.map_comp b (g j')).symm)))

/-- The affine line `𝔸¹`, `S ↦ O(S)`, is an étale sheaf on affine schemes. -/
theorem isEtaleSheaf_affineLine : IsEtaleSheaf affineLine.{u} :=
  isEtaleSheaf_of_isSheaf_fppf (Scheme.Γ ⋙ forget CommRingCat.{u})
    (Presieve.isSheaf_iso _ yonedaAffineLineIso
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _))

/-- `𝔸¹ = 𝔸²/𝔾_a`, the quotient of the plane by diagonal translation, with quotient map
`(a, b) ↦ b - a` (a Zariski-trivial `𝔾_a`-torsor, split by `q ↦ (0, q)`; GLC III §4.4.3). -/
theorem isEtaleQuotient_difference :
    IsEtaleQuotient additiveGroup.{u} diagonalTranslation difference where
  act_naturality S T f g x := by
    have e : ∀ a : AffineScheme.Γ.obj S,
        AffineScheme.Γ.map f (a + Multiplicative.toAdd (α := AffineScheme.Γ.obj S) g) =
          AffineScheme.Γ.map f a +
            Multiplicative.toAdd (α := AffineScheme.Γ.obj T) (additiveGroup.map f g) :=
      fun a => map_add _ _ _
    exact Prod.ext (e x.1) (e x.2)
  one_act S x := by
    change (x.1 + Multiplicative.toAdd (1 : Multiplicative (AffineScheme.Γ.obj S)),
      x.2 + Multiplicative.toAdd (1 : Multiplicative (AffineScheme.Γ.obj S))) = x
    rw [toAdd_one, add_zero, add_zero]
    rfl
  mul_act S g h x := by
    have e : ∀ (g h : Multiplicative (AffineScheme.Γ.obj S)) (a : AffineScheme.Γ.obj S),
        a + Multiplicative.toAdd (g * h) = a + Multiplicative.toAdd h + Multiplicative.toAdd g :=
      fun g h a => by rw [toAdd_mul, add_assoc, add_comm (Multiplicative.toAdd g)]
    exact Prod.ext (e g h x.1) (e g h x.2)
  map_act S g x := by
    exact add_sub_add_right_eq_sub (x.2 : AffineScheme.Γ.obj S) x.1
      (Multiplicative.toAdd (g : Multiplicative (AffineScheme.Γ.obj S)))
  isSheaf := isEtaleSheaf_affineLine
  existsUnique S x y h := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    change (b : AffineScheme.Γ.obj S) - a = d - c at h
    refine ⟨Multiplicative.ofAdd (c - a), ?_,
      fun (g : Multiplicative (AffineScheme.Γ.obj S)) hg => ?_⟩
    · change (a + (c - a), b + (c - a)) = (c, d)
      ext
      · exact add_sub_cancel a c
      · change b + (c - a) = d
        linear_combination h
    · have h1 : a + Multiplicative.toAdd g = c := congrArg Prod.fst hg
      change g = Multiplicative.ofAdd (c - a)
      rw [← h1, add_sub_cancel_left]
      rfl
  locallySurjective S q := ⟨PUnit.{u + 1}, fun _ => S, fun _ => 𝟙 S,
    fun _ => by
      show Etale (AffineScheme.forgetToScheme.map (𝟙 S))
      rw [CategoryTheory.Functor.map_id]; infer_instance,
    fun s => ⟨PUnit.unit, s, by simp⟩, fun _ => ⟨((0 : AffineScheme.Γ.obj (op S)), q), by
      change (show AffineScheme.Γ.obj (op S) from q) - 0 = affineLine.map (𝟙 S).op q
      rw [sub_zero]
      simp
      rfl⟩⟩

end Translation

end RT.Witnesses.AlgebraicGeometry.IndScheme.Spec
