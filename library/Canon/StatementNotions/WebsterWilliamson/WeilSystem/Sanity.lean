import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FunctionSheaf
import Canon.StatementNotions.WebsterWilliamson.LisseEtale.Sanity
import Canon.StatementNotions.WebsterWilliamson.WeilSystem

/-!
# Tests of the Weil sheaves on a quotient stack

* The functions are a Weil sheaf. Its Frobenius automorphism takes the `q`-th roots of the
  constants, so it is the geometric one.
* The Frobenius automorphism moves the stalks of a Weil sheaf.
-/

namespace WebsterWilliamson.WeilSystem.Sanity

open CategoryTheory QuotientStack LisseEtale QuotientStack.Sanity LisseEtale.Sanity

noncomputable section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

variable (k F) in
/-- The Frobenius automorphism `c ↦ c ^ q` of the field `F`. -/
abbrev frobenius : F ≃ₐ[k] F := FiniteField.frobeniusAlgEquivOfAlgebraic k F

section

variable (V : WeilSystem S F R) (m : ℕᵒᵖ) (p : LisseEtale S F)

/-- The sections of a Weil sheaf. -/
abbrev sections : Type := (V.obj.a.obj m).obj.obj (.op p)

/-- The isomorphism of the sections over the conjugate of a scheme with those over the scheme. -/
def conjMap : sections V m ((conj (frobenius k F).symm).obj p) →ₗ[R] sections V m p :=
  ((V.obj.str.app m).hom.app (.op p)).hom

theorem bijective_conjMap : Function.Bijective (conjMap V m p) := by
  have := V.property
  have : IsIso (V.obj.str.app m) := inferInstance
  have : IsIso ((V.obj.str.app m).hom.app (.op p)) :=
    inferInstanceAs (IsIso (((sheafToPresheaf _ _).map (V.obj.str.app m)).app (.op p)))
  exact ConcreteCategory.bijective_of_isIso ((V.obj.str.app m).hom.app (.op p))

variable {p}

/-- The Frobenius automorphism on the sections over a scheme with a map from its conjugate. -/
def frobeniusMap (f : (conj (frobenius k F).symm).obj p ⟶ p) :
    sections V m p →ₗ[R] sections V m p :=
  (conjMap V m p).comp ((V.obj.a.obj m).obj.map f.op).hom

end

variable (S F) in
/-- The functions, as a Weil sheaf. -/
def functionSystem : WeilSystem S F k :=
  let φ : (frobeniusPullback S F k).obj ((Functor.const _).obj (functionSheaf S F)) ≅
      (Functor.const _).obj (functionSheaf S F) :=
    NatIso.ofComponents fun _ ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents fun p ↦ Iso.refl (ModuleCat.of k p.unop.ring))
  ⟨⟨_, φ.hom⟩, φ.isIso_hom⟩

/-- A constant, as a section of the functions. -/
def constant (m : ℕᵒᵖ) (p : LisseEtale S F) (c : F) : sections (functionSystem S F) m p :=
  p.structureMap c

/-- The Frobenius automorphism of the functions takes the `q`-th roots of the constants. -/
theorem frobeniusMap_constant (m : ℕᵒᵖ) {p : LisseEtale S F}
    (f : (conj (frobenius k F).symm).obj p ⟶ p) (c : F) :
    frobeniusMap (functionSystem S F) m f (constant m p (c ^ Fintype.card k)) = constant m p c :=
  (DFunLike.congr_fun f.comp_structureMap (c ^ Fintype.card k)).trans
    (congrArg p.structureMap ((frobenius k F).symm_apply_apply c))

section Points

variable {L : Type} [CommRing L] [Algebra k L] [Algebra.FormallyUnramified k L]

/-- A geometric point of an étale variety as an object of the site. -/
def geometricPoint (x : L →ₐ[k] F) : LisseEtale (affineStack k L) F :=
  have := formallyEtale (k := k) (F := F)
  ⟨⟨.of k F, AlgHom.id k F, x⟩, .of_surjective _ Function.surjective_id,
    isSmooth_affineStack (A := F) x⟩

/-- The Frobenius automorphism moves the stalks of a Weil sheaf. -/
theorem nonempty_equiv_frobenius (V : WeilSystem (affineStack k L) F R) (m : ℕᵒᵖ) (x : L →ₐ[k] F) :
    Nonempty (sections V m (geometricPoint x) ≃ₗ[R]
      sections V m (geometricPoint ((frobenius k F).toAlgHom.comp x))) := by
  let σ := frobenius k F
  let p := (conj σ.symm).obj (geometricPoint x)
  let q := geometricPoint (σ.toAlgHom.comp x)
  let f : p ⟶ q := .mk (p := p) (q := q) σ.symm.toAlgHom rfl 1
    (AlgHom.ext fun a ↦ (σ.symm_apply_apply (x a)).symm)
  let g : q ⟶ p := .mk (p := q) (q := p) σ.toAlgHom (AlgHom.ext σ.apply_symm_apply) 1 rfl
  let e : p ≅ q := ⟨f, g, Hom.ext (AlgHom.ext σ.symm_apply_apply) rfl,
    Hom.ext (AlgHom.ext σ.apply_symm_apply) rfl⟩
  exact ⟨(LinearEquiv.ofBijective _ (bijective_conjMap V m (geometricPoint x))).symm.trans
    ((V.obj.a.obj m).obj.mapIso e.symm.op).toLinearEquiv⟩

end Points

end

end WebsterWilliamson.WeilSystem.Sanity
