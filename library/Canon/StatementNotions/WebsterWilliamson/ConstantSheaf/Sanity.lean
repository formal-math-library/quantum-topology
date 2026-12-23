import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AdicQuotients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Etale.RootFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantConstructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantPresheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf
import Canon.StatementNotions.WebsterWilliamson.WeilSystem.Sanity

/-!
# Tests of the constant Weil sheaves

* The constant sheaves are the sheafifications of the constant presheaves, as in Mathlib.
* The sections on a connected scheme are the elements of the module, and the geometric Frobenius
  automorphism acts on them by the given automorphism. This determines the Weil structure.
* With values in the quotients of the integers of a finite extension of `ℚ_ℓ` by the powers of `ℓ`,
  a constant sheaf is a constructible `ℓ`-adic sheaf. It has only one Weil structure for which the
  Frobenius automorphism acts trivially. This is the constant sheaf of the source.
* The roots of unity are the constant sheaf on which the geometric Frobenius automorphism takes
  `q`-th roots. This automorphism is the square of the one for the half Tate sheaf.
-/

namespace WebsterWilliamson.Weil.Sanity

open CategoryTheory QuotientStack WeilSystem.Sanity

noncomputable section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M)
  {m : ℕᵒᵖ}

section Connected

variable (m) (p : LisseEtale S F)

/-- A constant section. -/
def const (x : M.obj m) : sections (constantSystem S F θ) m p := LocallyConstant.const _ x

/-- The sections on a connected scheme are constant. -/
theorem bijective_const [ConnectedSpace (PrimeSpectrum p.ring)] :
    Function.Bijective (const θ m p) := by
  let P := Classical.arbitrary (PrimeSpectrum p.ring)
  refine ⟨fun x y h ↦ DFunLike.congr_fun
    (F := LocallyConstant (PrimeSpectrum p.ring) (M.obj m)) h P, fun s ↦ ?_⟩
  let s' : LocallyConstant (PrimeSpectrum p.ring) (M.obj m) := s
  exact ⟨s' P, (s'.eq_const P).symm⟩

variable {p}

/-- The geometric Frobenius automorphism acts on the constant sections by the given automorphism. -/
theorem frobeniusMap_const (f : (LisseEtale.conj (frobenius k F).symm).obj p ⟶ p) (x : M.obj m) :
    frobeniusMap (constantSystem S F θ) m f (const θ m p x) = const θ m p (θ.hom.app m x) := rfl

end Connected

variable (S F R) in
/-- The constant sheaves are those of Mathlib, the sheaves that belong to the constant
presheaves. -/
theorem nonempty_constantSheaf_iso : Nonempty (constantSheaf S F R ≅
    CategoryTheory.constantSheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) :=
  Weil.nonempty_constantSheaf_iso S F R

/-- A Weil structure on a constant sheaf is determined by its values at the constant sections. So
there is only one on which the Frobenius automorphism acts trivially. -/
theorem eq_str_constantSystem
    (φ : (frobeniusPullback S F R).obj (M ⋙ constantSheaf S F R) ⟶ M ⋙ constantSheaf S F R)
    (h : ∀ (m : ℕᵒᵖ) (p : LisseEtale S F) (x : M.obj m), (φ.app m).hom.app (.op p)
      (LocallyConstant.const (PrimeSpectrum p.ring) x) =
        LocallyConstant.const (PrimeSpectrum p.ring) (θ.hom.app m x)) :
    φ = (constantSystem S F θ).obj.str := by
  refine NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))))
  let s' : LocallyConstant (PrimeSpectrum p.unop.ring) (M.obj m) := s
  let t (s : LocallyConstant (PrimeSpectrum p.unop.ring) (M.obj m)) :
    LocallyConstant (PrimeSpectrum p.unop.ring) (M.obj m) := (φ.app m).hom.app p s
  change t s' = s'.map (θ.hom.app m)
  refine LocallyConstant.ext fun P ↦ ?_
  obtain ⟨q, f, Q, -, rfl, hs⟩ := exists_comap_eq_const s' P
  have h₁ : (t s').comap (spectrumMap f) = .const _ (θ.hom.app m (s' (spectrumMap f Q))) :=
    (congr($((φ.app m).hom.naturality f.op) s)).symm.trans
      ((congrArg ((φ.app m).hom.app (.op q)) hs).trans (h m q _))
  exact DFunLike.congr_fun h₁ Q

section Source

open QuotientStack StatementNotions.WebsterWilliamson

variable (S F) {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

/-- The constant sheaf of the source is a constructible `ℓ`-adic sheaf. -/
theorem isConstructible_constantSystem (θ : Aut (adicQuotients ℓ (IntegerRing E))) :
    IsConstructible ℓ (constantSystem S F θ).obj.a :=
  isConstructible_comp_constantSheaf S F (finite_quotient_span_pow ℓ _)
    (fun m ↦ (surjective_quotients ℓ m.le_succ).1) fun m ↦ (surjective_quotients ℓ m.le_succ).2

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- The constant sheaf of the source has only one Weil structure for which the Frobenius
automorphism acts trivially. -/
theorem existsUnique_str :
    let M := adicQuotients ℓ (IntegerRing E) ⋙ constantSheaf S F (IntegerRing E)
    ∃! φ : (frobeniusPullback S F (IntegerRing E)).obj M ⟶ M,
      ∀ (m : ℕᵒᵖ) (p : LisseEtale S F) (x : (adicQuotients ℓ (IntegerRing E)).obj m),
        (φ.app m).hom.app (.op p) (LocallyConstant.const (PrimeSpectrum p.ring) x) =
          LocallyConstant.const (PrimeSpectrum p.ring) x :=
  ⟨(constantSystem S F (Iso.refl (adicQuotients ℓ (IntegerRing E)))).obj.str, fun _ _ _ ↦ rfl,
    fun φ h ↦ eq_str_constantSystem (Iso.refl _) φ h⟩

end Source

section RootsOfUnity

variable {n : ℕ} [NeZero n] (hF : (primitiveRoots n F).Nonempty)

/-- The roots of unity on a scheme over a quotient stack. -/
abbrev roots (n : ℕ) (p : LisseEtale S F) : Type := Additive (rootsOfUnity n p.ring)

/-- The restriction of roots of unity. -/
def rootMap (n : ℕ) {p q : LisseEtale S F} (f : p ⟶ q) : roots n q →+ roots n p :=
  (restrictRootsOfUnity f.algHom n).toAdditive

/-- The values of a root of unity at the points of a scheme over a quotient stack. -/
def rootValues (p : LisseEtale S F) :
    roots n p →+ LocallyConstant (PrimeSpectrum p.ring) (Additive (rootsOfUnity n F)) :=
  rootsOfUnity.toFunction hF p.structureMap.toRingHom

theorem rootValues_apply_eq_iff {p : LisseEtale S F} {u : roots n p} {P : PrimeSpectrum p.ring}
    {ξ : Additive (rootsOfUnity n F)} : rootValues hF p u P = ξ ↔
      ((u.toMul : p.ringˣ) : p.ring) - p.structureMap (ξ.toMul : Fˣ) ∈ P.asIdeal :=
  rootsOfUnity.toFunction_apply_eq_iff hF _

theorem rootValues_rootMap {p q : LisseEtale S F} (f : p ⟶ q) (u : roots n q)
    (P : PrimeSpectrum p.ring) :
    rootValues hF p (rootMap n f u) P = rootValues hF q u (spectrumMap f P) := by
  have h : f.algHom _ ∈ P.asIdeal :=
    (rootValues_apply_eq_iff hF (u := u) (P := spectrumMap f P)).1 rfl
  rw [map_sub] at h
  refine (rootValues_apply_eq_iff hF).2 ?_
  rw [← f.comp_structureMap]
  exact h

theorem rootValues_conj (p : LisseEtale S F) (u : roots n p) (P : PrimeSpectrum p.ring) :
    rootValues hF ((LisseEtale.conj (frobenius k F).symm).obj p) u P =
      Fintype.card k • rootValues hF p u P := by
  have h := (rootValues_apply_eq_iff hF (u := u) (P := P)).1 rfl
  rw [← (frobenius k F).symm_apply_apply (Units.val _)] at h
  exact (rootValues_apply_eq_iff hF).2 h

/-- The section of a constant Weil sheaf that belongs to a root of unity. -/
def rootSection (i : Additive (rootsOfUnity n F) →+ M.obj m) (p : LisseEtale S F) :
    roots n p →+ sections (constantSystem S F θ) m p :=
  (LocallyConstant.mapAddMonoidHom i).comp (rootValues hF p)

theorem map_rootSection (i : Additive (rootsOfUnity n F) →+ M.obj m) {p q : LisseEtale S F}
    (f : p ⟶ q) (u : roots n q) : ((constantSystem S F θ).obj.a.obj m).obj.map f.op
      (rootSection θ hF i q u) = rootSection θ hF i p (rootMap n f u) :=
  LocallyConstant.ext fun P ↦ congrArg i (rootValues_rootMap hF f u P).symm

theorem conjMap_rootSection (i : Additive (rootsOfUnity n F) →+ M.obj m)
    (hi : ∀ ξ, θ.hom.app m (Fintype.card k • i ξ) = i ξ) (p : LisseEtale S F) (u : roots n p) :
    conjMap (constantSystem S F θ) m p
      (rootSection θ hF i ((LisseEtale.conj (frobenius k F).symm).obj p) u) =
        rootSection θ hF i p u :=
  LocallyConstant.ext fun P ↦
    (congrArg (fun ξ ↦ θ.hom.app m (i ξ)) (rootValues_conj hF p u P)).trans
      ((congrArg (θ.hom.app m) (map_nsmul i _ _)).trans (hi _))

theorem injective_rootSection {i : Additive (rootsOfUnity n F) →+ M.obj m}
    (hi : Function.Injective i) (p : LisseEtale S F) :
    Function.Injective (rootSection θ hF i p) := fun _ _ h ↦
  (rootsOfUnity.bijective_toFunction hF _).1
    (LocallyConstant.ext fun P ↦ hi (LocallyConstant.congr_fun h P))

theorem bijective_rootSection {i : Additive (rootsOfUnity n F) →+ M.obj m}
    (hi : Function.Bijective i) (p : LisseEtale S F) :
    Function.Bijective (rootSection θ hF i p) :=
  (LocallyConstant.congrRight (AddEquiv.ofBijective i hi).toEquiv).bijective.comp
    (rootsOfUnity.bijective_toFunction hF _)

/-- The roots of unity are the constant Weil sheaf with the roots of unity of `F` as its value, on
which the geometric Frobenius automorphism takes the `q`-th roots. -/
theorem exists_equiv_roots (hF : (primitiveRoots n F).Nonempty)
    (i : Additive (rootsOfUnity n F) ≃+ M.obj m)
    (hi : ∀ ξ, θ.hom.app m (Fintype.card k • i ξ) = i ξ) :
    ∃ e : ∀ p : LisseEtale S F, roots n p ≃+ sections (constantSystem S F θ) m p,
      (∀ (p q : LisseEtale S F) (f : p ⟶ q) (u : roots n q),
        ((constantSystem S F θ).obj.a.obj m).obj.map f.op (e q u) = e p (rootMap n f u)) ∧
      ∀ (p : LisseEtale S F) (u : roots n p), conjMap (constantSystem S F θ) m p
        (e ((LisseEtale.conj (frobenius k F).symm).obj p) u) = e p u :=
  ⟨fun p ↦ .ofBijective _ (bijective_rootSection θ hF (i := i.toAddMonoidHom) i.bijective p),
    fun _ _ f u ↦ map_rootSection θ hF i.toAddMonoidHom f u,
    fun p u ↦ conjMap_rootSection θ hF i.toAddMonoidHom hi p u⟩

/-- On the half Tate sheaf the geometric Frobenius automorphism acts by a square root `s` of `q⁻¹`.
The constant sheaf with the square of this automorphism is the Tate sheaf: the roots of unity. -/
theorem exists_equiv_roots_of_sq (hF : (primitiveRoots n F).Nonempty)
    (i : Additive (rootsOfUnity n F) ≃+ M.obj m) {s : R} (hs : Fintype.card k * s ^ 2 = 1)
    (hθ : ∀ x : M.obj m, θ.hom.app m x = s • x) :
    ∃ e : ∀ p : LisseEtale S F, roots n p ≃+ sections (constantSystem S F (θ ≪≫ θ)) m p,
      (∀ (p q : LisseEtale S F) (f : p ⟶ q) (u : roots n q),
        ((constantSystem S F (θ ≪≫ θ)).obj.a.obj m).obj.map f.op (e q u) = e p (rootMap n f u)) ∧
      ∀ (p : LisseEtale S F) (u : roots n p), conjMap (constantSystem S F (θ ≪≫ θ)) m p
        (e ((LisseEtale.conj (frobenius k F).symm).obj p) u) = e p u :=
  exists_equiv_roots (θ ≪≫ θ) hF i fun ξ ↦ by
    change θ.hom.app m (θ.hom.app m _) = _
    rw [hθ, hθ, smul_smul, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← sq, mul_comm, hs, one_smul]

end RootsOfUnity

end

end WebsterWilliamson.Weil.Sanity
