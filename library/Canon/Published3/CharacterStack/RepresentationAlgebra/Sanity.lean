import Canon.Lemmas.Links3.CharacterStack.RepresentationRings
import Canon.Published3.CharacterStack.RepresentationAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the representation algebra of a group

* The algebra classifies the homomorphisms from the group to the points of the group scheme.
* The coordinates of a product of functions are the products of the coordinates.
* The trivial group has one representation, and its algebra is the base ring.
* The coordinates at the unit of the group are constant.
* The representations of the infinite cyclic group are the points of the group scheme, and the
  algebra is that of the functions on it.
* The representation scheme is not reduced in general: for the infinite cyclic group and the group
  scheme of the square roots of one in characteristic two it is a point with a nilpotent function.
* For special linear groups, algebraic groups of matrices and the groups of closed surfaces it is
  the algebra that the library has for them.
-/

namespace Published3.CharacterStack.RepresentationAlgebraSanity

open AffineGroup RepAlgebra HopfAlgebra

universe u v w

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- A homomorphism to the points of the group scheme is the same as a map of algebras. -/
theorem existsUnique_algHom {Γ : Type w} [Group Γ] {R : Type (max u v w)} [CommRing R] [Algebra k R]
    (ρ : Γ →* Points k H R) : ∃! f : RepAlgebra k H Γ →ₐ[k] R, ∀ γ h,
      f (coord γ h) = (ρ γ).hom h :=
  ⟨eval ρ, eval_coord ρ, fun _ hf => algHom_ext fun γ h => (hf γ h).trans (eval_coord ρ γ h).symm⟩

/-- The relations are the polynomials in the coordinates that vanish on the representation algebra;
one of them says that the coordinates of a product of functions are the products of the coordinates.
-/
theorem X_mul_sub_mem_repIdeal {Γ : Type w} [Group Γ] (γ : Γ) (h h' : H) :
    (MvPolynomial.X (γ, h * h') - MvPolynomial.X (γ, h) * MvPolynomial.X (γ, h') :
      MvPolynomial (Γ × H) k) ∈ repIdeal k H Γ :=
  Ideal.Quotient.eq.1 ((map_mul (coordHom γ) h h').trans
    (map_mul (Ideal.Quotient.mk (repIdeal k H Γ)) _ _).symm)

/-- The trivial group has one representation. -/
theorem bijective_algebraMap : Function.Bijective (algebraMap k (RepAlgebra k H Unit)) := by
  let f : RepAlgebra k H Unit →ₐ[k] ULift.{max u v} k := eval 1
  let g : RepAlgebra k H Unit →ₐ[k] RepAlgebra k H Unit :=
    (Algebra.ofId k _).comp (ULift.algEquiv.toAlgHom.comp f)
  have hg : g = AlgHom.id k _ := algHom_ext fun γ h => ext_eval fun R _ _ ρ => by
    have h1 : f (coord γ h) = algebraMap k _ (Coalgebra.counit (R := k) h) := eval_coord 1 γ h
    have h2 : ρ γ = 1 := map_one ρ
    have h3 : g (coord γ h) = algebraMap k _ (Coalgebra.counit (R := k) h) :=
      congrArg (fun c => algebraMap k (RepAlgebra k H Unit) (ULift.algEquiv (R := k) c)) h1
    rw [h3, AlgHom.id_apply, AlgHom.commutes, eval_coord, h2, Points.one_hom_apply]
  refine ⟨fun a b hab => ?_, fun a => ⟨ULift.algEquiv (R := k) (f a), AlgHom.congr_fun hg a⟩⟩
  have h := congrArg f hab
  rw [AlgHom.commutes, AlgHom.commutes] at h
  exact congrArg ULift.down h

/-- All representations send the unit of the group to the unit, where the square root of one is one.
-/
theorem coord_one : (coord 1 (MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)) : RepAlgebra (ZMod 2)
    (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) (Multiplicative ℤ)) = 1 := by
  refine ext_eval fun R _ _ ρ => ?_
  rw [eval_coord, map_one ρ, Points.one_hom_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.counit_single]
  simp

/-- The functions on the representations of the infinite cyclic group are those on the group scheme.
-/
theorem nonempty_algEquiv_int {H : Type (max u v)} [CommRing H] [HopfAlgebra k H] :
    Nonempty (RepAlgebra k H (Multiplicative ℤ) ≃ₐ[k] H) := by
  let ρ : Multiplicative ℤ →* Points k H H := zpowersHom _ (Points.of (AlgHom.id k H))
  let t : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hρ : ρ t = Points.of (AlgHom.id k H) := by simp [ρ, t]
  have h : (Points.map (coordHom t)).comp ρ =
      MonoidHom.mk' (fun γ => Points.of (coordHom γ)) of_coordHom_mul :=
    MonoidHom.ext_mint ((congrArg (Points.map (coordHom t)) hρ).trans rfl)
  refine ⟨AlgEquiv.ofAlgHom (eval ρ) (coordHom t) (AlgHom.ext fun x => ?_)
    (algHom_ext fun γ x => ?_)⟩
  · exact (eval_coord ρ t x).trans (congrArg (fun g => Points.hom g x) hρ)
  · exact (congrArg (coordHom t) (eval_coord ρ γ x)).trans
      (congrArg (fun g => Points.hom g x) (DFunLike.congr_fun h γ))

/-- The square roots of one in characteristic two have a nilpotent function. -/
theorem not_isReduced : ¬ IsReduced (RepAlgebra (ZMod 2)
    (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) (Multiplicative ℤ)) := by
  intro h
  obtain ⟨e⟩ := nonempty_algEquiv_int (k := ZMod 2)
    (H := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
  let T : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) :=
    MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)
  have hT : T * T = 1 := (map_mul _ _ _).symm.trans (map_one _)
  have h2 : (2 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) = 0 :=
    (map_ofNat (algebraMap (ZMod 2) _) 2).symm.trans (map_zero _)
  have hsq : (T - 1) ^ 2 = 0 := by linear_combination hT + (1 - T) * h2
  have h0 : e.symm (T - 1) = 0 := (pow_eq_zero_iff two_ne_zero).1 (by rw [← map_pow, hsq, map_zero])
  have h1 : T = 1 := sub_eq_zero.1 ((map_eq_zero_iff _ e.symm.injective).1 h0)
  exact absurd (MonoidAlgebra.of_injective (h1.trans (map_one _).symm)) (by decide)

/-- The coordinate of the generator is not constant, although the group has only one point in the
field. -/
theorem X_sub_one_notMem_repIdeal :
    (MvPolynomial.X (Multiplicative.ofAdd 1, MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)) - 1 :
      MvPolynomial (Multiplicative ℤ × MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) (ZMod 2)) ∉
        repIdeal (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
          (Multiplicative ℤ) := by
  intro h
  have h0 : coord (Multiplicative.ofAdd 1) (MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)) = (1 :
    RepAlgebra (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) (Multiplicative ℤ)) :=
      Ideal.Quotient.eq.2 h
  have h1 := congrArg (eval (zpowersHom _ (Points.of (AlgHom.id (ZMod 2)
    (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))))) h0
  rw [eval_coord, map_one (eval _), zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
  exact absurd (MonoidAlgebra.of_injective (h1.trans (map_one _).symm)) (by decide)

/-- For the special linear group it is the ring of the library with a generic matrix for each
element of the group. -/
theorem existsUnique_algEquiv_slRepRing (k : Type u) [CommRing k] (n : ℕ) (Γ : Type w) [Group Γ] :
    ∃! e : RepAlgebra k (SpecialLinearFunctions k n) Γ ≃ₐ[k] Skein.SLRepRing k n Γ,
      ∀ γ i j, e (coord γ (SpecialLinearFunctions.entry k n i j)) =
        Ideal.Quotient.mk _ (MvPolynomial.X (γ, i, j)) :=
  CharacterStack.existsUnique_algEquiv_slRepRing k n Γ

/-- For matrices of two rows it is the universal representation ring of the library. -/
theorem exists_algEquiv_repRing (k : Type u) [CommRing k] (Γ : Type w) [Group Γ] :
    ∃ e : RepAlgebra k (SpecialLinearFunctions k 2) Γ ≃ₐ[k] CharacterVariety.RepRing k Γ,
      ∀ γ i j, e (coord γ (SpecialLinearFunctions.entry k 2 i j)) =
        CharacterVariety.RepRing.univMatrix k Γ γ i j := by
  obtain ⟨e, he, -⟩ := CharacterStack.existsUnique_algEquiv_slRepRing k 2 Γ
  obtain ⟨e', he', -⟩ := SharedLemmasB.existsUnique_repRing_equiv_slRepRing k Γ
  exact ⟨e.trans e'.symm, fun γ i j => e'.symm_apply_eq.2 ((he γ i j).trans (he' γ i j).symm)⟩

/-- For an algebraic group of matrices it is the algebra of the library by the matrix entries. -/
theorem exists_algEquiv_representationAlgebra {n k Γ H : Type u} [Fintype n] [DecidableEq n]
    [Field k] [Group Γ] [CommRing H] [HopfAlgebra k H]
    (G : Subgroup (Matrix.GeneralLinearGroup n k))
    (e : ∀ (A : Type u) [CommRing A] [Algebra k A],
      Matrix.GeneralLinearGroup.points G A ≃* Points k H A)
    (he : ∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
      (M : Matrix.GeneralLinearGroup.points G A) (N : Matrix.GeneralLinearGroup.points G B),
      (N : Matrix.GeneralLinearGroup n B) = Matrix.GeneralLinearGroup.map (f : A →+* B) M →
        e B N = Points.map f (e A M)) :
    Nonempty (RepAlgebra k H Γ ≃ₐ[k] Matrix.GeneralLinearGroup.RepresentationAlgebra Γ G) := by
  obtain ⟨a, -⟩ := CharacterStack.exists_algEquiv_representationAlgebra (Γ := Γ) G e he
  exact ⟨a.symm⟩

/-- For the group of a closed surface it is the ring of the library in the coordinates at the
standard generators. -/
theorem existsUnique_algEquiv_surfaceGroup (H : Type u) [CommRing H] [HopfAlgebra ℂ H] (g : ℕ) :
    ∃! e : RepAlgebra ℂ H (SurfaceGroup g) ≃ₐ[ℂ]
        ChainFactorization.ClassicalCharacterVariety.RepRing H g,
      ∀ i x, e (coord (PresentedGroup.of i) x) =
        (ChainFactorization.ClassicalCharacterVariety.repPoint H g i).hom x :=
  CharacterStack.existsUnique_algEquiv_surfaceGroup H g

end Published3.CharacterStack.RepresentationAlgebraSanity
