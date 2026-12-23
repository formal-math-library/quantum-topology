/-
Tests for the first homology of a surface group and the action of its automorphisms.
-/
import Canon.Published2.HeisenbergGroup
import Canon.Published2.SurfaceGroup.Homology
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Tests for the first homology of a surface group

* The class of an element: its values, the universal property of the first homology with
  coefficients, and over the integers the abelianisation.
* The matrix of an endomorphism: its action on classes, composites, inner automorphisms, reduction
  modulo `n`, the Dehn twist about a handle curve, and the intersection form, which every
  endomorphism preserves up to its degree.
-/

namespace Published2.SurfaceGroupHomologySanity

open Published2.SurfaceGroup commutatorElement

/-- A homomorphism sends the relator of the surface group to the product of the commutators of the
images of the generators. -/
theorem map_relator {g : ℕ} {G : Type*} [Group G] (f : FreeGroup (Fin g ⊕ Fin g) →* G) :
    f (_root_.SurfaceGroup.relator g) = (List.ofFn fun i : Fin g =>
      ⁅f (FreeGroup.of (Sum.inl i)), f (FreeGroup.of (Sum.inr i))⁆).prod := by
  rw [_root_.SurfaceGroup.relator, map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => map_commutatorElement f _ _))

section HomologyClass

variable (R : Type*) [Ring R] (g : ℕ)

/-- Value. The class of the generator `a i` or `b i` is the basis vector with this index. -/
theorem homologyClass_of (x : Fin g ⊕ Fin g) :
    homologyClass R g (PresentedGroup.of x) = Multiplicative.ofAdd (Pi.single x 1) :=
  PresentedGroup.toGroup.of _

/-- Property. The first homology with coefficients in `R` is the universal module over `R` with a
homomorphism from the group. -/
theorem existsUnique_linearMap {A : Type*} [AddCommGroup A] [Module R A]
    (f : SurfaceGroup g →* Multiplicative A) :
    ∃! L : (Fin g ⊕ Fin g → R) →ₗ[R] A, ∀ x, (f x).toAdd = L (homologyClass R g x).toAdd := by
  let L : (Fin g ⊕ Fin g → R) →ₗ[R] A :=
    (Pi.basisFun R (Fin g ⊕ Fin g)).constr ℕ fun x => (f (PresentedGroup.of x)).toAdd
  refine ⟨L, fun x => ?_, fun L' h => ?_⟩
  · have h : f = (AddMonoidHom.toMultiplicative L.toAddMonoidHom).comp (homologyClass R g) := by
      refine PresentedGroup.ext fun x => ?_
      rw [MonoidHom.comp_apply, homologyClass_of]
      simp [L]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x)
  · refine (Pi.basisFun R (Fin g ⊕ Fin g)).ext fun x => ?_
    have h1 := h (PresentedGroup.of x)
    rw [homologyClass_of, toAdd_ofAdd] at h1
    simp [L, ← h1]

/-- Property. Over the integers the elements with trivial class are those of the commutator
subgroup, so the first homology is the abelianisation of the group. -/
theorem ker_homologyClass_int : (homologyClass ℤ g).ker = commutator (SurfaceGroup g) := by
  refine le_antisymm (fun x hx => ?_) (Abelianization.commutator_subset_ker _)
  obtain ⟨L, hL, -⟩ := existsUnique_linearMap ℤ g
    (A := Additive (Abelianization (SurfaceGroup g))) Abelianization.of
  have h1 := hL x
  rw [(MonoidHom.mem_ker).1 hx, toAdd_one, map_zero] at h1
  exact (QuotientGroup.eq_one_iff x).1 h1

end HomologyClass

section HomologyMatrix

variable (R : Type*) [CommRing R] {g : ℕ}

/-- Property. The matrix of `φ` sends the class of `x` to the class of `φ x`. -/
theorem homologyMatrix_mulVec (φ : SurfaceGroup g →* SurfaceGroup g) (x : SurfaceGroup g) :
    (homologyMatrix R φ).mulVec (homologyClass R g x).toAdd =
      (homologyClass R g (φ x)).toAdd := by
  have h : (AddMonoidHom.toMultiplicative (homologyMatrix R φ).mulVecLin.toAddMonoidHom).comp
      (homologyClass R g) = (homologyClass R g).comp φ := by
    refine PresentedGroup.ext fun y => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, homologyClass_of]
    exact congrArg Multiplicative.ofAdd (Matrix.mulVec_single_one _ y)
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x)

/-- Property. The matrix of a composite is the product of the matrices. -/
theorem homologyMatrix_comp (φ ψ : SurfaceGroup g →* SurfaceGroup g) :
    homologyMatrix R (φ.comp ψ) = homologyMatrix R φ * homologyMatrix R ψ := by
  ext x y
  exact (congrFun (homologyMatrix_mulVec R φ (ψ (PresentedGroup.of y))) x).symm

/-- Property. An inner automorphism acts trivially on the homology. -/
theorem homologyMatrix_conj (x : SurfaceGroup g) :
    homologyMatrix R (MulAut.conj x).toMonoidHom = 1 := by
  ext y z
  have h : homologyClass R g (x * PresentedGroup.of z * x⁻¹) =
      Multiplicative.ofAdd (Pi.single z 1) := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, homologyClass_of]
  change (homologyClass R g (x * PresentedGroup.of z * x⁻¹)).toAdd y = _
  rw [h, toAdd_ofAdd, Matrix.one_apply, Pi.single_apply]

/-- Property. The matrix over a ring, for instance over `ℤ/n`, is the image of the integral
matrix. -/
theorem homologyMatrix_intCast (φ : SurfaceGroup g →* SurfaceGroup g) :
    (homologyMatrix ℤ φ).map (Int.castRingHom R) = homologyMatrix R φ := by
  have h : (AddMonoidHom.toMultiplicative
      ((Int.castRingHom R).toAddMonoidHom.compLeft (Fin g ⊕ Fin g))).comp (homologyClass ℤ g) =
      homologyClass R g := by
    refine PresentedGroup.ext fun y => ?_
    rw [MonoidHom.comp_apply, homologyClass_of, homologyClass_of]
    refine congrArg Multiplicative.ofAdd (funext fun z => ?_)
    change ((Pi.single y 1 : Fin g ⊕ Fin g → ℤ) z : R) = (Pi.single y 1 : Fin g ⊕ Fin g → R) z
    rw [Pi.single_apply, Pi.single_apply]
    split <;> simp
  ext x y
  exact congrFun (congrArg Multiplicative.toAdd
    (DFunLike.congr_fun h (φ (PresentedGroup.of y)))) x

/-- Value. The Dehn twist about the curve `b i`, which sends `a i` to `a i * b i` and fixes the
other generators, acts on the homology by a transvection. -/
theorem exists_twist_homologyMatrix (i : Fin g) :
    ∃ φ : SurfaceGroup g →* SurfaceGroup g,
      φ (PresentedGroup.of (Sum.inl i)) =
        PresentedGroup.of (Sum.inl i) * PresentedGroup.of (Sum.inr i) ∧
      (∀ x, x ≠ Sum.inl i → φ (PresentedGroup.of x) = PresentedGroup.of x) ∧
      homologyMatrix R φ = Matrix.transvection (Sum.inr i) (Sum.inl i) 1 := by
  let f : Fin g ⊕ Fin g → SurfaceGroup g := Function.update PresentedGroup.of (Sum.inl i)
    (PresentedGroup.of (Sum.inl i) * PresentedGroup.of (Sum.inr i))
  have hf : ∀ r ∈ ({SurfaceGroup.relator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift f r = 1 := by
    rintro _ rfl
    rw [map_relator, ← PresentedGroup.one_of_mem (Set.mem_singleton (SurfaceGroup.relator g)),
      map_relator]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    change ⁅f (Sum.inl j), f (Sum.inr j)⁆ = ⁅PresentedGroup.of (Sum.inl j), PresentedGroup.of _⁆
    rcases eq_or_ne j i with rfl | hj
    · simp only [f, Function.update_self, Function.update_of_ne Sum.inr_ne_inl,
        commutatorElement_def]
      group
    · simp only [f, Function.update_of_ne Sum.inr_ne_inl,
        Function.update_of_ne (Sum.inl_injective.ne hj)]
  have h1 : ∀ x, PresentedGroup.toGroup hf (PresentedGroup.of x) = f x := fun x =>
    PresentedGroup.toGroup.of hf
  refine ⟨PresentedGroup.toGroup hf, (h1 _).trans (Function.update_self _ _ _),
    fun x hx => (h1 x).trans (Function.update_of_ne hx _ _), ?_⟩
  ext x y
  change (homologyClass R g (PresentedGroup.toGroup hf (PresentedGroup.of y))).toAdd x = _
  rw [h1]
  rcases eq_or_ne y (Sum.inl i) with rfl | hy
  · simp only [f, Function.update_self, map_mul, homologyClass_of, toAdd_mul, toAdd_ofAdd]
    simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp only [f, Function.update_of_ne hy, homologyClass_of, toAdd_ofAdd]
    simp [Matrix.transvection, Matrix.one_apply, Pi.single_apply, hy.symm]

end HomologyMatrix

section IntersectionForm

open Published2 Matrix

/-- The central elements of a Heisenberg group. -/
def central {V : Type} [AddCommGroup V] (B : LinearMap.BilinForm ℤ V) :
    Multiplicative ℤ →* HeisenbergGroup B :=
  MonoidHom.mk' (fun s => ((0, s.toAdd) : V × ℤ)) fun s t => by
    change ((0, s.toAdd + t.toAdd) : V × ℤ) = (0 + 0, s.toAdd + t.toAdd + B 0 0)
    rw [map_zero, add_zero, add_zero]

/-- The commutator of two elements of a Heisenberg group is central. -/
theorem commutator_eq_central {V : Type} [AddCommGroup V] (B : LinearMap.BilinForm ℤ V)
    (x y : HeisenbergGroup B) :
    ⁅x, y⁆ = central B (Multiplicative.ofAdd (B x.1 y.1 - B y.1 x.1)) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  change ((x.1 + y.1, x.2 + y.2 + B x.1 y.1) : V × ℤ) =
    (0 + y.1 + x.1, B x.1 y.1 - B y.1 x.1 + y.2 + B 0 y.1 + x.2 + B (0 + y.1) x.1)
  rw [map_zero, LinearMap.zero_apply, zero_add, add_comm x.1]
  congr 1
  ring

variable {g : ℕ}

/-- The vectors of a symplectic basis give homomorphisms to Heisenberg groups, so the images of the
generators under an endomorphism satisfy every bilinear relation that the generators satisfy. -/
theorem sum_eq_zero (φ : SurfaceGroup g →* SurfaceGroup g)
    (B : LinearMap.BilinForm ℤ (Fin g ⊕ Fin g → ℤ))
    (hB : ∑ i : Fin g, (B (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr i) 1) -
      B (Pi.single (Sum.inr i) 1) (Pi.single (Sum.inl i) 1)) = 0) :
    ∑ i : Fin g, (B ((homologyMatrix ℤ φ).col (Sum.inl i)) ((homologyMatrix ℤ φ).col (Sum.inr i)) -
      B ((homologyMatrix ℤ φ).col (Sum.inr i)) ((homologyMatrix ℤ φ).col (Sum.inl i))) = 0 := by
  have key : ∀ x y : Fin g → HeisenbergGroup B, (List.ofFn fun i => ⁅x i, y i⁆).prod =
      central B (Multiplicative.ofAdd (∑ i, (B (x i).1 (y i).1 - B (y i).1 (x i).1))) := by
    intro x y
    simp only [commutator_eq_central]
    rw [ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn]
    rfl
  let s : Fin g ⊕ Fin g → HeisenbergGroup B := fun x => (Pi.single x 1, 0)
  have hs : ∀ r ∈ ({_root_.SurfaceGroup.relator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift s r = 1 := by
    rintro _ rfl
    rw [map_relator, key]
    simp only [FreeGroup.lift_apply_of]
    change central B (Multiplicative.ofAdd (∑ i : Fin g,
      (B (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr i) 1) -
        B (Pi.single (Sum.inr i) 1) (Pi.single (Sum.inl i) 1)))) = 1
    rw [hB, ofAdd_zero, map_one]
  let f : SurfaceGroup g →* HeisenbergGroup B := PresentedGroup.toGroup hs
  let p : HeisenbergGroup B →* Multiplicative (Fin g ⊕ Fin g → ℤ) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd x.1) fun _ _ => rfl
  have hf : p.comp f = homologyClass ℤ g := by
    refine PresentedGroup.ext fun x => ?_
    rw [MonoidHom.comp_apply, homologyClass_of]
    exact congrArg p (PresentedGroup.toGroup.of hs)
  have h1 := key (fun i => f (φ (PresentedGroup.of (Sum.inl i))))
    fun i => f (φ (PresentedGroup.of (Sum.inr i)))
  have h2 := map_relator ((f.comp φ).comp (PresentedGroup.mk {_root_.SurfaceGroup.relator g}))
  rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one] at h2
  have h3 := congrArg Prod.snd (h2.trans h1)
  have h4 : ∀ x, (f (φ (PresentedGroup.of x))).1 = (homologyMatrix ℤ φ).col x := fun x =>
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hf (φ (PresentedGroup.of x)))
  simp only [h4] at h3
  exact h3.symm

/-- Property. An endomorphism multiplies the intersection form of the surface by an integer, its
degree. -/
theorem exists_degree (φ : SurfaceGroup g →* SurfaceGroup g) :
    ∃ d : ℤ, homologyMatrix ℤ φ * J (Fin g) ℤ * (homologyMatrix ℤ φ)ᵀ = d • J (Fin g) ℤ := by
  rcases isEmpty_or_nonempty (Fin g) with h | ⟨⟨k⟩⟩
  · exact ⟨1, Subsingleton.elim _ _⟩
  let E : Fin g ⊕ Fin g → Fin g ⊕ Fin g → LinearMap.BilinForm ℤ (Fin g ⊕ Fin g → ℤ) := fun x y =>
    (LinearMap.proj x).smulRight (LinearMap.proj y)
  have hJ : ∀ N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, ∀ x y, (N * J (Fin g) ℤ * Nᵀ) x y =
      -∑ i, (E x y (N.col (Sum.inl i)) (N.col (Sum.inr i)) -
        E x y (N.col (Sum.inr i)) (N.col (Sum.inl i))) := by
    intro N x y
    simp [E, J, Matrix.mul_apply, Matrix.one_apply, Matrix.col_apply]
    ring
  have h1 : ∀ x y, J (Fin g) ℤ x y =
      -∑ i : Fin g, (E x y (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr i) 1) -
        E x y (Pi.single (Sum.inr i) 1) (Pi.single (Sum.inl i) 1)) := by
    intro x y
    have h := hJ 1 x y
    have h1 : ∀ z, (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).col z = Pi.single z 1 :=
      fun z => funext fun w => Matrix.one_apply.trans (Pi.single_apply z 1 w).symm
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
    simpa only [h1] using h
  refine ⟨-(homologyMatrix ℤ φ * J (Fin g) ℤ * (homologyMatrix ℤ φ)ᵀ) (Sum.inl k) (Sum.inr k),
    Matrix.ext fun x y => ?_⟩
  have h2 := sum_eq_zero φ (E x y + J (Fin g) ℤ x y • E (Sum.inl k) (Sum.inr k)) ?_
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, add_sub_add_comm, ← smul_sub,
      Finset.sum_add_distrib, ← Finset.smul_sum] at h2
    rw [smul_eq_mul] at h2
    rw [Matrix.smul_apply, smul_eq_mul]
    linear_combination hJ (homologyMatrix ℤ φ) x y - h2 +
      J (Fin g) ℤ x y * hJ (homologyMatrix ℤ φ) (Sum.inl k) (Sum.inr k)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, add_sub_add_comm, ← smul_sub,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    have h3 : J (Fin g) ℤ (Sum.inl k) (Sum.inr k) = -1 := by simp [J]
    rw [smul_eq_mul]
    linear_combination h1 x y + J (Fin g) ℤ x y * (h1 (Sum.inl k) (Sum.inr k) - h3)

/-- Property. An automorphism of the group preserves the intersection form up to sign: the matrices
of the mapping classes, with sign `1`, are symplectic. -/
theorem exists_sign (φ : MulAut (SurfaceGroup g)) :
    ∃ d : ℤˣ, homologyMatrix ℤ φ.toMonoidHom * J (Fin g) ℤ * (homologyMatrix ℤ φ.toMonoidHom)ᵀ =
      (d : ℤ) • J (Fin g) ℤ := by
  rcases isEmpty_or_nonempty (Fin g) with h | ⟨⟨k⟩⟩
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨d, hd⟩ := exists_degree φ.toMonoidHom
  obtain ⟨e, he⟩ := exists_degree φ.symm.toMonoidHom
  have h1 : homologyMatrix ℤ φ.toMonoidHom * homologyMatrix ℤ φ.symm.toMonoidHom = 1 := by
    rw [← homologyMatrix_comp, ← homologyMatrix_conj ℤ (1 : SurfaceGroup g)]
    congr 1
    ext x
    simp
  have h2 : d * e = 1 := by
    have h3 : (d * e) • J (Fin g) ℤ = J (Fin g) ℤ := by
      calc (d * e) • J (Fin g) ℤ = e • (d • J (Fin g) ℤ) := by rw [smul_smul, mul_comm]
        _ = homologyMatrix ℤ φ.toMonoidHom * (e • J (Fin g) ℤ) *
            (homologyMatrix ℤ φ.toMonoidHom)ᵀ := by rw [← hd, Matrix.mul_smul, Matrix.smul_mul]
        _ = (homologyMatrix ℤ φ.toMonoidHom * homologyMatrix ℤ φ.symm.toMonoidHom) * J (Fin g) ℤ *
            (homologyMatrix ℤ φ.toMonoidHom * homologyMatrix ℤ φ.symm.toMonoidHom)ᵀ := by
          rw [← he, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        _ = J (Fin g) ℤ := by rw [h1, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    have h4 := congrFun (congrFun h3 (Sum.inr k)) (Sum.inl k)
    simpa [J] using h4
  exact ⟨Units.mkOfMulEqOne d e h2, hd⟩

end IntersectionForm

end Published2.SurfaceGroupHomologySanity
