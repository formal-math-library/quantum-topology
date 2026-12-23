import Canon.Skein.CharacterVariety.Universal
import Canon.CharacterVariety.CharRing

/-!
# Tests for the universal representation algebra and the universal character ring

The universal property, the trivial group, invariance under conjugation, the traces as elements of
the character ring, an element outside it, and the agreement with `CharacterVariety.CharRing`.
-/

namespace Skein

open Matrix
open scoped MatrixGroups

section Rings

variable {G : Type} [Group G]

/-- `h_ρ(x^g_{ij}) = ρ(g)_{ij}`. -/
private theorem lift_mk_X {S : Type} [CommRing S] [Algebra ℂ S] (ρ : G →* SL(2, S))
    (x : G × Fin 2 × Fin 2) :
    SLRepRing.lift ρ (Ideal.Quotient.mk (slRepIdeal ℂ 2 G) (MvPolynomial.X x)) =
      (ρ x.1 : Matrix (Fin 2) (Fin 2) S) x.2.1 x.2.2 :=
  MvPolynomial.aeval_X (R := ℂ)
    (fun y : G × Fin 2 × Fin 2 => (ρ y.1 : Matrix (Fin 2) (Fin 2) S) y.2.1 y.2.2) x

/-- Universal property of `A[G]`: every `ρ : G → SL₂(A)` is `SL₂(h) ∘ ρ_G` for a unique `h`. -/
theorem sl2RepAlgebra_universal {A : Type} [CommRing A] [Algebra ℂ A] (ρ : G →* SL(2, A)) :
    ∃! h : SL2RepAlgebra G →ₐ[ℂ] A,
      (SpecialLinearGroup.map h.toRingHom).comp (universalRep ℂ 2 G) = ρ := by
  refine ⟨SLRepRing.lift ρ, ?_, fun h hh => ?_⟩
  · ext g i j
    exact lift_mk_X ρ (g, i, j)
  · refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun x => ?_)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [lift_mk_X]
    exact congrArg (fun (φ : G →* SL(2, A)) => (φ x.1 : Matrix (Fin 2) (Fin 2) A) x.2.1 x.2.2) hh

/-- On `A[1]`, `x = h_{ρ₀}(x)`. -/
private theorem unit_key (x : SL2RepAlgebra Unit) :
    algebraMap ℂ _ (SLRepRing.lift (1 : Unit →* SL(2, ℂ)) x) = x := by
  have h : (Algebra.ofId ℂ (SL2RepAlgebra Unit)).comp (SLRepRing.lift 1) = AlgHom.id ℂ _ := by
    refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun x => ?_)
    obtain ⟨⟨⟩, i, j⟩ := x
    have hj : (Ideal.Quotient.mk (slRepIdeal ℂ 2 Unit) (MvPolynomial.X ((), i, j)) :
        SL2RepAlgebra Unit) = (1 : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra Unit)) i j :=
      congrArg (fun (M : SL(2, SL2RepAlgebra Unit)) =>
        (M : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra Unit)) i j)
        (map_one (universalRep ℂ 2 Unit))
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply,
      AlgHom.id_apply, hj]
    fin_cases i <;> fin_cases j <;> simp
  exact DFunLike.congr_fun h x

/-- For the trivial group, `A[G] ≅ ℂ`. -/
theorem sl2RepAlgebra_trivial : Nonempty (SL2RepAlgebra Unit ≃ₐ[ℂ] ℂ) :=
  ⟨AlgEquiv.ofBijective (SLRepRing.lift (1 : Unit →* SL(2, ℂ)))
    ⟨fun x y hxy => by
      have := congrArg (algebraMap ℂ (SL2RepAlgebra Unit)) hxy
      rwa [unit_key, unit_key] at this,
    fun z => ⟨algebraMap ℂ _ z, AlgHom.commutes _ z⟩⟩⟩

/-- For the trivial group, `A[G]^{GL₂(ℂ)} = ℂ`. -/
theorem sl2CharacterRing_trivial : Function.Bijective (algebraMap ℂ (sl2CharacterRing Unit)) := by
  refine ⟨fun a b hab => ?_, fun x => ⟨SLRepRing.lift 1 (x : SL2RepAlgebra Unit), Subtype.ext ?_⟩⟩
  · have := congrArg (fun y : sl2CharacterRing Unit =>
      SLRepRing.lift (1 : Unit →* SL(2, ℂ)) (y : SL2RepAlgebra Unit)) hab
    simpa using this
  · simpa using unit_key (x : SL2RepAlgebra Unit)

/-- Elements of `A[G]^{GL₂(ℂ)}` take the same value at conjugate representations. -/
theorem sl2CharacterRing_conj_invariant (x : SL2RepAlgebra G) (hx : x ∈ sl2CharacterRing G)
    (ρ : G →* SL(2, ℂ)) (A : GL (Fin 2) ℂ) :
    SLRepRing.lift (conjRep A ρ) x = SLRepRing.lift ρ x := by
  have key : (SLRepRing.lift ρ).comp (conjAction ℂ 2 G A) = SLRepRing.lift (conjRep A ρ) := by
    refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun ⟨g, i, j⟩ => ?_)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, conjAction, lift_mk_X]
    have hm : ∀ M : GL (Fin 2) ℂ, (SLRepRing.lift ρ).toRingHom.mapMatrix
        ((GeneralLinearGroup.map (algebraMap ℂ (SL2RepAlgebra G)) M :
          GL (Fin 2) (SL2RepAlgebra G)) : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) =
        ((GeneralLinearGroup.map (algebraMap ℂ ℂ) M : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
      intro M; ext a b; simp
    have hu : (SLRepRing.lift ρ).toRingHom.mapMatrix
        (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) =
          (ρ g : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; exact lift_mk_X ρ (g, a, b)
    change (SLRepRing.lift ρ).toRingHom.mapMatrix
      ((((GeneralLinearGroup.map (algebraMap ℂ (SL2RepAlgebra G)) A)⁻¹ :
          GL (Fin 2) (SL2RepAlgebra G)) : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) *
        (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) *
        ((GeneralLinearGroup.map (algebraMap ℂ (SL2RepAlgebra G)) A :
          GL (Fin 2) (SL2RepAlgebra G)) : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G))) i j = _
    rw [map_mul, map_mul, ← map_inv, hm, hm, hu]
    rfl
  have hA : conjAction ℂ 2 G A x = x :=
    (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 hx A)
  rw [← key, AlgHom.comp_apply, hA]

end Rings

section CharacterRingValues

variable {G : Type} [Group G]

/-- The trace of the universal matrix of every `g` lies in `A[G]^{GL₂(ℂ)}`. -/
theorem trace_universalRep_mem_sl2CharacterRing (g : G) :
    Matrix.trace (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) ∈
      sl2CharacterRing G :=
  (characterTrace ℂ 2 G g).2

/-- The unipotent matrix `[[1, 1], [0, 1]]`. -/
private noncomputable def upperUnipotent : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

/-- The transposition matrix `[[0, 1], [1, 0]]`, of determinant `-1`. -/
private noncomputable def swapGL : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two])

/-- A non-example: the upper right entry of the universal matrix of a generator of `ℤ` is not a
character. Its values at the representation `1 ↦ [[1, 1], [0, 1]]` and at the conjugate of that
representation by the transposition matrix are `1` and `0`. -/
theorem universalRep_entry_not_mem_sl2CharacterRing :
    (universalRep ℂ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1) :
      Matrix (Fin 2) (Fin 2) (SL2RepAlgebra (Multiplicative ℤ))) 0 1 ∉
        sl2CharacterRing (Multiplicative ℤ) := by
  intro hx
  have h := sl2CharacterRing_conj_invariant _ hx (zpowersHom SL(2, ℂ) upperUnipotent) swapGL
  have e1 : ∀ ρ : Multiplicative ℤ →* SL(2, ℂ), SLRepRing.lift ρ
      ((universalRep ℂ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1) :
        Matrix (Fin 2) (Fin 2) (SL2RepAlgebra (Multiplicative ℤ))) 0 1) =
      (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := fun ρ =>
    lift_mk_X ρ (Multiplicative.ofAdd 1, 0, 1)
  rw [e1, e1] at h
  have e2 : (zpowersHom SL(2, ℂ) upperUnipotent) (Multiplicative.ofAdd 1) = upperUnipotent := by
    simp [zpowersHom]
  have hs : (swapGL⁻¹ : GL (Fin 2) ℂ) = swapGL :=
    inv_eq_of_mul_eq_one_right (Units.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [swapGL, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply]))
  have hm : GeneralLinearGroup.map (algebraMap ℂ ℂ) swapGL = swapGL := by
    ext i j
    simp
  have e3 : ((conjRep swapGL (zpowersHom SL(2, ℂ) upperUnipotent)) (Multiplicative.ofAdd 1) :
      Matrix (Fin 2) (Fin 2) ℂ) = (swapGL : Matrix (Fin 2) (Fin 2) ℂ) *
        (upperUnipotent : Matrix (Fin 2) (Fin 2) ℂ) * (swapGL : Matrix (Fin 2) (Fin 2) ℂ) := by
    show (((GeneralLinearGroup.map (algebraMap ℂ ℂ) swapGL)⁻¹ : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) *
      ((zpowersHom SL(2, ℂ) upperUnipotent) (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((GeneralLinearGroup.map (algebraMap ℂ ℂ) swapGL : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [hm, hs, e2]
  rw [e3, e2] at h
  simp [swapGL, upperUnipotent, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply] at h

/-- `h_ρ(x^g_{ij}) = ρ(g)_{ij}`, for all entries at once. -/
private theorem map_lift_universalRep {S : Type} [CommRing S] [Algebra ℂ S] (ρ : G →* SL(2, S))
    (g : G) : (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)).map
      (SLRepRing.lift ρ) = (ρ g : Matrix (Fin 2) (Fin 2) S) := by
  ext i j
  exact MvPolynomial.aeval_X (R := ℂ)
    (fun y : G × Fin 2 × Fin 2 => (ρ y.1 : Matrix (Fin 2) (Fin 2) S) y.2.1 y.2.2) (g, i, j)

/-- The algebra `A[G]` and its subring of `GL₂(ℂ)`-invariants are the universal representation
ring `CharacterVariety.RepRing ℂ G` and the universal character ring
`CharacterVariety.CharRing ℂ G`: one isomorphism matches the universal matrices and carries the
invariants of one ring onto those of the other. -/
theorem sl2CharacterRing_equiv_charRing (G : Type) [Group G] :
    ∃ φ : SL2RepAlgebra G ≃ₐ[ℂ] CharacterVariety.RepRing ℂ G,
      (∀ g : G, (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)).map φ =
        CharacterVariety.RepRing.univMatrix ℂ G g) ∧
      ∀ x : SL2RepAlgebra G, x ∈ sl2CharacterRing G ↔ φ x ∈ CharacterVariety.CharRing ℂ G := by
  have hφ := map_lift_universalRep (CharacterVariety.RepRing.univRep ℂ G)
  have hψ := CharacterVariety.RepRing.map_liftHom_univMatrix (k := ℂ) (universalRep ℂ 2 G)
  have h1 : (CharacterVariety.RepRing.liftHom (universalRep ℂ 2 G)).comp
      (SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G)) = AlgHom.id ℂ (SL2RepAlgebra G) := by
    refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun x => ?_)
    have e1 := congrFun (congrFun (hφ x.1) x.2.1) x.2.2
    have e2 := congrFun (congrFun (hψ x.1) x.2.1) x.2.2
    simp only [Matrix.map_apply] at e1 e2
    change CharacterVariety.RepRing.liftHom (universalRep ℂ 2 G)
      (SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G)
        ((universalRep ℂ 2 G x.1 : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) x.2.1 x.2.2)) =
      (universalRep ℂ 2 G x.1 : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) x.2.1 x.2.2
    rw [e1]
    exact e2
  have h2 : (SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G)).comp
      (CharacterVariety.RepRing.liftHom (universalRep ℂ 2 G)) =
        AlgHom.id ℂ (CharacterVariety.RepRing ℂ G) := by
    refine CharacterVariety.RepRing.algHom_ext_univMatrix ℂ G fun g => ?_
    ext i j
    have e1 := congrFun (congrFun (hφ g) i) j
    have e2 := congrFun (congrFun (hψ g) i) j
    simp only [Matrix.map_apply] at e1 e2 ⊢
    rw [AlgHom.comp_apply, e2, AlgHom.id_apply]
    exact e1
  have hequiv : ∀ (A : GL (Fin 2) ℂ) (x : SL2RepAlgebra G),
      SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G) (conjAction ℂ 2 G A x) =
        CharacterVariety.RepRing.conjHom ℂ G A
          (SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G) x) := by
    intro A
    suffices h : (SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G)).comp (conjAction ℂ 2 G A) =
        (CharacterVariety.RepRing.conjHom ℂ G A).comp
          (SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G)) from
      fun x => DFunLike.congr_fun h x
    refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun x => ?_)
    obtain ⟨g, i, j⟩ := x
    have key : ((conjRep A (universalRep ℂ 2 G) g : SL(2, SL2RepAlgebra G)) :
        Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)).map
          (SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G)) =
        (CharacterVariety.RepRing.conjRep ℂ G A g).1 := by
      show ((((GeneralLinearGroup.map (algebraMap ℂ (SL2RepAlgebra G)) A)⁻¹ :
            GL (Fin 2) (SL2RepAlgebra G)) : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) *
          (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) *
          ((GeneralLinearGroup.map (algebraMap ℂ (SL2RepAlgebra G)) A :
            GL (Fin 2) (SL2RepAlgebra G)) : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G))).map
          (SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G)) =
        (A⁻¹).1.map (algebraMap ℂ (CharacterVariety.RepRing ℂ G)) *
          CharacterVariety.RepRing.univMatrix ℂ G g *
          A.1.map (algebraMap ℂ (CharacterVariety.RepRing ℂ G))
      have hB : ∀ B : GL (Fin 2) ℂ,
          ((GeneralLinearGroup.map (algebraMap ℂ (SL2RepAlgebra G)) B :
            GL (Fin 2) (SL2RepAlgebra G)) : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)).map
            (SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G)) =
          B.1.map (algebraMap ℂ (CharacterVariety.RepRing ℂ G)) := by
        intro B
        ext a b
        simp
      rw [Matrix.map_mul, Matrix.map_mul, hφ g, ← map_inv, hB, hB]
      rfl
    have e1 := congrFun (congrFun (map_lift_universalRep (conjRep A (universalRep ℂ 2 G)) g) i) j
    have e2 := congrFun (congrFun key i) j
    have e3 := congrFun (congrFun (hφ g) i) j
    have e4 := congrFun (congrFun (CharacterVariety.RepRing.map_liftHom_univMatrix (k := ℂ)
      (CharacterVariety.RepRing.conjRep ℂ G A) g) i) j
    simp only [Matrix.map_apply] at e1 e2 e3 e4
    change SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G) (conjAction ℂ 2 G A
        ((universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) i j)) =
      CharacterVariety.RepRing.conjHom ℂ G A (SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G)
        ((universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SL2RepAlgebra G)) i j))
    rw [e3]
    exact (congrArg _ e1).trans (e2.trans e4.symm)
  refine ⟨AlgEquiv.ofAlgHom _ _ h2 h1, hφ, fun x => ?_⟩
  have hinj : Function.Injective (SLRepRing.lift (CharacterVariety.RepRing.univRep ℂ G)) :=
    Function.LeftInverse.injective (g := CharacterVariety.RepRing.liftHom (universalRep ℂ 2 G))
      fun y => DFunLike.congr_fun h1 y
  constructor
  · intro hx A
    have hA : conjAction ℂ 2 G A x = x :=
      (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 hx A)
    have := hequiv A x
    rw [hA] at this
    exact this.symm
  · intro hx
    refine Algebra.mem_iInf.2 fun A => (AlgHom.mem_equalizer _ _ _).2 (hinj ?_)
    rw [hequiv A x, AlgHom.id_apply]
    exact hx A

end CharacterRingValues

end Skein
