import Canon.CategoryTheory.Monoidal.Symmetric.Commutative
import Canon.CategoryTheory.Monoidal.Symmetric.Commutative.Sanity
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

open CategoryTheory Limits Pretriangulated ZeroObject

namespace QT.Witnesses.CategoryTheory.Monoidal.Symmetric.Commutative

/-- The ring `ℤ × ℤ`, with the two central idempotents `(1, 0)` and `(0, 1)`. -/
abbrev R2 : Type := ℤ × ℤ

/-- `K(ℤ × ℤ)`, the homotopy category of cochain complexes of `ℤ × ℤ`-modules. -/
abbrev KR := HomotopyCategory (ModuleCat.{0} R2) (ComplexShape.up ℤ)

/-- The objects of `K(ℤ × ℤ)` on which `r` acts as zero (up to homotopy). -/
def killedBy (r : R2) : ObjectProperty KR := fun X => r • 𝟙 X = 0

theorem killedBy_smul_of_tgt {r : R2} {X Y : KR} (hY : killedBy r Y) (f : X ⟶ Y) :
    r • f = 0 := by
  have h : f ≫ (r • 𝟙 Y) = 0 := by rw [show r • 𝟙 Y = 0 from hY, Limits.comp_zero]
  simpa [Linear.comp_smul] using h

theorem killedBy_smul_of_src {r : R2} {X Y : KR} (hX : killedBy r X) (f : X ⟶ Y) :
    r • f = 0 := by
  have h : (r • 𝟙 X) ≫ f = 0 := by rw [show r • 𝟙 X = 0 from hX, Limits.zero_comp]
  simpa [Linear.smul_comp] using h

/-- For an idempotent `r`, the objects killed by `r` form a triangulated subcategory. -/
theorem killedBy_isTriangulated (r : R2) (hr : r * r = r) : (killedBy r).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, (isZero_zero _).eq_of_src _ _⟩
  isStableUnderShiftBy a := ⟨fun X hX => by
    change r • 𝟙 _ = 0
    rw [← (shiftFunctor KR a).map_id X, ← Functor.map_smul, show r • 𝟙 X = 0 from hX,
      Functor.map_zero]⟩
  ext₂' T hT h₁ h₃ := by
    refine ObjectProperty.le_isoClosure _ _ ?_
    have hm : (r • 𝟙 T.obj₂) ≫ T.mor₂ = 0 := by
      rw [Linear.smul_comp, Category.id_comp]
      exact killedBy_smul_of_tgt h₃ _
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT _ hm
    change r • 𝟙 _ = 0
    have hidem : r • 𝟙 T.obj₂ = (r • 𝟙 T.obj₂) ≫ (r • 𝟙 T.obj₂) := by
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, hr]
    rw [hidem]
    nth_rewrite 1 [hg]
    rw [Category.assoc, Linear.comp_smul, Category.comp_id, killedBy_smul_of_src h₁,
      Limits.comp_zero]

instance (r : R2) : (killedBy r).IsStableUnderRetracts where
  of_retract {X Y} h hY := by
    change r • 𝟙 X = 0
    rw [← h.retract, ← Linear.smul_comp, killedBy_smul_of_tgt hY, Limits.zero_comp]

/-- The idempotents cutting out the pieces: piece `0` is killed by `(0, 1)`, piece `1` by
`(1, 0)`. -/
def killer : Fin 2 → R2 := ![(0, 1), (1, 0)]

/-- Every complex `Y` of `ℤ × ℤ`-modules splits, in `K(ℤ × ℤ)`, as `Y e₁ ⊞ Y e₂`, the summands
lying in pieces `0` and `1`. -/
theorem exists_split (Y : CochainComplex (ModuleCat.{0} R2) ℤ) :
    ∃ (Y₁ Y₂ : KR), killedBy (0, 1) Y₁ ∧ killedBy (1, 0) Y₂ ∧
      Nonempty ((HomotopyCategory.quotient _ _).obj Y ≅ Y₁ ⊞ Y₂) := by
  let Q := HomotopyCategory.quotient (ModuleCat.{0} R2) (ComplexShape.up ℤ)
  let p : Y ⟶ Y := ((1, 0) : R2) • 𝟙 Y
  let q : Y ⟶ Y := ((0, 1) : R2) • 𝟙 Y
  have hsm (a b : R2) : (a • 𝟙 Y) ≫ (b • 𝟙 Y) = (a * b) • 𝟙 Y := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm]
  have hpp : p ≫ p = p := by simp only [p, hsm]; rfl
  have hqq : q ≫ q = q := by simp only [q, hsm]; rfl
  have hpq : p ≫ q = 0 := by simp only [p, q, hsm]; exact zero_smul _ _
  have hqp : q ≫ p = 0 := by simp only [p, q, hsm]; exact zero_smul _ _
  have hpq1 : p + q = 𝟙 Y := by
    simp only [p, q, ← add_smul]; exact one_smul _ _
  obtain ⟨Y₁, i₁, e₁, h₁, h₁'⟩ := IsIdempotentComplete.idempotents_split Y p hpp
  obtain ⟨Y₂, i₂, e₂, h₂, h₂'⟩ := IsIdempotentComplete.idempotents_split Y q hqq
  have hi₁ : i₁ = i₁ ≫ p := by rw [← h₁', ← Category.assoc, h₁, Category.id_comp]
  have he₁ : e₁ = p ≫ e₁ := by rw [← h₁', Category.assoc, h₁, Category.comp_id]
  have hi₂ : i₂ = i₂ ≫ q := by rw [← h₂', ← Category.assoc, h₂, Category.id_comp]
  have he₂ : e₂ = q ≫ e₂ := by rw [← h₂', Category.assoc, h₂, Category.comp_id]
  have kill (r : R2) {Z : CochainComplex (ModuleCat.{0} R2) ℤ} (i : Z ⟶ Y) (e : Y ⟶ Z)
      (hie : i ≫ e = 𝟙 Z) (h0 : i ≫ (r • 𝟙 Y) ≫ e = 0) : killedBy r (Q.obj Z) := by
    have h : r • (i ≫ e) = 0 := by simpa [Linear.comp_smul, Linear.smul_comp] using h0
    change r • 𝟙 (Q.obj Z) = 0
    rw [← Q.map_id, ← hie, ← Q.map_smul, h, Q.map_zero]
  have c12 : i₁ ≫ e₂ = 0 := by
    rw [hi₁, he₂, Category.assoc, ← Category.assoc p, hpq, zero_comp, comp_zero]
  have c21 : i₂ ≫ e₁ = 0 := by
    rw [hi₂, he₁, Category.assoc, ← Category.assoc q, hqp, zero_comp, comp_zero]
  refine ⟨Q.obj Y₁, Q.obj Y₂, kill _ i₁ e₁ h₁ ?_, kill _ i₂ e₂ h₂ ?_, ⟨?_⟩⟩
  · change i₁ ≫ q ≫ e₁ = 0
    rw [he₁, ← Category.assoc q, hqp, zero_comp, comp_zero]
  · change i₂ ≫ p ≫ e₂ = 0
    rw [he₂, ← Category.assoc p, hpq, zero_comp, comp_zero]
  let b : BinaryBicone (Q.obj Y₁) (Q.obj Y₂) :=
    { pt := Q.obj Y
      fst := Q.map e₁
      snd := Q.map e₂
      inl := Q.map i₁
      inr := Q.map i₂
      inl_fst := by rw [← Q.map_comp, h₁, Q.map_id]
      inl_snd := by rw [← Q.map_comp, c12, Q.map_zero]
      inr_fst := by rw [← Q.map_comp, c21, Q.map_zero]
      inr_snd := by rw [← Q.map_comp, h₂, Q.map_id] }
  refine biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b ?_)
  change Q.map e₁ ≫ Q.map i₁ + Q.map e₂ ≫ Q.map i₂ = 𝟙 (Q.obj Y)
  rw [← Q.map_comp, ← Q.map_comp, h₁', h₂', ← Q.map_add, hpq1, Q.map_id]

/-- The semi-orthogonal decomposition `K(ℤ × ℤ) = ⟨K(ℤ)e₁, K(ℤ)e₂⟩` by the central idempotents:
piece `0` is the complexes on which `e₂ = (0, 1)` is null-homotopic, piece `1` those on which
`e₁ = (1, 0)` is. Both pieces are nonzero (`sodZZ_piece_nonzero`); the decomposition is the
split (orthogonal) case of the two-piece decompositions of the source. -/
def sodZZ : Pretriangulated.SemiOrthogonalDecomposition KR 2 where
  piece i := killedBy (killer i)
  isTriangulated i := killedBy_isTriangulated _ (by fin_cases i <;> rfl)
  isStableUnderRetracts _ := inferInstance
  hom_eq_zero {i j} hij X Y hX hY f := by
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    have hX' : killedBy (1, 0) X := hX
    have hY' : killedBy (0, 1) Y := hY
    rw [← one_smul R2 f, show (1 : R2) = (1, 0) + (0, 1) from rfl, add_smul,
      killedBy_smul_of_src hX', killedBy_smul_of_tgt hY', add_zero]
  generates := by
    refine top_unique fun X _ => ?_
    obtain ⟨Y₁, Y₂, h₁, h₂, ⟨e⟩⟩ := exists_split X.as
    let P : ObjectProperty KR := ⨆ i, killedBy (killer i)
    have m₁ : P.triangEnvelope Y₁ :=
      ObjectProperty.le_triangEnvelope _ _ (le_iSup (fun i => killedBy (killer i)) 0 _ h₁)
    have m₂ : P.triangEnvelope Y₂ :=
      ObjectProperty.le_triangEnvelope _ _ (le_iSup (fun i => killedBy (killer i)) 1 _ h₂)
    obtain ⟨Z, hZ, ⟨e'⟩⟩ := P.triangEnvelope.ext_of_isTriangulatedClosed₂' _
      (binaryBiproductTriangle_distinguished Y₁ Y₂) m₁ m₂
    exact P.triangEnvelope.prop_of_iso (e ≪≫ e').symm hZ

/-- The cyclic module `(ℤ × ℤ)/(r)`. -/
abbrev cyc (r : R2) : ModuleCat.{0} R2 := ModuleCat.of R2 (R2 ⧸ Ideal.span {r})

/-- `(ℤ × ℤ)/(r)` placed in degree `0`, an object of `K(ℤ × ℤ)`. -/
noncomputable abbrev cycK (r : R2) : KR :=
  (HomotopyCategory.singleFunctor (ModuleCat.{0} R2) 0).obj (cyc r)

theorem killedBy_cycK (r : R2) : killedBy r (cycK r) := by
  have h : r • 𝟙 (cyc r) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change r • (Ideal.Quotient.mk (Ideal.span {r}) y) = (0 : R2 ⧸ Ideal.span {r})
    change Ideal.Quotient.mk (Ideal.span {r}) (r * y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self r)
  change r • 𝟙 ((HomotopyCategory.singleFunctor (ModuleCat.{0} R2) 0).obj (cyc r)) = 0
  rw [← (HomotopyCategory.singleFunctor (ModuleCat.{0} R2) 0).map_id (cyc r), ← Functor.map_smul,
    h, Functor.map_zero]

theorem not_isZero_cycK (r : R2) (hr : r.1 = 0 ∨ r.2 = 0) : ¬ IsZero (cycK r) := by
  intro h
  change IsZero ((HomotopyCategory.quotient _ _).obj
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (cyc r))) at h
  have h1 :=
    (HomotopyCategory.homologyFunctor (ModuleCat.{0} R2) (ComplexShape.up ℤ) 0).map_isZero h
  have h2 := h1.of_iso (((HomotopyCategory.homologyFunctorFactors _ _ 0).app _).trans
    (HomologicalComplex.singleObjHomologySelfIso _ _ _)).symm
  rw [ModuleCat.isZero_iff_subsingleton] at h2
  have h3 : (1 : R2) ∈ Ideal.span {r} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
    exact Subsingleton.elim _ _
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h3
  rcases hr with h0 | h0
  · have := congrArg Prod.fst ha
    simp [h0] at this
  · have := congrArg Prod.snd ha
    simp [h0] at this

/-- Non-degeneracy: each piece of `sodZZ` contains a nonzero object, `(ℤ × ℤ)/(0, 1) = ℤe₁` in
degree `0` for piece `0` and `(ℤ × ℤ)/(1, 0) = ℤe₂` for piece `1`. -/
theorem sodZZ_piece_nonzero (i : Fin 2) : ∃ X, sodZZ.piece i X ∧ ¬ IsZero X :=
  ⟨cycK (killer i), killedBy_cycK _, not_isZero_cycK _ (by fin_cases i <;> simp [killer])⟩

end QT.Witnesses.CategoryTheory.Monoidal.Symmetric.Commutative
