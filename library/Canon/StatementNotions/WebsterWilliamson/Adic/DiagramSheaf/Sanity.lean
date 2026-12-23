import Canon.Lemmas.Supplements.WebsterWilliamson.FiniteAtlas
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ConstantExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DiagramConstructible
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DiagramFiltrations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LetterRestrictions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.TwistEquivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenPoints
import Canon.StatementNotions.WebsterWilliamson.DiagramStack.Sanity

/-!
# Tests of the sheaf of a labelled diagram

* A point lies in the cells of some crossings, if the minors of these crossings are units. For the
  closure of a braid word with labels one, these are the open cells of the word.
* The sheaf is not zero, for any labelled diagram. So the complex in its definition is always
  constructible, and the value zero does not occur.
* The sheaf of one crossing of strands labelled `i` and `j` is `j_! O⟨ij⟩`, if the crossing is
  negative, and `j_* O⟨ij⟩`, if it is positive.
* For the closure of a braid word with labels one, the sheaf is constant on the open cells. It has
  no sections with support in the complement of the cell of a positive crossing, and it vanishes on
  the complement of the cell of a negative crossing.
-/

namespace WebsterWilliamson.Adic.DiagramSheaf.Sanity

open CategoryTheory DerivedCategory Limits QuotientStack FurtherNotions.WebsterWilliamson
open DiagramStack.Sanity Supplements.WebsterWilliamson LabelledDiagram

noncomputable section

section Cells

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

/-- A point lies in the cells of some crossings if and only if the minors of these crossings are
units. -/
theorem mem_crossingCells_iff_isUnit {D : LabelledDiagram} (s : Set D.Crossing)
    (x : (diagramStack D k).Points A) :
    x ∈ (crossingCells D k s).1 A ↔ ∀ c ∈ s, IsUnit (minor c x) :=
  mem_crossingCells_iff

/-- For the closure of a braid word with labels one, the cell of a crossing is the open cell of the
letter. -/
theorem mem_crossingCells_closedBraid_iff {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (a : Fin w.length) (x : (braidStack w k).Points A) :
    (closedBraidMap w k).onPoints x ∈ (crossingCells (closedBraid w 1) k {a}).1 A ↔
      x ∈ (braidStack.openCell w k a).1 A := by
  refine mem_crossingCells_iff.trans (forall_eq.trans ?_)
  rw [minor_closedBraidMap]
  rfl

end Cells

section Points

/-- The matrix that moves the first `j` coordinate vectors behind the others. It lies in the big
Bruhat cell. -/
def rotation (i j : ℕ) (A : Type) [CommRing A] : Matrix.GeneralLinearGroup (Fin (i + j)) A :=
  .mk'' ((1 : Matrix (Fin (i + j)) (Fin (i + j)) A).submatrix id
      ((finCongr (Nat.add_comm i j)).trans finAddFlip)) (by
    rw [Matrix.det_permute', Matrix.det_one, mul_one]
    exact (Units.isUnit _).map (Int.castRingHom A))

/-- A point in the big Bruhat cells of all crossings. -/
def cellPoint (D : LabelledDiagram) (A : Type) [CommRing A] : D.VertexSpace A
  | .inl _ => 1
  | .inr _ => rotation _ _ A

theorem minor_cellPoint (D : LabelledDiagram) (A : Type) [CommRing A] (c : D.Crossing) :
    minor c (cellPoint D A) = 1 := by
  have key (i j : ℕ) : (rotation i j A).1.submatrix (Fin.natAdd i)
      (Fin.castLE (Nat.le_add_left j i)) = 1 := by
    ext a b
    have h : finAddFlip (finCongr (Nat.add_comm i j) (Fin.castLE (Nat.le_add_left j i) b)) =
        Fin.natAdd i b := finAddFlip_apply_castAdd b i
    change (1 : Matrix (Fin (i + j)) (Fin (i + j)) A) (Fin.natAdd i a)
      (finAddFlip (finCongr _ _)) = _
    rw [h, Matrix.one_apply, Matrix.one_apply]
    simp
  exact (congrArg Matrix.det (key _ _)).trans Matrix.det_one

end Points

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] (r : SquareRoot E k)

variable (k F) in
/-- The stack of a labelled diagram has a geometric point in the big Bruhat cells of all
crossings. -/
theorem exists_geometricPoint (D : LabelledDiagram) : ∃ Q : GeometricPoint (diagramStack D k) F,
    Q.point ∈ (crossingCells D k .univ).1 F := by
  obtain ⟨_, A, _, _, _, -, ⟨h⟩⟩ := diagramStack.exists_corepresentableBy k D
  let x : (diagramStack D k).Points A := h.homEquiv (𝟙 A)
  have hx : IsAtlas x := .of_existsUnique (fun B _ _ y ↦ by
    have key (f : A →ₐ[k] B) : mapPoint f x = h.homEquiv (CommAlgCat.ofHom f) :=
      (h.homEquiv_comp (CommAlgCat.ofHom f) (𝟙 A)).symm.trans (by rw [Category.id_comp])
    exact ⟨(h.homEquiv.symm y).hom, (key _).trans (h.homEquiv.apply_symm_apply y), fun f hf ↦
      congrArg CommAlgCat.Hom.hom (h.homEquiv.eq_symm_apply.2 ((key f).symm.trans hf))⟩)
    fun B _ _ I hI ↦ surjective_mapGroup hI
  obtain ⟨e, he⟩ := hx.2 F (cellPoint D F)
  refine ⟨atlasPoint F hx.1 e, ?_⟩
  rw [point_atlasPoint, he]
  exact mem_crossingCells_iff.2 fun c _ ↦ minor_cellPoint D F c ▸ isUnit_one

/-- The sheaf of a labelled diagram is not zero. So its complex is always constructible, and the
value zero of the definition does not occur. -/
theorem not_isZero_diagramSheaf (D : LabelledDiagram) : ¬ IsZero (diagramSheaf F D r) := by
  obtain ⟨h, e⟩ := exists_diagramSheaf_eq_twistShift (F := F) (D := D) r
  obtain ⟨Q, hQ⟩ := exists_geometricPoint k F D
  intro h₀
  rw [e] at h₀
  refine not_isZero_ofLattice hQ (K := ⟨_, h⟩) ?_ ((IsZero.iff_id_eq_zero _).2
    ((twistShift _ F r _).map_injective (h₀.eq_of_src _ _)))
  exact nonempty_restriction_extension_iso F E (fun _ _ _ _ h c _ ↦ h c trivial)
    fun _ _ _ _ h c _ ↦ h c trivial

section Crossing

/-- The sheaf of a diagram, if the extension of the constant sheaf is a given constructible
complex. -/
theorem nonempty_diagramSheaf_iso {D : LabelledDiagram}
    {K : Plus (ModuleSystem (diagramStack D k) F E)} (hK : constructibleComplex _ F E K)
    {s s' : Set D.Crossing} (hs : {c | D.IsPositive c} = s) (hs' : {c | ¬ D.IsPositive c} = s')
    (e : Nonempty (openExtension F E (crossingCells D k s) (crossingCells D k s') ≅ K)) {d : ℕ}
    (hd : ∑ᶠ c, D.label (D.ending (.inr (c, 0))) * D.label (D.ending (.inr (c, 1))) = d) :
    Nonempty (diagramSheaf F D r ≅ (twistShift _ F r d).obj ((ofLattice _ F E).obj ⟨K, hK⟩)) := by
  have : (constructibleComplex (diagramStack D k) F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  subst hd hs hs'
  obtain ⟨e⟩ := e
  exact ⟨eqToIso (dif_pos ((constructibleComplex _ F E).prop_of_iso e.symm hK)) ≪≫
    (twistShift _ F r _).mapIso ((ofLattice _ F E).mapIso (ObjectProperty.isoMk _ e))⟩

variable {i j : ℕ}

theorem finsum_label_crossing (p : Prop) :
    ∑ᶠ c, (crossing i j p).label ((crossing i j p).ending (.inr (c, 0))) *
      (crossing i j p).label ((crossing i j p).ending (.inr (c, 1))) = i * j :=
  finsum_unique fun _ : Unit ↦ i * j

variable (i j) in
/-- The sheaf of a positive crossing of strands labelled `i` and `j` is `j_* O⟨ij⟩`. -/
theorem exists_diagramSheaf_positive_crossing_iso : ∃ h : constructibleComplex _ F E
      ((directImage F E (crossingCells (crossing i j True) k .univ)).obj
        ((Plus.singleFunctor _ 0).obj (constantSheaf _ F E))),
    Nonempty (diagramSheaf F (crossing i j True) r ≅
      (twistShift _ F r (i * j : ℕ)).obj ((ofLattice _ F E).obj ⟨_, h⟩)) := by
  have : (constructibleComplex (diagramStack (crossing i j True) k) F
      E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  have e := nonempty_extension_iso_directImage F E
    (U := crossingCells (crossing i j True) k .univ) (U' := crossingCells (crossing i j True) k ∅)
      fun _ _ _ _ _ h ↦ h.elim
  have h := (constructibleComplex _ F E).prop_of_iso e.some
    (constructibleComplex_crossingCells .univ (crossingCells (crossing i j True) k ∅))
  exact ⟨h, nonempty_diagramSheaf_iso r h rfl (Set.eq_empty_of_forall_notMem fun _ h ↦ h trivial) e
    (finsum_label_crossing _)⟩

variable (i j) in
/-- The sheaf of a negative crossing of strands labelled `i` and `j` is `j_! O⟨ij⟩`. -/
theorem exists_diagramSheaf_crossing_iso : ∃ h : constructibleComplex _ F E
      ((extensionByZero F E (crossingCells (crossing i j False) k .univ)).obj
        ((Plus.singleFunctor _ 0).obj (constantSheaf _ F E))),
    Nonempty (diagramSheaf F (crossing i j False) r ≅
      (twistShift _ F r (i * j : ℕ)).obj ((ofLattice _ F E).obj ⟨_, h⟩)) := by
  obtain ⟨c, hc⟩ := exists_openPart_eq_crossingCells (k := k) (crossing i j False) .univ
  have h := hc ▸ constructibleComplex_extensionByZero F E c
  exact ⟨h, nonempty_diagramSheaf_iso r h (Set.eq_empty_of_forall_notMem fun _ ↦ id)
    (Set.eq_univ_of_forall fun _ ↦ id)
      (nonempty_extension_iso_extensionByZero F E (U := crossingCells (crossing i j False) k ∅)
        (U' := crossingCells (crossing i j False) k .univ) fun _ _ _ _ _ h ↦ h.elim)
        (finsum_label_crossing _)⟩

end Crossing

/-- For the closure of a braid word with labels one, the sheaf is a complex `K`, up to a half Tate
twist and a shift. On the open cells `K` is the constant sheaf. It is extended by `j_*` across a
positive crossing, so it has no sections with support in the complement of its cell. It is extended
by `j_!` across a negative crossing, so it vanishes on the complement of its cell. -/
theorem exists_lattice_closedBraid {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ K : (constructibleComplex (diagramStack (closedBraid w 1) k) F E).FullSubcategory,
      Nonempty (diagramSheaf F (closedBraid w 1) r ≅
        (twistShift _ F r w.length).obj ((ofLattice _ F E).obj K)) ∧
      Nonempty ((restriction F E (crossingCells (closedBraid w 1) k .univ)).mapDerivedPlus.obj
        K.obj ≅ (Plus.singleFunctor _ 0).obj (constantSheaf _ F E)) ∧
      (∀ a, (w.get a).2 →
        IsZero ((closedSupport F E (crossingCells (closedBraid w 1) k {a})).obj K.obj)) ∧
      ∀ a, ¬ (w.get a).2 →
        IsZero ((closedRestriction F E (crossingCells (closedBraid w 1) k {a})).obj K.obj) := by
  obtain ⟨h, e⟩ := exists_diagramSheaf_eq r (constructibleComplex_letterCell w k F E)
  exact ⟨⟨_, h⟩, ⟨eqToIso e⟩, nonempty_restriction_extension_iso F E
    (fun _ _ _ _ h a _ ↦ h a trivial) (fun _ _ _ _ h a _ ↦ h a trivial),
      fun _ ↦ isZero_closedSupport_openExtension F E,
        fun _ ↦ isZero_closedRestriction_openExtension F E⟩

/-- For the closure of a braid word with labels one, the sheaf is perverse up to a shift. The shift
is the dimension of the variety without the number of crossings, which the definition includes. -/
theorem isPerverse_closedBraid {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    IsPerverse ((diagramSheaf F (closedBraid w 1) r)⟦(w.length * (n + 1) + n : ℤ)⟧) := by
  have hφ := isIsomorphism_inverseMap (isIsomorphism_closedBraidMap w k)
  have hφ' : Map.IsSmooth _ := hφ.isEquivalence.isSmooth
  obtain ⟨e⟩ :=
    nonempty_inverseImage_twistedExtension_iso r (constructibleComplex_letterCell w k F E) hφ'
  exact (ObjectProperty.retractClosure _).prop_of_iso ((shiftFunctorZero _ ℤ).app _ ≪≫
    ((complexInverseImage F hφ' E).commShiftIso _).app _ ≪≫ (shiftFunctor _ _).mapIso e)
      (isPerverse_inverseImage_of_isIsomorphism hφ' hφ (isPerverse_letterCell w F r).2)

end

end WebsterWilliamson.Adic.DiagramSheaf.Sanity
