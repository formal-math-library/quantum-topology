import Canon.Lemmas.Links3.Frobenius.MatrixObject
import Canon.Published3.OpenClosed.Theory

/-!
# Tests for the open-closed theory of a knowledgeable Frobenius algebra

* The states of a disjoint union are the tensor product of the states; for the rational `2 × 2`
  matrices they have dimension `4 ^ n` for `n` intervals and any number of circles.
* The generators go to the structure maps of the algebra, and every theory with this algebra is
  isomorphic to the theory of the algebra.
* The values of the merging strip, of the half discs and of the zipper.
* For the rational `2 × 2` matrices the value of a disc whose boundary is free is `2`.
-/

noncomputable section

namespace Published3.KnowledgeableFrobenius

open CategoryTheory MonoidalCategory MonObj ComonObj Published3.OpenClosed OpenClosedWord theory

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V)

/-- The states of a disjoint union are the tensor product of the states. -/
theorem nonempty_states_append (l l' : List (Fin 2)) :
    Nonempty (states K (l ++ l') ≅ states K l ⊗ states K l') :=
  ⟨(Functor.Monoidal.μIso (theory K).toFunctor ⟨l⟩ ⟨l'⟩).symm⟩

/-- For the rational `2 × 2` matrices every interval contributes the dimension `4` to the states and
every circle the dimension `1`. -/
theorem finrank_states (l : List (Fin 2)) :
    Module.finrank ℚ (states matrixObject l : ModuleCat.{0} ℚ) = 4 ^ l.count 1 := by
  induction l with
  | nil => exact Module.finrank_self ℚ
  | cons i l ih =>
    fin_cases i
    · refine (Module.finrank_tensorProduct (R := ℚ) (S := ℚ) (M := ℚ)
        (M' := (states matrixObject l : ModuleCat.{0} ℚ))).trans ?_
      simp [ih]
    · refine (Module.finrank_tensorProduct (R := ℚ) (S := ℚ) (M := Matrix (Fin 2) (Fin 2) ℚ)
        (M' := (states matrixObject l : ModuleCat.{0} ℚ))).trans ?_
      simp [ih, Module.finrank_matrix, pow_succ']

/-- A monoidal functor compares `F (w ⊗ 𝟙)` with `F w ⊗ 𝟙` by the unitors. -/
theorem δ_unit {w : OpenClosedWord} {Y : V} (F : OpenClosedTQFT V) (e : F.obj w ⟶ Y) :
    F.map (ρ_ w).inv ≫ Functor.OplaxMonoidal.δ F.toFunctor w (𝟙_ _) ≫
      (e ⊗ₘ Functor.OplaxMonoidal.η F.toFunctor) = e ≫ (ρ_ Y).inv := by
  rw [tensorHom_def', rightUnitor_inv_naturality, Functor.OplaxMonoidal.right_unitality]
  simp only [Category.assoc]

/-- For a single interval the comparison of states adds a unit. -/
theorem statesIso_interval :
    (statesIso K [1]).hom = (isoA (realizationIso K)).hom ≫ (ρ_ K.A).inv :=
  ((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) ((realization K).toFunctor.map_id interval).symm)).trans
    (δ_unit (realization K) (w := interval) (isoA (realizationIso K)).hom)

/-- For a single circle the comparison of states adds a unit. -/
theorem statesIso_circle :
    (statesIso K [0]).hom = (isoC (realizationIso K)).hom ≫ (ρ_ K.C).inv :=
  ((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) ((realization K).toFunctor.map_id circle).symm)).trans
    (δ_unit (realization K) (w := circle) (isoC (realizationIso K)).hom)

/-- **The theory of `K` has the algebra `K`**: the ten generators go to the structure maps of `K`.
-/
theorem exists_iso : ∃ e : map (theory K).toFunctor knowledgeableFrobenius ≅ K,
    e.hom.homA = (ρ_ K.A).hom ∧ e.hom.homC = (ρ_ K.C).hom := by
  refine ⟨(evaluation V knowledgeableFrobenius).mapIso
    (BraidedFunctor.isoCopyObj (realization K) _ fun v => statesIso K v.seq).symm ≪≫
      realizationIso K, ?_, ?_⟩
  · exact (Iso.inv_comp_eq (statesIso K [1])).2
      ((Iso.comp_inv_eq (ρ_ K.A)).1 (statesIso_interval K).symm)
  · exact (Iso.inv_comp_eq (statesIso K [0])).2
      ((Iso.comp_inv_eq (ρ_ K.C)).1 (statesIso_circle K).symm)

/-- Every theory with the algebra `K` is isomorphic to the theory of `K`. -/
theorem nonempty_iso_theory (Z : OpenClosedTQFT V)
    (e : map Z.toFunctor knowledgeableFrobenius ≅ K) : Nonempty (Z ≅ theory K) :=
  let ⟨e', _⟩ := exists_iso K
  ⟨(evaluation V knowledgeableFrobenius).preimageIso (e ≪≫ e'.symm)⟩

omit [SymmetricCategory V] in
theorem comparison_square {X A S P : V} (a : X ≅ A) (s : X ≅ S) (m : X ⊗ X ⟶ P) (d : P ⟶ X ⊗ X)
    (h : m ≫ d = 𝟙 _) (r : A ⟶ S) (hr : s.hom = a.hom ≫ r) :
    ((a.inv ⊗ₘ s.inv) ≫ m) ≫ d ≫ (s.hom ⊗ₘ s.hom) = r ▷ S := by
  rw [Category.assoc, reassoc_of% h, tensorHom_comp_tensorHom, Iso.inv_hom_id, tensorHom_id, hr,
    Iso.inv_hom_id_assoc]

/-- The comparison map of the theory on two intervals. -/
theorem δ_interval : Functor.OplaxMonoidal.δ (theory K).toFunctor interval interval =
    (ρ_ K.A).inv ▷ (K.A ⊗ 𝟙_ V) :=
  (Functor.Monoidal.transport_δ ((realization K).toFunctor.isoCopyObj (fun v => states K v.seq)
    fun v => statesIso K v.seq) interval interval).trans <|
    comparison_square (isoA (realizationIso K)) (statesIso K [1]) _ _
      (Functor.Monoidal.μ_δ (realization K).toFunctor interval interval) _ (statesIso_interval K)

/-- **The value of the flat strip** that merges two intervals is the product of `A`. -/
theorem map_merge : (theory K).map mergeHom = K.A ◁ (ρ_ K.A).hom ≫ μ[K.A] ≫ (ρ_ K.A).inv := by
  obtain ⟨e, he, -⟩ := exists_iso K
  have h : Functor.LaxMonoidal.μ (theory K).toFunctor interval interval ≫
      (theory K).map mergeHom ≫ (ρ_ K.A).hom = ((ρ_ K.A).hom ⊗ₘ (ρ_ K.A).hom) ≫ μ[K.A] := by
    have := e.hom.isFrobeniusHomA.toIsMonHom.mul_hom
    rw [he] at this
    exact (Category.assoc _ _ _).symm.trans this
  have h₁ : (ρ_ K.A).inv ▷ (K.A ⊗ 𝟙_ V) ≫ ((ρ_ K.A).hom ⊗ₘ (ρ_ K.A).hom) ≫ μ[K.A] =
      K.A ◁ (ρ_ K.A).hom ≫ μ[K.A] := by
    rw [tensorHom_def, Category.assoc, inv_hom_whiskerRight_assoc]
  have h' : (theory K).map mergeHom ≫ (ρ_ K.A).hom = K.A ◁ (ρ_ K.A).hom ≫ μ[K.A] :=
    (Functor.Monoidal.δ_μ_assoc (theory K).toFunctor interval interval _).symm.trans <|
      (congrArg₂ (· ≫ ·) (δ_interval K) h).trans h₁
  exact ((Iso.eq_comp_inv (ρ_ K.A)).2 h').trans (Category.assoc _ _ _)

/-- The comparison map of the theory on the empty sequence. -/
theorem ε_theory : Functor.LaxMonoidal.ε (theory K).toFunctor = 𝟙 (𝟙_ V) :=
  (Functor.Monoidal.transport_ε ((realization K).toFunctor.isoCopyObj (fun v => states K v.seq)
    fun v => statesIso K v.seq)).trans (Functor.Monoidal.ε_η (realization K).toFunctor)

/-- The value of the half disc is the unit of `A`. -/
theorem map_halfDisc : (theory K).map halfDiscHom = η[K.A] ≫ (ρ_ K.A).inv := by
  obtain ⟨e, he, -⟩ := exists_iso K
  have h := e.hom.isFrobeniusHomA.toIsMonHom.one_hom
  rw [he] at h
  exact (Iso.eq_comp_inv (ρ_ K.A)).2 (((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (ε_theory K).symm)).trans ((Category.assoc _ _ _).symm.trans h))

/-- The comparison map of the theory on the empty sequence, in the other direction. -/
theorem η_theory : Functor.OplaxMonoidal.η (theory K).toFunctor = 𝟙 (𝟙_ V) :=
  (Functor.Monoidal.transport_η ((realization K).toFunctor.isoCopyObj (fun v => states K v.seq)
    fun v => statesIso K v.seq)).trans (Functor.Monoidal.ε_η (realization K).toFunctor)

/-- The value of the half disc read backwards is the counit of `A`. -/
theorem map_halfDiscCap : (theory K).map halfDiscCapHom = (ρ_ K.A).hom ≫ ε[K.A] := by
  obtain ⟨e, he, -⟩ := exists_iso K
  have h := e.hom.isFrobeniusHomA.toIsComonHom.hom_counit
  rw [he] at h
  exact (h.trans ((congrArg (_ ≫ ·) (η_theory K)).trans (Category.comp_id _))).symm

/-- The value of the zipper is the closed-to-open map. -/
theorem map_zipper : (theory K).map zipperHom = (ρ_ K.C).hom ≫ K.ι ≫ (ρ_ K.A).inv := by
  obtain ⟨e, he, he'⟩ := exists_iso K
  have h := e.hom.ι_comm
  rw [he, he'] at h
  exact ((Iso.eq_comp_inv (ρ_ K.A)).2 h).trans (Category.assoc _ _ _)

/-- The value of a disc whose boundary is free is the counit of the unit of `A`. -/
theorem map_freeDisc : (theory K).map (halfDiscHom ≫ halfDiscCapHom) = η[K.A] ≫ ε[K.A] := by
  have h : (η[K.A] ≫ (ρ_ K.A).inv) ≫ (ρ_ K.A).hom ≫ ε[K.A] = η[K.A] ≫ ε[K.A] := by
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact ((theory K).toFunctor.map_comp _ _).trans
    ((congrArg₂ (· ≫ ·) (map_halfDisc K) (map_halfDiscCap K)).trans h)

/-- For the rational `2 × 2` matrices the value of a disc whose boundary is free is `2`. -/
theorem map_freeDisc_matrixObject :
    ((theory matrixObject).map (halfDiscHom ≫ halfDiscCapHom)).hom (1 : ℚ) = (2 : ℚ) := by
  rw [map_freeDisc]
  have h : Matrix.trace (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1) = 2 := by simp
  exact h

end Published3.KnowledgeableFrobenius

end
