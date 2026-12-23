import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Subspaces that approximate a Kan complex

A map `i : K ⟶ L` of Kan complexes approximates `L` when every simplex of `L` whose boundary
comes from `K` is homotopic relative to its boundary to one that comes from `K`. Such a map is a
weak homotopy equivalence: the mapping path space of `i` then maps to `L` by a trivial fibration.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Small.Approximates`
* `BraidedDualizability.BrTensModel.Small.isWeakEquivalence_of_approximates`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat Opposite

namespace BraidedDualizability.BrTensModel.Small

variable {K L : SSet.{u}}

/-- Every simplex of `L` whose boundary comes from `K` is joined, by a path that is constant on the
boundary, to a simplex that comes from `K`. -/
def Approximates (i : K ⟶ L) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n] : SSet.{u}) ⟶ K) (τ : Δ[n] ⟶ L),
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ τ = a ≫ i →
      ∃ (σ : Δ[n] ⟶ K) (R : Δ[n] ⟶ pathSpace L),
        (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ σ = a ∧ R ≫ pathSpace.ev L 0 = σ ≫ i ∧
          R ≫ pathSpace.ev L 1 = τ ∧
            (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ R = a ≫ i ≫ pathSpace.const L

/-- The evaluation of paths at the end point is a Kan fibration. -/
theorem fibration_pathSpace_ev_one (L : SSet.{u}) [SSet.KanComplex L] :
    Fibration (pathSpace.ev L 1) := by
  have := fibration_lift_pathSpace_ev L
  have := fibration_snd L L
  rw [← lift_snd (pathSpace.ev L 0) (pathSpace.ev L 1)]
  infer_instance

/-- An end of the cylinder, followed by the exchange of the two factors, is the end of the
cylinder on the other side. -/
theorem lift_const_braiding (X : SSet.{u}) (i : Fin 2) :
    lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ (β_ X (Δ[1] : SSet.{u})).hom =
      pathSpace.incl X i := by
  ext : 1 <;> simp [pathSpace.incl]

/-- The mapping path space of an approximating map lifts against boundaries of simplices. -/
theorem hasLiftingProperty_boundary [SSet.KanComplex L] {i : K ⟶ L}
    (hi : Approximates i) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (hoPullback.snd i (𝟙 L)) := by
  constructor
  intro φ τ sq
  let j : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
  let a := φ ≫ hoPullback.fst i (𝟙 L)
  let H := φ ≫ hoPullback.path i (𝟙 L)
  have := fibration_pathSpace_ev_one L
  have := kanComplex_pathSpace L
  have := hasLiftingProperty_of_fibration_of_isWeakEquivalence
    (isWeakEquivalence_pathSpace_ev L 1) j
  have hH₁ : H ≫ pathSpace.ev L 1 = j ≫ τ := by
    dsimp only [H, j]
    rw [Category.assoc, ← hoPullback.condition₁, Category.comp_id, sq.w]
  have hH₀ : H ≫ pathSpace.ev L 0 = a ≫ i := by
    dsimp only [H, a]
    rw [Category.assoc, ← hoPullback.condition₀, Category.assoc]
  -- a path over the simplex that ends at it and extends the given one
  have sq₁ : CommSq H j (pathSpace.ev L 1) τ := ⟨hH₁⟩
  let G₀ := sq₁.lift
  obtain ⟨σ, R, hσ, hR₀, hR₁, hR⟩ := hi n a (G₀ ≫ pathSpace.ev L 0)
    (by rw [← Category.assoc, sq₁.fac_left, hH₀])
  -- slide the start of that path along `R`
  have := fibration_lift_pathSpace_ev L
  let C : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ L := (β_ _ _).hom ≫ uncurry R
  have hC : ∀ e : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) ≫ C =
      R ≫ pathSpace.ev L e := fun e => by
    dsimp only [C]
    rw [← Category.assoc, lift_const_braiding, pathSpace.comp_ev]
  have hCj : j ▷ Δ[1] ≫ C = fst _ _ ≫ a ≫ i := by
    dsimp only [C]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hR,
      uncurry_natural_left, pathSpace.const, uncurry_natural_left, uncurry_curry]
    simp
  obtain ⟨G, hG, hGj, -⟩ := exists_lift_cylinder_of_mono j
    (p := lift (pathSpace.ev L 0) (pathSpace.ev L 1)) (lift C (fst _ _ ≫ τ)) (fst _ _ ≫ H) 1 G₀
    (by
      ext : 1
      · simp only [Category.assoc, lift_fst, hH₀, hCj]
      · simp only [Category.assoc, lift_snd, hH₁, whiskerRight_fst_assoc])
    (by
      ext : 1
      · simp only [Category.assoc, lift_fst, hC, hR₁]
      · simp only [Category.assoc, lift_snd, lift_fst_assoc, Category.id_comp]
        exact sq₁.fac_right)
    (by rw [lift_fst_assoc, Category.id_comp]; exact sq₁.fac_left)
  let e₀ : (Δ[n] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1] :=
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
  have g₀ : σ ≫ i = (e₀ ≫ G) ≫ pathSpace.ev L 0 := by
    have h := congrArg (e₀ ≫ ·) hG
    simp only [comp_lift] at h
    have h' := congrArg (· ≫ fst L L) h
    simp only [lift_fst] at h'
    rw [Category.assoc, h']
    exact hR₀.symm.trans (hC 0).symm
  have g₁ : τ ≫ 𝟙 L = (e₀ ≫ G) ≫ pathSpace.ev L 1 := by
    have h := congrArg (fun t => e₀ ≫ t ≫ snd L L) hG
    simp only [Category.assoc, lift_snd] at h
    rw [Category.assoc, h, Category.comp_id]
    simp [e₀]
  refine ⟨⟨{ l := hoPullback.mk σ τ (e₀ ≫ G) g₀ g₁, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.mk_fst]; exact hσ
    · rw [Category.assoc, hoPullback.mk_snd]; exact sq.w.symm
    · rw [Category.assoc, hoPullback.mk_path, ← Category.assoc]
      have e : j ≫ e₀ = lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ j ▷ Δ[1] := by
        ext : 1 <;> simp [e₀, SSet.comp_const]
      rw [show (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ e₀ = _ from e, Category.assoc, hGj,
        lift_fst_assoc, Category.id_comp]
  · exact hoPullback.mk_snd _ _ _ _ _

/-- An approximating map of Kan complexes is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_approximates [SSet.KanComplex L] {i : K ⟶ L}
    (hi : Approximates i) : IsWeakEquivalence i := by
  let p := hoPullback.snd i (𝟙 L)
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    intro _ _ _ h
    obtain ⟨n⟩ := h
    exact hasLiftingProperty_boundary hi n
  -- a section of the projection
  have := hp _ (MorphismProperty.monomorphisms.infer_property (⊥ : L.Subcomplex).ι)
  have sq : CommSq ((SSet.Subcomplex.isInitialBot (X := L)).to (hoPullback i (𝟙 L)))
      (⊥ : L.Subcomplex).ι p (𝟙 L) :=
    ⟨(SSet.Subcomplex.isInitialBot (X := L)).hom_ext _ _⟩
  let s := sq.lift
  have hs : s ≫ p = 𝟙 L := sq.fac_right
  let r := s ≫ hoPullback.fst i (𝟙 L)
  refine isWeakEquivalence_of_homotopyInverse i r ?_ ?_
  · -- two lifts of `i` are homotopic over it
    let b₁ : K ⟶ hoPullback i (𝟙 L) := hoPullback.lift (show 𝟙 K ≫ i = i ≫ 𝟙 L by simp)
    let j : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
    have : Mono (j ▷ K) := ⟨fun g g' e => CartesianMonoidalCategory.hom_ext _ _
      ((cancel_mono j).1 (by simpa using congrArg (· ≫ fst _ _) e))
      (by simpa using congrArg (· ≫ snd _ _) e)⟩
    have := hp _ (MorphismProperty.monomorphisms.infer_property (j ▷ K))
    have sq' : CommSq (boundaryOneTensorDesc (i ≫ s) b₁)
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ K) p (snd _ K ≫ i) := by
      refine ⟨?_⟩
      rw [boundary_ι_whiskerRight_comp]
      have e : ∀ e : Fin 2, pathSpace.incl K e ≫ snd _ K ≫ i = i := fun e => by
        simp [pathSpace.incl]
      rw [e 0, e 1]
      ext m x
      simp only [NatTrans.comp_app, boundaryOneTensorDesc]
      have h₀ : (i ≫ s) ≫ p = i := by rw [Category.assoc, hs, Category.comp_id]
      have h₁ : b₁ ≫ p = i := hoPullback.lift_snd _
      change p.app m (if SSet.stdSimplex.asOrderHom x.1.1 0 = 0 then (i ≫ s).app m x.2
        else b₁.app m x.2) = if SSet.stdSimplex.asOrderHom x.1.1 0 = 0 then i.app m x.2
        else i.app m x.2
      split_ifs
      · exact congrArg (fun t => t.app m x.2) h₀
      · exact congrArg (fun t => t.app m x.2) h₁
    obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq sq'.fac_left
    refine HomotopyClass.mk_eq_of_homotopy
      { h := (β_ K (Δ[1] : SSet.{u})).hom ≫ sq'.lift ≫ hoPullback.fst i (𝟙 L)
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }
    · change lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ _ = _
      rw [reassoc_of% lift_const_braiding K 0, reassoc_of% e₀]
      rfl
    · change lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ _ = _
      rw [reassoc_of% lift_const_braiding K 1, reassoc_of% e₁]
      exact hoPullback.lift_fst _
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · refine HomotopyClass.mk_eq_of_homotopy
      { h := (β_ L (Δ[1] : SSet.{u})).hom ≫ uncurry (s ≫ hoPullback.path i (𝟙 L))
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }
    · change lift (𝟙 L) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ _ = _
      rw [reassoc_of% lift_const_braiding L 0, ← pathSpace.comp_ev, Category.assoc,
        ← hoPullback.condition₀]
      exact (Category.assoc _ _ _).symm
    · change lift (𝟙 L) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ _ = _
      rw [reassoc_of% lift_const_braiding L 1, ← pathSpace.comp_ev, Category.assoc,
        ← hoPullback.condition₁, Category.comp_id]
      exact hs
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

end BraidedDualizability.BrTensModel.Small
