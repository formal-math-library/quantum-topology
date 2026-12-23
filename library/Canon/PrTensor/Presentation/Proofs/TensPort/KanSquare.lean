import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PathGroupoid
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne

/-!
# Homotopies and squares in a Kan complex

A homotopy gives at each vertex an edge, natural in the edges of the source; conversely a square
of edges that commutes in the path groupoid is the boundary of a family of paths over an edge.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

variable {A X : SSet.{w}}

namespace PathGroupoid

open Canon.PathGroupoid

/-- Maps into a simplicial set evaluated on a simplex pushed along an operator. -/
theorem map_map_apply (s : X _⦋2⦌) {a b : SimplexCategory} (f : a ⟶ b) (g : b ⟶ ⦋2⦌) :
    X.map f.op (X.map g.op s) = X.map (f ≫ g).op s := by
  rw [op_comp, Functor.map_comp_apply]

theorem δ_homotopy (H : A ⊗ Δ[1] ⟶ X) {n : ℕ} (i : Fin (n + 2))
    (x : (A ⊗ Δ[1] : SSet) _⦋n + 1⦌) :
    X.δ i (H.app (op ⦋n + 1⦌) x) =
      H.app (op ⦋n⦌) (A.δ i x.1, (Δ[1] : SSet.{w}).δ i x.2) :=
  (NatTrans.naturality_apply H (SimplexCategory.δ i).op x).symm

/-- The edge traced by a homotopy at a vertex. -/
noncomputable def homotopyEdge (H : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    SSet.Edge ((SSet.ι₀ ≫ H).app _ a) ((SSet.ι₁ ≫ H).app _ a) :=
  SSet.Edge.mk (H.app _ (A.σ 0 a, SSet.stdSimplex.objMk₁ 1))
    (by
      refine (δ_homotopy H _ _).trans ?_
      refine congrArg (H.app _) (Prod.ext ?_ ?_)
      · exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ A (i := (0 : Fin 1))) a
      · refine SSet.stdSimplex.objEquiv.injective ?_
        ext i; fin_cases i; rfl)
    (by
      refine (δ_homotopy H _ _).trans ?_
      refine congrArg (H.app _) (Prod.ext ?_ ?_)
      · exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self A (i := (0 : Fin 1))) a
      · refine SSet.stdSimplex.objEquiv.injective ?_
        ext i; fin_cases i; rfl)

@[simp] theorem homotopyEdge_edge (H : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    (homotopyEdge H a).edge = H.app _ (A.σ 0 a, SSet.stdSimplex.objMk₁ 1) := rfl

variable [SSet.KanComplex X]

/-- The edges traced by a homotopy are natural. -/
theorem homotopyEdge_natural (H : A ⊗ Δ[1] ⟶ X) {a b : A _⦋0⦌} (e : SSet.Edge a b) :
    cls (e.map (SSet.ι₀ ≫ H)) ≫ cls (homotopyEdge H b) =
      cls (homotopyEdge H a) ≫ cls (e.map (SSet.ι₁ ≫ H)) := by
  have hw : ∀ (i : Fin 3) (j : Fin 4) (k : Fin 3),
      SimplexCategory.δ i ≫ (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁.{w} (n := 2) j)) =
        SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁.{w} (n := 1) k) →
      (Δ[1] : SSet.{w}).δ i (SSet.stdSimplex.objMk₁ j) = SSet.stdSimplex.objMk₁ k :=
    fun i j k h ↦ SSet.stdSimplex.objEquiv.injective h
  let diag : SSet.Edge ((SSet.ι₀ ≫ H).app _ a) ((SSet.ι₁ ≫ H).app _ b) :=
    SSet.Edge.mk (H.app _ (e.edge, SSet.stdSimplex.objMk₁ 1))
      (by
        refine (δ_homotopy H _ _).trans ?_
        refine congrArg (H.app _) (Prod.ext e.src_eq (SSet.stdSimplex.objEquiv.injective ?_))
        ext i; fin_cases i; rfl)
      (by
        refine (δ_homotopy H _ _).trans ?_
        refine congrArg (H.app _) (Prod.ext e.tgt_eq (SSet.stdSimplex.objEquiv.injective ?_))
        ext i; fin_cases i; rfl)
  have lower : SSet.Edge.CompStruct (e.map (SSet.ι₀ ≫ H)) (homotopyEdge H b) diag :=
    SSet.Edge.CompStruct.mk (H.app _ (A.σ 1 e.edge, SSet.stdSimplex.objMk₁ 2))
      (by
        refine (δ_homotopy H _ _).trans ?_
        refine congrArg (H.app _) (Prod.ext ?_ ?_)
        · exact ConcreteCategory.congr_hom
            (SimplicialObject.δ_comp_σ_succ A (i := (1 : Fin 2))) e.edge
        · refine SSet.stdSimplex.objEquiv.injective ?_
          ext i; fin_cases i <;> rfl)
      (by
        refine (δ_homotopy H _ _).trans ?_
        refine congrArg (H.app _) (Prod.ext ?_ (hw _ _ _ (by ext i; fin_cases i <;> rfl)))
        refine Eq.trans ?_ (congrArg (A.σ 0) e.tgt_eq)
        exact ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_of_le A (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) e.edge)
      (by
        refine (δ_homotopy H _ _).trans ?_
        refine congrArg (H.app _) (Prod.ext ?_ (hw _ _ _ (by ext i; fin_cases i <;> rfl)))
        exact ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_self A (i := (1 : Fin 2))) e.edge)
  have upper : SSet.Edge.CompStruct (homotopyEdge H a) (e.map (SSet.ι₁ ≫ H)) diag :=
    SSet.Edge.CompStruct.mk (H.app _ (A.σ 0 e.edge, SSet.stdSimplex.objMk₁ 1))
      (by
        refine (δ_homotopy H _ _).trans ?_
        refine congrArg (H.app _) (Prod.ext ?_ (hw _ _ _ (by ext i; fin_cases i <;> rfl)))
        refine Eq.trans ?_ (congrArg (A.σ 0) e.src_eq)
        exact ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_of_gt A (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by
            decide)) e.edge)
      (by
        refine (δ_homotopy H _ _).trans ?_
        refine congrArg (H.app _) (Prod.ext ?_ ?_)
        · exact ConcreteCategory.congr_hom
            (SimplicialObject.δ_comp_σ_self A (i := (0 : Fin 2))) e.edge
        · refine SSet.stdSimplex.objEquiv.injective ?_
          ext i; fin_cases i <;> rfl)
      (by
        refine (δ_homotopy H _ _).trans ?_
        refine congrArg (H.app _) (Prod.ext ?_ (hw _ _ _ (by ext i; fin_cases i <;> rfl)))
        exact ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_succ A (i := (0 : Fin 2))) e.edge)
  exact (cls_comp lower).trans (cls_comp upper).symm

/-- The square `Δ[1] ⊗ Δ[1]` inside the tetrahedron: `(s, t) ↦ s + 2 t` on vertices. -/
noncomputable def squareToSimplex : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ Δ[3] where
  app m := ↾fun x ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨(SSet.stdSimplex.asOrderHom x.1 i).val + 2 * (SSet.stdSimplex.asOrderHom x.2 i).val,
      by
        have h₁ := (SSet.stdSimplex.asOrderHom x.1 i).isLt
        have h₂ := (SSet.stdSimplex.asOrderHom x.2 i).isLt
        show _ < 4
        omega⟩,
      fun i j h ↦ by
        have h₁ := Fin.le_def.1 ((SSet.stdSimplex.asOrderHom x.1).monotone h)
        have h₂ := Fin.le_def.1 ((SSet.stdSimplex.asOrderHom x.2).monotone h)
        exact Fin.le_def.2 (by dsimp only; omega)⟩)

theorem bottom_squareToSimplex :
    SSet.ι₀ ≫ squareToSimplex =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  refine (show _ = (3 : Fin 4).succAbove ((2 : Fin 3).succAbove (SSet.stdSimplex.asOrderHom x i))
    from ?_).trans rfl
  change (⟨(SSet.stdSimplex.asOrderHom x i).val + 2 * ((0 : Fin 2) : ℕ), _⟩ : Fin 4) = _
  apply Fin.ext
  exact (by decide : ∀ u : Fin 2, (u : ℕ) + 2 * ((0 : Fin 2) : ℕ) =
    ((3 : Fin 4).succAbove ((2 : Fin 3).succAbove u) : ℕ)) _

theorem top_squareToSimplex :
    SSet.ι₁ ≫ squareToSimplex =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  refine (show _ = (1 : Fin 4).succAbove ((0 : Fin 3).succAbove (SSet.stdSimplex.asOrderHom x i))
    from ?_).trans rfl
  change (⟨(SSet.stdSimplex.asOrderHom x i).val + 2 * ((1 : Fin 2) : ℕ), _⟩ : Fin 4) = _
  apply Fin.ext
  exact (by decide : ∀ u : Fin 2, (u : ℕ) + 2 * ((1 : Fin 2) : ℕ) =
    ((1 : Fin 4).succAbove ((0 : Fin 3).succAbove u) : ℕ)) _

theorem left_squareToSimplex :
    SSet.stdSimplex.δ (1 : Fin 2) ▷ Δ[1] ≫ squareToSimplex =
      snd _ _ ≫ SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (3 : Fin 4) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  refine (show _ = (3 : Fin 4).succAbove ((1 : Fin 3).succAbove (SSet.stdSimplex.asOrderHom x.2 i))
    from ?_).trans rfl
  change (⟨((1 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom x.1 i)).val +
    2 * (SSet.stdSimplex.asOrderHom x.2 i).val, _⟩ : Fin 4) = _
  apply Fin.ext
  exact (by decide : ∀ (v : Fin 1) (u : Fin 2), ((1 : Fin 2).succAbove v : ℕ) + 2 * (u : ℕ) =
    ((3 : Fin 4).succAbove ((1 : Fin 3).succAbove u) : ℕ)) _ _

theorem right_squareToSimplex :
    SSet.stdSimplex.δ (0 : Fin 2) ▷ Δ[1] ≫ squareToSimplex =
      snd _ _ ≫ SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.δ (2 : Fin 4) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  refine (show _ = (2 : Fin 4).succAbove ((0 : Fin 3).succAbove (SSet.stdSimplex.asOrderHom x.2 i))
    from ?_).trans rfl
  change (⟨((0 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom x.1 i)).val +
    2 * (SSet.stdSimplex.asOrderHom x.2 i).val, _⟩ : Fin 4) = _
  apply Fin.ext
  exact (by decide : ∀ (v : Fin 1) (u : Fin 2), ((0 : Fin 2).succAbove v : ℕ) + 2 * (u : ℕ) =
    ((2 : Fin 4).succAbove ((0 : Fin 3).succAbove u) : ℕ)) _ _

/-- A square of edges commuting in the path groupoid bounds a family of paths over an edge. -/
theorem exists_square {a b c d : X _⦋0⦌} (e : SSet.Edge a b) (e' : SSet.Edge c d)
    (γ : SSet.Edge a c) (γ' : SSet.Edge b d) (h : cls e ≫ cls γ' = cls γ ≫ cls e') :
    ∃ H : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ X,
      SSet.ι₀ ≫ H = SSet.yonedaEquiv.symm e.edge ∧ SSet.ι₁ ≫ H = SSet.yonedaEquiv.symm e'.edge ∧
      SSet.stdSimplex.δ (1 : Fin 2) ▷ Δ[1] ≫ H = snd _ _ ≫ SSet.yonedaEquiv.symm γ.edge ∧
      SSet.stdSimplex.δ (0 : Fin 2) ▷ Δ[1] ≫ H = snd _ _ ≫ SSet.yonedaEquiv.symm γ'.edge := by
  obtain ⟨D, hD⟩ := cls_surjective (cls e ≫ cls γ')
  obtain ⟨g, hg⟩ := cls_surjective (inv (cls e) ≫ cls γ)
  obtain ⟨t₂⟩ := nonempty_compStruct hD.symm
  obtain ⟨t₁⟩ := nonempty_compStruct (h.symm.trans hD.symm)
  obtain ⟨t₃⟩ := nonempty_compStruct
    (show cls e ≫ cls g = cls γ by rw [hg, IsIso.hom_inv_id_assoc])
  let f : ∀ (j : Fin 4) (_ : j ≠ 0), (Δ[2] : SSet.{w}) ⟶ X := fun j _ ↦
    if j = 1 then SSet.yonedaEquiv.symm t₁.simplex else
      if j = 2 then SSet.yonedaEquiv.symm t₂.simplex else SSet.yonedaEquiv.symm t₃.simplex
  obtain ⟨τ, hτ⟩ := SSet.horn.IsCompatible.exists_lift_of_kanComplex (n := 2) (i := 0) (f := f)
    (fun j k hj hk hjk ↦ by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          (j = 1 ∧ k = 2) ∨ (j = 1 ∧ k = 3) ∨ (j = 2 ∧ k = 3) := by
        fin_cases j <;> fin_cases k <;> simp_all
      · exact (yonedaEquiv_symm_δ t₁.simplex 1).trans ((congrArg _ (t₁.d₁.trans t₂.d₁.symm)).trans
          (yonedaEquiv_symm_δ t₂.simplex 1).symm)
      · exact (yonedaEquiv_symm_δ t₁.simplex 2).trans ((congrArg _ (t₁.d₂.trans t₃.d₁.symm)).trans
          (yonedaEquiv_symm_δ t₃.simplex 1).symm)
      · exact (yonedaEquiv_symm_δ t₂.simplex 2).trans ((congrArg _ (t₂.d₂.trans t₃.d₂.symm)).trans
          (yonedaEquiv_symm_δ t₃.simplex 2).symm))
  have h₁ : SSet.stdSimplex.δ (1 : Fin 4) ≫ τ = SSet.yonedaEquiv.symm t₁.simplex :=
    hτ 1 (by decide)
  have h₂ : SSet.stdSimplex.δ (2 : Fin 4) ≫ τ = SSet.yonedaEquiv.symm t₂.simplex :=
    hτ 2 (by decide)
  have h₃ : SSet.stdSimplex.δ (3 : Fin 4) ≫ τ = SSet.yonedaEquiv.symm t₃.simplex :=
    hτ 3 (by decide)
  refine ⟨squareToSimplex ≫ τ, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, bottom_squareToSimplex, Category.assoc, h₃]
    exact (yonedaEquiv_symm_δ _ _).trans (congrArg _ t₃.d₂)
  · rw [← Category.assoc, top_squareToSimplex, Category.assoc, h₁]
    exact (yonedaEquiv_symm_δ _ _).trans (congrArg _ t₁.d₀)
  · rw [← Category.assoc, left_squareToSimplex, Category.assoc, Category.assoc, h₃]
    exact congrArg (_ ≫ ·) ((yonedaEquiv_symm_δ _ _).trans (congrArg _ t₃.d₁))
  · rw [← Category.assoc, right_squareToSimplex, Category.assoc, Category.assoc, h₂]
    exact congrArg (_ ≫ ·) ((yonedaEquiv_symm_δ _ _).trans (congrArg _ t₂.d₀))

end PathGroupoid

end BraidedDualizability.BrTensModel.Universe
