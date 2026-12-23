import Canon.TangleGeneral.Values.Proofs.Exchange.MemberStep
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.ParameterSheet
import Canon.TangleGeneral.Values.Proofs.Exchange.SheetPath

/-!
# The path of an exchange from one layout

Intervals and a function depending on a parameter, with its whole and its last column admissible,
give at two parameters sheets whose wholes and last columns are joined by edges, the second over
the last column of the first.  So two members agreeing with the layout at the two parameters have
a path between them.

## Main definitions

* `TangleGeneral.Values.squareSimplex`: a square of parameters as a path of paths.

## Main results

* `TangleGeneral.Values.MemberLayout.exists_parameter_edges`: the edges of two parameters.
* `TangleGeneral.Values.MemberLayout.hasMemberPath`: **the path between two members.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange

noncomputable section

namespace TangleGeneral.Values

variable {S : Type}

/-- A square of parameters on the product of two intervals. -/
def squareMap (x : Fin 2 → Fin 2 → S) : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ SSet.codisc S where
  app m := ↾fun st : (Δ[1] : SSet.{0}).obj m × (Δ[1] : SSet.{0}).obj m ↦
    fun i ↦ x ((SSet.stdSimplex.objEquiv st.1).toOrderHom i)
      ((SSet.stdSimplex.objEquiv st.2).toOrderHom i)
  naturality _ _ _ := rfl

/-- A square of parameters as a path of paths: `x t l` is at time `t` of the `l`-th path. -/
def squareSimplex (x : Fin 2 → Fin 2 → S) : Δ[1] ⟶ pathSpace (SSet.codisc S) :=
  curry (squareMap x)

/-- The two sides across the paths. -/
theorem squareSimplex_ev (x : Fin 2 → Fin 2 → S) (i : Fin 2) :
    squareSimplex x ≫ pathSpace.ev _ i = SSet.codiscSimplex (x i) := by
  rw [pathSpace.comp_ev, squareSimplex, uncurry_curry]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  rfl

/-- The two paths. -/
theorem intervalVertex_squareSimplex (x : Fin 2 → Fin 2 → S) (k : Fin 2) :
    intervalVertex k ≫ squareSimplex x = pathSpace.ofHom (SSet.codiscSimplex fun t ↦ x t k) := by
  rw [squareSimplex, pathSpace.ofHom, ← curry_natural_left]
  refine congrArg curry (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
  rfl

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Z : Local.Diagram 3} {τ : ModelTheory Z} {K : Fin 3 → SimplexCategory}

/-- Equal intervals give equal values. -/
theorem ModelTheory.value_eq {G G' : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ} (e : G = G')
    (h : IsSolidModel G q) (ha : τ.Allowed G q) (h' : IsSolidModel G' q)
    (ha' : τ.Allowed G' q) : τ.value h ha = τ.value h' ha' := by
  subst e
  rfl

/-- Equal intervals give equal slides. -/
theorem IsSlidable.slideValue_eq {G G' : SolidGrid E K} {T T' : SlideTarget}
    {q : (Fin 2 → ℝ) × E → ℝ} (e : G = G') (eT : T = T') (h : IsSlidable G T q)
    (h' : IsSlidable G' T' q) : h.slideValue τ = h'.slideValue τ := by
  subst e eT
  rfl

namespace MemberLayout

variable {A G B : ℕ} {L : MemberLayout E A G B} {a b e : ℕ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌}
  {k : ⦋e⦌ ⟶ ⦋B⦌} {mk : Fin (a + 1) → Objects (tripleCells Z)} (p₀ p₁ : E)

/-- The part over a vertex of an admissible part slides. -/
theorem IsPiece.slidable_part (h : L.IsPiece τ f g k) (i : Fin (a + 1)) :
    IsSlidable (L.part (SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ f) g k) (L.target (f.toOrderHom i))
      L.height := by
  rw [SimplexCategory.const_comp]
  exact h.slidable i

/-- The path between the values at two parameters. -/
def parameterPath (h : L.IsPiece τ f g k) :
    Δ[1] ⟶ (((tripleCells Z).obj (op ⦋a⦌)).obj (op ⦋b⦌)).obj (op ⦋e⦌) :=
  SSet.codiscSimplex ![p₀, p₁] ≫ τ.value h.isModel h.allowed

/-- The slides between two parameters. -/
def parameterSquare (h : L.IsPiece τ f g k) (i : Fin (a + 1)) :
    Δ[1] ⟶ pathSpace ((((tripleCells Z) _⦋0⦌).obj (op ⦋b⦌)).obj (op ⦋e⦌)) :=
  squareSimplex (fun t l ↦ (![p₀, p₁] l, ![(0 : ℝ), 1] t)) ≫
    (ihom Δ[1]).map ((h.slidable_part i).slideValue τ)

/-- **The squares between two parameters** at the vertices of a part. -/
def parameterSquares (h : L.IsPiece τ f g k)
    (hmk : ∀ i, (L.target (f.toOrderHom i)).object τ = mk i) :
    VertexSquares (⟨a, mk⟩ : ChainShape (Objects (tripleCells Z))) (parameterPath p₀ p₁ h) where
  square := parameterSquare p₀ p₁ h
  square_fst i := by
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathSpace.map_ev _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (squareSimplex_ev _ _))))).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (SSet.codiscSimplex ![p₀, p₁] ≫ ·)
      ((congrArg (τ.value h.isModel h.allowed ≫ ·)
        (tripleCells_map_fst (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) ⦋b⦌ ⦋e⦌)).trans
          (τ.value_map h.isModel h.allowed _)).symm)
    refine Eq.trans ?_ (congrArg (SSet.codiscSimplex ![p₀, p₁] ≫ ·)
      (ModelTheory.value_eq (L.part_slice f g k _).symm (h.slidable_part i).isModel
        (L.part_slice f g k _ ▸ τ.allowed_reindex h.allowed _) _ _))
    refine Eq.trans ?_ ((h.slidable_part i).slideValue_zero τ _ ![p₀, p₁])
    refine congrArg (SSet.codiscSimplex · ≫ _) (funext fun l ↦ ?_)
    fin_cases l <;> rfl
  square_snd i := by
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathSpace.map_ev _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (squareSimplex_ev _ _))))).trans ?_
    refine Eq.trans ?_ (congrArg (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ·)
      ((congrArg (objectValue · _ _) (hmk i)).symm.trans
        ((L.target _).objectValue_object τ b e)).symm)
    have hc : ∀ x : ℝ, (ContinuousAffineMap.lineMap (R := ℝ) (p₀, (1 : ℝ)) (p₁, 1) x).2 = 1 :=
      fun x ↦ by simp [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply]
    refine Eq.trans ?_ ((τ.value_congr (h.slidable_part i).slide ((h.slidable_part i).allowed τ)
      ((L.target (f.toOrderHom i)).isSolidModel ℝ _)
      (τ.allowed_of_avoids ((L.target (f.toOrderHom i)).isSolidModel ℝ _)
        (L.target (f.toOrderHom i)).avoids)
      (ContinuousAffineMap.lineMap (p₀, (1 : ℝ)) (p₁, 1))
      (fun r y x ↦ by simp [slideSolid, SlideTarget.grid, hc, times_ends.2.2.1])
      (fun r y x ↦ by simp [slideSolid, SlideTarget.grid, hc, times_ends.2.2.1])
      (fun z x ↦ by simp [slideHeight, hc, times_ends.2.2.2]) ![(0 : ℝ), 1]).trans ?_)
    · refine congrArg (SSet.codiscSimplex · ≫ _) (funext fun l ↦ ?_)
      fin_cases l <;> simp [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply]
    · refine ((τ.value_congr ((L.target (f.toOrderHom i)).isSolidModel ℝ _)
        (τ.allowed_of_avoids ((L.target (f.toOrderHom i)).isSolidModel ℝ _)
          (L.target (f.toOrderHom i)).avoids)
        ((L.target (f.toOrderHom i)).isSolidModel ℝ _) _
        (ContinuousAffineMap.const ℝ ℝ (0 : ℝ)) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
        ![(0 : ℝ), 1]).symm).trans ?_
      exact (congrArg (· ≫ _) (isTerminal_from_codiscSimplex (0 : ℝ)).symm).trans
        (Category.assoc _ _ _)

/-- The ends of the path and of the squares are those of the two sheets. -/
theorem parameterSquares_ends (h : L.IsPiece τ f g k)
    (hmk : ∀ i, (L.target (f.toOrderHom i)).object τ = mk i) :
    (intervalVertex 0 ≫ parameterPath p₀ p₁ h = (L.toSheet τ p₀).value h ∧
      intervalVertex 1 ≫ parameterPath p₀ p₁ h = (L.toSheet τ p₁).value h) ∧
    ∀ i l, intervalVertex l ≫ (parameterSquares p₀ p₁ h hmk).square i =
      pathSpace.ofHom (![(L.toSheet τ p₀).path ((L.toSheet τ p₀).isPiece_vertex h i),
        (L.toSheet τ p₁).path ((L.toSheet τ p₁).isPiece_vertex h i)] l) := by
  refine ⟨⟨intervalVertex_codiscSimplex_comp _ _ _, intervalVertex_codiscSimplex_comp _ _ _⟩,
    fun i l ↦ ?_⟩
  refine (Category.assoc _ _ _).symm.trans ?_
  refine ((congrArg (· ≫ _) (intervalVertex_squareSimplex _ _)).trans
    (pathSpace.ofHom_map _ _)).trans ?_
  refine congrArg pathSpace.ofHom ?_
  have hv : ∀ p : E, (L.toSheet τ p).path ((L.toSheet τ p).isPiece_vertex h i) =
      SSet.codiscSimplex ![(p, (0 : ℝ)), (p, 1)] ≫ (h.slidable_part i).slideValue τ := fun p ↦
    congrArg (_ ≫ ·) (IsSlidable.slideValue_eq rfl rfl _ _)
  fin_cases l
  · refine Eq.trans ?_ (hv p₀).symm
    refine congrArg (SSet.codiscSimplex · ≫ _) (funext fun t ↦ ?_)
    fin_cases t <;> rfl
  · refine Eq.trans ?_ (hv p₁).symm
    refine congrArg (SSet.codiscSimplex · ≫ _) (funext fun t ↦ ?_)
    fin_cases t <;> rfl

/-- **The edges of two parameters**, with a common face. -/
theorem exists_parameter_edges (h : L.IsPiece τ f g k)
    (hmk : ∀ i, (L.target (f.toOrderHom i)).object τ = mk i) {a₃ b₃ : ℕ} {f₃ : ⦋a₃⦌ ⟶ ⦋A⦌}
    {g₃ : ⦋b₃⦌ ⟶ ⦋G⦌} {mk₃ : Fin (a₃ + 1) → Objects (tripleCells Z)}
    (h₃ : L.IsPiece τ f₃ g₃ k) (hmk₃ : ∀ i, (L.target (f₃.toOrderHom i)).object τ = mk₃ i)
    (θ : (⟨a₃, mk₃⟩ : ChainShape (Objects (tripleCells Z))) ⟶ ⟨a, mk⟩) (β : ⦋b₃⦌ ⟶ ⦋b⦌)
    (hθ : ChainShape.Hom.index θ ≫ f₃ = f) (hβ : β ≫ g = g₃) :
    ∃ (E₁ : SSet.Edge ((L.toSheet τ p₀).point h hmk) ((L.toSheet τ p₁).point h hmk))
      (E₃ : SSet.Edge ((L.toSheet τ p₀).point h₃ hmk₃) ((L.toSheet τ p₁).point h₃ hmk₃)),
      imageAt ((chainFibre (tripleCells Z)).map θ) E₃.edge = faceAt β E₁.edge := by
  obtain ⟨⟨h₀, h₁⟩, hQ⟩ := parameterSquares_ends p₀ p₁ h hmk
  obtain ⟨⟨h₃₀, h₃₁⟩, hQ₃⟩ := parameterSquares_ends p₀ p₁ h₃ hmk₃
  refine Sheet.exists_edges_of_squares (L.toSheet τ p₀) (L.toSheet τ p₁) h hmk h hmk h₃ hmk₃ h₃
    hmk₃ θ β (parameterSquares p₀ p₁ h hmk) h₀ h₁ hQ (parameterSquares p₀ p₁ h₃ hmk₃) h₃₀ h₃₁ hQ₃
    ?_ fun u ↦ ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ?_
    refine ((congrArg (_ ≫ ·) (tripleCells_map_fst (ChainShape.Hom.index θ) ⦋b₃⦌ ⦋e⦌)).trans
      (τ.value_map h₃.isModel h₃.allowed _)).trans (Eq.trans ?_
        (τ.value_map h.isModel h.allowed (tripleMap (𝟙 _) β (𝟙 _))).symm)
    refine ModelTheory.value_eq ?_ _ _ _ _
    simp only [MemberLayout.part_reindex, Category.id_comp, hθ, hβ]
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    refine (congrArg (ihom Δ[1]).map ?_).trans ((ihom Δ[1]).map_comp _ _)
    refine Eq.trans ?_ ((h.slidable_part u).slideValue_map τ (tripleMap (𝟙 _) β (𝟙 _))).symm
    subst hθ
    refine IsSlidable.slideValue_eq ?_ rfl _ _
    simp only [MemberLayout.part_reindex, Category.id_comp, hβ]
    exact congrArg (fun v ↦ L.part v g₃ k) (by
      rw [SimplexCategory.const_comp, SimplexCategory.const_comp]; rfl)

/-- **The path between two members** agreeing with a layout at two parameters. -/
theorem hasMemberPath (L : MemberLayout E 3 3 1) (hW : IsTripleSegal (tripleCells Z))
    {o : Bool → Objects (tripleCells Z)} {S S' : Sheet (tripleCells Z) 3 3 1}
    (hL : ∀ i, (L.target i).object τ = ![o true, o false, o true, o false] i)
    (hwhole : L.IsPiece τ (between (m := 3) 0 3) (between (m := 3) 0 3) (𝟙 ⦋1⦌))
    (hlast : L.IsPiece τ (𝟙 ⦋3⦌) (vertexInto 3 3) (𝟙 ⦋1⦌))
    (e₀ : (L.toSheet τ p₀).Agrees S (between (m := 3) 0 3) (between (m := 3) 0 3) (𝟙 ⦋1⦌)
      (between (m := 3) 0 3) (between (m := 3) 0 3) (𝟙 ⦋1⦌))
    (e₀' : (L.toSheet τ p₀).Agrees S (𝟙 ⦋3⦌) (vertexInto 3 3) (𝟙 ⦋1⦌)
      (𝟙 ⦋3⦌) (vertexInto 3 3) (𝟙 ⦋1⦌))
    (e₁ : (L.toSheet τ p₁).Agrees S' (between (m := 3) 0 3) (between (m := 3) 0 3) (𝟙 ⦋1⦌)
      (between (m := 3) 0 3) (between (m := 3) 0 3) (𝟙 ⦋1⦌))
    (e₁' : (L.toSheet τ p₁).Agrees S' (𝟙 ⦋3⦌) (vertexInto 3 3) (𝟙 ⦋1⦌)
      (𝟙 ⦋3⦌) (vertexInto 3 3) (𝟙 ⦋1⦌)) :
    HasMemberPath hW o S S' := by
  intro w hmk w' hmk' v hmk₃ v' hmk₃'
  have hm : ∀ i, (L.target ((between (m := 3) 0 3).toOrderHom i)).object τ =
      ![o true, o false] i := fun i ↦ by rw [hL]; fin_cases i <;> rfl
  have hm₃ : ∀ i, (L.target ((𝟙 ⦋3⦌ : ⦋3⦌ ⟶ ⦋3⦌).toOrderHom i)).object τ =
      ![o true, o false, o true, o false] i := fun i ↦ hL i
  rw [← e₀ hwhole hm w hmk, ← e₁ hwhole hm w' hmk', ← e₀' hlast hm₃ v hmk₃,
    ← e₁' hlast hm₃ v' hmk₃']
  exact exists_parameter_edges p₀ p₁ hwhole hm hlast hm₃ _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (by ext i; fin_cases i <;> rfl) (by decide)

end MemberLayout

end TangleGeneral.Values
