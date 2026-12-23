import Canon.Bordism.Higher.PBord
import Canon.Published2.StructuredTangle.Space
import Canon.Tangle.Higher.Point

/-!
# Tests for the spaces of tangles with a tangential structure

*The underlying bordisms.*  To forget the structures is a map to the `(e+n)`-uple simplicial space
of embedded bordisms: families are pulled back, and intervals selected, as there.

*The structures.*  A point of a family of tangles keeps its lift when the family is pulled back and
when it is cut down.

*Edges.*  A path in `P` over the plane `ℝ^r × ℝ^e × 0` gives an edge between the points of
`ℝ^r × ℝ^e` labelled by the ends of the path.
-/

namespace Published2.StructuredTangle

namespace SpaceSanity

open CategoryTheory HigherBord HigherTangle Opposite Simplicial

variable {r e n : ℕ} {P : Type} [TopologicalSpace P]
  {θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- There is a map from the space of tangles with a structure to the space of embedded bordisms that
forgets the structures. -/
theorem exists_forget {r e n : ℕ} {P : Type} [TopologicalSpace P]
    (θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))) :
    ∃ F : space θ ⟶ PBordV r n (e + n),
      ∀ (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (σ : Simplex θ (fun i => (K.unop i).len) L.unop.len),
          (F.app K).app L σ = σ.toPBordSimplex :=
  ⟨{ app _ :=
      { app _ := TypeCat.ofHom Simplex.toPBordSimplex
        naturality _ _ _ := rfl }
     naturality _ _ _ := rfl }, fun _ _ _ => rfl⟩

/-- A point of the pullback of a family of tangles keeps its lift. -/
theorem lift_map (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (σ : Simplex θ (fun i => (K.unop i).len) L.unop.len)
    (τ : Simplex θ (fun i => (K.unop i).len) L'.unop.len) (h : ((space θ).obj K).map f σ = τ)
    (s : ExtSimplex L'.unop.len) (v) (hv : v ∈ fibre τ.M s)
    (hv' : v ∈ fibre σ.M (ExtSimplex.map f.unop.toOrderHom s)) :
    (τ.struct s).lift ⟨v, hv⟩ = (σ.struct _).lift ⟨v, hv'⟩ := by
  subst h
  rfl

/-- A point of the part of a family of tangles over selected intervals keeps its lift. -/
theorem lift_app {K K' : (Fin (e + n) → SimplexCategory)ᵒᵖ} (g : K ⟶ K') (L : SimplexCategoryᵒᵖ)
    (σ : Simplex θ (fun i => (K.unop i).len) L.unop.len)
    (τ : Simplex θ (fun i => (K'.unop i).len) L.unop.len) (h : ((space θ).map g).app L σ = τ)
    (s : ExtSimplex L.unop.len) (v) (hv : v ∈ fibre τ.M s) (hv' : v ∈ fibre σ.M s) :
    (τ.struct s).lift ⟨v, hv⟩ = (σ.struct s).lift ⟨v, hv'⟩ := by
  subst h
  rfl

/-- A path in `P` over the plane `ℝ^r × ℝ^e × 0` gives an edge of the space of tangles with two
intervals in each direction, between two points of `ℝ^r × ℝ^e` that are labelled by the ends of the
path. -/
theorem exists_edge (γ : C(ℝ, P)) (hγ : ∀ t, θ (γ t) = basePoint r e n) :
    ∃ (σ : ((space θ).obj (op fun _ => ⦋1⦌)) _⦋1⦌) (σ₀ σ₁ : Simplex θ (fun _ => 1) 0),
      ((space θ).obj (op fun _ => ⦋1⦌)).δ 1 σ = σ₀ ∧ ((space θ).obj (op fun _ => ⦋1⦌)).δ 0 σ = σ₁ ∧
        σ₀.toPBordSimplex = (TangSimplex.point r e n (fun _ => 1) 0).toPBordSimplex ∧
        σ₁.toPBordSimplex = (TangSimplex.point r e n (fun _ => 1) 0).toPBordSimplex ∧
        (∀ s x, (σ₀.struct s).lift x = γ 0) ∧ ∀ s x, (σ₁.struct s).lift x = γ 1 := by
  let σ : Simplex θ (fun _ => 1) 1 :=
    { toPBordSimplex := (TangSimplex.point r e n (fun _ => 1) 1).toPBordSimplex
      struct s := ⟨((TangSimplex.point r e n (fun _ => 1) 1).framing s).isSubmanifold,
        ContinuousMap.const _ (γ (s.1 1)), fun x =>
          (congrArg RealGrassmannian.toSubmodule (hγ (s.1 1))).trans
            (((TangSimplex.point r e n (fun _ => 1) 1).framing s).map_zero x)⟩
      continuous_struct := γ.continuous.comp ((continuous_apply 1).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) }
  refine ⟨σ, _, _, rfl, rfl, rfl, rfl, fun s x => ?_, fun s x => ?_⟩
  · refine congrArg γ (a₁ := ExtSimplex.pushforward _ s.1 1) ?_
    have h : (SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) = 0 := rfl
    simp [ExtSimplex.pushforward, Finset.filter_singleton, h]
  · refine congrArg γ (a₁ := ExtSimplex.pushforward _ s.1 1) ?_
    have h : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = 1 := rfl
    have hs : s.1 0 = 1 := by simpa using s.2
    simp [ExtSimplex.pushforward, Finset.filter_singleton, h, hs]

end SpaceSanity

end Published2.StructuredTangle
