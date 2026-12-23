/-
Tests for the collage of a map of simplicial sets.
-/
import Canon.Published2.Collage

/-!
# Tests for the collage of a map

The vertices of the collage are those of the source and of the target.  The collage of an identity
is the cylinder.
-/

namespace Published2.Collage.Sanity

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

variable {A B : SSet.{u}}

/-- Two simplices of the collage are equal when their maps to `[1]`, their simplices in `B` and
their lifts to `A` are equal. -/
theorem ext {f : A ⟶ B} {n : SimplexCategory} {x y : SSet.CollageSimplex f (𝟙 B) n} (hρ : x.ρ = y.ρ)
    (hc : x.c = y.c) (ha : ∀ (m : SimplexCategory) (τ : Fin (m.len + 1) →o Fin (n.len + 1)) h h',
      x.a τ h = y.a τ h') : x = y := by
  obtain ⟨ρ, c, a, b, _, _, _, hb⟩ := x
  obtain ⟨ρ', c', a', b', _, _, _, hb'⟩ := y
  obtain rfl : ρ = ρ' := hρ
  obtain rfl : c = c' := hc
  obtain rfl : a = a' := by
    funext m τ h
    exact ha m τ h h
  obtain rfl : b = b' := by
    funext m τ h
    exact (hb τ h).trans (hb' τ h).symm
  rfl

/-- The map from the vertices of `A` and of `B` to those of the collage. -/
def vertex (f : A ⟶ B) : A _⦋0⦌ ⊕ B _⦋0⦌ → (collage f) _⦋0⦌ :=
  Sum.elim ((SSet.collage.inl f (𝟙 B)).app (op ⦋0⦌)) ((SSet.collage.inr f (𝟙 B)).app (op ⦋0⦌))

/-- The collage has the vertices of `A` and the vertices of `B`. -/
theorem nonempty_vertices_equiv (f : A ⟶ B) :
    Nonempty ((collage f) _⦋0⦌ ≃ A _⦋0⦌ ⊕ B _⦋0⦌) := by
  refine ⟨(Equiv.ofBijective (vertex f) ⟨?_, fun x => ?_⟩).symm⟩
  · -- the map to `[1]` tells the two kinds of vertices apart; the lifts and the simplices of `B`
    -- give back the vertices
    have hρ {x y : SSet.CollageSimplex f (𝟙 B) ⦋0⦌} (h : x = y) : x.ρ 0 = y.ρ 0 := by rw [h]
    have ha {x y : SSet.CollageSimplex f (𝟙 B) ⦋0⦌} (h : x = y) (h₁ h₂) :
        x.a OrderHom.id h₁ = y.a OrderHom.id h₂ := by subst h; rfl
    rintro (a | b) (a' | b') h
    · refine congrArg Sum.inl ?_
      have := ha h (fun _ => rfl) fun _ => rfl
      exact (A.map_id_apply _ a).symm.trans (this.trans (A.map_id_apply _ a'))
    · exact absurd (show (0 : Fin 2) = 1 from hρ h) (by decide)
    · exact absurd (show (1 : Fin 2) = 0 from hρ h) (by decide)
    · exact congrArg Sum.inr (congrArg SSet.CollageSimplex.c h)
  · let x : SSet.CollageSimplex f (𝟙 B) ⦋0⦌ := x
    by_cases h : x.ρ 0 = 0
    · have hx (i) : x.ρ i = 0 := Subsingleton.elim (0 : Fin 1) i ▸ h
      refine ⟨Sum.inl (x.a OrderHom.id hx), ext (OrderHom.ext _ _ (funext fun i => (hx i).symm)) ?_
        fun m τ _ _ => (x.a_map OrderHom.id (SimplexCategory.Hom.mk τ) hx).symm⟩
      exact (x.f_a _ hx).trans (B.map_id_apply _ _)
    · have hx (i) : x.ρ i = 1 := Subsingleton.elim (0 : Fin 1) i ▸ Fin.eq_one_of_ne_zero _ h
      exact ⟨Sum.inr x.c, ext (OrderHom.ext _ _ (funext fun i => (hx i).symm)) rfl
        fun _ _ h₀ _ => absurd (show (1 : Fin 2) = 0 from h₀ 0) (by decide)⟩

/-- The simplex of the collage of an identity given by a simplex and a map to `[1]`. -/
def cylinderSimplex (A : SSet.{u}) (n : SimplexCategory) (c : A.obj (op n))
    (ρ : Fin (n.len + 1) →o Fin 2) : SSet.CollageSimplex (𝟙 A) (𝟙 A) n where
  ρ := ρ
  c := c
  a m τ _ := A.map (Quiver.Hom.op (X := m) (Y := n) (.mk τ)) c
  b m τ _ := A.map (Quiver.Hom.op (X := m) (Y := n) (.mk τ)) c
  a_map m _ τ σ _ := A.map_comp_apply (Quiver.Hom.op (X := m) (Y := n) (.mk τ)) σ.op c
  b_map m _ τ σ _ := A.map_comp_apply (Quiver.Hom.op (X := m) (Y := n) (.mk τ)) σ.op c
  f_a _ _ _ := rfl
  g_b _ _ _ := rfl

/-- The collage of an identity is the cylinder. -/
theorem nonempty_iso_cylinder (A : SSet.{u}) : Nonempty (collage (𝟙 A) ≅ A ⊗ Δ[1]) := by
  refine ⟨NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun x : SSet.CollageSimplex (𝟙 A) (𝟙 A) n.unop =>
        (x.c, SSet.stdSimplex.objEquiv.symm (.mk x.ρ))
      invFun := fun y => cylinderSimplex A n.unop y.1 (SSet.stdSimplex.objEquiv y.2).toOrderHom
      left_inv := fun x => ext rfl rfl fun m τ h _ => (x.f_a τ h).symm
      right_inv := fun y => rfl }) ?_⟩
  intro n m θ
  rfl

end Published2.Collage.Sanity
