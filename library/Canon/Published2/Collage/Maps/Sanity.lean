/-
Tests for the maps of a collage.
-/
import Canon.Published2.Collage.Maps
import Canon.Published2.Collage.Sanity

/-!
# Tests for the maps of a collage

The two inclusions are the fibres of the time over the ends of the interval, and they are sections
of `f` and of the identity of `B` over `B`.  The edges from `A` to `B` are the edges of `B` that
start at the image of a vertex of `A`, and there are no edges from `B` to `A`.
-/

namespace Published2.Collage.Sanity

universe u

open CategoryTheory Simplicial Opposite SSet

variable {A B : SSet.{u}} (f : A ⟶ B)

/-- Over `B` the inclusion of `A` is `f`. -/
theorem source_toTarget : source f ≫ toTarget f = f :=
  rfl

/-- Over `B` the inclusion of `B` is the identity. -/
theorem target_toTarget : target f ≫ toTarget f = 𝟙 B :=
  rfl

/-- The simplices of `A` have the time `0`. -/
theorem source_time : source f ≫ time f = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
  rfl

/-- The simplices of `B` have the time `1`. -/
theorem target_time : target f ≫ time f = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
  rfl

theorem ρ_eq_of_time_eq {n : SimplexCategory} {x : SSet.CollageSimplex f (𝟙 B) n} {k : Fin 2}
    (hx : (time f).app (op n) x = stdSimplex.const 1 k _) (i) : x.ρ i = k :=
  congrArg (fun s => (stdSimplex.objEquiv s).toOrderHom i) hx

/-- The simplices at the time `0` are those of `A`. -/
theorem existsUnique_source {n : ℕ} (x : (collage f) _⦋n⦌)
    (hx : (time f).app _ x = stdSimplex.const 1 0 _) : ∃! a, (source f).app _ a = x := by
  let y : SSet.CollageSimplex f (𝟙 B) ⦋n⦌ := x
  have hy : ∀ i, y.ρ i = 0 := ρ_eq_of_time_eq f hx
  refine ⟨y.a OrderHom.id hy, ext (OrderHom.ext _ _ (funext fun i => (hy i).symm)) ?_ ?_, ?_⟩
  · exact (y.f_a _ hy).trans (B.map_id_apply _ _)
  · exact fun m τ _ _ => (y.a_map OrderHom.id (SimplexCategory.Hom.mk τ) hy).symm
  · rintro a rfl
    exact (A.map_id_apply _ a).symm

/-- The simplices at the time `1` are those of `B`. -/
theorem existsUnique_target {n : ℕ} (x : (collage f) _⦋n⦌)
    (hx : (time f).app _ x = stdSimplex.const 1 1 _) : ∃! b, (target f).app _ b = x := by
  let y : SSet.CollageSimplex f (𝟙 B) ⦋n⦌ := x
  have hy : ∀ i, y.ρ i = 1 := ρ_eq_of_time_eq f hx
  refine ⟨y.c, ext (OrderHom.ext _ _ (funext fun i => (hy i).symm)) rfl ?_, ?_⟩
  · exact fun _ _ h _ => absurd (show (1 : Fin 2) = 0 from h 0) (by decide)
  · rintro b rfl
    rfl

/-- The edge of the collage that starts at a vertex of `A` and lies over a given edge of `B`. -/
def edge (a : A _⦋0⦌) (e : B _⦋1⦌) (he : B.δ 1 e = f.app _ a) :
    SSet.CollageSimplex f (𝟙 B) ⦋1⦌ where
  ρ := OrderHom.id
  c := e
  a m _ _ := A.map (SimplexCategory.const m ⦋0⦌ 0).op a
  b m τ _ := B.map (Quiver.Hom.op (X := m) (Y := ⦋1⦌) (.mk τ)) e
  a_map m _ _ σ _ := A.map_comp_apply (SimplexCategory.const m ⦋0⦌ 0).op σ.op a
  b_map m _ τ σ _ := B.map_comp_apply (Quiver.Hom.op (X := m) (Y := ⦋1⦌) (.mk τ)) σ.op e
  f_a m τ h := by
    have hτ : SimplexCategory.const m ⦋0⦌ 0 ≫ SimplexCategory.δ 1 = .mk τ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => (h i).symm))
    rw [← hτ]
    have hf := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const m ⦋0⦌ 0).op) a
    refine hf.trans ?_
    refine (congrArg (B.map (SimplexCategory.const m ⦋0⦌ 0).op) he.symm).trans ?_
    exact (B.map_comp_apply (SimplexCategory.δ 1).op (SimplexCategory.const m ⦋0⦌ 0).op e).symm
  g_b _ _ _ := rfl

theorem a_eq_of_eq {n m : SimplexCategory} {x y : SSet.CollageSimplex f (𝟙 B) n} (h : x = y)
    (τ : Fin (m.len + 1) →o Fin (n.len + 1)) (h₁ h₂) : x.a τ h₁ = y.a τ h₂ := by
  subst h
  rfl

/-- The edges from a vertex `a` of `A` to `B` are the edges of `B` that start at `f a`. -/
theorem existsUnique_edge (a : A _⦋0⦌) (e : B _⦋1⦌) (he : B.δ 1 e = f.app _ a) :
    ∃! x : (collage f) _⦋1⦌, (toTarget f).app _ x = e ∧ (collage f).δ 1 x = (source f).app _ a ∧
      (collage f).δ 0 x = (target f).app _ (B.δ 0 e) := by
  have hsub {m : SimplexCategory} (τ : Fin (m.len + 1) →o Fin 1) : τ = OrderHom.const _ 0 :=
    OrderHom.ext _ _ (funext fun i => Subsingleton.elim _ _)
  refine ⟨edge f a e he, ⟨rfl, ext ?_ he ?_, ext ?_ rfl ?_⟩, ?_⟩
  · exact OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)
  · intro m τ _ _
    obtain rfl := hsub τ
    rfl
  · exact OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)
  · exact fun _ _ _ h => absurd (show (1 : Fin 2) = 0 from h 0) (by decide)
  · rintro x ⟨hc, h₁, h₀⟩
    let x : SSet.CollageSimplex f (𝟙 B) ⦋1⦌ := x
    have hρ (i : Fin 2) : x.ρ i = i := by
      fin_cases i
      · exact congrArg (fun y : SSet.CollageSimplex f (𝟙 B) ⦋0⦌ => y.ρ 0) h₁
      · exact congrArg (fun y : SSet.CollageSimplex f (𝟙 B) ⦋0⦌ => y.ρ 0) h₀
    refine ext (OrderHom.ext _ _ (funext hρ)) hc fun m τ h h' => ?_
    obtain rfl : τ = OrderHom.const _ 0 := OrderHom.ext _ _ (funext h')
    exact a_eq_of_eq f h₁ (OrderHom.const _ 0) (fun _ => hρ 0) fun _ => rfl

end Published2.Collage.Sanity
