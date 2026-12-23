import Canon.Lemmas.ComplementaryLemmas.EtaleGroupoid.Inverse
import Canon.Lemmas.ComplementaryLemmas.FibrePaths.Basic

noncomputable section

namespace ComplementaryLemmas.EtaleGroupoid

open CategoryTheory AlgebraicGeometry Scheme FibrePaths

variable {X Y : Scheme.{0}}

/-- On loops, the functor of a morphism of schemes is the homomorphism of fundamental groups. -/
theorem map_loop (f : X ⟶ Y) (x : EtaleGroupoid X) (γ : x ⟶ x) :
    (map f).map γ = EtaleFundamentalGroup.map f x.point γ :=
  map_eq f x γ

/-- Any two geometric points of a connected scheme are joined by a path. -/
theorem nonempty_hom [PreconnectedSpace X] (x y : EtaleGroupoid X) : Nonempty (x ⟶ y) :=
  nonempty_path x.point y.point

/-- Geometric points in different parts of a disconnected scheme are not joined by a path. -/
theorem isEmpty_hom {U : X.Opens} (hU : IsClosed (U : Set X)) {x y : EtaleGroupoid X}
    (hx : x.point.hom default ∈ U) (hy : y.point.hom default ∉ U) : IsEmpty (x ⟶ y) := by
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by simpa using hU)
  let Z : X.FiniteEtale := MorphismProperty.Over.mk ⊤ U.ι ⟨inferInstance, inferInstance⟩
  refine ⟨fun γ => hy ?_⟩
  obtain ⟨t, -⟩ := exists_toHom_default_eq x.point Z (⟨_, hx⟩ : U) rfl
  let s : Fib y.point Z := γ.hom.app Z t
  have hs : toHom s ≫ U.ι = y.point.hom := toHom_proj s
  rw [← hs]
  exact (toHom s default).2

end ComplementaryLemmas.EtaleGroupoid

end
