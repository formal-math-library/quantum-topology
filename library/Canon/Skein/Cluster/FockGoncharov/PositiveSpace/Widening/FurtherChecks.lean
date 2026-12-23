import Canon.Skein.Cluster.FockGoncharov.PositiveSpace.Sanity

namespace AlgebraicGeometry

open CategoryTheory

universe u w

variable {P : Type w} [ClusterAlgebra.CoefficientSemifield P]

/-- If every automorphism in the coordinate groupoid is trivial, evaluation at a base chart `α₀`
is a bijection from the collections `{p_α}` of points, compatible along every `ψ_{f,*}`, onto
`X(P)` seen from `α₀`. Without the hypothesis it fails: on `𝔾_m` modulo inversion a compatible
collection is fixed by inversion, and not every point is.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem PositiveSpace.bijective_compatible (X : PositiveSpace.{u})
    (h : ∀ (α : X.G) (γ : Aut α), γ = 1) (α₀ : X.G) :
    Function.Bijective (fun p : {p : ∀ α, (X.ψ.obj α).Point P // ∀ {α β : X.G} (f : α ⟶ β),
      PositiveTorus.Point.map (X.ψ.map f) (p α) = p β} => (p.1 α₀ : X.points α₀ P)) := by
  have hom_eq : ∀ {α β : X.G} (f g : α ⟶ β), f = g := by
    intro α β f g
    have e := congrArg Iso.hom (h α ((Groupoid.isoEquivHom α α).symm (f ≫ Groupoid.inv g)))
    change f ≫ Groupoid.inv g = 𝟙 α at e
    calc f = (f ≫ Groupoid.inv g) ≫ g := by simp
      _ = g := by rw [e, Category.id_comp]
  have map_comp : ∀ {α β γ : X.G} (f : α ⟶ β) (g : β ⟶ γ) (l : (X.ψ.obj α).Point P),
      PositiveTorus.Point.map (X.ψ.map (f ≫ g)) l =
        PositiveTorus.Point.map (X.ψ.map g) (PositiveTorus.Point.map (X.ψ.map f) l) := by
    intro α β γ f g l
    rw [X.ψ.map_comp]
    rfl
  have hom : ∀ α β : X.G, Nonempty (α ⟶ β) := nonempty_hom_of_preconnected_groupoid
  refine ⟨fun p q hpq => Subtype.ext (funext fun α => ?_), fun l => ?_⟩
  · obtain ⟨f⟩ := hom α₀ α
    rw [← p.2 f, ← q.2 f]
    exact congrArg _ hpq
  · refine ⟨⟨fun α => PositiveTorus.Point.map (X.ψ.map (hom α₀ α).some) l, ?_⟩, ?_⟩
    · intro α β f
      rw [← map_comp]
      exact congrArg (fun g => PositiveTorus.Point.map (X.ψ.map g) l) (hom_eq _ _)
    · change PositiveTorus.Point.map (X.ψ.map (hom α₀ α₀).some) l = l
      rw [hom_eq (hom α₀ α₀).some (𝟙 α₀), X.ψ.map_id]
      rfl

/-- A point takes a sum of characters to the product of its values:
`l(X^{v + w}) = l(X^v) l(X^w)`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem PositiveTorus.Point.toFun_character_add (H : PositiveTorus) (l : H.Point P)
    (v w : H.Λ) :
    l.toFun (H.character (v + w)) = l.toFun (H.character v) * l.toFun (H.character w) :=
  l.map_mul' _ _ _ (by
    change algebraMap _ _ _ = algebraMap _ _ _ * algebraMap _ _ _
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul])

end AlgebraicGeometry

namespace PositiveSpaceSanity.RankTwo

open AlgebraicGeometry

variable {P : Type*} [ClusterAlgebra.CoefficientSemifield P]

/-- The push-forward `ψ_*` along the rank-two isomorphism `x ↦ x, y ↦ y(1 + x)`, at the second
coordinate: `ψ_*(l)(y) = l(y) (1 + l(x))`, with `x, y` the characters of the basis vectors.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem map_rankTwoIso_character_one (l : (PositiveTorus.standard 2).Point P) :
    (PositiveTorus.Point.map rankTwoIso l).toFun
        ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) =
      l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) *
        (1 + l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 0 1))) := by
  have one_mem : (1 : K2) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ) := by
    have h := ((PositiveTorus.standard 2).character 0).2
    rwa [show ((PositiveTorus.standard 2).character 0 : K2) = 1 by
      change algebraMap _ _ _ = _; rw [← AddMonoidAlgebra.one_def, map_one]] at h
  let one : (PositiveTorus.standard 2).positiveFunctions := ⟨1, one_mem⟩
  let c0 := (PositiveTorus.standard 2).character (Finsupp.single 0 1)
  let c1 := (PositiveTorus.standard 2).character (Finsupp.single 1 1)
  let g : (PositiveTorus.standard 2).positiveFunctions := ⟨_, one_add_x0_mem⟩
  have h1 : l.toFun one = 1 := mul_eq_left.mp (l.map_mul' one one one (mul_one _).symm).symm
  have hg : l.toFun g = 1 + l.toFun c0 := by rw [l.map_add' one c0 g rfl, h1]
  rw [← hg]
  exact l.map_mul' c1 g _ rankTwoPullback_x1

end PositiveSpaceSanity.RankTwo
