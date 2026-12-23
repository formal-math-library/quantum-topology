/-
Tests for `Canon.Published2.ProperLink`: end points, closed links and singular links.
-/
import Canon.Published2.ProperLink
import Canon.Clasper.Link.Sanity
import Canon.Clasper.SingularLink.Sanity

namespace Published2.ProperLink

namespace Sanity

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-! ### End points -/

/-- The end points of the class of a link are the points of its pattern. -/
theorem endPoints_eq_pattern (τ : Quot (Clasper.Link.Equivalent (I := I) (P := P) (c := c))) :
    endPoints τ = P := by
  obtain ⟨γ, rfl⟩ := Quot.exists_rep τ
  exact funext γ.endPoint_eq

/-- The end points of the class of a link are its end points in the sense of the library. -/
theorem endPoints_mk_eq_endPoint (γ : Clasper.Link I M P c) :
    endPoints (Quot.mk _ γ) = γ.endPoint := rfl

/-- The end points of a class of links are pairwise distinct. -/
theorem endPoints_injective (τ : Quot (Clasper.Link.Equivalent (I := I) (P := P) (c := c))) :
    Function.Injective (endPoints τ) := by
  obtain ⟨γ, -⟩ := Quot.exists_rep τ
  rw [endPoints_eq_pattern]
  exact γ.pattern_injective

/-- Each link of the class meets the boundary of the manifold exactly in the end points of the
class: they are the boundary of the tangle. -/
theorem range_endPoints (γ : Clasper.Link I M P c) :
    Set.range (endPoints (Quot.mk _ γ)) = γ.carrier ∩ I.boundary M := by
  rw [endPoints_eq_pattern, Clasper.Link.Sanity.carrier_inter_boundary']

/-! ### Links in the usual sense -/

/-- The circles of a link regarded as a proper link are the components of the link. -/
theorem toLink_ofLink {P₀ : Fin 0 × Bool → M} (L : Knot.Link I M c)
    (hL : ∀ j s, L j s ∈ I.interior M) : (ofLink (P := P₀) L hL).toLink = L := rfl

/-- The image of a link regarded as a proper link is the image of the link. -/
theorem carrier_ofLink {P₀ : Fin 0 × Bool → M} (L : Knot.Link I M c)
    (hL : ∀ j s, L j s ∈ I.interior M) : (ofLink (P := P₀) L hL).carrier = L.carrier :=
  Clasper.Link.carrier_eq_toLink_carrier _

/-- Every proper link without arcs is a link in the usual sense, and the condition on the link is
needed: the links that are the circles of a proper link without arcs are those in the interior. -/
theorem exists_toLink_eq_iff (P₀ : Fin 0 × Bool → M) (L : Knot.Link I M c) :
    (∃ γ : Clasper.Link I M P₀ c, γ.toLink = L) ↔ ∀ j s, L j s ∈ I.interior M :=
  ⟨fun ⟨γ, hγ⟩ j s => hγ ▸ γ.circle_mem_interior j s, fun hL => ⟨ofLink L hL, rfl⟩⟩

/-- In a manifold without boundary every link is a proper link; the library's `ofLink` is this
one. -/
theorem ofLink_eq [BoundarylessManifold I M] {P₀ : Fin 0 × Bool → M} (L : Knot.Link I M c)
    (hL : ∀ j s, L j s ∈ I.interior M) :
    (ofLink L hL : Clasper.Link I M P₀ c) = Clasper.Link.ofLink L := rfl

/-! ### Links among the singular links -/

/-- A link regarded as a singular link has the arcs and the circles of the link. -/
theorem toSingularLink_curves (γ : Clasper.Link I M P c) :
    (∀ i t, (toSingularLink γ).curves (Sum.inl (i, t)) = γ.arc i t) ∧
      ∀ j s, (toSingularLink γ).curves (Sum.inr (j, s)) = γ.toLink j s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The links are the singular links without double points. -/
theorem exists_toSingularLink_eq_iff (γ : Clasper.SingularLink I M P c) :
    (∃ L : Clasper.Link I M P c, toSingularLink L = γ) ↔ γ.doublePoints = ∅ := by
  rw [← γ.exists_link_iff]
  exact ⟨fun ⟨L, hL⟩ => ⟨L, congrArg Clasper.SingularLink.curves hL⟩,
    fun ⟨L, hL⟩ => ⟨L, Clasper.SingularLink.ext hL⟩⟩

/-- Different links are different singular links. -/
theorem toSingularLink_injective :
    Function.Injective (toSingularLink : Clasper.Link I M P c → Clasper.SingularLink I M P c) :=
  Clasper.SingularLink.Sanity.ofLink_injective

end General

/-! ### Examples -/

/-- The end points of the class of a link in the thickened plane `ℝ² × [0, 1]`: the label
`(i, false)` names the initial point and `(i, true)` the final point of the `i`-th arc. -/
theorem endPoints_thickenedPlane {a c : ℕ}
    {P : Fin a × Bool → EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1}
    (γ : Clasper.Link ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1) P c)
    (i : Fin a) :
    endPoints (Quot.mk _ γ) (i, false) = γ.arc i (0 : unitInterval) ∧
      endPoints (Quot.mk _ γ) (i, true) = γ.arc i (1 : unitInterval) := ⟨rfl, rfl⟩

/-- The end points of the trivial string link on `n` strands: its `k`-th strand runs from the point
`(k, 0)` of the bottom plane to the point `(k, 0)` of the top plane. -/
theorem endPoints_trivialStringLink (n : ℕ) (k : Fin n) :
    endPoints (Quot.mk _ (Clasper.Link.Sanity.trivialStringLink n)) (k, false) =
        (!₂[(k : ℝ), 0], (0 : unitInterval)) ∧
      endPoints (Quot.mk _ (Clasper.Link.Sanity.trivialStringLink n)) (k, true) =
        (!₂[(k : ℝ), 0], (1 : unitInterval)) := ⟨rfl, rfl⟩

/-- The circles of a knot of `ℝ³` regarded as a proper link are run through in the direction of the
knot and from the same starting point. -/
theorem ofLink_apply {P₀ : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hK : ∀ j s, K j s ∈ (𝓡 3).interior _)
    (s : ℝ) : (ofLink (P := P₀) K hK).toLink 0 s = K 0 s := rfl

/-- Two knots of `ℝ³` are isotopic exactly when they are equivalent as proper links. -/
theorem equivalent_ofLink_iff {P₀ : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
    (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hK : ∀ j s, K j s ∈ (𝓡 3).interior _)
    (hK' : ∀ j s, K' j s ∈ (𝓡 3).interior _) :
    (ofLink (P := P₀) K hK).Equivalent (ofLink K' hK') ↔ K.IsotopicB K' :=
  Clasper.Link.equivalent_iff_isotopic_toLink

/-- A singular link of `ℝ³` that is no link: the plane figure-eight curve, with its double point at
the origin. -/
theorem toSingularLink_ne_figureEight
    (L : Clasper.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (fun e : Fin 0 × Bool => e.1.elim0) 1) :
    toSingularLink L ≠ Clasper.SingularLink.Sanity.figureEight := fun h =>
  Clasper.SingularLink.Sanity.not_exists_link_figureEight
    ⟨L, congrArg Clasper.SingularLink.curves h⟩

/-- A knot of `ℝ³` regarded as a singular link is run through in the direction of the knot. -/
theorem toSingularLink_ofLink_apply
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hK : ∀ j s, K j s ∈ (𝓡 3).interior _)
    (s : ℝ) :
    (toSingularLink (ofLink (P := fun e : Fin 0 × Bool => e.1.elim0) K hK)).curves
      (Sum.inr (0, s)) = K 0 s := rfl

end Sanity

end Published2.ProperLink
