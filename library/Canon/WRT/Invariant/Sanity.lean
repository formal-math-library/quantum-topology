/-
Tests for the invariant of Witten, Reshetikhin and Turaev of 3-manifolds.
-/
import Canon.WRT.Invariant
import Canon.WRT.LinkValue.Sanity
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.WRT.ValueField
import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Braid.ClosureSurgeryMirror
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Kirby.SurgeryOriented

namespace WRT.InvariantSanity

open scoped Manifold ContDiff
open Metric Diagram

/-- Example. The 3-sphere with its standard orientation has the value `1` at every level
`r ≥ 1`. -/
theorem isValue_sphere :
    ∀ (r : ℕ) (A : ℂˣ), 1 ≤ r →
      WRT.IsValue r A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 1 :=
  WRT.isValue_sphere_one

/-- Non-example. The space `ℝ³`, which is not compact and so not the result of surgery on a
framed link, has no value. -/
theorem not_isValue_euclidean :
    ∀ (r : ℕ) (A : ℂˣ) (t : ℂ),
      ¬ WRT.IsValue r A (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) t :=
  fun _ _ _ => WRT.not_isValue_of_noncompactSpace

/-- Non-example. An empty manifold is not the result of surgery on a framed link and has no
value. -/
theorem not_isValue_of_isEmpty :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [IsEmpty M] (o : Manifold.Orientation (𝓡 3) M) (r : ℕ) (A : ℂˣ)
      (t : ℂ), ¬ WRT.IsValue r A M o t :=
  fun _ _ _ _ _ _ _ _ _ => WRT.not_isValue_of_isEmpty

/-- Value. At the levels `1` and `2`, the cases `ζ = 1` and `ζ = -1`, a manifold obtained by
surgery on a framed link in the 3-sphere has the value `1` and no other; at level `0` there is no
value. -/
theorem isValue_one_two_iff :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (A : ℂˣ) (t : ℂ),
      (WRT.IsValue 1 A M o t ↔ t = 1 ∧
          ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
            Kirby.IsSurgery L M o) ∧
        (WRT.IsValue 2 A M o t ↔ t = 1 ∧
          ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
            Kirby.IsSurgery L M o) ∧
        ¬ WRT.IsValue 0 A M o t :=
  fun _ _ _ _ _ _ _ => ⟨WRT.isValue_one_iff, WRT.isValue_two_iff, WRT.not_isValue_zero⟩

/-- Property. From level `2` on, the values of an oriented manifold are exactly the numbers that
the surgery formula gives on its surgery diagrams: the diagrams of the framed links on which
surgery gives the manifold. -/
theorem isValue_iff_isSurgeryDiagram :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (r : ℕ) (A : ℂˣ) (t : ℂ),
      2 ≤ r →
        (WRT.IsValue r A M o t ↔ ∃ (D : PD) (oD : D.Orientation) (f : D.Component → ℤ),
          WRT.IsSurgeryDiagram D oD f M o ∧ t = WRT.diagramInvariant A r D oD f) :=
  fun _ _ _ _ _ _ _ _ hr => WRT.isValue_iff_isSurgeryDiagram hr

/-- Property. A manifold obtained by surgery on a framed link in the 3-sphere has a value at
every level `r ≥ 1`. -/
theorem exists_isValue_of_isSurgery :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (n : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (r : ℕ)
      (A : ℂˣ), Kirby.IsSurgery L M o → 1 ≤ r → ∃ t, WRT.IsValue r A M o t :=
  fun _ _ _ _ _ _ _ _ A hL hr => WRT.exists_isValue_of_isSurgery hL A hr

/-- Value. At a primitive `4r`-th root of unity `A`, `r ≥ 2`, a manifold obtained by surgery on
the unknot with framing `1` or `-1`, which is a 3-sphere, has the value `1`; and at level `3` a
manifold obtained by surgery on the unknot with framing `3`, a lens space, has the value `A³`,
while surgery on the unknot with framing `-3`, which gives its mirror image, has the value
`-A³`. -/
theorem isValue_of_isSurgery_unknot :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (r : ℕ) (A : ℂˣ),
      2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
        (Kirby.IsSurgery
            (⟨(Knot.unlink 1).toSphere, fun _ => 1⟩ :
              Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
          WRT.IsValue r A M o 1) ∧
        (Kirby.IsSurgery
            (⟨(Knot.unlink 1).toSphere, fun _ => -1⟩ :
              Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
          WRT.IsValue r A M o 1) ∧
        (r = 3 → Kirby.IsSurgery
            (⟨(Knot.unlink 1).toSphere, fun _ => 3⟩ :
              Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
          WRT.IsValue r A M o ((A : ℂ) ^ 3)) ∧
        (r = 3 → Kirby.IsSurgery
            (⟨(Knot.unlink 1).toSphere, fun _ => -3⟩ :
              Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
          WRT.IsValue r A M o (-(A : ℂ) ^ 3)) := by
  intro M _ _ _ o r A hr hA
  obtain ⟨h1, h2⟩ := LinkValueSanity.isLinkValue_unknot_one r A hr hA
  refine ⟨fun hL => WRT.isValue_of_isSurgery hL h1, fun hL => WRT.isValue_of_isSurgery hL h2,
    ?_, ?_⟩
  · rintro rfl hL
    exact WRT.isValue_of_isSurgery hL ((LinkValueSanity.isLinkValue_three_unknot A hA _).2.1.2 rfl)
  · rintro rfl hL
    exact WRT.isValue_of_isSurgery hL ((LinkValueSanity.isLinkValue_three_unknot A hA _).2.2.1.2 rfl)

/-- Example. At a primitive `4r`-th root of unity `A`, `r ≥ 2`, the manifold `S¹ × S²`, with any
orientation, is obtained by surgery on the unknot with framing `0` and has the value
`-2r / (A² - A⁻²)²`; for `A = exp(πi/(2r))` this is `r / (2 sin²(π/r))`. -/
theorem isValue_circle_prod_sphere :
    ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
      ∀ o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∃ t : ℂ, ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * t = -2 * (r : ℂ) ∧
        WRT.IsValue r A (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o t := by
  intro r A hr hA o
  obtain ⟨t, ht, hL⟩ := LinkValueSanity.isLinkValue_unknot_zero r A hr hA
  exact ⟨t, ht, WRT.isValue_of_isSurgery (Kirby.isSurgery_unlink_one_toSphere_zero o) hL⟩

/-- Value. At level `3` and a primitive twelfth root of unity, the manifold `S¹ × S²`, with any
orientation, has the value `2`, while the 3-sphere has the value `1`. -/
theorem isValue_three_circle_prod_sphere :
    ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) 12 →
      ∀ o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      WRT.IsValue 3 A (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o 2 ∧
        WRT.IsValue 3 A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) 1 := by
  intro A hA o
  refine ⟨?_, WRT.isValue_sphere_one 3 A (by norm_num)⟩
  obtain ⟨t, ht, hv⟩ := isValue_circle_prod_sphere 3 A (by norm_num) hA o
  have h4 := WRT.pow_four_add_one (K := ℂ) hA
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have ht2 : t = 2 := by
    rw [Units.val_inv_eq_inv_val] at ht
    have h3 : ((A : ℂ) ^ 2 - ((A : ℂ)⁻¹) ^ 2) ^ 2 = -3 := by
      field_simp
      linear_combination ((A : ℂ) ^ 4 + (A : ℂ) ^ 2 + 1) * h4
    rw [h3] at ht
    push_cast at ht
    linear_combination (-1 / 3 : ℂ) * ht
  rwa [ht2] at hv

/-- Example. The 3-sphere is also obtained by surgery on the unknot with framing `1` and on the
unknot with framing `-1`; at a primitive `4r`-th root of unity, `r ≥ 2`, these framed links have
the value `1`, the value of the framed link without components: the three surgery presentations
of the 3-sphere give the same number. -/
theorem isValue_sphere_of_unknot :
    ∀ (r : ℕ) (A : ℂˣ) (ε : ℤ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) → ε = 1 ∨ ε = -1 →
      Kirby.IsSurgery
          (⟨(Knot.unlink 1).toSphere, fun _ => ε⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
        WRT.IsLinkValue r A
          (⟨(Knot.unlink 1).toSphere, fun _ => ε⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1 ∧
        WRT.IsValue r A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) 1 := by
  intro r A ε hr hA hε
  have hS := Kirby.isSurgery_unlink_one_toSphere hε
  have hL : WRT.IsLinkValue r A
      (⟨(Knot.unlink 1).toSphere, fun _ => ε⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1 := by
    rcases hε with rfl | rfl
    · exact (LinkValueSanity.isLinkValue_unknot_one r A hr hA).1
    · exact (LinkValueSanity.isLinkValue_unknot_one r A hr hA).2
  exact ⟨hS, hL, WRT.isValue_of_isSurgery hS hL⟩

/-- Property. Let surgery on a framed link give the oriented manifold `(M, oM)`, and let the link
have a diagram in which different components have linking number `0` and every framing is `1` or
`-1`.  From level `2` on, the multi-bracket of the diagram, with the Kirby colour twisted by the
framing minus the writhe and divided by the bracket of the unknot with that framing on every
component, is a value of `(M, oM)`. -/
theorem isValue_of_linking_eq_zero :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M) (n : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (r : ℕ)
      (A : ℂˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      2 ≤ r → Kirby.IsSurgery L M oM → D.IsFramedDiagramOfSphere o f L →
        (∀ a b, a ≠ b → D.linking o a b = 0) → (∀ c, f c = 1 ∨ f c = -1) →
        WRT.IsValue r A M oM
          (LinkPoly.multiBracketAt A D fun c =>
            Polynomial.C (WRT.colouredStabilizer A (Finset.range (r - 1)) (f c))⁻¹ *
              WRT.twistedColor A (Finset.range (r - 1)) (f c - D.linking o c c)) :=
  fun _ _ _ _ _ n L r A D o f hr hL hD hlk hf => WRT.isValue_of_isSurgery hL
    (LinkValueSanity.isLinkValue_of_linking_eq_zero n r A L D o f hr hD hlk hf)

/-- Value. Surgery on a knot with a positive framing: from level `2` on, a manifold obtained by
surgery on a framed link with one component whose framing is positive has the value
`I(L) / I(U₊)`, the coloured sum of a diagram of the framed knot divided by the coloured sum of the
unknot with framing `1`. -/
theorem isValue_of_isSurgery_knot_of_pos :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M) (r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (D : PD)
      (o : D.Orientation) (f : D.Component → ℤ),
      2 ≤ r → Kirby.IsSurgery L M oM → D.IsFramedDiagramOfSphere o f L → 0 < L.framing 0 →
        WRT.IsValue r A M oM
          (WRT.colouredSum A (Finset.range (r - 1)) D o f /
            WRT.colouredStabilizer A (Finset.range (r - 1)) 1) :=
  fun _ _ _ _ _ r A L D o f hr hL hD hpos => WRT.isValue_of_isSurgery hL
    (LinkValueSanity.isLinkValue_knot_of_pos r A L D o f hr hD hpos)

/-- Non-example. The space `ℝ³`, which is not compact, has no surgery diagram: no framed diagram
is a diagram of a framed link on which surgery gives `ℝ³`. -/
theorem not_isSurgeryDiagram_euclidean :
    ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      ¬ WRT.IsSurgeryDiagram D o f (EuclideanSpace ℝ (Fin 3))
        (Manifold.Orientation.euclidean 3) := by
  rintro D o f ⟨n, L, -, hL⟩
  exact Kirby.not_isSurgery_of_noncompactSpace hL

/-- Property. Values pass along orientation-preserving diffeomorphisms, whatever the models of
the two manifolds: the invariant is an invariant of oriented manifolds. -/
theorem isValue_of_diffeomorphic :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] (o : Manifold.Orientation I M)
      (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] (H' : Type) [TopologicalSpace H']
      (I' : ModelWithCorners ℝ E' H') (M' : Type) [TopologicalSpace M'] [ChartedSpace H' M']
      [IsManifold I' ∞ M'] (o' : Manifold.Orientation I' M') (r : ℕ) (A : ℂˣ) (t : ℂ),
      o.Diffeomorphic o' → WRT.IsValue r A M o t → WRT.IsValue r A M' o' t := by
  intro E _ _ H _ I M _ _ _ o E' _ _ H' _ I' M' _ _ _ o' r A t hd h
  exact h.of_diffeomorphic hd

/-- Example. Every oriented manifold related to the 3-sphere by an orientation-preserving
diffeomorphism has the value `1` at every level `r ≥ 1`. -/
theorem isValue_of_diffeomorphic_sphere :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] (o : Manifold.Orientation (𝓡∂ 3) M) (r : ℕ) (A : ℂˣ),
      (Manifold.sphereOrientation 3).Diffeomorphic o → 1 ≤ r → WRT.IsValue r A M o 1 :=
  fun _ _ _ _ _ r A hd hr => (WRT.isValue_sphere_one r A hr).of_diffeomorphic hd

/-- Property. The values of an oriented 3-manifold lie in the field `ℚ(A)` generated by `A`, the
source's `ℚ(ζ^{1/4})`. -/
theorem isValue_mem_closure :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] (o : Manifold.Orientation (𝓡∂ 3) M) (r : ℕ) (A : ℂˣ) (t : ℂ),
      WRT.IsValue r A M o t → t ∈ Subfield.closure {(A : ℂ)} :=
  fun _ _ _ _ _ _ _ _ h => h.mem_closure

/-- Non-example. At a primitive `4r`-th root of unity `A` the values of an oriented 3-manifold
are algebraic numbers, so Liouville's number `∑ 2^(-n!)`, which is transcendental, is not a value
of any manifold at any level. -/
theorem not_isValue_liouvilleNumber :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] (o : Manifold.Orientation (𝓡∂ 3) M) (r : ℕ) (A : ℂˣ),
      IsPrimitiveRoot (A : ℂ) (4 * r) →
        ¬ WRT.IsValue r A M o ((liouvilleNumber 2 : ℝ) : ℂ) :=
  fun _ _ _ _ _ _ _ hA h => WRT.not_isAlgebraic_liouvilleNumber (h.isAlgebraic hA)

/-! ### The orientation: mirror images -/

section Mirror

/-- The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere is an involution. -/
theorem reflectDiffeomorph_reflectDiffeomorph (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Braid.reflectDiffeomorph (Braid.reflectDiffeomorph x) = x := by
  apply Subtype.ext
  show (Knot.reflectFour (Knot.reflectFour (x : EuclideanSpace ℝ (Fin 4))) :
    EuclideanSpace ℝ (Fin 4)) = x
  rw [Knot.reflectFour_apply, Knot.reflectFour_apply]
  ext i
  fin_cases i <;> simp

/-- The mirror image of a framed link of the 3-sphere: its image under the reflection
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)`, which reverses the orientation of the sphere, with the
opposite framings. -/
noncomputable def mirror {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
  ⟨L.toLink.mapDiffeo Braid.reflectDiffeomorph, fun i => -L.framing i⟩

/-- The mirror image of the mirror image of a framed link is the link. -/
theorem mirror_mirror {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    mirror (mirror L) = L := by
  cases L with
  | mk K f =>
    unfold mirror
    congr 1
    · exact Knot.Link.ext fun i s => reflectDiffeomorph_reflectDiffeomorph _
    · funext i
      exact neg_neg _

/-- Property. The orientation is reversed by passing to mirror images: the values of the
manifold with the opposite orientation are the values of the mirror images of the framed links
on which surgery gives the manifold with its orientation. -/
theorem isValue_neg_iff :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] (o : Manifold.Orientation I M) (r : ℕ) (A : ℂˣ) (t : ℂ),
      WRT.IsValue r A M (-o) t ↔
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          Kirby.IsSurgery L M o ∧ WRT.IsLinkValue r A (mirror L) t := by
  intro E _ _ H _ I M _ _ _ o r A t
  constructor
  · rintro ⟨n, L, hL, ht⟩
    have h' : Kirby.IsSurgery (mirror L) M (- -o) :=
      hL.mapDiffeo_of_reverses _ Braid.reflectDiffeomorph_reverses
    rw [Manifold.Orientation.neg_neg] at h'
    exact ⟨n, mirror L, h', by rwa [mirror_mirror]⟩
  · rintro ⟨n, L, hL, ht⟩
    exact ⟨n, mirror L, hL.mapDiffeo_of_reverses _ Braid.reflectDiffeomorph_reverses, ht⟩

end Mirror

/-! ### The orientation: the lens space `L(4, 1)` -/

section Lens

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Surgery on one framed link does not give the lens space `L(4, 1)` with both of its
orientations: the two results of surgery on a framed link are related by a homeomorphism that
keeps the orientation where it is smooth, and the lens space has no homeomorphism onto itself
that reverses the orientation there. -/
theorem not_isSurgery_lens_neg_of_isSurgery :
    ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
          (SphereQuotient.orientation Quaternion.quarterSubgroup) →
        ¬ Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
          (-SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  intro n L h h'
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hor⟩ := h.exists_homeomorph_contMDiffOn_preservesAt h'
  exact Kirby.SurgerySanity.not_preservesAt_neg_lens e x
    ((hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hor x hx)

/-- Example. Surgery on the unknot with framing `-4` gives the lens space `L(4, 1)` with the
orientation that comes from the 3-sphere. -/
theorem isSurgery_unknot_neg_four_lens :
    Kirby.IsSurgery
      (⟨(Knot.unlink 1).toSphere, fun _ => -4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  rw [← Kirby.greatCircle_eq_unlink_one_toSphere]
  exact Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens

/-- Example. Surgery on the unknot with framing `4`, the mirror image of the unknot with framing
`-4`, gives the lens space `L(4, 1)` with the orientation opposite to the one that comes from
the 3-sphere. -/
theorem isSurgery_unknot_four_lens_neg :
    Kirby.IsSurgery
      (⟨(Knot.unlink 1).toSphere, fun _ => 4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  have h' := isSurgery_unknot_neg_four_lens.mapDiffeo_of_reverses _
    Braid.reflectDiffeomorph_reverses
  have hm : (Knot.unlink 1).toSphere.mapDiffeo Braid.reflectDiffeomorph =
      (Knot.unlink 1).toSphere := by
    rw [← Braid.mirror_toSphere_eq_mapDiffeo, Diagram.mirror_unlink_eq]
  have hf : (fun _ : Fin 1 => -(-4 : ℤ)) = fun _ => 4 := funext fun _ => neg_neg 4
  change Kirby.IsSurgery ⟨(Knot.unlink 1).toSphere.mapDiffeo Braid.reflectDiffeomorph,
    fun _ : Fin 1 => -(-4 : ℤ)⟩ _ _ at h'
  rwa [hm, hf] at h'

/-- Orientation on a chiral manifold. The values of the lens space `L(4, 1)` with the
orientation that comes from the 3-sphere are the values of the framed links on which surgery
gives the lens space with this orientation and does not give it with the opposite
orientation. -/
theorem isValue_lens_iff :
    ∀ (r : ℕ) (A : ℂˣ) (t : ℂ),
      WRT.IsValue r A (SphereQuotient Quaternion.quarterSubgroup)
          (SphereQuotient.orientation Quaternion.quarterSubgroup) t ↔
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
            (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
          ¬ Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
            (-SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
          WRT.IsLinkValue r A L t := by
  intro r A t
  constructor
  · rintro ⟨n, L, hL, ht⟩
    exact ⟨n, L, hL, not_isSurgery_lens_neg_of_isSurgery n L hL, ht⟩
  · rintro ⟨n, L, hL, -, ht⟩
    exact ⟨n, L, hL, ht⟩

/-- Orientation on a chiral manifold, reversed. The values of the lens space `L(4, 1)` with the
orientation opposite to the one that comes from the 3-sphere are the values of the framed links
on which surgery gives the lens space with the opposite orientation and does not give it with
the orientation that comes from the 3-sphere. -/
theorem isValue_lens_neg_iff :
    ∀ (r : ℕ) (A : ℂˣ) (t : ℂ),
      WRT.IsValue r A (SphereQuotient Quaternion.quarterSubgroup)
          (-SphereQuotient.orientation Quaternion.quarterSubgroup) t ↔
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
            (-SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
          ¬ Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
            (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
          WRT.IsLinkValue r A L t := by
  intro r A t
  constructor
  · rintro ⟨n, L, hL, ht⟩
    exact ⟨n, L, hL, fun hL' => not_isSurgery_lens_neg_of_isSurgery n L hL' hL, ht⟩
  · rintro ⟨n, L, hL, -, ht⟩
    exact ⟨n, L, hL, ht⟩

/-- Value. At level `3` and a primitive twelfth root of unity `A`, the circle with framing `-4`
has the invariant `1 - A³`. -/
theorem diagramInvariant_three_circle_neg_four :
    ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) 12 → ∀ o : (BracketSanity.circles 1).Orientation,
      WRT.diagramInvariant A 3 (BracketSanity.circles 1) o (fun _ => -4) =
        1 - (A : ℂ) ^ 3 := by
  intro A hA o
  have h6 : (A : ℂ) ^ 6 = -1 := WRT.pow_six_eq_neg_one hA
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hinv : ((A : ℂ) ^ 3)⁻¹ = -(A : ℂ) ^ 3 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-1 : ℂ) * h6)
  have h12 : (-(A : ℂ) ^ 3) ^ 4 = 1 := by linear_combination ((A : ℂ) ^ 6 - 1) * h6
  have hn : (1 : ℂ) + (A : ℂ) ^ 3 ≠ 0 := by
    intro h
    have h3 : (A : ℂ) ^ 3 = -1 := by linear_combination h
    have h6' : (A : ℂ) ^ 6 = 1 := by
      rw [show 6 = 3 * 2 by norm_num, pow_mul, h3]
      norm_num
    exact hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) h6'
  rw [BracketSanity.diagramInvariant_circles_const ℂ A 3 1 o (-4) (by norm_num)]
  simp only [BracketSanity.colouredStabilizer_three ℂ A hA]
  simp
  rw [h12, hinv, inv_one, neg_neg, div_eq_iff hn]
  linear_combination h6

/-- Values on a chiral manifold. At level `3` and a primitive twelfth root of unity `A`, the
lens space `L(4, 1)` with the orientation that comes from the 3-sphere has the value `1 - A³`,
the value of the unknot with framing `-4`; with the opposite orientation it has the value
`1 + A³`, the value of the unknot with framing `4`; and the two numbers are different. -/
theorem isValue_three_lens_and_neg :
    ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) 12 →
      WRT.IsValue 3 A (SphereQuotient Quaternion.quarterSubgroup)
          (SphereQuotient.orientation Quaternion.quarterSubgroup) (1 - (A : ℂ) ^ 3) ∧
        WRT.IsValue 3 A (SphereQuotient Quaternion.quarterSubgroup)
          (-SphereQuotient.orientation Quaternion.quarterSubgroup) (1 + (A : ℂ) ^ 3) ∧
        (1 - (A : ℂ) ^ 3 ≠ 1 + (A : ℂ) ^ 3) := by
  intro A hA
  have e : WRT.diagramInvariant A 3 LinkValueSanity.circle LinkValueSanity.circleOrientation
      (fun _ => -4) = 1 - (A : ℂ) ^ 3 :=
    diagramInvariant_three_circle_neg_four A hA LinkValueSanity.circleOrientation
  refine ⟨WRT.isValue_of_isSurgery isSurgery_unknot_neg_four_lens
      ((WRT.isLinkValue_three_iff (FramedDiagramSanity.isFramedDiagramOfSphere_unknot (-4)
        LinkValueSanity.circleOrientation)).2 e.symm),
    WRT.isValue_of_isSurgery isSurgery_unknot_four_lens_neg
      ((LinkValueSanity.isLinkValue_three_unknot A hA _).2.2.2.2 rfl), fun h => ?_⟩
  have h0 : (A : ℂ) ^ 3 = 0 := by linear_combination (-1 / 2 : ℂ) * h
  exact pow_ne_zero 3 A.ne_zero h0

/-- The framed unknots on which surgery gives the lens space `L(4, 1)` with the orientation that
comes from the 3-sphere: the framing is `-4`.  The first homology group gives the framing up to
sign, and the unknot with framing `4` gives the opposite orientation only. -/
theorem isSurgery_unknot_lens_iff :
    ∀ f : ℤ,
      Kirby.IsSurgery
          (⟨(Knot.unlink 1).toSphere, fun _ => f⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (SphereQuotient Quaternion.quarterSubgroup)
          (SphereQuotient.orientation Quaternion.quarterSubgroup) ↔ f = -4 := by
  intro f
  constructor
  · intro h
    have h2 : f.natAbs = 4 :=
      Kirby.SurgerySanity.natAbs_framing_eq _ _ _ _ _ h isSurgery_unknot_neg_four_lens
    rcases Int.natAbs_eq_iff.1 h2 with h3 | h3
    · subst h3
      exact absurd isSurgery_unknot_four_lens_neg (not_isSurgery_lens_neg_of_isSurgery 1 _ h)
    · exact h3
  · rintro rfl
    exact isSurgery_unknot_neg_four_lens

/-- The framed unknots on which surgery gives the lens space `L(4, 1)` with the orientation
opposite to the one that comes from the 3-sphere: the framing is `4`. -/
theorem isSurgery_unknot_lens_neg_iff :
    ∀ f : ℤ,
      Kirby.IsSurgery
          (⟨(Knot.unlink 1).toSphere, fun _ => f⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (SphereQuotient Quaternion.quarterSubgroup)
          (-SphereQuotient.orientation Quaternion.quarterSubgroup) ↔ f = 4 := by
  intro f
  constructor
  · intro h
    have h2 : f.natAbs = 4 :=
      Kirby.SurgerySanity.natAbs_framing_eq _ _ _ _ _ h isSurgery_unknot_neg_four_lens
    rcases Int.natAbs_eq_iff.1 h2 with h3 | h3
    · exact h3
    · subst h3
      exact absurd h (not_isSurgery_lens_neg_of_isSurgery 1 _ isSurgery_unknot_neg_four_lens)
  · rintro rfl
    exact isSurgery_unknot_four_lens_neg

/-- Values on a chiral manifold, through the unknot.  Let `A` be a primitive twelfth root of
unity and let the unknot with framing `f` have the value `t` at level `3`.  If surgery on it
gives the lens space `L(4, 1)` with the orientation that comes from the 3-sphere, then `t` is a
value of the lens space with this orientation, `f = -4` and `t = 1 - A³`; if surgery on it gives
the lens space with the opposite orientation, then `t` is a value of the lens space with the
opposite orientation, `f = 4` and `t = 1 + A³`. -/
theorem isValue_three_lens_of_unknot :
    ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) 12 → ∀ (f : ℤ) (t : ℂ),
      WRT.IsLinkValue 3 A
          (⟨(Knot.unlink 1).toSphere, fun _ => f⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) t →
        (Kirby.IsSurgery
            (⟨(Knot.unlink 1).toSphere, fun _ => f⟩ :
              Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
            (SphereQuotient Quaternion.quarterSubgroup)
            (SphereQuotient.orientation Quaternion.quarterSubgroup) →
          WRT.IsValue 3 A (SphereQuotient Quaternion.quarterSubgroup)
              (SphereQuotient.orientation Quaternion.quarterSubgroup) t ∧
            f = -4 ∧ t = 1 - (A : ℂ) ^ 3) ∧
        (Kirby.IsSurgery
            (⟨(Knot.unlink 1).toSphere, fun _ => f⟩ :
              Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
            (SphereQuotient Quaternion.quarterSubgroup)
            (-SphereQuotient.orientation Quaternion.quarterSubgroup) →
          WRT.IsValue 3 A (SphereQuotient Quaternion.quarterSubgroup)
              (-SphereQuotient.orientation Quaternion.quarterSubgroup) t ∧
            f = 4 ∧ t = 1 + (A : ℂ) ^ 3) := by
  intro A hA f t ht
  have e : WRT.diagramInvariant A 3 LinkValueSanity.circle LinkValueSanity.circleOrientation
      (fun _ => -4) = 1 - (A : ℂ) ^ 3 :=
    diagramInvariant_three_circle_neg_four A hA LinkValueSanity.circleOrientation
  refine ⟨fun h => ⟨WRT.isValue_of_isSurgery h ht, ?_⟩,
    fun h => ⟨WRT.isValue_of_isSurgery h ht, ?_⟩⟩
  · have hf := (isSurgery_unknot_lens_iff f).1 h
    subst hf
    exact ⟨rfl, ((WRT.isLinkValue_three_iff
      (FramedDiagramSanity.isFramedDiagramOfSphere_unknot (-4)
        LinkValueSanity.circleOrientation)).1 ht).trans e⟩
  · have hf := (isSurgery_unknot_lens_neg_iff f).1 h
    subst hf
    exact ⟨rfl, (LinkValueSanity.isLinkValue_three_unknot A hA t).2.2.2.1 ht⟩

/-- Values on a chiral manifold: complex conjugates.  At level `3` and a primitive twelfth root
of unity `A`, the value `1 - A³` of the lens space `L(4, 1)` with the orientation that comes from
the 3-sphere and the value of the lens space with the opposite orientation, given by the mirror
image of the unknot with framing `-4`, are complex conjugates of one another, and they are
different. -/
theorem isValue_three_lens_conj :
    ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) 12 →
      WRT.IsValue 3 A (SphereQuotient Quaternion.quarterSubgroup)
          (SphereQuotient.orientation Quaternion.quarterSubgroup) (1 - (A : ℂ) ^ 3) ∧
        WRT.IsValue 3 A (SphereQuotient Quaternion.quarterSubgroup)
          (-SphereQuotient.orientation Quaternion.quarterSubgroup)
          ((starRingEnd ℂ) (1 - (A : ℂ) ^ 3)) ∧
        (starRingEnd ℂ) (1 - (A : ℂ) ^ 3) ≠ 1 - (A : ℂ) ^ 3 := by
  intro A hA
  obtain ⟨h1, h2, h3⟩ := isValue_three_lens_and_neg A hA
  have h6 : (A : ℂ) ^ 6 = -1 := WRT.pow_six_eq_neg_one hA
  have hn : ‖(A : ℂ)‖ = 1 := hA.norm'_eq_one (by norm_num)
  have hc : (starRingEnd ℂ) (A : ℂ) = (A : ℂ)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
    simp
  have hc3 : (starRingEnd ℂ) (1 - (A : ℂ) ^ 3) = 1 + (A : ℂ) ^ 3 := by
    have hinv : ((A : ℂ) ^ 3)⁻¹ = -(A : ℂ) ^ 3 :=
      inv_eq_of_mul_eq_one_right (by linear_combination (-1 : ℂ) * h6)
    rw [map_sub, map_one, map_pow, hc, inv_pow, hinv]
    ring
  rw [hc3]
  exact ⟨h1, h2, h3.symm⟩

end Lens

end WRT.InvariantSanity
