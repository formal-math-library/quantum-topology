/-
Tests for the Barrett homomorphism.
-/
import Canon.Skein.BarrettHom
import Canon.Skein.TwistedCharacter.Sanity
import Canon.Lemmas.Skein.PlanarBarrett
import Canon.Lemmas.Skein.BarrettCurve
import Canon.Lemmas.Skein.SqrtSignTwist
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Skein.AlgebraCharacters
import Canon.Lemmas.Gauge.LieGaugeTransform
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.PuncturedTangentConnected

/-!
# The Barrett homomorphism: tests

Tests for `Skein.IsBarrettHom`.  Barrett's rule prescribes the image of the class of every
system of disjoint simple closed curves; it holds as soon as it holds for single curves, where
it sends the class of `γ` to `-ξ(γ)` times the class of `γ`, and two disjoint curves get the
product of their signs.  The classes of the simple closed curves generate the skein algebra, so
the Barrett homomorphism of a spin structure is unique and surjective, and conversely it
determines the values of the spin structure on the simple closed curves.  On a curve bounding a
disc the rule holds for every homomorphism of algebras: the class is `-2` on both sides and the
sign is `1`.  Composing with a trace homomorphism of the skein algebra at `A = -1` gives minus
the trace of the twisted character.

The examples are planar.  For a surface with a smooth injective orientation-preserving map into
the plane, the thickened surface lies in `ℝ³`, and multiplying the class of every framed link by
`(-1) ^ σ`, with `σ` its total self-linking number in `ℝ³`, is the Barrett homomorphism of the
spin structure of the chart; this gives the sign on every framed link.  On the plane it is the
Kauffman bracket at `A = 1`.  On the open annulus `ℂˣ` it is the Barrett homomorphism of the
bounding spin structure, which sends the class of the core circle to the class of the core
circle; the other spin structure has a different Barrett homomorphism, which sends it to minus
that class, and no homomorphism serves both.
-/

noncomputable section

namespace Skein

namespace BarrettHomSanity

open scoped Manifold ContDiff

open Manifold Manifold.PuncturedTangentBundle Surface Surface.SpinStructureSanity ComplexPlane

attribute [local instance] Complex.finrank_real_complex_fact connectedSpace_units_complex

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [ConnectedSpace S] [T2Space S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {v₀ : PuncturedTangentBundle I S}

/-- **One curve at a time.**  A homomorphism of algebras is a Barrett homomorphism of the spin
structure `ξ` exactly when it sends the class of every simple closed curve `γ` to `-ξ(γ)` times
the class of `γ`: this is Barrett's sign `(-1) ^ (k + σ(K))` for `k = 1`, and the class of a
system of disjoint curves is the product of the classes of its curves. -/
theorem isBarrettHom_iff_forall_curve {ξ : SpinStructureB I S v₀}
    {B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1)} :
    IsBarrettHom o ξ B ↔
      ∀ γ : C(Circle, S), Function.Injective γ →
        ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
          (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
          (∀ z, I.IsInteriorPoint (γ z)) →
          ∀ g : FundamentalGroup (PuncturedTangentBundle I S) v₀,
            FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg) →
              B (curveClass o R 1 (Set.range γ)) =
                -(((ξ.toMonoidHom g : ℤˣ) : ℤ) : R) • curveClass o R (-1) (Set.range γ) :=
  ⟨fun hB _ hinj hγ hreg hint _ hg => IsBarrettHom.apply_curveClass hB hinj hγ hreg hint hg,
    isBarrettHom_of_forall_curve⟩

/-- Value. **Two components.**  A Barrett homomorphism of `ξ` sends the class of two disjoint
simple closed curves `γ₁`, `γ₂` to `ξ(γ₁) ξ(γ₂)` times their class: the sign
`(-1) ^ (k + σ(K))` with `k = 2`. -/
theorem IsBarrettHom.apply_curveClass_union {ξ : SpinStructureB I S v₀}
    {B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1)} (hB : IsBarrettHom o ξ B)
    {γ₁ γ₂ : C(Circle, S)} (hinj₁ : Function.Injective γ₁) (hinj₂ : Function.Injective γ₂)
    (hd : Disjoint (Set.range γ₁) (Set.range γ₂))
    (hsm₁ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ₁ (Circle.exp t)))
    (hsm₂ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ₂ (Circle.exp t)))
    (hreg₁ : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ₁ (Circle.exp t)) t ≠ 0)
    (hreg₂ : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ₂ (Circle.exp t)) t ≠ 0)
    (hint₁ : ∀ z, I.IsInteriorPoint (γ₁ z)) (hint₂ : ∀ z, I.IsInteriorPoint (γ₂ z))
    {g₁ g₂ : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg₁ : FundamentalGroup.RepresentsLoop g₁ (tangentLift γ₁ hsm₁ hreg₁))
    (hg₂ : FundamentalGroup.RepresentsLoop g₂ (tangentLift γ₂ hsm₂ hreg₂)) :
    B (curveClass o R 1 (Set.range γ₁ ∪ Set.range γ₂)) =
      ((((ξ.toMonoidHom g₁ : ℤˣ) : ℤ) : R) * (((ξ.toMonoidHom g₂ : ℤˣ) : ℤ) : R)) •
        curveClass o R (-1) (Set.range γ₁ ∪ Set.range γ₂) := by
  have h := hB 2 (Fin.cons γ₁ fun _ => γ₂)
    (Fin.cases hinj₁ fun _ => hinj₂)
    (fun i j hij => by
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact hd
      | succ i =>
        induction j using Fin.cases with
        | zero => exact hd.symm
        | succ j => exact absurd (congrArg Fin.succ (Subsingleton.elim i j)) hij)
    (Fin.cases hsm₁ fun _ => hsm₂) (Fin.cases hreg₁ fun _ => hreg₂)
    (Fin.cases hint₁ fun _ => hint₂) (Fin.cons g₁ fun _ => g₂)
    (Fin.cases hg₁ fun _ => hg₂)
  have hU : (⋃ i : Fin 2, Set.range ((Fin.cons γ₁ fun _ => γ₂ : Fin 2 → C(Circle, S)) i)) =
      Set.range γ₁ ∪ Set.range γ₂ := by
    ext x
    simp [Fin.exists_fin_two]
  rw [hU, Fin.prod_univ_two] at h
  rw [h]
  congr 1
  simp

/-- Value. **Curves bounding a disc.**  On the circle of radius `3/2` of a coordinate square
`ψ`, every homomorphism of algebras from the skein algebra at `A = 1` to the one at `A = -1`
obeys Barrett's rule, for every spin structure: the class of the circle is `-2` times the unit at
`A = 1` and at `A = -1`, and every spin structure has the value `-1` on its tangent lift, so
that the sign `(-1) ^ (k + σ(K))` is `1`. -/
theorem apply_curveClass_coordinateCircle (ξ : SpinStructureB I S v₀)
    (B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1))
    {ψ : EuclideanSpace ℝ (Fin 2) → S} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3})
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g
      (tangentLift (chartCircle ψ hψ.continuous) (contMDiff_chartCircle_exp hψ)
        (mfderiv_chartCircle_exp_ne_zero hψ hbij))) :
    B (curveClass o R 1 (Set.range (chartCircle ψ hψ.continuous))) =
      -(((ξ.toMonoidHom g : ℤˣ) : ℤ) : R) •
        curveClass o R (-1) (Set.range (chartCircle ψ hψ.continuous)) := by
  rw [ξ.apply_of_representsLoop_tangentLift_chartCircle hψ hbij hg,
    curveClass_range_chartCircle o R 1 hψ hbij hinj,
    curveClass_range_chartCircle o R (-1) hψ hbij hinj, map_neg, map_smul, map_one]
  simp

/-- **The Barrett homomorphism of a spin structure is unique.**  On a Hausdorff surface without
boundary, two homomorphisms of algebras which both obey Barrett's rule for the same spin
structure are equal: the classes of the simple closed curves generate the skein algebra. -/
theorem IsBarrettHom.unique [BoundarylessManifold I S] {ξ : SpinStructureB I S v₀}
    {B B' : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1)}
    (hB : IsBarrettHom o ξ B) (hB' : IsBarrettHom o ξ B') : B = B' := by
  have : PathConnectedSpace (PuncturedTangentBundle I S) :=
    pathConnectedSpace_of_one_lt_finrank
      (by rw [Fact.out (p := Module.finrank ℝ E = 2)]; exact one_lt_two)
  refine AlgHom.ext_of_adjoin_eq_top (KCF.adjoin_curveClass_eq_top Fact.out o R 1) ?_
  rintro x ⟨γ, hinj, hsm, hreg, rfl⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀ (tangentLift γ hsm hreg)
  rw [IsBarrettHom.apply_curveClass hB hinj hsm hreg
      (fun _ => BoundarylessManifold.isInteriorPoint) hg,
    IsBarrettHom.apply_curveClass hB' hinj hsm hreg
      (fun _ => BoundarylessManifold.isInteriorPoint) hg]

/-- Property. **A Barrett homomorphism is surjective.**  On a Hausdorff surface without boundary,
every Barrett homomorphism is onto the skein algebra at `A = -1`: its image is a subalgebra that
contains the class of every simple closed curve, as the image of plus or minus the class of the
same curve at `A = 1`, and these classes generate the algebra. -/
theorem IsBarrettHom.surjective [BoundarylessManifold I S] {ξ : SpinStructureB I S v₀}
    {B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1)}
    (hB : IsBarrettHom o ξ B) : Function.Surjective B := by
  have : PathConnectedSpace (PuncturedTangentBundle I S) :=
    pathConnectedSpace_of_one_lt_finrank
      (by rw [Fact.out (p := Module.finrank ℝ E = 2)]; exact one_lt_two)
  rw [← AlgHom.range_eq_top, eq_top_iff, ← KCF.adjoin_curveClass_eq_top Fact.out o R (-1)]
  refine Algebra.adjoin_le ?_
  rintro x ⟨γ, hinj, hsm, hreg, rfl⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀ (tangentLift γ hsm hreg)
  have h := IsBarrettHom.apply_curveClass hB hinj hsm hreg
    (fun _ => BoundarylessManifold.isInteriorPoint) hg
  have hu : (-(((ξ.toMonoidHom g : ℤˣ) : ℤ) : R)) * (-(((ξ.toMonoidHom g : ℤˣ) : ℤ) : R)) = 1 := by
    rw [neg_mul_neg, ← Int.cast_mul, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one,
      Int.cast_one]
  refine ⟨-(((ξ.toMonoidHom g : ℤˣ) : ℤ) : R) • curveClass o R 1 (Set.range γ), ?_⟩
  change B _ = _
  rw [map_smul, h, smul_smul, hu, one_smul]

/-- **A Barrett homomorphism determines the spin structure on simple closed curves.**  On a
Hausdorff surface, over a ring in which `4 ≠ 0`, if a homomorphism of algebras obeys Barrett's
rule for two spin structures, these take the same value on the tangent lift of every simple
closed curve. -/
theorem IsBarrettHom.spin_eq (h4 : (4 : R) ≠ 0) {ξ ξ' : SpinStructureB I S v₀}
    {B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1)}
    (hB : IsBarrettHom o ξ B) (hB' : IsBarrettHom o ξ' B) {γ : C(Circle, S)}
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    {g g' : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hsm hreg))
    (hg' : FundamentalGroup.RepresentsLoop g' (tangentLift γ hsm hreg)) :
    ξ.toMonoidHom g = ξ'.toMonoidHom g' := by
  have e := (IsBarrettHom.apply_curveClass hB hinj hsm hreg hint hg).symm.trans
    (IsBarrettHom.apply_curveClass hB' hinj hsm hreg hint hg')
  have hne := curveClass_ne_neg o h4 γ hinj hsm hreg hint
  rcases Int.units_eq_one_or (ξ.toMonoidHom g) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ξ'.toMonoidHom g') with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2] at e
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, neg_neg, one_smul,
      neg_smul] at e
    exact absurd e.symm hne
  · rw [h1, h2] at e
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, neg_neg, one_smul,
      neg_smul] at e
    exact absurd e hne
  · rw [h1, h2]

/-- **The twisted trace.**  Let `κ` be a homomorphism of algebras from the skein algebra at
`A = -1` to `ℂ` whose value on the class of a simple closed curve `γ` is minus the value of a
character `χ` on `γ`, as for the trace homomorphism of a character.  Its composite with the
Barrett homomorphism of `ξ` sends the class of `γ` at `A = 1` to minus the trace on `γ` of the
twisted character of `(χ, ξ)`, that is to `ξ(γ) χ(γ)`: the source's `(-1) ^ σ(K) Tr r(K)`. -/
theorem IsBarrettHom.comp_apply_curveClass {ξ : SpinStructureB I S v₀}
    {B : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ (-1)}
    (hB : IsBarrettHom o ξ B) (κ : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] ℂ)
    (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀))) {γ : C(Circle, S)}
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hsm hreg))
    (hκ : κ (curveClass o ℂ (-1) (Set.range γ)) = -χ.1 (FundamentalGroup.map proj v₀ g)) :
    κ (B (curveClass o ℂ 1 (Set.range γ))) = -(TwistedCharacter.mk χ ξ).trace g := by
  rw [IsBarrettHom.apply_curveClass hB hinj hsm hreg hint hg, map_smul, hκ,
    TwistedCharacterSanity.trace_mk, smul_eq_mul]
  ring

end General

/-! ### Planar surfaces and the spin structure of the chart -/

section Planar

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ ℂ H} {S : Type*}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [HasGlobalChart H S]
  [ConnectedSpace S] [T2Space S] {o : Manifold.Orientation I S} {o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}
  {j : S → ℂ}

/-- Example. **Planar surfaces.**  Let the oriented surface `S` have a global chart in the plane
and a smooth injective orientation-preserving map `j` into the plane.  Multiplying the class of
every framed link by `(-1) ^ σ`, where `σ` is the total self-linking number of its image under
`(x, t) ↦ (re (j x), im (j x), t)` in `ℝ³`, is a Barrett homomorphism for the spin structure of
the chart: a vertical band over a simple closed curve has `σ = 0`, and the spin structure of the
chart is `-1` on the tangent lift of every simple closed curve. -/
theorem isBarrettHom_chartSpin_planarBarrett (hj : ContMDiff I 𝓘(ℝ, ℂ) ∞ j)
    (hinj : Function.Injective j) (hoj : o.Preserves o' j)
    (ho' : (thickenedOrientation o').Preserves (Manifold.Orientation.euclidean 3) toSpace)
    (R : Type*) [CommRing R] (v₀ : PuncturedTangentBundle I S) :
    IsBarrettHom o (chartSpin I S v₀) (SkeinAlgebra.planarBarrett hj hinj hoj ho' R 1 (-1) rfl) := by
  refine isBarrettHom_of_forall_curve fun γ hγ hsm hreg hint g hg => ?_
  rw [chartSpin_tangentLift_of_injective γ hγ hsm hreg hg,
    SkeinAlgebra.planarBarrett_curveClass hj hinj hoj ho' R 1 (-1) rfl γ hγ hsm hreg hint]
  simp

/-- Value. **The sign of every framed link.**  On a planar surface without boundary, the Barrett
homomorphism of the spin structure of the chart multiplies the class of every framed link `L` by
`(-1) ^ σ`, where `σ` is the total self-linking number modulo `4` of the image of `L` in `ℝ³`;
on the vertical band over a simple closed curve `σ = 0`. -/
theorem IsBarrettHom.apply_mk_of_planar [BoundarylessManifold I S]
    (hj : ContMDiff I 𝓘(ℝ, ℂ) ∞ j) (hinj : Function.Injective j) (hoj : o.Preserves o' j)
    (ho' : (thickenedOrientation o').Preserves (Manifold.Orientation.euclidean 3) toSpace)
    {R : Type*} [CommRing R] {v₀ : PuncturedTangentBundle I S}
    {B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1)}
    (hB : IsBarrettHom o (chartSpin I S v₀) B) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    B (SkeinModule.mk (thickenedOrientation o) R 1 L) =
      (-1 : R) ^ (L.map (toSpace ∘ Prod.map j id) : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).selfLinking.val •
        SkeinModule.mk (thickenedOrientation o) R (-1) L := by
  rw [IsBarrettHom.unique hB (isBarrettHom_chartSpin_planarBarrett hj hinj hoj ho' R v₀),
    SkeinAlgebra.planarBarrett_mk, FramedLink.linkingSign]
  simp

/-- Property. **The Barrett homomorphism is an isomorphism.**  On a planar surface without
boundary, the Barrett homomorphism of the spin structure of the chart is bijective: the signs
`(-1) ^ σ` also define a homomorphism from the skein algebra at `A = -1` to the one at `A = 1`,
which is its inverse. -/
theorem IsBarrettHom.bijective_of_planar [BoundarylessManifold I S]
    (hj : ContMDiff I 𝓘(ℝ, ℂ) ∞ j) (hinj : Function.Injective j) (hoj : o.Preserves o' j)
    (ho' : (thickenedOrientation o').Preserves (Manifold.Orientation.euclidean 3) toSpace)
    {R : Type*} [CommRing R] {v₀ : PuncturedTangentBundle I S}
    {B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1)}
    (hB : IsBarrettHom o (chartSpin I S v₀) B) : Function.Bijective B := by
  rw [IsBarrettHom.unique hB (isBarrettHom_chartSpin_planarBarrett hj hinj hoj ho' R v₀)]
  exact Function.bijective_iff_has_inverse.2
    ⟨SkeinAlgebra.planarBarrett hj hinj hoj ho' R (-1) 1 (neg_neg 1).symm,
      SkeinAlgebra.planarBarrett_planarBarrett hj hinj hoj ho' R 1 (-1) rfl (neg_neg 1).symm,
      SkeinAlgebra.planarBarrett_planarBarrett hj hinj hoj ho' R (-1) 1 (neg_neg 1).symm rfl⟩

end Planar

/-! ### The plane -/

section Plane

variable {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} {R : Type*} [CommRing R]

/-- Example. **The plane.**  The skein algebras of the plane are spanned by their units, and the
Kauffman bracket at `A = 1`, read in the skein algebra at `A = -1`, is the Barrett homomorphism
of the spin structure of the plane: a simple closed curve of the plane bounds a disc, its class
is `-2` at `A = 1` and at `A = -1`, and the spin structure is `-1` on its tangent lift. -/
theorem isBarrettHom_plane
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace)
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) (ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) :
    IsBarrettHom o ξ ((Algebra.ofId R (SkeinModule (thickenedOrientation o) R (-1))).comp
      (bracketHom (1 : Rˣ) ho)) := by
  refine isBarrettHom_of_forall_curve fun γ hγ hsm hreg hint g hg => ?_
  have h1 := eq_bracketHom_smul_one (-1 : Rˣ) ho (curveClass o R (-1) (Set.range γ))
  rw [bracketHom_curveClass (-1 : Rˣ) ho (Even.neg_one_pow (by decide)) γ hγ hsm hreg] at h1
  rw [spinStructure_plane_tangentLift_of_injective v₀ ξ γ hγ hsm hreg g hg, AlgHom.comp_apply,
    bracketHom_curveClass (1 : Rˣ) ho (one_pow 12) γ hγ hsm hreg, Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one, h1]
  simp

/-- Example. The plane over the complex numbers: for some orientation of the plane, its spin
structure has a Barrett homomorphism. -/
theorem exists_isBarrettHom_plane (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ)
    (ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) :
    ∃ (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
      (B : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ (-1)),
      IsBarrettHom o ξ B := by
  obtain ⟨o, ho⟩ := exists_orientation_preserves
  exact ⟨o, _, isBarrettHom_plane ho v₀ ξ⟩

end Plane

/-! ### The open annulus and its two spin structures -/

section Annulus

variable {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ} {o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}
  {R : Type*} [CommRing R]

/-- Example. **The open annulus with its bounding spin structure.**  On the open annulus `ℂˣ`
the spin structure of the chart is the one that extends over the disc: it is `-1` on the tangent
lift of the circles around the puncture.  Multiplying the class of every framed link by
`(-1) ^ σ`, with `σ` the total self-linking number of the link in `ℝ³`, is its Barrett
homomorphism. -/
theorem isBarrettHom_units_chartSpin (hoj : o.Preserves o' (Units.val : ℂˣ → ℂ))
    (ho' : (thickenedOrientation o').Preserves (Manifold.Orientation.euclidean 3) toSpace)
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) :
    IsBarrettHom o (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀)
      (SkeinAlgebra.planarBarrett Units.contMDiff_val Units.val_injective hoj ho' R 1 (-1)
        rfl) :=
  isBarrettHom_chartSpin_planarBarrett Units.contMDiff_val Units.val_injective hoj ho' R v₀

/-- Example. The source's instance over the complex numbers: the open annulus `ℂˣ`, with some
orientation, has a Barrett homomorphism for its bounding spin structure. -/
theorem exists_isBarrettHom_units_chartSpin (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) :
    ∃ (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ)
      (B : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ (-1)),
      IsBarrettHom o (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀) B := by
  obtain ⟨o, o', hoj, ho'⟩ := exists_orientation_units
  exact ⟨o, _, isBarrettHom_units_chartSpin hoj ho' v₀⟩

/-- Value. The Barrett homomorphism of the bounding spin structure of the open annulus sends the
class of every circle around the puncture to the class of the same circle. -/
theorem IsBarrettHom.apply_curveClass_unitsCircle_chartSpin
    {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ}
    {B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1)}
    (hB : IsBarrettHom o (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀) B) (u : ℂˣ) :
    B (curveClass o R 1 (Set.range (unitsCircleThrough u))) =
      curveClass o R (-1) (Set.range (unitsCircleThrough u)) := by
  have : PathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) := pathConnectedSpace
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀
    (tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough u) (contMDiff_unitsCircleThrough u)
      (mfderiv_unitsCircleThrough_ne_zero u))
  rw [IsBarrettHom.apply_curveClass hB (unitsCircleThrough_injective u)
      (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u)
      (fun _ => BoundarylessManifold.isInteriorPoint) hg,
    chartSpin_tangentLift_of_injective (unitsCircleThrough u) (unitsCircleThrough_injective u)
      (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u) hg]
  simp

/-- Example. **The open annulus with its other spin structure.**  The spin structure of the
chart twisted by the mod 2 winding number around the puncture is `1` on the tangent lift of the
circles around the puncture.  Its Barrett homomorphism is the one of the bounding spin structure
composed with the automorphism of the skein algebra at `A = 1` which multiplies the class of a
framed link by `(-1) ^ k`, for `k` the number of its components of odd winding number around the
puncture. -/
theorem isBarrettHom_units_twist (hoj : o.Preserves o' (Units.val : ℂˣ → ℂ))
    (ho' : (thickenedOrientation o').Preserves (Manifold.Orientation.euclidean 3) toSpace)
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) :
    IsBarrettHom o
      ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist (FundamentalGroup.windingSign unitsDirection (proj v₀)))
      ((SkeinAlgebra.planarBarrett Units.contMDiff_val Units.val_injective hoj ho' R 1 (-1)
        rfl).comp
        (SkeinAlgebra.sqrtSignTwist o R 1 (fun x : ℂˣ => ((unitsDirection x : Circle) : ℂ))
          (continuous_subtype_val.comp unitsDirection.continuous)
          (fun _ => Circle.coe_ne_zero _))) := by
  refine isBarrettHom_of_forall_curve fun γ hγ hsm hreg hint g hg => ?_
  have h2 : FundamentalGroup.RepresentsLoop (FundamentalGroup.map proj v₀ g) γ := hg.map proj
  rw [AlgHom.comp_apply, SkeinAlgebra.sqrtSignTwist_curveClass o R 1 _ _ _ γ hγ hsm hreg hint,
    map_smul, SkeinAlgebra.planarBarrett_curveClass Units.contMDiff_val Units.val_injective hoj
      ho' R 1 (-1) rfl γ hγ hsm hreg hint, pieceSign_unitsDirection γ hγ,
    TwistedCharacterSanity.twist_apply,
    chartSpin_tangentLift_of_injective γ hγ hsm hreg hg,
    FundamentalGroup.windingSign_of_representsLoop unitsDirection h2]
  simp

/-- Value. A Barrett homomorphism of the other spin structure of the open annulus sends the
class of every circle around the puncture to minus the class of the same circle. -/
theorem IsBarrettHom.apply_curveClass_unitsCircle_twist
    {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ}
    {B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1)}
    (hB : IsBarrettHom o ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist
      (FundamentalGroup.windingSign unitsDirection (proj v₀))) B) (u : ℂˣ) :
    B (curveClass o R 1 (Set.range (unitsCircleThrough u))) =
      -curveClass o R (-1) (Set.range (unitsCircleThrough u)) := by
  have : PathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) := pathConnectedSpace
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀
    (tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough u) (contMDiff_unitsCircleThrough u)
      (mfderiv_unitsCircleThrough_ne_zero u))
  rw [IsBarrettHom.apply_curveClass hB (unitsCircleThrough_injective u)
      (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u)
      (fun _ => BoundarylessManifold.isInteriorPoint) hg,
    TwistedCharacterSanity.twist_apply,
    chartSpin_tangentLift_of_injective (unitsCircleThrough u) (unitsCircleThrough_injective u)
      (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u) hg,
    windingSign_map_proj_of_representsLoop_tangentLift v₀ u hg]
  simp

/-- Non-example. **The two spin structures of the open annulus have different Barrett
homomorphisms.**  Over a ring in which `4 ≠ 0`, no homomorphism of algebras is a Barrett
homomorphism for both spin structures of the open annulus: on the class of a circle around the
puncture the two rules give opposite values.  In particular the Barrett homomorphism of the
bounding spin structure is not one for the other spin structure. -/
theorem not_isBarrettHom_units_chartSpin_and_twist (h4 : (4 : R) ≠ 0)
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ)
    (B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1)) :
    ¬ (IsBarrettHom o (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀) B ∧
      IsBarrettHom o ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist
        (FundamentalGroup.windingSign unitsDirection (proj v₀))) B) := by
  rintro ⟨h1, h2⟩
  exact curveClass_ne_neg o h4 (unitsCircleThrough 1) (unitsCircleThrough_injective 1)
    (contMDiff_unitsCircleThrough 1) (mfderiv_unitsCircleThrough_ne_zero 1)
    (fun _ => BoundarylessManifold.isInteriorPoint)
    ((IsBarrettHom.apply_curveClass_unitsCircle_chartSpin h1 1).symm.trans
      (IsBarrettHom.apply_curveClass_unitsCircle_twist h2 1))

end Annulus

end BarrettHomSanity

end Skein

end
