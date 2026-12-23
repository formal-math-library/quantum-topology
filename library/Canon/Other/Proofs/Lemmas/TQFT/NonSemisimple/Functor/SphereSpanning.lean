import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfFamily
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumFamily
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.SlabVariation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SpanningSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowDiagrams
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowFactor
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSplit.Grading
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.ColumnChart
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Components
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Cylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Relation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.ShorterCollars

/-!
# Spheres with a point of non-integral degree are spanned by grading spheres

A simply connected surface with a point whose colour has no integral degree is the sphere of a row.
The identity cylinder of that sphere is cut along a middle sphere, and in a thin column across it
the row factors through the rows of the grading spheres: as relations of states this makes every
state a combination of states that factor through grading spheres.

## Main results

* `Canon.SphereRow.vector_eq_sum_of_row`
* `Canon.DecoratedSurface.IsNonIntegralConnected.exists_isSpanningStateFamily_gradingSphere`
-/

noncomputable section

open CategoryTheory Set Function Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon

open UnrolledWeightModule DecoratedCobordism DecoratedSurface
open SphereCurves (sphere₂)
open Skein (ShowsInCube SpacePicture IsPositiveEmbedding closedBox columnBox radialPlace
  couponPicture)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

namespace SphereRow

open CouponBall (legAxis)

variable {R : SphereRow r}

/-- A row whose points lie on the rays of its places needs no shift. -/
lemma isRayShift_refl (h : ∀ j, R.place j = legAxis R.ends.length j) :
    R.IsRayShift (Diffeomorph.refl (𝓡 2) (UnitSphere 2) ∞) where
  positive := isOrientationPreserving_id _
  point_eq j := congrArg SpherePlane.axisPoint (h j).symm
  vector_eq j := by
    unfold point
    rw [h j]
    simp [differential, mfderiv_id]
    rfl

/-- At the radius four a coupon with legs below has a leg of the colour of each of its ends, which
crosses that sphere. -/
lemma exists_ribbon_couponPicture (f : CouponColour (UnrolledWeightModule r) R.ends [])
    (j : Fin R.ends.length) :
    ∃ p ∈ (couponPicture ⟨R.ends, [], f⟩ : SpacePicture _ _).ribbons,
      p.colour = (R.ends.get j).1 ∧ p.direction.proj = p.framed.proj ∧ ‖p.framed.proj‖ = 4 ∧
      ⟪p.framed.proj, (p.direction.2 : E3)⟫ ≠ 0 := by
  obtain ⟨p, hp, hn, hcol, c, hc, hd⟩ := Skein.exists_mem_couponPicture
    (⟨R.ends, [], f⟩ : CouponLabel _ _) (.inl j) (R := 4) ⟨by norm_num, le_rfl⟩
  refine ⟨p, hp, hcol, ?_, hn, ?_⟩
  · obtain ⟨_, _, _, -, -, -, rfl⟩ := hp
    rfl
  · rw [hd, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    simpa using hc

/-- **States as combinations of varied cylinders.** Variations of the identity cylinder of a row in
a column across a cutting sphere, whose drawings add up to the identity before morphisms to the
unit and after circles with Kirby colours of no integral degree, have combinations of states equal
to every state. -/
theorem vector_eq_sum_of_row (hr : ¬ 4 ∣ r) {Q : StatePairing r} (hQ : IsStatePairing Q)
    {h₀ : 0 < R.ends.length}
    (hg : ∀ g, weightDegree g (R.ends.get ⟨0, h₀⟩).1 → ∀ m : ℤ, g ≠ QuotientAddGroup.mk (m : ℂ))
    {f : CouponColour (UnrolledWeightModule r) R.ends []}
    {P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    {M₀ N : DecoratedCobordism R.sphere R.sphere} {φ₁ φ₂ : E3 → N.Carrier}
    {e : N.Carrier → M₀.Carrier}
    (hcut : M₀.IsSphereCut N φ₁ φ₂ e R.ends (radialPlace R.ends.length)
      (couponPicture ⟨R.ends, [], f⟩) P₂)
    (h₀o : M₀.HasAdaptedCollar) (h₀i : M₀.HasAdaptedInCollar) (hNo : N.HasAdaptedCollar)
    (hNi : N.HasAdaptedInCollar) (hM₀ : R.sphere.identityCylinder.IsDiffeomorphic M₀)
    {χ : E3 → M₀.Carrier} (hχ : IsPositiveEmbedding M₀.bordism.orientation χ)
    (hχe : ∀ z ∈ columnBox (-(1 + 1 / 10)) (1 + 1 / 10),
      χ z = e (φ₁ (capColumn (1 / 20) z)))
    {P₀ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hP₀ : ShowsInCube χ M₀.graph (SlicedTangle.id R.ends) (1 / 10)
      (fun j => 20 * radialPlace R.ends.length j) (fun j => 20 * radialPlace R.ends.length j) P₀)
    {n : ℕ}
    {d : Fin n →
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) R.ends R.ends}
    {M : Fin n → DecoratedCobordism R.sphere R.sphere}
    {ψ : ∀ i, (M i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier}
    {P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hvar : ∀ i, M₀.IsVariation (M i) (ψ i) (χ '' closedBox))
    (hshow : ∀ i, ShowsInCube ((ψ i).symm ∘ χ) (M i).graph (d i) (1 / 10)
      (fun j => 20 * radialPlace R.ends.length j) (fun j => 20 * radialPlace R.ends.length j) (P i))
    (hMo : ∀ i, (M i).HasAdaptedCollar) (hMi : ∀ i, (M i).HasAdaptedInCollar)
    (hfirst : ∀ x : endsObject id R.ends ⟶ endsObject id [],
      (∑ i, (d i).eval id fun _ _ g => g) ≫ x = x)
    (hkirby : ∀ α : ℂ, (∀ m : ℤ, α ≠ m) →
      ((kirbyColour r α).sum fun U z => z • (SlicedTangle.encircling true R.ends U :
          SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval
            id fun _ _ g => g) ≫ ∑ i, (d i).eval id (fun _ _ g => g) =
        (kirbyColour r α).sum fun U z => z • (SlicedTangle.encircling true R.ends U :
          SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval
            id fun _ _ g => g)
    (B : DecoratedSurface r)
    (W : DecoratedCobordism (DecoratedSurface.empty r) (B.disjointUnion R.sphere))
    (X : Fin n → DecoratedCobordism (DecoratedSurface.empty r) (B.disjointUnion R.sphere))
    (hX : ∀ i, IsComposite W (B.identityCylinder.disjointSum (M i)) (X i)) :
    universalSpace.vector (Q (B.disjointUnion R.sphere)) W =
      ∑ i, universalSpace.vector (Q (B.disjointUnion R.sphere)) (X i) := by
  have hint : ∀ g, weightDegree g (R.ends.get ⟨0, h₀⟩).1 → g ∉ integralDegrees := fun g hgd =>
    notMem_integralDegrees.2 (hg g hgd)
  have hproj : ∃ q ∈ R.ends, Projective q.1 :=
    ⟨_, List.get_mem _ _, projective_of_weightDegree (g := R.degree ⟨0, h₀⟩)
      (fun ⟨m, hm⟩ => hg _ (R.weightDegree_degree _) m hm.symm) (R.weightDegree_degree _)⟩
  have hx : ∀ j, radialPlace R.ends.length j = 1 / 20 * (20 * radialPlace R.ends.length j) :=
    fun j => by ring
  have hfam : IsCubeFamily M₀ (Fin.cons M₀ M)
      (Fin.cases (Diffeomorph.refl _ _ _) ψ) χ (Fin.cons (SlicedTangle.id R.ends) d) (1 / 10)
      (fun j => 20 * radialPlace R.ends.length j) (fun j => 20 * radialPlace R.ends.length j)
      (Fin.cons P₀ P) :=
    ⟨hχ, Fin.cases (IsVariation.refl _ _) hvar, Fin.cases hP₀ hshow⟩
  have hW : IsComposite W (B.identityCylinder.disjointSum M₀) W :=
    (isComposite_identityCylinder W).of_isDiffeomorphic (isDiffeomorphic_refl _)
      ((isDisjointUnion_identityCylinder B R.sphere).isDiffeomorphic_disjointSum.trans
        ((isDiffeomorphic_refl _).disjointSum hM₀)) (isDiffeomorphic_refl _)
  have hsum₁ : ∀ x : endsObject id R.ends ⟶ endsObject id [],
      (∑ i, (Fin.cons (-1) (fun _ => 1) : Fin (n + 1) → ℂ) i •
        ((Fin.cons (SlicedTangle.id R.ends) d : Fin (n + 1) → _) i).eval id (fun _ _ g => g)) ≫ x =
          0 := fun x => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul, SlicedTangle.eval_id]
    refine (Preadditive.add_comp _ _ _ _ _ x).trans ?_
    refine (congrArg₂ (· + ·)
      ((Preadditive.neg_comp _ x).trans (congrArg Neg.neg (Category.id_comp x)))
      (hfirst x)).trans ?_
    exact neg_add_cancel x
  have hsum₂ : ∀ α : ℂ, (∀ m : ℤ, α ≠ m) →
      ((kirbyColour r α).sum fun U z => z • (SlicedTangle.encircling true R.ends U :
          SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval
            id fun _ _ g => g) ≫
        ∑ i, (Fin.cons (-1) (fun _ => 1) : Fin (n + 1) → ℂ) i •
          ((Fin.cons (SlicedTangle.id R.ends) d : Fin (n + 1) → _) i).eval id
            (fun _ _ g => g) = 0 := fun α hα => by
    simp [Fin.sum_univ_succ, SlicedTangle.eval_id, Preadditive.comp_add, hkirby α hα]
  have h := IsStatePairing.sum_smul_vector_eq_zero_of_cut hr hQ
    (Fin.cons (-1) (fun _ => 1) : Fin (n + 1) → ℂ)
    (P₁ := couponPicture ⟨R.ends, [], f⟩) (c := 1 / 20)
    (fun {C N φ₁ φ₂ e} hC {C' Ψ χ} hC' hχ z hz =>
      hC'.sum_mul_eq_zero_of_cut hr
        (fun Y ι D => by
          obtain ⟨m, Z, κ, l₀, hD, -, hcase⟩ := hC.exists_components D
          refine ⟨m, Z, κ, l₀, hD, hcase.imp ?_ ?_⟩
          · rintro ⟨l₁, l₂, ψ₁, ψ₂, -, -, ⟨e₁, e₂, hs, he₁, -⟩, hψ, -, -, -⟩
            exact ⟨l₁, l₂, ψ₁, ψ₂, e₁, e₂, hs, hψ, he₁⟩
          · rintro ⟨l₁, ψ₁, ψ₂, -, ⟨g, hs, hg'⟩, hψ, -, hP, -⟩
            exact ⟨l₁, ψ₁, ψ₂, g, hs, hψ, hP, hg'⟩)
        ⟨by norm_num, le_rfl⟩ ⟨by norm_num, le_rfl⟩ hχ ⟨_, List.get_mem _ _, hg⟩
        (fun b hb p => by
          obtain rfl := mem_singleton_iff.1 hb
          exact (Skein.norm_radialCoupon_lt p.2).trans (by norm_num))
        (by
          obtain ⟨p, hp, hcol, hdir, hn, hcross⟩ := exists_ribbon_couponPicture f ⟨0, h₀⟩
          exact ⟨p, hp, hcol ▸ hint, hdir, hn, hcross⟩)
        _ z hz
        (fun hs hc₁ hc₂ hY₁ hY₂ hω₁ hω₂ χ₀ hχ₀ he G hG η hshow hpic hag v hv =>
          hs.sum_mul_eq_zero_of_showsInCube hc₁ hc₂ hY₁ hY₂ hω₁ hω₂ hproj ⟨by norm_num, le_rfl⟩
            hx ⟨by norm_num, le_rfl⟩ hχ₀.1.injective he G hG η _ _ hshow hpic hag _ hsum₁ v hv)
        fun hs hc hY hoff χ₀ hχ₀ he G hG η hshow hpic hag v hv =>
          hs.sum_mul_eq_zero_of_column hc hY hoff hproj ⟨by norm_num, le_rfl⟩ hx (by norm_num)
            hχ₀ he hsum₂ G hG η hshow hpic hag v hv)
    hcut h₀o h₀i hNo hNi hfam (Fin.cases h₀o hMo) (Fin.cases h₀i hMi) hχe
    (X := Fin.cons W X) (Fin.cases hW hX)
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul] at h
  rwa [neg_add_eq_zero] at h

open Skein (couponDiagram abs_radialPlace_lt strictMono_radialPlace)
open Manifold.RadialCollar (direction coe_direction)
open ModifiedStrand (mirror)

/-- A row at the places of the legs, the first end of no integral degree, is spanned by grading
spheres. -/
theorem exists_isSpanningStateFamily (hr : ¬ 4 ∣ r) {Q : StatePairing r} (hQ : IsStatePairing Q)
    (R : SphereRow r) (hplace : ∀ j, R.place j = legAxis R.ends.length j) (h₀ : 0 < R.ends.length)
    (hg : ∀ g, weightDegree g (R.ends.get ⟨0, h₀⟩).1 →
      ∀ m : ℤ, g ≠ QuotientAddGroup.mk (m : ℂ)) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℤ)
      (G : ∀ j, DecoratedCobordism (gradingSphere r (k j)) R.sphere),
      IsSpanningStateFamily Q G := by
  classical
  have hint : R.degree ⟨0, h₀⟩ ∉ range fun n : ℤ => QuotientAddGroup.mk (n : ℂ) :=
    fun ⟨m, hm⟩ => hg _ (R.weightDegree_degree _) m hm.symm
  have hproj : ∃ q ∈ R.ends, Projective q.1 :=
    ⟨_, List.get_mem _ _, projective_of_weightDegree hint (R.weightDegree_degree _)⟩
  -- the cut
  obtain ⟨-, -, N, φ₁, φ₂, e, hcut, -, hNo, hNi, -, he⟩ :=
    exists_isSphereCut_identityCylinder (isRayShift_refl hplace) hproj 0 0
  have hx : ∀ j, |20 * radialPlace R.ends.length j| < 1 := fun j => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    linarith [abs_radialPlace_lt _ j]
  obtain ⟨χ, hχ, hχe, -, P₀, hP₀⟩ := hcut.exists_columnChart (c := 1 / 20) ⟨by norm_num, le_rfl⟩
    (x' := fun j => 20 * radialPlace R.ends.length j) (fun j => by ring) hx (δ := 1 / 10)
    ⟨by norm_num, le_rfl⟩
  have hbox : IsClosed (χ '' closedBox) :=
    (Skein.RibbonTangle.isCompact_closedBox.image hχ.1.continuous).isClosed
  obtain ⟨cI, cO, hc, dI, dO, hd, hcut', hdI, hdO, hMo₀, hMi₀, hNo', hNi'⟩ :=
    hcut.exists_collars_avoiding hbox (disjoint_left.2 <| by
      rintro _ ⟨z, -, rfl⟩
      exact IsCubeFamily.notMem_boundary (W := R.sphere.identityCylinder) hχ z)
  set M₀ := R.sphere.identityCylinder.withCollars hc
  replace hMo₀ := hMo₀ R.sphere.hasAdaptedCollar_identityCylinder
  replace hMi₀ := hMi₀ R.sphere.hasAdaptedInCollar_identityCylinder
  have hM₀ : R.sphere.identityCylinder.IsDiffeomorphic M₀ :=
    R.sphere.identityCylinder.isDiffeomorphic_withCollars hc
  have hpt : ∀ z ∈ columnBox (-(1 + 1 / 10)) (1 + 1 / 10),
      Subtype.val ((χ z).1 : UnitSphere 2) = ‖capColumn (1 / 20) z‖⁻¹ • spaceUpturn
          !₂[capColumn (1 / 20) z 0, -(capColumn (1 / 20) z 1), capColumn (1 / 20) z 2] ∧
      ((χ z).2 : ℝ) = 4 / (‖capColumn (1 / 20) z‖ ^ 2 + 4) := fun z hz => by
    have h2 := (norm_capColumn_mem (c := 1 / 20) ⟨by norm_num, le_rfl⟩
      (Skein.columnBox_subset (by norm_num) (by norm_num) hz)).1
    obtain ⟨⟨h1, h4⟩, -⟩ := he _ (show 1 / 2 ≤ ‖capColumn (1 / 20) z‖ ^ 2 by nlinarith)
    rw [hχe z hz, h1]
    refine ⟨?_, h4⟩
    have hne : mirror (capColumn (1 / 20) z) ≠ 0 :=
      norm_pos_iff.1 (by rw [norm_mirror]; linarith)
    show (sphereUpturn (direction (mirror (capColumn (1 / 20) z))) : E3) = _
    rw [coe_sphereUpturn, coe_direction hne, map_smul, norm_mirror]
    congr 2
  -- what the hypotheses of the combinations give
  have hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (M' : DecoratedCobordism T U), ∃ K, IsComposite M M' K := exists_isComposite
  have hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (M' : DecoratedCobordism T U) K K',
      IsComposite M M' K → IsComposite M M' K' → K.IsDiffeomorphic K' :=
    fun _ _ _ _ h h' => h.isDiffeomorphic h'
  have hA : ∀ {S T U V : DecoratedSurface r} (M : DecoratedCobordism S T)
      (M' : DecoratedCobordism T U) (L : DecoratedCobordism U V) MN NL K K',
      IsComposite M M' MN → IsComposite MN L K → IsComposite M' L NL → IsComposite M NL K' →
        K.IsDiffeomorphic K' :=
    fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ =>
      IsComposite.isDiffeomorphic_assoc (fun h h' => h.isDiffeomorphic h') h₁ h₂ h₃ h₄
  have hZ := existsUnique_isZValue (ColouredTriple.existsUnique_isExtendedCGPInvariant (r := r) hr)
    (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr)
  by_cases hdeg : ∀ j g, weightDegree g (R.ends.get j).1 → g = R.degree j
  · obtain ⟨ι, hι, k, p, q, hfirst, hkirby⟩ :=
      R.exists_factor h₀ fun m => hg _ (R.weightDegree_degree _) m
    obtain ⟨deg, hends, hdiag⟩ := exists_degree_couponDiagram hdeg
    let y : ∀ i, Fin (gradingEnds r (k i)).length → ℝ := fun i j => 20 * radialPlace _ j
    have hy : ∀ i, StrictMono (y i) := fun i => (strictMono_radialPlace _).const_mul (by norm_num)
    have hym : ∀ i j, |y i j| < 1 := fun i j => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
      linarith [abs_radialPlace_lt _ j]
    choose M ψ P μ hvar hshow hμ hμ' hslab hMo hMi using fun i =>
      M₀.exists_isVariation_slab hχ (δ := 1 / 10) (by norm_num) hP₀
        (let ⟨a, ha, hp⟩ := hproj; ⟨a, List.mem_append_left _ ha, hp⟩)
        (couponDiagram (p i)) (couponDiagram (q i)) (hy i) (hym i) deg hends
        (hdiag (k i) (p i) (q i)).1 (hdiag (k i) (p i) (q i)).2.1
    replace hMo := fun i => hMo i hdO hMo₀
    replace hMi := fun i => hMi i hdI hMi₀
    choose hd' hvar' using fun i => (hvar i).exists_of_withCollars
    choose A G hAG using fun i => RowSplit.exists_isComposite_gradingSphere (hvar' i) hχ
      ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩ (fun z hz => (hpt z hz).1)
      (fun z hz => (hpt z hz).2) (hμ i) (hμ' i) (hshow i) (hy i)
      (hym i) (hslab i) fun m => ⟨20 * radialPlace R.ends.length m,
        (hx m).le, by
        rw [hplace m, show (1 / 20 : ℝ) * (20 * radialPlace R.ends.length m) =
          radialPlace R.ends.length m by ring]
        rfl⟩
    have hK : ∀ i, IsComposite (A i) (G i) (M i) := fun i => (hAG i).of_isDiffeomorphic
      (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
      ((M i).isDiffeomorphic_withCollars (hd' i)).symm
    refine ⟨ι, hι, k, G, IsSpanningStateFamily.of_vector_eq_sum hQ hZ hC hU hA hK 1
      fun B W X hX => ?_⟩
    let σ := Fintype.equivFin ι
    have h := vector_eq_sum_of_row hr hQ hg hcut' hMo₀ hMi₀ (hNo' hNo) (hNi' hNi) hM₀ hχ hχe hP₀
      (d := fun j => (couponDiagram (p (σ.symm j))).comp (couponDiagram (q (σ.symm j))))
      (fun j => hvar (σ.symm j)) (fun j => hshow (σ.symm j)) (fun j => hMo _) (fun j => hMi _)
      (fun x => by
        rw [Equiv.sum_comp σ.symm fun i =>
          ((couponDiagram (p i)).comp (couponDiagram (q i))).eval id fun _ _ g => g]
        simp only [(hdiag (k _) (p _) (q _)).2.2]
        exact hfirst x)
      (fun α hα => by
        rw [Equiv.sum_comp σ.symm fun i =>
          ((couponDiagram (p i)).comp (couponDiagram (q i))).eval id fun _ _ g => g]
        simp only [(hdiag (k _) (p _) (q _)).2.2]
        exact hkirby α hα)
      B W (fun j => X (σ.symm j)) fun j => hX _
    rw [h, Equiv.sum_comp σ.symm fun i => universalSpace.vector (Q _) (X i)]
    simp
  · refine ⟨Empty, inferInstance, Empty.elim, fun j => j.elim,
      IsSpanningStateFamily.of_vector_eq_sum hQ hZ hC hU hA (A := fun j => j.elim)
        (M := fun j : Empty => (j.elim : DecoratedCobordism R.sphere R.sphere))
        (fun j => j.elim) 0 fun B W X _ => ?_⟩
    have h0 := id_endsObject_eq_zero hdeg
    rw [SlicedTangle.eval_id] at h0
    have h := vector_eq_sum_of_row hr hQ hg hcut' hMo₀ hMi₀ (hNo' hNo) (hNi' hNi) hM₀ hχ hχe hP₀
      (d := Fin.elim0) (M := Fin.elim0) (ψ := fun i => i.elim0) (P := Fin.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun x => by
        refine Eq.trans ?_ (Category.id_comp x)
        rw [h0, Finset.univ_eq_empty, Finset.sum_empty])
      (fun α _ => by
        refine Eq.trans ?_ (Category.comp_id _)
        rw [h0, Finset.univ_eq_empty, Finset.sum_empty])
      B W Fin.elim0 fun i => i.elim0
    rw [h, Finset.univ_eq_empty, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty]

end SphereRow

namespace DecoratedSurface

open CouponBall (legAxis strictMono_legAxis)

/-- **A sphere with a point of no integral degree is spanned by grading spheres.** -/
theorem IsNonIntegralConnected.exists_isSpanningStateFamily_gradingSphere (hr : ¬ 4 ∣ r)
    {Q : StatePairing r} (hQ : IsStatePairing Q) {T : DecoratedSurface r}
    (hT : T.IsNonIntegralConnected) (hs : SimplyConnectedSpace T.surface.carrier) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℤ)
      (G : ∀ j, DecoratedCobordism (gradingSphere r (n j)) T), IsSpanningStateFamily Q G := by
  obtain ⟨R, h, h₀, hplace, hg, -, ⟨L⟩⟩ :=
    hT.exists_relabelling_rowSphere (strictMono_legAxis T.numPoints)
  have hplace' : ∀ j, R.place j = legAxis R.ends.length j := fun j => by
    rw [hplace j]
    simp only [legAxis, radialPlace, Fin.val_cast, h]
  obtain ⟨ι, hι, k, G, hG⟩ := R.exists_isSpanningStateFamily hr hQ hplace' h₀ hg
  exact ⟨ι, hι, k, fun j => (G j).relabel L.symm,
    hG.relabel hQ
      (existsUnique_isZValue (ColouredTriple.existsUnique_isExtendedCGPInvariant (r := r) hr)
        (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr))
      exists_isComposite (fun _ _ _ _ h h' => h.isDiffeomorphic h')
      (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ =>
        IsComposite.isDiffeomorphic_assoc (fun h h' => h.isDiffeomorphic h') h₁ h₂ h₃ h₄)
      L.symm⟩

end DecoratedSurface

end Canon

end
