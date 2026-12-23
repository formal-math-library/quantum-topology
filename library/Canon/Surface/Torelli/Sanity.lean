/-
Tests for the Torelli group and for bounding pairs of genus one.
-/
import Canon.Surface.Torelli
import Canon.Surface.Torus
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.PlaneMaps
import Canon.Lemmas.Surface.PlaneHalfTurnHomology
import Canon.Lemmas.Surface.TorusMeridians
import Canon.Lemmas.Surface.TorusTunnel
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.GenusThreePair
import Canon.Lemmas.Surface.BoundingPairTwist
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.Basic.Witnesses.TypeUnique
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.CircleDegree
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Lemmas.Surface.SeparatingTwist
import Canon.Lemmas.Surface.GenusTwoSepTwistOrder
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Surface.InteriorType
import Canon.Knot.Ambient

/-!
# Tests for `Surface.torelli` and `Surface.IsGenusOneBoundingPair`
-/

namespace Surface.TorelliSanity

universe u

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- Isotopic diffeomorphisms act in the same way on the first homology of the punctured
surface: an isotopy through diffeomorphisms that preserve the marked points restricts to a
homotopy of self-maps of their complement. -/
theorem homologyAction_eq_of_mk_eq {f g : diffeoGroup o P}
    (h : (QuotientGroup.mk f : Mod o P) = QuotientGroup.mk g) :
    homologyAction o P f = homologyAction o P g := by
  obtain ⟨F, hF, hs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 h
  have hc : Continuous (fun p : ℝ × S => F p.1 p.2) := hs.continuous
  unfold homologyAction
  refine singularHomologyFunctor_map_eq_of_homotopic _ 1 ⟨?_⟩
  refine ⟨⟨fun p => ⟨F (p.1 : ℝ) p.2,
    Homeomorph.mapsTo_compl_of_mem_preserving (hF p.1).2 p.2.2⟩, ?_⟩, ?_, ?_⟩
  · exact (hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · intro x
    apply Subtype.ext
    change F ((0 : unitInterval) : ℝ) x = f.1 x
    rw [Set.Icc.coe_zero, h0]
  · intro x
    apply Subtype.ext
    change F ((1 : unitInterval) : ℝ) x = g.1 x
    rw [Set.Icc.coe_one, h1]

/-- Membership in the Torelli group can be tested on any diffeomorphism of the class: a mapping
class lies in the Torelli group exactly when one, hence every, diffeomorphism representing it
acts as the identity on the first homology of the punctured surface. -/
theorem mk_mem_torelli_iff (f : diffeoGroup o P) :
    (QuotientGroup.mk f : Mod o P) ∈ torelli o P ↔ homologyAction o P f = 𝟙 _ := by
  constructor
  · rintro ⟨g, hg, hg'⟩
    rw [← homologyAction_eq_of_mk_eq o P hg]
    exact hg'
  · intro h
    exact ⟨f, rfl, h⟩

/-- The Torelli group is a normal subgroup of the mapping class group. -/
theorem torelli_normal : (torelli o P).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨f, rfl, hf⟩ := hn
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective g
  refine ⟨k * f * k⁻¹, rfl, ?_⟩
  rw [homologyAction_mul, homologyAction_mul, hf, Category.id_comp, ← homologyAction_mul,
    mul_inv_cancel, homologyAction_one]

/-- Without marked points the action on the homology of the punctured surface is the action on
the homology of the surface itself. -/
theorem homologyAction_empty_eq_id_iff (f : diffeoGroup o (∅ : Set S)) :
    homologyAction o ∅ f = 𝟙 _ ↔
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S))) = 𝟙 _ := by
  let e : TopCat.of ↥(∅ : Set S)ᶜ ≅ TopCat.of S :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr Set.compl_empty).trans (Homeomorph.Set.univ S))
  have hsq : TopCat.ofHom (Homeomorph.complRestrict (f : S ≃ₜ S) f.2.2) ≫ e.hom =
      e.hom ≫ TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)) := rfl
  have hF := congrArg ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map hsq
  rw [Functor.map_comp, Functor.map_comp] at hF
  unfold homologyAction
  constructor
  · intro h
    rw [h, Category.id_comp] at hF
    exact ((cancel_epi _).1 (hF.trans (Category.comp_id _).symm).symm)
  · intro h
    rw [h, Category.comp_id] at hF
    exact (cancel_mono _).1 (hF.trans (Category.id_comp _).symm)

end General

section Annulus

open AnnulusTwist

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1))

/-- A diffeomorphism of the closed annulus `Circle × [0, 1]` that is a twist acts as the identity
on the first homology: untwisting is a homotopy to the identity (which rotates the top circle,
so it is not an isotopy of the mapping class group). -/
theorem homologyAction_twist (a : diffeoGroup o ∅) (s : ℝ)
    (ha : (a : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist s) :
    homologyAction o ∅ a = 𝟙 _ := by
  unfold homologyAction
  rw [← CategoryTheory.Functor.map_id]
  refine singularHomologyFunctor_map_eq_of_homotopic _ 1 ⟨?_⟩
  have hc : Continuous (fun p : ℝ × (Circle × Set.Icc (0 : ℝ) 1) => twist p.1 p.2) :=
    contMDiff_twist_joint.continuous
  refine ⟨⟨fun p => ⟨twist ((1 - (p.1 : ℝ)) * s) p.2, Set.notMem_empty _⟩, ?_⟩, ?_, ?_⟩
  · exact (hc.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · intro x
    apply Subtype.ext
    change twist ((1 - ((0 : unitInterval) : ℝ)) * s) x = a.1 x
    rw [Set.Icc.coe_zero, sub_zero, one_mul, ha]
  · intro x
    apply Subtype.ext
    change twist ((1 - ((1 : unitInterval) : ℝ)) * s) x = x
    rw [Set.Icc.coe_one, sub_self, zero_mul, twist_zero]
    rfl

/-- **A real member.**  The Dehn twist about the core circle of the closed annulus, a separating
curve, belongs to the Torelli group of the annulus. -/
theorem mk_twist_mem_torelli :
    (QuotientGroup.mk ⟨twist 1, twist_one_mem_diffeoGroup o⟩ : Mod o ∅) ∈ torelli o ∅ :=
  ⟨_, rfl, homologyAction_twist o _ 1 rfl⟩

/-- The Torelli group of the annulus is not trivial: the Dehn twist about the core circle is a
member of infinite order. -/
theorem exists_mem_torelli_not_isOfFinOrder : ∃ φ ∈ torelli o ∅, ¬ IsOfFinOrder φ :=
  ⟨_, mk_twist_mem_torelli o, not_isOfFinOrder_mk_twist o⟩

end Annulus

section Torus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- **The torus.**  The mapping class of the linear diffeomorphism
`(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus belongs to the Torelli group only when the
matrix is the identity: the matrix is the action on the first homology. -/
theorem modHom_mem_torelli_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Torus.modHom o A ∈ torelli o ∅ ↔ A = 1 := by
  rw [Torus.modHom_apply, mk_mem_torelli_iff, homologyAction_empty_eq_id_iff, Torus.coe_slDiffeo]
  constructor
  · intro h
    have h1 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (Torus.monomialMap A.1)) =
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (Torus.monomialMap 1)) := by
      rw [h, Torus.monomialMap_one]
      exact (CategoryTheory.Functor.map_id _ _).symm
    exact Subtype.ext (Torus.eq_of_map_monomialMap_eq ULift.moduleEquiv h1)
  · rintro rfl
    have h1 : Torus.monomialMap (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 =
        ContinuousMap.id (Circle × Circle) := Torus.monomialMap_one
    rw [h1]
    exact CategoryTheory.Functor.map_id _ _

/-- **A class outside.**  The Dehn twist `(z, w) ↦ (z * w, w)` of the torus about the circle
`Circle × {1}`, a curve that does not separate, is not in the Torelli group, and neither is any
of its non-trivial powers. -/
theorem modHom_twistMatrix_pow_notMem_torelli {k : ℕ} (hk : k ≠ 0) :
    Torus.modHom o Torus.twistMatrix ^ k ∉ torelli o ∅ := by
  rw [← map_pow, modHom_mem_torelli_iff]
  exact Torus.twistMatrix_pow_ne_one hk

/-- The half turn `(z, w) ↦ (z⁻¹, w⁻¹)` of the torus, which acts as `-1` on the first homology,
is not in the Torelli group. -/
theorem modHom_neg_one_notMem_torelli :
    Torus.modHom o (-1) ∉ torelli o ∅ := by
  rw [modHom_mem_torelli_iff]
  decide

end Torus

section Plane

open Module

variable (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)))

/-- The half turn `z ↦ p + q - z` exchanging two marked points `p` and `q` of the plane is a
member of the diffeomorphism group of the plane marked at `p` and `q`. -/
theorem subLeft_mem_diffeoGroup (p q : ℂ) :
    Homeomorph.subLeft (p + q) ∈ diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q} := by
  refine ⟨⟨⟨Plane.contMDiff_subLeft _, Plane.contMDiff_subLeft_symm _,
    Plane.preserves_subLeft w _⟩, fun x hx => ?_⟩, Plane.subLeft_image_pair p q⟩
  rw [Plane.boundary_eq_empty] at hx
  exact absurd hx (Set.notMem_empty x)

/-- **The homology is that of the punctured surface.**  On the plane marked at two points
`p ≠ q`, the class of the half turn exchanging `p` and `q` is not in the Torelli group: it
carries a small loop around `p` to a small loop around `q`, and these are not homologous in the
plane without `p` and `q`.  The plane itself has no first homology, on which every
diffeomorphism would act as the identity. -/
theorem mk_subLeft_notMem_torelli {p q : ℂ} (hpq : p ≠ q)
    (a : diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q})
    (ha : (a : ℂ ≃ₜ ℂ) = Homeomorph.subLeft (p + q)) :
    (QuotientGroup.mk a : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q}) ∉
      torelli (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q} := by
  rw [mk_mem_torelli_iff]
  exact Plane.map_halfTurn_ne_id ULift.moduleEquiv hpq _ fun z => by
    rw [Homeomorph.complRestrict_apply, ha]
    rfl

end Plane

section BoundingPair

variable {X : Type u} [TopologicalSpace X]

/-- A subset of a Hausdorff space around which a singular one-simplex runs once is a simple
closed curve: the simplex is the circle's loop `t ↦ exp (2 π i t)` followed by an embedding of
the circle.  Such a curve does not form a bounding pair with itself, whatever the marked
points. -/
theorem isSimpleClosedCurve_of_isSimpleLoopAround [T2Space X]
    {σ : C(stdSimplex ℝ (Fin 2), X)} {C : Set X} (h : IsSimpleLoopAround σ C) :
    IsSimpleClosedCurve C ∧ ∀ P : Set X, ¬ IsGenusOneBoundingPair P C C := by
  obtain ⟨h0, hinj, hr⟩ := h
  refine ⟨?_, fun P hP => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := Circle.exists_isEmbedding_comp_loopSimplex_eq σ h0 hinj
    refine ⟨γ, hγ, ?_⟩
    rw [← hr, ContinuousMap.coe_comp, Set.range_comp, Circle.loopSimplex_surjective.range_eq,
      Set.image_univ]
  · have hx : σ (stdSimplex.vertex 0) ∈ C := hr ▸ Set.mem_range_self _
    exact Set.disjoint_left.1 hP.2.2.1 hx hx

/-- Every simple closed curve has a singular one-simplex running once around it. -/
theorem exists_isSimpleLoopAround_of_isSimpleClosedCurve {C : Set X}
    (h : IsSimpleClosedCurve C) : ∃ σ : C(stdSimplex ℝ (Fin 2), X), IsSimpleLoopAround σ C := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨(⟨γ, hγ.continuous⟩ : C(Circle, X)).comp Circle.loopSimplex,
    Circle.loopSimplex_comp_spec ⟨γ, hγ.continuous⟩ hγ.injective⟩

/-- A bounding pair is unordered. -/
theorem isGenusOneBoundingPair_comm {P a b : Set X} :
    IsGenusOneBoundingPair P a b ↔ IsGenusOneBoundingPair P b a := by
  suffices h : ∀ a b : Set X, IsGenusOneBoundingPair P a b → IsGenusOneBoundingPair P b a from
    ⟨h a b, h b a⟩
  rintro a b ⟨ha, hb, hab, haP, hbP, hac, hbc, ⟨σ, τ, hσ, hτ, hst⟩, R, hR, hfr, hT⟩
  exact ⟨hb, ha, hab.symm, hbP, haP, hbc, hac, ⟨τ, σ, hτ, hσ, hst.symm⟩, R, hR,
    by rw [hfr, Set.union_comm], hT⟩

/-- The two curves of a bounding pair are distinct: a curve does not form a bounding pair with
itself. -/
theorem not_isGenusOneBoundingPair_self (P a : Set X) : ¬ IsGenusOneBoundingPair P a a := by
  rintro ⟨⟨γ, -, rfl⟩, -, hab, -⟩
  exact Set.disjoint_left.1 hab ⟨1, rfl⟩ ⟨1, rfl⟩

/-- **Together the two curves separate.**  Neither curve of a bounding pair separates the
surface, but their union does: in a Hausdorff space the complement of `a ∪ b` is not connected.
It falls into the interior of the subsurface of genus one that the two curves bound and the
complement of that subsurface, two disjoint open sets, neither of them empty.  The marked points
play no part in this. -/
theorem not_isPreconnected_compl_union_of_isGenusOneBoundingPair [T2Space X] {P a b : Set X}
    (h : IsGenusOneBoundingPair P a b) : ¬ IsPreconnected (a ∪ b)ᶜ := by
  obtain ⟨ha, hb, hab, -, -, -, -, -, R, hR, hfr, hT⟩ := h
  have hRc : IsClosed R := hR.isClosed
  have hac : IsClosed a := ha.isCompact.isClosed
  have hbc : IsClosed b := hb.isCompact.isClosed
  obtain ⟨x, hx⟩ := ha.isConnected.nonempty
  obtain ⟨y, hy⟩ := hb.isConnected.nonempty
  have hfr' : frontier R = R \ interior R := by
    rw [frontier, hRc.closure_eq]
  -- the interior of `R` is not empty: otherwise `R` is the union of the two curves
  have hint : (interior R).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hRab : R = a ∪ b := by rw [← hfr, hfr', hne, Set.sdiff_empty]
    have := hT.connectedSpace
    have hpre : IsPreconnected R := isPreconnected_iff_preconnectedSpace.2 inferInstance
    rw [hRab] at hpre
    obtain ⟨z, hz, hzb, hza⟩ := hpre bᶜ aᶜ hbc.isOpen_compl hac.isOpen_compl
      (fun z hz => hz.elim (fun h => Or.inl (Set.disjoint_left.1 hab h))
        (fun h => Or.inr (Set.disjoint_right.1 hab h)))
      ⟨x, Or.inl hx, Set.disjoint_left.1 hab hx⟩ ⟨y, Or.inr hy, Set.disjoint_right.1 hab hy⟩
    exact hz.elim hza hzb
  -- the complement of `R` is not empty: otherwise `R` has no frontier
  have hcompl : (Rᶜ).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    have : x ∈ frontier R := by rw [hfr]; exact Or.inl hx
    rw [hne, frontier_univ] at this
    exact this
  intro hpre
  obtain ⟨u, hu⟩ := hint
  obtain ⟨v, hv⟩ := hcompl
  obtain ⟨z, -, hz1, hz2⟩ := hpre (interior R) Rᶜ isOpen_interior hRc.isOpen_compl
    (fun z hz => by
      by_cases hzR : z ∈ R
      · by_contra hcon
        exact hz (by rw [← hfr, hfr']; exact ⟨hzR, fun hzi => hcon (Or.inl hzi)⟩)
      · exact Or.inr hzR)
    ⟨u, by rw [← hfr, hfr']; exact fun hc => hc.2 hu, hu⟩
    ⟨v, by rw [← hfr, hfr']; exact fun hc => hv hc.1, hv⟩
  exact hz2 (interior_subset hz1)

/-- **Neither curve separates.**  The plane has no bounding pairs: by the Jordan curve theorem
every simple closed curve separates it. -/
theorem not_isGenusOneBoundingPair_plane (a b : Set ℂ) :
    ¬ IsGenusOneBoundingPair (∅ : Set ℂ) a b := by
  rintro ⟨⟨γ, hγ, rfl⟩, -, -, -, -, hac, -⟩
  rw [Set.union_empty] at hac
  exact Jordan.not_isPreconnected_compl_range hγ.continuous hγ.injective hac.isPreconnected

/-- **Genus one, not genus zero.**  The parallel circles `Circle × {1}` and `Circle × {-1}` of
the torus are disjoint and homologous and neither separates the torus, but they are not a
bounding pair of genus one: the subsurfaces that they bound are two annuli, of genus zero. -/
theorem not_isGenusOneBoundingPair_torus_parallel :
    ¬ IsGenusOneBoundingPair (∅ : Set (Circle × Circle)) {p | p.2 = 1} {p | p.2 = -1} := by
  rintro ⟨-, -, -, -, -, -, -, -, R, hR, hfr, hT⟩
  have := hT.connectedSpace
  rcases TorusMeridian.eq_upper_or_eq_lower_of_frontier_eq hR.isClosed hfr
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) with rfl | rfl
  · exact one_ne_zero (hT.genus_eq_of_isOfType TorusMeridian.isOfType_upper)
  · exact one_ne_zero (hT.genus_eq_of_isOfType TorusMeridian.isOfType_lower)

/-- **Neither curve separates**, where there are subsurfaces of genus one.  On the torus of
revolution `z² = (1 - x² - y²) (x² + y² - 1/9)` take the two circles that lie over the circle of
radius `1/6` about `(2/3, 0)`, one on the upper and one on the lower sheet.  They are disjoint,
each bounds a disc of the torus, so that they are homologous, and together they bound what is
left of the torus without the two discs, a subsurface of genus one with two boundary circles.
They are not a bounding pair: each of them separates the torus. -/
theorem not_isGenusOneBoundingPair_caps :
    ¬ IsGenusOneBoundingPair (∅ : Set ↥(standard 1))
      {q | ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
        1 / 36 ∧ 0 < (q : EuclideanSpace ℝ (Fin 3)) 2}
      {q | ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
        1 / 36 ∧ (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} := by
  rintro ⟨-, -, -, -, -, hac, -⟩
  rw [Set.union_empty, ← TorusTunnel.capRim_one] at hac
  exact TorusTunnel.not_isPreconnected_compl_capRim (one_mul 1) hac.isPreconnected

/-- **A bounding pair of genus one.**  Take the torus of revolution
`z² = (1 - x² - y²) (x² + y² - 1/9)`, remove the two open caps that lie over the open disc of
radius `1/6` about `(2/3, 0)`, and put in the wall of the vertical tunnel between their rims,
the tube `(x - 2/3)² + y² = 1/36` between the two sheets.  The result is a torus with a tube:
the surface of a solid torus with a tunnel drilled through it, a closed surface of genus two
(that it is a surface of genus two is not proved here).  The upper and the lower rim of the
tunnel form a bounding pair of genus one: they are disjoint embedded circles, neither separates,
they are homologous, being homotopic along the tube, and what is left of the torus is a
subsurface of genus one with these two boundary circles.  The two curves are parallel, as are
the curves of every such pair on a surface of genus two. -/
theorem isGenusOneBoundingPair_tube :
    IsGenusOneBoundingPair
      (∅ : Set ↥({q : EuclideanSpace ℝ (Fin 3) |
          q ∈ standard 1 ∧ 1 / 36 ≤ (q 0 - 2 / 3) ^ 2 + q 1 ^ 2} ∪
        {q : EuclideanSpace ℝ (Fin 3) | (q 0 - 2 / 3) ^ 2 + q 1 ^ 2 = 1 / 36 ∧
          q 2 ^ 2 ≤ (1 - q 0 ^ 2 - q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - 1 / 9)}))
      {q | (q : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 ∧
        ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
          1 / 36 ∧ 0 < (q : EuclideanSpace ℝ (Fin 3)) 2}
      {q | (q : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 ∧
        ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
          1 / 36 ∧ (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} := by
  have h1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
  have hc1 : IsConnected (TorusTunnel.upperRim ∪ ∅)ᶜ := by
    rw [Set.union_empty, ← TorusTunnel.rim_one]
    exact TorusTunnel.isConnected_compl_rim h1
  have hc2 : IsConnected (TorusTunnel.lowerRim ∪ ∅)ᶜ := by
    rw [Set.union_empty, ← TorusTunnel.rim_neg_one]
    exact TorusTunnel.isConnected_compl_rim h2
  exact ⟨⟨TorusTunnel.rimMap 1 h1, TorusTunnel.isEmbedding_rimMap 1 h1,
      (TorusTunnel.range_rimMap 1 h1).trans TorusTunnel.rim_one⟩,
    ⟨TorusTunnel.rimMap (-1) h2, TorusTunnel.isEmbedding_rimMap (-1) h2,
      (TorusTunnel.range_rimMap (-1) h2).trans TorusTunnel.rim_neg_one⟩,
    TorusTunnel.disjoint_upperRim_lowerRim, Set.disjoint_empty _, Set.disjoint_empty _, hc1, hc2,
    TorusTunnel.exists_homologous_loops, TorusTunnel.torusSide, TorusTunnel.isCompact_torusSide,
    TorusTunnel.frontier_torusSide, TorusTunnel.isOfType_torusSide⟩

/-- The torus with the tunnel stays connected without one rim and the point `(-1, 0, 0)`. -/
private theorem isConnected_compl_rim_marked {s : ℝ} (hs : s * s = 1) :
    IsConnected (TorusTunnel.rim s ∪
      {q : ↥TorusTunnel.carrier | (q : EuclideanSpace ℝ (Fin 3)) = !₂[-1, 0, 0]})ᶜ := by
  have hd : 1 / 36 < TorusTunnel.axisDist TorusTunnel.basePoint := by
    change 1 / 36 < (point₃ (-1) 0 0 0 - 2 / 3) ^ 2 + point₃ (-1) 0 0 1 ^ 2
    rw [point₃_zero, point₃_one]
    norm_num
  let V : Set (standard 1) := {q | 1 / 36 < TorusTunnel.axisDist q}
  have hV : IsOpen V :=
    isOpen_lt continuous_const (TorusTunnel.continuous_axisDist.comp continuous_subtype_val)
  let f : V → ↥TorusTunnel.carrier := fun q => ⟨q.1.1, Or.inl ⟨q.1.2, le_of_lt q.2⟩⟩
  have hf : Topology.IsOpenEmbedding f := by
    have he : Topology.IsEmbedding
        ((Subtype.val : standard 1 → EuclideanSpace ℝ (Fin 3)) ∘ (Subtype.val : V → standard 1)) :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    refine ⟨Topology.IsEmbedding.of_comp (f := f) (g := Subtype.val)
      (he.continuous.subtype_mk _) continuous_subtype_val he, ?_⟩
    have hr : Set.range f =
        {x : ↥TorusTunnel.carrier | 1 / 36 < TorusTunnel.axisDist x} := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact q.2
      · exact fun hx => ⟨⟨⟨x, TorusTunnel.mem_standard_of_lt x.2 hx⟩, hx⟩, rfl⟩
    rw [hr]
    exact isOpen_lt continuous_const (TorusTunnel.continuous_axisDist.comp continuous_subtype_val)
  let o : ↥TorusTunnel.carrier := f ⟨TorusTunnel.basePoint, hd⟩
  have ho : {q : ↥TorusTunnel.carrier | (q : EuclideanSpace ℝ (Fin 3)) = !₂[-1, 0, 0]} = {o} :=
    Set.ext fun q => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hpl : IsPlanarAt o := IsPlanarAt.map hf
    ((isPlanarAt_subtype_iff hV).1 (StandardModel.exists_chart 1 TorusTunnel.basePoint))
  have hrim : IsClosed (TorusTunnel.rim s) := by
    rw [← TorusTunnel.range_rimMap s hs]
    exact (isCompact_range (TorusTunnel.rimMap s hs).continuous).isClosed
  obtain ⟨N, hN, hoN, hNr, hNc⟩ := hpl.exists_isOpen_isConnected_diff
    (hrim.isOpen_compl.mem_nhds fun h => hd.ne' h.2.1)
  rw [ho, Set.compl_union]
  exact ⟨hNc.nonempty.mono fun x hx => ⟨hNr hx.1, hx.2⟩, isPreconnected_diff_singleton_of_isOpen
    (TorusTunnel.isConnected_compl_rim hs).isPreconnected hN hoN hNr hNc.isPreconnected⟩

/-- **The subsurface may contain marked points.**  Mark the point `(-1, 0, 0)` of the torus with
the tube: a point of the outer equator, on what is left of the torus and far from the tunnel.  In
the complement of this point the two rims of the tunnel are still homologous, being homotopic along
the tube, and they are still a bounding pair of genus one. -/
theorem isGenusOneBoundingPair_tube_marked :
    IsGenusOneBoundingPair
      ({q | (q : EuclideanSpace ℝ (Fin 3)) = !₂[-1, 0, 0]} :
        Set ↥({q : EuclideanSpace ℝ (Fin 3) |
          q ∈ standard 1 ∧ 1 / 36 ≤ (q 0 - 2 / 3) ^ 2 + q 1 ^ 2} ∪
        {q : EuclideanSpace ℝ (Fin 3) | (q 0 - 2 / 3) ^ 2 + q 1 ^ 2 = 1 / 36 ∧
          q 2 ^ 2 ≤ (1 - q 0 ^ 2 - q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - 1 / 9)}))
      {q | (q : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 ∧
        ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
          1 / 36 ∧ 0 < (q : EuclideanSpace ℝ (Fin 3)) 2}
      {q | (q : EuclideanSpace ℝ (Fin 3)) ∈ standard 1 ∧
        ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
          1 / 36 ∧ (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} := by
  have h1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
  let P : Set ↥TorusTunnel.carrier := {q | (q : EuclideanSpace ℝ (Fin 3)) = !₂[-1, 0, 0]}
  have hP : ∀ x : ↥TorusTunnel.carrier, TorusTunnel.axisDist x = 1 / 36 → x ∉ P := by
    intro x hx hxP
    rw [show (x : EuclideanSpace ℝ (Fin 3)) = point₃ (-1) 0 0 from hxP] at hx
    simp only [TorusTunnel.axisDist, point₃_zero, point₃_one] at hx
    norm_num at hx
  let c : ∀ s : ℝ, s * s = 1 → C(Circle, ↥Pᶜ) := fun s hs =>
    ⟨fun z => ⟨TorusTunnel.rimMap s hs z, hP _ (TorusTunnel.axisDist_wallParam z s)⟩,
      (TorusTunnel.rimMap s hs).continuous.subtype_mk _⟩
  have hc : ∀ s hs, IsSimpleLoopAround ((c s hs).comp Circle.loopSimplex)
      (Subtype.val ⁻¹' TorusTunnel.rim s) := by
    intro s hs
    have h := Circle.loopSimplex_comp_spec (c s hs)
      fun z w e => TorusTunnel.rimMap_injective s hs (congrArg Subtype.val e)
    refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
    rw [← TorusTunnel.range_rimMap s hs]
    ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  have hh : (c 1 h1).Homotopic (c (-1) h2) := by
    refine ⟨⟨⟨fun q => ⟨⟨TorusTunnel.wallParam q.2 (1 - 2 * (q.1 : ℝ)),
      Or.inr (TorusTunnel.wallParam_mem_wall q.2 (by nlinarith [q.1.2.1, q.1.2.2]))⟩,
      hP _ (TorusTunnel.axisDist_wallParam _ _)⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
    · exact ((TorusTunnel.continuous_wallParam.comp (continuous_snd.prodMk (continuous_const.sub
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))))).subtype_mk
          _).subtype_mk _
    · refine Subtype.ext (Subtype.ext ?_)
      change TorusTunnel.wallParam z (1 - 2 * ((0 : unitInterval) : ℝ)) = TorusTunnel.wallParam z 1
      rw [Set.Icc.coe_zero, mul_zero, sub_zero]
    · refine Subtype.ext (Subtype.ext ?_)
      change TorusTunnel.wallParam z (1 - 2 * ((1 : unitInterval) : ℝ)) =
        TorusTunnel.wallParam z (-1)
      rw [Set.Icc.coe_one]
      norm_num
  have hdis : ∀ s, Disjoint (TorusTunnel.rim s) P := fun s =>
    Set.disjoint_left.2 fun x hx => hP x hx.2.1
  have key : IsGenusOneBoundingPair P (TorusTunnel.rim 1) (TorusTunnel.rim (-1)) :=
    ⟨⟨_, TorusTunnel.isEmbedding_rimMap 1 h1, TorusTunnel.range_rimMap 1 h1⟩,
      ⟨_, TorusTunnel.isEmbedding_rimMap (-1) h2, TorusTunnel.range_rimMap (-1) h2⟩,
      by
        rw [TorusTunnel.rim_one, TorusTunnel.rim_neg_one]
        exact TorusTunnel.disjoint_upperRim_lowerRim,
      hdis 1, hdis (-1), isConnected_compl_rim_marked h1, isConnected_compl_rim_marked h2,
      ⟨_, _, hc 1 h1, hc (-1) h2, Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ hh⟩,
      TorusTunnel.torusSide, TorusTunnel.isCompact_torusSide, by
        rw [TorusTunnel.rim_one, TorusTunnel.rim_neg_one]
        exact TorusTunnel.frontier_torusSide,
      TorusTunnel.isOfType_torusSide⟩
  rw [TorusTunnel.rim_one, TorusTunnel.rim_neg_one] at key
  exact key

/-- **A bounding pair on a surface of genus three whose curves are not parallel.**  There is a
closed surface of genus three with a bounding pair of genus one whose curves are not isotopic:
no embedded loop round the one is homotopic to a loop in the other, with either direction, and
no ambient isotopy carries the one to the other.  On either side of the pair lies a torus with
two holes, and the surface is their union.  An example is the double of the unit disc with three
round holes, two of which lie inside a circle; the curves are the lifts of this circle. -/
theorem exists_isGenusOneBoundingPair_genusThree :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 3))) (a b : Set ↥X), IsOfType ↥X 3 0 0 ∧
      IsGenusOneBoundingPair ∅ a b ∧
      (∀ γ δ : C(Circle, ↥X), Topology.IsEmbedding γ → Set.range γ = a → Set.range δ ⊆ b →
        ¬ γ.Homotopic δ) ∧
      ¬ Knot.AmbientIsotopic a b ∧
      ∃ R R' : Set ↥X, R ∪ R' = Set.univ ∧ frontier R = a ∪ b ∧ R ∩ R' = a ∪ b ∧
        IsOfType ↥R 1 2 0 ∧ IsOfType ↥R' 1 2 0 := by
  have h1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
  have hhom : ∀ γ δ : C(Circle, ↥GenusThreePair.carrier), Topology.IsEmbedding γ →
      Set.range γ = GenusThreePair.seam 1 → Set.range δ ⊆ GenusThreePair.seam (-1) →
        ¬ γ.Homotopic δ := by
    intro γ δ hγ hrγ hrδ hh
    have hs := GenusThreePair.isEmbedding_seamMap 1 h1
    let e : Circle ≃ₜ Circle := hs.toHomeomorph.trans ((Homeomorph.setCongr
      ((GenusThreePair.range_seamMap 1 h1).trans hrγ.symm)).trans hγ.toHomeomorph.symm)
    have he : γ.comp (e : C(Circle, Circle)) = GenusThreePair.seamMap 1 h1 := by
      ext1 z
      exact congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr
        ((GenusThreePair.range_seamMap 1 h1).trans hrγ.symm)) (hs.toHomeomorph z)))
    exact GenusThreePair.not_homotopic_seamMap
      (δ := δ.comp (e : C(Circle, Circle))) (by
        rintro _ ⟨z, rfl⟩
        exact hrδ (Set.mem_range_self (e z)))
      (he ▸ hh.comp (ContinuousMap.Homotopic.refl _))
  refine ⟨GenusThreePair.carrier, GenusThreePair.seam 1, GenusThreePair.seam (-1),
    GenusThreePair.isOfType_carrier,
    ⟨⟨_, GenusThreePair.isEmbedding_seamMap 1 h1, GenusThreePair.range_seamMap 1 h1⟩,
      ⟨_, GenusThreePair.isEmbedding_seamMap (-1) h2, GenusThreePair.range_seamMap (-1) h2⟩,
      GenusThreePair.disjoint_seams, Set.disjoint_empty _, Set.disjoint_empty _,
      by rw [Set.union_empty]; exact GenusThreePair.isConnected_compl_seam h1,
      by rw [Set.union_empty]; exact GenusThreePair.isConnected_compl_seam h2,
      GenusThreePair.exists_homologous_loops, GenusThreePair.outerSide,
      GenusThreePair.isCompact_outerSide,
      GenusThreePair.frontier_outerSide, GenusThreePair.isOfType_outerSide⟩,
    hhom, ?_, GenusThreePair.outerSide, GenusThreePair.innerSide,
    Set.eq_univ_of_forall fun q => le_total (1 / 36) (GenusThreePair.axis q),
    GenusThreePair.frontier_outerSide, ?_,
    GenusThreePair.isOfType_outerSide, GenusThreePair.isOfType_innerSide⟩
  · rintro ⟨h, hc, h0, himg⟩
    let δ : C(Circle, ↥GenusThreePair.carrier) :=
      ⟨h 1 ∘ GenusThreePair.seamMap 1 h1,
        (h 1).continuous.comp (GenusThreePair.seamMap 1 h1).continuous⟩
    refine hhom (GenusThreePair.seamMap 1 h1) δ (GenusThreePair.isEmbedding_seamMap 1 h1)
      (GenusThreePair.range_seamMap 1 h1) ?_
      ⟨⟨⟨fun p => h p.1 (GenusThreePair.seamMap 1 h1 p.2), hc.comp (continuous_fst.prodMk
        ((GenusThreePair.seamMap 1 h1).continuous.comp continuous_snd))⟩, fun z => ?_,
        fun z => rfl⟩⟩
    · rintro _ ⟨z, rfl⟩
      rw [← himg]
      exact Set.mem_image_of_mem _ (GenusThreePair.range_seamMap 1 h1 ▸ Set.mem_range_self z)
    · change h 0 (GenusThreePair.seamMap 1 h1 z) = _
      rw [h0]
      rfl
  · ext q
    rw [GenusThreePair.mem_seams_iff]
    exact ⟨fun hq => le_antisymm hq.2 hq.1, fun hq => ⟨hq.ge, hq.le⟩⟩

/-- **The notion on a closed surface.**  For a closed surface and no marked points a bounding
pair of genus one consists of two disjoint simple closed curves, neither of which separates,
which are homologous in the surface for suitable directions, and which together bound a torus
with two holes. -/
theorem isGenusOneBoundingPair_closed_iff {X : Type} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) (a b : Set X) :
    IsGenusOneBoundingPair ∅ a b ↔
      ∃ γ δ : C(Circle, X), Topology.IsEmbedding γ ∧ Topology.IsEmbedding δ ∧
        Set.range γ = a ∧ Set.range δ = b ∧ Disjoint a b ∧ IsConnected aᶜ ∧ IsConnected bᶜ ∧
        (HomologicalComplex.homologyMap (singularChainMap ℤ γ) 1).hom
            (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
              (singularChainComplexB.ofSimplex ℤ 1 Circle.loopSimplex)) =
          (HomologicalComplex.homologyMap (singularChainMap ℤ δ) 1).hom
            (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
              (singularChainComplexB.ofSimplex ℤ 1 Circle.loopSimplex)) ∧
        ∃ R : Set X, IsCompact R ∧ frontier R = a ∪ b ∧ IsOfType ↥R 1 2 0 := by
  have := hX.t2Space
  let v : C(↥(∅ : Set X)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(X, ↥(∅ : Set X)ᶜ) :=
    ⟨fun x => ⟨x, Set.notMem_empty x⟩, continuous_id.subtype_mk _⟩
  have hls := Circle.isCycle_comp_loopSimplex ℤ (ContinuousMap.id Circle)
  rw [ContinuousMap.id_comp] at hls
  constructor
  · rintro ⟨-, -, hab, -, -, hca, hcb, ⟨σ, τ, hσ, hτ, hστ⟩, R, hR, hfr, hT⟩
    rw [Set.union_empty] at hca hcb
    obtain ⟨γ, hγ, rfl⟩ := Circle.exists_isEmbedding_comp_loopSimplex_eq σ hσ.1 hσ.2.1
    obtain ⟨δ, hδ, rfl⟩ := Circle.exists_isEmbedding_comp_loopSimplex_eq τ hτ.1 hτ.2.1
    have hrange : ∀ (η : C(Circle, ↥(∅ : Set X)ᶜ)) (C : Set X),
        Set.range (η.comp Circle.loopSimplex) = Subtype.val ⁻¹' C →
        Set.range (v.comp η) = C := by
      intro η C hη
      rw [ContinuousMap.coe_comp, Set.range_comp, Circle.loopSimplex_surjective.range_eq,
        Set.image_univ] at hη
      rw [ContinuousMap.coe_comp, Set.range_comp, hη]
      ext x
      exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨j x, hx, rfl⟩⟩
    refine ⟨v.comp γ, v.comp δ, Topology.IsEmbedding.subtypeVal.comp hγ,
      Topology.IsEmbedding.subtypeVal.comp hδ, hrange γ a hσ.2.2, hrange δ b hτ.2.2, hab, hca,
      hcb, ?_, R, hR, hfr, hT⟩
    have h := congrArg (HomologicalComplex.homologyMap (singularChainMap ℤ v) 1).hom hστ
    rw [homologyMap_cycleClass ℤ _ 1 _ (Circle.isCycle_comp_loopSimplex ℤ γ),
      homologyMap_cycleClass ℤ _ 1 _ (Circle.isCycle_comp_loopSimplex ℤ δ),
      singularChainComplexB.map_ofSimplex, singularChainComplexB.map_ofSimplex] at h
    rw [homologyMap_cycleClass ℤ _ 1 _ hls, homologyMap_cycleClass ℤ _ 1 _ hls,
      singularChainComplexB.map_ofSimplex, singularChainComplexB.map_ofSimplex]
    exact h
  · rintro ⟨γ, δ, hγ, hδ, rfl, rfl, hab, hca, hcb, h, R, hR, hfr, hT⟩
    have hspec : ∀ η : C(Circle, X), Topology.IsEmbedding η →
        IsSimpleLoopAround ((j.comp η).comp Circle.loopSimplex)
          (Subtype.val ⁻¹' Set.range η) := by
      intro η hη
      have h1 := Circle.loopSimplex_comp_spec (j.comp η)
        (fun x y e => hη.injective (congrArg Subtype.val e))
      refine ⟨h1.1, h1.2.1, h1.2.2.trans ?_⟩
      ext x
      exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩,
        fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
    refine ⟨⟨γ, hγ, rfl⟩, ⟨δ, hδ, rfl⟩, hab, Set.disjoint_empty _, Set.disjoint_empty _,
      by rwa [Set.union_empty], by rwa [Set.union_empty],
      ⟨(j.comp γ).comp Circle.loopSimplex, (j.comp δ).comp Circle.loopSimplex, hspec γ hγ,
        hspec δ hδ, ?_⟩, R, hR, hfr, hT⟩
    rw [homologyMap_cycleClass ℤ _ 1 _ hls, homologyMap_cycleClass ℤ _ 1 _ hls,
      singularChainComplexB.map_ofSimplex, singularChainComplexB.map_ofSimplex] at h
    have h' := congrArg (HomologicalComplex.homologyMap (singularChainMap ℤ j) 1).hom h
    rw [homologyMap_cycleClass ℤ _ 1 _ (Circle.isCycle_comp_loopSimplex ℤ γ),
      homologyMap_cycleClass ℤ _ 1 _ (Circle.isCycle_comp_loopSimplex ℤ δ),
      singularChainComplexB.map_ofSimplex, singularChainComplexB.map_ofSimplex] at h'
    exact h'

/-- **The subsurface is a twice punctured torus inside.**  The interior of the subsurface that a
bounding pair of genus one of a closed surface bounds is a torus with two punctures. -/
theorem exists_isOfType_interior_of_isGenusOneBoundingPair {X : Type u} [TopologicalSpace X]
    {g : ℕ} (hX : IsOfType X g 0 0) {P a b : Set X} (h : IsGenusOneBoundingPair P a b) :
    ∃ R : Set X, frontier R = a ∪ b ∧ IsOfType ↥(interior R) 1 0 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, R, -, hfr, hT⟩ := h
  obtain ⟨D, Q, -, -, -, hQ, ⟨e⟩⟩ := hX
  refine ⟨R, hfr, ?_⟩
  have hX' : ∀ x : X, IsPlanarAt x := by
    have hQ' : Q = ∅ := Finset.card_eq_zero.1 hQ
    subst hQ'
    have hset : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪
        ((∅ : Finset (standard g)) : Set (standard g)))ᶜ = Set.univ := by simp
    intro x
    exact (isPlanarAt_homeomorph_iff
      (e.trans ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ _)))).1
      (StandardModel.exists_chart g _)
  have e : {x : ↥R // IsPlanarAt x} ≃ₜ ↥(interior R) :=
    { toFun := fun x => ⟨x.1.1,
        mem_interior_iff_mem_nhds.2 (IsPlanarAt.mem_nhds_of_subtype x.1.2 (hX' _) x.2)⟩
      invFun := fun x => ⟨⟨x.1, interior_subset x.2⟩, IsPlanarAt.of_mem_interior x.2 (hX' _)⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact hT.setOf_isPlanarAt.of_homeomorph e

end BoundingPair

section SeparatingTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) {P : Set S}

/-- **Twists about separating curves belong to the Torelli group.**  Let `e` be a smooth
embedding of the closed annulus `Circle × [0, 1]` into the surface off the marked points, and
let the annulus separate the surface: a continuous function `h` is the height on the annulus
and takes values in `[0, 1]` only there, so that the rest of the surface falls into the parts
`h < 0` and `h > 1`.  Then the class of the twist of this annulus, a Dehn twist about its core,
lies in the Torelli group. -/
theorem mk_mem_torelli_of_separating_twist {e : Circle × Set.Icc (0 : ℝ) 1 → S}
    (he : Function.Injective e) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    (hP : Disjoint (Set.range e) P) {h : S → ℝ} (hc : Continuous h)
    (hhe : ∀ p, h (e p) = p.2) (hrange : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 → x ∈ Set.range e)
    (f : diffeoGroup o P) (hfe : ∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ Set.range e → (f : S ≃ₜ S) x = x) :
    (QuotientGroup.mk f : Mod o P) ∈ torelli o P :=
  ⟨f, rfl, homologyAction_eq_one_of_separating_twist o he hsm hbij hP hc hhe hrange f hfe hfo⟩

end SeparatingTwist

section BoundingPairTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- **Bounding pair maps belong to the Torelli group.**  On a closed surface let two disjoint
embedded annuli together bound a part: a continuous `h` increases from `0` to `1` along the
first, decreases from `1` to `0` along the second and takes values strictly between only on them.
Let their cores be homologous in these directions, as the curves of a bounding pair are.  Then
the diffeomorphism which is the right twist on the first annulus, the left twist on the second
and the identity elsewhere, the product `τ_a τ_b⁻¹`, acts as the identity on homology. -/
theorem mk_mem_torelli_of_boundingPairTwist {g : ℕ} (hS : IsOfType S g 0 0)
    {eA eB : C(Circle × Set.Icc (0 : ℝ) 1, S)} (hA : Function.Injective eA)
    (hB : Function.Injective eB) (hd : Disjoint (Set.range eA) (Set.range eB))
    {h : S → ℝ} (hc : Continuous h) (hhA : ∀ p, h (eA p) = p.2) (hhB : ∀ p, h (eB p) = 1 - p.2)
    (hrange : ∀ x, h x ∈ Set.Ioo (0 : ℝ) 1 → x ∈ Set.range eA ∪ Set.range eB)
    (hcore : cycleClass ℤ (singularChainComplexB ℤ S) 1
        (singularChainComplexB.ofSimplex ℤ 1 ((core eA).comp Circle.loopSimplex)) =
      cycleClass ℤ (singularChainComplexB ℤ S) 1
        (singularChainComplexB.ofSimplex ℤ 1 ((core eB).comp Circle.loopSimplex)))
    (f : diffeoGroup o (∅ : Set S))
    (hfA : ∀ p, (f : S ≃ₜ S) (eA p) = eA (AnnulusTwist.twist 1 p))
    (hfB : ∀ p, (f : S ≃ₜ S) (eB p) = eB (AnnulusTwist.twist (-1) p))
    (hfo : ∀ x, x ∉ Set.range eA → x ∉ Set.range eB → (f : S ≃ₜ S) x = x) :
    (QuotientGroup.mk f : Mod o (∅ : Set S)) ∈ torelli o ∅ := by
  rw [mk_mem_torelli_iff, homologyAction_empty_eq_id_iff]
  exact ModuleCat.hom_ext (LinearMap.ext fun c =>
    hS.homologyMap_eq_self_of_boundingPairTwist hA hB hd hc hhA hhB hrange hcore
      ((f : S ≃ₜ S) : C(S, S)) hfA hfB hfo c)

end BoundingPairTwist

section GenusTwo

/-- **A separating twist on a closed surface of genus two.**  On the standard closed surface of
genus two `z² = (1 - x² - y²) ((x + 1/2)² + y² - 1/36) ((x - 1/2)² + y² - 1/36)` the plane
`x = 0` cuts out a simple closed curve which separates the two handles.  The Dehn twist about
this curve, supported in the tube `|x| ≤ 1/4`, belongs to the Torelli group of the surface. -/
theorem mk_sepTwist_mem_torelli :
    (QuotientGroup.mk SepTwist.twist : Mod (standardOrientation 2) (∅ : Set ↥(standard 2))) ∈
      torelli (standardOrientation 2) ∅ :=
  mk_mem_torelli_of_separating_twist (standardOrientation 2) SepTwist.injective_tube
    SepTwist.contMDiff_tube SepTwist.bijective_mfderiv_tube (Set.disjoint_empty _)
    SepTwist.continuous_height SepTwist.height_tube
    (fun x hx => (SepTwist.mem_range_tube_iff x).2 hx) SepTwist.twist SepTwist.twist_tube
    fun _ hx => SepTwist.twist_of_notMem hx

/-- **A twist about a curve that does not separate, on the same surface.**  The Dehn twist of
the standard closed surface of genus two about the boundary circle of a hole, a curve that does
not separate the surface, is not in the Torelli group: its square carries a meridian, on which
the angle round the hole is constant, to a loop on which this angle has degree `-2`, and the
degree of a map to the circle along a loop is read off the first homology. -/
theorem mk_holeTwist_notMem_torelli :
    (QuotientGroup.mk HoleTwist.twist : Mod (standardOrientation 2) (∅ : Set ↥(standard 2))) ∉
      torelli (standardOrientation 2) ∅ := by
  intro hmem
  have h2 := (torelli (standardOrientation 2) (∅ : Set ↥(standard 2))).mul_mem hmem hmem
  rw [← QuotientGroup.mk_mul, mk_mem_torelli_iff, homologyAction_empty_eq_id_iff] at h2
  have hcomp : TopCat.ofHom HoleTwist.twistedAngle =
      TopCat.ofHom HoleTwist.meridian ≫
        TopCat.ofHom (((HoleTwist.twist * HoleTwist.twist :
          diffeoGroup (standardOrientation 2) (∅ : Set ↥(standard 2))) :
            ↥(standard 2) ≃ₜ ↥(standard 2)) : C(↥(standard 2), ↥(standard 2))) ≫
        TopCat.ofHom (holeAngle 2 1) := rfl
  have hconst : TopCat.ofHom HoleTwist.meridian ≫ TopCat.ofHom (holeAngle 2 1) =
      TopCat.ofHom (Circle.zpowMap 0) := by
    refine TopCat.hom_ext (ContinuousMap.ext fun z => ?_)
    change holeAngle 2 1 (HoleTwist.meridian z) = z ^ (0 : ℤ)
    rw [HoleTwist.holeAngle_meridian, zpow_zero]
  have h3 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom HoleTwist.twistedAngle) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (Circle.zpowMap 0)) := by
    rw [hcomp, Functor.map_comp, Functor.map_comp, h2, Category.id_comp, ← Functor.map_comp,
      hconst]
  have h4 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (Circle.zpowMap (-2))) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom HoleTwist.twistedAngle) :=
    singularHomologyFunctor_map_eq_of_homotopic _ 1 (Circle.homotopic_of_degree_eq
      (f := Circle.zpowMap (-2)) (g := HoleTwist.twistedAngle) (by
        rw [HoleTwist.degree_twistedAngle]
        exact Circle.degree_zpow (-2)))
  exact absurd (Hurewicz.zpowMap_eq_of_map_eq ULift.moduleEquiv (h4.trans h3)) (by norm_num)

/-- **The separating twist has infinite order.**  No power of the class of the Dehn twist about
the curve `x = 0` of the standard closed surface of genus two is trivial, although every power
acts trivially on the homology: the `k`-th power carries the section `y = 0` between the two
holes to a loop which winds `k` times round the tube. -/
theorem not_isOfFinOrder_mk_sepTwist :
    ¬ IsOfFinOrder
      (QuotientGroup.mk SepTwist.twist : Mod (standardOrientation 2) (∅ : Set ↥(standard 2))) :=
  SepTwist.not_isOfFinOrder_mk_twist

/-- The Torelli group of the standard closed surface of genus two has an element of infinite
order, the class of the separating twist. -/
theorem exists_mem_torelli_genusTwo_not_isOfFinOrder :
    ∃ φ ∈ torelli (standardOrientation 2) (∅ : Set ↥(standard 2)), ¬ IsOfFinOrder φ :=
  ⟨_, mk_sepTwist_mem_torelli, not_isOfFinOrder_mk_sepTwist⟩

/-- The Torelli group of the standard closed surface of genus two is not trivial. -/
theorem torelli_genusTwo_ne_bot :
    torelli (standardOrientation 2) (∅ : Set ↥(standard 2)) ≠ ⊥ := fun h =>
  not_isOfFinOrder_mk_sepTwist (by
    rw [(Subgroup.mem_bot.1 (h ▸ mk_sepTwist_mem_torelli) :
      (QuotientGroup.mk SepTwist.twist : Mod (standardOrientation 2) (∅ : Set ↥(standard 2))) = 1)]
    exact IsOfFinOrder.one)

/-- The Torelli group of the standard closed surface of genus two is not the whole mapping class
group. -/
theorem torelli_genusTwo_ne_top :
    torelli (standardOrientation 2) (∅ : Set ↥(standard 2)) ≠ ⊤ := fun h =>
  mk_holeTwist_notMem_torelli (h ▸ Subgroup.mem_top _)

end GenusTwo

end Surface.TorelliSanity
