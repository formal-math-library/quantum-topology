import Canon.StableMappingClass.SurfaceBundle
import Canon.StableMappingClass.Stability
import Canon.StableMappingClass.BoundaryTwist.Sanity
import Canon.StableMappingClass.ExtensionClass.Sanity
import Canon.StableMappingClass.Forget.Sanity
import Canon.Lemmas.StableMappingClass.Capping.Existence
import Canon.Lemmas.StableMappingClass.ExtensionClass.Basic
import Canon.Lemmas.StableMappingClass.ExtensionClass.SurfaceCycle
import Canon.Lemmas.StableMappingClass.Forget.Kernel
import Canon.Lemmas.StableMappingClass.Forget.Surjective
import Canon.Lemmas.StableMappingClass.Examples.CappedPushes
import Canon.Lemmas.StableMappingClass.Examples.Hemisphere
import Canon.Lemmas.StableMappingClass.Gluing.PointedHom
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom
import Canon.Lemmas.Surface.PointPush.Hom
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Canon.Lemmas.Surface.TorusShear
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Tests for the universal bundle of capped surfaces

* Capping with a marked point is unique, sends the class of an extendable diffeomorphism to the
  class of its extension, and becomes capping when the point is forgotten.
* The bundle projects onto its base, the capping gives a section, and the kernel of the
  projection is carried by the moving point bijectively onto the mapping classes of `(S', x)`
  that are trivial without `x`; it contains the pushes of the point, and for a closed surface of
  genus at least two it is the fundamental group.
* A gluing and a point of the glued part have exactly one capping; so has the hemisphere
  in the sphere, with the south pole as centre of the disc.
* Capping a band of the torus sends the twist of the band to a class that is the shear once the
  marked point is forgotten, so the trivial homomorphism is not that capping.
* Over the empty surface capping is trivial, and the bundle leaves out the linear classes of
  the torus.
* The Euler class pulled back along the section is zero, as the section is the centre of a disc
  in the fixed part; there is one Euler class for one twist, and only one at all for a surface of
  genus at least one with one boundary circle.  Its value on a torus of commuting points of the
  bundle, of the fibre for instance, is the exponent of the twist in the commutator of their lifts,
  and on a cycle of genus `n` that in the product of the commutators of their lifts.
* When capping is onto and a central left twist generates its kernel, there is exactly one
  Euler class in genus at least one.
* An Euler class asks for one boundary circle when the capped surface is closed: the boundary is
  then connected, so the annulus has none, and a surface has at most one.  The capped surface of
  a compact surface is compact and Hausdorff.
* In every genus `g ≥ 2` there is a capping that is onto, kills the boundary twist, which is not
  trivial, and has exactly one Euler class, which is not zero; its bundle has members with both
  entries non-trivial, leaves out pairs, and has the surface group as fibre.
* For capping a surface of genus `g ≥ 1` the value on the fibre, marked by the boundary loop of an
  orientation-preserving collar, is `2 - 2g`; so from genus two on the class is not zero.
-/

namespace StableMappingClass.SurfaceBundleSanity

open Set CategoryTheory
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {x : S'}
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')} {e : S → S'}

/-- Two cappings along the same map are equal. -/
theorem isPointedExtensionHom_unique
    {cap' : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')}
    (h : IsPointedExtensionHom o o' x cap e) (h' : IsPointedExtensionHom o o' x cap' e) :
    cap = cap' := by
  ext φ
  exact (h φ (cap' φ)).2 ((h' φ (cap' φ)).1 rfl)

/-- An extendable diffeomorphism goes to the class of its extension. -/
theorem isPointedExtensionHom_mk (h : IsPointedExtensionHom o o' x cap e)
    (f : Surface.diffeoGroup o (∅ : Set S)) (f' : Surface.diffeoGroup o' ({x} : Set S'))
    (h₁ : ∀ p : S, (f' : S' ≃ₜ S') (e p) = e ((f : S ≃ₜ S) p))
    (h₂ : ∀ q ∉ range e, (f' : S' ≃ₜ S') q = q) :
    cap (QuotientGroup.mk f) = QuotientGroup.mk f' :=
  (h _ _).2 ⟨f, f', rfl, rfl, h₁, h₂⟩

/-- With the point off the surface, forgetting it gives extension by the identity: the values are
those of all representatives that extend smoothly. -/
theorem forget_cap_eq_iff (hx : x ∉ range e) (h : IsPointedExtensionHom o o' x cap e)
    (φ : Surface.Mod o (∅ : Set S)) (ψ : Surface.Mod o' (∅ : Set S')) :
    forgetMarked o' {x} (cap φ) = ψ ↔
      ∃ (f : Surface.diffeoGroup o (∅ : Set S)) (f' : Surface.diffeoGroup o' (∅ : Set S')),
        QuotientGroup.mk f = φ ∧ QuotientGroup.mk f' = ψ ∧
          (∀ p : S, (f' : S' ≃ₜ S') (e p) = e ((f : S ≃ₜ S) p)) ∧
          ∀ q ∉ range e, (f' : S' ≃ₜ S') q = q := by
  constructor
  · rintro rfl
    obtain ⟨f, f', hf, hf', h₁, h₂⟩ := (h φ (cap φ)).1 rfl
    exact ⟨f, ⟨f', diffeoGroup_le_empty o' {x} f'.2⟩, hf, by rw [← hf']; rfl, h₁, h₂⟩
  · rintro ⟨f, f', rfl, rfl, h₁, h₂⟩
    have hm : (f' : S' ≃ₜ S') ∈ Surface.diffeoGroup o' ({x} : Set S') :=
      ⟨f'.2.1, show (f' : S' ≃ₜ S') '' {x} = {x} by rw [image_singleton, h₂ x hx]⟩
    rw [isPointedExtensionHom_mk h f ⟨f', hm⟩ h₁ h₂]
    rfl

/-- The section of the bundle given by capping. -/
theorem section_mem (φ : Surface.Mod o (∅ : Set S)) : (φ, cap φ) ∈ bundleGroup o o' x cap :=
  rfl

/-- The bundle projects onto its base. -/
theorem bundleProj_surjective : Function.Surjective (bundleProj o o' x cap) :=
  fun φ => ⟨⟨(φ, cap φ), section_mem φ⟩, rfl⟩

/-- On the section the classifying map is capping. -/
theorem bundlePoint_section (φ : Surface.Mod o (∅ : Set S)) :
    bundlePoint o o' x cap ⟨(φ, cap φ), section_mem φ⟩ = cap φ :=
  rfl

/-- The fibre: the kernel of the projection goes bijectively onto the kernel of forgetting. -/
theorem bijOn_fibre :
    BijOn (bundlePoint o o' x cap) ((bundleProj o o' x cap).ker : Set (bundleGroup o o' x cap))
      ((forgetMarked o' {x}).ker : Set (Surface.Mod o' ({x} : Set S'))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨φ, ψ⟩, hm⟩ (rfl : φ = 1)
    have h : forgetMarked o' {x} (cap 1) = forgetMarked o' {x} ψ := hm
    rw [map_one, map_one] at h
    exact h.symm
  · rintro ⟨⟨φ, ψ⟩, hm⟩ (rfl : φ = 1) ⟨⟨φ', ψ'⟩, hm'⟩ (rfl : φ' = 1) (rfl : ψ = ψ')
    rfl
  · intro ψ hψ
    refine ⟨⟨(1, ψ), ?_⟩, rfl, rfl⟩
    show forgetMarked o' {x} (cap 1) = forgetMarked o' {x} ψ
    rw [map_one, map_one]
    exact (show forgetMarked o' {x} ψ = 1 from hψ).symm

/-- The pushes of the point lie in the fibre. -/
theorem pointPush_mem [FiniteDimensional ℝ E'] [T2Space S'] (hx : I'.IsInteriorPoint x)
    (γ : FundamentalGroup S' x) :
    ((1 : Surface.Mod o (∅ : Set S)), Surface.Mod.pointPush o' x hx γ) ∈
      bundleGroup o o' x cap := by
  show forgetMarked o' {x} (cap 1) = forgetMarked o' {x} (Surface.Mod.pointPush o' x hx γ)
  rw [map_one, map_one, ForgetSanity.forgetMarked_pointPush]

open groupCohomology in
/-- The values of a pulled back cocycle. -/
theorem iCocycles_cocyclesMap {G H : Type} [Group G] [Group H] (f : G →* H) {n : ℕ}
    (z : cocycles (Rep.trivial ℚ H ℚ) n) (y : Fin n → G) :
    iCocycles (Rep.trivial ℚ G ℚ) n
      (cocyclesMap (A := Rep.trivial ℚ H ℚ) (B := Rep.trivial ℚ G ℚ) f (𝟙 _) n z) y =
      iCocycles (Rep.trivial ℚ H ℚ) n z (f ∘ y) :=
  congrFun (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (cochainsMap (A := Rep.trivial ℚ H ℚ) (B := Rep.trivial ℚ G ℚ) f (𝟙 _)) n) z) y

open groupCohomology in
/-- The Euler class is zero on the section: a lift of the classifying map splits its extension. -/
theorem section_euler_zero
    {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2}
    (h : IsVerticalEulerClass o o' x cap ev)
    (s : Surface.Mod o (∅ : Set S) →* bundleGroup o o' x cap)
    (hs : ∀ φ, bundlePoint o o' x cap (s φ) = cap φ) :
    groupCohomology.map s (𝟙 _) 2 ev =
      (0 : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) 2) := by
  obtain ⟨-, t, c, -, ⟨-, hc, ht, hk, σ, u, z, hσ, hfs, hz, rfl⟩, rfl⟩ := h
  have hd : ∀ φ, ∃ m : ℤ, σ (cap φ) = t ^ m * φ := by
    intro φ
    have hm : σ (cap φ) * φ⁻¹ ∈ cap.ker := by simp [hσ]
    rw [hk, Subgroup.mem_zpowers_iff] at hm
    obtain ⟨m, hm⟩ := hm
    exact ⟨m, by rw [hm]; group⟩
  choose m hm using hd
  have key : ∀ a b, u (cap a) (cap b) + m (a * b) = m a + m b := by
    intro a b
    rw [← zpow_eq_zpow_iff_of_not_isOfFinOrder ht]
    apply mul_right_cancel (b := a * b)
    calc t ^ (u (cap a) (cap b) + m (a * b)) * (a * b)
        = σ (cap a) * σ (cap b) := by rw [hfs, ← map_mul, hm, zpow_add, mul_assoc]
      _ = t ^ m a * (a * t ^ m b) * b := by rw [hm, hm]; group
      _ = t ^ (m a + m b) * (a * b) := by
          rw [zpow_mul_comm_of_mem_center hc, zpow_add]; group
  change groupCohomology.map s (𝟙 _) 2
    (groupCohomology.map (bundlePoint o o' x cap) (𝟙 _) 2 (π _ 2 z)) = 0
  erw [groupCohomology.π_map_apply, groupCohomology.π_map_apply]
  rw [TrivialCup.π_eq_zero_iff,
    show (ComplexShape.up ℕ).prev 2 = 1 from CochainComplex.prev_nat_succ 1]
  refine ⟨fun y => (m (y 0) : ℚ), ?_⟩
  apply (ModuleCat.mono_iff_injective (iCocycles _ 2)).1 inferInstance
  refine (ConcreteCategory.congr_hom ((inhomogeneousCochains _).toCycles_i 1 2) _).trans ?_
  rw [inhomogeneousCochains.d_def]
  funext y
  refine (d_one_apply (fun b => (m b : ℚ)) y).trans ?_
  have e1 : iCocycles (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) 2
      (cocyclesMap s (𝟙 _) 2 (cocyclesMap (bundlePoint o o' x cap) (𝟙 _) 2 z)) y =
        (u (cap (y 0)) (cap (y 1)) : ℚ) := by
    erw [iCocycles_cocyclesMap, iCocycles_cocyclesMap, hz]
    simp [hs]
  refine Eq.trans ?_ e1.symm
  have h' := congrArg (fun n : ℤ => (n : ℚ)) (key (y 0) (y 1))
  push_cast at h'
  linarith

/-- One twist gives at most one Euler class. -/
theorem euler_unique_of_twist
    {ev ev' : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2}
    (ht : ∀ t t' : Surface.Mod o (∅ : Set S),
      IsLeftBoundaryTwist o t → IsLeftBoundaryTwist o t' → t = t')
    (h : IsVerticalEulerClass o o' x cap ev) (h' : IsVerticalEulerClass o o' x cap ev') :
    ev = ev' := by
  obtain ⟨-, t, c, hl, hc, rfl⟩ := h
  obtain ⟨-, t', c', hl', hc', rfl⟩ := h'
  obtain rfl := ht t t' hl hl'
  rw [hc.unique hc']

/-- Without surjectivity of capping there is no Euler class. -/
theorem no_euler_of_not_surjective (h : ¬ Function.Surjective cap)
    (ev : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2) :
    ¬ IsVerticalEulerClass o o' x cap ev := by
  rintro ⟨-, t, c, -, hc, -⟩
  exact h hc.1

open groupCohomology in
/-- The value of the Euler class on a torus of commuting elements of the bundle: if the classes
over which they put the moving point lift to `y` and `y'` with `y y' = t ^ m y' y`, it is `m`. -/
theorem euler_commutator
    {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2}
    (h : IsVerticalEulerClass o o' x cap ev) :
    ∃ t : Surface.Mod o (∅ : Set S), IsLeftBoundaryTwist o t ∧
      ∀ (a b : bundleGroup o o' x cap) (y y' : Surface.Mod o (∅ : Set S)) (m : ℤ),
        a * b = b * a → cap y = bundlePoint o o' x cap a → cap y' = bundlePoint o o' x cap b →
        y * y' = t ^ m * (y' * y) →
        ∃ z, π _ 2 z = ev ∧
          iCocycles (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2 z ![a, b] -
            iCocycles (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2 z ![b, a] = (m : ℚ) := by
  obtain ⟨-, t, c, ht, hc, rfl⟩ := h
  refine ⟨t, ht, fun a b y y' m hab hy hy' hm => ?_⟩
  obtain ⟨z, rfl, hz⟩ := ExtensionClassSanity.commutator_lifts hc
    (a := bundlePoint o o' x cap a) (b := bundlePoint o o' x cap b)
    (by rw [← map_mul, hab, map_mul]) hy hy' hm
  refine ⟨cocyclesMap (A := Rep.trivial ℚ (Surface.Mod o' ({x} : Set S')) ℚ)
    (B := Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) (bundlePoint o o' x cap) (𝟙 _) 2 z, ?_, ?_⟩
  · erw [groupCohomology.π_map_apply]
    rfl
  · erw [iCocycles_cocyclesMap, iCocycles_cocyclesMap]
    have e : ∀ u v : bundleGroup o o' x cap, (bundlePoint o o' x cap) ∘ ![u, v] =
        ![bundlePoint o o' x cap u, bundlePoint o o' x cap v] :=
      fun u v => funext fun i => by fin_cases i <;> rfl
    rw [e, e]
    exact hz

open groupCohomology in
/-- The value on the cycle of a product of commutators: if the points of the bundle `a i`, `b i`
have commutators of product `1`, as the generators of a surface group, and lifts whose commutators
have product `t ^ m`, the Euler class is `m` on the sum over `i` of the squares `(a i, b i)`, each
corrected by the product of the commutators before it. -/
theorem euler_surface {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2}
    (h : IsVerticalEulerClass o o' x cap ev) :
    ∃ t : Surface.Mod o (∅ : Set S), IsLeftBoundaryTwist o t ∧ Function.Surjective cap ∧
      cap.ker = Subgroup.zpowers t ∧
      ∀ (n : ℕ) (a b : Fin n → bundleGroup o o' x cap) (y y' : Fin n → Surface.Mod o (∅ : Set S))
        (m : ℤ), (∀ i, cap (y i) = bundlePoint o o' x cap (a i)) →
        (∀ i, cap (y' i) = bundlePoint o o' x cap (b i)) →
        Fin.partialProd (fun i => a i * b i * (b i * a i)⁻¹) (Fin.last n) = 1 →
        Fin.partialProd (fun i => y i * y' i * (y' i * y i)⁻¹) (Fin.last n) = t ^ m →
        ∃ z, π _ 2 z = ev ∧
          ∑ i, (iCocycles (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2 z ![a i, b i] -
            iCocycles (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2 z ![b i, a i] -
            iCocycles (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2 z
              ![a i * b i * (b i * a i)⁻¹, b i * a i] +
            iCocycles (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2 z
              ![Fin.partialProd (fun j => a j * b j * (b j * a j)⁻¹) i.castSucc,
                a i * b i * (b i * a i)⁻¹]) = (m : ℚ) := by
  rcases h with ⟨-, t, c, htwist, hclass, rfl⟩
  refine ⟨t, htwist, hclass.1, hclass.2.2.2.1, ?_⟩
  intro n a b y y' m hy hy' hrel hlifts
  exact hclass.exists_cycle_sum (bundlePoint o o' x cap) a b y y' hy hy' hrel hlifts

/-- An Euler class comes from capping, so if the capped surface is closed the boundary that is
capped is connected. -/
theorem euler_isConnected_boundary [BoundarylessManifold I' S']
    {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2}
    (h : IsVerticalEulerClass o o' x cap ev) : IsConnected (I.boundary S) := by
  obtain ⟨⟨e, he, -, -⟩, -⟩ := h
  obtain ⟨-, -, -, -, ⟨b, hb, heq⟩, -⟩ := he
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty (I := I'), preimage_empty, sdiff_empty] at heq
  rw [heq]
  exact isConnected_connectedComponentIn_iff.2 hb

/-- An Euler class comes from capping a compact surface by a disc, so the capped surface is compact
and Hausdorff: with a plane beside it, or with a point doubled, it has none. -/
theorem euler_compactSpace_and_t2Space [CompactSpace S] [T2Space S]
    {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2}
    (h : IsVerticalEulerClass o o' x cap ev) : CompactSpace S' ∧ T2Space S' := by
  obtain ⟨⟨e, ⟨hemb, -, -, -, -, hdisc⟩, -, -⟩, -⟩ := h
  set T := closure (range e)ᶜ
  have : CompactSpace ↥T := hdisc.compactSpace
  have : T2Space ↥T := hdisc.t2Space
  have : T2Space ↥(range e) := hemb.isEmbedding.toHomeomorph.t2Space
  have hcover : range e ∪ T = univ :=
    eq_univ_of_forall fun q => (em (q ∈ range e)).imp id fun hq => subset_closure hq
  refine ⟨isCompact_univ_iff.1 (hcover ▸ (isCompact_range hemb.continuous).union
    (isCompact_iff_compactSpace.2 inferInstance)), t2_iff_ultrafilter.2 fun {a b} F ha hb => ?_⟩
  have key : ∀ A : Set S', IsClosed A → T2Space ↥A → A ∈ F → a = b := fun A hA _ hAF => by
    have hmem : ∀ y, (F : Filter S') ≤ nhds y → y ∈ A := fun y hy =>
      hA.mem_of_tendsto (f := id) (b := (F : Filter S')) hy hAF
    have hne : (Filter.comap (Subtype.val : A → S') (F : Filter S')).NeBot :=
      F.neBot.comap_of_range_mem (by rwa [Subtype.range_coe])
    exact congrArg Subtype.val (tendsto_nhds_unique (l := Filter.comap Subtype.val (F : Filter S'))
      (f := (id : A → A)) (a := ⟨a, hmem a ha⟩) (b := ⟨b, hmem b hb⟩)
      (by rw [Filter.tendsto_id', nhds_subtype]; exact Filter.comap_mono ha)
      (by rw [Filter.tendsto_id', nhds_subtype]; exact Filter.comap_mono hb))
  rcases Ultrafilter.union_mem_iff.1 (hcover ▸ Filter.univ_mem : range e ∪ T ∈ F) with hF | hF
  · exact key _ hemb.isClosed_range inferInstance hF
  · exact key _ isClosed_closure inferInstance hF

end General

section Capping

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {e : S → S'} {x : S'}
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')}

/-- For a glued disc, capping and then forgetting the point is the homomorphism induced by the
inclusion. -/
theorem isExtensionHom_forget (hge : IsGluingOn o o' e 0 1)
    (h : IsPointedExtensionHom o o' x cap e) :
    IsExtensionHom o o' e ((forgetMarked o' {x}).comp cap) := by
  obtain ⟨φ₀, hφ₀, -⟩ := hge.existsUnique_isExtensionHom
  suffices hc : (forgetMarked o' {x}).comp cap = φ₀ by rwa [hc]
  refine MonoidHom.ext fun a => ?_
  obtain ⟨f, f', hf, hf', hff', hoff⟩ := (h a (cap a)).1 rfl
  rw [← hf, hφ₀.apply_mk_of_extends (disjoint_range_boundary_of_boundaryless _) f
    ⟨f', diffeoGroup_le_empty o' _ f'.2⟩ hff' hoff, hf]
  change forgetMarked o' {x} (cap a) = _
  rw [← hf']
  rfl

end Capping

section Annulus

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type} [TopologicalSpace S'] [ChartedSpace H' S']
  [IsManifold I' ∞ S'] [BoundarylessManifold I' S'] {o' : Manifold.Orientation I' S'} {x : S'}

/-- The annulus, with its two circles, has no Euler class with a closed capped surface, though
its twist is a left boundary twist and has infinite order. -/
theorem no_euler_annulus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    (cap : Surface.Mod o (∅ : Set (Circle × Icc (0 : ℝ) 1)) →* Surface.Mod o' ({x} : Set S'))
    (ev : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2) :
    ¬ IsVerticalEulerClass o o' x cap ev := fun h => by
  have hh := (euler_isConnected_boundary h).isPreconnected.image Prod.snd
    continuous_snd.continuousOn
  rw [boundary_product] at hh
  have h2 := hh.image _ continuous_subtype_val.continuousOn
  rw [image_image] at h2
  have hmid := h2.Icc_subset (a := (0 : ℝ)) (b := 1) ⟨(1, ⊥), ⟨mem_univ _, Or.inl rfl⟩, rfl⟩
    ⟨(1, ⊤), ⟨mem_univ _, Or.inr rfl⟩, rfl⟩ (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  obtain ⟨p, ⟨-, (hp : p.2 = ⊥) | (hp : p.2 = ⊤)⟩, h12⟩ := hmid <;> simp [hp] at h12

end Annulus

section OneCircle

/-- **The choices are harmless.**  For a surface with one boundary circle and genus at least one
there is at most one vertical Euler class: two left twists that generate one kernel are equal, as
the inverse of one is none. -/
theorem euler_unique {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {S' : Type} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation I' S'} {x : S'}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')} {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    {ev ev' : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2}
    (h : IsVerticalEulerClass o o' x cap ev) (h' : IsVerticalEulerClass o o' x cap ev') :
    ev = ev' := by
  obtain ⟨-, t, c, hl, hc, rfl⟩ := h
  obtain ⟨-, t', c', hl', hc', rfl⟩ := h'
  have h1 : t' ∈ Subgroup.zpowers t := by
    rw [← hc.2.2.2.1, hc'.2.2.2.1]
    exact Subgroup.mem_zpowers t'
  have h2 : t ∈ Subgroup.zpowers t' := by
    rw [← hc'.2.2.2.1, hc.2.2.2.1]
    exact Subgroup.mem_zpowers t
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 h1
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h2
  rw [← zpow_mul] at hk
  have hmk : m * k = 1 :=
    (zpow_eq_zpow_iff_of_not_isOfFinOrder hc.2.2.1).1 (hk.trans (zpow_one t).symm)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmk with hm | hm
  · subst hm
    rw [zpow_one] at hc'
    rw [hc.unique hc']
  · subst hm
    rw [zpow_neg_one] at hl'
    exact absurd hl' (BoundaryTwistSanity.not_isLeftBoundaryTwist_inv hS hg hl)

/-- For capping one boundary circle in genus at least one, if capping is onto and a central left
boundary twist generates its kernel, there is exactly one vertical Euler class. -/
theorem existsUnique_euler {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {S' : Type} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation I' S'} {x : S'}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')} {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g) {e : S → S'} (he : IsGluingOn o o' e 0 1)
    (hx : x ∉ range e) (hcap : IsPointedExtensionHom o o' x cap e)
    (hsurj : Function.Surjective cap)
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t)
    (hc : t ∈ Subgroup.center (Surface.Mod o (∅ : Set S)))
    (hk : cap.ker = Subgroup.zpowers t) :
    ∃! ev : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2,
      IsVerticalEulerClass o o' x cap ev := by
  obtain ⟨c, hcl, -⟩ := ExtensionClassSanity.existsUnique_class (k := ℚ) hsurj hc
    (BoundaryTwistSanity.not_isOfFinOrder_of_isLeftBoundaryTwist hS hg ht) hk
  exact ⟨_, ⟨⟨e, he, hx, hcap⟩, t, c, ht, hcl, rfl⟩, fun ev hev =>
    euler_unique hS hg hev ⟨⟨e, he, hx, hcap⟩, t, c, ht, hcl, rfl⟩⟩

/-- **The sign is fixed.**  For one boundary circle and genus at least one the opposite of a
vertical Euler class that is not zero is none. -/
theorem not_euler_neg {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {S' : Type} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation I' S'} {x : S'}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')} {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2}
    (h : IsVerticalEulerClass o o' x cap ev) (h0 : ev ≠ 0) :
    ¬ IsVerticalEulerClass o o' x cap (-ev) := fun h' => by
  have e := euler_unique hS hg h h'
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℚ ev, smul_eq_zero] at e
  exact h0 (e.resolve_left two_ne_zero)

/-- **The normalisation is fixed.**  For one boundary circle and genus at least one no multiple of
a vertical Euler class that is not zero is one, apart from itself. -/
theorem not_euler_smul {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {S' : Type} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation I' S'} {x : S'}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')} {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2}
    (h : IsVerticalEulerClass o o' x cap ev) (h0 : ev ≠ 0) {r : ℚ} (hr : r ≠ 1) :
    ¬ IsVerticalEulerClass o o' x cap (r • ev) := fun h' => by
  have e : ((1 : ℚ) - r) • ev = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact euler_unique hS hg h h'
  exact h0 ((smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hr.symm))

/-- Whatever the genus, a surface with closed capped surface has at most one Euler class. -/
theorem euler_unique_closed {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type} [TopologicalSpace S'] [ChartedSpace H' S']
    [IsManifold I' ∞ S'] [BoundarylessManifold I' S']
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation I' S'} {x : S'}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')}
    {ev ev' : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2}
    (h : IsVerticalEulerClass o o' x cap ev) (h' : IsVerticalEulerClass o o' x cap ev') :
    ev = ev' :=
  euler_unique_of_twist
    (fun _ _ ht ht' => ht.eq_of_isPreconnected (euler_isConnected_boundary h).isPreconnected ht')
    h h'

end OneCircle

section Fibre

open groupCohomology

/-- A homomorphism from a surface group carries the relation along. -/
theorem prod_commutators {B : Type} [Group B] {g : ℕ} (ι : Surface.surfaceGroup g →* B) :
    Fin.partialProd (fun i => ι (Surface.surfaceGroup.genA i) * ι (Surface.surfaceGroup.genB i) *
      (ι (Surface.surfaceGroup.genB i) * ι (Surface.surfaceGroup.genA i))⁻¹) (Fin.last g) = 1 := by
  refine Eq.trans ?_ ((congrArg ι Surface.surfaceGroup.prod_handles).trans (map_one ι))
  rw [Fin.partialProd, Fin.val_last, List.take_of_length_le (by simp), map_list_prod, List.map_ofFn]
  refine congrArg (fun l : List _ => l.prod) (congrArg List.ofFn (funext fun i => ?_))
  simp only [Function.comp_apply, map_mul, map_inv, mul_inv_rev, mul_assoc]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {e : S → S'} {x : S'}
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')} {g : ℕ}
  {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o o' x cap) ℚ) 2}

/-- The homomorphism `ι` is the **positively marked fibre**: for a collar of the boundary circle,
oriented as the surface, a marking in which the boundary loop is the product of the commutators of
the generators and a path in the disc, it sends each word to the push of the point along its
loop. -/
def IsMarkedFibre (e : C(S, S')) [T2Space S']
    (ι : Surface.surfaceGroup g →* bundleGroup o o' x cap) : Prop :=
  ∃ (b : Circle × Icc (0 : ℝ) 1 → S) (hb : Topology.IsEmbedding b)
    (μ : FundamentalGroup S (b (1, ⊥)) ≃* FreeGroup (Fin g ⊕ Fin g))
    (δ : Path x (e (b (1, ⊥)))),
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
    range (bottomCircle hb.continuous) = (𝓡∂ 2).boundary S ∧
    μ (bottomClass hb.continuous rfl) = Surface.surfaceRelator g ∧
    (∀ s, δ s ∈ closure (range e)ᶜ) ∧
    ∀ v, (ι (PresentedGroup.mk _ v) :
        Surface.Mod o (∅ : Set S) × Surface.Mod o' ({x} : Set S')) =
      (1, Surface.Mod.pointPush o' x BoundarylessManifold.isInteriorPoint
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm
          (FundamentalGroup.map e (b (1, ⊥)) (μ.symm v))))

/-- The sum of a two-cochain over the fundamental cycle of a surface group mapped by `ι`. -/
def cycleSum {B : Type} [Group B] (ι : Surface.surfaceGroup g →* B) (f : (Fin 2 → B) → ℚ) : ℚ :=
  let A := fun i => ι (Surface.surfaceGroup.genA i)
  let B' := fun i => ι (Surface.surfaceGroup.genB i)
  ∑ i, (f ![A i, B' i] - f ![B' i, A i] - f ![A i * B' i * (B' i * A i)⁻¹, B' i * A i] +
    f ![Fin.partialProd (fun j => A j * B' j * (B' j * A j)⁻¹) i.castSucc,
      A i * B' i * (B' i * A i)⁻¹])

/-- **The value on the fibre is `2 - 2g`.**  For capping a surface of genus `g ≥ 1` with one
boundary circle there is a positively marked fibre, which is the whole fibre, freely up to the
relation from genus two on, and the Euler class is `2 - 2g` on its fundamental cycle. -/
theorem euler_fibre_value (hS : Surface.IsOfType S g 1 0) (hS' : Surface.IsOfType S' g 0 0)
    (hg : 1 ≤ g) (he : IsGluingOn o o' e 0 1) (hx : x ∉ range e)
    (hcap : IsPointedExtensionHom o o' x cap e) (h : IsVerticalEulerClass o o' x cap ev) :
    haveI := hS'.t2Space
    ∃ (ι : Surface.surfaceGroup g →* bundleGroup o o' x cap) (z : _),
      cycleSum ι (iCocycles _ 2 z) = 2 - 2 * (g : ℚ) ∧ π _ 2 z = ev ∧
      IsMarkedFibre ⟨e, he.1.continuous⟩ ι ∧
      ι.range = (bundleProj o o' x cap).ker ∧ (2 ≤ g → Function.Injective ι) := by
  have := hS.t2Space
  have := hS'.t2Space
  have := hS'.compactSpace
  obtain ⟨t, ht, hsurj, hker, hval⟩ := euler_surface h
  obtain ⟨b, hb, μ, δ, ι, y, y', hbo, hr, hμ, hδ, hι, hy, hy', hm, hrange, hinj⟩ :=
    CappedPushes.exists_fibre hS hS' hg he hx hcap ht hsurj hker
  have hrel := prod_commutators ι
  obtain ⟨z, hz, hsum⟩ := hval g (fun i => ι (Surface.surfaceGroup.genA i))
    (fun i => ι (Surface.surfaceGroup.genB i)) y y' (2 - 2 * (g : ℤ)) hy hy' hrel hm
  refine ⟨ι, z, hsum.trans ?_, hz, ⟨b, hb, μ, δ, hbo, hr, hμ, hδ, hι⟩, hrange, hinj⟩
  push_cast
  rfl

/-- From genus two on the fibre is the surface group. -/
theorem nonempty_fibre_mulEquiv (hS : Surface.IsOfType S g 1 0) (hS' : Surface.IsOfType S' g 0 0)
    (hg : 2 ≤ g) (he : IsGluingOn o o' e 0 1) (hx : x ∉ range e)
    (hcap : IsPointedExtensionHom o o' x cap e) (h : IsVerticalEulerClass o o' x cap ev) :
    Nonempty (Surface.surfaceGroup g ≃* (bundleProj o o' x cap).ker) := by
  obtain ⟨ι, -, -, -, -, hrange, hinj⟩ := euler_fibre_value hS hS' (by omega) he hx hcap h
  exact ⟨(MonoidHom.ofInjective (hinj hg)).trans (MulEquiv.subgroupCongr hrange)⟩

/-- Whatever the capping, for a closed surface of genus at least two the fibre of the bundle is its
fundamental group at the point. -/
theorem nonempty_fundamentalGroup_mulEquiv_fibre [T2Space S'] (hS' : Surface.IsOfType S' g 0 0)
    (hg : 2 ≤ g) : Nonempty (FundamentalGroup S' x ≃* (bundleProj o o' x cap).ker) := by
  obtain ⟨f⟩ := ForgetSanity.nonempty_ker_mulEquiv o' hS' hg x
  have h := bijOn_fibre (o := o) (o' := o') (x := x) (cap := cap)
  let P : (bundleProj o o' x cap).ker →* (forgetMarked o' {x}).ker :=
    ((bundlePoint o o' x cap).comp (bundleProj o o' x cap).ker.subtype).codRestrict _
      fun u => h.mapsTo u.2
  have hP : Function.Bijective P := by
    refine ⟨fun u v huv => Subtype.ext (h.injOn u.2 v.2 (congrArg Subtype.val huv)), fun w => ?_⟩
    obtain ⟨u, hu, hw⟩ := h.surjOn w.2
    exact ⟨⟨u, hu⟩, Subtype.ext hw⟩
  exact ⟨f.trans (MulEquiv.ofBijective P hP).symm⟩

/-- From genus two on the vertical Euler class is not zero. -/
theorem euler_ne_zero (hS : Surface.IsOfType S g 1 0) (hS' : Surface.IsOfType S' g 0 0)
    (hg : 2 ≤ g) (he : IsGluingOn o o' e 0 1) (hx : x ∉ range e)
    (hcap : IsPointedExtensionHom o o' x cap e) (h : IsVerticalEulerClass o o' x cap ev) :
    ev ≠ 0 := by
  obtain ⟨ι, z, hval, hz, -⟩ := euler_fibre_value hS hS' (by omega) he hx hcap h
  rintro rfl
  have hzero := cycle_sum_eq_of_π_eq _ _ (prod_commutators ι) (z' := 0) (by rw [hz, map_zero])
  unfold cycleSum at hval
  have h0 : (0 : ℚ) = 2 - 2 * (g : ℚ) := by
    rw [← hval, hzero, map_zero]
    exact (Finset.sum_eq_zero fun i _ => show (0 : ℚ) - 0 - 0 + 0 = 0 by ring).symm
  have : (2 : ℚ) ≤ g := by exact_mod_cast hg
  linarith

end Fibre

section Gluing

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [ChartedSpace H' S']
  [IsManifold I' ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation I' S'} {x : S'} {e : S → S'}

/-- A gluing of compact surfaces and a point of the glued part have exactly one capping. -/
theorem existsUnique_cap {g n : ℕ} (h : IsGluingOn o o' e g n)
    (hd : Disjoint (range e) (I'.boundary S')) (hx : x ∉ range e) :
    ∃! cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S'),
      IsPointedExtensionHom o o' x cap e :=
  h.existsUnique_isPointedExtensionHom hd hx

end Gluing

noncomputable section Hemisphere

open SeifertSurface.Hemisphere SeifertSurface.Equator StableMappingClass.Hemisphere

local instance : ChartedSpace (EuclideanHalfSpace 2) Hemi := hemiChartedSpace
local instance : IsManifold (𝓡∂ 2) ∞ Hemi := hemiIsManifold
local instance : CompactSpace Hemi := hemiCompactSpace
local instance : ChartedSpace (EuclideanHalfSpace 2) Sphere2 := sphereChartedSpace
local instance : IsManifold (𝓡∂ 2) ∞ Sphere2 := sphereIsManifold
local instance : CompactSpace Sphere2 := sphereCompactSpace

/-- The south pole of the sphere. -/
def southPole : Sphere2 :=
  ⟨⟨WithLp.toLp 2 ![0, 0, -1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩, rfl⟩

/-- The south pole is outside the closed upper hemisphere. -/
theorem southPole_notMem : southPole ∉ range incl := by
  rw [range_incl]
  simp [southPole]

/-- The sphere is the capping of the hemisphere by a disc with the south pole in it. -/
theorem existsUnique_cap_hemisphere :
    ∃! cap : Surface.Mod hemiOrientation (∅ : Set Hemi) →*
        Surface.Mod sphereOrientation ({southPole} : Set Sphere2),
      IsPointedExtensionHom hemiOrientation sphereOrientation southPole cap incl := by
  have : Nonempty Hemi := ⟨ptOne⟩
  have hd : Disjoint (range incl) ((𝓡∂ 2).boundary Sphere2) := by
    rw [boundary_sphere]
    exact disjoint_empty _
  refine existsUnique_cap (g := 0) (n := 1) (isGluingOn_of_disjoint ?_ contMDiff_incl
    (Manifold.Orientation.preserves_comap _ _ _ _) isConnected_boundary_hemi hd
    (isOfType_lower.of_homeomorph (Homeomorph.setCongr closure_compl_range_incl.symm)))
    hd southPole_notMem
  exact (continuous_subtype_val.subtype_mk _).isClosedEmbedding fun p q h =>
    Subtype.ext (congrArg (fun r : Sphere2 => r.1) h)

end Hemisphere

section Empty

/-- The empty open part of the torus. -/
abbrev EmptyPart : Type := (⊥ : TopologicalSpace.Opens (Circle × Circle))

instance : IsEmpty EmptyPart := ⟨fun p => p.2⟩

/-- Its orientation. -/
noncomputable def emptyOrientation : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) EmptyPart :=
  ⟨isEmptyElim, isEmptyElim⟩

/-- The origin of the torus. -/
noncomputable abbrev origin : Circle × Circle := (1, 1)

/-- Capping the empty surface is trivial. -/
theorem isPointedExtensionHom_empty :
    IsPointedExtensionHom emptyOrientation Surface.torusOrientation origin
      (1 : Surface.Mod emptyOrientation (∅ : Set EmptyPart) →*
        Surface.Mod Surface.torusOrientation ({origin} : Set (Circle × Circle)))
      (fun p => isEmptyElim p) := by
  intro φ ψ
  constructor
  · rintro rfl
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact ⟨f, 1, rfl, rfl, fun p => isEmptyElim p, fun _ _ => rfl⟩
  · rintro ⟨f, f', rfl, rfl, -, h₂⟩
    have : f' = 1 := Subtype.ext (Homeomorph.ext fun p => h₂ p fun ⟨q, _⟩ => isEmptyElim q)
    simp [this]

/-- A linear class of the torus fixing the origin is outside the bundle over the empty
surface. -/
theorem linear_not_mem (ψ : Surface.Mod Surface.torusOrientation ({origin} : Set (Circle × Circle)))
    (hψ : forgetMarked Surface.torusOrientation {origin} ψ ≠ 1) :
    ((1 : Surface.Mod emptyOrientation (∅ : Set EmptyPart)), ψ) ∉
      bundleGroup emptyOrientation Surface.torusOrientation origin 1 :=
  fun h => hψ (show forgetMarked Surface.torusOrientation {origin} 1 = _ from h).symm

/-- There is such a class: the shear of the torus. -/
theorem exists_linear :
    ∃ ψ : Surface.Mod Surface.torusOrientation ({origin} : Set (Circle × Circle)),
      forgetMarked Surface.torusOrientation {origin} ψ ≠ 1 := by
  refine ⟨QuotientGroup.mk ⟨(Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :
    Circle × Circle ≃ₜ Circle × Circle),
      (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix).2.1, ?_⟩,
    fun h => Torus.twistMatrix_pow_ne_one one_ne_zero ?_⟩
  · change (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :
      Circle × Circle ≃ₜ Circle × Circle) '' {origin} = {origin}
    rw [image_singleton, Torus.slDiffeo_apply]
    simp
  · rw [pow_one]
    exact Torus.modHom_injective Surface.torusOrientation
      (by rw [map_one]; exact h)

end Empty

noncomputable section Band

open Surface.TorusShear Surface.AnnulusTwist

/-- The origin is outside the band around the circle opposite to it. -/
theorem origin_notMem_band : origin ∉ range (band Real.pi) := by
  rintro ⟨p, hp⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (congrArg Prod.snd hp)
  have hπ := Real.pi_gt_three
  have hs := p.2.2
  rcases le_or_gt m 0 with h | h
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [hs.1]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    nlinarith [hs.2]

/-- Capping the band sends its twist to a class over the shear of the torus. -/
theorem forgetMarked_cap_band_twist
    {cap : Surface.Mod (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1))
        (∅ : Set (Circle × Icc (0 : ℝ) 1)) →*
      Surface.Mod Surface.torusOrientation ({origin} : Set (Circle × Circle))}
    (h : IsPointedExtensionHom (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1))
      Surface.torusOrientation origin cap (band Real.pi)) :
    forgetMarked Surface.torusOrientation {origin}
        (cap (QuotientGroup.mk ⟨twist 1, twist_one_mem_diffeoGroup _⟩)) =
      Torus.modHom Surface.torusOrientation Torus.twistMatrix := by
  obtain ⟨f, hb, hout, hf⟩ := exists_twist_band 1 Real.pi
  have hm : (f : Circle × Circle ≃ₜ Circle × Circle) ∈
      Surface.diffeoGroup Surface.torusOrientation ({origin} : Set (Circle × Circle)) :=
    ⟨f.2.1, show (f : Circle × Circle ≃ₜ Circle × Circle) '' {origin} = {origin} by
      rw [image_singleton, hout _ origin_notMem_band]⟩
  rw [isPointedExtensionHom_mk h ⟨twist 1, twist_one_mem_diffeoGroup _⟩ ⟨f, hm⟩
      (fun p => by rw [hb p, Int.cast_one]) hout, ← shearMatrix_one, ← hf]
  rfl

/-- So the trivial homomorphism does not cap the band. -/
theorem not_isPointedExtensionHom_one_band :
    ¬ IsPointedExtensionHom (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1))
      Surface.torusOrientation origin 1 (band Real.pi) := fun h => by
  have h' := forgetMarked_cap_band_twist h
  rw [MonoidHom.one_apply, map_one] at h'
  exact Torus.twistMatrix_pow_ne_one one_ne_zero
    (by rw [pow_one]; exact Torus.modHom_injective _ (by rw [← h', map_one]))

end Band

noncomputable section Capping

/-- A standard closed surface of positive genus has a non-trivial mapping class, for either
orientation: the half turn. -/
theorem exists_mod_standard_ne_one {g : ℕ} (hg : 1 ≤ g)
    (o : Manifold.Orientation (𝓡 2) (Surface.standard g)) :
    ∃ φ : Surface.Mod o (∅ : Set (Surface.standard g)), φ ≠ 1 := by
  have : PreconnectedSpace (Surface.standard g) :=
    (Surface.Hyperelliptic.standardClosedOriented g).isOfType.connectedSpace.toPreconnectedSpace
  have hm := Surface.Hyperelliptic.standardRot_mem_diffeoGroup g
  have h : Surface.Hyperelliptic.standardRot g ∈
      Surface.diffeoGroup o (∅ : Set (Surface.standard g)) := by
    rcases Manifold.Orientation.eq_or_eq_neg o (Surface.standardOrientation g) with rfl | rfl
    · exact hm
    · exact ⟨⟨⟨hm.1.1.1, hm.1.1.2.1, Manifold.Orientation.preserves_neg_neg_iff.2 hm.1.1.2.2⟩,
        hm.1.2⟩, hm.2⟩
  exact ⟨QuotientGroup.mk ⟨_, h⟩, fun he => Surface.Hyperelliptic.not_homotopic_standardRot hg
    ((QuotientGroup.eq_one_iff _).1 he).homotopic⟩

/-- **A capping.**  In every genus at least two some capping is onto a group that is not trivial
and kills a boundary twist, which is central and not trivial. -/
theorem exists_capping_twist {g : ℕ} (hg : 2 ≤ g) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (o' : Manifold.Orientation (𝓡 2) (Surface.standard g)) (e : S → Surface.standard g)
      (x : Surface.standard g)
      (cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set (Surface.standard g))),
      IsPointedExtensionHom o o' x cap e ∧ x ∉ range e ∧ Function.Surjective cap ∧
        (∃ φ, cap φ ≠ 1) ∧
        ∃ t, IsLeftBoundaryTwist o t ∧ t ≠ 1 ∧ t ∈ Subgroup.center _ ∧ cap t = 1 := by
  obtain ⟨S, _, _, _, o, Sg, e, x, cap, t, hS, he, hx, hcap, hs, ht, hc, hk⟩ :=
    exists_capping_exact g
  have := Sg.isOfType.t2Space
  obtain ⟨γ, hγ⟩ := exists_pointPush_ne_one Sg.orientation Sg.isOfType hg x
  obtain ⟨φ, hφ⟩ := hs (Surface.Mod.pointPush Sg.orientation x
    BoundarylessManifold.isInteriorPoint γ)
  refine ⟨S, _, _, _, o, Sg.orientation, e, x, cap, hcap, hx, hs, ⟨φ, hφ ▸ hγ⟩, t, ht, ?_, hc,
    MonoidHom.mem_ker.1 (hk.symm ▸ Subgroup.mem_zpowers t)⟩
  exact fun h => BoundaryTwistSanity.not_isOfFinOrder_of_isLeftBoundaryTwist hS (by omega) ht
    (h ▸ IsOfFinOrder.one)

/-- **A capping with its Euler class.**  In every genus at least two some capping has exactly one
vertical Euler class, and it is not zero. -/
theorem exists_capping_euler {g : ℕ} (hg : 2 ≤ g) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (o' : Manifold.Orientation (𝓡 2) (Surface.standard g))
      (x : Surface.standard g)
      (cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set (Surface.standard g))),
      (∃ ev, IsVerticalEulerClass o o' x cap ev ∧ ev ≠ 0) ∧
        ∃! ev, IsVerticalEulerClass o o' x cap ev := by
  obtain ⟨S, _, _, _, o, Sg, e, x, cap, t, hS, he, hx, hcap, hs, ht, hc, hk⟩ :=
    exists_capping_exact g
  obtain ⟨ev, hev, hu⟩ := existsUnique_euler hS (by omega) he hx hcap hs ht hc hk
  exact ⟨S, _, _, _, o, Sg.orientation, x, cap,
    ⟨ev, hev, euler_ne_zero hS Sg.isOfType hg he hx hcap hev⟩, ev, hev, hu⟩

/-- **A capping with its bundle.**  In every genus at least two the bundle of some capping has a
member with both entries non-trivial and leaves out a pair, a push is a non-trivial member over
the trivial class, and the fibre is the surface group. -/
theorem exists_capping_bundle {g : ℕ} (hg : 2 ≤ g) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (o' : Manifold.Orientation (𝓡 2) (Surface.standard g))
      (x : Surface.standard g)
      (cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set (Surface.standard g))),
      (∃ φ, cap φ ≠ 1 ∧ (φ, cap φ) ∈ bundleGroup o o' x cap ∧
        (φ, 1) ∉ bundleGroup o o' x cap) ∧
      (∃ ψ, ψ ≠ 1 ∧ (1, ψ) ∈ bundleGroup o o' x cap) ∧
      Nonempty (Surface.surfaceGroup g ≃* (bundleProj o o' x cap).ker) := by
  obtain ⟨S, _, _, _, o, Sg, e, x, cap, t, hS, he, hx, hcap, hs, ht, hc, hk⟩ :=
    exists_capping_exact g
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  have : LocallyPathConnectedSpace (Surface.standard g) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Surface.standard g)
  have : PathConnectedSpace (Surface.standard g) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨χ, hχ⟩ := exists_mod_standard_ne_one (by omega : 1 ≤ g) Sg.orientation
  obtain ⟨ψ, rfl⟩ := forgetMarked_singleton_surjective Sg.orientation x χ
  obtain ⟨φ, rfl⟩ := hs ψ
  obtain ⟨γ, hγ⟩ := exists_pointPush_ne_one Sg.orientation Sg.isOfType hg x
  obtain ⟨ev, hev, -⟩ := existsUnique_euler hS (by omega) he hx hcap hs ht hc hk
  refine ⟨S, _, _, _, o, Sg.orientation, x, cap,
    ⟨φ, fun h => hχ (by rw [h, map_one]), section_mem φ, fun h => hχ ?_⟩,
    ⟨_, hγ, pointPush_mem _ γ⟩, nonempty_fibre_mulEquiv hS Sg.isOfType hg he hx hcap hev⟩
  exact (show forgetMarked Sg.orientation {x} (cap φ) =
    forgetMarked Sg.orientation {x} 1 from h).trans (map_one _)

end Capping

end StableMappingClass.SurfaceBundleSanity
